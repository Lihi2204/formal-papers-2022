module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Bate and Ana Lucía García Pulido,
"Bi-Lipschitz embeddings of the space of unordered m-tuples with a partial transportation metric",
arXiv:2212.01280, https://arxiv.org/abs/2212.01280 (DOI: 10.1007/s00208-024-02831-x,
Mathematische Annalen, 2024). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_01280.PartialTransportEmbeddings

/-!
# Unordered Tuples of At Most `m` Points and Isometric Embedding into $\mathcal{A}_{2m}(\Omega^*)$

This module formalizes the space $\mathcal{B}_m(\Omega)$ of unordered tuples of at most $m$ points
in an open proper subset $\Omega \subsetneq X$ (`Papers.«arxiv-2212.01280».AtMostTuple`, including
the zero empty tuple $k = 0$), its metric structure induced by $Wb_2$, and its isometric embedding
into $\mathcal{A}_{2m}(\Omega^*)$ (`arXiv:2212.01280`, Definition `\label{atmost-tuples}` and
Corollary `\label{B-embed-A}`).

## Main declarations

- `Papers.«arxiv-2212.01280».AtMostTuple`,
  `Papers.«arxiv-2212.01280».AtMostTuple.toMeasure_injective`,
  `Papers.«arxiv-2212.01280».AtMostTuple.ofTuple`,
  `Papers.«arxiv-2212.01280».AtMostTuple.ofUnorderedTuple`,
  `Papers.«arxiv-2212.01280».AtMostTuple.wbEDist_zero_ne_top`,
  `Papers.«arxiv-2212.01280».AtMostTuple.toPartialTransportSpace`.
- `Papers.«arxiv-2212.01280».atMostTupleToShortcut`,
  `Papers.«arxiv-2212.01280».toMeasure_atMostTupleToShortcut`,
  `Papers.«arxiv-2212.01280».atMostTupleToShortcut_ofTuple`,
  `Papers.«arxiv-2212.01280».atMostTupleToShortcut_injective`,
  `Papers.«arxiv-2212.01280».wbEDist_eq_edist_atMostTupleToShortcut`.
- `Papers.«arxiv-2212.01280».AtMostTuple.instPseudoMetricSpace`,
  `Papers.«arxiv-2212.01280».AtMostTuple.instMetricSpace`,
  `Papers.«arxiv-2212.01280».isometry_atMostTupleToShortcut`,
  `Papers.«arxiv-2212.01280».dist_atMostTupleToShortcut`,
  `Papers.«arxiv-2212.01280».AtMostTuple.isometry_toPartialTransportSpace`.
- `Papers.«arxiv-2212.01280».erratum_B_embed_A_mass_and_non_isometry`.

## Source correspondence

- `shortcut-almgren.tex` (`arXiv:2212.01280`):
  - `\label{atmost-tuples}`: `AtMostTuple`, `AtMostTuple.instMetricSpace`.
  - `\label{B-embed-A}`: `atMostTupleToShortcut`, `isometry_atMostTupleToShortcut`,
    `erratum_B_embed_A_mass_and_non_isometry`.

## Formalization Notes

- In Corollary 3.12 (`\label{B-embed-A}`), the target space is printed as
  $\mathcal{A}_m(\Omega^*)$ although the
  explicit formula $\sum_{i=1}^k \llbracket x_i \rrbracket + (2m - k)\llbracket \partial \rrbracket$
  has total mass $2m$ and lands in $\mathcal{A}_{2m}(\Omega^*)$; the concrete witness
  `erratum_B_embed_A_mass_and_non_isometry` also shows that the naive mass-$m$ map into
  $\mathcal{A}_m(\Omega^*)$ fails to be isometric.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_01280

open MeasureTheory
open scoped MeasureTheory

section PrivateHelpers

private lemma measurable_edist_of_separable {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Measurable fun z : X × X ↦ edist z.1 z.2 := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact measurable_edist

private lemma measure_add_dirac_image_ofMem {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (μ : Measure Ω) (c : ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    ((μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary :
        Measure (Metric.ShortcutSpace Ω))
      (Metric.ShortcutSpace.ofMem '' s)) = μ s := by
  let μ₀ : Measure (Metric.ShortcutSpace Ω) :=
    μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary
  change μ₀ (Metric.ShortcutSpace.ofMem '' s) = μ s
  have hemb := Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  have hm : MeasurableSet (Metric.ShortcutSpace.ofMem '' s) := hemb.measurableSet_image.mpr hs
  have hnot : Metric.ShortcutSpace.boundary ∉ Metric.ShortcutSpace.ofMem '' s := by
    rintro ⟨x, -, hx⟩; exact Metric.ShortcutSpace.ofMem_ne_boundary x hx
  rw [add_apply, Measure.map_apply hemb.measurable hm, hemb.injective.preimage_image,
    smul_apply, Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot, smul_eq_mul,
    mul_zero, add_zero]

private lemma lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih]

private lemma diracSum_padBoundary {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} {k m : ℕ} (hk : k ≤ m)
    (x : Fin k → Ω) :
    diracSum (fun i : Fin (2 * m) ↦
        if h : i.1 < k then Metric.ShortcutSpace.ofMem (x ⟨i.1, h⟩)
        else Metric.ShortcutSpace.boundary) =
      (diracSum x).map Metric.ShortcutSpace.ofMem +
        ((2 * m : ℝ≥0∞) - (diracSum x) Set.univ) •
          Measure.dirac Metric.ShortcutSpace.boundary := by
  classical
  have hkm : k ≤ 2 * m := hk.trans (Nat.le_mul_of_pos_left m zero_lt_two)
  rw [diracSum_def, map_diracSum x (Metric.ShortcutSpace.measurable_ofMem Ω), diracSum_def,
    diracSum_univ, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (2 * m) ↦ i.1 < k)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hkm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
  · have hconst :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.1 < k),
            Measure.dirac (if h : i.1 < k then Metric.ShortcutSpace.ofMem (x ⟨i.1, h⟩)
              else Metric.ShortcutSpace.boundary) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.1 < k),
            Measure.dirac (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have hcard_ge : (Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.1 < k)).card = 2 * m - k := by
      let emb : Fin (2 * m - k) ↪ Fin (2 * m) :=
        ⟨fun j ↦ ⟨k + j.1, by omega⟩,
          fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have heq : Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.1 < k) = Finset.univ.map emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨⟨i.1 - k, by omega⟩, Fin.ext (by change k + (i.1 - k) = i.1; omega)⟩,
          fun ⟨j, hj⟩ ↦ by have hval : k + j.1 = i.1 := congrArg Fin.val hj; omega⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsub : ((2 * m - k : ℕ) : ℝ≥0∞) = (2 * m : ℝ≥0∞) - (k : ℝ≥0∞) := by
      refine (ENNReal.add_left_inj (ENNReal.natCast_ne_top k)).mp ?_
      rw [← Nat.cast_add, Nat.sub_add_cancel hkm, Nat.cast_mul, Nat.cast_ofNat,
        tsub_add_cancel_of_le (by exact_mod_cast hkm)]
    rw [hconst, Finset.sum_const, hcard_ge]
    ext s _
    rw [smul_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, hsub]

end PrivateHelpers

section AtMostTuples

/-- The space $\mathcal{B}_m(\Omega)$ of unordered tuples of at most $m$ points in $\Omega$,
represented by their counting Dirac sums (including the empty zero tuple $k = 0$). -/
@[ext]
structure AtMostTuple (m : ℕ) {X : Type*} [MeasurableSpace X] (Ω : Set X) where
  /-- The underlying counting measure on `Ω`. -/
  toMeasure : Measure Ω
  /-- Representation as a Dirac sum of `k ≤ m` points in `Ω`. -/
  exists_diracSum : ∃ (k : ℕ) (_ : k ≤ m) (x : Fin k → Ω), toMeasure = diracSum x

namespace AtMostTuple

section Basic

variable {m : ℕ} {X : Type*} [MeasurableSpace X] {Ω : Set X}

/-- `AtMostTuple.toMeasure` is injective. -/
theorem toMeasure_injective :
    Function.Injective (toMeasure : AtMostTuple m Ω → Measure Ω) :=
  fun _ _ h ↦ AtMostTuple.ext h

/-- Construct an element of `AtMostTuple m Ω` from an ordered `k`-tuple with `k ≤ m`. -/
def ofTuple {k : ℕ} (hk : k ≤ m) (x : Fin k → Ω) : AtMostTuple m Ω :=
  ⟨diracSum x, k, hk, x, rfl⟩

/-- The underlying measure of `AtMostTuple.ofTuple hk x` is `diracSum x`. -/
@[simp]
theorem toMeasure_ofTuple {k : ℕ} (hk : k ≤ m) (x : Fin k → Ω) :
    (ofTuple hk x).toMeasure = diracSum x :=
  rfl

/-- Construct an element of `AtMostTuple m Ω` from an unordered `k`-tuple with `k ≤ m`. -/
def ofUnorderedTuple {k : ℕ} (hk : k ≤ m) (u : UnorderedTuple k Ω) : AtMostTuple m Ω :=
  ⟨u.toMeasure, k, hk, (UnorderedTuple.exists_ofTuple_eq u).choose, by
    rw [← UnorderedTuple.toMeasure_ofTuple, (UnorderedTuple.exists_ofTuple_eq u).choose_spec]⟩

/-- The underlying measure of `AtMostTuple.ofUnorderedTuple hk u` is `u.toMeasure`. -/
@[simp]
theorem toMeasure_ofUnorderedTuple {k : ℕ} (hk : k ≤ m) (u : UnorderedTuple k Ω) :
    (ofUnorderedTuple hk u).toMeasure = u.toMeasure :=
  rfl

/-- `ofUnorderedTuple` on an ordered representative coincides with `ofTuple`. -/
@[simp]
theorem ofUnorderedTuple_ofTuple {k : ℕ} (hk : k ≤ m) (x : Fin k → Ω) :
    ofUnorderedTuple hk (UnorderedTuple.ofTuple x) = ofTuple hk x :=
  AtMostTuple.ext (UnorderedTuple.toMeasure_ofTuple x)

instance instZero : Zero (AtMostTuple m Ω) :=
  ⟨ofTuple (Nat.zero_le m) Fin.elim0⟩

instance instInhabited : Inhabited (AtMostTuple m Ω) :=
  ⟨0⟩

/-- The underlying measure of `0 : AtMostTuple m Ω` is the zero measure. -/
@[simp]
theorem toMeasure_zero : (0 : AtMostTuple m Ω).toMeasure = 0 :=
  diracSum_zero Fin.elim0

/-- Every element of `AtMostTuple m Ω` has total mass at most `m`. -/
theorem toMeasure_univ_le (p : AtMostTuple m Ω) : p.toMeasure Set.univ ≤ (m : ℝ≥0∞) := by
  obtain ⟨k, hk, x, hx⟩ := p.exists_diracSum
  rw [hx, diracSum_univ]; exact_mod_cast hk

/-- Every element of `AtMostTuple m Ω` has finite underlying measure. -/
instance isFiniteMeasure_toMeasure (p : AtMostTuple m Ω) : IsFiniteMeasure p.toMeasure :=
  ⟨p.toMeasure_univ_le.trans_lt (ENNReal.natCast_lt_top m)⟩

end Basic

/-- Every element of `AtMostTuple m Ω` lies at finite `wbEDist Ω 2` distance from the zero measure
whenever `Ω` is open and `Ωᶜ` is nonempty. -/
theorem wbEDist_zero_ne_top {m : ℕ} {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (p : AtMostTuple m Ω) : wbEDist Ω 2 p.toMeasure 0 ≠ ∞ := by
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist_of_separable
  obtain ⟨k, -, x, hx⟩ := p.exists_diracSum
  obtain ⟨y₀, hy₀⟩ := hΩc
  let f : Ω → X × X := fun z ↦ (z.1, y₀)
  have hf : Measurable f := measurable_subtype_coe.prodMk measurable_const
  let γ : Measure (X × X) := p.toMeasure.map f
  have hγ : IsPartialCoupling Ω γ p.toMeasure 0 := by
    constructor
    · have hfst : γ.fst = p.toMeasure.map Subtype.val := by
        rw [Measure.fst, Measure.map_map measurable_fst hf]; rfl
      rw [hfst]; ext s hs
      rw [Measure.restrict_apply hs,
        Measure.map_apply measurable_subtype_coe (hs.inter hΩ.measurableSet),
        Measure.map_apply measurable_subtype_coe hs]
      congr 1; ext z; simp
    · have hsnd : γ.snd = p.toMeasure Set.univ • Measure.dirac y₀ := by
        rw [Measure.snd, Measure.map_map measurable_snd hf]
        exact Measure.map_const p.toMeasure y₀
      rw [hsnd]; ext s hs
      rw [Measure.restrict_apply hs, smul_apply,
        Measure.dirac_apply' y₀ (hs.inter hΩ.measurableSet),
        Set.indicator_of_notMem (fun h : y₀ ∈ s ∩ Ω ↦ hy₀ h.2), smul_eq_mul, mul_zero,
        Measure.map_zero, FunLike.coe_zero, Pi.zero_apply]
  refine ne_top_of_le_ne_top ?_ (wbEDist_le hγ 2)
  rw [← lt_top_iff_ne_top,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hd_X.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  rw [show γ = diracSum (f ∘ x) by rw [show γ = p.toMeasure.map f from rfl, hx, map_diracSum x hf],
    diracSum_def, lintegral_finset_sum_measure_aux]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  rw [lintegral_dirac' _ (hd_X.pow_const _)]
  exact (ENNReal.rpow_ne_top_of_nonneg zero_le_two (edist_ne_top _ _)).lt_top

/-- Coercion from `AtMostTuple m Ω` into `PartialTransportSpace 2 Ω` for open proper `Ω`. -/
def toPartialTransportSpace {m : ℕ} {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} [hΩ : Fact (IsOpen Ω)]
    [hΩc : Fact Ωᶜ.Nonempty] (p : AtMostTuple m Ω) : PartialTransportSpace 2 Ω :=
  ⟨p.toMeasure, p.wbEDist_zero_ne_top hΩ.out hΩc.out⟩

/-- The underlying measure of `AtMostTuple.toPartialTransportSpace p` is `p.toMeasure`. -/
@[simp]
theorem toMeasure_toPartialTransportSpace {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X}
    [Fact (IsOpen Ω)] [Fact Ωᶜ.Nonempty] (p : AtMostTuple m Ω) :
    p.toPartialTransportSpace.toMeasure = p.toMeasure :=
  rfl

end AtMostTuple

/-- Canonical map `AtMostTuple m Ω → UnorderedTuple (2 * m) (Metric.ShortcutSpace Ω)` sending a
tuple `∑_{i=1}^k δ_{x_i}` (`k ≤ m`) to `∑_{i=1}^k δ_{ofMem x_i} + (2m - k) δ_∂`. -/
def atMostTupleToShortcut (m : ℕ) {X : Type*} [MeasurableSpace X] {Ω : Set X}
    (p : AtMostTuple m Ω) : UnorderedTuple (2 * m) (Metric.ShortcutSpace Ω) :=
  let k := p.exists_diracSum.choose
  let x := p.exists_diracSum.choose_spec.choose_spec.choose
  UnorderedTuple.ofTuple fun i : Fin (2 * m) ↦
    if h : i.1 < k then Metric.ShortcutSpace.ofMem (x ⟨i.1, h⟩)
    else Metric.ShortcutSpace.boundary

/-- The counting measure of `atMostTupleToShortcut m p` is
`p.toMeasure.map ofMem + (2 * m - p.toMeasure Set.univ) • δ_∂`, independent of the chosen ordered
representative. -/
theorem toMeasure_atMostTupleToShortcut (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Ω : Set X} (p : AtMostTuple m Ω) :
    (atMostTupleToShortcut m p).toMeasure =
      p.toMeasure.map Metric.ShortcutSpace.ofMem +
        ((2 * m : ℝ≥0∞) - p.toMeasure Set.univ) •
          Measure.dirac Metric.ShortcutSpace.boundary := by
  have hk : p.exists_diracSum.choose ≤ m := p.exists_diracSum.choose_spec.choose
  have hx : p.toMeasure = diracSum p.exists_diracSum.choose_spec.choose_spec.choose :=
    p.exists_diracSum.choose_spec.choose_spec.choose_spec
  rw [atMostTupleToShortcut, UnorderedTuple.toMeasure_ofTuple]
  conv_rhs => rw [hx]
  exact diracSum_padBoundary hk _

/-- Explicit evaluation of `atMostTupleToShortcut m` on `AtMostTuple.ofTuple hk x`. -/
theorem atMostTupleToShortcut_ofTuple {m k : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] (hk : k ≤ m) (x : Fin k → Ω) :
    atMostTupleToShortcut m (AtMostTuple.ofTuple hk x) =
      UnorderedTuple.ofTuple fun i : Fin (2 * m) ↦
        if h : i.1 < k then Metric.ShortcutSpace.ofMem (x ⟨i.1, h⟩)
        else Metric.ShortcutSpace.boundary := by
  refine UnorderedTuple.toMeasure_injective ?_
  rw [toMeasure_atMostTupleToShortcut, AtMostTuple.toMeasure_ofTuple,
    UnorderedTuple.toMeasure_ofTuple, diracSum_padBoundary hk x]

/-- On an open proper subset `Ω` of a Borel metric space, `atMostTupleToShortcut m` is injective.
-/
theorem atMostTupleToShortcut_injective (m : ℕ) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] :
    Function.Injective (atMostTupleToShortcut (X := X) (Ω := Ω) m) := by
  intro p q h
  have hmeas := congrArg UnorderedTuple.toMeasure h
  rw [toMeasure_atMostTupleToShortcut, toMeasure_atMostTupleToShortcut] at hmeas
  ext s hs
  have h1 := measure_add_dirac_image_ofMem hΩ.out hΩc.out p.toMeasure
    ((2 * m : ℝ≥0∞) - p.toMeasure Set.univ) hs
  have h2 := measure_add_dirac_image_ofMem hΩ.out hΩc.out q.toMeasure
    ((2 * m : ℝ≥0∞) - q.toMeasure Set.univ) hs
  rw [← h1, hmeas, h2]

/-- **Extended-distance isometry for $\mathcal{B}_m(\Omega) \hookrightarrow
\mathcal{A}_{2m}(\Omega^*)$**: `wbEDist Ω 2 p.toMeasure q.toMeasure` equals
`edist (atMostTupleToShortcut m p) (atMostTupleToShortcut m q)`. -/
theorem wbEDist_eq_edist_atMostTupleToShortcut {m : ℕ} {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty] (p q : AtMostTuple m Ω) :
    wbEDist Ω 2 p.toMeasure q.toMeasure =
      edist (atMostTupleToShortcut m p) (atMostTupleToShortcut m q) := by
  rw [UnorderedTuple.edist_eq_wassersteinEDist]
  by_cases hm : m = 0
  · subst hm
    have hp0 : p.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using p.toMeasure_univ_le))
    have hq0 : q.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using q.toMeasure_univ_le))
    have hpq : atMostTupleToShortcut 0 p = atMostTupleToShortcut 0 q :=
      @Subsingleton.elim (UnorderedTuple 0 (Metric.ShortcutSpace Ω)) _
        (atMostTupleToShortcut 0 p) (atMostTupleToShortcut 0 q)
    rw [hp0, hq0, hpq, wbEDist_zero_zero, TauCeti.wassersteinEDist_self]
  · have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hm_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    have hle1 : ∀ r : AtMostTuple m Ω, ((m : ℝ≥0∞)⁻¹ • r.toMeasure) Set.univ ≤ 1 := fun r ↦ by
      rw [smul_apply, smul_eq_mul]
      exact (mul_le_mul_right r.toMeasure_univ_le _).trans_eq (ENNReal.inv_mul_cancel hm0 hm_top)
    have hscale : ∀ r : AtMostTuple m Ω,
        (atMostTupleToShortcut m r).toMeasure =
          (m : ℝ≥0∞) • iotaUnitBall ((m : ℝ≥0∞)⁻¹ • r.toMeasure) := fun r ↦ by
      rw [toMeasure_atMostTupleToShortcut, iotaUnitBall_def, smul_add,
        ← Measure.map_smul (m : ℝ≥0∞) (Metric.ShortcutSpace.measurable_ofMem Ω).aemeasurable,
        smul_smul, ENNReal.mul_inv_cancel hm0 hm_top, one_smul, smul_smul, smul_apply, smul_eq_mul,
        ENNReal.mul_sub (fun _ _ ↦ hm_top), ← mul_assoc, ENNReal.mul_inv_cancel hm0 hm_top,
        one_mul, mul_comm (m : ℝ≥0∞) 2]
    rw [hscale p, hscale q, TauCeti.wassersteinEDist_smul hm0 hm_top,
      ← wbEDist_eq_wassersteinEDist_iotaUnitBall hΩ.out hΩc.out (by norm_num) (hle1 p) (hle1 q),
      ← wbEDist_smul hm0 hm_top, smul_smul, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top,
      one_smul, one_smul]

section AtMostTupleMetric

variable {m : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
  [hΩ : Fact (IsOpen Ω)] [hΩc : Fact Ωᶜ.Nonempty]

/-- Canonical `PseudoMetricSpace` structure on `AtMostTuple m Ω` induced by `wbEDist Ω 2`, without
requiring completeness of `X`. -/
noncomputable instance AtMostTuple.instPseudoMetricSpace :
    PseudoMetricSpace (AtMostTuple m Ω) := by
  let pe : PseudoEMetricSpace (AtMostTuple m Ω) :=
    PseudoEMetricSpace.ofEDist (fun p q ↦ wbEDist Ω 2 p.toMeasure q.toMeasure)
      (fun p ↦ by rw [wbEDist_eq_edist_atMostTupleToShortcut, edist_self])
      (fun p q ↦ by
        rw [wbEDist_eq_edist_atMostTupleToShortcut, wbEDist_eq_edist_atMostTupleToShortcut,
          edist_comm])
      (fun p q r ↦ by
        rw [wbEDist_eq_edist_atMostTupleToShortcut, wbEDist_eq_edist_atMostTupleToShortcut,
          wbEDist_eq_edist_atMostTupleToShortcut]
        exact edist_triangle _ _ _)
  exact @PseudoEMetricSpace.toPseudoMetricSpace _ pe fun p q ↦ by
    change wbEDist Ω 2 p.toMeasure q.toMeasure ≠ ∞
    rw [wbEDist_eq_edist_atMostTupleToShortcut]
    exact _root_.edist_ne_top _ _

/-- The extended distance on `AtMostTuple m Ω` is `wbEDist Ω 2`. -/
@[simp]
theorem AtMostTuple.edist_def (p q : AtMostTuple m Ω) :
    edist p q = wbEDist Ω 2 p.toMeasure q.toMeasure :=
  rfl

/-- The real distance on `AtMostTuple m Ω` is `(wbEDist Ω 2 _ _).toReal`. -/
@[simp]
theorem AtMostTuple.dist_def (p q : AtMostTuple m Ω) :
    dist p q = (wbEDist Ω 2 p.toMeasure q.toMeasure).toReal :=
  rfl

/-- Canonical `MetricSpace` structure on `AtMostTuple m Ω` induced by `wbEDist Ω 2`. -/
noncomputable instance AtMostTuple.instMetricSpace : MetricSpace (AtMostTuple m Ω) where
  toPseudoMetricSpace := AtMostTuple.instPseudoMetricSpace
  eq_of_dist_eq_zero {p q} h := by
    have hed : edist (atMostTupleToShortcut m p) (atMostTupleToShortcut m q) = 0 := by
      rw [← wbEDist_eq_edist_atMostTupleToShortcut, ← AtMostTuple.edist_def, edist_dist, h,
        ENNReal.ofReal_zero]
    exact atMostTupleToShortcut_injective m (edist_eq_zero.mp hed)

/-- **Isometric embedding $\mathcal{B}_m(\Omega) \hookrightarrow \mathcal{A}_{2m}(\Omega^*)$**:
`atMostTupleToShortcut m` is an isometry for any separable Borel metric space `X` and open proper
subset `Ω ⊆ X`. -/
theorem isometry_atMostTupleToShortcut :
    Isometry (atMostTupleToShortcut (X := X) (Ω := Ω) m) :=
  fun p q ↦ (wbEDist_eq_edist_atMostTupleToShortcut p q).symm

/-- Distance preservation of `atMostTupleToShortcut m`. -/
theorem dist_atMostTupleToShortcut (p q : AtMostTuple m Ω) :
    dist (atMostTupleToShortcut m p) (atMostTupleToShortcut m q) = dist p q :=
  (isometry_atMostTupleToShortcut (X := X) (Ω := Ω) (m := m)).dist_eq p q

/-- `AtMostTuple.toPartialTransportSpace` is an isometry into `PartialTransportSpace 2 Ω`. -/
theorem AtMostTuple.isometry_toPartialTransportSpace [CompleteSpace X] :
    let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    Isometry (AtMostTuple.toPartialTransportSpace (m := m) (X := X) (Ω := Ω)) :=
  fun _ _ ↦ rfl

end AtMostTupleMetric

/-- **Erratum counterexample for the codomain of $\mathcal{B}_m(\Omega) \hookrightarrow
\mathcal{A}_{2m}(\Omega^*)$**: on $\Omega = (0, 10) \subset \mathbb{R}$ with $m = 1$, $x = 1$,
$y = 9$, the embedding sends $\delta_x$ to a measure of total mass $2 = 2m \ne 1$, the partial
transportation distance is $Wb_2(\delta_x, \delta_y) = \sqrt{2}$, whereas the naive mass-$1$ map
into $\mathcal{A}_1(\Omega^*)$ assigns distance $2 \ne \sqrt{2}$. -/
theorem erratum_B_embed_A_mass_and_non_isometry :
    let Ω : Set ℝ := Set.Ioo 0 10
    let _ : Fact (IsOpen Ω) := ⟨isOpen_Ioo⟩
    let _ : Fact Ωᶜ.Nonempty := ⟨⟨0, by simp [Ω]⟩⟩
    let x : Ω := ⟨1, by norm_num [Ω]⟩
    let y : Ω := ⟨9, by norm_num [Ω]⟩
    let p : AtMostTuple 1 Ω := AtMostTuple.ofTuple le_rfl ![x]
    let q : AtMostTuple 1 Ω := AtMostTuple.ofTuple le_rfl ![y]
    (atMostTupleToShortcut 1 p).toMeasure Set.univ = 2 ∧
      dist p q = Real.sqrt 2 ∧
      dist (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem x])
          (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem y]) = 2 ∧
      dist (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem x])
          (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem y]) ≠ dist p q := by
  intro Ω hΩ_fact hΩc_fact x y p q
  have hx_inf : Metric.infDist (1 : ℝ) Ωᶜ = 1 := by
    rw [Metric.infDist_Ioo_compl (by norm_num)]; norm_num
  have hy_inf : Metric.infDist (9 : ℝ) Ωᶜ = 1 := by
    rw [Metric.infDist_Ioo_compl (by norm_num)]; norm_num
  have hd_xy : dist (Metric.ShortcutSpace.ofMem x) (Metric.ShortcutSpace.ofMem y) = 2 := by
    rw [Metric.ShortcutSpace.dist_ofMem_ofMem]
    change min (dist (1 : ℝ) 9) (Metric.infDist (1 : ℝ) Ωᶜ + Metric.infDist (9 : ℝ) Ωᶜ) = 2
    rw [hx_inf, hy_inf, Real.dist_eq]; norm_num
  have hd_xb : dist (Metric.ShortcutSpace.ofMem x) Metric.ShortcutSpace.boundary = 1 := hx_inf
  have hd_by : dist Metric.ShortcutSpace.boundary (Metric.ShortcutSpace.ofMem y) = 1 := hy_inf
  have hmass : (atMostTupleToShortcut 1 p).toMeasure Set.univ = 2 := by
    rw [UnorderedTuple.toMeasure_univ]; norm_num
  have hp_img : atMostTupleToShortcut 1 p =
      UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem x, Metric.ShortcutSpace.boundary] := by
    rw [atMostTupleToShortcut_ofTuple]; congr 1; ext i; fin_cases i <;> simp
  have hq_img : atMostTupleToShortcut 1 q =
      UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem y, Metric.ShortcutSpace.boundary] := by
    rw [atMostTupleToShortcut_ofTuple]; congr 1; ext i; fin_cases i <;> simp
  have hdist_pq : dist p q = Real.sqrt 2 := by
    rw [← dist_atMostTupleToShortcut p q, hp_img, hq_img, UnorderedTuple.dist_ofTuple]
    congr 1
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ (Equiv.swap (0 : Fin 2) 1))).trans_eq
        (by rw [Fin.sum_univ_two]; simp [hd_xb, hd_by]; norm_num))
      (Finset.le_inf' _ _ fun σ _ ↦ ?_)
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rw [Fin.sum_univ_two]
    rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1 <;>
      simp_all <;> norm_num
  have hdist_naive :
      dist (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem x])
        (UnorderedTuple.ofTuple ![Metric.ShortcutSpace.ofMem y]) = 2 := by
    rw [UnorderedTuple.dist_ofTuple,
      show (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin 1) ↦
          ∑ i : Fin 1, dist (![Metric.ShortcutSpace.ofMem x] i)
            (![Metric.ShortcutSpace.ofMem y] (σ i)) ^ 2) = 2 ^ 2 from
        le_antisymm
          ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (by simp [hd_xy]))
          (Finset.le_inf' _ _ fun σ _ ↦ by rw [Subsingleton.elim σ 1]; simp [hd_xy]),
      Real.sqrt_sq zero_le_two]
  refine ⟨hmass, hdist_pq, hdist_naive, fun heq ↦ ?_⟩
  rw [hdist_pq, hdist_naive] at heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  norm_num at hsq

end AtMostTuples

end Papers.arxiv_2212_01280
