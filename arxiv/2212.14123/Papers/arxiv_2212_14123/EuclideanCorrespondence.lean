module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2212_14123.Embedding

import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Euclidean Metric Measure Spaces, `M_p^{iso}`, and Correspondence Extraction

Formalizes Euclidean metric measure spaces in $\mathbb{R}^n$, the isometry-invariant Monge
$p$-distance `isoMongeEDist`, Lawvere metric properties, set correspondences, the two-point
Euclidean counterexample refuting the unscaled Markov bound in `Lemma 4.4`, and the repaired
quantitative correspondence lemmas.

## Main declarations

- `Papers.«arxiv-2212.14123».EuclideanMetricMeasureSpace`,
  `Papers.«arxiv-2212.14123».isoMongeEDist`,
  `Papers.«arxiv-2212.14123».isoMongeEDist_eq_iInf_lintegral_rpow`,
  `Papers.«arxiv-2212.14123».isLawvereMetric_isoMongeEDist`.
- `Papers.«arxiv-2212.14123».IsCorrespondenceOn`, `Papers.«arxiv-2212.14123».correspondencesOn`,
  `Papers.«arxiv-2212.14123».IsCorrespondence`, `Papers.«arxiv-2212.14123».counterexampleEuclX`,
  `Papers.«arxiv-2212.14123».counterexampleEuclY`,
  `Papers.«arxiv-2212.14123».not_exists_unscaled_euclidean_lemma`,
  `Papers.«arxiv-2212.14123».exists_correspondence_of_gmEmbedEDist_lt`,
  `Papers.«arxiv-2212.14123».exists_correspondence_two_mul_of_gmEmbedEDist_lt`.

## Source correspondence

- Section (`\label{sec:GM_for_Euclidean_spaces}`): `EuclideanMetricMeasureSpace`, `isoMongeEDist`,
  and `\label{lem:euclidean_lemma}` (`\label{eqn:measure_condition}`, `\label{eqn:GH_condition}`).

## Formalization notes

In `\label{lem:euclidean_lemma}` (`\label{eqn:measure_condition}`), thresholding a transport map
$\phi$ at $\epsilon^{1/2} M / 2$ yields mass $\ge 1 - 2^p \epsilon^{p/2}$ with distortion
$\epsilon^{1/2} M$ (`exists_correspondence_of_gmEmbedEDist_lt`), while thresholding at
$\epsilon^{1/2} M$ yields mass $\ge 1 - \epsilon^{p/2}$ with distortion $2 \epsilon^{1/2} M$
(`exists_correspondence_two_mul_of_gmEmbedEDist_lt`). The simultaneous unscaled bounds fail on
`counterexampleEuclX` ($\{0, 1\}$) and `counterexampleEuclY` ($\{0, 1/5\}$) at $p = 2$,
$\epsilon = 11/25$ (`not_exists_unscaled_euclidean_lemma`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Euclidean Metric Measure Spaces -/

/-- A **Euclidean metric measure space** in $\mathbb{R}^n$ consists of a Polish subset
`set ⊆ EuclideanSpace ℝ (Fin n)` equipped with a fully supported Borel probability measure `mu`. -/
structure EuclideanMetricMeasureSpace (n : ℕ) : Type where
  /-- The underlying subset of `EuclideanSpace ℝ (Fin n)`. -/
  set : Set (EuclideanSpace ℝ (Fin n))
  /-- The subspace topology on `set` is Polish. -/
  [polishSpace : PolishSpace set]
  /-- The Borel probability measure on `↥set`. -/
  mu : Measure set
  /-- Total probability mass `1`. -/
  [isProbabilityMeasure : IsProbabilityMeasure mu]
  /-- Every nonempty open subset of `↥set` has positive `mu`-measure (full support). -/
  [isOpenPosMeasure : mu.IsOpenPosMeasure]

instance EuclideanMetricMeasureSpace.instPolishSpace {n : ℕ}
    (X : EuclideanMetricMeasureSpace n) : PolishSpace X.set := X.polishSpace

instance EuclideanMetricMeasureSpace.instIsProbabilityMeasure {n : ℕ}
    (X : EuclideanMetricMeasureSpace n) : IsProbabilityMeasure X.mu := X.isProbabilityMeasure

instance EuclideanMetricMeasureSpace.instIsOpenPosMeasure {n : ℕ}
    (X : EuclideanMetricMeasureSpace n) : X.mu.IsOpenPosMeasure := X.isOpenPosMeasure

/-- Coercion of a `EuclideanMetricMeasureSpace n` to its carrier subtype `↥X.set`. -/
instance (n : ℕ) : CoeSort (EuclideanMetricMeasureSpace n) Type := ⟨fun X ↦ ↥X.set⟩

namespace EuclideanMetricMeasureSpace

section Basic
variable {n : ℕ} (X : EuclideanMetricMeasureSpace n)
/-- View a `EuclideanMetricMeasureSpace n` as a `PolishMetricMeasureSpace.{0}` with the restricted
Euclidean metric. -/
@[coe, reducible]
def toPolishMetricMeasureSpace : PolishMetricMeasureSpace.{0} := { Carrier := X.set, mu := X.mu }
instance : CoeOut (EuclideanMetricMeasureSpace n) PolishMetricMeasureSpace.{0} :=
  ⟨toPolishMetricMeasureSpace⟩
@[simp] theorem toPolishMetricMeasureSpace_carrier :
    X.toPolishMetricMeasureSpace.Carrier = ↥X.set := rfl
@[simp] theorem toPolishMetricMeasureSpace_mu : X.toPolishMetricMeasureSpace.mu = X.mu := rfl
/-- Every Euclidean metric measure space is nonempty, since it carries a probability measure. -/
instance nonempty : Nonempty X := Measure.nonempty_of_neZero X.mu
theorem set_nonempty : X.set.Nonempty := let ⟨x⟩ := X.nonempty; ⟨x.1, x.2⟩
@[simp] theorem support_mu_eq_univ : X.mu.support = Set.univ := Measure.support_eq_univ
/-- Every Polish subset `X.set ⊆ ℝ^n` is a $G_\delta$ set and hence Borel measurable. -/
theorem measurableSet_set : MeasurableSet X.set :=
  (TauCeti.isGδ_iff_polishSpace.mpr X.polishSpace).measurableSet
/-- Extended metric diameter `Metric.ediam X.set` of a Euclidean metric measure space. -/
def ediam : ℝ≥0∞ := Metric.ediam X.set
theorem ediam_def : X.ediam = Metric.ediam X.set := rfl
/-- The extended diameter of `X.set` agrees with `Metric.ediam (Set.univ : Set X)`. -/
theorem ediam_eq_univ : X.ediam = Metric.ediam (Set.univ : Set X) := by
  rw [ediam_def, ← isometry_subtype_coe.ediam_image (Set.univ : Set X),
    Set.image_univ, Subtype.range_coe]
/-- Boundedness of the underlying subset `X.set ⊆ ℝ^n`. -/
def IsBounded : Prop := Bornology.IsBounded X.set
theorem isBounded_def : X.IsBounded = Bornology.IsBounded X.set := rfl
@[simp, grind =] theorem isBounded_iff : X.IsBounded ↔ Bornology.IsBounded X.set := Iff.rfl
/-- `X` is bounded iff `X.ediam ≠ ⊤`. -/
theorem isBounded_iff_ediam_ne_top : X.IsBounded ↔ X.ediam ≠ ⊤ :=
  Metric.isBounded_iff_ediam_ne_top
/-- `X` is bounded iff `(Set.univ : Set X)` is bounded in the subspace metric. -/
theorem isBounded_iff_univ : X.IsBounded ↔ Bornology.IsBounded (Set.univ : Set X) := by
  rw [isBounded_iff_ediam_ne_top, ediam_eq_univ, ← Metric.isBounded_iff_ediam_ne_top]
/-- The real diameter of `X.set` agrees with `Metric.diam (Set.univ : Set X)`. -/
theorem diam_set_eq_univ : Metric.diam X.set = Metric.diam (Set.univ : Set X) := by
  simp only [Metric.diam, ← X.ediam_def, X.ediam_eq_univ]
end Basic
section Constructors
variable {n : ℕ}
/-- Construct a `EuclideanMetricMeasureSpace n` from a closed subset of $\mathbb{R}^n$ with a
fully supported Borel probability measure. -/
@[reducible]
def ofIsClosed (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsClosed s) (μ : Measure s)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] : EuclideanMetricMeasureSpace n :=
  have _ : PolishSpace s := hs.polishSpace
  { set := s, mu := μ }
@[simp] theorem ofIsClosed_set (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsClosed s)
    (μ : Measure s) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    (ofIsClosed s hs μ).set = s := rfl
@[simp] theorem ofIsClosed_mu (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsClosed s)
    (μ : Measure s) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    (ofIsClosed s hs μ).mu = μ := rfl
/-- Construct a `EuclideanMetricMeasureSpace n` from an open subset of $\mathbb{R}^n$ with a
fully supported Borel probability measure. -/
@[reducible]
def ofIsOpen (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsOpen s) (μ : Measure s)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] : EuclideanMetricMeasureSpace n :=
  have _ : PolishSpace s := hs.polishSpace
  { set := s, mu := μ }
@[simp] theorem ofIsOpen_set (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsOpen s) (μ : Measure s)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] : (ofIsOpen s hs μ).set = s := rfl
@[simp] theorem ofIsOpen_mu (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsOpen s) (μ : Measure s)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] : (ofIsOpen s hs μ).mu = μ := rfl
/-- Construct a `EuclideanMetricMeasureSpace n` from a Polish subset of $\mathbb{R}^n$ and a Borel
probability measure with full topological support `μ.support = Set.univ`. -/
@[reducible]
def ofSupportEqUniv (s : Set (EuclideanSpace ℝ (Fin n))) [PolishSpace s] (μ : Measure s)
    [IsProbabilityMeasure μ] (hsupp : μ.support = Set.univ) : EuclideanMetricMeasureSpace n :=
  let _ : μ.IsOpenPosMeasure := isOpenPosMeasure_of_support_eq_univ hsupp
  { set := s, mu := μ }
@[simp] theorem ofSupportEqUniv_set (s : Set (EuclideanSpace ℝ (Fin n))) [PolishSpace s]
    (μ : Measure s) [IsProbabilityMeasure μ] (hsupp : μ.support = Set.univ) :
    (ofSupportEqUniv s μ hsupp).set = s := rfl
@[simp] theorem ofSupportEqUniv_mu (s : Set (EuclideanSpace ℝ (Fin n))) [PolishSpace s]
    (μ : Measure s) [IsProbabilityMeasure μ] (hsupp : μ.support = Set.univ) :
    (ofSupportEqUniv s μ hsupp).mu = μ := rfl

/-- Construct a `EuclideanMetricMeasureSpace n` from a nonempty `Finset (EuclideanSpace ℝ (Fin n))`
equipped with the uniform probability measure assigning mass `(S.card)⁻¹` to each point. -/
@[reducible]
def ofFinsetUniform (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    EuclideanMetricMeasureSpace n :=
  let s : Set (EuclideanSpace ℝ (Fin n)) := (S : Set (EuclideanSpace ℝ (Fin n)))
  have _ : PolishSpace s := S.finite_toSet.isClosed.polishSpace
  let attachSet : Finset s :=
    S.attach.map ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let μ : Measure s := Measure.uniformOfFinset attachSet
  have hmem_all : ∀ x : s, x ∈ attachSet := fun ⟨x, hx⟩ ↦
    Finset.mem_map.mpr ⟨⟨x, Finset.mem_coe.mp hx⟩, Finset.mem_attach _ _, rfl⟩
  have hcard : attachSet.card = S.card := (Finset.card_map _).trans S.card_attach
  have _ : IsProbabilityMeasure μ := ⟨by
    classical
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true_of_mem, implies_true, hcard]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
      (ENNReal.natCast_ne_top _)⟩
  have hxpos : ∀ x ∈ attachSet, μ {x} ≠ 0 := fun x hx ↦ by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem hx, hcard]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have _ : μ.IsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦
    ne_of_gt ((pos_iff_ne_zero.mpr (hxpos x (hmem_all x))).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr hx)))⟩
  { set := s, mu := μ }
@[simp] theorem ofFinsetUniform_set (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (ofFinsetUniform S hS).set = (S : Set (EuclideanSpace ℝ (Fin n))) := rfl
theorem ofFinsetUniform_mu_singleton (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty)
    (x : ofFinsetUniform S hS) : (ofFinsetUniform S hS).mu {x} = (S.card : ℝ≥0∞)⁻¹ := by
  change Measure.uniformOfFinset _ {x} = _
  have hx : x ∈ S.attach.map
      ⟨fun y ↦ ⟨y.1, Finset.mem_coe.mpr y.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ :=
    Finset.mem_map.mpr ⟨⟨x.1, Finset.mem_coe.mp x.2⟩, Finset.mem_attach _ _, rfl⟩
  rw [Measure.uniformOfFinset_apply_singleton_of_mem hx, Finset.card_map, S.card_attach]
theorem isBounded_ofFinsetUniform (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (ofFinsetUniform S hS).IsBounded := S.finite_toSet.isBounded
end Constructors
end EuclideanMetricMeasureSpace

/-! ### Isometry-Invariant Monge `p`-Distance -/

/-- The **isometry-invariant Monge `p`-distance** $\mathrm{M}_p^{\mathbb{R}^n, \mathrm{iso}}(X, Y)$
between Euclidean metric measure spaces $X$ and $Y$ in $\mathbb{R}^n$, defined as the infimum of
$\|x \mapsto \mathrm{edist}(T(x), \phi(x))\|_{L^p(\mu_X)}$ over all Euclidean isometries
$T \in E(n)$ and all measure-preserving transport maps $\phi : X \to Y$. -/
def isoMongeEDist (p : ℝ≥0∞) {n : ℕ} (X Y : EuclideanMetricMeasureSpace n) : ℝ≥0∞ :=
  ⨅ (T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (φ : X → Y) (_ : MeasurePreserving φ X.mu Y.mu),
    eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
      (φ x : EuclideanSpace ℝ (Fin n))) p X.mu

theorem isoMongeEDist_def (p : ℝ≥0∞) {n : ℕ} (X Y : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X Y =
      ⨅ (T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (φ : X → Y) (_ : MeasurePreserving φ X.mu Y.mu),
        eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
          (φ x : EuclideanSpace ℝ (Fin n))) p X.mu := rfl

section IsoMongeBasic
variable {n : ℕ} {X Y Z : EuclideanMetricMeasureSpace n}
theorem isoMongeEDist_le {p : ℝ≥0∞}
    (T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {φ : X → Y}
    (hφ : MeasurePreserving φ X.mu Y.mu) :
    isoMongeEDist p X Y ≤
      eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
        (φ x : EuclideanSpace ℝ (Fin n))) p X.mu :=
  (iInf_le _ T).trans (iInf₂_le φ hφ)
theorem le_isoMongeEDist {p a : ℝ≥0∞}
    (h : ∀ (T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (φ : X → Y),
      MeasurePreserving φ X.mu Y.mu →
      a ≤ eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
        (φ x : EuclideanSpace ℝ (Fin n))) p X.mu) :
    a ≤ isoMongeEDist p X Y := le_iInf fun T ↦ le_iInf₂ (h T)
theorem isoMongeEDist_lt_iff {p a : ℝ≥0∞} :
    isoMongeEDist p X Y < a ↔
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        ∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu ∧
          eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
            (φ x : EuclideanSpace ℝ (Fin n))) p X.mu < a := by
  simp only [isoMongeEDist_def, iInf_lt_iff, exists_prop]
@[simp] theorem isoMongeEDist_self (p : ℝ≥0∞) (X : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (isoMongeEDist_le (IsometryEquiv.refl _) (MeasurePreserving.id X.mu)).trans_eq <|
      eLpNorm_eq_zero_of_ae_zero (.of_forall fun x ↦ by
        change edist (x : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) = 0
        exact edist_self _)
theorem isoMongeEDist_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q)
    (X Y : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X Y ≤ isoMongeEDist q X Y :=
  le_isoMongeEDist fun T _ hφ ↦
    (isoMongeEDist_le T hφ).trans (eLpNorm_le_eLpNorm_of_exponent_le hpq)
/-- Triangle inequality for `isoMongeEDist` when `1 ≤ p`. -/
theorem isoMongeEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    (X Y Z : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X Z ≤ isoMongeEDist p X Y + isoMongeEDist p Y Z := by
  rw [isoMongeEDist_def p X Y, isoMongeEDist_def p Y Z]
  refine ENNReal.le_iInf_add_iInf fun T₁ T₂ ↦ ENNReal.le_iInf₂_add_iInf₂ fun φ₁ hφ₁ φ₂ hφ₂ ↦ ?_
  let T := T₁.trans T₂
  have hcomp : MeasurePreserving (φ₂ ∘ φ₁) X.mu Z.mu := hφ₂.comp hφ₁
  have hm_XZ : Measurable (fun x : X ↦
      edist (T (x : EuclideanSpace ℝ (Fin n))) (φ₂ (φ₁ x) : EuclideanSpace ℝ (Fin n))) :=
    measurable_edist.comp ((T.continuous.comp continuous_subtype_val).measurable.prodMk
      (measurable_subtype_coe.comp hcomp.measurable))
  have hm_YZ : Measurable (fun y : Y ↦
      edist (T₂ (y : EuclideanSpace ℝ (Fin n))) (φ₂ y : EuclideanSpace ℝ (Fin n))) :=
    measurable_edist.comp ((T₂.continuous.comp continuous_subtype_val).measurable.prodMk
      (measurable_subtype_coe.comp hφ₂.measurable))
  calc isoMongeEDist p X Z
      ≤ eLpNorm ((fun x : X ↦ edist (T₁ (x : EuclideanSpace ℝ (Fin n)))
            (φ₁ x : EuclideanSpace ℝ (Fin n))) +
          fun x : X ↦ edist (T₂ (φ₁ x : EuclideanSpace ℝ (Fin n)))
            (φ₂ (φ₁ x) : EuclideanSpace ℝ (Fin n))) p X.mu :=
        (isoMongeEDist_le T hcomp).trans <|
          eLpNorm_mono_eNorm hm_XZ.aestronglyMeasurable fun x ↦ by
            simpa only [Pi.add_apply, Function.comp_apply, eNorm_eq_self, T,
              IsometryEquiv.trans_apply, T₂.edist_eq] using
              edist_triangle (T₂ (T₁ (x : EuclideanSpace ℝ (Fin n))))
                (T₂ (φ₁ x : EuclideanSpace ℝ (Fin n))) (φ₂ (φ₁ x) : EuclideanSpace ℝ (Fin n))
    _ ≤ eLpNorm (fun x : X ↦ edist (T₁ (x : EuclideanSpace ℝ (Fin n)))
            (φ₁ x : EuclideanSpace ℝ (Fin n))) p X.mu +
          eLpNorm (fun x : X ↦ edist (T₂ (φ₁ x : EuclideanSpace ℝ (Fin n)))
            (φ₂ (φ₁ x) : EuclideanSpace ℝ (Fin n))) p X.mu := eLpNorm_add_le hp
    _ = eLpNorm (fun x : X ↦ edist (T₁ (x : EuclideanSpace ℝ (Fin n)))
            (φ₁ x : EuclideanSpace ℝ (Fin n))) p X.mu +
          eLpNorm (fun y : Y ↦ edist (T₂ (y : EuclideanSpace ℝ (Fin n)))
            (φ₂ y : EuclideanSpace ℝ (Fin n))) p Y.mu := by
        congr 1; exact eLpNorm_comp_measurePreserving hm_YZ.aestronglyMeasurable hφ₁
/-- For `1 ≤ p`, `isoMongeEDist p` defines a Lawvere metric on `EuclideanMetricMeasureSpace n`. -/
theorem isLawvereMetric_isoMongeEDist {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    IsLawvereMetric (fun X Y : EuclideanMetricMeasureSpace n ↦ isoMongeEDist p X Y) :=
  ⟨isoMongeEDist_self p, isoMongeEDist_triangle hp⟩
/-- For finite exponents `1 ≤ p < ⊤`, `isoMongeEDist p X Y` equals
`⨅ T ∈ E(n), (⨅ φ ∈ T(μ_X, μ_Y), ∫⁻ x, ‖T x - φ x‖^p dμ_X)^{1/p}`. -/
theorem isoMongeEDist_eq_iInf_lintegral_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (X Y : EuclideanMetricMeasureSpace n) :
    isoMongeEDist p X Y =
      ⨅ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        (⨅ (φ : X → Y) (_ : MeasurePreserving φ X.mu Y.mu),
          ∫⁻ x : X, ENNReal.ofReal
            (‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ^ p.toReal)
            ∂X.mu) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [isoMongeEDist_def]
  refine iInf_congr fun T ↦ ?_
  rw [← ENNReal.orderIsoRpow_apply (1 / p.toReal) (one_div_pos.mpr hr), OrderIso.map_iInf]
  refine iInf_congr fun φ ↦ ?_
  rw [OrderIso.map_iInf]
  refine iInf_congr fun hφ ↦ ?_
  rw [ENNReal.orderIsoRpow_apply]
  have hm : Measurable (fun x : X ↦
      edist (T (x : EuclideanSpace ℝ (Fin n))) (φ x : EuclideanSpace ℝ (Fin n))) :=
    measurable_edist.comp ((T.continuous.comp continuous_subtype_val).measurable.prodMk
      (measurable_subtype_coe.comp hφ.measurable))
  have hlint : ∫⁻ x : X, ENNReal.ofReal
      (‖T (x : EuclideanSpace ℝ (Fin n)) - (φ x : EuclideanSpace ℝ (Fin n))‖ ^ p.toReal) ∂X.mu =
      eLpNorm (fun x : X ↦ edist (T (x : EuclideanSpace ℝ (Fin n)))
        (φ x : EuclideanSpace ℝ (Fin n))) p X.mu ^ p.toReal := by
    rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hm.aemeasurable]
    exact lintegral_congr fun x ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  rw [hlint, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
end IsoMongeBasic

section Correspondences
variable {α β : Type*}
/-- A subset `R ⊆ α × β` is a **correspondence** between `A ⊆ α` and `B ⊆ β` if `R ⊆ A ×ˢ B` and
its coordinate projections equal `A` and `B`. -/
def IsCorrespondenceOn (A : Set α) (B : Set β) (R : Set (α × β)) : Prop :=
  R ⊆ A ×ˢ B ∧ Prod.fst '' R = A ∧ Prod.snd '' R = B
theorem isCorrespondenceOn_def (A : Set α) (B : Set β) (R : Set (α × β)) :
    IsCorrespondenceOn A B R = (R ⊆ A ×ˢ B ∧ Prod.fst '' R = A ∧ Prod.snd '' R = B) := rfl
/-- The collection `R(A, B)` of correspondences between `A ⊆ α` and `B ⊆ β`. -/
def correspondencesOn (A : Set α) (B : Set β) : Set (Set (α × β)) := {R | IsCorrespondenceOn A B R}
theorem correspondencesOn_def (A : Set α) (B : Set β) :
    correspondencesOn A B = {R | IsCorrespondenceOn A B R} := rfl
@[simp, grind =] theorem mem_correspondencesOn_iff {A : Set α} {B : Set β} {R : Set (α × β)} :
    R ∈ correspondencesOn A B ↔ IsCorrespondenceOn A B R := Iff.rfl
/-- Full-space correspondence `R ⊆ α × β` projecting surjectively onto `α` and `β`. -/
def IsCorrespondence (R : Set (α × β)) : Prop := IsCorrespondenceOn Set.univ Set.univ R
theorem isCorrespondence_def (R : Set (α × β)) :
    IsCorrespondence R = IsCorrespondenceOn Set.univ Set.univ R := rfl
@[simp, grind =] theorem isCorrespondence_iff {R : Set (α × β)} :
    IsCorrespondence R ↔ Prod.fst '' R = Set.univ ∧ Prod.snd '' R = Set.univ := by
  simp [IsCorrespondence, IsCorrespondenceOn]
/-- The restricted graph `{q | q.1 ∈ A ∧ q.2 = φ q.1}` is a correspondence between
`A` and `φ '' A`. -/
theorem isCorrespondenceOn_graph_image (φ : α → β) (A : Set α) :
    IsCorrespondenceOn A (φ '' A) {q : α × β | q.1 ∈ A ∧ q.2 = φ q.1} := by
  refine ⟨fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨hx, ⟨x, hx, hy.symm⟩⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨⟨x', _⟩, ⟨hx', _⟩, hxeq⟩ ↦ hxeq ▸ hx', fun hx ↦ ⟨(x, φ x), ⟨hx, rfl⟩, rfl⟩⟩
  · ext y
    exact ⟨fun ⟨⟨x, y'⟩, ⟨hx, hy'⟩, hyeq⟩ ↦ ⟨x, hx, hy'.symm.trans hyeq⟩,
      fun ⟨x, hx, hφx⟩ ↦ ⟨(x, y), ⟨hx, hφx.symm⟩, rfl⟩⟩
end Correspondences

/-! ### Two-Point Euclidean Counterexample to the Unscaled Correspondence Lemma -/

section UnscaledCounterexample

/-- Two-point Finset `{0, 1} ⊂ ℝ¹` for `counterexampleEuclX`. -/
def counterexampleFinsetX : Finset (EuclideanSpace ℝ (Fin 1)) :=
  Finset.cons 0 {EuclideanSpace.single 0 (1 : ℝ)}
    (Finset.notMem_singleton.mpr fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0)

/-- Two-point Finset `{0, 1/5} ⊂ ℝ¹` for `counterexampleEuclY`. -/
def counterexampleFinsetY : Finset (EuclideanSpace ℝ (Fin 1)) :=
  Finset.cons 0 {EuclideanSpace.single 0 (1 / 5 : ℝ)}
    (Finset.notMem_singleton.mpr fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at h0)

theorem counterexampleFinsetX_nonempty : counterexampleFinsetX.Nonempty :=
  ⟨0, by simp [counterexampleFinsetX]⟩
theorem counterexampleFinsetY_nonempty : counterexampleFinsetY.Nonempty :=
  ⟨0, by simp [counterexampleFinsetY]⟩

/-- Uniform two-point Euclidean metric measure space on `{0, 1} ⊂ ℝ¹` with distance `1` and weights
`(1/2, 1/2)`. -/
def counterexampleEuclX : EuclideanMetricMeasureSpace 1 :=
  EuclideanMetricMeasureSpace.ofFinsetUniform counterexampleFinsetX counterexampleFinsetX_nonempty

/-- Uniform two-point Euclidean metric measure space on `{0, 1/5} ⊂ ℝ¹` with distance `1/5` and
weights `(1/2, 1/2)`. -/
def counterexampleEuclY : EuclideanMetricMeasureSpace 1 :=
  EuclideanMetricMeasureSpace.ofFinsetUniform counterexampleFinsetY counterexampleFinsetY_nonempty

theorem isBounded_counterexampleEuclX : counterexampleEuclX.IsBounded :=
  EuclideanMetricMeasureSpace.isBounded_ofFinsetUniform counterexampleFinsetX
    counterexampleFinsetX_nonempty
theorem isBounded_counterexampleEuclY : counterexampleEuclY.IsBounded :=
  EuclideanMetricMeasureSpace.isBounded_ofFinsetUniform counterexampleFinsetY
    counterexampleFinsetY_nonempty

private theorem counterexampleEuclX_mu_singleton (x : counterexampleEuclX) :
    counterexampleEuclX.mu {x} = (2 : ℝ≥0∞)⁻¹ :=
  EuclideanMetricMeasureSpace.ofFinsetUniform_mu_singleton _ counterexampleFinsetX_nonempty x
private theorem counterexampleEuclY_mu_singleton (y : counterexampleEuclY) :
    counterexampleEuclY.mu {y} = (2 : ℝ≥0∞)⁻¹ :=
  EuclideanMetricMeasureSpace.ofFinsetUniform_mu_singleton _ counterexampleFinsetY_nonempty y
private theorem mem_counterexampleEuclX_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ counterexampleEuclX.set ↔ v = 0 ∨ v = EuclideanSpace.single 0 (1 : ℝ) := by
  simp [counterexampleEuclX, counterexampleFinsetX]
private theorem mem_counterexampleEuclY_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ counterexampleEuclY.set ↔ v = 0 ∨ v = EuclideanSpace.single 0 (1 / 5 : ℝ) := by
  simp [counterexampleEuclY, counterexampleFinsetY]
private theorem ne_zero_single_one :
    (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 (1 : ℝ) := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
private theorem ne_zero_single_fifth :
    (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 (1 / 5 : ℝ) := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at h0
private theorem dist_single_fin1 (a b : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single (0 : Fin 1) b) = |a - b| := by
  have hsub : EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b =
      EuclideanSpace.single (0 : Fin 1) (a - b) := by ext i; fin_cases i; simp
  rw [dist_eq_norm, hsub, PiLp.norm_single, Real.norm_eq_abs]
/-- `Metric.diam counterexampleEuclX.set = 1`. -/
theorem diam_counterexampleEuclX : Metric.diam counterexampleEuclX.set = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun u hu v hv ↦ ?_) ?_
  · rw [mem_counterexampleEuclX_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  · exact (by simp : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (1 : ℝ)) = 1) ▸
      Metric.dist_le_diam_of_mem isBounded_counterexampleEuclX
        (mem_counterexampleEuclX_iff.mpr (Or.inl rfl))
        (mem_counterexampleEuclX_iff.mpr (Or.inr rfl))
/-- `Metric.diam counterexampleEuclY.set = 1 / 5`. -/
theorem diam_counterexampleEuclY : Metric.diam counterexampleEuclY.set = 1 / 5 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun u hu v hv ↦ ?_) ?_
  · rw [mem_counterexampleEuclY_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  · exact (by simp : dist (0 : EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single 0 (1 / 5 : ℝ)) = 1 / 5) ▸
      Metric.dist_le_diam_of_mem isBounded_counterexampleEuclY
        (mem_counterexampleEuclY_iff.mpr (Or.inl rfl))
        (mem_counterexampleEuclY_iff.mpr (Or.inr rfl))
/-- The maximum diameter `max (diam counterexampleEuclX) (diam counterexampleEuclY)` equals `1`. -/
theorem max_diam_counterexampleEucl_eq_one :
    max (Metric.diam (Set.univ : Set counterexampleEuclX))
      (Metric.diam (Set.univ : Set counterexampleEuclY)) = 1 := by
  rw [← counterexampleEuclX.diam_set_eq_univ, ← counterexampleEuclY.diam_set_eq_univ,
    diam_counterexampleEuclX, diam_counterexampleEuclY]; norm_num
/-- Shifting `counterexampleEuclY` by `+ 2/5` in `ℝ¹` yields cross distance `2/5` at both points,
so `gmEmbedEDist p counterexampleEuclX counterexampleEuclY ≤ 2/5 < 11/25` for all `p`. -/
theorem gmEmbedEDist_counterexampleEucl_lt (p : ℝ≥0∞) :
    gmEmbedEDist p counterexampleEuclX counterexampleEuclY <
      ENNReal.ofReal ((11 / 25 : ℝ) * 1) := by
  classical
  let shift : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 / 5 : ℝ)
  have hf : TauCeti.IsMetricCoupling
      (fun (x : counterexampleEuclX) (y : counterexampleEuclY) ↦
        edist (x : EuclideanSpace ℝ (Fin 1)) ((y : EuclideanSpace ℝ (Fin 1)) + shift)) :=
    TauCeti.IsMetricCoupling.of_isometry isometry_subtype_coe
      ((IsometryEquiv.addRight shift).isometry.comp isometry_subtype_coe)
  let y₀ : counterexampleEuclY := ⟨0, mem_counterexampleEuclY_iff.mpr (Or.inl rfl)⟩
  let y₁ : counterexampleEuclY :=
    ⟨EuclideanSpace.single 0 (1 / 5 : ℝ), mem_counterexampleEuclY_iff.mpr (Or.inr rfl)⟩
  let φ : counterexampleEuclX → counterexampleEuclY :=
    fun x ↦ if (x : EuclideanSpace ℝ (Fin 1)) = 0 then y₀ else y₁
  have _ : Countable counterexampleEuclX := counterexampleFinsetX.finite_toSet.countable.to_subtype
  have _ : Countable counterexampleEuclY := counterexampleFinsetY.finite_toSet.countable.to_subtype
  have hφ_meas : Measurable φ := measurable_of_countable φ
  let x₀ : counterexampleEuclX := ⟨0, mem_counterexampleEuclX_iff.mpr (Or.inl rfl)⟩
  let x₁ : counterexampleEuclX :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), mem_counterexampleEuclX_iff.mpr (Or.inr rfl)⟩
  have hφ_mp : MeasurePreserving φ counterexampleEuclX.mu counterexampleEuclY.mu := by
    refine ⟨hφ_meas, Measure.ext_of_singleton fun y ↦ ?_⟩
    rw [Measure.map_apply hφ_meas (measurableSet_singleton y), counterexampleEuclY_mu_singleton]
    rcases (show y = y₀ ∨ y = y₁ from by
      rcases mem_counterexampleEuclY_iff.mp y.2 with hy0 | hy1
      · exact Or.inl (Subtype.ext hy0)
      · exact Or.inr (Subtype.ext hy1)) with rfl | rfl
    · have hpre : φ ⁻¹' {y₀} = {x₀} := by
        ext ⟨u, hu⟩
        have hyne : y₁ ≠ y₀ := fun h ↦ ne_zero_single_fifth (congrArg Subtype.val h).symm
        rcases mem_counterexampleEuclX_iff.mp hu with rfl | rfl <;>
          simp [φ, x₀, ne_zero_single_one.symm, hyne]
      rw [hpre, counterexampleEuclX_mu_singleton]
    · have hpre : φ ⁻¹' {y₁} = {x₁} := by
        ext ⟨u, hu⟩
        have hyne : y₀ ≠ y₁ := fun h ↦ ne_zero_single_fifth (congrArg Subtype.val h)
        rcases mem_counterexampleEuclX_iff.mp hu with rfl | rfl <;>
          simp [φ, x₁, ne_zero_single_one, ne_zero_single_one.symm, hyne]
      rw [hpre, counterexampleEuclX_mu_singleton]
  have hconst : ∀ x : counterexampleEuclX,
      edist (x : EuclideanSpace ℝ (Fin 1)) ((φ x : EuclideanSpace ℝ (Fin 1)) + shift) =
        ENNReal.ofReal (2 / 5 : ℝ) := fun ⟨u, hu⟩ ↦ by
    rcases mem_counterexampleEuclX_iff.mp hu with rfl | rfl
    · simp only [φ, ↓reduceIte, y₀, zero_add, edist_dist]; rw [dist_zero_left, PiLp.norm_single]
      norm_num
    · simp only [φ, ne_zero_single_one.symm, ↓reduceIte, y₁, edist_dist]
      have hadd : EuclideanSpace.single (0 : Fin 1) (1 / 5 : ℝ) + shift =
          EuclideanSpace.single 0 (3 / 5 : ℝ) := by ext i; fin_cases i; simp [shift]; ring
      rw [hadd, dist_single_fin1]; norm_num
  have hle : gmEmbedEDist p counterexampleEuclX counterexampleEuclY ≤
      ENNReal.ofReal (2 / 5 : ℝ) := by
    refine (gmEmbedEDist_le_of_isMetricCoupling hf hφ_mp).trans ?_
    simp_rw [hconst]
    refine (eLpNorm_le_of_ae_eNorm_bound measurable_const.aestronglyMeasurable
      (.of_forall fun _ ↦ le_rfl)).trans_eq ?_
    rw [measure_univ]; simp
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
/-- At `p = 2` and `ε = 11 / 25`,
`gmEmbedEDist 2 counterexampleEuclX counterexampleEuclY ≤ ENNReal.ofReal ((11 / 25 : ℝ) * 1)`. -/
theorem gmEmbedEDist_counterexampleEucl_le :
    gmEmbedEDist 2 counterexampleEuclX counterexampleEuclY ≤
      ENNReal.ofReal ((11 / 25 : ℝ) * 1) :=
  (gmEmbedEDist_counterexampleEucl_lt 2).le
/-- **Counterexample to the simultaneous unscaled mass and distortion bounds**:
although `counterexampleEuclX` and `counterexampleEuclY` are bounded Euclidean metric measure spaces
with `max diam = 1` and `gmEmbedEDist 2 ≤ (11 / 25) * 1`, there do not exist subsets `Xε`,
`Yε`, a correspondence `Rε ∈ correspondencesOn Xε Yε`, and a measure-preserving map `φ` satisfying
both the unscaled mass bound `1 - (11 / 25) ^ (2 / 2)` and the distortion bound
`(11 / 25) ^ (1 / 2) * 1`. -/
theorem not_exists_unscaled_euclidean_lemma :
    ¬ ∃ (Xε : Set counterexampleEuclX) (Yε : Set counterexampleEuclY)
        (Rε : Set (counterexampleEuclX × counterexampleEuclY))
        (φ : counterexampleEuclX → counterexampleEuclY),
        MeasurePreserving φ counterexampleEuclX.mu counterexampleEuclY.mu ∧
        Rε ∈ correspondencesOn Xε Yε ∧ φ '' Xε = Yε ∧
        ENNReal.ofReal (1 - (11 / 25 : ℝ) ^ ((2 : ℝ) / 2)) ≤
          min (counterexampleEuclX.mu Xε)
            (min (counterexampleEuclY.mu Yε)
              (TauCeti.graphPlan φ counterexampleEuclX.mu Rε)) ∧
        ∀ q₁ ∈ Rε, ∀ q₂ ∈ Rε,
          |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤ (11 / 25 : ℝ) ^ (1 / 2 : ℝ) * 1 := by
  rintro ⟨Xε, Yε, Rε, φ, -, hRε, -, hmass, hdist⟩
  have hmassX : ENNReal.ofReal (14 / 25 : ℝ) ≤ counterexampleEuclX.mu Xε := by
    have h14 : (1 - (11 / 25 : ℝ) ^ ((2 : ℝ) / 2)) = 14 / 25 := by norm_num
    exact (h14 ▸ hmass).trans (min_le_left _ _)
  let x₀ : counterexampleEuclX := ⟨0, mem_counterexampleEuclX_iff.mpr (Or.inl rfl)⟩
  let x₁ : counterexampleEuclX :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), mem_counterexampleEuclX_iff.mpr (Or.inr rfl)⟩
  have hsing : ∀ x : counterexampleEuclX, counterexampleEuclX.mu {x} = ENNReal.ofReal (1 / 2 : ℝ) :=
    fun x ↦ by rw [counterexampleEuclX_mu_singleton, ENNReal.ofReal_div_of_pos zero_lt_two]; simp
  have hx_cases : ∀ x : counterexampleEuclX, x = x₀ ∨ x = x₁ := fun ⟨u, hu⟩ ↦ by
    rcases mem_counterexampleEuclX_iff.mp hu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hx₀ : x₀ ∈ Xε := by
    by_contra hx₀
    have hsub : Xε ⊆ {x₁} := fun x hx ↦
      (hx_cases x).elim (fun h ↦ False.elim (hx₀ (h ▸ hx))) Set.mem_singleton_iff.mpr
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      (hmassX.trans ((measure_mono hsub).trans_eq (hsing x₁)))
    norm_num at hreal
  have hx₁ : x₁ ∈ Xε := by
    by_contra hx₁
    have hsub : Xε ⊆ {x₀} := fun x hx ↦
      (hx_cases x).elim Set.mem_singleton_iff.mpr (fun h ↦ False.elim (hx₁ (h ▸ hx)))
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      (hmassX.trans ((measure_mono hsub).trans_eq (hsing x₀)))
    norm_num at hreal
  obtain ⟨-, hfst_eq, -⟩ := hRε
  obtain ⟨q₀, hq₀, hq₀_fst⟩ : ∃ q ∈ Rε, q.1 = x₀ := by rw [← Set.mem_image, hfst_eq]; exact hx₀
  obtain ⟨q₁, hq₁, hq₁_fst⟩ : ∃ q ∈ Rε, q.1 = x₁ := by rw [← Set.mem_image, hfst_eq]; exact hx₁
  have hdX : dist q₀.1 q₁.1 = 1 := by rw [hq₀_fst, hq₁_fst, Subtype.dist_eq]; simp [x₀, x₁]
  have hdY : dist q₀.2 q₁.2 ≤ 1 / 5 :=
    (Subtype.dist_eq _ _).trans_le (diam_counterexampleEuclY ▸
      Metric.dist_le_diam_of_mem isBounded_counterexampleEuclY q₀.2.2 q₁.2.2)
  have h45 : (4 / 5 : ℝ) ≤ (11 / 25 : ℝ) ^ (1 / 2 : ℝ) := by
    have h := hdist q₀ hq₀ q₁ hq₁; rw [hdX, mul_one] at h; linarith [(abs_sub_le_iff.mp h).1]
  have hsq : ((4 / 5 : ℝ) ^ (2 : ℝ)) ≤ ((11 / 25 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h45 (by norm_num)
  rw [← Real.rpow_mul (by norm_num)] at hsq; norm_num at hsq
end UnscaledCounterexample

/-! ### Repaired Quantitative Correspondence Lemmas (`\label{lem:euclidean_lemma}`) -/

section EuclideanLemma

/-- Pointwise distortion bound for any metric coupling `f`. -/
private theorem edist_dist_le_isMetricCoupling_add {M : Type u} {N : Type v}
    [PseudoMetricSpace M] [PseudoMetricSpace N] {f : M → N → ℝ≥0∞}
    (hf : TauCeti.IsMetricCoupling f) (x x' : M) (y y' : N) :
    edist (dist x x') (dist y y') ≤ f x y + f x' y' := by
  by_cases hx : f x y = ⊤
  · simp [hx]
  by_cases hx' : f x' y' = ⊤
  · simp [hx']
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hx, edist_ne_top y y'⟩, hx'⟩)
    ((hf.edist_left_le x x' y').trans (add_le_add (hf.le_add_edist_right x y' y) le_rfl))
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hx, ENNReal.add_ne_top.mpr ⟨edist_ne_top x x', hx'⟩⟩)
    ((hf.edist_right_le x y y').trans (add_le_add le_rfl (hf.le_edist_add_left x x' y')))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hx, edist_ne_top y y'⟩) hx',
    ENNReal.toReal_add hx (edist_ne_top y y'), ← dist_edist, ← dist_edist] at h1
  rw [ENNReal.toReal_add hx (ENNReal.add_ne_top.mpr ⟨edist_ne_top x x', hx'⟩),
    ENNReal.toReal_add (edist_ne_top x x') hx', ← dist_edist, ← dist_edist] at h2
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hx',
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

/-- Unified parameterized correspondence extraction at cutoff `κ * ε ^ (1 / 2) * D` (`κ > 0`). -/
private theorem exists_correspondence_cutoff_aux
    {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}}
    (hM : Bornology.IsBounded (Set.univ : Set M))
    (hN : Bornology.IsBounded (Set.univ : Set N))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {ε D κ : ℝ} (hD₀ : 0 ≤ D) (hκ : 0 < κ)
    (hgm : gmEmbedEDist p M N < ENNReal.ofReal (ε * D)) :
    ∃ (Xε : Set M) (Yε : Set N) (Rε : Set (M × N)) (φ : M → N),
      MeasurableSet Xε ∧ MeasurableSet Rε ∧
      Bornology.IsBounded Xε ∧ Bornology.IsBounded Yε ∧
      MeasurePreserving φ M.mu N.mu ∧
      Rε ∈ correspondencesOn Xε Yε ∧ φ '' Xε = Yε ∧
      ENNReal.ofReal (1 - κ⁻¹ ^ p.toReal * ε ^ (p.toReal / 2)) ≤
        min (M.mu Xε) (min (N.mu Yε) (TauCeti.graphPlan φ M.mu Rε)) ∧
      ∀ q₁ ∈ Rε, ∀ q₂ ∈ Rε, |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤ 2 * κ * ε ^ (1 / 2 : ℝ) * D := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hεD_pos : 0 < ε * D := ENNReal.ofReal_pos.mp (zero_le.trans_lt hgm)
  have hD_pos : 0 < D := lt_of_le_of_ne hD₀ fun h0 ↦ by simp [← h0] at hεD_pos
  have hε_pos : 0 < ε := pos_of_mul_pos_left hεD_pos hD₀
  obtain ⟨f, hf, φ, hφ, hlt⟩ := gmEmbedEDist_lt_iff_exists_isMetricCoupling.mp hgm
  let c : ℝ := κ * ε ^ (1 / 2 : ℝ) * D
  have hc_pos : 0 < c := by positivity
  let Xε : Set M := {x : M | f x (φ x) ≤ ENNReal.ofReal c}
  let Yε : Set N := φ '' Xε
  let Rε : Set (M × N) := {q : M × N | q.1 ∈ Xε ∧ q.2 = φ q.1}
  have hm_fφ : Measurable (fun x : M ↦ f x (φ x)) :=
    hf.continuous.measurable.comp (measurable_id.prodMk hφ.measurable)
  have hXε_meas : MeasurableSet Xε := measurableSet_Iic.preimage hm_fφ
  have hRε_meas : MeasurableSet Rε :=
    (hXε_meas.preimage measurable_fst).inter (isClosed_diagonal.measurableSet.preimage
      (measurable_snd.prodMk (hφ.measurable.comp measurable_fst)))
  have hdist : ∀ q₁ ∈ Rε, ∀ q₂ ∈ Rε,
      |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤ 2 * κ * ε ^ (1 / 2 : ℝ) * D := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
    dsimp only at hx₁ hy₁ hx₂ hy₂; rw [hy₁, hy₂]
    have hed : edist (dist x₁ x₂) (dist (φ x₁) (φ x₂)) ≤ ENNReal.ofReal (2 * c) :=
      (edist_dist_le_isMetricCoupling_add hf x₁ x₂ (φ x₁) (φ x₂)).trans
        ((add_le_add hx₁ hx₂).trans_eq (by rw [two_mul, ENNReal.ofReal_add hc_pos.le hc_pos.le]))
    rw [edist_dist, Real.dist_eq] at hed
    simpa [c, mul_assoc] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hmarkov : ENNReal.ofReal (c ^ p.toReal) * M.mu Xεᶜ ≤
      ENNReal.ofReal ((ε * D) ^ p.toReal) := by
    have hsub : Xεᶜ ⊆ {x : M | ENNReal.ofReal (c ^ p.toReal) ≤ f x (φ x) ^ p.toReal} :=
      fun x hx ↦ Set.mem_ofPred.mpr ((ENNReal.ofReal_rpow_of_pos hc_pos).symm ▸
        ENNReal.rpow_le_rpow (not_le.mp hx).le hr.le)
    calc ENNReal.ofReal (c ^ p.toReal) * M.mu Xεᶜ
        ≤ ENNReal.ofReal (c ^ p.toReal) *
            M.mu {x : M | ENNReal.ofReal (c ^ p.toReal) ≤ f x (φ x) ^ p.toReal} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ x : M, f x (φ x) ^ p.toReal ∂M.mu :=
          mul_meas_ge_le_lintegral₀ (hm_fφ.pow_const p.toReal).aemeasurable _
      _ = eLpNorm (fun x ↦ f x (φ x)) p M.mu ^ p.toReal :=
          (TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hm_fφ.aemeasurable).symm
      _ ≤ ENNReal.ofReal (ε * D) ^ p.toReal := ENNReal.rpow_le_rpow hlt.le hr.le
      _ = ENNReal.ofReal ((ε * D) ^ p.toReal) := by rw [ENNReal.ofReal_rpow_of_pos hεD_pos]
  have hmc_le : (M.mu Xεᶜ).toReal ≤ κ⁻¹ ^ p.toReal * ε ^ (p.toReal / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top M.mu Xεᶜ),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)] at hmarkov
    have hmul_le := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hεD_pos.le _)).mp hmarkov
    have hquot : (ε * D) / c = κ⁻¹ * ε ^ (1 / 2 : ℝ) := by
      dsimp [c]
      have hε_half : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) = ε := by
        rw [← Real.rpow_add hε_pos]; norm_num
      field_simp [hκ.ne', hD_pos.ne', (Real.rpow_pos_of_pos hε_pos _).ne']; linarith [hε_half]
    calc (M.mu Xεᶜ).toReal ≤ (ε * D) ^ p.toReal / c ^ p.toReal :=
          (le_div_iff₀' (Real.rpow_pos_of_pos hc_pos _)).mpr hmul_le
      _ = ((ε * D) / c) ^ p.toReal := (Real.div_rpow hεD_pos.le hc_pos.le _).symm
      _ = κ⁻¹ ^ p.toReal * ε ^ (p.toReal / 2) := by
          rw [hquot, Real.mul_rpow (inv_nonneg.mpr hκ.le) (Real.rpow_nonneg hε_pos.le _),
            ← Real.rpow_mul hε_pos.le, one_div_mul_eq_div]
  have hXε_mass : ENNReal.ofReal (1 - κ⁻¹ ^ p.toReal * ε ^ (p.toReal / 2)) ≤ M.mu Xε := by
    have hsum := congrArg ENNReal.toReal (by rw [measure_add_measure_compl hXε_meas, measure_univ] :
      M.mu Xε + M.mu Xεᶜ = 1)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsum
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
      ((congrArg ENNReal.ofReal (by linarith : 1 - (M.mu Xεᶜ).toReal = (M.mu Xε).toReal)).trans
        (ENNReal.ofReal_toReal (measure_ne_top _ _)))
  have hYε_mass : M.mu Xε ≤ N.mu Yε :=
    (measure_mono (Set.subset_preimage_image φ Xε)).trans
      (hφ.map_eq ▸ Measure.le_map_apply hφ.aemeasurable Yε)
  have hRε_mass : TauCeti.graphPlan φ M.mu Rε = M.mu Xε := by
    rw [TauCeti.graphPlan_apply hφ.aemeasurable hRε_meas]; congr 1; ext x; simp [Rε]
  exact ⟨Xε, Yε, Rε, φ, hXε_meas, hRε_meas, hM.subset (Set.subset_univ _),
    hN.subset (Set.subset_univ _), hφ, isCorrespondenceOn_graph_image φ Xε, rfl,
    le_min hXε_mass (le_min (hXε_mass.trans hYε_mass) (hRε_mass ▸ hXε_mass)), hdist⟩

/-- **Quantitative correspondence extraction (unscaled distortion form)**:
for bounded Polish metric measure spaces `M` and `N` with `D = max (diam M) (diam N)` and
`1 ≤ p < ⊤`, if `gmEmbedEDist p M N < ENNReal.ofReal (ε * D)`, then thresholding at
`ε ^ (1 / 2) * D / 2` yields measurable `Xε ⊆ M`, `Yε = φ '' Xε ⊆ N`, a measurable correspondence
`Rε ∈ correspondencesOn Xε Yε`, and a measure-preserving map `φ : M → N` with mass at least
`1 - 2 ^ p.toReal * ε ^ (p.toReal / 2)` and pairwise distance distortion at most
`ε ^ (1 / 2) * D`. -/
theorem exists_correspondence_of_gmEmbedEDist_lt
    {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}}
    (hM : Bornology.IsBounded (Set.univ : Set M))
    (hN : Bornology.IsBounded (Set.univ : Set N))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {ε : ℝ}
    (hgm : gmEmbedEDist p M N <
      ENNReal.ofReal (ε * max (Metric.diam (Set.univ : Set M)) (Metric.diam (Set.univ : Set N)))) :
    ∃ (Xε : Set M) (Yε : Set N) (Rε : Set (M × N)) (φ : M → N),
      MeasurableSet Xε ∧ MeasurableSet Rε ∧
      Bornology.IsBounded Xε ∧ Bornology.IsBounded Yε ∧
      MeasurePreserving φ M.mu N.mu ∧
      Rε ∈ correspondencesOn Xε Yε ∧ φ '' Xε = Yε ∧
      ENNReal.ofReal (1 - (2 : ℝ) ^ p.toReal * ε ^ (p.toReal / 2)) ≤
        min (M.mu Xε) (min (N.mu Yε) (TauCeti.graphPlan φ M.mu Rε)) ∧
      ∀ q₁ ∈ Rε, ∀ q₂ ∈ Rε, |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤
        ε ^ (1 / 2 : ℝ) *
          max (Metric.diam (Set.univ : Set M)) (Metric.diam (Set.univ : Set N)) := by
  have hc : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  simpa only [inv_div, div_one, hc, one_mul] using
    exists_correspondence_cutoff_aux hM hN hp hp_top
      (le_max_of_le_left Metric.diam_nonneg) (by norm_num : (0 : ℝ) < 1 / 2) hgm

/-- **Quantitative correspondence extraction (unscaled mass form)**:
for bounded Polish metric measure spaces `M` and `N` with `D = max (diam M) (diam N)` and
`1 ≤ p < ⊤`, if `gmEmbedEDist p M N < ENNReal.ofReal (ε * D)`, then thresholding at
`ε ^ (1 / 2) * D` yields measurable `Xε ⊆ M`, `Yε = φ '' Xε ⊆ N`, a measurable correspondence
`Rε ∈ correspondencesOn Xε Yε`, and a measure-preserving map `φ : M → N` with mass at least
`1 - ε ^ (p.toReal / 2)` and pairwise distance distortion at most `2 * ε ^ (1 / 2) * D`. -/
theorem exists_correspondence_two_mul_of_gmEmbedEDist_lt
    {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}}
    (hM : Bornology.IsBounded (Set.univ : Set M))
    (hN : Bornology.IsBounded (Set.univ : Set N))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {ε : ℝ}
    (hgm : gmEmbedEDist p M N <
      ENNReal.ofReal (ε * max (Metric.diam (Set.univ : Set M)) (Metric.diam (Set.univ : Set N)))) :
    ∃ (Xε : Set M) (Yε : Set N) (Rε : Set (M × N)) (φ : M → N),
      MeasurableSet Xε ∧ MeasurableSet Rε ∧
      Bornology.IsBounded Xε ∧ Bornology.IsBounded Yε ∧
      MeasurePreserving φ M.mu N.mu ∧
      Rε ∈ correspondencesOn Xε Yε ∧ φ '' Xε = Yε ∧
      ENNReal.ofReal (1 - ε ^ (p.toReal / 2)) ≤
        min (M.mu Xε) (min (N.mu Yε) (TauCeti.graphPlan φ M.mu Rε)) ∧
      ∀ q₁ ∈ Rε, ∀ q₂ ∈ Rε, |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤
        2 * ε ^ (1 / 2 : ℝ) *
          max (Metric.diam (Set.univ : Set M)) (Metric.diam (Set.univ : Set N)) := by
  simpa only [inv_one, Real.one_rpow, one_mul, mul_one] using
    exists_correspondence_cutoff_aux hM hN hp hp_top
      (le_max_of_le_left Metric.diam_nonneg) one_pos hgm

end EuclideanLemma

end Papers.arxiv_2212_14123
