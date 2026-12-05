module

public import Papers.arxiv_2212_14123.LawvereExamples
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance

import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Monge
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Joint-Embedding Gromov-Wasserstein and Gromov-Monge Distances

Formalizes the joint isometric embedding distances `GW_p^{em}` and `GM_p^{em}`, equivalence with
Sturm's transportation distance and metric couplings via glued disjoint-union spaces, Lawvere
metric properties, and equality `GW_p^{em} = GM_p^{em}` on non-atomic Polish metric measure spaces
for `1 ≤ p < ∞` via Pratelli's theorem (`Theorem 4`).

## Main declarations

- `Papers.«arxiv-2212.14123».gwEmbedEDist`, `Papers.«arxiv-2212.14123».gmEmbedEDist`,
  `Papers.«arxiv-2212.14123».gwEmbedEDist_eq_sturmEDist`,
  `Papers.«arxiv-2212.14123».gmEmbedEDist_eq_iInf_isMetricCoupling`,
  `Papers.«arxiv-2212.14123».isLawvereMetric_gwEmbedEDist`,
  `Papers.«arxiv-2212.14123».isLawvereMetric_gmEmbedEDist`,
  `Papers.«arxiv-2212.14123».gwEmbedEDist_eq_gmEmbedEDist`.

## Source correspondence

- Sections (`\label{sec:gromovization}`, `\label{sec:em_GM}`):
  `\label{thm:gm_equals_gw_embedding}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Joint-Embedding Gromov-Wasserstein and Gromov-Monge Distances -/

/-- The **joint-embedding Gromov-Wasserstein `p`-distance** `GW_p^{em}(M, N)` between Polish metric
measure spaces `M` and `N`, defined as the infimum of `W_p((φ_M)_# μ_M, (φ_N)_# μ_N)` over all
isometric embeddings `φ_M : M → Z` and `φ_N : N → Z` into a common metric space `Z` equipped with
its Borel sigma-algebra. -/
def gwEmbedEDist (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : ℝ≥0∞ :=
  ⨅ (Z : Type (max u v)) (_ : MetricSpace Z)
    (φM : M → Z) (_ : Isometry φM) (φN : N → Z) (_ : Isometry φN),
    @TauCeti.wassersteinEDist Z (borel Z) _ p
      (@Measure.map M Z _ (borel Z) φM M.mu) (@Measure.map N Z _ (borel Z) φN N.mu)

theorem gwEmbedEDist_def (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gwEmbedEDist p M N = ⨅ (Z : Type (max u v)) (_ : MetricSpace Z)
      (φM : M → Z) (_ : Isometry φM) (φN : N → Z) (_ : Isometry φN),
      @TauCeti.wassersteinEDist Z (borel Z) _ p
        (@Measure.map M Z _ (borel Z) φM M.mu) (@Measure.map N Z _ (borel Z) φN N.mu) := rfl

/-- The **joint-embedding Gromov-Monge `p`-distance** `GM_p^{em}(M, N)` between Polish metric
measure spaces `M` and `N`, defined as the infimum of `M_p((φ_M)_# μ_M, (φ_N)_# μ_N)` over all
isometric embeddings `φ_M : M → Z` and `φ_N : N → Z` into a common metric space `Z` equipped with
its Borel sigma-algebra. -/
def gmEmbedEDist (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : ℝ≥0∞ :=
  ⨅ (Z : Type (max u v)) (_ : MetricSpace Z)
    (φM : M → Z) (_ : Isometry φM) (φN : N → Z) (_ : Isometry φN),
    @mongeEDist Z _ (borel Z) p
      (@Measure.map M Z _ (borel Z) φM M.mu) (@Measure.map N Z _ (borel Z) φN N.mu)

theorem gmEmbedEDist_def (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gmEmbedEDist p M N = ⨅ (Z : Type (max u v)) (_ : MetricSpace Z)
      (φM : M → Z) (_ : Isometry φM) (φN : N → Z) (_ : Isometry φN),
      @mongeEDist Z _ (borel Z) p
        (@Measure.map M Z _ (borel Z) φM M.mu) (@Measure.map N Z _ (borel Z) φN N.mu) := rfl

section EmbedBasic
variable {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}}

/-- Any pair of isometric embeddings into a common Borel metric space `Z` bounds `gwEmbedEDist`
from above by the Wasserstein distance between the pushforward measures. -/
theorem gwEmbedEDist_le_of_isometry (p : ℝ≥0∞) {Z : Type (max u v)} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {φM : M → Z} (hM : Isometry φM) {φN : N → Z}
    (hN : Isometry φN) :
    gwEmbedEDist p M N ≤ TauCeti.wassersteinEDist p (M.mu.map φM) (N.mu.map φN) := by
  obtain rfl : ‹MeasurableSpace Z› = borel Z := BorelSpace.measurable_eq
  exact iInf_le_of_le Z <| iInf_le_of_le ‹MetricSpace Z› <|
    iInf_le_of_le φM <| iInf_le_of_le hM <| iInf_le_of_le φN <| iInf_le _ hN

/-- Any pair of isometric embeddings into a common Borel metric space `Z` bounds `gmEmbedEDist`
from above by the Monge distance between the pushforward measures. -/
theorem gmEmbedEDist_le_of_isometry (p : ℝ≥0∞) {Z : Type (max u v)} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {φM : M → Z} (hM : Isometry φM) {φN : N → Z}
    (hN : Isometry φN) :
    gmEmbedEDist p M N ≤ mongeEDist p (M.mu.map φM) (N.mu.map φN) := by
  obtain rfl : ‹MeasurableSpace Z› = borel Z := BorelSpace.measurable_eq
  exact iInf_le_of_le Z <| iInf_le_of_le ‹MetricSpace Z› <|
    iInf_le_of_le φM <| iInf_le_of_le hM <| iInf_le_of_le φN <| iInf_le _ hN

/-- A lower bound valid for all isometric embeddings into every Borel metric space bounds
`gwEmbedEDist` from below. -/
theorem le_gwEmbedEDist {p a : ℝ≥0∞}
    (h : ∀ (Z : Type (max u v)) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      (φM : M → Z), Isometry φM → ∀ (φN : N → Z), Isometry φN →
        a ≤ TauCeti.wassersteinEDist p (M.mu.map φM) (N.mu.map φN)) :
    a ≤ gwEmbedEDist p M N :=
  le_iInf₂ fun Z mZ ↦ le_iInf₂ fun φM hM ↦ le_iInf₂ fun φN hN ↦ by
    let _ : MetricSpace Z := mZ; let _ : MeasurableSpace Z := borel Z
    have _ : BorelSpace Z := ⟨rfl⟩; exact h Z φM hM φN hN

/-- A lower bound valid for all isometric embeddings into every Borel metric space bounds
`gmEmbedEDist` from below. -/
theorem le_gmEmbedEDist {p a : ℝ≥0∞}
    (h : ∀ (Z : Type (max u v)) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      (φM : M → Z), Isometry φM → ∀ (φN : N → Z), Isometry φN →
        a ≤ mongeEDist p (M.mu.map φM) (N.mu.map φN)) :
    a ≤ gmEmbedEDist p M N :=
  le_iInf₂ fun Z mZ ↦ le_iInf₂ fun φM hM ↦ le_iInf₂ fun φN hN ↦ by
    let _ : MetricSpace Z := mZ; let _ : MeasurableSpace Z := borel Z
    have _ : BorelSpace Z := ⟨rfl⟩; exact h Z φM hM φN hN

/-- `GW_p^{em}(M, N) ≤ GM_p^{em}(M, N)` for all exponents `p` and Polish metric measure spaces. -/
theorem gwEmbedEDist_le_gmEmbedEDist (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : gwEmbedEDist p M N ≤ gmEmbedEDist p M N :=
  le_gmEmbedEDist fun _ _ _ _ _ hM _ hN ↦
    (gwEmbedEDist_le_of_isometry p hM hN).trans (wassersteinEDist_le_mongeEDist p _ _)

@[simp] theorem gmEmbedEDist_self (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u}) :
    gmEmbedEDist p M M = 0 := by
  refine nonpos_iff_eq_zero.mp
    ((gmEmbedEDist_le_of_isometry (Z := M) p isometry_id isometry_id).trans_eq ?_)
  rw [Measure.map_id, mongeEDist_eq_iInf_eLpNorm]
  exact nonpos_iff_eq_zero.mp ((iInf₂_le id (MeasurePreserving.id M.mu)).trans_eq (by simp))

@[simp] theorem gwEmbedEDist_self (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u}) :
    gwEmbedEDist p M M = 0 :=
  nonpos_iff_eq_zero.mp ((gwEmbedEDist_le_gmEmbedEDist p M M).trans_eq (gmEmbedEDist_self p M))

/-- Monotonicity of `gmEmbedEDist` in the exponent `p`. -/
theorem gmEmbedEDist_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : gmEmbedEDist p M N ≤ gmEmbedEDist q M N := by
  refine le_gmEmbedEDist fun _ _ _ _ _ hM _ hN ↦
    (gmEmbedEDist_le_of_isometry p hM hN).trans ?_
  rw [mongeEDist_def, mongeEDist_def]
  exact iInf₂_mono fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hpq

end EmbedBasic

/-! ### Glued Disjoint-Union Metric Space and Metric-Coupling Equivalences -/

/-- Every isometric embedding of a Polish metric space into an arbitrary Borel metric space has a
`G_δ` range and is therefore a `MeasurableEmbedding`. -/
private theorem measurableEmbedding_of_isometry_polish {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {φ : X → Z} (hφ : Isometry φ) : MeasurableEmbedding φ := by
  let e : X ≃ₜ Set.range φ := hφ.isometryEquivOnRange.toHomeomorph
  have _ : PolishSpace (Set.range φ) := e.symm.isClosedEmbedding.polishSpace
  have hrange : MeasurableSet (Set.range φ) :=
    (TauCeti.isGδ_of_isCompletelyMetrizableSpace (X := Z) isClosed_closure.isGδ).measurableSet
  exact (MeasurableEmbedding.subtype_coe hrange).comp e.toMeasurableEquiv.measurableEmbedding

/-- Disjoint union `M ⊕ N` carrying the genuine metric glued along a finite metric coupling `f`
with positive cross-distance padding `ε > 0`. -/
private def GluedSum {M : Type u} {N : Type v} [MetricSpace M] [MetricSpace N]
    {f : M → N → ℝ≥0∞} (_hf : TauCeti.IsMetricCoupling f) (_hfin : ∀ x y, f x y ≠ ⊤)
    {ε : ℝ} (_hε : 0 < ε) : Type (max u v) :=
  M ⊕ N

section GluedSum

variable {M : Type u} {N : Type v} [MetricSpace M] [MetricSpace N]
  {f : M → N → ℝ≥0∞} {hf : TauCeti.IsMetricCoupling f} {hfin : ∀ x y, f x y ≠ ⊤}
  {ε : ℝ} {hε : 0 < ε}

private def gluedInl (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ⊤) (hε : 0 < ε) :
    M → GluedSum hf hfin hε := Sum.inl

private def gluedInr (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ⊤) (hε : 0 < ε) :
    N → GluedSum hf hfin hε := Sum.inr

private def gluedElim {γ : Type*} (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ⊤)
    (hε : 0 < ε) (l : M → γ) (r : N → γ) : GluedSum hf hfin hε → γ := Sum.elim l r

private def gluedDist (f : M → N → ℝ≥0∞) (ε : ℝ) : GluedSum hf hfin hε → GluedSum hf hfin hε → ℝ
  | .inl x, .inl x' => dist x x'
  | .inl x, .inr y => (f x y).toReal + ε
  | .inr y, .inl x => (f x y).toReal + ε
  | .inr y, .inr y' => dist y y'

private instance : MetricSpace (GluedSum hf hfin hε) where
  dist := gluedDist f ε
  dist_self := by rintro (x | y) <;> simp [gluedDist]
  dist_comm := by rintro (x | y) (x' | y') <;> simp [gluedDist, dist_comm]
  dist_triangle := by
    rintro (x | y) (x' | y') (x'' | y'') <;> simp only [gluedDist]
    · exact dist_triangle x x' x''
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_ne_top x x', hfin x' y''⟩)
        (hf.le_edist_add_left x x' y'')
      rw [ENNReal.toReal_add (edist_ne_top x x') (hfin x' y''), ← dist_edist] at h; linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x y', hfin x'' y'⟩)
        (hf.edist_left_le x x'' y')
      rw [ENNReal.toReal_add (hfin x y') (hfin x'' y'), ← dist_edist] at h; linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x y', edist_ne_top y' y''⟩)
        (hf.le_add_edist_right x y'' y')
      rw [ENNReal.toReal_add (hfin x y') (edist_ne_top y' y''), ← dist_edist] at h; linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_ne_top x'' x', hfin x' y⟩)
        (hf.le_edist_add_left x'' x' y)
      rw [ENNReal.toReal_add (edist_ne_top x'' x') (hfin x' y), ← dist_edist, dist_comm x'' x'] at h
      linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x' y, hfin x' y''⟩)
        (hf.edist_right_le x' y y'')
      rw [ENNReal.toReal_add (hfin x' y) (hfin x' y''), ← dist_edist] at h; linarith
    · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x'' y', edist_ne_top y' y⟩)
        (hf.le_add_edist_right x'' y y')
      rw [ENNReal.toReal_add (hfin x'' y') (edist_ne_top y' y), ← dist_edist, dist_comm y' y] at h
      linarith
    · exact dist_triangle y y' y''
  eq_of_dist_eq_zero := by
    rintro (x | y) (x' | y') h <;> simp only [gluedDist] at h
    · exact congrArg Sum.inl (eq_of_dist_eq_zero h)
    · exfalso; linarith [ENNReal.toReal_nonneg (a := f x y')]
    · exfalso; linarith [ENNReal.toReal_nonneg (a := f x' y)]
    · exact congrArg Sum.inr (eq_of_dist_eq_zero h)

private instance : MeasurableSpace (GluedSum hf hfin hε) := borel (GluedSum hf hfin hε)
private instance : BorelSpace (GluedSum hf hfin hε) := ⟨rfl⟩

private theorem gluedSum_isometry_inl : Isometry (gluedInl hf hfin hε) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private theorem gluedSum_isometry_inr : Isometry (gluedInr hf hfin hε) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private theorem gluedSum_edist_inl_inr (x : M) (y : N) :
    edist (gluedInl hf hfin hε x) (gluedInr hf hfin hε y) = f x y + ENNReal.ofReal ε := by
  rw [edist_dist]
  change ENNReal.ofReal ((f x y).toReal + ε) = f x y + ENNReal.ofReal ε
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal (hfin x y)]

private theorem gluedSum_isOpenMap_inl : IsOpenMap (gluedInl hf hfin hε) := by
  intro U hU; rw [Metric.isOpen_iff] at hU ⊢
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := hU x hx
  refine ⟨min r ε, lt_min hr hε, fun z hz ↦ ?_⟩
  rcases z with x' | y
  · have hx' : dist x' x < r := lt_of_lt_of_le hz (min_le_left _ _)
    exact ⟨x', hball (Metric.mem_ball.mpr hx'), rfl⟩
  · exfalso
    have h1 : (f x y).toReal + ε < ε := lt_of_lt_of_le hz (min_le_right _ _)
    linarith [ENNReal.toReal_nonneg (a := f x y)]

private theorem gluedSum_isOpenMap_inr : IsOpenMap (gluedInr hf hfin hε) := by
  intro U hU; rw [Metric.isOpen_iff] at hU ⊢
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, hr, hball⟩ := hU y hy
  refine ⟨min r ε, lt_min hr hε, fun z hz ↦ ?_⟩
  rcases z with x | y'
  · exfalso
    have h1 : (f x y).toReal + ε < ε := lt_of_lt_of_le hz (min_le_right _ _)
    linarith [ENNReal.toReal_nonneg (a := f x y)]
  · have hy' : dist y' y < r := lt_of_lt_of_le hz (min_le_left _ _)
    exact ⟨y', hball (Metric.mem_ball.mpr hy'), rfl⟩

private theorem preimage_gluedElim {γ : Type*} (l : M → γ) (r : N → γ) (s : Set γ) :
    gluedElim hf hfin hε l r ⁻¹' s =
      gluedInl hf hfin hε '' (l ⁻¹' s) ∪ gluedInr hf hfin hε '' (r ⁻¹' s) := by
  refine Set.ext fun z ↦ ?_
  rcases z with x | y
  · exact ⟨fun hx ↦ Or.inl ⟨x, hx, rfl⟩, fun h ↦ h.elim
      (fun ⟨x', hx', heq⟩ ↦ Sum.inl.inj heq ▸ hx') (fun ⟨_, _, heq⟩ ↦ nomatch heq)⟩
  · exact ⟨fun hy ↦ Or.inr ⟨y, hy, rfl⟩, fun h ↦ h.elim
      (fun ⟨_, _, heq⟩ ↦ nomatch heq) (fun ⟨y', hy', heq⟩ ↦ Sum.inr.inj heq ▸ hy')⟩

/-- The glued metric topology on `GluedSum` coincides homeomorphically with `M ⊕ N`. -/
private def gluedSumHomeomorph (hf : TauCeti.IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ⊤)
    (hε : 0 < ε) : (M ⊕ N) ≃ₜ GluedSum hf hfin hε where
  toFun := Sum.elim (gluedInl hf hfin hε) (gluedInr hf hfin hε)
  invFun := gluedElim hf hfin hε Sum.inl Sum.inr
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by rintro (x | y) <;> rfl
  continuous_toFun := continuous_sum_dom.mpr
    ⟨gluedSum_isometry_inl.continuous, gluedSum_isometry_inr.continuous⟩
  continuous_invFun := continuous_def.mpr fun W hW ↦ by
    rw [isOpen_sum_iff] at hW; rw [preimage_gluedElim]
    exact (gluedSum_isOpenMap_inl _ hW.1).union (gluedSum_isOpenMap_inr _ hW.2)

private instance [SecondCountableTopology M] [SecondCountableTopology N] :
    SecondCountableTopology (GluedSum hf hfin hε) :=
  (gluedSumHomeomorph hf hfin hε).symm.isEmbedding.secondCountableTopology

private instance [PolishSpace M] [PolishSpace N] : PolishSpace (GluedSum hf hfin hε) :=
  (gluedSumHomeomorph hf hfin hε).symm.isClosedEmbedding.polishSpace

end GluedSum

/-- Measurability and measure-preservation of `gluedElim` on `GluedSum`. -/
private theorem gluedSum_measurePreserving_elim {M : PolishMetricMeasureSpace.{u}}
    {N : PolishMetricMeasureSpace.{v}} {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    (hfin : ∀ x y, f x y ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {φ : M → N}
    (hφ : MeasurePreserving φ M.mu N.mu) :
    MeasurePreserving
      (gluedElim hf hfin hε (gluedInr hf hfin hε ∘ φ) (gluedInr hf hfin hε))
      (M.mu.map (gluedInl hf hfin hε)) (N.mu.map (gluedInr hf hfin hε)) := by
  have hEmbM := measurableEmbedding_of_isometry_polish
    (gluedSum_isometry_inl (hf := hf) (hfin := hfin) (hε := hε))
  have hEmbN := measurableEmbedding_of_isometry_polish
    (gluedSum_isometry_inr (hf := hf) (hfin := hfin) (hε := hε))
  have hψ_meas : Measurable
      (gluedElim hf hfin hε (gluedInr hf hfin hε ∘ φ) (gluedInr hf hfin hε)) := fun s hs ↦ by
    rw [preimage_gluedElim]
    exact (hEmbM.measurableSet_image.mpr ((hEmbN.measurable.comp hφ.measurable) hs)).union
      (hEmbN.measurableSet_image.mpr (hEmbN.measurable hs))
  refine ⟨hψ_meas, ?_⟩
  rw [Measure.map_map hψ_meas hEmbM.measurable]
  change M.mu.map (gluedInr hf hfin hε ∘ φ) = N.mu.map (gluedInr hf hfin hε)
  rw [← Measure.map_map hEmbN.measurable hφ.measurable, hφ.map_eq]

/-- If `eLpNorm` of a metric coupling at `p ≠ 0` against a probability measure is finite, all cross
distances of `f` are finite. -/
private theorem isMetricCoupling_ne_top_of_eLpNorm_ne_top {M : Type u} {N : Type v}
    [MetricSpace M] [MetricSpace N] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {gM : α → M} {gN : α → N}
    (htop : eLpNorm (fun a ↦ f (gM a) (gN a)) p μ ≠ ⊤) :
    ∀ x y, f x y ≠ ⊤ := by
  have hex : ∃ x₀ y₀, f x₀ y₀ ≠ ⊤ := by
    by_contra! hall
    have hconst : (fun a : α ↦ f (gM a) (gN a)) = fun _ ↦ (⊤ : ℝ≥0∞) :=
      funext fun a ↦ hall (gM a) (gN a)
    rw [hconst, eLpNorm_const _ hp0 (fun h0 ↦ by simpa [h0] using measure_univ (μ := μ))] at htop
    simp at htop
  obtain ⟨x₀, y₀, hxy₀⟩ := hex
  exact fun x y ↦ hf.ne_top hxy₀ (edist_ne_top x x₀) (edist_ne_top y₀ y)

/-- Upper-bound helper for `(F + δ)` in `L^p(μ)` over a probability space at any exponent `p`. -/
private theorem le_eLpNorm_of_forall_add_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ≥0∞} (hF : Measurable F) {p a : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ eLpNorm (fun x ↦ F x + ENNReal.ofReal ε) p μ) :
    a ≤ eLpNorm F p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine (h 1 one_pos).trans_eq ?_
    have hm1 : Measurable (fun x ↦ F x + ENNReal.ofReal 1) := hF.add_const _
    rw [eLpNorm_exponent_zero hm1.aestronglyMeasurable,
      eLpNorm_exponent_zero hF.aestronglyMeasurable]
  by_cases hp1 : 1 ≤ p
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    calc a ≤ eLpNorm (fun x ↦ F x + ENNReal.ofReal (ε : ℝ)) p μ := h ε (NNReal.coe_pos.mpr hε)
      _ ≤ eLpNorm F p μ + eLpNorm (fun _ ↦ ENNReal.ofReal (ε : ℝ)) p μ :=
          eLpNorm_add_le (f := F) (g := fun _ ↦ ENNReal.ofReal (ε : ℝ)) hp1
      _ = eLpNorm F p μ + (ε : ℝ≥0∞) := by
          rw [eLpNorm_const _ hp0 (fun h0 ↦ by simpa [h0] using measure_univ (μ := μ))]
          simp [ENNReal.ofReal_coe_nnreal]
  · have hp_top : p ≠ ⊤ := fun ht ↦ hp1 (ht ▸ le_top)
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hr1 : p.toReal ≤ 1 := by
      have hlt : p < 1 := not_le.mp hp1
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hlt.le
    rw [← ENNReal.rpow_le_rpow_iff hr]
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let ε : ℝ := (η : ℝ) ^ (1 / p.toReal)
    have hε : 0 < ε := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hη) _
    have hm_add : Measurable (fun x ↦ F x + ENNReal.ofReal ε) := hF.add_const _
    calc a ^ p.toReal
        ≤ eLpNorm (fun x ↦ F x + ENNReal.ofReal ε) p μ ^ p.toReal :=
          ENNReal.rpow_le_rpow (h ε hε) hr.le
      _ = ∫⁻ x, (F x + ENNReal.ofReal ε) ^ p.toReal ∂μ :=
          TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hm_add.aemeasurable
      _ ≤ ∫⁻ x, (F x ^ p.toReal + ENNReal.ofReal ε ^ p.toReal) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.rpow_add_le_add_rpow (F x) _ hr.le hr1
      _ = (∫⁻ x, F x ^ p.toReal ∂μ) + ENNReal.ofReal ε ^ p.toReal := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ = eLpNorm F p μ ^ p.toReal + (η : ℝ≥0∞) := by
          rw [← TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top hF.aemeasurable,
            ENNReal.ofReal_rpow_of_pos hε]
          dsimp [ε]
          rw [← Real.rpow_mul (NNReal.coe_nonneg η), one_div_mul_cancel hr.ne', Real.rpow_one,
            ENNReal.ofReal_coe_nnreal]

private theorem gluedSum_wassersteinEDist_le {p : ℝ≥0∞} {M : PolishMetricMeasureSpace.{u}}
    {N : PolishMetricMeasureSpace.{v}} {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    (hfin : ∀ x y, f x y ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {π : Measure (M × N)}
    (hπ : TauCeti.IsCoupling π M.mu N.mu) :
    TauCeti.wassersteinEDist p (M.mu.map (gluedInl hf hfin hε))
      (N.mu.map (gluedInr hf hfin hε)) ≤
      eLpNorm (fun q : M × N ↦ f q.1 q.2 + ENNReal.ofReal ε) p π := by
  have hM := gluedSum_isometry_inl (hf := hf) (hfin := hfin) (hε := hε)
  have hN := gluedSum_isometry_inr (hf := hf) (hfin := hfin) (hε := hε)
  refine (TauCeti.wassersteinEDist_le
    (hπ.map hM.continuous.measurable hN.continuous.measurable) p).trans_eq ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
    (hM.continuous.measurable.prodMap hN.continuous.measurable).aemeasurable]
  exact eLpNorm_congr_ae (.of_forall fun ⟨x, y⟩ ↦ gluedSum_edist_inl_inr x y)

/-- Any metric coupling `f` and measure coupling `π` bound `gwEmbedEDist` from above. -/
theorem gwEmbedEDist_le_of_isMetricCoupling {p : ℝ≥0∞} {M : PolishMetricMeasureSpace.{u}}
    {N : PolishMetricMeasureSpace.{v}} {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {π : Measure (M × N)} (hπ : TauCeti.IsCoupling π M.mu N.mu) :
    gwEmbedEDist p M N ≤ eLpNorm (fun q : M × N ↦ f q.1 q.2) p π := by
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨x₀⟩ := M.nonempty; obtain ⟨y₀⟩ := N.nonempty
    have hg : TauCeti.IsMetricCoupling (fun x y ↦ edist x₀ x + edist y₀ y) :=
      TauCeti.isMetricCoupling_edist_add_edist x₀ y₀
    have hgfin : ∀ x y, edist x₀ x + edist y₀ y ≠ ⊤ := fun x y ↦
      ENNReal.add_ne_top.mpr ⟨edist_ne_top x₀ x, edist_ne_top y₀ y⟩
    have h0 : gwEmbedEDist 0 M N = 0 := nonpos_iff_eq_zero.mp <|
      (gwEmbedEDist_le_of_isometry 0 (gluedSum_isometry_inl (hf := hg) (hfin := hgfin)
          (hε := one_pos)) (gluedSum_isometry_inr (hf := hg) (hfin := hgfin)
          (hε := one_pos))).trans <|
        (gluedSum_wassersteinEDist_le hg hgfin one_pos hπ).trans_eq
          (eLpNorm_exponent_zero (hg.continuous.measurable.add_const _).aestronglyMeasurable)
    rw [h0]; exact bot_le
  by_cases htop : eLpNorm (fun q : M × N ↦ f q.1 q.2) p π = ⊤
  · rw [htop]; exact le_top
  have hfin := isMetricCoupling_ne_top_of_eLpNorm_ne_top hf hp0 htop
  exact le_eLpNorm_of_forall_add_ofReal hf.continuous.measurable fun _ hε ↦
    (gwEmbedEDist_le_of_isometry p gluedSum_isometry_inl gluedSum_isometry_inr).trans
      (gluedSum_wassersteinEDist_le hf hfin hε hπ)

/-- **Sturm's joint-embedding / metric-coupling equivalence**: the joint-embedding
Gromov-Wasserstein distance equals `TauCeti.sturmEDist` at all exponents `p`. -/
theorem gwEmbedEDist_eq_sturmEDist (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gwEmbedEDist p M N = TauCeti.sturmEDist p M.mu N.mu := by
  refine le_antisymm
    (TauCeti.le_sturmEDist fun _ hf _ hπ ↦ gwEmbedEDist_le_of_isMetricCoupling hf hπ)
    (le_gwEmbedEDist fun Z _ _ _ φM hM φN hN ↦ ?_)
  have hEmbM := measurableEmbedding_of_isometry_polish hM
  have hEmbN := measurableEmbedding_of_isometry_polish hN
  have hEmbMN := hEmbM.prodMap hEmbN
  refine TauCeti.le_wassersteinEDist fun πZ hπZ ↦ ?_
  have hnull : πZ (Set.range (Prod.map φM φN))ᶜ = 0 := by
    rw [Set.range_prodMap]
    have hsub : (Set.range φM ×ˢ Set.range φN)ᶜ ⊆
        (Set.range φM)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.range φN)ᶜ := fun ⟨_, _⟩ hz ↦ by
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hz
      exact hz.elim (fun h₁ ↦ Or.inl ⟨h₁, trivial⟩) (fun h₂ ↦ Or.inr ⟨trivial, h₂⟩)
    have hm1 : πZ ((Set.range φM)ᶜ ×ˢ Set.univ) = 0 := by
      rw [hπZ.measure_prod_univ hEmbM.measurableSet_range.compl,
        Measure.map_apply hEmbM.measurable hEmbM.measurableSet_range.compl]; simp
    have hm2 : πZ (Set.univ ×ˢ (Set.range φN)ᶜ) = 0 := by
      rw [hπZ.measure_univ_prod hEmbN.measurableSet_range.compl,
        Measure.map_apply hEmbN.measurable hEmbN.measurableSet_range.compl]; simp
    exact measure_mono_null hsub (measure_union_null hm1 hm2)
  let π : Measure (M × N) := πZ.comap (Prod.map φM φN)
  have hmap_eq : π.map (Prod.map φM φN) = πZ := by
    rw [hEmbMN.map_comap, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]
  have hπ : TauCeti.IsCoupling π M.mu N.mu := by
    refine ⟨hEmbM.map_injective ?_, hEmbN.map_injective ?_⟩
    · calc π.fst.map φM = π.map (φM ∘ Prod.fst) := Measure.map_map hEmbM.measurable measurable_fst
        _ = (π.map (Prod.map φM φN)).fst := (Measure.map_map measurable_fst hEmbMN.measurable).symm
        _ = M.mu.map φM := by rw [hmap_eq, hπZ.fst_eq]
    · calc π.snd.map φN = π.map (φN ∘ Prod.snd) := Measure.map_map hEmbN.measurable measurable_snd
        _ = (π.map (Prod.map φM φN)).snd := (Measure.map_map measurable_snd hEmbMN.measurable).symm
        _ = N.mu.map φN := by rw [hmap_eq, hπZ.snd_eq]
  calc TauCeti.sturmEDist p M.mu N.mu
      ≤ eLpNorm (fun q : M × N ↦ edist (φM q.1) (φN q.2)) p π :=
        TauCeti.sturmEDist_le (TauCeti.IsMetricCoupling.of_isometry hM hN) hπ p
    _ = eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p πZ := by
        rw [← hmap_eq, hEmbMN.eLpNorm_map_measure (g := fun z : Z × Z ↦ edist z.1 z.2)]; rfl

/-- Symmetry of `gwEmbedEDist`: `GW_p^{em}(M, N) = GW_p^{em}(N, M)`. -/
theorem gwEmbedEDist_comm (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : gwEmbedEDist p M N = gwEmbedEDist p N M := by
  rw [gwEmbedEDist_eq_sturmEDist, gwEmbedEDist_eq_sturmEDist, TauCeti.sturmEDist_comm]

/-- Monotonicity of `gwEmbedEDist` in the exponent `p`. -/
theorem gwEmbedEDist_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) : gwEmbedEDist p M N ≤ gwEmbedEDist q M N := by
  rw [gwEmbedEDist_eq_sturmEDist, gwEmbedEDist_eq_sturmEDist]
  exact TauCeti.sturmEDist_mono_exponent hpq M.mu N.mu

/-- Triangle inequality for `gwEmbedEDist` when `1 ≤ p`. -/
theorem gwEmbedEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) (P : PolishMetricMeasureSpace.{w}) :
    gwEmbedEDist p M P ≤ gwEmbedEDist p M N + gwEmbedEDist p N P := by
  rw [gwEmbedEDist_eq_sturmEDist, gwEmbedEDist_eq_sturmEDist, gwEmbedEDist_eq_sturmEDist]
  exact TauCeti.sturmEDist_triangle hp M.mu N.mu P.mu

/-- For `1 ≤ p`, `gwEmbedEDist p` defines a Lawvere metric on `PolishMetricMeasureSpace.{u}`. -/
theorem isLawvereMetric_gwEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsLawvereMetric (gwEmbedEDist p : PolishMetricMeasureSpace.{u} →
      PolishMetricMeasureSpace.{u} → ℝ≥0∞) :=
  ⟨gwEmbedEDist_self p, gwEmbedEDist_triangle hp⟩

/-- Any metric coupling `f` and measure-preserving map `φ : M → N` bound `gmEmbedEDist` from
above by `‖x ↦ f x (φ x)‖_{L^p(μ_M)}`. -/
theorem gmEmbedEDist_le_of_isMetricCoupling {p : ℝ≥0∞} {M : PolishMetricMeasureSpace.{u}}
    {N : PolishMetricMeasureSpace.{v}} {f : M → N → ℝ≥0∞} (hf : TauCeti.IsMetricCoupling f)
    {φ : M → N} (hφ : MeasurePreserving φ M.mu N.mu) :
    gmEmbedEDist p M N ≤ eLpNorm (fun x ↦ f x (φ x)) p M.mu := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨x₀⟩ := M.nonempty; obtain ⟨y₀⟩ := N.nonempty
    have hg : TauCeti.IsMetricCoupling (fun x y ↦ edist x₀ x + edist y₀ y) :=
      TauCeti.isMetricCoupling_edist_add_edist x₀ y₀
    have hgfin : ∀ x y, edist x₀ x + edist y₀ y ≠ ⊤ := fun x y ↦
      ENNReal.add_ne_top.mpr ⟨edist_ne_top x₀ x, edist_ne_top y₀ y⟩
    have h0 : gmEmbedEDist 0 M N = 0 := nonpos_iff_eq_zero.mp <|
      (gmEmbedEDist_le_of_isometry 0 (gluedSum_isometry_inl (hf := hg) (hfin := hgfin)
          (hε := one_pos)) (gluedSum_isometry_inr (hf := hg) (hfin := hgfin)
          (hε := one_pos))).trans <|
        (mongeEDist_le (gluedSum_measurePreserving_elim hg hgfin one_pos hφ)).trans_eq
          (eLpNorm_exponent_zero measurable_edist.aestronglyMeasurable)
    rw [h0]; exact bot_le
  by_cases htop : eLpNorm (fun x ↦ f x (φ x)) p M.mu = ⊤
  · rw [htop]; exact le_top
  have hfin := isMetricCoupling_ne_top_of_eLpNorm_ne_top hf hp0 htop
  have hmF : Measurable (fun x : M ↦ f x (φ x)) :=
    hf.continuous.measurable.comp (measurable_id.prodMk hφ.measurable)
  refine le_eLpNorm_of_forall_add_ofReal hmF fun ε hε ↦ ?_
  have hM := gluedSum_isometry_inl (hf := hf) (hfin := hfin) (hε := hε)
  have hN := gluedSum_isometry_inr (hf := hf) (hfin := hfin) (hε := hε)
  have hψ_mp := gluedSum_measurePreserving_elim hf hfin hε hφ
  let ψ := gluedElim hf hfin hε (gluedInr hf hfin hε ∘ φ) (gluedInr hf hfin hε)
  have hmZ : Measurable (fun z ↦ edist z (ψ z)) :=
    measurable_edist.comp (measurable_id.prodMk hψ_mp.measurable)
  calc gmEmbedEDist p M N
      ≤ eLpNorm (fun z ↦ edist z.1 z.2) p (TauCeti.graphPlan ψ (M.mu.map (gluedInl hf hfin hε))) :=
        (gmEmbedEDist_le_of_isometry p hM hN).trans (mongeEDist_le hψ_mp)
    _ = eLpNorm (fun x : M ↦ f x (φ x) + ENNReal.ofReal ε) p M.mu := by
        rw [eLpNorm_edist_graphPlan hψ_mp.measurable.aemeasurable p,
          eLpNorm_map_measure hmZ.aestronglyMeasurable hM.continuous.measurable.aemeasurable]
        exact eLpNorm_congr_ae (.of_forall fun x ↦ gluedSum_edist_inl_inr x (φ x))

/-- **Metric-coupling characterization of `gmEmbedEDist`**: `GM_p^{em}(M, N)` equals the infimum of
`‖x ↦ f x (φ x)‖_{L^p(μ_M)}` over all metric couplings `f` and measure-preserving maps
`φ : M → N`. -/
theorem gmEmbedEDist_eq_iInf_isMetricCoupling (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) :
    gmEmbedEDist p M N =
      ⨅ (f : M → N → ℝ≥0∞) (_ : TauCeti.IsMetricCoupling f)
        (φ : M → N) (_ : MeasurePreserving φ M.mu N.mu),
        eLpNorm (fun x ↦ f x (φ x)) p M.mu := by
  refine le_antisymm
    (le_iInf₂ fun _ hf ↦ le_iInf₂ fun _ hφ ↦ gmEmbedEDist_le_of_isMetricCoupling hf hφ)
    (le_gmEmbedEDist fun Z _ _ _ φM hM φN hN ↦ le_mongeEDist fun ψ hψ ↦ ?_)
  have hEmbM := measurableEmbedding_of_isometry_polish hM
  have hEmbN := measurableEmbedding_of_isometry_polish hN
  have hEmbMN := hEmbM.prodMap hEmbN
  let φ : M → N := hEmbN.invFun ∘ ψ ∘ φM
  have hφ_meas : Measurable φ :=
    hEmbN.measurable_invFun.comp (hψ.measurable.comp hEmbM.measurable)
  have hφ_mp : MeasurePreserving φ M.mu N.mu := by
    refine ⟨hφ_meas, hEmbN.map_injective ?_⟩
    rw [Measure.map_map hEmbN.measurable hφ_meas]
    have step1 : ((M.mu.map φM).map ψ).map (φN ∘ hEmbN.invFun) = M.mu.map (φN ∘ φ) := by
      rw [Measure.map_map (hEmbN.measurable.comp hEmbN.measurable_invFun) hψ.measurable,
        Measure.map_map ((hEmbN.measurable.comp hEmbN.measurable_invFun).comp hψ.measurable)
          hEmbM.measurable]; rfl
    rw [← step1, hψ.map_eq,
      Measure.map_map (hEmbN.measurable.comp hEmbN.measurable_invFun) hEmbN.measurable]
    congr 1; ext y; simp [hEmbN.leftInverse_invFun y]
  have hae_range : ∀ᵐ x ∂M.mu, ψ (φM x) ∈ Set.range φN := by
    rw [ae_iff]; change M.mu ((ψ ∘ φM) ⁻¹' (Set.range φN)ᶜ) = 0
    rw [← Measure.map_apply (hψ.measurable.comp hEmbM.measurable)
      hEmbN.measurableSet_range.compl,
      ← Measure.map_map hψ.measurable hEmbM.measurable, hψ.map_eq,
      Measure.map_apply hEmbN.measurable hEmbN.measurableSet_range.compl]; simp
  have hgraph_eq :
      TauCeti.graphPlan ψ (M.mu.map φM) = (TauCeti.graphPlan φ M.mu).map (Prod.map φM φN) := by
    rw [TauCeti.graphPlan_def, TauCeti.graphPlan_def,
      Measure.map_map (measurable_id'.prodMk hψ.measurable) hEmbM.measurable,
      Measure.map_map hEmbMN.measurable (measurable_id'.prodMk hφ_meas)]
    refine Measure.map_congr (hae_range.mono fun x ⟨y, hy⟩ ↦ ?_)
    simp only [Function.comp_apply, Prod.map_apply, φ, ← hy, hEmbN.leftInverse_invFun y]
  have hf : TauCeti.IsMetricCoupling (fun x y ↦ edist (φM x) (φN y)) :=
    TauCeti.IsMetricCoupling.of_isometry hM hN
  calc (⨅ (f : M → N → ℝ≥0∞) (_ : TauCeti.IsMetricCoupling f)
          (g : M → N) (_ : MeasurePreserving g M.mu N.mu),
          eLpNorm (fun x ↦ f x (g x)) p M.mu)
      ≤ eLpNorm (fun x ↦ edist (φM x) (φN (φ x))) p M.mu :=
        (iInf₂_le _ hf).trans (iInf₂_le φ hφ_mp)
    _ = eLpNorm (fun q : M × N ↦ edist (φM q.1) (φN q.2)) p (TauCeti.graphPlan φ M.mu) := by
        rw [TauCeti.graphPlan_def, eLpNorm_map_measure hf.continuous.aestronglyMeasurable
          (measurable_id'.prodMk hφ_meas).aemeasurable]; rfl
    _ = eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan ψ (M.mu.map φM)) := by
        rw [hgraph_eq, hEmbMN.eLpNorm_map_measure (g := fun z : Z × Z ↦ edist z.1 z.2)]; rfl

/-- Threshold characterization of `gmEmbedEDist` in terms of metric couplings and transport maps. -/
theorem gmEmbedEDist_lt_iff_exists_isMetricCoupling {p r : ℝ≥0∞}
    {M : PolishMetricMeasureSpace.{u}} {N : PolishMetricMeasureSpace.{v}} :
    gmEmbedEDist p M N < r ↔
      ∃ f : M → N → ℝ≥0∞, TauCeti.IsMetricCoupling f ∧
        ∃ φ : M → N, MeasurePreserving φ M.mu N.mu ∧
          eLpNorm (fun x ↦ f x (φ x)) p M.mu < r := by
  simp only [gmEmbedEDist_eq_iInf_isMetricCoupling, iInf_lt_iff, exists_prop]

/-- Triangle inequality for `gmEmbedEDist` when `1 ≤ p`. -/
theorem gmEmbedEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) (P : PolishMetricMeasureSpace.{w}) :
    gmEmbedEDist p M P ≤ gmEmbedEDist p M N + gmEmbedEDist p N P := by
  rw [gmEmbedEDist_eq_iInf_isMetricCoupling p M N, gmEmbedEDist_eq_iInf_isMetricCoupling p N P]
  refine ENNReal.le_iInf₂_add_iInf₂ fun f hf g hg ↦
    ENNReal.le_iInf₂_add_iInf₂ fun φ hφ ψ hψ ↦ ?_
  have hfg : TauCeti.IsMetricCoupling (fun x z ↦ ⨅ y, f x y + g y z) := hf.comp hg
  have hcomp : MeasurePreserving (ψ ∘ φ) M.mu P.mu := hψ.comp hφ
  have hm_fg : Measurable (fun x : M ↦ ⨅ y, f x y + g y (ψ (φ x))) :=
    hfg.continuous.measurable.comp (measurable_id.prodMk hcomp.measurable)
  have hm_g : Measurable (fun y : N ↦ g y (ψ y)) :=
    hg.continuous.measurable.comp (measurable_id.prodMk hψ.measurable)
  calc gmEmbedEDist p M P
      ≤ eLpNorm ((fun x ↦ f x (φ x)) + fun x ↦ g (φ x) (ψ (φ x))) p M.mu :=
        (gmEmbedEDist_le_of_isMetricCoupling hfg hcomp).trans <|
          eLpNorm_mono_eNorm hm_fg.aestronglyMeasurable fun x ↦ by
            simpa only [Pi.add_apply, Function.comp_apply, eNorm_eq_self] using
              iInf_le (fun y ↦ f x y + g y (ψ (φ x))) (φ x)
    _ ≤ eLpNorm (fun x ↦ f x (φ x)) p M.mu + eLpNorm (fun x ↦ g (φ x) (ψ (φ x))) p M.mu :=
        eLpNorm_add_le hp
    _ = eLpNorm (fun x ↦ f x (φ x)) p M.mu + eLpNorm (fun y ↦ g y (ψ y)) p N.mu := by
        congr 1; exact eLpNorm_comp_measurePreserving hm_g.aestronglyMeasurable hφ

/-- For `1 ≤ p`, `gmEmbedEDist p` defines a Lawvere metric (extended quasi-metric) on
`PolishMetricMeasureSpace.{u}`. -/
theorem isLawvereMetric_gmEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsLawvereMetric (gmEmbedEDist p : PolishMetricMeasureSpace.{u} →
      PolishMetricMeasureSpace.{u} → ℝ≥0∞) :=
  ⟨gmEmbedEDist_self p, gmEmbedEDist_triangle hp⟩

/-! ### Equality of Joint-Embedding GW and GM for Non-Atomic Spaces -/

/-- When the source Polish metric measure space `M` is non-atomic (`[NullSingletonClass M.mu]`) and
`1 ≤ p < ⊤`, the joint-embedding Gromov-Wasserstein and Gromov-Monge distances coincide:
`GW_p^{em}(M, N) = GM_p^{em}(M, N)`. In particular this holds whenever both `M` and `N` are
non-atomic. -/
theorem gwEmbedEDist_eq_gmEmbedEDist {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v})
    [NullSingletonClass M.mu] :
    gwEmbedEDist p M N = gmEmbedEDist p M N := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine le_antisymm (gwEmbedEDist_le_gmEmbedEDist p M N) ?_
  rw [gwEmbedEDist_eq_sturmEDist]
  refine TauCeti.le_sturmEDist fun f hf π hπ ↦ ?_
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  by_cases htop : eLpNorm (fun q : M × N ↦ f q.1 q.2) p π = ⊤
  · rw [htop]; exact le_top
  have hfin := isMetricCoupling_ne_top_of_eLpNorm_ne_top hf hp0 htop
  refine le_eLpNorm_of_forall_add_ofReal hf.continuous.measurable fun ε hε ↦ ?_
  have hM := gluedSum_isometry_inl (hf := hf) (hfin := hfin) (hε := hε)
  have hN := gluedSum_isometry_inr (hf := hf) (hfin := hfin) (hε := hε)
  let μZ := M.mu.map (gluedInl hf hfin hε)
  let νZ := N.mu.map (gluedInr hf hfin hε)
  have _ : NullSingletonClass μZ :=
    Measure.nullSingletonClass_map_of_injective hM.continuous.measurable hM.injective
  have hpratelli : mongeEDist p μZ νZ = TauCeti.wassersteinEDist p μZ νZ := by
    apply (ENNReal.orderIsoRpow p.toReal hr).injective
    simp only [ENNReal.orderIsoRpow_apply]
    rw [mongeEDist_rpow_eq_mongeCost hp0 hp_top μZ νZ,
      TauCeti.wassersteinEDist_rpow_eq_mongeCost hp0 hp_top]
  exact (gmEmbedEDist_le_of_isometry p hM hN).trans
    (hpratelli.trans_le (gluedSum_wassersteinEDist_le hf hfin hε hπ))

/-- On non-atomic Polish metric measure spaces at `1 ≤ p < ⊤`, `gmEmbedEDist` is symmetric. -/
theorem gmEmbedEDist_comm_of_nullSingleton {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v})
    [NullSingletonClass M.mu] [NullSingletonClass N.mu] :
    gmEmbedEDist p M N = gmEmbedEDist p N M := by
  rw [← gwEmbedEDist_eq_gmEmbedEDist hp hp_top M N, ← gwEmbedEDist_eq_gmEmbedEDist hp hp_top N M,
    gwEmbedEDist_comm]

end Papers.arxiv_2212_14123
