module

public import Papers.arxiv_2212_14123.Defs
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Size

import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Zero

/-!
# Gromov-Wasserstein and Gromov-Monge Distances and `p`-Size

Formalizes $p$-distortion of couplings and maps, Gromov-Wasserstein (`gwEDist`) and Gromov-Monge
(`gmEDist`) extended distances, $p$-size (`netSize`, `HasFiniteSize`), optimal coupling attainment,
and invariance under strong isomorphism.

## Main declarations

- `Papers.«arxiv-2212.14123».couplingDistortion`, `Papers.«arxiv-2212.14123».mapDistortion`,
  `Papers.«arxiv-2212.14123».gwEDist`, `Papers.«arxiv-2212.14123».gmEDist`,
  `Papers.«arxiv-2212.14123».gwEDist_le_gmEDist`,
  `Papers.«arxiv-2212.14123».exists_isCoupling_couplingDistortion_eq_gwEDist`.
- `Papers.«arxiv-2212.14123».netSize`, `Papers.«arxiv-2212.14123».HasFiniteSize`,
  `Papers.«arxiv-2212.14123».gwEDist_point_right`, `Papers.«arxiv-2212.14123».gmEDist_point_right`.

## Source correspondence

- Section (`\label{sec:gromov_monge_distances}`): `\label{def:distortion}`,
  `\label{rmk:dgw_dgm_inequality}`, `\label{rmk:optimal_couplings}`, `\label{rem:p-size}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Distortion, Gromov-Wasserstein & Gromov-Monge Distances, and `p`-Size -/

section NetworkDistances
variable {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} {Z : MeasureNetwork.{w}}

/-- The **`p`-distortion** `dis_p(π)` of a coupling `π` between measure networks `X` and `Y`. -/
def couplingDistortion (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (X × Y)) : ℝ≥0∞ := TauCeti.gromovWassersteinDistortion p X.omega Y.omega π

theorem couplingDistortion_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v})
    (π : Measure (X × Y)) :
    couplingDistortion p X Y π = TauCeti.gromovWassersteinDistortion p X.omega Y.omega π := rfl

/-- Integral formula for `dis_p(π)^p` when `0 < p < ⊤` (in particular `1 ≤ p < ⊤`). -/
theorem couplingDistortion_rpow_eq_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu) :
    couplingDistortion p X Y π ^ p.toReal =
      ∫⁻ q : (X × Y) × (X × Y),
        edist (X.omega (q.1.1, q.2.1)) (Y.omega (q.1.2, q.2.2)) ^ p.toReal ∂(π.prod π) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  rw [couplingDistortion_def, TauCeti.gromovWassersteinDistortion_def,
    TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp
      (hπ.aestronglyMeasurable_edist X.aestronglyMeasurable_omega
        Y.aestronglyMeasurable_omega).aemeasurable]

/-- Support-supremum formula for `dis_∞(π)` when `X.omega` and `Y.omega` are continuous. -/
theorem couplingDistortion_top_eq_iSup_support_of_continuous (hX : Continuous X.omega)
    (hY : Continuous Y.omega) (π : Measure (X × Y)) [SFinite π] :
    couplingDistortion ⊤ X Y π =
      ⨆ q ∈ π.support ×ˢ π.support, edist (X.omega (q.1.1, q.2.1)) (Y.omega (q.1.2, q.2.2)) := by
  have hcont : Continuous (fun q : (X × Y) × (X × Y) ↦
      edist (X.omega (q.1.1, q.2.1)) (Y.omega (q.1.2, q.2.2))) :=
    continuous_edist.comp ((hX.comp (by fun_prop)).prodMk (hY.comp (by fun_prop)))
  rw [couplingDistortion_def, TauCeti.gromovWassersteinDistortion_def,
    eLpNorm_top_eq_biSup_support_of_continuous hcont (π.prod π), support_prod]

/-- Support-supremum formula for `dis_∞(π)` between Polish metric measure spaces `M` and `N`. -/
theorem PolishMetricMeasureSpace.couplingDistortion_top_eq_iSup_support
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) (π : Measure (M × N))
    [SFinite π] :
    couplingDistortion ⊤ M N π =
      ⨆ q ∈ π.support ×ˢ π.support, edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2) :=
  couplingDistortion_top_eq_iSup_support_of_continuous (X := M) (Y := N)
    continuous_dist continuous_dist π

/-- The **`p`-distortion** `dis_p(φ) = dis_p(π_φ)` of a map `φ : X → Y` between measure networks. -/
def mapDistortion (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) (φ : X → Y) :
    ℝ≥0∞ := couplingDistortion p X Y (TauCeti.graphPlan φ X.mu)

theorem mapDistortion_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v})
    (φ : X → Y) : mapDistortion p X Y φ = couplingDistortion p X Y (TauCeti.graphPlan φ X.mu) := rfl

/-- For `μ_X`-a.e. measurable `φ`, `dis_p(φ)` equals the `L^p(μ_X ⊗ μ_X)` kernel discrepancy. -/
theorem mapDistortion_eq_eLpNorm_of_aemeasurable {φ : X → Y} (hφ : AEMeasurable φ X.mu)
    (p : ℝ≥0∞) : mapDistortion p X Y φ =
      eLpNorm (fun q : X × X ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))) p (X.mu.prod X.mu) := by
  rw [mapDistortion_def, couplingDistortion_def, TauCeti.graphPlan_def]
  exact TauCeti.gromovWassersteinDistortion_map_prodMk_of_aemeasurable aemeasurable_id hφ
    Measure.map_id rfl X.aestronglyMeasurable_omega Y.measurable_omega.aestronglyMeasurable p

/-- For measurable `φ : X → Y`, `dis_p(φ)` equals the `L^p(μ_X ⊗ μ_X)` kernel discrepancy. -/
theorem mapDistortion_eq_eLpNorm {φ : X → Y} (hφ : Measurable φ) (p : ℝ≥0∞) :
    mapDistortion p X Y φ =
      eLpNorm (fun q : X × X ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))) p (X.mu.prod X.mu) :=
  mapDistortion_eq_eLpNorm_of_aemeasurable hφ.aemeasurable p

/-- Integral formula for `dis_p(φ)^p` when `0 < p < ⊤` (in particular `1 ≤ p < ⊤`). -/
theorem mapDistortion_rpow_eq_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {φ : X → Y}
    (hφ : Measurable φ) : mapDistortion p X Y φ ^ p.toReal =
      ∫⁻ q : X × X, edist (X.omega q) (Y.omega (φ q.1, φ q.2)) ^ p.toReal ∂(X.mu.prod X.mu) := by
  have hm : Measurable (fun q : X × X ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))) :=
    measurable_edist.comp (X.measurable_omega.prodMk (Y.measurable_omega.comp (hφ.prodMap hφ)))
  rw [mapDistortion_eq_eLpNorm hφ p, TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hm.aemeasurable]

/-- Pointwise supremum formula for `dis_∞(φ)` when `ω_X`, `ω_Y`, and `φ` are continuous. -/
theorem mapDistortion_top_eq_iSup_of_continuous (hX : Continuous X.omega) (hY : Continuous Y.omega)
    {φ : X → Y} (hφ : Continuous φ) :
    mapDistortion ⊤ X Y φ = ⨆ q : X × X, edist (X.omega q) (Y.omega (φ q.1, φ q.2)) := by
  have hcont : Continuous (fun q : X × X ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))) :=
    continuous_edist.comp (hX.prodMk (hY.comp (hφ.prodMap hφ)))
  rw [mapDistortion_eq_eLpNorm hφ.measurable ⊤,
    eLpNorm_top_eq_biSup_support_of_continuous hcont (X.mu.prod X.mu),
    support_prod, X.support_mu_eq_univ]; simp

/-- The **Gromov-Wasserstein `p`-distance** `GW_p(X, Y)` between measure networks `X` and `Y`. -/
def gwEDist (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : ℝ≥0∞ :=
  TauCeti.gromovWassersteinEDist p X.mu X.omega Y.mu Y.omega
theorem gwEDist_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    gwEDist p X Y = TauCeti.gromovWassersteinEDist p X.mu X.omega Y.mu Y.omega := rfl
/-- Every coupling bounds `gwEDist p X Y` from above by its distortion. -/
theorem gwEDist_le {p : ℝ≥0∞} {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu) :
    gwEDist p X Y ≤ couplingDistortion p X Y π :=
  TauCeti.gromovWassersteinEDist_le hπ p X.omega Y.omega
/-- A bound valid on the distortion of every coupling bounds `gwEDist p X Y` from below. -/
theorem le_gwEDist {p a : ℝ≥0∞}
    (h : ∀ π, TauCeti.IsCoupling π X.mu Y.mu → a ≤ couplingDistortion p X Y π) :
    a ≤ gwEDist p X Y := TauCeti.le_gromovWassersteinEDist h
theorem gwEDist_lt_iff {p a : ℝ≥0∞} :
    gwEDist p X Y < a ↔ ∃ π, TauCeti.IsCoupling π X.mu Y.mu ∧ couplingDistortion p X Y π < a :=
  TauCeti.gromovWassersteinEDist_lt_iff
@[simp] theorem gwEDist_self (p : ℝ≥0∞) (X : MeasureNetwork.{u}) : gwEDist p X X = 0 :=
  TauCeti.gromovWassersteinEDist_self X.aestronglyMeasurable_omega p
/-- Symmetry of the Gromov-Wasserstein distance: `GW_p(X, Y) = GW_p(Y, X)`. -/
theorem gwEDist_comm (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    gwEDist p X Y = gwEDist p Y X := TauCeti.gromovWassersteinEDist_comm p X.mu X.omega Y.mu Y.omega
/-- Triangle inequality for `GW_p` when `1 ≤ p`: `GW_p(X, Z) ≤ GW_p(X, Y) + GW_p(Y, Z)`. -/
theorem gwEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) (Z : MeasureNetwork.{w}) :
    gwEDist p X Z ≤ gwEDist p X Y + gwEDist p Y Z :=
  TauCeti.gromovWassersteinEDist_triangle hp X.aestronglyMeasurable_omega
    Y.aestronglyMeasurable_omega Z.aestronglyMeasurable_omega
/-- Existence of optimal couplings for `GW_p` for all measure networks and all exponents `p`. -/
theorem exists_isCoupling_couplingDistortion_eq_gwEDist (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) :
    ∃ π, TauCeti.IsCoupling π X.mu Y.mu ∧ couplingDistortion p X Y π = gwEDist p X Y :=
  TauCeti.exists_isCoupling_gromovWassersteinDistortion_eq X.mu Y.mu
    X.aestronglyMeasurable_omega Y.aestronglyMeasurable_omega p

/-- The **Gromov-Monge `p`-distance** `GM_p(X, Y)` between measure networks `X` and `Y`. -/
def gmEDist (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : ℝ≥0∞ :=
  ⨅ (φ : X → Y) (_ : MeasurePreserving φ X.mu Y.mu), mapDistortion p X Y φ
theorem gmEDist_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    gmEDist p X Y = ⨅ (φ : X → Y) (_ : MeasurePreserving φ X.mu Y.mu), mapDistortion p X Y φ := rfl
/-- Every measure-preserving map `φ : X → Y` bounds `gmEDist p X Y` from above by `dis_p(φ)`. -/
theorem gmEDist_le {p : ℝ≥0∞} {φ : X → Y} (hφ : MeasurePreserving φ X.mu Y.mu) :
    gmEDist p X Y ≤ mapDistortion p X Y φ := iInf₂_le φ hφ
/-- A bound valid on `dis_p(φ)` for every measure-preserving map `φ` bounds `gmEDist` below. -/
theorem le_gmEDist {p a : ℝ≥0∞}
    (h : ∀ φ, MeasurePreserving φ X.mu Y.mu → a ≤ mapDistortion p X Y φ) : a ≤ gmEDist p X Y :=
  le_iInf₂ h
theorem gmEDist_lt_iff {p a : ℝ≥0∞} :
    gmEDist p X Y < a ↔ ∃ φ, MeasurePreserving φ X.mu Y.mu ∧ mapDistortion p X Y φ < a := by
  simp only [gmEDist_def, iInf_lt_iff, exists_prop]
/-- `GM_p(X, Y)` equals the infimum of `dis_p(π)` over `π ∈ inducedCouplings X.mu Y.mu`. -/
theorem gmEDist_eq_iInf_inducedCouplings (p : ℝ≥0∞) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) :
    gmEDist p X Y = ⨅ π ∈ inducedCouplings X.mu Y.mu, couplingDistortion p X Y π := by
  rw [gmEDist_def, inducedCouplings_def, iInf_image]; rfl
/-- If no measure-preserving map from `X` to `Y` exists, then `GM_p(X, Y) = ⊤`. -/
theorem gmEDist_eq_top_of_not_exists_measurePreserving
    (h : ¬ ∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu) (p : ℝ≥0∞) : gmEDist p X Y = ⊤ :=
  eq_top_iff.mpr <| le_gmEDist fun φ hφ ↦ False.elim (h ⟨φ, hφ⟩)
/-- If `GM_p(X, Y) ≠ ⊤`, then there exists a measure-preserving map `φ : X → Y`. -/
theorem exists_measurePreserving_of_gmEDist_ne_top {p : ℝ≥0∞} (h : gmEDist p X Y ≠ ⊤) :
    ∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu :=
  let ⟨φ, hφ, _⟩ := gmEDist_lt_iff.mp h.lt_top; ⟨φ, hφ⟩
/-- `GW_p(X, Y) ≤ GM_p(X, Y)` always holds. -/
theorem gwEDist_le_gmEDist (p : ℝ≥0∞) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    gwEDist p X Y ≤ gmEDist p X Y :=
  le_gmEDist fun _ hφ ↦ gwEDist_le (TauCeti.isCoupling_graphPlan hφ.hasLaw)
@[simp] theorem gmEDist_self (p : ℝ≥0∞) (X : MeasureNetwork.{u}) : gmEDist p X X = 0 := by
  refine nonpos_iff_eq_zero.mp ((gmEDist_le (MeasurePreserving.id X.mu)).trans_eq ?_)
  rw [mapDistortion_eq_eLpNorm measurable_id p]; simp

/-- Triangle inequality for `GM_p` when `1 ≤ p`: `GM_p(X, Z) ≤ GM_p(X, Y) + GM_p(Y, Z)`. -/
theorem gmEDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) (Z : MeasureNetwork.{w}) :
    gmEDist p X Z ≤ gmEDist p X Y + gmEDist p Y Z := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun φ hφ ψ hψ ↦ ?_
  have hcomp : MeasurePreserving (ψ ∘ φ) X.mu Z.mu := hψ.comp hφ
  have hmYZ : Measurable (fun r : Y × Y ↦ edist (Y.omega r) (Z.omega (ψ r.1, ψ r.2))) :=
    measurable_edist.comp (Y.measurable_omega.prodMk (Z.measurable_omega.comp
      (hψ.measurable.prodMap hψ.measurable)))
  have hmXZ : Measurable (fun q : X × X ↦
      edist (X.omega q) (Z.omega (ψ (φ q.1), ψ (φ q.2)))) :=
    measurable_edist.comp (X.measurable_omega.prodMk (Z.measurable_omega.comp
      (hcomp.measurable.prodMap hcomp.measurable)))
  have hpull := (eLpNorm_comp_measurePreserving (p := p) hmYZ.aestronglyMeasurable
    (hφ.prod hφ)).symm
  rw [mapDistortion_eq_eLpNorm hφ.measurable p, mapDistortion_eq_eLpNorm hψ.measurable p, hpull]
  calc gmEDist p X Z
      ≤ mapDistortion p X Z (ψ ∘ φ) := gmEDist_le hcomp
    _ = eLpNorm (fun q : X × X ↦ edist (X.omega q) (Z.omega (ψ (φ q.1), ψ (φ q.2)))) p
          (X.mu.prod X.mu) := mapDistortion_eq_eLpNorm hcomp.measurable p
    _ ≤ eLpNorm ((fun q : X × X ↦ edist (X.omega q) (Y.omega (φ q.1, φ q.2))) +
          fun q : X × X ↦ edist (Y.omega (φ q.1, φ q.2)) (Z.omega (ψ (φ q.1), ψ (φ q.2)))) p
          (X.mu.prod X.mu) :=
        eLpNorm_mono_eNorm hmXZ.aestronglyMeasurable fun q ↦ by
          simpa only [Pi.add_apply, eNorm_eq_self] using edist_triangle _ _ _
    _ ≤ _ := eLpNorm_add_le hp

/-- The **`p`-size** `size_p(X)` of a measure network `X`: `⨆ q, edist (X.omega q) 0` at `p = ⊤`,
and `TauCeti.gromovWassersteinSize p X.mu X.omega 0` for `p < ⊤`. -/
def netSize (p : ℝ≥0∞) (X : MeasureNetwork.{u}) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ q : X × X, edist (X.omega q) 0
  else TauCeti.gromovWassersteinSize p X.mu X.omega 0

theorem netSize_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) :
    netSize p X = if p = ⊤ then ⨆ q : X × X, edist (X.omega q) 0
      else TauCeti.gromovWassersteinSize p X.mu X.omega 0 := rfl
@[simp] theorem netSize_top (X : MeasureNetwork.{u}) :
    netSize ⊤ X = ⨆ q : X × X, edist (X.omega q) 0 := rfl
theorem netSize_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (X : MeasureNetwork.{u}) :
    netSize p X = TauCeti.gromovWassersteinSize p X.mu X.omega 0 := by simp [netSize_def, hp]

/-- For `p < ⊤`, `netSize p X = eLpNorm X.omega p (X.mu.prod X.mu)`. -/
theorem netSize_eq_eLpNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (X : MeasureNetwork.{u}) :
    netSize p X = eLpNorm X.omega p (X.mu.prod X.mu) := by
  have hm : Measurable (fun q : X × X ↦ edist (X.omega q) 0) :=
    measurable_edist.comp (X.measurable_omega.prodMk measurable_const)
  rw [netSize_of_ne_top hp, TauCeti.gromovWassersteinSize_def]
  exact le_antisymm
    (eLpNorm_mono_eNorm hm.aestronglyMeasurable fun q ↦ by simp [eDist_eq_eNorm_sub])
    (eLpNorm_mono_eNorm X.aestronglyMeasurable_omega fun q ↦ by simp [eDist_eq_eNorm_sub])

/-- For `0 < p < ⊤`, `size_p(X)^p = ∬_{X × X} |ω_X(x, x')|^p d(μ_X ⊗ μ_X)`. -/
theorem netSize_rpow_eq_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (X : MeasureNetwork.{u}) :
    netSize p X ^ p.toReal =
      ∫⁻ q : X × X, edist (X.omega q) 0 ^ p.toReal ∂(X.mu.prod X.mu) := by
  have hm : Measurable (fun q : X × X ↦ edist (X.omega q) 0) :=
    measurable_edist.comp (X.measurable_omega.prodMk measurable_const)
  rw [netSize_of_ne_top hp, TauCeti.gromovWassersteinSize_def,
    TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hm.aemeasurable]

/-- `TauCeti.gromovWassersteinSize p X.mu X.omega 0 ≤ netSize p X` at all exponents `p`. -/
theorem gromovWassersteinSize_le_netSize (p : ℝ≥0∞) (X : MeasureNetwork.{u}) :
    TauCeti.gromovWassersteinSize p X.mu X.omega 0 ≤ netSize p X := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hm : AEStronglyMeasurable (fun q : X × X ↦ edist (X.omega q) 0) (X.mu.prod X.mu) :=
      (measurable_edist.comp (X.measurable_omega.prodMk measurable_const)).aestronglyMeasurable
    rw [netSize_top, TauCeti.gromovWassersteinSize_def, eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun q ↦ by
      simpa only [eNorm_eq_self] using le_iSup (fun q' : X × X ↦ edist (X.omega q') 0) q)
  · rw [netSize_of_ne_top hp]

/-- When `X.omega` is continuous, `TauCeti.gromovWassersteinSize p X.mu X.omega 0 = netSize p X`. -/
theorem gromovWassersteinSize_eq_netSize_of_continuous (hω : Continuous X.omega) (p : ℝ≥0∞) :
    TauCeti.gromovWassersteinSize p X.mu X.omega 0 = netSize p X := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · have hcont : Continuous (fun q : X × X ↦ edist (X.omega q) 0) :=
      continuous_edist.comp (hω.prodMk continuous_const)
    rw [netSize_top, TauCeti.gromovWassersteinSize_def,
      eLpNorm_top_eq_biSup_support_of_continuous hcont (X.mu.prod X.mu),
      support_prod, X.support_mu_eq_univ]; simp
  · rw [netSize_of_ne_top hp]

/-- A measure network `X` belongs to `N_p` (or `M_p`) if `netSize p X < ⊤`. -/
def HasFiniteSize (p : ℝ≥0∞) (X : MeasureNetwork.{u}) : Prop := netSize p X < ⊤
theorem hasFiniteSize_def (p : ℝ≥0∞) (X : MeasureNetwork.{u}) :
    HasFiniteSize p X = (netSize p X < ⊤) := rfl
@[simp, grind =] theorem hasFiniteSize_iff {p : ℝ≥0∞} : HasFiniteSize p X ↔ netSize p X < ⊤ :=
  Iff.rfl
/-- Finite `p`-size implies `MemLp` of `q ↦ edist (X.omega q) 0` on `X.mu ⊗ X.mu`. -/
theorem HasFiniteSize.memLp_edist_zero {p : ℝ≥0∞} (hX : HasFiniteSize p X) :
    MemLp (fun q : X × X ↦ edist (X.omega q) 0) p (X.mu.prod X.mu) := by
  rw [memLp_iff, ← TauCeti.gromovWassersteinSize_def]
  exact (gromovWassersteinSize_le_netSize p X).trans_lt hX
/-- Finite `p`-size implies `MemLp X.omega p (X.mu.prod X.mu)`. -/
theorem HasFiniteSize.memLp_omega {p : ℝ≥0∞} (hX : HasFiniteSize p X) :
    MemLp X.omega p (X.mu.prod X.mu) := by
  rw [memLp_iff]
  have hle : eLpNorm X.omega p (X.mu.prod X.mu) ≤
      TauCeti.gromovWassersteinSize p X.mu X.omega 0 := by
    rw [TauCeti.gromovWassersteinSize_def]
    exact eLpNorm_mono_eNorm X.aestronglyMeasurable_omega fun _ ↦ by simp [eDist_eq_eNorm_sub]
  exact hle.trans_lt ((gromovWassersteinSize_le_netSize p X).trans_lt hX)
theorem hasFiniteSize_of_edist_le_one (X : MeasureNetwork.{u})
    (hb : ∀ q : X × X, edist (X.omega q) 0 ≤ 1) (p : ℝ≥0∞) : HasFiniteSize p X := by
  rw [hasFiniteSize_iff]
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (iSup_le hb).trans_lt ENNReal.one_lt_top
  · have hm : AEStronglyMeasurable (fun q : X × X ↦ edist (X.omega q) 0) (X.mu.prod X.mu) :=
      (measurable_edist.comp (X.measurable_omega.prodMk measurable_const)).aestronglyMeasurable
    rw [netSize_of_ne_top hp, TauCeti.gromovWassersteinSize_def]
    refine ((eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_).trans_lt ENNReal.one_lt_top
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (.of_forall fun q ↦ by simpa only [eNorm_eq_self] using hb q)
/-- `GW_p(X, MeasureNetwork.point) = TauCeti.gromovWassersteinSize p X.mu X.omega 0`. -/
theorem gwEDist_measureNetworkPoint_right (p : ℝ≥0∞) (X : MeasureNetwork.{u}) :
    gwEDist p X MeasureNetwork.point.{v} = TauCeti.gromovWassersteinSize p X.mu X.omega 0 := by
  rw [gwEDist_def, MeasureNetwork.point_mu,
    TauCeti.gromovWassersteinEDist_dirac_right (ULift.up ()) MeasureNetwork.point.omega p,
    MeasureNetwork.point_omega, TauCeti.gromovWassersteinSize_def]
/-- `GM_p(X, MeasureNetwork.point) = TauCeti.gromovWassersteinSize p X.mu X.omega 0`. -/
theorem gmEDist_measureNetworkPoint_right (p : ℝ≥0∞) (X : MeasureNetwork.{u}) :
    gmEDist p X MeasureNetwork.point.{v} = TauCeti.gromovWassersteinSize p X.mu X.omega 0 := by
  refine le_antisymm ?_
    ((gwEDist_measureNetworkPoint_right p X).symm.trans_le (gwEDist_le_gmEDist p X _))
  have hmp : MeasurePreserving (fun _ : X ↦ (ULift.up () : MeasureNetwork.point.{v})) X.mu
      MeasureNetwork.point.{v}.mu := ⟨measurable_const, by simp [Measure.map_const]⟩
  refine (gmEDist_le hmp).trans_eq ?_
  rw [mapDistortion_eq_eLpNorm measurable_const p, MeasureNetwork.point_omega,
    TauCeti.gromovWassersteinSize_def]
@[simp] theorem netSize_point (p : ℝ≥0∞) : netSize p MeasureNetwork.point.{u} = 0 := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp [netSize_top]
  · rw [netSize_of_ne_top hp, ← gwEDist_measureNetworkPoint_right p MeasureNetwork.point.{u},
      gwEDist_self]
/-- For any Polish metric measure space `M` and all `p` (including `p = ⊤`),
`GW_p(M, ∗) = size_p(M)`. -/
@[simp] theorem gwEDist_point_right (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u}) :
    gwEDist p M PolishMetricMeasureSpace.point.{v} = netSize p M := by
  rw [gwEDist_def]
  change TauCeti.gromovWassersteinEDist p M.mu (fun q : M × M ↦ dist q.1 q.2)
    (Measure.dirac (ULift.up () : ULift.{v} Unit)) _ = _
  rw [TauCeti.gromovWassersteinEDist_dirac_right (ULift.up ()) _ p]
  simpa [PolishMetricMeasureSpace.point_toMeasureNetwork_omega,
    TauCeti.gromovWassersteinSize_def] using
    gromovWassersteinSize_eq_netSize_of_continuous (X := M) continuous_dist p
/-- For any Polish metric measure space `M` and all `p` (including `p = ⊤`),
`GM_p(M, ∗) = size_p(M)`. -/
@[simp] theorem gmEDist_point_right (p : ℝ≥0∞) (M : PolishMetricMeasureSpace.{u}) :
    gmEDist p M PolishMetricMeasureSpace.point.{v} = netSize p M := by
  refine le_antisymm ?_ ((gwEDist_point_right p M).symm.trans_le (gwEDist_le_gmEDist p M _))
  let c : M → ULift.{v} Unit := fun _ ↦ ULift.up ()
  have hmp : MeasurePreserving c M.mu PolishMetricMeasureSpace.point.{v}.mu :=
    ⟨measurable_const, by simp [c, Measure.map_const]⟩
  refine (gmEDist_le (X := M) (Y := PolishMetricMeasureSpace.point.{v}) hmp).trans_eq ?_
  rw [mapDistortion_eq_eLpNorm (X := M) (Y := PolishMetricMeasureSpace.point.{v})
    measurable_const p]
  simpa [c, PolishMetricMeasureSpace.point_toMeasureNetwork_omega,
    TauCeti.gromovWassersteinSize_def] using
    gromovWassersteinSize_eq_netSize_of_continuous (X := M) continuous_dist p
@[simp] theorem PolishMetricMeasureSpace.netSize_point (p : ℝ≥0∞) :
    netSize p PolishMetricMeasureSpace.point.{u} = 0 := by
  rw [← gwEDist_point_right p PolishMetricMeasureSpace.point.{u}, gwEDist_self]
/-- For `1 ≤ p`, if `X` and `Y` both have finite `p`-size, then `GW_p(X, Y) < ⊤`. -/
theorem gwEDist_ne_top_of_hasFiniteSize {p : ℝ≥0∞} (hp : 1 ≤ p) (hX : HasFiniteSize p X)
    (hY : HasFiniteSize p Y) : gwEDist p X Y ≠ ⊤ := by
  refine ((gwEDist_triangle hp X MeasureNetwork.point.{0} Y).trans_lt ?_).ne
  rw [gwEDist_measureNetworkPoint_right, gwEDist_comm p MeasureNetwork.point.{0} Y,
    gwEDist_measureNetworkPoint_right]
  exact ENNReal.add_lt_top.mpr ⟨(gromovWassersteinSize_le_netSize p X).trans_lt hX,
    (gromovWassersteinSize_le_netSize p Y).trans_lt hY⟩
end NetworkDistances

/-! ### Strong Isomorphism Invariance of GW and GM Distances -/

private theorem gmEDist_le_of_strongIso {A : MeasureNetwork.{u}} {A' : MeasureNetwork.{u'}}
    {B : MeasureNetwork.{v}} {B' : MeasureNetwork.{v'}}
    (eA : A.StrongIso A') (eB : B.StrongIso B') (p : ℝ≥0∞) :
    gmEDist p A' B' ≤ gmEDist p A B := by
  refine le_gmEDist fun φ hφ ↦ ?_
  let φ' : A' → B' := eB ∘ φ ∘ eA.symm
  have hφ' : MeasurePreserving φ' A'.mu B'.mu :=
    eB.measurePreserving.comp (hφ.comp eA.symm.measurePreserving)
  have hm : Measurable (fun q : A × A ↦ edist (A.omega q) (B.omega (φ q.1, φ q.2))) :=
    measurable_edist.comp (A.measurable_omega.prodMk (B.measurable_omega.comp
      (hφ.measurable.prodMap hφ.measurable)))
  refine (gmEDist_le hφ').trans_eq ?_
  rw [mapDistortion_eq_eLpNorm hφ'.measurable p, mapDistortion_eq_eLpNorm hφ.measurable p]
  have hcomp : (fun q : A' × A' ↦ edist (A'.omega q) (B'.omega (φ' q.1, φ' q.2))) =
      (fun q : A × A ↦ edist (A.omega q) (B.omega (φ q.1, φ q.2))) ∘
        Prod.map eA.symm eA.symm := funext fun ⟨_, _⟩ ↦ by simp [φ']
  rw [hcomp]
  exact eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
    (eA.symm.measurePreserving.prod eA.symm.measurePreserving)

namespace MeasureNetwork.StrongIso
/-- Strong isomorphisms on both arguments preserve `GW_p`. -/
theorem gwEDist_congr {X : MeasureNetwork.{u}} {X' : MeasureNetwork.{u'}}
    {Y : MeasureNetwork.{v}} {Y' : MeasureNetwork.{v'}}
    (f : X.StrongIso X') (g : Y.StrongIso Y') (p : ℝ≥0∞) : gwEDist p X Y = gwEDist p X' Y' := by
  have hf := (areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels X X').mp f.areWeaklyIsomorphic
  have hg := (areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels Y Y').mp g.areWeaklyIsomorphic
  rw [gwEDist_def, gwEDist_def]
  exact (hf.gromovWassersteinEDist_congr_left X.aestronglyMeasurable_omega
    X'.aestronglyMeasurable_omega Y.aestronglyMeasurable_omega).trans
    (hg.gromovWassersteinEDist_congr_right Y.aestronglyMeasurable_omega
      Y'.aestronglyMeasurable_omega X'.aestronglyMeasurable_omega)
/-- Strong isomorphisms on both arguments preserve `GM_p`. -/
theorem gmEDist_congr {X : MeasureNetwork.{u}} {X' : MeasureNetwork.{u'}}
    {Y : MeasureNetwork.{v}} {Y' : MeasureNetwork.{v'}}
    (f : X.StrongIso X') (g : Y.StrongIso Y') (p : ℝ≥0∞) : gmEDist p X Y = gmEDist p X' Y' :=
  le_antisymm (gmEDist_le_of_strongIso f.symm g.symm p) (gmEDist_le_of_strongIso f g p)
/-- A strong isomorphism `X.StrongIso Y` implies `GM_p(X, Y) = 0`. -/
theorem gmEDist_eq_zero {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) (p : ℝ≥0∞) : gmEDist p X Y = 0 := by
  rw [f.gmEDist_congr (StrongIso.refl Y) p, gmEDist_self]
/-- A strong isomorphism `X.StrongIso Y` implies `GW_p(X, Y) = 0`. -/
theorem gwEDist_eq_zero {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) (p : ℝ≥0∞) : gwEDist p X Y = 0 := by
  rw [f.gwEDist_congr (StrongIso.refl Y) p, gwEDist_self]
end MeasureNetwork.StrongIso

/-- Strongly isomorphic measure networks have `GM_p(X, Y) = 0`. -/
theorem MeasureNetwork.AreStronglyIsomorphic.gmEDist_eq_zero {X : MeasureNetwork.{u}}
    {Y : MeasureNetwork.{v}} (h : X.AreStronglyIsomorphic Y) (p : ℝ≥0∞) : gmEDist p X Y = 0 :=
  let ⟨f⟩ := h; MeasureNetwork.StrongIso.gmEDist_eq_zero f p
/-- Strongly isomorphic measure networks have `GW_p(X, Y) = 0`. -/
theorem MeasureNetwork.AreStronglyIsomorphic.gwEDist_eq_zero {X : MeasureNetwork.{u}}
    {Y : MeasureNetwork.{v}} (h : X.AreStronglyIsomorphic Y) (p : ℝ≥0∞) : gwEDist p X Y = 0 :=
  let ⟨f⟩ := h; MeasureNetwork.StrongIso.gwEDist_eq_zero f p

end Papers.arxiv_2212_14123
