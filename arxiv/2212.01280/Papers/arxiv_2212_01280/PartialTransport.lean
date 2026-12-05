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

public import PaperLib.MeasureTheory.OptimalTransport.AlmgrenEmbedding
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import PaperLib.Topology.MetricSpace.ShortcutMetric
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Figalli–Gigli Partial Transportation and Shortcut Wasserstein Embeddings

This module formalizes the foundational definitions and properties of the Figalli–Gigli partial
transportation metric $Wb_p$ on an open proper subset $\Omega \subset X$ and its isometric
comparison with the ordinary $p$-Wasserstein distance on the one-point shortcut completion
$\Omega^*$ (`arXiv:2212.01280`, Section 3):

1. **Figalli–Gigli partial transportation metric**: partial couplings
   `Papers.«arxiv-2212.01280».IsPartialCoupling`, the partial transportation extended distance
   `Papers.«arxiv-2212.01280».wbEDist`, the finite-moment space
   `Papers.«arxiv-2212.01280».PartialTransportSpace` ($\mathcal{M}b_p(\Omega)$), and the unit-mass
   ball `Papers.«arxiv-2212.01280».PartialTransportUnitBall` ($Wb_p^1(\Omega)$).
2. **Shortcut Wasserstein transport bounds**: upper and lower transport cost comparisons between
   $Wb_p(\mu, \nu)$ on $\Omega$ and $W_p(\mu + c_1 \delta_\partial, \nu + c_2 \delta_\partial)$ on
   `Metric.ShortcutSpace Ω` for all $1 \le p \le \infty$.

## Main declarations

- `Papers.«arxiv-2212.01280».IsPartialCoupling`,
  `Papers.«arxiv-2212.01280».isPartialCoupling_def`,
  `Papers.«arxiv-2212.01280».isPartialCoupling_iff`,
  `Papers.«arxiv-2212.01280».IsPartialCoupling.symm`,
  `Papers.«arxiv-2212.01280».IsPartialCoupling.smul`,
  `Papers.«arxiv-2212.01280».IsPartialCoupling.add`.
- `Papers.«arxiv-2212.01280».wbEDist`, `Papers.«arxiv-2212.01280».wbEDist_def`,
  `Papers.«arxiv-2212.01280».wbEDist_le`, `Papers.«arxiv-2212.01280».le_wbEDist`,
  `Papers.«arxiv-2212.01280».wbEDist_self`, `Papers.«arxiv-2212.01280».wbEDist_comm`,
  `Papers.«arxiv-2212.01280».wbEDist_smul`.
- `Papers.«arxiv-2212.01280».PartialTransportSpace`,
  `Papers.«arxiv-2212.01280».PartialTransportUnitBall`.
- `Papers.«arxiv-2212.01280».partialToShortcut_upper`,
  `Papers.«arxiv-2212.01280».partialToShortcut_lower`.

## Source correspondence

- `shortcut-almgren.tex`:
  - `\label{FG-wass}`: `IsPartialCoupling`, `wbEDist`, `PartialTransportSpace`,
    `PartialTransportUnitBall`.
  - `\label{scut-equiv}` and `\label{inf-boundary}`: upper and lower shortcut Wasserstein bounds.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_01280

open MeasureTheory
open scoped MeasureTheory

/-! ### 1. Figalli–Gigli Partial Transportation Metric -/

section PartialCoupling

variable {X : Type*} [MeasurableSpace X] {Ω : Set X}

private lemma restrict_map_subtype_val (μ : Measure Ω) :
    (μ.map Subtype.val).restrict Ω = μ.map Subtype.val := by
  ext s hs
  rw [Measure.restrict_apply hs]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  rw [Measure.map_apply measurable_subtype_coe hs]
  have hsub : Subtype.val ⁻¹' s ⊆ Subtype.val ⁻¹' (s ∩ Ω) := fun x hx ↦ ⟨hx, x.2⟩
  exact (measure_mono hsub).trans (Measure.le_map_apply measurable_subtype_coe.aemeasurable _)

/-- A Borel measure `γ` on `X × X` is a *Figalli–Gigli partial coupling* of `μ, ν : Measure Ω`
if the restrictions of its first and second marginals to `Ω` equal the pushforwards of `μ` and `ν`
into `X`. -/
def IsPartialCoupling (Ω : Set X) (γ : Measure (X × X)) (μ ν : Measure Ω) : Prop :=
  γ.fst.restrict Ω = μ.map Subtype.val ∧ γ.snd.restrict Ω = ν.map Subtype.val

/-- Definitional equation for `Papers.«arxiv-2212.01280».IsPartialCoupling`. -/
theorem isPartialCoupling_def (Ω : Set X) (γ : Measure (X × X)) (μ ν : Measure Ω) :
    IsPartialCoupling Ω γ μ ν =
      (γ.fst.restrict Ω = μ.map Subtype.val ∧ γ.snd.restrict Ω = ν.map Subtype.val) :=
  rfl

/-- Marginal characterization of `Papers.«arxiv-2212.01280».IsPartialCoupling`. -/
@[simp, grind =]
theorem isPartialCoupling_iff {Ω : Set X} {γ : Measure (X × X)} {μ ν : Measure Ω} :
    IsPartialCoupling Ω γ μ ν ↔
      γ.fst.restrict Ω = μ.map Subtype.val ∧ γ.snd.restrict Ω = ν.map Subtype.val :=
  Iff.rfl

namespace IsPartialCoupling

variable {γ γ₁ γ₂ : Measure (X × X)} {μ μ₁ μ₂ ν ν₁ ν₂ : Measure Ω}

/-- The first marginal restricted to `Ω` equals the pushforward of `μ`. -/
theorem fst_eq (hγ : IsPartialCoupling Ω γ μ ν) :
    γ.fst.restrict Ω = μ.map Subtype.val :=
  hγ.1

/-- The second marginal restricted to `Ω` equals the pushforward of `ν`. -/
theorem snd_eq (hγ : IsPartialCoupling Ω γ μ ν) :
    γ.snd.restrict Ω = ν.map Subtype.val :=
  hγ.2

/-- Swapping coordinates turns a partial coupling of `μ` and `ν` into one of `ν` and `μ`. -/
theorem symm (hγ : IsPartialCoupling Ω γ μ ν) :
    IsPartialCoupling Ω (γ.map Prod.swap) ν μ := by
  have hfst : (γ.map Prod.swap).fst = γ.snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]
    rfl
  have hsnd : (γ.map Prod.swap).snd = γ.fst := by
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_swap]
    rfl
  exact ⟨hfst.symm ▸ hγ.snd_eq, hsnd.symm ▸ hγ.fst_eq⟩

/-- Scaling a partial coupling scales both marginals by the same extended-nonnegative factor. -/
theorem smul (hγ : IsPartialCoupling Ω γ μ ν) (c : ℝ≥0∞) :
    IsPartialCoupling Ω (c • γ) (c • μ) (c • ν) := by
  have hfst : (c • γ).fst = c • γ.fst := by
    rw [Measure.fst, Measure.fst, Measure.map_smul c measurable_fst.aemeasurable]
  have hsnd : (c • γ).snd = c • γ.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_smul c measurable_snd.aemeasurable]
  refine ⟨?_, ?_⟩
  · rw [hfst, Measure.restrict_smul, hγ.fst_eq,
      Measure.map_smul c measurable_subtype_coe.aemeasurable]
  · rw [hsnd, Measure.restrict_smul, hγ.snd_eq,
      Measure.map_smul c measurable_subtype_coe.aemeasurable]

/-- Adding two partial couplings yields a partial coupling of the summed marginals. -/
theorem add (h₁ : IsPartialCoupling Ω γ₁ μ₁ ν₁) (h₂ : IsPartialCoupling Ω γ₂ μ₂ ν₂) :
    IsPartialCoupling Ω (γ₁ + γ₂) (μ₁ + μ₂) (ν₁ + ν₂) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst_add, Measure.restrict_add, h₁.fst_eq, h₂.fst_eq,
      Measure.map_add _ _ measurable_subtype_coe]
  · rw [Measure.snd_add, Measure.restrict_add, h₁.snd_eq, h₂.snd_eq,
      Measure.map_add _ _ measurable_subtype_coe]

end IsPartialCoupling

/-- Swapping coordinates preserves `Papers.«arxiv-2212.01280».IsPartialCoupling`. -/
theorem isPartialCoupling_map_swap_iff {Ω : Set X} {γ : Measure (X × X)} {μ ν : Measure Ω} :
    IsPartialCoupling Ω (γ.map Prod.swap) ν μ ↔ IsPartialCoupling Ω γ μ ν := by
  refine ⟨fun h ↦ ?_, IsPartialCoupling.symm⟩
  simpa only [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
    Measure.map_id] using h.symm

/-- The zero measure is a partial coupling of the zero measures. -/
theorem isPartialCoupling_zero (Ω : Set X) :
    IsPartialCoupling Ω (0 : Measure (X × X)) 0 0 := by
  simp [IsPartialCoupling]

/-- Pushing `μ : Measure Ω` forward along the diagonal into `X × X` produces a partial coupling
of `μ` with itself. -/
theorem isPartialCoupling_diagonal (μ : Measure Ω) :
    IsPartialCoupling Ω (μ.map fun x : Ω ↦ (x.1, x.1)) μ μ := by
  have hdiag : Measurable fun x : Ω ↦ (x.1, x.1) :=
    measurable_subtype_coe.prodMk measurable_subtype_coe
  have hfst : (μ.map fun x : Ω ↦ (x.1, x.1)).fst = μ.map Subtype.val := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag]
    rfl
  have hsnd : (μ.map fun x : Ω ↦ (x.1, x.1)).snd = μ.map Subtype.val := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag]
    rfl
  exact ⟨hfst.symm ▸ restrict_map_subtype_val μ, hsnd.symm ▸ restrict_map_subtype_val μ⟩

end PartialCoupling

section WbEDist

variable {X : Type*} [MeasurableSpace X]

/-- The **Figalli–Gigli partial transportation extended distance** $Wb_p(\mu, \nu)$ between two
Borel measures $\mu, \nu$ on $\Omega \subseteq X$: the infimum of the $L^p(\gamma)$ seminorm of
$(x, y) \mapsto \mathrm{edist}(x, y)$ over all partial couplings $\gamma$ on $X \times X$. -/
def wbEDist [EDist X] (Ω : Set X) (p : ℝ≥0∞) (μ ν : Measure Ω) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : IsPartialCoupling Ω γ μ ν),
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ

/-- Definitional formula for `Papers.«arxiv-2212.01280».wbEDist`. -/
theorem wbEDist_def [EDist X] (Ω : Set X) (p : ℝ≥0∞) (μ ν : Measure Ω) :
    wbEDist Ω p μ ν =
      ⨅ (γ : Measure (X × X)) (_ : IsPartialCoupling Ω γ μ ν),
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ :=
  rfl

/-- Every partial coupling bounds `Papers.«arxiv-2212.01280».wbEDist` from above. -/
theorem wbEDist_le [EDist X] {Ω : Set X} {γ : Measure (X × X)} {μ ν : Measure Ω}
    (hγ : IsPartialCoupling Ω γ μ ν) (p : ℝ≥0∞) :
    wbEDist Ω p μ ν ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ :=
  iInf₂_le γ hγ

/-- A bound valid for every partial coupling bounds `Papers.«arxiv-2212.01280».wbEDist` from
below. -/
theorem le_wbEDist [EDist X] {Ω : Set X} {p a : ℝ≥0∞} {μ ν : Measure Ω}
    (h : ∀ γ, IsPartialCoupling Ω γ μ ν → a ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ) :
    a ≤ wbEDist Ω p μ ν :=
  le_iInf₂ h

/-- `Papers.«arxiv-2212.01280».wbEDist` is strictly below a threshold iff some partial coupling
achieves strictly smaller `L^p` displacement. -/
theorem wbEDist_lt_iff [EDist X] {Ω : Set X} {p a : ℝ≥0∞} {μ ν : Measure Ω} :
    wbEDist Ω p μ ν < a ↔
      ∃ γ, IsPartialCoupling Ω γ μ ν ∧ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ < a := by
  simp only [wbEDist, iInf_lt_iff, exists_prop]

/-- `Papers.«arxiv-2212.01280».wbEDist` from the zero measure to itself vanishes. -/
@[simp]
theorem wbEDist_zero_zero [EDist X] (Ω : Set X) (p : ℝ≥0∞) :
    wbEDist Ω p (0 : Measure Ω) 0 = 0 :=
  nonpos_iff_eq_zero.mp ((wbEDist_le (isPartialCoupling_zero Ω) p).trans_eq eLpNorm_measure_zero)

/-- Self-distance vanishes for `Papers.«arxiv-2212.01280».wbEDist` when the ground extended
distance is jointly measurable. -/
theorem wbEDist_self_of_measurable_edist [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    {Ω : Set X} (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) (μ : Measure Ω) :
    wbEDist Ω p μ μ = 0 := by
  refine nonpos_iff_eq_zero.mp ((wbEDist_le (isPartialCoupling_diagonal μ) p).trans_eq ?_)
  have hdiag : Measurable fun x : Ω ↦ (x.1, x.1) :=
    measurable_subtype_coe.prodMk measurable_subtype_coe
  rw [eLpNorm_map_measure hd.aestronglyMeasurable hdiag.aemeasurable]
  exact eLpNorm_eq_zero_of_ae_zero (.of_forall fun x ↦ by simp)

/-- Self-distance vanishes for `Papers.«arxiv-2212.01280».wbEDist` when the diagonal is
measurable. -/
@[simp]
theorem wbEDist_self [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableEq X]
    (Ω : Set X) (p : ℝ≥0∞) (μ : Measure Ω) :
    wbEDist Ω p μ μ = 0 := by
  refine nonpos_iff_eq_zero.mp ((wbEDist_le (isPartialCoupling_diagonal μ) p).trans_eq ?_)
  refine eLpNorm_eq_zero_of_ae_zero ?_
  have hdiag : Measurable fun x : Ω ↦ (x.1, x.1) :=
    measurable_subtype_coe.prodMk measurable_subtype_coe
  have hset : MeasurableSet (Set.diagonal X)ᶜ := measurableSet_diagonal.compl
  have hpre : (fun x : Ω ↦ (x.1, x.1)) ⁻¹' (Set.diagonal X)ᶜ = ∅ := by
    ext x
    simp
  have hnull : (μ.map fun x : Ω ↦ (x.1, x.1)) (Set.diagonal X)ᶜ = 0 := by
    rw [Measure.map_apply hdiag hset, hpre, measure_empty]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hnull
  intro heq
  rw [Set.mem_diagonal_iff] at heq
  exact hz (by rw [heq, edist_self]; rfl)

/-- Symmetry of `Papers.«arxiv-2212.01280».wbEDist` when the ground extended distance is jointly
measurable. -/
theorem wbEDist_comm [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    {Ω : Set X} (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    (μ ν : Measure Ω) :
    wbEDist Ω p μ ν = wbEDist Ω p ν μ := by
  have key : ∀ (μ ν : Measure Ω), wbEDist Ω p ν μ ≤ wbEDist Ω p μ ν := fun μ ν ↦ by
    refine le_wbEDist fun γ hγ ↦ ?_
    calc
      wbEDist Ω p ν μ
          ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (γ.map Prod.swap) :=
        wbEDist_le hγ.symm p
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ := by
        rw [eLpNorm_map_measure hd.aestronglyMeasurable measurable_swap.aemeasurable]
        exact eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1)
  exact le_antisymm (key ν μ) (key μ ν)

/-- Scaling both measures by the same nonzero finite factor scales
`Papers.«arxiv-2212.01280».wbEDist` by the corresponding `L^p` factor. -/
theorem wbEDist_smul [EDist X] {Ω : Set X} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ∞)
    (p : ℝ≥0∞) (μ ν : Measure Ω) :
    wbEDist Ω p (c • μ) (c • ν) = c ^ (1 / p).toReal * wbEDist Ω p μ ν := by
  have hc₀' : c ^ (1 / p).toReal ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨hc, -⟩ | ⟨hc, -⟩
    · exact hc₀ hc
    · exact hc_top hc
  have hc_top' : c ^ (1 / p).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc_top
  refine le_antisymm ?_ ?_
  · nth_rewrite 2 [wbEDist]
    rw [ENNReal.mul_iInf_of_ne hc₀' hc_top']
    simp_rw [ENNReal.mul_iInf_of_ne hc₀' hc_top']
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
    calc
      wbEDist Ω p (c • μ) (c • ν)
          ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (c • γ) := wbEDist_le (hγ.smul c) p
      _ = c ^ (1 / p).toReal * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ := by
        simpa only [smul_eq_mul] using
          eLpNorm_smul_measure_of_ne_zero hc₀ (fun z : X × X ↦ edist z.1 z.2) p γ
  · refine le_wbEDist fun γ hγ ↦ ?_
    have hγ' : IsPartialCoupling Ω (c⁻¹ • γ) μ ν := by
      simpa only [smul_smul, ENNReal.inv_mul_cancel hc₀ hc_top, one_smul] using hγ.smul c⁻¹
    calc
      c ^ (1 / p).toReal * wbEDist Ω p μ ν
          ≤ c ^ (1 / p).toReal * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (c⁻¹ • γ) :=
        mul_le_mul_right (wbEDist_le hγ' p) (c ^ (1 / p).toReal)
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ := by
        simpa only [smul_eq_mul, smul_smul, ENNReal.mul_inv_cancel hc₀ hc_top, one_smul]
          using (eLpNorm_smul_measure_of_ne_zero hc₀
            (fun z : X × X ↦ edist z.1 z.2) p (c⁻¹ • γ)).symm

/-- For `1 ≤ p`, any two measures at finite `wbEDist` from `0` are at finite `wbEDist` from each
other (by summing partial couplings to and from `0`). -/
theorem wbEDist_ne_top_of_wbEDist_zero_ne_top [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    {Ω : Set X} (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ν : Measure Ω} (hμ : wbEDist Ω p μ 0 ≠ ∞) (hν : wbEDist Ω p ν 0 ≠ ∞) :
    wbEDist Ω p μ ν ≠ ∞ := by
  have hν' : wbEDist Ω p 0 ν ≠ ∞ := by rwa [wbEDist_comm hd]
  obtain ⟨γ₁, hγ₁, hγ₁_lt⟩ := wbEDist_lt_iff.mp hμ.lt_top
  obtain ⟨γ₂, hγ₂, hγ₂_lt⟩ := wbEDist_lt_iff.mp hν'.lt_top
  have hcoup : IsPartialCoupling Ω (γ₁ + γ₂) μ ν := by
    simpa only [add_zero, zero_add] using hγ₁.add hγ₂
  have hle : wbEDist Ω p μ ν ≤
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ₁ +
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ₂ :=
    (wbEDist_le hcoup p).trans (eLpNorm_add_measure_le _ hp)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hγ₁_lt.ne, hγ₂_lt.ne⟩) hle

end WbEDist

section PartialTransportSpaces

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- The space $\mathcal{M}b_p(\Omega)$ of Borel measures on $\Omega \subseteq X$ at finite
Figalli–Gigli partial transportation distance from the zero measure. -/
@[ext]
structure PartialTransportSpace (p : ℝ≥0∞) (Ω : Set X) where
  /-- The underlying Borel measure on $\Omega$. -/
  toMeasure : Measure Ω
  /-- Finiteness of the partial transportation distance to the zero measure. -/
  wbEDist_zero_ne_top : wbEDist Ω p toMeasure 0 ≠ ∞

namespace PartialTransportSpace

/-- The inclusion `PartialTransportSpace.toMeasure` into `Measure Ω` is injective. -/
theorem toMeasure_injective {p : ℝ≥0∞} {Ω : Set X} :
    Function.Injective (toMeasure : PartialTransportSpace p Ω → Measure Ω) :=
  fun _ _ h ↦ PartialTransportSpace.ext h

instance instZero (p : ℝ≥0∞) (Ω : Set X) : Zero (PartialTransportSpace p Ω) :=
  ⟨⟨0, by simp⟩⟩

instance instInhabited (p : ℝ≥0∞) (Ω : Set X) : Inhabited (PartialTransportSpace p Ω) :=
  ⟨0⟩

/-- The underlying measure of `0 : PartialTransportSpace p Ω` is the zero measure. -/
@[simp]
theorem toMeasure_zero (p : ℝ≥0∞) (Ω : Set X) :
    (0 : PartialTransportSpace p Ω).toMeasure = 0 :=
  rfl

/-- Two elements of `PartialTransportSpace p Ω` have finite `wbEDist` whenever `1 ≤ p` and the
ground extended distance is measurable. -/
theorem wbEDist_ne_top {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] {Ω : Set Y}
    (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : PartialTransportSpace p Ω) :
    wbEDist Ω p μ.toMeasure ν.toMeasure ≠ ∞ :=
  wbEDist_ne_top_of_wbEDist_zero_ne_top hd hp μ.wbEDist_zero_ne_top ν.wbEDist_zero_ne_top

end PartialTransportSpace

/-- The unit-mass ball $Wb_p^1(\Omega)$ inside $\mathcal{M}b_p(\Omega)$, consisting of measures
$\mu$ on $\Omega$ with $\mu(\Omega) \le 1$ and $Wb_p(\mu, 0) < \infty$. -/
@[ext]
structure PartialTransportUnitBall (p : ℝ≥0∞) (Ω : Set X) where
  /-- The underlying Borel measure on $\Omega$. -/
  toMeasure : Measure Ω
  /-- Finiteness of the partial transportation distance to the zero measure. -/
  wbEDist_zero_ne_top : wbEDist Ω p toMeasure 0 ≠ ∞
  /-- Total mass at most `1`. -/
  measure_univ_le_one : toMeasure Set.univ ≤ 1

namespace PartialTransportUnitBall

/-- Coercion from `PartialTransportUnitBall p Ω` to `PartialTransportSpace p Ω`. -/
@[coe]
def toPartialTransportSpace {p : ℝ≥0∞} {Ω : Set X}
    (μ : PartialTransportUnitBall p Ω) : PartialTransportSpace p Ω :=
  ⟨μ.toMeasure, μ.wbEDist_zero_ne_top⟩

instance instCoeOut {p : ℝ≥0∞} {Ω : Set X} :
    CoeOut (PartialTransportUnitBall p Ω) (PartialTransportSpace p Ω) :=
  ⟨toPartialTransportSpace⟩

/-- The underlying measure of `μ.toPartialTransportSpace` equals `μ.toMeasure`. -/
@[simp]
theorem toMeasure_toPartialTransportSpace {p : ℝ≥0∞} {Ω : Set X}
    (μ : PartialTransportUnitBall p Ω) :
    μ.toPartialTransportSpace.toMeasure = μ.toMeasure :=
  rfl

/-- The inclusion `PartialTransportUnitBall.toMeasure` into `Measure Ω` is injective. -/
theorem toMeasure_injective {p : ℝ≥0∞} {Ω : Set X} :
    Function.Injective (toMeasure : PartialTransportUnitBall p Ω → Measure Ω) :=
  fun _ _ h ↦ PartialTransportUnitBall.ext h

/-- Every measure in `PartialTransportUnitBall p Ω` is finite. -/
instance isFiniteMeasure_toMeasure {p : ℝ≥0∞} {Ω : Set X}
    (μ : PartialTransportUnitBall p Ω) : IsFiniteMeasure μ.toMeasure :=
  ⟨μ.measure_univ_le_one.trans_lt ENNReal.one_lt_top⟩

instance instZero (p : ℝ≥0∞) (Ω : Set X) : Zero (PartialTransportUnitBall p Ω) :=
  ⟨⟨0, by simp, by simp⟩⟩

instance instInhabited (p : ℝ≥0∞) (Ω : Set X) : Inhabited (PartialTransportUnitBall p Ω) :=
  ⟨0⟩

/-- The underlying measure of `0 : PartialTransportUnitBall p Ω` is the zero measure. -/
@[simp]
theorem toMeasure_zero (p : ℝ≥0∞) (Ω : Set X) :
    (0 : PartialTransportUnitBall p Ω).toMeasure = 0 :=
  rfl

end PartialTransportUnitBall

end PartialTransportSpaces

/-! ### 2. Isometric Embedding `Wb_p^1(Ω) → 2 W_p(Ω*)` -/

section ShortcutHelpers

private lemma ennreal_rpow_add_rpow_le {r : ℝ} (hr : 1 ≤ r) (a b : ℝ≥0∞) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [hr_pos]
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · simp [hr_pos]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ENNReal.zero_rpow_of_pos hr_pos]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [ENNReal.zero_rpow_of_pos hr_pos]
  lift a to ℝ≥0 using ha_top
  lift b to ℝ≥0 using hb_top
  have hsum_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
    have ha_pos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mod_cast ha0))
    have hb_pos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mod_cast hb0))
    linarith
  have ha_le : (a : ℝ) / ((a : ℝ) + (b : ℝ)) ≤ 1 := by
    rw [div_le_one hsum_pos]
    linarith [NNReal.coe_nonneg b]
  have hb_le : (b : ℝ) / ((a : ℝ) + (b : ℝ)) ≤ 1 := by
    rw [div_le_one hsum_pos]
    linarith [NNReal.coe_nonneg a]
  have ha_pow : ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ)) :=
    Real.rpow_le_self_of_le_one (by positivity) ha_le hr
  have hb_pow : ((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r ≤ (b : ℝ) / ((a : ℝ) + (b : ℝ)) :=
    Real.rpow_le_self_of_le_one (by positivity) hb_le hr
  have hreal : (a : ℝ) ^ r + (b : ℝ) ^ r ≤ ((a : ℝ) + (b : ℝ)) ^ r := by
    have hdiv : ((a : ℝ) ^ r + (b : ℝ) ^ r) / ((a : ℝ) + (b : ℝ)) ^ r ≤ 1 := by
      rw [add_div, ← Real.div_rpow (NNReal.coe_nonneg a) hsum_pos.le,
        ← Real.div_rpow (NNReal.coe_nonneg b) hsum_pos.le]
      calc
        ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r + ((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r
            ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ)) + (b : ℝ) / ((a : ℝ) + (b : ℝ)) :=
          add_le_add ha_pow hb_pow
        _ = 1 := by rw [← add_div, div_self hsum_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hsum_pos r)).mp hdiv
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg a) (NNReal.coe_nonneg b),
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg a) hr_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg b) hr_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hsum_pos.le hr_pos.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (NNReal.coe_nonneg a) r)
      (Real.rpow_nonneg (NNReal.coe_nonneg b) r)]
  exact ENNReal.ofReal_le_ofReal hreal

private noncomputable def toShortcut {X : Type*} (Ω : Set X) (x : X) :
    Metric.ShortcutSpace Ω :=
  have := Classical.propDecidable (x ∈ Ω)
  if hx : x ∈ Ω then Metric.ShortcutSpace.ofMem ⟨x, hx⟩ else Metric.ShortcutSpace.boundary

private lemma toShortcut_of_mem {X : Type*} {Ω : Set X} {x : X}
    (hx : x ∈ Ω) :
    toShortcut Ω x = Metric.ShortcutSpace.ofMem ⟨x, hx⟩ := by
  classical
  simp [toShortcut, hx]

private lemma toShortcut_of_notMem {X : Type*} {Ω : Set X} {x : X}
    (hx : x ∉ Ω) :
    toShortcut Ω x = Metric.ShortcutSpace.boundary := by
  classical
  simp [toShortcut, hx]

private lemma measurable_toShortcut {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Ω : Set X} (hΩ : IsOpen Ω) :
    Measurable (toShortcut Ω) := by
  classical
  intro s hs
  have hsub : MeasurableEmbedding (Subtype.val : Ω → X) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hpre : toShortcut Ω ⁻¹' s =
      (Subtype.val '' ((Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) ⁻¹' s)) ∪
        (if Metric.ShortcutSpace.boundary ∈ s then Ωᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Ω
    · have hnot : x ∉ (if Metric.ShortcutSpace.boundary ∈ s then Ωᶜ else ∅) := by
        split_ifs <;> simp [hx]
      simp [toShortcut_of_mem hx, hx, hnot]
    · have hnot : x ∉ Subtype.val ''
          ((Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) ⁻¹' s) := by
        rintro ⟨y, -, hy⟩
        exact hx (hy ▸ y.2)
      simp only [Set.mem_preimage, toShortcut_of_notMem hx, Set.mem_union, hnot, false_or]
      split_ifs with hb <;> simp [hb, hx]
  rw [hpre]
  refine (hsub.measurableSet_image.mpr
    ((Metric.ShortcutSpace.measurable_ofMem Ω) hs)).union ?_
  split_ifs
  · exact hΩ.measurableSet.compl
  · exact MeasurableSet.empty

private def fromShortcut {X : Type*} (Ω : Set X) (x₀ : X) (p : Metric.ShortcutSpace Ω) : X :=
  p.elim x₀ Subtype.val

private lemma measurable_fromShortcut {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (x₀ : X) :
    Measurable (fromShortcut Ω x₀) := by
  classical
  intro s hs
  have hemb : MeasurableEmbedding (Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) :=
    Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  have hpre : fromShortcut Ω x₀ ⁻¹' s =
      (Metric.ShortcutSpace.ofMem '' (Subtype.val ⁻¹' s)) ∪
        (if x₀ ∈ s then {Metric.ShortcutSpace.boundary} else ∅) := by
    ext p
    cases p with
    | ofMem x =>
      simp [fromShortcut]
    | boundary =>
      simp only [Set.mem_preimage, fromShortcut, Metric.ShortcutSpace.elim_boundary, Set.mem_union,
        Set.mem_image, Metric.ShortcutSpace.ofMem_ne_boundary, and_false, exists_false, false_or]
      split_ifs with hx₀ <;> simp [hx₀]
  rw [hpre]
  refine (hemb.measurableSet_image.mpr (measurable_subtype_coe hs)).union ?_
  split_ifs
  · exact Metric.ShortcutSpace.measurableSet_singleton_boundary hΩ hΩc
  · exact MeasurableSet.empty

private lemma partialToShortcut_measure_image_ofMem {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (μ : Measure Ω) (c : ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    ((μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary :
        Measure (Metric.ShortcutSpace Ω))
      (Metric.ShortcutSpace.ofMem '' s)) = μ s := by
  let μ₀ : Measure (Metric.ShortcutSpace Ω) :=
    μ.map Metric.ShortcutSpace.ofMem + c • Measure.dirac Metric.ShortcutSpace.boundary
  change μ₀ (Metric.ShortcutSpace.ofMem '' s) = μ s
  have hemb : MeasurableEmbedding (Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) :=
    Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  have hm : MeasurableSet (Metric.ShortcutSpace.ofMem '' s) := hemb.measurableSet_image.mpr hs
  have hnot : Metric.ShortcutSpace.boundary ∉ Metric.ShortcutSpace.ofMem '' s := by
    rintro ⟨x, -, hx⟩
    exact Metric.ShortcutSpace.ofMem_ne_boundary x hx
  rw [add_apply, Measure.map_apply hemb.measurable hm,
    hemb.injective.preimage_image, smul_apply, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero, add_zero]

/-- **Upper shortcut-Wasserstein comparison bound**: any partial coupling `γ` of `μ` and `ν` on
`Ω` induces a coupling on `Metric.ShortcutSpace Ω` between `μ.map ofMem + c₁ • δ_∂` and
`ν.map ofMem + c₂ • δ_∂` of no larger `L^p` cost, provided `γ (Ωᶜ ×ˢ Ω) + κ = c₁` and
`γ (Ω ×ˢ Ωᶜ) + κ = c₂`. -/
theorem partialToShortcut_upper {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (p : ℝ≥0∞) {μ ν : Measure Ω} {γ : Measure (X × X)} (hγ : IsPartialCoupling Ω γ μ ν)
    {κ c₁ c₂ : ℝ≥0∞}
    (hc₁ : γ (Ωᶜ ×ˢ Ω) + κ = c₁) (hc₂ : γ (Ω ×ˢ Ωᶜ) + κ = c₂) :
    TauCeti.wassersteinEDist p
        (μ.map Metric.ShortcutSpace.ofMem + c₁ • Measure.dirac Metric.ShortcutSpace.boundary)
        (ν.map Metric.ShortcutSpace.ofMem + c₂ • Measure.dirac Metric.ShortcutSpace.boundary) ≤
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ := by
  let S : Set (X × X) := (Ωᶜ ×ˢ Ωᶜ)ᶜ
  have hS : MeasurableSet S := (hΩ.measurableSet.compl.prod hΩ.measurableSet.compl).compl
  let toS : X → Metric.ShortcutSpace Ω := toShortcut Ω
  have htoS : Measurable toS := measurable_toShortcut hΩ
  let fprod : X × X → Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω := Prod.map toS toS
  have hfprod : Measurable fprod := htoS.prodMap htoS
  let γ₀ : Measure (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) := (γ.restrict S).map fprod
  let γ' : Measure (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) :=
    γ₀ + κ • Measure.dirac
      ((Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω),
        (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω))
  have hemb : MeasurableEmbedding (Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) :=
    Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  have hbd_meas : MeasurableSet ({Metric.ShortcutSpace.boundary} : Set (Metric.ShortcutSpace Ω)) :=
    Metric.ShortcutSpace.measurableSet_singleton_boundary hΩ hΩc
  have htoS_pre_compl : toS ⁻¹' {Metric.ShortcutSpace.boundary} = Ωᶜ := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [toS, toShortcut_of_mem, toShortcut_of_notMem, hx]
  let μ₀ : Measure (Metric.ShortcutSpace Ω) :=
    μ.map Metric.ShortcutSpace.ofMem + c₁ • Measure.dirac Metric.ShortcutSpace.boundary
  let ν₀ : Measure (Metric.ShortcutSpace Ω) :=
    ν.map Metric.ShortcutSpace.ofMem + c₂ • Measure.dirac Metric.ShortcutSpace.boundary
  have hfst : γ'.fst = μ₀ := by
    ext A hA
    have hA_split : A = (A \ {Metric.ShortcutSpace.boundary}) ∪
        (A ∩ {Metric.ShortcutSpace.boundary}) := by
      ext q
      by_cases hq : q = Metric.ShortcutSpace.boundary <;> simp [hq]
    have hdisj : Disjoint (A \ {Metric.ShortcutSpace.boundary})
        (A ∩ {Metric.ShortcutSpace.boundary}) :=
      disjoint_sdiff_self_left.mono_right Set.inter_subset_right
    have hm1 : MeasurableSet (A \ {Metric.ShortcutSpace.boundary}) := hA.diff hbd_meas
    have hm2 : MeasurableSet (A ∩ {Metric.ShortcutSpace.boundary}) := hA.inter hbd_meas
    have hagree_diff :
        γ'.fst (A \ {Metric.ShortcutSpace.boundary}) =
          μ₀ (A \ {Metric.ShortcutSpace.boundary}) := by
      let B : Set Ω := Metric.ShortcutSpace.ofMem ⁻¹' (A \ {Metric.ShortcutSpace.boundary})
      have hB : MeasurableSet B := hemb.measurable hm1
      have hA_eq_img : A \ {Metric.ShortcutSpace.boundary} = Metric.ShortcutSpace.ofMem '' B := by
        ext q
        cases q with
        | ofMem x => simp [B]
        | boundary => simp
      have hpre_sub : toS ⁻¹' (A \ {Metric.ShortcutSpace.boundary}) = Subtype.val '' B := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [B, toS, toShortcut_of_mem hx, hx]
        · simp [toS, toShortcut_of_notMem hx, hx]
      have hS_inter : fprod ⁻¹' (Prod.fst ⁻¹' (A \ {Metric.ShortcutSpace.boundary})) ∩ S =
          Prod.fst ⁻¹' (Subtype.val '' B) := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hz, _⟩
          simp only [Set.mem_preimage, fprod, Prod.map_apply] at hz
          rw [← Set.mem_preimage, hpre_sub] at hz
          exact hz
        · intro hz
          rw [Set.mem_preimage] at hz
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_preimage, fprod, Prod.map_apply]
            rw [← Set.mem_preimage, hpre_sub]
            exact hz
          · rcases hz with ⟨w, -, hw⟩
            intro hnot
            exact hnot.1 (hw ▸ w.2)
      have hdirac_zero :
          (κ • Measure.dirac
            ((Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω),
              (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω))).fst
              (A \ {Metric.ShortcutSpace.boundary}) = 0 := by
        rw [Measure.fst_apply hm1, smul_apply,
          Measure.dirac_apply' _ (measurable_fst hm1), Set.indicator_of_notMem (by simp),
          smul_eq_mul, mul_zero]
      rw [Measure.fst_add, add_apply, hdirac_zero, add_zero,
        Measure.fst_apply hm1, Measure.map_apply hfprod (measurable_fst hm1),
        Measure.restrict_apply' hS]
      change γ (fprod ⁻¹' (Prod.fst ⁻¹' (A \ {Metric.ShortcutSpace.boundary})) ∩ S) = _
      have hB_img : MeasurableSet (Subtype.val '' B) :=
        (MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurableSet_image.mpr hB
      rw [hS_inter, ← Measure.fst_apply hB_img,
        ← Measure.restrict_eq_self _ (show Subtype.val '' B ⊆ Ω by rintro x ⟨y, -, rfl⟩; exact y.2),
        hγ.fst_eq, Measure.map_apply measurable_subtype_coe hB_img,
        Subtype.val_injective.preimage_image, hA_eq_img,
        partialToShortcut_measure_image_ofMem hΩ hΩc μ c₁ hB]
    have hagree_bd :
        γ'.fst (A ∩ {Metric.ShortcutSpace.boundary}) =
          μ₀ (A ∩ {Metric.ShortcutSpace.boundary}) := by
      by_cases hmem : Metric.ShortcutSpace.boundary ∈ A
      · have hinter : A ∩ {Metric.ShortcutSpace.boundary} = {Metric.ShortcutSpace.boundary} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
        rw [hinter]
        have hmem_bd :
            ∀ x : X, toS x ∈ ({Metric.ShortcutSpace.boundary} : Set (Metric.ShortcutSpace Ω)) ↔
              x ∈ Ωᶜ := by
          intro x
          rw [← Set.mem_preimage, htoS_pre_compl]
        have hS_bd :
            fprod ⁻¹' (Prod.fst ⁻¹' {Metric.ShortcutSpace.boundary}) ∩ S = Ωᶜ ×ˢ Ω := by
          ext ⟨x, y⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, fprod, Prod.map_apply, hmem_bd,
            Set.mem_compl_iff, Set.mem_prod, S]
          constructor
          · rintro ⟨hx, hxy⟩
            refine ⟨hx, ?_⟩
            by_contra hy
            exact hxy ⟨hx, hy⟩
          · rintro ⟨hx, hy⟩
            exact ⟨hx, fun h ↦ h.2 hy⟩
        rw [Measure.fst_apply hbd_meas, add_apply,
          Measure.map_apply hfprod (measurable_fst hbd_meas), Measure.restrict_apply' hS,
          hS_bd, smul_apply, Measure.dirac_apply' _ (measurable_fst hbd_meas),
          Set.indicator_of_mem (by simp)
            (1 : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → ℝ≥0∞),
          Pi.one_apply, smul_eq_mul, mul_one, hc₁]
        simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply' _ hbd_meas]
        rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one,
          Measure.map_apply hemb.measurable hbd_meas, Metric.ShortcutSpace.ofMem_preimage_boundary,
          measure_empty, zero_add]
      · have hinter : A ∩ {Metric.ShortcutSpace.boundary} = ∅ :=
          Set.inter_singleton_eq_empty.mpr hmem
        simp [hinter]
    rw [hA_split, measure_union hdisj hm2, measure_union hdisj hm2, hagree_diff, hagree_bd]
  have hsnd : γ'.snd = ν₀ := by
    ext A hA
    have hA_split : A = (A \ {Metric.ShortcutSpace.boundary}) ∪
        (A ∩ {Metric.ShortcutSpace.boundary}) := by
      ext q
      by_cases hq : q = Metric.ShortcutSpace.boundary <;> simp [hq]
    have hdisj : Disjoint (A \ {Metric.ShortcutSpace.boundary})
        (A ∩ {Metric.ShortcutSpace.boundary}) :=
      disjoint_sdiff_self_left.mono_right Set.inter_subset_right
    have hm1 : MeasurableSet (A \ {Metric.ShortcutSpace.boundary}) := hA.diff hbd_meas
    have hm2 : MeasurableSet (A ∩ {Metric.ShortcutSpace.boundary}) := hA.inter hbd_meas
    have hagree_diff :
        γ'.snd (A \ {Metric.ShortcutSpace.boundary}) =
          ν₀ (A \ {Metric.ShortcutSpace.boundary}) := by
      let B : Set Ω := Metric.ShortcutSpace.ofMem ⁻¹' (A \ {Metric.ShortcutSpace.boundary})
      have hB : MeasurableSet B := hemb.measurable hm1
      have hA_eq_img : A \ {Metric.ShortcutSpace.boundary} = Metric.ShortcutSpace.ofMem '' B := by
        ext q
        cases q with
        | ofMem x => simp [B]
        | boundary => simp
      have hpre_sub : toS ⁻¹' (A \ {Metric.ShortcutSpace.boundary}) = Subtype.val '' B := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [B, toS, toShortcut_of_mem hx, hx]
        · simp [toS, toShortcut_of_notMem hx, hx]
      have hS_inter : fprod ⁻¹' (Prod.snd ⁻¹' (A \ {Metric.ShortcutSpace.boundary})) ∩ S =
          Prod.snd ⁻¹' (Subtype.val '' B) := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hz, _⟩
          simp only [Set.mem_preimage, fprod, Prod.map_apply] at hz
          rw [← Set.mem_preimage, hpre_sub] at hz
          exact hz
        · intro hz
          rw [Set.mem_preimage] at hz
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_preimage, fprod, Prod.map_apply]
            rw [← Set.mem_preimage, hpre_sub]
            exact hz
          · rcases hz with ⟨w, -, hw⟩
            intro hnot
            exact hnot.2 (hw ▸ w.2)
      have hdirac_zero :
          (κ • Measure.dirac
            ((Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω),
              (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω))).snd
              (A \ {Metric.ShortcutSpace.boundary}) = 0 := by
        rw [Measure.snd_apply hm1, smul_apply,
          Measure.dirac_apply' _ (measurable_snd hm1), Set.indicator_of_notMem (by simp),
          smul_eq_mul, mul_zero]
      rw [Measure.snd_add, add_apply, hdirac_zero, add_zero,
        Measure.snd_apply hm1, Measure.map_apply hfprod (measurable_snd hm1),
        Measure.restrict_apply' hS]
      change γ (fprod ⁻¹' (Prod.snd ⁻¹' (A \ {Metric.ShortcutSpace.boundary})) ∩ S) = _
      have hB_img : MeasurableSet (Subtype.val '' B) :=
        (MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurableSet_image.mpr hB
      rw [hS_inter, ← Measure.snd_apply hB_img,
        ← Measure.restrict_eq_self _ (show Subtype.val '' B ⊆ Ω by rintro x ⟨y, -, rfl⟩; exact y.2),
        hγ.snd_eq, Measure.map_apply measurable_subtype_coe hB_img,
        Subtype.val_injective.preimage_image, hA_eq_img,
        partialToShortcut_measure_image_ofMem hΩ hΩc ν c₂ hB]
    have hagree_bd :
        γ'.snd (A ∩ {Metric.ShortcutSpace.boundary}) =
          ν₀ (A ∩ {Metric.ShortcutSpace.boundary}) := by
      by_cases hmem : Metric.ShortcutSpace.boundary ∈ A
      · have hinter : A ∩ {Metric.ShortcutSpace.boundary} = {Metric.ShortcutSpace.boundary} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
        rw [hinter]
        have hmem_bd :
            ∀ x : X, toS x ∈ ({Metric.ShortcutSpace.boundary} : Set (Metric.ShortcutSpace Ω)) ↔
              x ∈ Ωᶜ := by
          intro x
          rw [← Set.mem_preimage, htoS_pre_compl]
        have hS_bd :
            fprod ⁻¹' (Prod.snd ⁻¹' {Metric.ShortcutSpace.boundary}) ∩ S = Ω ×ˢ Ωᶜ := by
          ext ⟨x, y⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, fprod, Prod.map_apply, hmem_bd,
            Set.mem_compl_iff, Set.mem_prod, S]
          constructor
          · rintro ⟨hy, hxy⟩
            refine ⟨?_, hy⟩
            by_contra hx
            exact hxy ⟨hx, hy⟩
          · rintro ⟨hx, hy⟩
            exact ⟨hy, fun h ↦ h.1 hx⟩
        rw [Measure.snd_apply hbd_meas, add_apply,
          Measure.map_apply hfprod (measurable_snd hbd_meas), Measure.restrict_apply' hS,
          hS_bd, smul_apply, Measure.dirac_apply' _ (measurable_snd hbd_meas),
          Set.indicator_of_mem (by simp)
            (1 : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → ℝ≥0∞),
          Pi.one_apply, smul_eq_mul, mul_one, hc₂]
        simp only [ν₀, add_apply, smul_apply, Measure.dirac_apply' _ hbd_meas]
        rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one,
          Measure.map_apply hemb.measurable hbd_meas, Metric.ShortcutSpace.ofMem_preimage_boundary,
          measure_empty, zero_add]
      · have hinter : A ∩ {Metric.ShortcutSpace.boundary} = ∅ :=
          Set.inter_singleton_eq_empty.mpr hmem
        simp [hinter]
    rw [hA_split, measure_union hdisj hm2, measure_union hdisj hm2, hagree_diff, hagree_bd]
  have hcoup : TauCeti.IsCoupling γ' μ₀ ν₀ := ⟨hfst, hsnd⟩
  change TauCeti.wassersteinEDist p μ₀ ν₀ ≤ _
  refine (TauCeti.wassersteinEDist_le hcoup p).trans ?_
  have hd_scut : Measurable fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
      edist w.1 w.2 := by
    have : SecondCountableTopology (Metric.ShortcutSpace Ω) :=
      UniformSpace.secondCountable_of_separable _
    exact measurable_edist
  let D : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) := {w | edist w.1 w.2 ≠ 0}
  have hD : MeasurableSet D := hd_scut (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hdirac_D :
      (κ • Measure.dirac
        ((Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω),
          (Metric.ShortcutSpace.boundary : Metric.ShortcutSpace Ω))) D = 0 := by
    rw [smul_apply, Measure.dirac_apply' _ hD,
      Set.indicator_of_notMem (by simp [D]), smul_eq_mul, mul_zero]
  have hind :
      D.indicator (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦ edist w.1 w.2) =
        fun w ↦ edist w.1 w.2 := by
    funext w
    by_cases hw : edist w.1 w.2 = 0
    · rw [Set.indicator_of_notMem (by simpa [D] using hw), hw]
    · exact Set.indicator_of_mem hw _
  have hpt : ∀ z ∈ S, edist (fprod z).1 (fprod z).2 ≤ edist z.1 z.2 := by
    rintro ⟨x, y⟩ hxy
    simp only [fprod, Prod.map_apply, toS]
    by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
    · rw [toShortcut_of_mem hx, toShortcut_of_mem hy, edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.ShortcutSpace.dist_ofMem_le ⟨x, hx⟩ ⟨y, hy⟩)
    · rw [toShortcut_of_mem hx, toShortcut_of_notMem hy, edist_dist, edist_dist,
        Metric.ShortcutSpace.dist_ofMem_boundary]
      exact ENNReal.ofReal_le_ofReal (Metric.infDist_le_dist_of_mem hy)
    · rw [toShortcut_of_notMem hx, toShortcut_of_mem hy, edist_dist, edist_dist,
        Metric.ShortcutSpace.dist_boundary_ofMem, dist_comm x y]
      exact ENNReal.ofReal_le_ofReal (Metric.infDist_le_dist_of_mem hx)
    · exact absurd ⟨hx, hy⟩ hxy
  calc
    eLpNorm (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦ edist w.1 w.2) p γ'
        = eLpNorm (D.indicator (fun w ↦ edist w.1 w.2)) p γ' := by rw [hind]
    _ = eLpNorm (fun w ↦ edist w.1 w.2) p (γ'.restrict D) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
    _ = eLpNorm (fun w ↦ edist w.1 w.2) p (γ₀.restrict D) := by
        simp [γ', Measure.restrict_add, Measure.restrict_eq_zero.mpr hdirac_D]
    _ = eLpNorm (D.indicator (fun w ↦ edist w.1 w.2)) p γ₀ :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet).symm
    _ = eLpNorm (fun w ↦ edist w.1 w.2) p γ₀ := by rw [hind]
    _ = eLpNorm (fun z : X × X ↦ edist (fprod z).1 (fprod z).2) p (γ.restrict S) :=
        eLpNorm_map_measure hd_scut.aestronglyMeasurable hfprod.aemeasurable
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (γ.restrict S) := by
        refine eLpNorm_mono_eNorm_ae (hd_scut.comp hfprod).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hS] with z hz
        simpa only [eNorm_eq_self] using hpt z hz
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ := eLpNorm_restrict_le _ _ _ _

/-- **Lower shortcut-Wasserstein comparison bound**: for any open proper `Ω ⊆ X` in a separable
pseudometric space `X`, `1 ≤ p ≤ ∞`, and arbitrary boundary masses `c₁, c₂ : ℝ≥0∞`, the partial
transportation distance `wbEDist Ω p μ ν` is bounded above by the ordinary `p`-Wasserstein distance
between `μ.map ofMem + c₁ • δ_∂` and `ν.map ofMem + c₂ • δ_∂` on `Metric.ShortcutSpace Ω`. -/
theorem partialToShortcut_lower {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν : Measure Ω) (c₁ c₂ : ℝ≥0∞) :
    wbEDist Ω p μ ν ≤
      TauCeti.wassersteinEDist p
        (μ.map Metric.ShortcutSpace.ofMem + c₁ • Measure.dirac Metric.ShortcutSpace.boundary)
        (ν.map Metric.ShortcutSpace.ofMem + c₂ • Measure.dirac Metric.ShortcutSpace.boundary) := by
  let μ₀ : Measure (Metric.ShortcutSpace Ω) :=
    μ.map Metric.ShortcutSpace.ofMem + c₁ • Measure.dirac Metric.ShortcutSpace.boundary
  let ν₀ : Measure (Metric.ShortcutSpace Ω) :=
    ν.map Metric.ShortcutSpace.ofMem + c₂ • Measure.dirac Metric.ShortcutSpace.boundary
  change wbEDist Ω p μ ν ≤ TauCeti.wassersteinEDist p μ₀ ν₀
  refine TauCeti.le_wassersteinEDist fun γ hγ ↦ ?_
  by_cases hC_top : eLpNorm (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
      edist w.1 w.2) p γ = ∞
  · rw [hC_top]
    exact le_top
  set C : ℝ≥0∞ := eLpNorm (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
    edist w.1 w.2) p γ
  have hd_X : Measurable fun z : X × X ↦ edist z.1 z.2 := by
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    exact measurable_edist
  have hd_scut : Measurable fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
      edist w.1 w.2 := by
    have : SecondCountableTopology (Metric.ShortcutSpace Ω) :=
      UniformSpace.secondCountable_of_separable _
    exact measurable_edist
  have hemb : MeasurableEmbedding (Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω) :=
    Metric.ShortcutSpace.measurableEmbedding_ofMem hΩ hΩc
  let R : Set (Metric.ShortcutSpace Ω) := Set.range Metric.ShortcutSpace.ofMem
  have hR : MeasurableSet R := Metric.ShortcutSpace.measurableSet_range_ofMem hΩ hΩc
  let E : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) :=
    Prod.map (Metric.ShortcutSpace.ofMem : Ω → Metric.ShortcutSpace Ω)
      Metric.ShortcutSpace.ofMem ''
      {q : Ω × Ω | dist (Metric.ShortcutSpace.ofMem q.1) (Metric.ShortcutSpace.ofMem q.2) =
        dist q.1 q.2}
  have hE : MeasurableSet E := Metric.ShortcutSpace.measurableSet_image_eq_dist_set hΩ hΩc
  let S₁ : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) := E
  let S₂ : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) := (R ×ˢ Set.univ) \ E
  let S₃ : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω) := (Set.univ ×ˢ R) \ E
  have hS₁ : MeasurableSet S₁ := hE
  have hS₂ : MeasurableSet S₂ := (hR.prod MeasurableSet.univ).diff hE
  have hS₃ : MeasurableSet S₃ := (MeasurableSet.univ.prod hR).diff hE
  have hE_sub_fst : E ⊆ R ×ˢ Set.univ := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨⟨q.1, rfl⟩, Set.mem_univ _⟩
  have hE_sub_snd : E ⊆ Set.univ ×ˢ R := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨Set.mem_univ _, ⟨q.2, rfl⟩⟩
  have hS₁₂_union : S₁ ∪ S₂ = R ×ˢ Set.univ := Set.union_sdiff_cancel hE_sub_fst
  have hS₁₃_union : S₁ ∪ S₃ = Set.univ ×ˢ R := Set.union_sdiff_cancel hE_sub_snd
  have hS₁₂_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
  have hS₁₃_disj : Disjoint S₁ S₃ := disjoint_sdiff_self_right
  let x₀ : X := hΩc.some
  let fromS : Metric.ShortcutSpace Ω → X := fromShortcut Ω x₀
  have hfromS : Measurable fromS := measurable_fromShortcut hΩ hΩc x₀
  have hfromS_mem_iff : ∀ p : Metric.ShortcutSpace Ω, fromS p ∈ Ω ↔ p ∈ R := by
    intro q
    cases q with
    | ofMem x => simp [fromS, fromShortcut, R, x.2]
    | boundary =>
      have hx₀ : x₀ ∉ Ω := hΩc.some_mem
      simp [fromS, fromShortcut, R, hx₀]
  have hbound_eps : ∀ ε : ℝ, 0 < ε → wbEDist Ω p μ ν ≤ ENNReal.ofReal (1 + ε) * C := by
    intro ε hε
    obtain ⟨c, hc_meas, -, hc_compl, hc_dist⟩ :=
      Metric.exists_measurable_approx_nearest_compl hΩ hΩc hε
    let φ₀ : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → X × X := Prod.map fromS fromS
    let φ₁ : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → X × X :=
      fun w ↦ (fromS w.1, c (fromS w.1))
    let φ₂ : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → X × X :=
      fun w ↦ (c (fromS w.2), fromS w.2)
    have hφ₀ : Measurable φ₀ := hfromS.prodMap hfromS
    have hφ₁ : Measurable φ₁ :=
      (hfromS.comp measurable_fst).prodMk (hc_meas.comp (hfromS.comp measurable_fst))
    have hφ₂ : Measurable φ₂ :=
      (hc_meas.comp (hfromS.comp measurable_snd)).prodMk (hfromS.comp measurable_snd)
    let γ' : Measure (X × X) :=
      (γ.restrict S₁).map φ₀ + (γ.restrict S₂).map φ₁ + (γ.restrict S₃).map φ₂
    have hγ'_fst : γ'.fst.restrict Ω = μ.map Subtype.val := by
      ext A hA
      rw [Measure.restrict_apply hA]
      have hAΩ : MeasurableSet (A ∩ Ω) := hA.inter hΩ.measurableSet
      have h3_zero : ((γ.restrict S₃).map φ₂).fst (A ∩ Ω) = 0 := by
        rw [Measure.fst_apply hAΩ, Measure.map_apply hφ₂ (measurable_fst hAΩ),
          Measure.restrict_apply' hS₃]
        have hempty : φ₂ ⁻¹' (Prod.fst ⁻¹' (A ∩ Ω)) ∩ S₃ = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw, -⟩
          exact hc_compl (fromS w.2) hw.2
        rw [hempty, measure_empty]
      have hfst_sum :
          γ'.fst (A ∩ Ω) =
            ((γ.restrict S₁).map φ₀).fst (A ∩ Ω) + ((γ.restrict S₂).map φ₁).fst (A ∩ Ω) := by
        rw [Measure.fst_add, Measure.fst_add, add_apply, add_apply, h3_zero, add_zero]
      have hpre_eq : ∀ T : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω),
          (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦ fromS w.1) ⁻¹'
            (A ∩ Ω) ∩ T =
          {w | w.1 ∈ R ∧ fromS w.1 ∈ A} ∩ T := fun T ↦ by
        ext w
        simp [hfromS_mem_iff, and_comm]
      rw [hfst_sum, Measure.fst_apply hAΩ, Measure.fst_apply hAΩ,
        Measure.map_apply hφ₀ (measurable_fst hAΩ), Measure.map_apply hφ₁ (measurable_fst hAΩ),
        Measure.restrict_apply' hS₁, Measure.restrict_apply' hS₂]
      change γ ((fun w ↦ fromS w.1) ⁻¹' (A ∩ Ω) ∩ S₁) +
          γ ((fun w ↦ fromS w.1) ⁻¹' (A ∩ Ω) ∩ S₂) = _
      rw [hpre_eq S₁, hpre_eq S₂]
      have hm_set : MeasurableSet {w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω |
          w.1 ∈ R ∧ fromS w.1 ∈ A} :=
        (measurable_fst hR).inter ((hfromS.comp measurable_fst) hA)
      have hdisj_terms : Disjoint ({w | w.1 ∈ R ∧ fromS w.1 ∈ A} ∩ S₁)
          ({w | w.1 ∈ R ∧ fromS w.1 ∈ A} ∩ S₂) :=
        hS₁₂_disj.mono Set.inter_subset_right Set.inter_subset_right
      rw [← measure_union hdisj_terms (hm_set.inter hS₂), ← Set.inter_union_distrib_left,
        hS₁₂_union]
      have himg_eq :
          {w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω |
              w.1 ∈ R ∧ fromS w.1 ∈ A} ∩ (R ×ˢ Set.univ) =
            Prod.fst ⁻¹' (Metric.ShortcutSpace.ofMem '' (Subtype.val ⁻¹' A)) := by
        ext ⟨p, q⟩
        cases p with
        | ofMem x => simp [R, fromS, fromShortcut]
        | boundary => simp [R]
      rw [himg_eq, ← Measure.fst_apply (hemb.measurableSet_image.mpr (measurable_subtype_coe hA)),
        hγ.fst_eq, partialToShortcut_measure_image_ofMem hΩ hΩc μ c₁ (measurable_subtype_coe hA),
        Measure.map_apply measurable_subtype_coe hA]
    have hγ'_snd : γ'.snd.restrict Ω = ν.map Subtype.val := by
      ext A hA
      rw [Measure.restrict_apply hA]
      have hAΩ : MeasurableSet (A ∩ Ω) := hA.inter hΩ.measurableSet
      have h2_zero : ((γ.restrict S₂).map φ₁).snd (A ∩ Ω) = 0 := by
        rw [Measure.snd_apply hAΩ, Measure.map_apply hφ₁ (measurable_snd hAΩ),
          Measure.restrict_apply' hS₂]
        have hempty : φ₁ ⁻¹' (Prod.snd ⁻¹' (A ∩ Ω)) ∩ S₂ = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw, -⟩
          exact hc_compl (fromS w.1) hw.2
        rw [hempty, measure_empty]
      have hsnd_sum :
          γ'.snd (A ∩ Ω) =
            ((γ.restrict S₁).map φ₀).snd (A ∩ Ω) + ((γ.restrict S₃).map φ₂).snd (A ∩ Ω) := by
        rw [Measure.snd_add, Measure.snd_add, add_apply, add_apply, h2_zero, add_zero]
      have hpre_eq : ∀ T : Set (Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω),
          (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦ fromS w.2) ⁻¹'
            (A ∩ Ω) ∩ T =
          {w | w.2 ∈ R ∧ fromS w.2 ∈ A} ∩ T := fun T ↦ by
        ext w
        simp [hfromS_mem_iff, and_comm]
      rw [hsnd_sum, Measure.snd_apply hAΩ, Measure.snd_apply hAΩ,
        Measure.map_apply hφ₀ (measurable_snd hAΩ), Measure.map_apply hφ₂ (measurable_snd hAΩ),
        Measure.restrict_apply' hS₁, Measure.restrict_apply' hS₃]
      change γ ((fun w ↦ fromS w.2) ⁻¹' (A ∩ Ω) ∩ S₁) +
          γ ((fun w ↦ fromS w.2) ⁻¹' (A ∩ Ω) ∩ S₃) = _
      rw [hpre_eq S₁, hpre_eq S₃]
      have hm_set : MeasurableSet {w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω |
          w.2 ∈ R ∧ fromS w.2 ∈ A} :=
        (measurable_snd hR).inter ((hfromS.comp measurable_snd) hA)
      have hdisj_terms : Disjoint ({w | w.2 ∈ R ∧ fromS w.2 ∈ A} ∩ S₁)
          ({w | w.2 ∈ R ∧ fromS w.2 ∈ A} ∩ S₃) :=
        hS₁₃_disj.mono Set.inter_subset_right Set.inter_subset_right
      rw [← measure_union hdisj_terms (hm_set.inter hS₃), ← Set.inter_union_distrib_left,
        hS₁₃_union]
      have himg_eq :
          {w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω |
              w.2 ∈ R ∧ fromS w.2 ∈ A} ∩ (Set.univ ×ˢ R) =
            Prod.snd ⁻¹' (Metric.ShortcutSpace.ofMem '' (Subtype.val ⁻¹' A)) := by
        ext ⟨p, q⟩
        cases q with
        | ofMem y => simp [R, fromS, fromShortcut]
        | boundary => simp [R]
      rw [himg_eq, ← Measure.snd_apply (hemb.measurableSet_image.mpr (measurable_subtype_coe hA)),
        hγ.snd_eq, partialToShortcut_measure_image_ofMem hΩ hΩc ν c₂ (measurable_subtype_coe hA),
        Measure.map_apply measurable_subtype_coe hA]
    have hγ'_coup : IsPartialCoupling Ω γ' μ ν := ⟨hγ'_fst, hγ'_snd⟩
    refine (wbEDist_le hγ'_coup p).trans ?_
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have h1_S₁ : ∀ w ∈ S₁, edist (φ₀ w).1 (φ₀ w).2 = edist w.1 w.2 := by
      rintro w ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Set.mem_ofPred_eq] at hxy
      simp only [φ₀, fromS, fromShortcut, Prod.map_apply, Metric.ShortcutSpace.elim_ofMem,
        edist_dist]
      exact congrArg ENNReal.ofReal hxy.symm
    have h_S₂_bd : ∀ x : Ω,
        edist x.1 (c x.1) ≤ ENNReal.ofReal (1 + ε) * edist (Metric.ShortcutSpace.ofMem x)
          Metric.ShortcutSpace.boundary := by
      intro x
      rw [edist_dist, edist_dist, Metric.ShortcutSpace.dist_ofMem_boundary,
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (hc_dist x.1 x.2)
    have h_S₃_bd : ∀ y : Ω,
        edist (c y.1) y.1 ≤ ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary
          (Metric.ShortcutSpace.ofMem y) := by
      intro y
      rw [edist_comm, edist_dist, edist_dist, Metric.ShortcutSpace.dist_boundary_ofMem,
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (hc_dist y.1 y.2)
    have h2_S₂ : ∀ w ∈ S₂,
        edist (φ₁ w).1 (φ₁ w).2 ≤
          ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary := by
      rintro ⟨p₁, p₂⟩ ⟨⟨⟨x, hx⟩, -⟩, -⟩
      dsimp only at hx
      rw [← hx]
      simpa [φ₁, fromS, fromShortcut] using h_S₂_bd x
    have h3_S₃ : ∀ w ∈ S₃,
        edist (φ₂ w).1 (φ₂ w).2 ≤
          ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2 := by
      rintro ⟨p₁, p₂⟩ ⟨⟨-, ⟨y, hy⟩⟩, -⟩
      dsimp only at hy
      rw [← hy]
      simpa [φ₂, fromS, fromShortcut] using h_S₃_bd y
    have h_inter_eq : ∀ w ∈ (R ×ˢ R) \ E,
        edist w.1 Metric.ShortcutSpace.boundary + edist Metric.ShortcutSpace.boundary w.2 =
          edist w.1 w.2 := by
      rintro ⟨p₁, p₂⟩ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hnotE⟩
      dsimp only at hx hy
      rw [← hx, ← hy] at hnotE ⊢
      have hne :
          dist (Metric.ShortcutSpace.ofMem x) (Metric.ShortcutSpace.ofMem y) ≠ dist x y :=
        fun heq ↦ hnotE ⟨(x, y), heq, rfl⟩
      rw [Metric.ShortcutSpace.dist_ofMem_ofMem, Subtype.dist_eq] at hne
      have hmin :
          min (dist x.1 y.1) (Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ) =
            Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ := by
        rcases min_cases (dist x.1 y.1) (Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ) with
          ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne
        · exact h
      rw [edist_dist, edist_dist, edist_dist,
        Metric.ShortcutSpace.dist_ofMem_boundary, Metric.ShortcutSpace.dist_boundary_ofMem,
        Metric.ShortcutSpace.dist_ofMem_ofMem, hmin,
        ENNReal.ofReal_add Metric.infDist_nonneg Metric.infDist_nonneg]
    have hbd_S₂ : ∀ w ∈ S₂, edist w.1 Metric.ShortcutSpace.boundary ≤ edist w.1 w.2 := by
      rintro ⟨p₁, p₂⟩ ⟨⟨⟨x, hx⟩, -⟩, hnotE⟩
      dsimp only at hx
      rw [← hx] at hnotE ⊢
      cases p₂ with
      | boundary => exact le_rfl
      | ofMem y =>
        have hmem : (Metric.ShortcutSpace.ofMem x, Metric.ShortcutSpace.ofMem y) ∈ (R ×ˢ R) \ E :=
          ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, hnotE⟩
        exact le_self_add.trans_eq (h_inter_eq _ hmem)
    have hbd_S₃ : ∀ w ∈ S₃, edist Metric.ShortcutSpace.boundary w.2 ≤ edist w.1 w.2 := by
      rintro ⟨p₁, p₂⟩ ⟨⟨-, ⟨y, hy⟩⟩, hnotE⟩
      dsimp only at hy
      rw [← hy] at hnotE ⊢
      cases p₁ with
      | boundary => exact le_rfl
      | ofMem x =>
        have hmem : (Metric.ShortcutSpace.ofMem x, Metric.ShortcutSpace.ofMem y) ∈ (R ×ˢ R) \ E :=
          ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, hnotE⟩
        exact le_add_self.trans_eq (h_inter_eq _ hmem)
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hd_X.aestronglyMeasurable]
      have hC_ess : eLpNormEssSup (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
          edist w.1 w.2) γ = C :=
        (eLpNorm_exponent_top hd_scut.aestronglyMeasurable).symm
      have hγ_ae : ∀ᵐ w ∂γ, edist w.1 w.2 ≤ C := by
        simpa [hC_ess] using ae_le_eLpNormEssSup
          (f := fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦ edist w.1 w.2) (μ := γ)
      have hB : MeasurableSet {z : X × X | edist z.1 z.2 ≤ ENNReal.ofReal (1 + ε) * C} :=
        measurableSet_le hd_X measurable_const
      have hpiece1 : ∀ᵐ z ∂((γ.restrict S₁).map φ₀),
          edist z.1 z.2 ≤ ENNReal.ofReal (1 + ε) * C := by
        rw [ae_map_iff hφ₀.aemeasurable hB, ae_restrict_iff' hS₁]
        filter_upwards [hγ_ae] with w hw hwS
        calc
          edist (φ₀ w).1 (φ₀ w).2 = edist w.1 w.2 := h1_S₁ w hwS
          _ ≤ 1 * C := by simpa using hw
          _ ≤ ENNReal.ofReal (1 + ε) * C := mul_le_mul_left h1_le C
      have hpiece2 : ∀ᵐ z ∂((γ.restrict S₂).map φ₁),
          edist z.1 z.2 ≤ ENNReal.ofReal (1 + ε) * C := by
        rw [ae_map_iff hφ₁.aemeasurable hB, ae_restrict_iff' hS₂]
        filter_upwards [hγ_ae] with w hw hwS
        exact (h2_S₂ w hwS).trans (mul_le_mul_right ((hbd_S₂ w hwS).trans hw) _)
      have hpiece3 : ∀ᵐ z ∂((γ.restrict S₃).map φ₂),
          edist z.1 z.2 ≤ ENNReal.ofReal (1 + ε) * C := by
        rw [ae_map_iff hφ₂.aemeasurable hB, ae_restrict_iff' hS₃]
        filter_upwards [hγ_ae] with w hw hwS
        exact (h3_S₃ w hwS).trans (mul_le_mul_right ((hbd_S₃ w hwS).trans hw) _)
      have hae_γ' : ∀ᵐ z ∂γ', edist z.1 z.2 ≤ ENNReal.ofReal (1 + ε) * C := by
        simp only [γ', ae_add_measure_iff]
        exact ⟨⟨hpiece1, hpiece2⟩, hpiece3⟩
      exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using hae_γ')
    · set r : ℝ := p.toReal
      have hr : 1 ≤ r := by
        simpa [r] using ENNReal.toReal_mono hp_top hp
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hr_inv_nonneg : 0 ≤ 1 / r := one_div_nonneg.mpr hr_pos.le
      have heLp_γ' :
          eLpNorm (fun z : X × X ↦ edist z.1 z.2) p γ' =
            (∫⁻ z : X × X, edist z.1 z.2 ^ r ∂γ') ^ (1 / r) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hd_X.aestronglyMeasurable]
        simp [r]
      have hC_eq :
          C = (∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
            edist w.1 w.2 ^ r ∂γ) ^ (1 / r) := by
        rw [show C = eLpNorm (fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
          edist w.1 w.2) p γ from rfl,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hd_scut.aestronglyMeasurable]
        simp [r]
      have hsplit_γ' :
          ∫⁻ z : X × X, edist z.1 z.2 ^ r ∂γ' =
            (∫⁻ w in S₁, edist (φ₀ w).1 (φ₀ w).2 ^ r ∂γ) +
              (∫⁻ w in S₂, edist (φ₁ w).1 (φ₁ w).2 ^ r ∂γ) +
              (∫⁻ w in S₃, edist (φ₂ w).1 (φ₂ w).2 ^ r ∂γ) := by
        simp only [γ', lintegral_add_measure]
        rw [lintegral_map (hd_X.pow_const r) hφ₀,
          lintegral_map (hd_X.pow_const r) hφ₁,
          lintegral_map (hd_X.pow_const r) hφ₂]
      let g : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω → ℝ≥0∞ :=
        fun w ↦ (ENNReal.ofReal (1 + ε) * edist w.1 w.2) ^ r
      have hterm1 : ∫⁻ w in S₁, edist (φ₀ w).1 (φ₀ w).2 ^ r ∂γ ≤ ∫⁻ w in S₁, g w ∂γ := by
        refine setLIntegral_mono' hS₁ fun w hw ↦ ?_
        rw [h1_S₁ w hw]
        refine ENNReal.rpow_le_rpow ?_ hr_pos.le
        simpa using mul_le_mul_left h1_le (edist w.1 w.2)
      have hterm2 :
          ∫⁻ w in S₂, edist (φ₁ w).1 (φ₁ w).2 ^ r ∂γ ≤
            (∫⁻ w in S₂ \ S₃, g w ∂γ) +
              ∫⁻ w in S₂ ∩ S₃,
                (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r ∂γ := by
        have hstep :
            ∫⁻ w in S₂, edist (φ₁ w).1 (φ₁ w).2 ^ r ∂γ ≤
              ∫⁻ w in S₂,
                (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r ∂γ :=
          setLIntegral_mono' hS₂ fun w hw ↦ ENNReal.rpow_le_rpow (h2_S₂ w hw) hr_pos.le
        refine hstep.trans ?_
        nth_rewrite 1 [← Set.sdiff_union_inter S₂ S₃]
        rw [lintegral_union (hS₂.inter hS₃) disjoint_sdiff_inter]
        refine add_le_add (setLIntegral_mono' (hS₂.diff hS₃) fun w hw ↦ ?_) le_rfl
        exact ENNReal.rpow_le_rpow (mul_le_mul_right (hbd_S₂ w hw.1) _) hr_pos.le
      have hterm3 :
          ∫⁻ w in S₃, edist (φ₂ w).1 (φ₂ w).2 ^ r ∂γ ≤
            (∫⁻ w in S₃ \ S₂, g w ∂γ) +
              ∫⁻ w in S₂ ∩ S₃,
                (ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2) ^ r ∂γ := by
        have hstep :
            ∫⁻ w in S₃, edist (φ₂ w).1 (φ₂ w).2 ^ r ∂γ ≤
              ∫⁻ w in S₃,
                (ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2) ^ r ∂γ :=
          setLIntegral_mono' hS₃ fun w hw ↦ ENNReal.rpow_le_rpow (h3_S₃ w hw) hr_pos.le
        refine hstep.trans ?_
        nth_rewrite 1 [← Set.sdiff_union_inter S₃ S₂]
        rw [lintegral_union (hS₃.inter hS₂) disjoint_sdiff_inter, Set.inter_comm S₃ S₂]
        refine add_le_add (setLIntegral_mono' (hS₃.diff hS₂) fun w hw ↦ ?_) le_rfl
        exact ENNReal.rpow_le_rpow (mul_le_mul_right (hbd_S₃ w hw.1) _) hr_pos.le
      have hS₂₃_eq : S₂ ∩ S₃ = (R ×ˢ R) \ E := by
        ext ⟨p₁, p₂⟩
        simp only [S₂, S₃, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_prod, Set.mem_univ,
          true_and, and_true]
        tauto
      have hmeas_b1 :
          Measurable fun w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
            (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r :=
        (measurable_const.mul (hd_scut.comp (measurable_fst.prodMk measurable_const))).pow_const r
      have hinter_sum :
          (∫⁻ w in S₂ ∩ S₃,
            (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r ∂γ) +
          (∫⁻ w in S₂ ∩ S₃,
            (ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2) ^ r ∂γ) ≤
          ∫⁻ w in S₂ ∩ S₃, g w ∂γ := by
        rw [← lintegral_add_left hmeas_b1]
        refine setLIntegral_mono' (hS₂.inter hS₃) fun w hw ↦ ?_
        rw [hS₂₃_eq] at hw
        calc
          (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r +
              (ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2) ^ r
              ≤ (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary +
                  ENNReal.ofReal (1 + ε) * edist Metric.ShortcutSpace.boundary w.2) ^ r :=
            ennreal_rpow_add_rpow_le hr _ _
          _ = (ENNReal.ofReal (1 + ε) *
                (edist w.1 Metric.ShortcutSpace.boundary +
                  edist Metric.ShortcutSpace.boundary w.2)) ^ r := by
            rw [← mul_add]
          _ = g w := by
            rw [h_inter_eq w hw]
      have hdisj_23_inter : Disjoint ((S₂ \ S₃) ∪ (S₃ \ S₂)) (S₂ ∩ S₃) :=
        Disjoint.union_left disjoint_sdiff_inter
          (disjoint_sdiff_inter.mono_right (Set.inter_comm S₂ S₃ ▸ le_rfl))
      have hdisj_1_rest : Disjoint S₁ (((S₂ \ S₃) ∪ (S₃ \ S₂)) ∪ (S₂ ∩ S₃)) :=
        Disjoint.union_right
          (Disjoint.union_right (hS₁₂_disj.mono_right Set.sdiff_subset)
            (hS₁₃_disj.mono_right Set.sdiff_subset))
          (hS₁₂_disj.mono_right Set.inter_subset_left)
      have hunion_sum :
          (∫⁻ w in S₁, g w ∂γ) + (∫⁻ w in S₂ \ S₃, g w ∂γ) +
            (∫⁻ w in S₃ \ S₂, g w ∂γ) + (∫⁻ w in S₂ ∩ S₃, g w ∂γ) ≤
          ∫⁻ w, g w ∂γ := by
        have h1 :
            (∫⁻ w in S₂ \ S₃, g w ∂γ) + (∫⁻ w in S₃ \ S₂, g w ∂γ) =
              ∫⁻ w in (S₂ \ S₃) ∪ (S₃ \ S₂), g w ∂γ :=
          (lintegral_union (hS₃.diff hS₂) disjoint_sdiff_sdiff).symm
        have h2 :
            (∫⁻ w in (S₂ \ S₃) ∪ (S₃ \ S₂), g w ∂γ) + (∫⁻ w in S₂ ∩ S₃, g w ∂γ) =
              ∫⁻ w in ((S₂ \ S₃) ∪ (S₃ \ S₂)) ∪ (S₂ ∩ S₃), g w ∂γ :=
          (lintegral_union (hS₂.inter hS₃) hdisj_23_inter).symm
        have h3 :
            (∫⁻ w in S₁, g w ∂γ) +
              (∫⁻ w in ((S₂ \ S₃) ∪ (S₃ \ S₂)) ∪ (S₂ ∩ S₃), g w ∂γ) =
              ∫⁻ w in S₁ ∪ (((S₂ \ S₃) ∪ (S₃ \ S₂)) ∪ (S₂ ∩ S₃)), g w ∂γ :=
          (lintegral_union
            (((hS₂.diff hS₃).union (hS₃.diff hS₂)).union (hS₂.inter hS₃)) hdisj_1_rest).symm
        calc
          (∫⁻ w in S₁, g w ∂γ) + (∫⁻ w in S₂ \ S₃, g w ∂γ) +
              (∫⁻ w in S₃ \ S₂, g w ∂γ) + (∫⁻ w in S₂ ∩ S₃, g w ∂γ)
              = (∫⁻ w in S₁, g w ∂γ) +
                  ((∫⁻ w in (S₂ \ S₃) ∪ (S₃ \ S₂), g w ∂γ) +
                    (∫⁻ w in S₂ ∩ S₃, g w ∂γ)) := by
            rw [← h1]
            ac_rfl
          _ = ∫⁻ w in S₁ ∪ (((S₂ \ S₃) ∪ (S₃ \ S₂)) ∪ (S₂ ∩ S₃)), g w ∂γ := by
            rw [h2, h3]
          _ ≤ ∫⁻ w, g w ∂γ := setLIntegral_le_lintegral _ _
      have hint_bound :
          ∫⁻ z : X × X, edist z.1 z.2 ^ r ∂γ' ≤
            ENNReal.ofReal (1 + ε) ^ r *
              ∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
                edist w.1 w.2 ^ r ∂γ := by
        calc
          ∫⁻ z : X × X, edist z.1 z.2 ^ r ∂γ'
              = (∫⁻ w in S₁, edist (φ₀ w).1 (φ₀ w).2 ^ r ∂γ) +
                  (∫⁻ w in S₂, edist (φ₁ w).1 (φ₁ w).2 ^ r ∂γ) +
                  (∫⁻ w in S₃, edist (φ₂ w).1 (φ₂ w).2 ^ r ∂γ) := hsplit_γ'
          _ ≤ (∫⁻ w in S₁, g w ∂γ) +
                ((∫⁻ w in S₂ \ S₃, g w ∂γ) +
                  ∫⁻ w in S₂ ∩ S₃,
                    (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r ∂γ) +
                ((∫⁻ w in S₃ \ S₂, g w ∂γ) +
                  ∫⁻ w in S₂ ∩ S₃,
                    (ENNReal.ofReal (1 + ε) *
                      edist Metric.ShortcutSpace.boundary w.2) ^ r ∂γ) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = (∫⁻ w in S₁, g w ∂γ) + (∫⁻ w in S₂ \ S₃, g w ∂γ) +
                (∫⁻ w in S₃ \ S₂, g w ∂γ) +
                ((∫⁻ w in S₂ ∩ S₃,
                  (ENNReal.ofReal (1 + ε) * edist w.1 Metric.ShortcutSpace.boundary) ^ r ∂γ) +
                (∫⁻ w in S₂ ∩ S₃,
                  (ENNReal.ofReal (1 + ε) *
                    edist Metric.ShortcutSpace.boundary w.2) ^ r ∂γ)) := by
            ac_rfl
          _ ≤ (∫⁻ w in S₁, g w ∂γ) + (∫⁻ w in S₂ \ S₃, g w ∂γ) +
                (∫⁻ w in S₃ \ S₂, g w ∂γ) + (∫⁻ w in S₂ ∩ S₃, g w ∂γ) :=
            add_le_add_right hinter_sum _
          _ ≤ ∫⁻ w, g w ∂γ := hunion_sum
          _ = ENNReal.ofReal (1 + ε) ^ r *
                ∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
                  edist w.1 w.2 ^ r ∂γ := by
            simp only [g, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
            exact lintegral_const_mul _ (hd_scut.pow_const r)
      rw [heLp_γ', hC_eq]
      calc
        (∫⁻ z : X × X, edist z.1 z.2 ^ r ∂γ') ^ (1 / r)
            ≤ (ENNReal.ofReal (1 + ε) ^ r *
                ∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
                  edist w.1 w.2 ^ r ∂γ) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hint_bound hr_inv_nonneg
        _ = (ENNReal.ofReal (1 + ε) ^ r) ^ (1 / r) *
              (∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
                edist w.1 w.2 ^ r ∂γ) ^ (1 / r) :=
          ENNReal.mul_rpow_of_nonneg _ _ hr_inv_nonneg
        _ = ENNReal.ofReal (1 + ε) *
              (∫⁻ w : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω,
                edist w.1 w.2 ^ r ∂γ) ^ (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rcases eq_or_ne C 0 with hC0 | hC0
  · rw [hC0] at hbound_eps ⊢
    exact (hbound_eps 1 zero_lt_one).trans (by simp)
  · have hC_toReal_pos : 0 < C.toReal := ENNReal.toReal_pos hC0 hC_top
    have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
    let ε : ℝ := (δ : ℝ) / C.toReal
    have hε : 0 < ε := div_pos hδ_pos hC_toReal_pos
    calc
      wbEDist Ω p μ ν ≤ ENNReal.ofReal (1 + ε) * C := hbound_eps ε hε
      _ = (ENNReal.ofReal 1 + ENNReal.ofReal ε) * C := by
        rw [ENNReal.ofReal_add zero_le_one hε.le]
      _ = C + ENNReal.ofReal ε * C := by
        rw [ENNReal.ofReal_one, add_mul, one_mul]
      _ = C + (δ : ℝ≥0∞) := by
        congr 1
        rw [← ENNReal.ofReal_toReal hC_top, ← ENNReal.ofReal_mul hε.le]
        simp [ε, div_mul_cancel₀ _ hC_toReal_pos.ne', ENNReal.ofReal_coe_nnreal]

end ShortcutHelpers

end Papers.arxiv_2212_01280
