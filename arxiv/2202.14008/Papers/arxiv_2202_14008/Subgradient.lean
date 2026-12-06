module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.CarnotDefs
public import Papers.arxiv_2202_14008.ConvexSubgradientLemmas

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# `(X, N)`-Subgradients, Lebesgue Points, and Quasiconvex Sublevel Stability

This module defines Lebesgue points and admissible negligible sets for locally integrable maps
into `ℝᵐ`, introduces the `(X, N)`-subgradient `\partial_{X, N} u(x)` on open sets `U ⊆ ℝⁿ`,
proves its structural properties (`nonempty`, `convex`, `closed`, `bounded`, `compact`, nested
intersection formula, and collapse to a singleton when `g` is continuous), and proves the
quasiconvex sublevel stability lemma for `(X, N)`-subgradients.

## Main declarations

- **Lebesgue points and admissible negligible sets**:
  - `IsLebesguePoint`: `⨍ y in Metric.ball x r, ‖g y - g x‖ → 0` as `r → 0⁺`, with
    `isLebesguePoint_def`, `isLebesguePoint_iff`,
    `IsLebesguePoint.tendsto_average`,
    `ae_isLebesguePoint_of_locallyIntegrableOn`, and
    `norm_le_of_isLebesguePoint_of_ae_le`.
  - `IsAdmissibleNullSet`: null sets containing all non-Lebesgue points of `g` in `U`,
    with `isAdmissibleNullSet_def`, `isAdmissibleNullSet_iff`,
    `exists_isAdmissibleNullSet`, and `exists_isAdmissibleNullSet_avoiding`.
- **`(X, N)`-subgradient and structural characterization**:
  - `HasWeakXGradOn.ae_eq`: almost-everywhere uniqueness of weak horizontal gradients on
    open sets `U`.
  - `subgradient`, `subgradient_def`, `subgradient_convex`,
    `subgradient_isClosed`, `subgradient_eq_of_isOpen_subset`,
    `subgradient_nonempty`, `subgradient_isBounded`,
    `subgradient_isCompact`, `subgradient_eq_iInter`,
    `subgradient_eq_singleton_of_continuousOn`, and `proposition_equivalenza`.
- **Quasiconvex sublevel stability**:
  - `le_of_mem_subgradient_of_isQuasiconvex` and `lemma_sublevel`.

## Source correspondence

Corresponds to the following parts of `main.tex`
(`arXiv:2202.14008`):

- Lebesgue-point convention (Section 2.1, line 217): `IsLebesguePoint`,
  `IsLebesguePoint.tendsto_average`.
- Definition of `\partial_{X, N} u(x)` and Proposition 2.2 (`\label{equivalenza}`, Section 2.3,
  lines 464–518): `IsAdmissibleNullSet`, `subgradient`,
  `subgradient_nonempty`, `subgradient_isBounded`,
  `subgradient_eq_iInter`, `subgradient_eq_singleton_of_continuousOn`,
  `proposition_equivalenza`.
- Lemma 2.7 (`\label{sublevel}`, Section 2.3, lines 626–649):
  `le_of_mem_subgradient_of_isQuasiconvex`, `lemma_sublevel`.

## Formalization notes

None. Note that `IsLebesguePoint` uses the standard $L^1$-oscillation condition
`⨍ y in Metric.ball x r, ‖g y - g x‖ ∂volume → 0`, which holds a.e. for every locally integrable
map and directly implies both `⨍ y in Metric.ball x r, g y ∂volume → g x` and the local
$L^\infty$ pointwise bound `‖g x‖ ≤ L`. Also, in the proof of Lemma 2.7 (`\label{sublevel}`), the
source assumes `N ⊆ V` and defines `\sub u(x)` over `U`, whereas for `x ∈ V` and `V ⊆ U` open the
two subgradients coincide (`subgradient_eq_of_isOpen_subset`).
-/

public section

namespace Papers.arxiv_2202_14008

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### Lebesgue Points and Admissible Negligible Sets -/

section LebesguePoints

variable {n m : ℕ}

/-- `x` is a Lebesgue point of `g : ℝⁿ → ℝᵐ` if the mean oscillation of `g` around `g x` over
open balls `B(x, r)` tends to `0` as `r → 0⁺`. -/
def IsLebesguePoint (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖g y - g x‖ ∂volume) (𝓝[>] 0) (𝓝 0)

lemma isLebesguePoint_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLebesguePoint g x =
      Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖g y - g x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  rfl

@[simp, grind =]
lemma isLebesguePoint_iff (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLebesguePoint g x ↔
      Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖g y - g x‖ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  rfl

/-- At a Lebesgue point `x` of a locally integrable function `g` on an open set `U`, the ball
averages `⨍ y in ball x r, g y` converge to `g x` as `r → 0⁺`. -/
theorem IsLebesguePoint.tendsto_average
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) (hleb : IsLebesguePoint g x) :
    Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, g y ∂volume) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨R, hR, hRball⟩ := exists_ball_compactlyContained hU hx
  have hintR : IntegrableOn g (ball x R) volume :=
    (hg.integrableOn_compact_subset hRball.closure_subset hRball.isCompact_closure).mono_set
      subset_closure
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hleb
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrpos : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr.1).ne'
  have hrtop : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hint_r : IntegrableOn g (ball x r) volume := hintR.mono_set (ball_subset_ball hr.2.le)
  have hint_c : IntegrableOn (fun _ ↦ g x) (ball x r) volume := integrableOn_const hrtop
  have hsub : (⨍ y in ball x r, g y ∂volume) - g x =
      ⨍ y in ball x r, (g y - g x) ∂volume := by
    conv_lhs => rhs; rw [← setAverage_const hrpos hrtop (g x)]
    rw [setAverage_eq, setAverage_eq, setAverage_eq, ← smul_sub,
      ← integral_sub hint_r hint_c]
  rw [hsub, setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg (by positivity),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- Almost every point of an open set `U` is a Lebesgue point of any locally integrable map
`g : ℝⁿ → ℝᵐ` on `U`. -/
theorem ae_isLebesguePoint_of_locallyIntegrableOn
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) :
    ∀ᵐ x ∂(volume.restrict U), IsLebesguePoint g x := by
  obtain ⟨u, hu_open, hu_cov, hu_int⟩ := hg.exists_nat_integrableOn
  have hcover : U = ⋃ k : ℕ, u k ∩ U := by
    rw [← iUnion_inter]
    exact (inter_eq_right.mpr hu_cov).symm
  rw [hcover, ae_restrict_iUnion_iff]
  intro k
  have hk_loc : LocallyIntegrable ((u k ∩ U).indicator g) volume :=
    ((integrable_indicator_iff ((hu_open k).inter hU).measurableSet).mpr
      (hu_int k)).locallyIntegrable
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hk_loc
  rw [ae_restrict_iff' ((hu_open k).inter hU).measurableSet]
  filter_upwards [hleb] with x hx hxk
  have hopen : IsOpen (u k ∩ U) := (hu_open k).inter hU
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen x hxk
  have hle : (fun r ↦ ⨍ y in ball x r, ‖g y - g x‖ ∂volume) =ᶠ[𝓝[>] 0]
      (fun r ↦ ⨍ y in closedBall x r,
        ‖(u k ∩ U).indicator g y - (u k ∩ U).indicator g x‖ ∂volume) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hball_sub : ball x r ⊆ u k ∩ U := (ball_subset_ball hr.2.le).trans hRsub
    have h1 : ⨍ y in ball x r, ‖g y - g x‖ ∂volume =
        ⨍ y in ball x r, ‖(u k ∩ U).indicator g y - (u k ∩ U).indicator g x‖ ∂volume := by
      refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun y hy ↦ ?_)
      simp [hball_sub hy, hxk]
    rw [h1]
    exact setAverage_congr
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball_of_ne_zero
        x r hr.1.ne').symm
  exact hx.congr' hle.symm

/-- At a Lebesgue point `x ∈ V` of `g`, any `volume.restrict V`-a.e. norm bound `‖g y‖ ≤ L` on an
open set `V` holds pointwise at `x`: `‖g x‖ ≤ L`. -/
theorem norm_le_of_isLebesguePoint_of_ae_le
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ V) {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg_meas : AEStronglyMeasurable g (volume.restrict V))
    (hleb : IsLebesguePoint g x) {L : ℝ} (hae : ∀ᵐ y ∂(volume.restrict V), ‖g y‖ ≤ L) :
    ‖g x‖ ≤ L := by
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hV x hx
  have hae_V : ∀ᵐ y ∂volume, y ∈ V → ‖g y‖ ≤ L := (ae_restrict_iff' hV.measurableSet).mp hae
  have hlim : Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖g y - g x‖ ∂volume + L) (𝓝[>] 0)
      (𝓝 (0 + L)) :=
    hleb.add tendsto_const_nhds
  rw [zero_add] at hlim
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖g x‖ ≤ ⨍ y in ball x r, ‖g y - g x‖ ∂volume + L := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hrpos : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr.1).ne'
    have hrtop : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
    have hball_sub : ball x r ⊆ V := (ball_subset_ball hr.2.le).trans hRsub
    have hae_ball : ∀ᵐ y ∂(volume.restrict (ball x r)), ‖g y‖ ≤ L :=
      (ae_restrict_iff' measurableSet_ball).mpr (hae_V.mono fun y hy hyb ↦ hy (hball_sub hyb))
    have hmeas_ball : AEStronglyMeasurable g (volume.restrict (ball x r)) :=
      hg_meas.mono_measure (Measure.restrict_mono hball_sub le_rfl)
    have hInt_diff : IntegrableOn (fun y ↦ ‖g y - g x‖) (ball x r) volume := by
      have hInt_g : IntegrableOn g (ball x r) volume :=
        IntegrableOn.of_bound measure_ball_lt_top hmeas_ball L hae_ball
      exact (hInt_g.sub (integrableOn_const hrtop)).norm
    have hpos_avg :
        0 < volume {y ∈ ball x r | ‖g y - g x‖ ≤ ⨍ z in ball x r, ‖g z - g x‖ ∂volume} :=
      measure_le_setAverage_pos hrpos hrtop hInt_diff
    have hsub_pos :
        volume.restrict (ball x r)
          {y | ‖g y - g x‖ ≤ ⨍ z in ball x r, ‖g z - g x‖ ∂volume} ≠ 0 := by
      rw [Measure.restrict_apply₀
        (hInt_diff.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const),
        inter_comm]
      exact hpos_avg.ne'
    obtain ⟨y, hy_le, hyL⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hsub_pos (ae_restrict_of_ae hae_ball)
    calc
      ‖g x‖ = ‖(g x - g y) + g y‖ := by simp
      _ ≤ ‖g x - g y‖ + ‖g y‖ := norm_add_le _ _
      _ = ‖g y - g x‖ + ‖g y‖ := by rw [norm_sub_rev]
      _ ≤ (⨍ z in ball x r, ‖g z - g x‖ ∂volume) + L := add_le_add hy_le hyL
  exact ge_of_tendsto hlim hev

/-- A negligible set `N ⊆ ℝⁿ` is admissible for `g` on `U` if `volume N = 0` and `N` contains
every non-Lebesgue point of `g` in `U`. -/
def IsAdmissibleNullSet (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  volume N = 0 ∧ ∀ x ∈ U, ¬ IsLebesguePoint g x → x ∈ N

lemma isAdmissibleNullSet_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleNullSet U g N =
      (volume N = 0 ∧ ∀ x ∈ U, ¬ IsLebesguePoint g x → x ∈ N) := by
  rfl

@[simp, grind =]
lemma isAdmissibleNullSet_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleNullSet U g N ↔
      volume N = 0 ∧ ∀ x ∈ U, ¬ IsLebesguePoint g x → x ∈ N := by
  rfl

/-- Every locally integrable function on an open set `U` admits an admissible null set `N ⊆ U`
containing a prescribed null set `E`. -/
theorem exists_isAdmissibleNullSet_avoiding
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : volume E = 0) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)),
      N ⊆ U ∧ IsAdmissibleNullSet U g N ∧ (E ∩ U) ⊆ N := by
  refine ⟨{x ∈ U | ¬ IsLebesguePoint g x} ∪ (E ∩ U), ?_, ⟨?_, ?_⟩, subset_union_right⟩
  · exact union_subset (sep_subset U _) inter_subset_right
  · refine measure_union_null ?_ (measure_mono_null inter_subset_left hE)
    have hae := ae_isLebesguePoint_of_locallyIntegrableOn hU hg
    rw [ae_iff, Measure.restrict_apply' hU.measurableSet] at hae
    simpa [Set.ofPred_inter_eq_sep] using hae
  · intro x hxU hnot
    exact Or.inl ⟨hxU, hnot⟩

/-- Every locally integrable function on an open set `U` admits an admissible null set `N ⊆ U`. -/
theorem exists_isAdmissibleNullSet
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), N ⊆ U ∧ IsAdmissibleNullSet U g N := by
  obtain ⟨N, hNU, hNadm, _⟩ := exists_isAdmissibleNullSet_avoiding hU hg measure_empty
  exact ⟨N, hNU, hNadm⟩

end LebesguePoints

/-! ### `(X, N)`-Subgradient and Proposition 2.2 -/

section Subgradient

variable {n m : ℕ}

/-- Uniqueness almost everywhere of weak horizontal gradients on an open set `U`. -/
theorem HasWeakXGradOn.ae_eq
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h₁ : HasWeakXGradOn X U u g₁) (h₂ : HasWeakXGradOn X U u g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hdiff : LocallyIntegrableOn (g₁ - g₂) U volume := h₁.2.1.sub h₂.2.1
  have hzero : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U → ∫ x, ψ x • (g₁ - g₂) x ∂volume = 0 := by
    intro ψ hψ hsupp hsub
    have hint_diff : Integrable (fun x ↦ ψ x • (g₁ - g₂) x) volume := by
      have hintK := hdiff.integrableOn_compact_subset hsub hsupp.isCompact
      have hsmulK : IntegrableOn (fun x ↦ ψ x • (g₁ - g₂) x) (tsupport ψ) volume :=
        hintK.continuousOn_smul hψ.continuous.continuousOn hsupp.isCompact
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp hsmulK
      intro x hx
      rw [Function.mem_support] at hx
      exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])
    have hcoord : ∀ j : Fin m, (∫ x, ψ x • (g₁ - g₂) x ∂volume) j = 0 := by
      intro j
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_diff
      change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ x, ψ x • (g₁ - g₂) x ∂volume) = 0
      rw [← hproj]
      let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
        fun x ↦ ψ x • EuclideanSpace.single j (1 : ℝ)
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.smul contDiff_const
      have hφ_supp : HasCompactSupport φ := hsupp.smul_right
      have hφ_sub : tsupport φ ⊆ U :=
        (tsupport_smul_subset_left ψ (fun _ ↦ EuclideanSpace.single j (1 : ℝ))).trans hsub
      have heq_int : (∫ x in U, inner ℝ (g₁ x) (φ x)) = ∫ x in U, inner ℝ (g₂ x) (φ x) :=
        (h₁.2.2 φ hφ_cd hφ_supp hφ_sub).trans (h₂.2.2 φ hφ_cd hφ_supp hφ_sub).symm
      have hint_pair : ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
          LocallyIntegrableOn g U volume →
          Integrable (fun x ↦ inner ℝ (g x) (φ x)) volume := by
        intro g hg
        have hintK := hg.integrableOn_compact_subset hsub hsupp.isCompact
        have hint_innerK : IntegrableOn (fun x ↦ ψ x * g x j) (tsupport ψ) volume := by
          have hgj : IntegrableOn (fun x ↦ g x j) (tsupport ψ) volume :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hintK
          exact hgj.continuousOn_smul hψ.continuous.continuousOn hsupp.isCompact
        have heq_fun : (fun x ↦ inner ℝ (g x) (φ x)) = (fun x ↦ ψ x * g x j) := by
          ext x
          simp [φ, real_inner_smul_right, EuclideanSpace.inner_single_right]
        rw [heq_fun]
        refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint_innerK
        intro x hx
        rw [Function.mem_support] at hx
        exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])
      have hint1 := hint_pair g₁ h₁.2.1
      have hint2 := hint_pair g₂ h₂.2.1
      have hset_eq : ∀ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
          (∫ x in U, inner ℝ (g x) (φ x)) = ∫ x, inner ℝ (g x) (φ x) := by
        intro g
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hnot : x ∉ tsupport φ := fun hmem ↦ hx (hφ_sub hmem)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hset_eq g₁, hset_eq g₂] at heq_int
      have hsub_int : ∫ x, inner ℝ (g₁ x) (φ x) - inner ℝ (g₂ x) (φ x) ∂volume = 0 := by
        rw [integral_sub hint1 hint2, heq_int, sub_self]
      have hintegrand : (fun x ↦ inner ℝ (g₁ x) (φ x) - inner ℝ (g₂ x) (φ x)) =
          fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (ψ x • (g₁ - g₂) x) := by
        ext x
        simp [φ, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_sub]
      rwa [hintegrand] at hsub_int
    ext j
    exact hcoord j
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff hzero
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [hae] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

/-- The `(X, N)`-subgradient `\partial_{X, N} u(x)` associated with a weak horizontal gradient `g`
on `U` and an avoided null set `N`: the closed convex hull of all limits `lim_{k → ∞} g (y k)`
along sequences `y k ∈ U \ N` converging to `x`. -/
def subgradient (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  closure (convexHull ℝ (limitSetAvoid U g N x))

lemma subgradient_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    subgradient U g N x = closure (convexHull ℝ (limitSetAvoid U g N x)) := by
  rfl

/-- The `(X, N)`-subgradient is convex. -/
theorem subgradient_convex (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (subgradient U g N x) :=
  (convex_convexHull ℝ _).closure

/-- The `(X, N)`-subgradient is closed. -/
theorem subgradient_isClosed (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (subgradient U g N x) :=
  isClosed_closure

/-- For an open subset `V ⊆ U` and `x ∈ V`, the `(X, N)`-subgradient computed relative to `U`
coincides with the one computed relative to `V`. -/
theorem subgradient_eq_of_isOpen_subset
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (N : Set (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    subgradient U g N x = subgradient V g N x := by
  have hlim : limitSetAvoid U g N x = limitSetAvoid V g N x := by
    ext w
    simp only [mem_limitSetAvoid_iff]
    constructor
    · rintro ⟨y, hyx, hyU, hyw⟩
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hyx.eventually (hV.mem_nhds hx))
      refine ⟨fun k ↦ y (k + K), hyx.comp (tendsto_add_atTop_nat K), fun k ↦ ?_,
        hyw.comp (tendsto_add_atTop_nat K)⟩
      exact ⟨hK (k + K) (Nat.le_add_left K k), (hyU (k + K)).2⟩
    · rintro ⟨y, hyx, hyV, hyw⟩
      exact ⟨y, hyx, fun k ↦ ⟨hVU (hyV k).1, (hyV k).2⟩, hyw⟩
  simp only [subgradient_def, hlim]

private lemma exists_ball_bound_of_memLp_top
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ R > 0, ∃ L : ℝ, 0 ≤ L ∧ ball x R ⊆ U ∧
      AEStronglyMeasurable g (volume.restrict (ball x R)) ∧
      ∀ᵐ y ∂(volume.restrict (ball x R)), ‖g y‖ ≤ L := by
  obtain ⟨R, hR, hRball⟩ := exists_ball_compactlyContained hU hx
  have hmem : MemLp g ⊤ (volume.restrict (ball x R)) := hg (ball x R) hRball
  have htop : eLpNormEssSup g (volume.restrict (ball x R)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
    exact hmem.eLpNorm_lt_top.ne
  refine ⟨R, hR, (eLpNormEssSup g (volume.restrict (ball x R))).toReal, ENNReal.toReal_nonneg,
    hRball.subset, hmem.aestronglyMeasurable, ?_⟩
  filter_upwards [eNorm_ae_le_eLpNormEssSup g (volume.restrict (ball x R))] with y hy
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop] at hy
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy

private lemma limitSetAvoid_isBounded
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Bornology.IsBounded (limitSetAvoid U g N x) := by
  obtain ⟨R, hR, L, hL, hRU, hg_meas, hae⟩ := exists_ball_bound_of_memLp_top hU hg hx
  rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))]
  refine ⟨L, fun w hw ↦ ?_⟩
  rw [mem_limitSetAvoid_iff] at hw
  obtain ⟨y, hyx, hyU, hyw⟩ := hw
  have hev : ∀ᶠ k in atTop, y k ∈ ball x R := hyx.eventually (ball_mem_nhds x hR)
  have hle : ∀ᶠ k in atTop, ‖g (y k)‖ ≤ L := by
    filter_upwards [hev] with k hyk
    have hy_leb : IsLebesguePoint g (y k) := by
      by_contra hnot
      exact (hyU k).2 (hN.2 (y k) (hyU k).1 hnot)
    exact norm_le_of_isLebesguePoint_of_ae_le isOpen_ball hyk hg_meas hy_leb hae
  have hnorm_lim : Tendsto (fun k ↦ ‖g (y k)‖) atTop (𝓝 ‖w‖) :=
    continuous_norm.continuousAt.tendsto.comp hyw
  have hw_le : ‖w‖ ≤ L := le_of_tendsto hnorm_lim hle
  simpa [mem_closedBall, dist_zero_right] using hw_le

/-- Proposition 2.2(i), boundedness: for `x ∈ U`, `subgradient U g N x` is bounded when `g` is
locally `L^∞` on `U` and `N` is admissible. -/
theorem subgradient_isBounded
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Bornology.IsBounded (subgradient U g N x) := by
  rw [subgradient_def]
  exact isBounded_closure_of_isBounded
    (isBounded_convexHull.mpr (limitSetAvoid_isBounded hU hg hN hx))

/-- Proposition 2.2(i), compactness: for `x ∈ U`, `subgradient U g N x` is compact when `g` is
locally `L^∞` on `U` and `N` is admissible. -/
theorem subgradient_isCompact
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    IsCompact (subgradient U g N x) :=
  isCompact_of_isClosed_isBounded (subgradient_isClosed U g N x)
    (subgradient_isBounded hU hg hN hx)

/-- Proposition 2.2(i), nonemptiness: for `x ∈ U`, `subgradient U g N x` is nonempty when `g` is
locally `L^∞` on `U` and `N` is admissible. -/
theorem subgradient_nonempty
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    (subgradient U g N x).Nonempty := by
  obtain ⟨R, hR, L, _, hRU, hg_meas, hae⟩ := exists_ball_bound_of_memLp_top hU hg hx
  have hpick : ∀ k : ℕ, ∃ y, y ∈ ball x (min R (1 / ((k : ℝ) + 1))) \ N := by
    intro k
    have hrpos : 0 < min R (1 / ((k : ℝ) + 1)) := lt_min hR (by positivity)
    have hpos : 0 < volume (ball x (min R (1 / ((k : ℝ) + 1))) \ N) := by
      rw [measure_sdiff_null hN.1]
      exact measure_ball_pos volume x hrpos
    exact nonempty_of_measure_ne_zero hpos.ne'
  choose y hy_mem using hpick
  have hy_dist : ∀ k : ℕ, dist (y k) x < 1 / ((k : ℝ) + 1) := fun k ↦
    (mem_ball.mp (hy_mem k).1).trans_le (min_le_right _ _)
  have hy_ballR : ∀ k : ℕ, y k ∈ ball x R := fun k ↦
    ball_subset_ball (min_le_left _ _) (hy_mem k).1
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (hy_dist k).trans_le ?_⟩
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact hle.trans hK.le
  have hy_norm : ∀ k : ℕ, g (y k) ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) L := by
    intro k
    have hy_leb : IsLebesguePoint g (y k) := by
      by_contra hnot
      exact (hy_mem k).2 (hN.2 (y k) (hRU (hy_ballR k)) hnot)
    have hle := norm_le_of_isLebesguePoint_of_ae_le isOpen_ball (hy_ballR k) hg_meas hy_leb hae
    simpa [mem_closedBall, dist_zero_right] using hle
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) L).tendsto_subseq hy_norm
  have hw : w ∈ limitSetAvoid U g N x := by
    rw [mem_limitSetAvoid_iff]
    refine ⟨fun k ↦ y (φ k), hy_tendsto.comp hφ_mono.tendsto_atTop,
      fun k ↦ ⟨hRU (hy_ballR (φ k)), (hy_mem (φ k)).2⟩, hφ_lim⟩
  exact ⟨w, subset_closure (subset_convexHull ℝ _ hw)⟩

/-- Proposition 2.2(ii): for `x ∈ U`, the `(X, N)`-subgradient equals the nested intersection
`⋂ k : ℕ, closure (convexHull ℝ (g '' ((U ∩ ball x (1 / (k + 1))) \ N)))`. -/
theorem subgradient_eq_iInter
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subgradient U g N x =
      ⋂ k : ℕ, closure (convexHull ℝ (g '' ((U ∩ ball x (1 / ((k : ℝ) + 1))) \ N))) := by
  apply Subset.antisymm
  · rw [subgradient_def, subset_iInter_iff]
    intro k
    refine closure_minimal (convexHull_min ?_ (convex_convexHull ℝ _).closure) isClosed_closure
    intro w hw
    rw [mem_limitSetAvoid_iff] at hw
    obtain ⟨y, hyx, hyUN, hyw⟩ := hw
    have hev : ∀ᶠ j in atTop, g (y j) ∈ g '' ((U ∩ ball x (1 / ((k : ℝ) + 1))) \ N) := by
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      filter_upwards [hyx.eventually (ball_mem_nhds x hkpos)] with j hj
      exact ⟨y j, ⟨⟨(hyUN j).1, hj⟩, (hyUN j).2⟩, rfl⟩
    refine isClosed_closure.mem_of_tendsto hyw (hev.mono fun j hj ↦ ?_)
    exact subset_closure (subset_convexHull ℝ _ hj)
  · obtain ⟨R, hR, L, _, hRU, hg_meas, hae⟩ := exists_ball_bound_of_memLp_top hU hg hx
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hR
    let A : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun j ↦
      g '' ((U ∩ ball x (1 / ((j + K : ℕ) + (1 : ℝ)))) \ N)
    have hanti : Antitone A := by
      intro i j hij
      refine image_mono (sdiff_subset_sdiff_left (inter_subset_inter_right _ (ball_subset_ball ?_)))
      gcongr
    have hbdd : ∀ j : ℕ, Bornology.IsBounded (A j) := by
      intro j
      rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))]
      refine ⟨L, ?_⟩
      rintro _ ⟨y, ⟨⟨hyU, hyball⟩, hyN⟩, rfl⟩
      have hrad : (1 : ℝ) / (((j + K : ℕ) : ℝ) + 1) ≤ R := by
        have h1 : (1 : ℝ) / (((j + K : ℕ) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
          gcongr
          exact_mod_cast Nat.le_add_left K j
        exact h1.trans hK.le
      have hyR : y ∈ ball x R := ball_subset_ball hrad hyball
      have hy_leb : IsLebesguePoint g y := by
        by_contra hnot
        exact hyN (hN.2 y hyU hnot)
      have hle := norm_le_of_isLebesguePoint_of_ae_le isOpen_ball hyR hg_meas hy_leb hae
      simpa [mem_closedBall, dist_zero_right] using hle
    have hlim_sub : (⋂ j : ℕ, closure (A j)) ⊆ limitSetAvoid U g N x := by
      refine Subset.trans ?_ (iInter_closure_image_ball_subset_limitSetAvoid U g N x)
      rw [subset_iInter_iff]
      intro k
      rcases le_total k K with hk | hk
      · refine (iInter_subset _ 0).trans (closure_mono (image_mono (sdiff_subset_sdiff_left ?_)))
        refine inter_subset_inter_right _ (ball_subset_ball ?_)
        have h1 : (1 : ℝ) / ((((0 + K : ℕ) : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr
          simpa using hk
        exact h1
      · refine (iInter_subset _ (k - K)).trans ?_
        have hkeq : k - K + K = k := Nat.sub_add_cancel hk
        simp only [A, hkeq]
        exact Subset.rfl
    have hhull := iInter_closure_convexHull_subset hanti hbdd hlim_sub
    intro z hz
    apply hhull
    rw [mem_iInter] at hz ⊢
    intro j
    exact hz (j + K)

/-- Proposition 2.2(iii): when `g` is continuous on `U`, `subgradient U g N x = {g x}` for every
`x ∈ U`. -/
theorem subgradient_eq_singleton_of_continuousOn
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : ContinuousOn g U)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subgradient U g N x = {g x} := by
  have hlim : limitSetAvoid U g N x = {g x} := by
    apply Subset.antisymm
    · intro w hw
      rw [mem_limitSetAvoid_iff] at hw
      obtain ⟨y, hyx, hyUN, hyw⟩ := hw
      have hy_within : Tendsto y atTop (𝓝[U] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyx
          (Eventually.of_forall fun k ↦ (hyUN k).1)
      have hgy : Tendsto (fun k ↦ g (y k)) atTop (𝓝 (g x)) := (hg x hx).tendsto.comp hy_within
      exact mem_singleton_iff.mpr (tendsto_nhds_unique hyw hgy)
    · rintro w rfl
      rw [mem_limitSetAvoid_iff]
      obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
      have hpick : ∀ k : ℕ, ∃ y, y ∈ ball x (min R (1 / ((k : ℝ) + 1))) \ N := by
        intro k
        have hrpos : 0 < min R (1 / ((k : ℝ) + 1)) := lt_min hR (by positivity)
        have hpos : 0 < volume (ball x (min R (1 / ((k : ℝ) + 1))) \ N) := by
          rw [measure_sdiff_null hN]
          exact measure_ball_pos volume x hrpos
        exact nonempty_of_measure_ne_zero hpos.ne'
      choose y hy_mem using hpick
      have hy_tendsto : Tendsto y atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine ⟨K, fun k hk ↦ ?_⟩
        have h1 : dist (y k) x < 1 / ((k : ℝ) + 1) :=
          (mem_ball.mp (hy_mem k).1).trans_le (min_le_right _ _)
        have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
        exact h1.trans_le (h2.trans hK.le)
      have hyUN : ∀ k : ℕ, y k ∈ U \ N := fun k ↦
        ⟨hRU (ball_subset_ball (min_le_left _ _) (hy_mem k).1), (hy_mem k).2⟩
      have hy_within : Tendsto y atTop (𝓝[U] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
          (Eventually.of_forall fun k ↦ (hyUN k).1)
      exact ⟨y, hy_tendsto, hyUN, (hg x hx).tendsto.comp hy_within⟩
  rw [subgradient_def, hlim, convexHull_singleton, closure_singleton]

/-- Bundled statement of Proposition 2.2 (`\label{equivalenza}`) for `u ∈ W^{1,∞}_{X,loc}(U)`
with weak horizontal gradient `g` and admissible null set `N`. -/
theorem proposition_equivalenza
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hw : HasWeakXGradOn X U u g) (hloc : MemWX1pLoc X U ⊤ u)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N) :
    (∀ x ∈ U, (subgradient U g N x).Nonempty ∧ Convex ℝ (subgradient U g N x) ∧
      IsClosed (subgradient U g N x) ∧ Bornology.IsBounded (subgradient U g N x)) ∧
    (∀ x ∈ U, subgradient U g N x =
      ⋂ k : ℕ, closure (convexHull ℝ (g '' ((U ∩ ball x (1 / ((k : ℝ) + 1))) \ N)))) ∧
    (ContinuousOn g U → ∀ x ∈ U, subgradient U g N x = {g x}) := by
  have hg_memLp : ∀ V, CompactlyContained V U → MemLp g ⊤ (volume.restrict V) := by
    intro V hV
    obtain ⟨_, g', hw', hg'⟩ := hloc V hV
    have hae : g =ᵐ[volume.restrict V] g' := (hw.mono hV.subset).ae_eq hV.isOpen hw'
    exact hg'.ae_eq hae.symm
  refine ⟨fun x hx ↦ ⟨subgradient_nonempty hU hg_memLp hN hx, subgradient_convex U g N x,
    subgradient_isClosed U g N x, subgradient_isBounded hU hg_memLp hN hx⟩,
    fun x hx ↦ subgradient_eq_iInter hU hg_memLp hN hx,
    fun hg x hx ↦ subgradient_eq_singleton_of_continuousOn hU hg hN.1 hx⟩

end Subgradient

/-! ### Quasiconvex Sublevel Stability (Lemma 2.7) -/

section Sublevel

variable {n m : ℕ}

/-- Lemma 2.7 (`\label{sublevel}`), core form: if `f` is continuous on `U × ℝ × ℝᵐ`, quasiconvex
in the third argument, `u` is continuous on `U`, and `f (y, u y, g y) ≤ K` holds for every
`y ∈ V \ N` on an open set `V ⊆ U`, then `f (x, u x, w) ≤ K` holds for every `x ∈ V` and every
`w ∈ subgradient U g N x`. -/
theorem le_of_mem_subgradient_of_isQuasiconvex
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (U ×ˢ (univ ×ˢ univ)))
    (hf_qc : ∀ x ∈ U, ∀ s : ℝ, IsQuasiconvex (fun p ↦ f (x, s, p)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ y ∈ V \ N, f (y, u y, g y) ≤ K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ subgradient U g N x) :
    f (x, u x, w) ≤ K := by
  have hxU : x ∈ U := hVU hx
  have hsub_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin m) | f (x, u x, p) ≤ K} :=
    (isQuasiconvex_iff_convex_sublevel (fun p ↦ f (x, u x, p))).mp (hf_qc x hxU (u x)) K
  have hcont_p : Continuous (fun p : EuclideanSpace ℝ (Fin m) ↦ f (x, u x, p)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hxup : (x, u x, p) ∈ U ×ˢ (univ ×ˢ univ) := ⟨hxU, mem_univ _, mem_univ _⟩
    have hnhds : U ×ˢ (univ ×ˢ univ) ∈ 𝓝 (x, u x, p) := by
      have : (x, u x, p) ∈ V ×ˢ (univ ×ˢ univ) := ⟨hx, mem_univ _, mem_univ _⟩
      exact Filter.mem_of_superset
        ((hV.prod (isOpen_univ.prod isOpen_univ)).mem_nhds this)
        (prod_mono hVU Subset.rfl)
    have hAt : ContinuousAt f (x, (u x, p)) := (hf_cont _ hxup).continuousAt hnhds
    have hmap : Continuous (fun p' : EuclideanSpace ℝ (Fin m) ↦ (x, (u x, p'))) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact ContinuousAt.comp (g := f) hAt (hmap.continuousAt (x := p))
  have hsub_closed : IsClosed {p : EuclideanSpace ℝ (Fin m) | f (x, u x, p) ≤ K} :=
    isClosed_le hcont_p continuous_const
  have hlim_sub : limitSetAvoid U g N x ⊆ {p | f (x, u x, p) ≤ K} := by
    intro w₀ hw₀
    rw [mem_limitSetAvoid_iff] at hw₀
    obtain ⟨y, hyx, hyUN, hyw⟩ := hw₀
    have hev : ∀ᶠ k in atTop, y k ∈ V := hyx.eventually (hV.mem_nhds hx)
    have hle_ev : ∀ᶠ k in atTop, f (y k, u (y k), g (y k)) ≤ K := by
      filter_upwards [hev] with k hyV
      exact hbound (y k) ⟨hyV, (hyUN k).2⟩
    have hyU_within : Tendsto y atTop (𝓝[U] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyx
        (Eventually.of_forall fun k ↦ (hyUN k).1)
    have huy : Tendsto (fun k ↦ u (y k)) atTop (𝓝 (u x)) := (hu_cont x hxU).tendsto.comp hyU_within
    have htriple : Tendsto (fun k ↦ (y k, u (y k), g (y k))) atTop (𝓝 (x, u x, w₀)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact hyx.prodMk (huy.prodMk hyw)
    have hwithin : Tendsto (fun k ↦ (y k, u (y k), g (y k))) atTop
        (𝓝[U ×ˢ (univ ×ˢ univ)] (x, u x, w₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htriple
        (Eventually.of_forall fun k ↦ ⟨(hyUN k).1, mem_univ _, mem_univ _⟩)
    have hf_lim : Tendsto (fun k ↦ f (y k, u (y k), g (y k))) atTop (𝓝 (f (x, u x, w₀))) :=
      (hf_cont (x, u x, w₀) ⟨hxU, mem_univ _, mem_univ _⟩).tendsto.comp hwithin
    exact le_of_tendsto hf_lim hle_ev
  exact closure_minimal (convexHull_min hlim_sub hsub_conv) hsub_closed hw

/-- Lemma 2.7 (`\label{sublevel}`), exact paper statement: if `f (y, u y, g y) ≤ K` holds
on `V \ N` for an open set `V ⊆ U` (in particular, when `f (y, u y, g y) ≤ K` holds
`volume.restrict V`-a.e. and `N` contains the failure set and non-Lebesgue points of `g` in `V`),
then `f (x, u x, w) ≤ K` for every `x ∈ V` and every `w ∈ subgradient U g N x`. -/
theorem lemma_sublevel
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (U ×ˢ (univ ×ˢ univ)))
    (hf_qc : ∀ x ∈ U, ∀ s : ℝ, IsQuasiconvex (fun p ↦ f (x, s, p)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN_fail : {y ∈ V | ¬ f (y, u y, g y) ≤ K} ⊆ N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ subgradient U g N x) :
    f (x, u x, w) ≤ K := by
  refine le_of_mem_subgradient_of_isQuasiconvex hV hVU hf_cont hf_qc hu_cont ?_ hx hw
  intro y ⟨hyV, hyN⟩
  by_contra hnot
  exact hyN (hN_fail ⟨hyV, hnot⟩)

end Sublevel

end Papers.arxiv_2202_14008
