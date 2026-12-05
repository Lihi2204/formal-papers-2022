module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.LavrentievPhenomenon
import TauCeti.Order.Filter.ENNReal

/-!
# Finite-Sum Factored Functionals: Definitions and One-Endpoint Gap (Section 6, Remark 6.1(3))

This module formalizes the finite-sum factored energy functional
`F(y) = ∫_{[t, T]} ∑ i : Fin M, Λ_i(s, y(s), y'(s)) Ψ_i(s, y(s)) ds` from Section 6,
Remark 6.1(3) (`Lavrentiev_1DIM_CONVEX2.tex:1588`) of Carlo Mariconda, *Avoidance of the
Lavrentiev gap for one-dimensional non autonomous functionals with state constraints*
(`arXiv:2201.07222v1`), together with the finite-sum extensions of Theorem 3.2 Claim 1
(`oneEndpointTraj`) and its terminal-endpoint counterpart (`rightEndpointTraj`), proved under
standard Lean axioms. Two-endpoint gap avoidance and Corollary 3.6 extensions live in
`FiniteSumTwoEndpoint` and `FiniteSumPhenomenon`.

## Main declarations

* `Papers.«arxiv-2201.07222».multiFactoredEnergy`,
  `Papers.«arxiv-2201.07222».multiFactoredEnergy_eq_sum_factoredEnergy`,
  `Papers.«arxiv-2201.07222».MultiNoLavrentievGapAt`,
  `Papers.«arxiv-2201.07222».MultiNoLavrentievPhenomenon`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_of_forall_multiNoLavrentievGapAt`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievGapAt_one_iff`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievPhenomenon_one_iff`:
  finite-sum factored energy functional, additivity over `W^{1,p}` curves, finite-sum
  Lavrentiev gap/phenomenon predicates, and single-term reductions.
* `Papers.«arxiv-2201.07222».multiNoLavrentievGapAt_oneEndpointTraj`,
  `Papers.«arxiv-2201.07222».multiNoLavrentievGapAt_rightEndpointTraj`:
  finite-sum extensions of Theorem 3.2 Claim 1 and its terminal-endpoint counterpart.
* `Papers.«arxiv-2201.07222».lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top`:
  componentwise Lagrangian integrability from finite total multi-term energy.

## Source correspondence

* Section 6 (Remark 6.1(3), `Lavrentiev_1DIM_CONVEX2.tex:1588`):
  finite-sum factored energy and one-endpoint gap avoidance for `∑_{i=1}^M Λ_i(s, z, v) Ψ_i(s, z)`
  assuming each `(Ψ_i, Λ_i)` satisfies the hypotheses of the single-term theorems. The
  controlled-linear optimal control problem `z' = b(z) v` mentioned in the same sentence is
  deferred by the source paper to a forthcoming paper `[CM6]` without a formal statement in
  `arXiv:2201.07222v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Finite-Sum Factored Energy and Lavrentiev Gap/Phenomenon Predicates -/

section MultiDefinitions

/-- The finite-sum `[0, +∞]`-valued factored energy functional
`F(y) = ∫_{[t, T]} ∑ i : Fin M, Λ i (s, y s, y' s) * Ψ i (s, y s) ds`. -/
noncomputable def multiFactoredEnergy (t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ s in Icc t T, ∑ i : Fin M, Λ i (s, y s, deriv y s) * Ψ i (s, y s)

theorem multiFactoredEnergy_def (t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    multiFactoredEnergy t T Λ Ψ =
      fun y ↦ ∫⁻ s in Icc t T, ∑ i : Fin M, Λ i (s, y s, deriv y s) * Ψ i (s, y s) := by
  rfl

@[simp, grind =]
theorem multiFactoredEnergy_apply (t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    multiFactoredEnergy t T Λ Ψ y =
      ∫⁻ s in Icc t T, ∑ i : Fin M, Λ i (s, y s, deriv y s) * Ψ i (s, y s) := by
  rfl

/-- Additivity of `multiFactoredEnergy` over measurable factored Lagrangians along any
`W^{1,p}` trajectory. -/
theorem multiFactoredEnergy_eq_sum_factoredEnergy {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hyW : MemW1pInterval p t T y) :
    multiFactoredEnergy t T Λ Ψ y = ∑ i : Fin M, factoredEnergy t T (Λ i) (Ψ i) y := by
  let μ : Measure ℝ := volume.restrict (Icc t T)
  have hy_aem : AEMeasurable (fun s ↦ y s) μ :=
    ((hyW.continuousOn htT).aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hdy_aem : AEMeasurable (fun s ↦ deriv y s) μ :=
    (hyW.integrableOn_deriv hp htT).aestronglyMeasurable.aemeasurable
  have hsummand : ∀ i : Fin M,
      AEMeasurable (fun s ↦ Λ i (s, y s, deriv y s) * Ψ i (s, y s)) μ := by
    intro i
    obtain ⟨hΛ_meas, hΨ_meas, -⟩ := isFactoredLagrangianOn_iff.mp (hBasic i)
    exact (hΛ_meas.comp_aemeasurable (aemeasurable_id.prodMk (hy_aem.prodMk hdy_aem))).mul
      (hΨ_meas.comp_aemeasurable (aemeasurable_id.prodMk hy_aem))
  rw [multiFactoredEnergy_apply]
  simpa only [factoredEnergy_apply] using lintegral_finsetSum' Finset.univ fun i _ ↦ hsummand i

/-- Non-occurrence of the Lavrentiev gap at `y` for the finite-sum factored functional
`multiFactoredEnergy`. -/
def MultiNoLavrentievGapAt (p t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
    (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
      Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
        multiFactoredEnergy t T Λ Ψ y ∧
      TendstoInW1pInterval p t T ySeq y

theorem multiNoLavrentievGapAt_def (p t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    MultiNoLavrentievGapAt p t T Λ Ψ Γ y =
      (∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
          Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
            multiFactoredEnergy t T Λ Ψ y ∧
          TendstoInW1pInterval p t T ySeq y) := by
  rfl

@[simp, grind =]
theorem multiNoLavrentievGapAt_iff {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    MultiNoLavrentievGapAt p t T Λ Ψ Γ y ↔
      ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
          Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
            multiFactoredEnergy t T Λ Ψ y ∧
          TendstoInW1pInterval p t T ySeq y := by
  rfl

/-- Non-occurrence of the Lavrentiev phenomenon for the finite-sum factored functional
`multiFactoredEnergy` on the variational class `Γ`. -/
def MultiNoLavrentievPhenomenon (p t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : Prop :=
  sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
    sInf (multiFactoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ})

theorem multiNoLavrentievPhenomenon_def (p t T : ℝ) {n M : ℕ}
    (Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ Γ =
      (sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
        sInf (multiFactoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ})) := by
  rfl

@[simp, grind =]
theorem multiNoLavrentievPhenomenon_iff {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} :
    MultiNoLavrentievPhenomenon p t T Λ Ψ Γ ↔
      sInf (multiFactoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
        sInf (multiFactoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ}) := by
  rfl

/-- Pointwise finite-sum gap avoidance implies non-occurrence of the finite-sum Lavrentiev
phenomenon. -/
theorem multiNoLavrentievPhenomenon_of_forall_multiNoLavrentievGapAt {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (htT : t ≤ T)
    (hgap : ∀ y ∈ Γ, MemW1pInterval p t T y → multiFactoredEnergy t T Λ Ψ y < ⊤ →
      MultiNoLavrentievGapAt p t T Λ Ψ Γ y) :
    MultiNoLavrentievPhenomenon p t T Λ Ψ Γ := by
  rw [multiNoLavrentievPhenomenon_iff]
  refine le_antisymm ?_ ?_
  · refine sInf_le_sInf (image_mono fun y hy ↦ ?_)
    exact ⟨hy.1.memW1pInterval htT, hy.2⟩
  · refine le_sInf fun val hval ↦ ?_
    rcases hval with ⟨y, ⟨hyW, hyΓ⟩, rfl⟩
    rcases eq_top_or_lt_top (multiFactoredEnergy t T Λ Ψ y) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨ySeq, hseq, hlimsup, -⟩ := hgap y hyΓ hyW hlt
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_add : Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop <
          multiFactoredEnergy t T Λ Ψ y + ε :=
        hlimsup.trans_lt (ENNReal.lt_add_right hlt.ne (ENNReal.coe_pos.mpr hε).ne')
      obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt_add).exists
      exact (sInf_le (mem_image_of_mem _ (hseq h))).trans hh.le

/-- When `M = 1`, `MultiNoLavrentievGapAt` reduces to `NoLavrentievGapAt`. -/
theorem multiNoLavrentievGapAt_one_iff {p t T : ℝ} {n : ℕ}
    {Λ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    MultiNoLavrentievGapAt p t T Λ Ψ Γ y ↔ NoLavrentievGapAt p t T (Λ 0) (Ψ 0) Γ y := by
  simp [multiNoLavrentievGapAt_iff, noLavrentievGapAt_iff, multiFactoredEnergy_apply,
    factoredEnergy_apply]

/-- When `M = 1`, `MultiNoLavrentievPhenomenon` reduces to `NoLavrentievPhenomenon`. -/
theorem multiNoLavrentievPhenomenon_one_iff {p t T : ℝ} {n : ℕ}
    {Λ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} :
    MultiNoLavrentievPhenomenon p t T Λ Ψ Γ ↔
      NoLavrentievPhenomenon p t T (Λ 0) (Ψ 0) Γ := by
  simp [multiNoLavrentievPhenomenon_iff, noLavrentievPhenomenon_iff, multiFactoredEnergy_apply,
    factoredEnergy_apply]

end MultiDefinitions

/-! ### 2. Finite-Sum Extensions of Theorem 3.2 Claim 1 (Section 6, Remark 6.1(3)) -/

section MultiTheorem32

private lemma limsup_finset_sum_le {ι κ : Type*} {l : Filter ι} [l.NeBot]
    (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ ∑ j ∈ s, f j i) l ≤ ∑ j ∈ s, Filter.limsup (f j) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ENNReal.limsup_add_le' (f a) (fun i ↦ ∑ j ∈ s, f j i)).trans
      (add_le_add_right ih _)

private lemma multiNoLavrentievGap_oneEndpoint_core {p t T a : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hyW : MemW1pInterval p t T y) (hy_img : y '' Icc t T ⊆ S) (haI : a ∈ Icc t T)
    (hΛ_int : ∀ i : Fin M, (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀)
    (reparam : (ℝ → ℝ) → ℝ → ℝ)
    (hrep_ac : ∀ w, IntegrableOn w (Icc t T) volume →
      AbsolutelyContinuousOnInterval (reparam w) t T)
    (hrep_deriv : ∀ w, IntegrableOn w (Icc t T) volume →
      deriv (reparam w) =ᵐ[volume.restrict (Icc t T)] w)
    (hrep_surj : ∀ w, IntegrableOn w (Icc t T) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w τ) → Icc t T ⊆ reparam w '' Icc t T)
    (hrep_dev : ∀ w, IntegrableOn w (Icc t T) volume →
      ∀ τ ∈ Icc t T, |reparam w τ - τ| ≤ ∫ u in Icc t T, |w u - 1|)
    (hrep_self : ∀ w, reparam w a = a) :
    ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ MemW1pInterval p t T (ySeq h) ∧
        ySeq h a = y a ∧ ySeq h '' Icc t T ⊆ S) ∧
      Filter.limsup (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
        multiFactoredEnergy t T Λ Ψ y ∧
      TendstoInW1pInterval p t T ySeq y := by
  obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
  have hy_int := hyW.integrableOn_deriv hp htT
  let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
  have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
  let ν : ℕ → ℝ := fun h ↦ (h : ℝ) + 1
  have hν_ge : ∀ h, 1 ≤ ν h := fun h ↦ by dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hν_pos : ∀ h, 0 < ν h := fun h ↦ zero_lt_one.trans_le (hν_ge h)
  have hν_top : Tendsto ν atTop atTop :=
    Filter.tendsto_atTop_mono (fun h ↦ by dsimp [ν]; linarith) tendsto_natCast_atTop_atTop
  let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
  let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) ∅ 1 (ν h)
  let φ : ℕ → ℝ → ℝ := fun h ↦ reparam (w h)
  have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae le_rfl (hν_pos h)
    MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
  have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
  have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T := fun h ↦ hrep_ac (w h) (hw_int h)
  have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
    fun h ↦ hrep_deriv (w h) (hw_int h)
  have hw_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w h τ := fun h ↦
    Filter.Eventually.of_forall fun τ ↦ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_ge1 : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ deriv (φ h) τ := fun h ↦
    (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
  have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
    (hφ_ge1 h).mono fun _ h1 ↦ zero_lt_one.trans_le h1
  have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by
    rw [← image_Icc_eq_of_ac_ae_deriv_pos htT (hφ_ac h) (hφ_pos h)]
    exact hrep_surj (w h) (hw_int h) (hw_ge1 h)
  have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
    fun h ↦ by
      filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
  let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
  have hySeq_mem : ∀ h,
      IsLipschitzCurveOn t T (ySeq h) ∧ MemW1pInterval p t T (ySeq h) ∧
        ySeq h a = y a ∧ ySeq h '' Icc t T ⊆ S := by
    intro h
    have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) zero_lt_one
      (hν_pos h).le (hφ_ge1 h) (hy_speed h) (hφ_surj h)
    obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
    have hψa : reparamInvOn (φ h) t T a = a := by
      have h1 := hinv.1 haI; rwa [show φ h a = a from hrep_self (w h)] at h1
    exact ⟨hW.1, hW.2.1, show y (reparamInvOn (φ h) t T a) = y a by rw [hψa], hW.2.2.2.trans hy_img⟩
  refine ⟨ySeq, hySeq_mem, ?_, ?_⟩
  · have hcongr : (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) =
        fun h ↦ ∑ i : Fin M, factoredEnergy t T (Λ i) (Ψ i) (ySeq h) := by
      ext h
      exact multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic (hySeq_mem h).2.1
    rw [hcongr, multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic hyW]
    refine (limsup_finset_sum_le Finset.univ
      (fun i h ↦ factoredEnergy t T (Λ i) (Ψ i) (ySeq h))).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact factoredEnergy_reparam_bound htT hp (hBasic i) (hS i) (hStruct i) hyW hu_sm hu_ae
      (hΛ_int i) (hBΨ i) (hCΨ i) (hBw i) zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one hν_ge
      hν_top (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) (fun _ _ ↦ rfl) (fun _ _ hτ ↦ False.elim hτ)
      (fun _ _ hτ ↦ False.elim hτ) (fun _ _ hτ ↦ False.elim hτ) (fun _ _ hτ ↦ False.elim hτ)
      hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)
  · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae zero_lt_one le_rfl hν_pos hν_top
      (fun _ ↦ MeasurableSet.empty) (fun _ ↦ empty_subset _) (fun _ ↦ disjoint_empty _)
      (fun _ _ hτ ↦ False.elim hτ) (by simp) hφ_ac hφ_deriv hφ_surj
      (fun h τ hτ ↦ hrep_dev (w h) (hw_int h) τ hτ)

/-- Finite-sum extension of Theorem 3.2 Claim 1 (`oneEndpointTraj`): non-occurrence of the
Lavrentiev gap at `y` for `∑ i, Λ_i Ψ_i`. -/
theorem multiNoLavrentievGapAt_oneEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hy : y ∈ oneEndpointTraj p t T X S)
    (hΛ_int : ∀ i : Fin M, (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievGapAt p t T Λ Ψ (oneEndpointTraj p t T X S) y := by
  obtain ⟨hyW, hy_t, hy_img⟩ := mem_oneEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := multiNoLavrentievGap_oneEndpoint_core htT hp hBasic hS hStruct
    hyW hy_img (left_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hBw (reparamFromLeft t)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromLeft htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromLeft htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromLeft_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromLeft_sub_self_le hw hτ) (reparamFromLeft_self t)
  exact multiNoLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_oneEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_t, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

/-- Finite-sum terminal-endpoint counterpart to Theorem 3.2 Claim 1 (`rightEndpointTraj`). -/
theorem multiNoLavrentievGapAt_rightEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hy : y ∈ rightEndpointTraj p t T Y S)
    (hΛ_int : ∀ i : Fin M, (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)) < ⊤)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀) :
    MultiNoLavrentievGapAt p t T Λ Ψ (rightEndpointTraj p t T Y S) y := by
  obtain ⟨hyW, hy_T, hy_img⟩ := mem_rightEndpointTraj_iff.mp hy
  obtain ⟨ySeq, hseq, hlim, htend⟩ := multiNoLavrentievGap_oneEndpoint_core htT hp hBasic hS hStruct
    hyW hy_img (right_mem_Icc.mpr htT) hΛ_int hBΨ hCΨ hBw (reparamFromRight T)
    (fun _ hw ↦ absolutelyContinuousOnInterval_reparamFromRight htT hw)
    (fun _ hw ↦ ae_deriv_reparamFromRight htT hw)
    (fun _ hw hge ↦ subset_image_reparamFromRight_of_one_le htT hw hge)
    (fun _ hw _ hτ ↦ abs_reparamFromRight_sub_self_le hw hτ) (reparamFromRight_self T)
  exact multiNoLavrentievGapAt_iff.mpr ⟨ySeq, fun h ↦ ⟨(hseq h).1,
    mem_rightEndpointTraj_iff.mpr ⟨(hseq h).2.1, (hseq h).2.2.1.trans hy_T, (hseq h).2.2.2⟩⟩,
    hlim, htend⟩

/-- Finiteness of `multiFactoredEnergy` together with uniform strict positivity of each `Ψ i`
implies finite integral of each Lagrangian `Λ i` along `y`. -/
theorem lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hyW : MemW1pInterval p t T y) (hFy : multiFactoredEnergy t T Λ Ψ y < ⊤)
    (hPΨ : ∀ i : Fin M, ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ i (s, z)) :
    ∀ i : Fin M, (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)) < ⊤ := by
  have hsum_eq := multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic hyW
  intro i
  have hFy_i : factoredEnergy t T (Λ i) (Ψ i) y < ⊤ := by
    rw [hsum_eq] at hFy
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt hFy
  obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ i
  exact (lintegral_lagrangian_le_div_of_psi_ge hmΨ hPΨ').trans_lt
    (ENNReal.div_lt_top hFy_i.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')

end MultiTheorem32

end Papers.arxiv_2201_07222
