module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12249.TransportSemigroup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.LinearAlgebra.LinearPMap.Shift

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.ProdApproximation

/-!
# Fiberwise Velocity Scattering Operator on $L^1(\Omega \times V)$

This module extends `Papers.arxiv_2206_12249.TransportSemigroup` with the bounded fiberwise
velocity scattering operator $I_\Omega \otimes K$ under standard Lean axioms for
Étienne Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for
Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`:

1. **Fiberwise velocity scattering operator**:
   - `fiberScatteringOp`: lifts a bounded operator $K \in \mathcal{L}(L^1(V))$ to
     $I_\Omega \otimes K \in \mathcal{L}(L^1(\Omega \times V))$ by dense continuous extension
     from finite linear combinations of measurable rectangles, satisfying
     `opNorm_fiberScatteringOp_le`, `fiberScatteringOp_zero`, `fiberScatteringOp_nonneg`, and
     `integral_fiberScatteringOp_le`.

(The perturbed transport semigroup, mass-loss inequality, Section 3.2 Proposition 3.1, and 3D
witnesses continue in `TransportEvolution` and `TransportGRE`.)

## Main declarations

- `Papers.arxiv_2206_12249.fiberScatteringOp`
- `Papers.arxiv_2206_12249.opNorm_fiberScatteringOp_le`
- `Papers.arxiv_2206_12249.fiberScatteringOp_indicator_prod`
- `Papers.arxiv_2206_12249.fiberScatteringOp_zero`
- `Papers.arxiv_2206_12249.fiberScatteringOp_nonneg`
- `Papers.arxiv_2206_12249.integral_fiberScatteringOp_le`

## Source correspondence

- `GREArXiv.tex`, Section 3.2:
  - Lines 238–249 (eq. `(3)`): `fiberScatteringOp`,
    `opNorm_fiberScatteringOp_le`, `fiberScatteringOp_zero`, `fiberScatteringOp_nonneg`,
    `integral_fiberScatteringOp_le`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Filter Function MeasureTheory Metric NormedSpace Set Topology
open scoped ENNReal NNReal symmDiff

/-! ### Fiberwise Scattering Operator -/

section FiberScattering

private structure FiniteMeasSet {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  set : Set α
  meas : MeasurableSet set
  lt_top : μ set < ⊤

private lemma memLp_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : FiniteMeasSet μ) :
    MemLp (A.set.indicator (fun _ : α ↦ (1 : ℝ))) 1 μ := by
  rw [memLp_one_iff_integrable]
  exact (integrableOn_const (hs := A.lt_top.ne)).integrable_indicator A.meas

private lemma memLp_tensorProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (A : FiniteMeasSet μ) (g : Lp ℝ 1 ν) :
    MemLp (fun p : α × β ↦ A.set.indicator (fun _ : α ↦ (1 : ℝ)) p.1 • (g : β → ℝ) p.2)
      1 (μ.prod ν) := by
  change eLpNorm (fun p : α × β ↦ A.set.indicator (fun _ : α ↦ (1 : ℝ)) p.1 • (g : β → ℝ) p.2)
    1 (μ.prod ν) < ∞
  rw [TauCeti.eLpNorm_prod_smul (memLp_indicator_one A).aestronglyMeasurable
    (Lp.aestronglyMeasurable g)]
  exact ENNReal.mul_lt_top (memLp_indicator_one A).eLpNorm_lt_top (Lp.eLpNorm_lt_top g)

private def tensorElem {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) (g : Lp ℝ 1 (volume.restrict V)) :
    TransportL1 Ω V :=
  (memLp_tensorProd A g).toLp _

private lemma tensorElem_ae {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) (g : Lp ℝ 1 (volume.restrict V)) :
    (tensorElem Ω V A g : PhaseSpace d → ℝ) =ᵐ[phaseMeasure Ω V]
      fun p ↦ A.set.indicator (fun _ ↦ (1 : ℝ)) p.1 * (g : EuclideanSpace ℝ (Fin d) → ℝ) p.2 :=
  MemLp.coeFn_toLp _

private lemma tensorElem_add {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) (g₁ g₂ : Lp ℝ 1 (volume.restrict V)) :
    tensorElem Ω V A (g₁ + g₂) = tensorElem Ω V A g₁ + tensorElem Ω V A g₂ := by
  ext
  filter_upwards [tensorElem_ae Ω V A (g₁ + g₂),
    Lp.coeFn_add (tensorElem Ω V A g₁) (tensorElem Ω V A g₂),
    tensorElem_ae Ω V A g₁, tensorElem_ae Ω V A g₂,
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g₁ g₂)] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

private lemma tensorElem_smul {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) (c : ℝ) (g : Lp ℝ 1 (volume.restrict V)) :
    tensorElem Ω V A (c • g) = c • tensorElem Ω V A g := by
  ext
  filter_upwards [tensorElem_ae Ω V A (c • g),
    Lp.coeFn_smul c (tensorElem Ω V A g), tensorElem_ae Ω V A g,
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with p h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring

private lemma tensorElem_zero {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) :
    tensorElem Ω V A 0 = 0 := by
  simpa using tensorElem_smul Ω V A 0 0

private lemma tensorElem_nonneg {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) {g : Lp ℝ 1 (volume.restrict V)} (hg : 0 ≤ g) :
    0 ≤ tensorElem Ω V A g := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [tensorElem_ae Ω V A g,
    Measure.quasiMeasurePreserving_snd.ae ((Lp.coeFn_nonneg _).mpr hg)] with p hp hgp
  rw [hp]; exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hgp

private lemma coeFn_finset_sum_ae {α : Type} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 1 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 1 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx; rw [Finset.sum_empty]; exact hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    simp only [Pi.add_apply, Finset.sum_insert ha] at hadd ⊢
    rw [hadd, hsum]

private abbrev RectGen {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :=
  FiniteMeasSet (volume.restrict Ω) × Lp ℝ 1 (volume.restrict V)

private abbrev RectFree {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :=
  RectGen Ω V →₀ ℝ

private def rectEmbed {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    RectFree Ω V →ₗ[ℝ] TransportL1 Ω V :=
  Finsupp.linearCombination ℝ fun p ↦ tensorElem Ω V p.1 p.2

private def rectMap {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)) :
    RectFree Ω V →ₗ[ℝ] TransportL1 Ω V :=
  Finsupp.linearCombination ℝ fun p ↦ tensorElem Ω V p.1 (K p.2)

private lemma exists_finset_disjoint_partition {α : Type} [MeasurableSpace α]
    {μ : Measure α} (ℱ : Finset (FiniteMeasSet μ)) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → FiniteMeasSet μ) (sub : ι → FiniteMeasSet μ → Bool),
      Pairwise (Disjoint on fun i ↦ (D i).set) ∧
      (∀ i A, sub i A = true → (D i).set ⊆ A.set) ∧
      ∀ A ∈ ℱ, ∀ x : α,
        A.set.indicator (fun _ : α ↦ (1 : ℝ)) x =
          ∑ i : ι, if sub i A = true then
            (D i).set.indicator (fun _ : α ↦ (1 : ℝ)) x else 0 := by
  classical
  let ι := {b : ℱ → Bool // ∃ S : ℱ, b S = true}
  let D : ι → FiniteMeasSet μ := fun b ↦
    ⟨⋂ S : ℱ, if b.1 S then S.1.set else S.1.setᶜ,
      MeasurableSet.iInter fun S ↦ by split_ifs <;> [exact S.1.meas; exact S.1.meas.compl],
      by
        obtain ⟨S₀, hS₀⟩ := b.2
        exact lt_of_le_of_lt (measure_mono (Set.iInter_subset _ S₀))
          (by simpa [hS₀] using S₀.1.lt_top)⟩
  let sub : ι → FiniteMeasSet μ → Bool := fun b A ↦
    if hA : A ∈ ℱ then b.1 ⟨A, hA⟩ else false
  refine ⟨ι, inferInstance, D, sub, ?_, ?_, ?_⟩
  · intro b₁ b₂ hne
    obtain ⟨S, hS⟩ := Function.ne_iff.mp (fun h : b₁.1 = b₂.1 ↦ hne (Subtype.ext h))
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hm₁ := Set.mem_iInter.mp hx₁ S
    have hm₂ := Set.mem_iInter.mp hx₂ S
    cases hb₁ : b₁.1 S <;> cases hb₂ : b₂.1 S <;> simp_all
  · intro b A hsub
    dsimp only [sub] at hsub
    split_ifs at hsub with hA
    intro y hy
    simpa [hsub] using Set.mem_iInter.mp hy ⟨A, hA⟩
  · intro A hA x
    let S₀ : ℱ := ⟨A, hA⟩
    have hsub_eq : ∀ b : ι, sub b A = b.1 S₀ := fun b ↦ by
      dsimp only [sub, S₀]
      rw [dite_eq_left hA]
    simp_rw [hsub_eq]
    by_cases hxA : x ∈ A.set
    · rw [Set.indicator_of_mem hxA]
      let bx : ι := ⟨fun S ↦ decide (x ∈ S.1.set), ⟨S₀, decide_eq_true hxA⟩⟩
      rw [Finset.sum_eq_single bx]
      · have hbx0 : bx.1 S₀ = true := decide_eq_true hxA
        simp only [hbx0, ↓reduceIte]
        symm
        refine Set.indicator_of_mem (Set.mem_iInter.mpr fun S ↦ ?_) _
        by_cases hxS : x ∈ S.1.set <;> simp [bx, hxS]
      · intro b _ hne
        split_ifs with hb₀
        · refine Set.indicator_of_notMem (fun hxDb ↦ hne (Subtype.ext (funext fun S ↦ ?_))) _
          have hm := Set.mem_iInter.mp hxDb S
          by_cases hxS : x ∈ S.1.set <;> cases hbS : b.1 S <;> simp_all [bx]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ bx) hm
    · rw [Set.indicator_of_notMem hxA]
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hb₀
      · exact Set.indicator_of_notMem
          (fun hxDb ↦ hxA (by simpa [S₀, hb₀] using Set.mem_iInter.mp hxDb S₀)) _
      · rfl

private lemma sum_disjoint_tensorElem_ae {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    {ι : Type} [Fintype ι] (D : ι → FiniteMeasSet (volume.restrict Ω))
    (η : ι → Lp ℝ 1 (volume.restrict V)) :
    ((∑ i : ι, tensorElem Ω V (D i) (η i) : TransportL1 Ω V) : PhaseSpace d → ℝ) =ᵐ[
        phaseMeasure Ω V]
      fun p ↦ ∑ i : ι, (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (η i : EuclideanSpace ℝ (Fin d) → ℝ) p.2 := by
  filter_upwards [coeFn_finset_sum_ae Finset.univ (fun i ↦ tensorElem Ω V (D i) (η i)),
    (eventually_all_finset Finset.univ).mpr fun i _ ↦ tensorElem_ae Ω V (D i) (η i)] with
    p hp hall
  rw [hp]
  exact Finset.sum_congr rfl fun i hi ↦ hall i hi

private lemma integral_finset_sum_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
        Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦
      Finset.induction_on t (fun _ ↦ integrable_zero α ℝ μ) fun b t hb iht hft ↦ by
        simp_rw [Finset.sum_insert hb]
        exact (hft b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_sum_disjoint_tensorElem {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    {ι : Type} [Fintype ι] (D : ι → FiniteMeasSet (volume.restrict Ω))
    (hdisj : Pairwise (Disjoint on fun i ↦ (D i).set))
    (η : ι → Lp ℝ 1 (volume.restrict V)) :
    ‖∑ i : ι, tensorElem Ω V (D i) (η i)‖ =
      ∑ i : ι, (volume.restrict Ω (D i).set).toReal * ‖η i‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hae : (fun p : PhaseSpace d ↦
        ‖((∑ i : ι, tensorElem Ω V (D i) (η i) : TransportL1 Ω V) : PhaseSpace d → ℝ) p‖) =ᵐ[
        phaseMeasure Ω V]
      fun p : PhaseSpace d ↦
        ∑ i : ι, (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          ‖(η i : EuclideanSpace ℝ (Fin d) → ℝ) p.2‖ := by
    filter_upwards [sum_disjoint_tensorElem_ae Ω V D η] with p hp
    rw [hp]
    by_cases hex : ∃ i₀ : ι, p.1 ∈ (D i₀).set
    · obtain ⟨i₀, hi₀⟩ := hex
      have hnot : ∀ i : ι, i ≠ i₀ → p.1 ∉ (D i).set := fun i hne hmem ↦
        Set.disjoint_left.mp (hdisj hne) hmem hi₀
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp [hi₀, Real.norm_eq_abs]
      · intro i _ hne; simp [hnot i hne]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
      · intro i _ hne; simp [hnot i hne]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · push Not at hex
      simp [hex]
  rw [integral_congr_ae hae, phaseMeasure_def, integral_finset_sum_ae _ _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          ‖(η i : EuclideanSpace ℝ (Fin d) → ℝ) p.2‖)
        ((volume.restrict Ω).prod (volume.restrict V)) :=
      (memLp_one_iff_integrable.mp (memLp_indicator_one (D i))).mul_prod
        (memLp_one_iff_integrable.mp (Lp.memLp (η i))).norm
    rw [integral_prod _ hint_prod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, integral_indicator (D i).meas, setIntegral_const, smul_eq_mul,
      mul_one, MeasureTheory.L1.norm_eq_integral_norm]
    rfl
  · exact ((memLp_one_iff_integrable.mp (memLp_indicator_one (D i))).mul_prod
      (memLp_one_iff_integrable.mp (Lp.memLp (η i))).norm)

private lemma rectEmbed_and_rectMap_eq_disjoint_sum {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (u : RectFree Ω V) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → FiniteMeasSet (volume.restrict Ω))
      (η : ι → Lp ℝ 1 (volume.restrict V)),
      Pairwise (Disjoint on fun i ↦ (D i).set) ∧
      rectEmbed Ω V u = ∑ i : ι, tensorElem Ω V (D i) (η i) ∧
      rectMap Ω V K u = ∑ i : ι, tensorElem Ω V (D i) (K (η i)) := by
  classical
  let ℱ : Finset (FiniteMeasSet (volume.restrict Ω)) := u.support.image Prod.fst
  obtain ⟨ι, hfin, D, sub, hdisj, _, hpart⟩ := exists_finset_disjoint_partition ℱ
  let η : ι → Lp ℝ 1 (volume.restrict V) := fun i ↦
    ∑ q ∈ u.support, if sub i q.1 = true then u q • q.2 else 0
  refine ⟨ι, hfin, D, η, hdisj, ?_, ?_⟩
  · ext
    have hsum1 : ((rectEmbed Ω V u : TransportL1 Ω V) : PhaseSpace d → ℝ) =ᵐ[phaseMeasure Ω V]
        fun p ↦ ∑ q ∈ u.support, u q *
          (q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
      rw [rectEmbed, Finsupp.linearCombination_apply, Finsupp.sum]
      filter_upwards [coeFn_finset_sum_ae u.support (fun q ↦ u q • tensorElem Ω V q.1 q.2),
        (eventually_all_finset u.support).mpr fun q _ ↦
          Lp.coeFn_smul (u q) (tensorElem Ω V q.1 q.2),
        (eventually_all_finset u.support).mpr fun q _ ↦ tensorElem_ae Ω V q.1 q.2] with
        p h1 h2 h3
      rw [h1]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [h2 q hq, Pi.smul_apply, smul_eq_mul, h3 q hq]
    filter_upwards [hsum1, sum_disjoint_tensorElem_ae Ω V D η,
      (eventually_all_finset Finset.univ).mpr fun i _ ↦
        Measure.quasiMeasurePreserving_snd.ae
          (coeFn_finset_sum_ae u.support
            (fun q ↦ if sub i q.1 = true then u q • q.2 else 0)),
      (eventually_all_finset u.support).mpr fun q _ ↦
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul (u q) q.2),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero ℝ 1 (volume.restrict V))] with
      p h1 h2 h3 h4 h0
    rw [h1, h2]
    have hη_eval : ∀ i : ι, (η i : EuclideanSpace ℝ (Fin d) → ℝ) p.2 =
        ∑ q ∈ u.support, if sub i q.1 = true then
          u q * (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0 := fun i ↦ by
      rw [h3 i (Finset.mem_univ i)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      split_ifs
      · rw [h4 q hq, Pi.smul_apply, smul_eq_mul]
      · rw [h0, Pi.zero_apply]
    simp_rw [hη_eval]
    have hpart_eval : ∀ q ∈ u.support,
        q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 =
          ∑ i : ι, if sub i q.1 = true then
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 else 0 := fun q hq ↦
      hpart q.1 (Finset.mem_image_of_mem Prod.fst hq) p.1
    calc ∑ q ∈ u.support, u q *
            (q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2)
        = ∑ q ∈ u.support, u q *
            ((∑ i : ι, if sub i q.1 = true then
              (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 else 0) *
              (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [hpart_eval q hq]
      _ = ∑ q ∈ u.support, ∑ i : ι,
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (if sub i q.1 = true then
                u q * (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i : ι, ∑ q ∈ u.support,
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (if sub i q.1 = true then
                u q * (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0) :=
          Finset.sum_comm
      _ = ∑ i : ι, (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            ∑ q ∈ u.support, if sub i q.1 = true then
              u q * (q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  · ext
    have hKη : ∀ i : ι, K (η i) =
        ∑ q ∈ u.support, if sub i q.1 = true then u q • K q.2 else 0 := fun i ↦ by
      dsimp only [η]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs
      · exact map_smul K (u q) q.2
      · exact map_zero K
    have hsum1 : ((rectMap Ω V K u : TransportL1 Ω V) : PhaseSpace d → ℝ) =ᵐ[phaseMeasure Ω V]
        fun p ↦ ∑ q ∈ u.support, u q *
          (q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
      rw [rectMap, Finsupp.linearCombination_apply, Finsupp.sum]
      filter_upwards [coeFn_finset_sum_ae u.support (fun q ↦ u q • tensorElem Ω V q.1 (K q.2)),
        (eventually_all_finset u.support).mpr fun q _ ↦
          Lp.coeFn_smul (u q) (tensorElem Ω V q.1 (K q.2)),
        (eventually_all_finset u.support).mpr fun q _ ↦ tensorElem_ae Ω V q.1 (K q.2)] with
        p h1 h2 h3
      rw [h1]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [h2 q hq, Pi.smul_apply, smul_eq_mul, h3 q hq]
    simp_rw [hKη]
    filter_upwards [hsum1,
      sum_disjoint_tensorElem_ae Ω V D (fun i ↦
        ∑ q ∈ u.support, if sub i q.1 = true then u q • K q.2 else 0),
      (eventually_all_finset Finset.univ).mpr fun i _ ↦
        Measure.quasiMeasurePreserving_snd.ae
          (coeFn_finset_sum_ae u.support
            (fun q ↦ if sub i q.1 = true then u q • K q.2 else 0)),
      (eventually_all_finset u.support).mpr fun q _ ↦
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul (u q) (K q.2)),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero ℝ 1 (volume.restrict V))] with
      p h1 h2 h3 h4 h0
    rw [h1, h2]
    have hKη_eval : ∀ i : ι,
        ((∑ q ∈ u.support, if sub i q.1 = true then u q • K q.2 else 0 :
          Lp ℝ 1 (volume.restrict V)) : EuclideanSpace ℝ (Fin d) → ℝ) p.2 =
        ∑ q ∈ u.support, if sub i q.1 = true then
          u q * (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0 := fun i ↦ by
      rw [h3 i (Finset.mem_univ i)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      split_ifs
      · rw [h4 q hq, Pi.smul_apply, smul_eq_mul]
      · rw [h0, Pi.zero_apply]
    simp_rw [hKη_eval]
    have hpart_eval : ∀ q ∈ u.support,
        q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 =
          ∑ i : ι, if sub i q.1 = true then
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 else 0 := fun q hq ↦
      hpart q.1 (Finset.mem_image_of_mem Prod.fst hq) p.1
    calc ∑ q ∈ u.support, u q *
            (q.1.set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2)
        = ∑ q ∈ u.support, u q *
            ((∑ i : ι, if sub i q.1 = true then
              (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 else 0) *
              (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [hpart_eval q hq]
      _ = ∑ q ∈ u.support, ∑ i : ι,
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (if sub i q.1 = true then
                u q * (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i : ι, ∑ q ∈ u.support,
            (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              (if sub i q.1 = true then
                u q * (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0) :=
          Finset.sum_comm
      _ = ∑ i : ι, (D i).set.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            ∑ q ∈ u.support, if sub i q.1 = true then
              u q * (K q.2 : EuclideanSpace ℝ (Fin d) → ℝ) p.2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

private lemma norm_rectMap_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (u : RectFree Ω V) :
    ‖rectMap Ω V K u‖ ≤ ‖K‖ * ‖rectEmbed Ω V u‖ := by
  obtain ⟨ι, _, D, η, hdisj, hemb, hmap⟩ := rectEmbed_and_rectMap_eq_disjoint_sum Ω V K u
  rw [hemb, hmap, norm_sum_disjoint_tensorElem Ω V D hdisj (fun i ↦ K (η i)),
    norm_sum_disjoint_tensorElem Ω V D hdisj η, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (volume.restrict Ω (D i).set).toReal * ‖K (η i)‖
      ≤ (volume.restrict Ω (D i).set).toReal * (‖K‖ * ‖η i‖) :=
        mul_le_mul_of_nonneg_left (K.le_opNorm (η i)) ENNReal.toReal_nonneg
    _ = ‖K‖ * ((volume.restrict Ω (D i).set).toReal * ‖η i‖) := by ring

private lemma indicator_rect_mem_range_rectEmbed {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (A : FiniteMeasSet (volume.restrict Ω)) (B : FiniteMeasSet (volume.restrict V)) :
    (memLp_indicator_one ⟨A.set ×ˢ B.set, A.meas.prod B.meas, by
      rw [phaseMeasure_def, Measure.prod_prod]
      exact ENNReal.mul_lt_top A.lt_top B.lt_top⟩).toLp
        ((A.set ×ˢ B.set).indicator (fun _ : PhaseSpace d ↦ (1 : ℝ))) ∈
      LinearMap.range (rectEmbed Ω V) := by
  refine ⟨Finsupp.single (A, (memLp_indicator_one B).toLp (B.set.indicator fun _ ↦ (1 : ℝ))) 1, ?_⟩
  rw [rectEmbed, Finsupp.linearCombination_single, one_smul]
  ext
  filter_upwards [MemLp.coeFn_toLp (memLp_indicator_one ⟨A.set ×ˢ B.set, A.meas.prod B.meas, by
      rw [phaseMeasure_def, Measure.prod_prod]
      exact ENNReal.mul_lt_top A.lt_top B.lt_top⟩),
    tensorElem_ae Ω V A ((memLp_indicator_one B).toLp (B.set.indicator fun _ ↦ (1 : ℝ))),
    Measure.quasiMeasurePreserving_snd.ae (MemLp.coeFn_toLp (memLp_indicator_one B))] with
    p h1 h2 h3
  rw [h1, h2, h3]
  by_cases hp1 : p.1 ∈ A.set <;> by_cases hp2 : p.2 ∈ B.set <;> simp [hp1, hp2]

private lemma denseRange_rectEmbed {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    DenseRange (rectEmbed Ω V) := by
  rw [denseRange_iff_closure_range]
  have hclosure_sub :
      (LinearMap.range (rectEmbed Ω V)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    change f ∈ closure (Set.range (rectEmbed Ω V))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ :=
      Metric.mem_closure_iff.mp
        (MeasureTheory.Lp.simpleFunc.denseRange (ENNReal.one_ne_top : (1 : ℝ≥0∞) ≠ ⊤) f)
        (ε / 2) (by positivity)
    have hφ_mem : (φ : TransportL1 Ω V) ∈ (LinearMap.range (rectEmbed Ω V)).topologicalClosure := by
      clear ε hε hφ_dist
      induction φ using MeasureTheory.Lp.simpleFunc.induction one_ne_zero
        (ENNReal.one_ne_top : (1 : ℝ≥0∞) ≠ ⊤) with
      | @indicatorConst c s hs hs_lt =>
        have hsum_eq :
            ((MeasureTheory.Lp.simpleFunc.indicatorConst 1 hs hs_lt.ne c :
              MeasureTheory.Lp.simpleFunc ℝ 1 (phaseMeasure Ω V)) : TransportL1 Ω V) =
            c • ((memLp_indicator_one ⟨s, hs, hs_lt⟩).toLp
              (s.indicator (fun _ : PhaseSpace d ↦ (1 : ℝ)))) := by
          ext
          filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (μ := phaseMeasure Ω V)
              (hs := hs) (hμs := hs_lt.ne) (c := c),
            Lp.coeFn_smul c ((memLp_indicator_one ⟨s, hs, hs_lt⟩).toLp
              (s.indicator (fun _ : PhaseSpace d ↦ (1 : ℝ)))),
            MemLp.coeFn_toLp (memLp_indicator_one ⟨s, hs, hs_lt⟩)] with p h1 h2 h3
          change (MeasureTheory.indicatorConstLp 1 hs hs_lt.ne c : PhaseSpace d → ℝ) p = _
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          by_cases hp : p ∈ s <;> simp [hp]
        rw [hsum_eq]
        refine Submodule.smul_mem _ c ?_
        change _ ∈ closure (Set.range (rectEmbed Ω V))
        rw [Metric.mem_closure_iff]
        intro δ hδ
        let B : ℕ → Set (PhaseSpace d) := fun n ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n
        have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun _ ↦
          Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
        have hB_union : (⋃ n : ℕ, B n) = Set.univ := by
          ext ⟨x, v⟩
          simp only [Set.mem_iUnion, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
            Set.mem_univ, iff_true, B]
          obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖v‖)
          exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
        have hB_mono : Monotone fun n : ℕ ↦ s ∩ B n := fun m n hmn ↦
          Set.inter_subset_inter_right s (Set.prod_mono
            (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
            (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)))
        have hsup_meas : (⨆ n : ℕ, phaseMeasure Ω V (s ∩ B n)) = phaseMeasure Ω V s := by
          rw [← hB_mono.measure_iUnion, ← Set.inter_iUnion, hB_union, Set.inter_univ]
        have hs_diff_BN_ex : ∃ N : ℕ, phaseMeasure Ω V (s \ B N) < ENNReal.ofReal (δ / 2) := by
          by_cases hs0 : phaseMeasure Ω V s = 0
          · refine ⟨0, lt_of_le_of_lt (measure_mono Set.sdiff_subset) ?_⟩
            rw [hs0]
            exact ENNReal.ofReal_pos.mpr (by positivity)
          · have hlt_sup : phaseMeasure Ω V s - ENNReal.ofReal (δ / 2) <
                ⨆ n : ℕ, phaseMeasure Ω V (s ∩ B n) := by
              rw [hsup_meas]
              exact ENNReal.sub_lt_self hs_lt.ne hs0 (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_sup
            refine ⟨N, ?_⟩
            have hBN_lt : phaseMeasure Ω V (s ∩ B N) < ⊤ :=
              lt_of_le_of_lt (measure_mono Set.inter_subset_left) hs_lt
            rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_comm (B N) s,
              MeasureTheory.measure_sdiff Set.inter_subset_left
                (hs.inter (hB_meas N)).nullMeasurableSet hBN_lt.ne]
            have hle_N : phaseMeasure Ω V (s ∩ B N) ≤ phaseMeasure Ω V s :=
              measure_mono Set.inter_subset_left
            refine (ENNReal.sub_lt_iff_lt_right hBN_lt.ne hle_N).mpr ?_
            rw [add_comm]
            by_cases hle : ENNReal.ofReal (δ / 2) ≤ phaseMeasure Ω V s
            · exact (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hle).mp hN
            · exact (lt_of_not_ge hle).trans_le le_add_self
        obtain ⟨N, hs_diff_BN⟩ := hs_diff_BN_ex
        let ΩN : Set (EuclideanSpace ℝ (Fin d)) :=
          Ω ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N
        let VN : Set (EuclideanSpace ℝ (Fin d)) :=
          V ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N
        have hballN_lt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N) < ⊤ :=
          (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (N : ℝ))).measure_lt_top
        have hΩN_lt : volume ΩN < ⊤ :=
          lt_of_le_of_lt (measure_mono Set.inter_subset_right) hballN_lt
        have hVN_lt : volume VN < ⊤ :=
          lt_of_le_of_lt (measure_mono Set.inter_subset_right) hballN_lt
        have _ : IsFiniteMeasure (volume.restrict ΩN) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hΩN_lt⟩
        have _ : IsFiniteMeasure (volume.restrict VN) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hVN_lt⟩
        let ρ : Measure (PhaseSpace d) := (volume.restrict ΩN).prod (volume.restrict VN)
        have hρ_eq : ρ = (phaseMeasure Ω V).restrict (B N) := by
          dsimp only [ρ, ΩN, VN, B]
          rw [phaseMeasure_def, Measure.prod_restrict, Measure.prod_restrict,
            Measure.restrict_restrict (hB_meas N), Set.prod_inter_prod,
            Set.inter_comm _ Ω, Set.inter_comm _ V]
        obtain ⟨I, hI_rect, _, _, hI_lt⟩ :=
          TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ hs
            (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ / 2))
        let U : Set (PhaseSpace d) := ⋃ r ∈ I, r
        have hU_meas : MeasurableSet U :=
          Finset.measurableSet_biUnion I fun r hr ↦ by
            obtain ⟨a, ha, b, hb, rfl⟩ := hI_rect r hr
            exact ha.prod hb
        let U' : Set (PhaseSpace d) := U ∩ B N
        have hU'_meas : MeasurableSet U' := hU_meas.inter (hB_meas N)
        have hU'_lt : phaseMeasure Ω V U' < ⊤ :=
          lt_of_le_of_lt (measure_mono Set.inter_subset_right)
            ((Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _).trans_lt
              ((isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (N : ℝ))).prod
                (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
                  (r := (N : ℝ)))).measure_lt_top)
        have hsymm_lt : phaseMeasure Ω V (s ∆ U') < ENNReal.ofReal δ := by
          have hsub_union : s ∆ U' ⊆ (s \ B N) ∪ ((s ∆ U) ∩ B N) := by
            intro p hp
            rcases hp with ⟨hps, hpU'⟩ | ⟨hpU', hps⟩
            · by_cases hpB : p ∈ B N
              · exact Or.inr ⟨Or.inl ⟨hps, fun hpU ↦ hpU' ⟨hpU, hpB⟩⟩, hpB⟩
              · exact Or.inl ⟨hps, hpB⟩
            · exact Or.inr ⟨Or.inr ⟨hpU'.1, hps⟩, hpU'.2⟩
          have hU_sUnion : U = ⋃₀ ↑I := Set.sUnion_eq_biUnion.symm
          calc phaseMeasure Ω V (s ∆ U')
              ≤ phaseMeasure Ω V ((s \ B N) ∪ ((s ∆ U) ∩ B N)) := measure_mono hsub_union
            _ ≤ phaseMeasure Ω V (s \ B N) + phaseMeasure Ω V ((s ∆ U) ∩ B N) :=
                measure_union_le _ _
            _ = phaseMeasure Ω V (s \ B N) + ρ (⋃₀ ↑I ∆ s) := by
                rw [hρ_eq, ← hU_sUnion, symmDiff_comm (a := U),
                  Measure.restrict_apply (hs.symmDiff hU_meas)]
            _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
                ENNReal.add_lt_add hs_diff_BN hI_lt
            _ = ENNReal.ofReal δ := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        have hU'_in_range :
            (memLp_indicator_one ⟨U', hU'_meas, hU'_lt⟩).toLp
              (U'.indicator (fun _ : PhaseSpace d ↦ (1 : ℝ))) ∈
            LinearMap.range (rectEmbed Ω V) := by
          classical
          choose a ha b hb hrect using fun r (hr : r ∈ I) ↦ hI_rect r hr
          let aN (r : {r // r ∈ I}) : Set (EuclideanSpace ℝ (Fin d)) :=
            a r.1 r.2 ∩ Metric.closedBall 0 N
          let bN (r : {r // r ∈ I}) : Set (EuclideanSpace ℝ (Fin d)) :=
            b r.1 r.2 ∩ Metric.closedBall 0 N
          have haN_meas : ∀ r : {r // r ∈ I}, MeasurableSet (aN r) := fun r ↦
            (ha r.1 r.2).inter Metric.isClosed_closedBall.measurableSet
          have hbN_meas : ∀ r : {r // r ∈ I}, MeasurableSet (bN r) := fun r ↦
            (hb r.1 r.2).inter Metric.isClosed_closedBall.measurableSet
          let ℱA : Finset (FiniteMeasSet (volume.restrict Ω)) :=
            I.attach.image fun r ↦
              ⟨aN r, haN_meas r,
                lt_of_le_of_lt (measure_mono Set.inter_subset_right)
                  ((Measure.restrict_le_self _).trans_lt hballN_lt)⟩
          obtain ⟨ι, _, D, subD, hdisjD, hsubD, hpartD⟩ := exists_finset_disjoint_partition ℱA
          let Aof (r : {r // r ∈ I}) : FiniteMeasSet (volume.restrict Ω) :=
            ⟨aN r, haN_meas r,
              lt_of_le_of_lt (measure_mono Set.inter_subset_right)
                ((Measure.restrict_le_self _).trans_lt hballN_lt)⟩
          let Bi : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
            ⋃ r ∈ I.attach.filter (fun r ↦ subD i (Aof r) = true), bN r
          have hBi_meas : ∀ i : ι, MeasurableSet (Bi i) := fun i ↦
            Finset.measurableSet_biUnion _ fun r _ ↦ hbN_meas r
          have hBi_lt : ∀ i : ι, volume.restrict V (Bi i) < ⊤ := fun i ↦ by
            have hsub : Bi i ⊆ Metric.closedBall 0 N :=
              Set.iUnion₂_subset fun r _ ↦ Set.inter_subset_right
            exact lt_of_le_of_lt (measure_mono hsub)
              ((Measure.restrict_le_self _).trans_lt hballN_lt)
          let gB : ι → Lp ℝ 1 (volume.restrict V) := fun i ↦
            (memLp_indicator_one ⟨Bi i, hBi_meas i, hBi_lt i⟩).toLp
              ((Bi i).indicator fun _ ↦ (1 : ℝ))
          refine ⟨∑ i : ι, Finsupp.single (D i, gB i) 1, ?_⟩
          rw [rectEmbed, map_sum]
          simp_rw [Finsupp.linearCombination_single, one_smul]
          ext
          filter_upwards [MemLp.coeFn_toLp (memLp_indicator_one ⟨U', hU'_meas, hU'_lt⟩),
            sum_disjoint_tensorElem_ae Ω V D gB,
            (eventually_all_finset Finset.univ).mpr fun i _ ↦
              Measure.quasiMeasurePreserving_snd.ae
                (MemLp.coeFn_toLp (memLp_indicator_one ⟨Bi i, hBi_meas i, hBi_lt i⟩))] with
            p h1 h2 h3
          rw [h1, h2]
          have hgB_eval : ∀ i : ι, (gB i : EuclideanSpace ℝ (Fin d) → ℝ) p.2 =
              (Bi i).indicator (fun _ ↦ (1 : ℝ)) p.2 := fun i ↦ h3 i (Finset.mem_univ i)
          simp_rw [hgB_eval]
          have hmem_iff : p ∈ U' ↔ ∃ i : ι, p.1 ∈ (D i).set ∧ p.2 ∈ Bi i := by
            refine ⟨fun hpU' ↦ ?_, fun ⟨i, hp1, hp2⟩ ↦ ?_⟩
            · obtain ⟨hpU, hpBN⟩ := hpU'
              rw [Set.mem_iUnion] at hpU
              obtain ⟨r₀, hpU⟩ := hpU
              rw [Set.mem_iUnion] at hpU
              obtain ⟨hr₀, hpr₀⟩ := hpU
              rw [hrect r₀ hr₀] at hpr₀
              let r' : {r // r ∈ I} := ⟨r₀, hr₀⟩
              have hp1_aN : p.1 ∈ aN r' := ⟨hpr₀.1, hpBN.1⟩
              have hp2_bN : p.2 ∈ bN r' := ⟨hpr₀.2, hpBN.2⟩
              have hpart_x :=
                hpartD (Aof r') (Finset.mem_image_of_mem _ (Finset.mem_attach _ r')) p.1
              rw [Set.indicator_of_mem hp1_aN] at hpart_x
              have hex_i : ∃ i : ι, subD i (Aof r') = true ∧ p.1 ∈ (D i).set := by
                by_contra hnot; push Not at hnot
                have hzero : (∑ i : ι, if subD i (Aof r') = true then
                    (D i).set.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p.1
                    else 0) = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by
                    split_ifs with hsub
                    · exact Set.indicator_of_notMem (hnot i hsub) _
                    · rfl
                linarith
              obtain ⟨i, hsub_i, hp1_D⟩ := hex_i
              refine ⟨i, hp1_D, Set.mem_iUnion₂.mpr ⟨r', ?_, hp2_bN⟩⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ r', hsub_i⟩
            · obtain ⟨r', hr'_filt, hp2_bN⟩ := Set.mem_iUnion₂.mp hp2
              have hsub_i : (D i).set ⊆ aN r' := hsubD i (Aof r') (Finset.mem_filter.mp hr'_filt).2
              have hp1_aN : p.1 ∈ aN r' := hsub_i hp1
              refine ⟨Set.mem_iUnion₂.mpr ⟨r'.1, r'.2, ?_⟩, ⟨hp1_aN.2, hp2_bN.2⟩⟩
              rw [hrect r'.1 r'.2]
              exact ⟨hp1_aN.1, hp2_bN.1⟩
          by_cases hpU' : p ∈ U'
          · rw [Set.indicator_of_mem hpU']
            obtain ⟨i₀, hp1, hp2⟩ := hmem_iff.mp hpU'
            have hnot : ∀ i : ι, i ≠ i₀ → p.1 ∉ (D i).set := fun i hne hmem ↦
              Set.disjoint_left.mp (hdisjD hne) hmem hp1
            rw [Finset.sum_eq_single i₀]
            · simp [hp1, hp2]
            · intro i _ hne; simp [hnot i hne]
            · intro hm; exact absurd (Finset.mem_univ i₀) hm
          · rw [Set.indicator_of_notMem hpU']
            refine Finset.sum_eq_zero (M := ℝ) fun i _ ↦ ?_
            by_cases hp1 : p.1 ∈ (D i).set
            · have hp2 : p.2 ∉ Bi i := fun hp2 ↦ hpU' (hmem_iff.mpr ⟨i, hp1, hp2⟩)
              simp [hp1, hp2]
            · simp [hp1]
        refine ⟨_, hU'_in_range, ?_⟩
        rw [dist_comm, dist_eq_norm, MeasureTheory.L1.norm_eq_integral_norm]
        have hae_diff :
            (fun p : PhaseSpace d ↦
              ‖((memLp_indicator_one ⟨U', hU'_meas, hU'_lt⟩).toLp
                  (U'.indicator (fun _ ↦ (1 : ℝ))) -
                (memLp_indicator_one ⟨s, hs, hs_lt⟩).toLp
                  (s.indicator (fun _ ↦ (1 : ℝ)))) p‖) =ᵐ[phaseMeasure Ω V]
            (s ∆ U').indicator (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [Lp.coeFn_sub
              ((memLp_indicator_one ⟨U', hU'_meas, hU'_lt⟩).toLp
                (U'.indicator (fun _ ↦ (1 : ℝ))))
              ((memLp_indicator_one ⟨s, hs, hs_lt⟩).toLp
                (s.indicator (fun _ ↦ (1 : ℝ)))),
            MemLp.coeFn_toLp (memLp_indicator_one ⟨U', hU'_meas, hU'_lt⟩),
            MemLp.coeFn_toLp (memLp_indicator_one ⟨s, hs, hs_lt⟩)] with p hsub hU'p hsp
          rw [hsub, Pi.sub_apply, hU'p, hsp]
          by_cases hpU' : p ∈ U' <;> by_cases hps : p ∈ s <;>
            simp [hpU', hps, Set.mem_symmDiff]
        rw [integral_congr_ae hae_diff, integral_indicator (hs.symmDiff hU'_meas),
          setIntegral_const, smul_eq_mul, mul_one]
        exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsymm_lt).trans_eq
          (ENNReal.toReal_ofReal hδ.le)
      | add f g _ ihf ihg =>
        exact Submodule.add_mem _ ihf ihg
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hφ_mem (ε / 2) (by positivity)
    refine ⟨y, hy_mem, ?_⟩
    exact (dist_triangle f (φ : TransportL1 Ω V) y).trans_lt (by linarith)
  exact congrArg SetLike.coe hclosure_sub

private lemma fiberScatteringOp_spec {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)) :
    ∃ T : TransportL1 Ω V →L[ℝ] TransportL1 Ω V,
      ‖T‖ ≤ ‖K‖ ∧
      ∀ (A : FiniteMeasSet (volume.restrict Ω)) (g : Lp ℝ 1 (volume.restrict V)),
        T (tensorElem Ω V A g) = tensorElem Ω V A (K g) := by
  let S : LinearMap.range (rectEmbed Ω V) →L[ℝ] TransportL1 Ω V :=
    (rectMap Ω V K).compLeftInverse (rectEmbed Ω V)
  let e : LinearMap.range (rectEmbed Ω V) →L[ℝ] TransportL1 Ω V :=
    (LinearMap.range (rectEmbed Ω V)).subtypeL
  have he_dense : DenseRange e := by
    intro x
    have hx := denseRange_rectEmbed Ω V x
    have hrange : Set.range e = Set.range (rectEmbed Ω V) := by
      ext y; simp [e]
    rwa [hrange]
  have he_unif : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let T : TransportL1 Ω V →L[ℝ] TransportL1 Ω V := S.extend e
  refine ⟨T, ?_, ?_⟩
  · calc ‖T‖ ≤ (1 : ℝ≥0) * ‖S‖ :=
          S.opNorm_extend_le (N := 1) he_dense fun x ↦ by simp [e]
      _ = ‖S‖ := one_mul _
      _ ≤ ‖K‖ := LinearMap.opNorm_compLeftInverse_le (norm_nonneg K) (norm_rectMap_le Ω V K)
  · intro A g
    have hmem : tensorElem Ω V A g ∈ LinearMap.range (rectEmbed Ω V) :=
      ⟨Finsupp.single (A, g) 1, by simp [rectEmbed]⟩
    have h1 : T (e ⟨tensorElem Ω V A g, hmem⟩) = S ⟨tensorElem Ω V A g, hmem⟩ :=
      S.extend_eq he_dense he_unif ⟨tensorElem Ω V A g, hmem⟩
    have h2 : S ⟨tensorElem Ω V A g, hmem⟩ = tensorElem Ω V A (K g) := by
      have happly := LinearMap.compLeftInverse_apply_of_bdd
        (f := rectMap Ω V K) (g := rectEmbed Ω V)
        ⟨‖K‖, norm_rectMap_le Ω V K⟩ (Finsupp.single (A, g) 1) (tensorElem Ω V A g)
        (by simp [rectEmbed])
      simpa [S, rectMap] using happly
    exact h1.trans h2

/-- **Fiberwise velocity scattering operator $I_\Omega \otimes K \in \mathcal{L}(L^1(\Omega \times
V))$** extending a bounded velocity scattering operator $K \in \mathcal{L}(L^1(V))$ by dense
continuous extension from measurable rectangles. -/
def fiberScatteringOp {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)) :
    TransportL1 Ω V →L[ℝ] TransportL1 Ω V :=
  Classical.choose (fiberScatteringOp_spec Ω V K)

/-- Operator norm bound `‖fiberScatteringOp Ω V K‖ ≤ ‖K‖`. -/
theorem opNorm_fiberScatteringOp_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)) :
    ‖fiberScatteringOp Ω V K‖ ≤ ‖K‖ :=
  (Classical.choose_spec (fiberScatteringOp_spec Ω V K)).1

private theorem fiberScatteringOp_tensorElem {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    (A : FiniteMeasSet (volume.restrict Ω)) (g : Lp ℝ 1 (volume.restrict V)) :
    fiberScatteringOp Ω V K (tensorElem Ω V A g) = tensorElem Ω V A (K g) :=
  (Classical.choose_spec (fiberScatteringOp_spec Ω V K)).2 A g

/-- Action of `fiberScatteringOp Ω V K` on an indicator rectangle `1_{A × W}` for finite-measure
measurable subsets `A ⊆ Ω` and `W ⊆ V`: equals `1_A(x) • K(1_W)(v)` a.e. on `Ω × V`. -/
theorem fiberScatteringOp_indicator_prod {d : ℕ}
    (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
    {A W : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hA_lt : volume.restrict Ω A < ⊤)
    (hW : MeasurableSet W) (hW_lt : volume.restrict V W < ⊤)
    (hW_mem : MemLp (W.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 1
      (volume.restrict V) :=
      memLp_one_iff_integrable.mpr
        ((integrableOn_const (hs := hW_lt.ne)).integrable_indicator hW))
    (hAW_mem : MemLp ((A ×ˢ W).indicator (fun _ : PhaseSpace d ↦ (1 : ℝ))) 1
      (phaseMeasure Ω V) :=
      memLp_one_iff_integrable.mpr
        ((integrableOn_const (hs := by
          rw [phaseMeasure_def, Measure.prod_prod]
          exact (ENNReal.mul_lt_top hA_lt hW_lt).ne)).integrable_indicator (hA.prod hW))) :
    ((fiberScatteringOp Ω V K
        (hAW_mem.toLp ((A ×ˢ W).indicator (fun _ : PhaseSpace d ↦ (1 : ℝ)))) :
        TransportL1 Ω V) : PhaseSpace d → ℝ) =ᵐ[phaseMeasure Ω V]
      fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        ((K (hW_mem.toLp (W.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))) :
          EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
  let Aset : FiniteMeasSet (volume.restrict Ω) := ⟨A, hA, hA_lt⟩
  have heq : hAW_mem.toLp ((A ×ˢ W).indicator (fun _ : PhaseSpace d ↦ (1 : ℝ))) =
      tensorElem Ω V Aset (hW_mem.toLp (W.indicator fun _ ↦ (1 : ℝ))) := by
    ext
    filter_upwards [MemLp.coeFn_toLp hAW_mem, tensorElem_ae Ω V Aset (hW_mem.toLp _),
      Measure.quasiMeasurePreserving_snd.ae (MemLp.coeFn_toLp hW_mem)] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3]
    by_cases hpA : p.1 ∈ A <;> by_cases hpW : p.2 ∈ W <;> simp [Aset, hpA, hpW]
  rw [heq, fiberScatteringOp_tensorElem]
  exact tensorElem_ae Ω V Aset (K (hW_mem.toLp _))

private lemma exists_disjoint_nonneg_approx {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    {f : TransportL1 Ω V} (hf : 0 ≤ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → FiniteMeasSet (volume.restrict Ω))
      (η : ι → Lp ℝ 1 (volume.restrict V)),
      Pairwise (Disjoint on fun i ↦ (D i).set) ∧
      (∀ i : ι, 0 ≤ η i) ∧
      ‖f - ∑ i : ι, tensorElem Ω V (D i) (η i)‖ < ε := by
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
    Metric.mem_closure_iff.mp (denseRange_rectEmbed Ω V f) ε hε
  rw [dist_eq_norm] at hu
  obtain ⟨ι, hfin, D, η₀, hdisj, hemb, _⟩ :=
    rectEmbed_and_rectMap_eq_disjoint_sum Ω V 0 u
  let η : ι → Lp ℝ 1 (volume.restrict V) := fun i ↦ η₀ i ⊔ 0
  refine ⟨ι, hfin, D, η, hdisj, fun _ ↦ le_sup_right, ?_⟩
  have hnorm_le :
      ‖f - ∑ i : ι, tensorElem Ω V (D i) (η i)‖ ≤
        ‖f - ∑ i : ι, tensorElem Ω V (D i) (η₀ i)‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_mono_ae
      (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
      (memLp_one_iff_integrable.mp (Lp.memLp _)).norm ?_
    filter_upwards [(Lp.coeFn_le 0 f).mpr hf, Lp.coeFn_zero ℝ 1 (phaseMeasure Ω V),
      Lp.coeFn_sub f (∑ i : ι, tensorElem Ω V (D i) (η i)),
      Lp.coeFn_sub f (∑ i : ι, tensorElem Ω V (D i) (η₀ i)),
      sum_disjoint_tensorElem_ae Ω V D η,
      sum_disjoint_tensorElem_ae Ω V D η₀,
      (eventually_all_finset Finset.univ).mpr fun i _ ↦
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sup (η₀ i) 0),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero ℝ 1 (volume.restrict V))] with
      p hfp h0 hsub1 hsub2 hsum1 hsum2 hsup h0V
    rw [h0, Pi.zero_apply] at hfp
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsum1, hsum2, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hex : ∃ i₀ : ι, p.1 ∈ (D i₀).set
    · obtain ⟨i₀, hi₀⟩ := hex
      have hnot : ∀ i : ι, i ≠ i₀ → p.1 ∉ (D i).set := fun i hne hmem ↦
        Set.disjoint_left.mp (hdisj hne) hmem hi₀
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp only [hi₀, Set.indicator_of_mem, one_mul]
        have hsup_val : (η i₀ : EuclideanSpace ℝ (Fin d) → ℝ) p.2 =
            max ((η₀ i₀ : EuclideanSpace ℝ (Fin d) → ℝ) p.2) 0 := by
          have hs := hsup i₀ (Finset.mem_univ i₀)
          rw [Pi.sup_apply, h0V, Pi.zero_apply] at hs
          exact hs
        rw [hsup_val]
        rcases le_total ((η₀ i₀ : EuclideanSpace ℝ (Fin d) → ℝ) p.2) 0 with hle0 | hge0
        · rw [max_eq_right hle0, sub_zero, abs_of_nonneg hfp, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left hge0]
      · intro i _ hne; simp [hnot i hne]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
      · intro i _ hne; simp [hnot i hne]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    · push Not at hex
      simp [hex]
  exact hnorm_le.trans_lt (by rwa [hemb] at hu)

/-- `fiberScatteringOp Ω V K` is identically zero when `K = 0`. -/
theorem fiberScatteringOp_zero {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d))) :
    fiberScatteringOp Ω V 0 = 0 := by
  have hnorm : ‖fiberScatteringOp Ω V 0‖ ≤ 0 :=
    (opNorm_fiberScatteringOp_le Ω V 0).trans_eq norm_zero
  exact norm_le_zero_iff.mp hnorm

/-- If `K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)` preserves nonnegativity,
then `fiberScatteringOp Ω V K` preserves nonnegativity on `TransportL1 Ω V`. -/
theorem fiberScatteringOp_nonneg {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    {K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)}
    (hK : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    0 ≤ fiberScatteringOp Ω V K f := by
  have hseq : ∀ n : ℕ, ∃ y : TransportL1 Ω V, 0 ≤ y ∧
      ‖fiberScatteringOp Ω V K f - y‖ < (‖K‖ + 1) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ι, _, D, η, _, hη_nn, happrox⟩ := exists_disjoint_nonneg_approx Ω V hf hε
    let s : TransportL1 Ω V := ∑ i : ι, tensorElem Ω V (D i) (η i)
    refine ⟨fiberScatteringOp Ω V K s, ?_, ?_⟩
    · dsimp only [s]
      rw [map_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [fiberScatteringOp_tensorElem]
      exact tensorElem_nonneg Ω V (D i) (hK (η i) (hη_nn i))
    · rw [← map_sub]
      calc ‖fiberScatteringOp Ω V K (f - s)‖
          ≤ ‖fiberScatteringOp Ω V K‖ * ‖f - s‖ := (fiberScatteringOp Ω V K).le_opNorm _
        _ ≤ ‖K‖ * ‖f - s‖ :=
            mul_le_mul_of_nonneg_right (opNorm_fiberScatteringOp_le Ω V K) (norm_nonneg _)
        _ < (‖K‖ + 1) * (1 / ((n : ℝ) + 1)) := by
            have h1 : ‖K‖ * ‖f - s‖ ≤ (‖K‖ + 1) * ‖f - s‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact h1.trans_lt (mul_lt_mul_of_pos_left happrox (by positivity))
  choose y hy_nn hy_dist using hseq
  have htend : Tendsto y atTop (nhds (fiberScatteringOp Ω V K f)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖K‖ + 1) / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [dist_comm, dist_eq_norm]
    refine (hy_dist n).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_iff₀ hn_pos]
    have hN_le : (‖K‖ + 1) / ε < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    calc ‖K‖ + 1 = ((‖K‖ + 1) / ε) * ε := by field_simp [hε.ne']
      _ < ε * ((n : ℝ) + 1) := by
          rw [mul_comm ε]
          exact mul_lt_mul_of_pos_right hN_le hε
  exact (isClosed_le (continuous_const : Continuous fun _ : TransportL1 Ω V ↦ (0 : TransportL1 Ω V))
    continuous_id).mem_of_tendsto htend (Eventually.of_forall hy_nn)

/-- If `K` is positive and sub-stochastic on `Lp ℝ 1 (volume.restrict V)`, then
`fiberScatteringOp Ω V K` contracts total mass on nonnegative phase-space densities. -/
theorem integral_fiberScatteringOp_le {d : ℕ} (Ω V : Set (EuclideanSpace ℝ (Fin d)))
    {K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V)}
    (hK_pos : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g)
    (hK_mass : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
      ∫ v, K g v ∂volume.restrict V ≤ ∫ v, g v ∂volume.restrict V)
    {f : TransportL1 Ω V} (hf : 0 ≤ f) :
    ∫ p, fiberScatteringOp Ω V K f p ∂phaseMeasure Ω V ≤ ∫ p, f p ∂phaseMeasure Ω V := by
  have hint_eq : ∀ h : TransportL1 Ω V, 0 ≤ h →
      ∫ p, h p ∂phaseMeasure Ω V = ‖h‖ := fun h hh ↦ by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_le 0 h).mpr hh, Lp.coeFn_zero ℝ 1 (phaseMeasure Ω V)] with p hp h0
    rw [h0, Pi.zero_apply] at hp
    exact (Real.norm_of_nonneg hp).symm
  rw [hint_eq _ (fiberScatteringOp_nonneg Ω V hK_pos hf), hint_eq f hf]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (‖K‖ + 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨ι, _, D, η, hdisj, hη_nn, happrox⟩ := exists_disjoint_nonneg_approx Ω V hf hδ
  let s : TransportL1 Ω V := ∑ i : ι, tensorElem Ω V (D i) (η i)
  have hKs_le : ‖fiberScatteringOp Ω V K s‖ ≤ ‖s‖ := by
    have hKs_eq : fiberScatteringOp Ω V K s = ∑ i : ι, tensorElem Ω V (D i) (K (η i)) := by
      dsimp only [s]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ fiberScatteringOp_tensorElem Ω V K (D i) (η i)
    rw [hKs_eq, norm_sum_disjoint_tensorElem Ω V D hdisj (fun i ↦ K (η i)),
      norm_sum_disjoint_tensorElem Ω V D hdisj η]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hnormV : ∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g →
        ‖g‖ = ∫ v, g v ∂volume.restrict V := fun g hg ↦ by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.coeFn_le 0 g).mpr hg,
        Lp.coeFn_zero ℝ 1 (volume.restrict V)] with v hv h0
      rw [h0, Pi.zero_apply] at hv
      exact Real.norm_of_nonneg hv
    rw [hnormV _ (hK_pos (η i) (hη_nn i)), hnormV _ (hη_nn i)]
    exact hK_mass (η i) (hη_nn i)
  calc ‖fiberScatteringOp Ω V K f‖
      ≤ ‖fiberScatteringOp Ω V K (f - s)‖ + ‖fiberScatteringOp Ω V K s‖ := by
        simpa only [map_sub, sub_add_cancel] using
          norm_add_le (fiberScatteringOp Ω V K (f - s)) (fiberScatteringOp Ω V K s)
    _ ≤ ‖K‖ * ‖f - s‖ + ‖s‖ :=
        add_le_add ((fiberScatteringOp Ω V K).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (opNorm_fiberScatteringOp_le Ω V K) (norm_nonneg _))) hKs_le
    _ ≤ ‖K‖ * ‖f - s‖ + (‖f - s‖ + ‖f‖) := by
        gcongr
        calc ‖s‖ = ‖f - (f - s)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖f - s‖ + ‖f‖ := by rw [add_comm]; exact norm_sub_le f (f - s)
    _ = (‖K‖ + 1) * ‖f - s‖ + ‖f‖ := by ring
    _ ≤ (‖K‖ + 1) * δ + ‖f‖ := by gcongr
    _ ≤ ‖f‖ + ε := by
        rw [add_comm]
        gcongr
        dsimp only [δ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end FiberScattering

end Papers.arxiv_2206_12249
