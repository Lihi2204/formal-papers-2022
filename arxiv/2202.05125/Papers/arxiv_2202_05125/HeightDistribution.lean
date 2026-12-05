module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2202_05125.RandomDeposition
public import PaperLib.Analysis.Bochner.LevyInversion
public import PaperLib.MeasureTheory.Constructions.CantorMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HRDM Limiting Height Distribution, Lévy Inversion, and Cantor Singularity

This module formalizes Section III.A (`main.tex:270-281`) and Appendix B
(, `main.tex:483-548`) of Jonas Berx, *"Hierarchical deposition and
scale-free networks: a visibility algorithm approach"* (`arXiv:2202.05125v1`):

1. **Support bounds, atomlessness, and CDF continuity (`main.tex:498`)**:
   - Cumulative distribution function `hrdmHeightCDF`.
   - Compact support `[-1 / (λ - 1), 1 / (λ - 1)]` for `λ ≥ 2` and boundary values `0` / `1`.
   - Atomlessness (`hrdmHeightLaw_singleton_eq_zero`, `nullSingletonClass_hrdmHeightLaw`),
     monotonicity (`monotone_hrdmHeightCDF`), and global continuity (`continuous_hrdmHeightCDF`)
     whenever `λ ≥ 2`, `P < 1`, `Q < 1`, and `0 < P + Q`.
2. **Fourier–Stieltjes inversion formula**:
   - Exact representation of the truncated Lévy inversion integral
     `levyInversionIntegral (hrdmHeightLaw lam P Q hP hQ hPQ) (-(1 / (λ - 1))) h T` and
     convergence as `T → ∞` to `hrdmHeightCDF lam P Q hP hQ hPQ h`
     (`tendsto_levyInversionIntegral_hrdmHeightLaw`, `tendsto_hrdmHeightCDF_integral`), plus the
     `L¹`-characteristic-function Bochner integral identity
     (`hrdmHeightCDF_eq_integral_of_integrable_charFun`).
3. **Cantor measure equivalence at `(λ = 3, P = 1/2, Q = 1/2)` and Lebesgue-continuous
   counterexample at `(λ = 3, P = 1/3, Q = 1/3)` (`main.tex:277, 498, 542-547`)**:
   - Affine pushforward identity identifying `hrdmHeightLaw 3 (1 / 2) (1 / 2)` under
     `x ↦ x + 1 / 2` with `TauCeti.cantorStieltjesFunction.measure`, yielding mutual singularity
     with respect to Lebesgue measure (`hrdmHeightLaw_half_half_mutuallySingular_volume`).
   - Exact identification
     `hrdmHeightLaw 3 (1 / 3) (1 / 3) = volume.restrict (Icc (-1 / 2) (1 / 2))`
     via characteristic functions (`hrdmHeightLaw_third_third_eq_volume_restrict`), proving absolute
     continuity (`hrdmHeightLaw_third_third_absolutelyContinuous`) and refuting the unconditional
     singularity claim in Section III.A and Appendix B.

## Main declarations

- `Papers.arxiv_2202_05125.hrdmHeightCDF`, `Papers.arxiv_2202_05125.hrdmHeightCDF_def`,
  `Papers.arxiv_2202_05125.hrdmHeightLaw_singleton_eq_zero`,
  `Papers.arxiv_2202_05125.nullSingletonClass_hrdmHeightLaw`,
  `Papers.arxiv_2202_05125.monotone_hrdmHeightCDF`,
  `Papers.arxiv_2202_05125.continuous_hrdmHeightCDF`.
- `Papers.arxiv_2202_05125.levyInversionIntegral_hrdmHeightLaw_eq`,
  `Papers.arxiv_2202_05125.tendsto_levyInversionIntegral_hrdmHeightLaw`,
  `Papers.arxiv_2202_05125.tendsto_hrdmHeightCDF_integral`,
  `Papers.arxiv_2202_05125.hrdmHeightCDF_eq_integral_of_integrable_charFun`.
- `Papers.arxiv_2202_05125.map_half_shift_hrdmHeightLaw_half_half`,
  `Papers.arxiv_2202_05125.hrdmHeightLaw_half_half_mutuallySingular_volume`.
- `Papers.arxiv_2202_05125.hrdmHeightLaw_third_third_eq_volume_restrict`,
  `Papers.arxiv_2202_05125.hrdmHeightLaw_third_third_absolutelyContinuous`,
  `Papers.arxiv_2202_05125.not_mutuallySingular_hrdmHeightLaw_third_third_volume`.

## Source correspondence

- Sec. III.A (`main.tex:270-281`) & App. B (`main.tex:498`): `hrdmHeightCDF`,
  `hrdmHeightLaw_singleton_eq_zero`, `nullSingletonClass_hrdmHeightLaw`,
  `monotone_hrdmHeightCDF`, `continuous_hrdmHeightCDF`.
-  (`main.tex:272-275`) &
  (`main.tex:500-509`): `levyInversionIntegral_hrdmHeightLaw_eq`,
  `tendsto_levyInversionIntegral_hrdmHeightLaw`, `tendsto_hrdmHeightCDF_integral`,
  `hrdmHeightCDF_eq_integral_of_integrable_charFun`.
- Sec. III.A (`main.tex:277`) & App. B (`main.tex:542-547`):
  `map_half_shift_hrdmHeightLaw_half_half`, `hrdmHeightLaw_half_half_mutuallySingular_volume`.
- Erratum counterexample (`main.tex:277, 498` at `λ = 3, P = 1/3, Q = 1/3`):
  `hrdmHeightLaw_third_third_eq_volume_restrict`,
  `hrdmHeightLaw_third_third_absolutelyContinuous`,
  `not_mutuallySingular_hrdmHeightLaw_third_third_volume`.

## Formalization Notes

- Section III.A (`main.tex:277`) and Appendix B (`main.tex:498`) assert unconditionally (under
  `0 < P + Q < 1` and `λ ≥ 2`) that the limiting HRDM height distribution `𝒫` is singular with
  respect to Lebesgue measure. At `λ = 3, P = 1/3, Q = 1/3` (`P + Q = 2/3 ∈ (0, 1)`), `𝒫` equals
  Lebesgue measure restricted to `[-1/2, 1/2]` (`hrdmHeightLaw_third_third_eq_volume_restrict`) and
  is therefore absolutely continuous (`hrdmHeightLaw_third_third_absolutelyContinuous`) and not
  mutually singular with respect to Lebesgue measure
  (`not_mutuallySingular_hrdmHeightLaw_third_third_volume`).
- In the prose of Appendix B Theorem 1 (`main.tex:501`), the positive step size is printed as
  `λ^j` instead of `λ^{-j}`; equation `\eqref{eq:cumulative_full}` (`main.tex:505`) uses `λ^{-j}`.
-/

public section

namespace Papers.arxiv_2202_05125

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### 1. Support Bounds, Atomlessness, and CDF Continuity (`main.tex:498`) -/

/-- Cumulative distribution function $\mathcal{F}(h) = \mathcal{P}(H \le h)$ of the limiting HRDM
height law. -/
noncomputable def hrdmHeightCDF (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (h : ℝ) : ℝ :=
  (hrdmHeightLaw lam P Q hP hQ hPQ).real (Set.Iic h)

/-- Definitional unfolding of `hrdmHeightCDF`. -/
theorem hrdmHeightCDF_def (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (h : ℝ) :
    hrdmHeightCDF lam P Q hP hQ hPQ h = (hrdmHeightLaw lam P Q hP hQ hPQ).real (Set.Iic h) := by
  rw [hrdmHeightCDF]

/-- For $\lambda \ge 2$, every trajectory's limiting height lies in
$[-(\lambda - 1)^{-1}, (\lambda - 1)^{-1}]$. -/
theorem hrdmHeight_mem_Icc {lam : ℕ} (hlam : 2 ≤ lam) (ω : ℕ → Fin 3) :
    hrdmHeight lam ω ∈ Set.Icc (-(1 / ((lam : ℝ) - 1))) (1 / ((lam : ℝ) - 1)) :=
  abs_le.mp (abs_hrdmHeight_le hlam ω)

/-- For $\lambda \ge 2$, `hrdmHeightLaw` assigns zero mass to $(-\infty, -(\lambda - 1)^{-1})$. -/
theorem hrdmHeightLaw_Iio_neg_inv_sub_one {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmHeightLaw lam P Q hP hQ hPQ (Set.Iio (-(1 / ((lam : ℝ) - 1)))) = 0 := by
  rw [hrdmHeightLaw_def, Measure.map_apply (hrdmHeight_measurable lam) measurableSet_Iio]
  have hemp : hrdmHeight lam ⁻¹' Set.Iio (-(1 / ((lam : ℝ) - 1))) = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hrdmHeight_mem_Icc hlam ω).1
  rw [hemp, measure_empty]

/-- For $\lambda \ge 2$, `hrdmHeightLaw` assigns zero mass to $((\lambda - 1)^{-1}, \infty)$. -/
theorem hrdmHeightLaw_Ioi_inv_sub_one {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmHeightLaw lam P Q hP hQ hPQ (Set.Ioi (1 / ((lam : ℝ) - 1))) = 0 := by
  rw [hrdmHeightLaw_def, Measure.map_apply (hrdmHeight_measurable lam) measurableSet_Ioi]
  have hemp : hrdmHeight lam ⁻¹' Set.Ioi (1 / ((lam : ℝ) - 1)) = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hrdmHeight_mem_Icc hlam ω).2
  rw [hemp, measure_empty]

/-- For $\lambda \ge 2$, `hrdmHeightLaw` has full probability mass on
$[-(\lambda - 1)^{-1}, (\lambda - 1)^{-1}]$. -/
theorem hrdmHeightLaw_Icc_support {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    hrdmHeightLaw lam P Q hP hQ hPQ
      (Set.Icc (-(1 / ((lam : ℝ) - 1))) (1 / ((lam : ℝ) - 1))) = 1 := by
  rw [hrdmHeightLaw_def, Measure.map_apply (hrdmHeight_measurable lam) measurableSet_Icc]
  have huniv : hrdmHeight lam ⁻¹'
      Set.Icc (-(1 / ((lam : ℝ) - 1))) (1 / ((lam : ℝ) - 1)) = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact hrdmHeight_mem_Icc hlam ω
  rw [huniv, measure_univ]

/-- For $\lambda \ge 2$ and $h < -(\lambda - 1)^{-1}$, $\mathcal{F}(h) = 0$. -/
theorem hrdmHeightCDF_eq_zero_of_lt {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) {h : ℝ}
    (hh : h < -(1 / ((lam : ℝ) - 1))) :
    hrdmHeightCDF lam P Q hP hQ hPQ h = 0 := by
  rw [hrdmHeightCDF_def, measureReal_def]
  have hnull : hrdmHeightLaw lam P Q hP hQ hPQ (Set.Iic h) = 0 :=
    measure_mono_null (fun _ hx ↦ lt_of_le_of_lt hx hh)
      (hrdmHeightLaw_Iio_neg_inv_sub_one hlam P Q hP hQ hPQ)
  rw [hnull, ENNReal.toReal_zero]

/-- For $\lambda \ge 2$ and $h \ge (\lambda - 1)^{-1}$, $\mathcal{F}(h) = 1$. -/
theorem hrdmHeightCDF_eq_one_of_le {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) {h : ℝ}
    (hh : 1 / ((lam : ℝ) - 1) ≤ h) :
    hrdmHeightCDF lam P Q hP hQ hPQ h = 1 := by
  rw [hrdmHeightCDF_def, measureReal_def]
  have hone : hrdmHeightLaw lam P Q hP hQ hPQ (Set.Iic h) = 1 := by
    refine le_antisymm (prob_le_one) ?_
    rw [← hrdmHeightLaw_Icc_support hlam P Q hP hQ hPQ]
    exact measure_mono fun _ hx ↦ hx.2.trans hh
  rw [hone, ENNReal.toReal_one]

/-- The HRDM cumulative distribution function $\mathcal{F}$ is non-decreasing (`main.tex:498`). -/
theorem monotone_hrdmHeightCDF (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    Monotone (hrdmHeightCDF lam P Q hP hQ hPQ) := fun _ _ hab ↦ by
  rw [hrdmHeightCDF_def, hrdmHeightCDF_def]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hab)

/-- $0 \le \mathcal{F}(h)$ for all $h \in \mathbb{R}$. -/
theorem hrdmHeightCDF_nonneg (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (h : ℝ) :
    0 ≤ hrdmHeightCDF lam P Q hP hQ hPQ h :=
  measureReal_nonneg

/-- $\mathcal{F}(h) \le 1$ for all $h \in \mathbb{R}$. -/
theorem hrdmHeightCDF_le_one (lam : ℕ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (h : ℝ) :
    hrdmHeightCDF lam P Q hP hQ hPQ h ≤ 1 := by
  rw [hrdmHeightCDF_def]
  exact measureReal_le_one

private lemma hrdmHeight_shift_split {lam : ℕ} (hlam : 2 ≤ lam) (ω : ℕ → Fin 3) :
    hrdmHeight lam ω =
      hrdmStepSign (ω 0) * (lam : ℝ)⁻¹ + (lam : ℝ)⁻¹ * hrdmHeight lam (fun k ↦ ω (k + 1)) := by
  rw [hrdmHeight_def, (hrdmStep_summable hlam ω).tsum_eq_zero_add, hrdmHeight_def, hrdmStep_def]
  congr 1
  · simp
  · rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [hrdmStep_def, pow_succ']
    ring

private lemma hrdmMeasure_shift_eq (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) :
    (hrdmMeasure P Q hP hQ hPQ).map (fun ω : ℕ → Fin 3 ↦ fun k : ℕ ↦ ω (k + 1)) =
      hrdmMeasure P Q hP hQ hPQ := by
  rw [hrdmMeasure_def]
  refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
  have hmeas_shift : Measurable (fun ω : ℕ → Fin 3 ↦ fun k : ℕ ↦ ω (k + 1)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  have ht_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
  rw [Measure.map_apply hmeas_shift ht_meas]
  let s' : Finset ℕ := s.image Nat.succ
  let t' : ℕ → Set (Fin 3) := fun m ↦ match m with | 0 => Set.univ | k + 1 => t k
  have hpre : (fun ω : ℕ → Fin 3 ↦ fun k : ℕ ↦ ω (k + 1)) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s' : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, s', t']
    exact ⟨fun h m ⟨k, hk, hm⟩ ↦ hm ▸ h k hk, fun h k hk ↦ h (k + 1) ⟨k, hk, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    Finset.prod_image fun _ _ _ _ hab ↦ Nat.succ.inj hab]

private lemma hrdmHeightLaw_singleton_rec {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (x : ℝ) :
    (hrdmHeightLaw lam P Q hP hQ hPQ).real {x} =
      Q * (hrdmHeightLaw lam P Q hP hQ hPQ).real {(lam : ℝ) * x + 1} +
      (1 - P - Q) * (hrdmHeightLaw lam P Q hP hQ hPQ).real {(lam : ℝ) * x} +
      P * (hrdmHeightLaw lam P Q hP hQ hPQ).real {(lam : ℝ) * x - 1} := by
  let μ := hrdmMeasure P Q hP hQ hPQ
  have hind_coord : iIndepFun (fun k (ω : ℕ → Fin 3) ↦ ω k) μ := by
    dsimp [μ]; rw [hrdmMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : Fin 3) ↦ x) fun _ ↦ measurable_id
  have hind_split : IndepFun (fun ω : ℕ → Fin 3 ↦ ω 0)
      (fun ω : ℕ → Fin 3 ↦ fun k : ℕ ↦ ω (k + 1)) μ := by
    have hset := hind_coord.indepFun_set ({0} : Set ℕ) (Set.Ioi 0)
      (Set.disjoint_singleton_left.mpr (lt_irrefl 0)) (fun _ ↦ measurable_pi_apply _)
    exact hset.comp
      (φ := fun g : ({0} : Set ℕ) → Fin 3 ↦ g ⟨0, Set.mem_singleton 0⟩)
      (ψ := fun g : (Set.Ioi 0) → Fin 3 ↦ fun k : ℕ ↦ g ⟨k + 1, Nat.succ_pos k⟩)
      (measurable_pi_apply _) (Measurable.of_eval fun k ↦ measurable_pi_apply _)
  have hind_h : IndepFun (fun ω : ℕ → Fin 3 ↦ ω 0)
      (fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) μ :=
    hind_split.comp (φ := id) (ψ := hrdmHeight lam) measurable_id (hrdmHeight_measurable lam)
  have hlaw_shift : μ.map (fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) =
      hrdmHeightLaw lam P Q hP hQ hPQ := by
    have hcomp : (fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) =
        hrdmHeight lam ∘ (fun ω : ℕ → Fin 3 ↦ fun k : ℕ ↦ ω (k + 1)) := rfl
    rw [hcomp, ← Measure.map_map (hrdmHeight_measurable lam)
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)),
      hrdmMeasure_shift_eq P Q hP hQ hPQ, hrdmHeightLaw_def]
  have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpart : hrdmHeight lam ⁻¹' {x} =
      ⋃ c : Fin 3, ((fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {c}) ∩
        ((fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) ⁻¹'
          {(lam : ℝ) * x - hrdmStepSign c}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      refine ⟨ω 0, rfl, ?_⟩
      rw [hrdmHeight_shift_split hlam ω] at hx
      calc hrdmHeight lam (fun k ↦ ω (k + 1))
          = (lam : ℝ) * (hrdmStepSign (ω 0) * (lam : ℝ)⁻¹ +
              (lam : ℝ)⁻¹ * hrdmHeight lam (fun k ↦ ω (k + 1))) - hrdmStepSign (ω 0) := by
            field_simp [hlam0]; ring
        _ = (lam : ℝ) * x - hrdmStepSign (ω 0) := by rw [hx]
    · rintro ⟨c, rfl, hy⟩
      rw [hrdmHeight_shift_split hlam ω, hy]
      field_simp [hlam0]; ring
  have hdisj : Pairwise fun c₁ c₂ : Fin 3 ↦ Disjoint
      (((fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {c₁}) ∩
        ((fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) ⁻¹'
          {(lam : ℝ) * x - hrdmStepSign c₁}))
      (((fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {c₂}) ∩
        ((fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) ⁻¹'
          {(lam : ℝ) * x - hrdmStepSign c₂})) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hmeas_piece : ∀ c : Fin 3, MeasurableSet
      (((fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {c}) ∩
        ((fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) ⁻¹'
          {(lam : ℝ) * x - hrdmStepSign c})) := fun c ↦
    ((measurableSet_singleton c).preimage (measurable_pi_apply 0)).inter
      ((measurableSet_singleton _).preimage
        ((hrdmHeight_measurable lam).comp (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))))
  conv_lhs =>
    rw [measureReal_def, hrdmHeightLaw_def,
      Measure.map_apply (hrdmHeight_measurable lam) (measurableSet_singleton x),
      hpart, measure_iUnion hdisj hmeas_piece, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Fin.sum_univ_three]
  have hterm : ∀ c : Fin 3,
      (μ (((fun ω : ℕ → Fin 3 ↦ ω 0) ⁻¹' {c}) ∩
        ((fun ω : ℕ → Fin 3 ↦ hrdmHeight lam (fun k ↦ ω (k + 1))) ⁻¹'
          {(lam : ℝ) * x - hrdmStepSign c}))).toReal =
      (hrdmStepPMF P Q hP hQ hPQ c).toReal *
        (hrdmHeightLaw lam P Q hP hQ hPQ).real {(lam : ℝ) * x - hrdmStepSign c} := by
    intro c
    have hsh_meas : Measurable (fun ω : ℕ → Fin 3 ↦ hrdmHeight lam fun k ↦ ω (k + 1)) :=
      (hrdmHeight_measurable lam).comp (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
    rw [hind_h.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton c) (measurableSet_singleton _),
      ENNReal.toReal_mul, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton c),
      ← Measure.map_apply hsh_meas (measurableSet_singleton _),
      hlaw_shift, measureReal_def]
    congr 1
    dsimp [μ]; rw [hrdmMeasure_def, Measure.infinitePi_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
  have h1 : 0 ≤ 1 - P - Q := by linarith
  rw [hterm 0, hterm 1, hterm 2]
  simp only [hrdmStepPMF_apply_zero, hrdmStepPMF_apply_one, hrdmStepPMF_apply_two,
    ENNReal.toReal_ofReal hQ, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal hP,
    hrdmStepSign_zero, hrdmStepSign_one, hrdmStepSign_two]
  ring

private lemma base_lam_binary_injective {lam : ℕ} (hlam : 2 ≤ lam) (n : ℕ) :
    Function.Injective
      (fun w : Fin n → Bool ↦
        ∑ k : Fin n, (if w k then (1 : ℕ) else 0) * lam ^ (n - 1 - k.val)) := by
  induction n with
  | zero => intro a b _; ext i; exact i.elim0
  | succ n ih =>
    intro a b hab
    have hsplit (c : Fin (n + 1) → Bool) :
        ∑ k : Fin (n + 1), (if c k then (1 : ℕ) else 0) * lam ^ (n - k.val) =
          lam * (∑ i : Fin n, (if c i.castSucc then (1 : ℕ) else 0) * lam ^ (n - 1 - i.val)) +
            (if c (Fin.last n) then (1 : ℕ) else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_left_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : n - i.val = (n - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ]; ring
    simp only [Nat.add_sub_cancel, hsplit] at hab
    have ha_lt : (if a (Fin.last n) then (1 : ℕ) else 0) < lam := by
      split_ifs <;> omega
    have hb_lt : (if b (Fin.last n) then (1 : ℕ) else 0) < lam := by
      split_ifs <;> omega
    have hlast_val : (if a (Fin.last n) then (1 : ℕ) else 0) =
        (if b (Fin.last n) then (1 : ℕ) else 0) := by
      have hmod := congrArg (· % lam) hab
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hmod
    have hinit_sum :
        ∑ i : Fin n, (if a i.castSucc then (1 : ℕ) else 0) * lam ^ (n - 1 - i.val) =
          ∑ i : Fin n, (if b i.castSucc then (1 : ℕ) else 0) * lam ^ (n - 1 - i.val) := by
      have hdiv := congrArg (· / lam) hab
      simpa [Nat.mul_add_div (show 0 < lam by omega), Nat.div_eq_of_lt ha_lt,
        Nat.div_eq_of_lt hb_lt] using hdiv
    have hinit : Fin.init a = Fin.init b := ih hinit_sum
    ext j
    refine Fin.lastCases ?_ (fun i ↦ congrFun hinit i) j
    cases h1 : a (Fin.last n) <;> cases h2 : b (Fin.last n) <;> simp_all

private noncomputable def hrdmMaxTree (lam : ℕ) (xStar c₁ c₂ : ℝ) :
    ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => xStar
  | n + 1, b =>
      (lam : ℝ) * hrdmMaxTree lam xStar c₁ c₂ n (Fin.init b) +
        if b (Fin.last n) then c₁ else c₂

/-- **Atomlessness of the HRDM height law (`main.tex:498`)**: whenever $\lambda \ge 2$, $P < 1$,
$Q < 1$, and $P + Q > 0$, the limiting distribution `hrdmHeightLaw` has no point masses. -/
theorem hrdmHeightLaw_singleton_eq_zero {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q) (x : ℝ) :
    hrdmHeightLaw lam P Q hP hQ hPQ {x} = 0 := by
  let μ := hrdmHeightLaw lam P Q hP hQ hPQ
  by_contra hne
  have hx_pos : 0 < μ.real {x} :=
    ENNReal.toReal_pos hne (measure_ne_top μ {x})
  let S : Set ℝ := {y : ℝ | μ.real {x} ≤ μ.real {y}}
  have hS_fin : S.Finite := by
    by_contra hinf
    have hinf' : S.Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / μ.real {x})
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (N + 1)
    have hsum_le : ∑ y ∈ F, μ.real {y} ≤ 1 := by
      have hunion : (⋃ y ∈ F, ({y} : Set ℝ)) = (F : Set ℝ) := by ext z; simp
      rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _), hunion]
      exact measureReal_le_one
    have hsum_ge : ((N + 1 : ℕ) : ℝ) * μ.real {x} ≤ ∑ y ∈ F, μ.real {y} := by
      rw [← hFcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      simpa only [Nat.cast_one, one_mul] using show μ.real {x} ≤ μ.real {y} from hFS hy
    have hmul : ((N + 1 : ℕ) : ℝ) * μ.real {x} ≤ 1 := hsum_ge.trans hsum_le
    have hlt : 1 < ((N + 1 : ℕ) : ℝ) * μ.real {x} := by
      rw [← div_lt_iff₀ hx_pos]
      exact hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    linarith
  obtain ⟨xStar, hxStar_mem_finset, hxStar_max⟩ :=
    hS_fin.toFinset.exists_max_image (fun y ↦ μ.real {y})
      ⟨x, hS_fin.mem_toFinset.mpr (le_rfl : μ.real {x} ≤ μ.real {x})⟩
  have hxStar_mem : xStar ∈ S := hS_fin.mem_toFinset.mp hxStar_mem_finset
  set M : ℝ := μ.real {xStar}
  have hM_pos : 0 < M := lt_of_lt_of_le hx_pos hxStar_mem
  have hM_le : ∀ y : ℝ, μ.real {y} ≤ M := fun y ↦ by
    by_cases hy : y ∈ S
    · exact hxStar_max y (hS_fin.mem_toFinset.mpr hy)
    · dsimp [S] at hy; push Not at hy; exact hy.le.trans hxStar_mem
  -- Find two distinct shifts `c₁ ≠ c₂` in `{-1, 0, 1}` whose transition probabilities are positive
  let w : Fin 3 → ℝ := ![Q, 1 - P - Q, P]
  let sh : Fin 3 → ℝ := ![1, 0, -1]
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w] <;> linarith
  have hw_lt_one : ∀ i : Fin 3, w i < 1 := fun i ↦ by fin_cases i <;> simp [w] <;> linarith
  have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]
  have hex_i1 : ∃ i₁ : Fin 3, 0 < w i₁ := by
    by_contra! hall
    have hle0 : ∑ i : Fin 3, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_i1
  have hex_i2 : ∃ i₂ : Fin 3, i₂ ≠ i₁ ∧ 0 < w i₂ := by
    by_contra! hall
    have hsum_eq : ∑ i : Fin 3, w i = w i₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        Finset.sum_eq_zero (fun i hi ↦ le_antisymm
          (hall i (Finset.mem_erase.mp hi).1) (hw_nonneg i)), add_zero]
    linarith [hw_lt_one i₁]
  obtain ⟨i₂, hi₂_ne, hi₂⟩ := hex_i2
  -- Any maximizer `y` with `μ.real {y} = M` propagates `M` to both `(lam : ℝ) * y + sh i₁` and
  -- `(lam : ℝ) * y + sh i₂`.
  have hprop : ∀ y : ℝ, μ.real {y} = M →
      μ.real {(lam : ℝ) * y + sh i₁} = M ∧ μ.real {(lam : ℝ) * y + sh i₂} = M := by
    intro y hy
    have hrec : M = ∑ i : Fin 3, w i * μ.real {(lam : ℝ) * y + sh i} := by
      rw [← hy, hrdmHeightLaw_singleton_rec hlam P Q hP hQ hPQ y]
      simp [Fin.sum_univ_three, w, sh, sub_eq_add_neg, μ]
    have hterm_eq : ∀ i : Fin 3, 0 < w i → μ.real {(lam : ℝ) * y + sh i} = M := by
      intro i hwi
      by_contra hne_i
      have hlt_i : μ.real {(lam : ℝ) * y + sh i} < M :=
        lt_of_le_of_ne (hM_le _) hne_i
      have hsum_lt : ∑ j : Fin 3, w j * μ.real {(lam : ℝ) * y + sh j} < ∑ j : Fin 3, w j * M := by
        refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hM_le _) (hw_nonneg j)) ?_
        exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt_i hwi⟩
      rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_lt
      linarith
    exact ⟨hterm_eq i₁ hi₁, hterm_eq i₂ hi₂⟩
  -- Build `2^n` distinct maximizers for every `n : ℕ`
  let c₁ : ℝ := sh i₁
  let c₂ : ℝ := sh i₂
  let G : ∀ n : ℕ, (Fin n → Bool) → ℝ := hrdmMaxTree lam xStar c₁ c₂
  have hG_max : ∀ (n : ℕ) (b : Fin n → Bool), μ.real {G n b} = M := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro b
      change μ.real {(lam : ℝ) * G n (Fin.init b) + if b (Fin.last n) then c₁ else c₂} = M
      rcases Bool.eq_false_or_eq_true (b (Fin.last n)) with hb | hb
      · simp only [hb]
        exact (hprop _ (ih _)).1
      · simp only [hb]
        exact (hprop _ (ih _)).2
  have hG_closed : ∀ (n : ℕ) (b : Fin n → Bool),
      G n b = (lam : ℝ) ^ n * xStar +
        c₂ * (∑ k : Fin n, (lam : ℝ) ^ (n - 1 - k.val)) +
        (c₁ - c₂) * ∑ k : Fin n,
          ((if b k then (1 : ℕ) else 0) : ℝ) * (lam : ℝ) ^ (n - 1 - k.val) := by
    intro n
    induction n with
    | zero => intro b; simp [G, hrdmMaxTree]
    | succ n ih =>
      intro b
      change (lam : ℝ) * G n (Fin.init b) + (if b (Fin.last n) then c₁ else c₂) = _
      rw [ih (Fin.init b)]
      have hsum_c₂ : ∑ k : Fin (n + 1), (lam : ℝ) ^ (n - k.val) =
          (lam : ℝ) * (∑ k : Fin n, (lam : ℝ) ^ (n - 1 - k.val)) + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Nat.sub_self, pow_zero, add_left_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : n - k.val = (n - 1 - k.val) + 1 := by omega
        simp only [Fin.val_castSucc, hexp, pow_succ']
      have hsum_b : ∑ k : Fin (n + 1),
          ((if b k then (1 : ℕ) else 0) : ℝ) * (lam : ℝ) ^ (n - k.val) =
          (lam : ℝ) * (∑ k : Fin n,
            ((if Fin.init b k then (1 : ℕ) else 0) : ℝ) * (lam : ℝ) ^ (n - 1 - k.val)) +
            ((if b (Fin.last n) then (1 : ℕ) else 0) : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.init, add_left_inj,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : n - k.val = (n - 1 - k.val) + 1 := by omega
        simp only [Fin.val_castSucc, hexp, pow_succ']; ring
      simp only [Nat.add_sub_cancel, hsum_c₂, hsum_b]
      cases b (Fin.last n) <;> simp [pow_succ'] <;> ring
  have hc_ne : c₁ - c₂ ≠ 0 := by
    dsimp [c₁, c₂, sh]
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all; norm_num
  have hG_inj : ∀ n : ℕ, Function.Injective (G n) := by
    intro n a b hab
    rw [hG_closed, hG_closed] at hab
    have hmul_eq : (c₁ - c₂) * ∑ k : Fin n,
        ((if a k then (1 : ℕ) else 0) : ℝ) * (lam : ℝ) ^ (n - 1 - k.val) =
      (c₁ - c₂) * ∑ k : Fin n,
        ((if b k then (1 : ℕ) else 0) : ℝ) * (lam : ℝ) ^ (n - 1 - k.val) := by
      linarith
    have hsum_eq := mul_left_cancel₀ hc_ne hmul_eq
    have hnat_eq : ((∑ k : Fin n, (if a k then (1 : ℕ) else 0) * lam ^ (n - 1 - k.val) : ℕ) : ℝ) =
        ((∑ k : Fin n, (if b k then (1 : ℕ) else 0) * lam ^ (n - 1 - k.val) : ℕ) : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hsum_eq
    exact base_lam_binary_injective hlam n (Nat.cast_injective hnat_eq)
  -- Pick `n` with `2^n * M > 1`
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / M)
  have h2n_gt : 1 < ((2 : ℝ) ^ n) * M := by
    rw [← div_lt_iff₀ hM_pos]
    exact hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hsum_le : ∑ b : Fin n → Bool, μ.real {G n b} ≤ 1 := by
    have hunion : (⋃ b ∈ (Finset.univ : Finset (Fin n → Bool)), ({G n b} : Set ℝ)) =
        ((Finset.univ.image (G n) : Finset ℝ) : Set ℝ) := by
      ext z; simp
    rw [← measureReal_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr ((hG_inj n).ne hab))
      (fun _ _ ↦ measurableSet_singleton _), hunion]
    exact measureReal_le_one
  have hsum_val : ∑ b : Fin n → Bool, μ.real {G n b} = ((2 : ℝ) ^ n) * M := by
    simp only [hG_max, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- Typeclass instance `NullSingletonClass (hrdmHeightLaw lam P Q hP hQ hPQ)` when $\lambda \ge 2$,
$P < 1$, $Q < 1$, and $P + Q > 0$. -/
theorem nullSingletonClass_hrdmHeightLaw {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q) :
    NullSingletonClass (hrdmHeightLaw lam P Q hP hQ hPQ) :=
  ⟨hrdmHeightLaw_singleton_eq_zero hlam hP hQ hPQ hP1 hQ1 hPQ0⟩

/-- **Continuity of the HRDM cumulative distribution function (`main.tex:498`)**: whenever
$\lambda \ge 2$, $P < 1$, $Q < 1$, and $P + Q > 0$, the cumulative distribution function
$\mathcal{F}(h) = \mathcal{P}(H \le h)$ is continuous on $\mathbb{R}$. -/
theorem continuous_hrdmHeightCDF {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q) :
    Continuous (hrdmHeightCDF lam P Q hP hQ hPQ) := by
  let μ := hrdmHeightLaw lam P Q hP hQ hPQ
  let F := hrdmHeightCDF lam P Q hP hQ hPQ
  have hmono : Monotone F := monotone_hrdmHeightCDF lam P Q hP hQ hPQ
  rw [Metric.continuous_iff]
  intro x ε hε
  -- Right limit `F (x + 1 / (n + 1)) → F x`
  have hright : Tendsto (fun n : ℕ ↦ F (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (F x)) := by
    have hinter : Set.Iic x = ⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iic, Set.mem_iInter]
      refine ⟨fun hy n ↦ hy.trans (le_add_of_nonneg_right (by positivity)), fun h ↦ ?_⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : 1 / ((N : ℝ) + 1) ≤ δ := by
        rw [div_le_iff₀ hNpos]
        have h1 : 1 < δ * (N : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact (h N).trans (add_le_add_right hstep x)
    have hmeas_tend := tendsto_measure_iInter_atTop
      (s := fun n : ℕ ↦ Set.Iic (x + 1 / ((n : ℝ) + 1)))
      (μ := μ)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (add_le_add_right (by gcongr) x))
      ⟨0, measure_ne_top μ _⟩
    rw [← hinter] at hmeas_tend
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iic x))).comp hmeas_tend
  -- Left limit `F (x - 1 / (n + 1)) → F x`
  have hleft : Tendsto (fun n : ℕ ↦ F (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F x)) := by
    have hunion : Set.Iio x = ⋃ n : ℕ, Set.Iic (x - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self x (by positivity))⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - y))
      refine ⟨N, ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : 1 / ((N : ℝ) + 1) ≤ x - y := by
        rw [div_le_iff₀ hNpos]
        have h1 : 1 < (x - y) * (N : ℝ) := by
          rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hy)).mp hN
        nlinarith
      linarith
    have hmeas_tend := tendsto_measure_iUnion_atTop
      (s := fun n : ℕ ↦ Set.Iic (x - 1 / ((n : ℝ) + 1)))
      (μ := μ)
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (sub_le_sub_left (by gcongr) x))
    rw [← hunion] at hmeas_tend
    have hIic_eq : μ (Set.Iio x) = μ (Set.Iic x) := by
      have hsplit : Set.Iic x = Set.Iio x ∪ {x} := Set.Iio_union_right.symm
      rw [hsplit, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
        (measurableSet_singleton x),
        hrdmHeightLaw_singleton_eq_zero hlam hP hQ hPQ hP1 hQ1 hPQ0 x, add_zero]
    rw [hIic_eq] at hmeas_tend
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iic x))).comp hmeas_tend
  obtain ⟨N₁, hN₁⟩ := (tendsto_order.mp hright).2 (F x + ε) (by linarith)
    |>.exists
  obtain ⟨N₂, hN₂⟩ := (tendsto_order.mp hleft).1 (F x - ε) (by linarith)
    |>.exists
  refine ⟨min (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1)), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have hy_lo : x - 1 / ((N₂ : ℝ) + 1) ≤ y := by
    have := min_le_right (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1))
    linarith
  have hy_hi : y ≤ x + 1 / ((N₁ : ℝ) + 1) := by
    have := min_le_left (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1))
    linarith
  exact ⟨by linarith [hmono hy_lo], by linarith [hmono hy_hi]⟩

/-! ### 2. Fourier–Stieltjes Inversion -/

/-- When $\lambda \ge 2$, $P < 1$, $Q < 1$, and $P + Q > 0$, the half-open interval
$(-(\lambda - 1)^{-1}, h]$ carries the exact cumulative probability $\mathcal{F}(h)$. -/
theorem hrdmHeightLaw_measureReal_Ioc_eq_cdf {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q) (h : ℝ) :
    (hrdmHeightLaw lam P Q hP hQ hPQ).real (Set.Ioc (-(1 / ((lam : ℝ) - 1))) h) =
      hrdmHeightCDF lam P Q hP hQ hPQ h := by
  let μ := hrdmHeightLaw lam P Q hP hQ hPQ
  let a : ℝ := -(1 / ((lam : ℝ) - 1))
  have ha_null : μ (Set.Iic a) = 0 := by
    have hsplit : Set.Iic a = Set.Iio a ∪ {a} := Set.Iio_union_right.symm
    rw [hsplit, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
      (measurableSet_singleton a), hrdmHeightLaw_Iio_neg_inv_sub_one hlam P Q hP hQ hPQ,
      hrdmHeightLaw_singleton_eq_zero hlam hP hQ hPQ hP1 hQ1 hPQ0 a, add_zero]
  rw [hrdmHeightCDF_def, measureReal_def, measureReal_def]
  congr 1
  rcases le_or_gt h a with hha | hah
  · have hemp : Set.Ioc a h = ∅ := Set.Ioc_eq_empty (not_lt.mpr hha)
    rw [hemp, measure_empty, measure_mono_null (Set.Iic_subset_Iic.mpr hha) ha_null]
  · have hsplit : Set.Iic h = Set.Iic a ∪ Set.Ioc a h := (Set.Iic_union_Ioc_eq_Iic hah.le).symm
    rw [hsplit, measure_union (Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        not_lt.mpr (Set.mem_Iic.mp hx1) (Set.mem_Ioc.mp hx2).1)
      measurableSet_Ioc, ha_null, zero_add]

/-- Explicit integrand form of the truncated Lévy inversion integral for `hrdmHeightLaw` matching
`\eqref{eq:cumulative_full}` / `\eqref{eq:cumulative_full2}`. -/
theorem levyInversionIntegral_hrdmHeightLaw_eq {lam : ℕ} (hlam : 2 ≤ lam) (P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1) (h T : ℝ) :
    levyInversionIntegral (hrdmHeightLaw lam P Q hP hQ hPQ)
      (-(1 / ((lam : ℝ) - 1))) h T =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
        ∫ t in -T..T,
          ((Complex.exp (Complex.I * (t : ℂ) / ((lam : ℝ) - 1)) -
            Complex.exp (-Complex.I * (t : ℂ) * (h : ℂ))) / (t : ℂ)) *
          ∏' j : ℕ, hrdmCharFactor lam P Q j t := by
  rw [levyInversionIntegral_def]
  have hpref : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.I⁻¹ = (2 * Real.pi * Complex.I : ℂ)⁻¹ := by
    push_cast; rw [← mul_inv]
  rw [← hpref, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [hae] with t ht _
  rw [levyFreqMultiplier_of_ne_zero _ _ ht, charFun_hrdmHeightLaw hlam P Q hP hQ hPQ t]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hexp1 : -((t : ℂ) * ((-(1 / ((lam : ℝ) - 1)) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (t : ℂ) / ((lam : ℝ) - 1) := by
    push_cast; ring
  have hexp2 : -((t : ℂ) * (h : ℂ) * Complex.I) = -Complex.I * (t : ℂ) * (h : ℂ) := by ring
  rw [hexp1, hexp2]
  field_simp [htc, hI]

/-- **Theorem (, App. B; , Sec. III.A)**:
for $\lambda \ge 2$, $P < 1$, $Q < 1$, $P + Q > 0$, and $h > -(\lambda - 1)^{-1}$, the truncated
Lévy inversion integral over $[-(\lambda - 1)^{-1}, h]$ converges as $T \to \infty$ to the
cumulative distribution function $\mathcal{F}(h) = \mathcal{P}(H \le h)$. -/
theorem tendsto_levyInversionIntegral_hrdmHeightLaw {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q)
    {h : ℝ} (hh : -(1 / ((lam : ℝ) - 1)) < h) :
    Tendsto (fun T : ℝ ↦ levyInversionIntegral (hrdmHeightLaw lam P Q hP hQ hPQ)
      (-(1 / ((lam : ℝ) - 1))) h T) atTop
      (𝓝 ((hrdmHeightCDF lam P Q hP hQ hPQ h : ℝ) : ℂ)) := by
  have hlim := tendsto_levyInversionIntegral_of_null_endpoints
    (hrdmHeightLaw lam P Q hP hQ hPQ) hh
    (hrdmHeightLaw_singleton_eq_zero hlam hP hQ hPQ hP1 hQ1 hPQ0 _)
    (hrdmHeightLaw_singleton_eq_zero hlam hP hQ hPQ hP1 hQ1 hPQ0 h)
  rwa [hrdmHeightLaw_measureReal_Ioc_eq_cdf hlam hP hQ hPQ hP1 hQ1 hPQ0 h] at hlim

/-- Explicit Cauchy-principal-value integral limit form of `\eqref{eq:cumulative_full}` and
`\eqref{eq:cumulative_full2}`:
$$\lim_{T \to \infty} \frac{1}{2\pi i} \int_{-T}^{T} \frac{e^{it/(\lambda - 1)} - e^{-ith}}{t}
  \prod_{j=0}^{\infty} \mathrm{hrdmCharFactor}\;\lambda\;P\;Q\;j\;t\,dt = \mathcal{F}(h).$$ -/
theorem tendsto_hrdmHeightCDF_integral {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    (hP1 : P < 1) (hQ1 : Q < 1) (hPQ0 : 0 < P + Q)
    {h : ℝ} (hh : -(1 / ((lam : ℝ) - 1)) < h) :
    Tendsto (fun T : ℝ ↦ ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
        ∫ t in -T..T,
          ((Complex.exp (Complex.I * (t : ℂ) / ((lam : ℝ) - 1)) -
            Complex.exp (-Complex.I * (t : ℂ) * (h : ℂ))) / (t : ℂ)) *
          ∏' j : ℕ, hrdmCharFactor lam P Q j t) atTop
      (𝓝 ((hrdmHeightCDF lam P Q hP hQ hPQ h : ℝ) : ℂ)) := by
  have hlim := tendsto_levyInversionIntegral_hrdmHeightLaw hlam hP hQ hPQ hP1 hQ1 hPQ0 hh
  exact hlim.congr fun T ↦ levyInversionIntegral_hrdmHeightLaw_eq hlam P Q hP hQ hPQ h T

/-- Bochner-integral form of `\eqref{eq:cumulative_full}` when the HRDM characteristic function is
globally Lebesgue integrable on $\mathbb{R}$. -/
theorem hrdmHeightCDF_eq_integral_of_integrable_charFun {lam : ℕ} (hlam : 2 ≤ lam) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ 1)
    {h : ℝ} (hh : -(1 / ((lam : ℝ) - 1)) ≤ h)
    (hint : Integrable (charFun (hrdmHeightLaw lam P Q hP hQ hPQ))) :
    ((hrdmHeightCDF lam P Q hP hQ hPQ h : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, levyFreqMultiplier (-(1 / ((lam : ℝ) - 1))) h t *
          ∏' j : ℕ, hrdmCharFactor lam P Q j t := by
  have hnull : NullSingletonClass (hrdmHeightLaw lam P Q hP hQ hPQ) :=
    nullSingletonClass_of_integrable_charFun _ hint
  have hP1 : P < 1 := by
    by_contra h1
    have hPeq : P = 1 := le_antisymm (by linarith) (not_lt.mp h1)
    have hQeq : Q = 0 := by linarith
    subst hPeq; subst hQeq
    -- At `(1, 0)`, `hrdmHeightLaw` is a Dirac mass at `1 / (lam - 1)`, contradicting `hnull`
    have hdirac : hrdmHeightLaw lam 1 0 zero_le_one le_rfl (by norm_num)
        {1 / ((lam : ℝ) - 1)} = 1 := by
      rw [hrdmHeightLaw_def,
        Measure.map_apply (hrdmHeight_measurable lam) (measurableSet_singleton _)]
      have hsub : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 2} ⊆
          hrdmHeight lam ⁻¹' {1 / ((lam : ℝ) - 1)} := by
        intro ω hω
        have hω' : ∀ j, ω j = 2 := hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hrdmHeight_def, hrdmStep_def, hω',
          hrdmStepSign_two, one_mul]
        have h0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub1 : (lam : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : lam ≠ 1))
        calc (∑' j : ℕ, (lam : ℝ)⁻¹ ^ (j + 1))
            = (lam : ℝ)⁻¹ * ∑' j : ℕ, (lam : ℝ)⁻¹ ^ j := by simp_rw [pow_succ']; exact tsum_mul_left
          _ = (lam : ℝ)⁻¹ * (1 - (lam : ℝ)⁻¹)⁻¹ := by
              rw [tsum_geometric_of_lt_one (by positivity)
                (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < lam)))]
          _ = 1 / ((lam : ℝ) - 1) := by field_simp
      refine le_antisymm prob_le_one ((measure_mono hsub).trans' ?_)
      have hset : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 2} =
          Set.pi Set.univ fun _ : ℕ ↦ ({2} : Set (Fin 3)) := by
        ext ω; simp
      rw [hrdmMeasure_def, hset, Measure.infinitePi_pi_univ _ fun _ ↦ measurableSet_singleton 2]
      simp
    have h0 := hnull.measure_singleton (1 / ((lam : ℝ) - 1))
    rw [hdirac] at h0; exact one_ne_zero h0
  have hQ1 : Q < 1 := by
    by_contra h1
    have hQeq : Q = 1 := le_antisymm (by linarith) (not_lt.mp h1)
    have hPeq : P = 0 := by linarith
    subst hPeq; subst hQeq
    have hdirac : hrdmHeightLaw lam 0 1 le_rfl zero_le_one (by norm_num)
        {-(1 / ((lam : ℝ) - 1))} = 1 := by
      rw [hrdmHeightLaw_def,
        Measure.map_apply (hrdmHeight_measurable lam) (measurableSet_singleton _)]
      have hsub : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 0} ⊆
          hrdmHeight lam ⁻¹' {-(1 / ((lam : ℝ) - 1))} := by
        intro ω hω
        have hω' : ∀ j, ω j = 0 := hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hrdmHeight_def, hrdmStep_def, hω',
          hrdmStepSign_zero, neg_one_mul, tsum_neg]
        congr 1
        have h0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub1 : (lam : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : lam ≠ 1))
        calc (∑' j : ℕ, (lam : ℝ)⁻¹ ^ (j + 1))
            = (lam : ℝ)⁻¹ * ∑' j : ℕ, (lam : ℝ)⁻¹ ^ j := by simp_rw [pow_succ']; exact tsum_mul_left
          _ = (lam : ℝ)⁻¹ * (1 - (lam : ℝ)⁻¹)⁻¹ := by
              rw [tsum_geometric_of_lt_one (by positivity)
                (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < lam)))]
          _ = 1 / ((lam : ℝ) - 1) := by field_simp
      refine le_antisymm prob_le_one ((measure_mono hsub).trans' ?_)
      have hset : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 0} =
          Set.pi Set.univ fun _ : ℕ ↦ ({0} : Set (Fin 3)) := by
        ext ω; simp
      rw [hrdmMeasure_def, hset, Measure.infinitePi_pi_univ _ fun _ ↦ measurableSet_singleton 0]
      simp
    have h0 := hnull.measure_singleton (-(1 / ((lam : ℝ) - 1)))
    rw [hdirac] at h0; exact one_ne_zero h0
  have hPQ0 : 0 < P + Q := by
    by_contra h0
    have hP0 : P = 0 := by linarith
    have hQ0 : Q = 0 := by linarith
    subst hP0; subst hQ0
    have hdirac : hrdmHeightLaw lam 0 0 le_rfl le_rfl (by norm_num) {0} = 1 := by
      rw [hrdmHeightLaw_def,
        Measure.map_apply (hrdmHeight_measurable lam) (measurableSet_singleton _)]
      have hsub : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 1} ⊆ hrdmHeight lam ⁻¹' {0} := by
        intro ω hω
        have hω' : ∀ j, ω j = 1 := hω
        simp [hrdmHeight_def, hrdmStep_def, hω']
      refine le_antisymm prob_le_one ((measure_mono hsub).trans' ?_)
      have hset : {ω : ℕ → Fin 3 | ∀ j : ℕ, ω j = 1} =
          Set.pi Set.univ fun _ : ℕ ↦ ({1} : Set (Fin 3)) := by
        ext ω; simp
      rw [hrdmMeasure_def, hset, Measure.infinitePi_pi_univ _ fun _ ↦ measurableSet_singleton 1]
      simp
    have h0' := hnull.measure_singleton 0
    rw [hdirac] at h0'; exact one_ne_zero h0'
  rw [← hrdmHeightLaw_measureReal_Ioc_eq_cdf hlam hP hQ hPQ hP1 hQ1 hPQ0 h,
    measureReal_Ioc_eq_integral_levyFreqMultiplier_mul_charFun _ hh hint]
  simp_rw [charFun_hrdmHeightLaw hlam P Q hP hQ hPQ]

/-! ### 3. Cantor Singularity at `(3, 1/2, 1/2)` and Lebesgue Continuity at `(3, 1/3, 1/3)` -/

private noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinPMF.toMeasure

private instance instIsProbabilityMeasureFairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  dsimp [fairCoinMeasure]; infer_instance

private def boolToEndStep (b : Bool) : Fin 3 := if b then 2 else 0

private lemma map_fairCoinMeasure_boolToEndStep :
    fairCoinMeasure.map (fun s : ℕ → Bool ↦ fun j : ℕ ↦ boolToEndStep (s j)) =
      hrdmMeasure (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) := by
  rw [fairCoinMeasure, hrdmMeasure_def,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_finite boolToEndStep)]
  congr 1; funext _
  rw [PMF.toMeasure_map (p := fairCoinPMF) boolToEndStep
    (measurable_of_finite boolToEndStep)]
  congr 1; ext c
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  fin_cases c
  · simp [fairCoinPMF, PMF.ofFintype_apply, boolToEndStep]
  · simp [boolToEndStep]; norm_num
  · simp [fairCoinPMF, PMF.ofFintype_apply, boolToEndStep]

private lemma half_shift_hrdmHeight_boolToEndStep (s : ℕ → Bool) :
    hrdmHeight 3 (fun j : ℕ ↦ boolToEndStep (s j)) + 1 / 2 =
      (cantorSetEquivNatToBool.symm s : ℝ) := by
  let a : ℕ → Fin 3 := fun k ↦ cond (s k) (2 : Fin 3) 0
  change _ = Real.ofDigits a
  have hpart_eq : ∀ n : ℕ,
      hrdmPartialHeight 3 n (fun j : ℕ ↦ boolToEndStep (s j)) +
        ∑ j ∈ Finset.range n, (3 : ℝ)⁻¹ ^ (j + 1) =
      ∑ j ∈ Finset.range n, Real.ofDigitsTerm a j := by
    intro n
    rw [hrdmPartialHeight_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hrdmStep_def, boolToEndStep, Real.ofDigitsTerm, a, Nat.cast_ofNat, inv_pow]
    cases s j <;> simp
    ring
  have hsum_half : (1 / 2 : ℝ) = ∑' j : ℕ, (3 : ℝ)⁻¹ ^ (j + 1) := by
    calc (1 / 2 : ℝ) = (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹)⁻¹ := by norm_num
      _ = (3 : ℝ)⁻¹ * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = ∑' j : ℕ, (3 : ℝ)⁻¹ ^ (j + 1) := by simp_rw [pow_succ']; rw [tsum_mul_left]
  have hs_sum : Summable (fun j : ℕ ↦ (3 : ℝ)⁻¹ ^ (j + 1)) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_left
        (3 : ℝ)⁻¹
  have htend_lhs : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, Real.ofDigitsTerm a j) atTop
      (𝓝 (hrdmHeight 3 (fun j : ℕ ↦ boolToEndStep (s j)) + 1 / 2)) := by
    simp_rw [← hpart_eq, hrdmPartialHeight_def]
    rw [hrdmHeight_def, hsum_half]
    exact ((hrdmStep_summable (by omega : 2 ≤ 3)
      (fun j : ℕ ↦ boolToEndStep (s j))).hasSum.tendsto_sum_nat).add
      hs_sum.hasSum.tendsto_sum_nat
  have htend0 : Tendsto (fun n : ℕ ↦ ((3 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)
  have htend_rhs : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, Real.ofDigitsTerm a j) atTop
      (𝓝 (Real.ofDigits a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) htend0
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.sum_ofDigitsTerm_le_ofDigits a n))]
    linarith [Real.ofDigits_le_sum_ofDigitsTerm_add a n]
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma map_half_shift_hrdmHeightLaw_apply_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    (Measure.map (fun x : ℝ ↦ x + 1 / 2)
      (hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)))
      (cantorCylinder w) =
    TauCeti.cantorStieltjesFunction.measure (cantorCylinder w) := by
  have haff_meas : Measurable (fun x : ℝ ↦ x + 1 / 2) := by fun_prop
  have hshift_meas : Measurable (fun s : ℕ → Bool ↦ fun j : ℕ ↦ boolToEndStep (s j)) :=
    Measurable.of_eval fun j ↦ (measurable_of_finite boolToEndStep).comp (measurable_pi_apply j)
  rw [hrdmHeightLaw_def, ← map_fairCoinMeasure_boolToEndStep,
    Measure.map_map haff_meas (hrdmHeight_measurable 3),
    Measure.map_map (haff_meas.comp (hrdmHeight_measurable 3)) hshift_meas,
    Measure.map_apply ((haff_meas.comp (hrdmHeight_measurable 3)).comp hshift_meas)
      (measurableSet_cantorCylinder w),
    cantorMeasure_cantorCylinder]
  have hpre : (((fun x : ℝ ↦ x + 1 / 2) ∘ hrdmHeight 3) ∘
      (fun s : ℕ → Bool ↦ fun j : ℕ ↦ boolToEndStep (s j))) ⁻¹' cantorCylinder w =
      Set.pi (Finset.range n) (fun j ↦ if hj : j < n then {w ⟨j, hj⟩} else Set.univ) := by
    ext s
    simp only [Set.mem_preimage, Function.comp_apply, half_shift_hrdmHeight_boolToEndStep,
      mem_cantorCylinder_iff_cantorSetEquivNatToBool (cantorSetEquivNatToBool.symm s).2,
      Subtype.coe_eta, Equiv.apply_symm_apply, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h j hj; simp only [hj, ↓reduceDIte]; exact h ⟨j, hj⟩
    · intro h i; simpa [i.2] using h i.1 i.2
  have hbern : ∀ b : Bool, fairCoinPMF.toMeasure ({b} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
    simp [fairCoinPMF, PMF.ofFintype_apply, one_div, ENNReal.ofReal_inv_of_pos]
  rw [hpre, fairCoinMeasure, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  calc ∏ j ∈ Finset.range n,
        fairCoinPMF.toMeasure (if hj : j < n then {w ⟨j, hj⟩} else Set.univ)
      = ∏ _ ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp only [Finset.mem_range.mp hj, ↓reduceDIte, hbern]
    _ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

private lemma map_half_shift_hrdmHeightLaw_compl_cantorSet :
    (Measure.map (fun x : ℝ ↦ x + 1 / 2)
      (hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)))
      cantorSetᶜ = 0 := by
  have haff_meas : Measurable (fun x : ℝ ↦ x + 1 / 2) := by fun_prop
  have hshift_meas : Measurable (fun s : ℕ → Bool ↦ fun j : ℕ ↦ boolToEndStep (s j)) :=
    Measurable.of_eval fun j ↦ (measurable_of_finite boolToEndStep).comp (measurable_pi_apply j)
  rw [hrdmHeightLaw_def, ← map_fairCoinMeasure_boolToEndStep,
    Measure.map_map haff_meas (hrdmHeight_measurable 3),
    Measure.map_map (haff_meas.comp (hrdmHeight_measurable 3)) hshift_meas,
    Measure.map_apply ((haff_meas.comp (hrdmHeight_measurable 3)).comp hshift_meas)
      isClosed_cantorSet.measurableSet.compl]
  have hemp : (((fun x : ℝ ↦ x + 1 / 2) ∘ hrdmHeight 3) ∘
      (fun s : ℕ → Bool ↦ fun j : ℕ ↦ boolToEndStep (s j))) ⁻¹' cantorSetᶜ = ∅ := by
    ext s
    simp only [Set.mem_preimage, Function.comp_apply, half_shift_hrdmHeight_boolToEndStep,
      Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact (cantorSetEquivNatToBool.symm s).2
  rw [hemp, measure_empty]

/-- **Cantor measure identification at $(\lambda = 3, P = 1/2, Q = 1/2)$
(`main.tex:277, 542-547`)**: pushing forward `hrdmHeightLaw 3 (1 / 2) (1 / 2)` by the translation
$x \mapsto x + 1/2$ from $[-1/2, 1/2]$ to $[0, 1]$ yields the canonical Cantor–Lebesgue measure
`TauCeti.cantorStieltjesFunction.measure`. -/
theorem map_half_shift_hrdmHeightLaw_half_half :
    Measure.map (fun x : ℝ ↦ x + 1 / 2)
      (hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)) =
    TauCeti.cantorStieltjesFunction.measure := by
  classical
  let ν₁ : Measure ℝ := Measure.map (fun x : ℝ ↦ x + 1 / 2)
    (hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
  let ν₂ : Measure ℝ := TauCeti.cantorStieltjesFunction.measure
  have haff_meas : Measurable (fun x : ℝ ↦ x + 1 / 2) := by fun_prop
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    dsimp [ν₁]
    rw [Measure.map_apply haff_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν₁_compl : ν₁ cantorSetᶜ = 0 := map_half_shift_hrdmHeightLaw_compl_cantorSet
  have hν₂_compl : ν₂ cantorSetᶜ = 0 := TauCeti.cantorStieltjesFunction_measure_compl_cantorSet
  refine Measure.ext_of_Iic ν₁ ν₂ fun x ↦ ?_
  have hconc (ν : Measure ℝ) (hcompl : ν cantorSetᶜ = 0) :
      ν (Set.Iic x) = ν (cantorSet ∩ Set.Iic x) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
    have hsub : Set.Iic x ⊆ cantorSet ∩ Set.Iic x ∪ cantorSetᶜ := fun y hy ↦ by
      by_cases h : y ∈ cantorSet <;> simp [h, hy]
    calc ν (Set.Iic x) ≤ ν (cantorSet ∩ Set.Iic x ∪ cantorSetᶜ) := measure_mono hsub
      _ ≤ ν (cantorSet ∩ Set.Iic x) + ν cantorSetᶜ := measure_union_le _ _
      _ = ν (cantorSet ∩ Set.Iic x) := by rw [hcompl, add_zero]
  rw [hconc ν₁ hν₁_compl, hconc ν₂ hν₂_compl]
  have happrox (ν : Measure ℝ) (hcompl : ν cantorSetᶜ = 0)
      (hcyl : ∀ (n : ℕ) (w : Fin n → Bool), ν (cantorCylinder w) = ((2 : ℝ≥0∞) ^ n)⁻¹)
      (n : ℕ) :
      let W_le := Finset.univ.filter (fun w : Fin n → Bool ↦ cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ≤ x)
      let W_strad := Finset.univ.filter (fun w : Fin n → Bool ↦ x ∈ cantorCylinder w)
      ((W_le.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) ≤ ν (cantorSet ∩ Set.Iic x) ∧
        ν (cantorSet ∩ Set.Iic x) ≤ (((W_le.card + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
    intro W_le W_strad
    have hpart_le : (⋃ w ∈ W_le, cantorCylinder w) ⊆ Set.Iic x := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨w, hw, hyw⟩
      exact hyw.2.trans (Finset.mem_filter.mp hw).2
    have hdisj_cyl : Pairwise (fun w₁ w₂ : Fin n → Bool ↦
        Disjoint (cantorCylinder w₁) (cantorCylinder w₂)) :=
      fun _ _ hne ↦ disjoint_cantorCylinder_of_ne hne
    have hlower : (W_le.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ ν (cantorSet ∩ Set.Iic x) := by
      rw [← hconc ν hcompl]
      calc (W_le.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
          = ∑ w ∈ W_le, ν (cantorCylinder w) := by
              simp [hcyl, Finset.sum_const, nsmul_eq_mul]
        _ = ν (⋃ w ∈ W_le, cantorCylinder w) :=
              (measure_biUnion_finset (fun a _ b _ hab ↦ hdisj_cyl hab)
                (fun _ _ ↦ measurableSet_cantorCylinder _)).symm
        _ ≤ ν (Set.Iic x) := measure_mono hpart_le
    have hupper_cov : cantorSet ∩ Set.Iic x ⊆ ⋃ w ∈ (W_le ∪ W_strad), cantorCylinder w := by
      intro y ⟨hyK, hyx⟩
      obtain ⟨w, hyw⟩ := Set.mem_iUnion.mp (cantorSet_subset_iUnion_cantorCylinder n hyK)
      refine Set.mem_iUnion₂.mpr ⟨w, Finset.mem_union.mpr ?_, hyw⟩
      by_cases hle : cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ≤ x
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
      · push Not at hle
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hyw.1.trans hyx, hle.le⟩⟩)
    have hstrad_card : W_strad.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      by_contra hne
      have h := inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
      rw [sub_self, abs_zero] at h
      linarith [show (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ by positivity]
    have hunion_card : (W_le ∪ W_strad).card ≤ W_le.card + 1 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hstrad_card _)
    have hupper : ν (cantorSet ∩ Set.Iic x) ≤
        (((W_le.card + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
      calc ν (cantorSet ∩ Set.Iic x)
          ≤ ν (⋃ w ∈ (W_le ∪ W_strad), cantorCylinder w) := measure_mono hupper_cov
        _ = ∑ w ∈ (W_le ∪ W_strad), ν (cantorCylinder w) :=
              measure_biUnion_finset (fun a _ b _ hab ↦ hdisj_cyl hab)
                (fun _ _ ↦ measurableSet_cantorCylinder _)
        _ = ((W_le ∪ W_strad).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
              simp [hcyl, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((W_le.card + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by gcongr
    exact ⟨hlower, hupper⟩
  have h1 := fun n ↦ happrox ν₁ hν₁_compl (fun _ w ↦
    (map_half_shift_hrdmHeightLaw_apply_cantorCylinder w).trans (cantorMeasure_cantorCylinder w)) n
  have h2 := fun n ↦ happrox ν₂ hν₂_compl (fun _ w ↦ cantorMeasure_cantorCylinder w) n
  have hfin1 : ν₁ (cantorSet ∩ Set.Iic x) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : ν₂ (cantorSet ∩ Set.Iic x) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have h2N : ((2 : ℝ) ^ N)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]
      have hlt : (N : ℝ) < (2 : ℝ) ^ N := by
        simpa using (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_two_pow_self (n := N))
      simpa [one_div] using hN.trans hlt
    have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (h1 N).2
    have hb := ENNReal.toReal_mono hfin2 (h2 N).1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat] at ha hb
    push_cast at ha hb
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have h2N : ((2 : ℝ) ^ N)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]
      have hlt : (N : ℝ) < (2 : ℝ) ^ N := by
        simpa using (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_two_pow_self (n := N))
      simpa [one_div] using hN.trans hlt
    have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (h2 N).2
    have hb := ENNReal.toReal_mono hfin1 (h1 N).1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat] at ha hb
    push_cast at ha hb
    linarith

/-- **Mutual singularity at $(\lambda = 3, P = 1/2, Q = 1/2)$ (`main.tex:277, 542-547`)**:
`hrdmHeightLaw 3 (1 / 2) (1 / 2)` is mutually singular with respect to Lebesgue measure `volume`. -/
theorem hrdmHeightLaw_half_half_mutuallySingular_volume :
    (hrdmHeightLaw 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).MutuallySingular
      volume := by
  let T : ℝ → ℝ := fun x ↦ x + 1 / 2
  have hT_meas : Measurable T := by fun_prop
  refine ⟨(T ⁻¹' cantorSet)ᶜ,
    (isClosed_cantorSet.measurableSet.preimage hT_meas).compl, ?_, ?_⟩
  · rw [← Set.preimage_compl,
      ← Measure.map_apply hT_meas isClosed_cantorSet.measurableSet.compl,
      map_half_shift_hrdmHeightLaw_half_half,
      TauCeti.cantorStieltjesFunction_measure_compl_cantorSet]
  · rw [compl_compl, ← Measure.map_apply hT_meas isClosed_cantorSet.measurableSet,
      MeasureTheory.map_add_right_eq_self volume (1 / 2 : ℝ), TauCeti.volume_cantorSet]

/-- Characteristic function of Lebesgue measure restricted to $[-1/2, 1/2]$ is
$t \mapsto \mathrm{sinc}(t / 2)$. -/
theorem charFun_volume_restrict_Icc_half (t : ℝ) :
    charFun (volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) t =
      ((Real.sinc (t / 2) : ℝ) : ℂ) := by
  rw [charFun_apply_real]
  change ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) = _
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp; norm_num
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hIt : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero htc Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt (fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) / ((t : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) x := by
      intro x _
      have hx : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      have hlin : HasDerivAt (fun u : ℝ ↦ (t : ℂ) * (u : ℂ) * Complex.I)
          ((t : ℂ) * Complex.I) x := by
        simpa using (hx.const_mul (t : ℂ)).mul_const Complex.I
      refine (hlin.cexp.div_const ((t : ℂ) * Complex.I)).congr_deriv ?_
      field_simp [hIt]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have ht2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
    rw [Real.sinc_of_ne_zero ht2]
    push_cast
    have hexp_pos : Complex.exp ((t : ℂ) * (1 / 2 : ℂ) * Complex.I) =
        Complex.cos ((t : ℂ) / 2) + Complex.sin ((t : ℂ) / 2) * Complex.I := by
      have harg : (t : ℂ) * (1 / 2 : ℂ) * Complex.I = ((t : ℂ) / 2) * Complex.I := by ring
      rw [harg, Complex.exp_mul_I]
    have hexp_neg : Complex.exp ((t : ℂ) * (-(1 / 2 : ℂ)) * Complex.I) =
        Complex.cos ((t : ℂ) / 2) - Complex.sin ((t : ℂ) / 2) * Complex.I := by
      have harg : (t : ℂ) * (-(1 / 2 : ℂ)) * Complex.I = (-((t : ℂ) / 2)) * Complex.I := by ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hexp_pos, hexp_neg]
    field_simp [htc, Complex.I_ne_zero]
    ring

private lemma sinc_three_mul (θ : ℝ) :
    Real.sinc (3 * θ) = ((1 + 2 * Real.cos (2 * θ)) / 3) * Real.sinc θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · norm_num
  · have h3θ : 3 * θ ≠ 0 := mul_ne_zero three_ne_zero hθ
    rw [Real.sinc_of_ne_zero h3θ, Real.sinc_of_ne_zero hθ, Real.sin_three_mul, Real.cos_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq θ
    field_simp [hθ]
    linear_combination -4 * Real.sin θ * hpyth

private lemma hrdmCharFactor_third_third (j : ℕ) (t : ℝ) :
    hrdmCharFactor 3 (1 / 3) (1 / 3) j t =
      (((1 + 2 * Real.cos (t * (3 : ℝ)⁻¹ ^ (j + 1))) / 3 : ℝ) : ℂ) := by
  have h3 : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  rw [hrdmCharFactor_def, h3]
  set θ : ℂ := ((t * (3 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ)
  have h1 : Complex.I * (t : ℂ) * ((3 : ℝ)⁻¹ ^ (j + 1) : ℝ) = θ * Complex.I := by
    dsimp [θ]; push_cast; ring
  have h2 : -Complex.I * (t : ℂ) * ((3 : ℝ)⁻¹ ^ (j + 1) : ℝ) = (-θ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  dsimp [θ]
  push_cast
  ring

/-- Characteristic function of `hrdmHeightLaw 3 (1 / 3) (1 / 3)` equals
$t \mapsto \mathrm{sinc}(t / 2)$. -/
theorem charFun_hrdmHeightLaw_third_third (t : ℝ) :
    charFun (hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)) t =
      ((Real.sinc (t / 2) : ℝ) : ℂ) := by
  rw [charFun_hrdmHeightLaw (by omega : 2 ≤ 3)]
  have htele : ∀ n : ℕ,
      (∏ j ∈ Finset.range n, ((1 + 2 * Real.cos (t * (3 : ℝ)⁻¹ ^ (j + 1))) / 3)) *
        Real.sinc (t * (3 : ℝ)⁻¹ ^ n / 2) = Real.sinc (t / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      have harg3 : 3 * (t * (3 : ℝ)⁻¹ ^ (n + 1) / 2) = t * (3 : ℝ)⁻¹ ^ n / 2 := by
        rw [pow_succ']; ring
      have harg2 : 2 * (t * (3 : ℝ)⁻¹ ^ (n + 1) / 2) = t * (3 : ℝ)⁻¹ ^ (n + 1) := by ring
      have hs := sinc_three_mul (t * (3 : ℝ)⁻¹ ^ (n + 1) / 2)
      rw [harg3, harg2] at hs
      rw [← hs, ih]
  have hmult : Multipliable (fun j : ℕ ↦ hrdmCharFactor 3 (1 / 3) (1 / 3) j t) := by
    have hrew : (fun j : ℕ ↦ hrdmCharFactor 3 (1 / 3) (1 / 3) j t) =
        fun j : ℕ ↦ 1 + (hrdmCharFactor 3 (1 / 3) (1 / 3) j t - 1) := by ext j; ring
    rw [hrew]
    refine Complex.multipliable_one_add_of_summable ?_
    have hdom : Summable (fun j : ℕ ↦ |t| * ((3 : ℝ)⁻¹) ^ (j + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_left
          (3 : ℝ)⁻¹).mul_left |t|
    refine Summable.of_norm_bounded hdom fun j ↦ ?_
    rw [hrdmCharFactor_third_third]
    set x : ℝ := t * (3 : ℝ)⁻¹ ^ (j + 1)
    have hcos_lip : |Real.cos x - 1| ≤ |x| := by
      have h1 : Real.cos x - 1 = -2 * Real.sin (x / 2) ^ 2 := by
        have hd := Real.cos_two_mul (x / 2)
        have hpyth := Real.sin_sq_add_cos_sq (x / 2)
        have hx2 : 2 * (x / 2) = x := by ring
        rw [hx2] at hd
        linarith
      rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
      have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| * 1 := by
        rw [sq]
        exact mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one (x / 2))
          (abs_nonneg _) (abs_nonneg _)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
      rw [sq_abs] at hsq
      linarith
    have hre : ((((1 + 2 * Real.cos x) / 3 : ℝ) : ℂ) - 1) =
        ((2 * (Real.cos x - 1) / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hx_abs : |x| = |t| * (3 : ℝ)⁻¹ ^ (j + 1) := by
      dsimp [x]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (j + 1))]
    linarith [abs_nonneg (Real.cos x - 1)]
  have htend_prod : Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, hrdmCharFactor 3 (1 / 3) (1 / 3) j t)
      atTop (𝓝 (∏' j : ℕ, hrdmCharFactor 3 (1 / 3) (1 / 3) j t)) :=
    hmult.hasProd.tendsto_prod_nat
  have htend_sinc : Tendsto (fun n : ℕ ↦ ((Real.sinc (t * (3 : ℝ)⁻¹ ^ n / 2) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ t * (3 : ℝ)⁻¹ ^ n / 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (3 : ℝ)⁻¹ < 1)).const_mul t).div_const 2
    have hs := (Real.continuous_sinc.tendsto 0).comp h0
    rw [Real.sinc_zero] at hs
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hs
    exact hc
  have hprod_mul : Tendsto
      (fun n : ℕ ↦ (∏ j ∈ Finset.range n, hrdmCharFactor 3 (1 / 3) (1 / 3) j t) *
        ((Real.sinc (t * (3 : ℝ)⁻¹ ^ n / 2) : ℝ) : ℂ))
      atTop (𝓝 ((∏' j : ℕ, hrdmCharFactor 3 (1 / 3) (1 / 3) j t) * 1)) :=
    htend_prod.mul htend_sinc
  rw [mul_one] at hprod_mul
  have hconst : (fun n : ℕ ↦ (∏ j ∈ Finset.range n, hrdmCharFactor 3 (1 / 3) (1 / 3) j t) *
      ((Real.sinc (t * (3 : ℝ)⁻¹ ^ n / 2) : ℝ) : ℂ)) =
      fun _ ↦ ((Real.sinc (t / 2) : ℝ) : ℂ) := by
    ext n
    simp_rw [hrdmCharFactor_third_third]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, htele n]
  rw [hconst] at hprod_mul
  exact tendsto_nhds_unique hprod_mul tendsto_const_nhds

/-- **Counterexample to unconditional Lebesgue singularity (`main.tex:277, 498`)**: for
$\lambda = 3, P = 1/3, Q = 1/3$ (which satisfies $0 < P + Q = 2/3 < 1$ and $\lambda \ge 2$), the
limiting HRDM height law `hrdmHeightLaw 3 (1 / 3) (1 / 3)` equals Lebesgue measure restricted to
$[-1/2, 1/2]$. -/
theorem hrdmHeightLaw_third_third_eq_volume_restrict :
    hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) =
      volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
    isFiniteMeasure_restrict.mpr (by simp)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_hrdmHeightLaw_third_third t, charFun_volume_restrict_Icc_half t]

/-- Explicit linear cumulative distribution function $\mathcal{F}(h) = h + 1/2$ on $[-1/2, 1/2]$ at
$(\lambda = 3, P = 1/3, Q = 1/3)$. -/
theorem hrdmHeightCDF_third_third {h : ℝ} (hh : h ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    hrdmHeightCDF 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) h = h + 1 / 2 := by
  have hinter : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∩ Set.Iic h = Set.Icc (-(1 / 2 : ℝ)) h := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hh.2⟩, h2⟩⟩
  rw [hrdmHeightCDF_def, hrdmHeightLaw_third_third_eq_volume_restrict,
    measureReal_restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
    Real.volume_real_Icc_of_le hh.1]
  ring

/-- At $(\lambda = 3, P = 1/3, Q = 1/3)$, the limiting HRDM height distribution is absolutely
continuous with respect to Lebesgue measure `volume`. -/
theorem hrdmHeightLaw_third_third_absolutelyContinuous :
    hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) ≪ volume := by
  rw [hrdmHeightLaw_third_third_eq_volume_restrict]
  exact Measure.restrict_le_self.absolutelyContinuous

/-- At $(\lambda = 3, P = 1/3, Q = 1/3)$, the limiting HRDM height distribution is **not** mutually
singular with respect to Lebesgue measure `volume`, refuting the unconditional singularity claim in
Section III.A (`main.tex:277`) and Appendix B (`main.tex:498`). -/
theorem not_mutuallySingular_hrdmHeightLaw_third_third_volume :
    ¬ (hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)).MutuallySingular
      volume := by
  intro hsing
  obtain ⟨s, hs_meas, hμs, hvols⟩ := hsing
  have hμsc : hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) sᶜ = 0 :=
    hrdmHeightLaw_third_third_absolutelyContinuous hvols
  have huniv : hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
      Set.univ = 0 := by
    refine le_antisymm ?_ bot_le
    calc hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) Set.univ
        ≤ hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (s ∪ sᶜ) :=
          measure_mono (by simp)
      _ ≤ hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) s +
            hrdmHeightLaw 3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) sᶜ :=
          measure_union_le _ _
      _ = 0 := by rw [hμs, hμsc, add_zero]
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

end Papers.arxiv_2202_05125
