module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dat Thai Van, "A note on convergence in
   mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro
   uniform integrability", arXiv:2207.11487 (v1), https://arxiv.org/abs/2207.11487. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11487.Lattice
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Criteria for Cesàro Uniform Integrability of $d$-Dimensional Arrays

This module formalizes Section 3 of Dat Thai Van (`arXiv:2207.11487`), establishing the
Chandra uniform integrability criterion and the De La Vallée Poussin criterion for
$d$-dimensional arrays of real-valued random variables.

## Main declarations

* `Papers.arxiv_2207_11487.theorem31`,
  `Papers.arxiv_2207_11487.theorem31_of_aestronglyMeasurable`:
  Chandra's uniform integrability criterion in `ℝ≥0∞` Lebesgue integral form, characterizing
  `CesaroUniformIntegrable X μ` by uniform boundedness of Cesàro first moments and uniform
  Cesàro absolute continuity.
* `Papers.arxiv_2207_11487.theorem31_real`,
  `Papers.arxiv_2207_11487.theorem31_real_of_aestronglyMeasurable`:
  Real Bochner integral form of Chandra's uniform integrability criterion.
* `Papers.arxiv_2207_11487.theorem32_i`,
  `Papers.arxiv_2207_11487.theorem32_i_of_aestronglyMeasurable`,
  `Papers.arxiv_2207_11487.theorem32_i_of_bddBelow`,
  `Papers.arxiv_2207_11487.theorem32_i_of_bddBelow_of_aestronglyMeasurable`,
  `Papers.arxiv_2207_11487.theorem32_i_lintegral`,
  `Papers.arxiv_2207_11487.theorem32_i_lintegral_of_aestronglyMeasurable`:
  Sufficient De La Vallée Poussin criteria for `CesaroUniformIntegrable X μ` via a superlinear
  test function $\varphi : \mathbb{R} \to \mathbb{R}$ (nonnegative on $[0, \infty)$ in the Bochner
  expectation form, bounded below on $[0, \infty)$ on probability spaces, or via `ENNReal.ofReal`
  in the `ℝ≥0∞` Lebesgue integral form).
* `Papers.arxiv_2207_11487.theorem32_ii`,
  `Papers.arxiv_2207_11487.theorem32_ii_of_aestronglyMeasurable`:
  Necessary De La Vallée Poussin criterion, constructing a piecewise-linear convex-slope test
  function $\varphi$ with $\varphi(0) = 0$, $\varphi(t)/t$ nondecreasing on $(0, \infty)$ and
  tending to $\infty$, and Cesàro $\varphi$-expectations bounded by $1$.
* `Papers.arxiv_2207_11487.theorem32_iff`,
  `Papers.arxiv_2207_11487.theorem32_iff_of_aestronglyMeasurable`:
  Combined De La Vallée Poussin equivalence for Cesàro uniform integrability.

## Source correspondence

Cites `Dat.tex` (`arXiv:2207.11487`, Section 3):
* Section 3, Theorem 3.1: `theorem31`,
  `theorem31_of_aestronglyMeasurable`, `theorem31_real`, `theorem31_real_of_aestronglyMeasurable`.
* Section 3, Theorem 3.2(i): `theorem32_i`,
  `theorem32_i_of_aestronglyMeasurable`, `theorem32_i_of_bddBelow`,
  `theorem32_i_of_bddBelow_of_aestronglyMeasurable`, `theorem32_i_lintegral`,
  `theorem32_i_lintegral_of_aestronglyMeasurable`.
* Section 3, Theorem 3.2(ii) and full equivalence: `theorem32_ii`,
  `theorem32_ii_of_aestronglyMeasurable`, `theorem32_iff`, `theorem32_iff_of_aestronglyMeasurable`.

## Formalization Notes

Theorem 3.2(i) in `Dat.tex` (`arXiv:2207.11487`, Section 3) omits the nonnegativity (or
lower-boundedness) condition on the test function $\varphi$ on $[0, \infty)$; nonnegativity is
assumed in `theorem32_i` (and `theorem32_iff`), lower-boundedness on probability spaces in
`theorem32_i_of_bddBelow`, and the un-repaired statement is refuted in
`Papers.arxiv_2207_11487.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2207_11487

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### Helper lemmas for Cesàro averages -/

private theorem cesaro_avg_const_ennreal {d : ℕ} (n : Lattice d) (c : ℝ≥0∞) :
    (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ _i ∈ latticeIic n, c = c := by
  rw [Finset.sum_const, card_latticeIic, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n))
      (ENNReal.natCast_ne_top (latticeNorm n)),
    one_mul]

private theorem cesaro_avg_const_real {d : ℕ} (n : Lattice d) (c : ℝ) :
    (latticeNorm n : ℝ)⁻¹ * ∑ _i ∈ latticeIic n, c = c := by
  rw [Finset.sum_const, card_latticeIic, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n)), one_mul]

private theorem cesaro_avg_nonneg_real {d : ℕ} (n : Lattice d) (f : Lattice d → ℝ)
    (hf : ∀ i ∈ latticeIic n, 0 ≤ f i) :
    0 ≤ (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, f i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hf)

private theorem cesaro_avg_le_real {d : ℕ} (n : Lattice d) (f g : Lattice d → ℝ)
    (hfg : ∀ i ∈ latticeIic n, f i ≤ g i) :
    (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, f i ≤
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, g i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfg) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem cesaro_avg_le_ennreal {d : ℕ} (n : Lattice d) (f g : Lattice d → ℝ≥0∞)
    (hfg : ∀ i ∈ latticeIic n, f i ≤ g i) :
    (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, f i ≤
      (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, g i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfg) zero_le

private theorem abs_mul_indicator_Ioi_eq {Ω : Type*} {a : ℝ} (f : Ω → ℝ) (ω : Ω) :
    |f ω| * Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |f ω| =
      ({ω' | a < |f ω'|} : Set Ω).indicator (fun ω' ↦ |f ω'|) ω := by
  by_cases hω : a < |f ω|
  · have hm : ω ∈ ({ω' | a < |f ω'|} : Set Ω) := hω
    have hi : |f ω| ∈ Set.Ioi a := hω
    simp [hm, hi]
  · have hm : ω ∉ ({ω' | a < |f ω'|} : Set Ω) := hω
    have hi : |f ω| ∉ Set.Ioi a := hω
    simp [hm, hi]

private theorem integrable_indicator_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_int : Integrable f μ) {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator f) μ :=
  hf_int.mono (hf_int.aestronglyMeasurable.indicator hs)
    (ae_of_all μ fun ω ↦ norm_indicator_le_norm_self f ω)

private theorem integrable_abs_mul_indicator_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) (a : ℝ) :
    Integrable (fun ω ↦ |f ω| * Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |f ω|) μ := by
  have heq : (fun ω ↦ |f ω| * Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |f ω|) =
      ({ω | a < |f ω|} : Set Ω).indicator (fun ω ↦ |f ω|) :=
    funext (abs_mul_indicator_Ioi_eq f)
  rw [heq]
  exact integrable_indicator_of_measurable hf_int.abs
    (measurableSet_lt measurable_const hf_meas.norm)

private theorem setLIntegral_enorm_le_ofReal_mul_add_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet A)
    (a₀ : ℝ) :
    ∫⁻ ω in A, ‖f ω‖ₑ ∂μ ≤
      ENNReal.ofReal a₀ * μ A + ∫⁻ ω in {ω | a₀ < |f ω|}, ‖f ω‖ₑ ∂μ := by
  let s : Set Ω := {ω | a₀ < |f ω|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf.norm
  have hpt : ∀ ω,
      A.indicator (fun ω ↦ ‖f ω‖ₑ) ω ≤
        ENNReal.ofReal a₀ * A.indicator 1 ω + s.indicator (fun ω ↦ ‖f ω‖ₑ) ω := by
    intro ω
    by_cases hωA : ω ∈ A
    · by_cases hωs : ω ∈ s
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, Set.indicator_of_mem hωs]
        exact le_add_self
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, Set.indicator_of_notMem hωs,
          Pi.one_apply, mul_one, add_zero, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt hωs)
    · rw [Set.indicator_of_notMem hωA]
      exact zero_le
  calc
    ∫⁻ ω in A, ‖f ω‖ₑ ∂μ
        = ∫⁻ ω, A.indicator (fun ω ↦ ‖f ω‖ₑ) ω ∂μ := (lintegral_indicator hA _).symm
    _ ≤ ∫⁻ ω, (ENNReal.ofReal a₀ * A.indicator 1 ω + s.indicator (fun ω ↦ ‖f ω‖ₑ) ω) ∂μ :=
      lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal a₀ * A.indicator 1 ω ∂μ) +
          ∫⁻ ω, s.indicator (fun ω ↦ ‖f ω‖ₑ) ω ∂μ :=
      lintegral_add_left (measurable_const.mul (measurable_one.indicator hA)) _
    _ = ENNReal.ofReal a₀ * μ A + ∫⁻ ω in s, ‖f ω‖ₑ ∂μ := by
      rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA,
        lintegral_indicator hs]

private theorem lintegral_enorm_le_ofReal_add_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (a₀ : ℝ) :
    ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ENNReal.ofReal a₀ + ∫⁻ ω in {ω | a₀ < |f ω|}, ‖f ω‖ₑ ∂μ := by
  simpa using setLIntegral_enorm_le_ofReal_mul_add_tail (μ := μ) hf MeasurableSet.univ a₀

/-! ### Chandra uniform integrability criterion -/

/-- Chandra's uniform integrability criterion in `ℝ≥0∞` Lebesgue integral form: a $d$-dimensional
array of measurable real-valued random variables is uniformly integrable in the Cesàro sense if
and only if its Cesàro first moments are uniformly bounded and its Cesàro tail integrals are
uniformly absolutely continuous. -/
theorem theorem31 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    CesaroUniformIntegrable X μ ↔
      (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) < ⊤ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ A : Lattice d → Set Ω, (∀ n, MeasurableSet (A n)) →
          (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) < δ →
          (⨆ n : Lattice d,
            (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) < ε := by
  constructor
  · intro hCUI
    obtain ⟨a₁, _, ha₁⟩ := cesaroUniformIntegrable_iff_forall_pos_lt.mp hCUI 1 zero_lt_one
    have hK_le :
        (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) ≤
          ENNReal.ofReal a₁ + 1 := by
      refine iSup_le fun n ↦ ?_
      calc
        (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ
            ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
                ∑ i ∈ latticeIic n,
                  (ENNReal.ofReal a₁ + ∫⁻ ω in {ω | a₁ < |X i ω|}, ‖X i ω‖ₑ ∂μ) :=
          cesaro_avg_le_ennreal n _ _ fun i _ ↦ lintegral_enorm_le_ofReal_add_tail (hX i) a₁
        _ = ENNReal.ofReal a₁ + cesaroTailAvg X μ a₁ n := by
          rw [Finset.sum_add_distrib, mul_add, cesaro_avg_const_ennreal, cesaroTailAvg_def]
        _ ≤ ENNReal.ofReal a₁ + 1 := add_le_add_right (ha₁ n).le _
    have hK_top :
        (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) < ⊤ :=
      hK_le.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
    refine ⟨hK_top, fun ε hε ↦ ?_⟩
    by_cases hε_top : ε = ⊤
    · subst hε_top
      refine ⟨1, zero_lt_one, fun A _ _ ↦ ?_⟩
      have hsub :
          (⨆ n : Lattice d,
            (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) ≤
            ⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ :=
        iSup_mono fun n ↦ cesaro_avg_le_ennreal n _ _ fun i _ ↦ setLIntegral_le_lintegral (A i) _
      exact hsub.trans_lt hK_top
    · have hε₂_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
      have hε₂_top : ε / 2 < ⊤ := ENNReal.div_lt_top hε_top (by norm_num)
      obtain ⟨a₀, ha₀_pos, ha₀⟩ :=
        cesaroUniformIntegrable_iff_forall_pos_lt.mp hCUI (ε / 2) hε₂_pos
      have ha₀_e_pos : 0 < ENNReal.ofReal a₀ := ENNReal.ofReal_pos.mpr ha₀_pos
      refine ⟨(ε / 2) / ENNReal.ofReal a₀,
        ENNReal.div_pos hε₂_pos.ne' ENNReal.ofReal_ne_top, fun A hA hA_sup ↦ ?_⟩
      have hle :
          (⨆ n : Lattice d,
            (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) ≤
            ENNReal.ofReal a₀ *
              (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) +
            (ε / 2) := by
        refine iSup_le fun n ↦ ?_
        calc
          (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ
              ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
                  ∑ i ∈ latticeIic n,
                    (ENNReal.ofReal a₀ * μ (A i) +
                      ∫⁻ ω in {ω | a₀ < |X i ω|}, ‖X i ω‖ₑ ∂μ) :=
            cesaro_avg_le_ennreal n _ _ fun i _ ↦
              setLIntegral_enorm_le_ofReal_mul_add_tail (hX i) (hA i) a₀
          _ = ENNReal.ofReal a₀ *
                ((latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) +
                cesaroTailAvg X μ a₀ n := by
            rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, cesaroTailAvg_def]
            ring
          _ ≤ ENNReal.ofReal a₀ *
                (⨆ m : Lattice d, (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i)) +
                (ε / 2) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (le_iSup (fun m : Lattice d ↦
                  (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i)) n)
                zero_le)
              (ha₀ n).le
      have hmul_lt :
          ENNReal.ofReal a₀ *
            (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) <
            ε / 2 := by
        calc
          ENNReal.ofReal a₀ *
              (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i))
              < ENNReal.ofReal a₀ * ((ε / 2) / ENNReal.ofReal a₀) :=
            ENNReal.mul_lt_mul_right ha₀_e_pos.ne' ENNReal.ofReal_ne_top hA_sup
          _ = ε / 2 := ENNReal.mul_div_cancel ha₀_e_pos.ne' ENNReal.ofReal_ne_top
      calc
        (⨆ n : Lattice d,
          (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ)
            ≤ ENNReal.ofReal a₀ *
                (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) +
                (ε / 2) := hle
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_right hε₂_top.ne hmul_lt
        _ = ε := ENNReal.add_halves ε
  · rintro ⟨hK_top, hAC⟩
    rw [cesaroUniformIntegrable_iff_forall_pos_lt]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hAC ε hε
    let K : ℝ≥0∞ :=
      ⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ
    let M : ℝ≥0∞ := K + 1
    have hM_top : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hK_top, ENNReal.one_lt_top⟩
    have hK_lt_M : K < M := ENNReal.lt_add_right hK_top.ne one_ne_zero
    let δ' : ℝ≥0∞ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
    have hδ'_top : δ' < ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top
    have hratio_top : M / δ' < ⊤ := ENNReal.div_lt_top hM_top.ne hδ'_pos.ne'
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hratio_top.ne
    let a : ℝ := (N : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    refine ⟨a, ha_pos, fun n ↦ ?_⟩
    let A : Lattice d → Set Ω := fun i ↦ {ω | a < |X i ω|}
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦ measurableSet_lt measurable_const (hX i).norm
    have hM_pos : 0 < M := zero_lt_one.trans_le le_add_self
    have hinv_pos : 0 < δ' / M := ENNReal.div_pos hδ'_pos.ne' hM_top.ne
    have hinv_top : δ' / M < ⊤ := ENNReal.div_lt_top hδ'_top.ne hM_pos.ne'
    have hA_meas_le : ∀ i, μ (A i) ≤ (δ' / M) * ∫⁻ ω, ‖X i ω‖ₑ ∂μ := by
      intro i
      have hmarkov : (M / δ') * μ (A i) ≤ ∫⁻ ω, ‖X i ω‖ₑ ∂μ := by
        have hsub : A i ⊆ {ω | M / δ' ≤ ‖X i ω‖ₑ} := by
          intro ω hω
          have ha_lt : (N : ℝ) < |X i ω| := by linarith [show a < |X i ω| from hω]
          have hN_le : (N : ℝ≥0∞) ≤ ‖X i ω‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal ha_lt.le
          exact hN.le.trans hN_le
        calc
          (M / δ') * μ (A i) ≤ (M / δ') * μ {ω | M / δ' ≤ ‖X i ω‖ₑ} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
          _ ≤ ∫⁻ ω, ‖X i ω‖ₑ ∂μ := mul_meas_ge_le_lintegral₀ (hX i).eNorm.aemeasurable _
      calc
        μ (A i) = (δ' / M) * ((M / δ') * μ (A i)) := by
          rw [← mul_assoc]
          have hmul_one : (δ' / M) * (M / δ') = 1 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            calc
              δ' * M⁻¹ * (M * δ'⁻¹) = (δ' * δ'⁻¹) * (M⁻¹ * M) := by ring
              _ = 1 * 1 := by
                rw [ENNReal.mul_inv_cancel hδ'_pos.ne' hδ'_top.ne,
                  ENNReal.inv_mul_cancel hM_pos.ne' hM_top.ne]
              _ = 1 := one_mul 1
          rw [hmul_one, one_mul]
        _ ≤ (δ' / M) * ∫⁻ ω, ‖X i ω‖ₑ ∂μ := mul_le_mul_of_nonneg_left hmarkov zero_le
    have hA_sup_lt :
        (⨆ m : Lattice d, (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i)) < δ := by
      have hle_K :
          (⨆ m : Lattice d, (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i)) ≤
            (δ' / M) * K := by
        refine iSup_le fun m ↦ ?_
        calc
          (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i)
              ≤ (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, ((δ' / M) * ∫⁻ ω, ‖X i ω‖ₑ ∂μ) :=
            cesaro_avg_le_ennreal m _ _ fun i _ ↦ hA_meas_le i
          _ = (δ' / M) * ((latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) := by
            rw [← Finset.mul_sum]
            ring
          _ ≤ (δ' / M) * K :=
            mul_le_mul_of_nonneg_left
              (le_iSup (fun r : Lattice d ↦
                (latticeNorm r : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic r, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) m)
              zero_le
      calc
        (⨆ m : Lattice d, (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, μ (A i))
            ≤ (δ' / M) * K := hle_K
        _ < (δ' / M) * M := ENNReal.mul_lt_mul_right hinv_pos.ne' hinv_top.ne hK_lt_M
        _ = δ' := ENNReal.div_mul_cancel hM_pos.ne' hM_top.ne
        _ ≤ δ := min_le_left δ 1
    have hA_int_lt := hδ A hA hA_sup_lt
    rw [cesaroTailAvg_def]
    exact (le_iSup (fun m : Lattice d ↦
      (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) n).trans_lt
      hA_int_lt

/-- Chandra's uniform integrability criterion in `ℝ≥0∞` Lebesgue integral form for
`AEStronglyMeasurable` arrays of random variables. -/
theorem theorem31_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) :
    CesaroUniformIntegrable X μ ↔
      (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖X i ω‖ₑ ∂μ) < ⊤ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ A : Lattice d → Set Ω, (∀ n, MeasurableSet (A n)) →
          (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) < δ →
          (⨆ n : Lattice d,
            (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) < ε := by
  let Y : Lattice d → Ω → ℝ := fun n ↦ (hX n).mk (X n)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ (hX n).stronglyMeasurable_mk.measurable
  have hXY : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hX n).ae_eq_mk
  have hint_eq : ∀ i, (∫⁻ ω, ‖X i ω‖ₑ ∂μ) = ∫⁻ ω, ‖Y i ω‖ₑ ∂μ := fun i ↦
    lintegral_congr_ae ((hXY i).mono fun ω hω ↦ by simp [hω])
  have hset_eq : ∀ (A : Lattice d → Set Ω) (i : Lattice d),
      (∫⁻ ω in A i, ‖X i ω‖ₑ ∂μ) = ∫⁻ ω in A i, ‖Y i ω‖ₑ ∂μ := fun A i ↦
    lintegral_congr_ae (ae_restrict_of_ae ((hXY i).mono fun ω hω ↦ by simp [hω]))
  rw [cesaroUniformIntegrable_congr_ae hXY]
  simp_rw [hint_eq, hset_eq]
  exact theorem31 hY

private theorem setIntegral_abs_le_mul_add_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f μ) {A : Set Ω} (hA : MeasurableSet A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) :
    ∫ ω in A, |f ω| ∂μ ≤
      a₀ * μ.real A +
        ∫ ω, |f ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |f ω| ∂μ := by
  have hpt : ∀ ω,
      A.indicator (fun ω ↦ |f ω|) ω ≤
        a₀ * A.indicator (1 : Ω → ℝ) ω +
          |f ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |f ω| := by
    intro ω
    by_cases hωA : ω ∈ A
    · by_cases hωa : a₀ < |f ω|
      · have hi : |f ω| ∈ Set.Ioi a₀ := hωa
        simp only [Set.indicator_of_mem hωA, Pi.one_apply, mul_one, Set.indicator_of_mem hi]
        exact le_add_of_nonneg_left ha₀
      · have hi : |f ω| ∉ Set.Ioi a₀ := hωa
        simp only [Set.indicator_of_mem hωA, Pi.one_apply, mul_one,
          Set.indicator_of_notMem hi, mul_zero, add_zero]
        exact le_of_not_gt hωa
    · simp only [Set.indicator_of_notMem hωA, mul_zero, zero_add]
      exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint_A : Integrable (A.indicator (fun ω ↦ |f ω|)) μ :=
    integrable_indicator_of_measurable hf_int.abs hA
  have hint_ind : Integrable (fun ω ↦ a₀ * A.indicator (1 : Ω → ℝ) ω) μ :=
    (integrable_indicator_of_measurable (integrable_const 1) hA).const_mul a₀
  have hint_tail := integrable_abs_mul_indicator_Ioi hf_meas hf_int a₀
  calc
    ∫ ω in A, |f ω| ∂μ = ∫ ω, A.indicator (fun ω ↦ |f ω|) ω ∂μ := (integral_indicator hA).symm
    _ ≤ ∫ ω, (a₀ * A.indicator (1 : Ω → ℝ) ω +
          |f ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |f ω|) ∂μ :=
      integral_mono hint_A (hint_ind.add hint_tail) hpt
    _ = (∫ ω, a₀ * A.indicator (1 : Ω → ℝ) ω ∂μ) +
          ∫ ω, |f ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |f ω| ∂μ :=
      integral_add hint_ind hint_tail
    _ = a₀ * μ.real A + ∫ ω, |f ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |f ω| ∂μ := by
      rw [integral_const_mul, integral_indicator_one hA]

/-- Chandra's uniform integrability criterion in real Bochner integral form: a $d$-dimensional
array of measurable real-valued random variables is uniformly integrable in the Cesàro sense if
and only if each variable is integrable, its Cesàro first moments are uniformly bounded above,
and its Cesàro tail integrals are uniformly absolutely continuous. -/
theorem theorem31_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    CesaroUniformIntegrable X μ ↔
      ((∀ n, Integrable (X n) μ) ∧
        BddAbove (Set.range fun n : Lattice d ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, |X i ω| ∂μ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Lattice d → Set Ω, (∀ n, MeasurableSet (A n)) →
          (∃ M < δ, ∀ n,
            (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, μ.real (A i) ≤ M) →
          (∃ L < ε, ∀ n,
            (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω in A i, |X i ω| ∂μ ≤ L) := by
  constructor
  · intro hCUI
    have hint : ∀ n, Integrable (X n) μ :=
      CesaroUniformIntegrable.integrable (fun n ↦ (hX n).aestronglyMeasurable) hCUI
    have hreal := (cesaroUniformIntegrable_iff_real
      (fun n ↦ (hX n).aestronglyMeasurable) hint).mp hCUI
    refine ⟨⟨hint, ?_⟩, ?_⟩
    · obtain ⟨a₀, ha₀_pos, ha₀⟩ := hreal 1 zero_lt_one
      refine ⟨a₀ + 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hterm : ∀ i ∈ latticeIic n,
          ∫ ω, |X i ω| ∂μ ≤
            a₀ + ∫ ω, |X i ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |X i ω| ∂μ := by
        intro i _
        simpa [probReal_univ] using
          setIntegral_abs_le_mul_add_tail (hX i) (hint i) MeasurableSet.univ ha₀_pos.le
      calc
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, |X i ω| ∂μ
            ≤ (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n,
                (a₀ + ∫ ω, |X i ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |X i ω| ∂μ) :=
          cesaro_avg_le_real n _ _ hterm
        _ = a₀ + (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n,
              ∫ ω, |X i ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |X i ω| ∂μ := by
          rw [Finset.sum_add_distrib, mul_add, cesaro_avg_const_real]
        _ ≤ a₀ + 1 := add_le_add_right (ha₀ n).le a₀
    · intro ε hε
      obtain ⟨a₀, ha₀_pos, ha₀⟩ := hreal (ε / 2) (half_pos hε)
      refine ⟨ε / (2 * a₀), by positivity, fun A hA ⟨M, hM_lt, hM⟩ ↦ ?_⟩
      refine ⟨a₀ * M + ε / 2, ?_, fun n ↦ ?_⟩
      · have hmul_lt : a₀ * M < a₀ * (ε / (2 * a₀)) := mul_lt_mul_of_pos_left hM_lt ha₀_pos
        have hmul_eq : a₀ * (ε / (2 * a₀)) = ε / 2 := by field_simp [ha₀_pos.ne']
        linarith
      · calc
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω in A i, |X i ω| ∂μ
              ≤ (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n,
                  (a₀ * μ.real (A i) +
                    ∫ ω, |X i ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |X i ω| ∂μ) :=
            cesaro_avg_le_real n _ _ fun i _ ↦
              setIntegral_abs_le_mul_add_tail (hX i) (hint i) (hA i) ha₀_pos.le
          _ = a₀ * ((latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, μ.real (A i)) +
                (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n,
                  ∫ ω, |X i ω| * Set.indicator (Set.Ioi a₀) (1 : ℝ → ℝ) |X i ω| ∂μ := by
            rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
            ring
          _ ≤ a₀ * M + ε / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hM n) ha₀_pos.le) (ha₀ n).le
  · rintro ⟨⟨hint, hBdd⟩, hAC⟩
    rw [cesaroUniformIntegrable_iff_real (fun n ↦ (hX n).aestronglyMeasurable) hint]
    let f : Lattice d → ℝ := fun n ↦
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, |X i ω| ∂μ
    let K : ℝ := sSup (Set.range f)
    have hf_le_K : ∀ n, f n ≤ K := fun n ↦ le_csSup hBdd ⟨n, rfl⟩
    let M₀ : ℝ := max K 0 + 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hK_lt_M₀ : K < M₀ := (le_max_left K 0).trans_lt (lt_add_one _)
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hAC ε hε
    let δ' : ℝ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
    let a : ℝ := M₀ / δ'
    have ha_pos : 0 < a := div_pos hM₀_pos hδ'_pos
    refine ⟨a, ha_pos, fun n ↦ ?_⟩
    let A : Lattice d → Set Ω := fun i ↦ {ω | a < |X i ω|}
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦ measurableSet_lt measurable_const (hX i).norm
    have hA_meas_le : ∀ i, μ.real (A i) ≤ (δ' / M₀) * ∫ ω, |X i ω| ∂μ := by
      intro i
      have hmarkov : a * μ.real (A i) ≤ ∫ ω, |X i ω| ∂μ := by
        have hsub : A i ⊆ {ω | a ≤ |X i ω|} := fun ω (hω : a < |X i ω|) ↦ le_of_lt hω
        calc
          a * μ.real (A i) ≤ a * μ.real {ω | a ≤ |X i ω|} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha_pos.le
          _ ≤ ∫ ω, |X i ω| ∂μ :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ abs_nonneg _) (hint i).abs a
      calc
        μ.real (A i) = (δ' / M₀) * (a * μ.real (A i)) := by
          dsimp [a]
          field_simp [hM₀_pos.ne', hδ'_pos.ne']
        _ ≤ (δ' / M₀) * ∫ ω, |X i ω| ∂μ :=
          mul_le_mul_of_nonneg_left hmarkov (div_nonneg hδ'_pos.le hM₀_pos.le)
    have hM_lt : (δ' / M₀) * K < δ := by
      calc
        (δ' / M₀) * K < (δ' / M₀) * M₀ :=
          mul_lt_mul_of_pos_left hK_lt_M₀ (div_pos hδ'_pos hM₀_pos)
        _ = δ' := by field_simp [hM₀_pos.ne']
        _ ≤ δ := min_le_left δ 1
    have hM_bound : ∀ m, (latticeNorm m : ℝ)⁻¹ * ∑ i ∈ latticeIic m, μ.real (A i) ≤
        (δ' / M₀) * K := by
      intro m
      calc
        (latticeNorm m : ℝ)⁻¹ * ∑ i ∈ latticeIic m, μ.real (A i)
            ≤ (latticeNorm m : ℝ)⁻¹ * ∑ i ∈ latticeIic m, ((δ' / M₀) * ∫ ω, |X i ω| ∂μ) :=
          cesaro_avg_le_real m _ _ fun i _ ↦ hA_meas_le i
        _ = (δ' / M₀) * f m := by
          dsimp [f]
          rw [← Finset.mul_sum]
          ring
        _ ≤ (δ' / M₀) * K :=
          mul_le_mul_of_nonneg_left (hf_le_K m) (div_nonneg hδ'_pos.le hM₀_pos.le)
    obtain ⟨L, hL_lt, hL⟩ := hδ A hA ⟨(δ' / M₀) * K, hM_lt, hM_bound⟩
    have hterm_eq : ∀ i,
        ∫ ω, |X i ω| * Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |X i ω| ∂μ =
          ∫ ω in A i, |X i ω| ∂μ := by
      intro i
      have heq : (fun ω ↦ |X i ω| * Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |X i ω|) =
          (A i).indicator (fun ω ↦ |X i ω|) :=
        funext (abs_mul_indicator_Ioi_eq (X i))
      rw [heq, integral_indicator (hA i)]
    simp_rw [hterm_eq]
    exact (hL n).trans_lt hL_lt

/-- Chandra's uniform integrability criterion in real Bochner integral form for
`AEStronglyMeasurable` arrays of random variables. -/
theorem theorem31_real_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) :
    CesaroUniformIntegrable X μ ↔
      ((∀ n, Integrable (X n) μ) ∧
        BddAbove (Set.range fun n : Lattice d ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, |X i ω| ∂μ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Lattice d → Set Ω, (∀ n, MeasurableSet (A n)) →
          (∃ M < δ, ∀ n,
            (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, μ.real (A i) ≤ M) →
          (∃ L < ε, ∀ n,
            (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω in A i, |X i ω| ∂μ ≤ L) := by
  let Y : Lattice d → Ω → ℝ := fun n ↦ (hX n).mk (X n)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ (hX n).stronglyMeasurable_mk.measurable
  have hXY : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hX n).ae_eq_mk
  have hint_iff : (∀ n, Integrable (X n) μ) ↔ (∀ n, Integrable (Y n) μ) :=
    forall_congr' fun n ↦ integrable_congr (hXY n)
  have hint_eq : ∀ i, (∫ ω, |X i ω| ∂μ) = ∫ ω, |Y i ω| ∂μ := fun i ↦
    integral_congr_ae ((hXY i).mono fun ω hω ↦ by simp [hω])
  have hset_eq : ∀ (A : Lattice d → Set Ω) (i : Lattice d),
      (∫ ω in A i, |X i ω| ∂μ) = ∫ ω in A i, |Y i ω| ∂μ := fun A i ↦
    integral_congr_ae (ae_restrict_of_ae ((hXY i).mono fun ω hω ↦ by simp [hω]))
  rw [cesaroUniformIntegrable_congr_ae hXY, hint_iff]
  simp_rw [hint_eq, hset_eq]
  exact theorem31_real hY

/-! ### De La Vallée Poussin criterion -/

/-- Sufficient De La Vallée Poussin criterion for Cesàro uniform integrability in `ℝ≥0∞`
Lebesgue integral form: if $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies
$\varphi(t)/t \to \infty$ as $t \to \infty$ and uniform boundedness of Cesàro
$\mathrm{ofReal}(\varphi(|X_{\mathbf{i}}|))$-expectations, then the array is uniformly
integrable in the Cesàro sense. -/
theorem theorem32_i_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (φ : ℝ → ℝ)
    (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_bdd :
      (⨆ n : Lattice d,
        (latticeNorm n : ℝ≥0∞)⁻¹ *
          ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) < ⊤) :
    CesaroUniformIntegrable X μ := by
  rw [cesaroUniformIntegrable_iff_forall_pos_lt]
  let K : ℝ≥0∞ :=
    ⨆ n : Lattice d,
      (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ
  let M : ℝ≥0∞ := K + 1
  have hM_pos : 0 < M := zero_lt_one.trans_le le_add_self
  have hM_top : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hφ_bdd, ENNReal.one_lt_top⟩
  have hK_lt_M : K < M := ENNReal.lt_add_right hφ_bdd.ne one_ne_zero
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_top : δ < ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top
  have hratio_top : M / δ < ⊤ := ENNReal.div_lt_top hM_top.ne hδ_pos.ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hratio_top.ne
  let C : ℝ := (N : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  have hC_e_pos : 0 < ENNReal.ofReal C := ENNReal.ofReal_pos.mpr hC_pos
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hφ_top.eventually_ge_atTop C)
  let a : ℝ := max A 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  refine ⟨a, ha_pos, fun n ↦ ?_⟩
  have hterm : ∀ i ∈ latticeIic n,
      ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ ≤
        (ENNReal.ofReal C)⁻¹ * ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ := by
    intro i _
    let s : Set Ω := {ω | a < |X i ω|}
    have hs : MeasurableSet s := measurableSet_lt measurable_const (hX i).norm
    have hpt : ∀ ω,
        s.indicator (fun ω ↦ ENNReal.ofReal C * ‖X i ω‖ₑ) ω ≤ ENNReal.ofReal (φ |X i ω|) := by
      intro ω
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul hC_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hX_pos : 0 < |X i ω| := ha_pos.trans hω
        have hX_ge : A ≤ |X i ω| := (le_max_left A 1).trans (le_of_lt hω)
        have hdiv : C ≤ φ |X i ω| / |X i ω| := hA |X i ω| hX_ge
        exact (le_div_iff₀ hX_pos).mp hdiv
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    have hmul_le :
        ENNReal.ofReal C * ∫⁻ ω in s, ‖X i ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ := by
      calc
        ENNReal.ofReal C * ∫⁻ ω in s, ‖X i ω‖ₑ ∂μ
            = ENNReal.ofReal C * ∫⁻ ω, s.indicator (fun ω ↦ ‖X i ω‖ₑ) ω ∂μ := by
          rw [lintegral_indicator hs]
        _ = ∫⁻ ω, ENNReal.ofReal C * s.indicator (fun ω ↦ ‖X i ω‖ₑ) ω ∂μ :=
          (lintegral_const_mul _ ((hX i).eNorm.indicator hs)).symm
        _ = ∫⁻ ω, s.indicator (fun ω ↦ ENNReal.ofReal C * ‖X i ω‖ₑ) ω ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ s <;> simp [hω]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ := lintegral_mono hpt
    calc
      ∫⁻ ω in s, ‖X i ω‖ₑ ∂μ
          = (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * ∫⁻ ω in s, ‖X i ω‖ₑ ∂μ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hC_e_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal C)⁻¹ * ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ :=
        mul_le_mul_of_nonneg_left hmul_le zero_le
  have hinv_le : (ENNReal.ofReal C)⁻¹ ≤ δ / M := by
    have hM_le : M / δ ≤ ENNReal.ofReal C := by
      have hN_le : (N : ℝ≥0∞) ≤ ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact hN.le.trans hN_le
    rw [div_eq_mul_inv]
    calc
      (ENNReal.ofReal C)⁻¹ ≤ (M / δ)⁻¹ := ENNReal.inv_le_inv.mpr hM_le
      _ = δ * M⁻¹ := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hM_pos.ne') (Or.inl hM_top.ne), inv_inv,
          mul_comm]
  have hinv_pos : 0 < δ / M := ENNReal.div_pos hδ_pos.ne' hM_top.ne
  have hinv_top : δ / M < ⊤ := ENNReal.div_lt_top hδ_top.ne hM_pos.ne'
  rw [cesaroTailAvg_def]
  calc
    (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ
        ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
            ∑ i ∈ latticeIic n, ((ENNReal.ofReal C)⁻¹ * ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) :=
      cesaro_avg_le_ennreal n _ _ hterm
    _ = (ENNReal.ofReal C)⁻¹ *
          ((latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (δ / M) * K :=
      mul_le_mul hinv_le
        (le_iSup (fun m : Lattice d ↦
          (latticeNorm m : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic m, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) n)
        zero_le zero_le
    _ < (δ / M) * M := ENNReal.mul_lt_mul_right hinv_pos.ne' hinv_top.ne hK_lt_M
    _ = δ := ENNReal.div_mul_cancel hM_pos.ne' hM_top.ne
    _ ≤ ε := min_le_left ε 1

/-- Sufficient De La Vallée Poussin criterion for Cesàro uniform integrability in `ℝ≥0∞`
Lebesgue integral form for `AEStronglyMeasurable` arrays of random variables, assuming
$\varphi(t)/t \to \infty$ as $t \to \infty$ and uniform boundedness of Cesàro
$\mathrm{ofReal}(\varphi(|X_{\mathbf{i}}|))$-expectations. -/
theorem theorem32_i_lintegral_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (φ : ℝ → ℝ)
    (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_bdd :
      (⨆ n : Lattice d,
        (latticeNorm n : ℝ≥0∞)⁻¹ *
          ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) < ⊤) :
    CesaroUniformIntegrable X μ := by
  let Y : Lattice d → Ω → ℝ := fun n ↦ (hX n).mk (X n)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ (hX n).stronglyMeasurable_mk.measurable
  have hXY : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hX n).ae_eq_mk
  have hint_eq : ∀ i,
      (∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) = ∫⁻ ω, ENNReal.ofReal (φ |Y i ω|) ∂μ := fun i ↦
    lintegral_congr_ae ((hXY i).mono fun ω hω ↦ by simp [hω])
  rw [cesaroUniformIntegrable_congr_ae hXY]
  simp_rw [hint_eq] at hφ_bdd
  exact theorem32_i_lintegral hY φ hφ_top hφ_bdd

/-- Sufficient De La Vallée Poussin criterion for Cesàro uniform integrability in Bochner
expectation form: if a test function $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies
$\varphi(t) \ge 0$ for $t \ge 0$, $\varphi(t)/t \to \infty$ as $t \to \infty$, integrability
of $\varphi(|X_{\mathbf{i}}|)$ for each $\mathbf{i}$, and uniform boundedness of Cesàro
expectations $\mathbb{E}[\varphi(|X_{\mathbf{i}}|)]$, then the array is uniformly integrable in
the Cesàro sense. -/
theorem theorem32_i {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (φ : ℝ → ℝ)
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ)
    (hφ_bdd :
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ)) :
    CesaroUniformIntegrable X μ := by
  obtain ⟨K, hK⟩ := hφ_bdd
  have h_le :
      (⨆ n : Lattice d,
        (latticeNorm n : ℝ≥0∞)⁻¹ *
          ∑ i ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ) ≤
        ENNReal.ofReal K := by
    refine iSup_le fun n ↦ ?_
    have hterm : ∀ i,
        ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ = ENNReal.ofReal (∫ ω, φ |X i ω| ∂μ) := fun i ↦
      (ofReal_integral_eq_lintegral_ofReal (hφ_int i)
        (ae_of_all μ fun ω ↦ hφ_nonneg _ (abs_nonneg _))).symm
    have hsum_nonneg : ∀ i ∈ latticeIic n, 0 ≤ ∫ ω, φ |X i ω| ∂μ := fun i _ ↦
      integral_nonneg fun ω ↦ hφ_nonneg _ (abs_nonneg _)
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
      ← ENNReal.ofReal_natCast (latticeNorm n),
      ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (latticeNorm_pos n)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hK ⟨n, rfl⟩)
  exact theorem32_i_lintegral hX φ hφ_top (h_le.trans_lt ENNReal.ofReal_lt_top)

/-- Sufficient De La Vallée Poussin criterion for Cesàro uniform integrability in Bochner
expectation form for `AEStronglyMeasurable` arrays of random variables. -/
theorem theorem32_i_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (φ : ℝ → ℝ)
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ)
    (hφ_bdd :
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ)) :
    CesaroUniformIntegrable X μ := by
  let Y : Lattice d → Ω → ℝ := fun n ↦ (hX n).mk (X n)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ (hX n).stronglyMeasurable_mk.measurable
  have hXY : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hX n).ae_eq_mk
  have hφXY : ∀ n, (fun ω ↦ φ |X n ω|) =ᵐ[μ] (fun ω ↦ φ |Y n ω|) := fun n ↦
    (hXY n).mono fun ω hω ↦ by simp [hω]
  have hint_Y : ∀ n, Integrable (fun ω ↦ φ |Y n ω|) μ := fun n ↦
    (integrable_congr (hφXY n)).mp (hφ_int n)
  have hint_eq : ∀ i, (∫ ω, φ |X i ω| ∂μ) = ∫ ω, φ |Y i ω| ∂μ := fun i ↦
    integral_congr_ae (hφXY i)
  rw [cesaroUniformIntegrable_congr_ae hXY]
  simp_rw [hint_eq] at hφ_bdd
  exact theorem32_i hY φ hφ_nonneg hφ_top hint_Y hφ_bdd

private theorem deLaVallee_shift_of_bddBelow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    {φ : ℝ → ℝ} (c : ℝ) (hc : ∀ t ≥ 0, c ≤ φ t)
    (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ)
    (hφ_bdd :
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ)) :
    (∀ t ≥ 0, 0 ≤ φ t - c) ∧
    Tendsto (fun t ↦ (φ t - c) / t) atTop atTop ∧
    (∀ n, Integrable (fun ω ↦ φ |X n ω| - c) μ) ∧
    BddAbove (Set.range fun n : Lattice d ↦
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| - c ∂μ) := by
  obtain ⟨K, hK⟩ := hφ_bdd
  refine ⟨fun t ht ↦ sub_nonneg.mpr (hc t ht), ?_, fun n ↦ (hφ_int n).sub (integrable_const c), ?_⟩
  · have hdiv : Tendsto (fun t : ℝ ↦ (-c) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_eq_add_neg, add_div] using hφ_top.atTop_add hdiv
  · refine ⟨K - c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hint_sub : ∀ i, ∫ ω, φ |X i ω| - c ∂μ = (∫ ω, φ |X i ω| ∂μ) - c := fun i ↦ by
      rw [integral_sub (hφ_int i) (integrable_const c), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    simp_rw [hint_sub]
    rw [Finset.sum_sub_distrib, mul_sub, cesaro_avg_const_real]
    exact sub_le_sub_right (hK ⟨n, rfl⟩) c

/-- Sufficient De La Vallée Poussin criterion on probability spaces for a test function
$\varphi : \mathbb{R} \to \mathbb{R}$ bounded below on $[0, \infty)$: if
$\exists c,\, \forall t \ge 0,\, c \le \varphi(t)$, $\varphi(t)/t \to \infty$ as $t \to \infty$,
$\varphi(|X_{\mathbf{i}}|)$ is integrable for each $\mathbf{i}$, and the Cesàro expectations
$\mathbb{E}[\varphi(|X_{\mathbf{i}}|)]$ are uniformly bounded above, then the array is uniformly
integrable in the Cesàro sense. -/
theorem theorem32_i_of_bddBelow {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (φ : ℝ → ℝ)
    (hφ_bddBelow : ∃ c : ℝ, ∀ t ≥ 0, c ≤ φ t)
    (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ)
    (hφ_bdd :
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ)) :
    CesaroUniformIntegrable X μ := by
  obtain ⟨c, hc⟩ := hφ_bddBelow
  obtain ⟨h1, h2, h3, h4⟩ := deLaVallee_shift_of_bddBelow c hc hφ_top hφ_int hφ_bdd
  exact theorem32_i hX (fun t ↦ φ t - c) h1 h2 h3 h4

/-- Sufficient De La Vallée Poussin criterion on probability spaces for a test function
$\varphi : \mathbb{R} \to \mathbb{R}$ bounded below on $[0, \infty)$ and
`AEStronglyMeasurable` arrays of random variables. -/
theorem theorem32_i_of_bddBelow_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (φ : ℝ → ℝ)
    (hφ_bddBelow : ∃ c : ℝ, ∀ t ≥ 0, c ≤ φ t)
    (hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ)
    (hφ_bdd :
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ)) :
    CesaroUniformIntegrable X μ := by
  obtain ⟨c, hc⟩ := hφ_bddBelow
  obtain ⟨h1, h2, h3, h4⟩ := deLaVallee_shift_of_bddBelow c hc hφ_top hφ_int hφ_bdd
  exact theorem32_i_of_aestronglyMeasurable hX (fun t ↦ φ t - c) h1 h2 h3 h4

private noncomputable def deLaValleePhi (u : ℕ → ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else (∑ i ∈ Finset.Icc 1 (Nat.floor t), (u i : ℝ)) +
    (t - (Nat.floor t : ℝ)) * (u (Nat.floor t + 1) : ℝ)

private theorem deLaValleePhi_zero (u : ℕ → ℕ) : deLaValleePhi u 0 = 0 := by
  simp [deLaValleePhi]

private theorem deLaValleePhi_nonneg (u : ℕ → ℕ) (t : ℝ) : 0 ≤ deLaValleePhi u t := by
  unfold deLaValleePhi
  split_ifs with ht
  · exact le_rfl
  · have ht_pos : 0 < t := lt_of_not_ge ht
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)) (Nat.cast_nonneg _))

private theorem measurable_deLaValleePhi (u : ℕ → ℕ) : Measurable (deLaValleePhi u) := by
  have h1 : Measurable (fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 (Nat.floor t), (u i : ℝ)) :=
    (measurable_of_countable fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, (u i : ℝ)).comp
      Nat.measurable_floor
  have h2 : Measurable (fun t : ℝ ↦ (t - (Nat.floor t : ℝ)) * (u (Nat.floor t + 1) : ℝ)) :=
    (measurable_id.sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp Nat.measurable_floor)).mul
      ((measurable_of_countable fun k : ℕ ↦ (u (k + 1) : ℝ)).comp Nat.measurable_floor)
  exact Measurable.ite measurableSet_Iic measurable_const (h1.add h2)

private theorem deLaValleePhi_of_pos {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t) :
    deLaValleePhi u t =
      (∑ i ∈ Finset.Icc 1 (Nat.floor t), (u i : ℝ)) +
        (t - (Nat.floor t : ℝ)) * (u (Nat.floor t + 1) : ℝ) := by
  unfold deLaValleePhi
  split_ifs with h
  · exact absurd ht (not_lt.mpr h)
  · rfl

private theorem deLaValleePhi_eq_on_unit (u : ℕ → ℕ) (m : ℕ) (t : ℝ) (ht_pos : 0 < t)
    (hm_le : (m : ℝ) ≤ t) (ht_le : t ≤ (m : ℝ) + 1) :
    deLaValleePhi u t =
      (∑ i ∈ Finset.Icc 1 m, (u i : ℝ)) + (t - (m : ℝ)) * (u (m + 1) : ℝ) := by
  rw [deLaValleePhi_of_pos ht_pos]
  by_cases ht_lt : t < (m : ℝ) + 1
  · have hfl : Nat.floor t = m := (Nat.floor_eq_iff ht_pos.le).mpr ⟨hm_le, by exact_mod_cast ht_lt⟩
    rw [hfl]
  · have ht_eq : t = ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [ht_eq, Nat.floor_natCast (m + 1), Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring

private theorem deLaValleePhi_div_mono_unit (u : ℕ → ℕ) (hu : Monotone u) (m : ℕ) (s t : ℝ)
    (hs_pos : 0 < s) (hm_le : (m : ℝ) ≤ s) (hst : s ≤ t) (ht_le : t ≤ (m : ℝ) + 1) :
    deLaValleePhi u s / s ≤ deLaValleePhi u t / t := by
  have ht_pos : 0 < t := hs_pos.trans_le hst
  let C : ℝ := ∑ i ∈ Finset.Icc 1 m, ((u (m + 1) : ℝ) - (u i : ℝ))
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i hi ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (hu (by have := (Finset.mem_Icc.mp hi).2; omega)))
  have hC_eq : C = (m : ℝ) * (u (m + 1) : ℝ) - ∑ i ∈ Finset.Icc 1 m, (u i : ℝ) := by
    dsimp [C]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hdiv_eq : ∀ x : ℝ, 0 < x → (m : ℝ) ≤ x → x ≤ (m : ℝ) + 1 →
      deLaValleePhi u x / x = (u (m + 1) : ℝ) - C / x := by
    intro x hx_pos hmx hx_le
    rw [deLaValleePhi_eq_on_unit u m x hx_pos hmx hx_le, hC_eq]
    field_simp [hx_pos.ne']
    ring
  rw [hdiv_eq s hs_pos hm_le (hst.trans ht_le), hdiv_eq t ht_pos (hm_le.trans hst) ht_le]
  exact sub_le_sub_left (div_le_div_of_nonneg_left hC_nonneg hs_pos hst) _

private theorem monotoneOn_Ioi_of_unit_intervals (g : ℝ → ℝ)
    (hunit : ∀ m : ℕ, ∀ s t : ℝ, 0 < s → (m : ℝ) ≤ s → s ≤ t → t ≤ (m : ℝ) + 1 → g s ≤ g t) :
    MonotoneOn g (Set.Ioi 0) := by
  have hstep : ∀ k m₁ : ℕ, ∀ s t : ℝ,
      0 < s → (m₁ : ℝ) ≤ s → s ≤ (m₁ : ℝ) + 1 →
      ((m₁ + k : ℕ) : ℝ) ≤ t → t ≤ ((m₁ + k : ℕ) : ℝ) + 1 →
      s ≤ t → g s ≤ g t := by
    intro k
    induction k with
    | zero =>
      intro m₁ s t hs hms hs1 hmt ht1 hst
      simp only [Nat.add_zero] at hmt ht1
      exact hunit m₁ s t hs hms hst ht1
    | succ k ih =>
      intro m₁ s t hs hms hs1 hmt ht1 hst
      let mid : ℝ := ((m₁ + k : ℕ) : ℝ) + 1
      have hmid_pos : 0 < mid := by positivity
      have hs_mid : s ≤ mid := by
        have hle : (m₁ : ℝ) + 1 ≤ ((m₁ + k : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : m₁ + 1 ≤ m₁ + k + 1)
        exact hs1.trans hle
      have hmid_eq : mid = ((m₁ + (k + 1) : ℕ) : ℝ) := by
        dsimp [mid]
        push_cast
        ring
      have h1 : g s ≤ g mid :=
        ih m₁ s mid hs hms hs1 (by simp [mid]) le_rfl hs_mid
      have h2 : g mid ≤ g t :=
        hunit (m₁ + (k + 1)) mid t hmid_pos hmid_eq.symm.le (hmid_eq ▸ hmt) ht1
      exact h1.trans h2
  intro s hs t ht hst
  have hs_pos : 0 < s := hs
  let m₁ : ℕ := Nat.floor s
  let m₂ : ℕ := Nat.floor t
  have hm_le : m₁ ≤ m₂ := Nat.floor_mono hst
  have hm_eq : m₁ + (m₂ - m₁) = m₂ := Nat.add_sub_of_le hm_le
  have ht_ge : ((m₁ + (m₂ - m₁) : ℕ) : ℝ) ≤ t := by
    rw [hm_eq]
    exact Nat.floor_le (hs_pos.trans_le hst).le
  have ht_le : t ≤ ((m₁ + (m₂ - m₁) : ℕ) : ℝ) + 1 := by
    rw [hm_eq]
    exact (Nat.lt_floor_add_one t).le
  exact hstep (m₂ - m₁) m₁ s t hs_pos (Nat.floor_le hs_pos.le) (Nat.lt_floor_add_one s).le
    ht_ge ht_le hst

private theorem deLaValleePhi_div_tendsto (u : ℕ → ℕ) (hu : Monotone u)
    (hu_top : Tendsto (fun m ↦ (u m : ℝ)) atTop atTop) :
    Tendsto (fun t ↦ deLaValleePhi u t / t) atTop atTop := by
  have hbound : ∀ᶠ t in atTop, (1 / 2 : ℝ) * (u (Nat.floor t / 2) : ℝ) ≤ deLaValleePhi u t / t := by
    refine Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by linarith
    let m : ℕ := Nat.floor t
    have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast ht)
    let k : ℕ := m / 2
    have hk1 : 1 ≤ k := by omega
    have hsum_ge : ((m + 1 - k : ℕ) : ℝ) * (u k : ℝ) ≤ deLaValleePhi u t := by
      have hsub : Finset.Icc k m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_left hk1
      have hterm_ge : ∑ _i ∈ Finset.Icc k m, (u k : ℝ) ≤ ∑ i ∈ Finset.Icc k m, (u i : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ Nat.cast_le.mpr (hu (Finset.mem_Icc.mp hi).1)
      have hsum_sub : ∑ i ∈ Finset.Icc k m, (u i : ℝ) ≤ ∑ i ∈ Finset.Icc 1 m, (u i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      have hphi_ge : ∑ i ∈ Finset.Icc 1 m, (u i : ℝ) ≤ deLaValleePhi u t := by
        rw [deLaValleePhi_of_pos ht_pos]
        exact le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)) (Nat.cast_nonneg _))
      have hcard : ∑ _i ∈ Finset.Icc k m, (u k : ℝ) = ((m + 1 - k : ℕ) : ℝ) * (u k : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      linarith
    have ht_le_twice : t ≤ 2 * ((m + 1 - k : ℕ) : ℝ) := by
      have hlt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have hnat : m + 1 ≤ 2 * (m + 1 - k) := by omega
      have hcast : (m : ℝ) + 1 ≤ 2 * ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hmul_le : (1 / 2 : ℝ) * t * (u k : ℝ) ≤ deLaValleePhi u t := by
      have h1 : (1 / 2 : ℝ) * t ≤ ((m + 1 - k : ℕ) : ℝ) := by linarith
      calc
        (1 / 2 : ℝ) * t * (u k : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) * (u k : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ deLaValleePhi u t := hsum_ge
    rw [le_div_iff₀ ht_pos]
    linarith
  have hcomp : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (u (Nat.floor t / 2) : ℝ)) atTop atTop := by
    have hdiv2 : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    exact Tendsto.const_mul_atTop (by norm_num)
      (hu_top.comp (hdiv2.comp tendsto_nat_floor_atTop))
  exact tendsto_atTop_mono' atTop hbound hcomp

private theorem ofReal_deLaValleePhi_le_tsum (u : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (deLaValleePhi u t) ≤
      ∑' i : ℕ, (u (i + 1) : ℝ≥0∞) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t := by
  let k : ℕ := Nat.floor t
  have hfin : deLaValleePhi u t ≤
      ∑ i ∈ Finset.range (k + 1), (u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [deLaValleePhi_zero]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · rw [deLaValleePhi_of_pos ht_pos, Finset.sum_range_succ]
      have hprefix : ∑ i ∈ Finset.range k,
          (u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t =
          ∑ i ∈ Finset.Icc 1 k, (u i : ℝ) := by
        have hcongr : ∑ i ∈ Finset.range k,
            (u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t =
            ∑ i ∈ Finset.range k, (u (i + 1) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : (i : ℝ) < t :=
            lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_range.mp hi)) (Nat.floor_le ht_pos.le)
          have hmem : t ∈ Set.Ioi (i : ℝ) := hik
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        rw [hcongr]
        induction k with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlast : (t - (k : ℝ)) * (u (k + 1) : ℝ) ≤
          (u (k + 1) : ℝ) * (Set.Ioi (k : ℝ)).indicator (1 : ℝ → ℝ) t := by
        by_cases hkt : (k : ℝ) = t
        · rw [hkt, sub_self, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · have hlt : (k : ℝ) < t := lt_of_le_of_ne (Nat.floor_le ht_pos.le) hkt
          have hmem : t ∈ Set.Ioi (k : ℝ) := hlt
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle1 : t - (k : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg (u (k + 1)))
      rw [hprefix]
      exact add_le_add_right hlast _
  have hterm_eq : ∀ i : ℕ,
      ENNReal.ofReal ((u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t) =
        (u (i + 1) : ℝ≥0∞) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t := by
    intro i
    by_cases hmem : t ∈ Set.Ioi (i : ℝ)
    · simp [hmem]
    · simp [hmem]
  calc
    ENNReal.ofReal (deLaValleePhi u t)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range (k + 1),
            (u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t) :=
      ENNReal.ofReal_le_ofReal hfin
    _ = ∑ i ∈ Finset.range (k + 1),
          ENNReal.ofReal ((u (i + 1) : ℝ) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ) t) :=
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    _ = ∑ i ∈ Finset.range (k + 1),
          (u (i + 1) : ℝ≥0∞) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t := by
      refine Finset.sum_congr rfl fun i _ ↦ hterm_eq i
    _ ≤ ∑' i : ℕ, (u (i + 1) : ℝ≥0∞) * (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t :=
      sum_le_tsum (Finset.range (k + 1))

private theorem tsum_u_indicator_le (N : ℕ → ℕ) (hN_pos : ∀ j, 1 ≤ N j)
    (hN_lt : ∀ j, j < N j) {t : ℝ} (ht : 0 ≤ t) :
    (∑' i : ℕ,
      (((Finset.range (i + 1)).filter (fun j ↦ N j < i + 1)).card : ℝ≥0∞) *
        (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t) ≤
      ∑' j : ℕ, ({x : ℝ | (N j : ℝ) ≤ x}).indicator ENNReal.ofReal t := by
  let g : ℕ → ℕ → ℝ≥0∞ := fun i j ↦
    if N j ≤ i then (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t else 0
  have hu_eq : ∀ i : ℕ,
      (((Finset.range (i + 1)).filter (fun j ↦ N j < i + 1)).card : ℝ≥0∞) *
        (Set.Ioi (i : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t =
        ∑' j : ℕ, g i j := by
    intro i
    have hsupp : ∀ j ∉ Finset.range (i + 1), g i j = 0 := by
      intro j hj
      have hj_ge : i + 1 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
      have hNj : ¬ (N j ≤ i) := by
        have := hN_lt j
        omega
      simp [g, hNj]
    rw [tsum_eq_sum hsupp]
    have hfilter : ((Finset.range (i + 1)).filter (fun j ↦ N j < i + 1)).card =
        ∑ j ∈ Finset.range (i + 1), if N j ≤ i then 1 else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : N j ≤ i
      · have h' : N j < i + 1 := by omega
        simp [h, h']
      · have h' : ¬ (N j < i + 1) := by omega
        simp [h, h']
    rw [hfilter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : N j ≤ i <;> simp [g, h]
  simp_rw [hu_eq]
  rw [tsum_comm]
  refine tsum_le_tsum fun j ↦ ?_
  by_cases hNt : (N j : ℝ) ≤ t
  · have hmem : t ∈ ({x : ℝ | (N j : ℝ) ≤ x} : Set ℝ) := hNt
    rw [Set.indicator_of_mem hmem]
    let k : ℕ := Nat.floor t
    have hsupp : ∀ i ∉ Finset.Icc (N j) k, g i j = 0 := by
      intro i hi
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hi_lt | hi_gt
      · simp [g, not_le_of_gt hi_lt]
      · have hti : t < (i : ℝ) := by
          have h1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi_gt
          push_cast at h2
          linarith
        have hnot : t ∉ Set.Ioi (i : ℝ) := not_lt.mpr hti.le
        simp [g, hnot]
    rw [tsum_eq_sum hsupp]
    have hle_one : ∀ i ∈ Finset.Icc (N j) k, g i j ≤ (1 : ℝ≥0∞) := by
      intro i _
      by_cases h : N j ≤ i
      · simp only [g, h, ↓reduceIte]
        by_cases hm : t ∈ Set.Ioi (i : ℝ) <;> simp [hm]
      · simp [g, h]
    calc
      ∑ i ∈ Finset.Icc (N j) k, g i j
          ≤ ∑ _i ∈ Finset.Icc (N j) k, (1 : ℝ≥0∞) := Finset.sum_le_sum hle_one
      _ = ((k + 1 - N j : ℕ) : ℝ≥0∞) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      _ ≤ (k : ℝ≥0∞) := by
        exact_mod_cast (by have := hN_pos j; omega : k + 1 - N j ≤ k)
      _ ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_natCast k]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le ht)
  · have hnot : t ∉ ({x : ℝ | (N j : ℝ) ≤ x} : Set ℝ) := hNt
    rw [Set.indicator_of_notMem hnot]
    have hzero : ∀ i : ℕ, g i j = 0 := by
      intro i
      by_cases h : N j ≤ i
      · have hti : t < (i : ℝ) := lt_of_lt_of_le (not_le.mp hNt) (Nat.cast_le.mpr h)
        have hm : t ∉ Set.Ioi (i : ℝ) := not_lt.mpr hti.le
        simp [g, h, hm]
      · simp [g, h]
    simp [hzero]

private theorem lintegral_indicator_ofReal_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    ∫⁻ ω, ({x : ℝ | c ≤ x}).indicator ENNReal.ofReal |f ω| ∂μ =
      ∫⁻ ω in {ω | c ≤ |f ω|}, ‖f ω‖ₑ ∂μ := by
  have heq : (fun ω ↦ ({x : ℝ | c ≤ x}).indicator ENNReal.ofReal |f ω|) =
      ({ω' : Ω | c ≤ |f ω'|} : Set Ω).indicator (fun ω' ↦ ‖f ω'‖ₑ) := by
    ext ω
    by_cases h : c ≤ |f ω|
    · have h1 : |f ω| ∈ ({x : ℝ | c ≤ x} : Set ℝ) := h
      have h2 : ω ∈ ({ω' : Ω | c ≤ |f ω'|} : Set Ω) := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Real.eNorm_eq_ofReal_abs]
    · have h1 : |f ω| ∉ ({x : ℝ | c ≤ x} : Set ℝ) := h
      have h2 : ω ∉ ({ω' : Ω | c ≤ |f ω'|} : Set Ω) := h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [heq]
  exact lintegral_indicator (measurableSet_le measurable_const hf.norm) (fun ω' ↦ ‖f ω'‖ₑ)

private def stepSeq (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (M 0 + 1) 1
  | j + 1 => max (M (j + 1) + 1) (stepSeq M j + 1)

private theorem stepSeq_pos (M : ℕ → ℕ) : ∀ j, 1 ≤ stepSeq M j
  | 0 => le_max_right _ _
  | _ + 1 => le_trans (by omega : 1 ≤ stepSeq M _ + 1) (le_max_right _ _)

private theorem stepSeq_strictMono (M : ℕ → ℕ) : StrictMono (stepSeq M) :=
  strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (stepSeq M j)) (le_max_right _ _)

private theorem stepSeq_gt_id (M : ℕ → ℕ) : ∀ j, j < stepSeq M j
  | 0 => stepSeq_pos M 0
  | _j + 1 => lt_of_lt_of_le (Nat.succ_lt_succ (stepSeq_gt_id M _)) (le_max_right _ _)

private theorem stepSeq_ge_succ (M : ℕ → ℕ) : ∀ j, M j + 1 ≤ stepSeq M j
  | 0 => le_max_left _ _
  | _ + 1 => le_max_left _ _

/-- Necessary De La Vallée Poussin criterion for Cesàro uniform integrability: for any
Cesàro uniformly integrable array of measurable random variables, there exists a measurable
function $\varphi$ with $\varphi(0) = 0$, $\varphi(t) \ge 0$ for $t \ge 0$, $\varphi(t)/t$
nondecreasing on $(0, \infty)$ and tending to $\infty$, and Cesàro expectations
$\mathbb{E}[\varphi(|X_{\mathbf{i}}|)]$ uniformly bounded by $1$. -/
theorem theorem32_ii {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hCUI : CesaroUniformIntegrable X μ) :
    ∃ φ : ℝ → ℝ,
      Measurable φ ∧
      φ 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ φ t) ∧
      MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
      Tendsto (fun t ↦ φ t / t) atTop atTop ∧
      (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) ∧
      (∀ n : Lattice d,
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ ≤ 1) := by
  have hchoose : ∀ j : ℕ, ∃ a : ℝ, 0 < a ∧
      ∀ n : Lattice d, cesaroTailAvg X μ a n < (2 : ℝ≥0∞)⁻¹ ^ (j + 1) :=
    fun j ↦ cesaroUniformIntegrable_iff_forall_pos_lt.mp hCUI ((2 : ℝ≥0∞)⁻¹ ^ (j + 1))
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _)
  choose a ha_pos ha_lt using hchoose
  choose M hM using fun j ↦ exists_nat_gt (a j)
  let N : ℕ → ℕ := stepSeq M
  have hN_pos : ∀ j, 1 ≤ N j := stepSeq_pos M
  have hN_strict : StrictMono N := stepSeq_strictMono M
  have hN_gt_id : ∀ j, j < N j := stepSeq_gt_id M
  have hN_ge_M : ∀ j, M j + 1 ≤ N j := stepSeq_ge_succ M
  have hN_tail : ∀ j (n : Lattice d),
      (latticeNorm n : ℝ≥0∞)⁻¹ *
        ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X i ω|}, ‖X i ω‖ₑ ∂μ ≤
        (2 : ℝ≥0∞)⁻¹ ^ (j + 1) := by
    intro j n
    have ha_lt_N : a j < (N j : ℝ) := by
      have h1 : a j < (M j : ℝ) := hM j
      have h2 : ((M j + 1 : ℕ) : ℝ) ≤ (N j : ℝ) := Nat.cast_le.mpr (hN_ge_M j)
      push_cast at h2
      linarith
    have hterm : ∀ i ∈ latticeIic n,
        ∫⁻ ω in {ω | (N j : ℝ) ≤ |X i ω|}, ‖X i ω‖ₑ ∂μ ≤
          ∫⁻ ω in {ω | a j < |X i ω|}, ‖X i ω‖ₑ ∂μ := fun i _ ↦
      lintegral_mono_set fun ω (hω : (N j : ℝ) ≤ |X i ω|) ↦ ha_lt_N.trans_le hω
    calc
      (latticeNorm n : ℝ≥0∞)⁻¹ *
          ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X i ω|}, ‖X i ω‖ₑ ∂μ
          ≤ cesaroTailAvg X μ (a j) n := by
        rw [cesaroTailAvg_def]
        exact cesaro_avg_le_ennreal n _ _ hterm
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (j + 1) := (ha_lt j n).le
  let u : ℕ → ℕ := fun m ↦ ((Finset.range m).filter (fun j ↦ N j < m)).card
  have hu_mono : Monotone u := by
    intro m₁ m₂ hm
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1.trans_le hm, hj.2.trans_le hm⟩
  have hu_top : Tendsto (fun m ↦ (u m : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨N K + 1, fun m hm ↦ ?_⟩
    have hm_lt : N K < m := hm
    have hsub : Finset.range K ⊆ (Finset.range m).filter (fun j ↦ N j < m) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hj_lt : j < m := (hN_gt_id j).trans ((hN_strict hjK).trans hm_lt)
      have hNj_lt : N j < m := (hN_strict hjK).trans hm_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hNj_lt⟩
    exact hK.trans (Nat.cast_le.mpr ((Finset.card_range K) ▸ Finset.card_le_card hsub))
  let φ : ℝ → ℝ := deLaValleePhi u
  have hφ_meas : Measurable φ := measurable_deLaValleePhi u
  have hφ0 : φ 0 = 0 := deLaValleePhi_zero u
  have hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t := fun t _ ↦ deLaValleePhi_nonneg u t
  have hφ_mono : MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) :=
    monotoneOn_Ioi_of_unit_intervals (fun t ↦ φ t / t)
      fun m s t hs hms hst ht1 ↦ deLaValleePhi_div_mono_unit u hu_mono m s t hs hms hst ht1
  have hφ_top : Tendsto (fun t ↦ φ t / t) atTop atTop :=
    deLaValleePhi_div_tendsto u hu_mono hu_top
  have hcesaro_ennreal : ∀ n : Lattice d,
      (latticeNorm n : ℝ≥0∞)⁻¹ *
        ∑ k ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ ≤ 1 := by
    intro n
    have hk_le : ∀ k : Lattice d,
        ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ ≤
          ∑' j : ℕ, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X k ω|}, ‖X k ω‖ₑ ∂μ := by
      intro k
      have hmeas_j : ∀ j : ℕ,
          AEMeasurable (fun ω ↦ ({x : ℝ | (N j : ℝ) ≤ x}).indicator ENNReal.ofReal |X k ω|) μ :=
        fun j ↦ ((ENNReal.measurable_ofReal.indicator measurableSet_Ici).comp
          (hX k).norm).aemeasurable
      calc
        ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ
            ≤ ∫⁻ ω, ∑' j : ℕ,
                ({x : ℝ | (N j : ℝ) ≤ x}).indicator ENNReal.ofReal |X k ω| ∂μ :=
          lintegral_mono fun ω ↦ (ofReal_deLaValleePhi_le_tsum u (abs_nonneg _)).trans
            (tsum_u_indicator_le N hN_pos hN_gt_id (abs_nonneg _))
        _ = ∑' j : ℕ, ∫⁻ ω,
              ({x : ℝ | (N j : ℝ) ≤ x}).indicator ENNReal.ofReal |X k ω| ∂μ :=
          lintegral_tsum hmeas_j
        _ = ∑' j : ℕ, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X k ω|}, ‖X k ω‖ₑ ∂μ :=
          tsum_congr fun j ↦ lintegral_indicator_ofReal_ge (hX k) (N j : ℝ)
    calc
      (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ k ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ
          ≤ (latticeNorm n : ℝ≥0∞)⁻¹ *
              ∑ k ∈ latticeIic n, ∑' j : ℕ, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X k ω|}, ‖X k ω‖ₑ ∂μ :=
        cesaro_avg_le_ennreal n _ _ fun k _ ↦ hk_le k
      _ = (latticeNorm n : ℝ≥0∞)⁻¹ *
            ∑' j : ℕ, ∑ k ∈ latticeIic n, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X k ω|}, ‖X k ω‖ₑ ∂μ := by
        rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      _ = ∑' j : ℕ, (latticeNorm n : ℝ≥0∞)⁻¹ *
            ∑ k ∈ latticeIic n, ∫⁻ ω in {ω | (N j : ℝ) ≤ |X k ω|}, ‖X k ω‖ₑ ∂μ :=
        ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) :=
        tsum_le_tsum fun j ↦ hN_tail j n
      _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2)) ENNReal.ofNat_ne_top
  have hφ_int : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ := by
    intro n
    refine ⟨(hφ_meas.comp (hX n).norm).aestronglyMeasurable, ?_⟩
    have hsingle : (latticeNorm n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖φ |X n ω|‖ₑ ∂μ ≤ 1 := by
      have hterm_eq : ∀ ω, ‖φ |X n ω|‖ₑ = ENNReal.ofReal (φ |X n ω|) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg _ (abs_nonneg _))]
      simp_rw [hterm_eq]
      have hle_sum :
          ∫⁻ ω, ENNReal.ofReal (φ |X n ω|) ∂μ ≤
            ∑ k ∈ latticeIic n, ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ :=
        Finset.single_le_sum (f := fun k ↦ ∫⁻ ω, ENNReal.ofReal (φ |X k ω|) ∂μ)
          (fun _ _ ↦ zero_le) (self_mem_latticeIic n)
      exact (mul_le_mul_of_nonneg_left hle_sum zero_le).trans (hcesaro_ennreal n)
    have hn0 : (latticeNorm n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n)
    have hn_top : (latticeNorm n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (latticeNorm n)
    calc
      ∫⁻ ω, ‖φ |X n ω|‖ₑ ∂μ
          = (latticeNorm n : ℝ≥0∞) * ((latticeNorm n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖φ |X n ω|‖ₑ ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hn0 hn_top, one_mul]
      _ ≤ (latticeNorm n : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left hsingle zero_le
      _ = (latticeNorm n : ℝ≥0∞) := mul_one _
      _ < ⊤ := ENNReal.natCast_lt_top (latticeNorm n)
  have hcesaro_real : ∀ n : Lattice d,
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ ≤ 1 := by
    intro n
    have hterm : ∀ i,
        ENNReal.ofReal (∫ ω, φ |X i ω| ∂μ) = ∫⁻ ω, ENNReal.ofReal (φ |X i ω|) ∂μ := fun i ↦
      ofReal_integral_eq_lintegral_ofReal (hφ_int i)
        (ae_of_all μ fun ω ↦ hφ_nonneg _ (abs_nonneg _))
    have hsum_nonneg : ∀ i ∈ latticeIic n, 0 ≤ ∫ ω, φ |X i ω| ∂μ := fun i _ ↦
      integral_nonneg fun ω ↦ hφ_nonneg _ (abs_nonneg _)
    have h_ofReal_le :
        ENNReal.ofReal ((latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) ≤
          ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (latticeNorm_pos n)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hsum_nonneg]
      simp_rw [hterm]
      simpa using hcesaro_ennreal n
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h_ofReal_le
  exact ⟨φ, hφ_meas, hφ0, hφ_nonneg, hφ_mono, hφ_top, hφ_int,
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hcesaro_real n⟩, hcesaro_real⟩

/-- Necessary De La Vallée Poussin criterion for Cesàro uniform integrability for
`AEStronglyMeasurable` arrays of random variables. -/
theorem theorem32_ii_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hCUI : CesaroUniformIntegrable X μ) :
    ∃ φ : ℝ → ℝ,
      Measurable φ ∧
      φ 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ φ t) ∧
      MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
      Tendsto (fun t ↦ φ t / t) atTop atTop ∧
      (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
      BddAbove (Set.range fun n : Lattice d ↦
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) ∧
      (∀ n : Lattice d,
        (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ ≤ 1) := by
  let Y : Lattice d → Ω → ℝ := fun n ↦ (hX n).mk (X n)
  have hY : ∀ n, Measurable (Y n) := fun n ↦ (hX n).stronglyMeasurable_mk.measurable
  have hXY : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hX n).ae_eq_mk
  obtain ⟨φ, hφ_meas, hφ0, hφ_nonneg, hφ_mono, hφ_top, hint_Y, hbdd_Y, hle_Y⟩ :=
    theorem32_ii hY ((cesaroUniformIntegrable_congr_ae hXY).mp hCUI)
  have hφXY : ∀ n, (fun ω ↦ φ |X n ω|) =ᵐ[μ] (fun ω ↦ φ |Y n ω|) := fun n ↦
    (hXY n).mono fun ω hω ↦ by simp [hω]
  have hint_X : ∀ n, Integrable (fun ω ↦ φ |X n ω|) μ := fun n ↦
    (integrable_congr (hφXY n)).mpr (hint_Y n)
  have hint_eq : ∀ i, (∫ ω, φ |X i ω| ∂μ) = ∫ ω, φ |Y i ω| ∂μ := fun i ↦
    integral_congr_ae (hφXY i)
  have hbdd_X : BddAbove (Set.range fun n : Lattice d ↦
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) := by
    simpa only [hint_eq] using hbdd_Y
  have hle_X : ∀ n : Lattice d,
      (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ ≤ 1 := fun n ↦ by
    simpa only [hint_eq] using hle_Y n
  exact ⟨φ, hφ_meas, hφ0, hφ_nonneg, hφ_mono, hφ_top, hint_X, hbdd_X, hle_X⟩

/-- De La Vallée Poussin criterion for Cesàro uniform integrability: a $d$-dimensional array of
measurable real-valued random variables is uniformly integrable in the Cesàro sense if and only if
there exists a measurable function $\varphi$ with $\varphi(0) = 0$, $\varphi(t) \ge 0$ for
$t \ge 0$, $\varphi(t)/t$ nondecreasing on $(0, \infty)$ and tending to $\infty$ as
$t \to \infty$, and uniformly bounded Cesàro expectations
$\mathbb{E}[\varphi(|X_{\mathbf{i}}|)]$. -/
theorem theorem32_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) :
    CesaroUniformIntegrable X μ ↔
      ∃ φ : ℝ → ℝ,
        Measurable φ ∧
        φ 0 = 0 ∧
        (∀ t ≥ 0, 0 ≤ φ t) ∧
        MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
        Tendsto (fun t ↦ φ t / t) atTop atTop ∧
        (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
        BddAbove (Set.range fun n : Lattice d ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) := by
  constructor
  · intro hCUI
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7, _⟩ := theorem32_ii hX hCUI
    exact ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨φ, _, _, h3, _, h5, h6, h7⟩
    exact theorem32_i hX φ h3 h5 h6 h7

/-- De La Vallée Poussin criterion for Cesàro uniform integrability for `AEStronglyMeasurable`
arrays of random variables. -/
theorem theorem32_iff_of_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {d : ℕ} {X : Lattice d → Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) :
    CesaroUniformIntegrable X μ ↔
      ∃ φ : ℝ → ℝ,
        Measurable φ ∧
        φ 0 = 0 ∧
        (∀ t ≥ 0, 0 ≤ φ t) ∧
        MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
        Tendsto (fun t ↦ φ t / t) atTop atTop ∧
        (∀ n, Integrable (fun ω ↦ φ |X n ω|) μ) ∧
        BddAbove (Set.range fun n : Lattice d ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |X i ω| ∂μ) := by
  constructor
  · intro hCUI
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7, _⟩ := theorem32_ii_of_aestronglyMeasurable hX hCUI
    exact ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨φ, _, _, h3, _, h5, h6, h7⟩
    exact theorem32_i_of_aestronglyMeasurable hX φ h3 h5 h6 h7

end Papers.arxiv_2207_11487
