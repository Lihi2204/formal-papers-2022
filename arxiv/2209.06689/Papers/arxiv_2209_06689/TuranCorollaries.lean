module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "A Newman type bound
   for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the
   unit circle", arXiv:2209.06689, https://arxiv.org/abs/2209.06689, DOI:
   https://doi.org/10.1007/s00365-023-09622-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_06689.Basic

import PaperLib.Analysis.Polynomial.HalfDiskTuran.WeakType
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Govorov–Lapenko, Komarov, and Erdélyi Turán-Type Inequalities on `[-1, 1]`

Formalization of Remarks 2–3 and Corollaries 1–2 from Section 1 of Mikhail A. Komarov,
*A Newman type bound for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having
all zeros on the unit circle* (`arXiv:2209.06689`, `main.tex`,
lines 184–324).

## Main declarations

* `norm_eval_le_supNormUnitInterval`, `supNormUnitInterval_nonneg`,
  `exists_mem_Icc_norm_eval_eq_supNormUnitInterval`, `supNormUnitInterval_pos`: extremal
  properties of `supNormUnitInterval`.
* `remark2_govorov_lapenko`: Govorov–Lapenko inequality.
* `remark2_komarov2019_halfDisk_turan`: Komarov's half-disk Turán inequality.
* `remark2_erdelyi2020_turan`: Erdélyi's `n - k` half-disk Turán inequality.
* `remark3_endpoint_measure_pos`: endpoint measure positivity.
* `corollary1_unitDisk_turan`: closed unit disk Turán inequality with constant `1 / 4`.
* `corollary2_unitDisk_signed_turan`: signed root-count Turán inequality on the closed unit disk.

## Source correspondence

* `main.tex`, Section 1 (`lines 184–324`):
  - Remark 2 (`lines 184–240`): `remark2_govorov_lapenko`,
    `remark2_komarov2019_halfDisk_turan`,
    `remark2_erdelyi2020_turan`.
  - Remark 3 (`lines 257–265`): `remark3_endpoint_measure_pos`.
  - Corollary 1 (`lines 270–290`): `corollary1_unitDisk_turan`.
  - Corollary 2 (`lines 303–323`): `corollary2_unitDisk_signed_turan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06689

open Filter MeasureTheory Metric Set Topology
open scoped Polynomial Real

section SupNormAndMVT

/-- Pointwise upper bound `‖p.eval (x : ℂ)‖ ≤ supNormUnitInterval p` for `x ∈ [-1, 1]`. -/
theorem norm_eval_le_supNormUnitInterval (p : Polynomial ℂ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖p.eval (x : ℂ)‖ ≤ supNormUnitInterval p := by
  have hcont : Continuous (fun y : ℝ ↦ ‖p.eval (y : ℂ)‖) :=
    (p.continuous.comp Complex.continuous_ofReal).norm
  rw [supNormUnitInterval_def]
  exact le_csSup (isCompact_Icc.image hcont).bddAbove ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormUnitInterval p`. -/
theorem supNormUnitInterval_nonneg (p : Polynomial ℂ) : 0 ≤ supNormUnitInterval p :=
  (norm_nonneg _).trans
    (norm_eval_le_supNormUnitInterval p (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1))

/-- Existence of a maximizer `a ∈ [-1, 1]` attaining `‖p.eval (a : ℂ)‖ = supNormUnitInterval p`. -/
theorem exists_mem_Icc_norm_eval_eq_supNormUnitInterval (p : Polynomial ℂ) :
    ∃ a ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (a : ℂ)‖ = supNormUnitInterval p := by
  have hcont : Continuous (fun y : ℝ ↦ ‖p.eval (y : ℂ)‖) :=
    (p.continuous.comp Complex.continuous_ofReal).norm
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨a, ha, le_antisymm (norm_eval_le_supNormUnitInterval p ha) ?_⟩
  rw [supNormUnitInterval_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩; exact hmax hy

/-- Strict positivity of `supNormUnitInterval p` for every nonzero polynomial `p : Polynomial ℂ`. -/
theorem supNormUnitInterval_pos {p : Polynomial ℂ} (hp : p ≠ 0) : 0 < supNormUnitInterval p := by
  classical
  have hfin : (((↑) : ℝ → ℂ) ⁻¹' (p.roots.toFinset : Set ℂ)).Finite :=
    p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
  obtain ⟨x, hx_icc, hx_not⟩ :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finset hfin.toFinset
  have hne : p.eval (x : ℂ) ≠ 0 := by
    intro h0; apply hx_not
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hp).mpr h0
  exact (norm_pos_iff.mpr hne).trans_le (norm_eval_le_supNormUnitInterval p hx_icc)

private lemma norm_eval_sub_eval_le_supNorm_mul_abs (p : Polynomial ℂ) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ‖p.eval (a : ℂ) - p.eval (b : ℂ)‖ ≤ supNormUnitInterval p.derivative * |a - b| := by
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ ↦ p.eval (y : ℂ)) (p.derivative.eval (x : ℂ))
        (Set.Icc (-1 : ℝ) 1) x := by
    intro x _
    have h1 : HasDerivAt p.eval (p.derivative.eval (x : ℂ)) (x : ℂ) := p.hasDerivAt (x : ℂ)
    have h2 : HasDerivAt (⇑Complex.ofRealCLM) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt (x := x)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_one] using
      (h1.comp x h2).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ hx ↦ norm_eval_le_supNormUnitInterval p.derivative hx) (convex_Icc (-1) 1) hb ha
  simpa only [Real.norm_eq_abs] using h

private lemma exists_mem_Icc_notMem_of_volume_real_lt {a L : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hL_pos : 0 < L) (hL_le : L ≤ 2) {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (hB_vol : volume.real B < L) :
    ∃ b ∈ Set.Icc (-1 : ℝ) 1, |b - a| ≤ L ∧ b ∉ B := by
  have hex : ∃ u v : ℝ, u ≤ a ∧ a ≤ v ∧ -1 ≤ u ∧ v ≤ 1 ∧ v - u = L := by
    by_cases h1 : a + L ≤ 1
    · exact ⟨a, a + L, le_rfl, by linarith, ha.1, h1, by ring⟩
    · exact ⟨1 - L, 1, by linarith, ha.2, by linarith, le_rfl, by ring⟩
  obtain ⟨u, v, hua, hav, hu1, hv1, huv⟩ := hex
  have hnot : ¬(Set.Icc u v ⊆ B) := by
    intro hsub
    have hIcc_lt : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by simp
    have hmono := measureReal_mono hsub ((measure_mono hB_sub).trans_lt hIcc_lt).ne
    rw [Real.volume_real_Icc_of_le (hua.trans hav), huv] at hmono; linarith
  obtain ⟨b, hb_uv, hb_not⟩ := Set.not_subset.mp hnot
  refine ⟨b, ⟨hu1.trans hb_uv.1, hb_uv.2.trans hv1⟩, ?_, hb_not⟩
  rw [abs_le]; constructor <;> linarith [hb_uv.1, hb_uv.2]

private lemma mvt_avoidance_bound {p : Polynomial ℂ} {c L : ℝ} (hc : 0 < c)
    (hL_pos : 0 < L) (hL_le : L ≤ 2) {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (hB_vol : volume.real B < L)
    (hgood : ∀ b ∈ Set.Icc (-1 : ℝ) 1, b ∉ B →
      c * ‖p.eval (b : ℂ)‖ ≤ ‖p.derivative.eval (b : ℂ)‖) :
    c * supNormUnitInterval p ≤ (1 + c * L) * supNormUnitInterval p.derivative := by
  obtain ⟨a, ha, hmax⟩ := exists_mem_Icc_norm_eval_eq_supNormUnitInterval p
  obtain ⟨b, hb_11, hba_le, hb_not⟩ :=
    exists_mem_Icc_notMem_of_volume_real_lt ha hL_pos hL_le hB_sub hB_vol
  have hM'_nonneg := supNormUnitInterval_nonneg p.derivative
  have hab_le : |a - b| ≤ L := by rwa [abs_sub_comm]
  have htri : supNormUnitInterval p ≤
      ‖p.eval (b : ℂ)‖ + supNormUnitInterval p.derivative * L := by
    have h1 : supNormUnitInterval p ≤
        ‖p.eval (b : ℂ)‖ + ‖p.eval (a : ℂ) - p.eval (b : ℂ)‖ := by
      rw [← hmax]; simpa using norm_add_le (p.eval (b : ℂ)) (p.eval (a : ℂ) - p.eval (b : ℂ))
    have h2 := mul_le_mul_of_nonneg_left hab_le hM'_nonneg
    linarith [h1, norm_eval_sub_eval_le_supNorm_mul_abs p ha hb_11, h2]
  have hmul1 := mul_le_mul_of_nonneg_left htri hc.le
  have hring : c * (‖p.eval (b : ℂ)‖ + supNormUnitInterval p.derivative * L) =
      c * ‖p.eval (b : ℂ)‖ + (c * L) * supNormUnitInterval p.derivative := by ring
  calc c * supNormUnitInterval p
      ≤ c * ‖p.eval (b : ℂ)‖ + (c * L) * supNormUnitInterval p.derivative :=
          hmul1.trans_eq hring
    _ ≤ ‖p.derivative.eval (b : ℂ)‖ + (c * L) * supNormUnitInterval p.derivative :=
          add_le_add (hgood b hb_11 hb_not) le_rfl
    _ ≤ supNormUnitInterval p.derivative + (c * L) * supNormUnitInterval p.derivative :=
          add_le_add (norm_eval_le_supNormUnitInterval p.derivative hb_11) le_rfl
    _ = (1 + c * L) * supNormUnitInterval p.derivative := by ring

private lemma natDegree_comp_neg_X (p : Polynomial ℂ) :
    (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]

private lemma roots_norm_le_one_comp_neg_X {p : Polynomial ℂ}
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) {w : ℂ} (hw : w ∈ (p.comp (-Polynomial.X)).roots) :
    ‖w‖ ≤ 1 := by
  have hp : p ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hroot := Polynomial.isRoot_of_mem_roots hw
  rw [Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hroot
  simpa using hz (-w) ((Polynomial.mem_roots hp).mpr hroot)

private lemma supNormUnitInterval_comp_neg_X (p : Polynomial ℂ) :
    supNormUnitInterval (p.comp (-Polynomial.X)) = supNormUnitInterval p := by
  rw [supNormUnitInterval_def, supNormUnitInterval_def]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_Icc, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_X]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, by simp⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, by simp⟩

private lemma supNormUnitInterval_derivative_comp_neg_X (p : Polynomial ℂ) :
    supNormUnitInterval (p.comp (-Polynomial.X)).derivative = supNormUnitInterval p.derivative := by
  have hderiv : (p.comp (-Polynomial.X)).derivative = -(p.derivative.comp (-Polynomial.X)) := by
    rw [Polynomial.derivative_comp]; simp
  rw [hderiv, supNormUnitInterval_def, supNormUnitInterval_def]
  have heq : (fun x : ℝ ↦ ‖(-(p.derivative.comp (-Polynomial.X))).eval (x : ℂ)‖) =
      (fun x : ℝ ↦ ‖(p.derivative.comp (-Polynomial.X)).eval (x : ℂ)‖) := by ext x; simp
  rw [heq, ← supNormUnitInterval_def, supNormUnitInterval_comp_neg_X, supNormUnitInterval_def]

end SupNormAndMVT

section Remark2GovorovLapenko

/-- **Remark 2 (Govorov–Lapenko inequality).**
For any complex polynomial `p` of degree `1 ≤ p.natDegree` whose roots all lie in the closed upper
unit half-disk `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}` and any `δ > 0`, the measure of the sublevel set
`{x ∈ [-1, 1] | ‖p'(x)‖ ≤ δ * p.natDegree * ‖p(x)‖}` is strictly less than `70 * Real.exp 1 * δ`. -/
theorem remark2_govorov_lapenko {p : Polynomial ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    MeasureTheory.volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} <
      70 * Real.exp 1 * δ :=
  Polynomial.volume_real_govorovLapenko_le hδ hp hz

end Remark2GovorovLapenko

section Remark3AndCorollary1

private lemma re_one_div_one_sub_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    (1 / 2 : ℝ) ≤ (1 / (1 - z)).re := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hnsq_z : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
    rw [← h1, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hnsq_sub : Complex.normSq (1 - z) ≤ 2 * (1 - z.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith
  have hden_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  rw [one_div (1 - z), Complex.inv_re, Complex.sub_re, Complex.one_re, le_div_iff₀ hden_pos]
  linarith

private lemma remark3_right_endpoint_pos {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < MeasureTheory.volume.real (polyWeakZeroSet p δ ∩ Set.Icc (0 : ℝ) 1) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hn_pos : (0 : ℝ) < (p.natDegree : ℝ) := Nat.cast_pos.mpr hp
  have h_ev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ),
      δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖ ≤ ‖p.derivative.eval (x : ℂ)‖ := by
    by_cases hp1 : p.eval 1 = 0
    · obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp_ne 1
      let m : ℕ := Polynomial.rootMultiplicity 1 p
      have hm_pos : 1 ≤ m := by
        rw [Nat.succ_le_iff, Polynomial.rootMultiplicity_pos hp_ne]; exact hp1
      have hq1 : q.eval 1 ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hndvd
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      have hpow : (Polynomial.X - 1 : Polynomial ℂ) ^ m =
          (Polynomial.X - 1) ^ (m - 1) * (Polynomial.X - 1) := by conv_lhs => rw [← hm1, pow_succ]
      have hp_eq : p = (Polynomial.X - 1) ^ (m - 1) * ((Polynomial.X - 1) * q) := by
        calc p = (Polynomial.X - 1) ^ m * q := by simpa [m] using hpq
          _ = ((Polynomial.X - 1) ^ (m - 1) * (Polynomial.X - 1)) * q := by rw [hpow]
          _ = (Polynomial.X - 1) ^ (m - 1) * ((Polynomial.X - 1) * q) := by ring
      have hp'_eq : p.derivative =
          (Polynomial.X - 1) ^ (m - 1) *
            (Polynomial.C (m : ℂ) * q + (Polynomial.X - 1) * q.derivative) := by
        have h1 : p = (Polynomial.X - 1) ^ m * q := by simpa [m] using hpq
        have hder_pow : ((Polynomial.X - 1 : Polynomial ℂ) ^ m).derivative =
            Polynomial.C (m : ℂ) * (Polynomial.X - 1) ^ (m - 1) := by
          rw [Polynomial.derivative_pow]; simp
        rw [h1, Polynomial.derivative_mul, hder_pow, hpow]; ring
      let g : ℝ → ℂ := fun x ↦ ((x : ℂ) - 1) * q.eval (x : ℂ)
      let h : ℝ → ℂ := fun x ↦
        (m : ℂ) * q.eval (x : ℂ) + ((x : ℂ) - 1) * q.derivative.eval (x : ℂ)
      have hdiff_cont : Continuous (fun x : ℝ ↦ ‖h x‖ - δ * (p.natDegree : ℝ) * ‖g x‖) :=
        ((continuous_const.mul (q.continuous.comp Complex.continuous_ofReal)).add
          ((Complex.continuous_ofReal.sub continuous_const).mul
            (q.derivative.continuous.comp Complex.continuous_ofReal))).norm.sub
          (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).mul
            (q.continuous.comp Complex.continuous_ofReal)).norm)
      have hdiff_pos : 0 < ‖h 1‖ - δ * (p.natDegree : ℝ) * ‖g 1‖ := by
        have hg1 : g 1 = 0 := by simp [g]
        have hh1 : h 1 = (m : ℂ) * q.eval 1 := by simp [h]
        rw [hg1, hh1, norm_zero, mul_zero, sub_zero, norm_mul, Complex.norm_natCast]
        exact mul_pos (Nat.cast_pos.mpr hm_pos) (norm_pos_iff.mpr hq1)
      have hnhds : {x : ℝ | 0 < ‖h x‖ - δ * (p.natDegree : ℝ) * ‖g x‖} ∈ 𝓝 (1 : ℝ) :=
        (hdiff_cont.continuousAt (x := (1 : ℝ))).preimage_mem_nhds (Ioi_mem_nhds hdiff_pos)
      filter_upwards [hnhds] with x hx
      have hle : δ * (p.natDegree : ℝ) * ‖g x‖ ≤ ‖h x‖ := by linarith [(show (0 : ℝ) < _ from hx)]
      have hpe : ‖p.eval (x : ℂ)‖ = ‖(x : ℂ) - 1‖ ^ (m - 1) * ‖g x‖ := by
        rw [hp_eq]; simp [g, norm_pow]
      have hp'e : ‖p.derivative.eval (x : ℂ)‖ = ‖(x : ℂ) - 1‖ ^ (m - 1) * ‖h x‖ := by
        rw [hp'_eq]; simp [h, norm_pow]
      rw [hpe, hp'e]
      calc δ * (p.natDegree : ℝ) * (‖(x : ℂ) - 1‖ ^ (m - 1) * ‖g x‖)
          = ‖(x : ℂ) - 1‖ ^ (m - 1) * (δ * (p.natDegree : ℝ) * ‖g x‖) := by ring
        _ ≤ ‖(x : ℂ) - 1‖ ^ (m - 1) * ‖h x‖ :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)
    · have hsplits : p.Splits := IsAlgClosed.splits p
      have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
      have hre_ge : (p.natDegree : ℝ) / 2 ≤ (p.derivative.eval 1 / p.eval 1).re := by
        rw [hsplits.eval_derivative_div_eval_of_ne_zero hp1]
        have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := by
          intro s; induction s using Multiset.induction_on with
          | empty => simp | cons _ _ ih => simp [ih]
        rw [hre_sum, Multiset.map_map]
        have hhalf : p.roots.card • (1 / 2 : ℝ) ≤
            (p.roots.map (Complex.re ∘ fun z ↦ 1 / (1 - z))).sum := by
          have hcm : (p.roots.map (Complex.re ∘ fun z ↦ 1 / (1 - z))).card = p.roots.card :=
            Multiset.card_map _ _
          rw [← hcm]
          refine Multiset.card_nsmul_le_sum fun y hy ↦ ?_
          obtain ⟨z, hz_mem, rfl⟩ := Multiset.mem_map.mp hy
          have hz1 : z ≠ 1 := fun h1 ↦ hp1 ((Polynomial.mem_roots hp_ne).mp (h1 ▸ hz_mem))
          exact re_one_div_one_sub_ge_half (hz z hz_mem) hz1
        rw [hcard, nsmul_eq_mul] at hhalf; linarith
      have hnorm_div : (p.natDegree : ℝ) / 2 ≤ ‖p.derivative.eval 1 / p.eval 1‖ :=
        hre_ge.trans (Complex.re_le_norm _)
      rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hp1)] at hnorm_div
      have hdiff_cont : Continuous (fun x : ℝ ↦
          ‖p.derivative.eval (x : ℂ)‖ - δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖) :=
        (p.derivative.continuous.comp Complex.continuous_ofReal).norm.sub
          (continuous_const.mul (p.continuous.comp Complex.continuous_ofReal).norm)
      have hdiff_pos : 0 < ‖p.derivative.eval 1‖ - δ * (p.natDegree : ℝ) * ‖p.eval 1‖ := by
        have h1 : δ * (p.natDegree : ℝ) < (p.natDegree : ℝ) / 2 := by nlinarith [hδ.2]
        have h2 := mul_lt_mul_of_pos_right h1 (norm_pos_iff.mpr hp1)
        linarith
      have hnhds : {x : ℝ | 0 < ‖p.derivative.eval (x : ℂ)‖ -
          δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} ∈ 𝓝 (1 : ℝ) :=
        (hdiff_cont.continuousAt (x := (1 : ℝ))).preimage_mem_nhds (Ioi_mem_nhds hdiff_pos)
      filter_upwards [hnhds] with x hx; linarith [(show (0 : ℝ) < _ from hx)]
  obtain ⟨r, hr_pos, hr⟩ := (Metric.eventually_nhds_iff (α := ℝ)).mp h_ev
  let ε : ℝ := min (r / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hsub : Set.Icc (1 - ε) 1 ⊆ polyWeakZeroSet p δ ∩ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hx_01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hdist : dist x (1 : ℝ) < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]; linarith [hx.1]
    exact ⟨(mem_polyWeakZeroSet_iff p δ x).mpr ⟨⟨by linarith [hx_01.1], hx_01.2⟩, hr hdist⟩, hx_01⟩
  have hIcc_lt : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  have hmono := measureReal_mono hsub ((measure_mono Set.inter_subset_right).trans_lt hIcc_lt).ne
  rw [Real.volume_real_Icc_of_le (by linarith)] at hmono; linarith

/-- **Remark 3.**
For any complex polynomial `p` of degree `1 ≤ p.natDegree` whose roots all lie in the closed unit
disk `{z : ℂ | ‖z‖ ≤ 1}` and any `δ ∈ (0, 1 / 2)`, both `polyWeakZeroSet p δ ∩ [-1, 0]` and
`polyWeakZeroSet p δ ∩ [0, 1]` have strictly positive Lebesgue measure. -/
theorem remark3_endpoint_measure_pos {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < MeasureTheory.volume.real (polyWeakZeroSet p δ ∩ Set.Icc (-1 : ℝ) 0) ∧
      0 < MeasureTheory.volume.real (polyWeakZeroSet p δ ∩ Set.Icc (0 : ℝ) 1) := by
  refine ⟨?_, remark3_right_endpoint_pos hp hz hδ⟩
  let q : Polynomial ℂ := p.comp (-Polynomial.X)
  have hq_deg : 1 ≤ q.natDegree := by rw [natDegree_comp_neg_X]; exact hp
  have hq_pos := remark3_right_endpoint_pos hq_deg
    (fun w hw ↦ roots_norm_le_one_comp_neg_X hz hw) hδ
  have hpre : (Neg.neg ⁻¹' (polyWeakZeroSet p δ ∩ Set.Icc (-1 : ℝ) 0)) =
      polyWeakZeroSet q δ ∩ Set.Icc (0 : ℝ) 1 := by
    ext x
    have hderiv_q : q.derivative.eval (x : ℂ) = -(p.derivative.eval ((-x : ℝ) : ℂ)) := by
      dsimp only [q]; rw [Polynomial.derivative_comp]; simp [Complex.ofReal_neg]
    have hq_deg_eq : (q.natDegree : ℝ) = (p.natDegree : ℝ) := by rw [natDegree_comp_neg_X]
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_polyWeakZeroSet_iff, Set.mem_Icc,
      hderiv_q, norm_neg, hq_deg_eq]
    have hq_eval : q.eval (x : ℂ) = p.eval ((-x : ℝ) : ℂ) := by
      simp [q, Polynomial.eval_comp, Complex.ofReal_neg]
    rw [hq_eval]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hle⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hle⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨⟨h1, h2⟩, hle⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hle⟩, ⟨by linarith, by linarith⟩⟩
  have hmeas : MeasurableSet (polyWeakZeroSet p δ ∩ Set.Icc (-1 : ℝ) 0) := by
    have hc1 : Continuous (fun x : ℝ ↦ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖) :=
      continuous_const.mul (p.continuous.comp Complex.continuous_ofReal).norm
    have hc2 : Continuous (fun x : ℝ ↦ ‖p.derivative.eval (x : ℂ)‖) :=
      (p.derivative.continuous.comp Complex.continuous_ofReal).norm
    have hset : polyWeakZeroSet p δ ∩ Set.Icc (-1 : ℝ) 0 =
        (Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖ ≤
          ‖p.derivative.eval (x : ℂ)‖}) ∩ Set.Icc (-1 : ℝ) 0 := by
      ext x; simp [mem_polyWeakZeroSet_iff]
    rw [hset]
    exact (measurableSet_Icc.inter (isClosed_le hc1 hc2).measurableSet).inter measurableSet_Icc
  have hvol_eq : volume.real (polyWeakZeroSet q δ ∩ Set.Icc (0 : ℝ) 1) =
      volume.real (polyWeakZeroSet p δ ∩ Set.Icc (-1 : ℝ) 0) := by
    rw [← hpre, measureReal_def, ← Measure.map_apply measurable_neg hmeas,
      Measure.map_neg_eq_self volume, ← measureReal_def]
  linarith

private lemma corollary1_of_max_in_Icc_zero_one {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ‖p.eval (a : ℂ)‖ = supNormUnitInterval p) :
    (1 / 4 : ℝ) * supNormUnitInterval p ≤ supNormUnitInterval p.derivative := by
  let M : ℝ := supNormUnitInterval p
  let M' : ℝ := supNormUnitInterval p.derivative
  have hM_nonneg : 0 ≤ M := supNormUnitInterval_nonneg p
  have hM'_nonneg : 0 ≤ M' := supNormUnitInterval_nonneg p.derivative
  let φ : ℝ → ℝ := fun x ↦ ‖p.derivative.eval (x : ℂ)‖ - (1 / 2 : ℝ) * ‖p.eval (x : ℂ)‖
  by_cases hφa : 0 ≤ φ a
  · dsimp only [φ] at hφa
    have h2 : ‖p.derivative.eval (a : ℂ)‖ ≤ M' :=
      norm_eval_le_supNormUnitInterval p.derivative ⟨by linarith [ha.1], ha.2⟩
    change (1 / 4 : ℝ) * M ≤ M'
    linarith [show (1 / 2 : ℝ) * M ≤ ‖p.derivative.eval (a : ℂ)‖ by linarith [hmax]]
  · push Not at hφa
    have hn2 : 2 ≤ p.natDegree := by
      by_contra hlt
      have hn1 : p.natDegree = 1 := by omega
      have hsplits : p.Splits := IsAlgClosed.splits p
      have hcard : p.roots.card = 1 := by rw [← hsplits.natDegree_eq_card_roots, hn1]
      obtain ⟨z₁, hz₁_eq⟩ := Multiset.card_eq_one.mp hcard
      have hz₁_norm : ‖z₁‖ ≤ 1 := hz z₁ (by simp [hz₁_eq])
      have hp_form : p = Polynomial.C p.leadingCoeff * (Polynomial.X - Polynomial.C z₁) := by
        have hprod := hsplits.eq_prod_roots; rw [hz₁_eq] at hprod; simpa using hprod
      have hp'_form : p.derivative = Polynomial.C p.leadingCoeff := by
        rw [hp_form, Polynomial.derivative_C_mul]; simp
      have ha_norm : ‖(a : ℂ) - z₁‖ ≤ 2 := by
        calc ‖(a : ℂ) - z₁‖ ≤ ‖(a : ℂ)‖ + ‖z₁‖ := norm_sub_le _ _
          _ = |a| + ‖z₁‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + 1 := by rw [abs_of_nonneg ha.1]; linarith [ha.2]
          _ = 2 := by norm_num
      have hpa_le : ‖p.eval (a : ℂ)‖ ≤ 2 * ‖p.derivative.eval (a : ℂ)‖ := by
        conv_lhs => rw [hp_form]
        rw [hp'_form]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          norm_mul]
        nlinarith [norm_nonneg p.leadingCoeff]
      dsimp only [φ] at hφa; linarith
    let δ : ℝ := 1 / (2 * (p.natDegree : ℝ))
    have hn_r : (2 : ℝ) ≤ (p.natDegree : ℝ) := Nat.cast_le.mpr hn2
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨by positivity, ?_⟩
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpos_vol := (remark3_endpoint_measure_pos hp hz hδ_mem).2
    have hne_set : (polyWeakZeroSet p δ ∩ Set.Icc (0 : ℝ) 1).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos_vol
    obtain ⟨c, hc_mem, hc_01⟩ := hne_set
    have hφc : 0 ≤ φ c := by
      have hle := ((mem_polyWeakZeroSet_iff p δ c).mp hc_mem).2
      have hcancel : δ * (p.natDegree : ℝ) = 1 / 2 := by
        dsimp only [δ]; field_simp [show (p.natDegree : ℝ) ≠ 0 by linarith]
      rw [hcancel] at hle; dsimp only [φ]; linarith
    have hφ_cont : Continuous φ :=
      (p.derivative.continuous.comp Complex.continuous_ofReal).norm.sub
        (continuous_const.mul (p.continuous.comp Complex.continuous_ofReal).norm)
    have hex_b : ∃ b ∈ Set.Icc (0 : ℝ) 1, φ b = 0 := by
      rcases le_total a c with hac | hca
      · obtain ⟨b, hb_ac, hb_eq⟩ :=
          intermediate_value_Icc hac hφ_cont.continuousOn ⟨hφa.le, hφc⟩
        exact ⟨b, ⟨ha.1.trans hb_ac.1, hb_ac.2.trans hc_01.2⟩, hb_eq⟩
      · obtain ⟨b, hb_ca, hb_eq⟩ :=
          intermediate_value_Icc' hca hφ_cont.continuousOn ⟨hφa.le, hφc⟩
        exact ⟨b, ⟨hc_01.1.trans hb_ca.1, hb_ca.2.trans ha.2⟩, hb_eq⟩
    obtain ⟨b, hb_01, hφb⟩ := hex_b
    have hb_11 : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb_01.1], hb_01.2⟩
    have ha_11 : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    have hpb_eq : ‖p.eval (b : ℂ)‖ = 2 * ‖p.derivative.eval (b : ℂ)‖ := by
      dsimp only [φ] at hφb; linarith
    have hab_le : |a - b| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb_01.1, hb_01.2]
    have hmvt := norm_eval_sub_eval_le_supNorm_mul_abs p ha_11 hb_11
    have htri : M ≤ ‖p.eval (b : ℂ)‖ + ‖p.eval (a : ℂ) - p.eval (b : ℂ)‖ := by
      dsimp only [M]; rw [← hmax]
      simpa using norm_add_le (p.eval (b : ℂ)) (p.eval (a : ℂ) - p.eval (b : ℂ))
    have hpb_le : ‖p.derivative.eval (b : ℂ)‖ ≤ M' :=
      norm_eval_le_supNormUnitInterval p.derivative hb_11
    have hmul : M' * |a - b| ≤ M' * 1 := mul_le_mul_of_nonneg_left hab_le hM'_nonneg
    change (1 / 4 : ℝ) * M ≤ M'
    linarith [htri, hmvt, hpb_eq, hpb_le, hmul, hM'_nonneg]

/-- **Corollary 1 (Turán-type inequality on the closed unit disk).**
For any complex polynomial `p` of degree `1 ≤ p.natDegree` whose roots all lie in the closed unit
disk `{z : ℂ | ‖z‖ ≤ 1}`, `supNormUnitInterval p.derivative ≥ (1 / 4) * supNormUnitInterval p`. -/
theorem corollary1_unitDisk_turan {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) :
    (1 / 4 : ℝ) * supNormUnitInterval p ≤ supNormUnitInterval p.derivative := by
  obtain ⟨a, ha, hmax⟩ := exists_mem_Icc_norm_eval_eq_supNormUnitInterval p
  by_cases ha0 : 0 ≤ a
  · exact corollary1_of_max_in_Icc_zero_one hp hz ⟨ha0, ha.2⟩ hmax
  · push Not at ha0
    let q : Polynomial ℂ := p.comp (-Polynomial.X)
    have hq_deg : 1 ≤ q.natDegree := by rw [natDegree_comp_neg_X]; exact hp
    have ha'_max : ‖q.eval ((-a : ℝ) : ℂ)‖ = supNormUnitInterval q := by
      rw [supNormUnitInterval_comp_neg_X]
      simpa [q, Polynomial.eval_comp, Complex.ofReal_neg] using hmax
    have hq := corollary1_of_max_in_Icc_zero_one hq_deg
      (fun w hw ↦ roots_norm_le_one_comp_neg_X hz hw) ⟨by linarith, by linarith [ha.1]⟩ ha'_max
    rwa [supNormUnitInterval_comp_neg_X, supNormUnitInterval_derivative_comp_neg_X] at hq

end Remark3AndCorollary1

section Remark2KomarovAndErdelyi

/-- **Remark 2 (Komarov's half-disk Turán inequality).**
For any complex polynomial `p` of degree `1 ≤ p.natDegree` whose roots all lie in the closed upper
unit half-disk `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}`,
`supNormUnitInterval p.derivative > (2 / (3 * √(210 * e))) * √p.natDegree *
  supNormUnitInterval p`. -/
theorem remark2_komarov2019_halfDisk_turan {p : Polynomial ℂ}
    (hp : 1 ≤ p.natDegree) (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    (2 / (3 * Real.sqrt (210 * Real.exp 1))) * Real.sqrt (p.natDegree : ℝ) *
        supNormUnitInterval p < supNormUnitInterval p.derivative := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hM_pos : 0 < supNormUnitInterval p := supNormUnitInterval_pos hp_ne
  have hexp_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  by_cases hn48 : p.natDegree ≤ 47
  · have hcor1 := corollary1_unitDisk_turan hp fun z hz_mem ↦ (hz z hz_mem).1
    have hn_le : (p.natDegree : ℝ) ≤ 47 := Nat.cast_le.mpr hn48
    have hsq_lhs : (8 * Real.sqrt (p.natDegree : ℝ)) ^ 2 ≤ 64 * 47 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith
    have hsq_rhs : (64 * 47 : ℝ) < (3 * Real.sqrt (210 * Real.exp 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have hlt_sqrt : 8 * Real.sqrt (p.natDegree : ℝ) < 3 * Real.sqrt (210 * Real.exp 1) := by
      nlinarith [Real.sqrt_nonneg (p.natDegree : ℝ), Real.sqrt_nonneg (210 * Real.exp 1)]
    have hconst_lt :
        (2 / (3 * Real.sqrt (210 * Real.exp 1))) * Real.sqrt (p.natDegree : ℝ) < 1 / 4 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (mul_lt_mul_of_pos_right hconst_lt hM_pos).trans_le hcor1
  · push Not at hn48
    have hn_ge : (48 : ℝ) ≤ (p.natDegree : ℝ) := Nat.cast_le.mpr hn48
    let E : ℝ := Real.exp 1
    let n : ℝ := (p.natDegree : ℝ)
    have hn_pos : 0 < n := by linarith
    have hEn_pos : 0 < 70 * E * n := by positivity
    let δ : ℝ := 1 / Real.sqrt (70 * E * n)
    have hδ_pos : 0 < δ := by positivity
    let L : ℝ := 70 * E * δ
    have hL_pos : 0 < L := by positivity
    have hL_sq : L ^ 2 = 70 * E / n := by
      dsimp only [L, δ]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hEn_pos.le]
      field_simp [hEn_pos.ne', hn_pos.ne']
    have hL_lt_two : L < 2 := by
      have hsq4 : L ^ 2 < 4 := by rw [hL_sq, div_lt_iff₀ hn_pos]; dsimp only [E]; nlinarith
      nlinarith
    let B : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
      ‖p.derivative.eval (x : ℂ)‖ ≤ δ * n * ‖p.eval (x : ℂ)‖}
    have hgood : ∀ b ∈ Set.Icc (-1 : ℝ) 1, b ∉ B →
        δ * n * ‖p.eval (b : ℂ)‖ ≤ ‖p.derivative.eval (b : ℂ)‖ := by
      intro b hb_11 hb_not; by_contra hle; push Not at hle; exact hb_not ⟨hb_11, hle.le⟩
    have hmvt := mvt_avoidance_bound (by positivity) hL_pos hL_lt_two.le
      (fun _ hx ↦ (show _ ∈ Set.Icc (-1 : ℝ) 1 ∧ _ from hx).1)
      (remark2_govorov_lapenko hδ_pos hp hz) hgood
    have hδnL : δ * n * L = 1 := by
      dsimp only [L, δ]
      have hsq : Real.sqrt (70 * E * n) ^ 2 = 70 * E * n := Real.sq_sqrt hEn_pos.le
      have hsqrt_ne : Real.sqrt (70 * E * n) ≠ 0 := by positivity
      field_simp [hsqrt_ne]; exact hsq.symm
    rw [hδnL, one_add_one_eq_two] at hmvt
    have hhalf_eq : (1 / 2 : ℝ) * δ * n = (1 / (2 * Real.sqrt (70 * E))) * Real.sqrt n := by
      dsimp only [δ]
      have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      have hs1 : Real.sqrt (70 * E) ≠ 0 := by positivity
      have hs2 : Real.sqrt n ≠ 0 := by positivity
      rw [Real.sqrt_mul (by positivity) n]; field_simp [hs1, hs2]; exact hsq_n.symm
    have hconst_cmp : 2 / (3 * Real.sqrt (210 * E)) < 1 / (2 * Real.sqrt (70 * E)) := by
      have hsq_c : (4 * Real.sqrt (70 * E)) ^ 2 < (3 * Real.sqrt (210 * E)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
      have hlt_c : 4 * Real.sqrt (70 * E) < 3 * Real.sqrt (210 * E) := by
        nlinarith [Real.sqrt_nonneg (70 * E), Real.sqrt_nonneg (210 * E)]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hconst_mul :
        (2 / (3 * Real.sqrt (210 * E))) * Real.sqrt n * supNormUnitInterval p <
          (1 / 2 : ℝ) * δ * n * supNormUnitInterval p := by
      rw [hhalf_eq]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hconst_cmp (by positivity)) hM_pos
    linarith [hconst_mul, hmvt]

/-- **Remark 2 (Erdélyi's `2020` Turán inequality for `n - k` half-disk roots).**
If `p ≠ 0` has degree `≤ n`, `1 ≤ k ≤ 10⁻⁵ n`, and at least `n - k` roots of `p` (counted with
multiplicity) lie in `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}`, then
`supNormUnitInterval p.derivative ≥ (1 / (144 * Real.exp 1)) * √((n - k) / (2 * k)) *
  supNormUnitInterval p`. -/
theorem remark2_erdelyi2020_turan {p : Polynomial ℂ} {n k : ℕ}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : (k : ℝ) ≤ (10 : ℝ) ^ (-5 : ℤ) * (n : ℝ))
    (hroots : n - k ≤ (p.roots.filter fun z : ℂ ↦ ‖z‖ ≤ 1 ∧ 0 ≤ z.im).card) :
    (1 / (144 * Real.exp 1)) * Real.sqrt (((n : ℝ) - (k : ℝ)) / (2 * (k : ℝ))) *
        supNormUnitInterval p ≤ supNormUnitInterval p.derivative := by
  classical
  have h100k_le_n : 100000 * k ≤ n := by
    have hk_r : (100000 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
      have h10 : (10 : ℝ) ^ (-5 : ℤ) = (100000 : ℝ)⁻¹ := by norm_num
      rw [h10] at hk₂; linarith
    exact_mod_cast hk_r
  have hkn : k ≤ n := by omega
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hexp_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hM_nonneg : 0 ≤ supNormUnitInterval p := supNormUnitInterval_nonneg p
  have hM'_nonneg : 0 ≤ supNormUnitInterval p.derivative :=
    supNormUnitInterval_nonneg p.derivative
  let P : ℂ → Prop := fun z ↦ ‖z‖ ≤ 1 ∧ 0 ≤ z.im
  let U_roots : Multiset ℂ := p.roots.filter P
  let R_roots : Multiset ℂ := p.roots.filter (fun z ↦ ¬P z)
  have hsplit_roots : U_roots + R_roots = p.roots := Multiset.filter_add_not P p.roots
  let q : Polynomial ℂ := (U_roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod
  let r : Polynomial ℂ := (R_roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod
  have hq_monic : q.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z
  have hr_monic : r.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hr_ne : r ≠ 0 := hr_monic.ne_zero
  have hq_roots_eq : q.roots = U_roots := Polynomial.roots_multiset_prod_X_sub_C U_roots
  have hr_roots_eq : r.roots = R_roots := Polynomial.roots_multiset_prod_X_sub_C R_roots
  have hq_deg : q.natDegree = U_roots.card := by
    rw [← hq_roots_eq, (IsAlgClosed.splits q).natDegree_eq_card_roots]
  have hr_deg : r.natDegree = R_roots.card := by
    rw [← hr_roots_eq, (IsAlgClosed.splits r).natDegree_eq_card_roots]
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_factor : p = Polynomial.C p.leadingCoeff * (q * r) := by
    conv_lhs => rw [hp_splits.eq_prod_roots, ← hsplit_roots, Multiset.map_add, Multiset.prod_add]
  have hdeg_sum : q.natDegree + r.natDegree = p.natDegree := by
    rw [hq_deg, hr_deg, ← Multiset.card_add, hsplit_roots, hp_splits.natDegree_eq_card_roots]
  have hm_ge : n - k ≤ q.natDegree := by rw [hq_deg]; exact hroots
  have hd_le : r.natDegree ≤ k := by omega
  have hq_in_U : ∀ z ∈ q.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by
    intro z hz_mem; rw [hq_roots_eq] at hz_mem; exact (Multiset.mem_filter.mp hz_mem).2
  by_cases hd0 : r.natDegree = 0
  · have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hd0
    have hp_eq_q : p = Polynomial.C p.leadingCoeff * q := hp_factor.trans (by rw [hr1, mul_one])
    have hp_roots_eq : p.roots = q.roots :=
      (congrArg Polynomial.roots hp_eq_q).trans
        (Polynomial.roots_C_mul q (Polynomial.leadingCoeff_ne_zero.mpr hp))
    have hp_in_U : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im := fun z hz ↦ hq_in_U z (hp_roots_eq ▸ hz)
    have hp_deg_eq : p.natDegree = q.natDegree := by omega
    have hkom := remark2_komarov2019_halfDisk_turan (by omega) hp_in_U
    have hm_r : (n : ℝ) - (k : ℝ) ≤ (p.natDegree : ℝ) := by
      rw [hp_deg_eq, ← hnk_cast]; exact Nat.cast_le.mpr hm_ge
    have hsqrt_num : Real.sqrt (((n : ℝ) - (k : ℝ)) / (2 * (k : ℝ))) ≤
        Real.sqrt (p.natDegree : ℝ) := by
      apply Real.sqrt_le_sqrt
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk₁
      have hdiv_le : ((n : ℝ) - (k : ℝ)) / (2 * (k : ℝ)) ≤ (n : ℝ) - (k : ℝ) :=
        div_le_self (by linarith) (by linarith)
      linarith
    have hconst_le : 1 / (144 * Real.exp 1) ≤ 2 / (3 * Real.sqrt (210 * Real.exp 1)) := by
      have hsq_c : (3 * Real.sqrt (210 * Real.exp 1)) ^ 2 < (2 * (144 * Real.exp 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      have hlt_c : 3 * Real.sqrt (210 * Real.exp 1) < 2 * (144 * Real.exp 1) := by
        nlinarith [Real.sqrt_nonneg (210 * Real.exp 1)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hconst_le hsqrt_num (Real.sqrt_nonneg _) (by positivity)) hM_nonneg).trans hkom.le
  · have hd_pos_nat : 1 ≤ r.natDegree := Nat.one_le_iff_ne_zero.mpr hd0
    have hm_pos_nat : 1 ≤ q.natDegree := by omega
    let m : ℝ := (q.natDegree : ℝ)
    let d : ℝ := (r.natDegree : ℝ)
    have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos_nat
    have hd_le_k : d ≤ (k : ℝ) := Nat.cast_le.mpr hd_le
    have hm_ge_nk : (n : ℝ) - (k : ℝ) ≤ m := by rw [← hnk_cast]; exact Nat.cast_le.mpr hm_ge
    have hm_ge_99999d : 99999 * d ≤ m := by
      have h100k_r : (100000 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h100k_le_n
      linarith [h100k_r, hd_le_k, hm_ge_nk]
    have hm_pos : 0 < m := by linarith
    have hd_pos : 0 < d := by linarith
    let δ : ℝ := Real.sqrt (2 * d / m)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ_sq : δ ^ 2 = 2 * d / m := Real.sq_sqrt (by positivity)
    have hδ_le_quarter : δ ≤ 1 / 4 := by
      have hsq : δ ^ 2 ≤ (1 / 4) ^ 2 := by rw [hδ_sq, div_le_iff₀ hm_pos]; linarith
      nlinarith
    let L : ℝ := (129 / 3 : ℝ) * δ
    have hL_pos : 0 < L := by positivity
    have hL_lt_two : L < 2 := by
      have hsq : L ^ 2 < 4 := by
        dsimp only [L]; rw [mul_pow, hδ_sq, mul_div_assoc', div_lt_iff₀ hm_pos]; linarith
      nlinarith
    let B₀ : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 | q.eval (x : ℂ) = 0 ∨ r.eval (x : ℂ) = 0}
    let B₁ : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
      ‖q.derivative.eval (x : ℂ)‖ ≤ δ * m * ‖q.eval (x : ℂ)‖}
    let B₂ : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
      r.eval (x : ℂ) ≠ 0 ∧ (1 / 2 : ℝ) * δ * m < ‖r.derivative.eval (x : ℂ) / r.eval (x : ℂ)‖}
    have hB₀_vol : volume.real B₀ = 0 := by
      have hfin : B₀.Finite := by
        have hsub : B₀ ⊆ ((↑) : ℝ → ℂ) ⁻¹'
            ((q.roots.toFinset ∪ r.roots.toFinset : Finset ℂ) : Set ℂ) := by
          rintro x ⟨_, h0 | h0⟩
          · simp [(Polynomial.mem_roots hq_ne).mpr h0]
          · simp [(Polynomial.mem_roots hr_ne).mpr h0]
        exact ((q.roots.toFinset ∪ r.roots.toFinset).finite_toSet.preimage
          Complex.ofReal_injective.injOn).subset hsub
      simp [measureReal_def, hfin.measure_zero volume]
    have hB₁_vol := Polynomial.volume_real_govorovLapenko_le_sixtyFour_thirds hδ_pos
      hδ_le_quarter hm_pos_nat hq_in_U
    have hB₂_vol : volume.real B₂ ≤ (64 / 3 : ℝ) * δ := by
      let t : ℝ := (1 / 2 : ℝ) * δ * m
      have ht_pos : 0 < t := by positivity
      have ht_ge : 4 * d ≤ t := by
        have hsq : (4 * d) ^ 2 ≤ t ^ 2 := by
          dsimp only [t]
          have h1 : ((1 / 2 : ℝ) * δ * m) ^ 2 = (1 / 4 : ℝ) * δ ^ 2 * m ^ 2 := by ring
          rw [h1, hδ_sq]
          have h2 : (1 / 4 : ℝ) * (2 * d / m) * m ^ 2 = (1 / 2 : ℝ) * d * m := by
            field_simp [hm_pos.ne']; norm_num
          rw [h2]; nlinarith
        nlinarith
      have hlog := Polynomial.volume_real_logDeriv_gt_le hr_ne ht_ge ht_pos
      have hrhs_eq : (64 / 3 : ℝ) * d / t = (64 / 3 : ℝ) * δ := by
        dsimp only [t]; have hδ_ne : δ ≠ 0 := hδ_pos.ne'; have hm_ne : m ≠ 0 := hm_pos.ne'
        have h1 : (64 / 3 : ℝ) * d / ((1 / 2 : ℝ) * δ * m) =
            (64 / 3 : ℝ) * (2 * d / m) / δ := by field_simp [hδ_ne, hm_ne]
        rw [h1, ← hδ_sq]; field_simp [hδ_ne]
      exact hlog.trans_eq hrhs_eq
    let B : Set ℝ := (B₀ ∪ B₁) ∪ B₂
    have hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1 := by rintro x ((hx | hx) | hx) <;> exact hx.1
    have hB_vol : volume.real B < L := by
      have hm1 := measureReal_union_le (μ := volume) (B₀ ∪ B₁) B₂
      have hm2 := measureReal_union_le (μ := volume) B₀ B₁
      have h128 : volume.real B ≤ (128 / 3 : ℝ) * δ := by
        linarith [hm1, hm2, hB₀_vol, hB₁_vol, hB₂_vol]
      exact h128.trans_lt (by linarith : (128 / 3 : ℝ) * δ < (129 / 3 : ℝ) * δ)
    have hgood : ∀ b ∈ Set.Icc (-1 : ℝ) 1, b ∉ B →
        ((1 / 2 : ℝ) * δ * m) * ‖p.eval (b : ℂ)‖ ≤ ‖p.derivative.eval (b : ℂ)‖ := by
      intro b hb_11 hb_not
      have hqb_ne : q.eval (b : ℂ) ≠ 0 := fun h0 ↦ hb_not (Or.inl (Or.inl ⟨hb_11, Or.inl h0⟩))
      have hrb_ne : r.eval (b : ℂ) ≠ 0 := fun h0 ↦ hb_not (Or.inl (Or.inl ⟨hb_11, Or.inr h0⟩))
      have hqb_gt : δ * m < ‖q.derivative.eval (b : ℂ) / q.eval (b : ℂ)‖ := by
        have hgt1 : δ * m * ‖q.eval (b : ℂ)‖ < ‖q.derivative.eval (b : ℂ)‖ := by
          by_contra hle; push Not at hle; exact hb_not (Or.inl (Or.inr ⟨hb_11, hle⟩))
        rwa [norm_div, lt_div_iff₀ (norm_pos_iff.mpr hqb_ne)]
      have hrb_le : ‖r.derivative.eval (b : ℂ) / r.eval (b : ℂ)‖ ≤ (1 / 2 : ℝ) * δ * m := by
        by_contra hgt; push Not at hgt; exact hb_not (Or.inr ⟨hb_11, hrb_ne, hgt⟩)
      have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hpb_eq : p.eval (b : ℂ) = p.leadingCoeff * (q.eval (b : ℂ) * r.eval (b : ℂ)) := by
        conv_lhs => rw [hp_factor]; simp
      have hpb_ne : p.eval (b : ℂ) ≠ 0 := by
        rw [hpb_eq]; exact mul_ne_zero hlc_ne (mul_ne_zero hqb_ne hrb_ne)
      have hp'b_eq : p.derivative.eval (b : ℂ) =
          p.leadingCoeff * (q.derivative.eval (b : ℂ) * r.eval (b : ℂ) +
            q.eval (b : ℂ) * r.derivative.eval (b : ℂ)) := by
        conv_lhs => rw [hp_factor, Polynomial.derivative_C_mul, Polynomial.derivative_mul]
        simp
      have hlog_sum : p.derivative.eval (b : ℂ) / p.eval (b : ℂ) =
          q.derivative.eval (b : ℂ) / q.eval (b : ℂ) +
            r.derivative.eval (b : ℂ) / r.eval (b : ℂ) := by
        rw [hp'b_eq, hpb_eq]; field_simp [hlc_ne, hqb_ne, hrb_ne]
      have hlog_ge : (1 / 2 : ℝ) * δ * m ≤ ‖p.derivative.eval (b : ℂ) / p.eval (b : ℂ)‖ := by
        rw [hlog_sum]
        have htri := norm_add_le
          (q.derivative.eval (b : ℂ) / q.eval (b : ℂ) + r.derivative.eval (b : ℂ) / r.eval (b : ℂ))
          (-(r.derivative.eval (b : ℂ) / r.eval (b : ℂ)))
        simp only [add_neg_cancel_right, norm_neg] at htri
        linarith [htri, hqb_gt, hrb_le]
      rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr hpb_ne)] at hlog_ge
    have hmvt := mvt_avoidance_bound (by positivity) hL_pos hL_lt_two.le hB_sub hB_vol hgood
    have hδmL : (1 / 2 : ℝ) * δ * m * L = 43 * d := by
      dsimp only [L]
      have h1 : (1 / 2 : ℝ) * δ * m * ((129 / 3 : ℝ) * δ) = (43 / 2 : ℝ) * m * δ ^ 2 := by ring
      rw [h1, hδ_sq]; field_simp [hm_pos.ne']
    rw [hδmL] at hmvt
    have h44 : (1 + 43 * d) * supNormUnitInterval p.derivative ≤
        (44 * d) * supNormUnitInterval p.derivative :=
      mul_le_mul_of_nonneg_right (by linarith [hd_ge1]) hM'_nonneg
    have hM'_ge_44 : (1 / 2 : ℝ) * δ * m * supNormUnitInterval p ≤
        (44 * d) * supNormUnitInterval p.derivative := hmvt.trans h44
    have h44_eq : (1 / 2 : ℝ) * δ * m / (44 * d) = (1 / 44 : ℝ) * Real.sqrt (m / (2 * d)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * δ * m / (44 * d)),
        ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 44 : ℝ) * Real.sqrt (m / (2 * d)))]
      congr 1
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hδ_sq, Real.sq_sqrt (by positivity)]
      field_simp [hm_pos.ne', hd_pos.ne']
    have h44_bound : (1 / 44 : ℝ) * Real.sqrt (m / (2 * d)) * supNormUnitInterval p ≤
        supNormUnitInterval p.derivative := by
      rw [← h44_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
        mul_comm (supNormUnitInterval p.derivative)]
      exact hM'_ge_44
    have hfinal_coef :
        (1 / (144 * Real.exp 1)) * Real.sqrt (((n : ℝ) - (k : ℝ)) / (2 * (k : ℝ))) ≤
          (1 / 44 : ℝ) * Real.sqrt (m / (2 * d)) := by
      have hconst_le : (1 / (144 * Real.exp 1) : ℝ) ≤ 1 / 44 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hexp_gt]
      have hsqrt_le := Real.sqrt_le_sqrt
        (div_le_div₀ (by linarith [hm_ge_nk, hm_pos]) hm_ge_nk (by positivity)
          (by linarith [hd_le_k] : 2 * d ≤ 2 * (k : ℝ)))
      exact mul_le_mul hconst_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hfinal_coef hM_nonneg).trans h44_bound

end Remark2KomarovAndErdelyi

section Corollary2SignedTuran

private lemma rootPosImCount_add_neg_add_zero (p : Polynomial ℂ) :
    rootPosImCount p + rootNegImCount p + rootZeroImCount p = p.natDegree := by
  classical
  have h1 := Multiset.filter_add_not (fun z : ℂ ↦ 0 < z.im) p.roots
  have h2 := Multiset.filter_add_not (fun z : ℂ ↦ z.im < 0)
    (p.roots.filter fun z : ℂ ↦ ¬(0 < z.im))
  have hf_neg : ((p.roots.filter fun z : ℂ ↦ ¬(0 < z.im)).filter fun z : ℂ ↦ z.im < 0) =
      p.roots.filter fun z : ℂ ↦ z.im < 0 := by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun z _ ↦ Iff.intro (fun h ↦ h.1) (fun h ↦ ⟨h, not_lt.mpr h.le⟩)
  have hf_zero : ((p.roots.filter fun z : ℂ ↦ ¬(0 < z.im)).filter fun z : ℂ ↦ ¬(z.im < 0)) =
      p.roots.filter fun z : ℂ ↦ z.im = 0 := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z _ ↦ Iff.intro ?_ (fun h0 ↦ ⟨by linarith, by linarith⟩)
    intro h; have h1' := not_lt.mp h.1; have h2' := not_lt.mp h.2; linarith
  rw [hf_neg, hf_zero] at h2
  have hsum_ms : (p.roots.filter fun z : ℂ ↦ 0 < z.im) +
      (p.roots.filter fun z : ℂ ↦ z.im < 0) +
      (p.roots.filter fun z : ℂ ↦ z.im = 0) = p.roots := by rw [add_assoc, h2, h1]
  rw [rootPosImCount_def, rootNegImCount_def, rootZeroImCount_def,
    ← Multiset.card_add, ← Multiset.card_add, hsum_ms,
    (IsAlgClosed.splits p).natDegree_eq_card_roots]

private lemma roots_map_starRingEnd (p : Polynomial ℂ) :
    (p.map (starRingEnd ℂ)).roots = p.roots.map star := by
  by_cases hp : p = 0
  · simp [hp]
  · refine (Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (starRingEnd ℂ).injective ?_).symm
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm

private lemma supNormUnitInterval_map_starRingEnd (p : Polynomial ℂ) :
    supNormUnitInterval (p.map (starRingEnd ℂ)) = supNormUnitInterval p := by
  rw [supNormUnitInterval_def, supNormUnitInterval_def]; congr 1; ext y
  have heval : ∀ x : ℝ, (p.map (starRingEnd ℂ)).eval (x : ℂ) = star (p.eval (x : ℂ)) := by
    intro x; rw [Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ p (starRingEnd ℂ) (starRingEnd ℂ) (x : ℂ)
    have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ :=
      RingHom.ext fun z ↦ star_star z
    rw [hid, Polynomial.eval₂_id, Complex.conj_ofReal] at h1
    simpa using congrArg star h1
  simp only [Set.mem_image, Set.mem_Icc, heval, norm_star]

private lemma supNormUnitInterval_derivative_map_starRingEnd (p : Polynomial ℂ) :
    supNormUnitInterval (p.map (starRingEnd ℂ)).derivative =
      supNormUnitInterval p.derivative := by
  rw [Polynomial.derivative_map, supNormUnitInterval_map_starRingEnd]

private lemma rootPosImCount_map_starRingEnd (p : Polynomial ℂ) :
    rootPosImCount (p.map (starRingEnd ℂ)) = rootNegImCount p := by
  rw [rootPosImCount_def, rootNegImCount_def, roots_map_starRingEnd, Multiset.filter_map,
    Multiset.card_map]
  exact congrArg Multiset.card
    (Multiset.filter_congr fun z _ ↦ by simp [Function.comp_apply, Complex.conj_im])

private lemma rootNegImCount_map_starRingEnd (p : Polynomial ℂ) :
    rootNegImCount (p.map (starRingEnd ℂ)) = rootPosImCount p := by
  rw [rootNegImCount_def, rootPosImCount_def, roots_map_starRingEnd, Multiset.filter_map,
    Multiset.card_map]
  exact congrArg Multiset.card
    (Multiset.filter_congr fun z _ ↦ by simp [Function.comp_apply, Complex.conj_im])

private lemma rootZeroImCount_map_starRingEnd (p : Polynomial ℂ) :
    rootZeroImCount (p.map (starRingEnd ℂ)) = rootZeroImCount p := by
  rw [rootZeroImCount_def, rootZeroImCount_def, roots_map_starRingEnd, Multiset.filter_map,
    Multiset.card_map]
  exact congrArg Multiset.card
    (Multiset.filter_congr fun z _ ↦ by simp [Function.comp_apply, Complex.conj_im])

private lemma corollary2_of_neg_le_pos {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) (hle : rootNegImCount p ≤ rootPosImCount p) :
    max (1 / 4 : ℝ)
        ((1 / 900 : ℝ) *
          Real.sqrt (((max (rootPosImCount p) (rootNegImCount p) + rootZeroImCount p : ℕ) : ℝ) /
            (2 * (min (rootPosImCount p) (rootNegImCount p) : ℝ) + 1))) *
        supNormUnitInterval p ≤ supNormUnitInterval p.derivative := by
  classical
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hM_nonneg : 0 ≤ supNormUnitInterval p := supNormUnitInterval_nonneg p
  have hcor1 := corollary1_unitDisk_turan hp hz
  have hcount_sum := rootPosImCount_add_neg_add_zero p
  let k : ℕ := rootNegImCount p
  have hmin_eq : min (rootPosImCount p) (rootNegImCount p) = k := min_eq_right hle
  have hmax_num : max (rootPosImCount p) (rootNegImCount p) + rootZeroImCount p =
      p.natDegree - k := by
    rw [max_eq_left hle]; dsimp only [k]; omega
  have hk_le_n : k ≤ p.natDegree := by dsimp only [k]; omega
  let M_const : ℝ := (1 / 900 : ℝ) *
    Real.sqrt (((p.natDegree - k : ℕ) : ℝ) / (2 * (k : ℝ) + 1))
  suffices hM_bound : M_const * supNormUnitInterval p ≤ supNormUnitInterval p.derivative by
    rw [hmax_num, ← Nat.cast_min, hmin_eq]
    rcases le_total (1 / 4 : ℝ) M_const with hc | hc
    · rw [max_eq_right hc]; exact hM_bound
    · rw [max_eq_left hc]; exact hcor1
  have hexp_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  by_cases hk0 : k = 0
  · have hM_const_0 : M_const = (1 / 900 : ℝ) * Real.sqrt (p.natDegree : ℝ) := by
      dsimp only [M_const]; rw [hk0]; simp
    have hconst_cmp : (1 / 900 : ℝ) ≤ 2 / (3 * Real.sqrt (210 * Real.exp 1)) := by
      have hsq : (3 * Real.sqrt (210 * Real.exp 1)) ^ 2 < 1800 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      have hlt : 3 * Real.sqrt (210 * Real.exp 1) < 1800 := by
        nlinarith [Real.sqrt_nonneg (210 * Real.exp 1)]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hp_in_U : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im := by
      intro z hz_mem; refine ⟨hz z hz_mem, ?_⟩
      by_contra hlt; push Not at hlt
      have hpos_card : 0 < rootNegImCount p := by
        rw [rootNegImCount_def, Multiset.card_pos_iff_exists_mem]
        exact ⟨z, Multiset.mem_filter.mpr ⟨hz_mem, hlt⟩⟩
      dsimp only [k] at hk0; omega
    have hkom := remark2_komarov2019_halfDisk_turan hp hp_in_U
    rw [hM_const_0]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_cmp (Real.sqrt_nonneg _)) hM_nonneg).trans hkom.le
  · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_r_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    by_cases hk_big : (10 : ℝ) ^ (-5 : ℤ) * (p.natDegree : ℝ) < (k : ℝ)
    · have h10 : (10 : ℝ) ^ (-5 : ℤ) = (100000 : ℝ)⁻¹ := by norm_num
      rw [h10] at hk_big
      have hratio_lt : ((p.natDegree - k : ℕ) : ℝ) / (2 * (k : ℝ) + 1) < 50000 := by
        rw [div_lt_iff₀ (by positivity)]
        have hsub_le : ((p.natDegree - k : ℕ) : ℝ) ≤ (p.natDegree : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        linarith
      have hsqrt_lt : Real.sqrt (((p.natDegree - k : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) < 225 := by
        have hsq : Real.sqrt (((p.natDegree - k : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) ^ 2 < 225 ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith
        nlinarith [Real.sqrt_nonneg (((p.natDegree - k : ℕ) : ℝ) / (2 * (k : ℝ) + 1))]
      have hM_le_quarter : M_const ≤ 1 / 4 := by dsimp only [M_const]; linarith
      exact (mul_le_mul_of_nonneg_right hM_le_quarter hM_nonneg).trans hcor1
    · push Not at hk_big
      have hnk_cast : ((p.natDegree - k : ℕ) : ℝ) = (p.natDegree : ℝ) - (k : ℝ) :=
        Nat.cast_sub hk_le_n
      have her_cmp : M_const ≤
          (1 / (144 * Real.exp 1)) *
            Real.sqrt (((p.natDegree : ℝ) - (k : ℝ)) / (2 * (k : ℝ))) := by
        dsimp only [M_const]; rw [hnk_cast]
        have hconst_le : (1 / 900 : ℝ) ≤ 1 / (144 * Real.exp 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hsqrt_le := Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left (a := (p.natDegree : ℝ) - (k : ℝ)) (by linarith [hnk_cast])
            (by positivity) (by linarith : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1))
        exact mul_le_mul hconst_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have hcard_U : p.natDegree - k ≤
          (p.roots.filter fun z : ℂ ↦ ‖z‖ ≤ 1 ∧ 0 ≤ z.im).card := by
        have hfilt : p.roots.filter (fun z : ℂ ↦ ¬(z.im < 0)) =
            (p.roots.filter fun z : ℂ ↦ ‖z‖ ≤ 1 ∧ 0 ≤ z.im).filter
              (fun z : ℂ ↦ ¬(z.im < 0)) := by
          rw [Multiset.filter_filter]
          exact Multiset.filter_congr fun z hz_mem ↦
            Iff.intro (fun h ↦ ⟨h, hz z hz_mem, not_lt.mp h⟩) (fun h ↦ h.1)
        have hpart := Multiset.filter_add_not (fun z : ℂ ↦ z.im < 0) p.roots
        have hcard_part : (p.roots.filter fun z : ℂ ↦ z.im < 0).card +
            (p.roots.filter fun z : ℂ ↦ ¬(z.im < 0)).card = p.natDegree := by
          rw [← Multiset.card_add, hpart, (IsAlgClosed.splits p).natDegree_eq_card_roots]
        have hcard_le := Multiset.card_le_card (hfilt.symm ▸ Multiset.filter_le _ _)
        rw [← rootNegImCount_def] at hcard_part
        dsimp only [k]; omega
      exact (mul_le_mul_of_nonneg_right her_cmp hM_nonneg).trans
        (remark2_erdelyi2020_turan hp_ne le_rfl hk_pos hk_big hcard_U)

/-- **Corollary 2 (Sign-sensitive Turán-type inequality on the closed unit disk).**
For any complex polynomial `p` of degree `1 ≤ p.natDegree` whose roots all lie in the closed unit
disk `{z : ℂ | ‖z‖ ≤ 1}`, `supNormUnitInterval p.derivative` is at least
`max (1/4) ((1/900) * √((max n⁺ n⁻ + n₀) / (2 min n⁺ n⁻ + 1))) * supNormUnitInterval p`. -/
theorem corollary2_unitDisk_signed_turan {p : Polynomial ℂ}
    (hp : 1 ≤ p.natDegree) (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1) :
    max (1 / 4 : ℝ)
        ((1 / 900 : ℝ) *
          Real.sqrt (((max (rootPosImCount p) (rootNegImCount p) + rootZeroImCount p : ℕ) : ℝ) /
            (2 * (min (rootPosImCount p) (rootNegImCount p) : ℝ) + 1))) *
        supNormUnitInterval p ≤ supNormUnitInterval p.derivative := by
  rcases le_total (rootNegImCount p) (rootPosImCount p) with hle | hle
  · exact corollary2_of_neg_le_pos hp hz hle
  · let q : Polynomial ℂ := p.map (starRingEnd ℂ)
    have hq_roots : ∀ w ∈ q.roots, ‖w‖ ≤ 1 := by
      intro w hw; rw [roots_map_starRingEnd, Multiset.mem_map] at hw
      obtain ⟨z, hz_mem, rfl⟩ := hw; simpa using hz z hz_mem
    have hq_hle : rootNegImCount q ≤ rootPosImCount q := by
      dsimp only [q]
      rwa [rootNegImCount_map_starRingEnd, rootPosImCount_map_starRingEnd]
    have hq := corollary2_of_neg_le_pos (by simpa [q] using hp) hq_roots hq_hle
    dsimp only [q] at hq
    rwa [rootPosImCount_map_starRingEnd, rootNegImCount_map_starRingEnd,
      rootZeroImCount_map_starRingEnd, max_comm (rootNegImCount p) (rootPosImCount p),
      min_comm (rootNegImCount p : ℝ) (rootPosImCount p : ℝ),
      supNormUnitInterval_map_starRingEnd, supNormUnitInterval_derivative_map_starRingEnd] at hq

end Corollary2SignedTuran

end Papers.arxiv_2209_06689
