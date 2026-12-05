module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_11094.DyadicUniform
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Noncentral Distribution Mixtures from Symmetric Antitone Densities

Formalization of the Khintchine/Shepp symmetric uniform-mixture representation, Theorem 4
(`\label{thm:noncentral1}`), Example 5 (`\label{ex:dexp}`, Eqs. (10)–(11)), and the Cauchy
corollaries from Section 2 and the Appendix (Eqs. (31)–(32)) of Ludwig Baringhaus and Rudolf
Grübel, *Discrete mixture representations of parametric distribution families: geometry and
statistics* (`arXiv:2206.11094v1`).

## Main declarations

- **Khintchine/Shepp representation (Appendix Eqs. (31)–(32))**:
  `exists_uniform_mixture_of_symmetric_antitone_density`.
- **Theorem 4 (`\label{thm:noncentral1}`)**:
  `hasDiscreteMixtureRepr_noncentral_shift`,
  `hasDiscreteMixtureRepr_noncentral_abs`,
  `hasDiscreteMixtureRepr_noncentral_sq`.
- **Example 5 (`\label{ex:dexp}`, Eqs. (10)–(11)) & Cauchy corollaries**:
  `laplaceMeasure_eq_bind_gamma_uniform`,
  `noncentral_laplace_eq_bind_gamma`,
  `uniformMeasure_symm_map_abs_add`,
  `hasDiscreteMixtureRepr_noncentral_laplace_abs`,
  `hasDiscreteMixtureRepr_noncentral_laplace_sq`,
  `hasDiscreteMixtureRepr_noncentral_cauchy_abs`,
  `hasDiscreteMixtureRepr_noncentral_cauchy_sq`.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
- Section 2 (`lines 464–485`) & Appendix (`lines 1415–1453`), Theorem 4 (`\label{thm:noncentral1}`),
  Appendix Eqs. (31)–(32) (`\label{eq:reprsymm}`, `\label{eq:reprshift}`):
  `exists_uniform_mixture_of_symmetric_antitone_density`,
  `hasDiscreteMixtureRepr_noncentral_shift`, `hasDiscreteMixtureRepr_noncentral_abs`,
  `hasDiscreteMixtureRepr_noncentral_sq`.
- Section 2 (`lines 482–505`), Example 5 (`\label{ex:dexp}`), Eqs. (10)–(11) (`\label{eq:dexp}`,
  `\label{eq:dexp0}`):
  `laplaceMeasure_eq_bind_gamma_uniform`, `noncentral_laplace_eq_bind_gamma`,
  `uniformMeasure_symm_map_abs_add`, `hasDiscreteMixtureRepr_noncentral_laplace_abs`,
  `hasDiscreteMixtureRepr_noncentral_laplace_sq`,
  `hasDiscreteMixtureRepr_noncentral_cauchy_abs`,
  `hasDiscreteMixtureRepr_noncentral_cauchy_sq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology ProbabilityTheory

/-! ### Khintchine/Shepp representation and noncentral discrete mixtures -/

private def rightReg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then sSup (f '' Set.Ioi x) else 0

private lemma rightReg_nonneg {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ rightReg f x := by
  by_cases hx : 0 < x
  · rw [rightReg, ite_eq_left hx]; exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact hf0 t)
  · rw [rightReg, ite_eq_right hx]

private lemma rightReg_le {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) : rightReg f x ≤ f x := by
  rw [rightReg, ite_eq_left hx]
  exact csSup_le ⟨f (x + 1), x + 1, lt_add_one x, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hf_anti hx (lt_trans hx ht) (le_of_lt ht))

private lemma rightReg_antitoneOn {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    AntitoneOn (rightReg f) (Set.Ioi 0) := by
  intro x hx y hy hxy; rw [rightReg]
  conv_lhs => rw [ite_eq_left (Set.mem_Ioi.mp hy)]
  rw [rightReg, ite_eq_left (Set.mem_Ioi.mp hx)]
  refine csSup_le_csSup ⟨f x, ?_⟩ ⟨f (y + 1), y + 1, lt_add_one y, rfl⟩
    (Set.image_mono (Set.Ioi_subset_Ioi hxy))
  rintro _ ⟨t, ht, rfl⟩; exact hf_anti hx (lt_trans hx ht) (le_of_lt ht)

private lemma rightReg_ae_eq_Ioi {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi 0), rightReg f x = f x := by
  have hcount_n : ∀ n : ℕ, Set.Countable {x : ℝ | ((n + 1 : ℝ)⁻¹) < x ∧ rightReg f x ≠ f x} := by
    intro n; let c : ℝ := (n + 1 : ℝ)⁻¹; have hc : 0 < c := by positivity
    let f_n : ℝ → ℝ := fun x ↦ f (max x c)
    have hf_n_anti : Antitone f_n := fun _ _ hxy ↦
      hf_anti (lt_of_lt_of_le hc (le_max_right _ c))
        (lt_of_lt_of_le hc (le_max_right _ c)) (max_le_max hxy le_rfl)
    refine (hf_n_anti.countable_not_continuousAt).mono ?_
    rintro x ⟨hcx, hne⟩ hcont; apply hne; have hx : 0 < x := lt_trans hc hcx
    refine le_antisymm (rightReg_le hf_anti hx) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont ε hε)
    let t : ℝ := x + min δ 1 / 2; have ht_def : t = x + min δ 1 / 2 := rfl
    have hmpos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hxt : x < t := by linarith [ht_def, hmpos]
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht_def, min_le_left δ 1]
    have hft : |f_n t - f_n x| < ε := by simpa [Real.dist_eq] using hball hdist
    have hft_eq : f_n t = f t := by dsimp [f_n]; rw [max_eq_left (le_trans hcx.le hxt.le)]
    have hfx_eq : f_n x = f x := by dsimp [f_n]; rw [max_eq_left hcx.le]
    have hft_le_sup : f t ≤ rightReg f x := by
      rw [rightReg, ite_eq_left hx]
      exact le_csSup ⟨f x, by rintro _ ⟨u, hu, rfl⟩; exact hf_anti hx (lt_trans hx hu) hu.le⟩
        ⟨t, hxt, rfl⟩
    linarith [(abs_lt.mp hft).1]
  have hcount : Set.Countable {x : ℝ | 0 < x ∧ rightReg f x ≠ f x} :=
    (Set.countable_iUnion hcount_n).mono fun x ⟨hx, hne⟩ ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, by simpa [one_div] using hn, hne⟩
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hae : ∀ᵐ x ∂volume, ¬(0 < x ∧ rightReg f x ≠ f x) :=
    ae_iff.mpr (by simpa using hcount.measure_zero volume)
  filter_upwards [hae] with x hx hmem; by_contra hne; exact hx ⟨hmem, hne⟩

private lemma neg_max_monotone {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) : Monotone (fun x : ℝ ↦ -f (max x a)) := fun _ _ hxy ↦
  neg_le_neg (hf_anti (lt_of_lt_of_le ha (le_max_right _ a))
    (lt_of_lt_of_le ha (le_max_right _ a)) (max_le_max hxy le_rfl))

private noncomputable def tailStieltjes {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) : StieltjesFunction ℝ :=
  Monotone.stieltjesFunction (neg_max_monotone hf_anti ha)

private lemma tailStieltjes_eq {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    tailStieltjes hf_anti ha x = -rightReg f x := by
  let h : ℝ → ℝ := fun t ↦ -f (max t a); have hh := neg_max_monotone hf_anti ha
  have heq : tailStieltjes hf_anti ha x = hh.stieltjesFunction x := rfl
  rw [heq, hh.stieltjesFunction_eq, hh.rightLim_eq_sInf]
  have himg : h '' Set.Ioi x = -(f '' Set.Ioi x) := by
    ext y; simp only [Set.mem_image, Set.mem_neg, Set.mem_Ioi, h]
    exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, by rw [max_eq_left (le_trans hx ht.le)] at hy; linarith⟩,
      fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, by rw [max_eq_left (le_trans hx ht.le)]; linarith⟩⟩
  rw [himg, Real.sInf_neg, rightReg, ite_eq_left (lt_of_lt_of_le ha hx)]

private lemma tailStieltjes_tendsto_atBot {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) : Tendsto (tailStieltjes hf_anti ha) atBot (𝓝 (-f a)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot a] with x hx
  let h : ℝ → ℝ := fun t ↦ -f (max t a); have hh := neg_max_monotone hf_anti ha
  have heq : tailStieltjes hf_anti ha x = hh.stieltjesFunction x := rfl
  rw [heq, hh.stieltjesFunction_eq, hh.rightLim_eq_sInf]
  have hle : ∀ y ∈ h '' Set.Ioi x, -f a ≤ y := fun y hy ↦ by
    rcases hy with ⟨t, _, rfl⟩
    exact neg_le_neg (hf_anti ha (lt_of_lt_of_le ha (le_max_right t a)) (le_max_right t a))
  have hmem : -f a ∈ h '' Set.Ioi x :=
    ⟨(x + a) / 2, by simp only [Set.mem_Ioi]; linarith,
      by dsimp [h]; rw [max_eq_right (by linarith)]⟩
  exact (le_antisymm (csInf_le ⟨-f a, hle⟩ hmem) (le_csInf ⟨-f a, hmem⟩ hle)).symm

private lemma tailStieltjes_tendsto_atTop {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hmu1 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ = 1)
    {a : ℝ} (ha : 0 < a) : Tendsto (tailStieltjes hf_anti ha) atTop (𝓝 0) := by
  have hmul : ∀ {y : ℝ}, 0 < y → y * rightReg f y ≤ 1 := fun {y} hy ↦ by
    have henn : ENNReal.ofReal (y * rightReg f y) ≤ ENNReal.ofReal 1 := calc
      ENNReal.ofReal (y * rightReg f y)
          = ENNReal.ofReal (rightReg f y) * volume (Set.Ioc 0 y) := by
            rw [mul_comm, ENNReal.ofReal_mul (rightReg_nonneg hf0 y), Real.volume_Ioc, sub_zero]
      _ = ∫⁻ _t in Set.Ioc 0 y, ENNReal.ofReal (rightReg f y) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Ioc 0 y, ENNReal.ofReal (f t) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
            (le_trans (rightReg_antitoneOn hf_anti ht.1 hy ht.2) (rightReg_le hf_anti ht.1))
      _ ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal 1 := by
          simpa [ENNReal.ofReal_one, withDensity_apply _ MeasurableSet.univ] using hmu1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp henn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy
    rw [tailStieltjes_eq hf_anti ha hy, neg_le_neg_iff]
    calc
      rightReg f y = (y * rightReg f y) * y⁻¹ := by field_simp
      _ ≤ 1 * y⁻¹ := mul_le_mul_of_nonneg_right (hmul hy0) (inv_nonneg.mpr hy0.le)
      _ = y⁻¹ := one_mul _
  · filter_upwards [eventually_ge_atTop a] with y hy
    rw [tailStieltjes_eq hf_anti ha hy]; exact neg_nonpos.mpr (rightReg_nonneg hf0 y)

private lemma exists_tail_measure_of_antitone {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hmu1 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ = 1) :
    ∃ (ρ : Measure ℝ), SFinite ρ ∧ ρ (Set.Iic 0) = 0 ∧
      ∀ {x : ℝ}, 0 < x → ρ (Set.Ioi x) = ENNReal.ofReal (rightReg f x) := by
  let S₀ := tailStieltjes hf_anti (by norm_num : (0 : ℝ) < 1 / 2)
  let Sn : ℕ → StieltjesFunction ℝ := fun n ↦
    tailStieltjes hf_anti (by positivity : (0 : ℝ) < (n + 2 : ℝ)⁻¹)
  let ρ₀ := S₀.measure.restrict (Set.Ioi 1)
  let ρn : ℕ → Measure ℝ := fun n ↦
    (Sn n).measure.restrict (Set.Ioc ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹))
  let ρ := ρ₀ + Measure.sum ρn
  have hS₀_fin : IsFiniteMeasure S₀.measure := S₀.isFiniteMeasure
    (tailStieltjes_tendsto_atBot hf_anti (by norm_num))
    (tailStieltjes_tendsto_atTop hf0 hf_anti hmu1 (by norm_num))
  have hSn_fin : ∀ n, IsFiniteMeasure (Sn n).measure := fun n ↦ (Sn n).isFiniteMeasure
    (tailStieltjes_tendsto_atBot hf_anti (by positivity))
    (tailStieltjes_tendsto_atTop hf0 hf_anti hmu1 (by positivity))
  have hρ₀_fin : IsFiniteMeasure ρ₀ := inferInstance
  have hρn_fin : ∀ n, IsFiniteMeasure (ρn n) := fun n ↦ inferInstance
  have hρn_empty : ∀ (n : ℕ) {u : ℝ}, (n + 1 : ℝ)⁻¹ ≤ u → ρn n (Set.Ioi u) = 0 :=
    fun n {u} hu ↦ by
      rw [Measure.restrict_apply measurableSet_Ioi,
        show Set.Ioi u ∩ Set.Ioc ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) = ∅ from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 _ h2; linarith, measure_empty]
  refine ⟨ρ, inferInstance, ?_, ?_⟩
  · have h0 : ρ₀ (Set.Iic 0) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic, show Set.Iic (0 : ℝ) ∩ Set.Ioi 1 = ∅ from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2; linarith, measure_empty]
    have hn : ∀ n : ℕ, ρn n (Set.Iic 0) = 0 := fun n ↦ by
      rw [Measure.restrict_apply measurableSet_Iic,
        show Set.Iic (0 : ℝ) ∩ Set.Ioc ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) = ∅ from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and]; intro ht0 ht1 _
          have hpos : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
          linarith, measure_empty]
    simp [ρ, Measure.sum_apply _ measurableSet_Iic, h0, hn]
  · intro x hx
    have hS₀_Ioi : ∀ {u : ℝ}, 1 ≤ u → S₀.measure (Set.Ioi u) = ENNReal.ofReal (rightReg f u) :=
      fun {u} hu ↦ by
        have h := S₀.measure_Ioi (tailStieltjes_tendsto_atTop hf0 hf_anti hmu1 (by norm_num)) u
        rwa [tailStieltjes_eq hf_anti (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ u), zero_sub,
          neg_neg] at h
    by_cases hx1 : 1 ≤ x
    · have hdisj_n : ∀ n : ℕ, ρn n (Set.Ioi x) = 0 := fun n ↦
        hρn_empty n (le_trans (inv_le_one_of_one_le₀ (by linarith)) hx1)
      simp only [ρ, add_apply, Measure.sum_apply _ measurableSet_Ioi, hdisj_n, tsum_zero, add_zero,
        ρ₀, Measure.restrict_apply measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx1), hS₀_Ioi hx1]
    · push Not at hx1
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hx
      classical
      have hex : ∃ k : ℕ, (k + 1 : ℝ)⁻¹ ≤ x := ⟨M, by simpa [one_div] using hM.le⟩
      let m := Nat.find hex
      have hm_spec : (m + 1 : ℝ)⁻¹ ≤ x := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hm_spec; norm_num at hm_spec; linarith
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hN_lt : x < (N + 1 : ℝ)⁻¹ := lt_of_not_ge (Nat.find_min hex (m := N) (by omega))
      have hN_le : (N + 2 : ℝ)⁻¹ ≤ x := by convert hm_spec using 2; rw [hN]; push_cast; ring
      have hρ₀_val : ρ₀ (Set.Ioi x) = ENNReal.ofReal (rightReg f 1) := by
        rw [Measure.restrict_apply measurableSet_Ioi,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx1.le), hS₀_Ioi le_rfl]
      have hρn_above : ∀ n > N, ρn n (Set.Ioi x) = 0 := fun n hn ↦ hρn_empty n (le_trans
        (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : N + 2 ≤ n + 1))) hN_le)
      have hρn_below : ∀ n < N, ρn n (Set.Ioi x) =
          ENNReal.ofReal (rightReg f ((n + 2 : ℝ)⁻¹) - rightReg f ((n + 1 : ℝ)⁻¹)) := fun n hn ↦ by
        rw [Measure.restrict_apply measurableSet_Ioi]
        have hsub : Set.Ioc ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) ⊆ Set.Ioi x := fun t ht ↦ by
          have hle : (N + 1 : ℝ)⁻¹ ≤ (n + 2 : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ N + 1))
          exact lt_trans hN_lt (lt_of_le_of_lt hle ht.1)
        rw [Set.inter_eq_right.mpr hsub, StieltjesFunction.measure_Ioc,
          tailStieltjes_eq hf_anti (by positivity) le_rfl,
          tailStieltjes_eq hf_anti (by positivity) (inv_anti₀ (by positivity) (by linarith))]
        ring_nf
      have hρn_at : ρn N (Set.Ioi x) =
          ENNReal.ofReal (rightReg f x - rightReg f ((N + 1 : ℝ)⁻¹)) := by
        have hinter : Set.Ioi x ∩ Set.Ioc ((N + 2 : ℝ)⁻¹) ((N + 1 : ℝ)⁻¹) =
            Set.Ioc x ((N + 1 : ℝ)⁻¹) := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨ht1, _, ht2⟩ ↦ ⟨ht1, ht2⟩,
            fun ⟨ht1, ht2⟩ ↦ ⟨ht1, lt_of_le_of_lt hN_le ht1, ht2⟩⟩
        rw [Measure.restrict_apply measurableSet_Ioi, hinter, StieltjesFunction.measure_Ioc,
          tailStieltjes_eq hf_anti (by positivity) hN_le,
          tailStieltjes_eq hf_anti (by positivity) (le_trans hN_le hN_lt.le)]
        ring_nf
      have hsum_fin : ∑' n, ρn n (Set.Ioi x) = ∑ n ∈ Finset.range (N + 1), ρn n (Set.Ioi x) :=
        tsum_eq_sum fun n hn ↦ hρn_above n (not_lt.mp (Finset.mem_range.not.mp hn))
      rw [add_apply, Measure.sum_apply _ measurableSet_Ioi, hρ₀_val, hsum_fin,
        Finset.sum_range_succ, hρn_at]
      have htel : ∀ k : ℕ, ∑ n ∈ Finset.range k,
          (rightReg f ((n + 2 : ℝ)⁻¹) - rightReg f ((n + 1 : ℝ)⁻¹)) =
          rightReg f ((k + 1 : ℝ)⁻¹) - rightReg f 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
      have hsum_below : ∑ n ∈ Finset.range N, ρn n (Set.Ioi x) =
          ENNReal.ofReal (rightReg f ((N + 1 : ℝ)⁻¹) - rightReg f 1) := by
        rw [Finset.sum_congr rfl (fun n hn ↦ hρn_below n (Finset.mem_range.mp hn)),
          ← ENNReal.ofReal_sum_of_nonneg]
        · rw [htel N]
        · intro n _
          exact sub_nonneg.mpr (rightReg_antitoneOn hf_anti
            (show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity)
            (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity) (inv_anti₀ (by positivity) (by linarith)))
      have hnn1 : 0 ≤ rightReg f 1 := rightReg_nonneg hf0 1
      have hnn2 : 0 ≤ rightReg f ((N + 1 : ℝ)⁻¹) - rightReg f 1 :=
        sub_nonneg.mpr (rightReg_antitoneOn hf_anti (show (0 : ℝ) < (N + 1 : ℝ)⁻¹ by positivity)
          zero_lt_one (inv_le_one_of_one_le₀ (by linarith)))
      have hnn3 : 0 ≤ rightReg f x - rightReg f ((N + 1 : ℝ)⁻¹) :=
        sub_nonneg.mpr (rightReg_antitoneOn hf_anti hx (show (0 : ℝ) < (N + 1 : ℝ)⁻¹ by positivity)
          hN_lt.le)
      rw [hsum_below, ← ENNReal.ofReal_add hnn2 hnn3,
        ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 hnn3)]
      ring_nf

/-- Every symmetric probability measure `μ` on `ℝ` with a nonnegative measurable Lebesgue density
`f` that is antitone on `(0, ∞)` is a scale mixture of centered uniform distributions
`uniformMeasure (-y) y` with a mixing probability measure `ν` supported on `(0, ∞)`. -/
theorem exists_uniform_mixture_of_symmetric_antitone_density {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsymm : μ.map (fun x ↦ -x) = μ)
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    ∃ (ν : Measure ℝ), IsProbabilityMeasure ν ∧ ν (Set.Iic 0) = 0 ∧
      μ = ν.bind (fun y ↦ uniformMeasure (-y) y) := by
  have hmu1 : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ = 1 := by
    rw [← hμ]; exact measure_univ
  obtain ⟨ρ, hρ_sfin, hρ_nonpos, hρ_Ioi⟩ := exists_tail_measure_of_antitone hf0 hf_anti hmu1
  let ν : Measure ℝ := ρ.withDensity (fun y ↦ ENNReal.ofReal (2 * y))
  have hν_nonpos : ν (Set.Iic 0) = 0 := withDensity_absolutelyContinuous ρ _ hρ_nonpos
  have hK_meas : Measurable (fun y : ℝ ↦ uniformMeasure (-y) y) :=
    measurable_uniformMeasure.comp (measurable_neg.prodMk measurable_id)
  have hsymm_f : (fun x ↦ f (-x)) =ᵐ[volume] f := by
    have hmap : μ.map (fun x ↦ -x) = volume.withDensity (fun x ↦ ENNReal.ofReal (f (-x))) := by
      rw [hμ]; simpa [Measure.map_neg_eq_self] using MeasurableEquiv.map_withDensity
        (MeasurableEquiv.neg ℝ) volume (fun x ↦ ENNReal.ofReal (f x))
    rw [hmap, hμ] at hsymm
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite
      ((hfm.comp measurable_neg).ennreal_ofReal.aemeasurable)
      hfm.ennreal_ofReal.aemeasurable).mp hsymm] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hf0 (-x)) (hf0 x)).mp hx
  have hg_abs : (fun x ↦ ENNReal.ofReal (rightReg f |x|)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (f x)) := by
    have hpos : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), rightReg f |x| = f x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, rightReg_ae_eq_Ioi hf_anti] with x hx hgx
      simpa [abs_of_pos (Set.mem_Ioi.mp hx)] using hgx
    have hneg : ∀ᵐ x ∂volume.restrict (Set.Iio 0), rightReg f |x| = f x := by
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ)
          (volume.restrict (Set.Iio 0)) (volume.restrict (Set.Ioi 0)) :=
        ⟨measurable_neg, by
          rw [← show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 from by ext; simp,
            ← Measure.restrict_map measurable_neg measurableSet_Ioi, Measure.map_neg_eq_self]⟩
      filter_upwards [ae_restrict_mem measurableSet_Iio,
        hmp.quasiMeasurePreserving.ae (rightReg_ae_eq_Ioi hf_anti),
        ae_restrict_of_ae hsymm_f] with x hx h1 h2
      rw [abs_of_neg (Set.mem_Iio.mp hx), h1, h2]
    have hae_ne : ∀ᵐ x ∂volume, x ∈ Set.Ioi (0 : ℝ) ∪ Set.Iio 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, not_or, not_lt,
        Set.mem_singleton_iff] at hx ⊢
      exact le_antisymm hx.1 hx.2
    filter_upwards [hae_ne, (ae_restrict_iff' measurableSet_Ioi).mp hpos,
      (ae_restrict_iff' measurableSet_Iio).mp hneg] with x hne hp hn
    rcases hne with hxp | hxn
    · rw [hp hxp]
    · rw [hn hxn]
  have hbind : μ = ν.bind (fun y ↦ uniformMeasure (-y) y) := by
    ext A hA; symm
    rw [Measure.bind_apply hA hK_meas.aemeasurable]
    have hg_meas : Measurable (fun y : ℝ ↦ uniformMeasure (-y) y A) :=
      (Measure.measurable_coe hA).comp hK_meas
    change ∫⁻ y, uniformMeasure (-y) y A ∂ρ.withDensity (fun y ↦ ENNReal.ofReal (2 * y)) = μ A
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (2 * y)).aemeasurable
      hg_meas.aemeasurable]
    have hkernel_eq : ∀ y : ℝ, ENNReal.ofReal (2 * y) * uniformMeasure (-y) y A =
        ∫⁻ x in A, (Set.Ioi |x|).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := fun y ↦ by
      by_cases hy : 0 < y
      · have h2y : 0 < 2 * y := by linarith
        rw [uniformMeasure_apply, show y - -y = 2 * y by ring, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2y).ne' ENNReal.ofReal_ne_top, one_mul,
          measure_congr
            (ae_eq_set_inter (Eventually.of_forall fun _ ↦ Iff.rfl : A =ᵐ[volume] A)
              Ioo_ae_eq_Ioc).symm,
          Set.inter_comm, ← Measure.restrict_apply measurableSet_Ioo,
          ← setLIntegral_one (μ := volume.restrict A) (Set.Ioo (-y) y),
          ← lintegral_indicator measurableSet_Ioo]
        refine setLIntegral_congr_fun hA fun x _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi, abs_lt]
      · have hy0 : y ≤ 0 := le_of_not_gt hy
        rw [ENNReal.ofReal_eq_zero.mpr (by linarith), zero_mul]
        symm
        rw [setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) hA fun x _ ↦ by
          simp [show y ∉ Set.Ioi |x| from by simp [le_trans hy0 (abs_nonneg x)]], lintegral_zero]
    simp_rw [Pi.mul_apply, hkernel_eq]
    have hjoint_meas : Measurable
        (fun p : ℝ × ℝ ↦ (Set.Ioi |p.2|).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) := by
      change Measurable fun p : ℝ × ℝ ↦ if |p.2| < p.1 then (1 : ℝ≥0∞) else 0
      exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_fst)
        measurable_const measurable_const
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y, (Set.Ioi |x|).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂ρ) =
        ρ (Set.Ioi |x|) := fun x ↦ by
      rw [lintegral_indicator measurableSet_Ioi, lintegral_one,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp_rw [hinner]
    rw [hμ, withDensity_apply _ hA]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0, hg_abs] with x hx0 hgfx _
    rw [hρ_Ioi (abs_pos.mpr hx0), hgfx]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hbind, Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable] at h1
    have hae : ∀ᵐ y ∂ν, uniformMeasure (-y) y Set.univ = 1 := by
      have hpos : ∀ᵐ y ∂ν, 0 < y := by rw [ae_iff]; convert hν_nonpos using 2; ext y; simp
      filter_upwards [hpos] with y hy
      exact (isProbabilityMeasure_uniformMeasure (by linarith : -y < y)).measure_univ
    rwa [lintegral_congr_ae hae, lintegral_one] at h1
  exact ⟨ν, hν_prob, hν_nonpos, hbind⟩

/-- For a symmetric probability measure `μ` on `ℝ` with a nonnegative measurable Lebesgue density
antitone on `(0, ∞)`, the location family `θ ↦ μ.map (fun x ↦ x + θ)` admits a discrete mixture
representation. -/
theorem hasDiscreteMixtureRepr_noncentral_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x ↦ -x) = μ) {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ μ.map (fun x ↦ x + θ)) := by
  obtain ⟨ν, hν_prob, hν_nonpos, hμ_eq⟩ :=
    exists_uniform_mixture_of_symmetric_antitone_density hsymm hf0 hfm hμ hf_anti
  let Θ₀ := {p : ℝ × ℝ // p.1 < p.2}
  let Q : ℤ × ℤ → Measure ℝ := fun km ↦
    uniformMeasure ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)
  let w : Θ₀ → ℤ × ℤ → ℝ := fun p km ↦ dyadicWeight p.1.1 p.1.2 km
  have hQ : ∀ km, IsProbabilityMeasure (Q km) := fun km ↦
    isProbabilityMeasure_uniformMeasure (by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
      push_cast; linarith)
  have hwm : ∀ km, Measurable (fun p : Θ₀ ↦ w p km) := fun km ↦
    (measurable_dyadicWeight km).comp measurable_subtype_coe
  have hP : ∀ p : Θ₀, uniformMeasure p.1.1 p.1.2 =
      Measure.sum (fun km ↦ ENNReal.ofReal (w p km) • Q km) := fun p ↦
    uniformMeasure_eq_sum_dyadic p.2
  let g : ℝ → ℝ → Θ₀ := fun θ y ↦
    ⟨if 0 < y then (θ - y, θ + y) else (0, 1), by split_ifs <;> linarith⟩
  have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦
    (Measurable.ite measurableSet_Ioi ((measurable_const.sub measurable_id).prodMk
      (measurable_const.add measurable_id)) measurable_const).subtype_mk
  let τ : ℝ → Measure Θ₀ := fun θ ↦ ν.map (g θ)
  have hτ_prob : ∀ θ, IsProbabilityMeasure (τ θ) := fun θ ↦
    (Measure.isProbabilityMeasure_map_iff (hg_meas θ).aemeasurable).mpr hν_prob
  have hrepr_bind := HasDiscreteMixtureRepr.bind Q hQ w
    (fun p km ↦ dyadicWeight_nonneg p.1.1 p.1.2 km) (fun p ↦ hasSum_dyadicWeight p.2)
    hwm hP τ hτ_prob
  have hK_meas : Measurable (fun y : ℝ ↦ uniformMeasure (-y) y) :=
    measurable_uniformMeasure.comp (measurable_neg.prodMk measurable_id)
  have hU_meas : Measurable (fun p : Θ₀ ↦ uniformMeasure p.1.1 p.1.2) :=
    measurable_uniformMeasure.comp measurable_subtype_coe
  have heq : ∀ θ : ℝ,
      μ.map (fun x ↦ x + θ) = (τ θ).bind (fun p : Θ₀ ↦ uniformMeasure p.1.1 p.1.2) :=
    fun θ ↦ by
      have hbind_eq :
          μ.map (fun x ↦ x + θ) = ν.bind (fun y ↦ uniformMeasure (θ - y) (θ + y)) := by
        rw [hμ_eq, Measure.map_bind hK_meas.aemeasurable (by fun_prop)]
        congr 1; ext y; rw [uniformMeasure_map_add_const, neg_add_eq_sub, add_comm y θ]
      dsimp only [τ]
      rw [hbind_eq, Measure.bind_map (hg_meas θ).aemeasurable hU_meas.aemeasurable]
      refine Measure.bind_congr_right ?_
      have hpos : ∀ᵐ y ∂ν, 0 < y := by
        rw [ae_iff]; convert hν_nonpos using 2; ext y; simp
      filter_upwards [hpos] with y hy; simp [g, hy]
  simpa [heq] using hrepr_bind

/-- For a symmetric probability measure `μ` on `ℝ` with a nonnegative measurable Lebesgue density
antitone on `(0, ∞)`, the absolute noncentral family `θ ↦ μ.map (fun x ↦ |x + θ|)` has a
discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_abs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x ↦ -x) = μ) {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ μ.map (fun x ↦ |x + θ|)) := by
  have hmap := (hasDiscreteMixtureRepr_noncentral_shift hsymm hf0 hfm hμ hf_anti).map
    continuous_abs.measurable
  have heq : (fun θ : ℝ ↦ (μ.map (fun x ↦ x + θ)).map abs) =
      fun θ : ℝ ↦ μ.map (fun x ↦ |x + θ|) :=
    funext fun θ ↦ Measure.map_map continuous_abs.measurable (by fun_prop)
  rwa [heq] at hmap

/-- For a symmetric probability measure `μ` on `ℝ` with a nonnegative measurable Lebesgue density
antitone on `(0, ∞)`, the squared noncentral family `θ ↦ μ.map (fun x ↦ (x + θ) ^ 2)` has a
discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x ↦ -x) = μ) {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ μ.map (fun x ↦ (x + θ) ^ 2)) := by
  have hmap := (hasDiscreteMixtureRepr_noncentral_shift hsymm hf0 hfm hμ hf_anti).map
    (continuous_pow 2).measurable
  have heq : (fun θ : ℝ ↦ (μ.map (fun x ↦ x + θ)).map (fun x ↦ x ^ 2)) =
      fun θ : ℝ ↦ μ.map (fun x ↦ (x + θ) ^ 2) :=
    funext fun θ ↦ Measure.map_map (continuous_pow 2).measurable (by fun_prop)
  rwa [heq] at hmap

/-! ### Double exponential and Cauchy noncentral mixtures -/

/-- The standard double exponential distribution `laplaceMeasure 0 1` is the `gammaMeasure 2 1`
scale mixture of centered uniform laws `uniformMeasure (-y) y`. -/
theorem laplaceMeasure_eq_bind_gamma_uniform :
    laplaceMeasure 0 1 = (gammaMeasure 2 1).bind (fun y ↦ uniformMeasure (-y) y) := by
  have hgamma_prob : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let F : ℝ → ℝ → ℝ≥0∞ := fun y x ↦ pdf.uniformPDF (Set.Ioc (-y) y) x volume
  have hF_meas : Measurable F.uncurry := by
    have hcomp : F.uncurry =
        (fun q : (ℝ × ℝ) × ℝ ↦ pdf.uniformPDF (Set.Ioc q.1.1 q.1.2) q.2 volume) ∘
          (fun p : ℝ × ℝ ↦ ((-p.1, p.1), p.2)) := rfl
    rw [hcomp]
    exact measurable_uncurry_uniformPDF.comp
      (((measurable_neg.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd)
  have hKf : (fun y ↦ uniformMeasure (-y) y) =ᵐ[gammaMeasure 2 1]
      fun y ↦ volume.withDensity (F y) := ae_of_all _ fun _ ↦ uniformMeasure_eq_withDensity
  rw [Measure.bind_eq_withDensity_of_ae_eq (gammaMeasure 2 1) volume hF_meas hKf,
    laplaceMeasure_eq_withDensity]
  congr 1; ext x
  have hae_pos : ∀ᵐ y ∂gammaMeasure 2 1, 0 < y := ae_pos_gammaMeasure 2 1
  have hae_ne : ∀ᵐ y ∂gammaMeasure 2 1, y ≠ |x| := by
    rw [ae_iff]; simp [measure_singleton (μ := gammaMeasure 2 1) |x|]
  have hF_ae : (fun y ↦ F y x) =ᵐ[gammaMeasure 2 1]
      fun y ↦ (Set.Ioi |x|).indicator (fun y ↦ ENNReal.ofReal ((2 * y)⁻¹)) y := by
    filter_upwards [hae_pos, hae_ne] with y hy0 hyne
    by_cases hyx : |x| < y
    · have hmem : x ∈ Set.Ioc (-y) y := ⟨(abs_lt.mp hyx).1, (abs_lt.mp hyx).2.le⟩
      rw [show F y x = pdf.uniformPDF (Set.Ioc (-y) y) x volume from rfl, pdf.uniformPDF_ite,
        ite_eq_left hmem, Real.volume_Ioc, show y - -y = 2 * y by ring,
        Set.indicator_of_mem hyx, ENNReal.ofReal_inv_of_pos (by linarith)]
    · have hnot : x ∉ Set.Ioc (-y) y := fun hmem ↦ by
        rcases (abs_le.mpr ⟨hmem.1.le, hmem.2⟩).eq_or_lt with h_eq | h_lt
        · exact hyne h_eq.symm
        · exact hyx h_lt
      rw [show F y x = pdf.uniformPDF (Set.Ioc (-y) y) x volume from rfl, pdf.uniformPDF_ite,
        ite_eq_right hnot, Set.indicator_of_notMem hyx]
  rw [lintegral_congr_ae hF_ae, lintegral_indicator measurableSet_Ioi,
    gammaMeasure_eq_withDensity_ofReal,
    setLIntegral_withDensity_eq_lintegral_mul₀
      (ProbabilityTheory.measurable_gammaPDFReal 2 1).ennreal_ofReal.aemeasurable
      (by fun_prop) measurableSet_Ioi]
  have hcongr : ∫⁻ y in Set.Ioi |x|,
      ((fun y ↦ ENNReal.ofReal (gammaPDFReal 2 1 y)) *
        fun y ↦ ENNReal.ofReal ((2 * y)⁻¹)) y ∂volume =
      ∫⁻ y in Set.Ioi |x|, ENNReal.ofReal (2⁻¹ * Real.exp (-y)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (abs_nonneg x) hy
    have hgam : gammaPDFReal 2 1 y = y * Real.exp (-y) := by
      rw [gammaPDFReal_of_nonneg hy0.le, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp
    simp only [Pi.mul_apply, hgam]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hint0 : IntegrableOn (fun y : ℝ ↦ 2⁻¹ * Real.exp (-1 * y)) (Set.Ioi |x|) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) |x|).const_mul (2⁻¹ : ℝ)
  have hint : IntegrableOn (fun y : ℝ ↦ 2⁻¹ * Real.exp (-y)) (Set.Ioi |x|) :=
    hint0.congr_fun (fun y _ ↦ by ring_nf) measurableSet_Ioi
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  have hval : ∫ y in Set.Ioi |x|, 2⁻¹ * Real.exp (-y) = laplacePDFReal 0 1 x := by
    have hcomp : (fun y : ℝ ↦ Real.exp (-y)) = fun y ↦ Real.exp (-1 * y) := by ext y; ring_nf
    rw [integral_const_mul, hcomp, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) |x|,
      laplacePDFReal_of_pos zero_lt_one]
    ring_nf
  rw [hval, laplacePDF_eq_ofReal]

/-- The noncentral double exponential law of `|X + θ|` with `X ~ laplaceMeasure 0 1` is the
`gammaMeasure 2 1` mixture of `(uniformMeasure (-y) y).map (fun x ↦ |x + θ|)`. -/
theorem noncentral_laplace_eq_bind_gamma (θ : ℝ) :
    (laplaceMeasure 0 1).map (fun x ↦ |x + θ|) =
      (gammaMeasure 2 1).bind (fun y ↦ (uniformMeasure (-y) y).map (fun x ↦ |x + θ|)) := by
  rw [laplaceMeasure_eq_bind_gamma_uniform]
  exact measure_bind_map (gammaMeasure 2 1)
    (measurable_uniformMeasure.comp (measurable_neg.prodMk measurable_id)).aemeasurable
    (by fun_prop)

/-- For `0 < y` and `0 ≤ θ`, the pushforward `(uniformMeasure (-y) y).map (fun x ↦ |x + θ|)` is
either the single uniform law `uniformMeasure (θ - y) (θ + y)` when `y ≤ θ`, or a convex mixture
of `uniformMeasure 0 (y - θ)` and `uniformMeasure (y - θ) (y + θ)` when `θ < y`. -/
theorem uniformMeasure_symm_map_abs_add {y θ : ℝ} (hy : 0 < y) (hθ : 0 ≤ θ) :
    (uniformMeasure (-y) y).map (fun x ↦ |x + θ|) =
      if y ≤ θ then uniformMeasure (θ - y) (θ + y)
      else ENNReal.ofReal ((y - θ) / y) • uniformMeasure 0 (y - θ) +
        ENNReal.ofReal (θ / y) • uniformMeasure (y - θ) (y + θ) := by
  split_ifs with hyθ
  · have hae : ∀ᵐ x ∂uniformMeasure (-y) y, |x + θ| = x + θ := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
      exact abs_of_nonneg (by linarith [hx.1])
    rw [Measure.map_congr hae, uniformMeasure_map_add_const, neg_add_eq_sub, add_comm y θ]
  · have hθy : θ < y := not_le.mp hyθ
    have hmap_shift : (uniformMeasure (-y) y).map (fun x ↦ |x + θ|) =
        (uniformMeasure (θ - y) (θ + y)).map abs := by
      rw [show θ - y = -y + θ by ring, show θ + y = y + θ by ring,
        ← uniformMeasure_map_add_const (-y) y θ, Measure.map_map continuous_abs.measurable
        (by fun_prop)]
      rfl
    have hm1 : Measurable (ENNReal.ofReal ((y - θ) / y) •
        fun x : ℝ ↦ pdf.uniformPDF (Set.Ioc (0 : ℝ) (y - θ)) x volume) :=
      (@measurable_uniformPDF ℝ _ (Set.Ioc (0 : ℝ) (y - θ)) measurableSet_Ioc volume).const_smul
        (ENNReal.ofReal ((y - θ) / y))
    rw [hmap_shift, uniformMeasure_eq_withDensity,
      map_abs_withDensity (measurable_uniformPDF measurableSet_Ioc volume),
      uniformMeasure_eq_withDensity, uniformMeasure_eq_withDensity,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_add_left hm1]
    refine withDensity_congr_ae ?_
    have hae_ne : ∀ᵐ x ∂volume, x ≠ 0 ∧ x ≠ y - θ ∧ x ≠ y + θ :=
      ((volume : Measure ℝ).ae_ne 0).and
        (((volume : Measure ℝ).ae_ne (y - θ)).and ((volume : Measure ℝ).ae_ne (y + θ)))
    filter_upwards [hae_ne] with x ⟨hx0, hx1, hx2⟩
    have hlen1 : volume (Set.Ioc (θ - y) (θ + y)) = ENNReal.ofReal (2 * y) := by
      rw [Real.volume_Ioc]; ring_nf
    have hlen2 : volume (Set.Ioc (0 : ℝ) (y - θ)) = ENNReal.ofReal (y - θ) := by
      rw [Real.volume_Ioc, sub_zero]
    have hlen3 : volume (Set.Ioc (y - θ) (y + θ)) = ENNReal.ofReal (2 * θ) := by
      rw [Real.volume_Ioc]; ring_nf
    have h2y : 0 < 2 * y := by linarith
    by_cases hxpos : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxpos)]
      by_cases hxy1 : x < y - θ
      · have m1 : x ∈ Set.Ioc (θ - y) (θ + y) := ⟨by linarith, by linarith⟩
        have m2 : -x ∈ Set.Ioc (θ - y) (θ + y) := ⟨by linarith, by linarith⟩
        have m3 : x ∈ Set.Ioc 0 (y - θ) := ⟨hxpos, hxy1.le⟩
        have m4 : x ∉ Set.Ioc (y - θ) (y + θ) := fun h ↦ not_lt_of_ge h.1.le hxy1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pdf.uniformPDF_ite,
          ite_eq_left m1, ite_eq_left m2, ite_eq_left m3, ite_eq_right m4,
          hlen1, hlen2, mul_zero, add_zero]
        rw [ENNReal.ofReal_div_of_pos hy, ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_inv_of_pos hy,
          ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < y - θ),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_inv_of_pos h2y,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
      · have hgt : y - θ < x := lt_of_le_of_ne (not_lt.mp hxy1) hx1.symm
        have m3 : x ∉ Set.Ioc 0 (y - θ) := fun h ↦ not_lt_of_ge h.2 hgt
        have m2 : -x ∉ Set.Ioc (θ - y) (θ + y) := fun h ↦ by linarith [h.1]
        by_cases hxy2 : x < y + θ
        · have hθpos : 0 < θ := by linarith
          have m1 : x ∈ Set.Ioc (θ - y) (θ + y) := ⟨by linarith, by linarith⟩
          have m4 : x ∈ Set.Ioc (y - θ) (y + θ) := ⟨hgt, hxy2.le⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pdf.uniformPDF_ite,
            ite_eq_left m1, ite_eq_right m2, ite_eq_right m3, ite_eq_left m4,
            hlen1, hlen3, mul_zero, zero_add, add_zero]
          rw [ENNReal.ofReal_div_of_pos hy, ENNReal.div_eq_inv_mul,
            ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 2 * θ),
            ← ENNReal.ofReal_inv_of_pos hy,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_inv_of_pos h2y]
          congr 1; field_simp
        · have hgt2 : y + θ < x := lt_of_le_of_ne (not_lt.mp hxy2) hx2.symm
          have m1 : x ∉ Set.Ioc (θ - y) (θ + y) := fun h ↦ by linarith [h.2]
          have m4 : x ∉ Set.Ioc (y - θ) (y + θ) := fun h ↦ by linarith [h.2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pdf.uniformPDF_ite,
            ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4,
            mul_zero, add_zero]
    · have m3 : x ∉ Set.Ioc 0 (y - θ) := fun h ↦ hxpos h.1
      have m4 : x ∉ Set.Ioc (y - θ) (y + θ) :=
        fun h ↦ hxpos (lt_of_le_of_lt (sub_nonneg.mpr hθy.le) h.1)
      simp only [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hxpos),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, pdf.uniformPDF_ite,
        ite_eq_right m3, ite_eq_right m4, mul_zero, add_zero]

private lemma laplace_zero_one_props :
    IsProbabilityMeasure (laplaceMeasure 0 1) ∧
    (laplaceMeasure 0 1).map (fun x ↦ -x) = laplaceMeasure 0 1 ∧
    laplaceMeasure 0 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (laplacePDFReal 0 1 x)) ∧
    AntitoneOn (laplacePDFReal 0 1) (Set.Ioi 0) := by
  refine ⟨isProbabilityMeasure_laplaceMeasure zero_lt_one 0,
    by simpa using laplaceMeasure_map_affine 0 1 0 (c := -1) (by norm_num), ?_,
    fun x hx y hy hxy ↦ ?_⟩
  · rw [laplaceMeasure_eq_withDensity]; congr 1; exact funext (laplacePDF_eq_ofReal 0 1)
  · simp only [laplacePDFReal_of_pos zero_lt_one, sub_zero, abs_of_pos hx, abs_of_pos hy]; gcongr

/-- The absolute noncentral Laplace family `θ ↦ (laplaceMeasure 0 1).map (fun x ↦ |x + θ|)` has a
discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_laplace_abs :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ (laplaceMeasure 0 1).map (fun x ↦ |x + θ|)) := by
  obtain ⟨_, hsymm, hdens, hanti⟩ := laplace_zero_one_props
  exact hasDiscreteMixtureRepr_noncentral_abs hsymm (laplacePDFReal_nonneg 0 1)
    (measurable_laplacePDFReal 0 1) hdens hanti

/-- The squared noncentral Laplace family `θ ↦ (laplaceMeasure 0 1).map (fun x ↦ (x + θ) ^ 2)` has
a discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_laplace_sq :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ (laplaceMeasure 0 1).map (fun x ↦ (x + θ) ^ 2)) := by
  obtain ⟨_, hsymm, hdens, hanti⟩ := laplace_zero_one_props
  exact hasDiscreteMixtureRepr_noncentral_sq hsymm (laplacePDFReal_nonneg 0 1)
    (measurable_laplacePDFReal 0 1) hdens hanti

private lemma cauchy_zero_props {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (cauchyMeasure 0 γ).map (fun x ↦ -x) = cauchyMeasure 0 γ ∧
    cauchyMeasure 0 γ = volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyPDFReal 0 γ x)) ∧
    AntitoneOn (cauchyPDFReal 0 γ) (Set.Ioi 0) := by
  refine ⟨by simpa using cauchyMeasure_map_affine 0 γ 0 (-1),
    cauchyMeasure_of_scale_ne_zero 0 hγ, fun x hx y hy hxy ↦ ?_⟩
  simp only [cauchyPDFReal_def, sub_zero]
  have hpos : 0 < x ^ 2 + (γ : ℝ) ^ 2 := by positivity
  have hsq : x ^ 2 + (γ : ℝ) ^ 2 ≤ y ^ 2 + (γ : ℝ) ^ 2 := by
    have hx0 : 0 ≤ x := hx.le
    gcongr
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hpos).mpr hsq) (by positivity)

/-- For any nonzero scale `γ : ℝ≥0`, the absolute noncentral Cauchy family
`θ ↦ (cauchyMeasure 0 γ).map (fun x ↦ |x + θ|)` has a discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_cauchy_abs {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ (cauchyMeasure 0 γ).map (fun x ↦ |x + θ|)) := by
  obtain ⟨hsymm, hdens, hanti⟩ := cauchy_zero_props hγ
  exact hasDiscreteMixtureRepr_noncentral_abs hsymm (fun x ↦ (cauchyPDF_pos 0 hγ x).le)
    (measurable_cauchyPDFReal 0 γ) hdens hanti

/-- For any nonzero scale `γ : ℝ≥0`, the squared noncentral Cauchy family
`θ ↦ (cauchyMeasure 0 γ).map (fun x ↦ (x + θ) ^ 2)` has a discrete mixture representation. -/
theorem hasDiscreteMixtureRepr_noncentral_cauchy_sq {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasDiscreteMixtureRepr (fun θ : ℝ ↦ (cauchyMeasure 0 γ).map (fun x ↦ (x + θ) ^ 2)) := by
  obtain ⟨hsymm, hdens, hanti⟩ := cauchy_zero_props hγ
  exact hasDiscreteMixtureRepr_noncentral_sq hsymm (fun x ↦ (cauchyPDF_pos 0 hγ x).le)
    (measurable_cauchyPDFReal 0 γ) hdens hanti

end Papers.arxiv_2206_11094
