module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Basic

/-!
# Fubini Interchange for Inner-Regular Measures on Banach Spaces

Auxiliary bounded-continuity and compact-exhaustion Fubini lemmas for finite inner-regular Borel
measures on a Banach space and its topological dual.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2206_07588

/-- Parametric continuity of an integral against a finite measure under a uniform bound. -/
lemma continuous_integral_of_bound {α β : Type*}
    [TopologicalSpace α] [FirstCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {m : Measure β} [IsFiniteMeasure m] {h : α → β → ℝ}
    (hh_cont : Continuous (Function.uncurry h)) {C : ℝ} (hh_bd : ∀ a b, ‖h a b‖ ≤ C) :
    Continuous (fun a : α ↦ ∫ b : β, h a b ∂m) := by
  refine continuous_iff_seqContinuous.mpr fun u a hua ↦ ?_
  refine tendsto_integral_of_dominated_convergence (fun _ : β ↦ C)
    (fun n ↦ (hh_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun n ↦ ae_of_all _ fun b ↦ hh_bd (u n) b)
    (ae_of_all _ fun b ↦ ?_)
  exact (hh_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hua

/-- Fubini interchange on $B \times B'$ for bounded jointly continuous functions against finite
inner-regular Borel measures, proved by compact exhaustion on $B$ and $B'$. -/
lemma fubini_radon_product {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {m : Measure B} [IsFiniteMeasure m] (hm : m.InnerRegular)
    {𝒲 : Measure (StrongDual ℝ B)} [IsFiniteMeasure 𝒲] (h𝒲_reg : 𝒲.InnerRegular)
    {f : StrongDual ℝ B → B → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_bd : ∀ x' x, |f x' x| ≤ 1)
    {g : StrongDual ℝ B → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ x', |g x'| ≤ C) :
    (∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) =
      ∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲 := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let M : ℝ := (C + 1) * (m.real Set.univ + 𝒲.real Set.univ + 2)
  have hM_pos : 0 < M := by
    have : 0 ≤ m.real Set.univ := ENNReal.toReal_nonneg
    have : 0 ≤ 𝒲.real Set.univ := ENNReal.toReal_nonneg
    positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have : m.InnerRegular := hm
  have : 𝒲.InnerRegular := h𝒲_reg
  obtain ⟨K, _, hK, hK_diff⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top m _)
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨K', _, hK', hK'_diff⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top 𝒲 _)
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hKc_le : m.real Kᶜ ≤ δ := by
    have h1 : m Kᶜ < ENNReal.ofReal δ := by simpa [Set.compl_eq_univ_sdiff] using hK_diff
    calc m.real Kᶜ
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
      _ = δ := ENNReal.toReal_ofReal hδ_pos.le
  have hK'c_le : 𝒲.real K'ᶜ ≤ δ := by
    have h1 : 𝒲 K'ᶜ < ENNReal.ofReal δ := by simpa [Set.compl_eq_univ_sdiff] using hK'_diff
    calc 𝒲.real K'ᶜ
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
      _ = δ := ENNReal.toReal_ofReal hδ_pos.le
  have h_fg_bd (x' : StrongDual ℝ B) (x : B) : |f x' x * g x'| ≤ C := by
    rw [abs_mul]
    nlinarith [hf_bd x' x, hg_bd x', abs_nonneg (f x' x), abs_nonneg (g x')]
  have h_swap_compact :
      (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m) =
        ∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲 := by
    have : SecondCountableTopology K := hK.isSeparable.secondCountableTopology
    have : SecondCountableTopology K' := hK'.isSeparable.secondCountableTopology
    let mK : Measure K := m.comap Subtype.val
    let WK' : Measure K' := 𝒲.comap Subtype.val
    have : IsFiniteMeasure mK :=
      ⟨by rw [Measure.comap_apply Subtype.val Subtype.val_injective
            (fun s hs ↦ hK.measurableSet.subtype_image hs) m MeasurableSet.univ]
          exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top m Set.univ)⟩
    have : IsFiniteMeasure WK' :=
      ⟨by rw [Measure.comap_apply Subtype.val Subtype.val_injective
            (fun s hs ↦ hK'.measurableSet.subtype_image hs) 𝒲 MeasurableSet.univ]
          exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top 𝒲 Set.univ)⟩
    have hL : (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m) =
        ∫ u : K, ∫ v : K', f v.1 u.1 * g v.1 ∂WK' ∂mK := by
      rw [← integral_subtype_comap hK.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [← integral_subtype_comap hK'.measurableSet]
    have hR : (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲) =
        ∫ v : K', (∫ u : K, f v.1 u.1 ∂mK) * g v.1 ∂WK' := by
      rw [← integral_subtype_comap hK'.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [← integral_subtype_comap hK.measurableSet]
    rw [hL, hR]
    have hint_prod : Integrable
        (Function.uncurry fun (u : K) (v : K') ↦ f v.1 u.1 * g v.1) (mK.prod WK') := by
      refine Integrable.mono' (integrable_const C) ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (by fun_prop : Continuous fun p : K × K' ↦
          f p.2.1 p.1.1 * g p.2.1).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact h_fg_bd p.2.1 p.1.1
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [integral_mul_const]
  have hint_in1 (x : B) : Integrable (fun x' : StrongDual ℝ B ↦ f x' x * g x') 𝒲 :=
    Integrable.of_bound (by fun_prop) C (ae_of_all _ fun x' ↦ by
      rw [Real.norm_eq_abs]; exact h_fg_bd x' x)
  have hint_out1 : Integrable (fun x : B ↦ ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲) m := by
    refine Integrable.of_bound ?_ (C * 𝒲.real Set.univ) (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_integral_of_bound
        ((hf_cont.comp (continuous_snd.prodMk continuous_fst)).mul
          (hg_cont.comp continuous_snd))
        (fun x x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).aestronglyMeasurable
    · exact (norm_integral_le_of_norm_le_const (C := C)
        (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).trans_eq
          (by ring)
  have hint_f_m (x' : StrongDual ℝ B) : Integrable (fun x : B ↦ f x' x) m :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hf_bd x' x)
  have hint_out2 : Integrable (fun x' : StrongDual ℝ B ↦ (∫ x : B, f x' x ∂m) * g x') 𝒲 := by
    refine Integrable.of_bound ?_ (m.real Set.univ * C) (ae_of_all _ fun x' ↦ ?_)
    · exact ((continuous_integral_of_bound hf_cont
          (fun x' x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).mul
        hg_cont).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∫ x : B, f x' x ∂m| ≤ m.real Set.univ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).trans_eq (by simp)
      nlinarith [hg_bd x', abs_nonneg (∫ x : B, f x' x ∂m), abs_nonneg (g x')]
  have h_err1 : |(∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) -
      (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m)| ≤
      C * 𝒲.real Set.univ * δ + m.real Set.univ * C * δ := by
    have h1 : (∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) =
        (∫ x in K, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) +
        (∫ x in Kᶜ, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) :=
      (integral_add_compl hK.measurableSet hint_out1).symm
    have h2 (x : B) : (∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲) =
        (∫ x' in K', f x' x * g x' ∂𝒲) + (∫ x' in K'ᶜ, f x' x * g x' ∂𝒲) :=
      (integral_add_compl hK'.measurableSet (hint_in1 x)).symm
    have h3 : (∫ x in K, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) =
        (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m) +
        (∫ x in K, ∫ x' in K'ᶜ, f x' x * g x' ∂𝒲 ∂m) := by
      simp_rw [h2]
      refine integral_add ?_ ?_
      · refine Integrable.of_bound ?_ (C * 𝒲.real K') (ae_of_all _ fun x ↦ ?_)
        · exact (continuous_integral_of_bound (m := 𝒲.restrict K')
            ((hf_cont.comp (continuous_snd.prodMk continuous_fst)).mul
              (hg_cont.comp continuous_snd))
            (fun x x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).aestronglyMeasurable
        · exact (norm_integral_le_of_norm_le_const (C := C)
            (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).trans_eq
              (by simp [Measure.real])
      · refine Integrable.of_bound ?_ (C * 𝒲.real K'ᶜ) (ae_of_all _ fun x ↦ ?_)
        · exact (continuous_integral_of_bound (m := 𝒲.restrict K'ᶜ)
            ((hf_cont.comp (continuous_snd.prodMk continuous_fst)).mul
              (hg_cont.comp continuous_snd))
            (fun x x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).aestronglyMeasurable
        · exact (norm_integral_le_of_norm_le_const (C := C)
            (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).trans_eq
              (by simp [Measure.real])
    rw [h1, h3]
    have hdiff : (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m) +
        (∫ x in K, ∫ x' in K'ᶜ, f x' x * g x' ∂𝒲 ∂m) +
        (∫ x in Kᶜ, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) -
        (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m) =
        (∫ x in Kᶜ, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) +
        (∫ x in K, ∫ x' in K'ᶜ, f x' x * g x' ∂𝒲 ∂m) := by ring
    rw [hdiff]
    calc |(∫ x in Kᶜ, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) +
          (∫ x in K, ∫ x' in K'ᶜ, f x' x * g x' ∂𝒲 ∂m)|
      _ ≤ |∫ x in Kᶜ, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m| +
          |∫ x in K, ∫ x' in K'ᶜ, f x' x * g x' ∂𝒲 ∂m| := abs_add_le _ _
      _ ≤ (C * 𝒲.real Set.univ) * m.real Kᶜ + (C * 𝒲.real K'ᶜ) * m.real K := by
        gcongr
        · rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top m Kᶜ)
            fun x _ ↦ norm_integral_le_of_norm_le_const (C := C)
              (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)
        · rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top m K)
            fun x _ ↦ (norm_integral_le_of_norm_le_const (C := C)
              (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact h_fg_bd x' x)).trans_eq
                (by simp [Measure.real])
      _ ≤ (C * 𝒲.real Set.univ) * δ + (C * δ) * m.real Set.univ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hKc_le (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hK'c_le hC)
            (ENNReal.toReal_mono (measure_ne_top m _) (measure_mono (Set.subset_univ K)))
            measureReal_nonneg (by positivity))
      _ = C * 𝒲.real Set.univ * δ + m.real Set.univ * C * δ := by ring
  have h_err2 : |(∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) -
      (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲)| ≤
      m.real Set.univ * C * δ + C * 𝒲.real Set.univ * δ := by
    have h1 : (∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) =
        (∫ x' in K', (∫ x : B, f x' x ∂m) * g x' ∂𝒲) +
        (∫ x' in K'ᶜ, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) :=
      (integral_add_compl hK'.measurableSet hint_out2).symm
    have h2 (x' : StrongDual ℝ B) : (∫ x : B, f x' x ∂m) * g x' =
        (∫ x in K, f x' x ∂m) * g x' + (∫ x in Kᶜ, f x' x ∂m) * g x' := by
      rw [← integral_add_compl hK.measurableSet (hint_f_m x'), add_mul]
    have h3 : (∫ x' in K', (∫ x : B, f x' x ∂m) * g x' ∂𝒲) =
        (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲) +
        (∫ x' in K', (∫ x in Kᶜ, f x' x ∂m) * g x' ∂𝒲) := by
      simp_rw [h2]
      refine integral_add ?_ ?_
      · refine Integrable.of_bound ?_ (m.real K * C) (ae_of_all _ fun x' ↦ ?_)
        · exact ((continuous_integral_of_bound (m := m.restrict K) hf_cont
              (fun x' x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).mul
            hg_cont).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have hb : |∫ x in K, f x' x ∂m| ≤ m.real K := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).trans_eq
                (by simp [Measure.real])
          exact mul_le_mul hb (hg_bd x') (abs_nonneg _) ENNReal.toReal_nonneg
      · refine Integrable.of_bound ?_ (m.real Kᶜ * C) (ae_of_all _ fun x' ↦ ?_)
        · exact ((continuous_integral_of_bound (m := m.restrict Kᶜ) hf_cont
              (fun x' x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).mul
            hg_cont).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have hb : |∫ x in Kᶜ, f x' x ∂m| ≤ m.real Kᶜ := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).trans_eq
                (by simp [Measure.real])
          exact mul_le_mul hb (hg_bd x') (abs_nonneg _) ENNReal.toReal_nonneg
    rw [h1, h3]
    have hdiff : (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲) +
        (∫ x' in K', (∫ x in Kᶜ, f x' x ∂m) * g x' ∂𝒲) +
        (∫ x' in K'ᶜ, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) -
        (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲) =
        (∫ x' in K'ᶜ, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) +
        (∫ x' in K', (∫ x in Kᶜ, f x' x ∂m) * g x' ∂𝒲) := by ring
    rw [hdiff]
    calc |(∫ x' in K'ᶜ, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) +
          (∫ x' in K', (∫ x in Kᶜ, f x' x ∂m) * g x' ∂𝒲)|
      _ ≤ |∫ x' in K'ᶜ, (∫ x : B, f x' x ∂m) * g x' ∂𝒲| +
          |∫ x' in K', (∫ x in Kᶜ, f x' x ∂m) * g x' ∂𝒲| := abs_add_le _ _
      _ ≤ (m.real Set.univ * C) * 𝒲.real K'ᶜ + (m.real Kᶜ * C) * 𝒲.real K' := by
        gcongr
        · rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top 𝒲 K'ᶜ) fun x' _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hb : |∫ x : B, f x' x ∂m| ≤ m.real Set.univ := by
              rw [← Real.norm_eq_abs]
              exact (norm_integral_le_of_norm_le_const (C := 1)
                (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).trans_eq
                  (by simp)
            exact mul_le_mul hb (hg_bd x') (abs_nonneg _) ENNReal.toReal_nonneg
        · rw [← Real.norm_eq_abs]
          exact norm_setIntegral_le_of_norm_le_const (measure_lt_top 𝒲 K') fun x' _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hb : |∫ x in Kᶜ, f x' x ∂m| ≤ m.real Kᶜ := by
              rw [← Real.norm_eq_abs]
              exact (norm_integral_le_of_norm_le_const (C := 1)
                (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x' x)).trans_eq
                  (by simp [Measure.real])
            exact mul_le_mul hb (hg_bd x') (abs_nonneg _) ENNReal.toReal_nonneg
      _ ≤ (m.real Set.univ * C) * δ + (δ * C) * 𝒲.real Set.univ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hK'c_le (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_right hKc_le hC)
            (ENNReal.toReal_mono (measure_ne_top 𝒲 _) (measure_mono (Set.subset_univ K')))
            measureReal_nonneg (by positivity))
      _ = m.real Set.univ * C * δ + C * 𝒲.real Set.univ * δ := by ring
  calc |(∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) -
        ∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲|
    _ ≤ |(∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m) -
          (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m)| +
        |(∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲) -
          (∫ x' in K', (∫ x in K, f x' x ∂m) * g x' ∂𝒲)| := by
      rw [abs_sub_comm (∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲), ← h_swap_compact]
      exact abs_sub_le (∫ x : B, ∫ x' : StrongDual ℝ B, f x' x * g x' ∂𝒲 ∂m)
        (∫ x in K, ∫ x' in K', f x' x * g x' ∂𝒲 ∂m)
        (∫ x' : StrongDual ℝ B, (∫ x : B, f x' x ∂m) * g x' ∂𝒲)
    _ ≤ (C * 𝒲.real Set.univ * δ + m.real Set.univ * C * δ) +
        (m.real Set.univ * C * δ + C * 𝒲.real Set.univ * δ) := add_le_add h_err1 h_err2
    _ ≤ 2 * M * δ := by
      dsimp only [M]
      have h1 : 0 ≤ (m.real Set.univ + 𝒲.real Set.univ + 2) * δ := by positivity
      have h2 : 0 ≤ m.real Set.univ := ENNReal.toReal_nonneg
      have h3 : 0 ≤ 𝒲.real Set.univ := ENNReal.toReal_nonneg
      nlinarith
    _ = ε := mul_div_cancel₀ ε (mul_ne_zero two_ne_zero hM_pos.ne')

end Papers.arxiv_2206_07588
