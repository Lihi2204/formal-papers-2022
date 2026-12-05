module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.SliceBox

import Mathlib.MeasureTheory.Function.Floor

/-!
# Joint Continuity of Slice Box Integrals

This module proves Lemma 1 of Lalancette and Zimmerman
(`arXiv:2204.04336`, lines 221–253): for any univariate density $f \in \mathcal{F}_{[0, 1]}$ and any
nonempty subset $J \subseteq \{1, \dots, d\}$, the slice box integral
$(u_J, w_{-J}) \mapsto \int_{[0, u_J]} c_f(v_J, w_{-J})\,\mathrm{d}v_J$ is jointly continuous in
$u_J \in \mathbb{R}^J$ and $w_{-J} \in \mathbb{R}^{J^c}$.

## Main declarations

* `Papers.arxiv_2204_04336.continuous_sliceBoxIntegral`: joint continuity of `sliceBoxIntegral`
  for every nonempty coordinate subset `J`.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2,
 (lines 221–253).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

private lemma integral_fract_add_Icc_shift_int {f : ℝ → ℝ} (a b c : ℝ) (z : ℤ) :
    (∫ t in Set.Icc a b, f (Int.fract (t + c))) =
      ∫ s in Set.Icc (a + c - (z : ℝ)) (b + c - (z : ℝ)), f (Int.fract s) := by
  let φ : ℝ → ℝ := fun t ↦ t + (c - (z : ℝ))
  have hmp : MeasurePreserving φ volume volume := measurePreserving_add_right volume (c - (z : ℝ))
  have hemb : MeasurableEmbedding φ := (Homeomorph.addRight (c - (z : ℝ))).measurableEmbedding
  have hpre : φ ⁻¹' Set.Icc (a + c - (z : ℝ)) (b + c - (z : ℝ)) = Set.Icc a b := by
    ext t
    simp only [φ, Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hcongr : EqOn (fun t ↦ f (Int.fract (t + c))) (fun t ↦ f (Int.fract (φ t)))
      (Set.Icc a b) := by
    intro t _
    dsimp only [φ]
    have heq : t + c = (t + (c - (z : ℝ))) + (z : ℝ) := by ring
    rw [heq, Int.fract_add_intCast]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, ← hpre,
    hmp.setIntegral_preimage_emb hemb (fun s ↦ f (Int.fract s)) _]

private lemma exists_delta_integral_fract_add_lt {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {a b : ℝ} (c : ℝ), a ≤ b → b - a < η →
      (∫ t in Set.Icc a b, f (Int.fract (t + c))) < ε := by
  have hfin_int : (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f x)) ≠ ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f :=
      ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ hf.nonneg hx
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn hnn, hf.integral_eq_one,
      ENNReal.ofReal_one]
    exact ENNReal.one_ne_top
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) hfin_int
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)).ne'
  let η : ℝ := min (1 / 2) (if δ₀ = ⊤ then 1 / 2 else δ₀.toReal / 2)
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with htop
    · norm_num
    · exact lt_min (by norm_num) (half_pos (ENNReal.toReal_pos hδ₀_pos.ne' htop))
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hη_lt_δ₀ : ENNReal.ofReal η < δ₀ := by
    by_cases htop : δ₀ = ⊤
    · simp [htop]
    · have hle : η ≤ δ₀.toReal / 2 := by
        dsimp only [η]; rw [ite_eq_right htop]; exact min_le_right _ _
      have hpos_r : 0 < δ₀.toReal := ENNReal.toReal_pos hδ₀_pos.ne' htop
      calc ENNReal.ofReal η ≤ ENNReal.ofReal (δ₀.toReal / 2) := ENNReal.ofReal_le_ofReal hle
        _ < ENNReal.ofReal δ₀.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr (by linarith)
        _ = δ₀ := ENNReal.ofReal_toReal htop
  have hμ_bound : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → q - p < η →
      (∫ s in Set.Icc p q, f s) < ε / 2 := by
    intro p q hp0 hpq hq1 hlen
    have hsub : Set.Icc p q ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hp0 hq1
    have hvol_lt : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc p q) < δ₀ := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
      exact ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hlen).trans hη_lt_δ₀
    have hlin_lt := hδ₀ (Set.Icc p q) hvol_lt
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc p q)] f :=
      ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ hf.nonneg (hsub hx)
    have hint_pq : IntegrableOn f (Set.Icc p q) := hf.integrableOn.mono_set hsub
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub,
      ← ofReal_integral_eq_lintegral_ofReal hint_pq hnn] at hlin_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlin_lt
  refine ⟨η, hη_pos, hη_le1, fun {a b} c hab hlen ↦ ?_⟩
  let z : ℤ := ⌊a + c⌋
  let α : ℝ := Int.fract (a + c)
  have hα0 : 0 ≤ α := Int.fract_nonneg (a + c)
  have hα1 : α < 1 := Int.fract_lt_one (a + c)
  have ha_eq : a + c - (z : ℝ) = α := by dsimp only [α, z]; rw [Int.fract]
  have hb_eq : b + c - (z : ℝ) = α + (b - a) := by
    have : (b + c - (z : ℝ)) = (a + c - (z : ℝ)) + (b - a) := by ring
    rw [this, ha_eq]
  rw [integral_fract_add_Icc_shift_int a b c z, ha_eq, hb_eq]
  by_cases hle1 : α + (b - a) ≤ 1
  · have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Icc α (α + (b - a)) → f (Int.fract s) = f s := by
      filter_upwards [Ioo_ae_eq_Icc (a := α) (b := α + (b - a))] with s hs hmem
      have hs_oo := hs.mpr hmem
      rw [Int.fract_eq_self.mpr ⟨by linarith [hs_oo.1], by linarith [hs_oo.2]⟩]
    rw [setIntegral_congr_ae measurableSet_Icc hcongr]
    have hlt := hμ_bound hα0 (by linarith) hle1 (by linarith)
    linarith
  · push Not at hle1
    have hint_full : IntegrableOn (fun s ↦ f (Int.fract s)) (Set.Ioc α (α + (b - a))) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      simpa using integrableOn_fract_add_Icc hf α (α + (b - a)) 0
    have hunion : Set.Ioc α 1 ∪ Set.Ioc 1 (α + (b - a)) = Set.Ioc α (α + (b - a)) :=
      Set.Ioc_union_Ioc_eq_Ioc hα1.le hle1.le
    have hsub_l : Set.Ioc α 1 ⊆ Set.Ioc α (α + (b - a)) := by
      rw [← hunion]; exact Set.subset_union_left
    have hsub_r : Set.Ioc 1 (α + (b - a)) ⊆ Set.Ioc α (α + (b - a)) := by
      rw [← hunion]; exact Set.subset_union_right
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_full.mono_set hsub_l) (hint_full.mono_set hsub_r)]
    have hleft : (∫ s in Set.Ioc α 1, f (Int.fract s)) = ∫ s in Set.Icc α 1, f s := by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [Ioo_ae_eq_Icc (a := α) (b := (1 : ℝ))] with s hs hmem
      have hs_oo := hs.mpr hmem
      rw [Int.fract_eq_self.mpr ⟨by linarith [hs_oo.1], hs_oo.2⟩]
    have hright : (∫ s in Set.Ioc 1 (α + (b - a)), f (Int.fract s)) =
        ∫ y in Set.Icc 0 (α + (b - a) - 1), f y := by
      rw [setIntegral_congr_set Ioc_ae_eq_Icc]
      have hsh := integral_fract_add_Icc_shift_int (f := f) 1 (α + (b - a)) 0 1
      simp only [add_zero, Int.cast_one, sub_self] at hsh
      rw [hsh]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := α + (b - a) - 1)] with y hy hmem
      have hy_oo := hy.mpr hmem
      rw [Int.fract_eq_self.mpr ⟨hy_oo.1.le, by linarith [hy_oo.2]⟩]
    rw [hleft, hright]
    have h1 := hμ_bound hα0 hα1.le le_rfl (by linarith)
    have h2 : α + (b - a) - 1 - 0 < η := by linarith [hα1, hlen]
    have h2b := hμ_bound (p := 0) (q := α + (b - a) - 1) le_rfl (by linarith)
      (by linarith [hα1, hlen, hη_le1]) h2
    linarith

private lemma slab_integral_bound_fin {k : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (c : ℝ) {M : ℝ} (hM : 1 ≤ M) (a b : Fin (k + 1) → ℝ) (j₀ : Fin (k + 1))
    (ha : ∀ j : Fin (k + 1), -M ≤ a j) (hb : ∀ j : Fin (k + 1), b j ≤ M)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ}
    (hη_slab : ∀ {p q : ℝ} (c' : ℝ), p ≤ q → q - p < η →
      (∫ t in Set.Icc p q, f (Int.fract (t + c'))) <
        ε / ((2 * M) ^ k + 1)) :
    a j₀ ≤ b j₀ → b j₀ - a j₀ < η →
      (∫ v in Set.univ.pi fun j : Fin (k + 1) ↦ Set.Icc (a j) (b j),
        f (Int.fract ((∑ j : Fin (k + 1), v j) + c))) ≤ ε := by
  intro habj hlenj
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j₀
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j₀).symm
  let B' : Set (Fin k → ℝ) :=
    Set.univ.pi fun j : Fin k ↦ Set.Icc (a (j₀.succAbove j)) (b (j₀.succAbove j))
  have hpre : e.symm ⁻¹' (Set.univ.pi fun j : Fin (k + 1) ↦ Set.Icc (a j) (b j)) =
      Set.Icc (a j₀) (b j₀) ×ˢ B' := by
    ext ⟨t, w⟩
    simp only [e, B', Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Set.mem_univ_pi, Set.mem_prod, j₀.forall_iff_succAbove,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hint : Integrable
      (fun p : ℝ × (Fin k → ℝ) ↦ f (Int.fract ((∑ j : Fin (k + 1), e.symm p j) + c)))
      ((volume.restrict (Set.Icc (a j₀) (b j₀))).prod (volume.restrict B')) := by
    rw [Measure.prod_restrict, ← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (integrableOn_fract_sum_box (k + 1) hf c a b)
  have : IsFiniteMeasure (volume.restrict (Set.Icc (a j₀) (b j₀))) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict B') :=
    ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ by simp⟩
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
    (fun v : Fin (k + 1) → ℝ ↦ f (Int.fract ((∑ j : Fin (k + 1), v j) + c))) _,
    hpre, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have hinner : ∀ w : Fin k → ℝ,
      (∫ t in Set.Icc (a j₀) (b j₀), f (Int.fract ((∑ j : Fin (k + 1), e.symm (t, w) j) + c))) ≤
        ε / ((2 * M) ^ k + 1) := by
    intro w
    have hsimp : (fun t : ℝ ↦ f (Int.fract ((∑ j : Fin (k + 1), e.symm (t, w) j) + c))) =
        fun t : ℝ ↦ f (Int.fract (t + ((∑ j : Fin k, w j) + c))) := by
      ext t
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, add_assoc]
    rw [hsimp]
    exact (hη_slab ((∑ j : Fin k, w j) + c) habj hlenj).le
  have hconst_int : IntegrableOn (fun _ : Fin k → ℝ ↦ ε / ((2 * M) ^ k + 1)) B' :=
    integrableOn_const (by rw [volume_pi_pi]; exact ENNReal.prod_ne_top fun _ _ ↦ by simp)
  have hmono := setIntegral_mono_on hint.integral_prod_right hconst_int
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (fun w _ ↦ hinner w)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_pi_pi] at hmono
  have hvol_le : (∏ j : Fin k,
      volume (Set.Icc (a (j₀.succAbove j)) (b (j₀.succAbove j)))).toReal ≤ (2 * M) ^ k + 1 := by
    by_cases hneg : ∃ j : Fin k, b (j₀.succAbove j) < a (j₀.succAbove j)
    · obtain ⟨j, hj⟩ := hneg
      have hzero : ∏ j : Fin k,
          volume (Set.Icc (a (j₀.succAbove j)) (b (j₀.succAbove j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.le])
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · push Not at hneg
      rw [ENNReal.toReal_prod]
      have hle_prod : (∏ j : Fin k,
          (volume (Set.Icc (a (j₀.succAbove j)) (b (j₀.succAbove j)))).toReal) ≤
          ∏ _j : Fin k, (2 * M) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ ?_
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hneg j))]
        linarith [ha (j₀.succAbove j), hb (j₀.succAbove j)]
      rw [Finset.prod_const, Finset.card_fin] at hle_prod
      linarith
  refine hmono.trans ?_
  calc (∏ j : Fin k, volume (Set.Icc (a (j₀.succAbove j)) (b (j₀.succAbove j)))).toReal *
        (ε / ((2 * M) ^ k + 1))
    _ ≤ ((2 * M) ^ k + 1) * (ε / ((2 * M) ^ k + 1)) :=
        mul_le_mul_of_nonneg_right hvol_le (by positivity)
    _ = ε := by field_simp

private lemma box_integral_sub_le_slab {k : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (c : ℝ) (a₁ b₁ a₂ b₂ : Fin (k + 1) → ℝ) (j₀ : Fin (k + 1))
    (hsame : ∀ j : Fin (k + 1), j ≠ j₀ → a₁ j = a₂ j ∧ b₁ j = b₂ j)
    (hle₁ : a₁ j₀ ≤ b₁ j₀) (hle₂ : a₂ j₀ ≤ b₂ j₀)
    {M : ℝ} (hM : 1 ≤ M)
    (ha₁ : ∀ j : Fin (k + 1), -M ≤ a₁ j) (hb₁ : ∀ j : Fin (k + 1), b₁ j ≤ M)
    (ha₂ : ∀ j : Fin (k + 1), -M ≤ a₂ j) (hb₂ : ∀ j : Fin (k + 1), b₂ j ≤ M)
    {ε η : ℝ} (hε : 0 < ε)
    (hη_slab : ∀ {p q : ℝ} (c' : ℝ), p ≤ q → q - p < η →
      (∫ t in Set.Icc p q, f (Int.fract (t + c'))) < ε / ((2 * M) ^ k + 1))
    (hdiff_a : |a₂ j₀ - a₁ j₀| < η) (hdiff_b : |b₂ j₀ - b₁ j₀| < η) :
    |(∫ v in Set.univ.pi fun j : Fin (k + 1) ↦ Set.Icc (a₂ j) (b₂ j),
        f (Int.fract ((∑ j : Fin (k + 1), v j) + c))) -
      (∫ v in Set.univ.pi fun j : Fin (k + 1) ↦ Set.Icc (a₁ j) (b₁ j),
        f (Int.fract ((∑ j : Fin (k + 1), v j) + c)))| ≤ 2 * ε := by
  let L : ℝ := min (a₁ j₀) (a₂ j₀)
  let R : ℝ := max (b₁ j₀) (b₂ j₀)
  let g : (Fin (k + 1) → ℝ) → ℝ := fun v ↦ f (Int.fract ((∑ j : Fin (k + 1), v j) + c))
  let box (α β : Fin (k + 1) → ℝ) : Set (Fin (k + 1) → ℝ) :=
    Set.univ.pi fun j : Fin (k + 1) ↦ Set.Icc (α j) (β j)
  let aL : Fin (k + 1) → ℝ := Function.update a₁ j₀ L
  let bR : Fin (k + 1) → ℝ := Function.update b₁ j₀ R
  have haL_ge : ∀ j, -M ≤ aL j := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [aL, L] using le_min (ha₁ j) (ha₂ j)
    · simpa [aL, hj] using ha₁ j
  have hbR_le : ∀ j, bR j ≤ M := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [bR, R] using max_le (hb₁ j) (hb₂ j)
    · simpa [bR, hj] using hb₁ j
  have hbound_diff : ∀ {α β : Fin (k + 1) → ℝ},
      (∀ j ≠ j₀, α j = a₁ j ∧ β j = b₁ j) → α j₀ ≤ β j₀ →
      L ≤ α j₀ → β j₀ ≤ R →
      α j₀ - L < η → R - β j₀ < η →
      (∀ j, -M ≤ α j) → (∀ j, β j ≤ M) →
      (∫ v in box aL bR, g v) - (∫ v in box α β, g v) ≤ 2 * ε := by
    intro α β hαβ_eq hαβ hLα hβR hlenL hlenR hαM hβM
    let bL : Fin (k + 1) → ℝ := Function.update b₁ j₀ (α j₀)
    let aR : Fin (k + 1) → ℝ := Function.update a₁ j₀ (β j₀)
    have hcover : box aL bR ⊆ box α β ∪ box aL bL ∪ box aR bR := by
      intro v hv
      rw [Set.mem_univ_pi] at hv
      have hv0 := hv j₀
      simp only [aL, bR, Function.update_self, Set.mem_Icc] at hv0
      by_cases h1 : v j₀ ≤ α j₀
      · left; right
        rw [Set.mem_univ_pi]; intro j
        by_cases hj : j = j₀
        · subst hj; simp only [aL, bL, Function.update_self, Set.mem_Icc]; exact ⟨hv0.1, h1⟩
        · have hvj := hv j
          simp only [aL, bR, Function.update_of_ne hj, Set.mem_Icc] at hvj
          simpa [aL, bL, hj] using hvj
      · by_cases h2 : β j₀ ≤ v j₀
        · right
          rw [Set.mem_univ_pi]; intro j
          by_cases hj : j = j₀
          · subst hj; simp only [aR, bR, Function.update_self, Set.mem_Icc]; exact ⟨h2, hv0.2⟩
          · have hvj := hv j
            simp only [aL, bR, Function.update_of_ne hj, Set.mem_Icc] at hvj
            simpa [aR, bR, hj] using hvj
        · left; left
          rw [Set.mem_univ_pi]; intro j
          by_cases hj : j = j₀
          · subst hj; exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩
          · have hvj := hv j
            simp only [aL, bR, Function.update_of_ne hj, Set.mem_Icc] at hvj
            rw [Set.mem_Icc, (hαβ_eq j hj).1, (hαβ_eq j hj).2]
            exact hvj
    have hint_mid : IntegrableOn g (box α β) := integrableOn_fract_sum_box (k + 1) hf c α β
    have hint_L : IntegrableOn g (box aL bL) := integrableOn_fract_sum_box (k + 1) hf c aL bL
    have hint_R : IntegrableOn g (box aR bR) := integrableOn_fract_sum_box (k + 1) hf c aR bR
    have hnn : ∀ v, 0 ≤ g v := fun v ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hbig : (∫ v in box aL bR, g v) ≤
        ∫ v in box α β ∪ box aL bL ∪ box aR bR, g v :=
      setIntegral_mono_set ((hint_mid.union hint_L).union hint_R)
        (Eventually.of_forall hnn) (Eventually.of_forall hcover)
    have hsub_union : ∀ (S₁ S₂ : Set (Fin (k + 1) → ℝ)),
        MeasurableSet S₁ → MeasurableSet S₂ →
        IntegrableOn g S₁ → IntegrableOn g S₂ →
        (∫ v in S₁ ∪ S₂, g v) ≤ (∫ v in S₁, g v) + ∫ v in S₂, g v := by
      intro S₁ S₂ hm1 hm2 hi1 hi2
      have ha1 : (∫ v in S₁ ∪ S₂, g v) = ∫ v in S₁ ∪ (S₂ \ S₁), g v := by
        rw [Set.union_sdiff_self]
      have ha2 : (∫ v in S₁ ∪ (S₂ \ S₁), g v) =
          (∫ v in S₁, g v) + ∫ v in S₂ \ S₁, g v :=
        setIntegral_union disjoint_sdiff_self_right (hm2.diff hm1) hi1
          (hi2.mono_set Set.sdiff_subset)
      have ha3 : (∫ v in S₂ \ S₁, g v) ≤ ∫ v in S₂, g v :=
        setIntegral_mono_set hi2 (Eventually.of_forall hnn)
          (Eventually.of_forall Set.sdiff_subset)
      linarith
    have hu1 := hsub_union (box α β ∪ box aL bL) (box aR bR)
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).union
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (hint_mid.union hint_L) hint_R
    have hu2 := hsub_union (box α β) (box aL bL)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      hint_mid hint_L
    have hbL_le : ∀ r, bL r ≤ M := fun r ↦ by
      by_cases hj : r = j₀
      · subst hj; simpa [bL] using hαβ.trans (hβM r)
      · simpa [bL, hj] using hb₁ r
    have haR_ge : ∀ r, -M ≤ aR r := fun r ↦ by
      by_cases hj : r = j₀
      · subst hj; simpa [aR] using (hαM r).trans hαβ
      · simpa [aR, hj] using ha₁ r
    have hL_bound : (∫ v in box aL bL, g v) ≤ ε :=
      slab_integral_bound_fin hf c hM aL bL j₀ haL_ge hbL_le hε hη_slab
        (by simp [aL, bL, hLα]) (by simp [aL, bL, hlenL])
    have hR_bound : (∫ v in box aR bR, g v) ≤ ε :=
      slab_integral_bound_fin hf c hM aR bR j₀ haR_ge hbR_le hε hη_slab
        (by simp [aR, bR, hβR]) (by simp [aR, bR, hlenR])
    linarith
  have h1_le : (∫ v in box a₁ b₁, g v) ≤ ∫ v in box aL bR, g v := by
    refine setIntegral_mono_set (integrableOn_fract_sum_box (k + 1) hf c aL bR)
      (Eventually.of_forall fun v ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
      (Eventually.of_forall fun v hv ↦ ?_)
    change v ∈ box a₁ b₁ at hv
    rw [Set.mem_univ_pi] at hv ⊢
    intro j
    by_cases hj : j = j₀
    · subst hj; simp only [aL, bR, Function.update_self, Set.mem_Icc]
      exact ⟨(min_le_left _ _).trans (hv j).1, (hv j).2.trans (le_max_left _ _)⟩
    · simpa [aL, bR, hj] using hv j
  have h2_le : (∫ v in box a₂ b₂, g v) ≤ ∫ v in box aL bR, g v := by
    refine setIntegral_mono_set (integrableOn_fract_sum_box (k + 1) hf c aL bR)
      (Eventually.of_forall fun v ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
      (Eventually.of_forall fun v hv ↦ ?_)
    change v ∈ box a₂ b₂ at hv
    rw [Set.mem_univ_pi] at hv ⊢
    intro j
    by_cases hj : j = j₀
    · subst hj; simp only [aL, bR, Function.update_self, Set.mem_Icc]
      exact ⟨(min_le_right _ _).trans (hv j).1, (hv j).2.trans (le_max_right _ _)⟩
    · simpa [aL, bR, hj, (hsame j hj).1, (hsame j hj).2] using hv j
  have hdiff1 : (∫ v in box aL bR, g v) - (∫ v in box a₁ b₁, g v) ≤ 2 * ε := by
    rw [abs_lt] at hdiff_a hdiff_b
    exact hbound_diff (fun j _ ↦ ⟨rfl, rfl⟩) hle₁ (min_le_left _ _) (le_max_left _ _)
      (by
        dsimp only [L]
        rcases min_cases (a₁ j₀) (a₂ j₀) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith)
      (by
        dsimp only [R]
        rcases max_cases (b₁ j₀) (b₂ j₀) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith)
      ha₁ hb₁
  have hdiff2 : (∫ v in box aL bR, g v) - (∫ v in box a₂ b₂, g v) ≤ 2 * ε := by
    rw [abs_lt] at hdiff_a hdiff_b
    exact hbound_diff (fun j hj ↦ ⟨(hsame j hj).1.symm, (hsame j hj).2.symm⟩)
      hle₂ (min_le_right _ _) (le_max_right _ _)
      (by
        dsimp only [L]
        rcases min_cases (a₁ j₀) (a₂ j₀) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith)
      (by
        dsimp only [R]
        rcases max_cases (b₁ j₀) (b₂ j₀) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith)
      ha₂ hb₂
  rw [abs_le]
  constructor <;> linarith

private lemma box_integral_eq_max_zero {k : ℕ} (f : ℝ → ℝ) (c : ℝ) (a b : Fin k → ℝ) :
    (∫ v in Set.univ.pi fun j : Fin k ↦ Set.Icc (a j) (b j),
        f (Int.fract ((∑ j : Fin k, v j) + c))) =
      ∫ v in Set.univ.pi fun j : Fin k ↦ Set.Icc (a j) (max (a j) (b j)),
        f (Int.fract ((∑ j : Fin k, v j) + c)) := by
  by_cases hneg : ∃ j : Fin k, b j < a j
  · obtain ⟨j, hj⟩ := hneg
    have hemp1 : (Set.univ.pi fun i : Fin k ↦ Set.Icc (a i) (b i)) = ∅ := by
      ext v; simp only [Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨j, by simp [Set.Icc_eq_empty_of_lt hj]⟩
    have hvol2 : volume (Set.univ.pi fun i : Fin k ↦ Set.Icc (a i) (max (a i) (b i))) = 0 := by
      rw [volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [max_eq_left hj.le]
    rw [hemp1, setIntegral_empty, setIntegral_measure_zero _ hvol2]
  · push Not at hneg
    have hbox : (Set.univ.pi fun j : Fin k ↦ Set.Icc (a j) (b j)) =
        Set.univ.pi fun j : Fin k ↦ Set.Icc (a j) (max (a j) (b j)) := by
      ext v
      simp only [Set.mem_univ_pi]
      exact forall_congr' fun i ↦ by rw [max_eq_right (hneg i)]
    rw [hbox]

private lemma abs_integral_box_sub_le_fin {k : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (c : ℝ) (a₁ b₁ a₂ b₂ : Fin k → ℝ) (hle₁ : ∀ j, a₁ j ≤ b₁ j) (hle₂ : ∀ j, a₂ j ≤ b₂ j)
    {M : ℝ} (hM : 1 ≤ M)
    (ha₁ : ∀ j, -M ≤ a₁ j) (hb₁ : ∀ j, b₁ j ≤ M)
    (ha₂ : ∀ j, -M ≤ a₂ j) (hb₂ : ∀ j, b₂ j ≤ M)
    {ε η : ℝ} (hε : 0 < ε)
    (hη_slab : ∀ {p q : ℝ} (c' : ℝ), p ≤ q → q - p < η →
      (∫ t in Set.Icc p q, f (Int.fract (t + c'))) < ε / ((2 * M) ^ (k - 1) + 1))
    (hdiff_a : ∀ j, |a₂ j - a₁ j| < η) (hdiff_b : ∀ j, |b₂ j - b₁ j| < η) :
    |(∫ v in Set.univ.pi fun j : Fin k ↦ Set.Icc (a₂ j) (b₂ j),
        f (Int.fract ((∑ j : Fin k, v j) + c))) -
      (∫ v in Set.univ.pi fun j : Fin k ↦ Set.Icc (a₁ j) (b₁ j),
        f (Int.fract ((∑ j : Fin k, v j) + c)))| ≤ 2 * (k : ℝ) * ε := by
  cases k with
  | zero =>
    have hzero : ∀ (α β : Fin 0 → ℝ),
        (∫ v in Set.univ.pi fun j : Fin 0 ↦ Set.Icc (α j) (β j),
          f (Int.fract ((∑ j : Fin 0, v j) + c))) = f (Int.fract c) := by
      intro α β
      have huniv : (Set.univ.pi fun j : Fin 0 ↦ Set.Icc (α j) (β j)) =
          Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set ℝ) := by
        ext v; simp
      have hconst : (fun v : Fin 0 → ℝ ↦ f (Int.fract ((∑ j : Fin 0, v j) + c))) =
          fun _ ↦ f (Int.fract c) := by ext v; simp
      rw [huniv, hconst, setIntegral_const, smul_eq_mul, measureReal_def, volume_pi_pi]
      simp
    rw [hzero a₂ b₂, hzero a₁ b₁, sub_self, abs_zero]
    positivity
  | succ m =>
    let g : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ f (Int.fract ((∑ j : Fin (m + 1), v j) + c))
    let I (α β : Fin (m + 1) → ℝ) : ℝ :=
      ∫ v in Set.univ.pi fun j : Fin (m + 1) ↦ Set.Icc (α j) (β j), g v
    let A (r : ℕ) : Fin (m + 1) → ℝ := fun j ↦ if (j : ℕ) < r then a₂ j else a₁ j
    let B (r : ℕ) : Fin (m + 1) → ℝ := fun j ↦ if (j : ℕ) < r then b₂ j else b₁ j
    have hstep : ∀ r ≤ m + 1, |I (A r) (B r) - I (A 0) (B 0)| ≤ 2 * (r : ℝ) * ε := by
      intro r hr
      induction r with
      | zero => simp [I]
      | succ r' ih =>
        have hr'_le : r' ≤ m + 1 := by omega
        have hih := ih hr'_le
        let j₀ : Fin (m + 1) := ⟨r', by omega⟩
        have hsame : ∀ j : Fin (m + 1), j ≠ j₀ →
            A r' j = A (r' + 1) j ∧ B r' j = B (r' + 1) j := by
          intro j hj
          have hj_ne : (j : ℕ) ≠ r' := fun h ↦ hj (Fin.ext h)
          dsimp only [A, B]
          have hiff : ((j : ℕ) < r') ↔ ((j : ℕ) < r' + 1) := by omega
          simp only [hiff, and_self]
        have hle_r' : A r' j₀ ≤ B r' j₀ := by simp [A, B, j₀, hle₁ j₀]
        have hle_s : A (r' + 1) j₀ ≤ B (r' + 1) j₀ := by simp [A, B, j₀, hle₂ j₀]
        have ha_r' : ∀ j, -M ≤ A r' j := fun j ↦ by
          dsimp only [A]; split_ifs <;> [exact ha₂ j; exact ha₁ j]
        have hb_r' : ∀ j, B r' j ≤ M := fun j ↦ by
          dsimp only [B]; split_ifs <;> [exact hb₂ j; exact hb₁ j]
        have ha_s : ∀ j, -M ≤ A (r' + 1) j := fun j ↦ by
          dsimp only [A]; split_ifs <;> [exact ha₂ j; exact ha₁ j]
        have hb_s : ∀ j, B (r' + 1) j ≤ M := fun j ↦ by
          dsimp only [B]; split_ifs <;> [exact hb₂ j; exact hb₁ j]
        have hdiff_a' : |A (r' + 1) j₀ - A r' j₀| < η := by
          simpa [A, j₀] using hdiff_a j₀
        have hdiff_b' : |B (r' + 1) j₀ - B r' j₀| < η := by
          simpa [B, j₀] using hdiff_b j₀
        have hη_slab' : ∀ {p q : ℝ} (c' : ℝ), p ≤ q → q - p < η →
            (∫ t in Set.Icc p q, f (Int.fract (t + c'))) < ε / ((2 * M) ^ m + 1) := by
          intro p q c' hpq hlen
          simpa [Nat.succ_sub_one] using hη_slab c' hpq hlen
        have hslab := box_integral_sub_le_slab (k := m) hf c (A r') (B r') (A (r' + 1)) (B (r' + 1))
          j₀ hsame hle_r' hle_s hM ha_r' hb_r' ha_s hb_s hε hη_slab' hdiff_a' hdiff_b'
        have htri : |I (A (r' + 1)) (B (r' + 1)) - I (A 0) (B 0)| ≤
            |I (A (r' + 1)) (B (r' + 1)) - I (A r') (B r')| +
              |I (A r') (B r') - I (A 0) (B 0)| :=
          abs_sub_le _ _ _
        have hcast : ((r' + 1 : ℕ) : ℝ) = (r' : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    have hA0 : A 0 = a₁ := by ext j; simp [A]
    have hB0 : B 0 = b₁ := by ext j; simp [B]
    have hAm : A (m + 1) = a₂ := by ext j; simp [A, j.isLt]
    have hBm : B (m + 1) = b₂ := by ext j; simp [B, j.isLt]
    have hfin := hstep (m + 1) le_rfl
    rwa [hA0, hB0, hAm, hBm] at hfin

private lemma sliceBoxIntegral_add_shift {d : ℕ} (J : Finset (Fin d)) (f : ℝ → ℝ)
    (u : J → ℝ) (w₁ w₂ : {i : Fin d // i ∉ J} → ℝ) (j₀ : J) :
    let δ : ℝ := (∑ k : {i : Fin d // i ∉ J}, w₂ k) - ∑ k : {i : Fin d // i ∉ J}, w₁ k
    sliceBoxIntegral J f u w₂ =
      ∫ v in Set.univ.pi fun j : J ↦
          Set.Icc (if j = j₀ then δ else (0 : ℝ)) (if j = j₀ then u j₀ + δ else u j),
        copulaDensityReal f (mergeSlice J v w₁) := by
  intro δ
  let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
  let r₀ : Fin J.card := eJ.symm j₀
  have heJr0 : eJ r₀ = j₀ := eJ.apply_symm_apply j₀
  let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
  have hmpψ : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) eJ
  have hpre_rhs : ψ ⁻¹' (Set.univ.pi fun j : J ↦
      Set.Icc (if j = j₀ then δ else (0 : ℝ)) (if j = j₀ then u j₀ + δ else u j)) =
      Set.univ.pi fun r : Fin J.card ↦
        Set.Icc (if r = r₀ then δ else (0 : ℝ)) (if r = r₀ then u j₀ + δ else u (eJ r)) := by
    ext x
    simp only [ψ, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft, Set.mem_univ_pi]
    refine ⟨fun h r ↦ ?_, fun h j ↦ ?_⟩
    · have hr := h (eJ r)
      have hiff : eJ r = j₀ ↔ r = r₀ := by
        rw [← heJr0]; exact eJ.injective.eq_iff
      simpa [Equiv.piCongrLeft_apply_apply, hiff] using hr
    · obtain ⟨r, rfl⟩ := eJ.surjective j
      have hiff : eJ r = j₀ ↔ r = r₀ := by
        rw [← heJr0]; exact eJ.injective.eq_iff
      simpa [Equiv.piCongrLeft_apply_apply, hiff] using h r
  have hcongr_rhs : ∀ x : Fin J.card → ℝ,
      copulaDensityReal f (mergeSlice J (ψ x) w₁) =
        f (Int.fract ((∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w₁ k)) := by
    intro x
    rw [copulaDensityReal_apply, sum_mergeSlice]
    have hsum_eq : (∑ j : J, ψ x j) = ∑ r : Fin J.card, x r := by
      rw [← eJ.sum_comp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change Equiv.piCongrLeft (fun _ : J ↦ ℝ) eJ x (eJ r) = x r
      exact Equiv.piCongrLeft_apply_apply (fun _ : J ↦ ℝ) eJ x r
    rw [hsum_eq]
  rw [← hmpψ.setIntegral_preimage_emb ψ.measurableEmbedding
    (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v w₁)) _, hpre_rhs]
  have hrhs_fin :
      (∫ x in Set.univ.pi fun r : Fin J.card ↦
          Set.Icc (if r = r₀ then δ else (0 : ℝ)) (if r = r₀ then u j₀ + δ else u (eJ r)),
        copulaDensityReal f (mergeSlice J (ψ x) w₁)) =
      ∫ x in Set.univ.pi fun r : Fin J.card ↦
          Set.Icc (if r = r₀ then δ else (0 : ℝ)) (if r = r₀ then u j₀ + δ else u (eJ r)),
        f (Int.fract ((∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w₁ k)) := by
    congr 1 with x; exact hcongr_rhs x
  rw [hrhs_fin, sliceBoxIntegral_eq_fin_box J f u w₂]
  let c₀ : Fin J.card → ℝ := Pi.single r₀ δ
  let φ : (Fin J.card → ℝ) → (Fin J.card → ℝ) := fun x ↦ x + c₀
  have hmpφ : MeasurePreserving φ volume volume := measurePreserving_add_right volume c₀
  have hembφ : MeasurableEmbedding φ := (Homeomorph.addRight c₀).measurableEmbedding
  have hpreφ : φ ⁻¹' (Set.univ.pi fun r : Fin J.card ↦
      Set.Icc (if r = r₀ then δ else (0 : ℝ)) (if r = r₀ then u j₀ + δ else u (eJ r))) =
      Set.univ.pi fun r : Fin J.card ↦ Set.Icc (0 : ℝ) (u (eJ r)) := by
    ext x
    simp only [φ, c₀, Set.mem_preimage, Set.mem_univ_pi, Pi.add_apply, Set.mem_Icc]
    refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
    · have hr := h r
      by_cases hrr0 : r = r₀
      · subst hrr0; simp only [↓reduceIte, Pi.single_eq_same] at hr
        rw [heJr0]
        exact ⟨by linarith, by linarith⟩
      · simp only [hrr0, ↓reduceIte, Pi.single_eq_of_ne hrr0, add_zero] at hr
        exact hr
    · have hr := h r
      by_cases hrr0 : r = r₀
      · subst hrr0; simp only [↓reduceIte, Pi.single_eq_same]
        rw [heJr0] at hr
        exact ⟨by linarith, by linarith⟩
      · simp only [hrr0, ↓reduceIte, Pi.single_eq_of_ne hrr0, add_zero]
        exact hr
  rw [← hmpφ.setIntegral_preimage_emb hembφ
    (fun y : Fin J.card → ℝ ↦
      f (Int.fract ((∑ r : Fin J.card, y r) + ∑ k : {i : Fin d // i ∉ J}, w₁ k))) _, hpreφ]
  congr 1 with x
  have hsum_add : (∑ r : Fin J.card, φ x r) + ∑ k : {i : Fin d // i ∉ J}, w₁ k =
      (∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w₂ k := by
    have hsum_c0 : (∑ r : Fin J.card, c₀ r) = δ := by
      simp [c₀]
    calc (∑ r : Fin J.card, (x r + c₀ r)) + ∑ k : {i : Fin d // i ∉ J}, w₁ k
      _ = (∑ r : Fin J.card, x r) + (∑ r : Fin J.card, c₀ r) +
          ∑ k : {i : Fin d // i ∉ J}, w₁ k := by rw [Finset.sum_add_distrib]
      _ = (∑ r : Fin J.card, x r) + δ + ∑ k : {i : Fin d // i ∉ J}, w₁ k := by rw [hsum_c0]
      _ = (∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w₂ k := by dsimp only [δ]; ring
  rw [hsum_add]

/-- **Lemma 1**: for any univariate unit density `f` and any nonempty
coordinate subset `J ⊆ Fin d`, the slice box integral `(u, w) ↦ sliceBoxIntegral J f u w` is
jointly continuous on `(J → ℝ) × ({i : Fin d // i ∉ J} → ℝ)`. -/
theorem continuous_sliceBoxIntegral {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    Continuous (fun p : (J → ℝ) × ({i : Fin d // i ∉ J} → ℝ) ↦
      sliceBoxIntegral J f p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨u₀, w₀⟩ ε hε
  obtain ⟨j₀, hj₀⟩ := hJ
  let j₀' : J := ⟨j₀, hj₀⟩
  let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
  let c₀ : ℝ := ∑ k : {i : Fin d // i ∉ J}, w₀ k
  let M : ℝ := 1 + (Finset.univ.sup' ⟨j₀', Finset.mem_univ j₀'⟩ fun j : J ↦ |u₀ j|) + 2
  have hM : 1 ≤ M := by
    have hnonneg : 0 ≤ Finset.univ.sup' ⟨j₀', Finset.mem_univ j₀'⟩ fun j : J ↦ |u₀ j| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j : J ↦ |u₀ j|) (Finset.mem_univ j₀'))
    dsimp only [M]; linarith
  have hJcard_pos : 0 < J.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
  have hk_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJcard_pos
  let ε₁ : ℝ := ε / (5 * (J.card : ℝ))
  have hε₁_pos : 0 < ε₁ := by positivity
  let ε₂ : ℝ := ε₁ / ((2 * M) ^ (J.card - 1) + 1)
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨η, hη_pos, hη_le1, hη⟩ := exists_delta_integral_fract_add_lt hf hε₂_pos
  let nc : ℕ := max 1 (Fintype.card {i : Fin d // i ∉ J})
  have hnc_pos : (0 : ℝ) < (nc : ℝ) := by positivity
  let δ : ℝ := min 1 (min (η / 2) (η / (2 * (nc : ℝ))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨u, w⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hu_dist : ∀ j : J, |u j - u₀ j| < δ := by
    intro j
    have h1 := (dist_pi_lt_iff hδ_pos).mp hdist.1 j
    rwa [Real.dist_eq] at h1
  have hw_dist : ∀ k : {i : Fin d // i ∉ J}, |w k - w₀ k| < δ := by
    intro k
    have h1 := (dist_pi_lt_iff hδ_pos).mp hdist.2 k
    rwa [Real.dist_eq] at h1
  let Δw : ℝ := (∑ k : {i : Fin d // i ∉ J}, w k) - ∑ k : {i : Fin d // i ∉ J}, w₀ k
  have hΔw_le : |Δw| ≤ η / 2 := by
    calc |Δw| = |∑ k : {i : Fin d // i ∉ J}, (w k - w₀ k)| := by
          dsimp only [Δw]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k : {i : Fin d // i ∉ J}, |w k - w₀ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : {i : Fin d // i ∉ J}, δ := Finset.sum_le_sum fun k _ ↦ (hw_dist k).le
      _ = (Fintype.card {i : Fin d // i ∉ J} : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (nc : ℝ) * (η / (2 * (nc : ℝ))) := by
          have hcard_le : (Fintype.card {i : Fin d // i ∉ J} : ℝ) ≤ (nc : ℝ) := by
            exact_mod_cast le_max_right 1 _
          have hδ_le : δ ≤ η / (2 * (nc : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
          exact mul_le_mul hcard_le hδ_le hδ_pos.le (by positivity)
      _ = η / 2 := by field_simp
  have hΔw_abs : |Δw| < η := hΔw_le.trans_lt (by linarith)
  have hshift := sliceBoxIntegral_add_shift J f u w₀ w j₀'
  let r₀ : Fin J.card := eJ.symm j₀'
  have heJr0 : eJ r₀ = j₀' := eJ.apply_symm_apply j₀'
  let a₁ : Fin J.card → ℝ := fun _ ↦ 0
  let b₁ : Fin J.card → ℝ := fun r ↦ max 0 (u₀ (eJ r))
  let a₂ : Fin J.card → ℝ := fun r ↦ if r = r₀ then Δw else 0
  let b₂ : Fin J.card → ℝ := fun r ↦
    max (a₂ r) (if r = r₀ then u j₀' + Δw else u (eJ r))
  have hI₁ : sliceBoxIntegral J f u₀ w₀ =
      ∫ v in Set.univ.pi fun r : Fin J.card ↦ Set.Icc (a₁ r) (b₁ r),
        f (Int.fract ((∑ r : Fin J.card, v r) + c₀)) := by
    rw [sliceBoxIntegral_eq_fin_box J f u₀ w₀]
    exact box_integral_eq_max_zero f c₀ a₁ fun r ↦ u₀ (eJ r)
  have hI₂ : sliceBoxIntegral J f u w =
      ∫ v in Set.univ.pi fun r : Fin J.card ↦ Set.Icc (a₂ r) (b₂ r),
        f (Int.fract ((∑ r : Fin J.card, v r) + c₀)) := by
    rw [hshift]
    let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
    have hmpψ : MeasurePreserving ψ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) eJ
    have hpre : ψ ⁻¹' (Set.univ.pi fun j : J ↦
        Set.Icc (if j = j₀' then Δw else 0) (if j = j₀' then u j₀' + Δw else u j)) =
        Set.univ.pi fun r : Fin J.card ↦
          Set.Icc (a₂ r) (if r = r₀ then u j₀' + Δw else u (eJ r)) := by
      ext x
      simp only [ψ, a₂, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft, Set.mem_univ_pi]
      refine ⟨fun h r ↦ ?_, fun h j ↦ ?_⟩
      · have hr := h (eJ r)
        have hiff : eJ r = j₀' ↔ r = r₀ := by rw [← heJr0]; exact eJ.injective.eq_iff
        simpa [Equiv.piCongrLeft_apply_apply, hiff] using hr
      · obtain ⟨r, rfl⟩ := eJ.surjective j
        have hiff : eJ r = j₀' ↔ r = r₀ := by rw [← heJr0]; exact eJ.injective.eq_iff
        simpa [Equiv.piCongrLeft_apply_apply, hiff] using h r
    rw [← hmpψ.setIntegral_preimage_emb ψ.measurableEmbedding
      (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v w₀)) _, hpre]
    have hcongr : (∫ x in Set.univ.pi fun r : Fin J.card ↦
          Set.Icc (a₂ r) (if r = r₀ then u j₀' + Δw else u (eJ r)),
          copulaDensityReal f (mergeSlice J (ψ x) w₀)) =
        ∫ x in Set.univ.pi fun r : Fin J.card ↦
          Set.Icc (a₂ r) (if r = r₀ then u j₀' + Δw else u (eJ r)),
          f (Int.fract ((∑ r : Fin J.card, x r) + c₀)) := by
      congr 1 with x
      rw [copulaDensityReal_apply, sum_mergeSlice]
      have hsum_eq : (∑ j : J, ψ x j) = ∑ r : Fin J.card, x r := by
        rw [← eJ.sum_comp]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change Equiv.piCongrLeft (fun _ : J ↦ ℝ) eJ x (eJ r) = x r
        exact Equiv.piCongrLeft_apply_apply (fun _ : J ↦ ℝ) eJ x r
      rw [hsum_eq]
    rw [hcongr]
    exact box_integral_eq_max_zero f c₀ a₂ _
  have hu₀_le : ∀ j : J, |u₀ j| ≤ M - 2 := fun j ↦ by
    have hle := Finset.le_sup' (fun k : J ↦ |u₀ k|) (Finset.mem_univ j)
    dsimp only [M]; linarith
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_eta2 : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₁_ge : ∀ r, -M ≤ a₁ r := fun r ↦ by dsimp only [a₁]; linarith
  have hb₁_le : ∀ r, b₁ r ≤ M := fun r ↦ by
    dsimp only [b₁]
    exact max_le (by linarith) ((le_abs_self _).trans ((hu₀_le (eJ r)).trans (by linarith)))
  have ha₂_ge : ∀ r, -M ≤ a₂ r := fun r ↦ by
    dsimp only [a₂]
    split_ifs
    · have := abs_lt.mp hΔw_abs; linarith
    · linarith
  have hb₂_le : ∀ r, b₂ r ≤ M := fun r ↦ by
    dsimp only [b₂, a₂]
    split_ifs with hr
    · have h1 := abs_lt.mp hΔw_abs
      have h2 := abs_lt.mp (hu_dist j₀')
      have h3 := abs_le.mp (hu₀_le j₀')
      exact max_le (by linarith) (by linarith)
    · have h2 := abs_lt.mp (hu_dist (eJ r))
      have h3 := abs_le.mp (hu₀_le (eJ r))
      exact max_le (by linarith) (by linarith)
  have hdiff_a : ∀ r, |a₂ r - a₁ r| < η := fun r ↦ by
    dsimp only [a₂, a₁]
    split_ifs <;> [simpa using hΔw_abs; simpa using hη_pos]
  have hdiff_b : ∀ r, |b₂ r - b₁ r| < η := fun r ↦ by
    dsimp only [b₂, b₁, a₂]
    split_ifs with hr
    · have h1 : |(u j₀' + Δw) - u₀ j₀'| < η := by
        calc |(u j₀' + Δw) - u₀ j₀'| = |(u j₀' - u₀ j₀') + Δw| := by ring_nf
          _ ≤ |u j₀' - u₀ j₀'| + |Δw| := abs_add_le _ _
          _ < δ + η / 2 := add_lt_add_of_lt_of_le (hu_dist j₀') hΔw_le
          _ ≤ η / 2 + η / 2 := by linarith
          _ = η := by ring
      have hmax : |max Δw (u j₀' + Δw) - max 0 (u₀ j₀')| ≤
          max |Δw - 0| |(u j₀' + Δw) - u₀ j₀'| := by
        rw [abs_sub_le_iff]
        rcases max_cases Δw (u j₀' + Δw) with ⟨hL, hL'⟩ | ⟨hL, hL'⟩ <;>
          rcases max_cases (0 : ℝ) (u₀ j₀') with ⟨hR, hR'⟩ | ⟨hR, hR'⟩ <;>
          rw [hL, hR] <;> constructor <;> linarith [le_max_left |Δw - 0| |(u j₀' + Δw) - u₀ j₀'|,
            le_max_right |Δw - 0| |(u j₀' + Δw) - u₀ j₀'|,
            le_abs_self (Δw - 0), neg_le_abs (Δw - 0),
            le_abs_self ((u j₀' + Δw) - u₀ j₀'), neg_le_abs ((u j₀' + Δw) - u₀ j₀')]
      have hmax_lt : max |Δw - 0| |(u j₀' + Δw) - u₀ j₀'| < η := by
        rw [sub_zero]
        exact max_lt hΔw_abs h1
      have hbound := hmax.trans_lt hmax_lt
      rwa [hr, heJr0]
    · have h2 : |u (eJ r) - u₀ (eJ r)| < η := (hu_dist (eJ r)).trans_le (by linarith)
      have hmax : |max 0 (u (eJ r)) - max 0 (u₀ (eJ r))| ≤ |u (eJ r) - u₀ (eJ r)| := by
        rw [abs_sub_le_iff]
        rcases max_cases (0 : ℝ) (u (eJ r)) with ⟨hL, hL'⟩ | ⟨hL, hL'⟩ <;>
          rcases max_cases (0 : ℝ) (u₀ (eJ r)) with ⟨hR, hR'⟩ | ⟨hR, hR'⟩ <;>
          rw [hL, hR] <;> constructor <;> linarith [le_abs_self (u (eJ r) - u₀ (eJ r)),
            neg_le_abs (u (eJ r) - u₀ (eJ r))]
      exact hmax.trans_lt h2
  have hbound := abs_integral_box_sub_le_fin hf c₀ a₁ b₁ a₂ b₂
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) hM ha₁_ge hb₁_le ha₂_ge hb₂_le
    hε₁_pos (fun {p q} c' hpq hlen ↦ hη c' hpq hlen) hdiff_a hdiff_b
  rw [Real.dist_eq, hI₂, hI₁]
  refine hbound.trans_lt ?_
  calc 2 * (J.card : ℝ) * ε₁ = (2 / 5) * ε := by
        dsimp only [ε₁]; field_simp
    _ < ε := by linarith

end Papers.arxiv_2204_04336
