module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.MainTheorem
public import Papers.arxiv_2204_12621.GeneralClassesBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# General-Class Upper Bounds (`thm:non-Hilbert` and `thm:non-Hilbert-boundary`)

Formalization of the main theorems of Section 1 (, `main.tex` L382--396)
and Section 6 (`main.tex` L1387--1580, including ) of Dolbeault,
Krieg, and Ullrich (`arXiv:2204.12621v1`), proven under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_12621.thm_non_Hilbert`: for $0 < p < 2$, there is $c_p \in \mathbb{N}$
  ($0 < c_p$) such that for every nonempty domain $D$, measure $\mu$, class $F$ satisfying
  `Function.IsAssumptionA μ F`, and $m \ge 1$,
  $g_{c_p m}(F) \le (m^{-1} \sum_{k \ge m} d_k(F)^p)^{1/p}$.
* `Papers.arxiv_2204_12621.thm_non_Hilbert_boundary`: there is a universal constant
  $c \in \mathbb{N}$ ($c = 43200 \cdot 8$) and for every $s > 1/2$ a constant $c_s > 0$ such that
  for every $D$, $\mu$, $F$ satisfying `Function.IsAssumptionA μ F`, and $m \ge 2$,
  $g_{cm}(F)^2 \le c_s m^{-1} (\log m)^{-2s + 1} \sum_{k \ge m} d_k(F)^2 (\log k)^{2s}$.

## Source correspondence

From `main.tex` (`arXiv:2204.12621v1`):
* Theorem  (L382--396, proof L1394--1535): `thm_non_Hilbert`, including
  both finite- and infinite-dimensional $L^2(\mu)$ spaces (by isometric augmentation to
  $D \oplus \mathbb{N}$) and extended-real (`ℝ≥0∞`) divergence handling (Remark at L568--586).
* Theorem  (L1549--1558, proof L1560--1580):
  `thm_non_Hilbert_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Shared Arithmetic, Summability, and Topology Helpers -/

section Helpers

private def tailShiftEquiv (m : ℕ) : ℕ ≃ {k : ℕ // m ≤ k} :=
  ⟨fun j ↦ ⟨j + m, Nat.le_add_left _ _⟩, fun k ↦ k.1 - m,
   fun j ↦ Nat.add_sub_cancel j m, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (h : ∑' i : ι, ENNReal.ofReal (f i) ≠ ⊤) : Summable f :=
  ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
    ((tsum_congr fun i ↦ (ENNReal.ofReal_coe_nnreal (p := ⟨f i, hf0 i⟩)).symm).symm ▸ h)
private lemma summable_and_tsum_le_of_tonelli {ι κ : Type*} (a : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (P : ι → κ → ℝ≥0∞) {S : ℝ} (hS0 : 0 ≤ S)
    (hrow : ∀ i, ENNReal.ofReal (a i) ≤ ∑' j, P i j)
    (hcol_sum : ∑' j, ∑' i, P i j ≤ ENNReal.ofReal S) : Summable a ∧ ∑' i, a i ≤ S := by
  have hle : ∑' i, ENNReal.ofReal (a i) ≤ ENNReal.ofReal S :=
    (tsum_le_tsum hrow).trans ((le_of_eq tsum_comm).trans hcol_sum)
  have ha := summable_of_tsum_ofReal_ne_top ha0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 ha] at hle
  exact ⟨ha, (ENNReal.ofReal_le_ofReal_iff hS0).mp hle⟩
private lemma summable_nat_add_one_rpow_neg {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q) :=
  ((Real.summable_one_div_nat_add_rpow 1 q).mpr hq).congr fun k ↦ by
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hk, one_div, ← Real.rpow_neg hk]
private lemma rpow_two_pow (ℓ : ℕ) (e : ℝ) : ((2 : ℝ) ^ ℓ) ^ e = ((2 : ℝ) ^ e) ^ ℓ := by
  rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul zero_le_two, mul_comm (ℓ : ℝ) e,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]
private lemma ne_top_of_tsum_rpow_mul_ne_top {m : ℕ} {f w : ℕ → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hw : ∀ k, m ≤ k → w k ≠ 0) (htop : ∑' k : {k : ℕ // m ≤ k}, f k.1 ^ q * w k.1 ≠ ⊤) :
    ∀ k : ℕ, m ≤ k → f k ≠ ⊤ := fun k hk hkt ↦ htop (top_le_iff.mp (by
  have hle := le_tsum (fun j : {j : ℕ // m ≤ j} ↦ f j.1 ^ q * w j.1) ⟨k, hk⟩
  rwa [hkt, ENNReal.top_rpow_of_pos hq, ENNReal.top_mul (hw k hk)] at hle))
private lemma summable_sq_of_rpow_summable {m : ℕ} {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hsum : Summable fun k : {k : ℕ // m ≤ k} ↦ g k.1 ^ p) :
    Summable fun k : {k : ℕ // m ≤ k} ↦ g k.1 ^ 2 := by
  rw [← (tailShiftEquiv m).summable_iff]
  have hp_nat : Summable fun j : ℕ ↦ g (j + m) ^ p := (tailShiftEquiv m).summable_iff.mpr hsum
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hp_nat.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((summable_nat_add_iff N).mpr hp_nat)
  have hle1 : g (j + N + m) ≤ 1 := by
    by_contra! hgt; linarith [Real.one_lt_rpow hgt hp0, hN (j + N) (Nat.le_add_left N j)]
  calc g (j + N + m) ^ 2 = g (j + N + m) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ ≤ g (j + N + m) ^ p := Real.rpow_le_rpow_of_exponent_ge' (hg0 _) hle1 hp0.le hp2.le
private lemma sum_fin_add_le_tsum_tail {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : Summable a) (M N : ℕ) : ∑ j : Fin N, a (M + j.1) ≤ ∑' k : {k : ℕ // M ≤ k}, a k.1 := by
  let f : Fin N → {k : ℕ // M ≤ k} := fun j ↦ ⟨M + j.1, Nat.le_add_right _ _⟩
  have hf : Function.Injective f := fun i j h ↦
    Fin.ext (by have h1 : M + i.1 = M + j.1 := congrArg (·.1) h; omega)
  have hsub := (ha.comp_injective Subtype.val_injective).sum_le_tsum
    (Finset.univ.image f) fun _ _ ↦ ha0 _
  rwa [Finset.sum_image fun _ _ _ _ h ↦ hf h] at hsub
private lemma mul_val_le_tsum_of_antitone {m a b : ℕ} (hma : m ≤ a) {g : ℕ → ℝ}
    (hg0 : ∀ k, 0 ≤ g k) (hg_anti : ∀ j k, m ≤ j → j ≤ k → g k ≤ g j)
    (hg_sum : Summable fun k : {k : ℕ // m ≤ k} ↦ g k.1) :
    ((b - a : ℕ) : ℝ) * g b ≤ ∑' k : {k : ℕ // m ≤ k}, g k.1 := by
  let s : Finset {k : ℕ // m ≤ k} := (Finset.Ico a b).attach.map
    ⟨fun k ↦ ⟨k.1, hma.trans (Finset.mem_Ico.mp k.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)⟩
  have hsum : ((b - a : ℕ) : ℝ) * g b ≤ ∑ k ∈ s, g k.1 := by
    rw [show ((b - a : ℕ) : ℝ) * g b = ∑ _k ∈ s, g b by
      rw [Finset.sum_const, Finset.card_map, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_map] at hk; obtain ⟨j, _, rfl⟩ := hk
    exact hg_anti j.1 b (hma.trans (Finset.mem_Ico.mp j.2).1) (Finset.mem_Ico.mp j.2).2.le
  exact hsum.trans (hg_sum.sum_le_tsum s fun _ _ ↦ hg0 _)
end Helpers
/-! ### 1. Reduction to Infinite-Dimensional `L²` via `D ⊕ ℕ` Augmentation -/
section InfiniteDimReduction
private noncomputable def augMeasure {D : Type*} [MeasurableSpace D] (μ : Measure D) :
    Measure (D ⊕ ℕ) := μ.map Sum.inl + Measure.count.map Sum.inr
private def extFun {D : Type*} (f : D → ℂ) : D ⊕ ℕ → ℂ := Sum.elim f 0
private lemma extFun_ae_eq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℂ} (h : f =ᵐ[μ] g) : extFun f =ᵐ[augMeasure μ] extFun g := by
  rw [Filter.EventuallyEq, augMeasure, ae_add_measure_iff]
  exact ⟨MeasurableEmbedding.inl.ae_map_iff.mpr h,
    MeasurableEmbedding.inr.ae_map_iff.mpr (ae_of_all _ fun _ ↦ rfl)⟩
private lemma eLpNorm_extFun {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (extFun f) 2 (augMeasure μ) = eLpNorm f 2 μ := by
  have haes : AEStronglyMeasurable (extFun f) (augMeasure μ) :=
    (Measurable.sumElim hf.stronglyMeasurable_mk.measurable
      measurable_zero).stronglyMeasurable.aestronglyMeasurable.congr
      (extFun_ae_eq hf.ae_eq_mk).symm
  have hL := eLpNorm_nnreal_pow_eq_lintegral (μ := augMeasure μ) (p := (2 : ℝ≥0)) two_ne_zero haes
  have hR := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0)) two_ne_zero hf
  have hint : ∫⁻ x, ‖extFun f x‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂(augMeasure μ) =
      ∫⁻ d, ‖f d‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂μ := by
    rw [augMeasure, lintegral_add_measure, MeasurableEmbedding.inl.lintegral_map,
      MeasurableEmbedding.inr.lintegral_map,
      show ∫⁻ n : ℕ, ‖extFun f (Sum.inr n)‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂Measure.count = 0 by
        simp [extFun], add_zero]; rfl
  exact (ENNReal.rpow_left_injective (by norm_num : ((2 : ℝ≥0) : ℝ) ≠ 0))
    (by simpa [NNReal.coe_ofNat, ENNReal.coe_ofNat] using hL.trans (hint.trans hR.symm))
private lemma memLp_extFun {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : MemLp f 2 μ) : MemLp (extFun f) 2 (augMeasure μ) := by
  rw [memLp_iff, eLpNorm_extFun hf.aestronglyMeasurable]; exact hf
private noncomputable def extLp {D : Type*} [MeasurableSpace D] (μ : Measure D) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (augMeasure μ) where
  toFun u := (memLp_extFun (Lp.memLp u)).toLp (extFun (u : D → ℂ))
  map_add' u v := Lp.ext (by
    have h1 : extFun (⇑u + ⇑v) = extFun ⇑u + extFun ⇑v := by ext x; cases x <;> simp [extFun]
    filter_upwards [(memLp_extFun (Lp.memLp (u + v))).coeFn_toLp,
      Lp.coeFn_add ((memLp_extFun (Lp.memLp u)).toLp _) ((memLp_extFun (Lp.memLp v)).toLp _),
      (memLp_extFun (Lp.memLp u)).coeFn_toLp, (memLp_extFun (Lp.memLp v)).coeFn_toLp,
      (extFun_ae_eq (Lp.coeFn_add u v)).trans (EventuallyEq.of_eq h1)] with x ha hb hc hd he
    rw [ha, hb, Pi.add_apply, hc, hd, ← Pi.add_apply, he])
  map_smul' c u := Lp.ext (by
    have h1 : extFun (c • ⇑u) = c • extFun ⇑u := by ext x; cases x <;> simp [extFun]
    filter_upwards [(memLp_extFun (Lp.memLp (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_extFun (Lp.memLp u)).toLp _), (memLp_extFun (Lp.memLp u)).coeFn_toLp,
      (extFun_ae_eq (Lp.coeFn_smul c u)).trans (EventuallyEq.of_eq h1)] with x ha hb hc hd
    simp only [RingHom.id_apply] at hb ⊢; rw [ha, hb, Pi.smul_apply, hc, ← Pi.smul_apply, hd])
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (memLp_extFun (Lp.memLp u)).coeFn_toLp).trans
      (eLpNorm_extFun (Lp.memLp u).aestronglyMeasurable)
private lemma extLp_toLp {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : MemLp f 2 μ) : extLp μ (hf.toLp f) = (memLp_extFun hf).toLp (extFun f) :=
  Lp.ext (by
    change ⇑((memLp_extFun (Lp.memLp (hf.toLp f))).toLp (extFun ⇑(hf.toLp f))) =ᵐ[augMeasure μ] _
    filter_upwards [(memLp_extFun (Lp.memLp (hf.toLp f))).coeFn_toLp,
      (memLp_extFun hf).coeFn_toLp, extFun_ae_eq hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3])
private lemma memLp_comp_inl {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (g : Lp ℂ 2 (augMeasure μ)) : MemLp (fun d ↦ (g : D ⊕ ℕ → ℂ) (Sum.inl d)) 2 μ :=
  ((Lp.memLp g).mono_measure
      (Measure.le_add_right le_rfl : μ.map Sum.inl ≤ augMeasure μ)).comp_measurePreserving
    ⟨MeasurableEmbedding.inl.measurable, rfl⟩
private lemma ae_comp_inl {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D ⊕ ℕ → ℂ} (h : f =ᵐ[augMeasure μ] g) :
    (fun d ↦ f (Sum.inl d)) =ᵐ[μ] fun d ↦ g (Sum.inl d) :=
  (MeasurableEmbedding.inl.ae_map_iff (p := fun x : D ⊕ ℕ ↦ f x = g x)).mp
    (ae_mono (Measure.le_add_right le_rfl : μ.map Sum.inl ≤ augMeasure μ) h)
private lemma resLp_eLpNorm_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (g : Lp ℂ 2 (augMeasure μ)) :
    eLpNorm (fun d ↦ (g : D ⊕ ℕ → ℂ) (Sum.inl d)) 2 μ ≤
      eLpNorm (g : D ⊕ ℕ → ℂ) 2 (augMeasure μ) := by
  change eLpNorm ((g : D ⊕ ℕ → ℂ) ∘ Sum.inl) 2 μ ≤ _
  rw [← (MeasurableEmbedding.inl (α := D) (β := ℕ)).eLpNorm_map_measure]
  exact eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)
private noncomputable def resLp {D : Type*} [MeasurableSpace D] (μ : Measure D) :
    Lp ℂ 2 (augMeasure μ) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_comp_inl g).toLp (fun d ↦ (g : D ⊕ ℕ → ℂ) (Sum.inl d))
      map_add' := fun g₁ g₂ ↦ Lp.ext (by
        filter_upwards [(memLp_comp_inl (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_comp_inl g₁).toLp _) ((memLp_comp_inl g₂).toLp _),
          (memLp_comp_inl g₁).coeFn_toLp, (memLp_comp_inl g₂).coeFn_toLp,
          ae_comp_inl (Lp.coeFn_add g₁ g₂)] with d h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, ← Pi.add_apply, h5])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [(memLp_comp_inl (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_comp_inl g).toLp _), (memLp_comp_inl g).coeFn_toLp,
          ae_comp_inl (Lp.coeFn_smul c g)] with d h1 h2 h3 h4
        simp only [RingHom.id_apply] at h2 ⊢; rw [h1, h2, Pi.smul_apply, h3, ← Pi.smul_apply, h4]) }
    1 fun g ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      change eLpNorm ⇑((memLp_comp_inl g).toLp _) 2 μ ≤ _
      exact (eLpNorm_congr_ae (memLp_comp_inl g).coeFn_toLp).trans_le (resLp_eLpNorm_le g)
private lemma resLp_enorm_le {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (g : Lp ℂ 2 (augMeasure μ)) : ‖resLp μ g‖ₑ ≤ ‖g‖ₑ := by
  rw [Lp.eNorm_def, Lp.eNorm_def]
  exact (eLpNorm_congr_ae (memLp_comp_inl g).coeFn_toLp).trans_le (resLp_eLpNorm_le g)
private lemma resLp_extLp {D : Type*} [MeasurableSpace D] (μ : Measure D) (f : Lp ℂ 2 μ) :
    resLp μ (extLp μ f) = f := Lp.ext (by
  filter_upwards [(memLp_comp_inl (extLp μ f)).coeFn_toLp,
    ae_comp_inl (memLp_extFun (Lp.memLp f)).coeFn_toLp] with d h1 h2
  exact h1.trans h2)

private lemma not_finiteDimensional_Lp_augMeasure {D : Type*} [MeasurableSpace D]
    (μ : Measure D) : ¬ FiniteDimensional ℂ (Lp ℂ 2 (augMeasure μ)) := by
  intro hfin
  let δ : ℕ → D ⊕ ℕ → ℂ := fun n ↦ Set.indicator {Sum.inr n} (fun _ ↦ (1 : ℂ))
  have hmeas (n : ℕ) : MeasurableSet ({Sum.inr n} : Set (D ⊕ ℕ)) := by
    rw [← Set.image_singleton]
    exact MeasurableEmbedding.inr.measurableSet_image.mpr (MeasurableSet.singleton n)
  have hδ_mem (n : ℕ) : MemLp (δ n) 2 (augMeasure μ) := by
    rw [memLp_iff]
    have hL := eLpNorm_nnreal_pow_eq_lintegral (μ := augMeasure μ) (f := δ n)
      (p := (2 : ℝ≥0)) two_ne_zero
      ((measurable_const : Measurable fun _ : D ⊕ ℕ ↦ (1 : ℂ)).indicator
        (hmeas n)).stronglyMeasurable.aestronglyMeasurable
    have hinr : ∫⁻ k : ℕ, ‖δ n (Sum.inr k)‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂Measure.count = 1 := by
      rw [show (fun k : ℕ ↦ ‖δ n (Sum.inr k)‖ₑ ^ ((2 : ℝ≥0) : ℝ)) =
            Set.indicator {n} (fun _ ↦ (1 : ℝ≥0∞)) by
          ext k; by_cases hkn : k = n <;> simp [δ, hkn],
        lintegral_indicator (MeasurableSet.singleton n), setLIntegral_const]; simp
    have hpow : eLpNorm (δ n) 2 (augMeasure μ) ^ ((2 : ℝ≥0) : ℝ) = 1 := by
      have hinl : ∫⁻ d : D, ‖δ n (Sum.inl d)‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂μ = 0 := by simp [δ]
      have hsum : ∫⁻ x : D ⊕ ℕ, ‖δ n x‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂augMeasure μ = 1 := by
        rw [augMeasure, lintegral_add_measure, MeasurableEmbedding.inl.lintegral_map,
          MeasurableEmbedding.inr.lintegral_map, hinl, hinr, zero_add]
      simpa [NNReal.coe_ofNat, ENNReal.coe_ofNat] using hL.trans hsum
    by_contra! htop; rw [top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hpow; exact ENNReal.one_ne_top hpow.symm
  let e : ℕ → Lp ℂ 2 (augMeasure μ) := fun n ↦ (hδ_mem n).toLp (δ n)
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_toLp_iff]; refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · have hcongr : (fun x : D ⊕ ℕ ↦ ‖δ n x‖ ^ 2) = Set.indicator {Sum.inr n} (fun _ ↦ 1) := by
        ext x; by_cases hx : x = Sum.inr n <;> simp [δ, hx]
      rw [hcongr, integral_indicator (hmeas n), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, augMeasure, add_apply, MeasurableEmbedding.inl.map_apply,
        MeasurableEmbedding.inr.map_apply,
        show Sum.inl ⁻¹' ({Sum.inr n} : Set (D ⊕ ℕ)) = ∅ by ext; simp,
        show Sum.inr ⁻¹' ({Sum.inr n} : Set (D ⊕ ℕ)) = {n} by ext; simp,
        measure_empty, zero_add, Measure.count_singleton]; simp
    · simp [show ∀ x : D ⊕ ℕ, δ n x * (starRingEnd ℂ) (δ m x) = 0 from fun x ↦ by
        by_cases hxm : x = Sum.inr m <;> simp [δ, hxm, hmn]]
  have hcard := (he_ortho.linearIndependent.comp
    (Fin.val : Fin (Module.finrank ℂ (Lp ℂ 2 (augMeasure μ)) + 1) → ℕ)
    Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

private lemma exists_countable_subset_eq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {F : Set (D → ℂ)} (hA : Function.IsAssumptionA μ F) :
    ∃ (F₀ : Set (D → ℂ)) (hsub : F₀ ⊆ F), F₀.Countable ∧
      (∀ n, MeasureTheory.samplingNumberE ℂ μ F n = MeasureTheory.samplingNumberE ℂ μ F₀ n) ∧
      ∀ k, Metric.kolmogorovWidthE ℂ (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) k =
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F₀ ↦ (hA.memLp f.1 (hsub f.2)).toLp f.1) k := by
  rcases hA with ⟨mF, hf, hsep, htoLp, heval⟩
  obtain ⟨T₀, hT₀_cnt, hT₀_dense⟩ :=
    @TopologicalSpace.exists_countable_dense F mF.toUniformSpace.toTopologicalSpace hsep
  have hdense : @Dense F mF.toUniformSpace.toTopologicalSpace
      (Subtype.val ⁻¹' (Subtype.val '' T₀)) := by
    simpa [Set.preimage_image_eq T₀ Subtype.coe_injective] using hT₀_dense
  exact ⟨Subtype.val '' T₀, Subtype.coe_image_subset F T₀, hT₀_cnt.image _,
    fun n ↦ @MeasureTheory.samplingNumberE_subset_dense D ℂ _ _ μ F (Subtype.val '' T₀)
      (Subtype.coe_image_subset F T₀) mF.toUniformSpace.toTopologicalSpace hdense hf htoLp heval n,
    fun k ↦ @MeasureTheory.kolmogorovWidthE_range_toLp_eq_of_dense D ℂ _ _ μ F (Subtype.val '' T₀)
      (Subtype.coe_image_subset F T₀) mF.toUniformSpace.toTopologicalSpace hdense hf htoLp k⟩

private lemma samplingNumberE_le_augMeasure {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [Nonempty D] {F : Set (D → ℂ)} (hf : ∀ f ∈ F, MemLp f 2 μ) (n : ℕ) :
    MeasureTheory.samplingNumberE ℂ μ F n ≤
      MeasureTheory.samplingNumberE ℂ (augMeasure μ) (extFun '' F) n := by
  have hf' : ∀ g ∈ extFun '' F, MemLp g 2 (augMeasure μ) :=
    fun _ ⟨f, hfF, h⟩ ↦ h ▸ memLp_extFun (hf f hfF)
  refine (MeasureTheory.le_samplingNumberE_iff ℂ (augMeasure μ) (extFun '' F) n).mpr
    fun x' φ' ↦ ?_
  let d₀ := Classical.arbitrary D
  let x : Fin n → D := fun i ↦ match x' i with | Sum.inl d => d | Sum.inr _ => d₀
  let φ : Fin n → Lp ℂ 2 μ := fun i ↦ match x' i with | Sum.inl _ => resLp μ (φ' i) | Sum.inr _ => 0
  refine (MeasureTheory.samplingNumberE_le_samplingErrorAtE ℂ μ F x φ).trans ?_
  rw [MeasureTheory.samplingErrorAtE_eq_iSup_edist hf x φ,
    MeasureTheory.samplingErrorAtE_eq_iSup_edist hf' x' φ']
  refine iSup_le fun f ↦ ?_
  let f' : (extFun '' F) := ⟨extFun f.1, Set.mem_image_of_mem extFun f.2⟩
  have htoLp : resLp μ ((hf' f'.1 f'.2).toLp f'.1) = (hf f.1 f.2).toLp f.1 := by
    dsimp [f']; rw [← extLp_toLp (hf f.1 f.2), resLp_extLp]
  have happrox : resLp μ (MeasureTheory.samplingApprox x' φ' f'.1) =
      MeasureTheory.samplingApprox x φ f.1 := by
    change resLp μ (∑ i : Fin n, f'.1 (x' i) • φ' i) = ∑ i : Fin n, f.1 (x i) • φ i
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by cases hx' : x' i <;> simp [f', extFun, x, φ, hx']
  have hed : edist ((hf f.1 f.2).toLp f.1) (MeasureTheory.samplingApprox x φ f.1) ≤
      edist ((hf' f'.1 f'.2).toLp f'.1) (MeasureTheory.samplingApprox x' φ' f'.1) := by
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← htoLp, ← happrox, ← map_sub]
    exact resLp_enorm_le μ _
  exact hed.trans (le_iSup (fun g : (extFun '' F) ↦
    edist ((hf' g.1 g.2).toLp g.1) (MeasureTheory.samplingApprox x' φ' g.1)) f')

private lemma kolmogorovWidthE_augMeasure_le {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {F : Set (D → ℂ)} (hf : ∀ f ∈ F, MemLp f 2 μ)
    (hf' : ∀ g ∈ extFun '' F, MemLp g 2 (augMeasure μ)) (k : ℕ) :
    Metric.kolmogorovWidthE ℂ (Set.range fun g : (extFun '' F) ↦ (hf' g.1 g.2).toLp g.1) k ≤
      Metric.kolmogorovWidthE ℂ (Set.range fun f : F ↦ (hf f.1 f.2).toLp f.1) k := by
  let S := Set.range fun f : F ↦ (hf f.1 f.2).toLp f.1
  let S' := Set.range fun g : (extFun '' F) ↦ (hf' g.1 g.2).toLp g.1
  have hS'_eq : S' = (extLp μ).toContinuousLinearMap '' S := by
    ext y; constructor
    · rintro ⟨⟨g, ⟨f, hfF, rfl⟩⟩, rfl⟩
      exact ⟨(hf f hfF).toLp f, ⟨⟨f, hfF⟩, rfl⟩, extLp_toLp (hf f hfF)⟩
    · rintro ⟨_, ⟨⟨f, hfF⟩, rfl⟩, rfl⟩
      exact ⟨⟨extFun f, ⟨f, hfF, rfl⟩⟩, (extLp_toLp (hf f hfF)).symm⟩
  change Metric.kolmogorovWidthE ℂ S' k ≤ Metric.kolmogorovWidthE ℂ S k
  rw [hS'_eq]
  refine (Metric.kolmogorovWidthE_image_clm_le (extLp μ).toContinuousLinearMap S k).trans ?_
  have hnorm : ‖(extLp μ).toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp)
  exact (mul_le_mul_left hnorm _).trans_eq (one_mul _)

end InfiniteDimReduction

/-! ### 2. Infinite-Dimensional Weighted-RKHS Reduction (`samplingNumberE_le_of_weighted_bound`) -/

section WeightedReduction

private lemma summable_nat_mul_norm_sq_of_tail_bound
    {fHat : ℕ → ℂ} (hfHat_sq : Summable fun k : ℕ ↦ ‖fHat k‖ ^ 2)
    {m : ℕ} {d : ℕ → ℝ} (hd_sq : Summable fun k : {k : ℕ // m ≤ k} ↦ d k.1 ^ 2)
    (htail : ∀ n : ℕ, 4 * m ≤ n →
      ∑' k : {k : ℕ // n ≤ k}, ‖fHat k.1‖ ^ 2 ≤ 4 * d (n / 4) ^ 2) :
    Summable fun k : ℕ ↦ (k : ℝ) * ‖fHat k‖ ^ 2 := by
  rw [← summable_nat_add_iff (4 * m)]
  have h1 : Summable fun j : ℕ ↦ (4 * (m : ℝ)) * ‖fHat (j + 4 * m)‖ ^ 2 :=
    (hfHat_sq.comp_injective (fun _ _ h ↦ by omega)).mul_left _
  have h2 : Summable fun j : ℕ ↦ (j : ℝ) * ‖fHat (j + 4 * m)‖ ^ 2 := by
    let eqv4 : {n : ℕ // 4 * m ≤ n} ≃ ({k : ℕ // m ≤ k} × Fin 4) :=
      ⟨fun n ↦ (⟨n.1 / 4, by have := n.2; omega⟩, ⟨n.1 % 4, Nat.mod_lt _ (by decide)⟩),
       fun p ↦ ⟨4 * p.1.1 + p.2.1, by have := p.1.2; omega⟩,
       fun n ↦ Subtype.ext (Nat.div_add_mod n.1 4),
       fun ⟨⟨k, _⟩, ⟨t, _⟩⟩ ↦ by ext <;> dsimp <;> omega⟩
    have hsum_d : Summable fun n : {n : ℕ // 4 * m ≤ n} ↦ 4 * d (n.1 / 4) ^ 2 := by
      refine Summable.mul_left 4 (eqv4.symm.summable_iff.mp ?_)
      have hprod : Summable (fun p : {k : ℕ // m ≤ k} × Fin 4 ↦ d p.1.1 ^ 2) :=
        (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
          ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa using hd_sq.mul_left 4⟩
      exact hprod.congr fun ⟨k, t⟩ ↦ by
        change d k.1 ^ 2 = d ((4 * k.1 + t.1) / 4) ^ 2; rw [show (4 * k.1 + t.1) / 4 = k.1 by omega]
    let P : {k : ℕ // 4 * m ≤ k} → {n : ℕ // 4 * m ≤ n} → ℝ≥0∞ := fun k n ↦
      if n.1 ≤ k.1 then ENNReal.ofReal (‖fHat k.1‖ ^ 2) else 0
    have hrow (k : {k : ℕ // 4 * m ≤ k}) :
        ENNReal.ofReal ((k.1 - 4 * m : ℕ) * ‖fHat k.1‖ ^ 2) ≤ ∑' n, P k n := by
      let s : Finset {n : ℕ // 4 * m ≤ n} := (Finset.Ico (4 * m) k.1).attach.map
        ⟨fun n ↦ ⟨n.1, (Finset.mem_Ico.mp n.2).1⟩, fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)⟩
      have hconst : ∀ n ∈ s, P k n = ENNReal.ofReal (‖fHat k.1‖ ^ 2) := fun n hn ↦ by
        rw [Finset.mem_map] at hn; obtain ⟨n₀, _, rfl⟩ := hn
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp n₀.2).2.le h
      have hs_sum : ∑ n ∈ s, P k n = ENNReal.ofReal ((k.1 - 4 * m : ℕ) * ‖fHat k.1‖ ^ 2) := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_map, Finset.card_attach,
          Nat.card_Ico, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      exact hs_sum.ge.trans (sum_le_tsum s)
    have hcol : ∑' n, ∑' k, P k n ≤
        ENNReal.ofReal (∑' n : {n : ℕ // 4 * m ≤ n}, 4 * d (n.1 / 4) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_d]
      refine tsum_le_tsum fun n ↦ ?_
      let emb : {k : ℕ // n.1 ≤ k} → {k : ℕ // 4 * m ≤ k} := fun k ↦ ⟨k.1, n.2.trans k.2⟩
      have hsupp : Function.support (fun k ↦ P k n) ⊆ Set.range emb := fun k hk ↦ by
        by_contra hnot
        exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h fun hle ↦ hnot ⟨⟨k.1, hle⟩, rfl⟩)
      have hcol' : ∑' k, P k n = ∑' k : {k : ℕ // n.1 ≤ k}, ENNReal.ofReal (‖fHat k.1‖ ^ 2) :=
        (Function.Injective.tsum_eq (fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)) hsupp).symm.trans
          (tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd k.2 h)
      rw [hcol', ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hfHat_sq.comp_injective Subtype.val_injective)]
      exact ENNReal.ofReal_le_ofReal (htail n.1 n.2)
    have hsum_sub := (summable_and_tsum_le_of_tonelli
      (fun k : {k : ℕ // 4 * m ≤ k} ↦ (k.1 - 4 * m : ℕ) * ‖fHat k.1‖ ^ 2)
      (fun _ ↦ by positivity) P (tsum_nonneg fun _ ↦ by positivity) hrow hcol).1
    exact ((tailShiftEquiv (4 * m)).summable_iff.mpr hsum_sub).congr fun j ↦ by
      change ((j + 4 * m - 4 * m : ℕ) : ℝ) * ‖fHat (j + 4 * m)‖ ^ 2 = _; simp
  exact (h1.add h2).congr fun j ↦ by push_cast; ring

private lemma summable_tsum_compl_norm_sq_eq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {σ : ℕ → ℝ} (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    {b : ℕ → D → ℂ} (hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ)
    (hb_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k))) :
    μ {x : D | Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2}ᶜ = 0 := by
  have hmeas (k : ℕ) : AEMeasurable (fun x : D ↦ ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2)) μ :=
    ((hb_mem k).aestronglyMeasurable.norm.pow 2 |>.const_mul (σ k ^ 2)).aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ x : D, ∑' k : ℕ, ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2) ∂μ < ⊤ := by
    rw [lintegral_tsum hmeas]
    have hterm (k : ℕ) : ∫⁻ x : D, ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2) ∂μ =
        ENNReal.ofReal (σ k ^ 2) := by
      have hcongr : (fun x : D ↦ ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2)) =ᵐ[μ]
          fun x ↦ ENNReal.ofReal (σ k ^ 2) * ‖((hb_mem k).toLp (b k) : D → ℂ) x‖ₑ ^ 2 := by
        filter_upwards [(hb_mem k).coeFn_toLp] with x hx
        rw [hx, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
        (f := ((hb_mem k).toLp (b k) : D → ℂ)) (p := (2 : ℝ≥0)) two_ne_zero
        (Lp.aestronglyMeasurable _)
      have hnorm2 : ∫⁻ x : D, ‖((hb_mem k).toLp (b k) : D → ℂ) x‖ₑ ^ 2 ∂μ =
          ‖(hb_mem k).toLp (b k)‖ₑ ^ 2 := by
        simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, Lp.eNorm_def]
          using hp.symm
      rw [lintegral_congr_ae hcongr,
        lintegral_const_mul'' _ ((Lp.aestronglyMeasurable _).eNorm.pow_const 2),
        hnorm2, ← ofReal_norm, hb_ortho.norm_eq_one k, ENNReal.ofReal_one, one_pow, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hσ_sum]
    exact ENNReal.ofReal_lt_top
  have hnull : μ {x : D | ¬ (∑' k : ℕ, ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2) < ⊤)} = 0 :=
    ae_iff.mp (ae_lt_top' (AEMeasurable.tsum hmeas) hlint.ne)
  have hsub : {x : D | Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2}ᶜ ⊆
      {x : D | ¬ (∑' k : ℕ, ENNReal.ofReal (σ k ^ 2 * ‖b k x‖ ^ 2) < ⊤)} :=
    fun x hx hlt ↦ hx (summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity) hlt.ne)
  exact measure_mono_null hsub hnull

private lemma tsum_inner_tail_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : ℕ → E} (hb : Orthonormal ℂ b) (n : ℕ) (f : E) :
    ∑' k : {k : ℕ // n ≤ k}, ‖⟪b k.1, f⟫_ℂ‖ ^ 2 ≤
      ‖f - ∑ k ∈ Finset.range n, ⟪b k, f⟫_ℂ • b k‖ ^ 2 := by
  let g := f - ∑ k ∈ Finset.range n, ⟪b k, f⟫_ℂ • b k
  have hinner (k : {k : ℕ // n ≤ k}) : ⟪b k.1, f⟫_ℂ = ⟪b k.1, g⟫_ℂ := by
    dsimp [g]; rw [inner_sub_right, inner_sum]
    have h0 : ∑ j ∈ Finset.range n, ⟪b k.1, ⟪b j, f⟫_ℂ • b j⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : k.1 ≠ j := by have := Finset.mem_range.mp hj; have := k.2; omega
        rw [inner_smul_right, hb.inner_eq_zero hne, mul_zero]
    rw [h0, sub_zero]
  simp_rw [hinner]
  exact (tsum_comp_le_tsum_of_inj (hb.inner_products_summable g) (fun _ ↦ sq_nonneg _)
    Subtype.val_injective).trans (hb.tsum_inner_products_le g)

private lemma samplingNumberE_le_of_weighted_bound
    {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
    (hinf : ¬ FiniteDimensional ℂ (Lp ℂ 2 μ)) (F : Set (D → ℂ))
    (hF_cnt : F.Countable) (hf_mem : ∀ f ∈ F, MemLp f 2 μ)
    {m m' : ℕ} (hm1 : 1 ≤ m) (hm'1 : 4 * m ≤ m')
    {σ : ℕ → ℝ} (hσ_pos : ∀ k : ℕ, 0 < σ k) (hσ_anti : StrictAnti σ)
    (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    (hd_ne_top : ∀ k : ℕ, m ≤ k →
      Metric.kolmogorovWidthE ℂ (Set.range fun f : F ↦ (hf_mem f.1 f.2).toLp f.1) k ≠ ⊤)
    (hd_sq_sum : Summable fun k : {k : ℕ // m ≤ k} ↦
      (Metric.kolmogorovWidthE ℂ (Set.range fun f : F ↦ (hf_mem f.1 f.2).toLp f.1) k.1).toReal ^ 2)
    (R_err : ℝ)
    (htail : ∀ (fHat : ℕ → ℂ), (Summable fun k : ℕ ↦ ‖fHat k‖ ^ 2) →
      (∀ n : ℕ, 4 * m ≤ n →
        ∑' k : {k : ℕ // n ≤ k}, ‖fHat k.1‖ ^ 2 ≤
          4 * (Metric.kolmogorovWidthE ℂ
            (Set.range fun f : F ↦ (hf_mem f.1 f.2).toLp f.1) (n / 4)).toReal ^ 2) →
      Summable (fun k : {k : ℕ // m' ≤ k} ↦ ‖fHat k.1‖ ^ 2 / σ k.1 ^ 2) ∧
        433 * max (σ m' ^ 2) ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k}, σ k.1 ^ 2) *
          (∑' k : {k : ℕ // m' ≤ k}, ‖fHat k.1‖ ^ 2 / σ k.1 ^ 2) ≤ R_err) :
    MeasureTheory.samplingNumberE ℂ μ F (43200 * m') ≤ ENNReal.ofReal (Real.sqrt R_err) := by
  let d : ℕ → ℝ := fun k ↦
    (Metric.kolmogorovWidthE ℂ (Set.range fun f : F ↦ (hf_mem f.1 f.2).toLp f.1) k).toReal
  obtain ⟨b_lp, hb_lp_ortho, hb_lp_proj⟩ :=
    lem_basis hinf (Set.range fun f : F ↦ (hf_mem f.1 f.2).toLp f.1)
  let b : ℕ → D → ℂ := fun k ↦ (b_lp k : D → ℂ)
  have hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ := fun k ↦ Lp.memLp (b_lp k)
  have hb_toLp (k : ℕ) : (hb_mem k).toLp (b k) = b_lp k := Lp.toLp_coeFn (b_lp k) (hb_mem k)
  have hb_ortho_rep : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k)) := by
    simpa only [hb_toLp] using hb_lp_ortho
  have htend_d : Tendsto (fun n : ℕ ↦ d (n / 4)) atTop (𝓝 0) := by
    have hlim := ((tailShiftEquiv m).summable_iff.mpr hd_sq_sum).tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨4 * (N + m), fun n hn ↦ ?_⟩
    have hlt := hN (n / 4 - m) (by omega)
    dsimp [tailShiftEquiv] at hlt
    rw [Nat.sub_add_cancel (by omega : m ≤ n / 4), Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  have hproj_norm (f : F) {n : ℕ} (hn : 4 * m ≤ n) :
      ‖(hf_mem f.1 f.2).toLp f.1 -
          ∑ k ∈ Finset.range n, ⟪b_lp k, (hf_mem f.1 f.2).toLp f.1⟫_ℂ • b_lp k‖ ≤
        2 * d (n / 4) := by
    simpa [d, ofReal_norm, ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (hd_ne_top (n / 4) (by omega)))
      (hb_lp_proj n (by omega) _ ⟨f, rfl⟩)
  have hf_hasSum (f : F) :
      HasSum (fun k : ℕ ↦ ⟪b_lp k, (hf_mem f.1 f.2).toLp f.1⟫_ℂ • b_lp k)
        ((hf_mem f.1 f.2).toLp f.1) := by
    let f_lp := (hf_mem f.1 f.2).toLp f.1
    have hG := rademacherMenchov_hasSum_Lp hb_lp_ortho (hb_lp_ortho.inner_products_summable f_lp)
    have htend_f : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ⟪b_lp k, f_lp⟫_ℂ • b_lp k)
        atTop (𝓝 f_lp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using htend_d.const_mul (2 : ℝ))
      filter_upwards [Filter.eventually_ge_atTop (4 * m)] with n hn
      simpa only [norm_sub_rev] using hproj_norm f hn
    rwa [tendsto_nhds_unique hG.tendsto_sum_nat htend_f] at hG
  have hf_tail (f : F) (n : ℕ) (hn : 4 * m ≤ n) :
      ∑' k : {k : ℕ // n ≤ k}, ‖⟪b_lp k.1, (hf_mem f.1 f.2).toLp f.1⟫_ℂ‖ ^ 2 ≤
        4 * d (n / 4) ^ 2 :=
    (tsum_inner_tail_le_norm_sq hb_lp_ortho n _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (hproj_norm f hn) 2).trans_eq (by ring))
  have hf_ae_conv (f : F) : ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ⟪b_lp k, (hf_mem f.1 f.2).toLp f.1⟫_ℂ * b k x)
        atTop (𝓝 (f.1 x)) := by
    let f_lp := (hf_mem f.1 f.2).toLp f.1
    have hae_lp := rademacherMenchov_ae_tendsto_of_hasSum_Lp_of_summable_nat_mul_sq hb_lp_ortho
      (summable_nat_mul_norm_sq_of_tail_bound (d := d)
        (hb_lp_ortho.inner_products_summable f_lp) hd_sq_sum (hf_tail f)) (hf_hasSum f)
    have hae_b : ∀ᵐ x ∂μ, ∀ k : ℕ, (b_lp k : D → ℂ) x = b k x := ae_all_iff.mpr fun _ ↦ ae_eq_refl _
    filter_upwards [hae_lp, (hf_mem f.1 f.2).coeFn_toLp, hae_b] with x hx_tend hx_f hx_b
    simpa only [hx_f, b] using hx_tend
  have hcntF : Countable F := hF_cnt.to_subtype
  let E_f (f : F) : Set D := {x : D | Tendsto (fun N : ℕ ↦
    ∑ k ∈ Finset.range N, ⟪b_lp k, (hf_mem f.1 f.2).toLp f.1⟫_ℂ * b k x) atTop (𝓝 (f.1 x))}ᶜ
  let D₀ : Set D := ({x : D | Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2}ᶜ ∪ ⋃ f : F, E_f f)ᶜ
  have hD₀_null : μ D₀ᶜ = 0 := by
    rw [compl_compl]
    exact measure_union_null (summable_tsum_compl_norm_sq_eq hσ_sum hb_mem hb_ortho_rep)
      (measure_iUnion_null fun f ↦ ae_iff.mp (hf_ae_conv f))
  have hK_sum : ∀ x ∈ D₀, Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2 := fun x hx ↦ by
    by_contra hnot; exact hx (Or.inl hnot)
  let H := WeightedOrthoRKHS hb_mem hb_ortho_rep hσ_pos hσ_sum hD₀_null hK_sum
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let hH_mem : ∀ g : H, MemLp (g : D₀ → ℂ) 2 μ₀ := WeightedOrthoRKHS.memLp
  let hH_trace : rkhsFiniteTrace H μ₀ := WeightedOrthoRKHS.rkhsFiniteTrace_weightedOrthoRKHS
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hH_mem hH_trace
  obtain ⟨n, x₀, φ₀, hn, _, hlocal⟩ :=
    main_theorem_local (hmem := hH_mem) hH_trace (m := m') (by omega)
  let T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
    Lp.compMeasurePreservingₗᵢ ℂ (Subtype.val : D₀ → D)
      (measurePreserving_subtypeVal_comap hD₀_null)
  have hT_ψ_ex (φ : H) : ∃ ψ : Lp ℂ 2 μ, T ψ = rkhsToLpCLM H μ₀ hH_mem φ := by
    let a : ℕ → ℂ := fun k ↦ φ.coeff k * (σ k : ℂ)
    have ha_sq : Summable fun k : ℕ ↦ ‖a k‖ ^ 2 := by
      obtain ⟨M, hM⟩ := hσ_sum.tendsto_atTop_zero.bddAbove_range
      have hc_sq : Summable fun k : ℕ ↦ ‖φ.coeff k‖ ^ 2 := by
        simpa using (lp.memℓp φ.coeff).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hc_sq.mul_left M)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (sq_nonneg _)
    refine ⟨∑' k : ℕ, a k • b_lp k, ?_⟩
    have hhas' : HasSum (fun k : ℕ ↦ a k •
        (memLp_comp_subtypeVal hD₀_null (hb_mem k)).toLp (fun x : D₀ ↦ b k x.1))
        (T (∑' k : ℕ, a k • b_lp k)) :=
      (T.toContinuousLinearMap.hasSum (rademacherMenchov_hasSum_Lp hb_lp_ortho ha_sq)).congr_fun
        fun k ↦ by
          change _ = T.toContinuousLinearMap (a k • b_lp k); rw [map_smul, ← hb_toLp k]; rfl
    exact hhas'.unique (WeightedOrthoRKHS.hasSum_rkhsToLpCLM φ)
  choose ψ hT_ψ using hT_ψ_ex
  let x : Fin n → D := fun i ↦ (x₀ i).1
  let ψ₀ : Fin n → Lp ℂ 2 μ := fun i ↦ ψ (φ₀ i)
  refine (MeasureTheory.samplingNumberE_antitone ℂ μ F hn).trans
    ((MeasureTheory.samplingNumberE_le_samplingErrorAtE ℂ μ F x ψ₀).trans ?_)
  rw [MeasureTheory.samplingErrorAtE_eq_iSup_edist hf_mem x ψ₀]
  refine iSup_le fun f ↦ ?_
  let f_lp := (hf_mem f.1 f.2).toLp f.1
  let fHat : ℕ → ℂ := fun k ↦ ⟪b_lp k, f_lp⟫_ℂ
  obtain ⟨htail_sum, htail_bd⟩ := htail fHat (hb_lp_ortho.inner_products_summable f_lp) (hf_tail f)
  have hcoeff_sq : Summable fun k : ℕ ↦ ‖fHat k / (σ k : ℂ)‖ ^ 2 := by
    rw [← summable_nat_add_iff m']
    refine (htail_sum.comp_injective (tailShiftEquiv m').injective).congr fun j ↦ ?_
    change ‖fHat (j + m')‖ ^ 2 / σ (j + m') ^ 2 = ‖fHat (j + m') / (σ (j + m') : ℂ)‖ ^ 2
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (hσ_pos _).le]
  let f_H : H := ⟨⟨fun k ↦ fHat k / (σ k : ℂ), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hcoeff_sq)⟩⟩
  have hf_H_eval (y : D₀) : (f_H : D₀ → ℂ) y = f.1 y.1 := by
    have hy_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, fHat k * b k y.1)
        atTop (𝓝 (f.1 y.1)) := by
      by_contra hnot; exact y.2 (Or.inr (Set.mem_iUnion.mpr ⟨f, hnot⟩))
    have hhas : HasSum (fun k : ℕ ↦ fHat k * b k y.1) (f_H y) :=
      (WeightedOrthoRKHS.hasSum_coe_apply f_H y).congr_fun fun k ↦ by
        dsimp [f_H]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hσ_pos k).ne')]
    exact tendsto_nhds_unique hhas.tendsto_sum_nat hy_tend
  have hT_f : T f_lp = rkhsToLpCLM H μ₀ hH_mem f_H := Lp.ext (by
    filter_upwards [(memLp_comp_subtypeVal hD₀_null (hf_mem f.1 f.2)).coeFn_toLp,
      (hH_mem f_H).coeFn_toLp] with y hy1 hy2
    change ((memLp_comp_subtypeVal hD₀_null (hf_mem f.1 f.2)).toLp
      (fun z : D₀ ↦ f.1 z.1) : D₀ → ℂ) y = _
    rw [rkhsToLpCLM_apply, hy1, hy2, hf_H_eval y])
  have happrox_eq : MeasureTheory.samplingApprox x ψ₀ f.1 = ∑ i : Fin n, f_H (x₀ i) • ψ₀ i :=
    Finset.sum_congr rfl fun i _ ↦ by change f.1 (x₀ i).1 • ψ₀ i = _; rw [hf_H_eval (x₀ i)]
  have hnorm_eq : ‖f_lp - MeasureTheory.samplingApprox x ψ₀ f.1‖ =
      ‖rkhsToLpCLM H μ₀ hH_mem f_H -
        ∑ i : Fin n, f_H (x₀ i) • rkhsToLpCLM H μ₀ hH_mem (φ₀ i)‖ := by
    rw [happrox_eq, ← T.norm_map, map_sub, map_sum, hT_f]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hT_ψ (φ₀ i)]
  have hproj_eq : ‖f_H - rkhsProj H μ₀ hH_mem hcomp m' f_H‖ ^ 2 =
      ∑' k : {k : ℕ // m' ≤ k}, ‖fHat k.1‖ ^ 2 / σ k.1 ^ 2 := by
    rw [WeightedOrthoRKHS.norm_sq_sub_rkhsProj hσ_anti hcomp m' f_H]
    refine tsum_congr fun k ↦ ?_
    change ‖fHat k.1 / (σ k.1 : ℂ)‖ ^ 2 = _
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (hσ_pos k.1).le]
  have hsing_le (k : ℕ) : (Metric.kolmogorovWidthE ℂ (Set.range fun g : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hH_mem g.1 g.2).toLp g.1) k).toReal = σ k := by
    rw [toReal_kolmogorovWidthE_rkhsUnitBall (hmem := hH_mem) k,
      WeightedOrthoRKHS.rkhsSingVal_eq hσ_anti.antitone k]
  have hsq_err : ‖f_lp - MeasureTheory.samplingApprox x ψ₀ f.1‖ ^ 2 ≤ R_err := by
    rw [hnorm_eq]; refine (hlocal f_H).trans ?_; simp_rw [hsing_le]; rw [hproj_eq]; exact htail_bd
  rw [Lp.edist_def, show eLpNorm (⇑f_lp - ⇑(MeasureTheory.samplingApprox x ψ₀ f.1)) 2 μ =
      ENNReal.ofReal ‖f_lp - MeasureTheory.samplingApprox x ψ₀ f.1‖ by
    rw [← Lp.edist_def, edist_dist, dist_eq_norm]]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hsq_err)

end WeightedReduction

/-! ### 3. Dyadic Block Summation & Proof of `thm_non_Hilbert` -/

section NonHilbertProof

private noncomputable def dyadicBlockEquiv (m' : ℕ) (hm' : 1 ≤ m') :
    {k : ℕ // m' ≤ k} ≃ (Σ ℓ : ℕ, Fin (m' * 2 ^ ℓ)) where
  toFun k :=
    let ℓ := Nat.log 2 (k.1 / m')
    have hq : 1 ≤ k.1 / m' := (Nat.le_div_iff_mul_le hm').mpr (by simpa using k.2)
    have hhigh : k.1 < m' * 2 ^ (ℓ + 1) := (Nat.lt_mul_div_succ k.1 hm').trans_le
      (Nat.mul_le_mul_left m' (Nat.lt_pow_succ_log_self one_lt_two (k.1 / m')))
    ⟨ℓ, ⟨k.1 - m' * 2 ^ ℓ, by rw [pow_succ, mul_two, mul_add] at hhigh; omega⟩⟩
  invFun p := ⟨m' * 2 ^ p.1 + p.2.1,
    by have := Nat.one_le_pow p.1 2 (by decide); nlinarith⟩
  left_inv k := by
    dsimp only; have hq : 1 ≤ k.1 / m' := (Nat.le_div_iff_mul_le hm').mpr (by simpa using k.2)
    exact Subtype.ext (Nat.add_sub_of_le
      ((Nat.mul_le_mul_left m' (Nat.pow_log_le_self 2 (by omega))).trans (Nat.mul_div_le k.1 m')))
  right_inv p := by
    rcases p with ⟨ℓ, ⟨j, hj⟩⟩; dsimp only
    have hlow : 2 ^ ℓ ≤ (m' * 2 ^ ℓ + j) / m' := (Nat.le_div_iff_mul_le hm').mpr (by nlinarith)
    have hhigh : (m' * 2 ^ ℓ + j) / m' < 2 ^ (ℓ + 1) :=
      (Nat.div_lt_iff_lt_mul hm').mpr (by rw [pow_succ] at *; nlinarith)
    have hlog : Nat.log 2 ((m' * 2 ^ ℓ + j) / m') = ℓ :=
      (Nat.log_eq_iff (Or.inr ⟨by decide, by
        have := Nat.one_le_pow ℓ 2 (by decide); omega⟩)).mpr ⟨hlow, hhigh⟩
    exact Sigma.ext hlog ((Fin.heq_ext_iff (congrArg (fun t ↦ m' * 2 ^ t) hlog)).mpr
      (by dsimp; rw [hlog]; omega))

private lemma summable_and_tsum_le_of_dyadic_block {m' : ℕ} (hm' : 1 ≤ m')
    {a : {k : ℕ // m' ≤ k} → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    {b : ℕ → ℝ} (hb_sum : Summable b)
    (hblock : ∀ ℓ : ℕ, ∑ j : Fin (m' * 2 ^ ℓ),
      a ((dyadicBlockEquiv m' hm').symm ⟨ℓ, j⟩) ≤ b ℓ) :
    Summable a ∧ ∑' k : {k : ℕ // m' ≤ k}, a k ≤ ∑' ℓ : ℕ, b ℓ := by
  have hb_nonneg (ℓ : ℕ) : 0 ≤ b ℓ := (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _).trans (hblock ℓ)
  have htsum_enn : ∑' k : {k : ℕ // m' ≤ k}, ENNReal.ofReal (a k) ≤
      ENNReal.ofReal (∑' ℓ : ℕ, b ℓ) := by
    rw [← (dyadicBlockEquiv m' hm').symm.tsum_eq, tsum_sigma']
    calc ∑' ℓ : ℕ, ∑' j : Fin (m' * 2 ^ ℓ),
            ENNReal.ofReal (a ((dyadicBlockEquiv m' hm').symm ⟨ℓ, j⟩))
        = ∑' ℓ : ℕ, ENNReal.ofReal (∑ j : Fin (m' * 2 ^ ℓ),
            a ((dyadicBlockEquiv m' hm').symm ⟨ℓ, j⟩)) := tsum_congr fun ℓ ↦ by
          rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ha_nonneg _]
      _ ≤ ∑' ℓ : ℕ, ENNReal.ofReal (b ℓ) := tsum_le_tsum fun ℓ ↦ ENNReal.ofReal_le_ofReal (hblock ℓ)
      _ = ENNReal.ofReal (∑' ℓ : ℕ, b ℓ) := (ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_sum).symm
  have ha_sum := summable_of_tsum_ofReal_ne_top ha_nonneg
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_enn)
  rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum] at htsum_enn
  exact ⟨ha_sum, (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb_nonneg)).mp htsum_enn⟩

private lemma tsum_nat_rpow_tail_le {q : ℝ} (hq : 1 < q) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : {k : ℕ // M ≤ k} ↦ (k.1 : ℝ) ^ (-q)) ∧
      ∑' k : {k : ℕ // M ≤ k}, (k.1 : ℝ) ^ (-q) ≤
        (1 - (2 : ℝ) ^ (1 - q))⁻¹ * (M : ℝ) ^ (1 - q) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - q) := by positivity
  have hr_lt : (2 : ℝ) ^ (1 - q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let b : ℕ → ℝ := fun ℓ ↦ (M : ℝ) ^ (1 - q) * ((2 : ℝ) ^ (1 - q)) ^ ℓ
  have hb_sum : Summable b := (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hblock (ℓ : ℕ) : ∑ j : Fin (M * 2 ^ ℓ),
      (((dyadicBlockEquiv M hM).symm ⟨ℓ, j⟩).1 : ℝ) ^ (-q) ≤ b ℓ := by
    have hterm (j : Fin (M * 2 ^ ℓ)) : (((dyadicBlockEquiv M hM).symm ⟨ℓ, j⟩).1 : ℝ) ^ (-q) ≤
        (M : ℝ) ^ (-q) * ((2 : ℝ) ^ (-q)) ^ ℓ := by
      change ((M * 2 ^ ℓ + j.1 : ℕ) : ℝ) ^ (-q) ≤ _
      have h1 : ((M * 2 ^ ℓ + j.1 : ℕ) : ℝ) ^ (-q) ≤ ((M : ℝ) * (2 : ℝ) ^ ℓ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast Nat.le_add_right (M * 2 ^ ℓ) j.1) (by linarith)
      rwa [Real.mul_rpow hM_pos.le (by positivity), rpow_two_pow] at h1
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast
    calc (M : ℝ) * (2 : ℝ) ^ ℓ * ((M : ℝ) ^ (-q) * ((2 : ℝ) ^ (-q)) ^ ℓ)
        = ((M : ℝ) * (M : ℝ) ^ (-q)) * ((2 : ℝ) * (2 : ℝ) ^ (-q)) ^ ℓ := by rw [mul_pow]; ring
      _ = b ℓ := by
          rw [← Real.rpow_one_add' hM_pos.le (by linarith : 1 + -q ≠ 0),
            ← Real.rpow_one_add' zero_le_two (by linarith : 1 + -q ≠ 0), ← sub_eq_add_neg]
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_dyadic_block
    (a := fun k : {k : ℕ // M ≤ k} ↦ (k.1 : ℝ) ^ (-q)) hM (fun _ ↦ by positivity) hb_sum hblock
  exact ⟨hsum, hle.trans_eq (by
    dsimp [b]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]; ring)⟩

private noncomputable def polySigma (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-α)
private lemma polySigma_pos (α : ℝ) (k : ℕ) : 0 < polySigma α k := by dsimp [polySigma]; positivity
private lemma polySigma_strictAnti {α : ℝ} (hα : 0 < α) : StrictAnti (polySigma α) := fun _ _ hjk ↦
  Real.rpow_lt_rpow_of_neg (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hjk 1) (by linarith)
private lemma summable_polySigma_sq {α : ℝ} (hα : 1 / 2 < α) :
    Summable fun k : ℕ ↦ polySigma α k ^ 2 :=
  (summable_nat_add_one_rpow_neg (by linarith : 1 < 2 * α)).congr fun k ↦ by
    dsimp [polySigma]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
private lemma polySigma_tail_max_le {α : ℝ} (hα : 1 / 2 < α) {m' : ℕ} (hm' : 1 ≤ m') :
    max (polySigma α m' ^ 2) ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k}, polySigma α k.1 ^ 2) ≤
      (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * (m' : ℝ) ^ (-(2 * α)) := by
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - 2 * α) := by positivity
  have hr_lt : (2 : ℝ) ^ (1 - 2 * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1r_ge : 1 ≤ (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hr_lt)).mpr (sub_le_self 1 hr_pos.le)
  have hpoly_le (k : ℕ) (hk : 1 ≤ k) : polySigma α k ^ 2 ≤ (k : ℝ) ^ (-(2 * α)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    dsimp [polySigma]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show -α * (2 : ℕ) = -(2 * α) by push_cast; ring]
    exact Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
  have hhead : polySigma α m' ^ 2 ≤ (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * (m' : ℝ) ^ (-(2 * α)) :=
    (hpoly_le m' hm').trans (le_mul_of_one_le_left (Real.rpow_nonneg hm'_pos.le _) h1r_ge)
  obtain ⟨hpow_summable, hpow_sum⟩ := tsum_nat_rpow_tail_le (q := 2 * α) (by linarith) hm'
  have hle_sum : ∑' k : {k : ℕ // m' ≤ k}, polySigma α k.1 ^ 2 ≤
      ∑' k : {k : ℕ // m' ≤ k}, (k.1 : ℝ) ^ (-(2 * α)) :=
    ((summable_polySigma_sq hα).comp_injective Subtype.val_injective).tsum_le_tsum
      (fun k ↦ hpoly_le k.1 (hm'.trans k.2)) hpow_summable
  have hm_inv : (m' : ℝ)⁻¹ * ((1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * (m' : ℝ) ^ (1 - 2 * α)) =
      (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * (m' : ℝ) ^ (-(2 * α)) := by
    have hpow : (m' : ℝ)⁻¹ * (m' : ℝ) ^ (1 - 2 * α) = (m' : ℝ) ^ (-(2 * α)) := by
      rw [sub_eq_add_neg, Real.rpow_add hm'_pos, Real.rpow_one, ← mul_assoc,
        inv_mul_cancel₀ hm'_pos.ne', one_mul]
    rw [← hpow]; ring
  exact max_le hhead ((mul_le_mul_of_nonneg_left (hle_sum.trans hpow_sum)
    (inv_nonneg.mpr hm'_pos.le)).trans_eq hm_inv)

private lemma polySigma_fHat_tail_le {p α : ℝ} (hp0 : 0 < p)
    (hα1 : 1 / 2 < α) (hα2 : α < 1 / p) {m K : ℕ} (hm1 : 1 ≤ m) (hK1 : 1 ≤ K)
    {d : ℕ → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (hd_anti : ∀ j k : ℕ, m ≤ j → j ≤ k → d k ≤ d j)
    (hd_p_sum : Summable fun k : {k : ℕ // m ≤ k} ↦ d k.1 ^ p)
    {fHat : ℕ → ℂ} (hfHat_sq : Summable fun k : ℕ ↦ ‖fHat k‖ ^ 2)
    (hfHat_tail : ∀ n : ℕ, 4 * m ≤ n →
      ∑' k : {k : ℕ // n ≤ k}, ‖fHat k.1‖ ^ 2 ≤ 4 * d (n / 4) ^ 2) :
    let m' := 8 * K * m
    Summable (fun k : {k : ℕ // m' ≤ k} ↦ ‖fHat k.1‖ ^ 2 / polySigma α k.1 ^ 2) ∧
      ∑' k : {k : ℕ // m' ≤ k}, ‖fHat k.1‖ ^ 2 / polySigma α k.1 ^ 2 ≤
        4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹ *
          (m' : ℝ) ^ (2 * α - 2 / p) * (∑' k : {k : ℕ // m ≤ k}, d k.1 ^ p) ^ (2 / p) := by
  intro m'
  have hm'1 : 1 ≤ m' := Nat.mul_pos (Nat.mul_pos (by decide) hK1) hm1
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast hm'1
  let S_p := ∑' k : {k : ℕ // m ≤ k}, d k.1 ^ p
  have hS_p_nonneg : 0 ≤ S_p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (hd_nonneg _) _
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * α - 2 / p) := by positivity
  have hr_lt : (2 : ℝ) ^ (2 * α - 2 / p) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    have : α * p < 1 := (lt_div_iff₀ hp0).mp hα2
    have hlt : 2 * α < 2 / p := by calc 2 * α = (2 * α * p) / p := by field_simp [hp0.ne']
      _ < 2 / p := by gcongr; linarith
    linarith
  let C_geom := 4 * (2 : ℝ) ^ (2 * α + 6 / p) * (m' : ℝ) ^ (2 * α - 2 / p) * S_p ^ (2 / p)
  let b : ℕ → ℝ := fun ℓ ↦ C_geom * ((2 : ℝ) ^ (2 * α - 2 / p)) ^ ℓ
  have hb_sum : Summable b := (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C_geom
  have hblock (ℓ : ℕ) : ∑ j : Fin (m' * 2 ^ ℓ),
      ‖fHat ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1‖ ^ 2 /
        polySigma α ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1 ^ 2 ≤ b ℓ := by
    have hcoeff_bd (j : Fin (m' * 2 ^ ℓ)) :
        (polySigma α ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1 ^ 2)⁻¹ ≤
          ((m' : ℝ) * (2 : ℝ) ^ (ℓ + 1)) ^ (2 * α) := by
      change (polySigma α (m' * 2 ^ ℓ + j.1) ^ 2)⁻¹ ≤ _; dsimp [polySigma]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -α * (2 : ℕ) = -(2 * α) by push_cast; ring,
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m' * 2 ^ ℓ + j.1 : ℕ) + 1), neg_neg]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact_mod_cast (show m' * 2 ^ ℓ + j.1 + 1 ≤ m' * 2 ^ (ℓ + 1) by
        rw [pow_succ, mul_two, mul_add]; have := j.2; omega)
    have h2pow : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by decide)
    let M_ℓ := K * m * 2 ^ ℓ
    have hM_real : (0 : ℝ) < M_ℓ := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hm1) h2pow
    have hm_le_M : m ≤ M_ℓ :=
      (Nat.le_mul_of_pos_left m hK1).trans (Nat.le_mul_of_pos_right _ h2pow)
    have hd_M_le : d (2 * M_ℓ) ^ p ≤ (M_ℓ : ℝ)⁻¹ * S_p := by
      have hle_S := mul_val_le_tsum_of_antitone hm_le_M (b := 2 * M_ℓ)
        (fun _ ↦ Real.rpow_nonneg (hd_nonneg _) _)
        (fun j k hj hjk ↦ Real.rpow_le_rpow (hd_nonneg _) (hd_anti j k hj hjk) hp0.le) hd_p_sum
      rw [show 2 * M_ℓ - M_ℓ = M_ℓ by omega] at hle_S
      calc d (2 * M_ℓ) ^ p = (M_ℓ : ℝ)⁻¹ * ((M_ℓ : ℝ) * d (2 * M_ℓ) ^ p) := by
            field_simp [hM_real.ne']
        _ ≤ (M_ℓ : ℝ)⁻¹ * S_p := mul_le_mul_of_nonneg_left hle_S (inv_nonneg.mpr hM_real.le)
    have hd_sq_le : d (m' * 2 ^ ℓ / 4) ^ 2 ≤
        (8 : ℝ) ^ (2 / p) * (m' : ℝ) ^ (-(2 / p)) * ((2 : ℝ) ^ (-(2 / p))) ^ ℓ * S_p ^ (2 / p) := by
      rw [show m' * 2 ^ ℓ / 4 = 2 * M_ℓ by
        rw [show m' * 2 ^ ℓ = 4 * (2 * M_ℓ) by dsimp [m', M_ℓ]; ring,
          Nat.mul_div_right _ (by decide)]]
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hd_nonneg _) _) hd_M_le
        (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [← Real.rpow_mul (hd_nonneg _),
        show p * (2 / p) = (2 : ℕ) by field_simp [hp0.ne']; norm_num,
        Real.rpow_natCast] at hrpow
      have hM_eq : (M_ℓ : ℝ)⁻¹ = 8 * (m' : ℝ)⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ := by
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have h20 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
        rw [show (M_ℓ : ℝ) = (K : ℝ) * (m : ℝ) * (2 : ℝ) ^ ℓ by dsimp [M_ℓ]; push_cast; ring,
          show (m' : ℝ) = 8 * (K : ℝ) * (m : ℝ) by dsimp [m']; push_cast; ring]
        field_simp [hK0, hm0, h20]
      rw [hM_eq, Real.mul_rpow (by positivity) hS_p_nonneg,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hm'_pos.le, Real.inv_rpow (by positivity), ← Real.rpow_neg hm'_pos.le,
        ← Real.rpow_neg (by positivity), rpow_two_pow ℓ (-(2 / p))] at hrpow
      simpa only [mul_assoc] using hrpow
    have hsum_fhat : ∑ j : Fin (m' * 2 ^ ℓ),
        ‖fHat ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1‖ ^ 2 ≤ 4 * d (m' * 2 ^ ℓ / 4) ^ 2 :=
      (sum_fin_add_le_tsum_tail (fun _ ↦ sq_nonneg _) hfHat_sq (m' * 2 ^ ℓ) (m' * 2 ^ ℓ)).trans
        (hfHat_tail (m' * 2 ^ ℓ) (by
          dsimp [m']
          calc 4 * m ≤ 8 * m := by omega
            _ ≤ 8 * m * (K * 2 ^ ℓ) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hK1 h2pow)
            _ = 8 * K * m * 2 ^ ℓ := by ring))
    have h8 : (8 : ℝ) ^ (2 / p) = (2 : ℝ) ^ (6 / p) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
    have h2a : ((m' : ℝ) * (2 : ℝ) ^ (ℓ + 1)) ^ (2 * α) =
        (m' : ℝ) ^ (2 * α) * (2 : ℝ) ^ (2 * α) * ((2 : ℝ) ^ (2 * α)) ^ ℓ := by
      rw [pow_succ', Real.mul_rpow hm'_pos.le (by positivity),
        Real.mul_rpow zero_le_two (by positivity), rpow_two_pow ℓ (2 * α)]; ring
    calc ∑ j : Fin (m' * 2 ^ ℓ), ‖fHat ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1‖ ^ 2 /
          polySigma α ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1 ^ 2
        ≤ ((m' : ℝ) * (2 : ℝ) ^ (ℓ + 1)) ^ (2 * α) * ∑ j : Fin (m' * 2 ^ ℓ),
            ‖fHat ((dyadicBlockEquiv m' hm'1).symm ⟨ℓ, j⟩).1‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
            rw [div_eq_mul_inv, mul_comm]
            exact mul_le_mul_of_nonneg_right (hcoeff_bd j) (sq_nonneg _)
      _ ≤ ((m' : ℝ) * (2 : ℝ) ^ (ℓ + 1)) ^ (2 * α) * (4 * ((8 : ℝ) ^ (2 / p) *
            (m' : ℝ) ^ (-(2 / p)) * ((2 : ℝ) ^ (-(2 / p))) ^ ℓ * S_p ^ (2 / p))) :=
          mul_le_mul_of_nonneg_left
            (hsum_fhat.trans (mul_le_mul_of_nonneg_left hd_sq_le (by norm_num))) (by positivity)
      _ = 4 * ((2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (6 / p)) *
            ((m' : ℝ) ^ (2 * α) * (m' : ℝ) ^ (-(2 / p))) * S_p ^ (2 / p) *
            ((2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 / p))) ^ ℓ := by rw [h8, h2a, mul_pow]; ring
      _ = b ℓ := by
          dsimp [b, C_geom]; rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hm'_pos,
            ← Real.rpow_add zero_lt_two, show 2 * α + -(2 / p) = 2 * α - 2 / p by ring]
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_dyadic_block
    (a := fun k : {k : ℕ // m' ≤ k} ↦ ‖fHat k.1‖ ^ 2 / polySigma α k.1 ^ 2) (b := b) hm'1
    (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hb_sum hblock
  exact ⟨hsum, hle.trans_eq (by
    dsimp [b, C_geom]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]; ring)⟩

private lemma polySigma_bound_step {p α : ℝ} (hα : 1 / 2 < α)
    {K m : ℕ} (hm1 : 1 ≤ m) (hK1 : 1 ≤ K) {C_p S_p : ℝ} (hS_p_nonneg : 0 ≤ S_p)
    (hC_eq : C_p = 433 * (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ *
      (4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹))
    (hK_bd : C_p * (8 * (K : ℝ)) ^ (-(2 / p)) ≤ 1)
    {A B : ℝ} (hA : A ≤ (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * ((8 * K * m : ℕ) : ℝ) ^ (-(2 * α)))
    (hB_nonneg : 0 ≤ B)
    (hB : B ≤ 4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹ *
      ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p) * S_p ^ (2 / p)) :
    433 * A * B ≤ ((m : ℝ)⁻¹ * S_p) ^ (2 / p) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm'_pos : (0 : ℝ) < (8 * K * m : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) hK1) hm1
  have h12_pos : 0 < 1 - (2 : ℝ) ^ (1 - 2 * α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 433))
    hB hB_nonneg (by positivity)
  have hpow_m' : ((8 * K * m : ℕ) : ℝ) ^ (-(2 * α)) * ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p) =
      (8 * (K : ℝ)) ^ (-(2 / p)) * (m : ℝ) ^ (-(2 / p)) := by
    rw [← Real.rpow_add hm'_pos, show -(2 * α) + (2 * α - 2 / p) = -(2 / p) by ring,
      show ((8 * K * m : ℕ) : ℝ) = (8 * (K : ℝ)) * (m : ℝ) by push_cast; ring,
      Real.mul_rpow (by positivity) hm_pos.le]
  have hm_inv : (m : ℝ) ^ (-(2 / p)) * S_p ^ (2 / p) = ((m : ℝ)⁻¹ * S_p) ^ (2 / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hm_pos.le) hS_p_nonneg, Real.inv_rpow hm_pos.le,
      ← Real.rpow_neg hm_pos.le]
  refine hprod.trans ?_
  have hrearr :
      433 * ((1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * ((8 * K * m : ℕ) : ℝ) ^ (-(2 * α))) *
        (4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹ *
          ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p) * S_p ^ (2 / p)) =
      C_p * (((8 * K * m : ℕ) : ℝ) ^ (-(2 * α)) *
        ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p)) * S_p ^ (2 / p) := by
    rw [hC_eq]; ring
  calc 433 * ((1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ * ((8 * K * m : ℕ) : ℝ) ^ (-(2 * α))) *
        (4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹ *
          ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p) * S_p ^ (2 / p))
      = C_p * (((8 * K * m : ℕ) : ℝ) ^ (-(2 * α)) *
          ((8 * K * m : ℕ) : ℝ) ^ (2 * α - 2 / p)) * S_p ^ (2 / p) := hrearr
    _ = (C_p * (8 * (K : ℝ)) ^ (-(2 / p))) * ((m : ℝ)⁻¹ * S_p) ^ (2 / p) := by
          rw [hpow_m', ← hm_inv]; ring
    _ ≤ 1 * ((m : ℝ)⁻¹ * S_p) ^ (2 / p) :=
          mul_le_mul_of_nonneg_right hK_bd (Real.rpow_nonneg (by positivity) _)
    _ = ((m : ℝ)⁻¹ * S_p) ^ (2 / p) := one_mul _

private lemma exists_polySigma_params {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ (α C_p : ℝ) (K : ℕ), 1 / 2 < α ∧ α < 1 / p ∧ 1 ≤ K ∧
      C_p = 433 * (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ *
        (4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹) ∧
      C_p * (8 * (K : ℝ)) ^ (-(2 / p)) ≤ 1 := by
  let α : ℝ := (1 / 2 + 1 / p) / 2
  have h1p : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2
  have hα1 : 1 / 2 < α := by dsimp [α]; linarith
  have hα2 : α < 1 / p := by dsimp [α]; linarith
  have h1_2a : 0 < 1 - (2 : ℝ) ^ (1 - 2 * α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have h2a_2p : 0 < 1 - (2 : ℝ) ^ (2 * α - 2 / p) := by
    refine sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_)
    have : α * p < 1 := (lt_div_iff₀ hp0).mp hα2
    have h2 : 2 * α < 2 / p := by calc 2 * α = (2 * α * p) / p := by field_simp [hp0.ne']
      _ < 2 / p := by gcongr; linarith
    linarith
  let C_p : ℝ := 433 * (1 - (2 : ℝ) ^ (1 - 2 * α))⁻¹ *
    (4 * (2 : ℝ) ^ (2 * α + 6 / p) * (1 - (2 : ℝ) ^ (2 * α - 2 / p))⁻¹)
  have hC_pos : 0 < C_p := by positivity
  let K : ℕ := Nat.ceil (C_p ^ (p / 2)) + 1
  have hK_bd : C_p * (8 * (K : ℝ)) ^ (-(2 / p)) ≤ 1 := by
    have hK_le : C_p ^ (p / 2) ≤ 8 * (K : ℝ) := by
      have hc : C_p ^ (p / 2) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (C_p ^ (p / 2))))
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hK_le (by positivity : (0 : ℝ) ≤ 2 / p)
    rw [← Real.rpow_mul hC_pos.le, show (p / 2) * (2 / p) = 1 by field_simp [hp0.ne'],
      Real.rpow_one] at hrpow
    rw [Real.rpow_neg (by positivity), mul_inv_le_iff₀ (by positivity)]
    simpa only [one_mul] using hrpow
  exact ⟨α, C_p, K, hα1, hα2, by omega, rfl, hK_bd⟩

/-- **General-Class Sampling Bound (`main.tex`, , L382--396).**
For every $0 < p < 2$, there exists a constant $c_p \in \mathbb{N}$ ($0 < c_p$) depending only on
$p$ such that for any nonempty domain $D$, measure $\mu$, function class
$F \subseteq D \to \mathbb{C}$ satisfying `Function.IsAssumptionA μ F`, and integer $m \ge 1$,
$$g_{c_p m}(F) \le \left( \frac{1}{m} \sum_{k \ge m} d_k(F)^p \right)^{1/p}.$$ -/
theorem thm_non_Hilbert (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ c : ℕ, 0 < c ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) (m : ℕ), 1 ≤ m →
          MeasureTheory.samplingNumberE ℂ μ F (c * m) ≤
            (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
              Metric.kolmogorovWidthE ℂ
                (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) k.1 ^ p) ^ (1 / p) := by
  obtain ⟨α, C_p, K, hα1, hα2, hK1, hC_eq, hK_bd⟩ := exists_polySigma_params hp0 hp2
  refine ⟨43200 * (8 * K), by positivity, fun {D} {_mD} {μ} _ F hA m hm1 ↦ ?_⟩
  obtain ⟨F₀, hsub, hF₀_cnt, hsamp_eq, hwidth_eq⟩ := exists_countable_subset_eq hA
  have hf₀_mem : ∀ f ∈ F₀, MemLp f 2 μ := fun f hf ↦ hA.memLp f (hsub hf)
  let F' := extFun '' F₀
  have hF'_cnt : F'.Countable := hF₀_cnt.image extFun
  have hf'_mem : ∀ g ∈ F', MemLp g 2 (augMeasure μ) :=
    fun _ ⟨f, hf, h⟩ ↦ h ▸ memLp_extFun (hf₀_mem f hf)
  let d_E (k : ℕ) : ℝ≥0∞ :=
    Metric.kolmogorovWidthE ℂ (Set.range fun g : F' ↦ (hf'_mem g.1 g.2).toLp g.1) k
  have hrhs_mono : (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, d_E k.1 ^ p) ^ (1 / p) ≤
      (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) k.1 ^ p) ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow (mul_le_mul_right (tsum_le_tsum fun k ↦
      ENNReal.rpow_le_rpow ?_ hp0.le) _) (one_div_pos.mpr hp0).le
    rw [hwidth_eq k.1]; exact kolmogorovWidthE_augMeasure_le hf₀_mem hf'_mem k.1
  rw [hsamp_eq (43200 * (8 * K) * m)]
  refine (samplingNumberE_le_augMeasure hf₀_mem (43200 * (8 * K) * m)).trans (le_trans ?_ hrhs_mono)
  by_cases htop : ∑' k : {k : ℕ // m ≤ k}, d_E k.1 ^ p = ⊤
  · have hm_inv_ne0 : ENNReal.ofReal (m : ℝ)⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (by exact_mod_cast hm1))
    rw [htop, ENNReal.mul_top hm_inv_ne0, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]
    exact le_top
  · have hd_ne_top : ∀ k : ℕ, m ≤ k → d_E k ≠ ⊤ := ne_top_of_tsum_rpow_mul_ne_top hp0
      (fun _ _ ↦ one_ne_zero) (by simpa only [mul_one] using htop)
    have hd_p_eq (k : {k : ℕ // m ≤ k}) :
        d_E k.1 ^ p = ENNReal.ofReal ((d_E k.1).toReal ^ p) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (hd_ne_top k.1 k.2)]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le]
    have hd_p_sum : Summable fun k : {k : ℕ // m ≤ k} ↦ (d_E k.1).toReal ^ p :=
      summable_of_tsum_ofReal_ne_top (fun _ ↦ by positivity)
        ((tsum_congr fun k ↦ (hd_p_eq k).symm).symm ▸ htop)
    have hd_sq_sum :=
      summable_sq_of_rpow_summable (fun _ ↦ ENNReal.toReal_nonneg) hp0 hp2 hd_p_sum
    let S_p := ∑' k : {k : ℕ // m ≤ k}, (d_E k.1).toReal ^ p
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hS_p_nonneg : 0 ≤ S_p := tsum_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hbound := samplingNumberE_le_of_weighted_bound
      (not_finiteDimensional_Lp_augMeasure μ) F' hF'_cnt hf'_mem hm1 (m' := 8 * K * m)
      (by nlinarith) (polySigma_pos α) (polySigma_strictAnti (by linarith))
      (summable_polySigma_sq hα1) hd_ne_top hd_sq_sum (((m : ℝ)⁻¹ * S_p) ^ (2 / p))
      (fun fHat hfHat_sq hfHat_tail ↦ by
        have hd_anti : ∀ j k : ℕ, m ≤ j → j ≤ k → (d_E k).toReal ≤ (d_E j).toReal :=
          fun j k hjm hjk ↦ ENNReal.toReal_mono (hd_ne_top j hjm)
            (Metric.kolmogorovWidthE_antitone ℂ _ hjk)
        obtain ⟨hsum, htail_fhat⟩ := polySigma_fHat_tail_le (d := fun k ↦ (d_E k).toReal)
          hp0 hα1 hα2 hm1 hK1 (fun _ ↦ ENNReal.toReal_nonneg) hd_anti hd_p_sum hfHat_sq hfHat_tail
        exact ⟨hsum, polySigma_bound_step hα1 hm1 hK1 hS_p_nonneg hC_eq hK_bd
          (polySigma_tail_max_le hα1 (Nat.mul_pos (Nat.mul_pos (by decide) hK1) hm1))
          (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) htail_fhat⟩)
    rw [show 43200 * (8 * K) * m = 43200 * (8 * K * m) by ring]
    refine hbound.trans_eq ?_
    have hsqrt : Real.sqrt (((m : ℝ)⁻¹ * S_p) ^ (2 / p)) = ((m : ℝ)⁻¹ * S_p) ^ (1 / p) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hm_pos.le) hS_p_nonneg)]
      congr 1; ring
    have hS_eq : ENNReal.ofReal S_p =
        ∑' k : {k : ℕ // m ≤ k}, ENNReal.ofReal ((d_E k.1).toReal ^ p) :=
      ENNReal.ofReal_tsum_of_nonneg (f := fun k : {k : ℕ // m ≤ k} ↦ (d_E k.1).toReal ^ p)
        (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hd_p_sum
    have htsum_eq : ∑' k : {k : ℕ // m ≤ k}, d_E k.1 ^ p = ENNReal.ofReal S_p :=
      (tsum_congr hd_p_eq).trans hS_eq.symm
    calc ENNReal.ofReal (Real.sqrt (((m : ℝ)⁻¹ * S_p) ^ (2 / p)))
        = ENNReal.ofReal (((m : ℝ)⁻¹ * S_p) ^ (1 / p)) := by rw [hsqrt]
      _ = (ENNReal.ofReal ((m : ℝ)⁻¹ * S_p)) ^ (1 / p) :=
            (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) hS_p_nonneg)
              (one_div_pos.mpr hp0).le).symm
      _ = (ENNReal.ofReal (m : ℝ)⁻¹ * ENNReal.ofReal S_p) ^ (1 / p) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
      _ = (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, d_E k.1 ^ p) ^ (1 / p) := by
            rw [htsum_eq]

end NonHilbertProof

/-! ### 4. Boundary Theorem (`thm:non-Hilbert-boundary`) -/

section BoundaryProof

private noncomputable def logSigma (s : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * (Real.log ((k : ℝ) + 2)) ^ (-s)

private lemma log_nat_add_two_pos (k : ℕ) : 0 < Real.log ((k : ℝ) + 2) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))

private lemma logSigma_pos (s : ℝ) (k : ℕ) : 0 < logSigma s k := by
  have := log_nat_add_two_pos k; dsimp [logSigma]; positivity

private lemma logSigma_strictAnti {s : ℝ} (hs : 0 < s) : StrictAnti (logSigma s) := fun j k hjk ↦ by
  dsimp [logSigma]
  have hlt : (j : ℝ) + 2 < (k : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hjk 2
  have hk_log := log_nat_add_two_pos k
  exact mul_lt_mul'' (Real.rpow_lt_rpow_of_neg (by positivity) hlt (by norm_num))
    (Real.rpow_lt_rpow_of_neg (log_nat_add_two_pos j) (Real.log_lt_log (by positivity) hlt)
      (by linarith)) (by positivity) (by positivity)

private lemma logSigma_sq_eq (s : ℝ) (k : ℕ) :
    logSigma s k ^ 2 = ((k : ℝ) + 2)⁻¹ * (Real.log ((k : ℝ) + 2)) ^ (-(2 * s)) := by
  have hlog := log_nat_add_two_pos k; dsimp [logSigma]
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlog.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
    show -s * (2 : ℕ) = -(2 * s) by push_cast; ring]

private lemma logSigma_dyadic_block_le {s : ℝ} (hs : 0 ≤ s) {m' : ℕ} (hm' : 2 ≤ m') (ℓ : ℕ) :
    ∑ j : Fin (m' * 2 ^ ℓ),
        logSigma s ((dyadicBlockEquiv m' (by omega)).symm ⟨ℓ, j⟩).1 ^ 2 ≤
      (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s)) := by
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogm'_pos : 0 < Real.log m' := Real.log_pos (by exact_mod_cast (by omega : 1 < m'))
  have hpow_pos : (0 : ℝ) < (m' : ℝ) * (2 : ℝ) ^ ℓ := by positivity
  have hterm (j : Fin (m' * 2 ^ ℓ)) :
      logSigma s ((dyadicBlockEquiv m' (by omega)).symm ⟨ℓ, j⟩).1 ^ 2 ≤
        ((m' : ℝ) * (2 : ℝ) ^ ℓ)⁻¹ * (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s)) := by
    change logSigma s (m' * 2 ^ ℓ + j.1) ^ 2 ≤ _; rw [logSigma_sq_eq]
    have hk_ge : (m' : ℝ) * (2 : ℝ) ^ ℓ ≤ ((m' * 2 ^ ℓ + j.1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : m' * 2 ^ ℓ ≤ m' * 2 ^ ℓ + j.1 + 2)
    have hlog_ge : Real.log m' + (ℓ : ℝ) * Real.log 2 ≤
        Real.log (((m' * 2 ^ ℓ + j.1 : ℕ) : ℝ) + 2) := by
      simpa [Real.log_mul hm'_pos.ne' (by positivity : (2 : ℝ) ^ ℓ ≠ 0), Real.log_pow] using
        Real.log_le_log hpow_pos hk_ge
    exact mul_le_mul (inv_anti₀ hpow_pos hk_ge)
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlog_ge (by linarith))
      (Real.rpow_nonneg (log_nat_add_two_pos _).le _) (by positivity)
  calc ∑ j : Fin (m' * 2 ^ ℓ), _ ≤ ∑ _j : Fin (m' * 2 ^ ℓ),
        ((m' : ℝ) * (2 : ℝ) ^ ℓ)⁻¹ * (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast; rw [mul_inv_cancel₀ hpow_pos.ne', one_mul]

private lemma summable_logSigma_sq {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : ℕ ↦ logSigma s k ^ 2 := by
  rw [← summable_nat_add_iff 2]
  let b : ℕ → ℝ := fun ℓ ↦ (Real.log 2) ^ (-(2 * s)) * ((ℓ : ℝ) + 1) ^ (-(2 * s))
  have hb_sum : Summable b :=
    (summable_nat_add_one_rpow_neg (by linarith : 1 < 2 * s)).mul_left ((Real.log 2) ^ (-(2 * s)))
  have hblock (ℓ : ℕ) : ∑ j : Fin (2 * 2 ^ ℓ),
      logSigma s ((dyadicBlockEquiv 2 (by decide)).symm ⟨ℓ, j⟩).1 ^ 2 ≤ b ℓ :=
    (logSigma_dyadic_block_le (by linarith) (by decide) ℓ).trans_eq (by
      rw [Nat.cast_ofNat, show Real.log 2 + (ℓ : ℝ) * Real.log 2 = ((ℓ : ℝ) + 1) * Real.log 2
        by ring, Real.mul_rpow (by positivity) (Real.log_pos one_lt_two).le,
        mul_comm (((ℓ : ℝ) + 1) ^ (-(2 * s)))])
  exact (tailShiftEquiv 2).summable_iff.mpr (summable_and_tsum_le_of_dyadic_block
    (a := fun k : {k : ℕ // 2 ≤ k} ↦ logSigma s k.1 ^ 2) (b := b)
    (by decide) (fun _ ↦ sq_nonneg _) hb_sum hblock).1

private lemma log_tail_sum_le {s : ℝ} (hs : 1 / 2 < s) {m' : ℕ} (hm' : 2 ≤ m') :
    ∑' ℓ : ℕ, (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s)) ≤
      (1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) * (Real.log 2)⁻¹ *
        (Real.log m') ^ (-2 * s + 1) := by
  let A := Real.log m'; let B := Real.log 2
  have hB_pos : 0 < B := Real.log_pos one_lt_two
  have hB_le_A : B ≤ A := Real.log_le_log zero_lt_two (by exact_mod_cast hm')
  have hA_pos : 0 < A := hB_pos.trans_le hB_le_A
  have h12_pos : 0 < 1 - (2 : ℝ) ^ (1 - 2 * s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let M : ℕ := Nat.floor (A / B)
  have hM1 : 1 ≤ M := (Nat.le_floor_iff (div_nonneg hA_pos.le hB_pos.le)).mpr
    (by simpa using (one_le_div hB_pos).mpr hB_le_A)
  have hMB : (M : ℝ) * B ≤ A := (le_div_iff₀ hB_pos).mp (Nat.floor_le (by positivity))
  have hA_lt : A < (M : ℝ) * (2 * B) := by
    have h3 : A / B < 2 * (M : ℝ) :=
      (Nat.lt_floor_add_one (A / B)).trans_le (by
        have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        change (M : ℝ) + 1 ≤ 2 * (M : ℝ); linarith)
    calc A = (A / B) * B := by field_simp [hB_pos.ne']
      _ < (2 * (M : ℝ)) * B := mul_lt_mul_of_pos_right h3 hB_pos
      _ = (M : ℝ) * (2 * B) := by ring
  obtain ⟨hsum_nat, hnat_le⟩ := tsum_nat_rpow_tail_le (q := 2 * s) (by linarith) hM1
  let eqv := tailShiftEquiv M
  have hterm_le (ℓ : ℕ) : (A + (ℓ : ℝ) * B) ^ (-(2 * s)) ≤
      B ^ (-(2 * s)) * ((eqv ℓ).1 : ℝ) ^ (-(2 * s)) := by
    have hpos_eqv : (0 : ℝ) < (eqv ℓ).1 := by dsimp [eqv, tailShiftEquiv]; positivity
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hpos_eqv hB_pos) (by
      dsimp [eqv, tailShiftEquiv]; push_cast; linarith : ((eqv ℓ).1 : ℝ) * B ≤ A + (ℓ : ℝ) * B)
      (by linarith : -(2 * s) ≤ 0)
    rwa [Real.mul_rpow hpos_eqv.le hB_pos.le,
      mul_comm (((eqv ℓ).1 : ℝ) ^ (-(2 * s))) (B ^ (-(2 * s)))] at h1
  have hsum_rhs : Summable fun ℓ : ℕ ↦ B ^ (-(2 * s)) * ((eqv ℓ).1 : ℝ) ^ (-(2 * s)) :=
    (eqv.summable_iff.mpr hsum_nat).mul_left (B ^ (-(2 * s)))
  have hsum_lhs : ∑' ℓ : ℕ, (A + (ℓ : ℝ) * B) ^ (-(2 * s)) ≤
      B ^ (-(2 * s)) * ∑' k : {k : ℕ // M ≤ k}, (k.1 : ℝ) ^ (-(2 * s)) :=
    (Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum_rhs) hsum_rhs).trans_eq
      (by rw [tsum_mul_left, Equiv.tsum_eq eqv (fun k : {k : ℕ // M ≤ k} ↦ (k.1 : ℝ) ^ (-(2 * s)))])
  have hM_pow : (M : ℝ) ^ (1 - 2 * s) ≤ (2 * B) ^ (2 * s - 1) * A ^ (-2 * s + 1) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hA_pos (mul_pos zero_lt_two hB_pos))
      ((div_le_iff₀ (by positivity)).mpr hA_lt.le) (by linarith : 1 - 2 * s ≤ 0)
    rw [div_eq_mul_inv, Real.mul_rpow hA_pos.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity : 0 ≤ 2 * B), show -(1 - 2 * s) = 2 * s - 1 by ring] at h1
    exact h1.trans_eq (by rw [show 1 - 2 * s = -2 * s + 1 by ring, mul_comm])
  have hB_pow : B ^ (-(2 * s)) * B ^ (2 * s - 1) = B⁻¹ := by
    rw [← Real.rpow_add hB_pos, show -(2 * s) + (2 * s - 1) = -1 by ring, Real.rpow_neg_one]
  calc ∑' ℓ : ℕ, (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s))
      ≤ B ^ (-(2 * s)) * ((1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (M : ℝ) ^ (1 - 2 * s)) :=
        hsum_lhs.trans (mul_le_mul_of_nonneg_left hnat_le (by positivity))
    _ ≤ B ^ (-(2 * s)) * ((1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ *
          ((2 * B) ^ (2 * s - 1) * A ^ (-2 * s + 1))) := by gcongr
    _ = (1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) * B⁻¹ * A ^ (-2 * s + 1) := by
        rw [Real.mul_rpow zero_le_two hB_pos.le]
        calc B ^ (-(2 * s)) * ((1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ *
                ((2 : ℝ) ^ (2 * s - 1) * B ^ (2 * s - 1) * A ^ (-2 * s + 1)))
            = (1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) *
                (B ^ (-(2 * s)) * B ^ (2 * s - 1)) * A ^ (-2 * s + 1) := by ring
          _ = _ := by rw [hB_pow]

private lemma logSigma_tail_max_le {s : ℝ} (hs : 1 / 2 < s) {m : ℕ} (hm : 2 ≤ m) :
    let m' := 8 * m
    let C_s := max (1 : ℝ)
      ((1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) * (Real.log 2)⁻¹)
    max (logSigma s m' ^ 2) ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k}, logSigma s k.1 ^ 2) ≤
      C_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1) := by
  intro m' C_s
  have hm'2 : 2 ≤ m' := by dsimp [m']; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm'_pos : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm'_pos : 0 < Real.log m' := Real.log_pos (by exact_mod_cast (by omega : 1 < m'))
  have hlog_mono : (Real.log m') ^ (-2 * s + 1) ≤ (Real.log m) ^ (-2 * s + 1) :=
    Real.rpow_le_rpow_of_nonpos hlogm_pos
      (Real.log_le_log hm_pos (by exact_mod_cast (show m ≤ m' by dsimp [m']; omega))) (by linarith)
  have hhead : logSigma s m' ^ 2 ≤ C_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1) := by
    rw [logSigma_sq_eq]
    have hexp_le : (1 : ℝ) ≤ Real.log m' := by
      have h1 := Real.exp_one_lt_d9
      have h2 : (16 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by dsimp [m']; omega : 16 ≤ m')
      simpa using Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog_le : (Real.log ((m' : ℝ) + 2)) ^ (-(2 * s)) ≤ (Real.log m') ^ (-2 * s + 1) :=
      (Real.rpow_le_rpow_of_nonpos hlogm'_pos (Real.log_le_log hm'_pos (by linarith))
        (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hexp_le (by linarith))
    have h1 : ((m' : ℝ) + 2)⁻¹ * (Real.log ((m' : ℝ) + 2)) ^ (-(2 * s)) ≤
        (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1) :=
      mul_le_mul (inv_anti₀ hm_pos (by exact_mod_cast (show m ≤ m' + 2 by dsimp [m']; omega)))
        (hlog_le.trans hlog_mono) (Real.rpow_nonneg (log_nat_add_two_pos _).le _)
        (inv_nonneg.mpr hm_pos.le)
    exact (h1.trans (le_mul_of_one_le_left
      (mul_nonneg (inv_nonneg.mpr hm_pos.le) (Real.rpow_nonneg hlogm_pos.le _))
      (le_max_left _ _))).trans_eq (by ring)
  let b : ℕ → ℝ := fun ℓ ↦ (Real.log m' + (ℓ : ℝ) * Real.log 2) ^ (-(2 * s))
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ℓ ↦ ?_)
      ((summable_nat_add_one_rpow_neg (by linarith : 1 < 2 * s)).mul_left
        ((Real.log 2) ^ (-(2 * s))))
    have hlog_le : Real.log 2 ≤ Real.log m' := Real.log_le_log zero_lt_two (by exact_mod_cast hm'2)
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((ℓ : ℝ) + 1) * Real.log 2)
      (by nlinarith : ((ℓ : ℝ) + 1) * Real.log 2 ≤ Real.log m' + (ℓ : ℝ) * Real.log 2)
      (by linarith : -(2 * s) ≤ 0)
    rwa [Real.mul_rpow (by positivity) hlog2_pos.le, mul_comm (((ℓ : ℝ) + 1) ^ (-(2 * s)))] at h1
  have hsum_le := (summable_and_tsum_le_of_dyadic_block
    (a := fun k : {k : ℕ // m' ≤ k} ↦ logSigma s k.1 ^ 2) (b := b) (by omega : 1 ≤ m')
    (fun _ ↦ sq_nonneg _) hb_sum (fun ℓ ↦ logSigma_dyadic_block_le (by linarith) hm'2 ℓ)).2
  have hC_nonneg : 0 ≤ (1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) * (Real.log 2)⁻¹ :=
    have : 0 < 1 - (2 : ℝ) ^ (1 - 2 * s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    by positivity
  have htail_sum : ∑' k : {k : ℕ // m' ≤ k}, logSigma s k.1 ^ 2 ≤
      C_s * (Real.log m) ^ (-2 * s + 1) :=
    (hsum_le.trans (log_tail_sum_le hs hm'2)).trans (mul_le_mul (le_max_right (1 : ℝ) _)
      hlog_mono (Real.rpow_nonneg hlogm'_pos.le _) (hC_nonneg.trans (le_max_right (1 : ℝ) _)))
  exact max_le hhead ((mul_le_mul
    (inv_anti₀ hm_pos (by exact_mod_cast (show m ≤ m' by dsimp [m']; omega))) htail_sum
    (tsum_nonneg fun _ ↦ sq_nonneg _) (inv_nonneg.mpr hm_pos.le)).trans_eq (by ring))

private lemma logSigma_fHat_tail_le {s : ℝ} (hs : 1 / 2 < s) {m : ℕ} (hm : 2 ≤ m)
    {d : ℕ → ℝ}
    (hd_log_sum : Summable fun k : {k : ℕ // m ≤ k} ↦ d k.1 ^ 2 * (Real.log k.1) ^ (2 * s))
    {fHat : ℕ → ℂ} (hfHat_sq : Summable fun k : ℕ ↦ ‖fHat k‖ ^ 2)
    (hfHat_tail : ∀ n : ℕ, 4 * m ≤ n →
      ∑' k : {k : ℕ // n ≤ k}, ‖fHat k.1‖ ^ 2 ≤ 4 * d (n / 4) ^ 2) :
    let m' := 8 * m
    Summable (fun k : {k : ℕ // m' ≤ k} ↦ ‖fHat k.1‖ ^ 2 / logSigma s k.1 ^ 2) ∧
      ∑' k : {k : ℕ // m' ≤ k}, ‖fHat k.1‖ ^ 2 / logSigma s k.1 ^ 2 ≤
        64 * (5 : ℝ) ^ (2 * s) * ∑' k : {k : ℕ // m ≤ k}, d k.1 ^ 2 * (Real.log k.1) ^ (2 * s) := by
  intro m'
  have hm'16 : 16 ≤ m' := by dsimp [m']; omega
  let S_log := ∑' k : {k : ℕ // m ≤ k}, d k.1 ^ 2 * (Real.log k.1) ^ (2 * s)
  have hS_log_nonneg : 0 ≤ S_log := tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _)
  let P : {k : ℕ // m' ≤ k} → {r : ℕ // m' ≤ r} → ℝ≥0∞ := fun k r ↦
    if r.1 < 2 * k.1 + 2 then ENNReal.ofReal (2 * ‖fHat k.1‖ ^ 2 * (Real.log r.1) ^ (2 * s)) else 0
  have hrow (k : {k : ℕ // m' ≤ k}) :
      ENNReal.ofReal (‖fHat k.1‖ ^ 2 / logSigma s k.1 ^ 2) ≤ ∑' r : {r : ℕ // m' ≤ r}, P k r := by
    have hk16 : 16 ≤ k.1 := hm'16.trans k.2
    have hk_log_pos : 0 < Real.log ((k.1 : ℝ) + 2) := log_nat_add_two_pos k.1
    let s_ico : Finset {r : ℕ // m' ≤ r} := (Finset.Ico (k.1 + 2) (2 * k.1 + 2)).attach.map
      ⟨fun r ↦ ⟨r.1, k.2.trans (by have := (Finset.mem_Ico.mp r.2).1; omega)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)⟩
    have hterm_ge (r : {r : ℕ // m' ≤ r}) (hr : r ∈ s_ico) :
        ENNReal.ofReal (2 * ‖fHat k.1‖ ^ 2 * (Real.log ((k.1 : ℝ) + 2)) ^ (2 * s)) ≤ P k r := by
      rw [Finset.mem_map] at hr; obtain ⟨r₀, _, rfl⟩ := hr
      have hr₀_mem := Finset.mem_Ico.mp r₀.2
      change _ ≤ if r₀.1 < 2 * k.1 + 2 then _ else _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr₀_mem.2 h]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow hk_log_pos.le
        (Real.log_le_log (by positivity) (by exact_mod_cast hr₀_mem.1)) (by linarith)
    have hle_real : ‖fHat k.1‖ ^ 2 / logSigma s k.1 ^ 2 ≤
        (k.1 : ℝ) * (2 * ‖fHat k.1‖ ^ 2 * (Real.log ((k.1 : ℝ) + 2)) ^ (2 * s)) := by
      rw [logSigma_sq_eq, div_eq_mul_inv, mul_inv, inv_inv, ← Real.rpow_neg hk_log_pos.le, neg_neg]
      have hk2 : (k.1 : ℝ) + 2 ≤ 2 * (k.1 : ℝ) := by exact_mod_cast (by omega : k.1 + 2 ≤ 2 * k.1)
      linarith [mul_le_mul_of_nonneg_right hk2
        (by positivity : 0 ≤ ‖fHat k.1‖ ^ 2 * (Real.log ((k.1 : ℝ) + 2)) ^ (2 * s))]
    have hsum_const : ∑ _r ∈ s_ico,
        ENNReal.ofReal (2 * ‖fHat k.1‖ ^ 2 * (Real.log ((k.1 : ℝ) + 2)) ^ (2 * s)) =
        ENNReal.ofReal
          ((k.1 : ℝ) * (2 * ‖fHat k.1‖ ^ 2 * (Real.log ((k.1 : ℝ) + 2)) ^ (2 * s))) := by
      rw [Finset.sum_const, Finset.card_map, Finset.card_attach, Nat.card_Ico,
        show 2 * k.1 + 2 - (k.1 + 2) = k.1 by omega, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ((ENNReal.ofReal_le_ofReal hle_real).trans_eq hsum_const.symm).trans
      ((Finset.sum_le_sum hterm_ge).trans (sum_le_tsum s_ico))
  have hcol (r : {r : ℕ // m' ≤ r}) :
      ∑' k : {k : ℕ // m' ≤ k}, P k r ≤
        ENNReal.ofReal (8 * (Real.log r.1) ^ (2 * s) * d (r.1 / 8) ^ 2) := by
    have hr_half : 4 * m ≤ r.1 / 2 := by have := r.2; dsimp [m'] at this; omega
    let emb : {k : ℕ // max m' (r.1 / 2) ≤ k} → {k : ℕ // m' ≤ k} :=
      fun k ↦ ⟨k.1, (le_max_left _ _).trans k.2⟩
    have hsupp : Function.support (fun k : {k : ℕ // m' ≤ k} ↦ P k r) ⊆ Set.range emb :=
      fun k hk ↦ by by_contra hnot; exact hk (ite_eq_right_iff.mpr fun hlt ↦
        False.elim (hnot ⟨⟨k.1, max_le k.2 (by omega)⟩, Subtype.ext rfl⟩))
    have hr_log_nonneg : 0 ≤ Real.log (r.1 : ℝ) :=
      Real.log_nonneg (by have := r.2; exact_mod_cast (by omega : 1 ≤ r.1))
    have hcol_eq : ∑' k : {k : ℕ // m' ≤ k}, P k r =
        ENNReal.ofReal (2 * (Real.log r.1) ^ (2 * s)) *
          ∑' k : {k : ℕ // max m' (r.1 / 2) ≤ k}, ENNReal.ofReal (‖fHat k.1‖ ^ 2) := by
      rw [← Function.Injective.tsum_eq (fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)) hsupp,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hk := (le_max_right m' (r.1 / 2)).trans k.2
      dsimp [P, emb]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r.1 < 2 * k.1 + 2) h,
        show 2 * ‖fHat k.1‖ ^ 2 * (Real.log r.1) ^ (2 * s) =
          (2 * (Real.log r.1) ^ (2 * s)) * ‖fHat k.1‖ ^ 2 by ring,
        ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hr_log_nonneg _))]
    have htail_enn : ∑' k : {k : ℕ // r.1 / 2 ≤ k}, ENNReal.ofReal (‖fHat k.1‖ ^ 2) ≤
        ENNReal.ofReal (4 * d (r.1 / 8) ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hfHat_sq.comp_injective Subtype.val_injective), show r.1 / 8 = (r.1 / 2) / 4 by omega]
      exact ENNReal.ofReal_le_ofReal (hfHat_tail (r.1 / 2) hr_half)
    rw [hcol_eq]
    calc ENNReal.ofReal (2 * (Real.log r.1) ^ (2 * s)) *
          ∑' k : {k : ℕ // max m' (r.1 / 2) ≤ k}, ENNReal.ofReal (‖fHat k.1‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (Real.log r.1) ^ (2 * s)) *
            ∑' k : {k : ℕ // r.1 / 2 ≤ k}, ENNReal.ofReal (‖fHat k.1‖ ^ 2) :=
          mul_le_mul_right (tsum_comp_le_tsum_of_injective
            (f := fun k : {k : ℕ // max m' (r.1 / 2) ≤ k} ↦
              (⟨k.1, (le_max_right m' (r.1 / 2)).trans k.2⟩ : {k : ℕ // r.1 / 2 ≤ k}))
            (fun _ _ h ↦ Subtype.ext (congrArg (·.1) h))
            (fun k : {k : ℕ // r.1 / 2 ≤ k} ↦ ENNReal.ofReal (‖fHat k.1‖ ^ 2))) _
      _ ≤ ENNReal.ofReal (2 * (Real.log r.1) ^ (2 * s)) * ENNReal.ofReal (4 * d (r.1 / 8) ^ 2) :=
          mul_le_mul_right htail_enn _
      _ = ENNReal.ofReal (8 * (Real.log r.1) ^ (2 * s) * d (r.1 / 8) ^ 2) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hr_log_nonneg _))]
          congr 1; ring
  have hr_sum_bd : ∑' r : {r : ℕ // m' ≤ r},
        ENNReal.ofReal (8 * (Real.log r.1) ^ (2 * s) * d (r.1 / 8) ^ 2) ≤
      ENNReal.ofReal (64 * (5 : ℝ) ^ (2 * s) * S_log) := by
    let eqv : {r : ℕ // m' ≤ r} ≃ ({j : ℕ // m ≤ j} × Fin 8) :=
      ⟨fun r ↦ (⟨r.1 / 8, by have := r.2; dsimp [m'] at this; omega⟩,
         ⟨r.1 % 8, Nat.mod_lt _ (by decide)⟩),
       fun p ↦ ⟨8 * p.1.1 + p.2.1, by have := p.1.2; dsimp [m']; omega⟩,
       fun r ↦ Subtype.ext (Nat.div_add_mod r.1 8),
       fun ⟨⟨j, _⟩, ⟨t, _⟩⟩ ↦ by ext <;> dsimp <;> omega⟩
    rw [← eqv.symm.tsum_eq, tsum_prod']
    have hprod_le (j : {j : ℕ // m ≤ j}) : ∑' t : Fin 8,
        ENNReal.ofReal (8 * (Real.log ((eqv.symm (j, t)).1 : ℝ)) ^ (2 * s) *
          d ((eqv.symm (j, t)).1 / 8) ^ 2) ≤
        ENNReal.ofReal (64 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s))) := by
      rw [tsum_fintype]
      have hj2 : 2 ≤ j.1 := hm.trans j.2
      have hlog_j_pos : 0 < Real.log (j.1 : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j.1))
      have hterm_le (t : Fin 8) :
          ENNReal.ofReal (8 * (Real.log ((eqv.symm (j, t)).1 : ℝ)) ^ (2 * s) *
            d ((eqv.symm (j, t)).1 / 8) ^ 2) ≤
          ENNReal.ofReal (8 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        let r := 8 * j.1 + t.1
        change 8 * (Real.log (r : ℝ)) ^ (2 * s) * d (r / 8) ^ 2 ≤ _
        rw [show r / 8 = j.1 by dsimp [r]; omega]
        have h1 : 16 * j.1 ≤ j.1 ^ 4 * j.1 := Nat.mul_le_mul_right j.1 (Nat.pow_le_pow_left hj2 4)
        have hr_le_pow5 : r ≤ j.1 ^ 5 := by
          have hpow5 : j.1 ^ 5 = j.1 ^ 4 * j.1 := by ring
          dsimp [r]; omega
        have hlog_le : Real.log (r : ℝ) ≤ 5 * Real.log (j.1 : ℝ) := by
          simpa [Real.log_pow] using Real.log_le_log (by dsimp [r]; positivity)
            (by exact_mod_cast hr_le_pow5 : (r : ℝ) ≤ (j.1 : ℝ) ^ 5)
        have hrpow_le : (Real.log (r : ℝ)) ^ (2 * s) ≤
            (5 : ℝ) ^ (2 * s) * (Real.log (j.1 : ℝ)) ^ (2 * s) := by
          have hlog_nn : 0 ≤ Real.log (r : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by dsimp [r]; omega : 1 ≤ r))
          simpa only [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 5) hlog_j_pos.le] using
            Real.rpow_le_rpow hlog_nn hlog_le (by positivity : (0 : ℝ) ≤ 2 * s)
        calc 8 * (Real.log (r : ℝ)) ^ (2 * s) * d j.1 ^ 2
            ≤ 8 * ((5 : ℝ) ^ (2 * s) * (Real.log j.1) ^ (2 * s)) * d j.1 ^ 2 := by gcongr
          _ = 8 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s)) := by ring
      calc ∑ t : Fin 8, _ ≤ ∑ _t : Fin 8, ENNReal.ofReal
            (8 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s))) :=
            Finset.sum_le_sum fun t _ ↦ hterm_le t
        _ = ENNReal.ofReal (64 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; push_cast; ring
    have hsum_eq : ENNReal.ofReal (64 * (5 : ℝ) ^ (2 * s) * S_log) = ∑' j : {j : ℕ // m ≤ j},
        ENNReal.ofReal (64 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s))) := by
      simpa only [S_log, tsum_mul_left] using ENNReal.ofReal_tsum_of_nonneg
        (f := fun j : {j : ℕ // m ≤ j} ↦
          64 * (5 : ℝ) ^ (2 * s) * (d j.1 ^ 2 * (Real.log j.1) ^ (2 * s)))
        (fun k ↦ mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.1))) _))) (hd_log_sum.mul_left _)
    exact (tsum_le_tsum hprod_le).trans_eq hsum_eq.symm
  exact summable_and_tsum_le_of_tonelli
    (fun k : {k : ℕ // m' ≤ k} ↦ ‖fHat k.1‖ ^ 2 / logSigma s k.1 ^ 2)
    (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) P (mul_nonneg (by positivity) hS_log_nonneg)
    hrow ((tsum_le_tsum hcol).trans hr_sum_bd)

/-- **Boundary General-Class Sampling Bound (`main.tex`, ,
L1549--1558).**
There exists a universal constant $c \in \mathbb{N}$ ($0 < c$) and for every $s > 1/2$ a constant
$c_s > 0$ depending only on $s$ such that for any nonempty domain $D$, measure $\mu$, function
class $F \subseteq D \to \mathbb{C}$ satisfying `Function.IsAssumptionA μ F`, and integer $m \ge 2$,
$$g_{cm}(F)^2 \le c_s m^{-1} (\log m)^{-2s + 1} \sum_{k \ge m} d_k(F)^2 (\log k)^{2s}.$$ -/
theorem thm_non_Hilbert_boundary :
    ∃ c : ℕ, 0 < c ∧
      ∀ (s : ℝ), 1 / 2 < s →
        ∃ c_s : ℝ, 0 < c_s ∧
          ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
            (F : Set (D → ℂ)) (hA : Function.IsAssumptionA μ F) (m : ℕ), 2 ≤ m →
              MeasureTheory.samplingNumberE ℂ μ F (c * m) ^ 2 ≤
                ENNReal.ofReal (c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1)) *
                  ∑' k : {k : ℕ // m ≤ k},
                    Metric.kolmogorovWidthE ℂ
                      (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) k.1 ^ 2 *
                      ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) := by
  refine ⟨43200 * 8, by norm_num, fun s hs ↦ ?_⟩
  let C_s : ℝ := max (1 : ℝ)
    ((1 - (2 : ℝ) ^ (1 - 2 * s))⁻¹ * (2 : ℝ) ^ (2 * s - 1) * (Real.log 2)⁻¹)
  have hCs_pos : 0 < C_s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_s : ℝ := 433 * C_s * (64 * (5 : ℝ) ^ (2 * s))
  refine ⟨c_s, by positivity, fun {D} {_mD} {μ} _ F hA m hm2 ↦ ?_⟩
  obtain ⟨F₀, hsub, hF₀_cnt, hsamp_eq, hwidth_eq⟩ := exists_countable_subset_eq hA
  have hf₀_mem : ∀ f ∈ F₀, MemLp f 2 μ := fun f hf ↦ hA.memLp f (hsub hf)
  let F' := extFun '' F₀
  have hF'_cnt : F'.Countable := hF₀_cnt.image extFun
  have hf'_mem : ∀ g ∈ F', MemLp g 2 (augMeasure μ) :=
    fun _ ⟨f, hf, h⟩ ↦ h ▸ memLp_extFun (hf₀_mem f hf)
  let d_E (k : ℕ) : ℝ≥0∞ :=
    Metric.kolmogorovWidthE ℂ (Set.range fun g : F' ↦ (hf'_mem g.1 g.2).toLp g.1) k
  have hrhs_mono :
      ENNReal.ofReal (c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1)) *
        ∑' k : {k : ℕ // m ≤ k}, d_E k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) ≤
      ENNReal.ofReal (c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1)) *
        ∑' k : {k : ℕ // m ≤ k}, Metric.kolmogorovWidthE ℂ
          (Set.range fun f : F ↦ (hA.memLp f.1 f.2).toLp f.1) k.1 ^ 2 *
          ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) := by
    gcongr; rw [hwidth_eq]; exact kolmogorovWidthE_augMeasure_le hf₀_mem hf'_mem _
  rw [hsamp_eq (43200 * 8 * m)]
  refine (pow_le_pow_left' (samplingNumberE_le_augMeasure hf₀_mem (43200 * 8 * m)) 2).trans
    (le_trans ?_ hrhs_mono)
  have hm1 : 1 ≤ m := by omega
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  by_cases htop : ∑' k : {k : ℕ // m ≤ k},
      d_E k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) = ⊤
  · have hpref_ne0 : ENNReal.ofReal (c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    rw [htop, ENNReal.mul_top hpref_ne0]; exact le_top
  · have hlog_pos (k : ℕ) (hk : m ≤ k) : 0 < (Real.log (k : ℝ)) ^ (2 * s) :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k))) _
    have hd_ne_top : ∀ k : ℕ, m ≤ k → d_E k ≠ ⊤ := ne_top_of_tsum_rpow_mul_ne_top (q := (2 : ℝ))
      two_pos (fun k hk ↦ ENNReal.ofReal_ne_zero_iff.mpr (hlog_pos k hk))
      (by simpa only [ENNReal.rpow_two] using htop)
    have hd_log_eq (k : {k : ℕ // m ≤ k}) :
        d_E k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) =
          ENNReal.ofReal ((d_E k.1).toReal ^ 2 * (Real.log k.1) ^ (2 * s)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hd_ne_top k.1 k.2)]
    have hd_log_sum : Summable fun k : {k : ℕ // m ≤ k} ↦
        (d_E k.1).toReal ^ 2 * (Real.log k.1) ^ (2 * s) :=
      summable_of_tsum_ofReal_ne_top (fun k ↦ mul_nonneg (sq_nonneg _) (hlog_pos k.1 k.2).le)
        ((tsum_congr fun k ↦ (hd_log_eq k).symm).symm ▸ htop)
    have hlog2_pow_pos : 0 < (Real.log 2) ^ (2 * s) :=
      Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
    have hd_sq_sum : Summable fun k : {k : ℕ // m ≤ k} ↦ (d_E k.1).toReal ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (hd_log_sum.mul_left ((Real.log 2) ^ (2 * s))⁻¹)
      have hpow_ge : (Real.log 2) ^ (2 * s) ≤ (Real.log (k.1 : ℝ)) ^ (2 * s) :=
        Real.rpow_le_rpow (Real.log_pos one_lt_two).le
          (Real.log_le_log zero_lt_two (by exact_mod_cast (hm2.trans k.2))) (by linarith)
      calc (d_E k.1).toReal ^ 2
          = ((Real.log 2) ^ (2 * s))⁻¹ * ((d_E k.1).toReal ^ 2 * (Real.log 2) ^ (2 * s)) := by
            field_simp [hlog2_pow_pos.ne']
        _ ≤ ((Real.log 2) ^ (2 * s))⁻¹ *
              ((d_E k.1).toReal ^ 2 * (Real.log (k.1 : ℝ)) ^ (2 * s)) := by gcongr
    let m' := 8 * m
    let S_log := ∑' k : {k : ℕ // m ≤ k}, (d_E k.1).toReal ^ 2 * (Real.log k.1) ^ (2 * s)
    let R_err := c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * s + 1) * S_log
    have hR_nonneg : 0 ≤ R_err := mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hlog_pos k.1 k.2).le)
    have hbound := samplingNumberE_le_of_weighted_bound
      (not_finiteDimensional_Lp_augMeasure μ) F' hF'_cnt hf'_mem hm1 (m' := m')
      (by dsimp [m']; omega) (logSigma_pos s) (logSigma_strictAnti (by linarith))
      (summable_logSigma_sq hs) hd_ne_top hd_sq_sum R_err (fun fHat hfHat_sq hfHat_tail ↦ by
        obtain ⟨hsum, htail_fhat⟩ := logSigma_fHat_tail_le (d := fun k ↦ (d_E k).toReal)
          hs hm2 hd_log_sum hfHat_sq hfHat_tail
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_left (logSigma_tail_max_le hs hm2)
          (by norm_num : (0 : ℝ) ≤ 433)) htail_fhat
          (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
        exact ⟨hsum, hprod.trans_eq (by dsimp [R_err, c_s, C_s, S_log]; ring)⟩)
    rw [show 43200 * 8 * m = 43200 * m' by dsimp [m']; ring]
    have hS_eq : ENNReal.ofReal S_log = ∑' k : {k : ℕ // m ≤ k},
        ENNReal.ofReal ((d_E k.1).toReal ^ 2 * (Real.log k.1) ^ (2 * s)) :=
      ENNReal.ofReal_tsum_of_nonneg
        (f := fun k : {k : ℕ // m ≤ k} ↦ (d_E k.1).toReal ^ 2 * (Real.log k.1) ^ (2 * s))
        (fun k ↦ mul_nonneg (sq_nonneg _) (hlog_pos k.1 k.2).le) hd_log_sum
    have htsum_eq : ∑' k : {k : ℕ // m ≤ k},
        d_E k.1 ^ 2 * ENNReal.ofReal ((Real.log k.1) ^ (2 * s)) = ENNReal.ofReal S_log :=
      (tsum_congr hd_log_eq).trans hS_eq.symm
    refine (pow_le_pow_left' hbound 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg R_err), Real.sq_sqrt hR_nonneg, htsum_eq,
      ← ENNReal.ofReal_mul (by positivity)]

end BoundaryProof

end Papers.arxiv_2204_12621
