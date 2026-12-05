module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.CompatibilityOptimality
public import Papers.arxiv_2211_07694.Equivalence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# One-Dimensional Assets and Compatible Payouts: Section 4 (Lemma 21)

This module formalizes Lemma 21 of Section 4 of Ennaji–Mérigot–Nenna–Pass for one-dimensional
marginals and compatible coordinate-monotone payouts `f`, establishing compatibility of the
augmented effective surplus, optimality and eq. (10) value formulas for the `s`-comonotone
coupling, support monotonicity across distinct spectral coordinates, sharp active-region uniqueness
when `spectralMeasure α` has no positive atoms (and unconditional active-region uniqueness under
strict compatibility), and a genuine-carrier positive-atom counterexample, using standard Lean
axioms. Theorem 22 is formalized in `Papers.«arxiv-2211.07694».OneDimRisk`.

## Main declarations

* `augPosSet`, `augRealHomeomorph`, `isCompatibleWrt_effectiveSurplus_real`,
  `isOptimalMultiPlan_sComonotoneCoupling_effectiveSurplus`,
  `integral_sComonotoneCoupling_effectiveSurplus`, `multiOTSupValue_effectiveSurplus_eq_integral`.
* `support_coord_le_of_lt_head`, `restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus`,
  `restrict_activeBox_eq_of_isOptimalMultiPlan_effectiveSurplus`,
  `restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict`,
  `restrict_activeBox_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict`,
  `counterexample_positive_atom_nonunique_plan`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2211_07694

open scoped BigOperators ContDiff ENNReal FinCases Topology

/-! ### 1. Augmented index partition and coordinate-space homeomorphism -/

/-- The augmented positive index set `insert 0 (Fin.succ '' S_pos)` in `Fin (d + 1)` placing the
spectral coordinate `0` on the positive side alongside the shifted asset indices `S_pos`. -/
def augPosSet {d : ℕ} (S_pos : Set (Fin d)) : Set (Fin (d + 1)) := insert 0 (Fin.succ '' S_pos)

/-- Definitional equality for `augPosSet`. -/
theorem augPosSet_def {d : ℕ} (S_pos : Set (Fin d)) :
    augPosSet S_pos = insert 0 (Fin.succ '' S_pos) := by rfl

/-- The spectral coordinate `0` always belongs to `augPosSet S_pos`. -/
@[simp] theorem zero_mem_augPosSet {d : ℕ} (S_pos : Set (Fin d)) :
    (0 : Fin (d + 1)) ∈ augPosSet S_pos := Set.mem_insert 0 _

/-- A shifted asset coordinate `j.succ` belongs to `augPosSet S_pos` if and only if `j ∈ S_pos`. -/
@[simp, grind =] theorem succ_mem_augPosSet_iff {d : ℕ} {S_pos : Set (Fin d)} {j : Fin d} :
    j.succ ∈ augPosSet S_pos ↔ j ∈ S_pos := by
  rw [augPosSet_def, Set.mem_insert_iff]
  simp [Fin.succ_ne_zero, (Fin.succ_injective d).mem_set_image]

/-- Homeomorphism identifying `∀ i : Fin (d + 1), Fin.cases ℝ (fun _ : Fin d ↦ ℝ) i` with
`Fin (d + 1) → ℝ`. -/
def augRealHomeomorph (d : ℕ) :
    (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i) ≃ₜ
      (Fin (d + 1) → ℝ) where
  toFun x i := Fin.cases (motive := fun _ ↦ ℝ) (x 0) (fun j ↦ x j.succ) i
  invFun y i := Fin.cases (motive := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ))
    (y 0) (fun j ↦ y j.succ) i
  left_inv x := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv y := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  continuous_toFun :=
    continuous_pi fun i ↦ Fin.cases (continuous_apply 0) (fun j ↦ continuous_apply j.succ) i
  continuous_invFun := continuous_pi fun i ↦ Fin.cases
    (motive := fun i ↦ Continuous fun y : Fin (d + 1) → ℝ ↦
      Fin.cases (motive := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ))
        (y 0) (fun j ↦ y j.succ) i)
    (continuous_apply 0) (fun j ↦ continuous_apply j.succ) i

/-- Evaluation of `augRealHomeomorph d` at `0`. -/
@[simp] theorem augRealHomeomorph_zero {d : ℕ}
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i) :
    augRealHomeomorph d x 0 = x 0 := by rfl

/-- Evaluation of `augRealHomeomorph d` at `j.succ`. -/
@[simp] theorem augRealHomeomorph_succ {d : ℕ}
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i)
    (j : Fin d) : augRealHomeomorph d x j.succ = x j.succ := by rfl

/-- Evaluation of `(augRealHomeomorph d).symm` at `0`. -/
@[simp] theorem augRealHomeomorph_symm_zero {d : ℕ} (y : Fin (d + 1) → ℝ) :
    (augRealHomeomorph d).symm y 0 = y 0 := by rfl

/-- Evaluation of `(augRealHomeomorph d).symm` at `j.succ`. -/
@[simp] theorem augRealHomeomorph_symm_succ {d : ℕ} (y : Fin (d + 1) → ℝ) (j : Fin d) :
    (augRealHomeomorph d).symm y j.succ = y j.succ := by rfl

/-! ### 2. Lemma 21(a): Effective surplus compatibility, optimality & value formula eq. (10) -/

private lemma spectralMeasure_Icc_eq_one {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    spectralMeasure α (Set.Icc (α 0) (α 1)) = 1 := by
  have hae : ∀ᵐ x ∂(spectralMeasure α), x ∈ Set.Icc (α 0) (α 1) := by
    rw [spectralMeasure_def]
    exact (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hm ↦
        hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm))
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mp (ae_iff.mp hae)

private lemma spectralMeasure_Iio_zero_eq_zero {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    spectralMeasure α (Set.Iio (0 : ℝ)) = 0 := by
  have h0 : 0 ≤ α 0 := (isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩
  have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Icc (α 0) (α 1))ᶜ :=
    fun _ hx hmem ↦ by linarith [Set.mem_Iio.mp hx, hmem.1]
  exact measure_mono_null hsub
    ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (spectralMeasure_Icc_eq_one hα))

private lemma isCompact_box_local {m : ℕ} (a b : Fin m → ℝ) : IsCompact (box a b) :=
  box_def a b ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma continuousOn_of_isC2OnBox_local {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hc2 : IsC2OnBox a b s) : ContinuousOn s (box a b) :=
  fun x hx ↦ ((isC2OnBox_iff.mp hc2) x hx).continuousAt.continuousWithinAt

private lemma ae_mem_box_local {m : ℕ} {a b : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    ∀ᵐ x ∂π, x ∈ box a b := by
  rw [ae_iff]
  have hsub : (box a b)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (Set.Icc (a i) (b i))ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hx; exact Set.mem_iUnion.mpr hx
  have hz (i : Fin m) : π (Function.eval i ⁻¹' (Set.Icc (a i) (b i))ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, hπ.marginal_eq i,
      prob_compl_eq_zero_iff measurableSet_Icc]; exact hsupp i
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
    ((measure_iUnion_fintype_le π _).trans (by simp only [hz, Finset.sum_const_zero, le_refl])))

private lemma support_subset_box_local {m : ℕ} {a b : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    π.support ⊆ box a b := fun x hx ↦
  Classical.not_not.mp fun hnx ↦ (ae_iff.mp (ae_mem_box_local hsupp hπ)).not_gt
    ((Measure.mem_support_iff_forall x).mp hx _
      ((isCompact_box_local a b).isClosed.isOpen_compl.mem_nhds hnx))

private lemma measurable_indicator_of_continuousOn {m : ℕ} {s : Set (Fin m → ℝ)}
    (hs : MeasurableSet s) {f : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := fun B hB ↦ by
  have hsub : MeasurableSet (s ∩ f ⁻¹' B) := by
    rw [← show Subtype.val '' ((s.domRestrict f) ⁻¹' B) = s ∩ f ⁻¹' B from Set.ext fun x ↦
      ⟨fun ⟨⟨_, hys⟩, hyB, rfl⟩ ↦ ⟨hys, hyB⟩, fun ⟨hxs, hxB⟩ ↦ ⟨⟨x, hxs⟩, hxB, rfl⟩⟩]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hB)
  by_cases h0 : (0 : ℝ) ∈ B
  · rw [show s.indicator f ⁻¹' B = (s ∩ f ⁻¹' B) ∪ sᶜ by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]]; exact hsub.union hs.compl
  · rwa [show s.indicator f ⁻¹' B = s ∩ f ⁻¹' B by ext x; by_cases hx : x ∈ s <;> simp [hx, h0]]

private lemma partialDeriv_sign_of_coordMonotone {d : ℕ} {a b : Fin d → ℝ}
    {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ} (hc2 : IsC2OnBox a b f)
    (hmono : IsCoordMonotoneWrt a b S_pos f) {k : Fin d} (hab : a k < b k)
    {y : Fin d → ℝ} (hy : y ∈ box a b) :
    (k ∈ S_pos → 0 ≤ partialDeriv k f y) ∧ (k ∉ S_pos → partialDeriv k f y ≤ 0) := by
  let line : ℝ → Fin d → ℝ := fun t ↦ y + t • Pi.single k (1 : ℝ)
  have hline_d : HasDerivAt (f ∘ line) (partialDeriv k f y) 0 := by
    have haff : HasDerivAt line (Pi.single k 1) 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add y
    have hdf : DifferentiableAt ℝ f (line 0) := by
      simpa [line] using ((isC2OnBox_iff.mp hc2) y hy).differentiableAt (by norm_num)
    simpa [partialDeriv_apply, Function.comp_def, line] using hdf.hasFDerivAt.comp_hasDerivAt 0 haff
  have htend := hasDerivAt_iff_tendsto_slope.mp hline_d
  have hhy := mem_box_iff.mp hy; have hcoord := (isCoordMonotoneWrt_iff.mp hmono) k
  have hother (t : ℝ) (l : Fin d) (hl : l ≠ k) : y l = line t l := by simp [line, hl]
  have hline0 : (f ∘ line) 0 = f y := by simp [line]
  rcases lt_or_ge (y k) (b k) with hyb | hby
  · have hmem_t {t : ℝ} (ht : t ∈ Set.Ioo 0 (b k - y k)) : line t ∈ box a b := mem_box_iff.mpr
      fun l ↦ if hlk : l = k then by
        subst hlk; simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one]; exact ⟨by linarith [(hhy l).1, ht.1], by linarith [ht.2]⟩
      else by simp [line, hlk, hhy l]
    have hle_t {t : ℝ} (ht : t ∈ Set.Ioo 0 (b k - y k)) : y k ≤ line t k := by
      simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith [ht.1]
    have htend_gt := htend.mono_left (nhdsGT_le_nhdsNE 0)
    refine ⟨fun hk ↦ ge_of_tendsto htend_gt ?_, fun hnk ↦ le_of_tendsto htend_gt ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hyb)] with t ht
      rw [slope_def_field, sub_zero, hline0]; exact div_nonneg (sub_nonneg.mpr
        (hcoord.1 hk y hy (line t) (hmem_t ht) (hother t) (hle_t ht))) ht.1.le
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hyb)] with t ht
      rw [slope_def_field, sub_zero, hline0]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (hcoord.2 hnk y hy (line t) (hmem_t ht) (hother t) (hle_t ht))) ht.1.le
  · have hmem_t {t : ℝ} (ht : t ∈ Set.Ioo (-(y k - a k)) 0) : line t ∈ box a b := mem_box_iff.mpr
      fun l ↦ if hlk : l = k then by
        subst hlk; simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one]; exact ⟨by linarith [ht.1], by linarith [(hhy l).2, ht.2]⟩
      else by simp [line, hlk, hhy l]
    have hle_t {t : ℝ} (ht : t ∈ Set.Ioo (-(y k - a k)) 0) : line t k ≤ y k := by
      simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith [ht.2]
    have htend_lt := htend.mono_left (nhdsLT_le_nhdsNE 0)
    refine ⟨fun hk ↦ ge_of_tendsto htend_lt ?_, fun hnk ↦ le_of_tendsto htend_lt ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr (hab.trans_le hby)))] with t ht
      rw [slope_def_field, sub_zero, hline0]; exact div_nonneg_of_nonpos (sub_nonpos.mpr
        (hcoord.1 hk (line t) (hmem_t ht) y hy (fun l hl ↦ (hother t l hl).symm) (hle_t ht)))
        ht.2.le
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr (hab.trans_le hby)))] with t ht
      rw [slope_def_field, sub_zero, hline0]; exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
        (hcoord.2 hnk (line t) (hmem_t ht) y hy (fun l hl ↦ (hother t l hl).symm) (hle_t ht)))
        ht.2.le

private lemma finTail_mem_box {d : ℕ} {a₀ b₀ : ℝ} {a b : Fin d → ℝ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ box (Fin.cons a₀ a) (Fin.cons b₀ b)) : Fin.tail x ∈ box a b :=
  mem_box_iff.mpr fun j ↦ by simpa [Fin.tail] using (mem_box_iff.mp hx) j.succ

private lemma isC2OnBox_mul_tail {d : ℕ} {a₀ b₀ : ℝ} {a b : Fin d → ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsC2OnBox a b g) :
    IsC2OnBox (Fin.cons a₀ a) (Fin.cons b₀ b) (fun x : Fin (d + 1) → ℝ ↦ x 0 * g (Fin.tail x)) := by
  rw [isC2OnBox_iff] at hg ⊢
  have htail_cd : ContDiff ℝ 2 (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) j.succ
  exact fun x hx ↦ (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) (0 : Fin (d + 1))).contDiffAt.mul
    ((hg (Fin.tail x) (finTail_mem_box hx)).comp x htail_cd.contDiffAt)

private lemma mixedPartial_mul_tail {d : ℕ} {a₀ b₀ : ℝ} {a b : Fin d → ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsC2OnBox a b g) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ box (Fin.cons a₀ a) (Fin.cons b₀ b)) :
    (∀ k : Fin d, mixedPartial 0 k.succ (fun z : Fin (d + 1) → ℝ ↦ z 0 * g (Fin.tail z)) x =
        partialDeriv k g (Fin.tail x)) ∧
      (∀ k₁ k₂ : Fin d,
        mixedPartial k₁.succ k₂.succ (fun z : Fin (d + 1) → ℝ ↦ z 0 * g (Fin.tail z)) x =
          x 0 * mixedPartial k₁ k₂ g (Fin.tail x)) := by
  let headL : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d + 1)) (φ := fun _ ↦ ℝ) 0
  let tailL : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d + 1)) (φ := fun _ ↦ ℝ) j.succ
  have htail_eq : (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) = tailL := rfl
  have hgx := (isC2OnBox_iff.mp hg) (Fin.tail x) (finTail_mem_box hx)
  have hev_g : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 g (tailL z) :=
    tailL.continuous.continuousAt.eventually (htail_eq ▸ hgx.eventually (by decide))
  have htailL_zero : tailL (Pi.single 0 1) = 0 := by ext j; simp [tailL, Fin.succ_ne_zero]
  have htailL_succ (k : Fin d) : tailL (Pi.single k.succ 1) = Pi.single k 1 := by
    ext j; simp only [tailL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Fin.succ_inj.not.mpr hjk]
  have hpd_succ (k : Fin d) :
      (partialDeriv k.succ (fun w : Fin (d + 1) → ℝ ↦ w 0 * g (Fin.tail w))) =ᶠ[𝓝 x]
        fun z ↦ z 0 * partialDeriv k g (Fin.tail z) := by
    filter_upwards [hev_g] with z hz
    have hdf_s : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ headL w * g (tailL w))
        (headL z • ((fderiv ℝ g (tailL z)).comp tailL) + g (tailL z) • headL) z :=
      headL.hasFDerivAt.mul ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z
        tailL.hasFDerivAt)
    rw [partialDeriv_apply, htail_eq]
    change fderiv ℝ (fun w : Fin (d + 1) → ℝ ↦ headL w * g (tailL w)) z (Pi.single k.succ 1) = _
    rw [hdf_s.fderiv]; simp [headL, Fin.succ_ne_zero, htailL_succ k, partialDeriv_apply]
  have hdf_pdk (k : Fin d) : DifferentiableAt ℝ (partialDeriv k g) (tailL x) := by
    rw [partialDeriv_def, ← htail_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.differentiableAt.comp
      (Fin.tail x) ((hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hdf_prod (k : Fin d) :
      HasFDerivAt (fun z : Fin (d + 1) → ℝ ↦ headL z * partialDeriv k g (tailL z))
        (headL x • ((fderiv ℝ (partialDeriv k g) (tailL x)).comp tailL) +
          partialDeriv k g (tailL x) • headL) x :=
    headL.hasFDerivAt.mul ((hdf_pdk k).hasFDerivAt.comp x tailL.hasFDerivAt)
  refine ⟨fun k ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq (hpd_succ k), htail_eq]
    change fderiv ℝ (fun z : Fin (d + 1) → ℝ ↦ headL z * partialDeriv k g (tailL z)) x
      (Pi.single 0 1) = _
    rw [(hdf_prod k).fderiv]; simp [headL, htailL_zero]
  · rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq (hpd_succ k₂), htail_eq]
    change fderiv ℝ (fun z : Fin (d + 1) → ℝ ↦ headL z * partialDeriv k₂ g (tailL z)) x
      (Pi.single k₁.succ 1) = _
    rw [(hdf_prod k₂).fderiv]; simp [headL, Fin.succ_ne_zero, htailL_succ k₁, mixedPartial_apply]

private lemma isCompatibleWrt_mul_tail_of_deriv_sign {d : ℕ} {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {g : (Fin d → ℝ) → ℝ}
    (hg_comp : IsCompatibleWrt a b S_pos g)
    (hg_pd : ∀ k : Fin d, ∀ y ∈ box a b,
      (k ∈ S_pos → 0 ≤ partialDeriv k g y) ∧ (k ∉ S_pos → partialDeriv k g y ≤ 0)) :
    IsCompatibleWrt (Fin.cons a₀ a) (Fin.cons b₀ b) (augPosSet S_pos)
      (fun x : Fin (d + 1) → ℝ ↦ x 0 * g (Fin.tail x)) := by
  have hc2_g := (isCompatibleWrt_iff.mp hg_comp).1
  have hc2_s := isC2OnBox_mul_tail (a₀ := a₀) (b₀ := b₀) hc2_g
  refine isCompatibleWrt_iff.mpr ⟨hc2_s, fun i j hij x hx ↦ ?_⟩
  have hx0_nn : 0 ≤ x 0 := ha₀.trans (by simpa using ((mem_box_iff.mp hx) 0).1)
  have hxt : Fin.tail x ∈ box a b := finTail_mem_box hx
  obtain ⟨hmp0, hmps⟩ := mixedPartial_mul_tail hc2_g hx
  refine Fin.cases (motive := fun i ↦ i ≠ j →
      ((i ∈ augPosSet S_pos ↔ j ∈ augPosSet S_pos) →
        0 ≤ mixedPartial i j (fun z ↦ z 0 * g (Fin.tail z)) x) ∧
      ((i ∈ augPosSet S_pos ↔ j ∉ augPosSet S_pos) →
        mixedPartial i j (fun z ↦ z 0 * g (Fin.tail z)) x ≤ 0)) ?_ ?_ i hij
  · refine Fin.cases (fun h00 ↦ absurd rfl h00) (fun k _ ↦ ?_) j
    rw [hmp0 k]
    exact ⟨fun hs ↦ (hg_pd k _ hxt).1 (succ_mem_augPosSet_iff.mp (hs.mp (zero_mem_augPosSet _))),
      fun ho ↦ (hg_pd k _ hxt).2 fun hk ↦
        (ho.mp (zero_mem_augPosSet _)) (succ_mem_augPosSet_iff.mpr hk)⟩
  · intro k₁; refine Fin.cases (fun _ ↦ ?_) (fun k₂ hk12 ↦ ?_) j
    · rw [mixedPartial_comm k₁.succ 0 ((isC2OnBox_iff.mp hc2_s) x hx), hmp0 k₁]
      exact ⟨fun hs ↦ (hg_pd k₁ _ hxt).1
          (succ_mem_augPosSet_iff.mp (hs.mpr (zero_mem_augPosSet _))),
        fun ho ↦ (hg_pd k₁ _ hxt).2 fun hk ↦
          (ho.mp (succ_mem_augPosSet_iff.mpr hk)) (zero_mem_augPosSet _)⟩
    · rw [hmps k₁ k₂]
      have hsign := (isCompatibleWrt_iff.mp hg_comp).2 k₁ k₂ (fun h ↦ hk12 (congrArg Fin.succ h))
        (Fin.tail x) hxt
      simp only [succ_mem_augPosSet_iff]
      exact ⟨fun hs ↦ mul_nonneg hx0_nn (hsign.1 hs),
        fun ho ↦ mul_nonpos_of_nonneg_of_nonpos hx0_nn (hsign.2 ho)⟩

/-- **Lemma 21(a) (differential compatibility of effective surplus)**: if `α` is a bounded
spectral function, `a j < b j` for every `j`, and `f` is `S_pos`-compatible and `S_pos`-monotone
on `box a b`, then the augmented effective surplus `x ↦ x 0 * f (Fin.tail x)` is
`augPosSet S_pos`-compatible on `box (Fin.cons (α 0) a) (Fin.cons (α 1) b)`. -/
theorem isCompatibleWrt_effectiveSurplus_real {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) :
    IsCompatibleWrt (Fin.cons (α 0) a) (Fin.cons (α 1) b) (augPosSet S_pos)
      (fun x : Fin (d + 1) → ℝ ↦ x 0 * f (Fin.tail x)) :=
  isCompatibleWrt_mul_tail_of_deriv_sign
    ((isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩) hf_comp fun k _ hy ↦
      partialDeriv_sign_of_coordMonotone (isCompatibleWrt_iff.mp hf_comp).1 hf_mono (hab k) hy

private def clampDegenerate {d : ℕ} (a b y : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ if a k < b k then y k else a k

private lemma clampDegenerate_eq_self_of_mem_box {d : ℕ} {a b y : Fin d → ℝ} (hy : y ∈ box a b) :
    clampDegenerate a b y = y := by
  ext k; simp only [clampDegenerate]; split_ifs with hk; · rfl
  linarith [mem_box_iff.mp hy k]

private lemma isCompatibleWrt_effectiveSurplus_clamped {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ}
    {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) :
    IsCompatibleWrt (Fin.cons (α 0) a) (Fin.cons (α 1) b) (augPosSet S_pos)
      (fun x : Fin (d + 1) → ℝ ↦ x 0 * f (clampDegenerate a b (Fin.tail x))) := by
  classical
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun k ↦
    if a k < b k then ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k else 0
  let c_vec : Fin d → ℝ := fun k ↦ if a k < b k then 0 else a k
  have hclamp_eq : clampDegenerate a b = fun y ↦ L y + c_vec := by
    ext y k; dsimp [clampDegenerate, L, c_vec]; split_ifs <;> simp
  have hclamp_cd : ContDiff ℝ 2 (clampDegenerate a b) := hclamp_eq ▸ L.contDiff.add contDiff_const
  have hclamp_fd (z : Fin d → ℝ) : HasFDerivAt (clampDegenerate a b) L z :=
    hclamp_eq ▸ L.hasFDerivAt.add_const c_vec
  have hL_single (k : Fin d) : L (Pi.single k 1) = if a k < b k then Pi.single k 1 else 0 := by
    ext l; simp only [L, ContinuousLinearMap.pi_apply]
    by_cases hlk : l = k
    · subst hlk; by_cases hl : a l < b l <;> simp [hl]
    · by_cases hl : a l < b l <;> by_cases hk : a k < b k <;> simp [hl, hk, hlk]
  have hc2_f := (isCompatibleWrt_iff.mp hf_comp).1
  let g : (Fin d → ℝ) → ℝ := f ∘ clampDegenerate a b
  have hc2_g : IsC2OnBox a b g := isC2OnBox_iff.mpr fun y hy ↦
    ((isC2OnBox_iff.mp hc2_f) _ ((clampDegenerate_eq_self_of_mem_box hy).symm ▸ hy)).comp y
      hclamp_cd.contDiffAt
  have hpd_ev (k : Fin d) {y : Fin d → ℝ} (hy : y ∈ box a b) : (partialDeriv k g) =ᶠ[𝓝 y]
      fun z ↦ if a k < b k then partialDeriv k f (clampDegenerate a b z) else 0 := by
    have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f (clampDegenerate a b z) :=
      hclamp_cd.continuous.continuousAt.eventually ((clampDegenerate_eq_self_of_mem_box hy).symm ▸
        ((isC2OnBox_iff.mp hc2_f) y hy).eventually (by decide))
    filter_upwards [hev] with z hz; rw [partialDeriv_apply]
    have hd := (hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hclamp_fd z)
    change fderiv ℝ (f ∘ clampDegenerate a b) z (Pi.single k 1) = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hL_single k]; split_ifs <;>
      simp [partialDeriv_apply]
  have hmp_g (k₁ k₂ : Fin d) {y : Fin d → ℝ} (hy : y ∈ box a b) : mixedPartial k₁ k₂ g y =
      if a k₁ < b k₁ ∧ a k₂ < b k₂ then mixedPartial k₁ k₂ f y else 0 := by
    rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq (hpd_ev k₂ hy)]
    by_cases hk₂ : a k₂ < b k₂
    · simp only [hk₂, ↓reduceIte, and_true]; have hcy := clampDegenerate_eq_self_of_mem_box hy
      have hdf_pd : DifferentiableAt ℝ (partialDeriv k₂ f) (clampDegenerate a b y) := by
        rw [hcy, partialDeriv_def]
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k₂ 1)).hasFDerivAt.differentiableAt.comp y
          ((((isC2OnBox_iff.mp hc2_f) y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero)
      have hd := hdf_pd.hasFDerivAt.comp y (hclamp_fd y)
      change fderiv ℝ (partialDeriv k₂ f ∘ clampDegenerate a b) y (Pi.single k₁ 1) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, hL_single k₁, hcy]
      split_ifs <;> simp [mixedPartial_apply]
    · simp [hk₂]
  have hg_comp : IsCompatibleWrt a b S_pos g := isCompatibleWrt_iff.mpr ⟨hc2_g, fun k₁ k₂ hne y hy ↦
    by rw [hmp_g k₁ k₂ hy]; split_ifs
       · exact (isCompatibleWrt_iff.mp hf_comp).2 k₁ k₂ hne y hy
       · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
  have hg_pd (k : Fin d) (y : Fin d → ℝ) (hy : y ∈ box a b) :
      (k ∈ S_pos → 0 ≤ partialDeriv k g y) ∧ (k ∉ S_pos → partialDeriv k g y ≤ 0) := by
    rw [(hpd_ev k hy).self_of_nhds]; dsimp only; rw [clampDegenerate_eq_self_of_mem_box hy]
    split_ifs with hk
    · exact partialDeriv_sign_of_coordMonotone hc2_f hf_mono hk hy
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact isCompatibleWrt_mul_tail_of_deriv_sign
    ((isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩) hg_comp hg_pd

private lemma isProbabilityMeasure_cons_spectralMeasure {d : ℕ} (α : ℝ → ℝ)
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin (d + 1)) :
    IsProbabilityMeasure
      (Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ i) :=
  Fin.cases (by simp only [Fin.cons_zero]; infer_instance)
    (fun j ↦ by simp only [Fin.cons_succ]; infer_instance) i

private lemma supp_aug_cons {d : ℕ} {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {a b : Fin d → ℝ} {μ : Fin d → Measure ℝ}
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) (i : Fin (d + 1)) :
    (Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ i)
      (Set.Icc (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (α 0) a i)
        (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (α 1) b i)) = 1 :=
  Fin.cases
    (motive := fun i ↦ (Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ i)
      (Set.Icc (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (α 0) a i)
        (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) (α 1) b i)) = 1)
    (by simpa using spectralMeasure_Icc_eq_one hα) (fun j ↦ by simpa using hsupp j) i

private lemma isOptimalMultiPlan_congr_on_box {m : ℕ} {a b : Fin m → ℝ}
    {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) {s₁ s₂ : (Fin m → ℝ) → ℝ}
    (heq : ∀ x ∈ box a b, s₁ x = s₂ x) {π : Measure (Fin m → ℝ)} :
    IsOptimalMultiPlan μ s₁ π ↔ IsOptimalMultiPlan μ s₂ π := by
  have hae : ∀ {ρ : Measure (Fin m → ℝ)}, TauCeti.Measure.IsMultiCoupling ρ μ → s₁ =ᵐ[ρ] s₂ :=
    fun hρ ↦ (ae_mem_box_local hsupp hρ).mono heq
  rw [isOptimalMultiPlan_iff, isOptimalMultiPlan_iff]
  exact ⟨fun ⟨hπ, hs1, hmax⟩ ↦ ⟨hπ, hs1.congr (hae hπ), fun π' hπ' hs2' ↦ by
      rw [← integral_congr_ae (hae hπ'), ← integral_congr_ae (hae hπ)]
      exact hmax π' hπ' (hs2'.congr (hae hπ').symm)⟩,
    fun ⟨hπ, hs2, hmax⟩ ↦ ⟨hπ, hs2.congr (hae hπ).symm, fun π' hπ' hs1' ↦ by
      rw [integral_congr_ae (hae hπ'), integral_congr_ae (hae hπ)]
      exact hmax π' hπ' (hs1'.congr (hae hπ'))⟩⟩

/-- **Lemma 21(a) (optimality of the `s`-comonotone coupling)**: if `α` is a bounded spectral
function, `f` is `S_pos`-compatible and `S_pos`-monotone on `box a b`, and each marginal `μ j` is
supported on `[a j, b j]`, then
`sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)` is an optimal
`(d + 1)`-marginal transport plan for `x ↦ x 0 * f (Fin.tail x)`. -/
theorem isOptimalMultiPlan_sComonotoneCoupling_effectiveSurplus {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x : Fin (d + 1) → ℝ ↦ x 0 * f (Fin.tail x))
      (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)) := by
  have _ := isProbabilityMeasure_cons_spectralMeasure α μ
  have hsupp_aug := supp_aug_cons hα hsupp
  refine (isOptimalMultiPlan_congr_on_box hsupp_aug fun x hx ↦ ?_).mp
    (isOptimalMultiPlan_sComonotoneCoupling_of_weak
      (isCompatibleWrt_effectiveSurplus_clamped hα hf_comp hf_mono) hsupp_aug)
  rw [clampDegenerate_eq_self_of_mem_box (finTail_mem_box hx)]

private lemma comonotoneCoord_mem_Icc_of_mem_Ioo {m : ℕ} {a b : Fin m → ℝ}
    {S_pos : Set (Fin m)} {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : comonotoneCoord S_pos μ i t ∈ Set.Icc (a i) (b i) := by
  have hae : ∀ᵐ x ∂(μ i), x ∈ Set.Icc (a i) (b i) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hsupp i))
  by_cases hi : i ∈ S_pos
  · rw [comonotoneCoord_of_mem hi]; exact Set.ordConnected_Icc.quantile_mem hae ht.1 ht.2
  · rw [comonotoneCoord_of_notMem hi]
    exact Set.ordConnected_Icc.quantile_mem hae (sub_pos.mpr ht.2) (sub_lt_self 1 ht.1)

/-- **Lemma 21(a) (integral of the `s`-comonotone plan, eq. (10))**: under the hypotheses of
Lemma 21, the integral of `x ↦ x 0 * f (Fin.tail x)` against the `augPosSet S_pos`-comonotone
coupling equals `∫ m in Set.Ioo 0 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m)`. -/
theorem integral_sComonotoneCoupling_effectiveSurplus {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    ∫ x, x 0 * f (Fin.tail x)
        ∂(sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)) =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m) := by
  let μ_aug : Fin (d + 1) → Measure ℝ :=
    Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ
  have _ : ∀ i, IsProbabilityMeasure (μ_aug i) := isProbabilityMeasure_cons_spectralMeasure α μ
  let f_box : (Fin d → ℝ) → ℝ := (box a b).indicator f
  have hs_box_meas : Measurable (fun x : Fin (d + 1) → ℝ ↦ x 0 * f_box (Fin.tail x)) :=
    (measurable_pi_apply 0).mul ((measurable_indicator_of_continuousOn
      (isCompact_box_local a b).isClosed.measurableSet
      (continuousOn_of_isC2OnBox_local (isCompatibleWrt_iff.mp hf_comp).1)).comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ))
  let π_com := sComonotoneCoupling (augPosSet S_pos) μ_aug
  have hae_eq : (fun x : Fin (d + 1) → ℝ ↦ x 0 * f (Fin.tail x)) =ᵐ[π_com]
      fun x ↦ x 0 * f_box (Fin.tail x) := by
    filter_upwards [ae_mem_box_local (supp_aug_cons hα hsupp)
      (isMultiCoupling_sComonotoneCoupling (augPosSet S_pos) μ_aug)] with x hx
    dsimp [f_box]; rw [Set.indicator_of_mem (finTail_mem_box hx)]
  let G_aug : ℝ → Fin (d + 1) → ℝ := fun m i ↦ comonotoneCoord (augPosSet S_pos) μ_aug i m
  have hG_meas : Measurable G_aug :=
    Measurable.of_eval fun i ↦ measurable_comonotoneCoord (augPosSet S_pos) μ_aug i
  change ∫ x, x 0 * f (Fin.tail x) ∂π_com = _; rw [integral_congr_ae hae_eq]; dsimp only [π_com]
  rw [sComonotoneCoupling_def, integral_map hG_meas.aemeasurable hs_box_meas.aestronglyMeasurable]
  have hq_ae := quantile_spectralMeasure_ae hα
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hq_ae
  refine setIntegral_congr_ae measurableSet_Ioo (hq_ae.mono fun m hm hm_mem ↦ ?_)
  have h0 : G_aug m 0 = α m := by
    dsimp [G_aug, μ_aug]; rw [comonotoneCoord_of_mem (zero_mem_augPosSet S_pos), Fin.cons_zero]
    exact hm hm_mem
  have htail : Fin.tail (G_aug m) = fun j ↦ comonotoneCoord S_pos μ j m := funext fun j ↦ by
    change comonotoneCoord (augPosSet S_pos) μ_aug j.succ m = comonotoneCoord S_pos μ j m
    by_cases hj : j ∈ S_pos
    · rw [comonotoneCoord_of_mem (succ_mem_augPosSet_iff.mpr hj), comonotoneCoord_of_mem hj]; rfl
    · rw [comonotoneCoord_of_notMem (mt succ_mem_augPosSet_iff.mp hj),
        comonotoneCoord_of_notMem hj]; rfl
  dsimp [f_box]; rw [h0, htail, Set.indicator_of_mem (mem_box_iff.mpr fun j ↦
    comonotoneCoord_mem_Icc_of_mem_Ioo hsupp j hm_mem)]

/-- **Lemma 21(a) (optimal multi-marginal value, eq. (10))**: under the hypotheses of Lemma 21,
the supremal `(d + 1)`-marginal transport value equals
`∫ m in Set.Ioo 0 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m)`. -/
theorem multiOTSupValue_effectiveSurplus_eq_integral {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    multiOTSupValue (Fin.cons (spectralMeasure α) μ)
        (fun x : Fin (d + 1) → ℝ ↦ x 0 * f (Fin.tail x)) =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m) := by
  obtain ⟨hcouple, hint, hmax⟩ := isOptimalMultiPlan_iff.mp
    (isOptimalMultiPlan_sComonotoneCoupling_effectiveSurplus hα hf_comp hf_mono hsupp)
  rw [← integral_sComonotoneCoupling_effectiveSurplus hα hf_comp hsupp, multiOTSupValue_apply]
  exact IsGreatest.csSup_eq ⟨⟨_, ⟨hcouple, hint⟩, by rfl⟩, fun _ ⟨π', ⟨hπ', hs'⟩, heq⟩ ↦
    heq ▸ hmax π' hπ' hs'⟩

/-! ### 3. Lemma 21(b): Support monotonicity and active-region uniqueness -/

private noncomputable def flippedMarginalsLocal {m : ℕ} (S_pos : Set (Fin m))
    (ν : Fin m → Measure ℝ) : Fin m → Measure ℝ :=
  fun i ↦ by classical exact if i ∈ S_pos then ν i else (ν i).map Neg.neg

private lemma isProbabilityMeasure_flippedMarginalsLocal {m : ℕ} (S_pos : Set (Fin m))
    (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin m) :
    IsProbabilityMeasure (flippedMarginalsLocal S_pos ν i) := by
  classical simp only [flippedMarginalsLocal]; split_ifs <;> infer_instance

private lemma flippedMarginalsLocal_involutive {m : ℕ} (S_pos : Set (Fin m))
    (ν : Fin m → Measure ℝ) :
    flippedMarginalsLocal S_pos (flippedMarginalsLocal S_pos ν) = ν := by
  classical ext i s hs; simp only [flippedMarginalsLocal]
  by_cases hi : i ∈ S_pos <;> simp [hi, Measure.map_map measurable_neg measurable_neg]

private lemma supp_flippedLocal {m : ℕ} (S_pos : Set (Fin m)) {a b : Fin m → ℝ}
    {ν : Fin m → Measure ℝ} (hsupp : ∀ i, ν i (Set.Icc (a i) (b i)) = 1) (i : Fin m) :
    flippedMarginalsLocal S_pos ν i
        (Set.Icc (flippedLower S_pos a b i) (flippedUpper S_pos a b i)) = 1 := by
  classical simp only [flippedMarginalsLocal]; by_cases hi : i ∈ S_pos
  · simp [hi, hsupp i]
  · simp only [hi, ↓reduceIte, not_false_eq_true, flippedLower_of_notMem, flippedUpper_of_notMem,
      Measure.map_apply measurable_neg measurableSet_Icc]
    rw [show Neg.neg ⁻¹' Set.Icc (- b i) (- a i) = Set.Icc (a i) (b i) from Set.ext fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
    exact hsupp i

private lemma isOptimalMultiPlan_map_coordSignFlipLocal {m : ℕ} (S_pos : Set (Fin m))
    {ν : Fin m → Measure ℝ} {s : (Fin m → ℝ) → ℝ} {π : Measure (Fin m → ℝ)}
    (hopt : IsOptimalMultiPlan ν s π) :
    IsOptimalMultiPlan (flippedMarginalsLocal S_pos ν) (s ∘ coordSignFlip S_pos)
      (π.map (coordSignFlip S_pos)) := by
  have hcouple_fwd : ∀ {η : Fin m → Measure ℝ} {ρ : Measure (Fin m → ℝ)},
      TauCeti.Measure.IsMultiCoupling ρ η → TauCeti.Measure.IsMultiCoupling
        (ρ.map (coordSignFlip S_pos)) (flippedMarginalsLocal S_pos η) := fun hρ ↦ ⟨fun i ↦ by
    classical have hmi : Measurable (Function.eval i : (Fin m → ℝ) → ℝ) := measurable_pi_apply i
    rw [Measure.map_map hmi (measurable_coordSignFlip S_pos)]; simp only [flippedMarginalsLocal]
    by_cases hi : i ∈ S_pos
    · simp only [hi, ↓reduceIte]; rw [show Function.eval i ∘ coordSignFlip S_pos = Function.eval i
        from funext fun _ ↦ coordSignFlip_of_mem hi, hρ.marginal_eq i]
    · simp only [hi, ↓reduceIte]; rw [show Function.eval i ∘ coordSignFlip S_pos =
        Neg.neg ∘ Function.eval i from funext fun _ ↦ coordSignFlip_of_notMem hi,
        ← Measure.map_map measurable_neg hmi, hρ.marginal_eq i]⟩
  have hint_fwd : ∀ {ρ : Measure (Fin m → ℝ)} {g : (Fin m → ℝ) → ℝ},
      Integrable g ρ → Integrable (g ∘ coordSignFlip S_pos) (ρ.map (coordSignFlip S_pos)) := by
    intro ρ g hg
    have hmap_self : (ρ.map (coordSignFlip S_pos)).map (coordSignFlip S_pos) = ρ := by
      rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
        (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]
    refine (integrable_map_measure
      ((hmap_self.symm ▸ hg.aestronglyMeasurable).comp_measurable (measurable_coordSignFlip S_pos))
      (measurable_coordSignFlip S_pos).aemeasurable).mpr ?_
    rwa [show (g ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos = g from
      funext fun x ↦ congrArg g (coordSignFlip_involutive S_pos x)]
  have hval_fwd : ∀ {ρ : Measure (Fin m → ℝ)} {g : (Fin m → ℝ) → ℝ}, Integrable g ρ →
      ∫ y, (g ∘ coordSignFlip S_pos) y ∂(ρ.map (coordSignFlip S_pos)) = ∫ x, g x ∂ρ :=
    fun hg ↦ (integral_map (measurable_coordSignFlip S_pos).aemeasurable
      (hint_fwd hg).aestronglyMeasurable).trans (integral_congr_ae (Eventually.of_forall fun x ↦
        congrArg _ (coordSignFlip_involutive S_pos x)))
  obtain ⟨hπ, hs, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
  refine isOptimalMultiPlan_iff.mpr ⟨hcouple_fwd hπ, hint_fwd hs, fun π' hπ' hs' ↦ ?_⟩
  have hinv_comp : ((s ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos) = s :=
    funext fun x ↦ congrArg s (coordSignFlip_involutive S_pos x)
  have hle := hmax (π'.map (coordSignFlip S_pos))
    (flippedMarginalsLocal_involutive S_pos ν ▸ hcouple_fwd hπ') (hinv_comp ▸ hint_fwd hs')
  rw [hval_fwd hs, ← hval_fwd hs', hinv_comp]; exact hle

private lemma mem_support_map_coordSignFlip {m : ℕ} (S_pos : Set (Fin m))
    (π : Measure (Fin m → ℝ)) (x : Fin m → ℝ) :
    coordSignFlip S_pos x ∈ (π.map (coordSignFlip S_pos)).support ↔ x ∈ π.support := by
  simp only [Measure.mem_support_iff_forall]
  refine ⟨fun hfx U hU ↦ ?_, fun hx V hV ↦ ?_⟩
  · obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    have hpos := hfx (coordSignFlip S_pos ⁻¹' W)
      ((hWo.preimage (continuous_coordSignFlip S_pos)).mem_nhds
        (by simpa [coordSignFlip_involutive S_pos x] using hxW))
    rw [Measure.map_apply (measurable_coordSignFlip S_pos)
        (hWo.preimage (continuous_coordSignFlip S_pos)).measurableSet,
      show coordSignFlip S_pos ⁻¹' (coordSignFlip S_pos ⁻¹' W) = W by
        ext z; simp [coordSignFlip_involutive S_pos z]] at hpos
    exact hpos.trans_le (measure_mono hWU)
  · obtain ⟨W, hWV, hWo, hfxW⟩ := mem_nhds_iff.mp hV
    have hpos := hx (coordSignFlip S_pos ⁻¹' W)
      ((hWo.preimage (continuous_coordSignFlip S_pos)).mem_nhds hfxW)
    rw [← Measure.map_apply (measurable_coordSignFlip S_pos) hWo.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hWV)

private lemma isCoordStrictMonoWrt_univ_comp_coordSignFlip {d : ℕ} {a b : Fin d → ℝ}
    {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ} (hf : IsCoordStrictMonoWrt a b S_pos f) :
    IsCoordStrictMonoWrt (flippedLower S_pos a b) (flippedUpper S_pos a b) Set.univ
      (f ∘ coordSignFlip S_pos) := by
  rw [isCoordStrictMonoWrt_iff]; intro k
  refine ⟨fun _ u hu v hv hother hlt ↦ ?_, fun hnk ↦ absurd (Set.mem_univ k) hnk⟩
  have hother' (l : Fin d) (hlk : l ≠ k) : coordSignFlip S_pos u l = coordSignFlip S_pos v l := by
    by_cases hl : l ∈ S_pos <;> simp [hl, hother l hlk]
  by_cases hk : k ∈ S_pos
  · exact (isCoordStrictMonoWrt_iff.mp hf k).1 hk _ (coordSignFlip_mem_box_of_mem_flipped hu) _
      (coordSignFlip_mem_box_of_mem_flipped hv) hother' (by simpa [hk] using hlt)
  · exact (isCoordStrictMonoWrt_iff.mp hf k).2 hk _ (coordSignFlip_mem_box_of_mem_flipped hv) _
      (coordSignFlip_mem_box_of_mem_flipped hu) (fun l hl ↦ (hother' l hl).symm)
      (by simp only [coordSignFlip_of_notMem hk]; linarith)

private lemma strict_mono_vec_of_isCoordStrictMonoWrt_univ {d : ℕ} {a b : Fin d → ℝ}
    {g : (Fin d → ℝ) → ℝ} (hg : IsCoordStrictMonoWrt a b Set.univ g)
    {u v : Fin d → ℝ} (hu : u ∈ box a b) (hv : v ∈ box a b) (huv : u ≤ v) :
    g u ≤ g v ∧ ((∃ k, u k < v k) → g u < g v) := by
  classical
  let interp (S : Finset (Fin d)) : Fin d → ℝ := fun l ↦ if l ∈ S then v l else u l
  have hbox (S : Finset (Fin d)) : interp S ∈ box a b := mem_box_iff.mpr fun l ↦ by
    dsimp [interp]; split_ifs <;> [exact mem_box_iff.mp hv l; exact mem_box_iff.mp hu l]
  have hstep {S : Finset (Fin d)} {k : Fin d} (hk : k ∉ S) :
      g (interp S) ≤ g (interp (insert k S)) ∧
        (u k < v k → g (interp S) < g (interp (insert k S))) := by
    have hother (l : Fin d) (hlk : l ≠ k) : interp S l = interp (insert k S) l := by
      dsimp [interp]; simp [hlk]
    have hstrict : u k < v k → g (interp S) < g (interp (insert k S)) := fun hlt ↦
      (isCoordStrictMonoWrt_iff.mp hg k).1 (Set.mem_univ k) _ (hbox S) _ (hbox (insert k S))
        hother (by simp [interp, hk, hlt])
    refine ⟨?_, hstrict⟩
    rcases eq_or_lt_of_le (huv k) with heq | hlt
    · rw [show interp S = interp (insert k S) from funext fun l ↦
        if hlk : l = k then by subst hlk; simp [interp, hk, heq] else hother l hlk]
    · exact (hstrict hlt).le
  have hmono_S (S : Finset (Fin d)) : g u ≤ g (interp S) := by
    induction S using Finset.induction with
    | empty => rw [show interp ∅ = u by ext l; simp [interp]]
    | @insert k S hk ih => exact ih.trans (hstep hk).1
  have huniv : interp Finset.univ = v := by ext l; simp [interp]
  refine ⟨huniv ▸ hmono_S Finset.univ, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
  let S₀ := (Finset.univ : Finset (Fin d)).erase k₀
  calc g u ≤ g (interp S₀) := hmono_S S₀
    _ < g (interp (insert k₀ S₀)) := (hstep (Finset.notMem_erase k₀ _)).2 hk₀
    _ = g v := by rw [Finset.insert_erase (Finset.mem_univ k₀), huniv]

private lemma finTail_coordSignFlip_augPosSet {d : ℕ} (S_pos : Set (Fin d))
    (z : Fin (d + 1) → ℝ) :
    Fin.tail (coordSignFlip (augPosSet S_pos) z) = coordSignFlip S_pos (Fin.tail z) :=
  funext fun j ↦ by
    change coordSignFlip (augPosSet S_pos) z j.succ = coordSignFlip S_pos (Fin.tail z) j
    by_cases hj : j ∈ S_pos
    · rw [coordSignFlip_of_mem (succ_mem_augPosSet_iff.mpr hj), coordSignFlip_of_mem hj]; rfl
    · rw [coordSignFlip_of_notMem (mt succ_mem_augPosSet_iff.mp hj),
        coordSignFlip_of_notMem hj]; rfl

private lemma flippedLower_augPosSet {d : ℕ} (S_pos : Set (Fin d)) (a₀ b₀ : ℝ) (a b : Fin d → ℝ) :
    flippedLower (augPosSet S_pos) (Fin.cons a₀ a) (Fin.cons b₀ b) =
      Fin.cons a₀ (flippedLower S_pos a b) :=
  funext <| Fin.cases (by simp [zero_mem_augPosSet]) fun k ↦ by
    by_cases hk : k ∈ S_pos <;> simp [hk]

private lemma flippedUpper_augPosSet {d : ℕ} (S_pos : Set (Fin d)) (a₀ b₀ : ℝ) (a b : Fin d → ℝ) :
    flippedUpper (augPosSet S_pos) (Fin.cons a₀ a) (Fin.cons b₀ b) =
      Fin.cons b₀ (flippedUpper S_pos a b) :=
  funext <| Fin.cases (by simp [zero_mem_augPosSet]) fun k ↦ by
    by_cases hk : k ∈ S_pos <;> simp [hk]

/-- **Lemma 21(b) (support monotonicity across distinct spectral coordinates)**: if `α` is a
bounded spectral function, `f` is `S_pos`-compatible and strictly `S_pos`-monotone in each
coordinate on `box a b`, each `μ j` is supported on `[a j, b j]`, and `π` is any optimal
`(d + 1)`-marginal transport plan for `x ↦ x 0 * f (Fin.tail x)`, then for all `x, y ∈ π.support`
with `y 0 < x 0`, `y j.succ ≤ x j.succ` for `j ∈ S_pos` and `x j.succ ≤ y j.succ` for `j ∉ S_pos`.
-/
theorem support_coord_le_of_lt_head {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_smono : IsCoordStrictMonoWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π)
    {x y : Fin (d + 1) → ℝ} (hx : x ∈ π.support) (hy : y ∈ π.support)
    (hyx : y 0 < x 0) (j : Fin d) :
    (j ∈ S_pos → y j.succ ≤ x j.succ) ∧ (j ∉ S_pos → x j.succ ≤ y j.succ) := by
  let μ_aug : Fin (d + 1) → Measure ℝ :=
    Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ
  have _ : ∀ i, IsProbabilityMeasure (μ_aug i) := isProbabilityMeasure_cons_spectralMeasure α μ
  let S_aug := augPosSet S_pos; let a' := flippedLower S_pos a b; let b' := flippedUpper S_pos a b
  have hprob_f := isProbabilityMeasure_flippedMarginalsLocal S_aug μ_aug
  have hsupp_f := supp_flippedLocal S_aug (supp_aug_cons hα hsupp)
  have hopt_f := isOptimalMultiPlan_map_coordSignFlipLocal S_aug hopt
  let g : (Fin d → ℝ) → ℝ := f ∘ coordSignFlip S_pos
  have hg_sm : IsSupermodularOn a' b' g := isCompatibleWrt_iff_isSupermodularOn_comp.mp hf_comp
  have hg_smono := isCoordStrictMonoWrt_univ_comp_coordSignFlip hf_smono
  have ha_eq := flippedLower_augPosSet S_pos (α 0) (α 1) a b
  have hb_eq := flippedUpper_augPosSet S_pos (α 0) (α 1) a b
  let s' : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ z 0 * g (Fin.tail z)
  have hs'_eq : ((fun z : Fin (d + 1) → ℝ ↦ z 0 * f (Fin.tail z)) ∘ coordSignFlip S_aug) = s' := by
    ext z; change coordSignFlip S_aug z 0 * f (Fin.tail (coordSignFlip S_aug z)) = _
    rw [coordSignFlip_of_mem (zero_mem_augPosSet S_pos), finTail_coordSignFlip_augPosSet]; rfl
  rw [hs'_eq] at hopt_f
  have hc2_s' : IsC2OnBox (flippedLower S_aug (Fin.cons (α 0) a) (Fin.cons (α 1) b))
      (flippedUpper S_aug (Fin.cons (α 0) a) (Fin.cons (α 1) b)) s' := by
    rw [ha_eq, hb_eq]; exact isC2OnBox_mul_tail (isSupermodularOn_iff.mp hg_sm).1
  let x' := coordSignFlip S_aug x; let y' := coordSignFlip S_aug y
  have hx'_supp := (mem_support_map_coordSignFlip S_aug π x).mpr hx
  have hy'_supp := (mem_support_map_coordSignFlip S_aug π y).mpr hy
  have hlat := @IsOptimalMultiPlan.lattice_ineq_support (d + 1) _ _ _ s' hc2_s' _ hprob_f hsupp_f
    _ hopt_f x' y' hx'_supp hy'_supp
  have hbox_f := @support_subset_box_local (d + 1) _ _ _ hprob_f hsupp_f _
    (isOptimalMultiPlan_iff.mp hopt_f).1
  have hx'_box : x' ∈ box (Fin.cons (α 0) a') (Fin.cons (α 1) b') := ha_eq ▸ hb_eq ▸ hbox_f hx'_supp
  have hy'_box : y' ∈ box (Fin.cons (α 0) a') (Fin.cons (α 1) b') := ha_eq ▸ hb_eq ▸ hbox_f hy'_supp
  have hy'0_lt : y' 0 < x' 0 := by simpa [x', y', S_aug, zero_mem_augPosSet] using hyx
  have hy'0_nn : 0 ≤ y' 0 := ((isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩).trans
    (by simpa using (mem_box_iff.mp hy'_box 0).1)
  let u := Fin.tail x'; let v := Fin.tail y'
  have hu_box : u ∈ box a' b' := finTail_mem_box hx'_box
  have hv_box : v ∈ box a' b' := finTail_mem_box hy'_box
  have huv_box : u ⊔ v ∈ box a' b' := mem_box_iff.mpr fun k ↦
    ⟨le_max_of_le_left (mem_box_iff.mp hu_box k).1,
      max_le (mem_box_iff.mp hu_box k).2 (mem_box_iff.mp hv_box k).2⟩
  have hlat' : y' 0 * g (u ⊓ v) + x' 0 * g (u ⊔ v) ≤ x' 0 * g u + y' 0 * g v := by
    dsimp [s'] at hlat; rwa [min_eq_right hy'0_lt.le, max_eq_left hy'0_lt.le] at hlat
  have hg_lat := hg_sm.lattice_ineq hu_box hv_box
  have hprod_nn : 0 ≤ y' 0 * (g (u ⊓ v) + g (u ⊔ v) - g u - g v) := mul_nonneg hy'0_nn (by linarith)
  have hgu_ge : g (u ⊔ v) ≤ g u := sub_nonpos.mp <| nonpos_of_mul_nonpos_right
    (by linarith : (x' 0 - y' 0) * (g (u ⊔ v) - g u) ≤ 0) (sub_pos.mpr hy'0_lt)
  have hv_le_u : v ≤ u := fun k ↦ by
    by_contra hlt; push Not at hlt
    linarith [(strict_mono_vec_of_isCoordStrictMonoWrt_univ hg_smono hu_box huv_box le_sup_left).2
      ⟨k, by simp [Pi.sup_apply, hlt]⟩]
  have hj_le : y' j.succ ≤ x' j.succ := hv_le_u j
  refine ⟨fun hj ↦ by simpa [x', y', S_aug, hj] using hj_le, fun hnj ↦ ?_⟩
  have hneg : - y j.succ ≤ - x j.succ := by simpa [x', y', S_aug, hnj] using hj_le
  linarith

private lemma ext_restrict_Ioi_of_Iio {d : ℕ} {ν : Fin (d + 1) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {ρ₁ ρ₂ : Measure (Fin (d + 1) → ℝ)}
    (hρ₁ : TauCeti.Measure.IsMultiCoupling ρ₁ ν) (hρ₂ : TauCeti.Measure.IsMultiCoupling ρ₂ ν)
    (h : ∀ c : Fin (d + 1) → ℝ,
      ρ₁ {x | 0 < x 0 ∧ ∀ i, x i < c i} = ρ₂ {x | 0 < x 0 ∧ ∀ i, x i < c i}) :
    ρ₁.restrict {x | 0 < x 0} = ρ₂.restrict {x | 0 < x 0} := by
  let A : Set (Fin (d + 1) → ℝ) := {x | 0 < x 0}
  have _ := hρ₁.isProbabilityMeasure 0; have _ := hρ₂.isProbabilityMeasure 0
  have huniv {ρ : Measure (Fin (d + 1) → ℝ)} (hρ : TauCeti.Measure.IsMultiCoupling ρ ν) :
      (ρ.restrict A) Set.univ = ν 0 (Set.Ioi 0) := by
    rw [Measure.restrict_apply_univ, ← hρ.marginal_eq 0,
      Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]; rfl
  have hgen : MeasurableSpace.generateFrom (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin (d + 1) ↦
      Set.range (Set.Iio : ℝ → Set ℝ)) = MeasurableSpace.pi :=
    generateFrom_eq_pi (fun _ ↦ (BorelSpace.measurable_eq (α := ℝ)).trans
      (borel_eq_generateFrom_Iio (α := ℝ)) |>.symm)
      fun _ ↦ ⟨fun n : ℕ ↦ Set.Iio (n : ℝ), fun n ↦ ⟨n, rfl⟩,
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_nat_gt x)⟩
  refine ext_of_generate_finite _ hgen.symm (IsPiSystem.pi fun _ ↦ isPiSystem_Iio) ?_
    ((huniv hρ₁).trans (huniv hρ₂).symm)
  rintro _ ⟨S, hS, rfl⟩; choose c hc using fun i ↦ hS i (Set.mem_univ i)
  have hpi : Set.univ.pi S = {x : Fin (d + 1) → ℝ | ∀ i, x i < c i} := by
    ext x; simp only [Set.mem_univ_pi, ← hc, Set.mem_Iio]; rfl
  have hmeas_pi : MeasurableSet (Set.univ.pi S) := by
    rw [hpi, show {x : Fin (d + 1) → ℝ | ∀ i, x i < c i} = Set.univ.pi fun i ↦ Set.Iio (c i) by
      ext x; simp]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  rw [Measure.restrict_apply hmeas_pi, Measure.restrict_apply hmeas_pi, hpi,
    show ({x : Fin (d + 1) → ℝ | ∀ i, x i < c i} ∩ A) = {x | 0 < x 0 ∧ ∀ i, x i < c i} by
      ext x; simp [A, and_comm]]; exact h c

private lemma support_head_nonneg_of_Iio_zero {d : ℕ} {ν : Fin (d + 1) → Measure ℝ}
    (hν0_neg : ν 0 (Set.Iio 0) = 0) {ρ : Measure (Fin (d + 1) → ℝ)}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ ν) {z : Fin (d + 1) → ℝ} (hz : z ∈ ρ.support) :
    0 ≤ z 0 := by
  by_contra hlt; push Not at hlt
  have hpos := (Measure.mem_support_iff_forall z).mp hz {w | w 0 < 0}
    ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hlt)
  have hzero : ρ {w | w 0 < 0} = 0 := by
    rw [show ({w : Fin (d + 1) → ℝ | w 0 < 0} : Set _) = Function.eval 0 ⁻¹' Set.Iio 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio, hρ.marginal_eq 0, hν0_neg]
  exact (hzero ▸ hpos).false

private lemma measureReal_Ioi_inter_Iio_eq_of_le_B {d : ℕ} {ν : Fin (d + 1) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {ρ : Measure (Fin (d + 1) → ℝ)}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ ν)
    (hmono_zero : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, y 0 ≤ 0 → 0 < x 0 →
      ∀ i : Fin (d + 1), y i ≤ x i) (c : Fin (d + 1) → ℝ)
    (hB_ge : (ν 0).real (Set.Iic 0) <
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))) →
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))) ≤
        ρ.real {x | ∀ i, x i < c i}) :
    ρ.real {x | 0 < x 0 ∧ ∀ i, x i < c i} =
      max ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))) -
        (ν 0).real (Set.Iic 0)) 0 := by
  classical
  have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure 0
  let m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))
  let q₀ := (ν 0).real (Set.Iic 0)
  let S : Set (Fin (d + 1) → ℝ) := {x | 0 < x 0 ∧ ∀ i, x i < c i}
  let B : Set (Fin (d + 1) → ℝ) := {x | ∀ i, x i < c i}
  let L : Set (Fin (d + 1) → ℝ) := {x | x 0 ≤ 0}
  have hL_val : ρ.real L = q₀ := by
    dsimp only [q₀]
    rw [← hρ.marginal_eq 0, map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic]; rfl
  refine le_antisymm ?_ (max_le ?_ measureReal_nonneg)
  · rcases eq_zero_or_pos (ρ S) with h0 | hpos
    · simp [S, measureReal_def, h0]
    · obtain ⟨x_star, hxS, hx_supp⟩ := Measure.nonempty_inter_support_of_pos hpos
      have hB_meas : MeasurableSet B := by
        rw [show B = Set.univ.pi fun i ↦ Set.Iio (c i) by ext; simp [B]]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
      have hS_meas : MeasurableSet S :=
        (isOpen_lt continuous_const (continuous_apply 0)).measurableSet.inter hB_meas
      have hL_sub : L ⊆ (L ∩ B) ∪ (ρ.support)ᶜ := fun y hyL ↦ if hys : y ∈ ρ.support then
        Or.inl ⟨hyL, fun i ↦ (hmono_zero x_star hx_supp y hys hyL hxS.1 i).trans_lt (hxS.2 i)⟩
        else Or.inr hys
      have hLB_eq : ρ.real (L ∩ B) = q₀ :=
        le_antisymm (hL_val ▸ measureReal_mono Set.inter_subset_left) (hL_val ▸
          (measureReal_mono hL_sub).trans
            ((measureReal_union_le _ _).trans (by simp [measureReal_def])))
      have hdisj : Disjoint (L ∩ B) S :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ (Set.mem_ofPred.mp hz2).1.not_ge hz1.1
      have hB_split : ρ.real B = q₀ + ρ.real S := by
        rw [← show (L ∩ B) ∪ S = B from Set.ext fun z ↦ ⟨fun h ↦ h.elim And.right And.right,
            fun hzB ↦ (le_or_gt (z 0) 0).imp (fun hle ↦ ⟨hle, hzB⟩) (fun hgt ↦ ⟨hgt, hzB⟩)⟩,
          measureReal_union hdisj hS_meas, hLB_eq]
      have hB_le : ρ.real B ≤ m := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        rw [← hρ.marginal_eq i, map_measureReal_apply (measurable_pi_apply i) measurableSet_Iio]
        exact measureReal_mono fun z hz ↦ hz i
      exact (le_sub_iff_add_le'.mpr (hB_split ▸ hB_le)).trans (le_max_left _ 0)
  · rcases le_or_gt m q₀ with hle | hqm
    · linarith [@measureReal_nonneg _ _ ρ S]
    · have hB_le_qS : ρ.real B ≤ q₀ + ρ.real S := by
        calc ρ.real B ≤ ρ.real (L ∪ S) := measureReal_mono fun x hxB ↦
                (le_or_gt (x 0) 0).imp id (fun h0 ↦ ⟨h0, hxB⟩)
          _ ≤ q₀ + ρ.real S := (measureReal_union_le L S).trans (by rw [hL_val])
      linarith [hB_ge hqm]

private lemma exists_viol_of_lt_inf_Iio {d : ℕ} {ν : Fin (d + 1) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {ρ : Measure (Fin (d + 1) → ℝ)}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ ν) {c : Fin (d + 1) → ℝ} (i₀ : Fin (d + 1))
    (hlt : ρ.real {x | ∀ i, x i < c i} < (ν i₀).real (Set.Iio (c i₀))) :
    ∃ k : Fin (d + 1), 0 < ρ {x | x i₀ < c i₀ ∧ c k ≤ x k} := by
  classical
  have _ := hρ.isProbabilityMeasure 0
  have hm_eq : (ν i₀).real (Set.Iio (c i₀)) = ρ.real {x | x i₀ < c i₀} := by
    change _ = ρ.real (Function.eval i₀ ⁻¹' Set.Iio (c i₀))
    rw [← map_measureReal_apply (measurable_pi_apply i₀) measurableSet_Iio, hρ.marginal_eq i₀]
  by_contra hall; push Not at hall
  have hsub : {x : Fin (d + 1) → ℝ | x i₀ < c i₀} ⊆
      {x | ∀ i, x i < c i} ∪ ⋃ k : Fin (d + 1), {x | x i₀ < c i₀ ∧ c k ≤ x k} := fun x hx ↦
    if hall_k : ∀ k, x k < c k then Or.inl hall_k else by
      rw [not_forall] at hall_k; obtain ⟨k, hk⟩ := hall_k
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hx, le_of_not_gt hk⟩)
  have hle_m : ρ {x | x i₀ < c i₀} ≤ ρ {x | ∀ i, x i < c i} := (measure_mono hsub).trans
    ((measure_union_le _ _).trans ((add_le_add le_rfl (measure_iUnion_fintype_le ρ _)).trans
      (by rw [Finset.sum_eq_zero fun k _ ↦ nonpos_iff_eq_zero.mp (hall k), add_zero])))
  linarith [hm_eq, hlt, show ρ.real {x | x i₀ < c i₀} ≤ ρ.real {x | ∀ i, x i < c i} from
    by simpa only [measureReal_def] using ENNReal.toReal_mono (measure_ne_top ρ _) hle_m]

private lemma measureReal_Ioi_inter_Iio_of_lt_head {d : ℕ} {ν : Fin (d + 1) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (hν0_neg : ν 0 (Set.Iio 0) = 0)
    (hno_atom : ∀ r > 0, ν 0 {r} = 0) {ρ : Measure (Fin (d + 1) → ℝ)}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ ν)
    (hmono_head : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, y 0 < x 0 → ∀ i : Fin (d + 1), y i ≤ x i)
    (c : Fin (d + 1) → ℝ) :
    ρ.real {x | 0 < x 0 ∧ ∀ i, x i < c i} =
      max ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))) -
        (ν 0).real (Set.Iic 0)) 0 := by
  classical
  have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure 0
  refine measureReal_Ioi_inter_Iio_eq_of_le_B hρ
    (fun x hx y hy hy0 hx0 ↦ hmono_head x hx y hy (hy0.trans_lt hx0)) c fun hqm ↦ ?_
  let m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))
  by_contra hBm; push Not at hBm
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))
  obtain ⟨k, hk_pos⟩ := exists_viol_of_lt_inf_Iio hρ i₀ (hi₀.symm ▸ hBm)
  let E₂ : Set (Fin (d + 1) → ℝ) := {z | z i₀ < c i₀ ∧ c k ≤ z k}
  let Z : Set (Fin (d + 1) → ℝ) := E₂ ∩ ρ.support
  obtain ⟨z₀, hz₀E, hz₀supp⟩ := Measure.nonempty_inter_support_of_pos hk_pos
  have hZ_ne : ((Function.eval 0) '' Z).Nonempty := ⟨z₀ 0, z₀, ⟨hz₀E, hz₀supp⟩, rfl⟩
  have hZ_bdd : BddBelow ((Function.eval 0) '' Z) := ⟨0, by
    rintro _ ⟨z, ⟨_, hz_s⟩, rfl⟩; exact support_head_nonneg_of_Iio_zero hν0_neg hρ hz_s⟩
  let α₁ : ℝ := sInf ((Function.eval 0) '' Z)
  have hα₁_nn : 0 ≤ α₁ := le_csInf hZ_ne <| by
    rintro _ ⟨z, ⟨_, hz_s⟩, rfl⟩; exact support_head_nonneg_of_Iio_zero hν0_neg hρ hz_s
  have hw_le_α₁ : ∀ w ∈ ρ.support, w k < c k → w 0 ≤ α₁ := fun w hw hwk ↦ le_csInf hZ_ne <| by
    rintro _ ⟨z, ⟨hzE, hzs⟩, rfl⟩
    exact le_of_not_gt fun hgt ↦ (hwk.trans_le hzE.2).not_ge (hmono_head w hw z hzs hgt k)
  have hm_le_Iic : m ≤ (ν 0).real (Set.Iic α₁) := by
    have hmk : m ≤ ρ.real {w | w k < c k} := by
      have h1 : m ≤ (ν k).real (Set.Iio (c k)) := Finset.inf'_le _ (Finset.mem_univ k)
      rwa [← hρ.marginal_eq k,
        map_measureReal_apply (measurable_pi_apply k) measurableSet_Iio] at h1
    have hsub : {w : Fin (d + 1) → ℝ | w k < c k} ⊆ {w | w 0 ≤ α₁} ∪ (ρ.support)ᶜ := fun w hw ↦
      if hws : w ∈ ρ.support then Or.inl (hw_le_α₁ w hws hw) else Or.inr hws
    have hle_α₁ : ρ.real {w | w k < c k} ≤ ρ.real {w | w 0 ≤ α₁} :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by simp [measureReal_def]))
    have h0_eq : ρ.real {w : Fin (d + 1) → ℝ | w 0 ≤ α₁} = (ν 0).real (Set.Iic α₁) := by
      rw [← hρ.marginal_eq 0, map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic]; rfl
    linarith
  have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁_nn fun h0 ↦ hqm.not_ge (h0 ▸ hm_le_Iic)
  have hIic_eq_Iio : (ν 0).real (Set.Iic α₁) = (ν 0).real (Set.Iio α₁) := by
    rw [show Set.Iic α₁ = Set.Iio α₁ ∪ {α₁} by ext x; simp [le_iff_lt_or_eq],
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl α₁))
        (measurableSet_singleton α₁)]
    simp [measureReal_def, hno_atom α₁ hα₁_pos]
  let E₁ : Set (Fin (d + 1) → ℝ) := {u | u 0 < α₁}
  have hm_le_E₁ : m ≤ ρ.real E₁ := by
    have hE₁ : ρ.real E₁ = (ν 0).real (Set.Iio α₁) := by
      rw [← hρ.marginal_eq 0, map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iio]; rfl
    linarith
  let E₂' : Set (Fin (d + 1) → ℝ) := {z | α₁ ≤ z 0} ∩ ({z | z i₀ < c i₀} ∩ {z | c k ≤ z k})
  have hE₂'_meas : MeasurableSet E₂' :=
    (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
      ((isOpen_lt (continuous_apply i₀) continuous_const).measurableSet.inter
        (isClosed_le continuous_const (continuous_apply k)).measurableSet)
  have hE₂_sub : E₂ ⊆ E₂' ∪ (ρ.support)ᶜ := fun z hzE ↦ if hzs : z ∈ ρ.support then
    Or.inl ⟨csInf_le hZ_bdd ⟨z, ⟨hzE, hzs⟩, rfl⟩, hzE.1, hzE.2⟩ else Or.inr hzs
  have hE₂'_pos : 0 < ρ.real E₂' := ENNReal.toReal_pos (hk_pos.trans_le <|
    (measure_mono hE₂_sub).trans
      ((measure_union_le _ _).trans (by rw [Measure.measure_compl_support, add_zero]))).ne'
    (measure_ne_top ρ E₂')
  have hz₀_ge : α₁ ≤ z₀ 0 := csInf_le hZ_bdd ⟨z₀, ⟨hz₀E, hz₀supp⟩, rfl⟩
  have hunion_sub : E₁ ∪ E₂' ⊆ {u | u i₀ < c i₀} ∪ (ρ.support)ᶜ := by
    rintro u (hu1 | hu2)
    · exact if hus : u ∈ ρ.support then Or.inl
        ((hmono_head z₀ hz₀supp u hus ((Set.mem_ofPred.mp hu1).trans_le hz₀_ge) i₀).trans_lt
          hz₀E.1) else Or.inr hus
    · exact Or.inl hu2.2.1
  have hsum_le : ρ.real E₁ + ρ.real E₂' ≤ m := by
    have hi₀_eq : ρ.real {u : Fin (d + 1) → ℝ | u i₀ < c i₀} = m := by
      change ρ.real (Function.eval i₀ ⁻¹' Set.Iio (c i₀)) = m
      rw [← map_measureReal_apply (measurable_pi_apply i₀) measurableSet_Iio, hρ.marginal_eq i₀]
      exact hi₀.symm
    calc ρ.real E₁ + ρ.real E₂' = ρ.real (E₁ ∪ E₂') :=
          (measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
            (Set.mem_ofPred.mp h1).not_ge (Set.mem_ofPred.mp h2.1)) hE₂'_meas).symm
      _ ≤ ρ.real ({u | u i₀ < c i₀} ∪ (ρ.support)ᶜ) := measureReal_mono hunion_sub
      _ ≤ ρ.real {u | u i₀ < c i₀} + ρ.real (ρ.support)ᶜ := measureReal_union_le _ _
      _ = m := by simp [hi₀_eq, measureReal_def]
  linarith

private lemma comonotone_support_sComonotoneCoupling_univ_local {m : ℕ} (ν : Fin m → Measure ℝ) :
    ∀ x ∈ (sComonotoneCoupling Set.univ ν).support,
      ∀ y ∈ (sComonotoneCoupling Set.univ ν).support, ∀ i j : Fin m, x i < y i → x j ≤ y j := by
  intro x hx y hy i j hxy; by_contra hlt; push Not at hlt
  obtain ⟨a, hxa, hay⟩ := exists_between hxy; obtain ⟨b, hyb, hbx⟩ := exists_between hlt
  have hQ : Measurable (fun t (k : Fin m) ↦ (ν k).quantile t) :=
    Measurable.of_eval fun k ↦ Measure.measurable_quantile (ν k)
  have hex {W : Set (Fin m → ℝ)} (hW : IsOpen W) {z : Fin m → ℝ}
      (hz : z ∈ (sComonotoneCoupling Set.univ ν).support) (hzW : z ∈ W) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (fun k ↦ (ν k).quantile t) ∈ W := by
    have hpos := (Measure.mem_support_iff_forall z).mp hz W (hW.mem_nhds hzW)
    rw [sComonotoneCoupling_univ, Measure.map_apply hQ hW.measurableSet,
      Measure.restrict_apply (hW.measurableSet.preimage hQ)] at hpos
    by_contra hem; rw [not_exists] at hem
    have hem' : (fun t (k : Fin m) ↦ (ν k).quantile t) ⁻¹' W ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ⟨ht1, ht2⟩ ↦ hem t ⟨ht2, ht1⟩
    rw [hem', measure_empty] at hpos; exact hpos.ne rfl
  obtain ⟨t₁, ht₁, ht₁a, hbt₁⟩ := hex ((isOpen_lt (continuous_apply i) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply j))) hx ⟨hxa, hbx⟩
  obtain ⟨t₂, ht₂, hat₂, ht₂b⟩ := hex ((isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply j) continuous_const)) hy ⟨hay, hyb⟩
  rcases le_total t₁ t₂ with hle | hle
  · exact (hbt₁.trans_le ((ν j).monotoneOn_quantile ht₁ ht₂ hle)).not_gt ht₂b
  · exact (hat₂.trans_le ((ν i).monotoneOn_quantile ht₂ ht₁ hle)).not_gt ht₁a

private lemma restrict_Ioi_eq_of_map_coordSignFlip_eq {d : ℕ} (S_aug : Set (Fin (d + 1)))
    (h0 : (0 : Fin (d + 1)) ∈ S_aug) {π₁ π₂ : Measure (Fin (d + 1) → ℝ)}
    (heq : (π₁.map (coordSignFlip S_aug)).restrict {x | 0 < x 0} =
      (π₂.map (coordSignFlip S_aug)).restrict {x | 0 < x 0}) :
    π₁.restrict {x | 0 < x 0} = π₂.restrict {x | 0 < x 0} := by
  let A : Set (Fin (d + 1) → ℝ) := {x | 0 < x 0}
  have hA_meas : MeasurableSet A := (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have hpush (ρ : Measure (Fin (d + 1) → ℝ)) :
      ((ρ.map (coordSignFlip S_aug)).restrict A).map (coordSignFlip S_aug) = ρ.restrict A := by
    ext E hE; have hpreE := hE.preimage (measurable_coordSignFlip S_aug)
    rw [Measure.map_apply (measurable_coordSignFlip S_aug) hE, Measure.restrict_apply hpreE,
      Measure.map_apply (measurable_coordSignFlip S_aug) (hpreE.inter hA_meas),
      Measure.restrict_apply hE,
      show coordSignFlip S_aug ⁻¹' (coordSignFlip S_aug ⁻¹' E ∩ A) = E ∩ A from Set.ext fun z ↦ by
        simp [Set.mem_inter_iff, coordSignFlip_involutive S_aug z, coordSignFlip_of_mem h0, A]]
  rw [← hpush π₁, heq, hpush π₂]

private lemma support_mono_flipped_of_lt_head {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_smono : IsCoordStrictMonoWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π)
    {x y : Fin (d + 1) → ℝ} (hx : x ∈ (π.map (coordSignFlip (augPosSet S_pos))).support)
    (hy : y ∈ (π.map (coordSignFlip (augPosSet S_pos))).support) (hyx : y 0 < x 0)
    (i : Fin (d + 1)) : y i ≤ x i := by
  let S_aug := augPosSet S_pos
  have hx_orig : coordSignFlip S_aug x ∈ π.support := by
    have h1 := (mem_support_map_coordSignFlip S_aug π (coordSignFlip S_aug x)).mp
    rw [coordSignFlip_involutive S_aug x] at h1; exact h1 hx
  have hy_orig : coordSignFlip S_aug y ∈ π.support := by
    have h1 := (mem_support_map_coordSignFlip S_aug π (coordSignFlip S_aug y)).mp
    rw [coordSignFlip_involutive S_aug y] at h1; exact h1 hy
  have hyx_orig : coordSignFlip S_aug y 0 < coordSignFlip S_aug x 0 := by
    simpa [S_aug, zero_mem_augPosSet] using hyx
  refine Fin.cases hyx.le (fun j ↦ ?_) i
  have hcoord := support_coord_le_of_lt_head hα hf_comp hf_smono hsupp hopt
    hx_orig hy_orig hyx_orig j
  by_cases hj : j ∈ S_pos
  · simpa [S_aug, hj] using hcoord.1 hj
  · have hle := hcoord.2 hj
    rw [coordSignFlip_of_notMem (mt succ_mem_augPosSet_iff.mp hj),
      coordSignFlip_of_notMem (mt succ_mem_augPosSet_iff.mp hj)] at hle; linarith

/-- **Lemma 21(b) (active-region uniqueness on `{x | 0 < x 0}` when `spectralMeasure α` has no
positive atoms)**: if `α` is a bounded spectral function with `∀ c > 0, spectralMeasure α {c} = 0`,
`f` is `S_pos`-compatible and strictly `S_pos`-monotone in each coordinate on `box a b`, and each
`μ j` is supported on `[a j, b j]`, then any optimal `(d + 1)`-marginal transport plan `π` for
`x ↦ x 0 * f (Fin.tail x)` coincides on `{x | 0 < x 0}` with
`sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)`. -/
theorem restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_comp : IsCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π) :
    π.restrict {x | 0 < x 0} =
      (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
        {x | 0 < x 0} := by
  let μ_aug : Fin (d + 1) → Measure ℝ :=
    Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ
  have _ := isProbabilityMeasure_cons_spectralMeasure α μ
  let S_aug := augPosSet S_pos; let ν := flippedMarginalsLocal S_aug μ_aug
  have _ := isProbabilityMeasure_flippedMarginalsLocal S_aug μ_aug
  have hν0 : ν 0 = spectralMeasure α := by
    simp [ν, flippedMarginalsLocal, S_aug, zero_mem_augPosSet, μ_aug]
  refine restrict_Ioi_eq_of_map_coordSignFlip_eq S_aug (zero_mem_augPosSet S_pos) ?_
  rw [show (sComonotoneCoupling S_aug μ_aug).map (coordSignFlip S_aug) =
      sComonotoneCoupling Set.univ ν from by
    rw [map_coordSignFlip_sComonotoneCoupling S_aug μ_aug]; rfl]
  have hcouple_f :=
    (isOptimalMultiPlan_iff.mp (isOptimalMultiPlan_map_coordSignFlipLocal S_aug hopt)).1
  have hcouple_com := isMultiCoupling_sComonotoneCoupling Set.univ ν
  refine ext_restrict_Ioi_of_Iio hcouple_f hcouple_com fun c ↦ ?_
  have _ := hcouple_f.isProbabilityMeasure 0
  have hν_neg : ν 0 (Set.Iio 0) = 0 := by rw [hν0]; exact spectralMeasure_Iio_zero_eq_zero hα
  have hν_atom : ∀ r > 0, ν 0 {r} = 0 := fun r hr ↦ by rw [hν0]; exact hno_atom r hr
  have hr1 := measureReal_Ioi_inter_Iio_of_lt_head hν_neg hν_atom hcouple_f
    (fun _ hx _ hy hyx i ↦
      support_mono_flipped_of_lt_head hα hf_comp hf_smono hsupp hopt hx hy hyx i) c
  have hr2 := measureReal_Ioi_inter_Iio_of_lt_head hν_neg hν_atom hcouple_com
    (fun x hx y hy hyx i ↦
      comonotone_support_sComonotoneCoupling_univ_local ν y hy x hx 0 i hyx) c
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hr1.trans hr2.symm)

/-- **Lemma 21(b) (active-box uniqueness on `(0, α 1] × ∏_j [a j, b j]`)**: under the hypotheses of
Lemma 21(b) with `∀ c > 0, spectralMeasure α {c} = 0`, any optimal `(d + 1)`-marginal transport
plan `π` coincides with `sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)` on
the active product box `(0, α 1] × [a 0, b 0] × ⋯ × [a (d - 1), b (d - 1)]`. -/
theorem restrict_activeBox_eq_of_isOptimalMultiPlan_effectiveSurplus {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_comp : IsCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π) :
    π.restrict (Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j)))) =
      (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
        (Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j)))) := by
  have hsub : Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j))) ⊆
      {x : Fin (d + 1) → ℝ | 0 < x 0} := fun x hx ↦ by simpa using (hx 0 (Set.mem_univ 0)).1
  rw [← Measure.restrict_restrict_of_subset hsub,
    restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus hα hno_atom hf_comp hf_smono hsupp hopt,
    Measure.restrict_restrict_of_subset hsub]

private lemma measureReal_Ioi_inter_Iio_of_active_comonotone {d : ℕ}
    {ν : Fin (d + 1) → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν0_neg : ν 0 (Set.Iio 0) = 0) {ρ : Measure (Fin (d + 1) → ℝ)}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ ν)
    (hmono_zero : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, y 0 ≤ 0 → 0 < x 0 →
      ∀ i : Fin (d + 1), y i ≤ x i)
    (hmono_active : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, 0 < x 0 → 0 < y 0 →
      ∀ i j : Fin (d + 1), x i < y i → x j ≤ y j) (c : Fin (d + 1) → ℝ) :
    ρ.real {x | 0 < x 0 ∧ ∀ i, x i < c i} =
      max ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))) -
        (ν 0).real (Set.Iic 0)) 0 := by
  classical
  have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure 0
  refine measureReal_Ioi_inter_Iio_eq_of_le_B hρ hmono_zero c fun hqm ↦ ?_
  let m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (ν i).real (Set.Iio (c i))
  by_contra hBm; push Not at hBm
  choose f_idx hf_pos using fun i ↦
    exists_viol_of_lt_inf_Iio hρ i (hBm.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
  choose p hp_mem hp_supp using fun i ↦ Measure.nonempty_inter_support_of_pos (hf_pos i)
  have hp_pos : ∀ i : Fin (d + 1), 0 < p i 0 := fun i ↦
    lt_of_le_of_ne (support_head_nonneg_of_Iio_zero hν0_neg hρ (hp_supp i)) fun h0 ↦ by
      have hmk : m ≤ ρ.real {w | w (f_idx i) < c (f_idx i)} := by
        have h1 : m ≤ (ν (f_idx i)).real (Set.Iio (c (f_idx i))) :=
          Finset.inf'_le _ (Finset.mem_univ _)
        rwa [← hρ.marginal_eq (f_idx i),
          map_measureReal_apply (measurable_pi_apply _) measurableSet_Iio] at h1
      have hsub : {w : Fin (d + 1) → ℝ | w (f_idx i) < c (f_idx i)} ⊆
          {w | w 0 ≤ 0} ∪ (ρ.support)ᶜ := fun w hw ↦
        if hws : w ∈ ρ.support then
          Or.inl (le_of_not_gt fun hw0 ↦ (hw.trans_le (hp_mem i).2).not_ge
            (hmono_zero w hws (p i) (hp_supp i) h0.symm.le hw0 (f_idx i)))
        else Or.inr hws
      have hle_q : ρ.real {w | w (f_idx i) < c (f_idx i)} ≤ (ν 0).real (Set.Iic 0) :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans <| by
          rw [show ρ.real (ρ.support)ᶜ = 0 by simp [measureReal_def], add_zero,
            ← hρ.marginal_eq 0, map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic]
          rfl)
      linarith
  have htot : ∀ i j : Fin (d + 1), p i ≤ p j ∨ p j ≤ p i := fun i j ↦
    if hij : p i ≤ p j then Or.inl hij else by
      rw [Pi.le_def, not_forall] at hij; obtain ⟨k, hk⟩ := hij
      exact Or.inr fun l ↦ hmono_active (p j) (hp_supp j) (p i) (hp_supp i) (hp_pos j) (hp_pos i)
        k l (lt_of_not_ge hk)
  have hmin : ∀ (F : Finset (Fin (d + 1))), F.Nonempty → ∃ i₀ ∈ F, ∀ k ∈ F, p i₀ ≤ p k := by
    intro F hF; induction hF using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun _ hk ↦
        (Finset.mem_singleton.mp hk) ▸ le_rfl⟩
    | cons a F _ _ ih =>
      obtain ⟨b, hb, hble⟩ := ih; rcases htot a b with hab | hba
      · exact ⟨a, Finset.mem_cons_self a F, fun k hk ↦ (Finset.mem_cons.mp hk).elim
          (fun heq ↦ heq ▸ le_rfl) (fun hkF ↦ hab.trans (hble k hkF))⟩
      · exact ⟨b, Finset.mem_cons_of_mem hb, fun k hk ↦ (Finset.mem_cons.mp hk).elim
          (fun heq ↦ heq ▸ hba) (hble k)⟩
  obtain ⟨i₀, _, hi₀⟩ := hmin Finset.univ Finset.univ_nonempty
  exact lt_irrefl _ (((hp_mem i₀).2.trans
    (hi₀ (f_idx i₀) (Finset.mem_univ _) (f_idx i₀))).trans_lt (hp_mem (f_idx i₀)).1)

/-- **Unconditional active-region uniqueness under strict compatibility**: if `α` is any bounded
spectral function (even with positive atoms in `spectralMeasure α`, such as `α = 1` or Expected
Shortfall), `f` is *strictly* `S_pos`-compatible and strictly `S_pos`-monotone in each coordinate
on `box a b`, and each `μ j` is supported on `[a j, b j]`, then any optimal `(d + 1)`-marginal
transport plan `π` coincides on `{x | 0 < x 0}` with
`sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)`. -/
theorem restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_scomp : IsStrictlyCompatibleWrt a b S_pos f)
    (hf_smono : IsCoordStrictMonoWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π) :
    π.restrict {x | 0 < x 0} =
      (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
        {x | 0 < x 0} := by
  have hf_comp : IsCompatibleWrt a b S_pos f := isCompatibleWrt_iff.mpr
    ⟨(isStrictlyCompatibleWrt_iff.mp hf_scomp).1, fun i j hij x hx ↦
      ⟨fun h ↦ ((isStrictlyCompatibleWrt_iff.mp hf_scomp).2 i j hij x hx).1 h |>.le,
       fun h ↦ ((isStrictlyCompatibleWrt_iff.mp hf_scomp).2 i j hij x hx).2 h |>.le⟩⟩
  let μ_aug : Fin (d + 1) → Measure ℝ :=
    Fin.cons (α := fun _ : Fin (d + 1) ↦ Measure ℝ) (spectralMeasure α) μ
  have _ := isProbabilityMeasure_cons_spectralMeasure α μ
  let S_aug := augPosSet S_pos; let ν := flippedMarginalsLocal S_aug μ_aug
  have hprob_f := isProbabilityMeasure_flippedMarginalsLocal S_aug μ_aug
  have hsupp_f := supp_flippedLocal S_aug (supp_aug_cons hα hsupp)
  have hν0 : ν 0 = spectralMeasure α := by
    simp [ν, flippedMarginalsLocal, S_aug, zero_mem_augPosSet, μ_aug]
  refine restrict_Ioi_eq_of_map_coordSignFlip_eq S_aug (zero_mem_augPosSet S_pos) ?_
  rw [show (sComonotoneCoupling S_aug μ_aug).map (coordSignFlip S_aug) =
      sComonotoneCoupling Set.univ ν from by
    rw [map_coordSignFlip_sComonotoneCoupling S_aug μ_aug]; rfl]
  have hopt_f := isOptimalMultiPlan_map_coordSignFlipLocal S_aug hopt
  have hcouple_f := (isOptimalMultiPlan_iff.mp hopt_f).1
  have hcouple_com := isMultiCoupling_sComonotoneCoupling Set.univ ν
  let g : (Fin d → ℝ) → ℝ := f ∘ coordSignFlip S_pos
  have hg_ssm := isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp.mp hf_scomp
  have ha_eq := flippedLower_augPosSet S_pos (α 0) (α 1) a b
  have hb_eq := flippedUpper_augPosSet S_pos (α 0) (α 1) a b
  let s' : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ z 0 * g (Fin.tail z)
  have hs'_eq : ((fun z : Fin (d + 1) → ℝ ↦ z 0 * f (Fin.tail z)) ∘ coordSignFlip S_aug) = s' := by
    ext z; change coordSignFlip S_aug z 0 * f (Fin.tail (coordSignFlip S_aug z)) = _
    rw [coordSignFlip_of_mem (zero_mem_augPosSet S_pos), finTail_coordSignFlip_augPosSet]; rfl
  have hc2_s' : IsC2OnBox (flippedLower S_aug (Fin.cons (α 0) a) (Fin.cons (α 1) b))
      (flippedUpper S_aug (Fin.cons (α 0) a) (Fin.cons (α 1) b)) s' := by
    rw [ha_eq, hb_eq]; exact isC2OnBox_mul_tail (isStrictlySupermodularOn_iff.mp hg_ssm).1
  have hbox_f := @support_subset_box_local (d + 1) _ _ _ hprob_f hsupp_f _ hcouple_f
  have hmono_act : ∀ x ∈ (π.map (coordSignFlip S_aug)).support,
      ∀ y ∈ (π.map (coordSignFlip S_aug)).support, 0 < x 0 → 0 < y 0 →
      ∀ i j : Fin (d + 1), x i < y i → x j ≤ y j := fun x hx y hy hx0 _ i j hij ↦ by
    rcases lt_trichotomy (x 0) (y 0) with hlt0 | heq0 | hgt0
    · exact support_mono_flipped_of_lt_head hα hf_comp hf_smono hsupp hopt hy hx hlt0 j
    · by_contra hji; push Not at hji
      have hi0 : i ≠ 0 := fun h ↦ by subst h; exact hij.ne heq0
      have hj0 : j ≠ 0 := fun h ↦ by subst h; exact hji.ne heq0.symm
      obtain ⟨k₁, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; obtain ⟨k₂, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      have hg_lt := hg_ssm.lattice_strict_ineq (finTail_mem_box (ha_eq ▸ hb_eq ▸ hbox_f hx))
        (finTail_mem_box (ha_eq ▸ hb_eq ▸ hbox_f hy)) hij hji
      have hlat := @IsOptimalMultiPlan.lattice_ineq_support (d + 1) _ _ _ s' hc2_s' _ hprob_f
        hsupp_f _ (hs'_eq ▸ hopt_f) x y hx hy
      have hmul_lt := mul_lt_mul_of_pos_left hg_lt hx0
      dsimp [s'] at hlat; rw [← heq0, min_self, max_self] at hlat
      change x 0 * g (Fin.tail x ⊓ Fin.tail y) + x 0 * g (Fin.tail x ⊔ Fin.tail y) ≤
        x 0 * g (Fin.tail x) + x 0 * g (Fin.tail y) at hlat; linarith
    · exact False.elim (hij.not_ge
        (support_mono_flipped_of_lt_head hα hf_comp hf_smono hsupp hopt hx hy hgt0 i))
  refine @ext_restrict_Ioi_of_Iio d ν hprob_f _ _ hcouple_f hcouple_com fun c ↦ ?_
  have _ := hcouple_f.isProbabilityMeasure 0
  have hν_neg : ν 0 (Set.Iio 0) = 0 := by rw [hν0]; exact spectralMeasure_Iio_zero_eq_zero hα
  have hr1 := @measureReal_Ioi_inter_Iio_of_active_comonotone d ν hprob_f hν_neg _ hcouple_f
    (fun _ hx _ hy hy0 hx0 i ↦
      support_mono_flipped_of_lt_head hα hf_comp hf_smono hsupp hopt hx hy (hy0.trans_lt hx0) i)
    hmono_act c
  have hr2 := @measureReal_Ioi_inter_Iio_of_active_comonotone d ν hprob_f hν_neg _ hcouple_com
    (fun x hx y hy hy0 hx0 i ↦
      comonotone_support_sComonotoneCoupling_univ_local ν y hy x hx 0 i (hy0.trans_lt hx0))
    (fun x hx y hy _ _ i j hij ↦
      comonotone_support_sComonotoneCoupling_univ_local ν x hx y hy i j hij) c
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (hr1.trans hr2.symm)

/-- **Unconditional active-box uniqueness under strict compatibility**: companion to
`restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict` on
`(0, α 1] × ∏_j [a j, b j]`. -/
theorem restrict_activeBox_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_scomp : IsStrictlyCompatibleWrt a b S_pos f)
    (hf_smono : IsCoordStrictMonoWrt a b S_pos f) {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {π : Measure (Fin (d + 1) → ℝ)}
    (hopt : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π) :
    π.restrict (Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j)))) =
      (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
        (Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j)))) := by
  have hsub : Set.univ.pi (Fin.cons (Set.Ioc 0 (α 1)) (fun j ↦ Set.Icc (a j) (b j))) ⊆
      {x : Fin (d + 1) → ℝ | 0 < x 0} := fun x hx ↦ by simpa using (hx 0 (Set.mem_univ 0)).1
  rw [← Measure.restrict_restrict_of_subset hsub,
    restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict hα hf_scomp hf_smono hsupp
      hopt, Measure.restrict_restrict_of_subset hsub]

/-! ### 4. Counterexample: Positive spectral atom destroys active uniqueness -/

/-- **Counterexample when `spectralMeasure α` has a positive atom**: for `α = fun _ ↦ 1`, `d = 2`,
`f x = x 0 + x 1` on `[0, 1]^2`, and uniform marginals on `(0, 1)`, `α` is a normalized bounded
spectrum with `spectralMeasure α = Measure.dirac 1`, `f` is `Set.univ`-compatible and strictly
increasing in each coordinate, yet both the comonotone plan and the independent product plan are
optimal `(d + 1)`-marginal plans that disagree on `{x | 0 < x 0}` and `(0, 1] × [0, 1]^2`, and
their tail marginals are distinct optimal `d`-marginal risk couplings. -/
theorem counterexample_positive_atom_nonunique_plan :
    let α : ℝ → ℝ := fun _ ↦ 1
    let a : Fin 2 → ℝ := fun _ ↦ 0; let b : Fin 2 → ℝ := fun _ ↦ 1
    let f : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    let μ : Fin 2 → Measure ℝ := fun _ ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μ_aug : Fin 3 → Measure ℝ := Fin.cons (spectralMeasure α) μ
    let s : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 * f (Fin.tail x)
    let π_com : Measure (Fin 3 → ℝ) := sComonotoneCoupling (augPosSet Set.univ) μ_aug
    let π_ind : Measure (Fin 3 → ℝ) := Measure.pi μ_aug
    let R : Set (Fin 3 → ℝ) :=
      Set.univ.pi (Fin.cons (Set.Ioc (0 : ℝ) 1) (fun _ ↦ Set.Icc (0 : ℝ) 1))
    IsNormalizedBoundedSpectrum α ∧ IsCompatibleWrt a b Set.univ f ∧
      IsCoordStrictMonoWrt a b Set.univ f ∧ (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      spectralMeasure α = Measure.dirac 1 ∧ spectralMeasure α {0} = 0 ∧
      IsOptimalMultiPlan μ_aug s π_com ∧ IsOptimalMultiPlan μ_aug s π_ind ∧
      π_com.restrict R ≠ π_ind.restrict R ∧
      π_com.restrict {x | 0 < x 0} ≠ π_ind.restrict {x | 0 < x 0} ∧
      IsOptimalRiskCoupling α f μ (sComonotoneCoupling Set.univ μ) ∧
      IsOptimalRiskCoupling α f μ (Measure.pi μ) ∧
      sComonotoneCoupling Set.univ μ ≠ Measure.pi μ := by
  intro α a b f μ μ_aug s π_com π_ind R
  have hα_bdd : IsBoundedSpectralFunction α :=
    isBoundedSpectralFunction_iff.mpr ⟨fun _ _ ↦ zero_le_one, monotoneOn_const⟩
  have hα_norm : IsNormalizedBoundedSpectrum α :=
    isNormalizedBoundedSpectrum_iff.mpr ⟨hα_bdd, by simp [α, Measure.real, Real.volume_Ioo]⟩
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hf_sm : IsSupermodularOn a b f := isSupermodularOn_iff.mpr
    ⟨isC2OnBox_iff.mpr fun _ _ ↦ hf_c2.contDiffAt, fun i j _ x _ ↦ by
      let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
      have hpd : partialDeriv j f = Function.const _ (L (Pi.single j 1)) := funext fun y ↦ by
        rw [partialDeriv_apply]; exact congrArg (· (Pi.single j 1)) (L.hasFDerivAt (x := y)).fderiv
      rw [mixedPartial_apply, hpd, fderiv_const]; simp⟩
  have hf_comp : IsCompatibleWrt a b Set.univ f := hf_sm.isCompatibleWrt_univ
  have hf_smono : IsCoordStrictMonoWrt a b Set.univ f := isCoordStrictMonoWrt_iff.mpr fun i ↦
    ⟨fun _ x _ y _ hother hlt ↦ by
      fin_cases i
      · have := hother 1 (by decide); change x 0 < y 0 at hlt; dsimp [f]; linarith
      · have := hother 0 (by decide); change x 1 < y 1 at hlt; dsimp [f]; linarith,
    fun hni ↦ absurd (Set.mem_univ i) hni⟩
  have hprob_μ : ∀ j, IsProbabilityMeasure (μ j) := fun _ ↦ ⟨by simp [μ]⟩
  have hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1 := fun _ ↦ by
    simp only [μ, a, b, Measure.restrict_apply measurableSet_Icc]
    rw [Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo]; simp
  have hspec : spectralMeasure α = Measure.dirac 1 := by
    ext E hE; rw [spectralMeasure_def, Measure.map_apply measurable_const hE,
      Measure.restrict_apply (hE.preimage measurable_const), Measure.dirac_apply' _ hE]
    by_cases h1 : (1 : ℝ) ∈ E
    · rw [Set.inter_eq_right.mpr fun _ _ ↦ h1, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        Set.indicator_of_mem h1, Pi.one_apply]
    · have hem : (fun _ : ℝ ↦ (1 : ℝ)) ⁻¹' E ∩ Set.Ioo 0 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ h1 h.1
      rw [hem, measure_empty, Set.indicator_of_notMem h1]
  have hspec0 : spectralMeasure α {0} = 0 := by
    rw [hspec, Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
  have hf_mono : IsCoordMonotoneWrt a b Set.univ f := isCoordMonotoneWrt_iff.mpr fun i ↦
    ⟨fun _ x hx y hy hother hle ↦ (eq_or_lt_of_le hle).elim
      (fun heq ↦ by
        rw [show x = y from funext fun k ↦ if hk : k = i then hk ▸ heq else hother k hk])
      (fun hlt ↦
        ((isCoordStrictMonoWrt_iff.mp hf_smono i).1 (Set.mem_univ i) x hx y hy hother hlt).le),
    fun hni ↦ absurd (Set.mem_univ i) hni⟩
  have hopt_com : IsOptimalMultiPlan μ_aug s π_com :=
    @isOptimalMultiPlan_sComonotoneCoupling_effectiveSurplus 2 α hα_bdd a b Set.univ f
      hf_comp hf_mono μ hprob_μ hsupp
  have hprob_aug := @isProbabilityMeasure_cons_spectralMeasure 2 α μ hprob_μ
  have hmean : ∫ t, t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) = 1 / 2 := by
    let lam := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have _ : IsProbabilityMeasure lam := hprob_μ 0
    have hid : Integrable id lam := Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    have hmp := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [show (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 from Set.ext fun _ ↦
      ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩] at hmp
    have hsymm : ∫ t, t ∂lam = ∫ t, (1 - t) ∂lam := by
      calc ∫ t, t ∂lam = ∫ t, id t ∂(lam.map (fun t : ℝ ↦ 1 - t)) := by rw [hmp.map_eq]; rfl
        _ = ∫ t, (1 - t) ∂lam :=
          integral_map (measurable_const.sub measurable_id).aemeasurable aestronglyMeasurable_id
    have hsub : ∫ t, (1 - t) ∂lam = 1 - ∫ t, t ∂lam := by
      calc ∫ t, (1 - t) ∂lam = (∫ _, (1 : ℝ) ∂lam) - ∫ t, id t ∂lam :=
            integral_sub (integrable_const 1) hid
        _ = 1 - ∫ t, t ∂lam := by rw [integral_const, probReal_univ, one_smul]; rfl
    change ∫ t, t ∂lam = 1 / 2; linarith
  have hcoord_int {m : ℕ} {ρ : Measure (Fin m → ℝ)} (k : Fin m)
      (hmk : ρ.map (fun z : Fin m → ℝ ↦ z k) = volume.restrict (Set.Ioo (0 : ℝ) 1)) :
      Integrable (fun z : Fin m → ℝ ↦ z k) ρ ∧ ∫ z, z k ∂ρ = 1 / 2 := by
    have hmp : Measurable (fun z : Fin m → ℝ ↦ z k) := measurable_pi_apply k
    have hid : Integrable id (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    refine ⟨(integrable_map_measure aestronglyMeasurable_id hmp.aemeasurable).mp (hmk.symm ▸ hid),
      ?_⟩
    have him := integral_map hmp.aemeasurable aestronglyMeasurable_id (μ := ρ)
    change ∫ t, t ∂(ρ.map (fun z : Fin m → ℝ ↦ z k)) = ∫ z, z k ∂ρ at him
    rw [← him, hmk]; exact hmean
  have hint_all (ρ : Measure (Fin 3 → ℝ)) (hρ : TauCeti.Measure.IsMultiCoupling ρ μ_aug) :
      Integrable s ρ ∧ ∫ x, s x ∂ρ = 1 := by
    have _ := @TauCeti.Measure.IsMultiCoupling.isProbabilityMeasure _ _ _ _ _ hρ 0 (hprob_aug 0)
    have hon : IntegrableOn s (box (Fin.cons (α 0) a) (Fin.cons (α 1) b)) ρ :=
      ((continuous_apply 0).mul ((continuous_apply 1).add (continuous_apply 2))).continuousOn
        |>.integrableOn_compact (isCompact_box_local _ _)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (@ae_mem_box_local 3 _ _ μ_aug hprob_aug (supp_aug_cons hα_bdd hsupp) ρ hρ)] at hon
    have hae_x0 : ∀ᵐ x ∂ρ, x 0 = 1 := by
      rw [ae_iff, show ({x : Fin 3 → ℝ | ¬x 0 = 1} : Set _) = Function.eval 0 ⁻¹' ({1} : Set ℝ)ᶜ
          from rfl, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 1).compl,
        (hρ.marginal_eq 0).trans hspec, Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
      simp
    have h0 := hcoord_int (0 : Fin 2).succ ((hρ.marginal_eq 1).trans (Fin.cons_succ _ _ 0))
    have h1 := hcoord_int (1 : Fin 2).succ ((hρ.marginal_eq 2).trans (Fin.cons_succ _ _ 1))
    have hae_s : s =ᵐ[ρ] fun x : Fin 3 → ℝ ↦ x (Fin.succ 0) + x (Fin.succ 1) :=
      hae_x0.mono fun x hx0 ↦ by dsimp [s, f]; rw [hx0, one_mul]; rfl
    refine ⟨hon, ?_⟩; rw [integral_congr_ae hae_s, integral_add h0.1 h1.1, h0.2, h1.2]; norm_num
  have hcouple_ind := @TauCeti.Measure.isMultiCoupling_pi (Fin 3) (fun _ ↦ ℝ) _ _ μ_aug hprob_aug
  have hopt_ind : IsOptimalMultiPlan μ_aug s π_ind :=
    isOptimalMultiPlan_iff.mpr ⟨hcouple_ind, (hint_all π_ind hcouple_ind).1,
      fun ρ hρ _ ↦ by rw [(hint_all ρ hρ).2, (hint_all π_ind hcouple_ind).2]⟩
  have hf_meas : Measurable f := hf_c2.continuous.measurable
  have hsr_const (γ' : Measure (Fin 2 → ℝ)) (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ) :
      Integrable f γ' ∧ ProbabilityTheory.spectralRiskMeasure α (γ'.map f) = 1 := by
    have _ := @TauCeti.Measure.IsMultiCoupling.isProbabilityMeasure _ _ _ _ _ hγ' 0 (hprob_μ 0)
    have hon : IntegrableOn f (box a b) γ' :=
      hf_c2.continuous.continuousOn.integrableOn_compact (isCompact_box_local a b)
    rw [IntegrableOn,
      Measure.restrict_eq_self_of_ae_mem (@ae_mem_box_local 2 a b μ hprob_μ hsupp γ' hγ')] at hon
    have _ : IsProbabilityMeasure (γ'.map f) :=
      ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    have h0 := hcoord_int 0 (hγ'.marginal_eq 0); have h1 := hcoord_int 1 (hγ'.marginal_eq 1)
    refine ⟨hon, ?_⟩
    rw [ProbabilityTheory.spectralRiskMeasure_apply]
    simp only [α, one_mul, Measure.setIntegral_quantile_eq_integral]
    have him := integral_map hf_meas.aemeasurable aestronglyMeasurable_id (μ := γ')
    change ∫ t, t ∂(γ'.map f) = ∫ y, f y ∂γ' at him
    rw [him]; change ∫ y, y 0 + y 1 ∂γ' = 1; rw [integral_add h0.1 h1.1, h0.2, h1.2]; norm_num
  have hopt_risk_all (γ' : Measure (Fin 2 → ℝ)) (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ) :
      IsOptimalRiskCoupling α f μ γ' :=
    isOptimalRiskCoupling_iff.mpr ⟨hγ', (hsr_const γ' hγ').1,
      fun ρ hρ _ ↦ by rw [(hsr_const ρ hρ).2, (hsr_const γ' hγ').2]⟩
  let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Iic (1 / 2 : ℝ)
  have hμ_half : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Iic (1 / 2 : ℝ)) =
      ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (1 / 2 : ℝ) ∩ Set.Ioo 0 1 = Set.Ioc 0 (1 / 2) from Set.ext fun _ ↦
        ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩,
      Real.volume_Ioc, sub_zero]
  have hcdf_half (j : Fin 2) : cdf (μ j) (1 / 2 : ℝ) = 1 / 2 := by
    have _ := hprob_μ j; rw [cdf_eq_real, measureReal_def]; dsimp only [μ]
    rw [hμ_half, ENNReal.toReal_ofReal (by norm_num)]
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hγ_ind_Q : (Measure.pi μ) Q = ENNReal.ofReal (1 / 4) := by
    rw [Measure.pi_pi, Fin.prod_univ_two]; dsimp only [μ]
    rw [hμ_half, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hγ_com_Q : (sComonotoneCoupling Set.univ μ) Q = ENNReal.ofReal (1 / 2) := by
    rw [sComonotoneCoupling_univ,
      Measure.map_apply (Measurable.of_eval fun j ↦ Measure.measurable_quantile (μ j)) hQ_meas,
      Measure.restrict_apply (hQ_meas.preimage
        (Measurable.of_eval fun j ↦ Measure.measurable_quantile (μ j)))]
    have hpre : (fun t j ↦ (μ j).quantile t) ⁻¹' Q ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (1 / 2) := by
      ext t; simp only [Q, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic,
        Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hq, ht0, ht1⟩ ↦ ⟨ht0, by have _ := hprob_μ 0; exact (hcdf_half 0) ▸
          (Measure.quantile_le_iff (μ 0) ht0 ht1).mp (hq 0)⟩,
        fun ⟨ht0, ht_half⟩ ↦ ⟨fun j ↦ by
          have _ := hprob_μ j
          exact (Measure.quantile_le_iff (μ j) ht0 (by linarith)).mpr
            (by rw [hcdf_half j]; exact ht_half), ht0, by linarith⟩⟩
    rw [hpre, Real.volume_Ioc, sub_zero]
  have hγ_ne : sComonotoneCoupling Set.univ μ ≠ Measure.pi μ := fun heq ↦ by
    have hval := congrArg (· Q) heq
    rw [hγ_com_Q, hγ_ind_Q, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hval
    norm_num at hval
  have hbox_sub_R : box (Fin.cons (α 0) a) (Fin.cons (α 1) b) ⊆ R := fun x hx i _ ↦
    Fin.cases (by have h0 := mem_box_iff.mp hx 0; simp only [Fin.cons_zero, α] at h0 ⊢
                  exact ⟨by linarith [h0.1], h0.2⟩)
      (fun j ↦ by simpa using mem_box_iff.mp hx j.succ) i
  have hrest_eq {ρ : Measure (Fin 3 → ℝ)} (hρ : TauCeti.Measure.IsMultiCoupling ρ μ_aug) :
      ρ.restrict R = ρ ∧ ρ.restrict {x | 0 < x 0} = ρ := by
    have hae := @ae_mem_box_local 3 _ _ μ_aug hprob_aug (supp_aug_cons hα_bdd hsupp) ρ hρ
    exact ⟨Measure.restrict_eq_self_of_ae_mem (hae.mono fun _ hx ↦ hbox_sub_R hx),
      Measure.restrict_eq_self_of_ae_mem (hae.mono fun _ hx ↦ (hbox_sub_R hx 0 (Set.mem_univ 0)).1)⟩
  have hπ_ne : π_com ≠ π_ind := fun heq ↦ by
    let S₃ : Fin 3 → Set ℝ :=
      Fin.cons (α := fun _ : Fin 3 ↦ Set ℝ) Set.univ (fun _ ↦ Set.Iic (1 / 2 : ℝ))
    let E₃ : Set (Fin 3 → ℝ) := Set.univ.pi S₃
    have hind_E₃ : π_ind E₃ = ENNReal.ofReal (1 / 4) := by
      dsimp [π_ind, E₃]; rw [Measure.pi_pi, Fin.prod_univ_three]
      have h0 : μ_aug 0 (S₃ 0) = 1 := by have _ := hprob_aug 0; exact measure_univ
      rw [h0, show μ_aug 1 (S₃ 1) = ENNReal.ofReal (1 / 2) from hμ_half,
        show μ_aug 2 (S₃ 2) = ENNReal.ofReal (1 / 2) from hμ_half, one_mul,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hcom_E₃ : π_com E₃ = ENNReal.ofReal (1 / 2) := by
      have htail_m : Measurable (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
      have hg_m : Measurable (fun t i ↦ comonotoneCoord (augPosSet Set.univ) μ_aug i t) :=
        Measurable.of_eval fun i ↦ measurable_comonotoneCoord _ _ i
      have hcomp : ((Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) ∘
          fun t i ↦ comonotoneCoord (augPosSet Set.univ) μ_aug i t) =
          fun t j ↦ comonotoneCoord Set.univ μ j t := funext fun t ↦ funext fun j ↦ by
        change comonotoneCoord (augPosSet Set.univ) μ_aug j.succ t = comonotoneCoord Set.univ μ j t
        rw [comonotoneCoord_of_mem (succ_mem_augPosSet_iff.mpr (Set.mem_univ j)),
          comonotoneCoord_of_mem (Set.mem_univ j)]; rfl
      have hmap_tail : π_com.map Fin.tail = sComonotoneCoupling Set.univ μ := by
        dsimp [π_com]
        rw [sComonotoneCoupling_def, sComonotoneCoupling_def, Measure.map_map htail_m hg_m, hcomp]
      rw [← hγ_com_Q, ← hmap_tail, Measure.map_apply htail_m hQ_meas,
        show (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) ⁻¹' Q = E₃ from Set.ext fun x ↦ by
          simp only [Set.mem_preimage, Q, E₃, S₃, Set.mem_univ_pi]
          exact ⟨fun h i ↦ Fin.cases (Set.mem_univ _) (fun j ↦ h j) i, fun h j ↦ h j.succ⟩]
    have hval := congrArg (· E₃) heq
    rw [hcom_E₃, hind_E₃, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hval
    norm_num at hval
  have hcouple_com := (isOptimalMultiPlan_iff.mp hopt_com).1
  exact ⟨hα_norm, hf_comp, hf_smono, hsupp, hspec, hspec0, hopt_com, hopt_ind,
    by rw [(hrest_eq hcouple_com).1, (hrest_eq hcouple_ind).1]; exact hπ_ne,
    by rw [(hrest_eq hcouple_com).2, (hrest_eq hcouple_ind).2]; exact hπ_ne,
    hopt_risk_all _ (@isMultiCoupling_sComonotoneCoupling 2 Set.univ μ hprob_μ),
    hopt_risk_all _ (@TauCeti.Measure.isMultiCoupling_pi (Fin 2) (fun _ ↦ ℝ) _ _ μ hprob_μ),
    hγ_ne⟩

end Papers.arxiv_2211_07694
