module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.DenyCompletenessCapacity

/-!
# Inner Riesz Capacity and Nearly-Everywhere Predicates

This module establishes the theory of inner $\alpha$-Riesz capacity $c_\alpha(A)$ on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) in Lean with standard axioms:
1. **Basic capacity properties and compact inner-regularity**: monotonicity, positivity and zero
   characterizations, finiteness on bounded sets, positivity on nonempty open balls, inner compact
   exhaustion $c_\alpha(A) = \sup_{K \subseteq A\text{ compact}} c_\alpha(K)$, and negligible sets.
2. **Strengthened countable Borel subadditivity and nearly-everywhere predicates**:
   $c_\alpha(\bigcup_{j} (A \cap B_j)) \le \sum_{j} c_\alpha(A \cap B_j)$ for arbitrary $A$ and
   Borel $B_j$, and the `NearlyEverywhereOn` (`n.e.`) predicate API.

## Main declarations
* `Papers.arxiv_2202_12418.innerRieszCapacity`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_eq_zero_iff`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_eq_iSup_isCompact`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_iUnion_inter_borel_le_tsum`,
  `Papers.arxiv_2202_12418.NearlyEverywhereOn`,
  `Papers.arxiv_2202_12418.ae_of_nearlyEverywhereOn`

## Source correspondence
* Section 2, `\label{sec-prel'}`: `innerRieszCapacity`, `innerRieszCapacity_eq_zero_iff`,
  `innerRieszCapacity_eq_zero_iff_forall_compact`, `measure_eq_zero_of_innerRieszCapacity_eq_zero`,
  `NearlyEverywhereOn`, `ae_of_nearlyEverywhereOn`
* Section 3, Lemma `\label{str}`: `innerRieszCapacity_iUnion_inter_borel_le_tsum`,
  `innerRieszCapacity_iUnion_inter_borel_eq_zero`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-- **Inner $\alpha$-Riesz capacity** $c_\alpha(A)$ of an arbitrary subset
$A \subseteq \mathbb{R}^n$, defined as
$\sup \{\kappa_\alpha(\mu, \mu)^{-1} : \mu \in \mathcal{E}^+_A, \mu(\mathbb{R}^n) = 1\}$
with $0^{-1} = \infty$ and $\infty^{-1} = 0$. -/
def innerRieszCapacity (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsFiniteRieszEnergy n α μ)
    (_ : IsConcentratedOn μ A) (_ : μ univ = 1), (rieszEnergy n α μ)⁻¹

theorem innerRieszCapacity_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α A =
      ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsFiniteRieszEnergy n α μ)
        (_ : IsConcentratedOn μ A) (_ : μ univ = 1), (rieszEnergy n α μ)⁻¹ := rfl

theorem innerRieszCapacity_mono {n : ℕ} {α : ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) : innerRieszCapacity n α A ≤ innerRieszCapacity n α B :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_le fun hA ↦
    le_iSup_of_le (by
      rw [isConcentratedOn_iff]; exact measure_mono_null (compl_subset_compl.mpr hAB) hA) le_rfl

@[simp] theorem innerRieszCapacity_empty (n : ℕ) (α : ℝ) :
    innerRieszCapacity n α ∅ = 0 := by
  refine le_antisymm (iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hA ↦ iSup_le fun h1 ↦ ?_)
    _root_.zero_le
  exfalso
  have h0 : μ univ = 0 := by
    rw [isConcentratedOn_iff, Set.compl_empty] at hA; exact hA
  rw [h0] at h1; exact zero_ne_one h1

theorem innerRieszCapacity_pos_iff {n : ℕ} {α : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    0 < innerRieszCapacity n α A ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
        IsFiniteRieszEnergy n α μ ∧ IsConcentratedOn μ A ∧ μ univ = 1 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨μ, hμ, hA, h1⟩ ↦ ?_⟩
  · by_contra hno
    have h0 : innerRieszCapacity n α A = 0 := le_antisymm
      (iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hA ↦ iSup_le fun h1 ↦
        absurd ⟨μ, hμ, hA, h1⟩ hno) _root_.zero_le
    exact hpos.ne' h0
  · exact (ENNReal.inv_pos.mpr hμ.rieszEnergy_lt_top.ne).trans_le
      (le_iSup_of_le μ (le_iSup_of_le hμ (le_iSup_of_le hA (le_iSup_of_le h1 le_rfl))))

/-- Every measure $\mu \in \mathcal{E}^+_A$ is inner-approximated by measures of finite total mass
$\mu|_{B(0, k)}$; hence $c_\alpha(A) = 0 \iff \mathcal{E}^+_A = \{0\}$. -/
theorem innerRieszCapacity_eq_zero_iff {n : ℕ} {α : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    innerRieszCapacity n α A = 0 ↔
      ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
        IsFiniteRieszEnergy n α μ → IsConcentratedOn μ A → μ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ⟨fun h0 μ hμ hA ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hne
    have h_ball_pos : ∃ k : ℕ, 0 < μ (closedBall 0 k) := by
      by_contra hnone; push Not at hnone
      have h0_k : ∀ k : ℕ, μ (closedBall 0 k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hnone k)
      have huniv : μ univ = 0 := by
        rw [← iUnion_closedBall_nat (0 : E)]
        exact measure_iUnion_null h0_k
      exact hne (Measure.measure_univ_eq_zero.mp huniv)
    obtain ⟨k, hk⟩ := h_ball_pos
    have := hμ.isLocallyFiniteMeasure
    let μk : Measure E := μ.restrict (closedBall 0 k)
    have hμk_fin : IsFiniteRieszEnergy n α μk := hμ.restrict _
    have hμk_conc : IsConcentratedOn μk A := by
      rw [isConcentratedOn_iff]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_le_self (s := closedBall 0 k) (μ := μ) Aᶜ).trans_eq
          (isConcentratedOn_iff.mp hA))
    have hμk_pos : 0 < μk univ := by simpa [μk, Measure.restrict_apply_univ] using hk
    have hμk_top : μk univ < ⊤ := by
      rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : E) k).measure_lt_top
    let ν : Measure E := (μk univ)⁻¹ • μk
    have hν_fin : IsFiniteRieszEnergy n α ν := hμk_fin.smul (ENNReal.inv_ne_top.mpr hμk_pos.ne')
    have hν_conc : IsConcentratedOn ν A := by
      rw [isConcentratedOn_iff, _root_.smul_apply, hμk_conc, smul_eq_mul, mul_zero]
    have hν_1 : ν univ = 1 := by
      rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμk_pos.ne' hμk_top.ne]
    have hpos : 0 < innerRieszCapacity n α A :=
      innerRieszCapacity_pos_iff.mpr ⟨ν, hν_fin, hν_conc, hν_1⟩
    exact hpos.ne' h0
  · by_contra hne
    have hpos : 0 < innerRieszCapacity n α A := pos_iff_ne_zero.mpr hne
    obtain ⟨μ, hμ, hA, h1⟩ := innerRieszCapacity_pos_iff.mp hpos
    rw [hzero μ hμ hA] at h1; exact zero_ne_one h1

/-- Every measure concentrated on $A$ is inner-approximated by its restrictions to compact
subsets of $A$ when $A$ carries a finite-energy measure; hence
$c_\alpha(A) = \sup_{K \subseteq A\text{ compact}} c_\alpha(K)$. -/
theorem innerRieszCapacity_eq_iSup_isCompact {n : ℕ} {α : ℝ}
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    innerRieszCapacity n α A =
      ⨆ (K : Set (EuclideanSpace ℝ (Fin n))) (_ : IsCompact K) (_ : K ⊆ A),
        innerRieszCapacity n α K := by
  let E := EuclideanSpace ℝ (Fin n)
  refine le_antisymm ?_
    (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hKA ↦ innerRieszCapacity_mono hKA)
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hA ↦ iSup_le fun h1 ↦ ?_
  have := hμ.isLocallyFiniteMeasure
  have : IsFiniteMeasure μ := ⟨h1 ▸ ENNReal.one_lt_top⟩
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let B : Set E := (toMeasurable μ Aᶜ)ᶜ
  have hB_meas : MeasurableSet B := (measurableSet_toMeasurable μ Aᶜ).compl
  have hBA : B ⊆ A := compl_subset_comm.mp (subset_toMeasurable μ Aᶜ)
  have hBc_0 : μ Bᶜ = 0 := by
    rw [show Bᶜ = toMeasurable μ Aᶜ from compl_compl _, measure_toMeasurable Aᶜ]; exact hA
  have hB_one : μ B = 1 := by
    have hsum := measure_add_measure_compl (μ := μ) hB_meas
    rw [hBc_0, add_zero, h1] at hsum; exact hsum
  have hex_compact_monotone : ∃ K : ℕ → Set E, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ A) ∧
      Monotone K ∧ Tendsto (fun m ↦ μ (K m)) atTop (𝓝 1) := by
    have hex_m : ∀ m : ℕ, ∃ F : Set E, IsCompact F ∧ F ⊆ B ∧
        1 - (1 / ((m : ℝ≥0∞) + 2)) ≤ μ F := by
      intro m
      have hsup : μ B = ⨆ (F : Set E) (_ : F ⊆ B) (_ : IsCompact F), μ F :=
        hB_meas.measure_eq_iSup_isCompact_of_ne_top (by finiteness)
      have hlt : 1 - (1 / ((m : ℝ≥0∞) + 2)) < μ B := by
        rw [hB_one]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
      rw [hsup] at hlt
      obtain ⟨F, hFB, hFc, hFlt⟩ := by simpa only [lt_iSup_iff] using hlt
      exact ⟨F, hFc, hFB, hFlt.le⟩
    choose F hFc hFB hFge using hex_m
    let K : ℕ → Set E := fun m ↦ ⋃ i ≤ m, F i
    refine ⟨K, fun m ↦ (finite_le_nat m).isCompact_biUnion fun i _ ↦ hFc i,
      fun m ↦ iUnion₂_subset fun i _ ↦ (hFB i).trans hBA,
      fun m₁ m₂ hm ↦ iUnion₂_subset fun i hi ↦
        subset_iUnion₂_of_subset i (hi.trans hm) Subset.rfl, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 2)⁻¹) atTop (𝓝 0) :=
          ENNReal.inv_top ▸ _root_.tendsto_inv_iff.mpr (by
            simpa using
              (ENNReal.tendsto_nat_nhds_top.add (tendsto_const_nhds (x := (2 : ℝ≥0∞)))))
        have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
          hinv (Or.inl ENNReal.one_ne_top)
        simpa [one_div] using hsub)
      tendsto_const_nhds
      (fun m ↦ (hFge m).trans (measure_mono (subset_iUnion₂_of_subset m le_rfl Subset.rfl)))
      (fun m ↦ (measure_mono (iUnion₂_subset fun i _ ↦ hFB i)).trans hB_one.le)
  obtain ⟨K, hKc, hKA, hK_mono, hK_lim⟩ := hex_compact_monotone
  have hK_pos : ∀ᶠ m in atTop, 0 < μ (K m) := hK_lim.eventually (Ioi_mem_nhds zero_lt_one)
  let R : ℝ≥0∞ := ⨆ (K' : Set E) (_ : IsCompact K') (_ : K' ⊆ A), innerRieszCapacity n α K'
  have h_le_R : ∀ᶠ m in atTop, (μ (K m)) ^ 2 * (rieszEnergy n α (μ.restrict (K m)))⁻¹ ≤ R := by
    filter_upwards [hK_pos] with m hm_pos
    have hm_top : μ (K m) ≠ ⊤ := (hKc m).measure_lt_top.ne
    let νm : Measure E := (μ (K m))⁻¹ • (μ.restrict (K m))
    have hνm_fin : IsFiniteRieszEnergy n α νm :=
      (hμ.restrict (K m)).smul (ENNReal.inv_ne_top.mpr hm_pos.ne')
    have hνm_conc : IsConcentratedOn νm (K m) := by
      rw [isConcentratedOn_iff, _root_.smul_apply,
        Measure.restrict_apply (hKc m).measurableSet.compl, compl_inter_self, measure_empty,
        smul_eq_mul, mul_zero]
    have hνm_1 : νm univ = 1 := by
      rw [_root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hm_pos.ne' hm_top]
    have hE_eq : rieszEnergy n α νm = (μ (K m))⁻¹ ^ 2 * rieszEnergy n α (μ.restrict (K m)) := by
      rw [rieszEnergy_def, rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_right,
        ← rieszEnergy_def, sq, mul_assoc]
    have hcap_le : (rieszEnergy n α νm)⁻¹ ≤ innerRieszCapacity n α (K m) :=
      le_iSup_of_le νm (le_iSup_of_le hνm_fin (le_iSup_of_le hνm_conc (le_iSup_of_le hνm_1 le_rfl)))
    have hcap_R : innerRieszCapacity n α (K m) ≤ R :=
      le_iSup_of_le (K m) (le_iSup_of_le (hKc m) (le_iSup_of_le (hKA m) le_rfl))
    refine le_trans ?_ (hcap_le.trans hcap_R)
    have hinv_ne0 : (μ (K m))⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.inv_ne_zero.mpr hm_top)
    have hinv_net : (μ (K m))⁻¹ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm_pos.ne')
    rw [hE_eq, ENNReal.mul_inv (Or.inl hinv_ne0) (Or.inl hinv_net), ENNReal.inv_pow,
      inv_inv, mul_comm]
  have hE_lim : Tendsto (fun m ↦ rieszEnergy n α (μ.restrict (K m)))
      atTop (𝓝 (rieszEnergy n α μ)) := by
    have h_mono_E : Monotone (fun m ↦ rieszEnergy n α (μ.restrict (K m))) :=
      fun m₁ m₂ hm ↦ rieszEnergy_mono (Measure.restrict_mono (hK_mono hm) le_rfl)
    have hsup_eq : ⨆ m : ℕ, rieszEnergy n α (μ.restrict (K m)) = rieszEnergy n α μ := by
      refine le_antisymm (iSup_le fun m ↦ rieszEnergy_mono Measure.restrict_le_self) ?_
      have hvag_m : TendstoVaguely atTop (fun m ↦ μ.restrict (K m)) μ := by
        rw [tendstoVaguely_iff]; intro f
        have h_diff : ∀ m : ℕ, ‖(∫ x, f x ∂(μ.restrict (K m))) - ∫ x, f x ∂μ‖ ≤
            ‖f.toBoundedContinuousFunction‖ * (1 - (μ (K m)).toReal) := fun m ↦ by
          have hrest : ∫ x, f x ∂(μ.restrict (K m)) = ∫ x in K m, f x ∂μ := rfl
          have hfin_Km : IsFiniteMeasure (μ.restrict (K m)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (hKc m).measure_lt_top⟩
          have hcompl : ∫ x, f x ∂μ - ∫ x in K m, f x ∂μ = ∫ x in (K m)ᶜ, f x ∂μ := by
            rw [← integral_add_compl (hKc m).measurableSet f.integrable, add_sub_cancel_left]
          rw [hrest, Real.norm_eq_abs, abs_sub_comm, hcompl]
          calc |∫ x in (K m)ᶜ, f x ∂μ|
              = ‖∫ x, f x ∂(μ.restrict (K m)ᶜ)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f.toBoundedContinuousFunction‖ * (μ.restrict (K m)ᶜ).real univ :=
                norm_integral_le_of_norm_le_const (.of_forall fun x ↦
                  f.toBoundedContinuousFunction.norm_coe_le_norm x)
            _ = ‖f.toBoundedContinuousFunction‖ * (1 - (μ (K m)).toReal) := by
                rw [Measure.real_def, Measure.restrict_apply_univ,
                  ← ENNReal.toReal_one, ← h1, ← measure_add_measure_compl (hKc m).measurableSet,
                  ENNReal.toReal_add (hKc m).measure_lt_top.ne (measure_ne_top μ _),
                  add_sub_cancel_left]
        have hlim_rhs : Tendsto (fun m ↦ ‖f.toBoundedContinuousFunction‖ * (1 - (μ (K m)).toReal))
            atTop (𝓝 0) := by
          have htoReal : Tendsto (fun m ↦ (μ (K m)).toReal) atTop (𝓝 1) := by
            have hc := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hK_lim
            simpa only [Function.comp_def, ENNReal.toReal_one] using hc
          have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub htoReal).const_mul
            ‖f.toBoundedContinuousFunction‖
          simpa using hsub
        rw [← sub_zero (∫ x, f x ∂μ)]
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun m ↦ by simpa only [sub_zero] using h_diff m) hlim_rhs)
      exact (rieszEnergy_le_liminf_of_tendstoVaguely hvag_m).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦
          le_iSup (fun m ↦ rieszEnergy n α (μ.restrict (K m))) m))
    exact hsup_eq ▸ tendsto_atTop_iSup h_mono_E
  have hE_inv_lim : Tendsto (fun m ↦ (rieszEnergy n α (μ.restrict (K m)))⁻¹)
      atTop (𝓝 (rieszEnergy n α μ)⁻¹) :=
    _root_.tendsto_inv_iff.mpr hE_lim
  have h_prod_lim : Tendsto (fun m ↦ (μ (K m)) ^ 2 * (rieszEnergy n α (μ.restrict (K m)))⁻¹)
      atTop (𝓝 ((1 : ℝ≥0∞) ^ 2 * (rieszEnergy n α μ)⁻¹)) := by
    have hK_sq : Tendsto (fun m ↦ (μ (K m)) ^ 2) atTop (𝓝 ((1 : ℝ≥0∞) ^ 2)) :=
      (ENNReal.continuous_pow 2).tendsto 1 |>.comp hK_lim
    exact ENNReal.Tendsto.mul hK_sq (Or.inl (by simp)) hE_inv_lim (Or.inr (by simp))
  rw [one_pow, one_mul] at h_prod_lim
  exact le_of_tendsto h_prod_lim h_le_R

/-- Every bounded subset of $\mathbb{R}^n$ has finite $\alpha$-Riesz capacity when $\alpha < n$. -/
theorem innerRieszCapacity_lt_top_of_isBounded {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    innerRieszCapacity n α A < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨R₀, hR₀⟩ := hA.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hAR : A ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine (innerRieszCapacity_mono hAR).trans_lt ?_
  have hle : innerRieszCapacity n α (closedBall (0 : E) R) ≤
      ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α)) := by
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hconc ↦ iSup_le fun h1 ↦ ?_
    have hball : μ (closedBall 0 R) = 1 := by
      have h0 : μ (closedBall (0 : E) R)ᶜ = 0 := hconc
      have := hμ.isLocallyFiniteMeasure
      have hsum := measure_add_measure_compl (μ := μ)
        (measurableSet_closedBall (x := (0 : E)) (ε := R))
      rw [h0, add_zero, h1] at hsum; exact hsum
    have hlow := measure_closedBall_sq_le_rieszEnergy hαn hR_pos hμ 0
    rw [hball, one_pow] at hlow
    let C : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ ((n : ℝ) - α))
    have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hE0 : rieszEnergy n α μ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hlow; exact not_lt.mpr hlow zero_lt_one
    rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hE0) (fun _ ↦ hC0), mul_comm]
    exact hlow
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Every nonempty open set (and every ball of positive radius) in $\mathbb{R}^n$ has strictly
positive $\alpha$-Riesz capacity for $0 < \alpha < n$. -/
theorem innerRieszCapacity_ball_pos {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < innerRieszCapacity n α (ball x r) := by
  let E := EuclideanSpace ℝ (Fin n); let B := closedBall x (r / 2)
  have hfin := isFiniteRieszEnergy_volume_restrict_closedBall hα0 hαn x (r / 2)
  have hpos : 0 < volume B := by
    rw [Measure.addHaar_closedBall_center volume x (r / 2)]
    exact measure_closedBall_pos volume (0 : E) (by positivity)
  have htop : volume B < ⊤ := measure_closedBall_lt_top
  let μ : Measure E := (volume B)⁻¹ • (volume.restrict B)
  have hμ_fin : IsFiniteRieszEnergy n α μ := hfin.smul (ENNReal.inv_ne_top.mpr hpos.ne')
  have hμ_conc : IsConcentratedOn μ (ball x r) := by
    rw [isConcentratedOn_iff, _root_.smul_apply, smul_eq_mul]
    have hsub : (ball x r)ᶜ ⊆ Bᶜ := compl_subset_compl.mpr (closedBall_subset_ball (by linarith))
    have hBc : (volume.restrict B) Bᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
    rw [measure_mono_null hsub hBc, mul_zero]
  have hμ_1 : μ univ = 1 := by
    rw [_root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' htop.ne]
  exact innerRieszCapacity_pos_iff.mpr ⟨μ, hμ_fin, hμ_conc, hμ_1⟩

/-- Equivalence
$c_\alpha(A) = 0 \iff \forall K \subseteq A\text{ compact},\ \mathcal{E}^+_K = \{0\}$. -/
theorem innerRieszCapacity_eq_zero_iff_forall_compact {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    innerRieszCapacity n α A = 0 ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ A →
        ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteRieszEnergy n α μ → IsConcentratedOn μ K → μ = 0 := by
  rw [innerRieszCapacity_eq_iSup_isCompact]
  simp_rw [ENNReal.iSup_eq_zero, innerRieszCapacity_eq_zero_iff]

/-- Every Borel (or `μ`-measurable) set of inner $\alpha$-Riesz capacity zero is $\mu$-negligible
for every $\mu \in \mathcal{E}^+_\alpha$. -/
theorem measure_eq_zero_of_innerRieszCapacity_eq_zero {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : innerRieszCapacity n α A = 0)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ)
    (hAm : NullMeasurableSet A μ) : μ A = 0 := by
  have := hμ.isLocallyFiniteMeasure
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  rw [← measure_toMeasurable A]
  by_contra hpos
  have h_pos' : 0 < μ A := pos_iff_ne_zero.mpr (by rwa [← measure_toMeasurable A])
  have h_iUnion : A = ⋃ k : ℕ, A ∩ closedBall 0 k := by
    ext x; simp [exists_nat_ge ‖x‖]
  have hex_k : ∃ k : ℕ, 0 < μ (A ∩ closedBall 0 k) := by
    by_contra hno; push Not at hno
    have h0_k : ∀ k : ℕ, μ (A ∩ closedBall 0 k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hno k)
    have h0 : μ A = 0 := h_iUnion ▸ measure_iUnion_null h0_k
    exact h_pos'.ne' h0
  obtain ⟨k, hk⟩ := hex_k
  have hk_meas : NullMeasurableSet (A ∩ closedBall 0 k) μ :=
    hAm.inter measurableSet_closedBall.nullMeasurableSet
  have hk_lt : μ (A ∩ closedBall 0 k) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall 0 k).measure_lt_top
  obtain ⟨B, hBA, hBm, hBdiff⟩ := hk_meas.exists_measurable_subset_ae_eq
  have hB_pos : 0 < μ B := by
    have hsub : μ (A ∩ closedBall 0 k) ≤ μ B := by rw [measure_congr hBdiff]
    exact hk.trans_le hsub
  have hB_lt : μ B < ⊤ := (measure_mono hBA).trans_lt hk_lt
  have hsup : μ B = ⨆ (K : Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ B) (_ : IsCompact K), μ K :=
    hBm.measure_eq_iSup_isCompact_of_ne_top hB_lt.ne
  rw [hsup] at hB_pos
  obtain ⟨K, hKB, hKc, hK_pos⟩ := by simpa only [lt_iSup_iff] using hB_pos
  have hKA : K ⊆ A := hKB.trans (hBA.trans inter_subset_left)
  have hμK_eq0 := innerRieszCapacity_eq_zero_iff_forall_compact.mp hA K hKc hKA
    (μ.restrict K) (hμ.restrict K)
    (by rw [isConcentratedOn_iff, Measure.restrict_apply hKc.measurableSet.compl,
      compl_inter_self, measure_empty])
  have hK0 : μ K = 0 := by
    simpa [Measure.restrict_apply_univ] using congrArg (fun ρ : Measure _ ↦ ρ univ) hμK_eq0
  exact hK_pos.ne' hK0

/-- **Strengthened countable Borel subadditivity for inner $\alpha$-Riesz capacity**: for arbitrary
$A \subseteq \mathbb{R}^n$ and Borel sets $B_j \subseteq \mathbb{R}^n$, we have
$c_\alpha(\bigcup_{j \in \mathbb{N}} (A \cap B_j)) \le
  \sum_{j \in \mathbb{N}} c_\alpha(A \cap B_j)$. -/
theorem innerRieszCapacity_iUnion_inter_borel_le_tsum {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (A : Set (EuclideanSpace ℝ (Fin n))) (B : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ j, MeasurableSet (B j)) :
    innerRieszCapacity n α (⋃ j : ℕ, A ∩ B j) ≤
      ∑' j : ℕ, innerRieszCapacity n α (A ∩ B j) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [innerRieszCapacity_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hKc ↦ iSup_le fun hKA ↦ ?_
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hconc ↦ iSup_le fun h1 ↦ ?_
  have := hμ.isLocallyFiniteMeasure
  have : IsFiniteMeasure μ := ⟨h1 ▸ ENNReal.one_lt_top⟩
  by_cases hE0 : rieszEnergy n α μ = 0
  · exfalso
    have h0 : rieszEnergyDistSq n α μ 0 = 0 := by simp [rieszEnergyDistSq_def, hE0]
    have hμ0 := (rieszEnergyDistSq_eq_zero_iff hα0 hαn hμ (isFiniteRieszEnergy_zero n α)).mp h0
    rw [hμ0] at h1; exact zero_ne_one h1
  by_cases hsum_top : ∑' j : ℕ, innerRieszCapacity n α (A ∩ B j) = ⊤
  · rw [hsum_top]; exact le_top
  let C : ℕ → Set E := fun j ↦ (K ∩ B j) \ ⋃ i < j, B i
  have hC_meas : ∀ j, MeasurableSet (C j) := fun j ↦
    (hKc.measurableSet.inter (hB j)).diff (MeasurableSet.biUnion (to_countable _) fun i _ ↦ hB i)
  have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases hij.lt_or_gt with hlt | hji
    · exact hx₂.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hx₁.1.2⟩⟩)
    · exact hx₁.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hx₂.1.2⟩⟩)
  have hC_iUnion : ⋃ j : ℕ, C j = K := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx; exact hj.1.1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hKA hx)
      have h_ex : ∃ m : ℕ, x ∈ B m := ⟨j, hj.2⟩
      classical
      let m₀ := Nat.find h_ex
      exact mem_iUnion.mpr ⟨m₀, ⟨hx, Nat.find_spec h_ex⟩, fun hmem ↦ by
        obtain ⟨i, hi_lt, hiB⟩ := mem_iUnion₂.mp hmem
        exact Nat.find_min h_ex hi_lt hiB⟩
  let μs : ℕ → Measure E := fun j ↦ μ.restrict (C j)
  have hμ_sum : μ = Measure.sum μs := by
    have h1' := Measure.restrict_iUnion hC_disj hC_meas (μ := μ)
    rw [hC_iUnion, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hconc)] at h1'
    exact h1'
  let m : ℕ → ℝ≥0∞ := fun j ↦ μs j univ
  have hm_sum : ∑' j : ℕ, m j = 1 := by
    calc ∑' j : ℕ, m j = (Measure.sum μs) univ := by rw [Measure.sum_apply _ MeasurableSet.univ]
      _ = μ univ := by rw [← hμ_sum]
      _ = 1 := h1
  have hm_top : ∀ j, m j < ⊤ := fun j ↦ measure_lt_top (μs j) univ
  have hm_le_sq : ∀ j : ℕ, (m j) ^ 2 ≤
      innerRieszCapacity n α (A ∩ B j) * rieszEnergy n α (μs j) := fun j ↦ by
    by_cases hmj0 : m j = 0
    · simp [hmj0]
    · have hmj_pos : 0 < m j := pos_iff_ne_zero.mpr hmj0
      let νj : Measure E := (m j)⁻¹ • μs j
      have hνj_fin : IsFiniteRieszEnergy n α νj :=
        (hμ.restrict (C j)).smul (ENNReal.inv_ne_top.mpr hmj0)
      have hνj_conc : IsConcentratedOn νj (A ∩ B j) := by
        rw [isConcentratedOn_iff, _root_.smul_apply, smul_eq_mul]
        have hCA : C j ⊆ A ∩ B j := fun x ⟨⟨hxK, hxB⟩, _⟩ ↦
          ⟨(mem_iUnion.mp (hKA hxK)).choose_spec.1, hxB⟩
        have hcomp : (A ∩ B j)ᶜ ⊆ (C j)ᶜ := compl_subset_compl.mpr hCA
        have hCj0 : (μs j) (C j)ᶜ = 0 := by
          dsimp only [μs]
          rw [Measure.restrict_apply (hC_meas j).compl, compl_inter_self, measure_empty]
        rw [measure_mono_null hcomp hCj0, mul_zero]
      have hνj_1 : νj univ = 1 := by
        rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hmj0 (hm_top j).ne]
      have hcap_le : (rieszEnergy n α νj)⁻¹ ≤ innerRieszCapacity n α (A ∩ B j) :=
        le_iSup_of_le νj
          (le_iSup_of_le hνj_fin (le_iSup_of_le hνj_conc (le_iSup_of_le hνj_1 le_rfl)))
      have hEj : rieszEnergy n α νj = (m j)⁻¹ ^ 2 * rieszEnergy n α (μs j) := by
        rw [rieszEnergy_def, rieszMutualEnergy_smul_left, rieszMutualEnergy_smul_right,
          ← rieszEnergy_def, sq, mul_assoc]
      have h_pow_inv : ((m j)⁻¹ ^ 2)⁻¹ = (m j) ^ 2 := by
        rw [ENNReal.inv_pow, inv_inv]
      have hEj_top : rieszEnergy n α (μs j) ≠ ⊤ := (hμ.restrict (C j)).rieszEnergy_lt_top.ne
      by_cases hEj0 : rieszEnergy n α (μs j) = 0
      · exfalso
        have h0 : rieszEnergyDistSq n α (μs j) 0 = 0 := by simp [rieszEnergyDistSq_def, hEj0]
        have hμ0 := (rieszEnergyDistSq_eq_zero_iff hα0 hαn (hμ.restrict (C j))
          (isFiniteRieszEnergy_zero n α)).mp h0
        have hm0' : m j = 0 := by
          dsimp only [m, μs]; rw [hμ0]; simp
        exact hmj0 hm0'
      have hminv_ne0 : (m j)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.inv_ne_zero.mpr (hm_top j).ne)
      have hminv_net : (m j)⁻¹ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hmj0)
      rw [hEj, ENNReal.mul_inv (Or.inl hminv_ne0) (Or.inl hminv_net), h_pow_inv, mul_comm]
        at hcap_le
      calc (m j) ^ 2 = (m j) ^ 2 * (rieszEnergy n α (μs j))⁻¹ * rieszEnergy n α (μs j) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hEj0 hEj_top, mul_one]
        _ = rieszEnergy n α (μs j) * ((rieszEnergy n α (μs j))⁻¹ * (m j) ^ 2) := by ring
        _ ≤ rieszEnergy n α (μs j) * innerRieszCapacity n α (A ∩ B j) :=
            mul_le_mul_right hcap_le _
        _ = innerRieszCapacity n α (A ∩ B j) * rieszEnergy n α (μs j) := mul_comm _ _
  have hE_sum : ∑' j : ℕ, rieszEnergy n α (μs j) ≤ rieszEnergy n α μ := by
    have hsub : ∀ j : ℕ, rieszEnergy n α (μs j) =
        ∫⁻ p in C j ×ˢ C j, rieszKernel n α p.1 p.2 ∂(μ.prod μ) := fun j ↦ by
      rw [rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod]
      dsimp only [μs]; rw [Measure.prod_restrict]
    simp_rw [hsub]
    have hdisj_prod : Pairwise (Disjoint on fun j : ℕ ↦ C j ×ˢ C j) := fun i j hij ↦ by
      rw [onFun, Set.disjoint_iff]; rintro ⟨x, y⟩ ⟨⟨hx₁, _⟩, ⟨hx₂, _⟩⟩
      exact (Set.disjoint_left.mp (hC_disj hij) hx₁) hx₂
    have hmeas_prod : ∀ j : ℕ, MeasurableSet (C j ×ˢ C j) := fun j ↦
      (hC_meas j).prod (hC_meas j)
    calc ∑' j : ℕ, ∫⁻ p in C j ×ˢ C j, rieszKernel n α p.1 p.2 ∂(μ.prod μ)
        = ∫⁻ p in ⋃ j : ℕ, C j ×ˢ C j, rieszKernel n α p.1 p.2 ∂(μ.prod μ) :=
          (lintegral_iUnion hmeas_prod hdisj_prod _).symm
      _ ≤ ∫⁻ p, rieszKernel n α p.1 p.2 ∂(μ.prod μ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = rieszEnergy n α μ := (rieszMutualEnergy_eq_lintegral_prod μ μ).symm
  let c_seq : ℕ → ℝ≥0∞ := fun j ↦ innerRieszCapacity n α (A ∩ B j)
  let E_seq : ℕ → ℝ≥0∞ := fun j ↦ rieszEnergy n α (μs j)
  have hc_top : ∀ j, c_seq j ≠ ⊤ := fun j heq ↦
    hsum_top (top_unique (heq ▸ le_tsum c_seq j))
  have hE_top : ∀ j, E_seq j ≠ ⊤ := fun j ↦ (hμ.restrict (C j)).rieszEnergy_lt_top.ne
  have hm_le_real : ∀ j, (m j).toReal ≤ √((c_seq j).toReal) * √((E_seq j).toReal) := fun j ↦ by
    have hsq := hm_le_sq j
    change m j ^ 2 ≤ c_seq j * E_seq j at hsq
    rw [← ENNReal.ofReal_toReal (hm_top j).ne, ← ENNReal.ofReal_toReal (hc_top j),
      ← ENNReal.ofReal_toReal (hE_top j), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hsq
    rw [← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_c_real : Summable fun j : ℕ ↦ (c_seq j).toReal := by
    have hne : ∑' j : ℕ, ((c_seq j).toNNReal : ℝ≥0∞) ≠ ⊤ := by
      have : (fun j : ℕ ↦ ((c_seq j).toNNReal : ℝ≥0∞)) = c_seq :=
        funext fun j ↦ ENNReal.coe_toNNReal (hc_top j)
      rw [this]; exact hsum_top
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne).congr fun j ↦ by
      simp [c_seq, ENNReal.toReal]
  have hsum_E_real : Summable fun j : ℕ ↦ (E_seq j).toReal := by
    have hne : ∑' j : ℕ, ((E_seq j).toNNReal : ℝ≥0∞) ≠ ⊤ := by
      have : (fun j : ℕ ↦ ((E_seq j).toNNReal : ℝ≥0∞)) = E_seq :=
        funext fun j ↦ ENNReal.coe_toNNReal (hE_top j)
      rw [this]; exact (hE_sum.trans_lt hμ.rieszEnergy_lt_top).ne
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne).congr fun j ↦ by
      simp [E_seq, ENNReal.toReal]
  have hsum_m_real : Summable fun j : ℕ ↦ (m j).toReal := by
    have hne : ∑' j : ℕ, ((m j).toNNReal : ℝ≥0∞) ≠ ⊤ := by
      have : (fun j : ℕ ↦ ((m j).toNNReal : ℝ≥0∞)) = m :=
        funext fun j ↦ ENNReal.coe_toNNReal (hm_top j).ne
      rw [this, hm_sum]; exact ENNReal.one_ne_top
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne).congr fun j ↦ by
      simp [m, ENNReal.toReal]
  have hsum_cs_real : Summable fun j : ℕ ↦ √((c_seq j).toReal) * √((E_seq j).toReal) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun j ↦ ?_) ((hsum_c_real.add hsum_E_real).mul_left (1 / 2 : ℝ))
    have hsq1 : (√((c_seq j).toReal) - √((E_seq j).toReal)) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq1
    linarith
  have h1_real : 1 ≤ ∑' j : ℕ, √((c_seq j).toReal) * √((E_seq j).toReal) := by
    have hm_tsum : ∑' j : ℕ, (m j).toReal = 1 := by
      have h_eq : ENNReal.ofReal (∑' j : ℕ, (m j).toReal) = ∑' j : ℕ, m j := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_m_real]
        exact tsum_congr fun j ↦ ENNReal.ofReal_toReal (hm_top j).ne
      rw [hm_sum, ← ENNReal.ofReal_one] at h_eq
      exact (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) zero_le_one).mp h_eq
    calc (1 : ℝ) = ∑' j : ℕ, (m j).toReal := hm_tsum.symm
      _ ≤ ∑' j : ℕ, √((c_seq j).toReal) * √((E_seq j).toReal) :=
          hsum_m_real.tsum_le_tsum hm_le_real hsum_cs_real
  have hcs_seq : (∑' j : ℕ, √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2 ≤
      (∑' j : ℕ, (c_seq j).toReal) * (∑' j : ℕ, (E_seq j).toReal) := by
    have hbd : ∀ N : ℕ, (∑ j ∈ Finset.range N, √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2 ≤
        (∑' j : ℕ, (c_seq j).toReal) * (∑' j : ℕ, (E_seq j).toReal) := fun N ↦ by
      calc (∑ j ∈ Finset.range N, √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2
          ≤ (∑ j ∈ Finset.range N, (√((c_seq j).toReal)) ^ 2) *
              (∑ j ∈ Finset.range N, (√((E_seq j).toReal)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ j ∈ Finset.range N, (c_seq j).toReal) *
              (∑ j ∈ Finset.range N, (E_seq j).toReal) := by
            simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ (∑' j : ℕ, (c_seq j).toReal) * (∑' j : ℕ, (E_seq j).toReal) :=
            mul_le_mul (hsum_c_real.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg)
              (hsum_E_real.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg)
              (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    have hlim : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2)
        atTop (𝓝 ((∑' j : ℕ, √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2)) :=
      (hsum_cs_real.hasSum.tendsto_sum_nat).pow 2
    exact le_of_tendsto hlim (Eventually.of_forall hbd)
  have h_prod1 : (1 : ℝ) ≤ (∑' j : ℕ, (c_seq j).toReal) * (rieszEnergy n α μ).toReal := by
    have hE_real_le : ∑' j : ℕ, (E_seq j).toReal ≤ (rieszEnergy n α μ).toReal := by
      have h_eq : ENNReal.ofReal (∑' j : ℕ, (E_seq j).toReal) = ∑' j : ℕ, E_seq j := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_E_real]
        exact tsum_congr fun j ↦ ENNReal.ofReal_toReal (hE_top j)
      have hle := h_eq.trans_le hE_sum
      rw [← ENNReal.ofReal_toReal hμ.rieszEnergy_lt_top.ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
      exact hle
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (∑' j : ℕ, √((c_seq j).toReal) * √((E_seq j).toReal)) ^ 2 :=
          pow_le_pow_left₀ zero_le_one h1_real 2
      _ ≤ (∑' j : ℕ, (c_seq j).toReal) * (∑' j : ℕ, (E_seq j).toReal) := hcs_seq
      _ ≤ (∑' j : ℕ, (c_seq j).toReal) * (rieszEnergy n α μ).toReal :=
          mul_le_mul_of_nonneg_left hE_real_le (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hc_tsum_eq : ENNReal.ofReal (∑' j : ℕ, (c_seq j).toReal) = ∑' j : ℕ, c_seq j := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_c_real]
    exact tsum_congr fun j ↦ ENNReal.ofReal_toReal (hc_top j)
  have hcsum_ne0 : ∑' j : ℕ, c_seq j ≠ 0 := fun h0 ↦ by
    rw [← hc_tsum_eq, ENNReal.ofReal_eq_zero] at h0
    have hnonpos : (∑' j : ℕ, (c_seq j).toReal) * (rieszEnergy n α μ).toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 ENNReal.toReal_nonneg
    linarith
  rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hE0) (fun _ ↦ hcsum_ne0)]
  rw [← hc_tsum_eq, ← ENNReal.ofReal_toReal hμ.rieszEnergy_lt_top.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm (rieszEnergy n α μ).toReal,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h_prod1

theorem innerRieszCapacity_iUnion_inter_borel_eq_zero {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hB : ∀ j, MeasurableSet (B j)) (h0 : ∀ j, innerRieszCapacity n α (A ∩ B j) = 0) :
    innerRieszCapacity n α (⋃ j : ℕ, A ∩ B j) = 0 :=
  nonpos_iff_eq_zero.mp ((innerRieszCapacity_iUnion_inter_borel_le_tsum hα0 hαn A B hB).trans_eq
    (by simp [h0]))

/-- A property `P` holds **nearly everywhere (`n.e.`)** on $A \subseteq \mathbb{R}^n$ with respect
to $\alpha$-Riesz capacity if $c_\alpha(\{x \in A \mid \neg P x\}) = 0$. -/
def NearlyEverywhereOn (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) → Prop) : Prop :=
  innerRieszCapacity n α {x ∈ A | ¬ P x} = 0

theorem nearlyEverywhereOn_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) → Prop) :
    NearlyEverywhereOn n α A P = (innerRieszCapacity n α {x ∈ A | ¬ P x} = 0) := rfl

@[simp, grind =] theorem nearlyEverywhereOn_iff {n : ℕ} {α : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {P : EuclideanSpace ℝ (Fin n) → Prop} :
    NearlyEverywhereOn n α A P ↔ innerRieszCapacity n α {x ∈ A | ¬ P x} = 0 := Iff.rfl

theorem NearlyEverywhereOn.mono {n : ℕ} {α : ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : NearlyEverywhereOn n α B P) :
    NearlyEverywhereOn n α A P :=
  nonpos_iff_eq_zero.mp
    ((innerRieszCapacity_mono (show {x ∈ A | ¬ P x} ⊆ {x ∈ B | ¬ P x} from
      fun _ hx ↦ ⟨hAB hx.1, hx.2⟩)).trans_eq hP)

/-- Conjunction of two nearly-everywhere predicates when at least one failing set is Borel
(via strengthened countable Borel subadditivity of inner capacity). -/
theorem NearlyEverywhereOn.and_borel_left {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {A : Set (EuclideanSpace ℝ (Fin n))} {P Q : EuclideanSpace ℝ (Fin n) → Prop}
    (hPm : MeasurableSet {x | ¬ P x})
    (hP : NearlyEverywhereOn n α A P) (hQ : NearlyEverywhereOn n α A Q) :
    NearlyEverywhereOn n α A fun x ↦ P x ∧ Q x := by
  let S := {x ∈ A | ¬ (P x ∧ Q x)}
  have hS_sub : S ⊆ ⋃ j : ℕ, S ∩ (if j = 0 then {x | ¬ P x} else {x | P x}) := fun x hx ↦ by
    by_cases hPx : P x
    · exact mem_iUnion.mpr ⟨1, hx, hPx⟩
    · exact mem_iUnion.mpr ⟨0, hx, hPx⟩
  have hB_meas : ∀ j : ℕ, MeasurableSet (if j = 0 then {x | ¬ P x} else {x | P x}) := fun j ↦ by
    split_ifs
    · exact hPm
    · have : {x | P x} = ({x | ¬ P x})ᶜ := by ext x; simp
      rw [this]; exact hPm.compl
  have hcap_j : ∀ j : ℕ,
      innerRieszCapacity n α (S ∩ (if j = 0 then {x | ¬ P x} else {x | P x})) = 0 := fun j ↦ by
    split_ifs
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hP)
      intro x hx; exact ⟨hx.1.1, hx.2⟩
    · refine nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono ?_).trans_eq hQ)
      intro x hx; exact ⟨hx.1.1, fun hxQ ↦ hx.1.2 ⟨hx.2, hxQ⟩⟩
  exact nonpos_iff_eq_zero.mp ((innerRieszCapacity_mono hS_sub).trans
    ((innerRieszCapacity_iUnion_inter_borel_eq_zero hα0 hαn hB_meas hcap_j).le))

/-- If $P$ holds n.e. on $A$ and $\{x \in A \mid \neg P x\}$ is $\mu$-measurable for
$\mu \in \mathcal{E}^+_\alpha$, then $P$ holds $\mu$-a.e. on $A$. -/
theorem ae_of_nearlyEverywhereOn {n : ℕ} {α : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : NearlyEverywhereOn n α A P)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsFiniteRieszEnergy n α μ)
    (hm : NullMeasurableSet {x ∈ A | ¬ P x} μ) : ∀ᵐ x ∂μ, x ∈ A → P x := by
  rw [ae_iff]; simp only [not_imp]
  exact measure_eq_zero_of_innerRieszCapacity_eq_zero hP hμ hm

end Papers.arxiv_2202_12418
