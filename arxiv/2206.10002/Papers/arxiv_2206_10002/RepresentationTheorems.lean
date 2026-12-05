module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "The
   $\mu$-neutral fractional multi-delayed differential equations", arXiv:2206.10002,
   https://arxiv.org/abs/2206.10002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10002.FullRepresentation

/-!
# Inhomogeneous Variation-of-Constants Theorem (Section 2.2, Theorem 7)

Proves the Volterra integral identity, trajectory continuity on $[-r, T]$, and repaired
**Theorem 7** (`\label{thmessential}`, `arXiv:2206.10002v1`,
`main.tex`, lines 345–401)
for the zero-history inhomogeneous $\mu$-Volterra solution operator `inhomNeutralSol` on any
strictly increasing affine scale $\mu(t) = c t + c_0$ ($c > 0$):

- `inhomNeutralSol_volterra`: Volterra integral identity satisfied by `inhomNeutralSol` for any
  bounded `AEStronglyMeasurable` forcing $g$ on $(0, T)$.
- `continuousOn_inhomNeutralSol`: continuity on $[-r, T]$ of `inhomNeutralSol A B F r μ α g`
  proved by step-by-step induction along $\delta = \min_m r_m > 0$.
- `isLinearNeutralSol_inhom_of_isAffineScale`: repaired **Theorem 7**
  showing `inhomNeutralSol A B F r μ α g` solves the inhomogeneous linear $\mu$-neutral
  fractional multi-delayed system with zero initial history for any continuous forcing $g$ on
  $[0, T]$ and arbitrary noncommutative operators $A_m, B, F_m$.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section InhomogeneousRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integrableOn_finset_sum_rep {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tsum_finset_sum_rep {ι α : Type*} [NormedAddCommGroup α]
    (s : Finset ι) {f : ι → ℕ → α} (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k : ℕ, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k : ℕ, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Summable.tsum_add (hf a (Finset.mem_insert_self a s))
      (summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [CompleteSpace E] in
private lemma psiRiemannLiouvilleIntegrable_of_bounded {α T Mf : ℝ} {μ : ℝ → ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hμ : IsFractionalScale μ 0 T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ s ∈ Ioo 0 T, ‖f s‖ ≤ Mf) {t : ℝ} (ht : t ∈ Icc 0 T) :
    PsiRiemannLiouvilleIntegrable α 0 μ f t := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hμ_t := hμ.mono (Icc_subset_Icc_right ht.2)
  rw [psiRiemannLiouvilleIntegrable_iff]
  have hc1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hμ_t
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 t))
  rw [psiRiemannLiouvilleIntegrable_iff] at hc1
  refine (hc1.mul_const (max 0 Mf)).mono' ?_ ?_
  · have hcont : ContinuousOn (fun s ↦
        ((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) (Ioo 0 t) :=
      (ContinuousOn.div_const (ContinuousOn.rpow_const (continuousOn_const.sub
        (hμ_t.continuousOn.mono Ioo_subset_Icc_self)) fun s hs ↦ Or.inl (sub_ne_zero.mpr
        (hμ_t.strictMonoOn ⟨hs.1.le, hs.2.le⟩ (right_mem_Icc.mpr ht.1) hs.2).ne')) _).mul
        (hμ_t.continuousOn_deriv.mono Ioo_subset_Icc_self)
    exact (hcont.aestronglyMeasurable measurableSet_Ioo).smul
      (hf_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnn := mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
      (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) (α - 1))
      (Real.Gamma_pos_of_pos hα0).le) (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((hf_bound s ⟨hs.1, hs.2.trans_le ht.2⟩).trans (le_max_right 0 Mf)) hnn

private lemma summable_delayedMatrixCoeff_shifted_ker {α γ T Mh t : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {g : ℝ → E} (hα0 : 0 < α) (hγ0 : 0 < γ) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bound : ∀ x ∈ Ioo 0 T, ‖g x‖ ≤ Mh) (ht : t ∈ Icc 0 T) :
    Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      delayedMatrixCoeff A B F (k + 1) ι
        (∫ x in Ioo 0 t,
          ((if x + delaySum r ι < t then
              (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + γ - 1) /
                Real.Gamma ((k : ℝ) * α + γ) else 0) * deriv μ x) • g x) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  obtain ⟨x₀, _, hmax_d⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv.norm
  let Md := max 0 ‖deriv μ x₀‖
  have hMd : 0 ≤ Md := le_max_left 0 _
  let Δ := max 1 (μ T - μ 0)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let C_A := (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))
  let R_A := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)
  have hRA : 0 ≤ R_A := mul_nonneg zero_le_two
    (add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let C_tot := ((delayBox r T).card : ℝ) * C_A * (Δ ^ (γ - 1) * Md * max 0 Mh * T)
  let R_tot := R_A * Δ ^ α
  have hsum_maj : Summable fun m : ℕ ↦ C_tot * (R_tot ^ m / Real.Gamma ((m : ℝ) * α + γ)) := by
    have hbase := (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
      (γ : ℂ) (R := R_tot) (by positivity)).mul_left C_tot
    refine hbase.congr fun m ↦ ?_
    rw [show (α : ℂ) * (m : ℕ) + (γ : ℂ) = (((m : ℝ) * α + γ : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  let N := Nat.ceil (1 / α) + 1
  rw [← summable_nat_add_iff N]
  refine Summable.of_norm_bounded (hsum_maj.comp_injective (add_left_injective N)) fun k ↦ ?_
  dsimp only [Function.comp_apply]
  let m := k + N
  have hmα : 1 ≤ (m : ℝ) * α := by
    have h1 : 1 / α ≤ (m : ℝ) := by
      have hc : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil (1 / α)
      have hle_nat : Nat.ceil (1 / α) ≤ m :=
        (Nat.le_add_left (Nat.ceil (1 / α)) k).trans (Nat.le_succ _)
      have hle : (Nat.ceil (1 / α) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle_nat
      exact hc.trans hle
    exact (div_le_iff₀ hα0).mp h1
  have hp : 0 ≤ (m : ℝ) * α + γ - 1 := by linarith
  have hG_pos : 0 < Real.Gamma ((m : ℝ) * α + γ) := Real.Gamma_pos_of_pos (by positivity)
  let M_int := (Δ ^ ((m : ℝ) * α + γ - 1) / Real.Gamma ((m : ℝ) * α + γ)) * Md * max 0 Mh
  have hM_int : 0 ≤ M_int := by
    dsimp only [M_int]; positivity
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ ι ∈ delayBox r T,
      ‖delayedMatrixCoeff A B F (m + 1) ι
        (∫ x in Ioo 0 t,
          ((if x + delaySum r ι < t then
              (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) • g x)‖ ≤
      (C_A * R_A ^ m) * (M_int * T) := by
    intro ι hι
    refine ((delayedMatrixCoeff A B F (m + 1) ι).le_opNorm _).trans ?_
    have hcoeff : ‖delayedMatrixCoeff A B F (m + 1) ι‖ ≤ C_A * R_A ^ m := by
      have h1 := norm_delayedMatrixCoeff_le_two_pow A B F ContinuousLinearMap.norm_id_le m ι
      have hS : (∑ j : Fin d, ι j) ≤ ∑ j : Fin d, Nat.floor (T / r j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le := (Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr i).le)
          (Finset.mem_univ j)).trans ((mem_delayBox_iff hr).mp hι)
        exact Nat.le_floor ((le_div_iff₀ (hr j)).mpr hj_le)
      have hpow_A : (2 * max 1 (∑ j : Fin d, ‖A j‖)) ^ (∑ j : Fin d, ι j) ≤ C_A :=
        pow_le_pow_right₀ (by have := le_max_left 1 (∑ j : Fin d, ‖A j‖); linarith) hS
      exact h1.trans (by dsimp only [C_A, R_A]; gcongr)
    have hint_le : ‖∫ x in Ioo 0 t,
          ((if x + delaySum r ι < t then
              (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) • g x‖ ≤ M_int * T := by
      calc ‖∫ x in Ioo 0 t,
              ((if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                    Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) • g x‖
          ≤ ∫ x in Ioo 0 t,
              ‖((if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                    Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) • g x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo 0 t, M_int := by
            have hS_meas : MeasurableSet {x : ℝ | x + delaySum r ι < t} :=
              measurableSet_lt (measurable_id.add measurable_const) measurable_const
            have hmeas_int : IntegrableOn (fun x ↦
                ((if x + delaySum r ι < t then
                    (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                      Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) • g x) (Ioo 0 t) := by
              have hcont_ker : ContinuousOn (fun x ↦
                  (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                    Real.Gamma ((m : ℝ) * α + γ) * deriv μ x)
                  (Ioo 0 t ∩ {x | x + delaySum r ι < t}) := by
                refine (ContinuousOn.div_const (ContinuousOn.rpow_const
                  (continuousOn_const.sub (hμ.continuousOn.comp
                    (continuousOn_id.add continuousOn_const) fun x hx ↦ by
                      dsimp only [Pi.add_apply, id_eq]
                      have hx1 : x ∈ Ioo 0 t := hx.1
                      have hx2 : x + delaySum r ι < t := hx.2
                      exact ⟨add_nonneg hx1.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                        by linarith [hx2, ht.2]⟩))
                  fun _ _ ↦ Or.inr hp) _).mul
                  (hμ.continuousOn_deriv.mono fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le.trans ht.2⟩)
              have hmeas_ker : AEStronglyMeasurable (fun x ↦
                  (if x + delaySum r ι < t then
                      (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                        Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x)
                  (volume.restrict (Ioo 0 t)) := by
                have heq : (fun x ↦
                    (if x + delaySum r ι < t then
                        (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                          Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x) =
                    {x | x + delaySum r ι < t}.indicator (fun x ↦
                      (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                        Real.Gamma ((m : ℝ) * α + γ) * deriv μ x) := by
                  ext x; by_cases hlt : x + delaySum r ι < t <;> simp [hlt]
                rw [heq, aestronglyMeasurable_indicator_iff hS_meas,
                  Measure.restrict_restrict hS_meas, inter_comm]
                exact hcont_ker.aestronglyMeasurable (measurableSet_Ioo.inter hS_meas)
              refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M_int))).mono'
                (hmeas_ker.smul (hg_meas.mono_measure
                  (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              have hder_nn : 0 ≤ deriv μ x :=
                (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
              have hder_le : deriv μ x ≤ Md := by
                have h1 : ‖deriv μ x‖ ≤ ‖deriv μ x₀‖ :=
                  hmax_d (⟨hx.1.le, hx.2.le.trans ht.2⟩ : x ∈ Icc 0 T)
                rw [Real.norm_eq_abs, abs_of_nonneg hder_nn] at h1
                exact h1.trans (le_max_right 0 _)
              have hker_nn : 0 ≤ (if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                    Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x := by
                split_ifs with hlt
                · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
                    (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                      hlt.le.trans ht.2⟩ ht hlt.le)) _) hG_pos.le) hder_nn
                · simp
              have hker_le : (if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                    Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x ≤
                  (Δ ^ ((m : ℝ) * α + γ - 1) / Real.Gamma ((m : ℝ) * α + γ)) * Md := by
                split_ifs with hlt
                · have hsub_le : μ t - μ (x + delaySum r ι) ≤ Δ :=
                    (sub_le_sub (hμ_mono ht (right_mem_Icc.mpr hT) ht.2)
                      (hμ_mono (left_mem_Icc.mpr hT)
                        ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                          hlt.le.trans ht.2⟩
                        (add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι)))).trans
                      (le_max_right 1 _)
                  have hrpow_le : (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) ≤
                      Δ ^ ((m : ℝ) * α + γ - 1) :=
                    Real.rpow_le_rpow (sub_nonneg.mpr
                      (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                        hlt.le.trans ht.2⟩ ht hlt.le)) hsub_le hp
                  exact mul_le_mul (div_le_div_of_nonneg_right hrpow_le hG_pos.le) hder_le
                    hder_nn (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le)
                · simp only [zero_mul]
                  exact mul_nonneg (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le) hMd
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
              exact mul_le_mul hker_le
                ((hg_bound x ⟨hx.1, hx.2.trans_le ht.2⟩).trans (le_max_right 0 Mh))
                (norm_nonneg _)
                (mul_nonneg (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le) hMd)
            refine setIntegral_mono_on hmeas_int.norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M_int))
              measurableSet_Ioo fun x hx ↦ ?_
            have hder_nn : 0 ≤ deriv μ x :=
              (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
            have hder_le : deriv μ x ≤ Md := by
              have h1 : ‖deriv μ x‖ ≤ ‖deriv μ x₀‖ :=
                hmax_d (⟨hx.1.le, hx.2.le.trans ht.2⟩ : x ∈ Icc 0 T)
              rw [Real.norm_eq_abs, abs_of_nonneg hder_nn] at h1
              exact h1.trans (le_max_right 0 _)
            have hker_nn : 0 ≤ (if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                  Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x := by
              split_ifs with hlt
              · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
                  (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                    hlt.le.trans ht.2⟩ ht hlt.le)) _) hG_pos.le) hder_nn
              · simp
            have hker_le : (if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) /
                  Real.Gamma ((m : ℝ) * α + γ) else 0) * deriv μ x ≤
                (Δ ^ ((m : ℝ) * α + γ - 1) / Real.Gamma ((m : ℝ) * α + γ)) * Md := by
              split_ifs with hlt
              · have hsub_le : μ t - μ (x + delaySum r ι) ≤ Δ :=
                  (sub_le_sub (hμ_mono ht (right_mem_Icc.mpr hT) ht.2)
                    (hμ_mono (left_mem_Icc.mpr hT)
                      ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                        hlt.le.trans ht.2⟩
                      (add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι)))).trans
                    (le_max_right 1 _)
                have hrpow_le : (μ t - μ (x + delaySum r ι)) ^ ((m : ℝ) * α + γ - 1) ≤
                    Δ ^ ((m : ℝ) * α + γ - 1) :=
                  Real.rpow_le_rpow (sub_nonneg.mpr
                    (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun j ↦ (hr j).le) ι),
                      hlt.le.trans ht.2⟩ ht hlt.le)) hsub_le hp
                exact mul_le_mul (div_le_div_of_nonneg_right hrpow_le hG_pos.le) hder_le
                  hder_nn (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le)
              · simp only [zero_mul]
                exact mul_nonneg (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le) hMd
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
            exact mul_le_mul hker_le
              ((hg_bound x ⟨hx.1, hx.2.trans_le ht.2⟩).trans (le_max_right 0 Mh))
              (norm_nonneg _)
              (mul_nonneg (div_nonneg (Real.rpow_nonneg hΔ_pos.le _) hG_pos.le) hMd)
        _ ≤ M_int * T := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), sub_zero, mul_comm]
            exact mul_le_mul_of_nonneg_left ht.2 hM_int
    exact mul_le_mul hcoeff hint_le (norm_nonneg _) (by dsimp only [C_A]; positivity)
  refine ((Finset.sum_le_sum hterm_le).trans (Finset.sum_const _).le).trans_eq ?_
  rw [nsmul_eq_mul]
  have hpow_Δ : Δ ^ ((m : ℝ) * α + γ - 1) = (Δ ^ α) ^ m * Δ ^ (γ - 1) := by
    have h1 : (m : ℝ) * α + γ - 1 = (m : ℝ) * α + (γ - 1) := by ring
    rw [h1, Real.rpow_add hΔ_pos, ← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le,
      mul_comm α (m : ℝ)]
  dsimp only [C_tot, R_tot, M_int]
  rw [hpow_Δ, mul_pow R_A (Δ ^ α) m]
  ring

/-- Volterra integral identity satisfied by `inhomNeutralSol` on any strictly increasing affine
scale $\mu(t) = c t + c_0$ ($c > 0$) and any bounded `AEStronglyMeasurable` forcing $g$ on
$(0, T)$:
$$w(t) - \sum_{m=1}^d A_m w(t - r_m)
  = I_{0^+}^{\alpha;\mu}\!\left(g + B w + \sum_{m=1}^d F_m w(\cdot - r_m)\right)(t)$$
for every $t \in [0, T]$. -/
theorem inhomNeutralSol_volterra {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bound : ∀ x ∈ Ioo 0 T, ‖g x‖ ≤ Mh) {t : ℝ} (ht : t ∈ Icc 0 T) :
    neutralDiff r A (inhomNeutralSol A B F r μ α g) t =
      psiRiemannLiouvilleIntegral α 0 μ
        (neutralLinearRhs r B F g (inhomNeutralSol A B F r μ α g)) t := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [neutralDiff_def, le_of_lt (hr _)]
  · obtain ⟨c, c₀, _, hμ_eq⟩ := hμ
    have hμ_der : ∀ x : ℝ, deriv μ x = c := fun x ↦ by
      have heq : μ = fun y ↦ c * y + c₀ := funext hμ_eq
      rw [heq]; simp
    have hμ_shift_sub : ∀ a b x : ℝ, μ (a - b) - μ x = μ a - μ (x + b) := fun a b x ↦ by
      rw [hμ_eq, hμ_eq, hμ_eq, hμ_eq]; ring
    let w := inhomNeutralSol A B F r μ α g
    obtain ⟨Mw, _, hw_bound⟩ := norm_inhomNeutralSol_le A B F hα0 hT hμ_scale hr hg_meas hg_bound
    have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo 0 T)) := by
      simpa [w] using aestronglyMeasurable_inhomNeutralSol_sub A B F hα0 hT hμ_scale hr hg_meas
        hg_bound le_rfl
    have hw_del_meas : ∀ m : Fin d,
        AEStronglyMeasurable (fun s ↦ w (s - r m)) (volume.restrict (Ioo 0 T)) := fun m ↦
      aestronglyMeasurable_inhomNeutralSol_sub A B F hα0 hT hμ_scale hr hg_meas hg_bound
        (hr m).le
    have hw_Ioo_bound : ∀ s ∈ Ioo 0 T, ‖w s‖ ≤ Mw := fun s hs ↦
      hw_bound s ⟨by linarith [hs.1, delayRadius_nonneg r], hs.2.le⟩
    have hw_del_Ioo_bound : ∀ m : Fin d, ∀ s ∈ Ioo 0 T, ‖w (s - r m)‖ ≤ Mw := fun m s hs ↦
      hw_bound (s - r m) ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, hr m]⟩
    have hdelaySum_up : ∀ (m : Fin d) (ι : Fin d → ℕ),
        delaySum r (Function.update ι m (ι m + 1)) = delaySum r ι + r m := by
      intro m ι
      simp only [delaySum_def, Function.update_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hrest : (∑ j ∈ Finset.univ.erase m,
          ((if j = m then ι m + 1 else ι j : ℕ) : ℝ) * r j) =
          ∑ j ∈ Finset.univ.erase m, (ι j : ℝ) * r j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; ring
    have hdelaySum_dn : ∀ (m : Fin d) (ι : Fin d → ℕ), 0 < ι m →
        delaySum r (Function.update ι m (ι m - 1)) = delaySum r ι - r m := by
      intro m ι hm0
      simp only [delaySum_def, Function.update_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [↓reduceIte, Nat.cast_sub (Nat.succ_le_of_lt hm0), Nat.cast_one, sub_mul, one_mul]
      have hrest : (∑ j ∈ Finset.univ.erase m,
          ((if j = m then ι m - 1 else ι j : ℕ) : ℝ) * r j) =
          ∑ j ∈ Finset.univ.erase m, (ι j : ℝ) * r j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; ring
    have hbox_shift : ∀ (m : Fin d) (G : (Fin d → ℕ) → E),
        (∀ ι : Fin d → ℕ, t ≤ delaySum r ι → G ι = 0) →
        (∑ ι ∈ delayBox r T, G (Function.update ι m (ι m + 1))) =
          ∑ ι ∈ delayBox r T, if 0 < ι m then G ι else 0 := by
      intro m G hG0
      have hsub_t : delayBox r t ⊆ delayBox r T :=
        delayBox_subset_of_le (fun j ↦ (hr j).le) ht.2
      rw [← Finset.sum_subset hsub_t fun ι _ hnot ↦ by
            have hlt : t < delaySum r ι := by
              have h := (mem_delayBox_iff hr).not.mp hnot; linarith
            exact hG0 _ (by linarith [hdelaySum_up m ι, hr m]),
          ← Finset.sum_subset hsub_t fun ι _ hnot ↦ by
            have hlt : t < delaySum r ι := by
              have h := (mem_delayBox_iff hr).not.mp hnot; linarith
            simp [hG0 ι hlt.le]]
      rcases le_or_gt t (r m) with htr | hrt
      · have h1 : (∑ ι ∈ delayBox r t, G (Function.update ι m (ι m + 1))) =
            Finset.sum (delayBox r t) fun _ ↦ (0 : E) := by
          refine Finset.sum_congr rfl fun ι _ ↦ hG0 _ ?_
          have := delaySum_nonneg (fun j ↦ (hr j).le) ι
          linarith [hdelaySum_up m ι]
        have h2 : (∑ ι ∈ delayBox r t, if 0 < ι m then G ι else 0) =
            Finset.sum (delayBox r t) fun _ ↦ (0 : E) := by
          refine Finset.sum_congr rfl fun ι hι ↦ ?_
          split_ifs with hm0
          · apply hG0 ι
            have hle_t := (mem_delayBox_iff hr).mp hι
            have hge_r : r m ≤ delaySum r ι := by
              have h1m : (1 : ℝ) * r m ≤ (ι m : ℝ) * r m :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm0) (hr m).le
              exact (by linarith : r m ≤ (ι m : ℝ) * r m).trans
                (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
                  (Finset.mem_univ m))
            linarith
          · rfl
        rw [h1, h2]
      · have hsub_tr : delayBox r (t - r m) ⊆ delayBox r t :=
          delayBox_subset_of_le (fun j ↦ (hr j).le) (by linarith [hr m])
        rw [← Finset.sum_subset hsub_tr fun ι _ hnot ↦ by
          have hlt : t - r m < delaySum r ι := by
            have h := (mem_delayBox_iff hr).not.mp hnot; linarith
          exact hG0 _ (by linarith [hdelaySum_up m ι])]
        let f_up : (Fin d → ℕ) → (Fin d → ℕ) := fun ι ↦ Function.update ι m (ι m + 1)
        have hinj : ∀ ι₁ ∈ delayBox r (t - r m), ∀ ι₂ ∈ delayBox r (t - r m),
            f_up ι₁ = f_up ι₂ → ι₁ = ι₂ := by
          intro ι₁ _ ι₂ _ heq; ext j; have hj := congrFun heq j
          by_cases hjm : j = m
          · subst hjm; simp [f_up] at hj; omega
          · simpa [f_up, hjm] using hj
        rw [← Finset.sum_image hinj]
        have himg_sub : (delayBox r (t - r m)).image f_up ⊆ delayBox r t := by
          intro _ hmem
          rcases Finset.mem_image.mp hmem with ⟨ι, hι, rfl⟩
          rw [mem_delayBox_iff hr] at hι ⊢; linarith [hdelaySum_up m ι]
        rw [← Finset.sum_subset himg_sub fun ι' hι' hnot ↦ by
          by_cases hm0 : 0 < ι' m
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨Function.update ι' m (ι' m - 1), ?_, ?_⟩
            · rw [mem_delayBox_iff hr] at hι' ⊢; linarith [hdelaySum_dn m ι' hm0]
            · ext j; by_cases hjm : j = m
              · subst hjm; simp [f_up]; omega
              · simp [f_up, hjm]
          · rw [ite_eq_right hm0]]
        refine Finset.sum_congr rfl fun ι hι ↦ ?_
        rcases Finset.mem_image.mp hι with ⟨ι₀, _, rfl⟩
        have hpos_up : 0 < f_up ι₀ m := by simp [f_up]
        rw [ite_eq_left hpos_up]
    let kerInt : ℕ → (Fin d → ℕ) → E := fun k ι ↦
      ∫ x in Ioo 0 t,
        ((if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • g x
    have hkerInt_zero : ∀ (k : ℕ) (ι : Fin d → ℕ), t ≤ delaySum r ι → kerInt k ι = 0 := by
      intro k ι hle
      dsimp only [kerInt]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [not_lt.mpr (show t ≤ x + delaySum r ι by linarith [hx.1])]
    have hshift_kerInt : ∀ (k : ℕ) (m : Fin d) (ι : Fin d → ℕ),
        (if r m < t then
          ∫ x in Ioo 0 (t - r m),
            ((if x + delaySum r ι < t - r m then
                (μ (t - r m) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                  Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • g x
        else 0) = kerInt k (Function.update ι m (ι m + 1)) := by
      intro k m ι
      by_cases hrt : r m < t
      · rw [ite_eq_left hrt]
        dsimp only [kerInt]
        have hae_no_lat : ∀ᵐ x ∂volume.restrict (Ioo 0 t),
            x + delaySum r ι ≠ t - r m := by
          rw [ae_iff]
          refine measure_mono_null (fun x (hx_not : ¬ x + delaySum r ι ≠ t - r m) ↦ ?_)
            (measure_singleton (t - r m - delaySum r ι))
          simp only [not_not, mem_singleton_iff] at hx_not ⊢; linarith
        have hcongr_t : (∫ x in Ioo 0 t,
            ((if x + delaySum r (Function.update ι m (ι m + 1)) < t then
                (μ t - μ (x + delaySum r (Function.update ι m (ι m + 1)))) ^
                  ((k : ℝ) * α + α - 1) / Real.Gamma ((k : ℝ) * α + α) else 0) *
              deriv μ x) • g x) =
            ∫ x in Ioo 0 t,
              (Ioo 0 (t - r m)).indicator (fun x ↦
                ((if x + delaySum r ι < t - r m then
                    (μ (t - r m) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                      Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • g x) x := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_no_lat] with x hno hx
          rw [hdelaySum_up m ι]
          by_cases hlt : x + delaySum r ι < t - r m
          · have hmem : x ∈ Ioo 0 (t - r m) :=
              ⟨hx.1, by linarith [delaySum_nonneg (fun j ↦ (hr j).le) ι]⟩
            rw [indicator_of_mem hmem, ite_eq_left hlt,
              ite_eq_left (show x + (delaySum r ι + r m) < t by linarith),
              hμ_shift_sub t (r m) (x + delaySum r ι)]
            ring_nf
          · have hnot_lt2 : ¬ x + (delaySum r ι + r m) < t := by linarith
            rw [ite_eq_right hnot_lt2, zero_mul, zero_smul]
            by_cases hmem : x ∈ Ioo 0 (t - r m)
            · rw [indicator_of_mem hmem, ite_eq_right hlt, zero_mul, zero_smul]
            · rw [indicator_of_notMem hmem]
        rw [hcongr_t, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right (by linarith [hr m]))]
      · rw [ite_eq_right hrt]
        symm
        apply hkerInt_zero
        have := delaySum_nonneg (fun j ↦ (hr j).le) ι
        linarith [hdelaySum_up m ι]
    obtain ⟨hw_t_ser, hsum_t⟩ :=
      inhomNeutralSol_series_pos A B F hα0 hT hμ_scale hr hg_meas hg_bound ht0 ht.2
    have hite_clm : ∀ (P : Prop) [Decidable P] (L : E →L[ℝ] E) (v : E),
        (if P then L else 0) v = if P then L v else 0 := fun P _ L v ↦ by
      split_ifs <;> simp
    have hAm_ser : ∀ m : Fin d,
        A m (w (t - r m)) =
          ∑' k : ℕ, ∑ ι ∈ delayBox r T,
            (if 0 < ι m then A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1))
              else 0) (kerInt k ι) ∧
        Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
          (if 0 < ι m then A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1))
            else 0) (kerInt k ι) := by
      intro m
      dsimp only [w]
      have hterm_eq : ∀ k : ℕ, (∑ ι ∈ delayBox r T,
          A m (delayedMatrixCoeff A B F (k + 1) ι
            (if r m < t then
              ∫ x in Ioo 0 (t - r m),
                ((if x + delaySum r ι < t - r m then
                    (μ (t - r m) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                      Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • g x
            else 0))) =
          ∑ ι ∈ delayBox r T,
            (if 0 < ι m then A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1))
              else 0) (kerInt k ι) := by
        intro k
        simp_rw [hshift_kerInt k m, hite_clm]
        rw [← hbox_shift m
          (fun ι ↦ (A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)))
            (kerInt k ι))
          fun ι hle ↦ by rw [hkerInt_zero k ι hle, map_zero]]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        have hupd_dn : Function.update (Function.update ι m (ι m + 1)) m
            (Function.update ι m (ι m + 1) m - 1) = ι := by
          ext j; by_cases hjm : j = m
          · subst hjm; simp
          · simp [hjm]
        simp [mul_apply_eq_comp]
      by_cases hrt : r m < t
      · obtain ⟨hw_del_eq, hsum_del⟩ := inhomNeutralSol_series_pos A B F hα0 hT hμ_scale hr
          hg_meas hg_bound (sub_pos.mpr hrt) (by linarith [ht.2, hr m])
        have hsum_Am : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            A m (delayedMatrixCoeff A B F (k + 1) ι
              (if r m < t then
                ∫ x in Ioo 0 (t - r m),
                  ((if x + delaySum r ι < t - r m then
                      (μ (t - r m) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                        Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • g x
              else 0)) := by
          refine (hsum_del.map (A m) (A m).continuous).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]
          simp_rw [ite_eq_left hrt, map_sum]
        refine ⟨?_, hsum_Am.congr hterm_eq⟩
        rw [hw_del_eq, ← (hsum_del.hasSum.map (A m) (A m).continuous).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [map_sum]
        have h' := hterm_eq k
        simp_rw [ite_eq_left hrt] at h'
        exact h'
      · have hzero_term : ∀ k : ℕ, (∑ ι ∈ delayBox r T,
            (if 0 < ι m then A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1))
              else 0) (kerInt k ι)) = 0 := fun k ↦ by
          rw [← hterm_eq k]; simp [ite_eq_right hrt]
        refine ⟨?_, (summable_zero (α := E)).congr fun k ↦ (hzero_term k).symm⟩
        rw [inhomNeutralSol_of_nonpos A B F r μ α g (sub_nonpos.mpr (not_lt.mp hrt)), map_zero]
        exact ((tsum_congr hzero_term).trans tsum_zero).symm
    have hlhs_ser : neutralDiff r A w t =
        ∑' k : ℕ, ∑ ι ∈ delayBox r T,
          (delayedMatrixCoeff A B F (k + 1) ι -
            ∑ m : Fin d, if 0 < ι m then
              A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
            (kerInt k ι) := by
      rw [neutralDiff_def]
      change inhomNeutralSol A B F r μ α g t - ∑ m : Fin d, A m (w (t - r m)) = _
      rw [hw_t_ser]
      simp_rw [fun m ↦ (hAm_ser m).1]
      rw [← tsum_finset_sum_rep Finset.univ fun m _ ↦ (hAm_ser m).2,
        ← Summable.tsum_sub hsum_t (summable_sum fun m _ ↦ (hAm_ser m).2)]
      refine tsum_congr fun k ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      dsimp only [kerInt]
      simp [sub_apply, sum_apply]
    have hsum_lhs_ser : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        (delayedMatrixCoeff A B F (k + 1) ι -
          ∑ m : Fin d, if 0 < ι m then
            A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
          (kerInt k ι) := by
      refine (hsum_t.sub (summable_sum (s := Finset.univ) fun m _ ↦ (hAm_ser m).2)).congr
        fun k ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      dsimp only [kerInt]
      simp [sub_apply, sum_apply]
    rw [hlhs_ser, hsum_lhs_ser.tsum_eq_zero_add]
    have hk0_eq : (∑ ι ∈ delayBox r T,
        (delayedMatrixCoeff A B F (0 + 1) ι -
          ∑ m : Fin d, if 0 < ι m then
            A m * delayedMatrixCoeff A B F (0 + 1) (Function.update ι m (ι m - 1)) else 0)
          (kerInt 0 ι)) = psiRiemannLiouvilleIntegral α 0 μ g t := by
      have h0_mem : (0 : Fin d → ℕ) ∈ delayBox r T :=
        (mem_delayBox_iff hr).mpr (by simp [hT])
      refine (Finset.sum_eq_single 0 (fun ι _ hι0 ↦ ?_) (fun hnot ↦ absurd h0_mem hnot)).trans ?_
      · rw [zero_add, delayedMatrixCoeff_one_neutral_sub, ite_eq_right hι0]; simp
      · rw [zero_add, delayedMatrixCoeff_one_neutral_sub, ite_eq_left rfl,
          one_apply_eq_self, psiRiemannLiouvilleIntegral_def]
        dsimp only [kerInt]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [delaySum_zero, add_zero, ite_eq_left hx.2, Nat.cast_zero, zero_mul, zero_add]
    have hk_succ_eq : ∀ k : ℕ, (∑ ι ∈ delayBox r T,
        (delayedMatrixCoeff A B F (k + 1 + 1) ι -
          ∑ m : Fin d, if 0 < ι m then
            A m * delayedMatrixCoeff A B F (k + 1 + 1) (Function.update ι m (ι m - 1)) else 0)
          (kerInt (k + 1) ι)) =
        (∑ ι ∈ delayBox r T,
          (B * delayedMatrixCoeff A B F (k + 1) ι) (kerInt (k + 1) ι)) +
        ∑ m : Fin d, ∑ ι ∈ delayBox r T,
          (if 0 < ι m then
            F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
            (kerInt (k + 1) ι) := by
      intro k
      simp_rw [delayedMatrixCoeff_neutral_sub A B F (k := k + 1) (Nat.succ_pos k),
        add_apply, sum_apply]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hint_g_rl : PsiRiemannLiouvilleIntegrable α 0 μ g t :=
      psiRiemannLiouvilleIntegrable_of_bounded hα0 hμ_scale hg_meas hg_bound ht
    have hint_w_rl : PsiRiemannLiouvilleIntegrable α 0 μ w t :=
      psiRiemannLiouvilleIntegrable_of_bounded hα0 hμ_scale hw_meas hw_Ioo_bound ht
    have hint_del_rl : ∀ m : Fin d,
        PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ w (s - r m)) t := fun m ↦
      psiRiemannLiouvilleIntegrable_of_bounded hα0 hμ_scale (hw_del_meas m)
        (hw_del_Ioo_bound m) ht
    have hint_F_rl : ∀ m : Fin d,
        PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ F m (w (s - r m))) t := by
      intro m
      have h1 := hint_del_rl m
      rw [psiRiemannLiouvilleIntegrable_iff] at h1 ⊢
      exact IntegrableOn.congr_fun ((F m).integrable_comp h1)
        (fun _ _ ↦ (F m).map_smul _ _) measurableSet_Ioo
    have hsum_F_int : ∀ s_fin : Finset (Fin d),
        PsiRiemannLiouvilleIntegrable α 0 μ
          (fun s ↦ ∑ m ∈ s_fin, F m (w (s - r m))) t := by
      intro s_fin
      induction s_fin using Finset.induction_on with
      | empty => exact psiRiemannLiouvilleIntegrable_zero α 0 μ t
      | @insert a S ha ih =>
        have heq : (fun s ↦ ∑ m ∈ insert a S, F m (w (s - r m))) =
            (fun s ↦ F a (w (s - r a))) + fun s ↦ ∑ m ∈ S, F m (w (s - r m)) := by
          ext s; simp [Finset.sum_insert ha]
        rw [heq]; exact (hint_F_rl a).add ih
    have hsum_F_rl : psiRiemannLiouvilleIntegral α 0 μ
        (fun s ↦ ∑ m : Fin d, F m (w (s - r m))) t =
        ∑ m : Fin d, F m (psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t) := by
      have hrec : ∀ s_fin : Finset (Fin d),
          psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ ∑ m ∈ s_fin, F m (w (s - r m))) t =
            ∑ m ∈ s_fin, F m (psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t) := by
        intro s_fin
        induction s_fin using Finset.induction_on with
        | empty => exact psiRiemannLiouvilleIntegral_zero α 0 μ t
        | @insert a S ha ih =>
          have heq : (fun s ↦ ∑ m ∈ insert a S, F m (w (s - r m))) =
              (fun s ↦ F a (w (s - r a))) + fun s ↦ ∑ m ∈ S, F m (w (s - r m)) := by
            ext s; simp [Finset.sum_insert ha]
          rw [heq, psiRiemannLiouvilleIntegral_add (hint_F_rl a) (hsum_F_int S),
            Finset.sum_insert ha, ih]
          congr 1
          rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def,
            ← (F a).integral_comp_comm (hint_del_rl a)]
          refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
      exact hrec Finset.univ
    have hrhs_split : psiRiemannLiouvilleIntegral α 0 μ (neutralLinearRhs r B F g w) t =
        psiRiemannLiouvilleIntegral α 0 μ g t +
          B (psiRiemannLiouvilleIntegral α 0 μ w t) +
          ∑ m : Fin d, F m (psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t) := by
      have heq_fn : neutralLinearRhs r B F g w =
          (g + fun s ↦ B (w s)) + fun s ↦ ∑ m : Fin d, F m (w (s - r m)) := by
        ext s; simp only [neutralLinearRhs_def, Pi.add_apply]; abel
      have hint_B_rl : PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ B (w s)) t := by
        have h1 := hint_w_rl; rw [psiRiemannLiouvilleIntegrable_iff] at h1 ⊢
        exact IntegrableOn.congr_fun (B.integrable_comp h1)
          (fun _ _ ↦ B.map_smul _ _) measurableSet_Ioo
      rw [heq_fn, psiRiemannLiouvilleIntegral_add (hint_g_rl.add hint_B_rl) (hsum_F_int _),
        psiRiemannLiouvilleIntegral_add hint_g_rl hint_B_rl, hsum_F_rl]
      congr 1; congr 1
      rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def,
        ← B.integral_comp_comm hint_w_rl]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
    have hB_ser : B (psiRiemannLiouvilleIntegral α 0 μ w t) =
        ∑' k : ℕ, ∑ ι ∈ delayBox r T,
          (B * delayedMatrixCoeff A B F (k + 1) ι) (kerInt (k + 1) ι) := by
      have hser_w := psiRiemannLiouvilleIntegral_inhomNeutralSol_series A B F hα0 hα1 hα0 hT
        hμ_scale hr hg_meas hg_bound ht
      have hsum_B : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
          delayedMatrixCoeff A B F (k + 1) ι (kerInt (k + 1) ι) := by
        refine (summable_delayedMatrixCoeff_shifted_ker A B F hα0 (by positivity : 0 < 2 * α) hT
          hμ_scale hr hg_meas hg_bound ht).congr fun k ↦ ?_
        dsimp only [kerInt]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
        have hk1 : (k : ℝ) * α + 2 * α - 1 = ((k + 1 : ℕ) : ℝ) * α + α - 1 := by
          push_cast; ring
        have hk2 : (k : ℝ) * α + 2 * α = ((k + 1 : ℕ) : ℝ) * α + α := by
          push_cast; ring
        rw [hk1, hk2]
      rw [hser_w]
      have heq_k : (∑' k : ℕ, ∑ ι ∈ delayBox r T,
          delayedMatrixCoeff A B F (k + 1) ι
            (∫ x in Ioo 0 t,
              ((if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α + α - 1) /
                    Real.Gamma ((k : ℝ) * α + α + α) else 0) * deriv μ x) • g x)) =
          ∑' k : ℕ, ∑ ι ∈ delayBox r T,
            delayedMatrixCoeff A B F (k + 1) ι (kerInt (k + 1) ι) := by
        refine tsum_congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
        congr 1; dsimp only [kerInt]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        have hk_eq1 : (k : ℝ) * α + α + α - 1 = ((k + 1 : ℕ) : ℝ) * α + α - 1 := by
          push_cast; ring
        have hk_eq2 : (k : ℝ) * α + α + α = ((k + 1 : ℕ) : ℝ) * α + α := by
          push_cast; ring
        rw [hk_eq1, hk_eq2]
      rw [heq_k, ← (hsum_B.hasSum.map B B.continuous).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      simp
    have hFm_ser : ∀ m : Fin d,
        F m (psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t) =
          ∑' k : ℕ, ∑ ι ∈ delayBox r T,
            (if 0 < ι m then
              F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
              (kerInt (k + 1) ι) ∧
        Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
          (if 0 < ι m then
            F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
            (kerInt (k + 1) ι) := by
      intro m
      have hterm_eq : ∀ k : ℕ, (∑ ι ∈ delayBox r T,
          F m (delayedMatrixCoeff A B F (k + 1) ι
            (if r m < t then
              ∫ x in Ioo 0 (t - r m),
                ((if x + delaySum r ι < t - r m then
                    (μ (t - r m) - μ (x + delaySum r ι)) ^
                      (((k + 1 : ℕ) : ℝ) * α + α - 1) /
                      Real.Gamma (((k + 1 : ℕ) : ℝ) * α + α) else 0) * deriv μ x) • g x
            else 0))) =
          ∑ ι ∈ delayBox r T,
            (if 0 < ι m then
              F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
              (kerInt (k + 1) ι) := by
        intro k
        simp_rw [hshift_kerInt (k + 1) m, hite_clm]
        rw [← hbox_shift m
          (fun ι ↦ (F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)))
            (kerInt (k + 1) ι))
          fun ι hle ↦ by rw [hkerInt_zero (k + 1) ι hle, map_zero]]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        have hupd_dn : Function.update (Function.update ι m (ι m + 1)) m
            (Function.update ι m (ι m + 1) m - 1) = ι := by
          ext j; by_cases hjm : j = m
          · subst hjm; simp
          · simp [hjm]
        simp [mul_apply_eq_comp]
      by_cases hrt : r m < t
      · have hrl_shift : psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t =
            psiRiemannLiouvilleIntegral α 0 μ w (t - r m) := by
          have hsplit : Ioo 0 t = Ioo 0 (r m) ∪ Ico (r m) t := by
            ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
            · rintro ⟨h0, hst⟩; rcases lt_or_ge s (r m) with hlt | hge
              · exact Or.inl ⟨h0, hlt⟩
              · exact Or.inr ⟨hge, hst⟩
            · rintro (⟨h0, hlt⟩ | ⟨hge, hst⟩)
              · exact ⟨h0, hlt.trans hrt⟩
              · exact ⟨(hr m).trans_le hge, hst⟩
          have hint_all := hint_del_rl m
          rw [psiRiemannLiouvilleIntegrable_iff] at hint_all
          have hint_all' : IntegrableOn
              (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • w (s - r m))
              (Ioo 0 (r m) ∪ Ico (r m) t) := hsplit ▸ hint_all
          rw [psiRiemannLiouvilleIntegral_def, hsplit, setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (r m)) (h2 : _ ∈ Ico (r m) t) ↦
              not_lt.mpr h2.1 h1.2) measurableSet_Ico
            (hint_all'.mono_set subset_union_left) (hint_all'.mono_set subset_union_right)]
          have hz : ∫ s in Ioo 0 (r m),
              (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • w (s - r m) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              simp [w, inhomNeutralSol_of_nonpos A B F r μ α g (sub_nonpos.mpr hs.2.le)]
          rw [hz, zero_add, psiRiemannLiouvilleIntegral_def]
          have hind_shift : (Ico (r m) t).indicator
              (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • w (s - r m)) =
              fun s ↦ (Ico 0 (t - r m)).indicator
                (fun u ↦ (((μ (t - r m) - μ u) ^ (α - 1) / Real.Gamma α) * deriv μ u) • w u)
                (s - r m) := by
            ext s
            by_cases hs : s ∈ Ico (r m) t
            · have hu : s - r m ∈ Ico 0 (t - r m) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
              rw [indicator_of_mem hs, indicator_of_mem hu, hμ_der s, hμ_der (s - r m),
                hμ_shift_sub t (r m) (s - r m), sub_add_cancel]
            · have hu : s - r m ∉ Ico 0 (t - r m) :=
                fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [indicator_of_notMem hs, indicator_of_notMem hu]
          rw [← integral_indicator measurableSet_Ico, hind_shift,
            MeasureTheory.integral_sub_right_eq_self, integral_indicator measurableSet_Ico,
            integral_Ico_eq_integral_Ioo]
        have hsum_del_2α : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            delayedMatrixCoeff A B F (k + 1) ι
              (if r m < t then
                ∫ x in Ioo 0 (t - r m),
                  ((if x + delaySum r ι < t - r m then
                      (μ (t - r m) - μ (x + delaySum r ι)) ^
                        (((k + 1 : ℕ) : ℝ) * α + α - 1) /
                        Real.Gamma (((k + 1 : ℕ) : ℝ) * α + α) else 0) * deriv μ x) • g x
              else 0) := by
          refine (summable_delayedMatrixCoeff_shifted_ker A B F hα0 (by positivity : 0 < 2 * α) hT
            hμ_scale hr hg_meas hg_bound ⟨(sub_pos.mpr hrt).le, by linarith [ht.2, hr m]⟩).congr
            fun k ↦ ?_
          refine Finset.sum_congr rfl fun ι _ ↦ ?_
          rw [ite_eq_left hrt]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
          have hk1 : (k : ℝ) * α + 2 * α - 1 = ((k + 1 : ℕ) : ℝ) * α + α - 1 := by
            push_cast; ring
          have hk2 : (k : ℝ) * α + 2 * α = ((k + 1 : ℕ) : ℝ) * α + α := by
            push_cast; ring
          rw [hk1, hk2]
        have hsum_Fm : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            F m (delayedMatrixCoeff A B F (k + 1) ι
              (if r m < t then
                ∫ x in Ioo 0 (t - r m),
                  ((if x + delaySum r ι < t - r m then
                      (μ (t - r m) - μ (x + delaySum r ι)) ^
                        (((k + 1 : ℕ) : ℝ) * α + α - 1) /
                        Real.Gamma (((k + 1 : ℕ) : ℝ) * α + α) else 0) * deriv μ x) • g x
              else 0)) := by
          refine (hsum_del_2α.map (F m) (F m).continuous).congr fun k ↦ ?_
          dsimp only [Function.comp_apply]
          rw [map_sum]
        have hser_del := psiRiemannLiouvilleIntegral_inhomNeutralSol_series A B F hα0 hα1 hα0 hT
          hμ_scale hr hg_meas hg_bound ⟨(sub_pos.mpr hrt).le, by linarith [ht.2, hr m]⟩
        refine ⟨?_, hsum_Fm.congr hterm_eq⟩
        rw [hrl_shift, hser_del]
        have heq_k : (∑' k : ℕ, ∑ ι ∈ delayBox r T,
            delayedMatrixCoeff A B F (k + 1) ι
              (∫ x in Ioo 0 (t - r m),
                ((if x + delaySum r ι < t - r m then
                    (μ (t - r m) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α + α - 1) /
                      Real.Gamma ((k : ℝ) * α + α + α) else 0) * deriv μ x) • g x)) =
            ∑' k : ℕ, ∑ ι ∈ delayBox r T,
              delayedMatrixCoeff A B F (k + 1) ι
                (if r m < t then
                  ∫ x in Ioo 0 (t - r m),
                    ((if x + delaySum r ι < t - r m then
                        (μ (t - r m) - μ (x + delaySum r ι)) ^
                          (((k + 1 : ℕ) : ℝ) * α + α - 1) /
                          Real.Gamma (((k + 1 : ℕ) : ℝ) * α + α) else 0) * deriv μ x) • g x
                else 0) := by
          refine tsum_congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
          rw [ite_eq_left hrt]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
          have hk_eq1 : (k : ℝ) * α + α + α - 1 = ((k + 1 : ℕ) : ℝ) * α + α - 1 := by
            push_cast; ring
          have hk_eq2 : (k : ℝ) * α + α + α = ((k + 1 : ℕ) : ℝ) * α + α := by
            push_cast; ring
          rw [hk_eq1, hk_eq2]
        rw [heq_k, ← (hsum_del_2α.hasSum.map (F m) (F m).continuous).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [map_sum]
        exact hterm_eq k
      · have hzero_term : ∀ k : ℕ, (∑ ι ∈ delayBox r T,
            (if 0 < ι m then
              F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0)
              (kerInt (k + 1) ι)) = 0 := fun k ↦ by
          rw [← hterm_eq k]; simp [ite_eq_right hrt]
        have hrl_zero : psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ w (s - r m)) t = 0 :=
          (psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ by
            simp [w, inhomNeutralSol_of_nonpos A B F r μ α g
              (sub_nonpos.mpr (hs.2.le.trans (not_lt.mp hrt)))]).trans
            (psiRiemannLiouvilleIntegral_zero α 0 μ t)
        refine ⟨?_, (summable_zero (α := E)).congr fun k ↦ (hzero_term k).symm⟩
        rw [hrl_zero, map_zero]
        exact ((tsum_congr hzero_term).trans tsum_zero).symm
    have hsum_B_full : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        (B * delayedMatrixCoeff A B F (k + 1) ι) (kerInt (k + 1) ι) := by
      refine ((summable_delayedMatrixCoeff_shifted_ker A B F hα0 (by positivity : 0 < 2 * α) hT
        hμ_scale hr hg_meas hg_bound ht).map B B.continuous).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, kerInt]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      have hk1 : (k : ℝ) * α + 2 * α - 1 = ((k + 1 : ℕ) : ℝ) * α + α - 1 := by
        push_cast; ring
      have hk2 : (k : ℝ) * α + 2 * α = ((k + 1 : ℕ) : ℝ) * α + α := by
        push_cast; ring
      rw [mul_apply_eq_comp]; congr 2
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      rw [hk1, hk2]
    rw [hk0_eq, hrhs_split, hB_ser]
    simp_rw [fun m ↦ (hFm_ser m).1]
    rw [← tsum_finset_sum_rep Finset.univ fun m _ ↦ (hFm_ser m).2, add_assoc,
      ← Summable.tsum_add hsum_B_full (summable_sum fun m _ ↦ (hFm_ser m).2)]
    congr 1
    exact tsum_congr hk_succ_eq

omit [CompleteSpace E] in
private lemma norm_psiRiemannLiouvilleIntegral_sub_le {α T Mf : ℝ} {μ : ℝ → ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ s ∈ Ioo 0 T, ‖f s‖ ≤ Mf) {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
    (hxy : x ≤ y) :
    ‖psiRiemannLiouvilleIntegral α 0 μ f y - psiRiemannLiouvilleIntegral α 0 μ f x‖ ≤
      (2 * max 0 Mf / Real.Gamma (α + 1)) * (μ y - μ x) ^ α := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hMf : 0 ≤ max 0 Mf := le_max_left 0 Mf
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hα0.ne']
  · rcases hx.1.eq_or_lt with rfl | hx0
    · have hμ_y := hμ.mono (Icc_subset_Icc_right hy.2)
      have h0 : psiRiemannLiouvilleIntegral α 0 μ f 0 = 0 := by
        simp
      rw [h0, sub_zero]
      refine (norm_psiRiemannLiouvilleIntegral_le hα0 hy.1 hμ_y fun s hs ↦
        (hf_bound s ⟨hs.1, hs.2.trans_le hy.2⟩).trans (le_max_right 0 Mf)).trans ?_
      have hpow_nn : 0 ≤ (μ y - μ 0) ^ α :=
        Real.rpow_nonneg (sub_nonneg.mpr (hμ_mono hx hy hy.1)) _
      have hnum_le : max 0 Mf * (μ y - μ 0) ^ α / Real.Gamma (α + 1) ≤
          2 * max 0 Mf * (μ y - μ 0) ^ α / Real.Gamma (α + 1) :=
        div_le_div_of_nonneg_right (by nlinarith) hG1_pos.le
      exact hnum_le.trans_eq (by ring)
    · have hμ_x := hμ.mono (Icc_subset_Icc_right hx.2)
      have hμ_y := hμ.mono (Icc_subset_Icc_right hy.2)
      have hμ_xy := hμ.mono (Icc_subset_Icc hx.1 hy.2)
      have hint_f : ∀ z ∈ Icc 0 T,
          IntegrableOn (fun s ↦ (((μ z - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)
            (Ioo 0 z) := fun z hz ↦
        psiRiemannLiouvilleIntegrable_of_bounded hα0 hμ hf_meas hf_bound hz
      have hsplit : Ioo 0 y = Ioo 0 x ∪ Ico x y := by
        ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
        · rintro ⟨h0, hsy⟩; rcases lt_or_ge s x with hsx | hsx
          · exact Or.inl ⟨h0, hsx⟩
          · exact Or.inr ⟨hsx, hsy⟩
        · rintro (⟨h0, hsx⟩ | ⟨hsx, hsy⟩)
          · exact ⟨h0, hsx.trans hlt⟩
          · exact ⟨hx0.trans_le hsx, hsy⟩
      have hy_all : IntegrableOn
          (fun s ↦ (((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)
          (Ioo 0 x ∪ Ico x y) := hsplit ▸ hint_f y hy
      rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, hsplit,
        setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 x) (h2 : _ ∈ Ico x y) ↦ not_lt.mpr h2.1 h1.2)
          measurableSet_Ico (hy_all.mono_set subset_union_left)
          (hy_all.mono_set subset_union_right),
        integral_Ico_eq_integral_Ioo, add_sub_right_comm,
        ← integral_sub (hy_all.mono_set subset_union_left) (hint_f x hx)]
      have hIxy : ‖∫ s in Ioo x y, (((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s‖ ≤
          max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) := by
        rw [← psiRiemannLiouvilleIntegral_def]
        exact norm_psiRiemannLiouvilleIntegral_le hα0 hlt.le hμ_xy fun s hs ↦
          (hf_bound s ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩).trans (le_max_right 0 Mf)
      have hker_y_x : IntegrableOn
          (fun s ↦ ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) (Ioo 0 x) := by
        have hc1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hμ_y
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 y))
        rw [psiRiemannLiouvilleIntegrable_iff] at hc1
        refine (hc1.mono_set (Ioo_subset_Ioo_right hlt.le)).congr_fun (fun s _ ↦ ?_)
          measurableSet_Ioo
        simp [smul_eq_mul]
      have hker_x_x : IntegrableOn
          (fun s ↦ ((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) (Ioo 0 x) := by
        have hc1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hμ_x
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 x))
        rw [psiRiemannLiouvilleIntegrable_iff] at hc1
        refine hc1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
        simp [smul_eq_mul]
      have hI0x : ‖∫ s in Ioo 0 x,
            ((((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
             (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)‖ ≤
          max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) := by
        calc ‖∫ s in Ioo 0 x,
                ((((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
                 (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)‖
            ≤ ∫ s in Ioo 0 x,
                ‖(((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
                 (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioo 0 x,
                (((μ x - μ s) ^ (α - 1) - (μ y - μ s) ^ (α - 1)) / Real.Gamma α * deriv μ s) *
                  max 0 Mf := by
              refine setIntegral_mono_on
                ((hy_all.mono_set subset_union_left).sub (hint_f x hx)).norm
                (IntegrableOn.congr_fun ((hker_x_x.sub hker_y_x).mul_const (max 0 Mf))
                  (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo)
                measurableSet_Ioo fun s hs ↦ ?_
              have hdiff_nn : 0 ≤ ((μ x - μ s) ^ (α - 1) - (μ y - μ s) ^ (α - 1)) /
                  Real.Gamma α * deriv μ s := by
                refine mul_nonneg (div_nonneg (sub_nonneg.mpr ?_) hG_pos.le)
                  (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans hx.2⟩).le
                exact Real.rpow_le_rpow_of_nonpos
                  (sub_pos.mpr (hμ.strictMonoOn ⟨hs.1.le, hs.2.le.trans hx.2⟩ hx hs.2))
                  (sub_le_sub_right (hμ_mono hx hy hlt.le) _) (by linarith)
              have hvec : (((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
                  (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s =
                  (-(((μ x - μ s) ^ (α - 1) - (μ y - μ s) ^ (α - 1)) /
                    Real.Gamma α * deriv μ s)) • f s := by
                rw [← sub_smul]; congr 1; ring
              rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_left
                ((hf_bound s ⟨hs.1, hs.2.trans_le hx.2⟩).trans (le_max_right 0 Mf)) hdiff_nn
          _ = (∫ s in Ioo 0 x,
                (((μ x - μ s) ^ (α - 1) - (μ y - μ s) ^ (α - 1)) / Real.Gamma α * deriv μ s)) *
                max 0 Mf := integral_mul_const _ _
          _ ≤ max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) := by
              have hsub_eq : (∫ s in Ioo 0 x,
                  (((μ x - μ s) ^ (α - 1) - (μ y - μ s) ^ (α - 1)) / Real.Gamma α * deriv μ s)) =
                  (∫ s in Ioo 0 x, ((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) -
                    ∫ s in Ioo 0 x, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s := by
                rw [← integral_sub hker_x_x hker_y_x]
                exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
              have hx_val : (∫ s in Ioo 0 x, ((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) =
                  (μ x - μ 0) ^ α / Real.Gamma (α + 1) := by
                simpa [psiRiemannLiouvilleIntegral_def] using
                  psiRiemannLiouvilleIntegral_const hα0 hx.1 hμ_x (1 : ℝ)
              have hy_val_all :
                  (∫ s in Ioo 0 y, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) =
                  (μ y - μ 0) ^ α / Real.Gamma (α + 1) := by
                simpa [psiRiemannLiouvilleIntegral_def] using
                  psiRiemannLiouvilleIntegral_const hα0 hy.1 hμ_y (1 : ℝ)
              have hy_val_xy :
                  (∫ s in Ioo x y, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) =
                  (μ y - μ x) ^ α / Real.Gamma (α + 1) := by
                simpa [psiRiemannLiouvilleIntegral_def] using
                  psiRiemannLiouvilleIntegral_const hα0 hlt.le hμ_xy (1 : ℝ)
              have hy_split :
                  (∫ s in Ioo 0 y, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) =
                  (∫ s in Ioo 0 x, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) +
                    ∫ s in Ioo x y, ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s := by
                have hc1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hμ_y
                  (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 y))
                rw [psiRiemannLiouvilleIntegrable_iff] at hc1
                have hc1' : IntegrableOn
                    (fun s ↦ ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) (Ioo 0 y) :=
                  hc1.congr_fun (fun _ _ ↦ by simp [smul_eq_mul]) measurableSet_Ioo
                rw [hsplit] at hc1' ⊢
                rw [setIntegral_union
                  (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 x) (h2 : _ ∈ Ico x y) ↦
                    not_lt.mpr h2.1 h1.2) measurableSet_Ico
                  (hc1'.mono_set subset_union_left) (hc1'.mono_set subset_union_right),
                  integral_Ico_eq_integral_Ioo]
              have hpow_le : (μ x - μ 0) ^ α ≤ (μ y - μ 0) ^ α :=
                Real.rpow_le_rpow
                  (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) hx hx.1))
                  (sub_le_sub_right (hμ_mono hx hy hlt.le) _) hα0.le
              rw [hsub_eq, hx_val, show (∫ s in Ioo 0 x,
                  ((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) =
                  (μ y - μ 0) ^ α / Real.Gamma (α + 1) - (μ y - μ x) ^ α / Real.Gamma (α + 1) by
                linarith [hy_val_all, hy_val_xy, hy_split]]
              have hnum : (μ x - μ 0) ^ α / Real.Gamma (α + 1) -
                  ((μ y - μ 0) ^ α / Real.Gamma (α + 1) - (μ y - μ x) ^ α / Real.Gamma (α + 1)) ≤
                  (μ y - μ x) ^ α / Real.Gamma (α + 1) := by
                have hdiv : (μ x - μ 0) ^ α / Real.Gamma (α + 1) ≤
                    (μ y - μ 0) ^ α / Real.Gamma (α + 1) :=
                  div_le_div_of_nonneg_right hpow_le hG1_pos.le
                linarith
              calc ((μ x - μ 0) ^ α / Real.Gamma (α + 1) -
                      ((μ y - μ 0) ^ α / Real.Gamma (α + 1) -
                        (μ y - μ x) ^ α / Real.Gamma (α + 1))) * max 0 Mf
                  ≤ ((μ y - μ x) ^ α / Real.Gamma (α + 1)) * max 0 Mf :=
                    mul_le_mul_of_nonneg_right hnum hMf
                _ = max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) := by ring
      calc ‖(∫ s in Ioo 0 x,
                ((((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
                 (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)) +
              ∫ s in Ioo x y, (((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s‖
          ≤ ‖∫ s in Ioo 0 x,
                ((((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s -
                 (((μ x - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s)‖ +
              ‖∫ s in Ioo x y, (((μ y - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f s‖ :=
            norm_add_le _ _
        _ ≤ max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) +
              max 0 Mf * (μ y - μ x) ^ α / Real.Gamma (α + 1) := add_le_add hI0x hIxy
        _ = (2 * max 0 Mf / Real.Gamma (α + 1)) * (μ y - μ x) ^ α := by ring

omit [CompleteSpace E] in
private lemma continuousOn_psiRiemannLiouvilleIntegral_of_bounded {α T Mf : ℝ} {μ : ℝ → ℝ}
    {f : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ s ∈ Ioo 0 T, ‖f s‖ ≤ Mf) :
    ContinuousOn (psiRiemannLiouvilleIntegral α 0 μ f) (Icc 0 T) := by
  let C := 2 * max 0 Mf / Real.Gamma (α + 1)
  have hdiff_bound : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      ‖psiRiemannLiouvilleIntegral α 0 μ f y - psiRiemannLiouvilleIntegral α 0 μ f x‖ ≤
        C * |μ y - μ x| ^ α := by
    intro x hx y hy
    rcases le_or_gt x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn hx hy hxy))]
      exact norm_psiRiemannLiouvilleIntegral_sub_le hα0 hα1 hT hμ hf_meas hf_bound hx hy hxy
    · rw [norm_sub_rev, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn hy hx hyx.le))]
      exact norm_psiRiemannLiouvilleIntegral_sub_le hα0 hα1 hT hμ hf_meas hf_bound hy hx hyx.le
  have hcont_rhs : ∀ x ∈ Icc 0 T, ContinuousOn (fun y ↦ C * |μ y - μ x| ^ α) (Icc 0 T) :=
    fun x _ ↦ continuousOn_const.mul
      (((hμ.continuousOn.sub continuousOn_const).abs).rpow_const
        fun _ _ ↦ Or.inr hα0.le)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hcont_rhs x hx) x hx ε hε
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  have hlt := hball y hy hdist
  rw [sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg zero_le_two (le_max_left 0 Mf))
        (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg (abs_nonneg _) _))] at hlt
  rw [dist_eq_norm]
  exact (hdiff_bound x hx y hy).trans_lt hlt

/-- Continuity on `[-r, T]` of `inhomNeutralSol A B F r μ α g` for any bounded
`AEStronglyMeasurable` forcing `g` on `(0, T)` and any strictly increasing affine scale `μ`. -/
theorem continuousOn_inhomNeutralSol {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bound : ∀ x ∈ Ioo 0 T, ‖g x‖ ≤ Mh) :
    ContinuousOn (inhomNeutralSol A B F r μ α g) (Icc (-delayRadius r) T) := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  let w := inhomNeutralSol A B F r μ α g
  obtain ⟨Mw, _, hw_bound⟩ := norm_inhomNeutralSol_le A B F hα0 hT hμ_scale hr hg_meas hg_bound
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo 0 T)) := by
    simpa [w] using aestronglyMeasurable_inhomNeutralSol_sub A B F hα0 hT hμ_scale hr hg_meas
      hg_bound le_rfl
  have hw_del_meas : ∀ m : Fin d,
      AEStronglyMeasurable (fun s ↦ w (s - r m)) (volume.restrict (Ioo 0 T)) := fun m ↦
    aestronglyMeasurable_inhomNeutralSol_sub A B F hα0 hT hμ_scale hr hg_meas hg_bound (hr m).le
  have hrhs_meas : AEStronglyMeasurable (neutralLinearRhs r B F g w)
      (volume.restrict (Ioo 0 T)) :=
    ((B.continuous.comp_aestronglyMeasurable hw_meas).add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
        (F m).continuous.comp_aestronglyMeasurable (hw_del_meas m))).add hg_meas
  let Mf := (‖B‖ + ∑ m : Fin d, ‖F m‖) * Mw + max 0 Mh
  have hrhs_bound : ∀ s ∈ Ioo 0 T, ‖neutralLinearRhs r B F g w s‖ ≤ Mf := by
    intro s hs
    rw [neutralLinearRhs_def]
    have h1 := (B.le_opNorm (w s)).trans (mul_le_mul_of_nonneg_left
      (hw_bound s ⟨by linarith [hs.1, delayRadius_nonneg r], hs.2.le⟩) (norm_nonneg B))
    have h2 : ‖∑ m : Fin d, F m (w (s - r m))‖ ≤ (∑ m : Fin d, ‖F m‖) * Mw :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ ((F m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hw_bound (s - r m)
          ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, hr m]⟩)
          (norm_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)
    have htri : ‖B (w s) + ∑ m : Fin d, F m (w (s - r m))‖ + ‖g s‖ ≤
        ‖B (w s)‖ + ‖∑ m : Fin d, F m (w (s - r m))‖ + ‖g s‖ := by
      linarith [norm_add_le (B (w s)) (∑ m : Fin d, F m (w (s - r m)))]
    calc ‖B (w s) + ∑ m : Fin d, F m (w (s - r m)) + g s‖
        ≤ ‖B (w s) + ∑ m : Fin d, F m (w (s - r m))‖ + ‖g s‖ := norm_add_le _ _
      _ ≤ ‖B (w s)‖ + ‖∑ m : Fin d, F m (w (s - r m))‖ + ‖g s‖ := htri
      _ ≤ ‖B‖ * Mw + (∑ m : Fin d, ‖F m‖) * Mw + max 0 Mh :=
          add_le_add (add_le_add h1 h2) ((hg_bound s hs).trans (le_max_right 0 Mh))
      _ = Mf := by dsimp only [Mf]; ring
  let Φ := psiRiemannLiouvilleIntegral α 0 μ (neutralLinearRhs r B F g w)
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    continuousOn_psiRiemannLiouvilleIntegral_of_bounded hα0 hα1 hT hμ_scale hrhs_meas hrhs_bound
  have hw_nonpos : ContinuousOn w (Icc (-delayRadius r) 0) :=
    continuousOn_const.congr fun t ht ↦ inhomNeutralSol_of_nonpos A B F r μ α g ht.2
  have hw_step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      ContinuousOn w (Icc (-delayRadius r) a) →
      (∀ m : Fin d, b - r m ≤ a) →
      ContinuousOn w (Icc (-delayRadius r) b) := by
    intro a b ha hab hbT hw_a hdel_a
    have hw_0b : ContinuousOn w (Icc 0 b) := by
      have hrec_cont : ContinuousOn (fun t ↦ (∑ m : Fin d, A m (w (t - r m))) + Φ t) (Icc 0 b) := by
        refine (continuousOn_finsetSum Finset.univ fun m _ ↦
          (A m).continuous.comp_continuousOn (hw_a.comp (continuousOn_id.sub continuousOn_const)
            fun t ht ↦ by
              dsimp only [Pi.sub_apply, id_eq]
              exact ⟨by linarith [ht.1, le_delayRadius r m],
                by linarith [ht.2, hdel_a m]⟩)).add (hΦ_cont.mono (Icc_subset_Icc_right hbT))
      refine hrec_cont.congr fun t ht ↦ ?_
      have hvol := inhomNeutralSol_volterra A B F hα0 hα1 hT hμ hr hg_meas hg_bound
        ⟨ht.1, ht.2.trans hbT⟩
      rw [neutralDiff_def] at hvol
      exact (eq_add_of_sub_eq hvol).trans (add_comm _ _)
    have hunion : Icc (-delayRadius r) b = Icc (-delayRadius r) 0 ∪ Icc 0 b :=
      (Icc_union_Icc_eq_Icc (neg_nonpos.mpr (delayRadius_nonneg r)) (ha.trans hab)).symm
    rw [hunion]
    exact hw_nonpos.union_of_isClosed hw_0b isClosed_Icc isClosed_Icc
  rcases eq_or_ne d 0 with rfl | hd0
  · exact hw_step le_rfl hT le_rfl hw_nonpos fun m ↦ Fin.elim0 m
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0))
    let δ : ℝ := Finset.univ.inf' hne r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun m _ ↦ hr m
    have hδ_le : ∀ m : Fin d, δ ≤ r m := fun m ↦ Finset.inf'_le r (Finset.mem_univ m)
    have hind : ∀ n : ℕ, ContinuousOn w (Icc (-delayRadius r) (min T ((n : ℝ) * δ))) := by
      intro n
      induction n with
      | zero =>
        simpa [min_eq_right hT] using hw_nonpos
      | succ n ih =>
        have ha0 : 0 ≤ min T ((n : ℝ) * δ) := le_min hT (by positivity)
        have hab : min T ((n : ℝ) * δ) ≤ min T (((n + 1 : ℕ) : ℝ) * δ) :=
          min_le_min_left T (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ_pos.le)
        refine hw_step ha0 hab (min_le_left _ _) ih fun m ↦ ?_
        have h1 : min T (((n + 1 : ℕ) : ℝ) * δ) - r m ≤ T := by
          linarith [hr m, min_le_left T (((n + 1 : ℕ) : ℝ) * δ)]
        have h2 : min T (((n + 1 : ℕ) : ℝ) * δ) - r m ≤ (n : ℝ) * δ := by
          have hle : min T (((n + 1 : ℕ) : ℝ) * δ) ≤ (n : ℝ) * δ + δ :=
            (min_le_right T (((n + 1 : ℕ) : ℝ) * δ)).trans_eq (by push_cast; ring)
          linarith [hδ_le m]
        exact le_min h1 h2
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    have hTN : T ≤ (N : ℝ) * δ := ((div_lt_iff₀ hδ_pos).mp hN).le
    simpa [min_eq_left hTN] using hind N

/-- **Theorem 7** (`\label{thmessential}`, `main.tex:345-351`, repaired): on any strictly
increasing affine scale $\mu(t) = c t + c_0$ ($c > 0$) and for any continuous forcing $g$ on
$[0, T]$, the zero-history $\mu$-Volterra integral trajectory `inhomNeutralSol A B F r μ α g` is
an exact solution of the inhomogeneous linear $\mu$-neutral fractional multi-delayed system with
zero initial history. -/
theorem isLinearNeutralSol_inhom_of_isAffineScale {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F 0 g (inhomNeutralSol A B F r μ α g) := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  obtain ⟨s₀, _, hmax⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr hT) hg.norm
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
    (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hg_bound : ∀ x ∈ Ioo 0 T, ‖g x‖ ≤ ‖g s₀‖ := fun x hx ↦ hmax (Ioo_subset_Icc_self hx)
  rw [isLinearNeutralSol_iff_volterra hα0 hα1 hμ_scale (fun m ↦ (hr m).le) hg]
  refine ⟨continuousOn_inhomNeutralSol A B F hα0 hα1 hT hμ hr hg_meas hg_bound,
    fun t ht ↦ inhomNeutralSol_of_nonpos A B F r μ α g ht.2, fun t ht ↦ ?_⟩
  have hz0 : neutralDiff r A (inhomNeutralSol A B F r μ α g) 0 = 0 := by
    simp [neutralDiff_def, le_of_lt (hr _)]
  rw [hz0, zero_add]
  exact inhomNeutralSol_volterra A B F hα0 hα1 hT hμ hr hg_meas hg_bound ht

end InhomogeneousRepresentation

end

end Papers.arxiv_2206_10002
