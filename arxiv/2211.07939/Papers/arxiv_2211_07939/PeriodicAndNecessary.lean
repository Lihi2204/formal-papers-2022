module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07939.SubalgebraBridge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Periodic Non-Subspace-Hypercyclicity and Necessary Conditions

This module formalizes the first half of Section 2 of M. R. Azimi and Z. Naghdi,
*Subspace-hypercyclic conditional type operators on $L^p$-spaces* (`arXiv:2211.07939`,
`main.tex:311-528`), establishing that periodic non-singular transformations cannot induce
subspace-hypercyclic conditional weighted composition operators and proving the necessary
conditions for subspace-hypercyclicity under finitely non-mixing transformations.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_07939.theorem_2_1_periodic_not_subspaceHypercyclic`:
  Theorem 2.1 (`main.tex:311-384`), non-subspace-hypercyclicity for periodic transformations.
- `Papers.arxiv_2211_07939.remark_2_2_unweighted_periodic_orbit_bound`,
  `Papers.arxiv_2211_07939.remark_2_2_unweighted_periodic_not_subspaceHypercyclic`:
  Remark 2.2 (`main.tex:385-398`), finite periodic orbits and non-subspace-hypercyclicity for
  unweighted conditional composition operators ($u = 1$).
- `Papers.arxiv_2211_07939.comap_measurable`,
  `Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_pow_comap`,
  `Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_pow_period_comap`,
  `Papers.arxiv_2211_07939.corollary_2_3_comap_periodic_not_subspaceHypercyclic`:
  Corollary 2.3 (`main.tex:399-407`), orbit formula and non-subspace-hypercyclicity for
  $\mathcal{A} = \varphi^{-1}(\Sigma)$.
- `Papers.arxiv_2211_07939.theorem_2_4_necessary`:
  Theorem 2.4 (`main.tex:408-528`, ), necessary conditions for
  subspace-hypercyclicity under finitely non-mixing transformations.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section PeriodicAndNecessary

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Private Helpers -/

private lemma iterate_mul_ae_eq_id {μ : @Measure X m₀} {φ : X → X}
    (hφ_qmp : QuasiMeasurePreserving φ μ μ) {k : ℕ} (hper : (φ^[k] : X → X) =ᵐ[μ] id) :
    ∀ q : ℕ, (φ^[q * k] : X → X) =ᵐ[μ] id := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add]
    exact ((hφ_qmp.iterate k).ae_eq_comp ih).trans hper

private lemma iterCondWeight_mul_period (hm : m ≤ m₀) {μ : @Measure X m₀} {φ : X → X}
    (hφ_qmp : QuasiMeasurePreserving φ μ μ) (u : X → ℝ) {k : ℕ}
    (hper : (φ^[k] : X → X) =ᵐ[μ] id) :
    ∀ q : ℕ, iterCondWeight hm μ φ u (q * k) =ᵐ[μ]
      fun x ↦ (iterCondWeight hm μ φ u k x) ^ q := by
  intro q
  induction q with
  | zero => exact Filter.Eventually.of_forall fun x ↦ by simp [iterCondWeight_zero]
  | succ q ih =>
    filter_upwards [ih, iterate_mul_ae_eq_id hφ_qmp hper q] with x hxq hxid
    rw [Nat.succ_mul, iterCondWeight_add, hxq, hxid, id_eq, pow_succ]

private lemma isSubspaceHypercyclicVector_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E}
    (hx : IsSubspaceHypercyclicVector T M x) :
    ∀ k : ℕ, IsSubspaceHypercyclicVector T M ((T ^ k) x) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ']; exact ih.apply

private lemma indicatorConstLp_mem_lpMeas (hm : m ≤ m₀) {μ : @Measure X m₀} {p : ℝ≥0∞}
    {F : Set X} (hF : MeasurableSet[m] F) (hFfin : μ F < ⊤) (c : ℝ) :
    indicatorConstLp p (hm F hF) hFfin.ne c ∈ lpMeas ℝ ℝ m p μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact (stronglyMeasurable_const.indicator hF).aestronglyMeasurable.congr
    (indicatorConstLp_coeFn (p := p) (hs := hm F hF) (hμs := hFfin.ne) (c := c)).symm

private lemma lintegral_rpow_enorm_lt_of_eLpNorm_lt {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {r : ℝ} (hr : 0 < r) (hnorm : eLpNorm f p μ < ENNReal.ofReal r) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ENNReal.ofReal (r ^ p.toReal) := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hpow := ENNReal.rpow_lt_rpow hnorm hpr_pos
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hf,
    ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hr] at hpow
  exact hpow

private lemma measure_lt_of_norm_lt {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {g : Lp ℝ p μ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hg : ‖g‖ < r) {S : Set X} (hS : ∀ᵐ x ∂(μ.restrict S), c ≤ |g x|) :
    μ S < ENNReal.ofReal ((r / c) ^ p.toReal) := by
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hnorm : eLpNorm (g : X → ℝ) p μ < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hg
  have h1 : μ S * ENNReal.ofReal (c ^ p.toReal) < ENNReal.ofReal (r ^ p.toReal) := by
    calc μ S * ENNReal.ofReal (c ^ p.toReal)
        = ∫⁻ _ in S, ENNReal.ofReal (c ^ p.toReal) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, ‖g x‖ₑ ^ p.toReal ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hS] with x hx
          rw [← ENNReal.ofReal_rpow_of_pos hc, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hpr_pos.le
      _ ≤ ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral S _
      _ < ENNReal.ofReal (r ^ p.toReal) :=
          lintegral_rpow_enorm_lt_of_eLpNorm_lt hp_top (Lp.aestronglyMeasurable g) hr hnorm
  have hmul : ENNReal.ofReal (r ^ p.toReal) =
      ENNReal.ofReal ((r / c) ^ p.toReal) * ENNReal.ofReal (c ^ p.toReal) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hr hc).le _),
      ← Real.mul_rpow (div_pos hr hc).le hc.le, div_mul_cancel₀ r hc.ne']
  rw [hmul] at h1
  exact (ENNReal.mul_lt_mul_iff_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne' ENNReal.ofReal_ne_top).mp h1

private lemma pow_mem_lpMeas_of_pos (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X} {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (f : Lp ℝ p μ) {n : ℕ} (hn : 0 < n) :
    ((condWeightedCompCLM hm μ p φ u hu) ^ n) f ∈ lpMeas ℝ ℝ m p μ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ']
  exact condWeightedCompCLM_mem_lpMeas hm μ p φ u hu _

private lemma norm_pow_mul_period_le_of_essSup_le_one (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X}
    (hφ_meas : Measurable[m, m] φ) {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u) {k : ℕ} (hk : 0 < k)
    (hper : (φ^[k] : X → X) =ᵐ[μ] id)
    (hess : essSup (fun x ↦ ENNReal.ofReal |iterCondWeight hm μ φ u k x|) μ ≤ 1)
    {g : Lp ℝ p μ} (hg : g ∈ lpMeas ℝ ℝ m p μ) :
    ∀ q : ℕ, ‖((condWeightedCompCLM hm μ p φ u hu) ^ (q * k)) g‖ ≤ ‖g‖ := by
  have hstep : ∀ h : Lp ℝ p μ, h ∈ lpMeas ℝ ℝ m p μ →
      ‖((condWeightedCompCLM hm μ p φ u hu) ^ k) h‖ ≤ ‖h‖ := by
    intro h hh
    have h_ae : ∀ᵐ x ∂μ, ‖(((condWeightedCompCLM hm μ p φ u hu) ^ k) h) x‖ ≤ ‖h x‖ := by
      filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc hh k,
        hper, ENNReal.ae_le_essSup
          (f := fun x ↦ ENNReal.ofReal |iterCondWeight hm μ φ u k x|) (μ := μ)]
        with x hxc hxp hxe
      rw [hxc, hxp, id_eq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hw : |iterCondWeight hm μ φ u k x| ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hxe.trans hess)
      exact mul_le_of_le_one_left (abs_nonneg _) hw
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae)
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hmem : ((condWeightedCompCLM hm μ p φ u hu) ^ (q * k)) g ∈ lpMeas ℝ ℝ m p μ := by
      rcases q.eq_zero_or_pos with rfl | hq
      · simpa using hg
      · exact pow_mem_lpMeas_of_pos hm μ p hu g (Nat.mul_pos hq hk)
    have hsplit : ((condWeightedCompCLM hm μ p φ u hu) ^ ((q + 1) * k)) g =
        ((condWeightedCompCLM hm μ p φ u hu) ^ k)
          (((condWeightedCompCLM hm μ p φ u hu) ^ (q * k)) g) := by
      rw [Nat.succ_mul, add_comm, pow_add]; rfl
    rw [hsplit]
    exact (hstep _ hmem).trans ih

/-! ## Theorem 2.1: Periodic Transformations (`main.tex:311-384`) -/

/-- **Theorem 2.1** (`main.tex:311-384`): If $\varphi$ is a periodic non-singular transformation
with $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A}$, then the conditional weighted composition
operator $T_u : L^p(\Sigma) \to L^p(\mathcal{A})$ is not subspace-hypercyclic with respect to
$L^p(\mathcal{A})$ for any $1 \le p < \infty$. -/
theorem theorem_2_1_periodic_not_subspaceHypercyclic (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hφ_per : IsPeriodicTransformation μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u) :
    ¬ IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ) := by
  let T := condWeightedCompCLM hm μ p φ u hu
  rcases isPeriodicTransformation_iff.mp hφ_per with ⟨m_per, hm_per_pos, hper⟩
  by_cases hess : essSup (fun x ↦ ENNReal.ofReal |iterCondWeight hm μ φ u m_per x|) μ ≤ 1
  · refine IsSubspaceHypercyclic.not_of_bounded_orbit fun f ↦ ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨∑ j ∈ Finset.range (m_per + 1), ‖(T ^ j) f‖, fun y hy ↦ ?_⟩
    rcases mem_orbit_iff.mp hy with ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Finset.single_le_sum (f := fun j ↦ ‖(T ^ j) f‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos m_per))
    · set q := (n - 1) / m_per
      set r := (n - 1) % m_per
      have hr : r < m_per := Nat.mod_lt _ hm_per_pos
      have hn_eq : n = q * m_per + (r + 1) := by
        have hdiv : m_per * q + r = n - 1 := Nat.div_add_mod (n - 1) m_per
        rw [mul_comm] at hdiv; omega
      have hsplit : (T ^ n) f = (T ^ (q * m_per)) ((T ^ (r + 1)) f) := by
        rw [hn_eq, pow_add]; rfl
      rw [hsplit]
      exact (norm_pow_mul_period_le_of_essSup_le_one hm μ p hφ_meas hu hu_loc
        hm_per_pos hper hess (pow_mem_lpMeas_of_pos hm μ p hu f (Nat.succ_pos r)) q).trans
        (Finset.single_le_sum (f := fun j ↦ ‖(T ^ j) f‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (Nat.succ_lt_succ hr)))
  · intro hhyp
    let W := iterCondWeight hm μ φ u m_per
    let A : Set X := {x : X | 1 < |W x|}
    have hA_meas : MeasurableSet[m] A :=
      (stronglyMeasurable_iterCondWeight hm μ hφ_meas u m_per).norm.measurable measurableSet_Ioi
    have hA_pos : 0 < μ A := by
      by_contra hA0
      have hA_zero : μ A = 0 := le_antisymm (not_lt.mp hA0) zero_le
      apply hess
      refine essSup_le_of_ae_le 1 ?_
      have hcompl : ∀ᵐ x ∂μ, x ∉ A := by
        rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hA_zero
      filter_upwards [hcompl] with x hx
      simpa using ENNReal.ofReal_le_ofReal (not_lt.mp hx)
    let B : ℕ → Set X := @spanningSets X m (μ.trim hm) _
    have hex_i : ∃ i : ℕ, 0 < μ (A ∩ B i) := by
      by_contra! hall
      have hcov : A ⊆ ⋃ i, (A ∩ B i) := fun x hx ↦ by
        have hxU : x ∈ ⋃ i, B i := by rw [@iUnion_spanningSets X m (μ.trim hm) _]; trivial
        rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩
      have h0 : ∀ i, μ (A ∩ B i) = 0 := fun i ↦ le_antisymm (hall i) zero_le
      have hzero : μ A = 0 := le_antisymm
        ((measure_mono hcov).trans ((measure_iUnion_le _).trans (by simp [h0]))) zero_le
      exact hA_pos.ne' hzero
    rcases hex_i with ⟨i, hF_pos⟩
    let F : Set X := A ∩ B i
    have hF_meas : MeasurableSet[m] F :=
      hA_meas.inter (@measurableSet_spanningSets X m (μ.trim hm) _ i)
    have hF_fin : μ F < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (by
        rw [← trim_measurableSet_eq hm (@measurableSet_spanningSets X m (μ.trim hm) _ i)]
        exact @measure_spanningSets_lt_top X m (μ.trim hm) _ i)
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    have hμF_pos : 0 < (μ F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_fin.ne
    let c : ℝ := (μ F).toReal / 4
    have hc_pos : 0 < c := by positivity
    let ε : ℝ := c ^ (1 / p.toReal)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hc_pos _
    have hε_pow : ε ^ p.toReal = c := by
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr_pos.ne', Real.rpow_one]
    obtain ⟨f₀, _, hf₀_hyp⟩ :=
      hhyp.exists_mem_subspace_hypercyclic (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu)
    let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (2 : ℝ)
    have hχF_mem : χF ∈ lpMeas ℝ ℝ m p μ := indicatorConstLp_mem_lpMeas hm hF_meas hF_fin 2
    obtain ⟨z, hdist, hz_orb⟩ :=
      Metric.dense_iff.mp (isSubspaceHypercyclicVector_iff.mp hf₀_hyp).2.2
        ⟨χF, hχF_mem⟩ ε hε_pos
    rcases mem_orbit_iff.mp hz_orb with ⟨k, hk⟩
    let f : Lp ℝ p μ := (z : Lp ℝ p μ)
    have hf_dist : ‖f - χF‖ < ε := by
      have h1 : dist (z : Lp ℝ p μ) χF < ε := hdist
      rwa [dist_eq_norm] at h1
    have hf_hyp : IsSubspaceHypercyclicVector T (lpMeas ℝ ℝ m p μ) f := by
      have hfk : (T ^ k) f₀ = f := hk
      rw [← hfk]; exact isSubspaceHypercyclicVector_pow hf₀_hyp k
    let C : ℝ := 1 + ∑ j ∈ Finset.range m_per, ‖T ^ j‖
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ j ∈ Finset.range m_per, ‖T ^ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    obtain ⟨w, hdist0, ⟨n, hn⟩⟩ :=
      Metric.dense_iff.mp hf_hyp.dense_succ_orbit (0 : lpMeas ℝ ℝ m p μ) (ε / C)
        (div_pos hε_pos hC_pos)
    have hTn_lt : ‖(T ^ (n + 1)) f‖ < ε / C := by
      have h1 : dist (w : Lp ℝ p μ) 0 < ε / C := hdist0
      rw [dist_zero_right] at h1; simpa only [← hn] using h1
    let j : ℕ := (m_per - (n + 1) % m_per) % m_per
    have hj_lt : j < m_per := Nat.mod_lt _ hm_per_pos
    have hdiv : m_per ∣ (n + 1 + j) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      by_cases hmod : (n + 1) % m_per = 0
      · simp [j, hmod]
      · have hlt : (n + 1) % m_per < m_per := Nat.mod_lt _ hm_per_pos
        have hj_eq : j = m_per - (n + 1) % m_per := Nat.mod_eq_of_lt (by omega)
        rw [hj_eq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : m_per - (n + 1) % m_per < m_per),
          Nat.add_sub_of_le hlt.le, Nat.mod_self]
    let q : ℕ := (n + 1 + j) / m_per
    have hTqm_lt : ‖(T ^ (q * m_per)) f‖ < ε := by
      have hsplit : (T ^ (q * m_per)) f = (T ^ j) ((T ^ (n + 1)) f) := by
        rw [Nat.div_mul_cancel hdiv, add_comm, pow_add]; rfl
      have hTj_le : ‖T ^ j‖ ≤ C := by
        have h1 : ‖T ^ j‖ ≤ ∑ i ∈ Finset.range m_per, ‖T ^ i‖ :=
          Finset.single_le_sum (f := fun i ↦ ‖T ^ i‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.mpr hj_lt)
        linarith
      rw [hsplit]
      calc ‖(T ^ j) ((T ^ (n + 1)) f)‖
          ≤ ‖T ^ j‖ * ‖(T ^ (n + 1)) f‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖(T ^ (n + 1)) f‖ := mul_le_mul_of_nonneg_right hTj_le (norm_nonneg _)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hTn_lt hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    let S : Set X := {x ∈ F | |f x| < 1}
    have hS_meas : MeasurableSet[m₀] S :=
      (hm F hF_meas).inter ((Lp.stronglyMeasurable f).norm.measurable measurableSet_Iio)
    have hS_lt : μ S < ENNReal.ofReal (ε ^ p.toReal) := by
      have hsub : (f - χF : Lp ℝ p μ) =ᵐ[μ] fun x ↦ f x - F.indicator (fun _ ↦ (2 : ℝ)) x := by
        filter_upwards [Lp.coeFn_sub f χF,
          indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (2 : ℝ))]
          with x h1 h2
        change (f - χF : Lp ℝ p μ) x = f x - F.indicator (fun _ ↦ (2 : ℝ)) x
        rw [h1, Pi.sub_apply, h2]
      have hS_lb : ∀ᵐ x ∂(μ.restrict S), (1 : ℝ) ≤ |(f - χF : Lp ℝ p μ) x| := by
        filter_upwards [ae_restrict_of_ae hsub, ae_restrict_mem hS_meas] with x hx hxS
        rw [hx, Set.indicator_of_mem hxS.1]
        have htri := abs_sub_abs_le_abs_sub (2 : ℝ) (f x)
        rw [abs_sub_comm, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
        linarith [hxS.2]
      simpa using measure_lt_of_norm_lt hp_top hε_pos zero_lt_one hf_dist hS_lb
    have hFS_lt : μ (F \ S) < ENNReal.ofReal (ε ^ p.toReal) := by
      have hpow_coe : ((T ^ (q * m_per)) f : Lp ℝ p μ) =ᵐ[μ] fun x ↦ (W x) ^ q * f x := by
        filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc
            z.2 (q * m_per),
          iterCondWeight_mul_period hm hφ_qmp u hper q,
          iterate_mul_ae_eq_id hφ_qmp hper q] with x h1 h2 h3
        rw [h1, h2, h3, id_eq]
      have hFS_lb : ∀ᵐ x ∂(μ.restrict (F \ S)),
          (1 : ℝ) ≤ |((T ^ (q * m_per)) f : Lp ℝ p μ) x| := by
        filter_upwards [ae_restrict_of_ae hpow_coe,
          ae_restrict_mem ((hm F hF_meas).diff hS_meas)] with x hx hxFS
        rw [hx, abs_mul, abs_pow]
        have hxW : 1 < |W x| := hxFS.1.1
        have hxf : 1 ≤ |f x| := by by_contra hlt; exact hxFS.2 ⟨hxFS.1, not_le.mp hlt⟩
        nlinarith [one_le_pow₀ (n := q) hxW.le, abs_nonneg (f x)]
      simpa using measure_lt_of_norm_lt hp_top hε_pos zero_lt_one hTqm_lt hFS_lb
    have hF_lt : μ F < ENNReal.ofReal (2 * ε ^ p.toReal) := by
      calc μ F ≤ μ (S ∪ (F \ S)) := measure_mono fun x hx ↦
            (em (x ∈ S)).elim Or.inl (fun h ↦ Or.inr ⟨hx, h⟩)
        _ ≤ μ S + μ (F \ S) := measure_union_le S (F \ S)
        _ < ENNReal.ofReal (ε ^ p.toReal) + ENNReal.ofReal (ε ^ p.toReal) :=
            ENNReal.add_lt_add hS_lt hFS_lt
        _ = ENNReal.ofReal (2 * ε ^ p.toReal) := by
            rw [← ENNReal.ofReal_add (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hε_pos.le _),
              two_mul]
    refine lt_irrefl (μ F) (hF_lt.trans ?_)
    rw [hε_pow, ← ENNReal.ofReal_toReal hF_fin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hμF_pos).mpr (by dsimp only [c]; linarith)

/-! ## Remark 2.2: Unweighted Periodic Conditional Composition (`main.tex:385-398`) -/

private lemma iterCondWeight_one_ae_eq (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) :
    ∀ n : ℕ, iterCondWeight hm μ φ (fun _ ↦ (1 : ℝ)) n =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall fun x ↦ iterCondWeight_zero hm μ φ _ x
  | succ n ih =>
    filter_upwards [sigmaCondExp_const_one (hm := hm) (μ := μ), hφ_qmp.ae_eq_comp ih]
      with x h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [iterCondWeight_succ', h1, h2, mul_one]

/-- **Remark 2.2 (orbit periodicity and norm bound)** (`main.tex:385-398`): For the unweighted
conditional composition operator $T_1 f = E^{\mathcal{A}}(f \circ \varphi)$ induced by a periodic
non-singular transformation with $\varphi^k = I$ a.e. ($k \ge 1$), every iterate $T_1^n f$
coincides with one of the first $k + 1$ iterates $f, T_1 f, \dots, T_1^k f$, so the orbit is
finite and uniformly bounded by $\max_{0 \le j \le k} \|T_1^j\| \, \|f\|_p$. -/
theorem remark_2_2_unweighted_periodic_orbit_bound (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X}
    (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    {k : ℕ} (hk : 0 < k) (hper : (φ^[k] : X → X) =ᵐ[μ] id)
    (hu : IsBoundedWeightedComp μ p φ (fun _ ↦ (1 : ℝ))) (f : Lp ℝ p μ) :
    let T₁ := condWeightedCompCLM hm μ p φ (fun _ ↦ (1 : ℝ)) hu
    (∀ n : ℕ, ∃ j ≤ k, (T₁ ^ n) f = (T₁ ^ j) f) ∧
      (orbit T₁ f).Finite ∧
      ∀ n : ℕ, ‖(T₁ ^ n) f‖ ≤
        (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun j ↦ ‖T₁ ^ j‖) * ‖f‖ := by
  intro T₁
  have hfix : ∀ g : Lp ℝ p μ, g ∈ lpMeas ℝ ℝ m p μ → (T₁ ^ k) g = g := by
    intro g hg
    apply Lp.ext
    filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu (.const 1) hg k,
      iterCondWeight_one_ae_eq hm hφ_qmp k, hper] with x h1 h2 h3
    rw [h1, h2, h3, one_mul, id_eq]
  have hfix_mul : ∀ g : Lp ℝ p μ, g ∈ lpMeas ℝ ℝ m p μ → ∀ q : ℕ, (T₁ ^ (q * k)) g = g := by
    intro g hg q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : (T₁ ^ ((q + 1) * k)) g = (T₁ ^ k) ((T₁ ^ (q * k)) g) := by
        rw [Nat.succ_mul, add_comm, pow_add]; rfl
      rw [hsplit, ih, hfix g hg]
  have horb_eq : ∀ n : ℕ, ∃ j ≤ k, (T₁ ^ n) f = (T₁ ^ j) f := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, Nat.zero_le k, rfl⟩
    · set q := (n - 1) / k
      set r := (n - 1) % k
      have hr : r < k := Nat.mod_lt _ hk
      have hn_eq : n = q * k + (r + 1) := by
        have hdiv : k * q + r = n - 1 := Nat.div_add_mod (n - 1) k
        rw [mul_comm] at hdiv; omega
      refine ⟨r + 1, hr, ?_⟩
      have hsplit : (T₁ ^ n) f = (T₁ ^ (q * k)) ((T₁ ^ (r + 1)) f) := by
        rw [hn_eq, pow_add]; rfl
      rw [hsplit]
      exact hfix_mul _ (pow_mem_lpMeas_of_pos hm μ p hu f (Nat.succ_pos r)) q
  refine ⟨horb_eq, ?_, ?_⟩
  · refine ((Finset.range (k + 1)).finite_toSet.image (fun j ↦ (T₁ ^ j) f)).subset ?_
    rintro y hy
    rcases mem_orbit_iff.mp hy with ⟨n, rfl⟩
    rcases horb_eq n with ⟨j, hjk, hnj⟩
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)), hnj.symm⟩
  · intro n
    rcases horb_eq n with ⟨j, hjk, hnj⟩
    rw [hnj]
    exact (ContinuousLinearMap.le_opNorm (T₁ ^ j) f).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun i ↦ ‖T₁ ^ i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)))
      (norm_nonneg f))

/-- **Remark 2.2** (`main.tex:385-398`): If $\varphi$ is a periodic non-singular transformation
with $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A}$, then the unweighted conditional composition
operator $T_1 f = E^{\mathcal{A}}(f \circ \varphi)$ is not subspace-hypercyclic with respect to
$L^p(\mathcal{A})$ for any $1 \le p < \infty$. -/
theorem remark_2_2_unweighted_periodic_not_subspaceHypercyclic (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hφ_per : IsPeriodicTransformation μ φ)
    (hu : IsBoundedWeightedComp μ p φ (fun _ ↦ (1 : ℝ))) :
    ¬ IsSubspaceHypercyclic
      (condWeightedCompCLM hm μ p φ (fun _ ↦ (1 : ℝ)) hu) (lpMeas ℝ ℝ m p μ) :=
  theorem_2_1_periodic_not_subspaceHypercyclic hm μ p hp_top hφ_qmp hφ_meas hφ_per hu (.const 1)

/-! ## Corollary 2.3: Pullback Sub-$\sigma$-Algebra (`main.tex:399-407`) -/

/-- The transformation $\varphi$ is measurable from $\varphi^{-1}(\Sigma)$ to
$\varphi^{-1}(\Sigma)$ whenever $\varphi$ is $\Sigma$-measurable. -/
theorem comap_measurable {φ : X → X} (hφ : Measurable[m₀, m₀] φ) :
    Measurable[m₀.comap φ, m₀.comap φ] φ := fun _ ⟨t, ht, hst⟩ ↦
  ⟨φ ⁻¹' t, hφ ht, hst ▸ rfl⟩

/-- **Corollary 2.3 (orbit formula)** (`main.tex:399-407`): When
$\mathcal{A} = \varphi^{-1}(\Sigma)$, for every $f \in L^p(\Sigma)$ and every $n \in \mathbb{N}$,
$(T_u^n f)(x) = \bigl(\prod_{i=0}^{n-1} E^{\varphi^{-1}(\Sigma)}(u)(\varphi^i x)\bigr)
f(\varphi^n x)$ a.e. -/
theorem coeFn_condWeightedCompCLM_pow_comap (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m₀, m₀] φ)
    [SigmaFinite (μ.trim hφ_meas.comap_le)]
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hφ_meas.comap_le μ u)
    (f : Lp ℝ p μ) (n : ℕ) :
    ((condWeightedCompCLM hφ_meas.comap_le μ p φ u hu) ^ n) f =ᵐ[μ]
      fun x ↦ iterCondWeight hφ_meas.comap_le μ φ u n x * f ((φ^[n]) x) := by
  have hm := hφ_meas.comap_le
  cases n with
  | zero => exact Filter.Eventually.of_forall fun x ↦ by simp [iterCondWeight_zero]
  | succ k =>
    have hf_m := Lp.aestronglyMeasurable f
    have hfφ_meas : AEStronglyMeasurable[m₀.comap φ] (fun x ↦ f (φ x)) μ :=
      ⟨hf_m.mk (f : X → ℝ) ∘ φ,
        hf_m.stronglyMeasurable_mk.comp_measurable (Measurable.of_comap_le le_rfl),
        hφ_qmp.ae_eq_comp hf_m.ae_eq_mk⟩
    have hug_loc : IsLocallyIntegrableOnSubalgebra hm μ (fun x ↦ u x * f (φ x)) :=
      .of_memLp Fact.out ((isBoundedWeightedComp_iff.mp hu).2.2.choose_spec f (Lp.memLp f)).1
    have hT1 : condWeightedCompCLM hm μ p φ u hu f =ᵐ[μ]
        fun x ↦ sigmaCondExp hm μ u x * f (φ x) :=
      (coeFn_condWeightedCompCLM hm μ p φ u hu f).trans
        (sigmaCondExp_mul_of_aestronglyMeasurable_right hfφ_meas hu_loc hug_loc)
    refine (coeFn_condWeightedCompCLM_pow_succ hm μ p
      (comap_measurable hφ_meas) hu hu_loc f k).trans ?_
    filter_upwards [(hφ_qmp.iterate k).ae_eq_comp hT1] with x hx
    dsimp only [Function.comp_apply] at hx
    rw [hx, ← mul_assoc, ← iterCondWeight_succ, ← Function.iterate_succ_apply' φ k x]

/-- **Corollary 2.3 (period iterate)** (`main.tex:399-407`): When
$\mathcal{A} = \varphi^{-1}(\Sigma)$ and $\varphi^{m} = I$ a.e.,
$(T_u^{m} f)(x) = \bigl(\prod_{i=0}^{m-1} E^{\varphi^{-1}(\Sigma)}(u)(\varphi^i x)\bigr) f(x)$
a.e. for every $f \in L^p(\Sigma)$. -/
theorem coeFn_condWeightedCompCLM_pow_period_comap (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m₀, m₀] φ)
    [SigmaFinite (μ.trim hφ_meas.comap_le)]
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hφ_meas.comap_le μ u)
    {m_per : ℕ} (hper : (φ^[m_per] : X → X) =ᵐ[μ] id) (f : Lp ℝ p μ) :
    ((condWeightedCompCLM hφ_meas.comap_le μ p φ u hu) ^ m_per) f =ᵐ[μ]
      fun x ↦ iterCondWeight hφ_meas.comap_le μ φ u m_per x * f x := by
  filter_upwards [coeFn_condWeightedCompCLM_pow_comap μ p hφ_qmp hφ_meas hu hu_loc f m_per, hper]
    with x hx hpx
  rw [hx, hpx, id_eq]

/-- **Corollary 2.3** (`main.tex:399-407`): If $\varphi$ is a periodic non-singular transformation
and $\mathcal{A} = \varphi^{-1}(\Sigma)$, then $T_u$ is not subspace-hypercyclic with respect to
$L^p(\varphi^{-1}(\Sigma))$ for any $1 \le p < \infty$. -/
theorem corollary_2_3_comap_periodic_not_subspaceHypercyclic (μ : @Measure X m₀) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {φ : X → X}
    (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m₀, m₀] φ)
    [SigmaFinite (μ.trim hφ_meas.comap_le)]
    (hφ_per : IsPeriodicTransformation μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hφ_meas.comap_le μ u) :
    ¬ IsSubspaceHypercyclic
      (condWeightedCompCLM hφ_meas.comap_le μ p φ u hu)
      (lpMeas ℝ ℝ (m₀.comap φ) p μ) :=
  theorem_2_1_periodic_not_subspaceHypercyclic hφ_meas.comap_le μ p hp_top hφ_qmp
    (comap_measurable hφ_meas) hφ_per hu hu_loc

/-! ## Theorem 2.4: Necessary Conditions for Subspace-Hypercyclicity (`main.tex:408-528`) -/

private lemma measure_bad_pullback_lt (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (n : ℕ) [SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n))]
    [SigmaFinite ((Measure.map (φ^[n]) μ).trim hm)]
    (hW_loc : IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_fin : μ F < ⊤)
    (hdisj : μ (F ∩ (φ^[n]) ⁻¹' F) = 0)
    {f : Lp ℝ p μ} (hf_mem : f ∈ lpMeas ℝ ℝ m p μ) {f' : X → ℝ}
    (hf'_meas : StronglyMeasurable[m] f') (hf_eq : (f : X → ℝ) =ᵐ[μ] f')
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    (hTn_dist : ‖((condWeightedCompCLM hm μ p φ u hu) ^ n) f -
      indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)‖ < ε₁ ^ 2) :
    let W := iterCondWeight hm μ φ u n
    let h := rnDerivIterSub hm μ φ n
    let Q := condExpPullback hm μ φ hφ_meas n W
    μ {x ∈ F | ε₁ ≤ (h x) ^ (1 / p.toReal) * |Q x * f' x|} < ENNReal.ofReal (ε₁ ^ p.toReal) := by
  intro W h Q
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  let m_n := m.comap (φ^[n])
  have hm_n : m_n ≤ m₀ := comap_iterate_le hm hφ_meas n
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  let B : Set X := {x ∈ F | ε₁ ≤ (h x) ^ (1 / p.toReal) * |Q x * f' x|}
  have hB_meas : MeasurableSet[m] B := hF_meas.inter
    ((((stronglyMeasurable_rnDerivIterSub hm μ φ n).measurable.pow_const _).mul
      ((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).norm.measurable)
      measurableSet_Ici)
  let g : Lp ℝ p μ := ((condWeightedCompCLM hm μ p φ u hu) ^ n) f - χF
  have hg_lint : ∫⁻ x, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ <
      ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := by
    have hnorm : eLpNorm (g : X → ℝ) p μ < ENNReal.ofReal (ε₁ ^ 2) := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε₁_pos)).mpr hTn_dist
    exact lintegral_rpow_enorm_lt_of_eLpNorm_lt hp_top
      ((stronglyMeasurable_sigmaCondExp hm_n μ (g : X → ℝ)).mono hm_n).aestronglyMeasurable
      (sq_pos_of_pos hε₁_pos)
      ((eLpNorm_sigmaCondExp_le_eLpNorm (hm := hm_n) Fact.out).trans_lt hnorm)
  let g₁ : X → ℝ := fun x ↦ W x * f' ((φ^[n]) x)
  let g₂ : X → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
  have hg₁_ae : (((condWeightedCompCLM hm μ p φ u hu) ^ n) f : X → ℝ) =ᵐ[μ] g₁ := by
    filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc hf_mem n,
      (hφ_qmp.iterate n).ae_eq_comp hf_eq] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    simpa only [g₁, W, hx2] using hx1
  have hg₂_ae : (χF : X → ℝ) =ᵐ[μ] g₂ :=
    indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))
  have hg_ae : (g : X → ℝ) =ᵐ[μ] g₁ - g₂ := by
    filter_upwards [Lp.coeFn_sub (((condWeightedCompCLM hm μ p φ u hu) ^ n) f) χF,
      hg₁_ae, hg₂_ae] with x hsub h1 h2
    change (((condWeightedCompCLM hm μ p φ u hu) ^ n) f - χF : Lp ℝ p μ) x = g₁ x - g₂ x
    rw [hsub, Pi.sub_apply, h1, h2]
  have hg₁_loc : IsLocallyIntegrableOnSubalgebra hm_n μ g₁ :=
    .of_memLp Fact.out ((Lp.memLp (((condWeightedCompCLM hm μ p φ u hu) ^ n) f)).ae_eq hg₁_ae)
  have hg₂_loc : IsLocallyIntegrableOnSubalgebra hm_n μ g₂ :=
    .of_memLp Fact.out ((Lp.memLp χF).ae_eq hg₂_ae)
  have hcond_g₁ : sigmaCondExp hm_n μ g₁ =ᵐ[μ] fun x ↦ Q ((φ^[n]) x) * f' ((φ^[n]) x) := by
    refine (sigmaCondExp_mul_of_aestronglyMeasurable_right
      (hf'_meas.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
      hW_loc hg₁_loc).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Q, W, Function.comp_apply]
      rw [condExpPullback_apply_iterate hm μ φ hφ_meas n (iterCondWeight hm μ φ u n) x]
  have hcond_g₂_zero : ∀ᵐ x ∂(μ.restrict ((φ^[n]) ⁻¹' F)), sigmaCondExp hm_n μ g₂ x = 0 := by
    have hpre_meas : MeasurableSet[m_n] ((φ^[n]) ⁻¹' F) := ⟨F, hF_meas, rfl⟩
    have hind_zero : ((φ^[n]) ⁻¹' F).indicator g₂ =ᵐ[μ] (0 : X → ℝ) := by
      have hnot : ∀ᵐ x ∂μ, x ∉ ((φ^[n]) ⁻¹' F) ∩ F := by
        rw [ae_iff, Set.inter_comm]; simpa only [not_not, Set.ofPred_mem_eq] using hdisj
      filter_upwards [hnot] with x hx
      by_cases hx1 : x ∈ (φ^[n]) ⁻¹' F
      · simp [g₂, Set.indicator_of_mem hx1, Set.indicator_of_notMem (fun hF ↦ hx ⟨hx1, hF⟩)]
      · simp [Set.indicator_of_notMem hx1]
    have h0 : sigmaCondExp hm_n μ (0 : X → ℝ) =ᵐ[μ] (0 : X → ℝ) := by
      simpa using sigmaCondExp_smul (hm := hm_n) (μ := μ) (0 : ℝ) (0 : X → ℝ)
    filter_upwards [ae_restrict_of_ae (((sigmaCondExp_indicator hpre_meas hg₂_loc).symm.trans
      (sigmaCondExp_congr_ae (hm := hm_n) hind_zero)).trans h0),
      ae_restrict_mem (hm_n _ hpre_meas)] with x hx hxmem
    simpa [Set.indicator_of_mem hxmem] using hx
  have hcond_B : ∀ᵐ x ∂(μ.restrict ((φ^[n]) ⁻¹' B)),
      sigmaCondExp hm_n μ (g : X → ℝ) x = Q ((φ^[n]) x) * f' ((φ^[n]) x) := by
    filter_upwards [ae_restrict_of_ae ((sigmaCondExp_congr_ae (hm := hm_n) hg_ae).trans
        (sigmaCondExp_sub hg₁_loc hg₂_loc)),
      ae_restrict_of_ae hcond_g₁,
      ae_restrict_of_ae_restrict_of_subset (Set.preimage_mono (fun _ hx ↦ hx.1)) hcond_g₂_zero]
      with x h1 h2 h3
    simp [h1, h2, h3]
  have hlint_eq : ∫⁻ x in (φ^[n]) ⁻¹' B, ‖Q ((φ^[n]) x) * f' ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ =
      ∫⁻ x in B, ‖Q x * f' x‖ₑ ^ p.toReal * ENNReal.ofReal (h x) ∂μ :=
    setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub hm hφ_qmp n
      (((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).eNorm.pow_const _)
      hB_meas
  have hB_strict : μ B * ENNReal.ofReal (ε₁ ^ p.toReal) < ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := by
    calc μ B * ENNReal.ofReal (ε₁ ^ p.toReal)
        = ∫⁻ _ in B, ENNReal.ofReal (ε₁ ^ p.toReal) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in B, ‖Q x * f' x‖ₑ ^ p.toReal * ENNReal.ofReal (h x) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (hm B hB_meas)] with x hxB
          have hh_nn : 0 ≤ h x := rnDerivIterSub_nonneg hm μ φ n x
          have hpow_eq : ((h x) ^ (1 / p.toReal) * |Q x * f' x|) ^ p.toReal =
              |Q x * f' x| ^ p.toReal * h x := by
            rw [Real.mul_rpow (Real.rpow_nonneg hh_nn _) (abs_nonneg _),
              ← Real.rpow_mul hh_nn, one_div_mul_cancel hpr_pos.ne', Real.rpow_one, mul_comm]
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ← hpow_eq]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε₁_pos.le hxB.2 hpr_pos.le)
      _ = ∫⁻ x in (φ^[n]) ⁻¹' B, ‖Q ((φ^[n]) x) * f' ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ := hlint_eq.symm
      _ = ∫⁻ x in (φ^[n]) ⁻¹' B, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcond_B] with x hx; rw [hx]
      _ ≤ ∫⁻ x, ‖sigmaCondExp hm_n μ (g : X → ℝ) x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
      _ < ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) := hg_lint
  have hmul : ENNReal.ofReal ((ε₁ ^ 2) ^ p.toReal) =
      ENNReal.ofReal (ε₁ ^ p.toReal) * ENNReal.ofReal (ε₁ ^ p.toReal) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε₁_pos.le _),
      ← Real.mul_rpow hε₁_pos.le hε₁_pos.le, sq]
  rw [hmul] at hB_strict
  exact (ENNReal.mul_lt_mul_iff_left
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε₁_pos _)).ne' ENNReal.ofReal_ne_top).mp
    hB_strict

private lemma theorem_2_4_step (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    (hhyp : IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_fin : μ F < ⊤)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) (N_prev : ℕ) :
    ∃ (V : Set X) (n : ℕ),
      MeasurableSet[m] V ∧ V ⊆ F ∧ N_prev < n ∧ μ (F \ V) < δ ∧
      essSupInvRestrict μ V (iterCondWeight hm μ φ u n) ≤ ENNReal.ofReal ε ∧
      essSupRestrict μ V (fun x ↦
        (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
          condExpPullback hm μ φ hφ_meas n (iterCondWeight hm μ φ u n) x) ≤
        ENNReal.ofReal ε := by
  let T := condWeightedCompCLM hm μ p φ u hu
  have hsub : IsSubalgebraAeSurjective m μ φ :=
    isSubalgebraAeSurjective_of_denseRange hm μ p hp_top hφ_meas hu hu_loc
      (hhyp.denseRange_on_subspace (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu))
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_ne_top : δ' ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  let δ₄ : ℝ≥0∞ := δ' / 4
  have hδ₄_pos : 0 < δ₄ := ENNReal.div_pos (lt_min hδ zero_lt_one).ne' (by norm_num)
  have hδ₄_sum : δ₄ + δ₄ + δ₄ + δ₄ = δ' := by
    have h4 : (4 : ℝ≥0∞) * δ₄ = δ' := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    calc δ₄ + δ₄ + δ₄ + δ₄ = (4 : ℝ≥0∞) * δ₄ := by ring
      _ = δ' := h4
  obtain ⟨η, N₀, hη_pos, hη⟩ :=
    hφ_fnm.exists_preimage_measure_lt (hm F hF_meas) hF_fin hδ₄_pos
  obtain ⟨N₁, hN₁⟩ := (isFinitelyNonMixing_iff.mp hφ_fnm) F (hm F hF_meas) hF_fin
  have hmin_ne_top : min δ₄ η ≠ ⊤ :=
    ((min_le_left δ₄ η).trans_lt (ENNReal.div_lt_top hδ'_ne_top (by norm_num))).ne
  let γ : ℝ := (min δ₄ η).toReal
  have hγ_pos : 0 < γ := ENNReal.toReal_pos (lt_min hδ₄_pos hη_pos).ne' hmin_ne_top
  let ε₁ : ℝ := min (ε / (1 + ε)) (min (1 / 2) (γ ^ (1 / p.toReal)))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (div_pos hε (by linarith)) (lt_min (by norm_num) (Real.rpow_pos_of_pos hγ_pos _))
  have hε₁_lt_one : ε₁ < 1 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hε₁_ratio : ε₁ / (1 - ε₁) ≤ ε := by
    have h1 : ε₁ ≤ ε / (1 + ε) := min_le_left _ _
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)] at h1
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ε₁)]; linarith
  have hε₁_pow : ENNReal.ofReal (ε₁ ^ p.toReal) ≤ min δ₄ η := by
    have hle : ε₁ ≤ γ ^ (1 / p.toReal) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : ε₁ ^ p.toReal ≤ γ :=
      (Real.rpow_le_rpow hε₁_pos.le hle hpr_pos.le).trans_eq
        (by rw [← Real.rpow_mul hγ_pos.le, one_div_mul_cancel hpr_pos.ne', Real.rpow_one])
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal hmin_ne_top)
  obtain ⟨f₀, _, hf₀_hyp⟩ :=
    hhyp.exists_mem_subspace_hypercyclic (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu)
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  have hχF_mem : χF ∈ lpMeas ℝ ℝ m p μ := indicatorConstLp_mem_lpMeas hm hF_meas hF_fin 1
  obtain ⟨z, hdist_f, hz_orb⟩ :=
    Metric.dense_iff.mp (isSubspaceHypercyclicVector_iff.mp hf₀_hyp).2.2
      ⟨χF, hχF_mem⟩ (ε₁ ^ 2) (sq_pos_of_pos hε₁_pos)
  rcases mem_orbit_iff.mp hz_orb with ⟨k, hk⟩
  let f : Lp ℝ p μ := (z : Lp ℝ p μ)
  have hf_dist : ‖f - χF‖ < ε₁ ^ 2 := by
    have h1 : dist (z : Lp ℝ p μ) χF < ε₁ ^ 2 := hdist_f; rwa [dist_eq_norm] at h1
  have hf_hyp : IsSubspaceHypercyclicVector T (lpMeas ℝ ℝ m p μ) f := by
    have hfk : (T ^ k) f₀ = f := hk
    rw [← hfk]; exact isSubspaceHypercyclicVector_pow hf₀_hyp k
  let N : ℕ := max (max N₀ N₁) N_prev + 1
  obtain ⟨w, hdist_Tn, ⟨j, hj⟩⟩ :=
    Metric.dense_iff.mp (hf_hyp.dense_tail_orbit N) ⟨χF, hχF_mem⟩ (ε₁ ^ 2) (sq_pos_of_pos hε₁_pos)
  let n : ℕ := j + N
  have hTn_dist : ‖(T ^ n) f - χF‖ < ε₁ ^ 2 := by
    have h1 : dist (w : Lp ℝ p μ) χF < ε₁ ^ 2 := hdist_Tn
    rw [dist_eq_norm] at h1; simpa only [← hj, n] using h1
  have hf_aem : AEStronglyMeasurable[m] (f : X → ℝ) μ :=
    (mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)).mp z.2
  let f' : X → ℝ := hf_aem.mk (f : X → ℝ)
  have hf'_meas : StronglyMeasurable[m] f' := hf_aem.stronglyMeasurable_mk
  have hf_eq : (f : X → ℝ) =ᵐ[μ] f' := hf_aem.ae_eq_mk
  have hφn_meas : Measurable[m, m] (φ^[n]) := hφ_meas.iterate n
  let W := iterCondWeight hm μ φ u n
  let h := rnDerivIterSub hm μ φ n
  let Q := condExpPullback hm μ φ hφ_meas n W
  let P : Set X := {x ∈ F | ε₁ ≤ |f' x - 1|}
  let R : Set X := {x ∈ Fᶜ | ε₁ ≤ |f' x|}
  let S : Set X := {x ∈ F | ε₁ ≤ |W x * f' ((φ^[n]) x) - 1|}
  let B : Set X := {x ∈ F | ε₁ ≤ (h x) ^ (1 / p.toReal) * |Q x * f' x|}
  have hP_meas : MeasurableSet[m] P :=
    hF_meas.inter ((hf'_meas.sub stronglyMeasurable_const).norm.measurable measurableSet_Ici)
  have hR_meas : MeasurableSet[m] R :=
    hF_meas.compl.inter (hf'_meas.norm.measurable measurableSet_Ici)
  have hS_meas : MeasurableSet[m] S := hF_meas.inter
    ((((stronglyMeasurable_iterCondWeight hm μ hφ_meas u n).mul
      (hf'_meas.comp_measurable hφn_meas)).sub stronglyMeasurable_const).norm.measurable
      measurableSet_Ici)
  have hB_meas : MeasurableSet[m] B := hF_meas.inter
    ((((stronglyMeasurable_rnDerivIterSub hm μ φ n).measurable.pow_const _).mul
      ((stronglyMeasurable_condExpPullback hm μ φ hφ_meas n W).mul hf'_meas).norm.measurable)
      measurableSet_Ici)
  have hf_sub_ae : (f - χF : Lp ℝ p μ) =ᵐ[μ] fun x ↦ f' x - F.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_sub f χF, hf_eq,
      indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))]
      with x h1 h2 h3
    change (f - χF : Lp ℝ p μ) x = f' x - F.indicator (fun _ ↦ (1 : ℝ)) x
    rw [h1, Pi.sub_apply, h2, h3]
  have hP_lt : μ P < δ₄ := by
    have hlt := measure_lt_of_norm_lt hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hf_dist (S := P) (by
      filter_upwards [ae_restrict_of_ae hf_sub_ae, ae_restrict_mem (hm P hP_meas)] with x hx hxP
      rw [hx, Set.indicator_of_mem hxP.1]; exact hxP.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hlt.trans_le (hε₁_pow.trans (min_le_left _ _))
  have hR_pre_lt : μ (F ∩ (φ^[n]) ⁻¹' R) < δ₄ := by
    have hlt := measure_lt_of_norm_lt hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hf_dist (S := R) (by
      filter_upwards [ae_restrict_of_ae hf_sub_ae, ae_restrict_mem (hm R hR_meas)] with x hx hxR
      rw [hx, Set.indicator_of_notMem hxR.1, sub_zero]; exact hxR.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hη n (by omega) R (hm R hR_meas) (hlt.trans_le (hε₁_pow.trans (min_le_right _ _)))
  have hS_lt : μ S < δ₄ := by
    have hTn_sub_ae : ((T ^ n) f - χF : Lp ℝ p μ) =ᵐ[μ]
        fun x ↦ W x * f' ((φ^[n]) x) - F.indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [Lp.coeFn_sub ((T ^ n) f) χF,
        coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc z.2 n,
        (hφ_qmp.iterate n).ae_eq_comp hf_eq,
        indicatorConstLp_coeFn (p := p) (hs := hm F hF_meas) (hμs := hF_fin.ne) (c := (1 : ℝ))]
        with x h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3
      change ((T ^ n) f - χF : Lp ℝ p μ) x = W x * f' ((φ^[n]) x) - F.indicator (fun _ ↦ 1) x
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have hlt := measure_lt_of_norm_lt hp_top (sq_pos_of_pos hε₁_pos) hε₁_pos hTn_dist (S := S) (by
      filter_upwards [ae_restrict_of_ae hTn_sub_ae, ae_restrict_mem (hm S hS_meas)] with x hx hxS
      rw [hx, Set.indicator_of_mem hxS.1]; exact hxS.2)
    rw [sq, mul_div_cancel_right₀ ε₁ hε₁_pos.ne'] at hlt
    exact hlt.trans_le (hε₁_pow.trans (min_le_left _ _))
  have hB_lt : μ B < δ₄ := by
    have hcomap_sf : SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n)) :=
      hsub.sigmaFinite_trim_comap_iterate hm hφ_qmp hφ_meas n
    have hmap_sf : SigmaFinite ((Measure.map (φ^[n]) μ).trim hm) :=
      sigmaFinite_trim_map_iterate_of_comap hm hφ_meas n hcomap_sf
    exact (measure_bad_pullback_lt hm μ p hp_top hφ_qmp hφ_meas hu hu_loc n (hW_loc n)
      hF_meas hF_fin (hN₁ n (by omega)).1 z.2 hf'_meas hf_eq hε₁_pos hTn_dist).trans_le
      (hε₁_pow.trans (min_le_left _ _))
  let V : Set X := F \ (P ∪ (φ^[n]) ⁻¹' R ∪ S ∪ B)
  have hV_meas : MeasurableSet[m] V :=
    hF_meas.diff (((hP_meas.union (hφn_meas hR_meas)).union hS_meas).union hB_meas)
  have hFV_lt : μ (F \ V) < δ := by
    have hcov : F \ V ⊆ (P ∪ (F ∩ (φ^[n]) ⁻¹' R)) ∪ (S ∪ B) := by
      intro x ⟨hxF, hxV⟩
      have hxbad : x ∈ P ∪ (φ^[n]) ⁻¹' R ∪ S ∪ B := by by_contra hnb; exact hxV ⟨hxF, hnb⟩
      rcases hxbad with ((hxP | hxR) | hxS) | hxB
      · exact Or.inl (Or.inl hxP)
      · exact Or.inl (Or.inr ⟨hxF, hxR⟩)
      · exact Or.inr (Or.inl hxS)
      · exact Or.inr (Or.inr hxB)
    calc μ (F \ V) ≤ μ ((P ∪ (F ∩ (φ^[n]) ⁻¹' R)) ∪ (S ∪ B)) := measure_mono hcov
      _ ≤ (μ P + μ (F ∩ (φ^[n]) ⁻¹' R)) + (μ S + μ B) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ < (δ₄ + δ₄) + (δ₄ + δ₄) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hP_lt hR_pre_lt) (ENNReal.add_lt_add hS_lt hB_lt)
      _ = δ' := by rw [← add_assoc, hδ₄_sum]
      _ ≤ δ := min_le_left δ 1
  have hess_inv : essSupInvRestrict μ V W ≤ ENNReal.ofReal ε := by
    rw [essSupInvRestrict_le_iff]
    have hnotF : ∀ᵐ x ∂μ, x ∉ F ∩ (φ^[n]) ⁻¹' F := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using (hN₁ n (by omega)).1
    filter_upwards [ae_restrict_mem (hm V hV_meas), ae_restrict_of_ae hnotF] with x hxV hxnotF
    have hfφ_lt : |f' ((φ^[n]) x)| < ε₁ := by
      by_contra hge
      exact hxV.2 (Or.inl (Or.inl (Or.inr ⟨fun hmem ↦ hxnotF ⟨hxV.1, hmem⟩, not_lt.mp hge⟩)))
    have hWf_lt : |W x * f' ((φ^[n]) x) - 1| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inl (Or.inr ⟨hxV.1, not_lt.mp hge⟩))
    have hWf_gt : 1 - ε₁ < |W x| * |f' ((φ^[n]) x)| := by
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (W x * f' ((φ^[n]) x))
      rw [abs_sub_comm, abs_one, abs_mul] at htri; linarith
    have hW_pos : 0 < |W x| := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), zero_mul] at hWf_gt; linarith
    have hinv_le : |W x|⁻¹ ≤ ε := by
      have h1 : 1 - ε₁ < |W x| * ε₁ := hWf_gt.trans (mul_lt_mul_of_pos_left hfφ_lt hW_pos)
      have h2 : |W x|⁻¹ ≤ ε₁ / (1 - ε₁) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hW_pos (by linarith : (0 : ℝ) < 1 - ε₁)]
        linarith
      exact h2.trans hε₁_ratio
    rw [← ENNReal.ofReal_inv_of_pos hW_pos]
    exact ENNReal.ofReal_le_ofReal hinv_le
  have hess_pull : essSupRestrict μ V (fun x ↦ (h x) ^ (1 / p.toReal) * Q x) ≤
      ENNReal.ofReal ε := by
    rw [essSupRestrict_le_iff]
    filter_upwards [ae_restrict_mem (hm V hV_meas)] with x hxV
    have hf_close : |f' x - 1| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inl (Or.inl (Or.inl ⟨hxV.1, not_lt.mp hge⟩)))
    have hf_gt : 1 - ε₁ < |f' x| := by
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (f' x)
      rw [abs_sub_comm, abs_one] at htri; linarith
    have hB_lt_x : (h x) ^ (1 / p.toReal) * |Q x * f' x| < ε₁ := by
      by_contra hge; exact hxV.2 (Or.inr ⟨hxV.1, not_lt.mp hge⟩)
    have hhr_nn : 0 ≤ (h x) ^ (1 / p.toReal) :=
      Real.rpow_nonneg (rnDerivIterSub_nonneg hm μ φ n x) _
    have hprod_le : |(h x) ^ (1 / p.toReal) * Q x| * (1 - ε₁) ≤ ε₁ := by
      rw [abs_mul, abs_of_nonneg hhr_nn]
      calc (h x) ^ (1 / p.toReal) * |Q x| * (1 - ε₁)
          ≤ (h x) ^ (1 / p.toReal) * |Q x| * |f' x| :=
            mul_le_mul_of_nonneg_left hf_gt.le (mul_nonneg hhr_nn (abs_nonneg _))
        _ = (h x) ^ (1 / p.toReal) * |Q x * f' x| := by rw [mul_assoc, abs_mul]
        _ ≤ ε₁ := hB_lt_x.le
    exact ENNReal.ofReal_le_ofReal
      (((le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ε₁)).mpr hprod_le).trans hε₁_ratio)
  exact ⟨V, n, hV_meas, Set.sdiff_subset, by omega, hFV_lt, hess_inv, hess_pull⟩

/-- **Theorem 2.4** (`main.tex:408-528`, ): Let $\varphi$ be a non-singular finitely
non-mixing transformation with $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A}$. If
$T_u : L^p(\Sigma) \to L^p(\mathcal{A})$ is subspace-hypercyclic with respect to
$L^p(\mathcal{A})$ ($1 \le p < \infty$), then for every $F \in \mathcal{A}$ with
$0 < \mu(F) < \infty$, there exist a sequence of $\mathcal{A}$-measurable subsets
$V_k \subseteq F$ and a strictly increasing sequence of integers $(n_k)$ such that
$\mu(F \setminus V_k) \to 0$,
$\|(\prod_{i=0}^{n_k - 1} E^{\mathcal{A}}(u) \circ \varphi^i)^{-1}|_{V_k}\|_\infty \to 0$, and
$\|(h^{\mathcal{A}}_{n_k})^{1/p}
[E^{\varphi^{-n_k}(\mathcal{A})}(\prod_{i=0}^{n_k - 1} E^{\mathcal{A}}(u) \circ \varphi^i)]
\circ \varphi^{-n_k}|_{V_k}\|_\infty \to 0$. -/
theorem theorem_2_4_necessary (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    (hhyp : IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_pos : 0 < μ F) (hF_fin : μ F < ⊤) :
    ∃ (V : ℕ → Set X) (n : ℕ → ℕ),
      (∀ k, MeasurableSet[m] (V k) ∧ V k ⊆ F) ∧ StrictMono n ∧
      Tendsto (fun k ↦ μ (F \ V k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)))
        atTop (nhds 0) ∧
      Tendsto (fun k ↦ essSupRestrict μ (V k) (fun x ↦
        (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          condExpPullback hm μ φ hφ_meas (n k) (iterCondWeight hm μ φ u (n k)) x))
        atTop (nhds 0) := by
  classical
  let step : ∀ (k : ℕ) (N_prev : ℕ),
      {p_vn : Set X × ℕ //
        MeasurableSet[m] p_vn.1 ∧ p_vn.1 ⊆ F ∧ N_prev < p_vn.2 ∧
        μ (F \ p_vn.1) < min (μ F) (ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
        essSupInvRestrict μ p_vn.1 (iterCondWeight hm μ φ u p_vn.2) ≤
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
        essSupRestrict μ p_vn.1 (fun x ↦
          (rnDerivIterSub hm μ φ p_vn.2 x) ^ (1 / p.toReal) *
            condExpPullback hm μ φ hφ_meas p_vn.2 (iterCondWeight hm μ φ u p_vn.2) x) ≤
          ENNReal.ofReal (1 / ((k : ℝ) + 1))} := fun k N_prev ↦ by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hδ : (0 : ℝ≥0∞) < min (μ F) (ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
      lt_min hF_pos (ENNReal.ofReal_pos.mpr hε)
    have hex := theorem_2_4_step hm μ p hp_top hφ_qmp hφ_meas hφ_fnm hu hu_loc hW_loc hhyp
      hF_meas hF_fin hε hδ N_prev
    exact ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec⟩
  let seq : ℕ → Set X × ℕ := Nat.rec (step 0 0).1 fun k prev ↦ (step (k + 1) prev.2).1
  let V : ℕ → Set X := fun k ↦ (seq k).1
  let n : ℕ → ℕ := fun k ↦ (seq k).2
  have hprop : ∀ k : ℕ,
      MeasurableSet[m] (V k) ∧ V k ⊆ F ∧ (∀ k', k = k' + 1 → n k' < n k) ∧
      μ (F \ V k) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupRestrict μ (V k) (fun x ↦
        (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          condExpPullback hm μ φ hφ_meas (n k) (iterCondWeight hm μ φ u (n k)) x) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    cases k with
    | zero =>
      have hs := (step 0 0).2
      exact ⟨hs.1, hs.2.1, fun _ h ↦ absurd h (Nat.succ_ne_zero _).symm,
        hs.2.2.2.1.trans_le (min_le_right _ _), hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    | succ k' =>
      have hs := (step (k' + 1) (seq k').2).2
      refine ⟨hs.1, hs.2.1, fun j hj ↦ ?_,
        hs.2.2.2.1.trans_le (min_le_right _ _), hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      cases hj; exact hs.2.2.1
  have htend_real : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
  refine ⟨V, n, fun k ↦ ⟨(hprop k).1, (hprop k).2.1⟩,
    strictMono_nat_of_lt_succ fun k ↦ (hprop (k + 1)).2.2.1 k rfl, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) (fun k ↦ (hprop k).2.2.2.1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) (fun k ↦ (hprop k).2.2.2.2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) (fun k ↦ (hprop k).2.2.2.2.2)

end PeriodicAndNecessary

end Papers.arxiv_2211_07939
