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

public import Papers.arxiv_2211_07939.OperatorApi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Subalgebra Bridge Lemmas for Conditional Type Operators

This module establishes the measure-theoretic and $L^p$-subspace bridge lemmas needed for the
characterizations of subspace-hypercyclicity, subspace-topological mixing, and non-hypercyclicity
in Section 2 of M. R. Azimi and Z. Naghdi, *Subspace-hypercyclic conditional type operators on
$L^p$-spaces* (`arXiv:2211.07939`, `main.tex:231-420`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_07939.ae_eq_zero_of_sigmaCondExp_eq_zero_of_nonneg`:
  Support containment for nonnegative conditional expectation (`main.tex:231-232`).
- `Papers.arxiv_2211_07939.ae_ne_zero_sigmaCondExp_of_denseRange`,
  `Papers.arxiv_2211_07939.isSubalgebraAeSurjective_of_denseRange`:
  Dense range of $T_u$ on $L^p(\mathcal{A})$ implies $E^{\mathcal{A}}(u) \neq 0$ a.e. and
  subalgebra a.e.-surjectivity $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e.
- `Papers.arxiv_2211_07939.condExpPullback_ae_eq_comp_normalInverse_iterate`:
  Pullback conditional expectation factorization under subalgebra a.e.-surjectivity.
- `Papers.arxiv_2211_07939.essSupRestrict_rnDerivIterSub_le`:
  Restricted $L^\infty$ domination comparing $h_n^{\mathcal{A}}$ and $h_n$.
- `Papers.arxiv_2211_07939.exists_bounded_memLp_subalgebra_dist_lt`:
  Dense approximation in $L^p(\mathcal{A})$ by bounded $\mathcal{A}$-measurable functions
  supported on finite-measure $\mathcal{A}$-measurable sets.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

section SubalgebraBridge

variable {X : Type*} {m m₀ : MeasurableSpace X}

private lemma measurableSet_trim_spanningSets (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (k : ℕ) :
    MeasurableSet[m] (@spanningSets X m (μ.trim hm) _ k) :=
  @measurableSet_spanningSets X m (μ.trim hm) _ k

private lemma measure_trim_spanningSets_lt_top (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (k : ℕ) :
    μ (@spanningSets X m (μ.trim hm) _ k) < ⊤ := by
  rw [← trim_measurableSet_eq hm (measurableSet_trim_spanningSets hm μ k)]
  exact @measure_spanningSets_lt_top X m (μ.trim hm) _ k

private lemma exists_mem_trim_spanningSets (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (x : X) :
    ∃ k : ℕ, x ∈ @spanningSets X m (μ.trim hm) _ k := by
  have hx : x ∈ ⋃ k, @spanningSets X m (μ.trim hm) _ k := by
    rw [@iUnion_spanningSets X m (μ.trim hm) _]; trivial
  exact Set.mem_iUnion.mp hx

/-! ## Support Containment for Nonnegative Conditional Expectation -/

/-- If a nonnegative $\mathcal{A}$-locally integrable function $f$ satisfies
$E^{\mathcal{A}}(f) = 0$ a.e. on an $\mathcal{A}$-measurable set $s$, then $f = 0$ a.e. on $s$. -/
theorem ae_eq_zero_of_sigmaCondExp_eq_zero_of_nonneg {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf_loc : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hf_nn : 0 ≤ᵐ[μ] f) {s : Set X} (hs : MeasurableSet[m] s)
    (hzero : ∀ᵐ x ∂(μ.restrict s), sigmaCondExp hm μ f x = 0) :
    ∀ᵐ x ∂(μ.restrict s), f x = 0 := by
  let B : ℕ → Set X := @spanningSets X m (μ.trim hm) _
  have hpiece : ∀ k, ∀ᵐ x ∂μ, x ∈ s ∩ B k → f x = 0 := by
    intro k
    have hsk_m : MeasurableSet[m] (s ∩ B k) := hs.inter (measurableSet_trim_spanningSets hm μ k)
    have hsk_fin : μ (s ∩ B k) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (measure_trim_spanningSets_lt_top hm μ k)
    have hf_int : IntegrableOn f (s ∩ B k) μ :=
      isLocallyIntegrableOnSubalgebra_iff.mp hf_loc (s ∩ B k) hsk_m hsk_fin
    have hzero_k : ∀ᵐ x ∂(μ.restrict (s ∩ B k)), sigmaCondExp hm μ f x = 0 :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hzero
    have hint_eq : ∫ x in s ∩ B k, f x ∂μ = 0 := by
      rw [← setIntegral_sigmaCondExp hf_loc hsk_m hsk_fin]
      calc ∫ x in s ∩ B k, sigmaCondExp hm μ f x ∂μ
          = ∫ _ in s ∩ B k, (0 : ℝ) ∂μ := integral_congr_ae hzero_k
        _ = 0 := integral_zero _ _
    have hf_ae0 : f =ᵐ[μ.restrict (s ∩ B k)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf_nn) hf_int).mp hint_eq
    exact (ae_restrict_iff' (hm (s ∩ B k) hsk_m)).mp hf_ae0
  refine (ae_restrict_iff' (hm s hs)).mpr ?_
  filter_upwards [ae_all_iff.mpr hpiece] with x hx hxs
  rcases exists_mem_trim_spanningSets hm μ x with ⟨k, hxk⟩
  exact hx k ⟨hxs, hxk⟩

/-! ## Consequences of Dense Range on $L^p(\mathcal{A})$ -/

private lemma measure_zero_of_sigmaCondExp_eq_zero_of_denseRange (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : Measurable[m, m] φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hdense : Dense {y : lpMeas ℝ ℝ m p μ | ∃ x : lpMeas ℝ ℝ m p μ,
      condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ) = (y : Lp ℝ p μ)})
    {s : Set X} (hs : MeasurableSet[m] s) (hμs : μ s < ⊤)
    (hzero : ∀ x ∈ s, sigmaCondExp hm μ u x = 0) :
    μ s = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  let g : X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : StronglyMeasurable[m] g := stronglyMeasurable_const.indicator hs
  have hg_mem : MemLp g p μ :=
    memLp_indicator_const p (hm s hs).nullMeasurableSet (1 : ℝ) (Or.inr hμs.ne)
  let yLp : Lp ℝ p μ := hg_mem.toLp g
  have hy_mem : yLp ∈ lpMeas ℝ ℝ m p μ := by
    rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
    exact hg_meas.aestronglyMeasurable.congr hg_mem.coeFn_toLp.symm
  let y : lpMeas ℝ ℝ m p μ := ⟨yLp, hy_mem⟩
  have hlower : ∀ x : lpMeas ℝ ℝ m p μ,
      (μ s).toReal ^ (1 / p.toReal) ≤
        dist (condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ)) yLp := by
    intro x
    let Tx : Lp ℝ p μ := condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ)
    have hTx : Tx =ᵐ[μ] fun t ↦ sigmaCondExp hm μ u t * (x : Lp ℝ p μ) (φ t) :=
      coeFn_condWeightedCompCLM_of_mem_lpMeas hm μ p hφ hu hu_loc x.2
    have hpoint : ∀ᵐ t ∂μ, ‖g t‖ ≤ ‖(Tx - yLp : Lp ℝ p μ) t‖ := by
      filter_upwards [hTx, hg_mem.coeFn_toLp, Lp.coeFn_sub Tx yLp] with t ht hyt hst
      rw [hst, Pi.sub_apply]
      by_cases hts : t ∈ s
      · simp only [g, Set.indicator_of_mem hts, Real.norm_eq_abs, abs_one]
        rw [ht, hzero t hts, zero_mul, hyt]
        simp [g, hts]
      · simp only [g, Set.indicator_of_notMem hts, norm_zero]
        exact norm_nonneg _
    have he_le : eLpNorm g p μ ≤ eLpNorm (Tx - yLp : Lp ℝ p μ) p μ :=
      eLpNorm_mono_ae (hg_meas.mono hm).aestronglyMeasurable hpoint
    have he_g : eLpNorm g p μ = μ s ^ (1 / p.toReal) := by
      rw [eLpNorm_indicator_const (hm s hs).nullMeasurableSet hp0 hp_top]; simp
    have htoReal : (μ s ^ (1 / p.toReal)).toReal ≤ ‖Tx - yLp‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp (Tx - yLp)).eLpNorm_ne_top (he_g ▸ he_le)
    rw [dist_eq_norm, ENNReal.toReal_rpow]
    exact htoReal
  by_contra hne
  have hpos : 0 < (μ s).toReal ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hne hμs.ne) _
  rcases Metric.dense_iff.mp hdense y ((μ s).toReal ^ (1 / p.toReal)) hpos with
    ⟨z, hz_ball, x, hx_eq⟩
  have hdist : dist (condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ)) yLp <
      (μ s).toReal ^ (1 / p.toReal) := by
    have hz_lt : dist z y < (μ s).toReal ^ (1 / p.toReal) := Metric.mem_ball.mp hz_ball
    rw [Subtype.dist_eq] at hz_lt
    rwa [← hx_eq] at hz_lt
  exact not_le_of_gt hdist (hlower x)

/-- If the range of $T_u$ restricted to $L^p(\mathcal{A})$ is dense in $L^p(\mathcal{A})$
for $1 \le p < \infty$, then $E^{\mathcal{A}}(u) \neq 0$ $\mu$-a.e. -/
theorem ae_ne_zero_sigmaCondExp_of_denseRange (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : Measurable[m, m] φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hdense : Dense {y : lpMeas ℝ ℝ m p μ | ∃ x : lpMeas ℝ ℝ m p μ,
      condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ) = (y : Lp ℝ p μ)}) :
    ∀ᵐ x ∂μ, sigmaCondExp hm μ u x ≠ 0 := by
  let Z : Set X := {x | sigmaCondExp hm μ u x = 0}
  have hZ_meas : MeasurableSet[m] Z :=
    (stronglyMeasurable_sigmaCondExp hm μ u).measurable (measurableSet_singleton 0)
  let B : ℕ → Set X := @spanningSets X m (μ.trim hm) _
  have hZ_null : μ Z = 0 := by
    have hsub : Z ⊆ ⋃ k, Z ∩ B k := fun x hx ↦ by
      rcases exists_mem_trim_spanningSets hm μ x with ⟨k, hxk⟩
      exact Set.mem_iUnion.mpr ⟨k, hx, hxk⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    exact measure_zero_of_sigmaCondExp_eq_zero_of_denseRange hm μ p hp_top hφ hu hu_loc hdense
      (hZ_meas.inter (measurableSet_trim_spanningSets hm μ k))
      ((measure_mono inter_subset_right).trans_lt (measure_trim_spanningSets_lt_top hm μ k))
      (fun x hx ↦ hx.1)
  rw [ae_iff]
  simpa [Z] using hZ_null

private lemma exists_preimage_ae_eq_of_bounded_piece (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {φ : X → X} (hφ : Measurable[m, m] φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hdense : Dense {y : lpMeas ℝ ℝ m p μ | ∃ x : lpMeas ℝ ℝ m p μ,
      condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ) = (y : Lp ℝ p μ)})
    (hu_ne : ∀ᵐ x ∂μ, sigmaCondExp hm μ u x ≠ 0)
    {A : Set X} (hA : MeasurableSet[m] A) (hμA : μ A < ⊤)
    {M : ℝ} (hM : ∀ x ∈ A, |sigmaCondExp hm μ u x| ≤ M) :
    ∃ t : Set X, MeasurableSet[m] t ∧ (A : Set X) =ᵐ[μ] φ ⁻¹' t := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isBoundedWeightedComp_iff.mp hu).1
  let g : X → ℝ := A.indicator (sigmaCondExp hm μ u)
  have hg_meas : StronglyMeasurable[m] g := (stronglyMeasurable_sigmaCondExp hm μ u).indicator hA
  have hg_mem : MemLp g p μ := by
    have hdom : MemLp (A.indicator (fun _ ↦ max M 0)) p μ :=
      memLp_indicator_const p (hm A hA).nullMeasurableSet (max M 0) (Or.inr hμA.ne)
    refine hdom.mono' (hg_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp only [g, Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact (hM x hx).trans (le_max_left M 0)
    · simp [g, Set.indicator_of_notMem hx]
  let gLp : Lp ℝ p μ := hg_mem.toLp g
  have hgLp_mem : gLp ∈ lpMeas ℝ ℝ m p μ := by
    rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
    exact hg_meas.aestronglyMeasurable.congr hg_mem.coeFn_toLp.symm
  let gSub : lpMeas ℝ ℝ m p μ := ⟨gLp, hgLp_mem⟩
  have happrox : ∀ j : ℕ, ∃ x : lpMeas ℝ ℝ m p μ,
      dist (condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ)) gLp < 1 / ((j : ℝ) + 1) := by
    intro j
    rcases Metric.dense_iff.mp hdense gSub (1 / ((j : ℝ) + 1)) (by positivity) with
      ⟨z, hz, x, hx_eq⟩
    refine ⟨x, ?_⟩
    have hlt : dist z gSub < 1 / ((j : ℝ) + 1) := Metric.mem_ball.mp hz
    rw [Subtype.dist_eq] at hlt
    rwa [← hx_eq] at hlt
  choose xs hxs using happrox
  let hs_ae : ∀ j, AEStronglyMeasurable[m] ((xs j : Lp ℝ p μ) : X → ℝ) μ :=
    fun j ↦ (mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)).mp (xs j).2
  let h : ℕ → X → ℝ := fun j ↦ (hs_ae j).mk ((xs j : Lp ℝ p μ) : X → ℝ)
  have hh_meas : ∀ j, StronglyMeasurable[m] (h j) := fun j ↦ (hs_ae j).stronglyMeasurable_mk
  let F : ℕ → X → ℝ := fun j z ↦ sigmaCondExp hm μ u z * h j (φ z)
  have hF_ae : ∀ j,
      ((condWeightedCompCLM hm μ p φ u hu (xs j : Lp ℝ p μ) : Lp ℝ p μ) : X → ℝ) =ᵐ[μ] F j := by
    intro j
    refine (coeFn_condWeightedCompCLM_of_mem_lpMeas hm μ p hφ hu hu_loc (xs j).2).trans ?_
    filter_upwards [hφ_qmp.ae_eq_comp (hs_ae j).ae_eq_mk] with z hz
    dsimp only [Function.comp_apply, F] at hz ⊢
    rw [hz]
  have h_eLpNorm_tendsto : Tendsto (fun j ↦ eLpNorm (F j - g) p μ) atTop (𝓝 0) := by
    have hdist_tendsto : Tendsto
        (fun j ↦ dist (condWeightedCompCLM hm μ p φ u hu (xs j : Lp ℝ p μ)) gLp) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hxs j).le) ?_
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h_eq : ∀ j, eLpNorm (F j - g) p μ =
        ENNReal.ofReal (dist (condWeightedCompCLM hm μ p φ u hu (xs j : Lp ℝ p μ)) gLp) := by
      intro j
      let Tj : Lp ℝ p μ := condWeightedCompCLM hm μ p φ u hu (xs j : Lp ℝ p μ)
      have hsub : (F j - g) =ᵐ[μ] ((Tj - gLp : Lp ℝ p μ) : X → ℝ) := by
        filter_upwards [hF_ae j, hg_mem.coeFn_toLp, Lp.coeFn_sub Tj gLp] with z hFz hgz hsz
        rw [hsz]
        change F j z - g z = Tj z - gLp z
        dsimp only [Tj, gLp]
        rw [hFz, hgz]
      rw [eLpNorm_congr_ae hsub, dist_eq_norm, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp (Tj - gLp)).eLpNorm_ne_top]
    simp_rw [h_eq]
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hdist_tendsto
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  rcases (tendstoInMeasure_of_tendsto_eLpNorm hp0 h_eLpNorm_tendsto).exists_seq_tendsto_ae with
    ⟨ns, _, hns_ae⟩
  have hlim_ind : ∀ᵐ z ∂μ,
      Tendsto (fun l ↦ h (ns l) (φ z)) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) z)) := by
    filter_upwards [hu_ne, hns_ae] with z hzu hzlim
    have hmul := hzlim.const_mul (sigmaCondExp hm μ u z)⁻¹
    have hsimp_lhs : (fun l ↦ (sigmaCondExp hm μ u z)⁻¹ * F (ns l) z) =
        fun l ↦ h (ns l) (φ z) := by
      ext l; simp [F, inv_mul_cancel_left₀ hzu]
    have hsimp_rhs : (sigmaCondExp hm μ u z)⁻¹ * g z = A.indicator (fun _ ↦ (1 : ℝ)) z := by
      by_cases hzA : z ∈ A <;> simp [g, hzA, inv_mul_cancel₀ hzu]
    rwa [hsimp_lhs, hsimp_rhs] at hmul
  have hcomap_meas : AEStronglyMeasurable[m.comap φ] (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    TauCeti.MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
      (fun l ↦ ((hh_meas (ns l)).comp_measurable (comap_measurable φ)).aestronglyMeasurable)
      hlim_ind
  rcases hcomap_meas.stronglyMeasurable_mk.measurable (measurableSet_singleton (1 : ℝ)) with
    ⟨t, ht, hpre⟩
  refine ⟨t, ht, ?_⟩
  filter_upwards [hcomap_meas.ae_eq_mk] with z hz
  rw [hpre, Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hzA : z ∈ A <;> simp [hzA, ← hz]

/-- If the range of $T_u$ restricted to $L^p(\mathcal{A})$ is dense in $L^p(\mathcal{A})$
for $1 \le p < \infty$, then $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e. -/
theorem isSubalgebraAeSurjective_of_denseRange (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : Measurable[m, m] φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hdense : Dense {y : lpMeas ℝ ℝ m p μ | ∃ x : lpMeas ℝ ℝ m p μ,
      condWeightedCompCLM hm μ p φ u hu (x : Lp ℝ p μ) = (y : Lp ℝ p μ)}) :
    IsSubalgebraAeSurjective m μ φ := by
  have hu_ne : ∀ᵐ x ∂μ, sigmaCondExp hm μ u x ≠ 0 :=
    ae_ne_zero_sigmaCondExp_of_denseRange hm μ p hp_top hφ hu hu_loc hdense
  rw [isSubalgebraAeSurjective_iff]
  intro s hs
  let B : ℕ → Set X := @spanningSets X m (μ.trim hm) _
  let A : ℕ → ℕ → Set X :=
    fun k M ↦ s ∩ B k ∩ {x | |sigmaCondExp hm μ u x| ≤ (M : ℝ)}
  have hpieces : ∀ k M, ∃ t : Set X, MeasurableSet[m] t ∧ (A k M : Set X) =ᵐ[μ] φ ⁻¹' t := by
    intro k M
    exact exists_preimage_ae_eq_of_bounded_piece hm μ p hφ hu hu_loc hdense hu_ne
      ((hs.inter (measurableSet_trim_spanningSets hm μ k)).inter
        ((stronglyMeasurable_sigmaCondExp hm μ u).norm.measurable measurableSet_Iic))
      ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt
        (measure_trim_spanningSets_lt_top hm μ k))
      (fun _ hx ↦ hx.2)
  choose T hT_meas hT_ae using hpieces
  refine ⟨⋃ k, ⋃ M, T k M, MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion (hT_meas k), ?_⟩
  have h_ae_all : ∀ᵐ x ∂μ, ∀ k M, (x ∈ A k M ↔ x ∈ φ ⁻¹' T k M) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun M ↦ hT_ae k M
  filter_upwards [h_ae_all] with x hx
  rw [Set.preimage_iUnion]
  simp only [Set.preimage_iUnion, Set.mem_iUnion]
  constructor
  · intro hxs
    rcases exists_mem_trim_spanningSets hm μ x with ⟨k, hxk⟩
    rcases exists_nat_ge |sigmaCondExp hm μ u x| with ⟨M, hM⟩
    exact ⟨k, M, (hx k M).mp ⟨⟨hxs, hxk⟩, hM⟩⟩
  · rintro ⟨k, M, hxT⟩
    exact ((hx k M).mpr hxT).1.1

/-! ## Factorization of Pullback Conditional Expectation -/

/-- When $\varphi$ is a normal transformation with $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e.,
the pullback conditional expectation $E^{\varphi^{-n}(\mathcal{A})}(g) \circ \varphi^{-n}$ agrees
a.e. with $g \circ \varphi^{-n}$ for every $\mathcal{A}$-measurable $\mathcal{A}$-locally
integrable function $g$. -/
theorem condExpPullback_ae_eq_comp_normalInverse_iterate (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ : IsNormalTransformation μ φ)
    (hφ_meas : Measurable[m, m] φ) (hsub : IsSubalgebraAeSurjective m μ φ) (n : ℕ)
    {g : X → ℝ} (hg_meas : StronglyMeasurable[m] g)
    (hg_loc : IsLocallyIntegrableOnSubalgebra hm μ g) :
    condExpPullback hm μ φ hφ_meas n g =ᵐ[μ] fun x ↦ g ((normalInverse μ φ)^[n] x) := by
  let ψ := normalInverse μ φ
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isNormalTransformation_iff.mp hφ).1
  have hφn_qmp : QuasiMeasurePreserving (φ^[n]) μ μ := hφ_qmp.iterate n
  have hψn_qmp : QuasiMeasurePreserving (ψ^[n]) μ μ :=
    (normalInverse_quasiMeasurePreserving hφ).iterate n
  have hw_ae_meas : AEStronglyMeasurable[m] (g ∘ (ψ^[n])) μ :=
    hsub.aestronglyMeasurable_comp_normalInverse_iterate hφ hg_meas n
  let w : X → ℝ := hw_ae_meas.mk (g ∘ (ψ^[n]))
  have hw_meas : StronglyMeasurable[m] w := hw_ae_meas.stronglyMeasurable_mk
  have hgψ_eq_w : g ∘ (ψ^[n]) =ᵐ[μ] w := hw_ae_meas.ae_eq_mk
  have hg_eq_wφ : g =ᵐ[μ] w ∘ (φ^[n]) := by
    have hcomp := hφn_qmp.ae_eq_comp hgψ_eq_w
    filter_upwards [hcomp] with x hx
    dsimp only [Function.comp_apply] at hx ⊢
    rwa [normalInverse_iterate_leftInverse hφ n x] at hx
  have hg_comap_meas : AEStronglyMeasurable[m.comap (φ^[n])] g μ :=
    ⟨w ∘ (φ^[n]), hw_meas.comp_measurable (comap_measurable (φ^[n])), hg_eq_wφ⟩
  have hg_comap_loc : IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ g := by
    rw [isLocallyIntegrableOnSubalgebra_iff]
    intro s hs hμs
    rcases hs with ⟨t, ht, rfl⟩
    exact isLocallyIntegrableOnSubalgebra_iff.mp hg_loc _ ((hφ_meas.iterate n) ht) hμs
  have : SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n)) :=
    hsub.sigmaFinite_trim_comap_iterate hm hφ_qmp hφ_meas n
  have hce : sigmaCondExp (comap_iterate_le hm hφ_meas n) μ g =ᵐ[μ] g :=
    sigmaCondExp_of_aestronglyMeasurable hg_comap_meas hg_comap_loc
  have hpull_φ : (condExpPullback hm μ φ hφ_meas n g) ∘ (φ^[n]) =ᵐ[μ] w ∘ (φ^[n]) := by
    rw [condExpPullback_comp_iterate hm μ φ hφ_meas n g]
    exact hce.trans hg_eq_wφ
  have hpull_w : condExpPullback hm μ φ hφ_meas n g =ᵐ[μ] w := by
    have hcomp := hψn_qmp.ae_eq_comp hpull_φ
    filter_upwards [hcomp] with x hx
    dsimp only [Function.comp_apply] at hx
    rwa [normalInverse_iterate_rightInverse hφ n x] at hx
  exact hpull_w.trans hgψ_eq_w.symm

/-! ## Restricted $L^\infty$ Bound for Subalgebra Radon-Nikodym Derivatives -/

private lemma sigmaFinite_of_trim_local {hm : m ≤ m₀} {ν : @Measure X m₀}
    [SigmaFinite (ν.trim hm)] : SigmaFinite ν := by
  let S : ℕ → Set X := @spanningSets X m (ν.trim hm) _
  have hSm : ∀ k, MeasurableSet[m] (S k) :=
    fun k ↦ @measurableSet_spanningSets X m (ν.trim hm) _ k
  exact ⟨⟨{
    set := S
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      rw [← trim_measurableSet_eq hm (hSm k)]
      exact @measure_spanningSets_lt_top X m (ν.trim hm) _ k
    spanning := @iUnion_spanningSets X m (ν.trim hm) _
  }⟩⟩

private lemma rpow_mul_abs_le_iff_mul_rpow_le {r a C q : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hq : 0 < q) :
    r ^ (1 / q) * |a| ≤ C ↔ r * |a| ^ q ≤ C ^ q := by
  have h1q : 0 < 1 / q := one_div_pos.mpr hq
  have hlhs_nn : 0 ≤ r ^ (1 / q) * |a| := mul_nonneg (Real.rpow_nonneg hr _) (abs_nonneg a)
  have hpow : (r ^ (1 / q) * |a|) ^ q = r * |a| ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr _) (abs_nonneg a), ← Real.rpow_mul hr,
      one_div_mul_cancel hq.ne', Real.rpow_one]
  constructor
  · intro h
    rw [← hpow]
    exact Real.rpow_le_rpow hlhs_nn h hq.le
  · intro h
    have h1 := Real.rpow_le_rpow (mul_nonneg hr (Real.rpow_nonneg (abs_nonneg a) _)) h h1q.le
    rw [← hpow, ← Real.rpow_mul hlhs_nn, mul_one_div_cancel hq.ne', Real.rpow_one,
      ← Real.rpow_mul hC, mul_one_div_cancel hq.ne', Real.rpow_one] at h1
    exact h1

/-- Restricted $L^\infty$ domination comparing the subalgebra Radon-Nikodym derivative
$h_n^{\mathcal{A}}$ against the full-space Radon-Nikodym derivative $h_n$ when multiplied by an
$\mathcal{A}$-measurable function $g$. -/
theorem essSupRestrict_rnDerivIterSub_le (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite μ] [SigmaFinite (μ.trim hm)] {φ : X → X}
    (hφ : QuasiMeasurePreserving φ μ μ) (n : ℕ)
    [SigmaFinite ((Measure.map (φ^[n]) μ).trim hm)]
    {V : Set X} (hV : MeasurableSet[m] V) {g : X → ℝ} (hg_meas : StronglyMeasurable[m] g)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) * g x) ≤
      essSupRestrict μ V (fun x ↦ (rnDerivIter μ φ n x) ^ (1 / p.toReal) * g x) := by
  set R : ℝ≥0∞ := essSupRestrict μ V (fun x ↦ (rnDerivIter μ φ n x) ^ (1 / p.toReal) * g x)
  by_cases hR_top : R = ⊤
  · rw [hR_top]; exact le_top
  have hR_lt : R < ⊤ := lt_top_iff_ne_top.mpr hR_top
  let C : ℝ := R.toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hR_eq : ENNReal.ofReal C = R := ENNReal.ofReal_toReal hR_top
  let q : ℝ := p.toReal
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (by
    simpa [q] using ENNReal.toReal_mono hp_top hp1)
  have : SigmaFinite (Measure.map (φ^[n]) μ) := sigmaFinite_of_trim_local (hm := hm)
  let k : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|g x| ^ q)
  have hk_meas : Measurable[m] k :=
    ENNReal.measurable_ofReal.comp ((hg_meas.norm.measurable).pow_const q)
  let D : ℝ≥0∞ := ENNReal.ofReal (C ^ q)
  have hD_lt : D < ⊤ := ENNReal.ofReal_lt_top
  have hfull_ae : ∀ᵐ x ∂(μ.restrict V), k x * ENNReal.ofReal (rnDerivIter μ φ n x) ≤ D := by
    filter_upwards [ae_abs_le_of_essSupRestrict_lt_top hR_lt] with x hx
    have hr : 0 ≤ rnDerivIter μ φ n x := rnDerivIter_nonneg μ φ n x
    have hx' : (rnDerivIter μ φ n x) ^ (1 / q) * |g x| ≤ C := by
      rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _)] at hx
    rw [show k x * ENNReal.ofReal (rnDerivIter μ φ n x) =
      ENNReal.ofReal (rnDerivIter μ φ n x * |g x| ^ q) by rw [mul_comm, ← ENNReal.ofReal_mul hr]]
    exact ENNReal.ofReal_le_ofReal ((rpow_mul_abs_le_iff_mul_rpow_le hr hC_nn hq_pos).mp hx')
  have hset_bound : ∀ s : Set X, MeasurableSet[m] s → s ⊆ V →
      ∫⁻ x in s, k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ ≤ D * μ s := by
    intro s hs hsV
    calc ∫⁻ x in s, k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ
        = ∫⁻ x in (φ^[n]) ⁻¹' s, k ((φ^[n]) x) ∂μ :=
            (setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub hm hφ n hk_meas hs).symm
      _ = ∫⁻ x in s, k x * ENNReal.ofReal (rnDerivIter μ φ n x) ∂μ :=
            setLIntegral_comp_iterate_eq_rnDerivIter hφ n (hk_meas.mono hm le_rfl) (hm s hs)
      _ ≤ ∫⁻ _ in s, D ∂μ :=
            lintegral_mono_ae (ae_mono (Measure.restrict_mono hsV le_rfl) hfull_ae)
      _ = D * μ s := setLIntegral_const s D
  let B : ℕ → Set X := @spanningSets X m (μ.trim hm) _
  have hsub_ae : ∀ᵐ x ∂(μ.restrict V),
      k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ≤ D := by
    let E : Set X := {x ∈ V | D < k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x)}
    let S : ℕ → ℕ → Set X := fun j r ↦
      V ∩ B j ∩ {x | D + ENNReal.ofReal (1 / ((r : ℝ) + 1)) ≤
        k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x)}
    have hE_sub : E ⊆ ⋃ j, ⋃ r, S j r := by
      intro x ⟨hxV, hxgt⟩
      rcases exists_mem_trim_spanningSets hm μ x with ⟨j, hxj⟩
      let y : ℝ≥0∞ := k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x)
      have h_ex_r : ∃ r : ℕ, D + ENNReal.ofReal (1 / ((r : ℝ) + 1)) ≤ y := by
        by_cases hy_top : y = ⊤
        · exact ⟨0, by rw [hy_top]; exact le_top⟩
        · have hdiff : 0 < y.toReal - D.toReal :=
            sub_pos.mpr ((ENNReal.toReal_lt_toReal hD_lt.ne hy_top).mpr hxgt)
          rcases exists_nat_one_div_lt hdiff with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have h1 : D + ENNReal.ofReal (1 / ((r : ℝ) + 1)) =
              ENNReal.ofReal (D.toReal + 1 / ((r : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hD_lt.ne]
          rw [h1, ← ENNReal.ofReal_toReal hy_top]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      rcases h_ex_r with ⟨r, hr⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨r, ⟨hxV, hxj⟩, hr⟩⟩
    have hS_null : ∀ j r, μ (S j r) = 0 := by
      intro j r
      have hS_meas : MeasurableSet[m] (S j r) :=
        (hV.inter (measurableSet_trim_spanningSets hm μ j)).inter
          ((hk_meas.mul (ENNReal.measurable_ofReal.comp
            (stronglyMeasurable_rnDerivIterSub hm μ φ n).measurable)) measurableSet_Ici)
      have hS_fin : μ (S j r) < ⊤ :=
        (measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt
          (measure_trim_spanningSets_lt_top hm μ j)
      let δ : ℝ≥0∞ := ENNReal.ofReal (1 / ((r : ℝ) + 1))
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
      have hle : (D + δ) * μ (S j r) ≤ D * μ (S j r) := by
        calc (D + δ) * μ (S j r)
            = ∫⁻ _ in S j r, (D + δ) ∂μ := (setLIntegral_const (S j r) (D + δ)).symm
          _ ≤ ∫⁻ x in S j r, k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ :=
              lintegral_mono_ae ((ae_restrict_iff' (hm (S j r) hS_meas)).mpr
                (Filter.Eventually.of_forall fun _ hx ↦ hx.2))
          _ ≤ D * μ (S j r) :=
              hset_bound (S j r) hS_meas (inter_subset_left.trans inter_subset_left)
      rw [add_mul] at hle
      by_contra hne
      have hlt : D * μ (S j r) < D * μ (S j r) + δ * μ (S j r) :=
        ENNReal.lt_add_right (ENNReal.mul_ne_top hD_lt.ne hS_fin.ne)
          (ENNReal.mul_pos hδ_pos.ne' hne).ne'
      exact not_le_of_gt hlt hle
    have hE_null : μ E = 0 :=
      measure_mono_null hE_sub (measure_iUnion_null fun j ↦ measure_iUnion_null (hS_null j))
    refine (ae_restrict_iff' (hm V hV)).mpr ?_
    rw [ae_iff]
    have hset_eq : {x | ¬(x ∈ V → k x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ≤ D)} = E := by
      ext x; simp [E]
    rwa [hset_eq]
  rw [essSupRestrict_le_iff]
  filter_upwards [hsub_ae] with x hx
  have hr : 0 ≤ rnDerivIterSub hm μ φ n x := rnDerivIterSub_nonneg hm μ φ n x
  have hpow_le : rnDerivIterSub hm μ φ n x * |g x| ^ q ≤ C ^ q := by
    have h1 : ENNReal.ofReal (rnDerivIterSub hm μ φ n x * |g x| ^ q) ≤ ENNReal.ofReal (C ^ q) := by
      rwa [ENNReal.ofReal_mul hr, mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC_nn _)).mp h1
  have hle_C := (rpow_mul_abs_le_iff_mul_rpow_le hr hC_nn hq_pos).mpr hpow_le
  rw [← hR_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _)]
  exact ENNReal.ofReal_le_ofReal hle_C

/-! ## Dense Approximation in $L^p(\mathcal{A})$ by Bounded Finite-Support Functions -/

/-- Every function in $L^p(\mathcal{A})$ ($1 \le p < \infty$) can be approximated arbitrarily
closely in $L^p$-distance by a bounded $\mathcal{A}$-measurable function vanishing outside an
$\mathcal{A}$-measurable set of finite measure. -/
theorem exists_bounded_memLp_subalgebra_dist_lt (hm : m ≤ m₀) (μ : @Measure X m₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (f : lpMeas ℝ ℝ m p μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ℝ) (F : Set X),
      MeasurableSet[m] F ∧ μ F < ⊤ ∧ StronglyMeasurable[m] g ∧
      (∃ M : ℝ, ∀ x, |g x| ≤ M) ∧ (∀ x, x ∉ F → g x = 0) ∧
      ∃ hg : MemLp g p μ, dist (hg.toLp g) (f : Lp ℝ p μ) < ε := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  let e := lpMeasToLpTrimLie ℝ ℝ p μ hm
  have hdense := @Lp.simpleFunc.denseRange X ℝ m _ p (μ.trim hm) _ hp_top
  rcases Metric.denseRange_iff.mp hdense (e f) ε hε with ⟨sLp, hsLp_dist⟩
  rw [dist_comm] at hsLp_dist
  let s : @SimpleFunc X m ℝ := @Lp.simpleFunc.toSimpleFunc X ℝ m _ p (μ.trim hm) sLp
  have hs_trim : MemLp (s : X → ℝ) p (μ.trim hm) :=
    @Lp.simpleFunc.memLp X ℝ m _ p (μ.trim hm) sLp
  have hs_mem : MemLp (s : X → ℝ) p μ := memLp_of_memLp_trim hm hs_trim
  let F : Set X := {x | s x ≠ 0}
  have hF_meas : MeasurableSet[m] F := @SimpleFunc.measurableSet_preimage X ℝ m s {0}ᶜ
  have hF_fin : μ F < ⊤ := by
    rw [← trim_measurableSet_eq hm hF_meas]
    have hfin_pre : ∀ y : ℝ, y ≠ 0 → (μ.trim hm) (s ⁻¹' {y}) < ⊤ :=
      (@SimpleFunc.memLp_iff X ℝ m _ (μ.trim hm) p s hp0 hp_top).mp hs_trim
    have hF_sub : F ⊆ ⋃ y ∈ (@SimpleFunc.range X ℝ m s).erase 0, s ⁻¹' {y} := fun x hx ↦
      Set.mem_biUnion (Finset.mem_erase.mpr ⟨hx, @SimpleFunc.mem_range_self X ℝ m s x⟩) rfl
    exact (measure_mono hF_sub).trans_lt <| (measure_biUnion_finset_le _ _).trans_lt <|
      ENNReal.sum_lt_top.mpr fun y hy ↦ hfin_pre y (Finset.mem_erase.mp hy).1
  have hs_toLp_eq : hs_trim.toLp (s : X → ℝ) = (sLp : Lp ℝ p (μ.trim hm)) :=
    Lp.ext (hs_trim.coeFn_toLp.trans
      (@Lp.simpleFunc.toSimpleFunc_eq_toFun X ℝ m _ p (μ.trim hm) sLp))
  have hdist_eq : dist (hs_mem.toLp (s : X → ℝ)) (f : Lp ℝ p μ) =
      dist (sLp : Lp ℝ p (μ.trim hm)) (e f) := by
    calc dist (hs_mem.toLp (s : X → ℝ)) (f : Lp ℝ p μ)
        = dist (e.symm (hs_trim.toLp (s : X → ℝ))) f := by
            rw [Subtype.dist_eq, lpMeasToLpTrimLie_symm_toLp hm (s : X → ℝ) hs_trim]
      _ = dist (e.symm (hs_trim.toLp (s : X → ℝ))) (e.symm (e f)) := by
            rw [e.symm_apply_apply]
      _ = dist (hs_trim.toLp (s : X → ℝ)) (e f) := e.symm.isometry.dist_eq _ _
      _ = dist (sLp : Lp ℝ p (μ.trim hm)) (e f) := by rw [hs_toLp_eq]
  refine ⟨(s : X → ℝ), F, hF_meas, hF_fin, @SimpleFunc.stronglyMeasurable X ℝ m _ s,
    ⟨∑ c ∈ @SimpleFunc.range X ℝ m s, |c|, fun x ↦
      Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (@SimpleFunc.mem_range_self X ℝ m s x)⟩,
    fun x hx ↦ not_not.mp hx, hs_mem, hdist_eq.trans_lt hsLp_dist⟩

end SubalgebraBridge

end Papers.arxiv_2211_07939
