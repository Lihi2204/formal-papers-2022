module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import Papers.arxiv_2212_01975.ControlAndLegendre
public import TauCeti.Probability.LargeDeviations.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc

/-!
# Large-Deviation Rate Functional and Tonelli Compactness (`arXiv:2212.01975`)

Section 5.4--5.5 (`\reff{21.03.23-1}`, `\reff{RF}`) and Section 5.5 goodness of the path rate
functional for Pechersky, Presman, and Yambartsev (*"Sojourn times of Markov symmetric processes in
continuous time"*, `arXiv:2212.01975`, `1DCase_v20_2nd_revision.tex`).

## Main declarations

* `pathExtension`, `pathRateFunctional`, `pathRateFunctionalIcc`: continuous extension and path
  large-deviation rate functional on `C(Set.Icc 0 T, ℝ)` and `C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1)`.
* `rateFunctional_ne_top_elim`, `rateFunctional_abs_sub_mul_le`, `abs_sub_le_rateFunctional_of_le`:
  AC/range elimination and superlinear increment bounds on finite-action paths.
* `lowerSemicontinuous_pathRateFunctional`, `isCompact_sublevel_pathRateFunctional`,
  `isGoodRateFunction_pathRateFunctional`, `isGoodRateFunction_pathRateFunctionalIcc`: Tonelli
  lower semicontinuity and Arzelà--Ascoli compact sublevels (`IsGoodRateFunction`).
* `rateFunctional_eq_lintegral_paperIntegrand`, `rateFunctional_eq_intervalIntegral_paperIntegrand`,
  `rateFunctional_eq_intervalIntegral_paperIntegrand_of_contDiffOn`: identification of
  `rateFunctional` with the explicit `\reff{RF}` integrand `lagrangianPaperIntegrand`.

## Source correspondence

* Section 5.4 (`\reff{16.1}`, `\reff{21.03.23-1}`, Theorem 3.7 of Feng--Kurtz):
  `lowerSemicontinuous_pathRateFunctional`, `isCompact_sublevel_pathRateFunctional`,
  `isGoodRateFunction_pathRateFunctional`, `isGoodRateFunction_pathRateFunctionalIcc`.
* Section 5.5 (equation (5.19)): `rateFunctional_eq_lintegral_paperIntegrand`,
  `rateFunctional_eq_intervalIntegral_paperIntegrand`,
  `rateFunctional_eq_intervalIntegral_paperIntegrand_of_contDiffOn`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_01975
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-- Finite action `rateFunctional lam T γ ≠ ∞` implies `γ` is absolutely continuous on `[0, T]` and
takes values in `[0, 1]`. -/
theorem rateFunctional_ne_top_elim {lam T : ℝ} {γ : ℝ → ℝ}
    (hfin : rateFunctional lam T γ ≠ ∞) :
    AbsolutelyContinuousOnInterval γ 0 T ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_contra h; rw [rateFunctional_def, ite_eq_right h] at hfin; exact hfin rfl

/-- Continuous extension of `γ ∈ C(Set.Icc 0 T, ℝ)` to `ℝ` via projection onto `[0, T]`. -/
def pathExtension (T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ)) (t : ℝ) : ℝ :=
  γ (Set.projIcc 0 T hT t)
/-- Definitional expansion of `pathExtension`. -/
theorem pathExtension_def (T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ)) (t : ℝ) :
    pathExtension T hT γ t = γ (Set.projIcc 0 T hT t) := by rfl
/-- Evaluation of `pathExtension` on `[0, T]`. -/
@[simp] theorem pathExtension_apply_mem {T : ℝ} (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : pathExtension T hT γ t = γ ⟨t, ht⟩ := by
  rw [pathExtension_def, Set.projIcc_of_mem hT ht]

/-- `rateFunctional` depends only on the restriction of `γ` to `[0, T]`. -/
theorem rateFunctional_congr_Icc {lam T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → ℝ}
    (h : EqOn γ₁ γ₂ (Set.Icc 0 T)) : rateFunctional lam T γ₁ = rateFunctional lam T γ₂ := by
  classical
  rw [rateFunctional_def, rateFunctional_def]
  have hAC : AbsolutelyContinuousOnInterval γ₁ 0 T ↔ AbsolutelyContinuousOnInterval γ₂ 0 T :=
    ⟨fun h1 ↦ h1.congr (by rwa [uIcc_of_le hT]),
      fun h2 ↦ h2.congr (by rw [uIcc_of_le hT]; exact h.symm)⟩
  have hm : (∀ t ∈ Set.Icc 0 T, γ₁ t ∈ Set.Icc (0 : ℝ) 1) ↔
      ∀ t ∈ Set.Icc 0 T, γ₂ t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨fun h1 t ht ↦ h ht ▸ h1 t ht, fun h2 t ht ↦ h ht ▸ h2 t ht⟩
  by_cases hc : AbsolutelyContinuousOnInterval γ₁ 0 T ∧ ∀ t ∈ Set.Icc 0 T, γ₁ t ∈ Set.Icc (0 : ℝ) 1
  · rw [ite_eq_left hc, ite_eq_left ⟨hAC.mp hc.1, hm.mp hc.2⟩,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hnh : γ₁ =ᶠ[𝓝 t] γ₂ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ h (Set.Ioo_subset_Icc_self hs)
    rw [h (Set.Ioo_subset_Icc_self ht), hnh.deriv_eq]
  · rw [ite_eq_right hc, ite_eq_right fun h2 ↦ hc ⟨hAC.mpr h2.1, hm.mpr h2.2⟩]

/-- Path large-deviation rate functional on `C(Set.Icc 0 T, ℝ)`. -/
def pathRateFunctional (lam T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ)) : ℝ≥0∞ :=
  rateFunctional lam T (pathExtension T hT γ)
/-- Definitional expansion of `pathRateFunctional`. -/
theorem pathRateFunctional_def (lam T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ)) :
    pathRateFunctional lam T hT γ = rateFunctional lam T (pathExtension T hT γ) := by rfl

/-- Weighted superlinear increment bound on subintervals of `[0, T]` when `γ ≤ M`. -/
theorem rateFunctional_abs_sub_mul_le {lam T M : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hM0 : 0 ≤ M) {γ : ℝ → ℝ} (hfin : rateFunctional lam T γ ≠ ∞) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) (hγM : ∀ r ∈ Set.Icc s t, γ r ≤ M) {kappa : ℝ} (hk : 0 ≤ kappa) :
    ENNReal.ofReal (kappa * |γ t - γ s|) ≤
      (∫⁻ r in Set.Ioc s t, lagrangian lam (γ r) (deriv γ r)) +
        ENNReal.ofReal (M * hamiltonian lam 1 kappa * (t - s)) := by
  have hAC_st := (rateFunctional_ne_top_elim hfin).1.mono
    (by rw [uIcc_of_le hst, uIcc_of_le hT]; exact Set.Icc_subset_Icc hs ht)
  have hint_d : IntegrableOn (deriv γ) (Set.Ioc s t) volume := by
    have hi := hAC_st.intervalIntegrable_deriv.def'
    rwa [uIoc_of_le hst] at hi
  have hle : kappa * |γ t - γ s| ≤ ∫ r in Set.Ioc s t, kappa * |deriv γ r| := by
    rw [← hAC_st.integral_deriv_eq_sub, intervalIntegral.integral_of_le hst, integral_const_mul]
    simpa only [Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (deriv γ)) hk
  calc ENNReal.ofReal (kappa * |γ t - γ s|)
      ≤ ENNReal.ofReal (∫ r in Set.Ioc s t, kappa * |deriv γ r|) := ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ r in Set.Ioc s t, ENNReal.ofReal (kappa * |deriv γ r|) :=
        ofReal_integral_eq_lintegral_ofReal (hint_d.norm.const_mul kappa)
          (ae_of_all _ fun r ↦ mul_nonneg hk (abs_nonneg _))
    _ ≤ ∫⁻ r in Set.Ioc s t, (lagrangian lam (γ r) (deriv γ r) +
          ENNReal.ofReal (M * hamiltonian lam 1 kappa)) := setLIntegral_mono' measurableSet_Ioc
        fun r hr ↦ abs_mul_le_lagrangian_add_of_le hlam (hγM r ⟨hr.1.le, hr.2⟩) kappa (deriv γ r)
    _ = (∫⁻ r in Set.Ioc s t, lagrangian lam (γ r) (deriv γ r)) +
          ENNReal.ofReal (M * hamiltonian lam 1 kappa * (t - s)) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
          ENNReal.ofReal_mul (mul_nonneg hM0 (hamiltonian_nonneg hlam zero_le_one kappa)), mul_comm]

/-- Superlinear increment bound on subintervals of `[0, T]` for finite-action paths. -/
theorem abs_sub_le_rateFunctional_of_le {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    {γ : ℝ → ℝ} (hfin : rateFunctional lam T γ ≠ ∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) {kappa : ℝ} (hk : 0 ≤ kappa) :
    ENNReal.ofReal (kappa * |γ t - γ s|) ≤
      (∫⁻ r in Set.Ioc s t, lagrangian lam (γ r) (deriv γ r)) +
        ENNReal.ofReal (hamiltonian lam 1 kappa * (t - s)) := by
  simpa using rateFunctional_abs_sub_mul_le hlam hT zero_le_one hfin hs hst ht
    (fun r hr ↦ ((rateFunctional_ne_top_elim hfin).2 r ⟨hs.trans hr.1, hr.2.trans ht⟩).2) hk

private def partTerm (lam T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ))
    (m : ℕ) (a b κ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (κ j * (pathExtension T hT γ (b j) - pathExtension T hT γ (a j)) -
    lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, pathExtension T hT γ r)

private def pathDualSup (lam T : ℝ) (hT : 0 ≤ T) (γ : C(Set.Icc 0 T, ℝ)) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (a : Fin m → ℝ) (b : Fin m → ℝ)
    (_ : (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ T) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin m)) fun j ↦ Set.Ioc (a j) (b j))
    (κ : Fin m → ℝ), ENNReal.ofReal (partTerm lam T hT γ m a b κ)

private lemma ofReal_integral_le_lintegral_ofReal {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  calc ENNReal.ofReal (∫ x, f x ∂μ)
      ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) := ENNReal.ofReal_le_ofReal
        (integral_mono hf (hf.sup (integrable_zero _ _ _)) fun _ ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ := ofReal_integral_eq_lintegral_ofReal
        (hf.sup (integrable_zero _ _ _)) (ae_of_all _ fun _ ↦ le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        congr with x; by_cases hx : 0 ≤ f x
        · rw [max_eq_left hx]
        · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

private lemma pathDualSup_le_rateFunctional {lam T : ℝ} (hT : 0 < T)
    {γ : C(Set.Icc 0 T, ℝ)} (_hmem : ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1) :
    pathDualSup lam T hT.le γ ≤ pathRateFunctional lam T hT.le γ := by
  classical
  by_cases hfin : pathRateFunctional lam T hT.le γ = ∞; · rw [hfin]; exact le_top
  have hprop := rateFunctional_ne_top_elim hfin
  rw [pathRateFunctional_def, rateFunctional_def, ite_eq_left hprop]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ iSup_le fun κ ↦ ?_
  set g := pathExtension T hT.le γ
  have hgc : Continuous g := γ.continuous.comp continuous_projIcc
  have hterm : ∀ j : Fin m, ENNReal.ofReal (κ j * (g (b j) - g (a j)) -
        lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, g r) ≤
      ∫⁻ r in Set.Ioc (a j) (b j), lagrangian lam (g r) (deriv g r) := fun j ↦ by
    have haj := hab.1 j
    have hAC_j := hprop.1.mono
      (by rw [uIcc_of_le haj.2.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc haj.1 haj.2.2)
    have hH : Continuous (fun r ↦ hamiltonian lam (g r) (κ j)) := by
      rw [show (fun r ↦ hamiltonian lam (g r) (κ j)) =
        fun r ↦ lam * g r * (Real.exp (κ j) + Real.exp (-κ j) - 2) by ext r; rw [hamiltonian_def]]
      fun_prop
    have hint : Integrable (fun r ↦ κ j * deriv g r - hamiltonian lam (g r) (κ j))
        (volume.restrict (Set.Ioc (a j) (b j))) := by
      have hi := ((hAC_j.intervalIntegrable_deriv.const_mul (κ j)).sub
        hH.continuousOn.intervalIntegrable).def'
      rwa [uIoc_of_le haj.2.1] at hi
    rw [show κ j * (g (b j) - g (a j)) - lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) *
          ∫ r in a j..b j, g r =
        ∫ r in Set.Ioc (a j) (b j), (κ j * deriv g r - hamiltonian lam (g r) (κ j)) by
      rw [← intervalIntegral.integral_of_le haj.2.1, ← hAC_j.integral_deriv_eq_sub,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hAC_j.intervalIntegrable_deriv.const_mul _)
          (hgc.continuousOn.intervalIntegrable.const_mul _)]
      congr with r; rw [hamiltonian_def]; ring]
    refine (ofReal_integral_le_lintegral_ofReal hint).trans (lintegral_mono fun r ↦ ?_)
    rw [lagrangian_def]
    exact le_iSup (fun k : ℝ ↦ ENNReal.ofReal (k * deriv g r - hamiltonian lam (g r) k)) (κ j)
  have ofReal_sum_le : ∀ s : Finset (Fin m),
      ENNReal.ofReal (∑ j ∈ s, (κ j * (g (b j) - g (a j)) -
        lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, g r)) ≤
      ∑ j ∈ s, ENNReal.ofReal (κ j * (g (b j) - g (a j)) -
        lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, g r) := fun s ↦
    Finset.induction_on s (by simp) fun i s hi ih ↦ by
      simpa [Finset.sum_insert hi] using ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  have hsum : ENNReal.ofReal (partTerm lam T hT.le γ m a b κ) ≤
      ∑ j : Fin m, ∫⁻ r in Set.Ioc (a j) (b j), lagrangian lam (g r) (deriv g r) :=
    (ofReal_sum_le Finset.univ).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
  rw [← lintegral_biUnion_finset (by simpa using hab.2) (fun _ _ ↦ measurableSet_Ioc)] at hsum
  exact hsum.trans (lintegral_mono_set <| Set.iUnion₂_subset fun j _ r hr ↦
    ⟨(hab.1 j).1.trans_lt hr.1, hr.2.trans (hab.1 j).2.2⟩)

private lemma ac_of_pathDualSup_lt_top {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T)
    {γ : C(Set.Icc 0 T, ℝ)} (hmem : ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1)
    (hlt : pathDualSup lam T hT.le γ < ∞) :
    AbsolutelyContinuousOnInterval (pathExtension T hT.le γ) 0 T := by
  classical
  set g := pathExtension T hT.le γ; set M : ℝ := (pathDualSup lam T hT.le γ).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg; rw [absolutelyContinuousOnInterval_iff]; intro ε hε
  set κ₀ : ℝ := (2 * (M + 1)) / ε; have hκ₀ : 0 < κ₀ := by positivity
  set H₁ : ℝ := lam * (Real.exp κ₀ + Real.exp (-κ₀) - 2)
  have hH₁ : 0 ≤ H₁ := by simpa [hamiltonian_def] using hamiltonian_nonneg hlam zero_le_one κ₀
  set δ : ℝ := (ε * κ₀) / (2 * (H₁ + 1)); refine ⟨δ, by positivity, fun ⟨n, P⟩ hE hlen ↦ ?_⟩
  simp only [AbsolutelyContinuousOnInterval.disjWithin, Finset.mem_range, uIcc_of_le hT.le,
    mem_ofPred_eq] at hE
  let a : Fin n → ℝ := fun j ↦ min (P j.1).1 (P j.1).2
  let b : Fin n → ℝ := fun j ↦ max (P j.1).1 (P j.1).2
  let κ : Fin n → ℝ := fun j ↦ if g (a j) ≤ g (b j) then κ₀ else -κ₀
  have hadm : (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ T) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (fun j ↦ Set.Ioc (a j) (b j)) :=
    ⟨fun j ↦ ⟨le_min (hE.1 j.1 j.2).1.1 (hE.1 j.1 j.2).2.1, min_le_max,
      max_le (hE.1 j.1 j.2).1.2 (hE.1 j.1 j.2).2.2⟩, fun i _ j _ hij ↦ by
      simpa [a, b, uIoc] using hE.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) (Fin.val_ne_of_ne hij)⟩
  have hpart_le : partTerm lam T hT.le γ n a b κ ≤ M := by
    by_cases hp : 0 ≤ partTerm lam T hT.le γ n a b κ
    · have htot : ENNReal.ofReal (partTerm lam T hT.le γ n a b κ) ≤ pathDualSup lam T hT.le γ := by
        rw [pathDualSup]; exact le_iSup_of_le n <| le_iSup_of_le a <| le_iSup_of_le b <|
          le_iSup_of_le hadm <| le_iSup (fun k ↦ ENNReal.ofReal (partTerm lam T hT.le γ n a b k)) κ
      rwa [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_le_ofReal_iff hM0] at htot
    · exact (le_of_not_ge hp).trans hM0
  have h1_sum : ∑ j : Fin n, κ j * (g (b j) - g (a j)) =
      κ₀ * ∑ i ∈ Finset.range n, |g (P i).1 - g (P i).2| := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hab : |g (P j.1).1 - g (P j.1).2| = |g (b j) - g (a j)| := by
      rcases le_total (P j.1).1 (P j.1).2 with h | h <;> simp [a, b, h, abs_sub_comm]
    rw [hab]; dsimp [κ]; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have h2_sum : ∑ j : Fin n, lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, g r ≤
      H₁ * ∑ i ∈ Finset.range n, dist (P i).1 (P i).2 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) = H₁ by
      dsimp [κ, H₁]; split_ifs <;> simp [add_comm]]
    refine mul_le_mul_of_nonneg_left ?_ hH₁
    have h1 : ∫ r in a j..b j, g r ≤ b j - a j := by
      have h2 := intervalIntegral.integral_mono_on (a := a j) (b := b j) (μ := volume) min_le_max
        (γ.continuous.comp continuous_projIcc).continuousOn.intervalIntegrable
        intervalIntegrable_const fun r _ ↦ (hmem (Set.projIcc 0 T hT.le r)).2
      simpa [g, pathExtension_def] using h2
    simpa [a, b, max_sub_min_eq_abs', Real.dist_eq] using h1
  rw [partTerm, Finset.sum_sub_distrib] at hpart_le
  have hsum_dist : ∑ i ∈ Finset.range n, dist (g (P i).1) (g (P i).2) ≤ (M + H₁ * δ) / κ₀ := by
    simp only [Real.dist_eq]; rw [le_div_iff₀ hκ₀]
    linarith [hpart_le, h1_sum, h2_sum, mul_le_mul_of_nonneg_left hlen.le hH₁]
  have hM_half : M / κ₀ < ε / 2 := by
    dsimp [κ₀]; rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hH_half : H₁ * δ / κ₀ < ε / 2 := by
    dsimp [δ]; rw [show H₁ * ((ε * κ₀) / (2 * (H₁ + 1))) / κ₀ = (ε / 2) * (H₁ / (H₁ + 1)) by
      field_simp [hκ₀.ne', (by positivity : H₁ + 1 ≠ 0)]]
    nlinarith [(div_lt_one (by positivity : 0 < H₁ + 1)).mpr (by linarith : H₁ < H₁ + 1)]
  linarith [hsum_dist, show (M + H₁ * δ) / κ₀ = M / κ₀ + H₁ * δ / κ₀ by ring]

private lemma continuous_integral_zero_eq_zero {g : ℝ → ℝ} (hg_cont : Continuous g) {a b : ℝ}
    (hab : a < b) (hnn : ∀ r ∈ Set.Icc a b, 0 ≤ g r) (hint0 : ∫ r in a..b, g r = 0) :
    ∀ r ∈ Set.Icc a b, g r = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hint0
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hnn r ⟨hr.1.le, hr.2⟩)
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hint0
  have hIoo : Set.Ioo a b ⊆ g ⁻¹' {0} := fun r hr ↦ by
    by_contra hne
    have hvol0 : volume (Set.Ioo a b ∩ {y | g y ≠ 0}) = 0 := measure_mono_null
      (fun y hy ↦ by simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨⟨hy.1.1, hy.1.2.le⟩, hy.2⟩)
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp hz))
    exact absurd (((isOpen_Ioo.inter (isOpen_ne_fun hg_cont continuous_const)).measure_eq_zero_iff
      volume).mp hvol0) (Set.Nonempty.ne_empty ⟨r, hr, hne⟩)
  exact fun r hr ↦ (isClosed_singleton.preimage hg_cont).closure_subset
    (closure_mono hIoo (by rw [closure_Ioo hab.ne]; exact hr))

private def gridPt (T : ℝ) (n j : ℕ) : ℝ := (j : ℝ) * (T / (n + 1 : ℝ))

private lemma gridPt_Icc {T : ℝ} (hT : 0 < T) (n : ℕ) (j : Fin (n + 1)) :
    Set.Icc (gridPt T n j.1) (gridPt T n (j.1 + 1)) ⊆ Set.Icc 0 T := fun _ hr ↦
  ⟨(mul_nonneg (Nat.cast_nonneg _) (div_pos hT (by positivity)).le).trans hr.1,
    hr.2.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt))
      (div_pos hT (by positivity)).le).trans_eq (by
        push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]))⟩

private lemma find_gridPt {T : ℝ} (hT : 0 < T) (n : ℕ) {r : ℝ} (h0 : 0 < r) (hrT : r ≤ T) :
    ∃ j : Fin (n + 1), r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) := by
  set h : ℝ := T / (n + 1 : ℝ); have hh : 0 < h := by positivity
  set m : ℕ := Nat.ceil (r / h); have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (div_pos h0 hh)
  have hm2 : m ≤ n + 1 := Nat.ceil_le.mpr (by rw [div_le_iff₀ hh]; exact hrT.trans_eq (by
    dsimp [h]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]))
  refine ⟨⟨m - 1, by omega⟩, (lt_div_iff₀ hh).mp (Nat.lt_ceil.mp (Nat.sub_lt hm1 zero_lt_one)), ?_⟩
  have h2 : r / h ≤ ((m - 1 + 1 : ℕ) : ℝ) := by rw [Nat.sub_add_cancel hm1]; exact Nat.le_ceil _
  change r ≤ ↑(m - 1 + 1) * h; rwa [div_le_iff₀ hh] at h2

private lemma gridPt_disjoint {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (n + 1)))
      (fun j ↦ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1))) := fun i _ j _ hij ↦ by
  have hh : 0 ≤ T / (n + 1 : ℝ) := (div_pos hT (by positivity)).le
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Set.disjoint_left.mpr fun _ hri hrj ↦ not_le_of_gt hrj.1
      (hri.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh))
  · exact Set.disjoint_left.mpr fun _ hri hrj ↦ not_le_of_gt hri.1
      (hrj.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh))

private lemma grid_avg_vel_tendsto {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hgc : Continuous g)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 T) (hderiv : HasDerivAt g (deriv g r) r) :
    let avg (n j : ℕ) : ℝ := (∫ s in gridPt T n j..gridPt T n (j + 1), g s) / (T / (n + 1 : ℝ))
    let vel (n j : ℕ) : ℝ := (g (gridPt T n (j + 1)) - g (gridPt T n j)) / (T / (n + 1 : ℝ))
    let pS (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := ∑ j : Fin (n + 1),
      if r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) then c n j.1 else 0
    Tendsto (pS avg) atTop (𝓝 (g r)) ∧ Tendsto (pS vel) atTop (𝓝 (deriv g r)) := by
  intro avg vel pS
  have heval : ∀ (n : ℕ) (c : ℕ → ℝ) (j : Fin (n + 1)),
      r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) →
      (∑ k : Fin (n + 1), if r ∈ Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))
        then c k.1 else 0) = c j.1 := fun n c j hrj ↦ by
    rw [Finset.sum_eq_single j (fun k _ hne ↦ ite_eq_right
      (Set.disjoint_left.mp (gridPt_disjoint hT n trivial trivial hne.symm) hrj))
      (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left hrj]
  have htend_h : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, T / (n + 1 : ℝ) < δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hT)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    calc T / (n + 1 : ℝ) = T * (1 / (n + 1 : ℝ)) := by ring
      _ ≤ T * (1 / (N + 1 : ℝ)) := mul_le_mul_of_nonneg_left h1 hT.le
      _ < T * (δ / T) := mul_lt_mul_of_pos_left hN hT
      _ = δ := by field_simp [hT.ne']
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hgc.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := htend_h δ hδ; refine ⟨N, fun n hn ↦ ?_⟩
    set h : ℝ := T / (n + 1 : ℝ); have hh : 0 < h := by positivity
    obtain ⟨j, hj⟩ := find_gridPt hT n hr.1 hr.2
    have hlen : gridPt T n (j.1 + 1) - gridPt T n j.1 = h := by dsimp [gridPt, h]; push_cast; ring
    have hint_bd : |∫ s in gridPt T n j.1..gridPt T n (j.1 + 1), (g s - g r)| ≤ (ε / 2) * h := by
      rw [← Real.norm_eq_abs, ← show |gridPt T n (j.1 + 1) - gridPt T n j.1| = h by
        rw [hlen, abs_of_pos hh]]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (show gridPt T n j.1 ≤ gridPt T n (j.1 + 1) by linarith)] at hs
      exact (hb (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [hs.1, hs.2, hj.1, hj.2, hN n hn, hlen])).le
    have hsub : avg n j.1 - g r =
        (∫ s in gridPt T n j.1..gridPt T n (j.1 + 1), (g s - g r)) / h := by
      dsimp [avg]; rw [show T / (n + 1 : ℝ) = h from rfl, intervalIntegral.integral_sub
        hgc.continuousOn.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hlen]; field_simp [hh.ne']
    dsimp only [pS]; rw [heval n (avg n) j hj, Real.dist_eq, hsub, abs_div, abs_of_pos hh]
    exact ((div_le_iff₀ hh).mpr hint_bd).trans_lt (half_lt_self hε)
  · obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hderiv.hasFDerivAt.isLittleO) (half_pos hε))
    obtain ⟨N, hN⟩ := htend_h δ hδ; refine ⟨N, fun n hn ↦ ?_⟩
    set h : ℝ := T / (n + 1 : ℝ); have hh : 0 < h := by positivity
    obtain ⟨j, hj⟩ := find_gridPt hT n hr.1 hr.2
    have h1 : gridPt T n j.1 + h = gridPt T n (j.1 + 1) := by dsimp [gridPt, h]; push_cast; ring
    have ha_bd := @hb (gridPt T n j.1)
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hj.1)]; linarith [hj.2, hN n hn])
    have hb_bd := @hb (gridPt T n (j.1 + 1))
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.2)]; linarith [hj.1, hN n hn])
    simp only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] at ha_bd hb_bd
    have hdiff : |g (gridPt T n (j.1 + 1)) - g (gridPt T n j.1) - deriv g r * h| ≤ (ε / 2) * h := by
      have htri := abs_sub_le (g (gridPt T n (j.1 + 1)) - g r - (gridPt T n (j.1 + 1) - r) *
        deriv g r) 0 (g (gridPt T n j.1) - g r - (gridPt T n j.1 - r) * deriv g r)
      rw [show (g (gridPt T n (j.1 + 1)) - g r - (gridPt T n (j.1 + 1) - r) * deriv g r) -
          (g (gridPt T n j.1) - g r - (gridPt T n j.1 - r) * deriv g r) =
          g (gridPt T n (j.1 + 1)) - g (gridPt T n j.1) - deriv g r * h by rw [← h1]; ring,
        sub_zero, zero_sub, abs_neg] at htri
      rw [abs_of_neg (sub_neg.mpr hj.1)] at ha_bd; rw [abs_of_nonneg (sub_nonneg.mpr hj.2)] at hb_bd
      linarith [htri, show (ε / 2) * (gridPt T n (j.1 + 1) - r) +
        (ε / 2) * (r - gridPt T n j.1) = (ε / 2) * h by rw [← h1]; ring]
    dsimp only [pS]; rw [heval n (vel n) j hj, Real.dist_eq, show vel n j.1 - deriv g r =
        (g (gridPt T n (j.1 + 1)) - g (gridPt T n j.1) - deriv g r * h) / h by
          dsimp [vel]; rw [show T / (n + 1 : ℝ) = h from rfl]; field_simp [hh.ne'],
      abs_div, abs_of_pos hh]
    exact ((div_le_iff₀ hh).mpr hdiff).trans_lt (half_lt_self hε)

private lemma rateFunctional_le_pathDualSup {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    {γ : C(Set.Icc 0 T, ℝ)} (hmem : ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1)
    (hAC : AbsolutelyContinuousOnInterval (pathExtension T hT.le γ) 0 T) :
    pathRateFunctional lam T hT.le γ ≤ pathDualSup lam T hT.le γ := by
  classical
  set g := pathExtension T hT.le γ
  have hgc : Continuous g := γ.continuous.comp continuous_projIcc
  have hgm : ∀ r ∈ Set.Icc 0 T, g r ∈ Set.Icc (0 : ℝ) 1 := fun r _ ↦ hmem (Set.projIcc 0 T hT.le r)
  rw [pathRateFunctional_def, rateFunctional_def, ite_eq_left ⟨hAC, hgm⟩]
  let avg (n j : ℕ) : ℝ := (∫ r in gridPt T n j..gridPt T n (j + 1), g r) / (T / (n + 1 : ℝ))
  let vel (n j : ℕ) : ℝ := (g (gridPt T n (j + 1)) - g (gridPt T n j)) / (T / (n + 1 : ℝ))
  let gS (n : ℕ) (r : ℝ) : ℝ := ∑ j : Fin (n + 1),
    if r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) then avg n j.1 else 0
  let vS (n : ℕ) (r : ℝ) : ℝ := ∑ j : Fin (n + 1),
    if r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) then vel n j.1 else 0
  let Fs (n : ℕ) (r : ℝ) : ℝ≥0∞ := lagrangian lam (gS n r) (vS n r)
  have hglt : ∀ n j : ℕ, gridPt T n j < gridPt T n (j + 1) := fun n j ↦ by
    dsimp [gridPt]; push_cast; nlinarith [div_pos hT (by positivity : (0 : ℝ) < n + 1)]
  have hstep_le : ∀ n : ℕ, ∫⁻ r in Set.Ioc 0 T, Fs n r ≤ pathDualSup lam T hT.le γ := fun n ↦ by
    set h : ℝ := T / (n + 1 : ℝ); have hh : 0 < h := by positivity
    let a : Fin (n + 1) → ℝ := fun j ↦ gridPt T n j.1
    let b : Fin (n + 1) → ℝ := fun j ↦ gridPt T n (j.1 + 1)
    let κ : Fin (n + 1) → ℝ := fun j ↦
      if avg n j.1 = 0 then 0 else Real.arsinh (vel n j.1 / (2 * lam * avg n j.1))
    let term (j : Fin (n + 1)) : ℝ := κ j * (g (b j) - g (a j)) -
      lam * (Real.exp (κ j) + Real.exp (-κ j) - 2) * ∫ r in a j..b j, g r
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), Set.Ioc (a j) (b j)) =
        Set.Ioc 0 T := by
      ext r; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_Ioc]
      exact ⟨fun ⟨j, h1, h2⟩ ↦ ⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans_lt h1,
        (gridPt_Icc hT n j ⟨h1.le, h2⟩).2⟩, fun ⟨h0, hrT⟩ ↦ find_gridPt hT n h0 hrT⟩
    have hterm : ∀ j : Fin (n + 1),
        0 ≤ term j ∧ ∫⁻ r in Set.Ioc (a j) (b j), Fs n r = ENNReal.ofReal (term j) := fun j ↦ by
      have hcongr : ∀ r ∈ Set.Ioc (a j) (b j), Fs n r = lagrangian lam (avg n j.1) (vel n j.1) :=
        fun r hr ↦ by
          have he : ∀ c : ℕ → ℝ, (∑ k : Fin (n + 1), if r ∈ Set.Ioc (a k) (b k) then c k.1 else 0) =
              c j.1 := fun c ↦ by
            rw [Finset.sum_eq_single j (fun k _ hne ↦ ite_eq_right
              (Set.disjoint_left.mp (gridPt_disjoint hT n trivial trivial hne.symm) hr))
              (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left hr]
          dsimp only [Fs, gS, vS]; rw [he (avg n), he (vel n)]
      have hconst : ∫⁻ r in Set.Ioc (a j) (b j), Fs n r =
          lagrangian lam (avg n j.1) (vel n j.1) * ENNReal.ofReal h := by
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, Real.volume_Ioc,
          show b j - a j = h by dsimp [a, b, gridPt, h]; push_cast; ring]
      have havg_nn : 0 ≤ avg n j.1 := div_nonneg (intervalIntegral.integral_nonneg
        (hglt n j.1).le fun r hr ↦ (hgm r (gridPt_Icc hT n j hr)).1) hh.le
      rcases eq_or_lt_of_le havg_nn with h0 | hpos
      · have hint0 : ∫ r in a j..b j, g r = 0 := by
          have := congrArg (· * h) h0.symm; dsimp [avg, a, b, h] at this ⊢
          rwa [div_mul_cancel₀ _ hh.ne', zero_mul] at this
        have hz := continuous_integral_zero_eq_zero hgc (hglt n j.1)
          (fun r hr ↦ (hgm r (gridPt_Icc hT n j hr)).1) hint0
        have hv0 : vel n j.1 = 0 := by
          dsimp [vel]; rw [hz _ ⟨(hglt n j.1).le, le_rfl⟩, hz _ ⟨le_rfl, (hglt n j.1).le⟩]; ring
        have ht0 : term j = 0 := by
          dsimp [term]; rw [show κ j = 0 from ite_eq_left h0.symm, hint0]; ring
        rw [ht0, hconst, ← h0, hv0, lagrangian_zero_zero, zero_mul, ENNReal.ofReal_zero]
        exact ⟨le_rfl, rfl⟩
      · have hfy := (fenchel_young_lagrangian_eq_iff hlam hpos (κ j) (vel n j.1)).mpr
          (by
            rw [show κ j = _ from ite_eq_right hpos.ne']
            have ha : 0 < 2 * lam * avg n j.1 := by positivity
            have h1 := Real.sinh_arsinh (vel n j.1 / (2 * lam * avg n j.1))
            rw [Real.sinh_eq] at h1
            have h2 : Real.exp (Real.arsinh (vel n j.1 / (2 * lam * avg n j.1))) -
                Real.exp (-Real.arsinh (vel n j.1 / (2 * lam * avg n j.1))) =
                2 * (vel n j.1 / (2 * lam * avg n j.1)) := by linarith
            rw [h2]; field_simp [hlam.ne', hpos.ne'])
        have hgdiff : h * vel n j.1 = g (b j) - g (a j) := by
          dsimp [vel, a, b]; rw [show T / (n + 1 : ℝ) = h from rfl]; field_simp [hh.ne']
        have havg_int : h * avg n j.1 = ∫ r in a j..b j, g r := by
          dsimp [avg, a, b]; rw [show T / (n + 1 : ℝ) = h from rfl]; field_simp [hh.ne']
        have ht_eq : term j = h * lagrangianReal lam (avg n j.1) (vel n j.1) := by
          have hL : lagrangianReal lam (avg n j.1) (vel n j.1) =
              κ j * vel n j.1 - hamiltonian lam (avg n j.1) (κ j) := by linarith
          dsimp [term]; rw [hL, hamiltonian_def, ← hgdiff, ← havg_int]; ring
        refine ⟨ht_eq ▸ mul_nonneg hh.le (lagrangianReal_nonneg hlam hpos _), ?_⟩
        rw [hconst, lagrangian_eq_ofReal_lagrangianReal hlam hpos, ← ENNReal.ofReal_mul
          (lagrangianReal_nonneg hlam hpos _), ht_eq, mul_comm]
    calc ∫⁻ r in Set.Ioc 0 T, Fs n r
        = ∑ j : Fin (n + 1), ∫⁻ r in Set.Ioc (a j) (b j), Fs n r := by
          rw [← hunion, lintegral_biUnion_finset (by simpa using gridPt_disjoint hT n)
            (fun _ _ ↦ measurableSet_Ioc)]
      _ = ENNReal.ofReal (partTerm lam T hT.le γ (n + 1) a b κ) := by
          simp_rw [(hterm _).2]; rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hterm j).1]; rfl
      _ ≤ pathDualSup lam T hT.le γ := le_iSup_of_le (n + 1) <| le_iSup_of_le a <|
          le_iSup_of_le b <| le_iSup_of_le ⟨fun j ↦ ⟨(gridPt_Icc hT n j ⟨le_rfl,
            (hglt n j.1).le⟩).1, (hglt n j.1).le,
            (gridPt_Icc hT n j ⟨(hglt n j.1).le, le_rfl⟩).2⟩, gridPt_disjoint hT n⟩ <|
          le_iSup (fun k ↦ ENNReal.ofReal (partTerm lam T hT.le γ (n + 1) a b k)) κ
  have hmeas_p : ∀ (n : ℕ) (c : ℕ → ℝ), Measurable fun r ↦ ∑ j : Fin (n + 1),
      if r ∈ Set.Ioc (gridPt T n j.1) (gridPt T n (j.1 + 1)) then c j.1 else 0 := fun n c ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.ite measurableSet_Ioc measurable_const
  have hmeas_F : ∀ n : ℕ, Measurable (Fs n) := fun n ↦
    (lowerSemicontinuous_lagrangian lam).measurable.comp
      ((hmeas_p n (avg n)).prodMk (hmeas_p n (vel n)))
  have hae_liminf : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 T)),
      lagrangian lam (g r) (deriv g r) ≤ liminf (fun n ↦ Fs n r) atTop := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hAC.ae_differentiableAt] with r hdiff hr
    obtain ⟨hg_t, hv_t⟩ := grid_avg_vel_tendsto hT hgc hr
      (hdiff (by rw [uIcc_of_le hT.le]; exact Set.Ioc_subset_Icc_self hr)).hasDerivAt
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ le_liminf_of_le (by isBoundedDefault) ?_
    exact (hg_t.prodMk_nhds hv_t).eventually
      ((lowerSemicontinuous_lagrangian lam (g r, deriv g r) y hy).mono fun _ h ↦ h.le)
  calc ∫⁻ r in Set.Ioc 0 T, lagrangian lam (g r) (deriv g r)
      ≤ ∫⁻ r in Set.Ioc 0 T, liminf (fun n ↦ Fs n r) atTop := lintegral_mono_ae hae_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ r in Set.Ioc 0 T, Fs n r) atTop := lintegral_liminf_le hmeas_F
    _ ≤ pathDualSup lam T hT.le γ :=
        liminf_le_of_frequently_le' (Eventually.of_forall hstep_le).frequently

/-- Lower semicontinuity of `pathRateFunctional` on `C(Set.Icc 0 T, ℝ)` (`0 < lam, 0 ≤ T`). -/
theorem lowerSemicontinuous_pathRateFunctional {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    LowerSemicontinuous (pathRateFunctional lam T hT) := by
  classical
  let box (γ : C(Set.Icc 0 T, ℝ)) : ℝ≥0∞ :=
    if ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1 then 0 else ∞
  have hLSC_dual : LowerSemicontinuous (pathDualSup lam T hT) := by
    refine lowerSemicontinuous_iSup fun m ↦ lowerSemicontinuous_iSup fun a ↦
      lowerSemicontinuous_iSup fun b ↦ lowerSemicontinuous_iSup fun _ ↦
        lowerSemicontinuous_iSup fun κ ↦ Continuous.lowerSemicontinuous
          (f := fun γ : C(Set.Icc 0 T, ℝ) ↦ ENNReal.ofReal (partTerm lam T hT γ m a b κ))
          (ENNReal.continuous_ofReal.comp ?_)
    have hce : ∀ r : ℝ, Continuous (fun γ : C(Set.Icc 0 T, ℝ) ↦ pathExtension T hT γ r) :=
      fun r ↦ continuous_eval_const (Set.projIcc 0 T hT r)
    have hci : ∀ c d : ℝ, Continuous (fun γ : C(Set.Icc 0 T, ℝ) ↦
        ∫ r in c..d, pathExtension T hT γ r) := fun c d ↦ by
      have hcont : ∀ g : C(Set.Icc 0 T, ℝ), Continuous (fun r ↦ pathExtension T hT g r) :=
        fun g ↦ g.continuous.comp continuous_projIcc
      rw [Metric.continuous_iff]; intro γ ε hε
      refine ⟨ε / (|d - c| + 1), by positivity, fun γ' hd ↦ ?_⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
          (hcont γ').continuousOn.intervalIntegrable (hcont γ).continuousOn.intervalIntegrable,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦
        ((ContinuousMap.dist_apply_le_dist _).trans_lt hd).le).trans_lt ?_
      rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith [abs_nonneg (d - c)]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((hce _).sub (hce _))).sub (continuous_const.mul (hci _ _))
  have hLSC_box : LowerSemicontinuous box := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
    have hpre : box ⁻¹' Set.Iic α = if α = ∞ then Set.univ
        else { γ : C(Set.Icc 0 T, ℝ) | ∀ x, γ x ∈ Set.Icc (0 : ℝ) 1 } := by
      ext γ; simp only [Set.mem_preimage, Set.mem_Iic, box]; split_ifs with h1 h2 <;> simp_all
    rw [hpre]; split_ifs; · exact isClosed_univ
    rw [show { γ : C(Set.Icc 0 T, ℝ) | ∀ x, γ x ∈ Set.Icc (0 : ℝ) 1 } =
      ⋂ x : Set.Icc 0 T, (fun γ : C(Set.Icc 0 T, ℝ) ↦ γ x) ⁻¹' Set.Icc (0 : ℝ) 1 by ext γ; simp]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_eval_const x)
  have heq : pathRateFunctional lam T hT = fun γ ↦ pathDualSup lam T hT γ + box γ := by
    ext γ; dsimp [box]
    by_cases hmem : ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1
    · rw [ite_eq_left hmem, add_zero]
      rcases eq_or_lt_of_le hT with rfl | hTpos
      · have h0 : pathDualSup lam 0 hT γ = 0 :=
          le_antisymm (iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦
            iSup_le fun hab ↦ iSup_le fun κ ↦ by
              rw [show partTerm lam 0 hT γ m a b κ = 0 from Finset.sum_eq_zero fun j _ ↦ by
                rw [le_antisymm ((hab.1 j).2.1.trans (hab.1 j).2.2) (hab.1 j).1,
                  le_antisymm (hab.1 j).2.2 ((hab.1 j).1.trans (hab.1 j).2.1)]; simp,
                ENNReal.ofReal_zero]) bot_le
        rw [h0, pathRateFunctional_def, rateFunctional_def, ite_eq_left ⟨.refl _ 0, fun t _ ↦
          hmem (Set.projIcc 0 0 hT t)⟩, Set.Ioc_self, Measure.restrict_empty,
          lintegral_zero_measure]
      · refine le_antisymm ?_ (pathDualSup_le_rateFunctional hTpos hmem)
        by_cases htop : pathDualSup lam T hT γ = ∞; · rw [htop]; exact le_top
        exact rateFunctional_le_pathDualSup hlam hTpos hmem
          (ac_of_pathDualSup_lt_top hlam.le hTpos hmem (lt_top_iff_ne_top.mpr htop))
    · rw [ite_eq_right hmem, add_top, pathRateFunctional_def, rateFunctional_def,
        ite_eq_right (fun ⟨_, h2⟩ ↦ hmem fun x ↦ by simpa [x.2] using h2 x.1 x.2)]
  rw [heq]; exact hLSC_dual.add hLSC_box

/-- Compactness of finite sublevel sets `{γ | pathRateFunctional lam T hT γ ≤ α}`
via superlinear velocity coercivity and Arzelà--Ascoli (`0 < lam, 0 ≤ T`). -/
theorem isCompact_sublevel_pathRateFunctional {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    {α : ℝ≥0∞} (hα : α ≠ ∞) :
    IsCompact { γ : C(Set.Icc 0 T, ℝ) | pathRateFunctional lam T hT γ ≤ α } := by
  classical
  let S : Set C(Set.Icc 0 T, ℝ) := { γ | pathRateFunctional lam T hT γ ≤ α }
  have hS_closed : IsClosed S :=
    (lowerSemicontinuous_pathRateFunctional hlam hT).isClosed_preimage α
  have hS_mem : ∀ γ ∈ S, ∀ x : Set.Icc 0 T, γ x ∈ Set.Icc (0 : ℝ) 1 := fun γ hγ x ↦ by
    have hfin : rateFunctional lam T (pathExtension T hT γ) ≠ ∞ := ne_top_of_le_ne_top hα hγ
    by_contra hx; exact hfin (by rw [rateFunctional_def, ite_eq_right fun ⟨_, h2⟩ ↦
      hx (by simpa [x.2] using h2 x.1 x.2)])
  have hEq : Equicontinuous (fun γ : S ↦ (γ.1 : Set.Icc 0 T → ℝ)) := by
    intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
    set κ : ℝ := max 1 ((2 * (α.toReal + 1)) / ε)
    have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set H₁ : ℝ := hamiltonian lam 1 κ; have hH₁ : 0 ≤ H₁ := hamiltonian_nonneg hlam.le zero_le_one κ
    set δ : ℝ := (ε * κ) / (2 * (H₁ + 1)); refine ⟨δ, by positivity, fun y hy γ ↦ ?_⟩
    have hfin : rateFunctional lam T (pathExtension T hT γ.1) ≠ ∞ := ne_top_of_le_ne_top hα γ.2
    have hsub_le : ∀ a b : Set.Icc 0 T, a ≤ b →
        |γ.1 b - γ.1 a| ≤ (α.toReal + H₁ * (b.1 - a.1)) / κ := fun a b hab ↦ by
      have hprop := rateFunctional_ne_top_elim hfin
      have h2 : pathRateFunctional lam T hT γ.1 ≤ α := γ.2
      rw [pathRateFunctional_def, rateFunctional_def, ite_eq_left hprop] at h2
      have htot := (abs_sub_le_rateFunctional_of_le hlam.le hT hfin a.2.1 hab b.2.2 hκ.le).trans
        (add_le_add ((lintegral_mono_set (Set.Ioc_subset_Ioc a.2.1 b.2.2)).trans h2) le_rfl)
      rw [pathExtension_apply_mem hT γ.1 b.2, pathExtension_apply_mem hT γ.1 a.2,
        ← ENNReal.ofReal_toReal hα, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (mul_nonneg hH₁ (sub_nonneg.mpr hab)), ENNReal.ofReal_le_ofReal_iff
        (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hH₁ (sub_nonneg.mpr hab)))] at htot
      exact (le_div_iff₀ hκ).mpr (by linarith)
    have hdiff : |γ.1 y - γ.1 x| ≤ (α.toReal + H₁ * |(y : ℝ) - (x : ℝ)|) / κ := by
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy))]; exact hsub_le x y hxy
      · rw [abs_sub_comm (γ.1 y) (γ.1 x), abs_sub_comm (y : ℝ) (x : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hyx))]; exact hsub_le y x hyx
    have hyx : |(y : ℝ) - (x : ℝ)| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
    have h1 : α.toReal / κ < ε / 2 := (div_lt_iff₀ hκ).mpr ((by
        field_simp [hε.ne']; linarith [ENNReal.toReal_nonneg (a := α)] :
        α.toReal < (ε / 2) * ((2 * (α.toReal + 1)) / ε)).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    have h2 : H₁ * |(y : ℝ) - (x : ℝ)| / κ < ε / 2 := by
      refine (show H₁ * |(y : ℝ) - (x : ℝ)| / κ ≤ H₁ * δ / κ by gcongr).trans_lt ?_
      dsimp [δ]; rw [show H₁ * ((ε * κ) / (2 * (H₁ + 1))) / κ = (ε / 2) * (H₁ / (H₁ + 1)) by
        field_simp [hκ.ne', (by positivity : H₁ + 1 ≠ 0)]]
      nlinarith [(div_lt_one (by positivity : 0 < H₁ + 1)).mpr (by linarith : H₁ < H₁ + 1)]
    rw [Real.dist_eq, abs_sub_comm]; exact hdiff.trans_lt (by rw [add_div]; linarith)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc 0 T) ℝ
  rw [← e.toHomeomorph.isCompact_image]
  refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (0 : ℝ) 1) isCompact_Icc (e '' S)
    (e.toHomeomorph.isClosed_image.mpr hS_closed) (fun _ x ⟨γ, hγ, hfe⟩ ↦ hfe ▸ hS_mem γ hγ x)
    fun x ↦ ?_
  rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.equicontinuousAt_iff.mp (hEq x) ε hε
  exact ⟨δ, hδ, fun y hy f ↦ let ⟨γ, hγ, hfe⟩ := f.2; hfe ▸ h y hy ⟨γ, hγ⟩⟩

/-- `pathRateFunctional` is a good rate function on `C(Set.Icc 0 T, ℝ)` (`0 < lam, 0 ≤ T`). -/
theorem isGoodRateFunction_pathRateFunctional {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    TauCeti.Probability.IsGoodRateFunction (pathRateFunctional lam T hT) where
  lowerSemicontinuous := lowerSemicontinuous_pathRateFunctional hlam hT
  isCompact_sublevel _ hα := isCompact_sublevel_pathRateFunctional hlam hT hα

/-- Path rate functional restricted to `C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1)`. -/
def pathRateFunctionalIcc (lam T : ℝ) (hT : 0 ≤ T)
    (γ : C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1)) : ℝ≥0∞ :=
  pathRateFunctional lam T hT (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ γ)
/-- Definitional expansion of `pathRateFunctionalIcc`. -/
theorem pathRateFunctionalIcc_def (lam T : ℝ) (hT : 0 ≤ T)
    (γ : C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1)) :
    pathRateFunctionalIcc lam T hT γ =
      pathRateFunctional lam T hT (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ γ) :=
  by rfl

/-- `pathRateFunctionalIcc` is a good rate function on `C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1)`. -/
theorem isGoodRateFunction_pathRateFunctionalIcc {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    TauCeti.Probability.IsGoodRateFunction (pathRateFunctionalIcc lam T hT) := by
  let ι : C(Set.Icc 0 T, Set.Icc (0 : ℝ) 1) → C(Set.Icc 0 T, ℝ) :=
    ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hι_clemb : IsClosedEmbedding ι := by
    have hι_uemb := ContinuousMap.isUniformEmbedding_comp (α := Set.Icc (0 : ℝ) T)
      ⟨Subtype.val, continuous_subtype_val⟩
      (isUniformEmbedding_subtype_val (α := ℝ) (p := (· ∈ Set.Icc (0 : ℝ) 1)))
    refine ⟨hι_uemb.isUniformInducing.isInducing.isEmbedding, ?_⟩
    have heq : Set.range ι = ⋂ x : Set.Icc 0 T,
        (fun γ : C(Set.Icc 0 T, ℝ) ↦ γ x) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext γ; constructor
      · rintro ⟨g, rfl⟩; simp only [Set.mem_iInter, Set.mem_preimage]; exact fun x ↦ (g x).2
      · intro h; simp only [Set.mem_iInter, Set.mem_preimage] at h
        exact ⟨⟨fun x ↦ ⟨γ x, h x⟩, γ.continuous.subtype_mk h⟩, by ext x; rfl⟩
    rw [heq]; exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_eval_const x)
  exact
    { lowerSemicontinuous :=
        (lowerSemicontinuous_pathRateFunctional hlam hT).comp hι_clemb.continuous
      isCompact_sublevel := fun _ hα ↦
        hι_clemb.isCompact_preimage (isCompact_sublevel_pathRateFunctional hlam hT hα) }

/-- Identification of `rateFunctional` with the Lebesgue integral of the literal `\reff{RF}`
integrand `lagrangianPaperIntegrand` for `[0, 1]`-valued AC paths positive on `(0, T)`. -/
theorem rateFunctional_eq_lintegral_paperIntegrand {lam T : ℝ} (hlam : 0 < lam)
    {γ : ℝ → ℝ} (hAC : AbsolutelyContinuousOnInterval γ 0 T)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Set.Ioo 0 T, 0 < γ t) :
    rateFunctional lam T γ =
      ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (lagrangianPaperIntegrand lam (γ t) (deriv γ t)) := by
  classical
  rw [rateFunctional_def, ite_eq_left ⟨hAC, hmem⟩, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [lagrangian_eq_ofReal_lagrangianReal hlam (hpos t ht),
    lagrangianPaperIntegrand_eq_lagrangianReal (mul_pos hlam (hpos t ht))]

/-- Interval-integral formula `\reff{RF}`: for any finite-action path `γ` positive on `(0, T)`,
`lagrangianPaperIntegrand lam (γ t) (deriv γ t)` is interval-integrable on `[0, T]` and its
integral equals `rateFunctional lam T γ`. -/
theorem rateFunctional_eq_intervalIntegral_paperIntegrand {lam T : ℝ} (hlam : 0 < lam)
    (hT : 0 ≤ T) {γ : ℝ → ℝ} (hfin : rateFunctional lam T γ ≠ ∞)
    (hpos : ∀ t ∈ Set.Ioo 0 T, 0 < γ t) :
    IntervalIntegrable (fun t ↦ lagrangianPaperIntegrand lam (γ t) (deriv γ t)) volume 0 T ∧
      rateFunctional lam T γ =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, lagrangianPaperIntegrand lam (γ t) (deriv γ t)) := by
  obtain ⟨hAC, hmem⟩ := rateFunctional_ne_top_elim hfin
  have hlin := rateFunctional_eq_lintegral_paperIntegrand hlam hAC hmem hpos
  have hlt : ∫⁻ t in Set.Ioc 0 T,
      ENNReal.ofReal (lagrangianPaperIntegrand lam (γ t) (deriv γ t)) < ∞ := by
    rw [← hlin]; exact lt_top_iff_ne_top.mpr hfin
  have hae_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      0 ≤ lagrangianPaperIntegrand lam (γ t) (deriv γ t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      rw [lagrangianPaperIntegrand_eq_lagrangianReal (mul_pos hlam (hpos t ht))]
      exact lagrangianReal_nonneg hlam (hpos t ht) (deriv γ t)
  have hmeas_L : Measurable (fun p : ℝ × ℝ ↦ lagrangianReal lam p.1 p.2) := by
    simp_rw [lagrangianReal_def]
    exact ((measurable_snd.mul (Real.continuous_arsinh.measurable.comp
      (measurable_snd.div (measurable_const.mul measurable_fst)))).sub
      ((measurable_snd.pow_const 2).add
        ((measurable_const.mul measurable_fst).pow_const 2)).sqrt).add
      (measurable_const.mul measurable_fst)
  have hγ_meas : AEMeasurable γ (volume.restrict (Set.Ioc 0 T)) :=
    (hAC.continuousOn.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [uIcc_of_le hT]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have hd_meas : AEMeasurable (deriv γ) (volume.restrict (Set.Ioc 0 T)) := by
    have hi := hAC.intervalIntegrable_deriv.def'
    rw [uIoc_of_le hT] at hi
    exact hi.aestronglyMeasurable.aemeasurable
  have hmeas_g : AEStronglyMeasurable (fun t ↦ lagrangianPaperIntegrand lam (γ t) (deriv γ t))
      (volume.restrict (Set.Ioc 0 T)) := by
    refine (hmeas_L.comp_aemeasurable (hγ_meas.prodMk hd_meas)).aestronglyMeasurable.congr ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (lagrangianPaperIntegrand_eq_lagrangianReal (mul_pos hlam (hpos t ht)) (deriv γ t)).symm
  have hfin_int : HasFiniteIntegral (fun t ↦ lagrangianPaperIntegrand lam (γ t) (deriv γ t))
      (volume.restrict (Set.Ioc 0 T)) := by
    rw [HasFiniteIntegral]
    have heq : (fun t ↦ ‖lagrangianPaperIntegrand lam (γ t) (deriv γ t)‖ₑ) =ᵐ[
        volume.restrict (Set.Ioc 0 T)]
        fun t ↦ ENNReal.ofReal (lagrangianPaperIntegrand lam (γ t) (deriv γ t)) :=
      hae_nn.mono fun t ht ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht]
    rwa [lintegral_congr_ae heq]
  have hint_on : IntegrableOn (fun t ↦ lagrangianPaperIntegrand lam (γ t) (deriv γ t))
      (Set.Ioc 0 T) volume := ⟨hmeas_g, hfin_int⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_on, ?_⟩
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint_on hae_nn,
    ← intervalIntegral.integral_of_le hT]

/-- For any `C^1` path `γ` on `[0, T]` taking values in `(0, 1]`, `rateFunctional lam T γ`
equals the `ENNReal.ofReal` interval integral of `lagrangianPaperIntegrand` (`\reff{RF}`). -/
theorem rateFunctional_eq_intervalIntegral_paperIntegrand_of_contDiffOn {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) {γ : ℝ → ℝ} (hC1 : ContDiffOn ℝ 1 γ (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ lagrangianPaperIntegrand lam (γ t) (deriv γ t)) volume 0 T ∧
      rateFunctional lam T γ =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, lagrangianPaperIntegrand lam (γ t) (deriv γ t)) := by
  have hAC : AbsolutelyContinuousOnInterval γ 0 T := by
    rw [← uIcc_of_le hT] at hC1; exact hC1.absolutelyContinuousOnInterval
  have hmem_Icc : ∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht ↦ Set.Ioc_subset_Icc_self (hmem t ht)
  have hpos : ∀ t ∈ Set.Ioo 0 T, 0 < γ t :=
    fun t ht ↦ (hmem t (Set.Ioo_subset_Icc_self ht)).1
  have hfin : rateFunctional lam T γ ≠ ∞ := by
    classical
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · rw [rateFunctional_def, ite_eq_left ⟨hAC, hmem_Icc⟩, Set.Ioc_self, Measure.restrict_empty,
        lintegral_zero_measure]; exact ENNReal.zero_ne_top
    · rw [rateFunctional_eq_lintegral_paperIntegrand hlam hAC hmem_Icc hpos]
      have hd_cont : ContinuousOn (derivWithin γ (Set.Icc 0 T)) (Set.Icc 0 T) :=
        hC1.continuousOn_derivWithin (uniqueDiffOn_Icc hTpos) le_rfl
      have hcont : ContinuousOn
          (fun t ↦ lagrangianPaperIntegrand lam (γ t) (derivWithin γ (Set.Icc 0 T) t))
          (Set.Icc 0 T) := by
        have hcontL : ContinuousOn (fun p : ℝ × ℝ ↦ lagrangianPaperIntegrand lam p.1 p.2)
            (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) := by
          intro p hp
          have h1 : 0 < 2 * lam * p.1 := mul_pos (mul_pos two_pos hlam) hp.1.1
          have h3 : 0 < p.2 / (2 * lam * p.1) +
              Real.sqrt ((p.2 / (2 * lam * p.1)) ^ 2 + 1) := by
            have hlt : |p.2 / (2 * lam * p.1)| <
                Real.sqrt ((p.2 / (2 * lam * p.1)) ^ 2 + 1) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
            linarith [neg_abs_le (p.2 / (2 * lam * p.1))]
          have h4 : 0 < p.2 + Real.sqrt (p.2 ^ 2 + (2 * lam * p.1) ^ 2) := by
            have hlt : |p.2| < Real.sqrt (p.2 ^ 2 + (2 * lam * p.1) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos h1])
            linarith [neg_abs_le p.2]
          have ha : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * lam * q.1) p :=
            continuousAt_const.mul continuousAt_fst
          have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / (2 * lam * q.1)) p :=
            continuousAt_snd.div ha h1.ne'
          have hsq1 : ContinuousAt (fun q : ℝ × ℝ ↦
              Real.sqrt ((q.2 / (2 * lam * q.1)) ^ 2 + 1)) p :=
            ((hdiv.pow 2).add continuousAt_const).sqrt
          have hsq2 : ContinuousAt (fun q : ℝ × ℝ ↦
              q.2 + Real.sqrt (q.2 ^ 2 + (2 * lam * q.1) ^ 2)) p :=
            continuousAt_snd.add (((continuousAt_snd.pow 2).add (ha.pow 2)).sqrt)
          have heq : (fun q : ℝ × ℝ ↦ lagrangianPaperIntegrand lam q.1 q.2) =
              fun q ↦ q.2 * Real.log (q.2 / (2 * lam * q.1) +
                Real.sqrt ((q.2 / (2 * lam * q.1)) ^ 2 + 1)) - q.2 + 2 * lam * q.1 -
                (2 * lam * q.1) ^ 2 / (q.2 + Real.sqrt (q.2 ^ 2 + (2 * lam * q.1) ^ 2)) := by
            ext q; exact lagrangianPaperIntegrand_def lam q.1 q.2
          rw [heq]
          exact ((((continuousAt_snd.mul ((hdiv.add hsq1).log h3.ne')).sub continuousAt_snd).add
            ha).sub ((ha.pow 2).div hsq2 h4.ne')).continuousWithinAt
        exact hcontL.comp (hC1.continuousOn.prodMk hd_cont) fun t ht ↦ ⟨hmem t ht, trivial⟩
      have hint_Ioc : IntegrableOn
          (fun t ↦ lagrangianPaperIntegrand lam (γ t) (derivWithin γ (Set.Icc 0 T) t))
          (Set.Ioc 0 T) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hcongr : ∫⁻ t in Set.Ioc 0 T,
            ENNReal.ofReal (lagrangianPaperIntegrand lam (γ t) (deriv γ t)) =
          ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal
            (lagrangianPaperIntegrand lam (γ t) (derivWithin γ (Set.Icc 0 T) t)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      rw [hcongr]
      exact hint_Ioc.lintegral_lt_top.ne
  exact rateFunctional_eq_intervalIntegral_paperIntegrand hlam hT hfin hpos

end Papers.arxiv_2212_01975
end
