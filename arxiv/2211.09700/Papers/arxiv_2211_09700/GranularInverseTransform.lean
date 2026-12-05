module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.GranularTransform
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Compact

/-!
# Granular Inverse $F$-Transform: Approximation, Uniform Convergence, and Stability

Theory of the granular inverse $F$-transform (`invGrFTransform`) from Section 3.2
(`abb.tex:267-352`) of `arXiv:2211.09700v1` (*Granular $F$-transform and its application* by
Abha Tripathi, S. P. Tiwari, and J. Kavikumar), formalized on `NumericalAnalysis.FuzzyNumber`,
`NumericalAnalysis.FuzzyPartition`, and `NumericalAnalysis.UniformFuzzyPartition` under standard
Lean axioms.

## Main declarations

- **Algebraic, order, and two-term local properties**: `invGrFTransform_hmf_chain`,
  `invGrFTransform_eq_zero_outside`, `invGrFTransform_const`, `invGrFTransform_add`,
  `invGrFTransform_smul_nonneg`, `invGrFTransform_linear_nonneg`,
  `invGrFTransform_hmf_fuzzy_linear`, `invGrFTransform_ofReal_linear`,
  `invGrFTransform_le_of_le`, `invGrFTransform_eq_pair_of_mem_Icc`.
- **Uniform granular continuity and local component proximity**:
  `grUniformContinuousOn_of_grContinuousOn`, `grDist_grFTransformComp_adj_le_of_step_lt`,
  `erratum_rem3_2_ii_global_u_false`.
- **Uniform approximation, convergence, and partition comparison**:
  `grDist_invGrFTransform_le_grModulus`, `exists_fuzzyPartition_grDist_invGrFTransform_le`,
  `exists_nat_uniformFuzzyPartition_grDist_invGrFTransform_le`,
  `tendstoUniformlyOn_invGrFTransform`, `tendstoUniformlyOn_invGrFTransform_nat`,
  `grDist_invGrFTransform_uniform_pair_le`.
- **Cubic triangular benchmark on $[0, 3]$**: `example3_1Partition`, `example3_1FuzzyFun`,
  `example3_1FuzzyFun_hmf`, `grContinuousOn_example3_1FuzzyFun`,
  `example3_1_crisp_alpha_one_and_level_zero`.

## Source correspondence

From `abb.tex` (`arXiv:2211.09700v1`):
- `\label{grgrift}` (`abb.tex:269-272`) and unlabelled Remark (`abb.tex:273-276`):
  `invGrFTransform_hmf_chain`, `invGrFTransform_eq_zero_outside`, `invGrFTransform_const`,
  `invGrFTransform_add`, `invGrFTransform_smul_nonneg`, `invGrFTransform_linear_nonneg`,
  `invGrFTransform_hmf_fuzzy_linear`, `invGrFTransform_ofReal_linear`,
  `invGrFTransform_le_of_le`, `invGrFTransform_eq_pair_of_mem_Icc`.
- `\label{grremark}` (`abb.tex:278-287`): `grUniformContinuousOn_of_grContinuousOn`,
  `grDist_grFTransformComp_adj_le_of_step_lt`, `erratum_rem3_2_ii_global_u_false`.
- `\label{grp6}` (`abb.tex:288-303`): `grDist_invGrFTransform_le_grModulus`,
  `exists_fuzzyPartition_grDist_invGrFTransform_le`.
- `\label{grco1}` (`abb.tex:305-309`) and unlabelled Corollary (`abb.tex:310-314`):
  `exists_nat_uniformFuzzyPartition_grDist_invGrFTransform_le`,
  `tendstoUniformlyOn_invGrFTransform`, `tendstoUniformlyOn_invGrFTransform_nat`.
- `\label{grp7}` (`abb.tex:317-323`): `grDist_invGrFTransform_uniform_pair_le`.
- `\label{grexa}` (`abb.tex:325-332`): `example3_1Partition`, `example3_1FuzzyFun`,
  `example3_1FuzzyFun_hmf`, `grContinuousOn_example3_1FuzzyFun`,
  `example3_1_crisp_alpha_one_and_level_zero`.

## Formalization Notes

In Remark 3.2(ii) (`\label{grremark}`, `abb.tex:279`), the displayed quantifier states
$d^{\mathrm{gr}}(\widehat{g}(u), F_i^{\mathrm{gr}}[\widehat{g}]) \le \varepsilon$ and
$d^{\mathrm{gr}}(\widehat{g}(u), F_{i+1}^{\mathrm{gr}}[\widehat{g}]) \le \varepsilon$ for all
$u \in [a_1, a_2]$ and $i = 1, \dots, m - 1$, omitting the subinterval localization
$u \in [u_i, u_{i+1}]$ and mesh threshold $2h < \delta$. Theorem
`erratum_rem3_2_ii_global_u_false` disproves the unrestricted global quantifier on $[0, 2]$ across
every uniform fuzzy partition with $m \ge 3$, while `grDist_grFTransformComp_adj_le_of_step_lt`
proves the intended subinterval bound used in the proof of Proposition 3.6. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis

/-! ### Algebraic, order, and local two-term properties of `invGrFTransform` -/

private lemma hat1D_eq_one_sub_abs_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    PaperLib.NumericalAnalysis.hat1D x = 1 - |x| := by
  simp only [PaperLib.NumericalAnalysis.hat1D_def, max_def]
  split_ifs <;> linarith

private lemma intervalIntegrable_hmf_of_grIntegrableOn' {a₁ a₂ : ℝ} {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    IntervalIntegrable (fun u ↦ (g u).hmf α μ) MeasureTheory.volume a₁ a₂ := by
  rw [grIntegrableOn_def] at hg
  simpa only [FuzzyNumber.hmf_def] using
    (hg α hα).1.add (((hg α hα).2.sub (hg α hα).1).mul_const μ)

private lemma grIntegrableOn_add_pair {a₁ a₂ : ℝ} {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) :
    GrIntegrableOn (fun u ↦ g₁ u + g₂ u) a₁ a₂ := by
  rw [grIntegrableOn_def] at hg₁ hg₂ ⊢
  intro α hα
  simpa [FuzzyNumber.add_lower, FuzzyNumber.add_upper] using
    ⟨(hg₁ α hα).1.add (hg₂ α hα).1, (hg₁ α hα).2.add (hg₂ α hα).2⟩

private lemma grIntegrableOn_smul_nonneg_aux {a₁ a₂ c : ℝ} (hc : 0 ≤ c) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) : GrIntegrableOn (fun u ↦ c • g u) a₁ a₂ := by
  rw [grIntegrableOn_def] at hg ⊢
  intro α hα
  simpa [FuzzyNumber.smul_lower_of_nonneg hc, FuzzyNumber.smul_upper_of_nonneg hc] using
    ⟨(hg α hα).1.const_mul c, (hg α hα).2.const_mul c⟩

/-- Two-step HMF commutation chain for the granular inverse $F$-transform on `[a₁, a₂]`:
`(invGrFTransform P g u).hmf α μ` expands as `∑ i, (grFTransformComp P g i).hmf α μ * P.basis i u`
and agrees with the classical inverse $F$-transform `invFTransform P (fun v ↦ (g v).hmf α μ) u`. -/
theorem invGrFTransform_hmf_chain {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (invGrFTransform P g u).hmf α μ =
        ∑ i : Fin m, (grFTransformComp P g i).hmf α μ * P.basis i u ∧
      ∑ i : Fin m, (grFTransformComp P g i).hmf α μ * P.basis i u =
        invFTransform P (fun v ↦ (g v).hmf α μ) u := by
  have h1 : (invGrFTransform P g u).hmf α μ =
      ∑ i : Fin m, (grFTransformComp P g i).hmf α μ * P.basis i u := by
    rw [invGrFTransform_apply, FuzzyNumber.hmf_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FuzzyNumber.hmf_smul_of_nonneg (P.nonneg i u hu), mul_comm]
  exact ⟨h1, h1.symm.trans (invGrFTransform_hmf P hg hu hα μ)⟩

/-- Outside `[a₁, a₂]`, the granular inverse $F$-transform vanishes identically. -/
theorem invGrFTransform_eq_zero_outside {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) {u : ℝ} (hu : u ∉ Set.Icc a₁ a₂) :
    invGrFTransform P g u = 0 := by
  rw [invGrFTransform_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [P.eq_zero_outside i u hu, FuzzyNumber.zero_smul_fuzzy]

/-- Exactness of the granular inverse $F$-transform on constant fuzzy functions over `[a₁, a₂]`. -/
theorem invGrFTransform_const {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (c : FuzzyNumber) {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) :
    invGrFTransform P (fun _ ↦ c) u = c := by
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [invGrFTransform_hmf P ((grContinuousOn_const c).grIntegrableOn P.hab.le) hu hα μ,
    invFTransform_const P _ hu]

/-- Additivity of `invGrFTransform` on granular integrable fuzzy functions. -/
theorem invGrFTransform_add {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) (u : ℝ) :
    invGrFTransform P (fun v ↦ g₁ v + g₂ v) u =
      invGrFTransform P g₁ u + invGrFTransform P g₂ u := by
  by_cases hu : u ∈ Set.Icc a₁ a₂
  · refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
    rw [FuzzyNumber.hmf_add,
      invGrFTransform_hmf P (grIntegrableOn_add_pair hg₁ hg₂) hu hα μ,
      invGrFTransform_hmf P hg₁ hu hα μ, invGrFTransform_hmf P hg₂ hu hα μ]
    simpa only [FuzzyNumber.hmf_add] using
      invFTransform_add P (intervalIntegrable_hmf_of_grIntegrableOn' hg₁ hα μ)
        (intervalIntegrable_hmf_of_grIntegrableOn' hg₂ hα μ) u
  · rw [invGrFTransform_eq_zero_outside P _ hu, invGrFTransform_eq_zero_outside P g₁ hu,
      invGrFTransform_eq_zero_outside P g₂ hu, add_zero]

/-- Nonnegative real scalar homogeneity of `invGrFTransform`. -/
theorem invGrFTransform_smul_nonneg {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {c : ℝ} (hc : 0 ≤ c) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) (u : ℝ) :
    invGrFTransform P (fun v ↦ c • g v) u = c • invGrFTransform P g u := by
  by_cases hu : u ∈ Set.Icc a₁ a₂
  · refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
    rw [FuzzyNumber.hmf_smul_of_nonneg hc,
      invGrFTransform_hmf P (grIntegrableOn_smul_nonneg_aux hc hg) hu hα μ,
      invGrFTransform_hmf P hg hu hα μ]
    simpa only [FuzzyNumber.hmf_smul_of_nonneg hc] using
      invFTransform_smul P c (fun v ↦ (g v).hmf α μ) u
  · rw [invGrFTransform_eq_zero_outside P _ hu, invGrFTransform_eq_zero_outside P g hu]
    refine FuzzyNumber.ext_hmf fun α _ μ _ ↦ ?_
    rw [FuzzyNumber.hmf_smul_of_nonneg hc]
    simp

/-- Semilinear ($E^1$-cone) linearity of `invGrFTransform` under nonnegative real scalars. -/
theorem invGrFTransform_linear_nonneg {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) (u : ℝ) :
    invGrFTransform P (fun v ↦ c₁ • g₁ v + c₂ • g₂ v) u =
      c₁ • invGrFTransform P g₁ u + c₂ • invGrFTransform P g₂ u := by
  rw [invGrFTransform_add P (grIntegrableOn_smul_nonneg_aux hc₁ hg₁)
      (grIntegrableOn_smul_nonneg_aux hc₂ hg₂) u,
    invGrFTransform_smul_nonneg P hc₁ hg₁ u, invGrFTransform_smul_nonneg P hc₂ hg₂ u]

/-- General HMF fuzzy-scalar linearity of the granular inverse $F$-transform on `[l, r]` for
arbitrary fuzzy scalars `a₁, a₂ : FuzzyNumber`. -/
theorem invGrFTransform_hmf_fuzzy_linear {l r : ℝ} {m : ℕ}
    (P : FuzzyPartition l r m) (a₁ a₂ : FuzzyNumber)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrContinuousOn g₁ (Set.Icc l r)) (hg₂ : GrContinuousOn g₂ (Set.Icc l r))
    {u : ℝ} (hu : u ∈ Set.Icc l r) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa₁ μa₂ μ₁ μ₂ : ℝ) :
    invFTransform P
      (fun v ↦ a₁.hmf α μa₁ * (g₁ v).hmf α μ₁ + a₂.hmf α μa₂ * (g₂ v).hmf α μ₂) u =
    a₁.hmf α μa₁ * (invGrFTransform P g₁ u).hmf α μ₁ +
      a₂.hmf α μa₂ * (invGrFTransform P g₂ u).hmf α μ₂ := by
  have hi₁ := hg₁.grIntegrableOn P.hab.le
  have hi₂ := hg₂.grIntegrableOn P.hab.le
  rw [invFTransform_add P ((intervalIntegrable_hmf_of_grIntegrableOn' hi₁ hα μ₁).const_mul _)
      ((intervalIntegrable_hmf_of_grIntegrableOn' hi₂ hα μ₂).const_mul _) u,
    invFTransform_smul, invFTransform_smul,
    invGrFTransform_hmf P hi₁ hu hα μ₁, invGrFTransform_hmf P hi₂ hu hα μ₂]

/-- Full `ℝ`-linearity of `invGrFTransform` on crisp real-valued functions over `[a₁, a₂]` for
arbitrary real scalars `c₁, c₂ : ℝ` of any sign. -/
theorem invGrFTransform_ofReal_linear {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (c₁ c₂ : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a₁ a₂)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a₁ a₂)
    {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) :
    invGrFTransform P (fun v ↦ FuzzyNumber.ofReal (c₁ * g₁ v + c₂ * g₂ v)) u =
      c₁ • invGrFTransform P (fun v ↦ FuzzyNumber.ofReal (g₁ v)) u +
        c₂ • invGrFTransform P (fun v ↦ FuzzyNumber.ofReal (g₂ v)) u := by
  have hlin := (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  rw [invGrFTransform_ofReal P hlin hu, invGrFTransform_ofReal P hg₁ hu,
    invGrFTransform_ofReal P hg₂ hu, FuzzyNumber.smul_ofReal, FuzzyNumber.smul_ofReal,
    ← FuzzyNumber.ofReal_add, invFTransform_add P (hg₁.const_mul c₁) (hg₂.const_mul c₂) u,
    invFTransform_smul, invFTransform_smul]

/-- Order monotonicity of `invGrFTransform` with respect to the granular partial order on
`FuzzyNumber`. -/
theorem invGrFTransform_le_of_le {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂)
    (hle : ∀ v ∈ Set.Icc a₁ a₂, g₁ v ≤ g₂ v) (u : ℝ) :
    invGrFTransform P g₁ u ≤ invGrFTransform P g₂ u := by
  by_cases hu : u ∈ Set.Icc a₁ a₂
  · rw [FuzzyNumber.le_iff_hmf]
    intro α hα μ hμ
    rw [invGrFTransform_hmf P hg₁ hu hα μ, invGrFTransform_hmf P hg₂ hu hα μ]
    exact invFTransform_le_of_le P
      (intervalIntegrable_hmf_of_grIntegrableOn' hg₁ hα μ)
      (intervalIntegrable_hmf_of_grIntegrableOn' hg₂ hα μ)
      (fun v hv ↦ FuzzyNumber.le_iff_hmf.mp (hle v hv) α hα μ hμ) u
  · rw [invGrFTransform_eq_zero_outside P g₁ hu, invGrFTransform_eq_zero_outside P g₂ hu]

/-- On an adjacent nodal subinterval `[u_i, u_{i+1}]`, the granular inverse $F$-transform reduces
to the two-term convex combination of `grFTransformComp P g i` and
`grFTransformComp P g ⟨i + 1, hi⟩`. -/
theorem invGrFTransform_eq_pair_of_mem_Icc {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber)
    {i : Fin m} (hi : (i : ℕ) + 1 < m) {u : ℝ}
    (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi⟩)) :
    invGrFTransform P g u =
      P.basis i u • grFTransformComp P g i +
        P.basis ⟨(i : ℕ) + 1, hi⟩ u • grFTransformComp P g ⟨(i : ℕ) + 1, hi⟩ := by
  rw [invGrFTransform_apply,
    ← Finset.sum_subset (Finset.subset_univ ({i, ⟨(i : ℕ) + 1, hi⟩} : Finset (Fin m)))]
  · exact Finset.sum_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [P.basis_eq_zero_of_not_adj hi hu hj.1 hj.2, FuzzyNumber.zero_smul_fuzzy]

/-! ### Uniform granular continuity and local subinterval component bounds -/

private lemma grModulus_le_of_forall_grDist {g : ℝ → FuzzyNumber} {a₁ a₂ δ ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ u ∈ Set.Icc a₁ a₂, ∀ v ∈ Set.Icc a₁ a₂, |u - v| ≤ δ → (g u).grDist (g v) ≤ ε) :
    grModulus g a₁ a₂ δ ≤ ε := by
  rw [grModulus_def]
  refine Real.sSup_le ?_ hε
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
  exact h u hu v hv huv

/-- Uniform granular continuity on compact intervals: if `g` is granular continuous on `[a₁, a₂]`,
then for every `ε > 0` there exists `δ > 0` such that `|u - u'| < δ` on `[a₁, a₂]` implies
`(g u).grDist (g u') < ε` (and hence `|(g u).hmf α μ - (g u').hmf α μ| < ε` for all
`(α, μ) ∈ [0, 1]²`). -/
theorem grUniformContinuousOn_of_grContinuousOn {a₁ a₂ : ℝ} {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Set.Icc a₁ a₂, ∀ u' ∈ Set.Icc a₁ a₂, |u - u'| < δ →
      (g u).grDist (g u') < ε ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          |(g u).hmf α μ - (g u').hmf α μ| < ε := by
  have hunif : UniformContinuousOn g (Set.Icc a₁ a₂) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((grContinuousOn_def g _).mp hg)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  refine ⟨δ, hδ, fun u hu u' hu' hdist ↦ ?_⟩
  have hgr : (g u).grDist (g u') < ε := by
    simpa [Real.dist_eq, FuzzyNumber.dist_eq_grDist] using h u hu u' hu' hdist
  exact ⟨hgr, fun α hα μ hμ ↦ lt_of_le_of_lt ((g u).abs_hmf_sub_le_grDist (g u') hα hμ) hgr⟩

/-- Local adjacent-component proximity on `[u_i, u_{i+1}]`: if `g` is granular continuous on
`[a₁, a₂]`, `δ` is a uniform-continuity modulus for `ε ≥ 0` on `[a₁, a₂]`, and `P` is a uniform
fuzzy partition with `2 * P.step < δ`, then for every `u ∈ [u_i, u_{i+1}]` both adjacent direct
components `grFTransformComp P g i` and `grFTransformComp P g ⟨i + 1, hi⟩` lie within granular
distance `ε` of `g u`. -/
theorem grDist_grFTransformComp_adj_le_of_step_lt {a₁ a₂ ε δ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (hε : 0 ≤ ε)
    (hδ : ∀ u ∈ Set.Icc a₁ a₂, ∀ v ∈ Set.Icc a₁ a₂, |u - v| < δ → (g u).grDist (g v) < ε)
    (hstep : 2 * P.step < δ) {i : Fin m} (hi : (i : ℕ) + 1 < m)
    {u : ℝ} (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi⟩)) :
    (g u).grDist (grFTransformComp P.toFuzzyPartition g i) ≤ ε ∧
      (g u).grDist (grFTransformComp P.toFuzzyPartition g ⟨(i : ℕ) + 1, hi⟩) ≤ ε := by
  have hmod : grModulus g a₁ a₂ (2 * P.step) ≤ ε :=
    grModulus_le_of_forall_grDist hε fun x hx y hy hxy ↦
      (hδ x hx y hy (lt_of_le_of_lt hxy hstep)).le
  exact ⟨(grDist_le_grModulus_grFTransformComp_left P hg hi hu).trans hmod,
    (grDist_le_grModulus_grFTransformComp_right P hg hi hu).trans hmod⟩

/-- Counterexample refuting the unrestricted global `∀ u ∈ [a₁, a₂]` quantifier in the local
component bound: for the granular continuous function `g(u) = ofReal u` on `[0, 2]` and every
uniform fuzzy partition `P` of `[0, 2]` with `m ≥ 3` nodes, at `u = 2 ∈ [0, 2]` and `i = 0` one
has `(g 2).grDist (grFTransformComp P.toFuzzyPartition g 0) ≥ 1 > 1 / 2`. -/
theorem erratum_rem3_2_ii_global_u_false :
    let g : ℝ → FuzzyNumber := fun u ↦ FuzzyNumber.ofReal u
    GrContinuousOn g (Set.Icc 0 2) ∧
      ∀ (m : ℕ) (hm3 : 3 ≤ m) (P : UniformFuzzyPartition 0 2 m),
        (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 ∧
          (1 / 2 : ℝ) < (g 2).grDist (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩) := by
  intro g
  refine ⟨grContinuousOn_ofReal continuousOn_id, fun m hm3 P ↦ ⟨by norm_num, ?_⟩⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, P.hm⟩
  have hint_id : IntervalIntegrable (fun u : ℝ ↦ u) MeasureTheory.volume 0 2 :=
    continuous_id.intervalIntegrable 0 2
  dsimp only [g]
  rw [grFTransformComp_ofReal P.toFuzzyPartition hint_id i0, FuzzyNumber.grDist_ofReal]
  have hstep_le : P.step ≤ 1 := by
    rw [P.step_def]
    have hm_real : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm3
    rw [div_le_one (by linarith)]
    linarith
  have hn1 : P.nodes i1 = P.step := by
    have hsucc := P.nodes_succ i0 P.hm
    rw [P.nodes_zero] at hsucc
    exact (zero_add P.step).symm.trans hsucc.symm |>.symm
  have hcomp_le : fTransformComp P.toFuzzyPartition (fun u ↦ u) i0 ≤ P.step := by
    have hpos := P.intervalIntegral_basis_pos i0
    rw [fTransformComp_def, div_le_iff₀ hpos, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.hab.le
      (hint_id.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i0))
      ((P.intervalIntegrable_basis i0).const_mul P.step) fun u hu ↦ ?_
    by_cases hu1 : u ≤ P.nodes i1
    · rw [hn1] at hu1
      exact mul_le_mul_of_nonneg_right hu1 (P.nonneg i0 u hu)
    · push Not at hu1
      rw [P.eq_zero_of_right_le i0 P.hm u hu hu1.le, mul_zero, mul_zero]
  have hsub : 1 ≤ 2 - fTransformComp P.toFuzzyPartition (fun u ↦ u) i0 := by linarith
  have habs : 1 ≤ |2 - fTransformComp P.toFuzzyPartition (fun u ↦ u) i0| :=
    hsub.trans (le_abs_self _)
  linarith

/-! ### Uniform approximation, convergence, and partition comparison -/

/-- Quantitative uniform error bound for the granular inverse $F$-transform on any $h$-uniform
fuzzy partition: for granular continuous `g` on `[a₁, a₂]` and every `u ∈ [a₁, a₂]`,
`(g u).grDist (invGrFTransform P.toFuzzyPartition g u) ≤ grModulus g a₁ a₂ (2 * P.step)`. -/
theorem grDist_invGrFTransform_le_grModulus {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) :
    (g u).grDist (invGrFTransform P.toFuzzyPartition g u) ≤
      grModulus g a₁ a₂ (2 * P.step) := by
  obtain ⟨i, hi, hui⟩ := P.exists_mem_Icc_subinterval hu
  have hInt := hg.grIntegrableOn P.hab.le
  have hleft := grDist_le_grModulus_grFTransformComp_left P hg hi hui
  have hright := grDist_le_grModulus_grFTransformComp_right P hg hi hui
  refine FuzzyNumber.grDist_le_of_forall_hmf (grModulus_nonneg g a₁ a₂ (2 * P.step))
    fun α hα μ hμ ↦ ?_
  let i1 : Fin m := ⟨(i : ℕ) + 1, hi⟩
  have hsum1 : P.basis i u + P.basis i1 u = 1 := P.sum_pair_eq_one_of_mem_Icc hi hui
  have hnn0 : 0 ≤ P.basis i u := P.nonneg i u hu
  have hnn1 : 0 ≤ P.basis i1 u := P.nonneg i1 u hu
  rw [invGrFTransform_hmf P.toFuzzyPartition hInt hu hα μ,
    invFTransform_eq_pair_of_mem_Icc P.toFuzzyPartition _ hi hui,
    ← grFTransformComp_hmf P.toFuzzyPartition hInt i hα μ,
    ← grFTransformComp_hmf P.toFuzzyPartition hInt i1 hα μ]
  have hid : (g u).hmf α μ -
      ((grFTransformComp P.toFuzzyPartition g i).hmf α μ * P.basis i u +
        (grFTransformComp P.toFuzzyPartition g i1).hmf α μ * P.basis i1 u) =
      ((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i).hmf α μ) * P.basis i u +
        ((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i1).hmf α μ) * P.basis i1 u := by
    linear_combination (g u).hmf α μ * hsum1.symm
  rw [hid]
  have hd0 : |(g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i).hmf α μ| ≤
      grModulus g a₁ a₂ (2 * P.step) :=
    ((g u).abs_hmf_sub_le_grDist _ hα hμ).trans hleft
  have hd1 : |(g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i1).hmf α μ| ≤
      grModulus g a₁ a₂ (2 * P.step) :=
    ((g u).abs_hmf_sub_le_grDist _ hα hμ).trans hright
  calc |((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i).hmf α μ) * P.basis i u +
          ((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i1).hmf α μ) * P.basis i1 u|
      ≤ |((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i).hmf α μ) * P.basis i u| +
          |((g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i1).hmf α μ) *
            P.basis i1 u| := abs_add_le _ _
    _ = |(g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i).hmf α μ| * P.basis i u +
          |(g u).hmf α μ - (grFTransformComp P.toFuzzyPartition g i1).hmf α μ| *
            P.basis i1 u := by
        rw [abs_mul, abs_mul, abs_of_nonneg hnn0, abs_of_nonneg hnn1]
    _ ≤ grModulus g a₁ a₂ (2 * P.step) * P.basis i u +
          grModulus g a₁ a₂ (2 * P.step) * P.basis i1 u :=
        add_le_add (mul_le_mul_of_nonneg_right hd0 hnn0) (mul_le_mul_of_nonneg_right hd1 hnn1)
    _ = grModulus g a₁ a₂ (2 * P.step) * (P.basis i u + P.basis i1 u) := by ring
    _ = grModulus g a₁ a₂ (2 * P.step) := by rw [hsum1, mul_one]

/-- Arbitrary-precision uniform approximation across any family of $h$-uniform fuzzy partitions:
for granular continuous `g` on `[a₁, a₂]`, any family
`P : ∀ m, 2 ≤ m → UniformFuzzyPartition a₁ a₂ m`, and `ε > 0`, there exists `m₀ ≥ 2` such that
for all `m > m₀` (`hm : 2 ≤ m`) and all `u ∈ [a₁, a₂]`,
`(g u).grDist (invGrFTransform (P m hm).toFuzzyPartition g u) ≤ ε`. -/
theorem exists_nat_uniformFuzzyPartition_grDist_invGrFTransform_le {a₁ a₂ : ℝ}
    {g : ℝ → FuzzyNumber} (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (P : ∀ m : ℕ, 2 ≤ m → UniformFuzzyPartition a₁ a₂ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ (m : ℕ) (hm : 2 ≤ m), m₀ < m →
      ∀ u ∈ Set.Icc a₁ a₂,
        (g u).grDist (invGrFTransform (P m hm).toFuzzyPartition g u) ≤ ε := by
  obtain ⟨δ, hδ, hunif⟩ := grUniformContinuousOn_of_grContinuousOn hg hε
  let m₀ : ℕ := max 2 (Nat.ceil (2 * (a₂ - a₁) / δ) + 1)
  refine ⟨m₀, le_max_left 2 _, fun m hm hlt u hu ↦ ?_⟩
  have hceil_lt : Nat.ceil (2 * (a₂ - a₁) / δ) + 1 < m :=
    lt_of_le_of_lt (le_max_right 2 _) hlt
  have hceil_le : Nat.ceil (2 * (a₂ - a₁) / δ) < m - 1 := by omega
  have hdiv_lt : 2 * (a₂ - a₁) / δ < (m - 1 : ℝ) := by
    have h1 : (Nat.ceil (2 * (a₂ - a₁) / δ) : ℝ) < ((m - 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hceil_le
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hm_pos : (0 : ℝ) < (m - 1 : ℝ) := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hstep_lt : 2 * (P m hm).step < δ := by
    rw [(P m hm).step_def]
    have hmul := (div_lt_iff₀ hδ).mp hdiv_lt
    rw [show 2 * ((a₂ - a₁) / (m - 1 : ℝ)) = 2 * (a₂ - a₁) / (m - 1 : ℝ) by ring,
      div_lt_iff₀ hm_pos]
    linarith
  have hmod : grModulus g a₁ a₂ (2 * (P m hm).step) ≤ ε :=
    grModulus_le_of_forall_grDist hε.le fun x hx y hy hxy ↦
      (hunif x hx y hy (lt_of_le_of_lt hxy hstep_lt)).1.le
  exact (grDist_invGrFTransform_le_grModulus (P m hm) hg hu).trans hmod

/-- Existence of an approximating fuzzy partition: for every granular continuous fuzzy function `g`
on `[a₁, a₂]` (`a₁ < a₂`) and every `ε > 0`, there exist `m ≥ 3` and a fuzzy partition `P` of
`[a₁, a₂]` with `m` nodes such that `(g u).grDist (invGrFTransform P g u) ≤ ε` for all
`u ∈ [a₁, a₂]`. -/
theorem exists_fuzzyPartition_grDist_invGrFTransform_le {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    {g : ℝ → FuzzyNumber} (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_hm : 3 ≤ m) (P : FuzzyPartition a₁ a₂ m),
      ∀ u ∈ Set.Icc a₁ a₂, (g u).grDist (invGrFTransform P g u) ≤ ε := by
  obtain ⟨m₀, hm₀, h⟩ := exists_nat_uniformFuzzyPartition_grDist_invGrFTransform_le hg
    (fun m hm ↦ triangularUniformPartition a₁ a₂ hab m hm) hε
  refine ⟨m₀ + 1, by omega,
    (triangularUniformPartition a₁ a₂ hab (m₀ + 1) (by omega)).toFuzzyPartition,
    h (m₀ + 1) (by omega) (Nat.lt_succ_self m₀)⟩

/-- Uniform convergence (`TendstoUniformlyOn`) on `[a₁, a₂]` of the sequence of granular inverse
$F$-transforms associated with any sequence of uniform fuzzy partitions whose node counts tend to
infinity. -/
theorem tendstoUniformlyOn_invGrFTransform {a₁ a₂ : ℝ}
    {g : ℝ → FuzzyNumber} (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    {mSeq : ℕ → ℕ} (hm_top : Filter.Tendsto mSeq Filter.atTop Filter.atTop)
    (P : ∀ n : ℕ, UniformFuzzyPartition a₁ a₂ (mSeq n)) :
    TendstoUniformlyOn (fun n u ↦ invGrFTransform (P n).toFuzzyPartition g u) g
      Filter.atTop (Set.Icc a₁ a₂) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := grUniformContinuousOn_of_grContinuousOn hg (half_pos hε)
  let M : ℕ := max 2 (Nat.ceil (2 * (a₂ - a₁) / δ) + 2)
  filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop M)] with n hn u hu
  have hm_ge2 : 2 ≤ mSeq n := (P n).hm
  have hceil_lt : Nat.ceil (2 * (a₂ - a₁) / δ) < mSeq n - 1 := by
    have : Nat.ceil (2 * (a₂ - a₁) / δ) + 2 ≤ mSeq n := le_trans (le_max_right 2 _) hn
    omega
  have hdiv_lt : 2 * (a₂ - a₁) / δ < (mSeq n - 1 : ℝ) := by
    have h1 : (Nat.ceil (2 * (a₂ - a₁) / δ) : ℝ) < ((mSeq n - 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hceil_lt
    rw [Nat.cast_sub (by omega : 1 ≤ mSeq n), Nat.cast_one] at h1
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have hm_pos : (0 : ℝ) < (mSeq n - 1 : ℝ) := by
    have hm_real : (2 : ℝ) ≤ (mSeq n : ℝ) := Nat.ofNat_le_cast.mpr hm_ge2
    linarith
  have hstep_lt : 2 * (P n).step < δ := by
    rw [(P n).step_def]
    have hmul := (div_lt_iff₀ hδ).mp hdiv_lt
    rw [show 2 * ((a₂ - a₁) / (mSeq n - 1 : ℝ)) = 2 * (a₂ - a₁) / (mSeq n - 1 : ℝ) by ring,
      div_lt_iff₀ hm_pos]
    linarith
  have hmod : grModulus g a₁ a₂ (2 * (P n).step) ≤ ε / 2 :=
    grModulus_le_of_forall_grDist (half_pos hε).le fun x hx y hy hxy ↦
      (hunif x hx y hy (lt_of_le_of_lt hxy hstep_lt)).1.le
  rw [FuzzyNumber.dist_eq_grDist]
  exact lt_of_le_of_lt ((grDist_invGrFTransform_le_grModulus (P n) hg hu).trans hmod)
    (half_lt_self hε)

/-- Direct `m ↦ P (m + 2)` specialization of uniform convergence (`TendstoUniformlyOn`) on
`[a₁, a₂]` for a family `P : ∀ m, 2 ≤ m → UniformFuzzyPartition a₁ a₂ m`. -/
theorem tendstoUniformlyOn_invGrFTransform_nat {a₁ a₂ : ℝ}
    {g : ℝ → FuzzyNumber} (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (P : ∀ m : ℕ, 2 ≤ m → UniformFuzzyPartition a₁ a₂ m) :
    TendstoUniformlyOn
      (fun n u ↦ invGrFTransform (P (n + 2) (by omega)).toFuzzyPartition g u) g
      Filter.atTop (Set.Icc a₁ a₂) :=
  tendstoUniformlyOn_invGrFTransform hg
    (Filter.tendsto_add_atTop_nat 2) (fun n ↦ P (n + 2) (by omega))

/-- Modulus-of-continuity comparison bound between granular inverse $F$-transforms with respect to
any two $h$-uniform fuzzy partitions `P` and `P'` of `[a₁, a₂]` with `m` nodes: for every
`u ∈ [a₁, a₂]`, the granular distance between the two approximations is at most
`2 * grModulus g a₁ a₂ (2 * ((a₂ - a₁) / (m - 1 : ℝ)))`. -/
theorem grDist_invGrFTransform_uniform_pair_le {a₁ a₂ : ℝ} {m : ℕ}
    (P P' : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) :
    (invGrFTransform P.toFuzzyPartition g u).grDist
        (invGrFTransform P'.toFuzzyPartition g u) ≤
      2 * grModulus g a₁ a₂ (2 * ((a₂ - a₁) / (m - 1 : ℝ))) := by
  have h1 := grDist_invGrFTransform_le_grModulus P hg hu
  have h2 := grDist_invGrFTransform_le_grModulus P' hg hu
  rw [P.step_def] at h1
  rw [P'.step_def] at h2
  calc (invGrFTransform P.toFuzzyPartition g u).grDist
          (invGrFTransform P'.toFuzzyPartition g u)
      ≤ (invGrFTransform P.toFuzzyPartition g u).grDist (g u) +
          (g u).grDist (invGrFTransform P'.toFuzzyPartition g u) :=
        FuzzyNumber.grDist_triangle _ _ _
    _ = (g u).grDist (invGrFTransform P.toFuzzyPartition g u) +
          (g u).grDist (invGrFTransform P'.toFuzzyPartition g u) := by
        rw [FuzzyNumber.grDist_comm (invGrFTransform P.toFuzzyPartition g u) (g u)]
    _ ≤ 2 * grModulus g a₁ a₂ (2 * ((a₂ - a₁) / (m - 1 : ℝ))) := by linarith

/-! ### Cubic triangular benchmark on `[0, 3]` -/

/-- Canonical 4-node triangular uniform fuzzy partition of `[0, 3]` with nodes `0, 1, 2, 3` and
step `1` (`P₁ = (0, 0, 1)`, `P₂ = (0, 1, 2)`, `P₃ = (1, 2, 3)`, `P₄ = (2, 3, 3)`). -/
noncomputable def example3_1Partition : UniformFuzzyPartition 0 3 4 :=
  triangularUniformPartition 0 3 (by norm_num) 4 (by norm_num)

private lemma example3_1_hlm (u : ℝ) :
    (max 0 u) ^ 3 / 3 ≤ (max 0 u) ^ 3 / 3 + max 0 u + 3 := by
  linarith [le_max_left (0 : ℝ) u]

private lemma example3_1_hmr (u : ℝ) :
    (max 0 u) ^ 3 / 3 + max 0 u + 3 ≤ 2 * (max 0 u) ^ 3 / 3 + 4 := by
  set t : ℝ := max 0 u
  have ht : 0 ≤ t := le_max_left 0 u
  have hpos : 0 ≤ (t - 1) ^ 2 * (t + 2) + 1 :=
    add_nonneg (mul_nonneg (sq_nonneg (t - 1)) (by linarith)) zero_le_one
  linarith

/-- Cubic triangular fuzzy function
`g(u) = (u³ / 3, u³ / 3 + u + 3, 2u³ / 3 + 4)` on `[0, 3]` (clamped at `0` for `u < 0`). -/
noncomputable def example3_1FuzzyFun (u : ℝ) : FuzzyNumber :=
  FuzzyNumber.triangular ((max 0 u) ^ 3 / 3) ((max 0 u) ^ 3 / 3 + max 0 u + 3)
    (2 * (max 0 u) ^ 3 / 3 + 4) (example3_1_hlm u) (example3_1_hmr u)

/-- Exact horizontal membership formula of `example3_1FuzzyFun` on `[0, 3]`: for `u ∈ [0, 3]` and
`α ∈ [0, 1]`, `(example3_1FuzzyFun u).hmf α μ = u³ / 3 + α * (u + 3) + μ * (1 - α) * (u³ / 3 + 4)`.
-/
theorem example3_1FuzzyFun_hmf {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 3)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (example3_1FuzzyFun u).hmf α μ =
      u ^ 3 / 3 + α * (u + 3) + μ * (1 - α) * (u ^ 3 / 3 + 4) := by
  rw [example3_1FuzzyFun,
    FuzzyNumber.hmf_triangular_of_mem_Icc (example3_1_hlm u) (example3_1_hmr u) hα μ,
    max_eq_right hu.1]
  ring

/-- Granular continuity of `example3_1FuzzyFun` on `[0, 3]`. -/
theorem grContinuousOn_example3_1FuzzyFun :
    GrContinuousOn example3_1FuzzyFun (Set.Icc 0 3) := by
  have ht : Continuous (fun u : ℝ ↦ max (0 : ℝ) u) := continuous_const.max continuous_id
  exact grContinuousOn_triangular example3_1_hlm example3_1_hmr
    (((ht.pow 3).div_const 3).continuousOn)
    (((((ht.pow 3).div_const 3).add ht).add continuous_const).continuousOn)
    ((((continuous_const.mul (ht.pow 3)).div_const 3).add continuous_const).continuousOn)

/-- Benchmark properties of `example3_1FuzzyFun` on `example3_1Partition`:
(1) at `α = 1`, `example3_1FuzzyFun`, its direct granular $F$-transform components, and its
granular inverse $F$-transform exhibit crisp (`μ`-independent) behavior agreeing with the classical
direct and inverse $F$-transforms of `v ↦ v³ / 3 + v + 3` on `[0, 3]`; and
(2) at `α = 0`, the `0`-level set of `example3_1FuzzyFun u` on `[0, 3]` has endpoints `u³ / 3` and
`2u³ / 3 + 4`, while the first granular $F$-transform component has exact `0`-level endpoints
`1 / 30` and `61 / 15` (and equals the granular inverse $F$-transform at node `0`). -/
theorem example3_1_crisp_alpha_one_and_level_zero :
    let P := example3_1Partition.toFuzzyPartition
    (∀ u ∈ Set.Icc (0 : ℝ) 3, ∀ μ : ℝ,
      (example3_1FuzzyFun u).hmf 1 μ = u ^ 3 / 3 + u + 3) ∧
    (∀ (i : Fin 4) (μ : ℝ),
      (grFTransformComp P example3_1FuzzyFun i).hmf 1 μ =
        fTransformComp P (fun v ↦ v ^ 3 / 3 + v + 3) i) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 3, ∀ μ : ℝ,
      (invGrFTransform P example3_1FuzzyFun u).hmf 1 μ =
        invFTransform P (fun v ↦ v ^ 3 / 3 + v + 3) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 3,
      (example3_1FuzzyFun u).lower 0 = u ^ 3 / 3 ∧
        (example3_1FuzzyFun u).upper 0 = 2 * u ^ 3 / 3 + 4) ∧
    ((grFTransformComp P example3_1FuzzyFun ⟨0, by norm_num⟩).lower 0 = 1 / 30 ∧
      (grFTransformComp P example3_1FuzzyFun ⟨0, by norm_num⟩).upper 0 = 61 / 15 ∧
      invGrFTransform P example3_1FuzzyFun 0 =
        grFTransformComp P example3_1FuzzyFun ⟨0, by norm_num⟩) := by
  intro P
  have hInt : GrIntegrableOn example3_1FuzzyFun 0 3 :=
    grContinuousOn_example3_1FuzzyFun.grIntegrableOn (by norm_num)
  have hα1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hα0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhmf1 : ∀ v ∈ Set.Icc (0 : ℝ) 3, ∀ μ : ℝ,
      (example3_1FuzzyFun v).hmf 1 μ = v ^ 3 / 3 + v + 3 := fun v hv μ ↦ by
    rw [example3_1FuzzyFun_hmf hv hα1 μ]; ring
  refine ⟨hhmf1, fun i μ ↦ ?_, fun u hu μ ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [grFTransformComp_hmf P hInt i hα1 μ, fTransformComp_def, fTransformComp_def]
    congr 1
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hv
    rw [hhmf1 v hv μ]
  · rw [invGrFTransform_hmf P hInt hu hα1 μ, invFTransform_def, invFTransform_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [fTransformComp_def, fTransformComp_def]
    congr 1
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hv
    rw [hhmf1 v hv μ]
  · refine ⟨?_, ?_⟩
    · rw [← FuzzyNumber.hmf_zero_right, example3_1FuzzyFun_hmf hu hα0 0]; ring
    · rw [← FuzzyNumber.hmf_one_right, example3_1FuzzyFun_hmf hu hα0 1]; ring
  · let i0 : Fin 4 := ⟨0, by norm_num⟩
    have hn0 : example3_1Partition.nodes i0 = 0 := by
      rw [example3_1Partition, triangularUniformPartition_nodes]; norm_num
    have hn1 : example3_1Partition.nodes ⟨1, by norm_num⟩ = 1 := by
      rw [example3_1Partition, triangularUniformPartition_nodes]; norm_num
    have hstep : example3_1Partition.step = 1 := by
      rw [example3_1Partition, triangularUniformPartition_step]; norm_num
    have hnode_inv : invGrFTransform P example3_1FuzzyFun 0 =
        grFTransformComp P example3_1FuzzyFun i0 := by
      simpa [P, hn0] using invGrFTransform_nodes P example3_1FuzzyFun i0
    have hbasis_zero : ∀ u ∈ Set.Icc (1 : ℝ) 3, P.basis i0 u = 0 := fun u hu ↦
      example3_1Partition.eq_zero_of_right_le i0 (by norm_num) u
        ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1, hn1])
    have hbasis_01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, P.basis i0 u = 1 - u := fun u hu ↦ by
      dsimp only [P, example3_1Partition]
      rw [triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) i0
        ⟨hu.1, by linarith [hu.2]⟩]
      have harg : (u - (0 + ((i0 : ℕ) : ℝ) * ((3 - 0) / ((4 : ℕ) - 1 : ℝ)))) /
          ((3 - 0) / ((4 : ℕ) - 1 : ℝ)) = u := by norm_num [i0]
      rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩),
        abs_of_nonneg hu.1]
    have hint_poly : ∀ (c₃ c₀ : ℝ),
        fTransformComp P (fun v ↦ c₃ * v ^ 3 + c₀) i0 = c₃ / 10 + c₀ := fun c₃ c₀ ↦ by
      rw [example3_1Partition.fTransformComp_zero_eq (by norm_num), hstep]
      have hf_cont : Continuous (fun v : ℝ ↦ c₃ * v ^ 3 + c₀) :=
        (continuous_const.mul (continuous_pow 3)).add continuous_const
      have hint_all := (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 3).mul_continuousOn
        ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)).symm ▸ P.continuousOn_basis i0)
      have hsub01 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 3 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)
      have hsub13 : Set.uIcc (1 : ℝ) 3 ⊆ Set.uIcc 0 3 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc zero_le_one le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set hsub01) (hint_all.mono_set hsub13)]
      have hz : ∫ v in (1 : ℝ)..3, (c₃ * v ^ 3 + c₀) * P.basis i0 v = 0 := by
        have hcongr : Set.EqOn (fun v ↦ (c₃ * v ^ 3 + c₀) * P.basis i0 v)
            (fun _ ↦ (0 : ℝ)) (Set.uIcc 1 3) := fun v hv ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hv
          dsimp only; rw [hbasis_zero v hv, mul_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have h01 : ∫ v in (0 : ℝ)..1, (c₃ * v ^ 3 + c₀) * P.basis i0 v =
          c₃ / 20 + c₀ / 2 := by
        have hcongr : Set.EqOn (fun v ↦ (c₃ * v ^ 3 + c₀) * P.basis i0 v)
            (fun v : ℝ ↦ ((c₀ - c₀ * v) + c₃ * v ^ 3) - c₃ * v ^ 4) (Set.uIcc 0 1) :=
          fun v hv ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hv
            dsimp only; rw [hbasis_01 v hv]; ring
        have hi_c0 : IntervalIntegrable (fun v : ℝ ↦ c₀) MeasureTheory.volume 0 1 :=
          intervalIntegrable_const
        have hi_c0v : IntervalIntegrable (fun v : ℝ ↦ c₀ * v) MeasureTheory.volume 0 1 :=
          (continuous_const.mul continuous_id').intervalIntegrable 0 1
        have hi_v3 : IntervalIntegrable (fun v : ℝ ↦ c₃ * v ^ 3) MeasureTheory.volume 0 1 :=
          (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
        have hi_v4 : IntervalIntegrable (fun v : ℝ ↦ c₃ * v ^ 4) MeasureTheory.volume 0 1 :=
          (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_sub ((hi_c0.sub hi_c0v).add hi_v3) hi_v4,
          intervalIntegral.integral_add (hi_c0.sub hi_c0v) hi_v3,
          intervalIntegral.integral_sub hi_c0 hi_c0v,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_id, integral_pow, integral_pow]
        simp only [smul_eq_mul]; ring
      rw [h01, hz]; ring
    refine ⟨?_, ?_, hnode_inv⟩
    · rw [← FuzzyNumber.hmf_zero_right, grFTransformComp_hmf P hInt i0 hα0 0]
      have hcongr : fTransformComp P (fun v ↦ (example3_1FuzzyFun v).hmf 0 0) i0 =
          fTransformComp P (fun v ↦ (1 / 3 : ℝ) * v ^ 3 + 0) i0 := by
        rw [fTransformComp_def, fTransformComp_def]; congr 1
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hv
        rw [example3_1FuzzyFun_hmf hv hα0 0]; ring
      rw [hcongr, hint_poly]; norm_num
    · rw [← FuzzyNumber.hmf_one_right, grFTransformComp_hmf P hInt i0 hα0 1]
      have hcongr : fTransformComp P (fun v ↦ (example3_1FuzzyFun v).hmf 0 1) i0 =
          fTransformComp P (fun v ↦ (2 / 3 : ℝ) * v ^ 3 + 4) i0 := by
        rw [fTransformComp_def, fTransformComp_def]; congr 1
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hv
        rw [example3_1FuzzyFun_hmf hv hα0 1]; ring
      rw [hcongr, hint_poly]; norm_num

end Papers.arxiv_2211_09700
