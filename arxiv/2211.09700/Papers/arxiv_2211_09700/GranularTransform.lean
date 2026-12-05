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

public import Papers.arxiv_2211_09700.Defs

import PaperLib.MeasureTheory.Integral.SecondMeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Granular $F$-Transform: Algebraic, Variational, and Approximation Properties

Theory of the direct granular $F$-transform (`grFTransformComp`, `grFTransform`) from Section 3.1
of `arXiv:2211.09700v1` (*Granular $F$-transform and its application* by Abha Tripathi, S. P.
Tiwari, and J. Kavikumar), formalized on `NumericalAnalysis.FuzzyNumber`,
`NumericalAnalysis.FuzzyPartition`, and `NumericalAnalysis.UniformFuzzyPartition` under standard
Lean axioms.

## Main declarations

- **Constancy and uniform-partition formulas**: `grFTransformComp_const`, `grFTransform_const`,
  `grFTransformComp_uniform_zero`, `grFTransformComp_uniform_last`,
  `grFTransformComp_uniform_interior`, `grContinuousOn_triangular`.
- **Linearity and monotonicity**: `grFTransformComp_hmf_fuzzy_linear`,
  `grFTransform_hmf_fuzzy_linear`, `grFTransformComp_add`, `grFTransformComp_smul_nonneg`,
  `grFTransformComp_linear_nonneg`, `grFTransform_linear_nonneg`,
  `grFTransformComp_ofReal_linear`, `grFTransformComp_le_of_le`.
- **Least-squares variational optimality**: `grSqErrorFunctional`,
  `hasDerivAt_grSqErrorFunctional_hmf`, `grSqErrorFunctional_orthog_decomp`,
  `grSqErrorFunctional_min`, `grSqErrorFunctional_eq_min_iff`,
  `grFTransformComp_mem_endpoint_order_interval`, `erratum_prop3_2_nonmonotone_outside_S`.
- **Modulus-of-continuity component bounds**: `grDist_le_grModulus_grFTransformComp_left`,
  `grDist_le_grModulus_grFTransformComp_right`.
- **Second mean-value integral representations**: `grFTransformComp_hmf_exists_Icc_interior`,
  `grFTransformComp_hmf_exists_Icc_zero`, `grFTransformComp_hmf_exists_Icc_last`,
  `erratum_prop3_4_no_uniform_cutoff`.
- **Nodal approximation rates**: `grDist_grFTransformComp_node_interior_O_step_sq`,
  `grDist_grFTransformComp_node_boundary_O_step`,
  `grDist_grFTransformComp_node_boundary_O_step_sq_of_grDeriv_zero`,
  `grDist_grFTransformComp_node_interior_le`,
  `grDist_grFTransformComp_node_zero_le`, `grDist_grFTransformComp_node_last_le`,
  `grDist_grFTransformComp_node_zero_le_of_deriv_zero`,
  `grDist_grFTransformComp_node_last_le_of_deriv_zero`,
  `erratum_prop3_5_boundary_not_O_h_sq`.

## Source correspondence

From `abb.tex` (`arXiv:2211.09700v1`):
- `\label{grgrft}` and uniform formulas (`abb.tex:161-174`): `grFTransformComp_const`,
  `grFTransform_const`, `grFTransformComp_uniform_zero`, `grFTransformComp_uniform_last`,
  `grFTransformComp_uniform_interior`.
- `\label{grp1}` (`abb.tex:176-188`): `grFTransformComp_hmf_fuzzy_linear`,
  `grFTransform_hmf_fuzzy_linear`, `grFTransformComp_linear_nonneg`,
  `grFTransform_linear_nonneg`, `grFTransformComp_ofReal_linear`, `grFTransformComp_le_of_le`.
- `\label{grp2}` (`abb.tex:189-204`): `grSqErrorFunctional`, `hasDerivAt_grSqErrorFunctional_hmf`,
  `grSqErrorFunctional_orthog_decomp`, `grSqErrorFunctional_min`, `grSqErrorFunctional_eq_min_iff`,
  `grFTransformComp_mem_endpoint_order_interval`.
- `\label{grp3}` (`abb.tex:207-225`): `grDist_le_grModulus_grFTransformComp_left`,
  `grDist_le_grModulus_grFTransformComp_right`.
- `\label{grp4}` (`abb.tex:226-245`): `grFTransformComp_hmf_exists_Icc_interior`,
  `grFTransformComp_hmf_exists_Icc_zero`, `grFTransformComp_hmf_exists_Icc_last`.
- `\label{grp5}` (`abb.tex:248-266`): `grDist_grFTransformComp_node_interior_O_step_sq`,
  `grDist_grFTransformComp_node_boundary_O_step`,
  `grDist_grFTransformComp_node_boundary_O_step_sq_of_grDeriv_zero`,
  `grDist_grFTransformComp_node_interior_le`,
  `grDist_grFTransformComp_node_zero_le`, `grDist_grFTransformComp_node_last_le`,
  `grDist_grFTransformComp_node_zero_le_of_deriv_zero`,
  `grDist_grFTransformComp_node_last_le_of_deriv_zero`.

## Formalization Notes

Three statement discrepancies in Section 3.1 of `arXiv:2211.09700v1` are analyzed with concrete
counterexamples and sharp repairs (documented in `README.md#formalization-notes`):
- In `\label{grp2}` (`abb.tex:189-192`), the order interval $S = \{\widehat{a} \in E^1 :
  \widehat{g}(a_1) \le \widehat{a} \le \widehat{g}(a_2)\}$ need not contain
  $F_i^{\mathrm{gr}}[\widehat{g}]$ when $\widehat{g}$ is non-monotone
  (`erratum_prop3_2_nonmonotone_outside_S`); global optimality holds over all of $E^1$
  (`grSqErrorFunctional_eq_min_iff`) and inside $S$ under endpoint bounds.
- In `\label{grp4}` (`abb.tex:226-232`), the mean-value cutoffs depend on $(\alpha, \mu) \in
  [0, 1]^2$ in general (`erratum_prop3_4_no_uniform_cutoff`).
- In `\label{grp5}` (`abb.tex:248-266`), $O(h^2)$ nodal accuracy holds at interior nodes, whereas
  boundary nodes are $O(h)$ in general (`erratum_prop3_5_boundary_not_O_h_sq`) and $O(h^2)$ when
  the boundary derivative vanishes.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis

/-! ### Support-reduction, polynomial integration, and triangular-continuity helpers -/

private lemma hat1D_eq_one_sub_abs_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    PaperLib.NumericalAnalysis.hat1D x = 1 - |x| := by
  simp only [PaperLib.NumericalAnalysis.hat1D_def, max_def]
  split_ifs <;> linarith

private lemma intervalIntegrable_hmf_of_grIntegrableOn {a₁ a₂ : ℝ} {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    IntervalIntegrable (fun u ↦ (g u).hmf α μ) MeasureTheory.volume a₁ a₂ := by
  rw [grIntegrableOn_def] at hg
  simpa only [FuzzyNumber.hmf_def] using
    (hg α hα).1.add (((hg α hα).2.sub (hg α hα).1).mul_const μ)

private lemma grIntegrableOn_mono_sub {a₁ a₂ c d : ℝ} {g : ℝ → FuzzyNumber}
    (hab : a₁ ≤ a₂) (hac : a₁ ≤ c) (hcd : c ≤ d) (hdb : d ≤ a₂)
    (hg : GrIntegrableOn g a₁ a₂) : GrIntegrableOn g c d := by
  rw [grIntegrableOn_def] at hg ⊢
  have hsub : Set.uIcc c d ⊆ Set.uIcc a₁ a₂ := by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb
  exact fun α hα ↦ ⟨(hg α hα).1.mono_set hsub, (hg α hα).2.mono_set hsub⟩

private lemma grIntegrableOn_basis_smul_sub {a₁ a₂ c d : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (hac : a₁ ≤ c) (hcd : c ≤ d) (hdb : d ≤ a₂)
    {g : ℝ → FuzzyNumber} (hg : GrIntegrableOn g a₁ a₂) (i : Fin m) :
    GrIntegrableOn (fun u ↦ P.basis i u • g u) c d := by
  have hg_sub := grIntegrableOn_mono_sub P.hab.le hac hcd hdb hg
  rw [grIntegrableOn_def] at hg_sub ⊢
  have hcont : ContinuousOn (P.basis i) (Set.uIcc c d) :=
    (Set.uIcc_of_le hcd).symm ▸ (P.continuousOn_basis i).mono (Set.Icc_subset_Icc hac hdb)
  intro α hα
  refine ⟨((hg_sub α hα).1.continuousOn_mul hcont).congr fun u _ ↦
      (FuzzyNumber.smul_lower_of_nonneg (P.basis_nonneg i u) (g u) α).symm,
    ((hg_sub α hα).2.continuousOn_mul hcont).congr fun u _ ↦
      (FuzzyNumber.smul_upper_of_nonneg (P.basis_nonneg i u) (g u) α).symm⟩

private lemma integral_eq_subinterval_of_vanish {a₁ a₂ c d : ℝ} {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ MeasureTheory.volume a₁ a₂)
    (hac : a₁ ≤ c) (hcd : c ≤ d) (hdb : d ≤ a₂)
    (hl : a₁ < c → ∀ u ∈ Set.Icc a₁ c, ψ u = 0)
    (hr : d < a₂ → ∀ u ∈ Set.Icc d a₂, ψ u = 0) :
    ∫ u in a₁..a₂, ψ u = ∫ u in c..d, ψ u := by
  have hab : a₁ ≤ a₂ := hac.trans (hcd.trans hdb)
  have hs1 : Set.uIcc a₁ c ⊆ Set.uIcc a₁ a₂ := by
    rw [Set.uIcc_of_le hac, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (hcd.trans hdb)
  have hs2 : Set.uIcc c d ⊆ Set.uIcc a₁ a₂ := by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb
  have hs3 : Set.uIcc d a₂ ⊆ Set.uIcc a₁ a₂ := by
    rw [Set.uIcc_of_le hdb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (hac.trans hcd) le_rfl
  have hz1 : ∫ u in a₁..c, ψ u = 0 := by
    rcases eq_or_lt_of_le hac with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (fun u hu ↦ hl hlt u (by rwa [Set.uIcc_of_le hac] at hu)), intervalIntegral.integral_zero]
  have hz3 : ∫ u in d..a₂, ψ u = 0 := by
    rcases eq_or_lt_of_le hdb with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (fun u hu ↦ hr hlt u (by rwa [Set.uIcc_of_le hdb] at hu)), intervalIntegral.integral_zero]
  have h12 := intervalIntegral.integral_add_adjacent_intervals (hψ.mono_set hs1) (hψ.mono_set hs2)
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    ((hψ.mono_set hs1).trans (hψ.mono_set hs2)) (hψ.mono_set hs3)
  linarith

private lemma integral_mul_basis_zero {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ MeasureTheory.volume a₁ a₂) :
    ∫ u in a₁..a₂, φ u * P.basis ⟨0, by have := P.hm; omega⟩ u =
      ∫ u in (P.nodes ⟨0, by have := P.hm; omega⟩)..(P.nodes ⟨1, P.hm⟩),
        φ u * P.basis ⟨0, by have := P.hm; omega⟩ u := by
  let i0 : Fin m := ⟨0, by have := P.hm; omega⟩
  let i1 : Fin m := ⟨1, P.hm⟩
  refine integral_eq_subinterval_of_vanish
    (hφ.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i0))
    (P.nodes_mem_Icc i0).1 ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.zero_le 1)))
    (P.nodes_mem_Icc i1).2 (fun hlt ↦ absurd P.nodes_zero hlt.ne') fun _ u hu ↦ ?_
  rw [P.eq_zero_of_right_le i0 P.hm u ⟨(P.nodes_mem_Icc i1).1.trans hu.1, hu.2⟩ hu.1, mul_zero]

private lemma integral_mul_basis_last {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ MeasureTheory.volume a₁ a₂) :
    ∫ u in a₁..a₂, φ u * P.basis ⟨m - 1, by have := P.hm; omega⟩ u =
      ∫ u in (P.nodes ⟨m - 2, by have := P.hm; omega⟩)..(P.nodes ⟨m - 1, by have := P.hm; omega⟩),
        φ u * P.basis ⟨m - 1, by have := P.hm; omega⟩ u := by
  have hm : 2 ≤ m := P.hm
  let ipred : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hilast : 0 < (ilast : ℕ) := by change 0 < m - 1; omega
  have hpred_eq : (⟨(ilast : ℕ) - 1, by omega⟩ : Fin m) = ipred :=
    Fin.ext (by change (m - 1) - 1 = m - 2; omega)
  refine integral_eq_subinterval_of_vanish
    (hφ.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis ilast))
    (P.nodes_mem_Icc ipred).1
    ((P.nodes_le_iff _ _).mpr (Fin.le_iff_val_le_val.mpr (by change m - 2 ≤ m - 1; omega)))
    (P.nodes_mem_Icc ilast).2 (fun _ u hu ↦ ?_) (fun hlt ↦ absurd P.nodes_last hlt.ne)
  rw [P.eq_zero_of_le_left ilast hilast u ⟨hu.1, hu.2.trans (P.nodes_mem_Icc ipred).2⟩
    (hpred_eq ▸ hu.2), mul_zero]

private lemma integral_mul_basis_interior {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ MeasureTheory.volume a₁ a₂)
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in a₁..a₂, φ u * P.basis i u =
      ∫ u in (P.nodes ⟨(i : ℕ) - 1, by omega⟩)..(P.nodes ⟨(i : ℕ) + 1, hi1⟩),
        φ u * P.basis i u := by
  let ipred : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let isucc : Fin m := ⟨(i : ℕ) + 1, hi1⟩
  refine integral_eq_subinterval_of_vanish
    (hφ.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i))
    (P.nodes_mem_Icc ipred).1
    ((P.nodes_le_iff _ _).mpr
      (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) - 1 ≤ (i : ℕ) + 1; omega)))
    (P.nodes_mem_Icc isucc).2
    (fun _ u hu ↦ by
      rw [P.eq_zero_of_le_left i hi0 u ⟨hu.1, hu.2.trans (P.nodes_mem_Icc ipred).2⟩ hu.2,
        mul_zero])
    (fun _ u hu ↦ by
      rw [P.eq_zero_of_right_le i hi1 u ⟨(P.nodes_mem_Icc isucc).1.trans hu.1, hu.2⟩ hu.1,
        mul_zero])

private lemma integral_cubic (a b c₀ c₁ c₂ c₃ : ℝ) :
    ∫ u in a..b, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4) -
        (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4) := by
  have hcont : Continuous fun u : ℝ ↦ c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 := by fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4)
    (fun x _ ↦ ?_) (hcont.intervalIntegrable a b)
  have d1 : HasDerivAt (fun u : ℝ ↦ c₀ * u) c₀ x := by simpa using (hasDerivAt_id' x).const_mul c₀
  have d2 : HasDerivAt (fun u : ℝ ↦ c₁ / 2 * u ^ 2) (c₁ * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (c₁ / 2) using 1; ring
  have d3 : HasDerivAt (fun u : ℝ ↦ c₂ / 3 * u ^ 3) (c₂ * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (c₂ / 3) using 1; ring
  have d4 : HasDerivAt (fun u : ℝ ↦ c₃ / 4 * u ^ 4) (c₃ * x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).const_mul (c₃ / 4) using 1; ring
  exact ((d1.add d2).add d3).add d4

/-- Any triangular fuzzy-number-valued function `u ↦ triangular (l u) (m u) (r u)` with
continuous lower, modal, and upper profile functions on `s` is granular continuous on `s`. -/
theorem grContinuousOn_triangular {l m r : ℝ → ℝ} {s : Set ℝ}
    (hlm : ∀ u, l u ≤ m u) (hmr : ∀ u, m u ≤ r u)
    (hl : ContinuousOn l s) (hm : ContinuousOn m s) (hr : ContinuousOn r s) :
    GrContinuousOn (fun u ↦ FuzzyNumber.triangular (l u) (m u) (r u) (hlm u) (hmr u)) s := by
  let e₁ := FuzzyNumber.triangular 0 1 1 zero_le_one le_rfl
  let e₂ := FuzzyNumber.triangular 0 0 1 le_rfl zero_le_one
  have hdecomp : (fun u ↦ FuzzyNumber.triangular (l u) (m u) (r u) (hlm u) (hmr u)) =
      fun u ↦ FuzzyNumber.ofReal (l u) + ((m u - l u) • e₁ + (r u - m u) • e₂) := by
    funext u
    refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc (hlm u) (hmr u) hα μ,
      FuzzyNumber.hmf_add, FuzzyNumber.hmf_add, FuzzyNumber.hmf_ofReal,
      FuzzyNumber.hmf_smul_of_nonneg (sub_nonneg.mpr (hlm u)),
      FuzzyNumber.hmf_smul_of_nonneg (sub_nonneg.mpr (hmr u)),
      FuzzyNumber.hmf_triangular_of_mem_Icc zero_le_one le_rfl hα μ,
      FuzzyNumber.hmf_triangular_of_mem_Icc le_rfl zero_le_one hα μ]
    ring
  rw [hdecomp]
  exact (grContinuousOn_ofReal hl).add
    ((GrContinuousOn.smul_nonneg (hm.sub hl) (fun u _ ↦ sub_nonneg.mpr (hlm u))
        (grContinuousOn_const e₁)).add
      (GrContinuousOn.smul_nonneg (hr.sub hm) (fun u _ ↦ sub_nonneg.mpr (hmr u))
        (grContinuousOn_const e₂)))

/-! ### Constancy and uniform-partition direct component formulas -/

/-- Exactness of each direct granular $F$-transform component on constant fuzzy functions. -/
@[simp]
theorem grFTransformComp_const {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (c : FuzzyNumber) (i : Fin m) :
    grFTransformComp P (fun _ ↦ c) i = c := by
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [grFTransformComp_hmf P ((grContinuousOn_const c).grIntegrableOn P.hab.le) i hα μ,
    fTransformComp_const]

/-- Exactness of the full direct granular $F$-transform tuple on constant fuzzy functions. -/
@[simp]
theorem grFTransform_const {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (c : FuzzyNumber) :
    grFTransform P (fun _ ↦ c) = fun _ ↦ c := by
  funext i
  rw [grFTransform_apply]
  exact grFTransformComp_const P c i

/-- Support-reduced formula for the first direct granular $F$-transform component on an
$h$-uniform fuzzy partition with $m \ge 3$. -/
theorem grFTransformComp_uniform_zero {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) :
    grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩ =
      (2 / P.step) • grIntegral (fun u ↦ P.basis ⟨0, by omega⟩ u • g u)
        (P.nodes ⟨0, by omega⟩) (P.nodes ⟨1, P.hm⟩) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, P.hm⟩
  have hle : P.nodes i0 ≤ P.nodes i1 :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.zero_le 1))
  have hg_sub := grIntegrableOn_basis_smul_sub P.toFuzzyPartition
    (P.nodes_mem_Icc i0).1 hle (P.nodes_mem_Icc i1).2 hg i0
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [grFTransformComp_hmf P.toFuzzyPartition hg i0 hα μ, P.fTransformComp_zero_eq hm3,
    FuzzyNumber.hmf_smul_of_nonneg (div_nonneg zero_le_two P.step_pos.le),
    grIntegral_hmf hle hg_sub hα μ,
    integral_mul_basis_zero P.toFuzzyPartition (intervalIntegrable_hmf_of_grIntegrableOn hg hα μ)]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [FuzzyNumber.hmf_smul_of_nonneg (P.basis_nonneg i0 u), mul_comm]

/-- Support-reduced formula for the last direct granular $F$-transform component on an
$h$-uniform fuzzy partition with $m \ge 3$. -/
theorem grFTransformComp_uniform_last {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) :
    grFTransformComp P.toFuzzyPartition g ⟨m - 1, by omega⟩ =
      (2 / P.step) • grIntegral (fun u ↦ P.basis ⟨m - 1, by omega⟩ u • g u)
        (P.nodes ⟨m - 2, by omega⟩) (P.nodes ⟨m - 1, by omega⟩) := by
  let ipred : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hle : P.nodes ipred ≤ P.nodes ilast :=
    (P.nodes_le_iff _ _).mpr (Fin.le_iff_val_le_val.mpr (by change m - 2 ≤ m - 1; omega))
  have hg_sub := grIntegrableOn_basis_smul_sub P.toFuzzyPartition
    (P.nodes_mem_Icc ipred).1 hle (P.nodes_mem_Icc ilast).2 hg ilast
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [grFTransformComp_hmf P.toFuzzyPartition hg ilast hα μ, P.fTransformComp_last_eq hm3,
    FuzzyNumber.hmf_smul_of_nonneg (div_nonneg zero_le_two P.step_pos.le),
    grIntegral_hmf hle hg_sub hα μ,
    integral_mul_basis_last P.toFuzzyPartition (intervalIntegrable_hmf_of_grIntegrableOn hg hα μ)]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [FuzzyNumber.hmf_smul_of_nonneg (P.basis_nonneg ilast u), mul_comm]

/-- Support-reduced formula for each interior direct granular $F$-transform component (`0 < i` and
`i + 1 < m`) on an $h$-uniform fuzzy partition with $m \ge 3$. -/
theorem grFTransformComp_uniform_interior {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) (i : Fin m)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    grFTransformComp P.toFuzzyPartition g i =
      (1 / P.step) • grIntegral (fun u ↦ P.basis i u • g u)
        (P.nodes ⟨(i : ℕ) - 1, by omega⟩) (P.nodes ⟨(i : ℕ) + 1, hi1⟩) := by
  let ipred : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let isucc : Fin m := ⟨(i : ℕ) + 1, hi1⟩
  have hle : P.nodes ipred ≤ P.nodes isucc :=
    (P.nodes_le_iff _ _).mpr
      (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) - 1 ≤ (i : ℕ) + 1; omega))
  have hg_sub := grIntegrableOn_basis_smul_sub P.toFuzzyPartition
    (P.nodes_mem_Icc ipred).1 hle (P.nodes_mem_Icc isucc).2 hg i
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [grFTransformComp_hmf P.toFuzzyPartition hg i hα μ,
    P.fTransformComp_interior_eq hm3 _ i hi0 hi1,
    FuzzyNumber.hmf_smul_of_nonneg (div_nonneg zero_le_one P.step_pos.le),
    grIntegral_hmf hle hg_sub hα μ,
    integral_mul_basis_interior P.toFuzzyPartition
      (intervalIntegrable_hmf_of_grIntegrableOn hg hα μ) i hi0 hi1]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [FuzzyNumber.hmf_smul_of_nonneg (P.basis_nonneg i u), mul_comm]

/-! ### Linearity and monotonicity of the direct granular $F$-transform -/

/-- General HMF fuzzy-scalar linearity of each direct granular $F$-transform component for
arbitrary fuzzy scalars `a₁, a₂ : FuzzyNumber` and `gr`-continuous `g₁, g₂` on `[l, r]`. -/
theorem grFTransformComp_hmf_fuzzy_linear {l r : ℝ} {m : ℕ}
    (P : FuzzyPartition l r m) (a₁ a₂ : FuzzyNumber)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrContinuousOn g₁ (Set.Icc l r)) (hg₂ : GrContinuousOn g₂ (Set.Icc l r))
    (i : Fin m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa₁ μa₂ μ₁ μ₂ : ℝ) :
    fTransformComp P
      (fun u ↦ a₁.hmf α μa₁ * (g₁ u).hmf α μ₁ + a₂.hmf α μa₂ * (g₂ u).hmf α μ₂) i =
    a₁.hmf α μa₁ * (grFTransformComp P g₁ i).hmf α μ₁ +
      a₂.hmf α μa₂ * (grFTransformComp P g₂ i).hmf α μ₂ := by
  have hi₁ := hg₁.grIntegrableOn P.hab.le
  have hi₂ := hg₂.grIntegrableOn P.hab.le
  rw [fTransformComp_add P ((intervalIntegrable_hmf_of_grIntegrableOn hi₁ hα μ₁).const_mul _)
      ((intervalIntegrable_hmf_of_grIntegrableOn hi₂ hα μ₂).const_mul _) i,
    fTransformComp_smul, fTransformComp_smul,
    grFTransformComp_hmf P hi₁ i hα μ₁, grFTransformComp_hmf P hi₂ i hα μ₂]

/-- Tuple form of HMF fuzzy-scalar linearity of the direct granular $F$-transform for arbitrary
fuzzy scalars `a₁, a₂ : FuzzyNumber`. -/
theorem grFTransform_hmf_fuzzy_linear {l r : ℝ} {m : ℕ}
    (P : FuzzyPartition l r m) (a₁ a₂ : FuzzyNumber)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrContinuousOn g₁ (Set.Icc l r)) (hg₂ : GrContinuousOn g₂ (Set.Icc l r))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa₁ μa₂ μ₁ μ₂ : ℝ) :
    fTransform P
      (fun u ↦ a₁.hmf α μa₁ * (g₁ u).hmf α μ₁ + a₂.hmf α μa₂ * (g₂ u).hmf α μ₂) =
    fun i ↦ a₁.hmf α μa₁ * (grFTransform P g₁ i).hmf α μ₁ +
      a₂.hmf α μa₂ * (grFTransform P g₂ i).hmf α μ₂ := by
  funext i
  rw [fTransform_apply, grFTransform_apply, grFTransform_apply]
  exact grFTransformComp_hmf_fuzzy_linear P a₁ a₂ hg₁ hg₂ i hα μa₁ μa₂ μ₁ μ₂

private lemma grIntegrableOn_smul_of_nonneg {a₁ a₂ c : ℝ} (hc : 0 ≤ c) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) : GrIntegrableOn (fun u ↦ c • g u) a₁ a₂ := by
  rw [grIntegrableOn_def] at hg ⊢
  intro α hα
  simpa [FuzzyNumber.smul_lower_of_nonneg hc, FuzzyNumber.smul_upper_of_nonneg hc] using
    ⟨(hg α hα).1.const_mul c, (hg α hα).2.const_mul c⟩

/-- Additivity of `grFTransformComp` on granular integrable fuzzy functions. -/
theorem grFTransformComp_add {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) (i : Fin m) :
    grFTransformComp P (fun u ↦ g₁ u + g₂ u) i =
      grFTransformComp P g₁ i + grFTransformComp P g₂ i := by
  have hg12 : GrIntegrableOn (fun u ↦ g₁ u + g₂ u) a₁ a₂ := by
    rw [grIntegrableOn_def] at hg₁ hg₂ ⊢
    intro α hα
    simpa [FuzzyNumber.add_lower, FuzzyNumber.add_upper] using
      ⟨(hg₁ α hα).1.add (hg₂ α hα).1, (hg₁ α hα).2.add (hg₂ α hα).2⟩
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [FuzzyNumber.hmf_add, grFTransformComp_hmf P hg12 i hα μ,
    grFTransformComp_hmf P hg₁ i hα μ, grFTransformComp_hmf P hg₂ i hα μ]
  simpa only [FuzzyNumber.hmf_add] using
    fTransformComp_add P (intervalIntegrable_hmf_of_grIntegrableOn hg₁ hα μ)
      (intervalIntegrable_hmf_of_grIntegrableOn hg₂ hα μ) i

/-- Nonnegative real scalar homogeneity of `grFTransformComp`. -/
theorem grFTransformComp_smul_nonneg {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {c : ℝ} (hc : 0 ≤ c) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) (i : Fin m) :
    grFTransformComp P (fun u ↦ c • g u) i = c • grFTransformComp P g i := by
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [FuzzyNumber.hmf_smul_of_nonneg hc,
    grFTransformComp_hmf P (grIntegrableOn_smul_of_nonneg hc hg) i hα μ,
    grFTransformComp_hmf P hg i hα μ]
  simpa only [FuzzyNumber.hmf_smul_of_nonneg hc] using
    fTransformComp_smul P c (fun u ↦ (g u).hmf α μ) i

/-- Semilinear ($E^1$-cone) linearity of `grFTransformComp` under nonnegative real scalars. -/
theorem grFTransformComp_linear_nonneg {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) (i : Fin m) :
    grFTransformComp P (fun u ↦ c₁ • g₁ u + c₂ • g₂ u) i =
      c₁ • grFTransformComp P g₁ i + c₂ • grFTransformComp P g₂ i := by
  rw [grFTransformComp_add P (grIntegrableOn_smul_of_nonneg hc₁ hg₁)
    (grIntegrableOn_smul_of_nonneg hc₂ hg₂) i,
    grFTransformComp_smul_nonneg P hc₁ hg₁ i, grFTransformComp_smul_nonneg P hc₂ hg₂ i]

/-- Tuple version of $E^1$-cone linearity of `grFTransform` under nonnegative real scalars. -/
theorem grFTransform_linear_nonneg {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂) :
    grFTransform P (fun u ↦ c₁ • g₁ u + c₂ • g₂ u) =
      fun i ↦ c₁ • grFTransform P g₁ i + c₂ • grFTransform P g₂ i := by
  funext i
  rw [grFTransform_apply, grFTransform_apply, grFTransform_apply]
  exact grFTransformComp_linear_nonneg P hc₁ hc₂ hg₁ hg₂ i

/-- Full `ℝ`-linearity of `grFTransformComp` on crisp real-valued functions embedded via
`FuzzyNumber.ofReal`, valid for arbitrary real scalars `c₁, c₂ : ℝ` of any sign. -/
theorem grFTransformComp_ofReal_linear {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (c₁ c₂ : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a₁ a₂)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a₁ a₂) (i : Fin m) :
    grFTransformComp P (fun u ↦ FuzzyNumber.ofReal (c₁ * g₁ u + c₂ * g₂ u)) i =
      c₁ • grFTransformComp P (fun u ↦ FuzzyNumber.ofReal (g₁ u)) i +
        c₂ • grFTransformComp P (fun u ↦ FuzzyNumber.ofReal (g₂ u)) i := by
  have hlin := (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  rw [grFTransformComp_ofReal P hlin i, grFTransformComp_ofReal P hg₁ i,
    grFTransformComp_ofReal P hg₂ i, FuzzyNumber.smul_ofReal, FuzzyNumber.smul_ofReal,
    ← FuzzyNumber.ofReal_add, fTransformComp_add P (hg₁.const_mul c₁) (hg₂.const_mul c₂) i,
    fTransformComp_smul, fTransformComp_smul]

/-- Order monotonicity of `grFTransformComp` with respect to the granular partial order on
`FuzzyNumber`. -/
theorem grFTransformComp_le_of_le {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g₁ g₂ : ℝ → FuzzyNumber}
    (hg₁ : GrIntegrableOn g₁ a₁ a₂) (hg₂ : GrIntegrableOn g₂ a₁ a₂)
    (hle : ∀ u ∈ Set.Icc a₁ a₂, g₁ u ≤ g₂ u) (i : Fin m) :
    grFTransformComp P g₁ i ≤ grFTransformComp P g₂ i := by
  rw [FuzzyNumber.le_iff_hmf]
  intro α hα μ hμ
  rw [grFTransformComp_hmf P hg₁ i hα μ, grFTransformComp_hmf P hg₂ i hα μ,
    fTransformComp_def, fTransformComp_def]
  have hcont : ContinuousOn (P.basis i) (Set.uIcc a₁ a₂) :=
    (Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i
  refine div_le_div_of_nonneg_right ?_ (P.intervalIntegral_basis_pos i).le
  exact intervalIntegral.integral_mono_on P.hab.le
    ((intervalIntegrable_hmf_of_grIntegrableOn hg₁ hα μ).mul_continuousOn hcont)
    ((intervalIntegrable_hmf_of_grIntegrableOn hg₂ hα μ).mul_continuousOn hcont) fun u hu ↦
    mul_le_mul_of_nonneg_right (FuzzyNumber.le_iff_hmf.mp (hle u hu) α hα μ hμ) (P.nonneg i u hu)

/-! ### Least-squares optimality of direct granular $F$-transform components -/

/-- Weighted squared HMF error functional
$\Phi_i(\widehat{a})(\alpha, \mu) = \int_{a_1}^{a_2} (g^{\mathrm{gr}}(u, \alpha, \mu) -
a^{\mathrm{gr}}(\alpha, \mu))^2 P_i(u)\,du$. -/
noncomputable def grSqErrorFunctional {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m)
    (a : FuzzyNumber) (α μ : ℝ) : ℝ :=
  ∫ u in a₁..a₂, ((g u).hmf α μ - a.hmf α μ) ^ 2 * P.basis i u

theorem grSqErrorFunctional_def {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m) :
    grSqErrorFunctional P g i =
      fun a α μ ↦ ∫ u in a₁..a₂, ((g u).hmf α μ - a.hmf α μ) ^ 2 * P.basis i u := by rfl

@[simp, grind =]
theorem grSqErrorFunctional_apply {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m)
    (a : FuzzyNumber) (α μ : ℝ) :
    grSqErrorFunctional P g i a α μ =
      ∫ u in a₁..a₂, ((g u).hmf α μ - a.hmf α μ) ^ 2 * P.basis i u := by rfl

private lemma continuousOn_hmf_any_mu {s : Set ℝ} {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g s) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    ContinuousOn (fun u ↦ (g u).hmf α μ) s := by
  have hlo := continuousOn_lower_of_grContinuousOn hg hα
  have hhi := continuousOn_upper_of_grContinuousOn hg hα
  exact (hlo.add ((hhi.sub hlo).mul continuousOn_const)).congr fun u _ ↦ FuzzyNumber.hmf_def _ α μ

/-- Exact orthogonal decomposition of `grSqErrorFunctional` around `grFTransformComp P g i` for
any `gr`-continuous fuzzy function `g` on `[a₁, a₂]` and any candidate `a : FuzzyNumber`. -/
theorem grSqErrorFunctional_orthog_decomp {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m)
    (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    grSqErrorFunctional P g i a α μ =
      grSqErrorFunctional P g i (grFTransformComp P g i) α μ +
        (∫ u in a₁..a₂, P.basis i u) *
          (a.hmf α μ - (grFTransformComp P g i).hmf α μ) ^ 2 := by
  set c : ℝ := (grFTransformComp P g i).hmf α μ
  have hc_eq : c = fTransformComp P (fun u ↦ (g u).hmf α μ) i :=
    grFTransformComp_hmf P (hg.grIntegrableOn P.hab.le) i hα μ
  have hpos := P.intervalIntegral_basis_pos i
  have hφ := continuousOn_hmf_any_mu hg hα μ
  have hP := P.continuousOn_basis i
  have hint_res : IntervalIntegrable (fun u ↦ ((g u).hmf α μ - c) * P.basis i u)
      MeasureTheory.volume a₁ a₂ :=
    ((hφ.sub (continuousOn_const (c := c))).mul hP).intervalIntegrable_of_Icc P.hab.le
  have hint_sq : IntervalIntegrable (fun u ↦ ((g u).hmf α μ - c) ^ 2 * P.basis i u)
      MeasureTheory.volume a₁ a₂ :=
    (((hφ.sub (continuousOn_const (c := c))).pow 2).mul hP).intervalIntegrable_of_Icc P.hab.le
  have hint_gP : IntervalIntegrable (fun u ↦ (g u).hmf α μ * P.basis i u)
      MeasureTheory.volume a₁ a₂ := (hφ.mul hP).intervalIntegrable_of_Icc P.hab.le
  have hint_P := P.intervalIntegrable_basis i
  have horth : ∫ u in a₁..a₂, ((g u).hmf α μ - c) * P.basis i u = 0 := by
    have hsub : (fun u ↦ ((g u).hmf α μ - c) * P.basis i u) =
        fun u ↦ (g u).hmf α μ * P.basis i u - c * P.basis i u := by ext u; ring
    rw [hsub, intervalIntegral.integral_sub hint_gP (hint_P.const_mul c),
      intervalIntegral.integral_const_mul, hc_eq, fTransformComp_def,
      div_mul_cancel₀ _ hpos.ne', sub_self]
  rw [grSqErrorFunctional_apply, grSqErrorFunctional_apply]
  have hid : (fun u ↦ ((g u).hmf α μ - a.hmf α μ) ^ 2 * P.basis i u) =
      fun u ↦ (((g u).hmf α μ - c) ^ 2 * P.basis i u +
        (2 * (c - a.hmf α μ)) * (((g u).hmf α μ - c) * P.basis i u)) +
        (a.hmf α μ - c) ^ 2 * P.basis i u := by ext u; ring
  rw [hid,
    intervalIntegral.integral_add (hint_sq.add (hint_res.const_mul (2 * (c - a.hmf α μ))))
      (hint_P.const_mul ((a.hmf α μ - c) ^ 2)),
    intervalIntegral.integral_add hint_sq (hint_res.const_mul (2 * (c - a.hmf α μ))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, horth]
  ring

/-- Scalar derivative of the HMF weighted squared error functional with respect to the HMF value
$x = a^{\mathrm{gr}}(\alpha, \mu)$, yielding $-2 \int_{a_1}^{a_2} (g^{\mathrm{gr}}(u, \alpha, \mu)
- x) P_i(u)\,du$. -/
theorem hasDerivAt_grSqErrorFunctional_hmf {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in a₁..a₂, ((g u).hmf α μ - t) ^ 2 * P.basis i u)
      (-2 * ∫ u in a₁..a₂, ((g u).hmf α μ - x) * P.basis i u) x := by
  set c : ℝ := (grFTransformComp P g i).hmf α μ
  set I₀ : ℝ := grSqErrorFunctional P g i (grFTransformComp P g i) α μ
  set w : ℝ := ∫ u in a₁..a₂, P.basis i u
  have hfun : (fun t : ℝ ↦ ∫ u in a₁..a₂, ((g u).hmf α μ - t) ^ 2 * P.basis i u) =
      fun t : ℝ ↦ I₀ + w * (t - c) ^ 2 := by
    ext t
    simpa [grSqErrorFunctional_apply, FuzzyNumber.hmf_ofReal, c, I₀, w] using
      grSqErrorFunctional_orthog_decomp P hg i (FuzzyNumber.ofReal t) hα μ
  rw [hfun]
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t - c) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const c
  have hd_sq : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (x - c)) x := by
    have hmul := hd_lin.mul hd_lin
    have hsq : ((fun t : ℝ ↦ t - c) * fun t ↦ t - c) = fun t ↦ (t - c) ^ 2 :=
      funext fun t ↦ (sq (t - c)).symm
    rw [hsq] at hmul
    convert hmul using 1; ring
  have hd := (hasDerivAt_const x I₀).add (hd_sq.const_mul w)
  have hint_gP : IntervalIntegrable (fun u ↦ (g u).hmf α μ * P.basis i u)
      MeasureTheory.volume a₁ a₂ :=
    ((continuousOn_hmf_any_mu hg hα μ).mul (P.continuousOn_basis i)).intervalIntegrable_of_Icc
      P.hab.le
  have hsub : (fun u ↦ ((g u).hmf α μ - x) * P.basis i u) =
      fun u ↦ (g u).hmf α μ * P.basis i u - x * P.basis i u := by ext u; ring
  have hc_mul : ∫ u in a₁..a₂, (g u).hmf α μ * P.basis i u = c * w := by
    have hpos := (P.intervalIntegral_basis_pos i).ne'
    have hc_eq := grFTransformComp_hmf P (hg.grIntegrableOn P.hab.le) i hα μ
    rw [show c = fTransformComp P (fun u ↦ (g u).hmf α μ) i from hc_eq, fTransformComp_def]
    exact (div_mul_cancel₀ _ hpos).symm
  convert hd using 1
  rw [hsub, intervalIntegral.integral_sub hint_gP ((P.intervalIntegrable_basis i).const_mul x),
    intervalIntegral.integral_const_mul, hc_mul]
  ring

/-- Global least-squares optimality: `grFTransformComp P g i` minimizes `grSqErrorFunctional`
pointwise at every `(α, μ)` with `α ∈ [0, 1]` over all `a : FuzzyNumber`. -/
theorem grSqErrorFunctional_min {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m)
    (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    grSqErrorFunctional P g i (grFTransformComp P g i) α μ ≤
      grSqErrorFunctional P g i a α μ := by
  rw [grSqErrorFunctional_orthog_decomp P hg i a hα μ]
  linarith [mul_nonneg (P.intervalIntegral_basis_pos i).le
    (sq_nonneg (a.hmf α μ - (grFTransformComp P g i).hmf α μ))]

/-- Uniqueness of the least-squares minimizer over `FuzzyNumber`: `a` attains the minimum HMF
squared error across `[0, 1]²` if and only if `a = grFTransformComp P g i`. -/
theorem grSqErrorFunctional_eq_min_iff {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m) (a : FuzzyNumber) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      grSqErrorFunctional P g i a α μ =
        grSqErrorFunctional P g i (grFTransformComp P g i) α μ) ↔
      a = grFTransformComp P g i := by
  refine ⟨fun h ↦ FuzzyNumber.ext_hmf fun α hα μ hμ ↦ ?_, fun h ↦ by subst h; intro _ _ _ _; rfl⟩
  have hdec := grSqErrorFunctional_orthog_decomp P hg i a hα μ
  have heq := h α hα μ hμ
  have hprod : (∫ u in a₁..a₂, P.basis i u) *
      (a.hmf α μ - (grFTransformComp P g i).hmf α μ) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hint | hsq
  · exact absurd hint (P.intervalIntegral_basis_pos i).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Under the endpoint order bounds `g a₁ ≤ g u ≤ g a₂` on `[a₁, a₂]`, every component
`grFTransformComp P g i` lies in `{a : FuzzyNumber | g a₁ ≤ a ∧ a ≤ g a₂}`. -/
theorem grFTransformComp_mem_endpoint_order_interval {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂)
    (hbound : ∀ u ∈ Set.Icc a₁ a₂, g a₁ ≤ g u ∧ g u ≤ g a₂) (i : Fin m) :
    g a₁ ≤ grFTransformComp P g i ∧ grFTransformComp P g i ≤ g a₂ :=
  ⟨grFTransformComp_const P (g a₁) i ▸
      grFTransformComp_le_of_le P ((grContinuousOn_const (g a₁)).grIntegrableOn P.hab.le) hg
        (fun u hu ↦ (hbound u hu).1) i,
    grFTransformComp_const P (g a₂) i ▸
      grFTransformComp_le_of_le P hg ((grContinuousOn_const (g a₂)).grIntegrableOn P.hab.le)
        (fun u hu ↦ (hbound u hu).2) i⟩

/-- Counterexample showing that for the smooth non-monotone fuzzy function `g(u) = ofReal (u(2-u))`
on `[0, 2]` with the 3-node triangular uniform partition `P`, `g` is continuously granular
differentiable on `[0, 2]`, yet `{a : FuzzyNumber | g 0 ≤ a ∧ a ≤ g 2} = {0}` while
`grFTransformComp P.toFuzzyPartition g 1 = ofReal (5 / 6) ∉ S`. -/
theorem erratum_prop3_2_nonmonotone_outside_S :
    let P := triangularUniformPartition 0 2 (by norm_num) 3 (by norm_num)
    let g : ℝ → FuzzyNumber := fun u ↦ FuzzyNumber.ofReal (u * (2 - u))
    let g' : ℝ → FuzzyNumber := fun u ↦ FuzzyNumber.ofReal (2 - 2 * u)
    (∀ u : ℝ, HasGrDerivAt g (g' u) u) ∧
    GrContinuousOn g' (Set.Icc 0 2) ∧
    {a : FuzzyNumber | g 0 ≤ a ∧ a ≤ g 2} = {0} ∧
    grFTransformComp P.toFuzzyPartition g ⟨1, by norm_num⟩ = FuzzyNumber.ofReal (5 / 6) ∧
    grFTransformComp P.toFuzzyPartition g ⟨1, by norm_num⟩ ∉
      {a : FuzzyNumber | g 0 ≤ a ∧ a ≤ g 2} := by
  intro P g g'
  have hderiv_real : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t * (2 - t)) (2 - 2 * u) u := fun u ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2) (2 * 1 - 2 * u ^ 1) u :=
      ((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_pow 2 u)
    have hfun : (fun t : ℝ ↦ t * (2 - t)) = fun t : ℝ ↦ 2 * t - t ^ 2 := by ext t; ring
    rw [hfun]; convert hd using 1; ring
  have hg_deriv : ∀ u : ℝ, HasGrDerivAt g (g' u) u := fun u ↦ by
    rw [hasGrDerivAt_iff]; intro ε hε
    obtain ⟨δ, hδ, h⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv_real u)) ε hε
    refine ⟨δ, hδ, fun h' hh' hlt _ _ _ _ ↦ ?_⟩
    have h1 := h hh' (by simpa [Real.dist_eq] using hlt)
    simp only [g, g', FuzzyNumber.hmf_ofReal]
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div] at h1; exact h1.le
  have hg'_cont : GrContinuousOn g' (Set.Icc 0 2) :=
    grContinuousOn_ofReal (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  have hS : {a : FuzzyNumber | g 0 ≤ a ∧ a ≤ g 2} = {0} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, g]
    norm_num [FuzzyNumber.ofReal_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl⟩⟩
  have hval : grFTransformComp P.toFuzzyPartition g ⟨1, by norm_num⟩ =
      FuzzyNumber.ofReal (5 / 6) := by
    have hint_poly : IntervalIntegrable (fun u : ℝ ↦ u * (2 - u)) MeasureTheory.volume 0 2 :=
      (continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 2
    dsimp only [g]
    rw [grFTransformComp_ofReal P.toFuzzyPartition hint_poly ⟨1, by norm_num⟩]
    congr 1
    rw [P.fTransformComp_interior_eq (by norm_num) _ ⟨1, by norm_num⟩ (by norm_num) (by norm_num),
      triangularUniformPartition_step]
    have hint_all := hint_poly.mul_continuousOn
      ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ P.continuousOn_basis ⟨1, by norm_num⟩)
    have hsub01 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 2 := by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl one_le_two
    have hsub12 : Set.uIcc (1 : ℝ) 2 ⊆ Set.uIcc 0 2 := by
      rw [Set.uIcc_of_le one_le_two, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc zero_le_one le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set hsub01) (hint_all.mono_set hsub12)]
    have hi1 : ∫ u in (0 : ℝ)..1, u * (2 - u) * P.basis ⟨1, by norm_num⟩ u = 5 / 12 := by
      have hcongr : Set.EqOn (fun u ↦ u * (2 - u) * P.basis ⟨1, by norm_num⟩ u)
          (fun u : ℝ ↦ 0 + 0 * u + 2 * u ^ 2 + (-1) * u ^ 3) (Set.uIcc 0 1) := fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu; dsimp only [P]
        rw [triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨1, by norm_num⟩
          ⟨hu.1, by linarith [hu.2]⟩]
        have harg : (u - (0 + ((⟨1, by norm_num⟩ : Fin 3) : ℝ) *
            ((2 - 0) / ((3 : ℕ) - 1 : ℝ)))) / ((2 - 0) / ((3 : ℕ) - 1 : ℝ)) = u - 1 := by norm_num
        rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1],
          by linarith [hu.2]⟩), abs_of_nonpos (by linarith [hu.2])]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic]; norm_num
    have hi2 : ∫ u in (1 : ℝ)..2, u * (2 - u) * P.basis ⟨1, by norm_num⟩ u = 5 / 12 := by
      have hcongr : Set.EqOn (fun u ↦ u * (2 - u) * P.basis ⟨1, by norm_num⟩ u)
          (fun u : ℝ ↦ 0 + 4 * u + (-4) * u ^ 2 + 1 * u ^ 3) (Set.uIcc 1 2) := fun u hu ↦ by
        rw [Set.uIcc_of_le one_le_two] at hu; dsimp only [P]
        rw [triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨1, by norm_num⟩
          ⟨by linarith [hu.1], hu.2⟩]
        have harg : (u - (0 + ((⟨1, by norm_num⟩ : Fin 3) : ℝ) *
            ((2 - 0) / ((3 : ℕ) - 1 : ℝ)))) / ((2 - 0) / ((3 : ℕ) - 1 : ℝ)) = u - 1 := by norm_num
        rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1],
          by linarith [hu.2]⟩), abs_of_nonneg (by linarith [hu.1])]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic]; norm_num
    rw [hi1, hi2]; norm_num
  refine ⟨hg_deriv, hg'_cont, hS, hval, ?_⟩
  rw [hS, hval, Set.mem_singleton_iff, ← FuzzyNumber.ofReal_zero]
  intro heq
  have h56 := congrArg (fun a : FuzzyNumber ↦ a.hmf 0 0) heq
  simp at h56

/-! ### Local weighted residual engine and modulus-of-continuity component bounds -/

private lemma basis_eq_zero_of_step_lt_abs {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (j : Fin m) {v : ℝ}
    (hv : v ∈ Set.Icc a₁ a₂) (hgt : P.step < |v - P.nodes j|) :
    P.basis j v = 0 := by
  have hm := P.hm
  rcases lt_abs.mp hgt with hpos | hneg
  · by_cases hj1 : (j : ℕ) + 1 < m
    · exact P.eq_zero_of_right_le j hj1 v hv (by linarith [P.nodes_succ j hj1])
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
      linarith [hv.2, P.step_pos, show P.nodes j = a₂ by rw [hj_eq, P.nodes_last]]
  · by_cases hj0 : 0 < (j : ℕ)
    · exact P.eq_zero_of_le_left j hj0 v hv (by linarith [P.nodes_pred j hj0])
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
      linarith [hv.1, P.step_pos, show P.nodes j = a₁ by rw [hj_eq, P.nodes_zero]]

private lemma abs_fTransformComp_sub_le_of_local {a₁ a₂ y₀ B : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {φ R : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a₁ a₂)) (hR : ContinuousOn R (Set.Icc a₁ a₂))
    (j : Fin m) (hvanish : ∫ v in a₁..a₂, (φ v - y₀ - R v) * P.basis j v = 0)
    (hlocal : ∀ v ∈ Set.Icc a₁ a₂, |v - P.nodes j| ≤ P.step → |R v| ≤ B) :
    |fTransformComp P.toFuzzyPartition φ j - y₀| ≤ B := by
  have hpos := P.intervalIntegral_basis_pos j
  have hP := P.continuousOn_basis j
  have hint_P := P.intervalIntegrable_basis j
  have hint_RP : IntervalIntegrable (fun v ↦ R v * P.basis j v) MeasureTheory.volume a₁ a₂ :=
    (hR.mul hP).intervalIntegrable_of_Icc P.hab.le
  have hint_van : IntervalIntegrable (fun v ↦ (φ v - y₀ - R v) * P.basis j v)
      MeasureTheory.volume a₁ a₂ :=
    (((hφ.sub (continuousOn_const (c := y₀))).sub hR).mul hP).intervalIntegrable_of_Icc P.hab.le
  have hdiff : fTransformComp P.toFuzzyPartition φ j - y₀ =
      (∫ v in a₁..a₂, R v * P.basis j v) / (∫ v in a₁..a₂, P.basis j v) := by
    have hpt : (fun v ↦ φ v * P.basis j v) =
        fun v ↦ (y₀ * P.basis j v + (φ v - y₀ - R v) * P.basis j v) + R v * P.basis j v := by
      ext v; ring
    rw [fTransformComp_def, hpt,
      intervalIntegral.integral_add ((hint_P.const_mul y₀).add hint_van) hint_RP,
      intervalIntegral.integral_add (hint_P.const_mul y₀) hint_van,
      intervalIntegral.integral_const_mul, hvanish, add_zero, add_div,
      mul_div_cancel_right₀ _ hpos.ne', add_sub_cancel_left]
  rw [hdiff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∫ v in a₁..a₂, R v * P.basis j v|
    _ ≤ ∫ v in a₁..a₂, |R v * P.basis j v| :=
        intervalIntegral.abs_integral_le_integral_abs P.hab.le
    _ ≤ ∫ v in a₁..a₂, B * P.basis j v := by
        refine intervalIntegral.integral_mono_on P.hab.le
          (((hR.mul hP).abs).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) P.hab.le)
          (hint_P.const_mul B) fun v hv ↦ ?_
        rw [abs_mul, abs_of_nonneg (P.nonneg j v hv)]
        by_cases hvj : |v - P.nodes j| ≤ P.step
        · exact mul_le_mul_of_nonneg_right (hlocal v hv hvj) (P.nonneg j v hv)
        · push Not at hvj
          rw [basis_eq_zero_of_step_lt_abs P j hv hvj, mul_zero, mul_zero]
    _ = B * ∫ v in a₁..a₂, P.basis j v := intervalIntegral.integral_const_mul _ _

private lemma grDist_le_grModulus_of_abs_sub_node_le {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (j : Fin m)
    {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) (huj : |u - P.nodes j| ≤ P.step) :
    (g u).grDist (grFTransformComp P.toFuzzyPartition g j) ≤ grModulus g a₁ a₂ (2 * P.step) := by
  rw [FuzzyNumber.grDist_comm]
  refine FuzzyNumber.grDist_le_of_forall_hmf (grModulus_nonneg g a₁ a₂ (2 * P.step))
    fun α hα μ hμ ↦ ?_
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) j hα μ]
  have hφ := continuousOn_hmf_of_grContinuousOn hg hα hμ
  refine abs_fTransformComp_sub_le_of_local (R := fun v ↦ (g v).hmf α μ - (g u).hmf α μ)
    P hφ (hφ.sub continuousOn_const) j (by simp) fun v hv hvj ↦ ?_
  have huv : |v - u| ≤ 2 * P.step := by
    calc |v - u| = |(v - P.nodes j) - (u - P.nodes j)| := by ring_nf
      _ ≤ |v - P.nodes j| + |u - P.nodes j| := abs_sub _ _
      _ ≤ 2 * P.step := by linarith
  exact le_trans ((g v).abs_hmf_sub_le_grDist (g u) hα hμ) (grDist_le_grModulus hg hv hu huv)

/-- Left subinterval modulus-of-continuity bound: for any $h$-uniform fuzzy partition `P`,
`gr`-continuous `g` on `[a₁, a₂]`, and `u ∈ [u_i, u_{i+1}]`, the granular distance between `g u`
and the $i$-th component is at most `grModulus g a₁ a₂ (2 * P.step)`. -/
theorem grDist_le_grModulus_grFTransformComp_left {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {i : Fin m} (hi : (i : ℕ) + 1 < m)
    {u : ℝ} (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi⟩)) :
    (g u).grDist (grFTransformComp P.toFuzzyPartition g i) ≤ grModulus g a₁ a₂ (2 * P.step) :=
  grDist_le_grModulus_of_abs_sub_node_le P hg i
    (Set.Icc_subset_Icc (P.nodes_mem_Icc i).1 (P.nodes_mem_Icc ⟨(i : ℕ) + 1, hi⟩).2 hu)
    (abs_le.mpr ⟨by linarith [hu.1, P.step_pos], by linarith [hu.2, P.nodes_succ i hi]⟩)

/-- Right subinterval modulus-of-continuity bound: for any $h$-uniform fuzzy partition `P`,
`gr`-continuous `g` on `[a₁, a₂]`, and `u ∈ [u_i, u_{i+1}]`, the granular distance between `g u`
and the `(i + 1)`-st component is at most `grModulus g a₁ a₂ (2 * P.step)`. -/
theorem grDist_le_grModulus_grFTransformComp_right {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) {i : Fin m} (hi : (i : ℕ) + 1 < m)
    {u : ℝ} (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi⟩)) :
    (g u).grDist (grFTransformComp P.toFuzzyPartition g ⟨(i : ℕ) + 1, hi⟩) ≤
      grModulus g a₁ a₂ (2 * P.step) :=
  grDist_le_grModulus_of_abs_sub_node_le P hg ⟨(i : ℕ) + 1, hi⟩
    (Set.Icc_subset_Icc (P.nodes_mem_Icc i).1 (P.nodes_mem_Icc ⟨(i : ℕ) + 1, hi⟩).2 hu)
    (abs_le.mpr ⟨by linarith [hu.1, P.nodes_succ i hi], by linarith [hu.2, P.step_pos]⟩)

/-! ### Mean-value integral representations -/

/-- Interior second mean-value integral representation: for each interior index `0 < i` with
`i + 1 < m` and each `(α, μ) ∈ [0, 1]²`, there exist `c₁ ∈ [u_{i-1}, u_i]` and
`c₂ ∈ [u_i, u_{i+1}]` such that `(grFTransformComp P g i).hmf α μ = (1 / P.step) * ∫_{c₁}^{c₂}
(g u).hmf α μ du`. -/
theorem grFTransformComp_hmf_exists_Icc_interior {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c₁ ∈ Set.Icc (P.nodes ⟨(i : ℕ) - 1, by omega⟩) (P.nodes i),
      ∃ c₂ ∈ Set.Icc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi1⟩),
        (grFTransformComp P.toFuzzyPartition g i).hmf α μ =
          (1 / P.step) * ∫ u in c₁..c₂, (g u).hmf α μ := by
  have hm3 : 3 ≤ m := by omega
  let ipred : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let isucc : Fin m := ⟨(i : ℕ) + 1, hi1⟩
  have hac : P.nodes ipred ≤ P.nodes i :=
    (P.nodes_le_iff _ _).mpr (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) - 1 ≤ (i : ℕ); omega))
  have hcb : P.nodes i ≤ P.nodes isucc :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hφ := continuousOn_hmf_of_grContinuousOn hg hα hμ
  obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ :=
    intervalIntegral.exists_Icc_integral_mul_eq_of_monotoneOn_antitoneOn hac hcb
      (P.strictMonoOn_left i hi0).monotoneOn (P.strictAntiOn_right i hi1).antitoneOn
      (P.basis_nonneg i (P.nodes ipred)) (P.basis_nonneg i (P.nodes isucc))
      ((hφ.mono (Set.Icc_subset_Icc (P.nodes_mem_Icc ipred).1
        (P.nodes_mem_Icc isucc).2)).intervalIntegrable_of_Icc (hac.trans hcb))
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) i hα μ,
    P.fTransformComp_interior_eq hm3 _ i hi0 hi1,
    integral_mul_basis_interior P.toFuzzyPartition
      (hφ.intervalIntegrable_of_Icc P.hab.le) i hi0 hi1,
    intervalIntegral.integral_congr (fun u _ ↦ mul_comm ((g u).hmf α μ) (P.basis i u)),
    heq, P.at_node i, one_mul]

/-- Left-boundary second mean-value integral representation: for `3 ≤ m` and each
`(α, μ) ∈ [0, 1]²`, there exists `c ∈ [u_0, u_1]` such that
`(grFTransformComp P g 0).hmf α μ = (2 / P.step) * ∫_{u_0}^c (g u).hmf α μ du`. -/
theorem grFTransformComp_hmf_exists_Icc_zero {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c ∈ Set.Icc (P.nodes ⟨0, by omega⟩) (P.nodes ⟨1, P.hm⟩),
      (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩).hmf α μ =
        (2 / P.step) * ∫ u in (P.nodes ⟨0, by omega⟩)..c, (g u).hmf α μ := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, P.hm⟩
  have hle : P.nodes i0 ≤ P.nodes i1 :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.zero_le 1))
  have hφ := continuousOn_hmf_of_grContinuousOn hg hα hμ
  obtain ⟨c, hc, heq⟩ :=
    intervalIntegral.exists_Icc_integral_mul_eq_of_antitoneOn hle
      (P.strictAntiOn_right i0 P.hm).antitoneOn
      ((hφ.mono (Set.Icc_subset_Icc (P.nodes_mem_Icc i0).1
        (P.nodes_mem_Icc i1).2)).intervalIntegrable_of_Icc hle)
  have hb1 : P.basis i0 (P.nodes i1) = 0 := by
    rw [P.basis_nodes]; exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (by simp)
  refine ⟨c, hc, ?_⟩
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) i0 hα μ,
    P.fTransformComp_zero_eq hm3,
    integral_mul_basis_zero P.toFuzzyPartition (hφ.intervalIntegrable_of_Icc P.hab.le),
    intervalIntegral.integral_congr (fun u _ ↦ mul_comm ((g u).hmf α μ) (P.basis i0 u)),
    heq, P.at_node i0, hb1, one_mul, zero_mul, add_zero]

/-- Right-boundary second mean-value integral representation: for `3 ≤ m` and each
`(α, μ) ∈ [0, 1]²`, there exists `c ∈ [u_{m-2}, u_{m-1}]` such that
`(grFTransformComp P g (m - 1)).hmf α μ = (2 / P.step) * ∫_c^{u_{m-1}} (g u).hmf α μ du`. -/
theorem grFTransformComp_hmf_exists_Icc_last {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c ∈ Set.Icc (P.nodes ⟨m - 2, by omega⟩) (P.nodes ⟨m - 1, by omega⟩),
      (grFTransformComp P.toFuzzyPartition g ⟨m - 1, by omega⟩).hmf α μ =
        (2 / P.step) * ∫ u in c..(P.nodes ⟨m - 1, by omega⟩), (g u).hmf α μ := by
  let ipred : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hilast : 0 < (ilast : ℕ) := by change 0 < m - 1; omega
  have hpred_eq : (⟨(ilast : ℕ) - 1, by omega⟩ : Fin m) = ipred :=
    Fin.ext (by change (m - 1) - 1 = m - 2; omega)
  have hle : P.nodes ipred ≤ P.nodes ilast :=
    (P.nodes_le_iff _ _).mpr (Fin.le_iff_val_le_val.mpr (by change m - 2 ≤ m - 1; omega))
  have hφ := continuousOn_hmf_of_grContinuousOn hg hα hμ
  have hmono : MonotoneOn (P.basis ilast) (Set.Icc (P.nodes ipred) (P.nodes ilast)) := by
    simpa [hpred_eq] using (P.strictMonoOn_left ilast hilast).monotoneOn
  obtain ⟨c, hc, heq⟩ :=
    intervalIntegral.exists_Icc_integral_mul_eq_of_monotoneOn hle hmono
      ((hφ.mono (Set.Icc_subset_Icc (P.nodes_mem_Icc ipred).1
        (P.nodes_mem_Icc ilast).2)).intervalIntegrable_of_Icc hle)
  have hb0 : P.basis ilast (P.nodes ipred) = 0 := by
    rw [P.basis_nodes]
    exact ite_eq_right_iff.mpr fun h ↦
      absurd (congrArg Fin.val h) (by change m - 1 ≠ m - 2; omega)
  refine ⟨c, hc, ?_⟩
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) ilast hα μ,
    P.fTransformComp_last_eq hm3,
    integral_mul_basis_last P.toFuzzyPartition (hφ.intervalIntegrable_of_Icc P.hab.le),
    intervalIntegral.integral_congr (fun u _ ↦ mul_comm ((g u).hmf α μ) (P.basis ilast u)),
    heq, hb0, P.at_node ilast, zero_mul, one_mul, zero_add]

/-- Counterexample showing that no single cutoff `c ∈ [u_0, u_1]` independent of `(α, μ)` can
represent `grFTransformComp P g 0` as `(2 / P.step) • grIntegral g u_0 c` in `FuzzyNumber`:
for `g(u) = (v, v + v², v + 2v²)` (`v = max 0 (min u 2)`) on `[0, 2]` with the 3-node triangular
uniform partition, `(α, μ) = (0, 0)` forces `c² = 1 / 3` whereas `(α, μ) = (1, 0)` forces
`c² + (2 / 3) c³ = 1 / 2`. -/
theorem erratum_prop3_4_no_uniform_cutoff :
    let P := triangularUniformPartition 0 2 (by norm_num) 3 (by norm_num)
    let v : ℝ → ℝ := fun u ↦ max 0 (min u 2)
    let g : ℝ → FuzzyNumber := fun u ↦
      FuzzyNumber.triangular (v u) (v u + (v u) ^ 2) (v u + 2 * (v u) ^ 2)
        (by nlinarith [sq_nonneg (v u)]) (by nlinarith [sq_nonneg (v u)])
    GrContinuousOn g (Set.Icc 0 2) ∧
    ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1,
      grFTransformComp P.toFuzzyPartition g ⟨0, by norm_num⟩ =
        (2 / P.step) • grIntegral g 0 c := by
  intro P v g
  have hv_cont : Continuous v := continuous_const.max (continuous_id.min continuous_const)
  have hg_cont : GrContinuousOn g (Set.Icc 0 2) :=
    grContinuousOn_triangular (fun u ↦ by nlinarith [sq_nonneg (v u)])
      (fun u ↦ by nlinarith [sq_nonneg (v u)])
      hv_cont.continuousOn (hv_cont.add (hv_cont.pow 2)).continuousOn
      (hv_cont.add (continuous_const.mul (hv_cont.pow 2))).continuousOn
  refine ⟨hg_cont, ?_⟩
  rintro ⟨c, hc, heq⟩
  have hstep : P.step = 1 := by rw [triangularUniformPartition_step]; norm_num
  have hg_int : GrIntegrableOn g 0 2 := hg_cont.grIntegrableOn (by norm_num)
  have hg_int_c : GrIntegrableOn g 0 c :=
    grIntegrableOn_mono_sub (by norm_num) le_rfl hc.1 (by linarith [hc.2]) hg_int
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv_eq : ∀ u ∈ Set.Icc (0 : ℝ) 2, v u = u := fun u hu ↦ by
    simp only [v, min_eq_left hu.2, max_eq_right hu.1]
  have heq0 := congrArg (fun a : FuzzyNumber ↦ a.hmf 0 0) heq
  have heq1 := congrArg (fun a : FuzzyNumber ↦ a.hmf 1 0) heq
  rw [grFTransformComp_hmf P.toFuzzyPartition hg_int ⟨0, by norm_num⟩ h0_mem 0,
    P.fTransformComp_zero_eq (by norm_num),
    integral_mul_basis_zero P.toFuzzyPartition
      (intervalIntegrable_hmf_of_grIntegrableOn hg_int h0_mem 0),
    FuzzyNumber.hmf_smul_of_nonneg (by rw [hstep]; norm_num),
    grIntegral_hmf hc.1 hg_int_c h0_mem 0, hstep] at heq0
  rw [grFTransformComp_hmf P.toFuzzyPartition hg_int ⟨0, by norm_num⟩ h1_mem 0,
    P.fTransformComp_zero_eq (by norm_num),
    integral_mul_basis_zero P.toFuzzyPartition
      (intervalIntegrable_hmf_of_grIntegrableOn hg_int h1_mem 0),
    FuzzyNumber.hmf_smul_of_nonneg (by rw [hstep]; norm_num),
    grIntegral_hmf hc.1 hg_int_c h1_mem 0, hstep] at heq1
  have hn0 : P.nodes ⟨0, by norm_num⟩ = 0 := by rw [triangularUniformPartition_nodes]; norm_num
  have hn1 : P.nodes ⟨1, P.hm⟩ = 1 := by rw [triangularUniformPartition_nodes]; norm_num
  rw [hn0, hn1] at heq0 heq1
  have hlhs0 : ∫ u in (0 : ℝ)..1, (g u).hmf 0 0 * P.basis ⟨0, by norm_num⟩ u = 1 / 6 := by
    have hcongr : Set.EqOn (fun u ↦ (g u).hmf 0 0 * P.basis ⟨0, by norm_num⟩ u)
        (fun u : ℝ ↦ 0 + 1 * u + (-1) * u ^ 2 + 0 * u ^ 3) (Set.uIcc 0 1) := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu2 : u ∈ Set.Icc (0 : ℝ) 2 := ⟨hu.1, by linarith [hu.2]⟩
      dsimp only [g, P]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0_mem 0, hv_eq u hu2,
        triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨0, by norm_num⟩ hu2]
      have harg : (u - (0 + ((⟨0, by norm_num⟩ : Fin 3) : ℝ) *
          ((2 - 0) / ((3 : ℕ) - 1 : ℝ)))) / ((2 - 0) / ((3 : ℕ) - 1 : ℝ)) = u := by norm_num
      rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩),
        abs_of_nonneg hu.1]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic]; norm_num
  have hrhs0 : ∫ u in (0 : ℝ)..c, (g u).hmf 0 0 = c ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun u ↦ (g u).hmf 0 0)
        (fun u : ℝ ↦ 0 + 1 * u + 0 * u ^ 2 + 0 * u ^ 3) (Set.uIcc 0 c) := fun u hu ↦ by
      rw [Set.uIcc_of_le hc.1] at hu; dsimp only [g]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0_mem 0,
        hv_eq u ⟨hu.1, by linarith [hu.2, hc.2]⟩]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic]; ring
  have hlhs1 : ∫ u in (0 : ℝ)..1, (g u).hmf 1 0 * P.basis ⟨0, by norm_num⟩ u = 1 / 4 := by
    have hcongr : Set.EqOn (fun u ↦ (g u).hmf 1 0 * P.basis ⟨0, by norm_num⟩ u)
        (fun u : ℝ ↦ 0 + 1 * u + 0 * u ^ 2 + (-1) * u ^ 3) (Set.uIcc 0 1) := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu2 : u ∈ Set.Icc (0 : ℝ) 2 := ⟨hu.1, by linarith [hu.2]⟩
      dsimp only [g, P]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h1_mem 0, hv_eq u hu2,
        triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨0, by norm_num⟩ hu2]
      have harg : (u - (0 + ((⟨0, by norm_num⟩ : Fin 3) : ℝ) *
          ((2 - 0) / ((3 : ℕ) - 1 : ℝ)))) / ((2 - 0) / ((3 : ℕ) - 1 : ℝ)) = u := by norm_num
      rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩),
        abs_of_nonneg hu.1]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic]; norm_num
  have hrhs1 : ∫ u in (0 : ℝ)..c, (g u).hmf 1 0 = c ^ 2 / 2 + c ^ 3 / 3 := by
    have hcongr : Set.EqOn (fun u ↦ (g u).hmf 1 0)
        (fun u : ℝ ↦ 0 + 1 * u + 1 * u ^ 2 + 0 * u ^ 3) (Set.uIcc 0 c) := fun u hu ↦ by
      rw [Set.uIcc_of_le hc.1] at hu; dsimp only [g]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h1_mem 0,
        hv_eq u ⟨hu.1, by linarith [hu.2, hc.2]⟩]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic]; ring
  rw [hlhs0, hrhs0] at heq0
  rw [hlhs1, hrhs1] at heq1
  have hc2 : c ^ 2 = 1 / 3 := by linarith
  have hc3 : c ^ 3 = 1 / 4 := by linarith
  have h16 : (c ^ 3) ^ 2 = 1 / 16 := by rw [hc3]; norm_num
  have h27 : (c ^ 2) ^ 3 = 1 / 27 := by rw [hc2]; norm_num
  have hpow : (c ^ 3) ^ 2 = (c ^ 2) ^ 3 := by ring
  linarith

/-! ### Nodal accuracy: second-order interior vs. first-order boundary rates -/

private lemma abs_sub_taylor_one_right {a b M₂ : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivWithinAt φ (φ' x) (Set.Icc a b) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt φ' (φ'' x) (Set.Icc a b) x)
    (hbound : ∀ x ∈ Set.Icc a b, |φ'' x| ≤ M₂)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) (hlt : x₀ < u) :
    |φ u - φ x₀ - φ' x₀ * (u - x₀)| ≤ (M₂ / 2) * (u - x₀) ^ 2 := by
  set f : ℝ → ℝ := fun t ↦ φ t - φ x₀ - φ' x₀ * (t - x₀)
  have hf_cont : ContinuousOn f (Set.Icc x₀ u) := by
    have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx ↦ (hφ x hx).continuousWithinAt
    exact ((hφ_cont.mono (Set.Icc_subset_Icc hx₀.1 hu.2)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_cont : ContinuousOn (fun t ↦ (t - x₀) ^ 2) (Set.Icc x₀ u) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo x₀ u, HasDerivAt f (φ' t - φ' x₀) t := fun t ht ↦ by
    have hdφ := (hφ t ⟨hx₀.1.trans ht.1.le, ht.2.le.trans hu.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hx₀.1 ht.1) (lt_of_lt_of_le ht.2 hu.2))
    have hdlin : HasDerivAt (fun s ↦ φ' x₀ * (s - x₀)) (φ' x₀ * (1 - 0)) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t x₀)).const_mul (φ' x₀)
    rw [sub_zero, mul_one] at hdlin
    exact (hdφ.sub_const (φ x₀)).sub hdlin
  have hg_deriv : ∀ t ∈ Set.Ioo x₀ u, HasDerivAt (fun s ↦ (s - x₀) ^ 2) (2 * (t - x₀)) t :=
    fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const x₀
      have hmul := hd1.mul hd1
      have hsq : ((fun s : ℝ ↦ s - x₀) * fun s ↦ s - x₀) = fun s ↦ (s - x₀) ^ 2 :=
        funext fun s ↦ (sq (s - x₀)).symm
      rw [hsq] at hmul
      convert hmul using 1; ring
  obtain ⟨c, hc, hratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope f (fun t ↦ φ' t - φ' x₀) hlt hf_cont hf_deriv
      (fun s ↦ (s - x₀) ^ 2) (fun t ↦ 2 * (t - x₀)) hg_cont hg_deriv
  have hc_ab : c ∈ Set.Icc a b := ⟨hx₀.1.trans hc.1.le, hc.2.le.trans hu.2⟩
  have hlip : |φ' c - φ' x₀| ≤ M₂ * |c - x₀| := by
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ'
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbound x hx) (convex_Icc a b) hx₀ hc_ab
  have hfx₀ : f x₀ = 0 := by simp [f]
  rw [hfx₀, sub_zero, sub_self, zero_pow two_ne_zero, sub_zero] at hratio
  have hpos : 0 < c - x₀ := sub_pos.mpr hc.1
  rw [abs_of_pos hpos] at hlip
  have habs_eq : |f u| * (2 * (c - x₀)) = (u - x₀) ^ 2 * |φ' c - φ' x₀| := by
    have h := congrArg abs hratio.symm
    simp only [abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_pos hpos,
      abs_of_pos (sq_pos_of_pos (sub_pos.mpr hlt))] at h
    exact h
  have hle : |f u| * (2 * (c - x₀)) ≤ ((M₂ / 2) * (u - x₀) ^ 2) * (2 * (c - x₀)) :=
    calc |f u| * (2 * (c - x₀))
      _ = (u - x₀) ^ 2 * |φ' c - φ' x₀| := habs_eq
      _ ≤ (u - x₀) ^ 2 * (M₂ * (c - x₀)) := mul_le_mul_of_nonneg_left hlip (sq_nonneg _)
      _ = ((M₂ / 2) * (u - x₀) ^ 2) * (2 * (c - x₀)) := by ring
  exact le_of_mul_le_mul_right hle (mul_pos zero_lt_two hpos)

private lemma abs_sub_taylor_one_le {a b M₂ : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivWithinAt φ (φ' x) (Set.Icc a b) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt φ' (φ'' x) (Set.Icc a b) x)
    (hbound : ∀ x ∈ Set.Icc a b, |φ'' x| ≤ M₂)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) :
    |φ u - φ x₀ - φ' x₀ * (u - x₀)| ≤ (M₂ / 2) * (u - x₀) ^ 2 := by
  rcases lt_trichotomy x₀ u with hlt | rfl | hgt
  · exact abs_sub_taylor_one_right hφ hφ' hbound hx₀ hu hlt
  · simp
  · have hmap : Set.MapsTo Neg.neg (Set.Icc (-b) (-a)) (Set.Icc a b) :=
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hψ : ∀ x ∈ Set.Icc (-b) (-a),
        HasDerivWithinAt (fun t ↦ φ (-t)) (-φ' (-x)) (Set.Icc (-b) (-a)) x := fun x hx ↦ by
      have hd : HasDerivWithinAt (fun t ↦ φ (-t)) (φ' (-x) * -1) (Set.Icc (-b) (-a)) x :=
        HasDerivWithinAt.comp x (hφ (-x) (hmap hx)) (hasDerivAt_id' x).neg.hasDerivWithinAt hmap
      convert hd using 1; ring
    have hψ' : ∀ x ∈ Set.Icc (-b) (-a),
        HasDerivWithinAt (fun t ↦ -φ' (-t)) (φ'' (-x)) (Set.Icc (-b) (-a)) x := fun x hx ↦ by
      have hd : HasDerivWithinAt (fun t ↦ φ' (-t)) (φ'' (-x) * -1) (Set.Icc (-b) (-a)) x :=
        HasDerivWithinAt.comp x (hφ' (-x) (hmap hx)) (hasDerivAt_id' x).neg.hasDerivWithinAt hmap
      convert hd.neg using 1; ring
    have h := abs_sub_taylor_one_right hψ hψ' (fun x hx ↦ hbound (-x) (hmap hx))
      ⟨neg_le_neg hx₀.2, neg_le_neg hx₀.1⟩ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
      (neg_lt_neg hgt)
    simpa only [neg_neg, show -φ' x₀ * (-u - -x₀) = φ' x₀ * (u - x₀) by ring,
      show (-u - -x₀) ^ 2 = (u - x₀) ^ 2 by ring] using h

private lemma integral_sub_node_mul_basis_interior_eq_zero {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (i : Fin m)
    (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in a₁..a₂, (u - P.nodes i) * P.basis i u = 0 := by
  let ipred : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let isucc : Fin m := ⟨(i : ℕ) + 1, hi1⟩
  have hlin : IntervalIntegrable (fun u ↦ u - P.nodes i) MeasureTheory.volume a₁ a₂ :=
    (Continuous.intervalIntegrable (by fun_prop) a₁ a₂)
  rw [integral_mul_basis_interior P.toFuzzyPartition hlin i hi0 hi1]
  have hac : P.nodes ipred ≤ P.nodes i :=
    (P.nodes_le_iff _ _).mpr (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) - 1 ≤ (i : ℕ); omega))
  have hcb : P.nodes i ≤ P.nodes isucc :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hcont : ContinuousOn (fun u ↦ (u - P.nodes i) * P.basis i u) (Set.Icc a₁ a₂) :=
    (continuousOn_id.sub continuousOn_const).mul (P.continuousOn_basis i)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Set.Icc_subset_Icc (P.nodes_mem_Icc ipred).1
      (P.nodes_mem_Icc i).2)).intervalIntegrable_of_Icc hac)
    ((hcont.mono (Set.Icc_subset_Icc (P.nodes_mem_Icc i).1
      (P.nodes_mem_Icc isucc).2)).intervalIntegrable_of_Icc hcb)]
  set ψ : ℝ → ℝ := fun u ↦ (u - P.nodes i) * P.basis i u
  have hcongr : Set.EqOn ψ (fun u ↦ -ψ (2 * P.nodes i - u))
      (Set.uIcc (P.nodes i) (P.nodes isucc)) := fun u hu ↦ by
    rw [Set.uIcc_of_le hcb] at hu
    have hsymm := P.symm_interior i hi0 hi1 (u - P.nodes i)
      ⟨by linarith [hu.1], by linarith [hu.2, P.nodes_succ i hi1, P.step_def]⟩
    rw [show P.nodes i - (u - P.nodes i) = 2 * P.nodes i - u by ring,
      show P.nodes i + (u - P.nodes i) = u by ring] at hsymm
    dsimp only [ψ]; rw [← hsymm]; ring
  have hright : ∫ u in (P.nodes i)..(P.nodes isucc), ψ u =
      -∫ u in (P.nodes ipred)..(P.nodes i), ψ u := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (f := ψ) (2 * P.nodes i),
      show 2 * P.nodes i - P.nodes isucc = P.nodes ipred by
        dsimp only [isucc, ipred]; rw [P.nodes_succ i hi1, P.nodes_pred i hi0]; ring,
      show 2 * P.nodes i - P.nodes i = P.nodes i by ring]
  change (∫ u in (P.nodes ipred)..(P.nodes i), ψ u) +
    (∫ u in (P.nodes i)..(P.nodes isucc), ψ u) = 0
  linarith

private lemma grDist_grFTransformComp_second_order_core {a₁ a₂ M₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (j : Fin m)
    (hderiv₂ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' φ'' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (φ' (P.nodes j) = 0 ∨ (0 < (j : ℕ) ∧ (j : ℕ) + 1 < m)) ∧
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt φ' (φ'' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ'' u| ≤ M₂)) :
    (grFTransformComp P.toFuzzyPartition g j).grDist (g (P.nodes j)) ≤
      (M₂ / 2) * P.step ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hM₂ : 0 ≤ M₂ := by
    obtain ⟨_, φ'', _, _, _, hb⟩ := hderiv₂ 0 h0_mem 0 h0_mem
    exact le_trans (abs_nonneg _) (hb a₁ ⟨le_rfl, P.hab.le⟩)
  refine FuzzyNumber.grDist_le_of_forall_hmf (by positivity) fun α hα μ hμ ↦ ?_
  obtain ⟨φ', φ'', hφ, hlin_zero, hφ', hbound⟩ := hderiv₂ α hα μ hμ
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) j hα μ]
  have hφ_cont := continuousOn_hmf_of_grContinuousOn hg hα hμ
  set R : ℝ → ℝ := fun u ↦
    (g u).hmf α μ - (g (P.nodes j)).hmf α μ - φ' (P.nodes j) * (u - P.nodes j)
  have hR_cont : ContinuousOn R (Set.Icc a₁ a₂) :=
    (hφ_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hvan : ∫ u in a₁..a₂, ((g u).hmf α μ - (g (P.nodes j)).hmf α μ - R u) * P.basis j u = 0 := by
    have hpt : (fun u ↦ ((g u).hmf α μ - (g (P.nodes j)).hmf α μ - R u) * P.basis j u) =
        fun u ↦ φ' (P.nodes j) * ((u - P.nodes j) * P.basis j u) := by
      ext u; dsimp only [R]; ring
    rw [hpt, intervalIntegral.integral_const_mul]
    rcases hlin_zero with hz | ⟨hj0, hj1⟩
    · rw [hz, zero_mul]
    · rw [integral_sub_node_mul_basis_interior_eq_zero P j hj0 hj1, mul_zero]
  refine abs_fTransformComp_sub_le_of_local P hφ_cont hR_cont j hvan fun u hu huj ↦ ?_
  have htaylor := abs_sub_taylor_one_le hφ hφ' hbound (P.nodes_mem_Icc j) hu
  have hsq : (u - P.nodes j) ^ 2 ≤ P.step ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos P.step_pos])
  exact le_trans htaylor (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Second-order $O(h^2)$ nodal accuracy at every interior node (`0 < i` and `i + 1 < m`): if
for each `(α, μ) ∈ [0, 1]²` the HMF `u ↦ (g u).hmf α μ` is twice differentiable on `[a₁, a₂]`
with second derivative bounded in magnitude by `M₂`, then
`(grFTransformComp P g i).grDist (g (P.nodes i)) ≤ (M₂ / 2) * P.step ^ 2`. -/
theorem grDist_grFTransformComp_node_interior_le {a₁ a₂ M₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₂ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' φ'' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt φ' (φ'' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ'' u| ≤ M₂))
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    (grFTransformComp P.toFuzzyPartition g i).grDist (g (P.nodes i)) ≤
      (M₂ / 2) * P.step ^ 2 :=
  grDist_grFTransformComp_second_order_core P hg i fun α hα μ hμ ↦ by
    obtain ⟨φ', φ'', h1, h2, h3⟩ := hderiv₂ α hα μ hμ
    exact ⟨φ', φ'', h1, Or.inr ⟨hi0, hi1⟩, h2, h3⟩

private lemma grDist_grFTransformComp_boundary_first_order {a₁ a₂ M₁ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₁ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ' u| ≤ M₁))
    (j : Fin m) :
    (grFTransformComp P.toFuzzyPartition g j).grDist (g (P.nodes j)) ≤ M₁ * P.step := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hM₁ : 0 ≤ M₁ := by
    obtain ⟨φ', _, hb⟩ := hderiv₁ 0 h0_mem 0 h0_mem
    exact le_trans (abs_nonneg _) (hb a₁ ⟨le_rfl, P.hab.le⟩)
  refine FuzzyNumber.grDist_le_of_forall_hmf (mul_nonneg hM₁ P.step_pos.le) fun α hα μ hμ ↦ ?_
  obtain ⟨φ', hφ, hbound⟩ := hderiv₁ α hα μ hμ
  rw [grFTransformComp_hmf P.toFuzzyPartition (hg.grIntegrableOn P.hab.le) j hα μ]
  have hφ_cont := continuousOn_hmf_of_grContinuousOn hg hα hμ
  refine abs_fTransformComp_sub_le_of_local (R := fun u ↦ (g u).hmf α μ - (g (P.nodes j)).hmf α μ)
    P hφ_cont (hφ_cont.sub continuousOn_const) j (by simp) fun u hu huj ↦ ?_
  have hlip : |(g u).hmf α μ - (g (P.nodes j)).hmf α μ| ≤ M₁ * |u - P.nodes j| := by
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbound x hx)
        (convex_Icc a₁ a₂) (P.nodes_mem_Icc j) hu
  exact le_trans hlip (mul_le_mul_of_nonneg_left huj hM₁)

/-- First-order $O(h)$ accuracy at the left boundary node `a₁`: if each HMF has first derivative
bounded in magnitude by `M₁` on `[a₁, a₂]`, then
`(grFTransformComp P g 0).grDist (g a₁) ≤ M₁ * P.step`. -/
theorem grDist_grFTransformComp_node_zero_le {a₁ a₂ M₁ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₁ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ' u| ≤ M₁)) :
    (grFTransformComp P.toFuzzyPartition g ⟨0, by have := P.hm; omega⟩).grDist (g a₁) ≤
      M₁ * P.step := by
  simpa [P.nodes_zero] using
    grDist_grFTransformComp_boundary_first_order P hg hderiv₁ ⟨0, by have := P.hm; omega⟩

/-- First-order $O(h)$ accuracy at the right boundary node `a₂`: if each HMF has first derivative
bounded in magnitude by `M₁` on `[a₁, a₂]`, then
`(grFTransformComp P g (m - 1)).grDist (g a₂) ≤ M₁ * P.step`. -/
theorem grDist_grFTransformComp_node_last_le {a₁ a₂ M₁ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₁ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ' u| ≤ M₁)) :
    (grFTransformComp P.toFuzzyPartition g ⟨m - 1, by have := P.hm; omega⟩).grDist (g a₂) ≤
      M₁ * P.step := by
  simpa [P.nodes_last] using
    grDist_grFTransformComp_boundary_first_order P hg hderiv₁ ⟨m - 1, by have := P.hm; omega⟩

/-- Second-order $O(h^2)$ accuracy at the left boundary node `a₁` when the boundary HMF
derivative vanishes at `a₁`. -/
theorem grDist_grFTransformComp_node_zero_le_of_deriv_zero {a₁ a₂ M₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₂ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' φ'' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      φ' a₁ = 0 ∧
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt φ' (φ'' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ'' u| ≤ M₂)) :
    (grFTransformComp P.toFuzzyPartition g ⟨0, by have := P.hm; omega⟩).grDist (g a₁) ≤
      (M₂ / 2) * P.step ^ 2 := by
  have hj := grDist_grFTransformComp_second_order_core P hg ⟨0, by have := P.hm; omega⟩
    fun α hα μ hμ ↦ by
      obtain ⟨φ', φ'', h1, h0, h2, h3⟩ := hderiv₂ α hα μ hμ
      exact ⟨φ', φ'', h1, Or.inl (by rwa [P.nodes_zero]), h2, h3⟩
  simpa [P.nodes_zero] using hj

/-- Second-order $O(h^2)$ accuracy at the right boundary node `a₂` when the boundary HMF
derivative vanishes at `a₂`. -/
theorem grDist_grFTransformComp_node_last_le_of_deriv_zero {a₁ a₂ M₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hderiv₂ : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' φ'' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      φ' a₂ = 0 ∧
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt φ' (φ'' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ'' u| ≤ M₂)) :
    (grFTransformComp P.toFuzzyPartition g ⟨m - 1, by have := P.hm; omega⟩).grDist (g a₂) ≤
      (M₂ / 2) * P.step ^ 2 := by
  have hj := grDist_grFTransformComp_second_order_core P hg ⟨m - 1, by have := P.hm; omega⟩
    fun α hα μ hμ ↦ by
      obtain ⟨φ', φ'', h1, h0, h2, h3⟩ := hderiv₂ α hα μ hμ
      exact ⟨φ', φ'', h1, Or.inl (by rwa [P.nodes_last]), h2, h3⟩
  simpa [P.nodes_last] using hj

private lemma exists_hmf_bound_of_grContinuousOn {a₁ a₂ : ℝ} {f : ℝ → FuzzyNumber}
    (hf : GrContinuousOn f (Set.Icc a₁ a₂)) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ Set.Icc a₁ a₂, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      |(f u).hmf α μ| ≤ M := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set b : ℝ → ℝ := fun u ↦ |(f u).lower 0| + |(f u).upper 0|
  have hb_cont : ContinuousOn b (Set.Icc a₁ a₂) :=
    (continuousOn_lower_of_grContinuousOn hf h0).abs.add
      (continuousOn_upper_of_grContinuousOn hf h0).abs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hb_cont).bddAbove
  refine ⟨max 0 M₀, le_max_left 0 M₀, fun u hu α _ μ hμ ↦ ?_⟩
  exact ((f u).abs_hmf_le α hμ).trans
    ((hM₀ (Set.mem_image_of_mem b hu)).trans (le_max_right 0 M₀))

/-- Proposition 3.5 (`\label{grp5}`, `abb.tex:248-266`, repaired interior $O(h^2)$ nodal accuracy):
for any `g` granular continuous on `[a₁, a₂]` and twice granular-continuously differentiable
within `[a₁, a₂]`, there exists `C ≥ 0` such that across all uniform fuzzy partitions `P` of
`[a₁, a₂]` and all interior nodes `i` (`0 < i` and `i + 1 < m`),
`(grFTransformComp P.toFuzzyPartition g i).grDist (g (P.nodes i)) ≤ C * P.step ^ 2`. -/
theorem grDist_grFTransformComp_node_interior_O_step_sq {a₁ a₂ : ℝ} {g g' g'' : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hg₁ : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt g (g' u) (Set.Icc a₁ a₂) u)
    (hg₂ : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt g' (g'' u) (Set.Icc a₁ a₂) u)
    (hg₂_cont : GrContinuousOn g'' (Set.Icc a₁ a₂)) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (P : UniformFuzzyPartition a₁ a₂ m) (i : Fin m),
      0 < (i : ℕ) → (i : ℕ) + 1 < m →
      (grFTransformComp P.toFuzzyPartition g i).grDist (g (P.nodes i)) ≤ C * P.step ^ 2 := by
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_hmf_bound_of_grContinuousOn hg₂_cont
  refine ⟨M₂ / 2, by positivity, fun _ P i hi0 hi1 ↦
    grDist_grFTransformComp_node_interior_le P hg (fun α hα μ hμ ↦ ?_) i hi0 hi1⟩
  exact ⟨fun u ↦ (g' u).hmf α μ, fun u ↦ (g'' u).hmf α μ,
    fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₁ u hu) hα hμ,
    fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₂ u hu) hα hμ,
    fun u hu ↦ hb₂ u hu α hα μ hμ⟩

/-- Granular $C^1$ boundary $O(h)$ nodal accuracy (`\label{grp5}`, `abb.tex:248-266`): for any `g`
granular continuous on `[a₁, a₂]` with granular-continuous first derivative `g'` within `[a₁, a₂]`,
there exists `C ≥ 0` bounding both boundary errors by `C * P.step` across all uniform partitions. -/
theorem grDist_grFTransformComp_node_boundary_O_step {a₁ a₂ : ℝ} {g g' : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hg₁ : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt g (g' u) (Set.Icc a₁ a₂) u)
    (hg₁_cont : GrContinuousOn g' (Set.Icc a₁ a₂)) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (P : UniformFuzzyPartition a₁ a₂ m),
      (grFTransformComp P.toFuzzyPartition g ⟨0, by have := P.hm; omega⟩).grDist (g a₁) ≤
        C * P.step ∧
      (grFTransformComp P.toFuzzyPartition g ⟨m - 1, by have := P.hm; omega⟩).grDist (g a₂) ≤
        C * P.step := by
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_hmf_bound_of_grContinuousOn hg₁_cont
  have hbd : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∃ φ' : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ a₂, HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (φ' u) (Set.Icc a₁ a₂) u) ∧
      (∀ u ∈ Set.Icc a₁ a₂, |φ' u| ≤ M₁) := fun α hα μ hμ ↦
    ⟨fun u ↦ (g' u).hmf α μ,
      fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₁ u hu) hα hμ,
      fun u hu ↦ hb₁ u hu α hα μ hμ⟩
  exact ⟨M₁, hM₁, fun _ P ↦ ⟨grDist_grFTransformComp_node_zero_le P hg hbd,
    grDist_grFTransformComp_node_last_le P hg hbd⟩⟩

/-- Granular $C^2$ boundary $O(h^2)$ nodal accuracy under vanishing granular boundary derivative
(`g' a₁ = 0` or `g' a₂ = 0`, `abb.tex:248-266`). -/
theorem grDist_grFTransformComp_node_boundary_O_step_sq_of_grDeriv_zero {a₁ a₂ : ℝ}
    {g g' g'' : ℝ → FuzzyNumber} (hg : GrContinuousOn g (Set.Icc a₁ a₂))
    (hg₁ : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt g (g' u) (Set.Icc a₁ a₂) u)
    (hg₂ : ∀ u ∈ Set.Icc a₁ a₂, HasGrDerivWithinAt g' (g'' u) (Set.Icc a₁ a₂) u)
    (hg₂_cont : GrContinuousOn g'' (Set.Icc a₁ a₂)) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) (P : UniformFuzzyPartition a₁ a₂ m),
      (g' a₁ = 0 →
        (grFTransformComp P.toFuzzyPartition g ⟨0, by have := P.hm; omega⟩).grDist (g a₁) ≤
          C * P.step ^ 2) ∧
      (g' a₂ = 0 →
        (grFTransformComp P.toFuzzyPartition g ⟨m - 1, by have := P.hm; omega⟩).grDist (g a₂) ≤
          C * P.step ^ 2) := by
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_hmf_bound_of_grContinuousOn hg₂_cont
  refine ⟨M₂ / 2, by positivity, fun _ P ↦ ⟨fun hza₁ ↦ ?_, fun hza₂ ↦ ?_⟩⟩
  · refine grDist_grFTransformComp_node_zero_le_of_deriv_zero P hg fun α hα μ hμ ↦
      ⟨fun u ↦ (g' u).hmf α μ, fun u ↦ (g'' u).hmf α μ,
        fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₁ u hu) hα hμ,
        by dsimp only; rw [hza₁, FuzzyNumber.hmf_zero],
        fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₂ u hu) hα hμ,
        fun u hu ↦ hb₂ u hu α hα μ hμ⟩
  · refine grDist_grFTransformComp_node_last_le_of_deriv_zero P hg fun α hα μ hμ ↦
      ⟨fun u ↦ (g' u).hmf α μ, fun u ↦ (g'' u).hmf α μ,
        fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₁ u hu) hα hμ,
        by dsimp only; rw [hza₂, FuzzyNumber.hmf_zero],
        fun u hu ↦ hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hg₂ u hu) hα hμ,
        fun u hu ↦ hb₂ u hu α hα μ hμ⟩

/-- Counterexample refuting $O(h^2)$ accuracy at the left boundary node `0`: for the smooth linear
fuzzy function `g(u) = ofReal u` on `[0, 1]` and the $m$-node triangular uniform partition `P m`,
the exact boundary error is `P.step / 3` for every `m ≥ 3`, so no constant `C` can satisfy
`(grFTransformComp (P m) g 0).grDist (g 0) ≤ C * (P m).step ^ 2` for all `m ≥ 3`. -/
theorem erratum_prop3_5_boundary_not_O_h_sq :
    let g : ℝ → FuzzyNumber := fun u ↦ FuzzyNumber.ofReal u
    (∀ (m : ℕ) (hm : 3 ≤ m),
      let P := triangularUniformPartition 0 1 zero_lt_one m (by omega)
      (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩).grDist (g 0) = P.step / 3) ∧
    ¬ ∃ C : ℝ, ∀ (m : ℕ) (hm : 3 ≤ m),
      let P := triangularUniformPartition 0 1 zero_lt_one m (by omega)
      (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩).grDist (g 0) ≤ C * P.step ^ 2 := by
  intro g
  have hexact : ∀ (m : ℕ) (hm : 3 ≤ m),
      let P := triangularUniformPartition 0 1 zero_lt_one m (by omega)
      (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩).grDist (g 0) = P.step / 3 := by
    intro m hm P
    have hh : 0 < P.step := P.step_pos
    have hstep : P.step = 1 / (m - 1 : ℝ) := by rw [triangularUniformPartition_step]; ring
    have hh_le_one : P.step ≤ 1 := by
      rw [hstep, div_le_iff₀ (by linarith [show (3 : ℝ) ≤ (m : ℝ) from Nat.ofNat_le_cast.mpr hm])]
      linarith [show (3 : ℝ) ≤ (m : ℝ) from Nat.ofNat_le_cast.mpr hm]
    have hid_int : IntervalIntegrable (fun u : ℝ ↦ u) MeasureTheory.volume 0 1 :=
      continuous_id'.intervalIntegrable 0 1
    dsimp only [g]
    rw [grFTransformComp_ofReal P.toFuzzyPartition hid_int ⟨0, by omega⟩,
      FuzzyNumber.grDist_ofReal, sub_zero, P.fTransformComp_zero_eq hm,
      integral_mul_basis_zero P.toFuzzyPartition hid_int]
    have hn1 : P.nodes ⟨1, P.hm⟩ = P.step := by
      rw [triangularUniformPartition_nodes, triangularUniformPartition_step]; simp
    rw [P.nodes_zero, hn1]
    have hint : ∫ u in (0 : ℝ)..P.step, u * P.basis ⟨0, by omega⟩ u = P.step ^ 2 / 6 := by
      have hcongr : Set.EqOn (fun u ↦ u * P.basis ⟨0, by omega⟩ u)
          (fun u : ℝ ↦ 0 + 1 * u + (-P.step⁻¹) * u ^ 2 + 0 * u ^ 3)
          (Set.uIcc 0 P.step) := fun u hu ↦ by
        rw [Set.uIcc_of_le hh.le] at hu; dsimp only [P]
        rw [triangularUniformPartition_basis_of_mem zero_lt_one (by omega) ⟨0, by omega⟩
          ⟨hu.1, hu.2.trans hh_le_one⟩]
        have harg : (u - (0 + ((⟨0, by omega⟩ : Fin m) : ℝ) *
            ((1 - 0) / (m - 1 : ℝ)))) / ((1 - 0) / (m - 1 : ℝ)) = u / P.step := by
          rw [hstep]; simp [div_eq_mul_inv]
        have habs : |u / P.step| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg hu.1 hh.le), div_le_iff₀ hh, one_mul]; exact hu.2
        rw [harg, hat1D_eq_one_sub_abs_of_abs_le_one habs,
          abs_of_nonneg (div_nonneg hu.1 hh.le), div_eq_mul_inv]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic]
      field_simp [hh.ne']; ring
    rw [hint, show (2 / P.step) * (P.step ^ 2 / 6) = P.step / 3 by field_simp [hh.ne']; ring,
      abs_of_pos (by positivity)]
  refine ⟨hexact, ?_⟩
  rintro ⟨C, hC⟩
  let m : ℕ := Nat.ceil (3 * max C 0) + 4
  have hm3 : 3 ≤ m := by omega
  let P := triangularUniformPartition 0 1 zero_lt_one m (by omega)
  have hle : (grFTransformComp P.toFuzzyPartition g ⟨0, by omega⟩).grDist (g 0) ≤
      C * P.step ^ 2 := hC m hm3
  rw [hexact m hm3] at hle
  have hh : 0 < P.step := P.step_pos
  have h1 : 1 / 3 ≤ C * P.step :=
    le_of_mul_le_mul_right (show (1 / 3 : ℝ) * P.step ≤ (C * P.step) * P.step by linarith) hh
  have hstep : P.step = 1 / (m - 1 : ℝ) := by rw [triangularUniformPartition_step]; ring
  have hm_gt : 3 * max C 0 < (m - 1 : ℝ) := by
    have hceil : 3 * max C 0 ≤ (Nat.ceil (3 * max C 0) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (3 * max C 0) : ℝ) + 4 := by
      dsimp only [m]; push_cast; ring
    linarith
  have hm_pos : 0 < (m - 1 : ℝ) := by linarith [le_max_right C 0]
  have h3 : 1 / 3 ≤ max C 0 / (m - 1 : ℝ) :=
    h1.trans
      (by rw [hstep, mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left C 0) hm_pos.le)
  rw [le_div_iff₀ hm_pos] at h3
  linarith

end Papers.arxiv_2211_09700
