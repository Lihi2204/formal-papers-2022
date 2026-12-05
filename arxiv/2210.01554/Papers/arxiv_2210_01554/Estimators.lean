module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v1),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Basic
public import Papers.arxiv_2210_01554.Stratification
public import Papers.arxiv_2210_01554.FiniteDiffMultivar

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Higher-Order Stratified Control-Variate Estimators and Cell Residual Bounds

Higher-order control-variate stratified estimators (`estMain`, `estTilde`) and uniform
$O(\|f\|_r k^{-r})$ cell residual bounds (`lemma:main`) for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v1`),
under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

section CellHelpers

theorem measurableSet_localCube (s k : ℕ) : MeasurableSet (localCube s k) := by
  rw [localCube_def, cubeCell_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma mem_unitCube_of_sum_sub {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {u : Fin s → ℝ} (hu : u ∈ localCube s k) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) : c + sgn • u ∈ QMC.unitCube s := by
  refine cubeCell_subset_unitCube hk hc (mem_cubeCell_iff.mpr fun i ↦ ?_)
  have hui := (mem_localCube_iff.mp hu) i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hsgn with rfl | rfl <;> exact ⟨by linarith [hui.1, hui.2], by linarith [hui.1, hui.2]⟩

theorem add_mem_unitCube_of_mem_localCube {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {u : Fin s → ℝ} (hu : u ∈ localCube s k) :
    c + u ∈ QMC.unitCube s := by simpa using mem_unitCube_of_sum_sub hk hc hu 1 (Or.inl rfl)

theorem sub_mem_unitCube_of_mem_localCube {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {u : Fin s → ℝ} (hu : u ∈ localCube s k) :
    c - u ∈ QMC.unitCube s := by
  simpa [sub_eq_add_neg] using mem_unitCube_of_sum_sub hk hc hu (-1) (Or.inr rfl)

private lemma measurePreserving_neg_cellUniformMeasure (s k : ℕ) (hk : 0 < k) :
    MeasurePreserving (Neg.neg : (Fin s → ℝ) → (Fin s → ℝ))
      (cellUniformMeasure s k) (cellUniformMeasure s k) := by
  refine ⟨measurable_neg, ?_⟩; rw [cellUniformMeasure_eq_smul_restrict hk]; ext S hS
  rw [Measure.map_apply measurable_neg hS, smul_apply, smul_apply, Measure.restrict_apply hS,
    Measure.restrict_apply (measurable_neg hS)]; congr 1
  have hpre : (Neg.neg : (Fin s → ℝ) → (Fin s → ℝ)) ⁻¹' S ∩ localCube s k =
      (Neg.neg : (Fin s → ℝ) → (Fin s → ℝ)) ⁻¹' (S ∩ localCube s k) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_localCube_iff, Pi.neg_apply]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
      ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hneg_vol : Measure.map (Neg.neg : (Fin s → ℝ) → (Fin s → ℝ)) volume = volume := by
    symm; refine (MeasureTheory.volume_pi (ι := Fin s) (α := fun _ ↦ ℝ)).trans
      (Measure.pi_eq fun A hA ↦ ?_)
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hA),
      show (Neg.neg : (Fin s → ℝ) → (Fin s → ℝ)) ⁻¹' Set.pi Set.univ A =
        Set.pi Set.univ fun i ↦ ((-1 : ℝ) * ·) ⁻¹' A i by ext u; simp,
      MeasureTheory.volume_pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]; simp
  rw [hpre, ← Measure.map_apply measurable_neg (hS.inter (measurableSet_localCube s k)), hneg_vol]

theorem integrable_add_cellUniformMeasure {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    Integrable (fun u ↦ f (c + u)) (cellUniformMeasure s k) := by
  have hcell : Integrable f (volume.restrict (cubeCell k c)) :=
    hf.mono_set (cubeCell_subset_unitCube hk hc)
  have hpre : (fun u : Fin s → ℝ ↦ c + u) ⁻¹' cubeCell k c = localCube s k := by
    ext u; simp only [mem_preimage, mem_cubeCell_iff, mem_localCube_iff, Pi.add_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hmap : Measure.map (fun u : Fin s → ℝ ↦ c + u) (volume.restrict (localCube s k)) =
      volume.restrict (cubeCell k c) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_add c) (by
      rw [cubeCell_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      MeasureTheory.map_add_left_eq_self]
  rw [← hmap] at hcell; rw [cellUniformMeasure_eq_smul_restrict hk]
  exact (hcell.comp_measurable (measurable_const_add c)).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_and_integral_sub_cellUniformMeasure {s k : ℕ} (hk : 0 < k)
    {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    Integrable (fun u ↦ f (c - u)) (cellUniformMeasure s k) ∧
      (∫ u, f (c - u) ∂cellUniformMeasure s k) = (k : ℝ) ^ s * ∫ x in cubeCell k c, f x := by
  have hmp := measurePreserving_neg_cellUniformMeasure s k hk
  have h1 := integrable_add_cellUniformMeasure hk hc hf
  have hcomp : (fun u : Fin s → ℝ ↦ f (c + -u)) = fun u ↦ f (c - u) :=
    funext fun u ↦ by simp [sub_eq_add_neg]
  refine ⟨by rw [← hcomp]; exact (hmp.map_eq ▸ h1).comp_measurable measurable_neg, ?_⟩
  have hmap := integral_map measurable_neg.aemeasurable (by rw [hmp.map_eq]; exact h1.1)
  rw [hmp.map_eq] at hmap; rw [← hcomp, ← hmap, integral_add_cellUniformMeasure hk c
    (hf.mono_set (cubeCell_subset_unitCube hk hc)).aestronglyMeasurable]

theorem integrable_symCell_cellUniformMeasure {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    Integrable (symCell f c) (cellUniformMeasure s k) := by
  rw [funext (symCell_apply f c)]; exact ((integrable_add_cellUniformMeasure hk hc hf).add
    (integrable_and_integral_sub_cellUniformMeasure hk hc hf).1).div_const 2

theorem integral_symCell_cellUniformMeasure {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ u, symCell f c u ∂cellUniformMeasure s k) = (k : ℝ) ^ s * ∫ x in cubeCell k c, f x := by
  have hsub := integrable_and_integral_sub_cellUniformMeasure hk hc hf; simp only [symCell_apply,
    integral_div]; rw [integral_add (integrable_add_cellUniformMeasure hk hc hf) hsub.1,
    integral_add_cellUniformMeasure hk c
      (hf.mono_set (cubeCell_subset_unitCube hk hc)).aestronglyMeasurable, hsub.2]; ring

theorem integrable_eval_stratMeasure {s m k : ℕ} (hk : 0 < k) (c : gridFinset s m k)
    {g : (Fin s → ℝ) → ℝ} (hg : Integrable g (cellUniformMeasure s k)) :
    Integrable (fun η : StratSample s m k ↦ g (η c)) (stratMeasure s m k) :=
  (measurePreserving_eval_stratMeasure hk c).integrable_comp_of_integrable hg

theorem integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (t : Finset ι) (F : ι → Ω → ℝ) (hF : ∀ i ∈ t, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ t, F i x) μ ∧
      (∫ x, ∑ i ∈ t, F i x ∂μ) = ∑ i ∈ t, ∫ x, F i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t' ha ih =>
    have ha_int := hF a (Finset.mem_insert_self a t')
    rcases ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) with ⟨hsum_int, hsum_eq⟩
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hsum_int, by rw [integral_add ha_int hsum_int, hsum_eq]⟩

theorem integral_stratAvg {s k : ℕ} (hk : 0 < k) (g : (Fin s → ℝ) → (Fin s → ℝ) → ℝ)
    (hg : ∀ c ∈ gridFinset s 0 k, Integrable (g c) (cellUniformMeasure s k)) :
    (∫ η, ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, g c.1 (η c) ∂stratMeasure s 0 k) =
      ((k : ℝ) ^ s)⁻¹ * ∑ c ∈ gridFinset s 0 k, ∫ u, g c u ∂cellUniformMeasure s k := by
  rw [integral_const_mul, (integrable_and_integral_sum_finset _ _ _ fun c _ ↦
    integrable_eval_stratMeasure hk c (hg c.1 c.2)).2, ← Finset.sum_coe_sort (gridFinset s 0 k)]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦
    integral_eval_stratMeasure hk c (hg c.1 c.2).aestronglyMeasurable

theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (t : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i ∈ t, Continuous (F i)) : Continuous fun x ↦ ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t' ha ih => simp_rw [Finset.sum_insert ha]; exact (hF a
      (Finset.mem_insert_self a t')).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem abs_monomial_le_norm_pow {s : ℕ} (u : Fin s → ℝ) (α : MultiIndex s) :
    |MultiIndex.monomial u α| ≤ ‖u‖ ^ MultiIndex.degree α := by
  rw [MultiIndex.monomial_def, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
    (by rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def])
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm u i) (α i)

theorem norm_le_of_mem_localCube {s k : ℕ} (hk : 0 < k) {u : Fin s → ℝ}
    (hu : u ∈ localCube s k) : ‖u‖ ≤ (2 * (k : ℝ))⁻¹ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; rw [Real.norm_eq_abs, abs_le]
  simpa [one_div] using (mem_localCube_iff.mp hu) i

theorem integrable_monomial_cellUniformMeasure {s k : ℕ} (hk : 0 < k) (α : MultiIndex s) :
    Integrable (fun u : Fin s → ℝ ↦ MultiIndex.monomial u α) (cellUniformMeasure s k) := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  refine Integrable.of_bound ((MultiIndex.contDiff_monomial (𝕜 := ℝ) (n := (0 : ℕ))
    α).continuous.aestronglyMeasurable) (((2 * (k : ℝ))⁻¹) ^ MultiIndex.degree α) ?_
  filter_upwards [ae_mem_localCube_cellUniformMeasure hk] with u hu; rw [Real.norm_eq_abs]
  exact (abs_monomial_le_norm_pow u α).trans
    (pow_le_pow_left₀ (norm_nonneg u) (norm_le_of_mem_localCube hk hu) _)

end CellHelpers

/-! ### Cell Taylor Polynomials and Remainder Bounds (`paper.tex:606-613`) -/
section TaylorPolynomials

private lemma integrable_sum_monomials {s k : ℕ} (hk : 0 < k) (L : Finset ℕ) (m : ℕ)
    (coeff : MultiIndex s → ℝ) :
    Integrable (fun u : Fin s → ℝ ↦ ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag Finset.univ (m * l),
      coeff α * MultiIndex.monomial u α) (cellUniformMeasure s k) :=
  (integrable_and_integral_sum_finset _ _ _ fun _ _ ↦ (integrable_and_integral_sum_finset _ _ _
    fun α _ ↦ (integrable_monomial_cellUniformMeasure hk α).const_mul _).1).1

/-- Full $(r - 1)$-degree Taylor polynomial of $u \mapsto f(c + u)$ around $u = 0$. -/
def cellTaylorPoly {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  ∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
    (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α

@[simp, grind =] theorem cellTaylorPoly_apply {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : cellTaylorPoly r f c u = ∑ l ∈ Finset.range r,
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial u α := by rw [cellTaylorPoly]

/-- Even-order $(r - 1)$-degree Taylor polynomial $p_{c,r-1}(u)$ of $g_c(u)$ at $0$
(`paper.tex:606-608`). -/
def symCellTaylorPoly {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  ∑ l ∈ Finset.range ((r - 1) / 2 + 1),
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
      (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α

@[simp, grind =] theorem symCellTaylorPoly_apply {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : symCellTaylorPoly r f c u = ∑ l ∈ Finset.range ((r - 1) / 2 + 1),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
        (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial u α := by rw [symCellTaylorPoly]

/-- Multinomial reciprocal factorial sum $\sum_{|\alpha| = r} (\alpha!)^{-1}$
(`paper.tex:611`). -/
def taylorFactorialSum (s r : ℕ) : ℝ :=
  ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r, ((MultiIndex.factorial α : ℝ))⁻¹

theorem taylorFactorialSum_def (s r : ℕ) : taylorFactorialSum s r =
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      ((MultiIndex.factorial α : ℝ))⁻¹ := by rw [taylorFactorialSum]

theorem taylorFactorialSum_nonneg (s r : ℕ) : 0 ≤ taylorFactorialSum s r :=
  Finset.sum_nonneg fun α _ ↦ inv_nonneg.mpr (MultiIndex.cast_factorial_pos α).le

theorem abs_sub_cellTaylorPoly_le {s r : ℕ} (hr : 1 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {c u : Fin s → ℝ}
    (hc : c ∈ QMC.unitCube s) (hcu : c + u ∈ QMC.unitCube s) :
    |f (c + u) - cellTaylorPoly r f c u| ≤ taylorFactorialSum s r * crNorm r f * ‖u‖ ^ r := by
  obtain ⟨τ, hτ, hlag⟩ := taylor_cube hr hf hc hcu; rw [add_sub_cancel_left] at hlag
  have hpoly : (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
      MultiIndex.monomial u α * (partialDerivCube α f c / (MultiIndex.factorial α : ℝ))) =
      cellTaylorPoly r f c u := by
    rw [cellTaylorPoly_apply]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ by ring
  rw [hpoly] at hlag; rw [sub_eq_iff_eq_add'.mpr hlag]
  have hseg : c + τ • u ∈ QMC.unitCube s := by
    rw [show c + τ • u = (1 - τ) • c + τ • (c + u) by ext i; simp; ring]
    exact convex_unitCube hc hcu (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun α ↦
    ((MultiIndex.factorial α : ℝ))⁻¹ * (crNorm r f * ‖u‖ ^ r)) fun α hα ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, ← taylorFactorialSum_def]; ring))
  have hdeg : MultiIndex.degree α = r := by
    rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1
  rw [abs_mul, abs_div, abs_of_pos (a := (MultiIndex.factorial α : ℝ))
    (MultiIndex.cast_factorial_pos α), div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_partialDerivCube_le_crNorm hf hdeg hseg)
    (hdeg ▸ abs_monomial_le_norm_pow u α) (abs_nonneg _) (crNorm_nonneg r f))
    (inv_nonneg.mpr (MultiIndex.cast_factorial_pos (α : MultiIndex s)).le)

private lemma symCellTaylorPoly_eq_avg {s r : ℕ} (hr : 1 ≤ r) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) :
    symCellTaylorPoly r f c u = (cellTaylorPoly r f c u + cellTaylorPoly r f c (-u)) / 2 := by
  rw [symCellTaylorPoly_apply, cellTaylorPoly_apply, cellTaylorPoly_apply,
    ← Finset.sum_add_distrib, Finset.sum_div]
  have hsmul : (-u : Fin s → ℝ) = (-1 : ℝ) • u := by ext i; simp
  have hterm : ∀ l ∈ Finset.range r, ((∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s))
      l, (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α) +
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l, (partialDerivCube α f c /
      (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial (-u) α) / 2 = if Even l then
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α
      else 0 := fun l _ ↦ by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; by_cases hl : Even l
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg : MultiIndex.degree α = l := by
        rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1
      rw [hsmul, MultiIndex.monomial_smul, hdeg, hl.neg_one_pow, one_mul]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]; refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hdeg : MultiIndex.degree α = l := by
        rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1
      rw [hsmul, MultiIndex.monomial_smul, hdeg, (Nat.not_even_iff_odd.mp hl).neg_one_pow,
        neg_one_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]; refine Finset.sum_bij (fun m _ ↦ 2 * m)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hm; omega), even_two_mul m⟩) (fun _ _ _ _ h ↦ by omega)
    (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_filter.mp hl with ⟨hl_lt, m, rfl⟩
  exact ⟨m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hl_lt; omega), by omega⟩

/-- Pointwise Taylor remainder bound $|g_c(u) - p_{c,r-1}(u)| \le C \|f\|_r \|u\|^r$ for
$c \in \mathfrak{C}_k$ and $u \in [-1/(2k), 1/(2k)]^s$ (`paper.tex:611-613`). -/
theorem abs_symCell_sub_symCellTaylorPoly_le {s r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {c u : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) (hu : u ∈ localCube s k) :
    |symCell f c u - symCellTaylorPoly r f c u| ≤
      taylorFactorialSum s r * crNorm r f * ‖u‖ ^ r := by
  have hc_cube := mem_unitCube_of_mem_gridFinset hk hc
  have h1 := abs_sub_cellTaylorPoly_le hr hf hc_cube (add_mem_unitCube_of_mem_localCube hk hc hu)
  have h2 := abs_sub_cellTaylorPoly_le hr hf hc_cube
    (by rw [← sub_eq_add_neg]; exact sub_mem_unitCube_of_mem_localCube hk hc hu)
  simp only [norm_neg, ← sub_eq_add_neg] at h2
  rw [show symCell f c u - symCellTaylorPoly r f c u =
      ((f (c + u) - cellTaylorPoly r f c u) + (f (c - u) - cellTaylorPoly r f c (-u))) / 2 by
    rw [symCell_apply, symCellTaylorPoly_eq_avg hr]; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (f (c + u) - cellTaylorPoly r f c u)
    (f (c - u) - cellTaylorPoly r f c (-u))]

theorem integrable_symCellTaylorPoly_cellUniformMeasure {s : ℕ} (r k : ℕ) (hk : 0 < k)
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    Integrable (symCellTaylorPoly r f c) (cellUniformMeasure s k) := by
  rw [funext (symCellTaylorPoly_apply r f c)]
  exact integrable_sum_monomials hk (Finset.range ((r - 1) / 2 + 1)) 2
    fun α ↦ partialDerivCube α f c / (MultiIndex.factorial α : ℝ)
end TaylorPolynomials

/-! ### Proposed Estimators `estMain` and `estTilde` (`paper.tex:790-909`) -/
section ProposedEstimators

/-- Proposed higher-order antithetic control-variate stratified estimator
$\widehat{\mathcal{I}}_{r,k}(f)$ (`eq:estimator`, `paper.tex:793-800`). -/
def estMain {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, (symCell f c.1 (η c) - ∑ l ∈ Finset.Icc 1
    ((r - 1) / 2), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
      (numDerivCube r k f c.1 α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j)))

@[simp, grind =] theorem estMain_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) : estMain r k f η = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k,
      (symCell f c.1 (η c) - ∑ l ∈ Finset.Icc 1 ((r - 1) / 2), ∑ α ∈ Finset.piAntidiag
        (Finset.univ : Finset (Fin s)) (2 * l), (numDerivCube r k f c.1 α /
          (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial (η c) α -
            ∏ j : Fin s, momentD k (α j))) := by rw [estMain]

/-- Alternative non-antithetic higher-order control-variate stratified estimator
$\widetilde{\mathcal{I}}_{r,k}(f)$ (`eq:estimator_tilde`, `paper.tex:870-876`). -/
def estTilde {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, (f (c.1 + η c) - ∑ l ∈ Finset.Icc 1 (r - 1),
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l, (numDerivCube r k f c.1 α /
      (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial (η c) α -
        ∏ j : Fin s, momentD k (α j)))

@[simp, grind =] theorem estTilde_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) : estTilde r k f η = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k,
      (f (c.1 + η c) - ∑ l ∈ Finset.Icc 1 (r - 1), ∑ α ∈ Finset.piAntidiag
        (Finset.univ : Finset (Fin s)) l, (numDerivCube r k f c.1 α /
          (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial (η c) α -
            ∏ j : Fin s, momentD k (α j))) := by rw [estTilde]

theorem estTilde_one_eq_haberI {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estTilde 1 k f η = haberI k f η := by simp [estTilde_apply, haberI_apply]
theorem estMain_one_eq_haberII {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMain 1 k f η = haberII k f η := by simp [estMain_apply, haberII_apply]
theorem estMain_two_eq_haberII {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMain 2 k f η = haberII k f η := by simp [estMain_apply, haberII_apply]
end ProposedEstimators

/-! ### Centred Cell Residuals and Lemma 3 (`paper.tex:916-938`, `2077-2143`) -/
section CellResidualsAndLemmaMain
/-- Uncentred cell summand $\bar{h}_{k,c}(u)$ of `estMain` (`paper.tex:794-798`). -/
def mainBarCell {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  symCell f c u - ∑ l ∈ Finset.Icc 1 ((r - 1) / 2), ∑ α ∈ Finset.piAntidiag
    (Finset.univ : Finset (Fin s)) (2 * l), (numDerivCube r k f c α /
      (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j))
/-- Uncentred cell summand $\bar{h}_{k,c}(u)$ of `estTilde` (`paper.tex:2087-2090`). -/
def tildeBarCell {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  f (c + u) - ∑ l ∈ Finset.Icc 1 (r - 1), ∑ α ∈ Finset.piAntidiag
    (Finset.univ : Finset (Fin s)) l, (numDerivCube r k f c α /
      (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j))
@[simp, grind =] theorem mainBarCell_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : mainBarCell r k f c u = symCell f c u - ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l), (numDerivCube r k f c α /
        (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial u α -
          ∏ j : Fin s, momentD k (α j)) := by rw [mainBarCell]
@[simp, grind =] theorem tildeBarCell_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : tildeBarCell r k f c u = f (c + u) - ∑ l ∈ Finset.Icc 1 (r - 1),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l, (numDerivCube r k f c α /
        (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial u α -
          ∏ j : Fin s, momentD k (α j)) := by rw [tildeBarCell]
/-- Centred cell residual $h_{k,c}(u) := \bar{h}_{k,c}(u) - \mathbb{E}[\bar{h}_{k,c}(U_c)]$
for `estMain` (`lemma:main`, `paper.tex:918-923`, `2085`). -/
def mainCellResidual {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  mainBarCell r k f c u - ∫ v, mainBarCell r k f c v ∂cellUniformMeasure s k
/-- Centred cell residual $h_{k,c}(u) := \bar{h}_{k,c}(u) - \mathbb{E}[\bar{h}_{k,c}(U_c)]$
for `estTilde` (`lemma:main`, `paper.tex:934`, `2085`). -/
def tildeCellResidual {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  tildeBarCell r k f c u - ∫ v, tildeBarCell r k f c v ∂cellUniformMeasure s k
@[simp, grind =] theorem mainCellResidual_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : mainCellResidual r k f c u = mainBarCell r k f c u -
      ∫ v, mainBarCell r k f c v ∂cellUniformMeasure s k := by rw [mainCellResidual]
@[simp, grind =] theorem tildeCellResidual_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : tildeCellResidual r k f c u = tildeBarCell r k f c u -
      ∫ v, tildeBarCell r k f c v ∂cellUniformMeasure s k := by rw [tildeCellResidual]

private def mainIdxSet (s r : ℕ) : Finset (MultiIndex s) :=
  (Finset.Icc 1 ((r - 1) / 2)).biUnion fun l ↦ Finset.piAntidiag Finset.univ (2 * l)

private def tildeIdxSet (s r : ℕ) : Finset (MultiIndex s) :=
  (Finset.Icc 1 (r - 1)).biUnion fun l ↦ Finset.piAntidiag Finset.univ l

private lemma sum_idxSet_biUnion {s : ℕ} (L : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (G : MultiIndex s → ℝ) : ∑ α ∈ L.biUnion (fun l ↦ Finset.piAntidiag Finset.univ (m * l)),
      G α = ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l), G α := by
  rw [Finset.sum_biUnion]; intro l₁ _ l₂ _ hne; exact Finset.disjoint_left.mpr fun α h₁ h₂ ↦
    hne (Nat.mul_left_cancel hm ((Finset.mem_piAntidiag.mp h₁).1.symm.trans
      (Finset.mem_piAntidiag.mp h₂).1))

private def genBarCell {s : ℕ} (base : (Fin s → ℝ) → ℝ) (S : Finset (MultiIndex s))
    (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  base u - ∑ α ∈ S, (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
    (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j))

private lemma mainBarCell_eq_gen {s r k : ℕ} (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    mainBarCell r k f c = genBarCell (symCell f c) (mainIdxSet s r) r k f c :=
  funext fun u ↦ by simp only [mainBarCell_apply, genBarCell, mainIdxSet,
    sum_idxSet_biUnion _ 2 two_pos]

private lemma tildeBarCell_eq_gen {s r k : ℕ} (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    tildeBarCell r k f c = genBarCell (fun u ↦ f (c + u)) (tildeIdxSet s r) r k f c := by
  funext u; simp only [tildeBarCell_apply, genBarCell, tildeIdxSet]
  rw [show (Finset.Icc 1 (r - 1)).biUnion (fun l ↦ Finset.piAntidiag Finset.univ l) =
    (Finset.Icc 1 (r - 1)).biUnion (fun l ↦ Finset.piAntidiag Finset.univ (1 * l)) by
      simp [one_mul], sum_idxSet_biUnion _ 1 one_pos]; simp [one_mul]

private lemma centredMonomial_props {s k : ℕ} (hk : 0 < k) (α : MultiIndex s) :
    Integrable (fun u : Fin s → ℝ ↦ MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j))
      (cellUniformMeasure s k) ∧ (∫ u : Fin s → ℝ, (MultiIndex.monomial u α -
        ∏ j : Fin s, momentD k (α j)) ∂cellUniformMeasure s k) = 0 := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  exact ⟨(integrable_monomial_cellUniformMeasure hk α).sub (integrable_const _), by
    rw [integral_sub (integrable_monomial_cellUniformMeasure hk α) (integrable_const _),
      integral_monomial_cellUniformMeasure hk α]; simp⟩

private lemma genBarCell_integral {s r k : ℕ} (hk : 0 < k) {base : (Fin s → ℝ) → ℝ}
    (hbase : Integrable base (cellUniformMeasure s k)) (S : Finset (MultiIndex s))
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    Integrable (genBarCell base S r k f c) (cellUniformMeasure s k) ∧
      (∫ u, genBarCell base S r k f c u ∂cellUniformMeasure s k) =
        ∫ u, base u ∂cellUniformMeasure s k := by
  have hcv := integrable_and_integral_sum_finset (cellUniformMeasure s k) S
    (fun α u ↦ (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
      (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j)))
    fun α _ ↦ (centredMonomial_props hk α).1.const_mul _
  exact ⟨hbase.sub hcv.1, by change (∫ u, (base u - _) ∂cellUniformMeasure s k) = _; rw
    [integral_sub hbase hcv.1, hcv.2, Finset.sum_eq_zero fun α _ ↦ by
      rw [integral_const_mul, (centredMonomial_props hk α).2, mul_zero], sub_zero]⟩

private lemma continuousOn_genRes {s r k : ℕ} {base : (Fin s → ℝ) → ℝ}
    (hbase : ContinuousOn base (localCube s k)) (S : Finset (MultiIndex s))
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) : ContinuousOn (fun u ↦ genBarCell base S r k f c u -
      ∫ v, genBarCell base S r k f c v ∂cellUniformMeasure s k) (localCube s k) :=
  (hbase.sub (continuous_sum_finset _ _ fun α _ ↦ continuous_const.mul
    ((MultiIndex.contDiff_monomial (𝕜 := ℝ) (n := (0 : ℕ)) α).continuous.sub
      continuous_const)).continuousOn).sub continuousOn_const

private lemma integral_genRes_eq_zero {s r k : ℕ} (hk : 0 < k) {base : (Fin s → ℝ) → ℝ}
    (hbase : Integrable base (cellUniformMeasure s k)) (S : Finset (MultiIndex s))
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    (∫ u, (genBarCell base S r k f c u - ∫ v, genBarCell base S r k f c v
      ∂cellUniformMeasure s k) ∂cellUniformMeasure s k) = 0 := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  rw [integral_sub (genBarCell_integral hk hbase S f c).1 (integrable_const _)]; simp

theorem continuousOn_mainCellResidual {s r k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) :
    ContinuousOn (mainCellResidual r k f c) (localCube s k) := by
  have hsym : ContinuousOn (symCell f c) (localCube s k) := by
    rw [funext (symCell_apply f c)]; exact ((hf.comp (continuous_const.add
      continuous_id).continuousOn fun _ hu ↦ add_mem_unitCube_of_mem_localCube hk hc hu).add
      (hf.comp (continuous_const.sub continuous_id).continuousOn fun _ hu ↦
        sub_mem_unitCube_of_mem_localCube hk hc hu)).div_const 2
  simp_rw [funext (mainCellResidual_apply r k f c), mainBarCell_eq_gen]
  exact continuousOn_genRes hsym _ f c

theorem continuousOn_tildeCellResidual {s r k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) :
    ContinuousOn (tildeCellResidual r k f c) (localCube s k) := by
  simp_rw [funext (tildeCellResidual_apply r k f c), tildeBarCell_eq_gen]
  exact continuousOn_genRes (hf.comp (continuous_const.add continuous_id).continuousOn
    fun _ hu ↦ add_mem_unitCube_of_mem_localCube hk hc hu) _ f c

theorem integral_mainCellResidual_eq_zero {s r k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ u, mainCellResidual r k f c u ∂cellUniformMeasure s k) = 0 := by
  simp_rw [mainCellResidual_apply, mainBarCell_eq_gen]
  exact integral_genRes_eq_zero hk (integrable_symCell_cellUniformMeasure hk hc hf) _ f c

theorem integral_tildeCellResidual_eq_zero {s r k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ u, tildeCellResidual r k f c u ∂cellUniformMeasure s k) = 0 := by
  simp_rw [tildeCellResidual_apply, tildeBarCell_eq_gen]
  exact integral_genRes_eq_zero hk (integrable_add_cellUniformMeasure hk hc hf) _ f c

private lemma est_sub_cubeIntegral_eq_sum_gen {s k : ℕ} (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s))
    (barCell : (Fin s → ℝ) → (Fin s → ℝ) → ℝ) (hbar_eq : ∀ c ∈ gridFinset s 0 k,
      (∫ v, barCell c v ∂cellUniformMeasure s k) = (k : ℝ) ^ s * ∫ x in cubeCell k c, f x)
    (η : StratSample s 0 k) :
    ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, barCell c.1 (η c) - cubeIntegral f =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k,
        (barCell c.1 (η c) - ∫ v, barCell c.1 v ∂cellUniformMeasure s k) := by
  have hk_ne : (k : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hk.ne')
  rw [← sum_setIntegral_cubeCell_eq_cubeIntegral hk hf, ← Finset.sum_coe_sort (gridFinset s 0 k)]
  have hcell : ∀ c : gridFinset s 0 k, ∫ x in cubeCell k c.1, f x = ((k : ℝ) ^ s)⁻¹ *
      ∫ v, barCell c.1 v ∂cellUniformMeasure s k :=
    fun c ↦ by rw [hbar_eq c.1 c.2, inv_mul_cancel_left₀ hk_ne]
  simp_rw [hcell, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]

/-- Residual decomposition $\widehat{\mathcal{I}}_{r,k}(f) - \mathcal{I}(f) =
k^{-s} \sum_{c \in \mathfrak{C}_k} h_{k,c}(U_c)$ (Lemma 3, `paper.tex:921-923`, `2095`). -/
theorem estMain_sub_cubeIntegral_eq_sum {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) (η : StratSample s 0 k) :
    estMain r k f η - cubeIntegral f =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, mainCellResidual r k f c.1 (η c) := by
  simpa [estMain_apply, mainCellResidual_apply, mainBarCell_apply] using
    est_sub_cubeIntegral_eq_sum_gen hk hf (mainBarCell r k f) (fun c hc ↦ by
      rw [mainBarCell_eq_gen, (genBarCell_integral hk (integrable_symCell_cellUniformMeasure hk hc
        hf) _ f c).2, integral_symCell_cellUniformMeasure hk hc hf]) η

/-- Residual decomposition $\widetilde{\mathcal{I}}_{r,k}(f) - \mathcal{I}(f) =
k^{-s} \sum_{c \in \mathfrak{C}_k} h_{k,c}(U_c)$ (Lemma 3, `paper.tex:934`, `2095`). -/
theorem estTilde_sub_cubeIntegral_eq_sum {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) (η : StratSample s 0 k) :
    estTilde r k f η - cubeIntegral f =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, tildeCellResidual r k f c.1 (η c) := by
  simpa [estTilde_apply, tildeCellResidual_apply, tildeBarCell_apply] using
    est_sub_cubeIntegral_eq_sum_gen hk hf (tildeBarCell r k f) (fun c hc ↦ by
      rw [tildeBarCell_eq_gen, (genBarCell_integral hk (integrable_add_cellUniformMeasure hk hc
        hf) _ f c).2, integral_add_cellUniformMeasure hk c
        (hf.mono_set (cubeCell_subset_unitCube hk hc)).aestronglyMeasurable]) η

private def derivErrBound (r d s : ℕ) : ℝ :=
  if hr : 2 ≤ r then (abs_numDerivCube_sub_partialDerivCube_le hr).choose d s else 0

private def genConst (s r : ℕ) (S : Finset (MultiIndex s)) : ℝ :=
  2 * (∑ α ∈ S, derivErrBound r (MultiIndex.degree α) s * ((MultiIndex.factorial α : ℝ))⁻¹) +
    2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r)

/-- Uniform cell-residual constant $\widehat{C}_{s,r}$ for `estMain` (`paper.tex:930`). -/
def mainConst (s r : ℕ) : ℝ := genConst s r (mainIdxSet s r)

/-- Uniform cell-residual constant $\widetilde{C}_{s,r}$ for `estTilde` (`paper.tex:934`). -/
def tildeConst (s r : ℕ) : ℝ := genConst s r (tildeIdxSet s r)

@[simp, grind =] theorem mainConst_two (s : ℕ) :
    mainConst s 2 = 2 * ((2 : ℝ)⁻¹ ^ 2 * taylorFactorialSum s 2) := by
  simp [mainConst, genConst, mainIdxSet]

@[simp, grind =] theorem tildeConst_one (s : ℕ) :
    tildeConst s 1 = 2 * ((2 : ℝ)⁻¹ * taylorFactorialSum s 1) := by
  simp [tildeConst, genConst, tildeIdxSet]

private lemma genConst_nonneg (s r : ℕ) (S : Finset (MultiIndex s)) : 0 ≤ genConst s r S :=
  add_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun α _ ↦ mul_nonneg (by
    rw [derivErrBound]; split_ifs with hr
    exacts [(abs_numDerivCube_sub_partialDerivCube_le hr).choose_spec.1 _ _, le_rfl])
    (inv_nonneg.mpr (MultiIndex.cast_factorial_pos α).le)))
    (mul_nonneg two_pos.le (mul_nonneg (by positivity) (taylorFactorialSum_nonneg s r)))

theorem mainConst_nonneg (s r : ℕ) : 0 ≤ mainConst s r := genConst_nonneg s r (mainIdxSet s r)
theorem tildeConst_nonneg (s r : ℕ) : 0 ≤ tildeConst s r := genConst_nonneg s r (tildeIdxSet s r)

private lemma abs_centredMonomial_le_two_inv_pow {s k : ℕ} (hk : 1 ≤ k) {u : Fin s → ℝ}
    (hu : u ∈ localCube s k) (α : MultiIndex s) :
    |MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j)| ≤
      2 * ((k : ℝ) ^ MultiIndex.degree α)⁻¹ := by
  have hk_pos : 0 < k := by omega
  have hu_le : |MultiIndex.monomial u α| ≤ ((k : ℝ) ^ MultiIndex.degree α)⁻¹ :=
    (abs_monomial_le_norm_pow u α).trans (((pow_le_pow_left₀ (norm_nonneg u)
      (norm_le_of_mem_localCube hk_pos hu) _).trans (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (Nat.cast_pos.mpr hk_pos) (by linarith)) _)).trans_eq (inv_pow (k : ℝ) _))
  have hmom_nn : 0 ≤ ∏ j : Fin s, momentD k (α j) :=
    Finset.prod_nonneg fun j _ ↦ momentD_nonneg k (α j)
  have hmom_le : ∏ j : Fin s, momentD k (α j) ≤ ((k : ℝ) ^ MultiIndex.degree α)⁻¹ :=
    (Finset.prod_le_prod₀ (fun j _ ↦ momentD_nonneg k (α j)) fun j _ ↦ momentD_le_inv_pow hk
      (α j)).trans_eq (by simp_rw [← inv_pow]; rw [Finset.prod_pow_eq_pow_sum,
        ← MultiIndex.degree_def, inv_pow])
  linarith [abs_sub (MultiIndex.monomial u α) (∏ j : Fin s, momentD k (α j)),
    abs_of_nonneg hmom_nn]

private lemma abs_genCellResidual_le {s r k : ℕ} (hrk : r ≤ k) (hk_pos : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {c u : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) (hu : u ∈ localCube s k) {base rem : (Fin s → ℝ) → ℝ}
    (S : Finset (MultiIndex s)) (hS : ∀ α ∈ S, 1 ≤ MultiIndex.degree α ∧ MultiIndex.degree α < r)
    (hrem_int : Integrable rem (cellUniformMeasure s k)) (hdecomp : ∀ v : Fin s → ℝ, base v =
      f c + (∑ α ∈ S, (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) *
        MultiIndex.monomial v α) + rem v)
    (hrem_le : ∀ v ∈ localCube s k, |rem v| ≤ taylorFactorialSum s r * crNorm r f * ‖v‖ ^ r) :
    |genBarCell base S r k f c u - ∫ v, genBarCell base S r k f c v ∂cellUniformMeasure s k| ≤
      genConst s r S * crNorm r f * ((k : ℝ) ^ r)⁻¹ := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk_pos
  let constTerm : ℝ := f c + ∑ α ∈ S,
    (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * (∏ j : Fin s, momentD k (α j))
  let errFn (v : Fin s → ℝ) : ℝ := ∑ α ∈ S,
    ((partialDerivCube α f c - numDerivCube r k f c α) / (MultiIndex.factorial α : ℝ)) *
      (MultiIndex.monomial v α - ∏ j : Fin s, momentD k (α j))
  have hbar_eq : ∀ v, genBarCell base S r k f c v = constTerm + errFn v + rem v := fun v ↦ by
    dsimp only [genBarCell, constTerm, errFn]; rw [hdecomp v]
    have hcomb : (∑ α ∈ S, (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial v α) - (∑ α ∈ S, (numDerivCube r k f c α /
          (MultiIndex.factorial α : ℝ)) * (MultiIndex.monomial v α -
          ∏ j : Fin s, momentD k (α j))) = (∑ α ∈ S, (partialDerivCube α f c /
          (MultiIndex.factorial α : ℝ)) * (∏ j : Fin s, momentD k (α j))) + ∑ α ∈ S,
          ((partialDerivCube α f c - numDerivCube r k f c α) / (MultiIndex.factorial α : ℝ)) *
            (MultiIndex.monomial v α - ∏ j : Fin s, momentD k (α j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hcomb]
  have herr := integrable_and_integral_sum_finset (cellUniformMeasure s k) S (fun α v ↦
    ((partialDerivCube α f c - numDerivCube r k f c α) / (MultiIndex.factorial α : ℝ)) *
      (MultiIndex.monomial v α - ∏ j : Fin s, momentD k (α j)))
    fun α _ ↦ (centredMonomial_props hk_pos α).1.const_mul _
  have herr_zero : (∫ v, errFn v ∂cellUniformMeasure s k) = 0 := by
    rw [herr.2]; exact Finset.sum_eq_zero fun α _ ↦ by
      rw [integral_const_mul, (centredMonomial_props hk_pos α).2, mul_zero]
  have hres_eq : genBarCell base S r k f c u - (∫ v, genBarCell base S r k f c v
      ∂cellUniformMeasure s k) = errFn u + (rem u - ∫ v, rem v ∂cellUniformMeasure s k) := by
    have h1 := integral_add (f := fun v ↦ constTerm + errFn v)
      ((integrable_const constTerm).add herr.1) hrem_int
    rw [funext hbar_eq, h1, integral_add (integrable_const constTerm) herr.1, herr_zero]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]; ring
  set C₂ := (2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r; set N_val := crNorm r f * ((k : ℝ) ^ r)⁻¹
  have hrem_bdd : ∀ v ∈ localCube s k, |rem v| ≤ C₂ * N_val := fun v hv ↦ by
    have h2 : ‖v‖ ^ r ≤ (2 : ℝ)⁻¹ ^ r * ((k : ℝ) ^ r)⁻¹ :=
      (pow_le_pow_left₀ (norm_nonneg v) (norm_le_of_mem_localCube hk_pos hv) r).trans_eq
        (by rw [mul_inv, mul_pow, inv_pow (k : ℝ) r])
    exact (hrem_le v hv).trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg
      (taylorFactorialSum_nonneg s r) (crNorm_nonneg r f))).trans_eq (by
      dsimp only [C₂, N_val]; ring))
  have hrem_int_le : |∫ v, rem v ∂cellUniformMeasure s k| ≤ C₂ * N_val :=
    abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      abs_nonneg _) (integrable_const (C₂ * N_val)) (by
        filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with v hv
        exact hrem_bdd v hv)).trans_eq (by simp))
  set C₁ := ∑ α ∈ S, derivErrBound r (MultiIndex.degree α) s * ((MultiIndex.factorial α : ℝ))⁻¹
  have herr_bdd : |errFn u| ≤ 2 * C₁ * N_val := by
    dsimp only [errFn, C₁, N_val]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun α ↦
      derivErrBound r (MultiIndex.degree α) s * ((MultiIndex.factorial α : ℝ))⁻¹ *
        (2 * (crNorm r f * ((k : ℝ) ^ r)⁻¹))) fun α hα ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul]; ring))
    have hd_lt := (hS α hα).2; have hr2 : 2 ≤ r := by have := (hS α hα).1; omega
    have hspec := (abs_numDerivCube_sub_partialDerivCube_le hr2).choose_spec
    have hd_err : |partialDerivCube α f c - numDerivCube r k f c α| ≤
        derivErrBound r (MultiIndex.degree α) s * crNorm r f *
          ((k : ℝ) ^ (r - MultiIndex.degree α))⁻¹ := by
      rw [abs_sub_comm, derivErrBound, dite_eq_left hr2]; exact hspec.2 hrk hc hd_lt hf
    have hpow : ((k : ℝ) ^ (r - MultiIndex.degree α))⁻¹ * ((k : ℝ) ^ MultiIndex.degree α)⁻¹ =
        ((k : ℝ) ^ r)⁻¹ := by
      rw [← mul_inv, ← pow_add, show r - MultiIndex.degree α + MultiIndex.degree α = r by omega]
    have hprod_err : |partialDerivCube α f c - numDerivCube r k f c α| *
          |MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j)| ≤
        derivErrBound r (MultiIndex.degree α) s * (2 * crNorm r f * ((k : ℝ) ^ r)⁻¹) := by
      have hd_nn : 0 ≤ derivErrBound r (MultiIndex.degree α) s := by
        rw [derivErrBound, dite_eq_left hr2]; exact hspec.1 _ _
      refine (mul_le_mul hd_err (abs_centredMonomial_le_two_inv_pow hk_pos hu α) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hd_nn (crNorm_nonneg r f)) (by positivity))).trans_eq ?_
      calc _ = derivErrBound r (MultiIndex.degree α) s * (2 * crNorm r f * (((k : ℝ) ^
          (r - MultiIndex.degree α))⁻¹ * ((k : ℝ) ^ MultiIndex.degree α)⁻¹)) := by ring
        _ = _ := by rw [hpow]
    rw [abs_mul, abs_div, abs_of_pos (a := (MultiIndex.factorial α : ℝ))
      (MultiIndex.cast_factorial_pos α), div_eq_inv_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod_err (inv_nonneg.mpr
      (MultiIndex.cast_factorial_pos (α : MultiIndex s)).le)).trans_eq (by ring)
  rw [hres_eq, show genConst s r S * crNorm r f * ((k : ℝ) ^ r)⁻¹ = (2 * C₁ + 2 * C₂) * N_val by
    dsimp only [genConst, C₁, C₂, N_val]; ring]
  linarith [abs_add_le (errFn u) (rem u - ∫ v, rem v ∂cellUniformMeasure s k),
    abs_sub (rem u) (∫ v, rem v ∂cellUniformMeasure s k), hrem_bdd u hu]

private lemma cellPoly_split_zero {s : ℕ} (m : ℕ) (L : Finset ℕ) (f : (Fin s → ℝ) → ℝ)
    (c v : Fin s → ℝ) (hm0 : 0 ∉ L) :
    (∑ l ∈ insert 0 L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
      (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial v α) =
    f c + ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
      (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial v α := by
  rw [Finset.sum_insert hm0]; simp [Finset.piAntidiag_zero]

/-- **Lemma 3 (`lemma:main`) for `estMain`** (`paper.tex:916-933`, `2077-2143`): uniformly over
$k \ge r$, $c \in \mathfrak{C}_k$, and $u \in [-1/(2k), 1/(2k)]^s$,
$|h_{k,c}(u)| \le \widehat{C}_{s,r} \|f\|_r k^{-r}$. -/
theorem abs_mainCellResidual_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {c u : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) (hu : u ∈ localCube s k) :
    |mainCellResidual r k f c u| ≤ mainConst s r * crNorm r f * ((k : ℝ) ^ r)⁻¹ := by
  have hk_pos : 0 < k := by omega
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  rw [mainCellResidual_apply, mainBarCell_eq_gen, mainConst]
  refine abs_genCellResidual_le hrk hk_pos hf hc hu (mainIdxSet s r) (fun α hα ↦ ?_)
    ((integrable_symCell_cellUniformMeasure hk_pos hc hf_int).sub
      (integrable_symCellTaylorPoly_cellUniformMeasure r k hk_pos f c)) (fun v ↦ ?_)
    fun _ hv ↦ abs_symCell_sub_symCellTaylorPoly_le hr hk_pos hf hc hv
  · rcases Finset.mem_biUnion.mp hα with ⟨l, hl, hαl⟩; have := Finset.mem_Icc.mp hl
    have : MultiIndex.degree α = 2 * l := by
      rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hαl).1
    exact ⟨by omega, by omega⟩
  · rw [mainIdxSet, sum_idxSet_biUnion _ 2 two_pos]
    have hp := cellPoly_split_zero 2 (Finset.Icc 1 ((r - 1) / 2)) f c v (by simp)
    rw [show insert 0 (Finset.Icc 1 ((r - 1) / 2)) = Finset.range ((r - 1) / 2 + 1) by
      ext l; simp; omega, ← symCellTaylorPoly_apply] at hp
    simp only [Pi.sub_apply]; rw [← hp, add_sub_cancel]

/-- **Lemma 3 (`lemma:main`) for `estTilde`** (`paper.tex:934`, `2077-2143`): uniformly over
$k \ge r$, $c \in \mathfrak{C}_k$, and $u \in [-1/(2k), 1/(2k)]^s$,
$|h_{k,c}(u)| \le \widetilde{C}_{s,r} \|f\|_r k^{-r}$. -/
theorem abs_tildeCellResidual_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {c u : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) (hu : u ∈ localCube s k) :
    |tildeCellResidual r k f c u| ≤ tildeConst s r * crNorm r f * ((k : ℝ) ^ r)⁻¹ := by
  have hk_pos : 0 < k := by omega
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  have hpoly_int : Integrable (cellTaylorPoly r f c) (cellUniformMeasure s k) := by
    rw [funext (cellTaylorPoly_apply r f c)]
    simpa [one_mul] using integrable_sum_monomials hk_pos (Finset.range r) 1
      fun α ↦ partialDerivCube α f c / (MultiIndex.factorial α : ℝ)
  rw [tildeCellResidual_apply, tildeBarCell_eq_gen, tildeConst]
  refine abs_genCellResidual_le hrk hk_pos hf hc hu (tildeIdxSet s r) (fun α hα ↦ ?_)
    ((integrable_add_cellUniformMeasure hk_pos hc hf_int).sub hpoly_int) (fun v ↦ ?_)
    fun _ hv ↦ abs_sub_cellTaylorPoly_le hr hf (mem_unitCube_of_mem_gridFinset hk_pos hc)
      (add_mem_unitCube_of_mem_localCube hk_pos hc hv)
  · rcases Finset.mem_biUnion.mp hα with ⟨l, hl, hαl⟩; have := Finset.mem_Icc.mp hl
    have : MultiIndex.degree α = l := by
      rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hαl).1
    exact ⟨by omega, by omega⟩
  · rw [tildeIdxSet, show (Finset.Icc 1 (r - 1)).biUnion (fun l ↦ Finset.piAntidiag Finset.univ
        l) = (Finset.Icc 1 (r - 1)).biUnion (fun l ↦ Finset.piAntidiag Finset.univ (1 * l)) by
        simp [one_mul], sum_idxSet_biUnion _ 1 one_pos]; simp only [one_mul]
    have hp : cellTaylorPoly r f c v = f c + ∑ l ∈ Finset.Icc 1 (r - 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l, (partialDerivCube α f c /
          (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial v α := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
      simpa [one_mul, show insert 0 (Finset.Icc 1 m) = Finset.range (m + 1) by
        ext l; simp; omega, ← cellTaylorPoly_apply] using
        cellPoly_split_zero 1 (Finset.Icc 1 m) f c v (by simp)
    simp only [Pi.sub_apply]; rw [← hp, add_sub_cancel]

end CellResidualsAndLemmaMain
end Papers.arxiv_2210_01554
