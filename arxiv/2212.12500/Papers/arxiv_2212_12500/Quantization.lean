module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12500.Defs

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantization Reduction for Sawin's Inequality (`arxiv-2212.12500`)

Lifts the finite-support discrete formulation `DiscreteSawinInequality` to arbitrary Borel
probability spaces (`SawinInequalityLe` and `SawinInequality`) via uniform floor quantization on
`[0, 1]` and dominated convergence, using only standard Lean axioms.

## Main declarations

* `sawinInequalityLe_of_discrete`: lifts `DiscreteSawinInequality.{0} α c` to
  `SawinInequalityLe.{u} α c` for any universe `u`.
* `sawinInequality_of_discrete`: immediate corollary for the strict expectation bound
  `SawinInequality.{u} α c`.

## Source correspondence

* `main.tex:113-119`: reduction from general
  `[0, 1]`-valued random variables to finitely supported distributions.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory ProbabilityTheory Filter

section QuantizationHelpers

/-- Bucket index in `Fin (M + 1)` for uniform floor quantization on `[0, 1]` with step `1 / M`.
Values `≥ 1` map to `Fin.last M`; values in `[0, 1)` map to `⌊M * x⌋₊`. -/
private noncomputable def quantBucket (M : ℕ) (x : ℝ) : Fin (M + 1) :=
  if 1 ≤ x then Fin.last M else ⟨min (M - 1) ⌊(M : ℝ) * x⌋₊, by omega⟩

/-- Grid value `k / M` associated with bucket index `k : Fin (M + 1)`. -/
private noncomputable def quantVal (M : ℕ) (k : Fin (M + 1)) : ℝ := (k : ℝ) / (M : ℝ)

/-- Quantized value of `x : ℝ` on the uniform mesh `{0, 1/M, ..., 1}`. -/
private noncomputable def quantApprox (M : ℕ) (x : ℝ) : ℝ := quantVal M (quantBucket M x)

private lemma measurable_quantBucket (M : ℕ) : Measurable (quantBucket M) := by
  unfold quantBucket
  refine Measurable.ite measurableSet_Ici measurable_const ?_
  have h1 : Measurable fun x : ℝ ↦ ⌊(M : ℝ) * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable fun k : ℕ ↦ (⟨min (M - 1) k, by omega⟩ : Fin (M + 1)) :=
    measurable_of_countable _
  exact h2.comp h1

private lemma measurable_quantApprox (M : ℕ) : Measurable (quantApprox M) :=
  (measurable_of_countable _).comp (measurable_quantBucket M)

private lemma quantVal_mem_Icc {M : ℕ} (hM : 0 < M) (k : Fin (M + 1)) :
    quantVal M k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold quantVal; positivity, ?_⟩
  unfold quantVal
  rw [div_le_one (Nat.cast_pos.2 hM)]
  exact_mod_cast Nat.le_of_lt_succ k.isLt

private lemma quantApprox_mem_Icc {M : ℕ} (hM : 0 < M) (x : ℝ) :
    quantApprox M x ∈ Set.Icc (0 : ℝ) 1 :=
  quantVal_mem_Icc hM _

private lemma quantApprox_le {M : ℕ} (hM : 0 < M) {x : ℝ} (hx0 : 0 ≤ x) :
    quantApprox M x ≤ x := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  unfold quantApprox quantVal quantBucket
  split_ifs with hx1
  · simp [div_self hMpos.ne', hx1]
  · rw [div_le_iff₀ hMpos]
    have hmin : ((min (M - 1) ⌊(M : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (⌊(M : ℝ) * x⌋₊ : ℝ) :=
      Nat.cast_le.2 (min_le_right _ _)
    have hfl : (⌊(M : ℝ) * x⌋₊ : ℝ) ≤ (M : ℝ) * x := Nat.floor_le (by positivity)
    simpa [mul_comm] using hmin.trans hfl

private lemma sub_quantApprox_le {M : ℕ} (hM : 0 < M) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - quantApprox M x ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  unfold quantApprox quantVal quantBucket
  split_ifs with hge
  · have hxe : x = 1 := le_antisymm hx1 hge
    simp [hxe, div_self hMpos.ne']
  · have hlt : x < 1 := not_le.1 hge
    have hMx_lt : (M : ℝ) * x < (M : ℝ) := by nlinarith
    have hfl_lt : ⌊(M : ℝ) * x⌋₊ < M := (Nat.floor_lt (by positivity)).2 hMx_lt
    have hmin_eq : min (M - 1) ⌊(M : ℝ) * x⌋₊ = ⌊(M : ℝ) * x⌋₊ :=
      min_eq_right (by omega)
    have hlt1 : (M : ℝ) * x < (⌊(M : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    simp only [hmin_eq]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
    linarith

private lemma tendsto_quantApprox {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ quantApprox (n + 1) x) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : quantApprox (n + 1) x ≤ x := quantApprox_le (Nat.succ_pos n) hx0
  have hsub : x - quantApprox (n + 1) x ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    sub_quantApprox_le (Nat.succ_pos n) hx0 hx1
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  simpa [Nat.cast_add, Nat.cast_one] using hsub

/-- Integrating `f ∘ b` for a measurable map `b` into a finite discrete measurable space reduces
to a finite weighted sum over the point masses `P.real (b ⁻¹' {i})`. -/
private lemma integral_comp_fintype {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {b : Ω → ι} (hb : Measurable b) (f : ι → ℝ) :
    ∫ ω, f (b ω) ∂P = ∑ i : ι, P.real (b ⁻¹' {i}) * f i := by
  have hfun : (fun ω ↦ f (b ω)) =
      fun ω ↦ ∑ i : ι, (b ⁻¹' {i}).indicator (fun _ ↦ f i) ω := by
    ext ω
    rw [Finset.sum_eq_single (b ω)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simp [Ne.symm hi]) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const (f i) (hb (measurableSet_singleton i)), smul_eq_mul]
  · intro i _
    exact (integrable_const (f i)).indicator (hb (measurableSet_singleton i))

private lemma continuous_sawinIndepArg :
    Continuous fun x : ℝ × ℝ ↦ sawinIndepArg x.1 x.2 := by
  have h : (fun x : ℝ × ℝ ↦ sawinIndepArg x.1 x.2) = fun x ↦ x.1 + x.2 - x.1 * x.2 := by
    ext x
    exact sawinIndepArg_def x.1 x.2
  rw [h]
  fun_prop

private lemma continuous_sawinDepArg :
    Continuous fun x : ℝ × ℝ ↦ sawinDepArg x.1 x.2 := by
  have h : (fun x : ℝ × ℝ ↦ sawinDepArg x.1 x.2) =
      fun x ↦ max x.1 (max x.2 (min (x.1 + x.2) (1 / 2))) := by
    ext x
    exact sawinDepArg_def x.1 x.2
  rw [h]
  fun_prop

private lemma norm_binEntropy₂_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖binEntropy₂ t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (binEntropy₂_nonneg ht.1 ht.2)]
  exact binEntropy₂_le_one t

/-- Nonnegativity of `sawinGap` at mesh level `M > 0`, obtained by instantiating
`DiscreteSawinInequality` on the finite product grid `Fin (M + 1) × Fin (M + 1)`. -/
private lemma sawinGap_quantApprox_nonneg {α c : ℝ}
    (hdisc : DiscreteSawinInequality.{0} α c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p q r : Ω → ℝ} (hp : Measurable p) (hq : Measurable q) (hr : Measurable r)
    (hp01 : ∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1)
    (hpq : IdentDistrib p q P P) (hpr : IdentDistrib p r P P) (hind : IndepFun p q P)
    (hmean : ∫ ω, p ω ∂P ≤ c) {M : ℕ} (hM : 0 < M) :
    0 ≤ sawinGap α P (quantApprox M ∘ p) (quantApprox M ∘ q) (quantApprox M ∘ r) := by
  let bp : Ω → Fin (M + 1) := quantBucket M ∘ p
  let bq : Ω → Fin (M + 1) := quantBucket M ∘ q
  let br : Ω → Fin (M + 1) := quantBucket M ∘ r
  have hbp : Measurable bp := (measurable_quantBucket M).comp hp
  have hbq : Measurable bq := (measurable_quantBucket M).comp hq
  have hbr : Measurable br := (measurable_quantBucket M).comp hr
  have hpair_pr : Measurable fun ω ↦ (bp ω, br ω) := hbp.prodMk hbr
  have hpair_pq : Measurable fun ω ↦ (bp ω, bq ω) := hbp.prodMk hbq
  let w : Fin (M + 1) × Fin (M + 1) → ℝ :=
    fun ij ↦ P.real ((fun ω ↦ (bp ω, br ω)) ⁻¹' {ij})
  let pDisc : Fin (M + 1) × Fin (M + 1) → ℝ := fun ij ↦ quantVal M ij.1
  let rDisc : Fin (M + 1) × Fin (M + 1) → ℝ := fun ij ↦ quantVal M ij.2
  have hw_nonneg : ∀ ij, 0 ≤ w ij := fun _ ↦ measureReal_nonneg
  have hw_sum : ∑ ij, w ij = 1 := by
    have h1 := integral_comp_fintype P hpair_pr (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  have hpDisc_mem : ∀ ij, pDisc ij ∈ Set.Icc (0 : ℝ) 1 := fun ij ↦ quantVal_mem_Icc hM ij.1
  have hrDisc_mem : ∀ ij, rDisc ij ∈ Set.Icc (0 : ℝ) 1 := fun ij ↦ quantVal_mem_Icc hM ij.2
  have hw_marg : ∀ x : ℝ,
      (Finset.univ.filter fun ij ↦ pDisc ij = x).sum w =
        (Finset.univ.filter fun ij ↦ rDisc ij = x).sum w := by
    intro x
    have hL : (Finset.univ.filter fun ij ↦ pDisc ij = x).sum w =
        ∫ ω, (if quantApprox M (p ω) = x then (1 : ℝ) else 0) ∂P := by
      rw [Finset.sum_filter]
      have h := integral_comp_fintype P hpair_pr
        (fun ij ↦ if pDisc ij = x then (1 : ℝ) else 0)
      have hsum : (∑ ij, w ij * (if pDisc ij = x then (1 : ℝ) else 0)) =
          ∑ ij, if pDisc ij = x then w ij else 0 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        split_ifs <;> simp
      have hint_eq : (∫ ω, (if pDisc (bp ω, br ω) = x then (1 : ℝ) else 0) ∂P) =
          ∫ ω, (if quantApprox M (p ω) = x then (1 : ℝ) else 0) ∂P := rfl
      exact hsum.symm.trans (h.symm.trans hint_eq)
    have hR : (Finset.univ.filter fun ij ↦ rDisc ij = x).sum w =
        ∫ ω, (if quantApprox M (r ω) = x then (1 : ℝ) else 0) ∂P := by
      rw [Finset.sum_filter]
      have h := integral_comp_fintype P hpair_pr
        (fun ij ↦ if rDisc ij = x then (1 : ℝ) else 0)
      have hsum : (∑ ij, w ij * (if rDisc ij = x then (1 : ℝ) else 0)) =
          ∑ ij, if rDisc ij = x then w ij else 0 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        split_ifs <;> simp
      have hint_eq : (∫ ω, (if rDisc (bp ω, br ω) = x then (1 : ℝ) else 0) ∂P) =
          ∫ ω, (if quantApprox M (r ω) = x then (1 : ℝ) else 0) ∂P := rfl
      exact hsum.symm.trans (h.symm.trans hint_eq)
    rw [hL, hR]
    have hmeas_ind : Measurable fun t : ℝ ↦ if quantApprox M t = x then (1 : ℝ) else 0 := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_quantApprox M) (measurableSet_singleton x)
    exact (hpr.comp hmeas_ind).integral_eq
  have hw_mean : ∑ ij, w ij * pDisc ij ≤ c := by
    have hEq : ∑ ij, w ij * pDisc ij = ∫ ω, quantApprox M (p ω) ∂P :=
      (integral_comp_fintype P hpair_pr pDisc).symm
    rw [hEq]
    have hint_pM : Integrable (fun ω ↦ quantApprox M (p ω)) P := by
      refine Integrable.of_mem_Icc 0 1 (((measurable_quantApprox M).comp hp).aemeasurable) ?_
      exact Filter.Eventually.of_forall fun ω ↦ quantApprox_mem_Icc hM (p ω)
    have hint_p : Integrable p P := by
      refine Integrable.of_mem_Icc 0 1 hp.aemeasurable ?_
      exact Filter.Eventually.of_forall hp01
    have hmono : ∫ ω, quantApprox M (p ω) ∂P ≤ ∫ ω, p ω ∂P :=
      integral_mono hint_pM hint_p fun ω ↦ quantApprox_le hM (hp01 ω).1
    exact hmono.trans hmean
  have hdisc_nn : 0 ≤ discreteSawinGap α w pDisc rDisc :=
    (discreteSawinInequality_iff.{0} α c).1 hdisc w pDisc rDisc
      hw_nonneg hw_sum hpDisc_mem hrDisc_mem hw_marg hw_mean
  have hrow : ∀ i : Fin (M + 1), ∑ j : Fin (M + 1), w (i, j) = P.real (bp ⁻¹' {i}) := by
    intro i
    have h1 := integral_comp_fintype P hpair_pr
      (fun ij : Fin (M + 1) × Fin (M + 1) ↦ if ij.1 = i then (1 : ℝ) else 0)
    have h2 := integral_comp_fintype P hbp (fun i' : Fin (M + 1) ↦ if i' = i then (1 : ℝ) else 0)
    have h12 : ∑ ij, w ij * (if ij.1 = i then (1 : ℝ) else 0) =
        ∑ i', P.real (bp ⁻¹' {i'}) * (if i' = i then (1 : ℝ) else 0) :=
      h1.symm.trans h2
    have hL : (∑ ij, w ij * (if ij.1 = i then (1 : ℝ) else 0)) = ∑ j, w (i, j) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_eq_single i ?_ ?_).trans ?_
      · intro x _ hxi
        simp [hxi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
      · simp
    have hR : (∑ i', P.real (bp ⁻¹' {i'}) * (if i' = i then (1 : ℝ) else 0)) =
        P.real (bp ⁻¹' {i}) := by
      refine (Finset.sum_eq_single i ?_ ?_).trans ?_
      · intro x _ hxi
        simp [hxi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
      · simp
    exact hL.symm.trans (h12.trans hR)
  have hbp_bq : ∀ i : Fin (M + 1), P.real (bp ⁻¹' {i}) = P.real (bq ⁻¹' {i}) := by
    intro i
    have hmeq : P (bp ⁻¹' {i}) = P (bq ⁻¹' {i}) :=
      (hpq.comp (measurable_quantBucket M)).measure_mem_eq (measurableSet_singleton i)
    simp only [Measure.real_def, hmeq]
  have hind_b : IndepFun bp bq P :=
    hind.comp (measurable_quantBucket M) (measurable_quantBucket M)
  have hprod_pq : ∀ i j : Fin (M + 1),
      P.real ((fun ω ↦ (bp ω, bq ω)) ⁻¹' {(i, j)}) =
        P.real (bp ⁻¹' {i}) * P.real (bp ⁻¹' {j}) := by
    intro i j
    have hset : (fun ω ↦ (bp ω, bq ω)) ⁻¹' {(i, j)} = bp ⁻¹' {i} ∩ bq ⁻¹' {j} := by
      ext ω; simp
    have hmul : P (bp ⁻¹' {i} ∩ bq ⁻¹' {j}) = P (bp ⁻¹' {i}) * P (bq ⁻¹' {j}) :=
      (indepFun_iff_measure_inter_preimage_eq_mul.1 hind_b) {i} {j}
        (measurableSet_singleton i) (measurableSet_singleton j)
    rw [hset, Measure.real_def, hmul, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def, hbp_bq j]
  have hterm1 :
      ∑ a, ∑ b, w a * w b * binEntropy₂ (sawinIndepArg (pDisc a) (pDisc b)) =
        ∫ ω, binEntropy₂ (sawinIndepArg ((quantApprox M ∘ p) ω) ((quantApprox M ∘ q) ω)) ∂P := by
    let G : Fin (M + 1) → Fin (M + 1) → ℝ :=
      fun i₁ i₂ ↦ binEntropy₂ (sawinIndepArg (quantVal M i₁) (quantVal M i₂))
    have hint := integral_comp_fintype P hpair_pq (fun ij ↦ G ij.1 ij.2)
    rw [show (∫ ω, binEntropy₂ (sawinIndepArg ((quantApprox M ∘ p) ω)
        ((quantApprox M ∘ q) ω)) ∂P) =
        ∑ ij : Fin (M + 1) × Fin (M + 1),
          P.real ((fun ω ↦ (bp ω, bq ω)) ⁻¹' {ij}) * G ij.1 ij.2 from hint]
    calc ∑ a, ∑ b, w a * w b * G a.1 b.1
        = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, w (i₁, j₁) * w (i₂, j₂) * G i₁ i₂ := by
          simp_rw [Fintype.sum_prod_type]
      _ = ∑ i₁, ∑ i₂, (∑ j₁, w (i₁, j₁)) * (∑ j₂, w (i₂, j₂)) * G i₁ i₂ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i₁, ∑ i₂, P.real (bp ⁻¹' {i₁}) * P.real (bp ⁻¹' {i₂}) * G i₁ i₂ := by
          simp_rw [hrow]
      _ = ∑ ij : Fin (M + 1) × Fin (M + 1),
            P.real ((fun ω ↦ (bp ω, bq ω)) ⁻¹' {ij}) * G ij.1 ij.2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [hprod_pq]
  have hterm2 :
      ∑ ij, w ij * binEntropy₂ (sawinDepArg (pDisc ij) (rDisc ij)) =
        ∫ ω, binEntropy₂ (sawinDepArg ((quantApprox M ∘ p) ω) ((quantApprox M ∘ r) ω)) ∂P :=
    (integral_comp_fintype P hpair_pr
      (fun ij ↦ binEntropy₂ (sawinDepArg (pDisc ij) (rDisc ij)))).symm
  have hterm3 :
      ∑ ij, w ij * binEntropy₂ (pDisc ij) =
        ∫ ω, binEntropy₂ ((quantApprox M ∘ p) ω) ∂P :=
    (integral_comp_fintype P hpair_pr (fun ij ↦ binEntropy₂ (pDisc ij))).symm
  have hgap_eq :
      discreteSawinGap α w pDisc rDisc =
        sawinGap α P (quantApprox M ∘ p) (quantApprox M ∘ q) (quantApprox M ∘ r) := by
    rw [discreteSawinGap_def, sawinGap_def, hterm1, hterm2, hterm3]
  rwa [← hgap_eq]

end QuantizationHelpers

/-- Lifting the finite-support discrete formulation `DiscreteSawinInequality` to arbitrary Borel
probability spaces with weak expectation bound `E[p] ≤ c`, via uniform mesh quantization and
dominated convergence. -/
theorem sawinInequalityLe_of_discrete.{u} {α c : ℝ}
    (hdisc : DiscreteSawinInequality.{0} α c) :
    SawinInequalityLe.{u} α c := by
  rw [sawinInequalityLe_iff]
  intro Ω _ P _ p q r hp hq hr hp01 hq01 hr01 hpq hpr hind hmean
  have hnn : ∀ n : ℕ, 0 ≤ sawinGap α P (quantApprox (n + 1) ∘ p)
      (quantApprox (n + 1) ∘ q) (quantApprox (n + 1) ∘ r) := fun n ↦
    sawinGap_quantApprox_nonneg hdisc P hp hq hr hp01 hpq hpr hind hmean (Nat.succ_pos n)
  have hbound_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have htend1 : Tendsto
      (fun n : ℕ ↦ ∫ ω, binEntropy₂ (sawinIndepArg ((quantApprox (n + 1) ∘ p) ω)
        ((quantApprox (n + 1) ∘ q) ω)) ∂P)
      atTop (nhds (∫ ω, binEntropy₂ (sawinIndepArg (p ω) (q ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ hbound_int ?_ ?_
    · intro n
      have hpair : Measurable fun ω ↦
          ((quantApprox (n + 1) ∘ p) ω, (quantApprox (n + 1) ∘ q) ω) :=
        ((measurable_quantApprox (n + 1)).comp hp).prodMk
          ((measurable_quantApprox (n + 1)).comp hq)
      exact (binEntropy₂_continuous.comp continuous_sawinIndepArg).measurable.comp hpair
        |>.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ω ↦ norm_binEntropy₂_le_one ?_
      exact sawinIndepArg_mem_Icc
        (quantApprox_mem_Icc (Nat.succ_pos n) (p ω))
        (quantApprox_mem_Icc (Nat.succ_pos n) (q ω))
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hp_t := tendsto_quantApprox (hp01 ω).1 (hp01 ω).2
      have hq_t := tendsto_quantApprox (hq01 ω).1 (hq01 ω).2
      exact ((binEntropy₂_continuous.comp continuous_sawinIndepArg).tendsto
        (p ω, q ω)).comp (hp_t.prodMk_nhds hq_t)
  have htend2 : Tendsto
      (fun n : ℕ ↦ ∫ ω, binEntropy₂ (sawinDepArg ((quantApprox (n + 1) ∘ p) ω)
        ((quantApprox (n + 1) ∘ r) ω)) ∂P)
      atTop (nhds (∫ ω, binEntropy₂ (sawinDepArg (p ω) (r ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ hbound_int ?_ ?_
    · intro n
      have hpair : Measurable fun ω ↦
          ((quantApprox (n + 1) ∘ p) ω, (quantApprox (n + 1) ∘ r) ω) :=
        ((measurable_quantApprox (n + 1)).comp hp).prodMk
          ((measurable_quantApprox (n + 1)).comp hr)
      exact (binEntropy₂_continuous.comp continuous_sawinDepArg).measurable.comp hpair
        |>.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ω ↦ norm_binEntropy₂_le_one ?_
      exact sawinDepArg_mem_Icc
        (quantApprox_mem_Icc (Nat.succ_pos n) (p ω))
        (quantApprox_mem_Icc (Nat.succ_pos n) (r ω))
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hp_t := tendsto_quantApprox (hp01 ω).1 (hp01 ω).2
      have hr_t := tendsto_quantApprox (hr01 ω).1 (hr01 ω).2
      exact ((binEntropy₂_continuous.comp continuous_sawinDepArg).tendsto
        (p ω, r ω)).comp (hp_t.prodMk_nhds hr_t)
  have htend3 : Tendsto
      (fun n : ℕ ↦ ∫ ω, binEntropy₂ ((quantApprox (n + 1) ∘ p) ω) ∂P)
      atTop (nhds (∫ ω, binEntropy₂ (p ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ hbound_int ?_ ?_
    · intro n
      exact (binEntropy₂_continuous.measurable.comp
        ((measurable_quantApprox (n + 1)).comp hp)).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun ω ↦
        norm_binEntropy₂_le_one (quantApprox_mem_Icc (Nat.succ_pos n) (p ω))
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      exact (binEntropy₂_continuous.tendsto (p ω)).comp
        (tendsto_quantApprox (hp01 ω).1 (hp01 ω).2)
  have htend_gap : Tendsto
      (fun n : ℕ ↦ sawinGap α P (quantApprox (n + 1) ∘ p)
        (quantApprox (n + 1) ∘ q) (quantApprox (n + 1) ∘ r))
      atTop (nhds (sawinGap α P p q r)) := by
    simp_rw [sawinGap_def]
    exact ((htend1.const_mul (1 - α)).add (htend2.const_mul α)).sub htend3
  exact ge_of_tendsto' htend_gap hnn

/-- Lifting the finite-support discrete formulation `DiscreteSawinInequality` to Sawin's entropy
inequality `SawinInequality` with strict expectation bound `E[p] < c`. -/
theorem sawinInequality_of_discrete.{u} {α c : ℝ}
    (hdisc : DiscreteSawinInequality.{0} α c) :
    SawinInequality.{u} α c :=
  (sawinInequalityLe_of_discrete.{u} hdisc).to_lt

end Papers.arxiv_2212_12500
