module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.TrianglesAndWedges

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Average Triangles and Clustering Ratio (Theorem 2(iii) and Remark 3)

This module formalizes Theorem 2(iii) and Remark 3 of Avena, Garlaschelli, Hazra, and Lalli
(`arXiv:2212.08462` v3) for $\mathbf{G}_n(\alpha, \varepsilon)$ (`0 < α < 1`):

1. **Theorem 2(iii) (`theorem2_iii_fixed_n`, `theorem2_iii_seq`, `theorem2_iii_critical`,
   `theorem2_iii_totalTriangles_critical`, `theorem2_iii_fixed_n_asymp`,
   `theorem2_iii_seq_asymp`, `theorem2_iii_critical_asymp`)**: exact asymptotic behavior and the
   literal `\asymp`-order statements (`=Θ` and `0 < c₁ ≤ liminf ... ≤ limsup ... ≤ C₂`) for
   $\mathbf{E}[\Delta_n(i)]$ and $\mathbf{E}[\Delta_n]$ via the `sumPairsMap` reduction on
   `triCone`, bounding the complement regions `coneCompZero`, `coneCompOne`, `coneCompTwo` by
   $O(\varepsilon^{2\alpha})$.
2. **Remark 3 (`remark3_clustering_ratio`, `remark3_clustering_ratio_asymp`,
   `remark3_clustering_ratio_seq`, `remark3_clustering_ratio_critical`)**: exact limit and literal
   `\asymp`-order scaling $\Theta(\varepsilon^{\alpha / 2})$ (and $\Theta(n^{-1 / 2})$ at
   $\varepsilon_n = n^{-1 / \alpha}$) of the annealed clustering ratio
   $\mathbf{E}[\Delta_n] / \mathbf{E}[\mathbb{W}_n]$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `RevisedversionOct2024.tex`: `\asymp` notation (L273–274),
  Theorem 2(iii) (`\label{Th 2}`, L387–390; proof in Section 5 `\label{Proof: Th 2}`,
  L1051–1097), and Remark 3 (L396–400).

## Formalization notes

None; v3 states Theorem 2(iii) up to `\asymp`, and we prove both the exact asymptotic constant
and the literal `\asymp` statements.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. 1D Tail Bound and Triple Triangle Integral -/

private lemma neg_gamma_neg_half_cube_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < -Real.Gamma (-α / 2) ^ 3 := by
  have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 := pow_pos (neg_gamma_neg_half_pos hα0 hα1) 3
  rwa [show (-Real.Gamma (-α / 2)) ^ 3 = -Real.Gamma (-α / 2) ^ 3 by ring] at h3

private lemma norm_one_sub_exp_mul_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ‖1 - Real.exp (-c * t)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  linarith [Real.exp_pos (-c * t)]

private lemma tendsto_crit_eps_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / α)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (one_div_pos.mpr hα)).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [neg_div]

private lemma tendsto_sub_one_mul_sub_two_div_sq :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) =ᶠ[atTop]
      (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; field_simp [hn0]
  refine Tendsto.congr' heq.symm ?_
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul
    (tendsto_const_nhds (x := (1 : ℝ)).sub (h0.const_mul 2))

private lemma integral_Ioi_one_eq_exp_Ioi_zero (g : ℝ → ℝ) :
    ∫ x in Ioi (1 : ℝ), g x = ∫ u in Ioi (0 : ℝ), Real.exp u * g (Real.exp u) := by
  have h := MeasureTheory.integral_comp_exp_Ioi g 0
  rw [Real.exp_zero] at h
  exact h.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ rfl)

/-- Uniform upper bound `∫ (1 - exp (-c * x)) ∂paretoMeasure 1 α ≤ (1 - α)⁻¹ * c ^ α`. -/
lemma integral_pareto_one_sub_exp_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ∫ x, (1 - Real.exp (-c * x)) ∂(paretoMeasure 1 α) ∧
      ∫ x, (1 - Real.exp (-c * x)) ∂(paretoMeasure 1 α) ≤ (1 / (1 - α)) * c ^ α := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae_ge : ∀ᵐ x ∂μ, 1 ≤ x := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  refine ⟨integral_nonneg_of_ae (hae_ge.mono fun x hx ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))), ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp [Real.zero_rpow hα0.ne']
  by_cases hc1 : 1 ≤ c
  · have hint : Integrable (fun x : ℝ ↦ 1 - Real.exp (-c * x)) μ :=
      (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Measurable (fun x : ℝ ↦ 1 - Real.exp (-c * x))).aestronglyMeasurable
        (hae_ge.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
          linarith [Real.exp_pos (-c * x)])
    have hle1 : ∫ x, (1 - Real.exp (-c * x)) ∂μ ≤ 1 := by
      simpa using integral_mono_ae hint (integrable_const (1 : ℝ))
        (hae_ge.mono fun x _ ↦
          (by linarith [Real.exp_pos (-c * x)] : 1 - Real.exp (-c * x) ≤ 1))
    exact hle1.trans (one_le_mul_of_one_le_of_one_le
      ((one_le_div (by linarith)).mpr (by linarith)) (Real.one_le_rpow hc1 hα0.le))
  · push Not at hc1
    have hcinv_gt : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
    rw [integral_paretoMeasure_one_alpha_eq hα0]
    have hint : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-c * x)) * (α * x ^ (-(α + 1))))
        (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) zero_lt_one).const_mul
        α).mono' (by fun_prop : Measurable (fun x : ℝ ↦
          (1 - Real.exp (-c * x)) * (α * x ^ (-(α + 1))))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        (mul_nonneg hα0.le (Real.rpow_nonneg hx0.le (-(α + 1)))))]
      exact (mul_le_mul_of_nonneg_right
        (by linarith [Real.exp_pos (-c * x)] : 1 - Real.exp (-c * x) ≤ 1)
        (mul_nonneg hα0.le (Real.rpow_nonneg hx0.le (-(α + 1))))).trans_eq (one_mul _)
    rw [← Ioc_union_Ioi_eq_Ioi hcinv_gt.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hcinv_gt.le))]
    have hleft : ∫ x in Ioc (1 : ℝ) c⁻¹, (1 - Real.exp (-c * x)) * (α * x ^ (-(α + 1))) ≤
        (α / (1 - α)) * c ^ α := by
      have hdom : IntegrableOn (fun x : ℝ ↦ (α * c) * x ^ (-α)) (Ioc 1 c⁻¹) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcinv_gt.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))).const_mul _
      have hmono := setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hdom
        measurableSet_Ioc fun x hx ↦ by
          have hx0 : 0 < x := zero_lt_one.trans hx.1
          calc (1 - Real.exp (-c * x)) * (α * x ^ (-(α + 1)))
              ≤ (c * x) * (α * x ^ (-(α + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-c * x)])
                  (mul_nonneg hα0.le (Real.rpow_nonneg hx0.le _))
            _ = (α * c) * (x ^ (1 : ℝ) * x ^ (-(α + 1))) := by rw [Real.rpow_one]; ring
            _ = (α * c) * x ^ (-α) := by congr 1; rw [← Real.rpow_add hx0]; congr 1; ring
      have hrhs : ∫ x in Ioc (1 : ℝ) c⁻¹, (α * c) * x ^ (-α) =
          (α * c) * (((c⁻¹) ^ (1 - α) - 1) / (1 - α)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hcinv_gt.le,
          integral_rpow (Or.inl (by linarith : -1 < -α)), Real.one_rpow,
          show (-α + 1 : ℝ) = 1 - α by ring]
      rw [hrhs] at hmono
      have hnum_le : ((c⁻¹) ^ (1 - α) - 1) / (1 - α) ≤ c ^ (α - 1) / (1 - α) := by
        rw [Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le, show -(1 - α) = α - 1 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hc_pow : c * c ^ (α - 1) = c ^ α := by
        nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc0]; congr 1; ring
      exact hmono.trans ((mul_le_mul_of_nonneg_left hnum_le (by positivity)).trans_eq (by
        calc (α * c) * (c ^ (α - 1) / (1 - α)) = (α / (1 - α)) * (c * c ^ (α - 1)) := by ring
          _ = (α / (1 - α)) * c ^ α := by rw [hc_pow]))
    have hright : ∫ x in Ioi c⁻¹, (1 - Real.exp (-c * x)) * (α * x ^ (-(α + 1))) ≤ c ^ α := by
      have hdom : IntegrableOn (fun x : ℝ ↦ α * x ^ (-(α + 1))) (Ioi c⁻¹) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1)
          (inv_pos.mpr hc0)).const_mul α
      have hmono := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hcinv_gt.le)) hdom
        measurableSet_Ioi fun x (hx : c⁻¹ < x) ↦ (mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_pos (-c * x)] : 1 - Real.exp (-c * x) ≤ 1)
          (mul_nonneg hα0.le (Real.rpow_nonneg ((inv_pos.mpr hc0).trans hx).le _))).trans_eq
          (one_mul _)
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1)
        (inv_pos.mpr hc0), show -(α + 1) + 1 = -α by ring, Real.inv_rpow hc0.le,
        ← Real.rpow_neg hc0.le, neg_neg] at hmono
      refine hmono.trans_eq ?_; field_simp [hα0.ne']
    exact (add_le_add hleft hright).trans_eq (by
      field_simp [show (1 - α : ℝ) ≠ 0 by linarith]; ring)

private lemma integral_log_one_sub_exp_le {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) :
    0 ≤ ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y) ∧
      ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y) ≤
        (1 / (α * (1 - α))) * ε ^ α := by
  have heq : α * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y) =
      ∫ x, (1 - Real.exp (-ε * x)) ∂(paretoMeasure 1 α) := by
    rw [integral_paretoMeasure_one_alpha_eq hα0, integral_Ioi_one_eq_exp_Ioi_zero,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hexp : Real.exp y * (Real.exp y) ^ (-(α + 1)) = Real.exp (-α * y) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    calc α * ((1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y))
        = (1 - Real.exp (-ε * Real.exp y)) *
            (α * (Real.exp y * (Real.exp y) ^ (-(α + 1)))) := by rw [hexp]; ring
      _ = Real.exp y * ((1 - Real.exp (-ε * Real.exp y)) *
            (α * (Real.exp y) ^ (-(α + 1)))) := by ring
  obtain ⟨hnn, hle⟩ := integral_pareto_one_sub_exp_le hα0 hα1 hε
  rw [← heq] at hnn hle
  refine ⟨nonneg_of_mul_nonneg_right hnn hα0, (le_div_iff₀' hα0).mpr hle |>.trans_eq ?_⟩
  field_simp [hα0.ne', show (1 - α : ℝ) ≠ 0 by linarith]

/-- Triple Pareto triangle integrand integral `I₃(ε)`. -/
noncomputable def triangleTripleIntegral (α ε : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ × ℝ,
    edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
    ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α)))

/-- Unfolding lemma for `triangleTripleIntegral`. -/
theorem triangleTripleIntegral_def (α ε : ℝ) :
    triangleTripleIntegral α ε =
      ∫ p : ℝ × ℝ × ℝ,
        edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2
        ∂((paretoMeasure 1 α).prod ((paretoMeasure 1 α).prod (paretoMeasure 1 α))) := by
  rfl

private lemma integral_coneComp_eq_zero {σ : Equiv.Perm (Fin 3)} {S : Set (Fin 3 → ℝ)}
    {g : (Fin 3 → ℝ) → ℝ}
    (hpre : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ ⁻¹' S = coneCompZero)
    (hsym : ∀ q : Fin 3 → ℝ,
      g (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ q) = g q) :
    ∫ q in S, g q = ∫ q in coneCompZero, g q := by
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ
  rw [← hmp.setIntegral_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ).measurableEmbedding g S, hpre]
  exact setIntegral_congr_fun measurableSet_coneCompZero fun q _ ↦ hsym q

private lemma triangleTripleIntegral_error_bound {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) :
    |triangleTripleIntegral α ε - (α ^ 3 / 2) * (halfOrderIntegral α ε) ^ 3| ≤
      (3 / ((1 - α) ^ 2)) * ε ^ (2 * α) := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-ε * t)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_b : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖φ t‖ ≤ C ∧ ‖φ t‖ ≤ C ∧ ‖φ t‖ ≤ C :=
    ⟨1, fun t ht ↦ ⟨norm_one_sub_exp_mul_le hε.le (zero_le_one.trans ht),
      norm_one_sub_exp_mul_le hε.le (zero_le_one.trans ht),
      norm_one_sub_exp_mul_le hε.le (zero_le_one.trans ht)⟩⟩
  let g : (Fin 3 → ℝ) → ℝ := fun q ↦
    φ (Real.exp (q 0)) * φ (Real.exp (q 1)) * φ (Real.exp (q 2)) *
      Real.exp (-(α / 2) * (q 0 + q 1 + q 2))
  have htriple : triangleTripleIntegral α ε = (α ^ 3 / 2) * ∫ q in triCone, g q := by
    have heq_f : (fun p : ℝ × ℝ × ℝ ↦
        edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 * edgeConnProb ε p.2.1 p.2.2) =
        (fun p : ℝ × ℝ × ℝ ↦ φ (p.1 * p.2.1) * φ (p.1 * p.2.2) * φ (p.2.1 * p.2.2)) := by
      ext p; simp only [edgeConnProb_apply, φ]; ring_nf
    rw [triangleTripleIntegral_def, heq_f,
      integral_paretoTriple_prod_eq_triCone hα0 hφ_meas hφ_meas hφ_meas hφ_b]
  have hg_int : IntegrableOn g posOctant :=
    integrableOn_prod_exp_half_posOctant hα0 hφ_meas hφ_meas hφ_meas hφ_b
  have hpos_eval : ∫ q in posOctant, g q = (halfOrderIntegral α ε) ^ 3 := by
    rw [show ∫ q in posOctant, g q =
        ∫ q in posOctant, φ (Real.exp (q 0)) * φ (Real.exp (q 1)) * φ (Real.exp (q 2)) *
          Real.exp (-(α / 2) * (q 0 + q 1 + q 2)) from rfl, integral_posOctant_prod_eq,
      show (∫ A in Ioi (1 : ℝ), φ A * A ^ (-(α / 2 + 1))) = halfOrderIntegral α ε by
        rw [halfOrderIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [φ]]; ring
  let e01 := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 1)
  let e02 := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 2)
  have hpre01 : e01 ⁻¹' coneCompOne = coneCompZero := by
    ext q
    have h0 : e01 q 0 = q 1 := rfl; have h1 : e01 q 1 = q 0 := rfl; have h2 : e01 q 2 = q 2 := rfl
    simp only [mem_preimage, coneCompOne_def, coneCompZero_def, mem_ofPred_eq, h0, h1, h2]
    refine ⟨fun ⟨hq, hle⟩ ↦ ⟨fun i ↦ ?_, hle⟩, fun ⟨hq, hle⟩ ↦ ⟨fun i ↦ ?_, hle⟩⟩ <;>
      fin_cases i <;> first | exact hq 0 | exact hq 1 | exact hq 2
  have hpre02 : e02 ⁻¹' coneCompTwo = coneCompZero := by
    ext q
    have h0 : e02 q 0 = q 2 := rfl; have h1 : e02 q 1 = q 1 := rfl; have h2 : e02 q 2 = q 0 := rfl
    simp only [mem_preimage, coneCompTwo_def, coneCompZero_def, mem_ofPred_eq, h0, h1, h2]
    refine ⟨fun ⟨hq, hle⟩ ↦ ⟨fun i ↦ ?_, by linarith⟩,
      fun ⟨hq, hle⟩ ↦ ⟨fun i ↦ ?_, by linarith⟩⟩ <;>
      fin_cases i <;> first | exact hq 0 | exact hq 1 | exact hq 2
  have hsym01 : ∀ q : Fin 3 → ℝ, g (e01 q) = g q := fun q ↦ by
    have h0 : e01 q 0 = q 1 := rfl; have h1 : e01 q 1 = q 0 := rfl; have h2 : e01 q 2 = q 2 := rfl
    dsimp only [g]; rw [h0, h1, h2, show q 1 + q 0 + q 2 = q 0 + q 1 + q 2 by ring]; ring
  have hsym02 : ∀ q : Fin 3 → ℝ, g (e02 q) = g q := fun q ↦ by
    have h0 : e02 q 0 = q 2 := rfl; have h1 : e02 q 1 = q 1 := rfl; have h2 : e02 q 2 = q 0 := rfl
    dsimp only [g]; rw [h0, h1, h2, show q 2 + q 1 + q 0 = q 0 + q 1 + q 2 by ring]; ring
  have hsplit := integral_triCone_split hg_int
  rw [hpos_eval, integral_coneComp_eq_zero hpre01 hsym01,
    integral_coneComp_eq_zero hpre02 hsym02] at hsplit
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ (Real.exp t) := fun t ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos t]))
  have hR0_nn : 0 ≤ ∫ q in coneCompZero, g q := setIntegral_nonneg measurableSet_coneCompZero
    fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hφ_nn _) (hφ_nn _)) (hφ_nn _))
      (Real.exp_pos _).le
  have hR0_le : ∫ q in coneCompZero, g q ≤ (2 / (α ^ 3 * (1 - α) ^ 2)) * ε ^ (2 * α) := by
    let g₂ : (Fin 3 → ℝ) → ℝ := fun q ↦
      φ (Real.exp (q 1)) * φ (Real.exp (q 2)) * Real.exp (-(α / 2) * (q 0 + q 1 + q 2))
    have hsub : coneCompZero ⊆ posOctant := fun q hq ↦ by
      rw [coneCompZero_def] at hq; rw [posOctant_def]; exact hq.1
    have hg₂_int : IntegrableOn g₂ coneCompZero :=
      ((integrableOn_prod_exp_half_posOctant hα0 measurable_const hφ_meas hφ_meas
        ⟨1, fun t ht ↦ ⟨norm_one.le, norm_one_sub_exp_mul_le hε.le (zero_le_one.trans ht),
          norm_one_sub_exp_mul_le hε.le (zero_le_one.trans ht)⟩⟩).mono_set hsub).congr_fun
        (fun q _ ↦ by simp [g₂]) measurableSet_coneCompZero
    have hmono : ∫ q in coneCompZero, g q ≤ ∫ q in coneCompZero, g₂ q :=
      setIntegral_mono_on (hg_int.mono_set hsub) hg₂_int measurableSet_coneCompZero fun q _ ↦ by
        have h0_le : φ (Real.exp (q 0)) ≤ 1 := by
          dsimp only [φ]; linarith [Real.exp_pos (-ε * Real.exp (q 0))]
        calc g q = φ (Real.exp (q 0)) * g₂ q := by dsimp only [g, g₂]; ring
          _ ≤ 1 * g₂ q := mul_le_mul_of_nonneg_right h0_le
              (mul_nonneg (mul_nonneg (hφ_nn _) (hφ_nn _)) (Real.exp_pos _).le)
          _ = g₂ q := one_mul _
    have hset_eq : coneCompZero = {q : Fin 3 → ℝ | 0 < q 1 ∧ 0 < q 2 ∧ q 1 + q 2 ≤ q 0} := by
      ext q; simp only [coneCompZero_def, mem_ofPred_eq]
      refine ⟨fun ⟨hq, hle⟩ ↦ ⟨hq 1, hq 2, hle⟩, fun ⟨h1, h2, hle⟩ ↦ ⟨fun i ↦ ?_, hle⟩⟩
      fin_cases i
      · dsimp; linarith
      · exact h1
      · exact h2
    have hfac := integral_wedgeRegion_factor hα0 le_rfl (f₁ := fun u ↦ φ (Real.exp u))
      (f₂ := fun u ↦ φ (Real.exp u)) (by fun_prop) (by fun_prop)
      (fun u _ ↦ ⟨norm_one_sub_exp_mul_le hε.le (Real.exp_pos u).le,
        norm_one_sub_exp_mul_le hε.le (Real.exp_pos u).le⟩)
    rw [← hset_eq] at hfac
    obtain ⟨h1_nn, h1_le⟩ := integral_log_one_sub_exp_le hα0 hα1 hε.le
    have hsq_le : (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y)) ^ 2 ≤
        ((1 / (α * (1 - α))) * ε ^ α) ^ 2 := pow_le_pow_left₀ h1_nn h1_le 2
    have heq_int : ∫ q in coneCompZero, g₂ q = (2 / α) * (∫ y in Ioi (0 : ℝ),
        (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y)) ^ 2 := by
      calc ∫ q in coneCompZero, g₂ q
          = (2 / α) * (∫ y in Ioi (0 : ℝ), φ (Real.exp y) * Real.exp (-α * y)) *
              (∫ z in Ioi (0 : ℝ), φ (Real.exp z) * Real.exp (-α * z)) := hfac
        _ = (2 / α) * (∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-ε * Real.exp y)) * Real.exp (-α * y)) ^ 2 := by
            simp only [φ]; ring
    rw [heq_int] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq ?_)
    rw [mul_pow, div_pow, one_pow, mul_pow, ← Real.rpow_mul_natCast hε.le,
      show α * ((2 : ℕ) : ℝ) = 2 * α by ring]
    field_simp [hα0.ne', show (1 - α : ℝ) ≠ 0 by linarith]
  rw [htriple, hsplit, show (α ^ 3 / 2) * (halfOrderIntegral α ε ^ 3 -
      ((∫ q in coneCompZero, g q) + (∫ q in coneCompZero, g q) +
        (∫ q in coneCompZero, g q))) - (α ^ 3 / 2) * halfOrderIntegral α ε ^ 3 =
      -((3 * α ^ 3 / 2) * ∫ q in coneCompZero, g q) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hR0_nn)]
  refine (mul_le_mul_of_nonneg_left hR0_le (by positivity)).trans_eq ?_
  field_simp [hα0.ne', show (1 - α : ℝ) ≠ 0 by linarith]

/-- Small-`ε` normalized limit of `triangleTripleIntegral`:
`triangleTripleIntegral α ε / ((α ^ 3 / 2) * ε ^ (3 / 2 * α)) → -Real.Gamma (-α / 2) ^ 3`. -/
lemma tendsto_triangleTripleIntegral_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦ triangleTripleIntegral α ε / ((α ^ 3 / 2) * ε ^ (3 / 2 * α)))
      (𝓝[>] 0) (𝓝 (-Real.Gamma (-α / 2) ^ 3)) := by
  have hhalf3 : Tendsto (fun ε : ℝ ↦
      ((α ^ 3 / 2) * (halfOrderIntegral α ε) ^ 3) / ((α ^ 3 / 2) * ε ^ (3 / 2 * α)))
      (𝓝[>] 0) (𝓝 (-Real.Gamma (-α / 2) ^ 3)) := by
    have hcube := (tendsto_one_sub_exp_pareto_half_div hα0 hα1).pow 3
    rw [show (-Real.Gamma (-α / 2)) ^ 3 = -Real.Gamma (-α / 2) ^ 3 by ring] at hcube
    refine hcube.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpow : (ε ^ (α / 2)) ^ 3 = ε ^ (3 / 2 * α) := by
      rw [← Real.rpow_mul_natCast hε.le]; congr 1; ring
    rw [div_pow, hpow]; field_simp [div_ne_zero (pow_ne_zero 3 hα0.ne') two_ne_zero]
  have herr : Tendsto (fun ε : ℝ ↦
      (triangleTripleIntegral α ε - (α ^ 3 / 2) * (halfOrderIntegral α ε) ^ 3) /
        ((α ^ 3 / 2) * ε ^ (3 / 2 * α)))
      (𝓝[>] 0) (𝓝 0) := by
    have hC_lim : Tendsto (fun ε : ℝ ↦ (6 / (α ^ 3 * (1 - α) ^ 2)) * ε ^ (α / 2))
        (𝓝[>] 0) (𝓝 ((6 / (α ^ 3 * (1 - α) ^ 2)) * (0 : ℝ) ^ (α / 2))) :=
      ((Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα0).le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul _
    rw [Real.zero_rpow (half_pos hα0).ne', mul_zero] at hC_lim
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden_pos : 0 < (α ^ 3 / 2) * ε ^ (3 / 2 * α) :=
      mul_pos (by positivity : 0 < α ^ 3 / 2) (Real.rpow_pos_of_pos hε (3 / 2 * α))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    refine (div_le_div_of_nonneg_right (triangleTripleIntegral_error_bound hα0 hα1 hε)
      hden_pos.le).trans_eq ?_
    have hpow : ε ^ (2 * α) / ε ^ (3 / 2 * α) = ε ^ (α / 2) := by
      rw [← Real.rpow_sub hε]; congr 1; ring
    have ha_ne : (1 - α : ℝ) ≠ 0 := by linarith
    rw [show (3 / (1 - α) ^ 2) * ε ^ (2 * α) / ((α ^ 3 / 2) * ε ^ (3 / 2 * α)) =
        (6 / (α ^ 3 * (1 - α) ^ 2)) * (ε ^ (2 * α) / ε ^ (3 / 2 * α)) by
      field_simp [hα0.ne', ha_ne]; ring, hpow]
  have hsum := hhalf3.add herr; rw [add_zero] at hsum
  exact hsum.congr fun ε ↦ by ring

/-! ### 2. Theorem 2(iii) — Average Number of Triangles -/

/-- Asymptotic expected single-vertex triangle count for fixed `n ≥ 3`:
`E[Δ_n(i)] ~ -((n - 1)(n - 2) / 12) * α^3 * Γ(-α/2)^3 * ε^(3/2 * α)` as `ε → 0⁺`. -/
theorem theorem2_iii_fixed_n {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : Fin n) :
    (fun ε : ℝ ↦ ∫ G, vertexTriangles G i ∂(inhomogeneousGraphMeasure n α ε)) ~[𝓝[>] 0]
      (fun ε : ℝ ↦ -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * ε ^ (3 / 2 * α) *
        ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ)) := by
  have hG3_pos := neg_gamma_neg_half_cube_pos hα0 hα1
  have hG3_ne : Real.Gamma (-α / 2) ^ 3 ≠ 0 := fun h ↦ by
    rw [h, neg_zero] at hG3_pos; exact lt_irrefl 0 hG3_pos
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
      (pow_ne_zero 3 hα0.ne') (by norm_num))) hG3_ne) (Real.rpow_pos_of_pos hε _).ne')
      (mul_ne_zero hn1 hn2)
  have heq : (fun ε : ℝ ↦
      (∫ G, vertexTriangles G i ∂(inhomogeneousGraphMeasure n α ε)) /
        (-(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * ε ^ (3 / 2 * α) *
          ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (triangleTripleIntegral α ε / ((α ^ 3 / 2) * ε ^ (3 / 2 * α))) /
        (-Real.Gamma (-α / 2) ^ 3)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [integral_inhomogeneousGraphMeasure_vertexTriangles hα0 hε.le i,
      ← triangleTripleIntegral_def]
    field_simp [hn1, hn2, hα0.ne', (Real.rpow_pos_of_pos hε _).ne', hG3_ne]; ring
  refine Tendsto.congr' heq.symm ?_
  have hdiv := (tendsto_triangleTripleIntegral_div hα0 hα1).div_const (-Real.Gamma (-α / 2) ^ 3)
  rw [div_self hG3_pos.ne'] at hdiv; exact hdiv

/-- Asymptotic expected single-vertex triangle count for any positive sequence `ε n → 0`:
`E[Δ_n(i_n)] ~ -(α^3 / 12) * Γ(-α/2)^3 * ε_n^(3/2 * α) * n^2`. -/
theorem theorem2_iii_seq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexTriangles G (i n hn) ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) ~[atTop]
      (fun n : ℕ ↦ -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * (ε n) ^ (3 / 2 * α) *
        (n : ℝ) ^ 2) := by
  have hG3_pos := neg_gamma_neg_half_cube_pos hα0 hα1
  have hG3_ne : Real.Gamma (-α / 2) ^ 3 ≠ 0 := fun h ↦ by
    rw [h, neg_zero] at hG3_pos; exact lt_irrefl 0 hG3_pos
  rw [isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
      (pow_ne_zero 3 hα0.ne') (by norm_num))) hG3_ne) (Real.rpow_pos_of_pos hεn _).ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  have hI₃_lim := (tendsto_triangleTripleIntegral_div hα0 hα1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _
      hε_tendsto hε_pos)
  have hlim : Tendsto (fun n : ℕ ↦
      (((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) *
        ((triangleTripleIntegral α (ε n) / ((α ^ 3 / 2) * (ε n) ^ (3 / 2 * α))) /
          (-Real.Gamma (-α / 2) ^ 3)))
      atTop (𝓝 (1 * (-Real.Gamma (-α / 2) ^ 3 / (-Real.Gamma (-α / 2) ^ 3)))) :=
    tendsto_sub_one_mul_sub_two_div_sq.mul (hI₃_lim.div_const (-Real.Gamma (-α / 2) ^ 3))
  rw [div_self hG3_pos.ne', one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [dite_eq_left (by omega : 0 < n),
    integral_inhomogeneousGraphMeasure_vertexTriangles hα0 hεn.le (i n (by omega)),
    ← triangleTripleIntegral_def]
  field_simp [hn_ne, hα0.ne', (Real.rpow_pos_of_pos hεn _).ne', hG3_ne]; ring

private lemma rpow_crit_tri_eq {α : ℝ} (hα : 0 < α) {n : ℕ} :
    ((n : ℝ) ^ (-1 / α)) ^ (3 / 2 * α) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show (-1 / α) * (3 / 2 * α) = -3 / 2 by
    field_simp [hα.ne']]

/-- Asymptotic expected single-vertex triangle count at the critical scaling `ε_n = n ^ (-1 / α)`:
`E[Δ_n(i_n)] ~ -(α^3 / 12) * Γ(-α/2)^3 * √n`. -/
theorem theorem2_iii_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) ~[atTop]
      (fun n : ℕ ↦ -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * Real.sqrt (n : ℝ)) := by
  have hseq := theorem2_iii_seq hα0 hα1 (ε := fun n : ℕ ↦ (n : ℝ) ^ (-1 / α))
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (tendsto_crit_eps_zero hα0) i
  refine hseq.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rpow_crit_tri_eq hα0, Real.sqrt_eq_rpow]
  have hpow : (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]; congr 1; norm_num
  rw [mul_assoc (-(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3), hpow]

/-- Asymptotic expected total triangles `Δ_n = ∑ i, Δ_n(i)` at `ε_n = n ^ (-1 / α)`:
`E[Δ_n] ~ -(α^3 / 12) * Γ(-α/2)^3 * n ^ (3 / 2 : ℝ)`. -/
theorem theorem2_iii_totalTriangles_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun n : ℕ ↦
        ∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) ~[atTop]
      (fun n : ℕ ↦ -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hvert := theorem2_iii_critical hα0 hα1 (fun n hn ↦ ⟨0, hn⟩)
  have heq : (fun n : ℕ ↦
        ∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) =ᶠ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * if hn : 0 < n then
        ∫ G, vertexTriangles G ⟨0, hn⟩
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hε_nn : 0 ≤ (n : ℝ) ^ (-1 / α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [dite_eq_left (by omega : 0 < n),
      integral_inhomogeneousGraphMeasure_totalTriangles hα0 hε_nn,
      integral_inhomogeneousGraphMeasure_vertexTriangles hα0 hε_nn ⟨0, hn⟩]; ring
  refine (IsEquivalent.refl.mul hvert).congr_left heq.symm |>.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; congr 1; norm_num
  calc (n : ℝ) * (-(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * Real.sqrt (n : ℝ))
      = -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ = -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow]

private lemma isTheta_and_asymp_of_tendsto_div {β : Type*} {l : Filter β} [l.NeBot]
    {f g : β → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ᶠ x in l, g x ≠ 0)
    (hlim : Tendsto (fun x ↦ f x / g x) l (𝓝 L)) :
    f =Θ[l] g ∧ ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ c₁ ≤ Filter.liminf (fun x ↦ f x / g x) l ∧
      Filter.liminf (fun x ↦ f x / g x) l ≤ Filter.limsup (fun x ↦ f x / g x) l ∧
      Filter.limsup (fun x ↦ f x / g x) l ≤ C₂ := by
  have heqv : f ~[l] fun x ↦ L * g x := by
    rw [isEquivalent_iff_tendsto_one (hg.mono fun x hx ↦ mul_ne_zero hL.ne' hx)]
    have hdiv := hlim.div_const L
    rw [div_self hL.ne'] at hdiv
    exact hdiv.congr' (hg.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field_simp [hL.ne', hx])
  exact ⟨(Asymptotics.isTheta_const_mul_right hL.ne').mp heqv.isTheta,
    L, L, hL, hL, hlim.liminf_eq.ge, by rw [hlim.liminf_eq, hlim.limsup_eq], hlim.limsup_eq.le⟩

private lemma isTheta_and_asymp_of_const_mul_eqv {β : Type*} {l : Filter β} [l.NeBot]
    {f g : β → ℝ} {L : ℝ} (hL : 0 < L) (hg : ∀ᶠ x in l, g x ≠ 0)
    (h : f ~[l] fun x ↦ L * g x) :
    f =Θ[l] g ∧ ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ c₁ ≤ Filter.liminf (fun x ↦ f x / g x) l ∧
      Filter.liminf (fun x ↦ f x / g x) l ≤ Filter.limsup (fun x ↦ f x / g x) l ∧
      Filter.limsup (fun x ↦ f x / g x) l ≤ C₂ := by
  have h1 := (isEquivalent_iff_tendsto_one (hg.mono fun x hx ↦ mul_ne_zero hL.ne' hx)).mp h
  have hlim : Tendsto (fun x ↦ f x / g x) l (𝓝 L) := by
    have hmul : Tendsto (fun x ↦ f x / g x) l (𝓝 (L * 1)) := (h1.const_mul L).congr'
      (hg.mono fun x hx ↦ by dsimp only [Pi.div_apply]; field_simp [hL.ne', hx])
    rwa [mul_one] at hmul
  exact isTheta_and_asymp_of_tendsto_div hL hg hlim

/-- Exact-order (`\asymp`) expected single-vertex triangle count for fixed `n ≥ 3` as
`ε → 0⁺`: `E[Δ_n(i)] ≍ ε ^ (3 / 2 * α) * n ^ 2`. -/
theorem theorem2_iii_fixed_n_asymp {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : Fin n) :
    (fun ε : ℝ ↦ ∫ G, vertexTriangles G i ∂(inhomogeneousGraphMeasure n α ε)) =Θ[𝓝[>] 0]
        (fun ε : ℝ ↦ ε ^ (3 / 2 * α) * (n : ℝ) ^ 2) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun ε : ℝ ↦ (∫ G, vertexTriangles G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ (3 / 2 * α) * (n : ℝ) ^ 2)) (𝓝[>] 0) ∧
        Filter.liminf (fun ε : ℝ ↦ (∫ G, vertexTriangles G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ (3 / 2 * α) * (n : ℝ) ^ 2)) (𝓝[>] 0) ≤
        Filter.limsup (fun ε : ℝ ↦ (∫ G, vertexTriangles G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ (3 / 2 * α) * (n : ℝ) ^ 2)) (𝓝[>] 0) ∧
        Filter.limsup (fun ε : ℝ ↦ (∫ G, vertexTriangles G i
          ∂(inhomogeneousGraphMeasure n α ε)) / (ε ^ (3 / 2 * α) * (n : ℝ) ^ 2)) (𝓝[>] 0) ≤
          C₂ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : ℝ := ((n - 1 : ℕ) * (n - 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 *
    (α ^ 3 / 12 * (-Real.Gamma (-α / 2) ^ 3))
  have hL : 0 < L := by
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG3 := neg_gamma_neg_half_cube_pos hα0 hα1
    positivity
  refine isTheta_and_asymp_of_const_mul_eqv hL
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      mul_ne_zero (Real.rpow_pos_of_pos hε _).ne' (pow_ne_zero 2 hn_ne))
    ((theorem2_iii_fixed_n hn hα0 hα1 i).congr_right (Eventually.of_forall fun ε ↦ by
      dsimp only [L]; field_simp [hn_ne]))

/-- Exact-order (`\asymp`) expected single-vertex triangle count for any positive sequence
`ε n → 0`: `E[Δ_n(i_n)] ≍ (ε n) ^ (3 / 2 * α) * n ^ 2`. -/
theorem theorem2_iii_seq_asymp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then
        ∫ G, vertexTriangles G (i n hn) ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) =Θ[atTop]
        (fun n : ℕ ↦ (ε n) ^ (3 / 2 * α) * (n : ℝ) ^ 2) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) /
          ((ε n) ^ (3 / 2 * α) * (n : ℝ) ^ 2)) atTop ∧
        Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) /
          ((ε n) ^ (3 / 2 * α) * (n : ℝ) ^ 2)) atTop ≤
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) /
          ((ε n) ^ (3 / 2 * α) * (n : ℝ) ^ 2)) atTop ∧
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α (ε n)) else 0) /
          ((ε n) ^ (3 / 2 * α) * (n : ℝ) ^ 2)) atTop ≤ C₂ := by
  let L : ℝ := α ^ 3 / 12 * (-Real.Gamma (-α / 2) ^ 3)
  have hL : 0 < L := by have hG3 := neg_gamma_neg_half_cube_pos hα0 hα1; positivity
  refine isTheta_and_asymp_of_const_mul_eqv hL ?_
    ((theorem2_iii_seq hα0 hα1 hε_pos hε_tendsto i).congr_right
      (Eventually.of_forall fun n ↦ by dsimp only [L]; ring))
  filter_upwards [hε_pos, eventually_ge_atTop 1] with n hεn hn
  exact mul_ne_zero (Real.rpow_pos_of_pos hεn _).ne'
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))

/-- Exact-order (`\asymp`) expected single-vertex triangle count at the critical scaling
`ε_n = n ^ (-1 / α)`: `E[Δ_n(i_n)] ≍ √n`. -/
theorem theorem2_iii_critical_asymp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n, 0 < n → Fin n) :
    (fun n : ℕ ↦ if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
        ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) =Θ[atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) /
          Real.sqrt (n : ℝ)) atTop ∧
        Filter.liminf (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) /
          Real.sqrt (n : ℝ)) atTop ≤
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) /
          Real.sqrt (n : ℝ)) atTop ∧
        Filter.limsup (fun n : ℕ ↦ (if hn : 0 < n then ∫ G, vertexTriangles G (i n hn)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) else 0) /
          Real.sqrt (n : ℝ)) atTop ≤ C₂ := by
  let L : ℝ := α ^ 3 / 12 * (-Real.Gamma (-α / 2) ^ 3)
  have hL : 0 < L := by have hG3 := neg_gamma_neg_half_cube_pos hα0 hα1; positivity
  refine isTheta_and_asymp_of_const_mul_eqv hL ?_
    ((theorem2_iii_critical hα0 hα1 i).congr_right
      (Eventually.of_forall fun n ↦ by dsimp only [L]; ring))
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'

/-! ### 3. Remark 3 — Annealed Clustering Ratio -/

private lemma clusteringRatio_limit_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < -Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α) :=
  div_pos (neg_gamma_neg_half_cube_pos hα0 hα1)
    (mul_pos (by norm_num) (wedgeAsympConst_pos hα0 hα1))

/-- Annealed clustering ratio limit for fixed `n ≥ 3`:
`E[Δ_n] / E[W_n] / ε^(α / 2) → -Γ(-α / 2)^3 / (6 * wedgeAsympConst α)` as `ε → 0⁺`. -/
theorem remark3_clustering_ratio {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε)) / ε ^ (α / 2))
      (𝓝[>] 0) (𝓝 (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio := ((tendsto_triangleTripleIntegral_div hα0 hα1).div
    (tendsto_wedgePairIntegral_div hα0 hα1) (wedgeAsympConst_pos hα0 hα1).ne').div_const 6
  rw [show (-Real.Gamma (-α / 2) ^ 3 / wedgeAsympConst α) / 6 =
    -Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α) by ring] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]
  rw [integral_inhomogeneousGraphMeasure_totalTriangles hα0 hε.le,
    integral_inhomogeneousGraphMeasure_totalWedges hα0 hε.le, ← triangleTripleIntegral_def,
    show ε ^ (3 / 2 * α) = ε ^ α * ε ^ (α / 2) by rw [← Real.rpow_add hε]; congr 1; ring]
  field_simp [hn0, hn1, hn2, hα0.ne',
    (Real.rpow_pos_of_pos hε α).ne', (Real.rpow_pos_of_pos hε (α / 2)).ne']

/-- Exact-order (`\asymp`) annealed clustering ratio for fixed `n ≥ 3` as `ε → 0⁺`:
`E[Δ_n] / E[W_n] ≍ ε ^ (α / 2)`. -/
theorem remark3_clustering_ratio_asymp {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (fun ε : ℝ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε))) =Θ[𝓝[>] 0]
        (fun ε : ℝ ↦ ε ^ (α / 2)) ∧
      ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
        c₁ ≤ Filter.liminf (fun ε : ℝ ↦
          (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
            (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε)) / ε ^ (α / 2)) (𝓝[>] 0) ∧
        Filter.liminf (fun ε : ℝ ↦
          (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
            (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε)) / ε ^ (α / 2)) (𝓝[>] 0) ≤
        Filter.limsup (fun ε : ℝ ↦
          (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
            (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε)) / ε ^ (α / 2)) (𝓝[>] 0) ∧
        Filter.limsup (fun ε : ℝ ↦
          (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ε)) /
            (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ε)) / ε ^ (α / 2)) (𝓝[>] 0) ≤
          C₂ :=
  isTheta_and_asymp_of_tendsto_div (clusteringRatio_limit_pos hα0 hα1)
    (eventually_mem_nhdsWithin.mono fun _ (hε : 0 < _) ↦ (Real.rpow_pos_of_pos hε _).ne')
    (remark3_clustering_ratio hn hα0 hα1)

/-- Annealed clustering ratio limit and `Θ`-scaling for any positive sequence `ε n → 0`:
`E[Δ_n] / E[W_n] / (ε_n)^(α / 2)` converges to `-Γ(-α / 2)^3 / (6 * wedgeAsympConst α)`, and
hence `E[Δ_n] / E[W_n] =Θ[atTop] (ε_n)^(α / 2)`. -/
theorem remark3_clustering_ratio_seq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α (ε n))) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α (ε n))) / (ε n) ^ (α / 2))
      atTop (𝓝 (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α))) ∧
    (fun n : ℕ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α (ε n))) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α (ε n)))) =Θ[atTop]
      (fun n : ℕ ↦ (ε n) ^ (α / 2)) := by
  have hI₃ := (tendsto_triangleTripleIntegral_div hα0 hα1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _
      hε_tendsto hε_pos)
  have hI₂ := (tendsto_wedgePairIntegral_div hα0 hα1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _
      hε_tendsto hε_pos)
  have hlim : Tendsto (fun n : ℕ ↦
      (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α (ε n))) /
        (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α (ε n))) / (ε n) ^ (α / 2))
      atTop (𝓝 (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α))) := by
    have hr := (hI₃.div hI₂ (wedgeAsympConst_pos hα0 hα1).ne').div_const 6
    rw [show (-Real.Gamma (-α / 2) ^ 3 / wedgeAsympConst α) / 6 =
      -Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α) by ring] at hr
    refine hr.congr' ?_
    filter_upwards [hε_pos, eventually_ge_atTop 3] with n hεn hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [integral_inhomogeneousGraphMeasure_totalTriangles hα0 hεn.le,
      integral_inhomogeneousGraphMeasure_totalWedges hα0 hεn.le, ← triangleTripleIntegral_def,
      show (ε n) ^ (3 / 2 * α) = (ε n) ^ α * (ε n) ^ (α / 2) by
        rw [← Real.rpow_add hεn]; congr 1; ring]
    field_simp [hn0, hn1, hn2, hα0.ne',
      (Real.rpow_pos_of_pos hεn α).ne', (Real.rpow_pos_of_pos hεn (α / 2)).ne']
  refine ⟨hlim, ?_⟩
  have hL_pos := clusteringRatio_limit_pos hα0 hα1
  have heq : (fun n : ℕ ↦
      (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α (ε n))) /
        (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α (ε n)))) ~[atTop]
      (fun n : ℕ ↦ (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α)) * (ε n) ^ (α / 2)) := by
    rw [isEquivalent_iff_tendsto_one]
    · have hdiv := hlim.div_const (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α))
      rw [div_self hL_pos.ne'] at hdiv
      exact hdiv.congr fun n ↦ by dsimp only [Pi.div_apply]; ring
    · filter_upwards [hε_pos] with n hεn
      exact mul_ne_zero hL_pos.ne' (Real.rpow_pos_of_pos hεn (α / 2)).ne'
  exact heq.isTheta.trans
    ((Asymptotics.isTheta_const_mul_left hL_pos.ne').mpr Asymptotics.isTheta_rfl)

/-- Annealed clustering ratio limit and `Θ`-scaling at the critical scaling
`ε_n = n ^ (-1 / α)`: `E[Δ_n] / E[W_n] / n ^ (-1 / 2 : ℝ)` converges to
`-Γ(-α / 2)^3 / (6 * wedgeAsympConst α)`, and `E[Δ_n] / E[W_n] =Θ[atTop] n ^ (-1 / 2 : ℝ)`. -/
theorem remark3_clustering_ratio_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
            (n : ℝ) ^ (-1 / 2 : ℝ))
      atTop (𝓝 (-Real.Gamma (-α / 2) ^ 3 / (6 * wedgeAsympConst α))) ∧
    (fun n : ℕ ↦
        (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
          (∫ G, totalWedges G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))))) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hseq := remark3_clustering_ratio_seq hα0 hα1 (ε := fun n : ℕ ↦ (n : ℝ) ^ (-1 / α))
    (by filter_upwards [eventually_ge_atTop 1] with n hn
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (tendsto_crit_eps_zero hα0)
  have hpow : ∀ n : ℕ, ((n : ℝ) ^ (-1 / α)) ^ (α / 2) = (n : ℝ) ^ (-1 / 2 : ℝ) := fun n ↦ by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), show (-1 / α) * (α / 2) = -1 / 2 by
      field_simp [hα0.ne']]
  simp_rw [hpow] at hseq; exact hseq

end Papers.arxiv_2212_08462
