module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Schwartz Seminorm Functionals and Radial Decay Integrability

Auxiliary weighted $C^k$ functional estimates and radial integrability on
finite-dimensional real inner product spaces for Section 3 of M. N. Demchenko,
*Asymptotic properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `schwartzFunctional_nonneg`, `bddAbove_schwartzFunctional`,
  `norm_iteratedFDeriv_le_schwartzFunctional`: finiteness and pointwise control of $|F|_{k,p}$
  on Schwartz functions.
- `integrable_one_add_abs_rpow_neg`, `integrable_one_add_norm_rpow_neg`: Lebesgue integrability of
  $(1 + \|x\|)^{-(\dim E + 1)}$ on any finite-dimensional real inner product space $E$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`):
  - `\label{Fkp}`: `schwartzFunctional_nonneg`, `bddAbove_schwartzFunctional`,
    `norm_iteratedFDeriv_le_schwartzFunctional`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace SchwartzMap

section SchwartzFunctionalBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise weighted derivative bound for a Schwartz function. -/
lemma norm_one_add_pow_mul_iteratedFDeriv_le (F : 𝓢(E, ℂ)) (j p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j F x‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := F.decay 0 j
  obtain ⟨Cp, hCp, hp⟩ := F.decay p j
  refine ⟨2 ^ p * (C₀ + Cp), by positivity, fun x ↦ ?_⟩
  have h1 : (1 + ‖x‖) ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ p ≤ (1 + 1 : ℝ) ^ p := by gcongr
        _ = 2 ^ p * 1 := by norm_num
        _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith [pow_nonneg (norm_nonneg x) p]
    · push Not at hx
      calc (1 + ‖x‖) ^ p ≤ (‖x‖ + ‖x‖) ^ p := by gcongr
        _ = 2 ^ p * ‖x‖ ^ p := by ring
        _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith
  calc (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j F x‖
      ≤ 2 ^ p * (1 + ‖x‖ ^ p) * ‖iteratedFDeriv ℝ j F x‖ := by gcongr
    _ = 2 ^ p * (‖x‖ ^ 0 * ‖iteratedFDeriv ℝ j F x‖ + ‖x‖ ^ p * ‖iteratedFDeriv ℝ j F x‖) := by
        simp; ring
    _ ≤ 2 ^ p * (C₀ + Cp) := by
        have h0x := h0 x
        have hpx := hp x
        gcongr

/-- The weighted $C^k$ functional $|F|_{k, p}$ is nonnegative on any Schwartz function. -/
theorem schwartzFunctional_nonneg (k p : ℕ) (F : 𝓢(E, ℂ)) :
    0 ≤ schwartzFunctional k p F := by
  rw [schwartzFunctional_def]
  apply Real.iSup_nonneg
  intro j
  apply Real.iSup_nonneg
  intro x
  positivity

/-- Upper bound witness for the nested supremum defining `schwartzFunctional`. -/
theorem bddAbove_schwartzFunctional (k p : ℕ) (F : 𝓢(E, ℂ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j : Fin (k + 1)) (x : E),
      (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j.1 F x‖ ≤ B := by
  classical
  choose C hC_pos hC using fun j : Fin (k + 1) ↦ norm_one_add_pow_mul_iteratedFDeriv_le F j.1 p
  let B : ℝ := 1 + ∑ j : Fin (k + 1), C j
  have hsum : 0 ≤ ∑ j : Fin (k + 1), C j := Finset.sum_nonneg fun j _ ↦ (hC_pos j).le
  refine ⟨B, by dsimp only [B]; linarith, fun j x ↦ ?_⟩
  have hj : C j ≤ ∑ i : Fin (k + 1), C i :=
    Finset.single_le_sum (fun i _ ↦ (hC_pos i).le) (Finset.mem_univ j)
  linarith [hC j x]

/-- Pointwise derivative domination by `schwartzFunctional`. -/
theorem norm_iteratedFDeriv_le_schwartzFunctional (F : 𝓢(E, ℂ)) {j k : ℕ} (hj : j ≤ k)
    (p : ℕ) (x : E) :
    (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j F x‖ ≤ schwartzFunctional k p F := by
  obtain ⟨B, _, hB⟩ := bddAbove_schwartzFunctional k p F
  let jf : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hinner : BddAbove (range fun y : E ↦ (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ jf.1 F y‖) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact hB jf y⟩
  have houter : BddAbove (range fun i : Fin (k + 1) ↦
      ⨆ y : E, (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i.1 F y‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ciSup_le fun y ↦ hB i y
  calc (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j F x‖
      ≤ ⨆ y : E, (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ jf.1 F y‖ := le_ciSup hinner x
    _ ≤ ⨆ i : Fin (k + 1), ⨆ y : E, (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i.1 F y‖ :=
        le_ciSup houter jf

/-- Pointwise value domination by `schwartzFunctional`. -/
theorem norm_apply_le_schwartzFunctional (F : 𝓢(E, ℂ)) (k p : ℕ) (x : E) :
    (1 + ‖x‖) ^ p * ‖F x‖ ≤ schwartzFunctional k p F := by
  simpa using norm_iteratedFDeriv_le_schwartzFunctional F (Nat.zero_le k) p x

/-- Operator norm of `fderiv ℝ F x` is bounded by `‖iteratedFDeriv ℝ 1 F x‖`. -/
lemma norm_fderiv_le_norm_iteratedFDeriv_one (F : 𝓢(E, ℂ)) (x : E) :
    ‖fderiv ℝ F x‖ ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : fderiv ℝ F x v = iteratedFDeriv ℝ 1 F x ![v] := by
    simp [iteratedFDeriv_one_apply]
  have hv_norm : ‖(![v] : Fin 1 → E)‖ = ‖v‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ by fin_cases i; simp)
      (by simpa using norm_le_pi_norm (![v] : Fin 1 → E) 0)
  rw [hv]
  simpa [hv_norm] using ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 F x) ![v]

/-- Pointwise first-derivative domination by `schwartzFunctional`. -/
theorem norm_fderiv_le_schwartzFunctional (F : 𝓢(E, ℂ)) {k : ℕ} (hk : 1 ≤ k) (p : ℕ) (x : E) :
    (1 + ‖x‖) ^ p * ‖fderiv ℝ F x‖ ≤ schwartzFunctional k p F := by
  calc (1 + ‖x‖) ^ p * ‖fderiv ℝ F x‖
      ≤ (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ 1 F x‖ := by
        gcongr
        exact norm_fderiv_le_norm_iteratedFDeriv_one F x
    _ ≤ schwartzFunctional k p F :=
        norm_iteratedFDeriv_le_schwartzFunctional F hk p x

end SchwartzFunctionalBounds

section RadialDecayIntegrability

/-- One-dimensional integrability of `(1 + |t|) ^ (-r)` for `1 < r`. -/
lemma integrable_one_add_abs_rpow_neg {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-r)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|) ^ (-r)) :=
    Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by simp; linarith [abs_nonneg t])
  have hpos : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-r)) (Ioi 0) volume := by
    have hIoi1 : Integrable (Ioi (1 : ℝ) |>.indicator fun u : ℝ ↦ u ^ (-r)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -r < -1) zero_lt_one).integrable_indicator
        measurableSet_Ioi
    have hshift : Integrable (fun t : ℝ ↦ (Ioi (1 : ℝ) |>.indicator fun u : ℝ ↦ u ^ (-r)) (t + 1))
        volume := hIoi1.comp_add_right 1
    have h1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-r)) (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hshift.congr (ae_of_all _ fun t ↦ ?_)
      by_cases ht : 0 < t
      · have ht1 : 1 < t + 1 := by linarith
        simp [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr ht1), add_comm]
      · have ht1 : ¬ 1 < t + 1 := by linarith
        simp [indicator_of_notMem (mt mem_Ioi.mp ht), indicator_of_notMem (mt mem_Ioi.mp ht1)]
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  have hneg : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-r)) (Iio 0) volume := by
    have hcomp := hpos.comp_neg
    simp only [Set.neg_Ioi, neg_zero] at hcomp
    refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    simp [abs_of_neg ht]
  have hunion : (Iio (0 : ℝ) ∪ Ioi 0) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} := by
      ext t; simp
    rw [ae_eq_univ, hcompl]
    simp
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae hunion]
  exact hneg.union hpos

/-- On any finite-dimensional real inner product space $E$, $(1 + \|x\|)^{-(\dim E + 1)}$ is
Lebesgue integrable. -/
theorem integrable_one_add_norm_rpow_neg (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) volume := by
  set d' := Module.finrank ℝ E
  by_cases hd' : d' = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd'
    have hfin : IsFiniteMeasure (volume : Measure E) := by
      refine ⟨?_⟩
      have huniv : (univ : Set E) ⊆ closedBall (0 : E) 1 := fun x _ ↦ by
        rw [Subsingleton.elim x 0]; simp
      exact (measure_mono huniv).trans_lt measure_closedBall_lt_top
    have hcont : Continuous (fun x : E ↦ (1 + ‖x‖) ^ (-((d' + 1 : ℕ) : ℝ))) :=
      Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by simp; linarith [norm_nonneg x])
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hd'_pos : 0 < d' := Nat.pos_of_ne_zero hd'
    let b := stdOrthonormalBasis ℝ E
    have hmp := b.measurePreserving_repr_symm
    let e := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d')).symm
    rw [← hmp.integrable_comp_emb b.repr.symm.toHomeomorph.measurableEmbedding]
    rw [← e.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d' → ℝ)).measurableEmbedding]
    set q : ℝ := 1 + 1 / (d' : ℝ)
    have hq : 1 < q := by
      dsimp only [q]
      have : 0 < 1 / (d' : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd'_pos)
      linarith
    have hprod_int : Integrable (fun y : Fin d' → ℝ ↦ ∏ i : Fin d', (1 + |y i|) ^ (-q))
        volume :=
      Integrable.fintype_prod (μ := fun _ : Fin d' ↦ (volume : Measure ℝ))
        (fun _ : Fin d' ↦ integrable_one_add_abs_rpow_neg hq)
    have hmeas_lhs : AEStronglyMeasurable
        (((fun x : E ↦ (1 + ‖x‖) ^ (-((d' + 1 : ℕ) : ℝ))) ∘ b.repr.symm) ∘
          (MeasurableEquiv.toLp 2 (Fin d' → ℝ))) volume := by
      have hcont : Continuous
          (((fun x : E ↦ (1 + ‖x‖) ^ (-((d' + 1 : ℕ) : ℝ))) ∘ b.repr.symm) ∘
            (MeasurableEquiv.toLp 2 (Fin d' → ℝ))) := by
        refine Continuous.rpow_const ?_ fun _ ↦ Or.inl (by
          simp only [MeasurableEquiv.toLp_apply, norm_map, ne_eq]
          positivity)
        exact continuous_const.add
          (continuous_norm.comp
            (b.repr.symm.continuous.comp (EuclideanSpace.equiv (Fin d') ℝ).symm.continuous))
      exact hcont.aestronglyMeasurable
    refine hprod_int.mono' hmeas_lhs (ae_of_all _ fun y ↦ ?_)
    have hnorm_ge : ‖y‖ ≤ ‖b.repr.symm ((MeasurableEquiv.toLp 2 (Fin d' → ℝ)) y)‖ := by
      rw [b.repr.symm.norm_map]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        PiLp.norm_apply_le ((MeasurableEquiv.toLp 2 (Fin d' → ℝ)) y) i
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    have hprod_le : ∏ i : Fin d', (1 + |y i|) ^ q ≤ (1 + ‖y‖) ^ ((d' + 1 : ℕ) : ℝ) := by
      have hcoord : ∀ i : Fin d', (1 + |y i|) ^ q ≤ (1 + ‖y‖) ^ q := fun i ↦ by
        gcongr
        exact norm_le_pi_norm y i
      have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd'
      calc ∏ i : Fin d', (1 + |y i|) ^ q
          ≤ ∏ _ : Fin d', (1 + ‖y‖) ^ q := by
            gcongr with i _
            exact norm_le_pi_norm y i
        _ = ((1 + ‖y‖) ^ q) ^ d' := by simp
        _ = (1 + ‖y‖) ^ (q * (d' : ℝ)) := (Real.rpow_mul_natCast (by positivity) q d').symm
        _ = (1 + ‖y‖) ^ ((d' + 1 : ℕ) : ℝ) := by
            congr 1
            push_cast
            dsimp only [q]
            field_simp [hd'_ne]
    rw [Real.rpow_neg (by positivity)]
    have hprod_inv : (∏ i : Fin d', (1 + |y i|) ^ q)⁻¹ = ∏ i : Fin d', (1 + |y i|) ^ (-q) := by
      rw [← Finset.prod_inv_distrib]
      congr 1 with i
      rw [Real.rpow_neg (by positivity)]
    rw [← hprod_inv]
    have hpow_le : (1 + ‖y‖) ^ ((d' + 1 : ℕ) : ℝ) ≤
        (1 + ‖b.repr.symm ((MeasurableEquiv.toLp 2 (Fin d' → ℝ)) y)‖) ^
          ((d' + 1 : ℕ) : ℝ) := by gcongr
    exact (inv_anti₀ (by positivity) hpow_le).trans (inv_anti₀ (by positivity) hprod_le)

end RadialDecayIntegrability

end Papers.arxiv_2210_17413
