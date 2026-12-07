module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.CauchyOstrovsky
public import Papers.arxiv_2203_09340.Recurrence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Asymptotics and Algebraic Subtree Leaf Counts

Lean 4 formalization of the pure recurrence, polynomial dominant-root, partial-sum, and
algebraic subtree leaf-count asymptotics of Section 5 (, ,
, `TreeStuff.tex`, lines 1156–1283) together with the algebraic leaf-count
formula sequence `L(j, t)` and its recurrences from Subsection 4.2 (,
, , , ,
, , `TreeStuff.tex`, lines 766–1028) of Nathan Fox,
*Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
(`arXiv:2203.09340v2`).

## Main declarations

* `specCharPolyReal`, `specDomRoot`,
  `one_lt_specDomRoot`,
  `isUniqueSimpleDominantRoot_specCharPolyReal`,
  `eq_specDomRoot_of_max_norm_root`: characteristic polynomial `p(x)` and its
  unique simple dominant positive root `κ > 1`.
* `specDomRoot_pow_le_seq`,
  `hasUniqueSimpleDominantRoot_seqRat`,
  `dominantCoeff_seqRat_pos`, `seq_binet_asymptotics`:
  dominant-root bridge `HasUniqueSimpleDominantRoot a.seqRat κ`, positive leading coefficient
  `B ≥ 1 > 0`, and Binet asymptotics `a_n / κ^n → B`.
* `tendsto_sum_range_div_pow_of_tendsto`,
  `tendsto_sum_Icc_div_pow_of_tendsto`,
  `seq_partialSum_asymptotics`: partial-sum asymptotic lemma
  `(∑ i ≤ n, b i) / κ^n → B (κ / (κ - 1))`.
* `subtreeCountFormula`, `subtreeCountFormulaRat`,
  `subtreeCountFormula_cast_eq`, `subtreeCountFormula_self`,
  `subtreeCountFormula_rec`,
  `subtreeCountFormula_eq_seq_of_order_le`,
  `subtreeCountFormula_zero_right`,
  `subtreeCountFormula_sat_rec`,
  `isSolution_subtreeCountFormula_shift`: algebraic leaf-count sequence
  `L(j, t)` with exact divisibility, recurrences, and shift
  recurrence (–).
* `leafAsymCoeff`, `leafAsymCoeff_zero`, `leafAsymCoeff_eq`,
  `leafAsymCoeff_of_order_le`, `leafAsymCoeff_pos`,
  `subtreeCountFormula_asymptotics`,
  `subtreeCountFormula_partialSum_asymptotics`: fixed-offset leaf-count
  asymptotics `L(t + c, t) / κ^t → B_c` and its partial-sum corollary.

## Source correspondence

* Section 5 (, `TreeStuff.tex`, lines 1156–1199):
  `specCharPolyReal`, `specDomRoot`,
  `one_lt_specDomRoot`,
  `isUniqueSimpleDominantRoot_specCharPolyReal`,
  `eq_specDomRoot_of_max_norm_root`,
  `hasUniqueSimpleDominantRoot_seqRat`,
  `dominantCoeff_seqRat_pos`, `seq_binet_asymptotics`.
* Section 5 (, `TreeStuff.tex`, lines 1209–1228):
  `tendsto_sum_range_div_pow_of_tendsto`,
  `tendsto_sum_Icc_div_pow_of_tendsto`.
* Subsection 4.2 (, , ,
  , , , ,
  `TreeStuff.tex`, lines 766–1028): `subtreeCountFormula`,
  `subtreeCountFormulaRat`, `subtreeCountFormula_self`,
  `subtreeCountFormula_rec`,
  `subtreeCountFormula_eq_seq_of_order_le`,
  `subtreeCountFormula_zero_right`,
  `subtreeCountFormula_sat_rec`,
  `isSolution_subtreeCountFormula_shift`.
* Section 5 (, `TreeStuff.tex`, lines 1246–1283):
  `leafAsymCoeff`, `leafAsymCoeff_zero`, `leafAsymCoeff_eq`,
  `leafAsymCoeff_of_order_le`, `leafAsymCoeff_pos`,
  `subtreeCountFormula_asymptotics`.

## Formalization Notes

*  (`TreeStuff.tex`, line 1016, `arXiv:2203.09340v2`): states "For all
  integers `0 ≤ j ≤ t`, the sequence `(L(j + n, t + n))_{n ≥ 0}` satisfies the recurrence `a`"
  where `L(j, t)` requires `0 ≤ t ≤ j` (matching  on line 944 and the sum
  `∑_{i=t+n+1}^{j+n} λ_i` on line 1021); `isSolution_subtreeCountFormula_shift` and
  `isSolution_subtreeCountFormulaRat_shift` assume `t ≤ j`.
*  (`TreeStuff.tex`, lines 1247, 1259, `arXiv:2203.09340v2`): writes
  `B_{t, c}` in the statement even though the coefficient depends only on `c` (and `a`), and
  writes `B_{t+c, t}` in the `c ≥ k` case prose.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

open Filter Polynomial Topology

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {b : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section CharacteristicPolynomial

/-- Real characteristic polynomial `p(x) = x^k - ∑_{i=1}^k λ_i x^{k-i}` of a linear recurrence
specification `a = [λ_1, ..., λ_k]`. -/
noncomputable def specCharPolyReal (a : LinearRecSpec) : ℝ[X] :=
  Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℝ))

/-- Definitional equality for `specCharPolyReal`. -/
theorem specCharPolyReal_def (a : LinearRecSpec) :
    specCharPolyReal a = Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℝ)) :=
  rfl

/-- `specCharPolyReal a` is monic. -/
@[simp]
theorem specCharPolyReal_monic (a : LinearRecSpec) : (specCharPolyReal a).Monic :=
  Polynomial.monic_cauchyOstrovskyPoly a.order _

/-- `specCharPolyReal a` is nonzero. -/
theorem specCharPolyReal_ne_zero (a : LinearRecSpec) : specCharPolyReal a ≠ 0 :=
  (specCharPolyReal_monic a).ne_zero

/-- Explicit evaluation formula for `specCharPolyReal a`. -/
theorem eval_specCharPolyReal (a : LinearRecSpec) (x : ℝ) :
    (specCharPolyReal a).eval x =
      x ^ a.order - ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) * x ^ (a.order - i) :=
  Polynomial.eval_cauchyOstrovskyPoly a.order _ x

/-- `a.toLinearRecurrence.charPoly` coincides with the rational Cauchy–Ostrovsky polynomial of
`a`. -/
theorem charPoly_toLinearRecurrence_eq_cauchyOstrovskyPoly (a : LinearRecSpec) :
    a.toLinearRecurrence.charPoly =
      Polynomial.cauchyOstrovskyPoly a.order (fun i ↦ (a.coeff i : ℚ)) := by
  rw [a.charPoly_toLinearRecurrence, Polynomial.cauchyOstrovskyPoly_def]

/-- Pushing `a.toLinearRecurrence.charPoly` from `ℚ` to `ℝ` yields `specCharPolyReal a`. -/
@[simp]
theorem map_charPoly_toLinearRecurrence_real (a : LinearRecSpec) :
    a.toLinearRecurrence.charPoly.map (algebraMap ℚ ℝ) = specCharPolyReal a := by
  rw [charPoly_toLinearRecurrence_eq_cauchyOstrovskyPoly, Polynomial.map_cauchyOstrovskyPoly,
    specCharPolyReal_def]
  simp

/-- Pushing `a.toLinearRecurrence.charPoly` from `ℚ` to `ℂ` agrees with pushing
`specCharPolyReal a` from `ℝ` to `ℂ`. -/
@[simp]
theorem map_charPoly_toLinearRecurrence_complex (a : LinearRecSpec) :
    a.toLinearRecurrence.charPoly.map (algebraMap ℚ ℂ) =
      (specCharPolyReal a).map (algebraMap ℝ ℂ) := by
  rw [← map_charPoly_toLinearRecurrence_real, Polynomial.map_map,
    RingHom.ext_rat ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)]

private lemma specCoeff_nonneg (a : LinearRecSpec) :
    ∀ i ∈ Finset.Icc 1 a.order, (0 : ℝ) ≤ (a.coeff i : ℝ) :=
  fun _ _ ↦ Nat.cast_nonneg _

private lemma specCoeff_exists_pos (a : LinearRecSpec) :
    ∃ i ∈ Finset.Icc 1 a.order, (0 : ℝ) < (a.coeff i : ℝ) :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩, Nat.cast_pos.mpr a.coeff_one_pos⟩

private lemma specCoeff_gcd_eq_one (a : LinearRecSpec) :
    ((Finset.Icc 1 a.order).filter (fun i ↦ (0 : ℝ) < (a.coeff i : ℝ))).gcd id = 1 := by
  have hmem : 1 ∈ (Finset.Icc 1 a.order).filter (fun i ↦ (0 : ℝ) < (a.coeff i : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩,
      Nat.cast_pos.mpr a.coeff_one_pos⟩
  exact Nat.dvd_one.mp (Finset.gcd_dvd hmem)

/-- `specCharPolyReal a` admits a unique strictly positive real root, and it is simple. -/
theorem existsUnique_pos_root_specCharPolyReal (a : LinearRecSpec) :
    ∃! κ : ℝ, 0 < κ ∧ (specCharPolyReal a).IsRoot κ ∧
      (specCharPolyReal a).rootMultiplicity κ = 1 :=
  Polynomial.existsUnique_pos_root_cauchyOstrovskyPoly a.order_pos
    (specCoeff_nonneg a) (specCoeff_exists_pos a)

/-- The unique positive simple dominant root `κ > 1` of `specCharPolyReal a`. -/
noncomputable def specDomRoot (a : LinearRecSpec) : ℝ :=
  Classical.choose (existsUnique_pos_root_specCharPolyReal a).exists

private lemma specDomRoot_spec (a : LinearRecSpec) :
    0 < specDomRoot a ∧ (specCharPolyReal a).IsRoot (specDomRoot a) ∧
      (specCharPolyReal a).rootMultiplicity (specDomRoot a) = 1 :=
  Classical.choose_spec (existsUnique_pos_root_specCharPolyReal a).exists

/-- `0 < specDomRoot a`. -/
theorem specDomRoot_pos (a : LinearRecSpec) : 0 < specDomRoot a := (specDomRoot_spec a).1

/-- `specDomRoot a` is a root of `specCharPolyReal a`. -/
theorem isRoot_specDomRoot (a : LinearRecSpec) : (specCharPolyReal a).IsRoot (specDomRoot a) :=
  (specDomRoot_spec a).2.1

/-- `specDomRoot a` is a simple root of `specCharPolyReal a`. -/
theorem rootMultiplicity_specDomRoot (a : LinearRecSpec) :
    (specCharPolyReal a).rootMultiplicity (specDomRoot a) = 1 := (specDomRoot_spec a).2.2

/-- Every strictly positive real root of `specCharPolyReal a` equals `specDomRoot a`. -/
theorem eq_specDomRoot_of_isRoot (a : LinearRecSpec) {r : ℝ} (hr0 : 0 < r)
    (hr : (specCharPolyReal a).IsRoot r) : r = specDomRoot a :=
  Polynomial.eq_of_isRoot_cauchyOstrovskyPoly
    (specCoeff_nonneg a) (specCoeff_exists_pos a) hr0 hr
    (specDomRoot_pos a) (isRoot_specDomRoot a)

/-- **Part of Lemma **: `1 < specDomRoot a`. -/
theorem one_lt_specDomRoot (a : LinearRecSpec) : 1 < specDomRoot a := by
  have hsum : (1 : ℝ) < ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) := by
    have hcast : ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) = (a.totalLambda : ℝ) := by
      rw [a.totalLambda_def, a.bigLambda_def]
      norm_cast
    rw [hcast]
    have h2 : (2 : ℝ) ≤ (a.totalLambda : ℝ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  exact Polynomial.one_lt_of_isRoot_cauchyOstrovskyPoly
    (specCoeff_nonneg a) (specDomRoot_pos a) (isRoot_specDomRoot a) hsum

/-- **Part of Lemma **: `(specDomRoot a : ℂ)` is the unique simple dominant
complex root of `(specCharPolyReal a).map (algebraMap ℝ ℂ)`. -/
theorem isUniqueSimpleDominantRoot_specCharPolyReal (a : LinearRecSpec) :
    ((specCharPolyReal a).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot
      (specDomRoot a : ℂ) :=
  Polynomial.isUniqueSimpleDominantRoot_map_cauchyOstrovskyPoly a.order_pos
    (specCoeff_nonneg a) (specCoeff_exists_pos a) (specCoeff_gcd_eq_one a)
    (specDomRoot_pos a) (isRoot_specDomRoot a)

/-- **Part of Lemma **: any complex root `w` of `specCharPolyReal a` of maximum
modulus equals `(specDomRoot a : ℂ)`. -/
theorem eq_specDomRoot_of_max_norm_root (a : LinearRecSpec) {w : ℂ}
    (hw : ((specCharPolyReal a).map (algebraMap ℝ ℂ)).IsRoot w)
    (hmax : ∀ z : ℂ, ((specCharPolyReal a).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≤ ‖w‖) :
    w = (specDomRoot a : ℂ) := by
  have hdom := isUniqueSimpleDominantRoot_specCharPolyReal a
  by_contra hne
  have hw_set : w ∈ ((specCharPolyReal a).map (algebraMap ℝ ℂ)).rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hdom.ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
    change (((specCharPolyReal a).map (algebraMap ℝ ℂ)).map (RingHom.id ℂ)).eval w = 0
    rw [Polynomial.map_id]
    exact hw.eq_zero
  linarith [hdom.norm_lt hw_set hne, hmax (specDomRoot a : ℂ) hdom.isRoot]

private lemma sum_coeff_mul_specDomRoot_inv_pow (a : LinearRecSpec) :
    ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) * (specDomRoot a ^ i)⁻¹ = 1 := by
  set κ := specDomRoot a
  have hκ0 : κ ≠ 0 := (specDomRoot_pos a).ne'
  have hev := (isRoot_specDomRoot a).eq_zero
  rw [eval_specCharPolyReal, sub_eq_zero] at hev
  have hdiv := congrArg (fun x : ℝ ↦ x / κ ^ a.order) hev
  rw [div_self (pow_ne_zero a.order hκ0), div_eq_mul_inv, Finset.sum_mul] at hdiv
  refine (hdiv.trans (Finset.sum_congr rfl fun i hi ↦ ?_)).symm
  have hio : i ≤ a.order := (Finset.mem_Icc.mp hi).2
  have hpow : κ ^ a.order = κ ^ i * κ ^ (a.order - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hio]
  calc
    (a.coeff i : ℝ) * κ ^ (a.order - i) * (κ ^ a.order)⁻¹
        = (a.coeff i : ℝ) * κ ^ (a.order - i) * ((κ ^ i)⁻¹ * (κ ^ (a.order - i))⁻¹) := by
          rw [hpow, mul_inv, mul_comm (κ ^ i)⁻¹]
    _ = (a.coeff i : ℝ) * (κ ^ i)⁻¹ * (κ ^ (a.order - i) * (κ ^ (a.order - i))⁻¹) := by ring
    _ = (a.coeff i : ℝ) * (κ ^ i)⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero (a.order - i) hκ0), mul_one]

/-- Exponential lower bound `(specDomRoot a) ^ n ≤ a.seq n` for all `n : ℤ`. -/
theorem specDomRoot_zpow_le_seq (a : LinearRecSpec) (n : ℤ) :
    (specDomRoot a) ^ n ≤ (a.seq n : ℝ) := by
  have hκ1 : 1 ≤ specDomRoot a := (one_lt_specDomRoot a).le
  have hκ0 : specDomRoot a ≠ 0 := (specDomRoot_pos a).ne'
  by_cases hn : n ≤ 0
  · rw [a.seq_le_zero hn, Nat.cast_one]
    exact zpow_le_one_of_nonpos₀ hκ1 hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.natAbs, by omega⟩
    clear hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [a.seq_le_zero le_rfl]
      · rw [a.seq_pos_rec (by omega), Nat.cast_sum]
        have hstep : ∀ i ∈ Finset.Icc 1 a.order,
            (specDomRoot a) ^ ((m : ℤ) - (i : ℤ)) ≤ (a.seq ((m : ℤ) - (i : ℤ)) : ℝ) := by
          intro i hi
          by_cases hle : (m : ℤ) - (i : ℤ) ≤ 0
          · rw [a.seq_le_zero hle, Nat.cast_one]; exact zpow_le_one_of_nonpos₀ hκ1 hle
          · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            rw [show (m : ℤ) - (i : ℤ) = (((m : ℤ) - (i : ℤ)).natAbs : ℤ) by omega]
            exact ih _ (by omega)
        have hsum_le :
            ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) * (specDomRoot a) ^ ((m : ℤ) - (i : ℤ)) ≤
              ∑ i ∈ Finset.Icc 1 a.order,
                ((a.coeff i * a.seq ((m : ℤ) - (i : ℤ)) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (hstep i hi) (Nat.cast_nonneg _)
        have hsum_eq :
            ∑ i ∈ Finset.Icc 1 a.order,
                (a.coeff i : ℝ) * (specDomRoot a) ^ ((m : ℤ) - (i : ℤ)) =
              (specDomRoot a) ^ (m : ℤ) := by
          have hterm : ∀ i ∈ Finset.Icc 1 a.order,
              (a.coeff i : ℝ) * (specDomRoot a) ^ ((m : ℤ) - (i : ℤ)) =
                (specDomRoot a) ^ (m : ℤ) * ((a.coeff i : ℝ) * (specDomRoot a ^ i)⁻¹) := by
            intro i _; rw [zpow_sub₀ hκ0, zpow_natCast, zpow_natCast, div_eq_mul_inv]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            sum_coeff_mul_specDomRoot_inv_pow a, mul_one]
        exact hsum_eq.symm.le.trans hsum_le

/-- Exponential lower bound `(specDomRoot a) ^ n ≤ a.seq n` for all `n : ℕ`. -/
theorem specDomRoot_pow_le_seq (a : LinearRecSpec) (n : ℕ) :
    (specDomRoot a) ^ n ≤ (a.seq n : ℝ) := by
  simpa only [zpow_natCast] using specDomRoot_zpow_le_seq a (n : ℤ)

private lemma exists_bound_eval_mul_pow_support (Q : ℂ[X]) {θ : ℂ} {R : ℝ}
    (hR : 0 < R) (hθ : ‖θ‖ < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖Q.eval (n : ℂ) * θ ^ n‖ ≤ B * R ^ n := by
  have hr_nonneg : 0 ≤ ‖θ‖ / R := div_nonneg (norm_nonneg θ) hR.le
  have hr_lt : ‖θ‖ / R < 1 := (div_lt_one hR).mpr hθ
  have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n))
      atTop (nhds 0) := fun j ↦ by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one j hr_nonneg hr_lt).const_mul ‖Q.coeff j‖
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Q.support, ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n)) atTop (nhds 0) := by
    simpa using tendsto_finset_sum' Q.support (fun j _ ↦ hterm j)
  obtain ⟨B, hB⟩ := hsum.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  have hQ_bound : ‖Q.eval (n : ℂ)‖ ≤ ∑ j ∈ Q.support, ‖Q.coeff j‖ * (n : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc
      ‖∑ j ∈ Q.support, Q.coeff j * (n : ℂ) ^ j‖
          ≤ ∑ j ∈ Q.support, ‖Q.coeff j * (n : ℂ) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Q.support, ‖Q.coeff j‖ * (n : ℝ) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hfrac : ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n ≤ max B 0 := by
    have h1 := mul_le_mul_of_nonneg_right hQ_bound (pow_nonneg hr_nonneg n)
    rw [Finset.sum_mul] at h1
    have h2 : ∑ j ∈ Q.support, ‖Q.coeff j‖ * (n : ℝ) ^ j * (‖θ‖ / R) ^ n ≤ B := by
      simpa only [mul_assoc] using hB ⟨n, rfl⟩
    exact (h1.trans h2).trans (le_max_left B 0)
  have hRn : 0 < R ^ n := pow_pos hR n
  calc
    ‖Q.eval (n : ℂ) * θ ^ n‖ = ‖Q.eval (n : ℂ)‖ * ‖θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ = ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n * R ^ n := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hRn.ne']
    _ ≤ max B 0 * R ^ n := mul_le_mul_of_nonneg_right hfrac hRn.le

private lemma minCharPoly_isRoot_specDomRoot (a : LinearRecSpec) :
    ((LinearRecurrence.minCharPoly a.seqRat).map (algebraMap ℚ ℂ)).IsRoot
      (specDomRoot a : ℂ) := by
  classical
  set κ := specDomRoot a
  set M := LinearRecurrence.minCharPoly a.seqRat
  set P : ℂ[X] := M.map (algebraMap ℚ ℂ)
  set Qℂ : ℂ[X] := (specCharPolyReal a).map (algebraMap ℝ ℂ)
  have hcf : LinearRecurrence.IsCFinite a.seqRat := a.isSolution_seqRat.isCFinite
  have hP_dvd : P ∣ Qℂ := by
    have hM := (LinearRecurrence.minCharPoly_dvd_charPoly_iff _ _).mpr a.isSolution_seqRat
    simpa [P, map_charPoly_toLinearRecurrence_complex] using Polynomial.map_dvd (algebraMap ℚ ℂ) hM
  have hQ_dom := isUniqueSimpleDominantRoot_specCharPolyReal a
  by_contra hnot
  set r₀ : ℝ := Qℂ.subdominantNorm (κ : ℂ)
  have hr₀_lt : r₀ < κ := by
    have hlt := hQ_dom.subdominantNorm_lt_norm (Complex.ofReal_ne_zero.mpr (specDomRoot_pos a).ne')
    simpa [r₀, Complex.norm_real, Real.norm_of_nonneg (specDomRoot_pos a).le] using hlt
  set R : ℝ := (r₀ + κ) / 2
  have hR_pos : 0 < R := by
    have := Polynomial.subdominantNorm_nonneg Qℂ (κ : ℂ); have := specDomRoot_pos a
    dsimp [R]; linarith
  have hr₀_R : r₀ < R := by dsimp [R]; linarith
  have hR_lt : R < κ := by dsimp [R]; linarith
  set Eℂ : LinearRecurrence ℂ := (LinearRecurrence.minRecurrence a.seqRat).map (algebraMap ℚ ℂ)
  have hEℂ_char : Eℂ.charPoly = P := by
    rw [LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_minRecurrence hcf]
  have hEℂ_sol : Eℂ.IsSolution ((algebraMap ℚ ℂ) ∘ a.seqRat) :=
    (LinearRecurrence.isSolution_minRecurrence hcf).map (algebraMap ℚ ℂ)
  obtain ⟨F, _, hFeq⟩ :=
    (LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      Eℂ (IsAlgClosed.splits Eℂ.charPoly)).mp hEℂ_sol
  set S : Finset ℂ := Eℂ.charPoly.roots.toFinset.erase 0
  have hbound : ∀ θ ∈ S, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, ‖(F θ).eval (n : ℂ) * θ ^ n‖ ≤ B * R ^ n := by
    intro θ hθ
    have hθr : θ ∈ P.roots := hEℂ_char ▸ Multiset.mem_toFinset.mp (Finset.mem_erase.mp hθ).2
    have hP_ne : P ≠ 0 := ((LinearRecurrence.monic_minCharPoly hcf).map (algebraMap ℚ ℂ)).ne_zero
    have hθP : P.IsRoot θ := (Polynomial.mem_roots hP_ne).mp hθr
    have hθα : θ ≠ (κ : ℂ) := fun heq ↦ hnot (heq ▸ hθP)
    have hθQ : θ ∈ Qℂ.rootSet ℂ := by
      rw [Polynomial.mem_rootSet_of_ne hQ_dom.ne_zero, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
      change (Qℂ.map (RingHom.id ℂ)).eval θ = 0
      rw [Polynomial.map_id]
      obtain ⟨g, hg⟩ := hP_dvd
      rw [hg, Polynomial.eval_mul, hθP.eq_zero, zero_mul]
    exact exists_bound_eval_mul_pow_support (F θ) hR_pos
      ((Polynomial.norm_le_subdominantNorm hθQ hθα).trans_lt hr₀_R)
  choose B _ hB_le using hbound
  set C : ℝ := ∑ θ ∈ S.attach, B θ.1 θ.2
  set k₀ : ℕ := Eℂ.charPoly.rootMultiplicity 0
  have h1_le : ∀ n ≥ k₀, (1 : ℝ) ≤ C * (R / κ) ^ n := by
    intro n hn
    have hseq_eq := hFeq n hn
    simp only [Function.comp_apply, a.seqRat_def, eq_ratCast, Rat.cast_natCast] at hseq_eq
    have hnorm_le : ‖(a.seq n : ℂ)‖ ≤ C * R ^ n := by
      rw [hseq_eq]
      calc
        ‖∑ θ ∈ S, (F θ).eval (n : ℂ) * θ ^ n‖
            ≤ ∑ θ ∈ S, ‖(F θ).eval (n : ℂ) * θ ^ n‖ := norm_sum_le _ _
        _ = ∑ θ ∈ S.attach, ‖(F θ.1).eval (n : ℂ) * θ.1 ^ n‖ := (Finset.sum_attach S _).symm
        _ ≤ ∑ θ ∈ S.attach, B θ.1 θ.2 * R ^ n := Finset.sum_le_sum fun θ _ ↦ hB_le θ.1 θ.2 n
        _ = C * R ^ n := (Finset.sum_mul _ _ _).symm
    have hnorm_eq : ‖(a.seq n : ℂ)‖ = (a.seq n : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hκn : 0 < κ ^ n := pow_pos (specDomRoot_pos a) n
    rw [div_pow, mul_div_assoc', le_div_iff₀ hκn, one_mul]
    exact (specDomRoot_pow_le_seq a n).trans (hnorm_eq ▸ hnorm_le)
  have hlim : Tendsto (fun n : ℕ ↦ C * (R / κ) ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR_pos.le (specDomRoot_pos a).le)
        ((div_lt_one (specDomRoot_pos a)).mpr hR_lt)).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  exact (hN (max N k₀) (le_max_left _ _)).not_ge (h1_le _ (le_max_right _ _))

/-- `a.seqRat` has `specDomRoot a` as its unique simple dominant real root. -/
theorem hasUniqueSimpleDominantRoot_seqRat (a : LinearRecSpec) :
    LinearRecurrence.HasUniqueSimpleDominantRoot a.seqRat (specDomRoot a) := by
  set κ := specDomRoot a
  set M := LinearRecurrence.minCharPoly a.seqRat
  set P : ℂ[X] := M.map (algebraMap ℚ ℂ)
  set Qℂ : ℂ[X] := (specCharPolyReal a).map (algebraMap ℝ ℂ)
  have hcf : LinearRecurrence.IsCFinite a.seqRat := a.isSolution_seqRat.isCFinite
  have hP_ne : P ≠ 0 := ((LinearRecurrence.monic_minCharPoly hcf).map (algebraMap ℚ ℂ)).ne_zero
  have hQ_dom := isUniqueSimpleDominantRoot_specCharPolyReal a
  have hP_dvd : P ∣ Qℂ := by
    have hM := (LinearRecurrence.minCharPoly_dvd_charPoly_iff _ _).mpr a.isSolution_seqRat
    simpa [P, map_charPoly_toLinearRecurrence_complex] using Polynomial.map_dvd (algebraMap ℚ ℂ) hM
  have hmult_ge := (Polynomial.rootMultiplicity_pos hP_ne).mpr (minCharPoly_isRoot_specDomRoot a)
  have hmult_le :=
    Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hQ_dom.ne_zero hP_dvd (κ : ℂ)
  have hmult : P.rootMultiplicity (κ : ℂ) = 1 :=
    le_antisymm (hmult_le.trans_eq hQ_dom.rootMultiplicity_eq_one) hmult_ge
  rw [LinearRecurrence.hasUniqueSimpleDominantRoot_iff,
    Polynomial.hasUniqueSimpleDominantRealRoot_iff, Polynomial.isUniqueSimpleDominantRoot_iff]
  refine ⟨hP_ne, hmult, fun w hw hne ↦ ?_⟩
  have hwP : P.eval w = 0 := by
    rw [Polynomial.mem_rootSet_of_ne hP_ne, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map] at hw
    change (P.map (RingHom.id ℂ)).eval w = 0 at hw
    simpa [Polynomial.map_id] using hw
  have hwQ : w ∈ Qℂ.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hQ_dom.ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
    change (Qℂ.map (RingHom.id ℂ)).eval w = 0
    rw [Polynomial.map_id]
    obtain ⟨g, hg⟩ := hP_dvd
    rw [hg, Polynomial.eval_mul, hwP, zero_mul]
  exact hQ_dom.norm_lt hwQ hne

/-- The dominant asymptotic coefficient `LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a)`
is at least `1`. -/
theorem one_le_dominantCoeff_seqRat (a : LinearRecSpec) :
    1 ≤ LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) := by
  have htend := LinearRecurrence.tendsto_div_pow_dominantCoeff
    (hasUniqueSimpleDominantRoot_seqRat a) (specDomRoot_pos a).ne'
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [a.seqRat_def, Rat.cast_natCast, one_le_div (pow_pos (specDomRoot_pos a) n)]
  exact specDomRoot_pow_le_seq a n

/-- **Part of Lemma **: the dominant asymptotic coefficient of `a.seqRat` is
strictly positive. -/
theorem dominantCoeff_seqRat_pos (a : LinearRecSpec) :
    0 < LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) :=
  lt_of_lt_of_le zero_lt_one (one_le_dominantCoeff_seqRat a)

/-- **Part of Lemma  (Binet limit form)**:
`(a.seq n : ℝ) / (specDomRoot a) ^ n → LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a)`. -/
theorem seq_binet_asymptotics (a : LinearRecSpec) :
    Tendsto (fun n : ℕ ↦ (a.seq n : ℝ) / (specDomRoot a) ^ n) atTop
      (nhds (LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a))) := by
  simpa only [LinearRecSpec.seqRat_def, Rat.cast_natCast] using
    LinearRecurrence.tendsto_div_pow_dominantCoeff
      (hasUniqueSimpleDominantRoot_seqRat a) (specDomRoot_pos a).ne'

/-- Quantitative Binet error bound for `a.seq` (`0 < q < 1` above the subdominant ratio). -/
theorem exists_pos_abs_seq_sub_le (a : LinearRecSpec) {q : ℝ}
    (hq : LinearRecurrence.subdominantRootNorm a.seqRat (specDomRoot a) / |specDomRoot a| < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(a.seq n : ℝ) -
          LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) * (specDomRoot a) ^ n| ≤
        C * (q * |specDomRoot a|) ^ n := by
  simpa only [LinearRecSpec.seqRat_def, Rat.cast_natCast] using
    LinearRecurrence.exists_pos_abs_sub_dominantCoeff_mul_pow_le
      (hasUniqueSimpleDominantRoot_seqRat a) (specDomRoot_pos a).ne' hq

end CharacteristicPolynomial

section PartialSumAsymptotics

/-- **Lemma **: if `κ > 1` and `b n / κ ^ n → B`, then the partial sums
`∑ i ∈ Finset.range (n + 1), b i` satisfy
`(∑ i ∈ Finset.range (n + 1), b i) / κ ^ n → B * (κ / (κ - 1))`. -/
theorem tendsto_sum_range_div_pow_of_tendsto {κ B : ℝ} (hκ : 1 < κ) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ b n / κ ^ n) atTop (nhds B)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), b i) / κ ^ n) atTop
      (nhds (B * (κ / (κ - 1)))) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ1_pos : 0 < κ - 1 := sub_pos.mpr hκ
  have hinv_nonneg : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ_pos.le
  have hinv_lt : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
  let ε : ℕ → ℝ := fun n ↦ b n / κ ^ n - B
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    simpa only [sub_self] using hb.sub (tendsto_const_nhds (x := B))
  have hgeom_lim :
      Tendsto (fun n : ℕ ↦ B * ((∑ i ∈ Finset.range (n + 1), κ ^ i) / κ ^ n)) atTop
        (nhds (B * (κ / (κ - 1)))) := by
    have hinv_lim : Tendsto (fun n : ℕ ↦ (κ - (κ⁻¹) ^ n) / (κ - 1)) atTop
        (nhds ((κ - 0) / (κ - 1))) :=
      (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)).div_const
        (κ - 1)
    rw [sub_zero] at hinv_lim
    refine (hinv_lim.const_mul B).congr fun n ↦ ?_
    congr 1
    rw [geom_sum_eq hκ.ne']
    have hκn : κ ^ n ≠ 0 := pow_ne_zero n hκ_pos.ne'
    rw [inv_pow, pow_succ]
    field_simp [hκ_pos.ne', hκ1_pos.ne', hκn]
  have herr_lim :
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), ε i * κ ^ i) / κ ^ n) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let η : ℝ := δ * (κ - 1) / (3 * κ)
    have hη_pos : 0 < η := by positivity
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hε_lim.eventually (Metric.ball_mem_nhds 0 hη_pos))
    let C₀ : ℝ := |∑ i ∈ Finset.range M, ε i * κ ^ i|
    have hC₀_lim : Tendsto (fun n : ℕ ↦ C₀ * (κ⁻¹) ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt).const_mul C₀
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hC₀_lim.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨max M N₁, fun n hn ↦ ?_⟩
    have hMn : M ≤ n := (le_max_left M N₁).trans hn
    have hN₁n : N₁ ≤ n := (le_max_right M N₁).trans hn
    have hκn_pos : 0 < κ ^ n := pow_pos hκ_pos n
    have hsplit : n + 1 = M + (n + 1 - M) := by omega
    have hsum_split :
        ∑ i ∈ Finset.range (n + 1), ε i * κ ^ i =
          (∑ i ∈ Finset.range M, ε i * κ ^ i) +
            ∑ j ∈ Finset.range (n + 1 - M), ε (M + j) * κ ^ (M + j) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    have htail_le :
        |∑ j ∈ Finset.range (n + 1 - M), ε (M + j) * κ ^ (M + j)| ≤
          η * (κ ^ (n + 1) / (κ - 1)) := by
      have h1 := Finset.abs_sum_le_sum_abs (fun j ↦ ε (M + j) * κ ^ (M + j))
        (Finset.range (n + 1 - M))
      have h2 :
          ∑ j ∈ Finset.range (n + 1 - M), |ε (M + j) * κ ^ (M + j)| ≤
            ∑ j ∈ Finset.range (n + 1 - M), η * κ ^ (M + j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_pos (pow_pos hκ_pos (M + j))]
        have hball : |ε (M + j)| < η := by
          simpa [Real.dist_eq, sub_zero] using hM (M + j) (by omega)
        exact mul_le_mul_of_nonneg_right hball.le (pow_nonneg hκ_pos.le _)
      have h3 :
          ∑ j ∈ Finset.range (n + 1 - M), κ ^ (M + j) ≤ ∑ i ∈ Finset.range (n + 1), κ ^ i := by
        have hfull :
            (∑ i ∈ Finset.range M, κ ^ i) + ∑ j ∈ Finset.range (n + 1 - M), κ ^ (M + j) =
              ∑ i ∈ Finset.range (n + 1), κ ^ i := by
          conv_rhs => rw [hsplit, Finset.sum_range_add]
        have hpref : 0 ≤ ∑ i ∈ Finset.range M, κ ^ i :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ_pos.le _
        linarith
      have h4 : ∑ i ∈ Finset.range (n + 1), κ ^ i ≤ κ ^ (n + 1) / (κ - 1) := by
        rw [geom_sum_eq hκ.ne']
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hκ1_pos.le
      calc
        |∑ j ∈ Finset.range (n + 1 - M), ε (M + j) * κ ^ (M + j)|
            ≤ ∑ j ∈ Finset.range (n + 1 - M), η * κ ^ (M + j) := h1.trans h2
        _ = η * ∑ j ∈ Finset.range (n + 1 - M), κ ^ (M + j) := (Finset.mul_sum _ _ _).symm
        _ ≤ η * ∑ i ∈ Finset.range (n + 1), κ ^ i := mul_le_mul_of_nonneg_left h3 hη_pos.le
        _ ≤ η * (κ ^ (n + 1) / (κ - 1)) := mul_le_mul_of_nonneg_left h4 hη_pos.le
    have hη_eq : η * (κ ^ (n + 1) / (κ - 1)) / κ ^ n = δ / 3 := by
      dsimp only [η]; rw [pow_succ]; field_simp [hκ_pos.ne', hκ1_pos.ne', hκn_pos.ne']
    have hC₀_lt : C₀ / κ ^ n < δ / 2 := by
      simpa [div_eq_mul_inv, inv_pow] using hN₁ n hN₁n
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hκn_pos, hsum_split]
    calc
      |(∑ i ∈ Finset.range M, ε i * κ ^ i) +
            ∑ j ∈ Finset.range (n + 1 - M), ε (M + j) * κ ^ (M + j)| / κ ^ n
          ≤ (C₀ + |∑ j ∈ Finset.range (n + 1 - M), ε (M + j) * κ ^ (M + j)|) / κ ^ n :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hκn_pos.le
      _ ≤ (C₀ + η * (κ ^ (n + 1) / (κ - 1))) / κ ^ n := by gcongr
      _ = C₀ / κ ^ n + η * (κ ^ (n + 1) / (κ - 1)) / κ ^ n := add_div _ _ _
      _ = C₀ / κ ^ n + δ / 3 := by rw [hη_eq]
      _ < δ / 2 + δ / 3 := by linarith
      _ < δ := by linarith
  have hsum_lim := hgeom_lim.add herr_lim
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  have hterm : ∀ i : ℕ, b i = B * κ ^ i + ε i * κ ^ i := fun i ↦ by
    dsimp only [ε]; field_simp [pow_ne_zero i hκ_pos.ne']; ring
  calc
    B * ((∑ i ∈ Finset.range (n + 1), κ ^ i) / κ ^ n) +
          (∑ i ∈ Finset.range (n + 1), ε i * κ ^ i) / κ ^ n
        = (B * (∑ i ∈ Finset.range (n + 1), κ ^ i) +
            ∑ i ∈ Finset.range (n + 1), ε i * κ ^ i) / κ ^ n := by rw [mul_div_assoc', add_div]
    _ = (∑ i ∈ Finset.range (n + 1), (B * κ ^ i + ε i * κ ^ i)) / κ ^ n := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.range (n + 1), b i) / κ ^ n := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

/-- `Finset.Icc 0 n` form of . -/
theorem tendsto_sum_Icc_div_pow_of_tendsto {κ B : ℝ} (hκ : 1 < κ) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ b n / κ ^ n) atTop (nhds B)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 0 n, b i) / κ ^ n) atTop
      (nhds (B * (κ / (κ - 1)))) := by
  have hIcc : ∀ n : ℕ, Finset.Icc 0 n = Finset.range (n + 1) := fun n ↦ by
    ext x; simp
  simpa only [hIcc] using tendsto_sum_range_div_pow_of_tendsto hκ hb

/-- Partial-sum asymptotics for `a.seq`:
`(∑ i ∈ Icc 0 n, (a.seq i : ℝ)) / (specDomRoot a) ^ n → B * (κ / (κ - 1))`. -/
theorem seq_partialSum_asymptotics (a : LinearRecSpec) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 0 n, (a.seq i : ℝ)) / (specDomRoot a) ^ n) atTop
      (nhds (LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) *
        (specDomRoot a / (specDomRoot a - 1)))) :=
  tendsto_sum_Icc_div_pow_of_tendsto (one_lt_specDomRoot a) (seq_binet_asymptotics a)

end PartialSumAsymptotics

section SubtreeCountFormula

/-- Algebraic leaf-count formula `L(j, t)` over `ℕ`, defined as
`(a_{j+1} + Λ_{j-t} * a_t - a_t - ∑_{i=1}^{j-t} λ_i a_{j+1-i}) / (Λ - 1)`. When `t ≤ j`, the
numerator is nonnegative and divisible by `Λ - 1`. -/
def subtreeCountFormula (a : LinearRecSpec) (j t : ℕ) : ℕ :=
  (a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t -
      ∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ)) /
    (a.totalLambda - 1)

/-- Definitional equality for `subtreeCountFormula`. -/
theorem subtreeCountFormula_def (a : LinearRecSpec) (j t : ℕ) :
    subtreeCountFormula a j t =
      (a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t -
          ∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ)) /
        (a.totalLambda - 1) :=
  rfl

/-- Rational algebraic leaf-count formula `L(j, t)` over `ℚ`. -/
def subtreeCountFormulaRat (a : LinearRecSpec) (j t : ℕ) : ℚ :=
  ((a.seq (j + 1 : ℕ) : ℚ) + ((a.bigLambda (j - t) : ℚ) - 1) * (a.seq t : ℚ) -
      ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) /
    ((a.totalLambda : ℚ) - 1)

/-- Definitional equality for `subtreeCountFormulaRat`. -/
theorem subtreeCountFormulaRat_def (a : LinearRecSpec) (j t : ℕ) :
    subtreeCountFormulaRat a j t =
      ((a.seq (j + 1 : ℕ) : ℚ) + ((a.bigLambda (j - t) : ℚ) - 1) * (a.seq t : ℚ) -
          ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) /
        ((a.totalLambda : ℚ) - 1) :=
  rfl

private lemma totalLambda_sub_one_dvd_seq_sub_one (a : LinearRecSpec) (n : ℕ) :
    ((a.totalLambda - 1 : ℕ) : ℤ) ∣ (a.seq n : ℤ) - 1 := by
  set d : ℤ := ((a.totalLambda - 1 : ℕ) : ℤ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a.seq_le_zero le_rfl]
    · rw [a.seq_pos_rec (by omega), Nat.cast_sum]
      have htot_eq : (∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℤ)) = d + 1 := by
        have h1 : ∑ i ∈ Finset.Icc 1 a.order, a.coeff i = a.totalLambda := rfl
        have h2 : 2 ≤ a.totalLambda := a.two_le_totalLambda
        have h1' : ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℤ) = (a.totalLambda : ℤ) := by
          exact_mod_cast h1
        omega
      have hsum :
          ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℤ) * ((a.seq ((n : ℤ) - i) : ℤ) - 1) =
            (∑ i ∈ Finset.Icc 1 a.order, ((a.coeff i * a.seq ((n : ℤ) - i) : ℕ) : ℤ)) -
              ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul]; ring
      have hrewrite :
          (∑ i ∈ Finset.Icc 1 a.order, ((a.coeff i * a.seq ((n : ℤ) - i) : ℕ) : ℤ)) - 1 =
            d + ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℤ) * ((a.seq ((n : ℤ) - i) : ℤ) - 1) := by
        rw [hsum, htot_eq]; ring
      rw [hrewrite]
      refine dvd_add (dvd_refl d) (Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right ?_ _)
      by_cases hle : (n : ℤ) - (i : ℤ) ≤ 0
      · rw [a.seq_le_zero hle, Nat.cast_one, sub_self]; exact dvd_zero d
      · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [show (n : ℤ) - (i : ℤ) = (((n : ℤ) - (i : ℤ)).natAbs : ℤ) by omega]
        exact ih _ (by omega)

private lemma sum_Icc_split_union {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m k : ℕ}
    (hmk : m ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, f i =
      (∑ i ∈ Finset.Icc 1 m, f i) + ∑ i ∈ Finset.Icc (m + 1) k, f i := by
  have hunion : Finset.Icc 1 k = Finset.Icc 1 m ∪ Finset.Icc (m + 1) k := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) k) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Icc_coeff_eq_totalLambda_sub_bigLambda (a : LinearRecSpec) (j : ℕ) :
    (∑ i ∈ Finset.Icc (j + 1) a.order, (a.coeff i : ℚ)) =
      (a.totalLambda : ℚ) - (a.bigLambda j : ℚ) := by
  have hsum :
      (a.bigLambda j : ℚ) + ∑ i ∈ Finset.Icc (j + 1) a.order, (a.coeff i : ℚ) =
        (a.totalLambda : ℚ) := by
    rw [a.bigLambda_def, a.totalLambda_def, a.bigLambda_def]
    push_cast
    by_cases hjo : j ≤ a.order
    · exact (sum_Icc_split_union (fun i ↦ (a.coeff i : ℚ)) hjo).symm
    · have hemp : Finset.Icc (j + 1) a.order = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, add_zero]
      exact_mod_cast a.bigLambda_eq_totalLambda_of_le (lt_of_not_ge hjo).le
  linarith

private lemma sum_Icc_coeff_sub (a : LinearRecSpec) (j c : ℕ) :
    (∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) -
        ∑ i ∈ Finset.Icc 1 c, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
      ∑ i ∈ Finset.Icc (c + 1) a.order, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) := by
  by_cases hco : c ≤ a.order
  · have h := sum_Icc_split_union
      (fun i ↦ (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) hco
    linarith
  · have hlt : a.order < c := lt_of_not_ge hco
    have h := sum_Icc_split_union
      (fun i ↦ (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) hlt.le
    have hzero_tail :
        ∑ i ∈ Finset.Icc (a.order + 1) c, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [a.coeff_eq_zero_of_gt (by rw [Finset.mem_Icc] at hi; omega), Nat.cast_zero, zero_mul]
    have hemp : Finset.Icc (c + 1) a.order = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h, hzero_tail, add_zero, sub_self, hemp, Finset.sum_empty]

private lemma seq_succ_rat_eq_sum (a : LinearRecSpec) (j : ℕ) :
    (a.seq (j + 1 : ℕ) : ℚ) =
      ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) := by
  have hq := congrArg (Nat.cast (R := ℚ)) (a.seq_nat_rec (n := j + 1) (Nat.succ_pos j))
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hq

/-- Alternate positive-sum form of `subtreeCountFormulaRat a j t`:
`(1 / (Λ - 1)) * ((Λ_{j-t} - 1) * a_t + ∑_{i=j-t+1}^k λ_i a_{j+1-i})`. -/
theorem subtreeCountFormulaRat_eq_add (a : LinearRecSpec) (j t : ℕ) :
    subtreeCountFormulaRat a j t =
      (((a.bigLambda (j - t) : ℚ) - 1) * (a.seq t : ℚ) +
          ∑ i ∈ Finset.Icc (j - t + 1) a.order,
            (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) /
        ((a.totalLambda : ℚ) - 1) := by
  rw [subtreeCountFormulaRat_def, seq_succ_rat_eq_sum]
  have hdiff := sum_Icc_coeff_sub a j (j - t)
  congr 1; linarith

/-- Self-diagonal identity  in `ℚ`:
`L(j, j) = (a_{j+1} - a_j) / (Λ - 1)`. -/
theorem subtreeCountFormulaRat_self (a : LinearRecSpec) (j : ℕ) :
    subtreeCountFormulaRat a j j =
      ((a.seq (j + 1 : ℕ) : ℚ) - (a.seq j : ℚ)) / ((a.totalLambda : ℚ) - 1) := by
  rw [subtreeCountFormulaRat_def, Nat.sub_self, a.bigLambda_zero, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty]
  ring

/-- Downward recurrence  in `ℚ` for `t < j`:
`L(j, t) = L(j, t + 1) - (Λ_{j-t} - 1) * ((a_{t+1} - a_t) / (Λ - 1))`. -/
theorem subtreeCountFormulaRat_rec (a : LinearRecSpec) {j t : ℕ} (htj : t < j) :
    subtreeCountFormulaRat a j t =
      subtreeCountFormulaRat a j (t + 1) -
        ((a.bigLambda (j - t) : ℚ) - 1) *
          (((a.seq (t + 1 : ℕ) : ℚ) - (a.seq t : ℚ)) / ((a.totalLambda : ℚ) - 1)) := by
  have hsub_eq : j - t = (j - (t + 1)) + 1 := by omega
  have hbig : a.bigLambda (j - t) = a.bigLambda (j - (t + 1)) + a.coeff (j - t) := by
    conv_lhs => rw [hsub_eq, a.bigLambda_succ, ← hsub_eq]
  have hsum :
      ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
        (∑ i ∈ Finset.Icc 1 (j - (t + 1)), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) +
          (a.coeff (j - t) : ℚ) * (a.seq (t + 1 : ℕ) : ℚ) := by
    have htop :
        ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
          (∑ i ∈ Finset.Icc 1 (j - (t + 1)), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) +
            (a.coeff (j - t) : ℚ) * (a.seq ((j + 1 : ℤ) - (j - t : ℕ)) : ℚ) := by
      conv_lhs => rw [hsub_eq, Finset.sum_Icc_succ_top (Nat.succ_pos _), ← hsub_eq]
    rwa [show (j + 1 : ℤ) - ((j - t : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) by omega] at htop
  rw [subtreeCountFormulaRat_def, subtreeCountFormulaRat_def, hbig, hsum]
  push_cast; ring

/-- Positivity `0 < subtreeCountFormulaRat a j t` for `t ≤ j`. -/
theorem subtreeCountFormulaRat_pos (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    0 < subtreeCountFormulaRat a j t := by
  have h2 : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast a.two_le_totalLambda
  rw [subtreeCountFormulaRat_eq_add]
  refine div_pos ?_ (by linarith)
  by_cases h0 : j - t = 0
  · have hjt : j = t := by omega
    subst hjt
    rw [Nat.sub_self, a.bigLambda_zero, Nat.cast_zero, zero_add, ← seq_succ_rat_eq_sum]
    have hltq : (a.seq j : ℚ) < (a.seq (j + 1 : ℕ) : ℚ) := by
      exact_mod_cast a.seq_strictMono_nat (Nat.lt_add_one j)
    linarith
  · have hbig1 : (1 : ℚ) ≤ (a.bigLambda (j - t) : ℚ) := by
      exact_mod_cast le_trans a.one_le_bigLambda_one (a.bigLambda_mono (Nat.pos_of_ne_zero h0))
    have hterm1 : (0 : ℚ) ≤ ((a.bigLambda (j - t) : ℚ) - 1) * (a.seq t : ℚ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    by_cases hord : j - t < a.order
    · have hsingle := Finset.single_le_sum
        (f := fun i ↦ (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ))
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : a.order ∈ Finset.Icc (j - t + 1) a.order)
      have hc : (0 : ℚ) < (a.coeff a.order : ℚ) := by exact_mod_cast a.coeff_order_pos
      have hs : (0 : ℚ) < (a.seq ((j + 1 : ℤ) - a.order) : ℚ) := by
        exact_mod_cast a.one_le_seq ((j + 1 : ℤ) - a.order)
      linarith [mul_pos hc hs]
    · rw [a.bigLambda_eq_totalLambda_of_le (le_of_not_gt hord)]
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc (j - t + 1) a.order,
          (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : (1 : ℚ) ≤ (a.seq t : ℚ) := by exact_mod_cast a.one_le_seq t
      nlinarith

/-- Exact cast compatibility `(subtreeCountFormula a j t : ℚ) = subtreeCountFormulaRat a j t` for
`t ≤ j`. -/
theorem subtreeCountFormula_cast_eq (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    (subtreeCountFormula a j t : ℚ) = subtreeCountFormulaRat a j t := by
  have h2_nat := a.two_le_totalLambda
  have hden_ne_int : ((a.totalLambda - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hcast_sum :
      ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
        ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq (j + 1 - i : ℕ) : ℚ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ j - t := (Finset.mem_Icc.mp hi).2
      rw [show (j + 1 : ℤ) - (i : ℤ) = ((j + 1 - i : ℕ) : ℤ) by omega]
  have hdvd :
      ((a.totalLambda - 1 : ℕ) : ℤ) ∣
        ((a.seq (j + 1 : ℕ) : ℤ) + ((a.bigLambda (j - t) : ℤ) - 1) * (a.seq t : ℤ) -
          ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℤ) * (a.seq (j + 1 - i : ℕ) : ℤ)) := by
    set d : ℤ := ((a.totalLambda - 1 : ℕ) : ℤ)
    have hsub_sum :
        ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℤ) * ((a.seq (j + 1 - i : ℕ) : ℤ) - 1) =
          (∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℤ) * (a.seq (j + 1 - i : ℕ) : ℤ)) -
            (a.bigLambda (j - t) : ℤ) := by
      rw [a.bigLambda_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrewrite :
        (a.seq (j + 1 : ℕ) : ℤ) + ((a.bigLambda (j - t) : ℤ) - 1) * (a.seq t : ℤ) -
            ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℤ) * (a.seq (j + 1 - i : ℕ) : ℤ) =
          ((a.seq (j + 1 : ℕ) : ℤ) - 1) + ((a.bigLambda (j - t) : ℤ) - 1) * ((a.seq t : ℤ) - 1) -
            ∑ i ∈ Finset.Icc 1 (j - t),
              (a.coeff i : ℤ) * ((a.seq (j + 1 - i : ℕ) : ℤ) - 1) := by
      rw [hsub_sum]; ring
    rw [hrewrite]
    exact dvd_sub
      (dvd_add (totalLambda_sub_one_dvd_seq_sub_one a (j + 1))
        (dvd_mul_of_dvd_right (totalLambda_sub_one_dvd_seq_sub_one a t) _))
      (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (totalLambda_sub_one_dvd_seq_sub_one a _) _)
  have hden_pos_rat : (0 : ℚ) < (a.totalLambda : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast h2_nat
    linarith
  have hle1 : a.seq t ≤ a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t := by
    have h1 : a.seq t ≤ a.seq (j + 1 : ℕ) := by
      simpa using a.seq_strictMono_nat.monotone (by omega : t ≤ j + 1)
    omega
  have hle2 :
      ∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ) ≤
        a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t := by
    have hpos := (lt_div_iff₀ hden_pos_rat).mp
      (by simpa [subtreeCountFormulaRat_def, hcast_sum] using subtreeCountFormulaRat_pos a htj)
    have hq_lt :
        ((∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ) : ℕ) : ℚ) <
          ((a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t : ℕ) : ℚ) := by
      have hcast_n :
          ((a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t : ℕ) : ℚ) =
            (a.seq (j + 1 : ℕ) : ℚ) + (a.bigLambda (j - t) : ℚ) * (a.seq t : ℚ) -
              (a.seq t : ℚ) := by
        have := Nat.cast_sub (R := ℚ) hle1
        push_cast at this ⊢
        linarith
      rw [hcast_n]
      push_cast
      linarith
    exact (Nat.cast_lt (α := ℚ).mp hq_lt).le
  have hcast_int :
      ((a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t -
          ∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ) : ℕ) : ℤ) =
        (a.seq (j + 1 : ℕ) : ℤ) + ((a.bigLambda (j - t) : ℤ) - 1) * (a.seq t : ℤ) -
          ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℤ) * (a.seq (j + 1 - i : ℕ) : ℤ) := by
    have h1 := Nat.cast_sub (R := ℤ) hle1
    have h2 := Nat.cast_sub (R := ℤ) hle2
    push_cast at h1 h2 ⊢
    linarith
  have hnat_dvd :
      (a.totalLambda - 1) ∣
        (a.seq (j + 1 : ℕ) + a.bigLambda (j - t) * a.seq t - a.seq t -
          ∑ i ∈ Finset.Icc 1 (j - t), a.coeff i * a.seq (j + 1 - i : ℕ)) := by
    rw [← Int.natCast_dvd_natCast, hcast_int]; exact hdvd
  rw [subtreeCountFormula_def, subtreeCountFormulaRat_def, hcast_sum,
    Nat.cast_div hnat_dvd (by exact_mod_cast hden_ne_int),
    show ((a.totalLambda - 1 : ℕ) : ℚ) = (a.totalLambda : ℚ) - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ a.totalLambda), Nat.cast_one]]
  congr 1
  exact_mod_cast hcast_int

/-- For `t ≤ j`, `1 ≤ subtreeCountFormula a j t`. -/
theorem one_le_subtreeCountFormula (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    1 ≤ subtreeCountFormula a j t := by
  have hpos : (0 : ℚ) < (subtreeCountFormula a j t : ℚ) := by
    rw [subtreeCountFormula_cast_eq a htj]; exact subtreeCountFormulaRat_pos a htj
  exact_mod_cast hpos

/-- Self-diagonal identity  in `ℕ`:
`subtreeCountFormula a j j = (a.seq (j + 1) - a.seq j) / (a.totalLambda - 1)`. -/
theorem subtreeCountFormula_self (a : LinearRecSpec) (j : ℕ) :
    subtreeCountFormula a j j = (a.seq (j + 1 : ℕ) - a.seq j) / (a.totalLambda - 1) := by
  rw [subtreeCountFormula_def, Nat.sub_self, a.bigLambda_zero, zero_mul, add_zero,
    Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_zero]

/-- Downward recurrence  in `ℕ` for `t < j`:
`subtreeCountFormula a j t + (a.bigLambda (j - t) - 1) * subtreeCountFormula a t t =
  subtreeCountFormula a j (t + 1)`. -/
theorem subtreeCountFormula_rec (a : LinearRecSpec) {j t : ℕ} (htj : t < j) :
    subtreeCountFormula a j t + (a.bigLambda (j - t) - 1) * subtreeCountFormula a t t =
      subtreeCountFormula a j (t + 1) := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [subtreeCountFormula_cast_eq a htj.le, subtreeCountFormula_cast_eq a le_rfl,
    subtreeCountFormula_cast_eq a htj, subtreeCountFormulaRat_self]
  have h1 : 1 ≤ a.bigLambda (j - t) :=
    le_trans a.one_le_bigLambda_one (a.bigLambda_mono (by omega))
  rw [show ((a.bigLambda (j - t) - 1 : ℕ) : ℚ) = (a.bigLambda (j - t) : ℚ) - 1 by
    rw [Nat.cast_sub h1, Nat.cast_one]]
  linarith [subtreeCountFormulaRat_rec a htj]

/-- **Corollary **: if `a.order ≤ j - t` (with `t ≤ j`), then
`subtreeCountFormula a j t = a.seq t`. -/
theorem subtreeCountFormula_eq_seq_of_order_le (a : LinearRecSpec) {j t : ℕ}
    (htj : t ≤ j) (hord : a.order ≤ j - t) :
    subtreeCountFormula a j t = a.seq t := by
  apply Nat.cast_injective (R := ℚ)
  rw [subtreeCountFormula_cast_eq a htj, subtreeCountFormulaRat_eq_add,
    a.bigLambda_eq_totalLambda_of_le hord, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
    add_zero]
  have hden : (a.totalLambda : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  exact mul_div_cancel_left₀ _ hden

/-- **Corollary **: `subtreeCountFormula a j 0 = 1` for all `j : ℕ`. -/
theorem subtreeCountFormula_zero_right (a : LinearRecSpec) (j : ℕ) :
    subtreeCountFormula a j 0 = 1 := by
  apply Nat.cast_injective (R := ℚ)
  rw [subtreeCountFormula_cast_eq a (Nat.zero_le j), subtreeCountFormulaRat_eq_add,
    Nat.sub_zero, Nat.cast_zero, a.seq_le_zero le_rfl, Nat.cast_one, mul_one]
  have htail :
      ∑ i ∈ Finset.Icc (j + 1) a.order, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
        ∑ i ∈ Finset.Icc (j + 1) a.order, (a.coeff i : ℚ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hj1 : j + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [a.seq_le_zero (by omega), Nat.cast_one, mul_one]
  have hden : (a.totalLambda : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  rw [htail, sum_Icc_coeff_eq_totalLambda_sub_bigLambda]
  have hnum : (a.bigLambda j : ℚ) - 1 + ((a.totalLambda : ℚ) - (a.bigLambda j : ℚ)) =
      (a.totalLambda : ℚ) - 1 := by ring
  rw [hnum, div_self hden]

/-- At `t = 1` (`1 ≤ j`), `subtreeCountFormulaRat a j 1 = a.bigLambda j`. -/
theorem subtreeCountFormulaRat_one_right (a : LinearRecSpec) {j : ℕ} (hj : 1 ≤ j) :
    subtreeCountFormulaRat a j 1 = (a.bigLambda j : ℚ) := by
  rw [subtreeCountFormulaRat_eq_add]
  have ha1 : (a.seq 1 : ℚ) = (a.totalLambda : ℚ) := by exact_mod_cast a.seq_one_eq_totalLambda
  have hsum :
      ∑ i ∈ Finset.Icc (j - 1 + 1) a.order, (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ) =
        (a.coeff j : ℚ) * (a.totalLambda : ℚ) +
          ∑ i ∈ Finset.Icc (j + 1) a.order, (a.coeff i : ℚ) := by
    rw [Nat.sub_add_cancel hj]
    by_cases hjo : j ≤ a.order
    · rw [← Finset.add_sum_Ioc_eq_sum_Icc hjo]
      have hIoc : Finset.Ioc j a.order = Finset.Icc (j + 1) a.order := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc, show (j + 1 : ℤ) - (j : ℤ) = 1 by omega, ha1]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : j + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [a.seq_le_zero (by omega), Nat.cast_one, mul_one]
    · have hemp1 : Finset.Icc j a.order = ∅ := Finset.Icc_eq_empty (by omega)
      have hemp2 : Finset.Icc (j + 1) a.order = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp1, hemp2, Finset.sum_empty, Finset.sum_empty,
        a.coeff_eq_zero_of_gt (lt_of_not_ge hjo), Nat.cast_zero, zero_mul, add_zero]
  have hbigj : (a.bigLambda (j - 1) : ℚ) + (a.coeff j : ℚ) = (a.bigLambda j : ℚ) := by
    have hsuc : j - 1 + 1 = j := Nat.sub_add_cancel hj
    exact_mod_cast (show a.bigLambda (j - 1) + a.coeff j = a.bigLambda j by
      calc a.bigLambda (j - 1) + a.coeff j
          = a.bigLambda (j - 1) + a.coeff (j - 1 + 1) := by rw [hsuc]
        _ = a.bigLambda (j - 1 + 1) := (a.bigLambda_succ (j - 1)).symm
        _ = a.bigLambda j := by rw [hsuc])
  have hden : (a.totalLambda : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  rw [Nat.cast_one, ha1, hsum, sum_Icc_coeff_eq_totalLambda_sub_bigLambda]
  have hnum :
      ((a.bigLambda (j - 1) : ℚ) - 1) * (a.totalLambda : ℚ) +
          ((a.coeff j : ℚ) * (a.totalLambda : ℚ) + ((a.totalLambda : ℚ) - (a.bigLambda j : ℚ))) =
        (a.bigLambda j : ℚ) * ((a.totalLambda : ℚ) - 1) := by
    linear_combination (a.totalLambda : ℚ) * hbigj
  rw [hnum, mul_div_cancel_right₀ _ hden]

/-- Rational form of **Proposition ** for `1 ≤ t ≤ j`:
`L(j, t) = ∑_{i=1}^t λ_i L(j - i, t - i) + ∑_{i=t+1}^j λ_i`. -/
theorem subtreeCountFormulaRat_sat_rec (a : LinearRecSpec) :
    ∀ t j : ℕ, 1 ≤ t → t ≤ j →
      subtreeCountFormulaRat a j t =
        (∑ i ∈ Finset.Icc 1 t, (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t - i)) +
          ∑ i ∈ Finset.Icc (t + 1) j, (a.coeff i : ℚ) := by
  intro t
  induction t with
  | zero => intro _ h0; omega
  | succ t₀ ih =>
    intro j _ htj
    rcases eq_or_ne t₀ 0 with rfl | ht₀0
    · rw [zero_add, subtreeCountFormulaRat_one_right a htj, Finset.Icc_self, Finset.sum_singleton,
        Nat.sub_self, show (a.bigLambda j : ℚ) = ∑ i ∈ Finset.Icc 1 j, (a.coeff i : ℚ) by
          rw [a.bigLambda_def, Nat.cast_sum]]
      have h0_val : subtreeCountFormulaRat a (j - 1) 0 = 1 := by
        rw [← subtreeCountFormula_cast_eq a (Nat.zero_le _), subtreeCountFormula_zero_right,
          Nat.cast_one]
      have hIoc : Finset.Ioc 1 j = Finset.Icc (1 + 1) j := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [h0_val, mul_one, ← Finset.add_sum_Ioc_eq_sum_Icc htj, hIoc]
    · have ht₀_pos : 1 ≤ t₀ := Nat.pos_of_ne_zero ht₀0
      have hsum_split :
          ∑ i ∈ Finset.Icc 1 (t₀ + 1),
              (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ + 1 - i) =
            (∑ i ∈ Finset.Icc 1 t₀,
                (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ + 1 - i)) +
              (a.coeff (t₀ + 1) : ℚ) * subtreeCountFormulaRat a (j - (t₀ + 1)) 0 := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos t₀), Nat.sub_self]
      have h0_val : subtreeCountFormulaRat a (j - (t₀ + 1)) 0 = 1 := by
        rw [← subtreeCountFormula_cast_eq a (Nat.zero_le _), subtreeCountFormula_zero_right,
          Nat.cast_one]
      have hstep_rec : ∀ i ∈ Finset.Icc 1 t₀,
          subtreeCountFormulaRat a (j - i) (t₀ + 1 - i) =
            subtreeCountFormulaRat a (j - i) (t₀ - i) +
              ((a.bigLambda (j - t₀) : ℚ) - 1) * subtreeCountFormulaRat a (t₀ - i) (t₀ - i) := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hit₀ : i ≤ t₀ := (Finset.mem_Icc.mp hi).2
        have hr := subtreeCountFormulaRat_rec a (by omega : t₀ - i < j - i)
        have hidx1 : t₀ - i + 1 = t₀ + 1 - i := by omega
        have hidx2 : j - i - (t₀ - i) = j - t₀ := by omega
        rw [hidx1, hidx2] at hr
        rw [subtreeCountFormulaRat_self, hidx1]
        linarith
      have hterm_expand :
          ∑ i ∈ Finset.Icc 1 t₀,
              (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ + 1 - i) =
            (∑ i ∈ Finset.Icc 1 t₀, (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ - i)) +
              ((a.bigLambda (j - t₀) : ℚ) - 1) *
                ∑ i ∈ Finset.Icc 1 t₀,
                  (a.coeff i : ℚ) * subtreeCountFormulaRat a (t₀ - i) (t₀ - i) := by
        have h1 :
            ∑ i ∈ Finset.Icc 1 t₀,
                (a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ + 1 - i) =
              ∑ i ∈ Finset.Icc 1 t₀,
                ((a.coeff i : ℚ) * subtreeCountFormulaRat a (j - i) (t₀ - i) +
                  ((a.bigLambda (j - t₀) : ℚ) - 1) *
                    ((a.coeff i : ℚ) * subtreeCountFormulaRat a (t₀ - i) (t₀ - i))) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hstep_rec i hi]; ring
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrec_j := ih j ht₀_pos (Nat.le_of_succ_le htj)
      have hrec_t₀ := ih t₀ ht₀_pos le_rfl
      have hemp_t₀ : Finset.Icc (t₀ + 1) t₀ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp_t₀, Finset.sum_empty, add_zero] at hrec_t₀
      have htail_split :
          ∑ i ∈ Finset.Icc (t₀ + 1) j, (a.coeff i : ℚ) =
            (a.coeff (t₀ + 1) : ℚ) + ∑ i ∈ Finset.Icc (t₀ + 1 + 1) j, (a.coeff i : ℚ) := by
        have hIoc : Finset.Ioc (t₀ + 1) j = Finset.Icc (t₀ + 1 + 1) j := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [← Finset.add_sum_Ioc_eq_sum_Icc htj, hIoc]
      have hup := subtreeCountFormulaRat_rec a (by omega : t₀ < j)
      have hsub_t₀ := subtreeCountFormulaRat_self a t₀
      rw [h0_val, mul_one] at hsum_split
      rw [← hsub_t₀] at hup
      rw [← hrec_t₀] at hterm_expand
      linarith

/-- **Proposition ** in `ℕ` for `1 ≤ t ≤ j`:
`subtreeCountFormula a j t = ∑ i ∈ Icc 1 t, a.coeff i * subtreeCountFormula a (j - i) (t - i) +
  ∑ i ∈ Icc (t + 1) j, a.coeff i`. -/
theorem subtreeCountFormula_sat_rec (a : LinearRecSpec) {j t : ℕ} (ht : 1 ≤ t) (htj : t ≤ j) :
    subtreeCountFormula a j t =
      (∑ i ∈ Finset.Icc 1 t, a.coeff i * subtreeCountFormula a (j - i) (t - i)) +
        ∑ i ∈ Finset.Icc (t + 1) j, a.coeff i := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [subtreeCountFormula_cast_eq a htj, subtreeCountFormulaRat_sat_rec a t j ht htj]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
  rw [subtreeCountFormula_cast_eq a (by omega)]

/-- **Corollary ** (rational form): for `t ≤ j`, the shifted sequence
`n ↦ subtreeCountFormulaRat a (j + n) (t + n)` satisfies `a.toLinearRecurrence`. -/
theorem isSolution_subtreeCountFormulaRat_shift (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    a.toLinearRecurrence.IsSolution (fun n : ℕ ↦ subtreeCountFormulaRat a (j + n) (t + n)) := by
  intro n
  have h1 : 1 ≤ t + (n + a.order) := by have := a.order_pos; omega
  have hsat :=
    subtreeCountFormulaRat_sat_rec a (t + (n + a.order)) (j + (n + a.order)) h1 (by omega)
  have htail : ∑ i ∈ Finset.Icc (t + (n + a.order) + 1) (j + (n + a.order)), (a.coeff i : ℚ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [a.coeff_eq_zero_of_gt (by rw [Finset.mem_Icc] at hi; omega), Nat.cast_zero]
  have hsplit := sum_Icc_split_union
    (fun i ↦ (a.coeff i : ℚ) *
      subtreeCountFormulaRat a (j + (n + a.order) - i) (t + (n + a.order) - i))
    (by omega : a.order ≤ t + (n + a.order))
  have hzero :
      ∑ i ∈ Finset.Icc (a.order + 1) (t + (n + a.order)),
          (a.coeff i : ℚ) *
            subtreeCountFormulaRat a (j + (n + a.order) - i) (t + (n + a.order) - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [a.coeff_eq_zero_of_gt (by rw [Finset.mem_Icc] at hi; omega), Nat.cast_zero, zero_mul]
  rw [htail, add_zero, hsplit, hzero, add_zero] at hsat
  change subtreeCountFormulaRat a (j + (n + a.order)) (t + (n + a.order)) =
    ∑ i : Fin a.order, (a.coeff (a.order - i) : ℚ) *
      subtreeCountFormulaRat a (j + (n + i)) (t + (n + i))
  rw [hsat]
  refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin a.order)))
    (t := Finset.Icc 1 a.order) (fun i _ ↦ a.order - (i : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt i.isLt, Nat.sub_le _ _⟩
  · intro i₁ _ i₂ _ h; ext; omega
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmo : m ≤ a.order := (Finset.mem_Icc.mp hm).2
    exact ⟨⟨a.order - m, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  · intro i _
    rw [show j + (n + a.order) - (a.order - (i : ℕ)) = j + (n + (i : ℕ)) by omega,
      show t + (n + a.order) - (a.order - (i : ℕ)) = t + (n + (i : ℕ)) by omega]

/-- **Corollary ** (natural-number form): for `t ≤ j`, the shifted sequence
`n ↦ (subtreeCountFormula a (j + n) (t + n) : ℚ)` satisfies `a.toLinearRecurrence`. -/
theorem isSolution_subtreeCountFormula_shift (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    a.toLinearRecurrence.IsSolution
      (fun n : ℕ ↦ (subtreeCountFormula a (j + n) (t + n) : ℚ)) := by
  have hfn :
      (fun n : ℕ ↦ (subtreeCountFormula a (j + n) (t + n) : ℚ)) =
        fun n : ℕ ↦ subtreeCountFormulaRat a (j + n) (t + n) :=
    funext fun n ↦ subtreeCountFormula_cast_eq a (by omega)
  rw [hfn]
  exact isSolution_subtreeCountFormulaRat_shift a htj

end SubtreeCountFormula

section LeafAsymptotics

/-- Leading coefficient `B_c` in , defined uniformly for all `c : ℕ` by
`B * ((Λ_c - 1) + ∑_{i=c+1}^k λ_i κ^{c + 1 - i}) / (Λ - 1)`, where `B` is the dominant
coefficient of `a.seqRat` and `κ = specDomRoot a`. -/
noncomputable def leafAsymCoeff (a : LinearRecSpec) (c : ℕ) : ℝ :=
  let B := LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a)
  let κ := specDomRoot a
  B * (((a.bigLambda c : ℝ) - 1) +
      ∑ i ∈ Finset.Icc (c + 1) a.order, (a.coeff i : ℝ) * κ ^ ((c + 1 : ℤ) - i)) /
    ((a.totalLambda : ℝ) - 1)

/-- Definitional equality for `leafAsymCoeff`. -/
theorem leafAsymCoeff_def (a : LinearRecSpec) (c : ℕ) :
    leafAsymCoeff a c =
      LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) *
          (((a.bigLambda c : ℝ) - 1) +
            ∑ i ∈ Finset.Icc (c + 1) a.order,
              (a.coeff i : ℝ) * (specDomRoot a) ^ ((c + 1 : ℤ) - i)) /
        ((a.totalLambda : ℝ) - 1) :=
  rfl

/-- At `c = 0`, `leafAsymCoeff a 0 = B * (κ - 1) / (Λ - 1)`. -/
theorem leafAsymCoeff_zero (a : LinearRecSpec) :
    leafAsymCoeff a 0 =
      LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) * (specDomRoot a - 1) /
        ((a.totalLambda : ℝ) - 1) := by
  set κ := specDomRoot a
  have hκ0 : κ ≠ 0 := (specDomRoot_pos a).ne'
  have hsum : ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) * κ ^ ((1 : ℤ) - i) = κ := by
    have hterm : ∀ i ∈ Finset.Icc 1 a.order,
        (a.coeff i : ℝ) * κ ^ ((1 : ℤ) - i) = κ * ((a.coeff i : ℝ) * (κ ^ i)⁻¹) := fun i _ ↦ by
      rw [zpow_sub₀ hκ0, zpow_one, zpow_natCast, div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_coeff_mul_specDomRoot_inv_pow a,
      mul_one]
  simp only [leafAsymCoeff_def, a.bigLambda_zero, Nat.cast_zero, zero_add, zero_sub]
  rw [show ∑ i ∈ Finset.Icc 1 a.order, (a.coeff i : ℝ) * κ ^ ((1 : ℤ) - i) = κ from hsum]
  ring

/-- For `a.order ≤ c`, `leafAsymCoeff a c = B`. -/
theorem leafAsymCoeff_of_order_le (a : LinearRecSpec) {c : ℕ} (hc : a.order ≤ c) :
    leafAsymCoeff a c = LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) := by
  have hden : (a.totalLambda : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (a.totalLambda : ℝ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  rw [leafAsymCoeff_def, a.bigLambda_eq_totalLambda_of_le hc, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty, add_zero, mul_div_cancel_right₀ _ hden]

/-- For every `c : ℕ`, `0 < leafAsymCoeff a c`. -/
theorem leafAsymCoeff_pos (a : LinearRecSpec) (c : ℕ) : 0 < leafAsymCoeff a c := by
  have hB : 0 < LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) :=
    dominantCoeff_seqRat_pos a
  have hκ : 0 < specDomRoot a := specDomRoot_pos a
  have hden : (0 : ℝ) < (a.totalLambda : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (a.totalLambda : ℝ) := by exact_mod_cast a.two_le_totalLambda
    linarith
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [leafAsymCoeff_zero]
    have hκ1 : 0 < specDomRoot a - 1 := sub_pos.mpr (one_lt_specDomRoot a)
    positivity
  · rw [leafAsymCoeff_def]
    refine div_pos (mul_pos hB ?_) hden
    have hbig1 : (1 : ℝ) ≤ (a.bigLambda c : ℝ) := by
      exact_mod_cast le_trans a.one_le_bigLambda_one (a.bigLambda_mono (Nat.pos_of_ne_zero hc0))
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc (c + 1) a.order,
        (a.coeff i : ℝ) * (specDomRoot a) ^ ((c + 1 : ℤ) - i) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hκ.le _)
    by_cases hord : c < a.order
    · have hsingle := Finset.single_le_sum
        (f := fun i ↦ (a.coeff i : ℝ) * (specDomRoot a) ^ ((c + 1 : ℤ) - i))
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hκ.le _))
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : a.order ∈ Finset.Icc (c + 1) a.order)
      have hterm_pos : 0 < (a.coeff a.order : ℝ) * (specDomRoot a) ^ ((c + 1 : ℤ) - a.order) :=
        mul_pos (Nat.cast_pos.mpr a.coeff_order_pos) (zpow_pos hκ _)
      linarith
    · rw [a.bigLambda_eq_totalLambda_of_le (le_of_not_gt hord)]
      have h2 : (2 : ℝ) ≤ (a.totalLambda : ℝ) := by exact_mod_cast a.two_le_totalLambda
      linarith

/-- Algebraic expansion of `leafAsymCoeff a c` factoring out `(a.totalLambda - 1)⁻¹`, matching
 lines 1280–1282. -/
theorem leafAsymCoeff_eq (a : LinearRecSpec) (c : ℕ) :
    leafAsymCoeff a c =
      (1 / ((a.totalLambda : ℝ) - 1)) *
        (((a.bigLambda c : ℝ) - 1) * LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) +
          ∑ i ∈ Finset.Icc (c + 1) a.order,
            (a.coeff i : ℝ) * LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) *
              (specDomRoot a) ^ ((c + 1 : ℤ) - i)) := by
  rw [leafAsymCoeff_def, div_eq_mul_inv, mul_add]
  have hsum :
      LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) *
          ∑ i ∈ Finset.Icc (c + 1) a.order,
            (a.coeff i : ℝ) * (specDomRoot a) ^ ((c + 1 : ℤ) - i) =
        ∑ i ∈ Finset.Icc (c + 1) a.order,
          (a.coeff i : ℝ) * LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) *
            (specDomRoot a) ^ ((c + 1 : ℤ) - i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hsum]; ring

private lemma seq_shift_div_pow_tendsto (a : LinearRecSpec) (d : ℤ) :
    Tendsto (fun t : ℕ ↦ (a.seq ((t : ℤ) + d) : ℝ) / (specDomRoot a) ^ t) atTop
      (nhds (LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) * (specDomRoot a) ^ d)) := by
  set κ := specDomRoot a
  set B := LinearRecurrence.dominantCoeff a.seqRat κ
  have hκ0 : κ ≠ 0 := (specDomRoot_pos a).ne'
  let N : ℕ := d.natAbs
  have hNd : 0 ≤ (N : ℤ) + d := by dsimp [N]; omega
  let m : ℕ := ((N : ℤ) + d).natAbs
  have hm_eq : (m : ℤ) = (N : ℤ) + d := by dsimp [m]; omega
  have hshift : Tendsto (fun t : ℕ ↦ (a.seq (t + m : ℕ) : ℝ) / κ ^ (t + m)) atTop (nhds B) :=
    (seq_binet_asymptotics a).comp (tendsto_add_atTop_nat m)
  have hres :
      Tendsto (fun t : ℕ ↦ (a.seq (((t + N : ℕ) : ℤ) + d) : ℝ) / κ ^ (t + N)) atTop
        (nhds (B * κ ^ d)) := by
    refine (hshift.mul_const (κ ^ d)).congr fun t ↦ ?_
    have hidx : (((t + N : ℕ) : ℤ) + d) = ((t + m : ℕ) : ℤ) := by omega
    have hpow_m : κ ^ (t + m) = κ ^ (t + N) * κ ^ d := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hκ0]
      congr 1; omega
    rw [hidx, hpow_m]
    field_simp [pow_ne_zero (t + N) hκ0, zpow_ne_zero d hκ0]
  rw [← tendsto_add_atTop_iff_nat N]
  simpa using hres

/-- **Lemma **: for every fixed `c : ℕ`,
`(subtreeCountFormula a (t + c) t : ℝ) / (specDomRoot a) ^ t → leafAsymCoeff a c`. -/
theorem subtreeCountFormula_asymptotics (a : LinearRecSpec) (c : ℕ) :
    Tendsto (fun t : ℕ ↦ (subtreeCountFormula a (t + c) t : ℝ) / (specDomRoot a) ^ t) atTop
      (nhds (leafAsymCoeff a c)) := by
  set κ := specDomRoot a
  set B := LinearRecurrence.dominantCoeff a.seqRat κ
  have hcast :
      ∀ t : ℕ,
        (subtreeCountFormula a (t + c) t : ℝ) / κ ^ t =
          (((a.bigLambda c : ℝ) - 1) * ((a.seq t : ℝ) / κ ^ t) +
              ∑ i ∈ Finset.Icc (c + 1) a.order,
                (a.coeff i : ℝ) * ((a.seq ((t : ℤ) + ((c + 1 : ℤ) - i)) : ℝ) / κ ^ t)) /
            ((a.totalLambda : ℝ) - 1) := by
    intro t
    have hr := congrArg (Rat.cast (K := ℝ))
      ((subtreeCountFormula_cast_eq a (Nat.le_add_right t c)).trans
        (subtreeCountFormulaRat_eq_add a (t + c) t))
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_sum, Nat.add_sub_cancel_left] at hr
    rw [hr]
    have hsum_eq :
        ∑ i ∈ Finset.Icc (c + 1) a.order,
            (a.coeff i : ℝ) * (a.seq (((t + c : ℕ) : ℤ) + 1 - i) : ℝ) =
          ∑ i ∈ Finset.Icc (c + 1) a.order,
            (a.coeff i : ℝ) * (a.seq ((t : ℤ) + ((c + 1 : ℤ) - i)) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show ((t + c : ℕ) : ℤ) + 1 - (i : ℤ) = (t : ℤ) + ((c + 1 : ℤ) - i) by omega]
    rw [hsum_eq, div_div, mul_comm ((a.totalLambda : ℝ) - 1), ← div_div, add_div, Finset.sum_div]
    congr 2
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm1 := (seq_binet_asymptotics a).const_mul ((a.bigLambda c : ℝ) - 1)
  have hterm2 := tendsto_finset_sum' (Finset.Icc (c + 1) a.order) fun i _ ↦
    (seq_shift_div_pow_tendsto a ((c + 1 : ℤ) - i)).const_mul (a.coeff i : ℝ)
  have hdiv := (hterm1.add hterm2).div_const ((a.totalLambda : ℝ) - 1)
  have heq_lim :
      (((a.bigLambda c : ℝ) - 1) * B +
          ∑ i ∈ Finset.Icc (c + 1) a.order, (a.coeff i : ℝ) * (B * κ ^ ((c + 1 : ℤ) - i))) /
        ((a.totalLambda : ℝ) - 1) =
      leafAsymCoeff a c := by
    rw [leafAsymCoeff_def]
    congr 1
    have hsum_B :
        ∑ i ∈ Finset.Icc (c + 1) a.order, (a.coeff i : ℝ) * (B * κ ^ ((c + 1 : ℤ) - i)) =
          B * ∑ i ∈ Finset.Icc (c + 1) a.order, (a.coeff i : ℝ) * κ ^ ((c + 1 : ℤ) - i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_B]; ring
  rw [heq_lim] at hdiv
  exact hdiv.congr fun t ↦ (hcast t).symm

/-- Partial-sum asymptotics for `r ↦ subtreeCountFormula a (r + c) r` (
applied to ), matching `N*` node counts in :
`(∑ r ∈ Icc 0 t, (subtreeCountFormula a (r + c) r : ℝ)) / κ^t →
  leafAsymCoeff a c * (κ / (κ - 1))`. -/
theorem subtreeCountFormula_partialSum_asymptotics (a : LinearRecSpec) (c : ℕ) :
    Tendsto
      (fun t : ℕ ↦
        (∑ r ∈ Finset.Icc 0 t, (subtreeCountFormula a (r + c) r : ℝ)) / (specDomRoot a) ^ t)
      atTop
      (nhds (leafAsymCoeff a c * (specDomRoot a / (specDomRoot a - 1)))) :=
  tendsto_sum_Icc_div_pow_of_tendsto (one_lt_specDomRoot a)
    (subtreeCountFormula_asymptotics a c)

end LeafAsymptotics

end Papers.arxiv_2203_09340
