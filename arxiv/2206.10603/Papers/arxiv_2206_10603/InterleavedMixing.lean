module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Emanuele Viola, "Quasirandom
   groups enjoy interleaved mixing", arXiv:2206.10603, https://arxiv.org/abs/2206.10603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Quasirandom
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_10603.TraceBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Interleaved Mixing in Quasirandom Groups

This module derives the main interleaved mixing theorem and the uniform-density illustration of
Derksen–Viola (`arXiv:2206.10603`):

1. `interleaved_mixing_one_succ`: identity mixing for `t = n + 1` combining `\eqref{eq:error}`,
   `\eqref{eq:main-claim}`, `Group.IsQuasirandom`, Cauchy–Schwarz, and Parseval
   (`sum_dim_pow_mul_tensorFourierSqNorm_le`).
2. `shiftLeftFirst`: left-multiplication shift on coordinate `0`, reducing mixing at any `g : G`
   to mixing at `1 : G`.
3. `interleaved_mixing_pmf` & `interleaved_mixing_indepFun`: Abstract main theorem (lines 76–82)
   for finite `d`-quasirandom groups (`d ≥ 1`, `t ≥ 1`), in both `PMF` and `IndepFun` forms.
4. `uniformFinsetPMF` & `interleaved_mixing_uniformOn`: uniform-density corollary
   (`|G|⁻¹ d^{-(t-1)} (αβ)^{-1/2}`, lines 123–125).
5. `alternatingGroup_five_interleaved_mixing_witness`,
   `alternatingGroup_five_interleaved_mixing_proper_witness`, and
   `alternatingGroup_five_interleaved_mixing_indepFun_witness`: concrete non-degenerate
   intended-domain witnesses on `alternatingGroup (Fin 5)` with `d = 2, t = 2`.

## Main declarations

* `Papers.arxiv_2206_10603.shiftLeftFirst`
* `Papers.arxiv_2206_10603.interleaved_mixing_pmf`
* `Papers.arxiv_2206_10603.interleaved_mixing_indepFun`
* `Papers.arxiv_2206_10603.uniformFinsetPMF`
* `Papers.arxiv_2206_10603.interleaved_mixing_uniformOn`
* `Papers.arxiv_2206_10603.alternatingGroup_five_interleaved_mixing_witness`
* `Papers.arxiv_2206_10603.alternatingGroup_five_interleaved_mixing_proper_witness`
* `Papers.arxiv_2206_10603.alternatingGroup_five_interleaved_mixing_indepFun_witness`

## Formalization Notes

See `README.md#formalization-notes` for minor proof-prose typos (`d^t` vs `d^{t-1}` on line
159 and cyclic `Ŷ` indices on line 192).
-/

public section

namespace Papers.arxiv_2206_10603

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

section MainTheorem

private lemma interleaved_mixing_one_succ {G : Type*} [Group G] [Fintype G]
    (n : ℕ) {d : ℕ} (hd : 0 < d) (hG : Group.IsQuasirandom G d)
    (X Y : PMF (Fin (n + 1) → G)) :
    |(interleavedDist X Y 1).toReal - (Fintype.card G : ℝ)⁻¹| ≤
      ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) / (d : ℝ) ^ n) *
        Real.sqrt (((Fintype.card G : ℝ) ^ (n + 1))⁻¹ * ∑ h : Fin (n + 1) → G, (X h).toReal ^ 2) *
        Real.sqrt
          (((Fintype.card G : ℝ) ^ (n + 1))⁻¹ * ∑ h : Fin (n + 1) → G, (Y h).toReal ^ 2) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (TauCeti.IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  let S : Finset (TauCeti.IrrepClass ℂ G) := Finset.univ.erase (trivialIrrepClass G)
  have herr :
      |(interleavedDist X Y 1).toReal - (Fintype.card G : ℝ)⁻¹| ≤
        ∑ i ∈ S,
          ((TauCeti.IrrepClass.model i).dim : ℝ) *
            ‖LinearMap.trace ℂ _
              ((TauCeti.IrrepClass.model i).fourierOp
                (pmfToContinuous (interleavedDist X Y))).toLinearMap‖ := by
    have hraw := abs_pmf_one_sub_inv_card_le (interleavedDist X Y)
    rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (trivialIrrepClass G))] at hraw
    simp only [↓reduceIte, add_zero] at hraw
    refine hraw.trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  have hstep1 :
      |(interleavedDist X Y 1).toReal - (Fintype.card G : ℝ)⁻¹| ≤
        ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) / (d : ℝ) ^ n) *
          ∑ i ∈ S,
            Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
                tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
              Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
                tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y) := by
    refine herr.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : i ≠ trivialIrrepClass G := Finset.ne_of_mem_erase hi
    have hntriv : ¬ (TauCeti.IrrepClass.model i).rep.toRepresentation.IsTrivial := by
      rwa [← irrepClass_eq_trivial_iff]
    have hdim_ge : d ≤ (TauCeti.IrrepClass.model i).dim := hG.le_dim_irrepModel hntriv
    have hclaim := norm_trace_fourierOp_interleavedDist_le (TauCeti.IrrepClass.model i) n X Y
    have hmul1 :
        ((TauCeti.IrrepClass.model i).dim : ℝ) *
            ‖LinearMap.trace ℂ _
              ((TauCeti.IrrepClass.model i).fourierOp
                (pmfToContinuous (interleavedDist X Y))).toLinearMap‖ ≤
          ((TauCeti.IrrepClass.model i).dim : ℝ) *
            ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y)) :=
      mul_le_mul_of_nonneg_left hclaim (Nat.cast_nonneg _)
    have hdiv_ge_one : (1 : ℝ) ≤ (((TauCeti.IrrepClass.model i).dim : ℝ) / (d : ℝ)) ^ n := by
      refine one_le_pow₀ ((one_le_div (Nat.cast_pos.mpr hd)).mpr ?_)
      exact_mod_cast hdim_ge
    have hdim_pow :
        ((TauCeti.IrrepClass.model i).dim : ℝ) ≤
          ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) / (d : ℝ) ^ n := by
      have h1 : ((TauCeti.IrrepClass.model i).dim : ℝ) * 1 ≤
          ((TauCeti.IrrepClass.model i).dim : ℝ) *
            (((TauCeti.IrrepClass.model i).dim : ℝ) / (d : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_left hdiv_ge_one (Nat.cast_nonneg _)
      simpa [pow_succ, div_pow, mul_div_assoc', mul_comm] using h1
    have hmul2 :
        ((TauCeti.IrrepClass.model i).dim : ℝ) *
            ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y)) ≤
          (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) / (d : ℝ) ^ n) *
            ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
              Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y)) :=
      mul_le_mul_of_nonneg_right hdim_pow (by positivity)
    refine hmul1.trans (hmul2.trans_eq ?_)
    have hdim_nonneg : (0 : ℝ) ≤ ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) := by positivity
    rw [Real.sqrt_mul hdim_nonneg, Real.sqrt_mul hdim_nonneg]
    have hsq :
        Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1)) *
            Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1)) =
          ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) :=
      Real.mul_self_sqrt hdim_nonneg
    calc
      (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) / (d : ℝ) ^ n) *
          ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) *
            Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
            Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y))
          = ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) / (d : ℝ) ^ n) *
              (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
                (Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
                  Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y))) := by
            ring
      _ = ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) / (d : ℝ) ^ n) *
            ((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1)) *
                Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1))) *
              (Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
                Real.sqrt (tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y))) := by
            rw [hsq]
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
      tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X))
    (fun i ↦ Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
      tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y))
  have hcs_sqrt :
      (∑ i ∈ S,
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
            Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y)) ≤
        Real.sqrt (∑ i : TauCeti.IrrepClass ℂ G,
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
          Real.sqrt (∑ i : TauCeti.IrrepClass ℂ G,
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y) := by
    have hnonneg :
        0 ≤ ∑ i ∈ S,
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) *
            Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_X :
        (∑ i ∈ S, Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
            tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) ^ 2) ≤
          ∑ i : TauCeti.IrrepClass ℂ G,
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X := by
      have hterm : ∀ i ∈ S,
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X) ^ 2 =
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) X := fun i _ ↦
        Real.sq_sqrt (mul_nonneg (by positivity) (tensorFourierSqNorm_nonneg _ _ _))
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
        mul_nonneg (by positivity) (tensorFourierSqNorm_nonneg _ _ _)
    have hsq_Y :
        (∑ i ∈ S, Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
            tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y) ^ 2) ≤
          ∑ i : TauCeti.IrrepClass ℂ G,
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y := by
      have hterm : ∀ i ∈ S,
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y) ^ 2 =
            ((TauCeti.IrrepClass.model i).dim : ℝ) ^ (n + 1) *
              tensorFourierSqNorm (TauCeti.IrrepClass.model i) (n + 1) Y := fun i _ ↦
        Real.sq_sqrt (mul_nonneg (by positivity) (tensorFourierSqNorm_nonneg _ _ _))
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
        mul_nonneg (by positivity) (tensorFourierSqNorm_nonneg _ _ _)
    rw [← Real.sqrt_sq hnonneg]
    refine (Real.sqrt_le_sqrt hcs).trans ?_
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt hsq_X) (Real.sqrt_le_sqrt hsq_Y)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrawX := sum_dim_pow_mul_tensorFourierSqNorm_le (Nat.succ_pos n) X
  rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim] at hrawX
  have hrawY := sum_dim_pow_mul_tensorFourierSqNorm_le (Nat.succ_pos n) Y
  rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim] at hrawY
  have hparsevalX := Real.sqrt_le_sqrt hrawX
  have hparsevalY := Real.sqrt_le_sqrt hrawY
  have hstep2 := mul_le_mul hparsevalX hparsevalY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hstep3 := hcs_sqrt.trans hstep2
  have hfinal := hstep1.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
  simpa [mul_assoc] using hfinal

/-- Left-multiplication shift on the first coordinate `0`, used to reduce mixing at `g` to mixing
at `1`. -/
@[expose] def shiftLeftFirst {G : Type*} [Group G] {t : ℕ} (g : G) (x : Fin t → G) :
    Fin t → G :=
  fun k ↦ if k.val = 0 then g⁻¹ * x k else x k

/-- Definitional unfolding of `shiftLeftFirst`. -/
theorem shiftLeftFirst_def {G : Type*} [Group G] {t : ℕ} (g : G) (x : Fin t → G) :
    shiftLeftFirst g x = fun k ↦ if k.val = 0 then g⁻¹ * x k else x k :=
  rfl

private def shiftLeftFirstEquiv {G : Type*} [Group G] {t : ℕ} (g : G) :
    (Fin t → G) ≃ (Fin t → G) where
  toFun := shiftLeftFirst g
  invFun := shiftLeftFirst g⁻¹
  left_inv x := by
    ext k
    simp only [shiftLeftFirst_def]
    split_ifs <;> simp
  right_inv x := by
    ext k
    simp only [shiftLeftFirst_def]
    split_ifs <;> simp

private lemma interleavedProd_shiftLeftFirst {G : Type*} [Group G] {t : ℕ} (ht : 0 < t)
    (g : G) (x y : Fin t → G) :
    interleavedProd t (shiftLeftFirst g x) y = g⁻¹ * interleavedProd t x y := by
  cases t with
  | zero => exact absurd ht (Nat.lt_irrefl 0)
  | succ n =>
    rw [interleavedProd_succ, interleavedProd_succ]
    have h0 : shiftLeftFirst g x 0 = g⁻¹ * x 0 := by simp [shiftLeftFirst_def]
    have hsucc : (fun k : Fin n ↦ shiftLeftFirst g x k.succ) = fun k ↦ x k.succ := by
      ext k
      simp [shiftLeftFirst_def]
    rw [h0, hsucc]
    group

private lemma pmf_map_shiftLeftFirst_apply {G : Type*} [Group G] [Finite G] {t : ℕ}
    (X : PMF (Fin t → G)) (g : G) (h : Fin t → G) :
    PMF.map (shiftLeftFirst g) X h = X ((shiftLeftFirstEquiv g).symm h) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((shiftLeftFirstEquiv g).symm h)]
  · have hap : shiftLeftFirst g ((shiftLeftFirstEquiv g).symm h) = h :=
      (shiftLeftFirstEquiv g).apply_symm_apply h
    simp [hap]
  · intro a _ ha
    split_ifs with hcond
    · exact absurd ((shiftLeftFirstEquiv g).eq_symm_apply.mpr hcond.symm) ha
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma interleavedDist_map_shiftLeftFirst_one {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : 0 < t) (X Y : PMF (Fin t → G)) (g : G) :
    (interleavedDist (PMF.map (shiftLeftFirst g) X) Y 1).toReal =
      (interleavedDist X Y g).toReal := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [interleavedDist_apply, interleavedDist_apply]
  refine Fintype.sum_equiv (shiftLeftFirstEquiv g).symm _ _ fun x ↦ ?_
  rw [pmf_map_shiftLeftFirst_apply X g x]
  have hp : ∀ y, (interleavedProd t x y = 1 ↔
      interleavedProd t ((shiftLeftFirstEquiv g).symm x) y = g) := by
    intro y
    have hinv : x = shiftLeftFirst g ((shiftLeftFirstEquiv g).symm x) :=
      ((shiftLeftFirstEquiv g).apply_symm_apply x).symm
    conv_lhs => rw [hinv]
    rw [interleavedProd_shiftLeftFirst ht g, inv_mul_eq_one, eq_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [hp y]

private lemma sum_sq_map_shiftLeftFirst {G : Type*} [Group G] [Fintype G]
    {t : ℕ} (X : PMF (Fin t → G)) (g : G) :
    ∑ h : Fin t → G, (PMF.map (shiftLeftFirst g) X h).toReal ^ 2 =
      ∑ h : Fin t → G, (X h).toReal ^ 2 := by
  classical
  refine Fintype.sum_equiv (shiftLeftFirstEquiv g).symm _ _ fun h ↦ ?_
  rw [pmf_map_shiftLeftFirst_apply X g h]

/-- **Main theorem (Derksen–Viola, Abstract, lines 76–82), `PMF` form.**
If `G` is a finite `d`-quasirandom group (`d ≥ 1`), `t ≥ 1`, and `X, Y : PMF (Fin t → G)` are
distributions over `G^t`, then for every `g : G`:
`|(interleavedDist X Y g).toReal - 1 / |G|| ≤ (|G|^{2t-1} / d^{t-1}) √(E X^2) √(E Y^2)`. -/
theorem interleaved_mixing_pmf {G : Type*} [Group G] [Fintype G]
    {t d : ℕ} (ht : 0 < t) (hd : 0 < d) (hG : Group.IsQuasirandom G d)
    (X Y : PMF (Fin t → G)) (g : G) :
    |((interleavedDist X Y) g).toReal - (Fintype.card G : ℝ)⁻¹| ≤
      ((Fintype.card G : ℝ) ^ (2 * t - 1) / (d : ℝ) ^ (t - 1)) *
        Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ * ∑ h : Fin t → G, (X h).toReal ^ 2) *
        Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ * ∑ h : Fin t → G, (Y h).toReal ^ 2) := by
  cases t with
  | zero => exact absurd ht (Nat.lt_irrefl 0)
  | succ n =>
    rw [← interleavedDist_map_shiftLeftFirst_one ht X Y g]
    have hmix := interleaved_mixing_one_succ n hd hG (PMF.map (shiftLeftFirst g) X) Y
    rw [sum_sq_map_shiftLeftFirst X g] at hmix
    simpa [Nat.succ_sub_one] using hmix

/-- **Main theorem (Derksen–Viola, Abstract, lines 76–82), independent random variable form.**
For a finite `d`-quasirandom group `G` (`d ≥ 1`), `t ≥ 1`, and independent measurable random
vectors `X, Y : Ω → (Fin t → G)` (`X ⟂ᵢ[P] Y`) on a probability space `(Ω, P)`, for every
`g : G`:
`|P[X₁Y₁⋯XₜYₜ = g] - 1/|G|| ≤`
`  (|G|^{2t-1}/d^{t-1}) √(E_{h ∈ G^t} P[X = h]^2) √(E_{h ∈ G^t} P[Y = h]^2)`. -/
theorem interleaved_mixing_indepFun {Ω G : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {t d : ℕ} (ht : 0 < t) (hd : 0 < d)
    (hG : Group.IsQuasirandom G d) {X Y : Ω → Fin t → G} (hX : Measurable X)
    (hY : Measurable Y) (hindep : X ⟂ᵢ[P] Y) (g : G) :
    |P.real {ω | interleavedProd t (X ω) (Y ω) = g} - (Fintype.card G : ℝ)⁻¹| ≤
      ((Fintype.card G : ℝ) ^ (2 * t - 1) / (d : ℝ) ^ (t - 1)) *
        Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ *
          ∑ h : Fin t → G, (P.real {ω | X ω = h}) ^ 2) *
        Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ *
          ∑ h : Fin t → G, (P.real {ω | Y ω = h}) ^ 2) := by
  classical
  let μX : PMF (Fin t → G) := (P.map X).toPMF
  let μY : PMF (Fin t → G) := (P.map Y).toPMF
  have hμX : ∀ h : Fin t → G, (μX h).toReal = P.real {ω | X ω = h} := fun h ↦ by
    simp only [μX, Measure.toPMF_apply, measureReal_def]
    rw [Measure.map_apply hX (measurableSet_singleton h)]
    rfl
  have hμY : ∀ h : Fin t → G, (μY h).toReal = P.real {ω | Y ω = h} := fun h ↦ by
    simp only [μY, Measure.toPMF_apply, measureReal_def]
    rw [Measure.map_apply hY (measurableSet_singleton h)]
    rfl
  have hprob : P.real {ω | interleavedProd t (X ω) (Y ω) = g} =
      (interleavedDist μX μY g).toReal := by
    let S : Finset ((Fin t → G) × (Fin t → G)) :=
      Finset.univ.filter fun p ↦ interleavedProd t p.1 p.2 = g
    have hset : {ω | interleavedProd t (X ω) (Y ω) = g} =
        ⋃ p ∈ S, (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) := by
      ext ω
      simp [S]
    have hdisj : Set.PairwiseDisjoint (S : Set ((Fin t → G) × (Fin t → G)))
        (fun p ↦ X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) := by
      rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro ω ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
      exact hne (Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))
    have hm : ∀ p ∈ S, MeasurableSet (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2}) := fun p _ ↦
      (hX (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
    rw [measureReal_def, hset, measure_biUnion_finset hdisj hm,
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top P _)]
    have hind : ∀ p : (Fin t → G) × (Fin t → G),
        (P (X ⁻¹' {p.1} ∩ Y ⁻¹' {p.2})).toReal = (μX p.1).toReal * (μY p.2).toReal := by
      intro p
      rw [hindep.measure_inter_preimage_eq_mul {p.1} {p.2}
        (measurableSet_singleton p.1) (measurableSet_singleton p.2), ENNReal.toReal_mul]
      simp [μX, μY, Measure.toPMF_apply, Measure.map_apply hX (measurableSet_singleton p.1),
        Measure.map_apply hY (measurableSet_singleton p.2)]
    rw [Finset.sum_congr rfl (fun p _ ↦ hind p), Finset.sum_filter, Fintype.sum_prod_type]
    rw [interleavedDist_apply]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [hprob]
  simpa [hμX, hμY] using interleaved_mixing_pmf ht hd hG μX μY g

end MainTheorem

section UniformCorollary

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset s) := by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp [ENNReal.div_self hcard (ENNReal.natCast_ne_top s.card)]

/-- The uniform probability distribution on a nonempty finset `s : Finset α`, obtained from
Mathlib's `MeasureTheory.Measure.uniformOfFinset` with the discrete measurable space on `α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [Countable α] (s : Finset α) (hs : s.Nonempty) :
    PMF α := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset s) :=
    isProbabilityMeasure_uniformOfFinset s hs
  exact (MeasureTheory.Measure.uniformOfFinset s).toPMF

@[simp]
theorem uniformFinsetPMF_apply {α : Type*} [Countable α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset s) :=
    isProbabilityMeasure_uniformOfFinset s hs
  rw [uniformFinsetPMF, Measure.toPMF_apply, MeasureTheory.Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

private lemma sum_sq_uniformFinsetPMF {α : Type*} [Fintype α] (s : Finset α) (hs : s.Nonempty) :
    ∑ h : α, ((uniformFinsetPMF s hs h).toReal) ^ 2 = (s.card : ℝ)⁻¹ := by
  classical
  simp_rw [uniformFinsetPMF_apply]
  have hterm : ∀ h : α,
      ((if h ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0).toReal) ^ 2 =
        if h ∈ s then ((s.card : ℝ)⁻¹) ^ 2 else 0 := by
    intro h
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [sq, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- **Uniform-density corollary (Derksen–Viola, lines 123–125).**
If `X` is uniform on `A ⊆ G^t` of density `α = |A| / |G|^t > 0` and `Y` is uniform on `B ⊆ G^t`
of density `β = |B| / |G|^t > 0`, then for every `g : G`,
`|(interleavedDist X Y g).toReal - 1 / |G|| ≤ |G|⁻¹ * d^{-(t - 1)} * (α * β)^{-1/2}`. -/
theorem interleaved_mixing_uniformOn {G : Type*} [Group G] [Fintype G]
    {t d : ℕ} (ht : 0 < t) (hd : 0 < d) (hG : Group.IsQuasirandom G d)
    (A B : Finset (Fin t → G)) (hA : A.Nonempty) (hB : B.Nonempty) (g : G) :
    let α : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) ^ t
    let β : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) ^ t
    |((interleavedDist (uniformFinsetPMF A hA) (uniformFinsetPMF B hB)) g).toReal -
        (Fintype.card G : ℝ)⁻¹| ≤
      (Fintype.card G : ℝ)⁻¹ * ((d : ℝ) ^ (t - 1))⁻¹ * (Real.sqrt (α * β))⁻¹ := by
  intro α β
  have hpmf := interleaved_mixing_pmf ht hd hG
    (uniformFinsetPMF A hA) (uniformFinsetPMF B hB) g
  rw [sum_sq_uniformFinsetPMF, sum_sq_uniformFinsetPMF] at hpmf
  have hGt_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hα_pos : 0 < α := div_pos hA_pos hGt_pos
  have hβ_pos : 0 < β := div_pos hB_pos hGt_pos
  have hXA : Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ * (A.card : ℝ)⁻¹) =
      ((Fintype.card G : ℝ) ^ t)⁻¹ * (Real.sqrt α)⁻¹ := by
    have heq : ((Fintype.card G : ℝ) ^ t)⁻¹ * (A.card : ℝ)⁻¹ =
        (((Fintype.card G : ℝ) ^ t)⁻¹) ^ 2 * α⁻¹ := by
      simp only [α]
      field_simp
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hGt_pos.le), Real.sqrt_inv]
  have hYB : Real.sqrt (((Fintype.card G : ℝ) ^ t)⁻¹ * (B.card : ℝ)⁻¹) =
      ((Fintype.card G : ℝ) ^ t)⁻¹ * (Real.sqrt β)⁻¹ := by
    have heq : ((Fintype.card G : ℝ) ^ t)⁻¹ * (B.card : ℝ)⁻¹ =
        (((Fintype.card G : ℝ) ^ t)⁻¹) ^ 2 * β⁻¹ := by
      simp only [β]
      field_simp
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hGt_pos.le), Real.sqrt_inv]
  rw [hXA, hYB] at hpmf
  refine hpmf.trans_eq ?_
  have hexp : 2 * t - 1 + 1 = t + t := by omega
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow_ne : (Fintype.card G : ℝ) ^ (2 * t - 1) ≠ 0 := pow_ne_zero _ hG_ne
  have hpowG : (Fintype.card G : ℝ) ^ (2 * t - 1) *
      (((Fintype.card G : ℝ) ^ t)⁻¹ * ((Fintype.card G : ℝ) ^ t)⁻¹) =
      (Fintype.card G : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_add, ← hexp, pow_add, pow_one, mul_inv, mul_comm ((_ : ℝ)⁻¹),
      ← mul_assoc, mul_right_comm, mul_inv_cancel₀ hpow_ne, one_mul]
  calc
    ((Fintype.card G : ℝ) ^ (2 * t - 1) / (d : ℝ) ^ (t - 1)) *
        (((Fintype.card G : ℝ) ^ t)⁻¹ * (Real.sqrt α)⁻¹) *
        (((Fintype.card G : ℝ) ^ t)⁻¹ * (Real.sqrt β)⁻¹)
        = ((Fintype.card G : ℝ) ^ (2 * t - 1) *
            (((Fintype.card G : ℝ) ^ t)⁻¹ * ((Fintype.card G : ℝ) ^ t)⁻¹)) *
            ((d : ℝ) ^ (t - 1))⁻¹ * ((Real.sqrt α)⁻¹ * (Real.sqrt β)⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ = _ := by
          rw [hpowG]
          congr 1
          rw [← mul_inv, ← Real.sqrt_mul hα_pos.le]

/-- Non-vacuous intended-domain witness: the alternating group `alternatingGroup (Fin 5)`
(of cardinality `60`) is `2`-quasirandom, so the interleaved mixing bound holds concretely at
`t = 2`, `d = 2` for uniform distributions over `Fin 2 → alternatingGroup (Fin 5)`. -/
theorem alternatingGroup_five_interleaved_mixing_witness (g : alternatingGroup (Fin 5)) :
    let X : PMF (Fin 2 → alternatingGroup (Fin 5)) :=
      uniformFinsetPMF Finset.univ Finset.univ_nonempty
    |((interleavedDist X X) g).toReal - (Fintype.card (alternatingGroup (Fin 5)) : ℝ)⁻¹| ≤
      (Fintype.card (alternatingGroup (Fin 5)) : ℝ)⁻¹ * ((2 : ℝ) ^ (2 - 1))⁻¹ *
        (Real.sqrt (1 * 1))⁻¹ := by
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hnc : ∃ x y : alternatingGroup (Fin 5), x * y ≠ y * x := by
    let x : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2,
        Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
    let y : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3,
        Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
    refine ⟨x, y, fun h ↦ ?_⟩
    have hval := congrArg (fun σ : alternatingGroup (Fin 5) ↦ (σ : Equiv.Perm (Fin 5)) 0) h
    revert hval
    decide
  have hq : Group.IsQuasirandom (alternatingGroup (Fin 5)) 2 :=
    Group.isQuasirandom_two_of_isSimpleGroup hnc
  have hmix := interleaved_mixing_uniformOn (by decide : 0 < 2) (by decide : 0 < 2) hq
    (Finset.univ : Finset (Fin 2 → alternatingGroup (Fin 5)))
    Finset.univ Finset.univ_nonempty Finset.univ_nonempty g
  have hcard_ne : (Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2 ≠ 0 := by positivity
  have hdens :
      ((Finset.univ : Finset (Fin 2 → alternatingGroup (Fin 5))).card : ℝ) /
        (Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2 = 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_self hcard_ne]
  rw [hdens] at hmix
  exact hmix

/-- Strictly non-degenerate intended-domain witness for `interleaved_mixing_uniformOn` (and
`interleaved_mixing_pmf`): on `alternatingGroup (Fin 5)` (`|A₅| = 60`, non-abelian simple,
`2`-quasirandom) at `t = 2, d = 2`, a `2`-element proper subset `A ⊂ (Fin 2 → A₅)` has density
`1 / 1800 ∈ (0, 1)` and satisfies the exact uniform-density interleaved mixing bound. -/
theorem alternatingGroup_five_interleaved_mixing_proper_witness :
    ∃ (A : Finset (Fin 2 → alternatingGroup (Fin 5))) (hA : A.Nonempty),
      A ≠ Finset.univ ∧
      (A.card : ℝ) / (Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2 = 1 / 1800 ∧
      ∀ g : alternatingGroup (Fin 5),
        |((interleavedDist (uniformFinsetPMF A hA) (uniformFinsetPMF A hA)) g).toReal -
            (Fintype.card (alternatingGroup (Fin 5)) : ℝ)⁻¹| ≤
          (Fintype.card (alternatingGroup (Fin 5)) : ℝ)⁻¹ * ((2 : ℝ) ^ (2 - 1))⁻¹ *
            (Real.sqrt ((1 / 1800 : ℝ) * (1 / 1800 : ℝ)))⁻¹ := by
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  let x₀ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  let y₀ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  have hnc : ∃ x y : alternatingGroup (Fin 5), x * y ≠ y * x := by
    refine ⟨x₀, y₀, fun h ↦ ?_⟩
    have hval := congrArg (fun σ : alternatingGroup (Fin 5) ↦ (σ : Equiv.Perm (Fin 5)) 0) h
    revert hval
    decide
  have hq : Group.IsQuasirandom (alternatingGroup (Fin 5)) 2 :=
    Group.isQuasirandom_two_of_isSimpleGroup hnc
  let f₀ : Fin 2 → alternatingGroup (Fin 5) := fun _ ↦ x₀
  let f₁ : Fin 2 → alternatingGroup (Fin 5) := fun _ ↦ y₀
  have hf01 : f₀ ≠ f₁ := by
    intro h
    have hval := congrArg (fun f : Fin 2 → alternatingGroup (Fin 5) ↦
      (f 0 : Equiv.Perm (Fin 5)) 2) h
    revert hval
    decide
  let A : Finset (Fin 2 → alternatingGroup (Fin 5)) := {f₀, f₁}
  have hA : A.Nonempty := ⟨f₀, Finset.mem_insert_self f₀ {f₁}⟩
  have hcardA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  have hcardA : A.card = 2 := Finset.card_pair hf01
  have hAne : A ≠ Finset.univ := by
    intro h
    have hcard_eq : A.card = (Finset.univ : Finset (Fin 2 → alternatingGroup (Fin 5))).card :=
      congrArg Finset.card h
    rw [hcardA, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA5] at hcard_eq
    norm_num at hcard_eq
  have hdens :
      (A.card : ℝ) / (Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2 = 1 / 1800 := by
    rw [hcardA, hcardA5]
    norm_num
  refine ⟨A, hA, hAne, hdens, fun g ↦ ?_⟩
  have hmix := interleaved_mixing_uniformOn (by decide : 0 < 2) (by decide : 0 < 2) hq A A hA hA g
  dsimp only at hmix
  rw [hdens] at hmix
  simpa only [Nat.cast_ofNat] using hmix

/-- Unconditional non-degenerate joint-hypothesis witness for `interleaved_mixing_indepFun`:
constructs the discrete product probability space on `(Fin 2 → A₅) × (Fin 2 → A₅)` with the
product of the uniform measure on a `2`-element proper subset `A ⊂ (Fin 2 → A₅)`, verifies
`IsProbabilityMeasure`, `Measurable`, `IndepFun`, and
`Group.IsQuasirandom (alternatingGroup (Fin 5)) 2`, and instantiates
`interleaved_mixing_indepFun` for every `g : alternatingGroup (Fin 5)`. -/
theorem alternatingGroup_five_interleaved_mixing_indepFun_witness :
    ∃ (_ : MeasurableSpace (alternatingGroup (Fin 5))),
      MeasurableSingletonClass (alternatingGroup (Fin 5)) ∧
      ∃ (P : Measure ((Fin 2 → alternatingGroup (Fin 5)) ×
          (Fin 2 → alternatingGroup (Fin 5)))),
        IsProbabilityMeasure P ∧
        Measurable (Prod.fst : (Fin 2 → alternatingGroup (Fin 5)) ×
          (Fin 2 → alternatingGroup (Fin 5)) → Fin 2 → alternatingGroup (Fin 5)) ∧
        Measurable (Prod.snd : (Fin 2 → alternatingGroup (Fin 5)) ×
          (Fin 2 → alternatingGroup (Fin 5)) → Fin 2 → alternatingGroup (Fin 5)) ∧
        (Prod.fst ⟂ᵢ[P] Prod.snd) ∧
        Group.IsQuasirandom (alternatingGroup (Fin 5)) 2 ∧
        P.real {ω | ω.1 = fun _ ↦ 1} = 0 ∧
        P.real {ω | ω.1 ≠ fun _ ↦ 1} = 1 ∧
        ∀ g : alternatingGroup (Fin 5),
          |P.real {ω | interleavedProd 2 ω.1 ω.2 = g} -
              (Fintype.card (alternatingGroup (Fin 5)) : ℝ)⁻¹| ≤
            ((Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ (2 * 2 - 1) / (2 : ℝ) ^ (2 - 1)) *
              Real.sqrt (((Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2)⁻¹ *
                ∑ h : Fin 2 → alternatingGroup (Fin 5), (P.real {ω | ω.1 = h}) ^ 2) *
              Real.sqrt (((Fintype.card (alternatingGroup (Fin 5)) : ℝ) ^ 2)⁻¹ *
                ∑ h : Fin 2 → alternatingGroup (Fin 5), (P.real {ω | ω.2 = h}) ^ 2) := by
  let _ : MeasurableSpace (alternatingGroup (Fin 5)) := ⊤
  have hsing : MeasurableSingletonClass (alternatingGroup (Fin 5)) := ⟨fun _ ↦ trivial⟩
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  let x₀ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  let y₀ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  have hnc : ∃ x y : alternatingGroup (Fin 5), x * y ≠ y * x := by
    refine ⟨x₀, y₀, fun h ↦ ?_⟩
    have hval := congrArg (fun σ : alternatingGroup (Fin 5) ↦ (σ : Equiv.Perm (Fin 5)) 0) h
    revert hval
    decide
  have hq : Group.IsQuasirandom (alternatingGroup (Fin 5)) 2 :=
    Group.isQuasirandom_two_of_isSimpleGroup hnc
  let f₀ : Fin 2 → alternatingGroup (Fin 5) := fun _ ↦ x₀
  let f₁ : Fin 2 → alternatingGroup (Fin 5) := fun _ ↦ y₀
  have hf1_ne0 : (fun _ : Fin 2 ↦ (1 : alternatingGroup (Fin 5))) ≠ f₀ := by
    intro h
    have hval := congrArg (fun f : Fin 2 → alternatingGroup (Fin 5) ↦
      (f 0 : Equiv.Perm (Fin 5)) 0) h
    revert hval
    decide
  have hf1_ne1 : (fun _ : Fin 2 ↦ (1 : alternatingGroup (Fin 5))) ≠ f₁ := by
    intro h
    have hval := congrArg (fun f : Fin 2 → alternatingGroup (Fin 5) ↦
      (f 0 : Equiv.Perm (Fin 5)) 0) h
    revert hval
    decide
  let A : Finset (Fin 2 → alternatingGroup (Fin 5)) := {f₀, f₁}
  have hA : A.Nonempty := ⟨f₀, Finset.mem_insert_self f₀ {f₁}⟩
  let μ : Measure (Fin 2 → alternatingGroup (Fin 5)) := (uniformFinsetPMF A hA).toMeasure
  have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let P : Measure ((Fin 2 → alternatingGroup (Fin 5)) × (Fin 2 → alternatingGroup (Fin 5))) :=
    μ.prod μ
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : (Prod.fst : (Fin 2 → alternatingGroup (Fin 5)) ×
      (Fin 2 → alternatingGroup (Fin 5)) → Fin 2 → alternatingGroup (Fin 5)) ⟂ᵢ[P] Prod.snd :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hzero : P.real {ω | ω.1 = fun _ ↦ 1} = 0 := by
    have hset : {ω : (Fin 2 → alternatingGroup (Fin 5)) × (Fin 2 → alternatingGroup (Fin 5)) |
        ω.1 = fun _ ↦ 1} = ({fun _ ↦ 1} : Set _) ×ˢ Set.univ := by
      ext ω; simp
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one]
    have hnotmem : (fun _ : Fin 2 ↦ (1 : alternatingGroup (Fin 5))) ∉ A := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact hf1_ne0 h0
      · exact hf1_ne1 (Finset.mem_singleton.mp h1)
    simp [μ, uniformFinsetPMF_apply, hnotmem]
  have hone : P.real {ω | ω.1 ≠ fun _ ↦ 1} = 1 := by
    have hcompl : {ω : (Fin 2 → alternatingGroup (Fin 5)) × (Fin 2 → alternatingGroup (Fin 5)) |
        ω.1 ≠ fun _ ↦ 1} = {ω | ω.1 = fun _ ↦ 1}ᶜ := by
      ext ω; simp
    have hmeas : MeasurableSet
        {ω : (Fin 2 → alternatingGroup (Fin 5)) × (Fin 2 → alternatingGroup (Fin 5)) |
          ω.1 = fun _ ↦ 1} :=
      measurable_fst (measurableSet_singleton _)
    rw [hcompl, probReal_compl_eq_one_sub hmeas, hzero, sub_zero]
  exact ⟨inferInstance, hsing, P, hprob, measurable_fst, measurable_snd, hind, hq, hzero, hone,
    fun g ↦ interleaved_mixing_indepFun P (by decide : 0 < 2) (by decide : 0 < 2) hq
      measurable_fst measurable_snd hind g⟩

end UniformCorollary

section ErrataCounterexamples

/-- Verification that `alternatingGroup (Fin 5)` is a non-abelian simple group of cardinality
`60`. -/
theorem alternatingGroup_five_simple_nonabelian_card :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      (∃ x y : alternatingGroup (Fin 5), x * y ≠ y * x) ∧
      Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_, by decide⟩
  let x : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  let y : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 3,
      Equiv.Perm.mem_alternatingGroup.mpr (by simp [Equiv.Perm.sign_mul])⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have hval := congrArg (fun σ : alternatingGroup (Fin 5) ↦ (σ : Equiv.Perm (Fin 5)) 0) h
  revert hval
  decide

private lemma exists_irrepClass_dim_ge_three_of_card_sixty {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsSimpleGroup G] (hnc : ∃ x y : G, x * y ≠ y * x) (hcard : Fintype.card G = 60) :
    ∃ i : TauCeti.IrrepClass ℂ G,
      i ≠ trivialIrrepClass G ∧ 3 ≤ (TauCeti.IrrepClass.model i).dim := by
  classical
  have hq : Group.IsQuasirandom G 2 := Group.isQuasirandom_two_of_isSimpleGroup hnc
  have _ : Finite (TauCeti.IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  have hsum :
      ∑ i : TauCeti.IrrepClass ℂ G, (TauCeti.IrrepClass.model i).dim ^ 2 = 60 := by
    rw [TauCeti.sum_sq_dim_irrepClass_eq_natCard, Nat.card_eq_fintype_card, hcard]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (trivialIrrepClass G)),
    dim_model_trivialIrrepClass, one_pow] at hsum
  by_contra hall
  push Not at hall
  have hfour :
      4 ∣ ∑ i ∈ (Finset.univ : Finset (TauCeti.IrrepClass ℂ G)).erase (trivialIrrepClass G),
        (TauCeti.IrrepClass.model i).dim ^ 2 := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hne : i ≠ trivialIrrepClass G := Finset.ne_of_mem_erase hi
    have hntriv : ¬ (TauCeti.IrrepClass.model i).rep.toRepresentation.IsTrivial := by
      rwa [← irrepClass_eq_trivial_iff]
    have hge2 : 2 ≤ (TauCeti.IrrepClass.model i).dim := hq.le_dim_irrepModel hntriv
    have hlt3 : (TauCeti.IrrepClass.model i).dim < 3 := hall i hne
    have hdim2 : (TauCeti.IrrepClass.model i).dim = 2 := by omega
    rw [hdim2]
    norm_num
  omega

private lemma adjoint_rep_eq_inv_of_isUnitary {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) (g : G) :
    ContinuousLinearMap.adjoint (m.rep g) = m.rep g⁻¹ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [← m.basis.sum_repr' (ContinuousLinearMap.adjoint (m.rep g) v),
    ← m.basis.sum_repr' (m.rep g⁻¹ v)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    ⟪m.rep g (m.basis u), v⟫_ℂ
        = ⟪m.rep g⁻¹ (m.rep g (m.basis u)), m.rep g⁻¹ v⟫_ℂ :=
          (m.isUnitary.inner_map_map g⁻¹ (m.rep g (m.basis u)) v).symm
    _ = ⟪m.basis u, m.rep g⁻¹ v⟫_ℂ := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- Counterexample on any non-abelian simple group `G` of order `60` (such as
`alternatingGroup (Fin 5)`) at `d = 2, t = 2`, showing that multiplying `d_ρ` by `d_ρ^t / d^t`
(Derksen–Viola `arXiv:2206.10603`, line 159) yields `d_ρ^3 / 4 > d_ρ^2 / 2 = d_ρ^t / d^{t-1}`
for non-trivial representations of dimension `d_ρ ≥ 3`. -/
theorem erratum_exponent_counterexample {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsSimpleGroup G] (hnc : ∃ x y : G, x * y ≠ y * x) (hcard : Fintype.card G = 60) :
    ∃ i : TauCeti.IrrepClass ℂ G,
      i ≠ trivialIrrepClass G ∧
        ((TauCeti.IrrepClass.model i).dim : ℝ) ^ 2 / (2 : ℝ) ^ (2 - 1) <
          ((TauCeti.IrrepClass.model i).dim : ℝ) *
            (((TauCeti.IrrepClass.model i).dim : ℝ) ^ 2 / (2 : ℝ) ^ 2) := by
  obtain ⟨i, hne, hdim3⟩ := exists_irrepClass_dim_ge_three_of_card_sixty hnc hcard
  refine ⟨i, hne, ?_⟩
  have hd : (3 : ℝ) ≤ (TauCeti.IrrepClass.model i).dim := by exact_mod_cast hdim3
  nlinarith

/-- Counterexample on any non-abelian simple group `G` of order `60` (such as
`alternatingGroup (Fin 5)`) at `t = 1`, showing that omitting the cyclic index shift in
`tr(Ẑ(m))` (Derksen–Viola `arXiv:2206.10603`, line 192) violates the critical trace identity
for pure point-mass distributions `X = δ_g, Y = δ_{g⁻¹}`. -/
theorem erratum_trace_pairing_counterexample {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsSimpleGroup G] (hnc : ∃ x y : G, x * y ≠ y * x) (hcard : Fintype.card G = 60) :
    ∃ (i : TauCeti.IrrepClass ℂ G) (X Y : PMF (Fin 1 → G)),
      let m := TauCeti.IrrepClass.model i
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
          (m.fourierOp (pmfToContinuous (interleavedDist X Y))).toLinearMap ≠
        ((Fintype.card G : ℝ) ^ (2 * 1 - 1) : ℂ) *
          ∑ a : Fin 1 → Fin m.dim, ∑ b : Fin 1 → Fin m.dim,
            tensorFourierCoeff m 1 X a b * tensorFourierCoeff m 1 Y a b := by
  classical
  obtain ⟨i, hne, _⟩ := exists_irrepClass_dim_ge_three_of_card_sixty hnc hcard
  let m := TauCeti.IrrepClass.model i
  have hntriv : ¬ m.rep.toRepresentation.IsTrivial := by
    rwa [← irrepClass_eq_trivial_iff]
  have hasym : ∃ (g : G) (u v : Fin m.dim),
      ⟪m.rep g (m.basis v), m.basis u⟫_ℂ ≠ ⟪m.rep g (m.basis u), m.basis v⟫_ℂ := by
    by_contra hall
    push Not at hall
    have hcomm_rep : ∀ g h : G, m.rep (g * h) = m.rep (h * g) := by
      intro g h
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [← m.basis.sum_repr' (m.rep (g * h) w), ← m.basis.sum_repr' (m.rep (h * g) w)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      rw [← m.basis.sum_repr' w, map_sum, map_sum, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
      congr 1
      rw [← inner_conj_symm, ← inner_conj_symm (m.basis u), hall (g * h) u v]
      have h1 : ⟪m.rep g (m.rep h (m.basis u)), m.basis v⟫_ℂ =
          ∑ c : Fin m.dim, ⟪m.rep g (m.basis c), m.basis v⟫_ℂ *
            ⟪m.rep h (m.basis u), m.basis c⟫_ℂ := by
        have hr := m.basis.sum_repr' (m.rep h (m.basis u))
        conv_lhs => rw [← hr, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_conj_symm, mul_comm]
      have h2 : ⟪m.rep h (m.rep g (m.basis v)), m.basis u⟫_ℂ =
          ∑ c : Fin m.dim, ⟪m.rep h (m.basis c), m.basis u⟫_ℂ *
            ⟪m.rep g (m.basis v), m.basis c⟫_ℂ := by
        have hr := m.basis.sum_repr' (m.rep g (m.basis v))
        conv_lhs => rw [← hr, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_conj_symm, mul_comm]
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ by rw [hall g v c, hall h c u, mul_comm]
    let φ : G →* (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
      { toFun := m.rep
        map_one' := map_one _
        map_mul' := map_mul _ }
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
    · obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      have hmem : x * y * (y * x)⁻¹ ∈ φ.ker := by
        rw [MonoidHom.mem_ker]
        change m.rep (x * y * (y * x)⁻¹) = 1
        have hmul1 : m.rep (x * y * (y * x)⁻¹) * m.rep (y * x) = m.rep (y * x) := by
          rw [← map_mul, inv_mul_cancel_right, hcomm_rep x y]
        have hrinv : m.rep (y * x) * m.rep (y * x)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        calc
          m.rep (x * y * (y * x)⁻¹)
              = m.rep (x * y * (y * x)⁻¹) * (m.rep (y * x) * m.rep (y * x)⁻¹) := by
                rw [hrinv, mul_one]
          _ = (m.rep (x * y * (y * x)⁻¹) * m.rep (y * x)) * m.rep (y * x)⁻¹ :=
                (mul_assoc _ _ _).symm
          _ = m.rep (y * x) * m.rep (y * x)⁻¹ := by rw [hmul1]
          _ = 1 := hrinv
      have h1 : x * y * (y * x)⁻¹ = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
      exact mul_inv_eq_one.mp h1
    · apply hntriv
      refine ⟨fun g ↦ LinearMap.ext fun w ↦ ?_⟩
      have hg : m.rep g = 1 := φ.mem_ker.mp (htop ▸ Subgroup.mem_top g)
      change (m.rep g) w = w
      rw [hg, one_apply_eq_self]
  obtain ⟨g, u₀, v₀, huv₀⟩ := hasym
  let X : PMF (Fin 1 → G) := PMF.pure (fun _ ↦ g)
  let Y : PMF (Fin 1 → G) := PMF.pure (fun _ ↦ g⁻¹)
  refine ⟨i, X, Y, fun heq ↦ ?_⟩
  have hX : ∀ a b : Fin 1 → Fin m.dim,
      tensorFourierCoeff m 1 X a b =
        (Fintype.card G : ℂ)⁻¹ * ⟪m.rep g (m.basis (b 0)), m.basis (a 0)⟫_ℂ := by
    intro a b
    rw [tensorFourierCoeff_def, Finset.sum_eq_single (fun _ : Fin 1 ↦ g)]
    · simp [X, PMF.pure_apply]
    · intro h _ hh; simp [X, PMF.pure_apply, hh]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY : ∀ a b : Fin 1 → Fin m.dim,
      tensorFourierCoeff m 1 Y a b =
        (Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ) ⟪m.rep g (m.basis (a 0)), m.basis (b 0)⟫_ℂ := by
    intro a b
    rw [tensorFourierCoeff_def, Finset.sum_eq_single (fun _ : Fin 1 ↦ g⁻¹)]
    · simp only [Y, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, Complex.ofReal_one, one_mul,
        Fin.prod_univ_one, pow_one]
      congr 1
      calc
        ⟪m.rep g⁻¹ (m.basis (b 0)), m.basis (a 0)⟫_ℂ
            = ⟪(ContinuousLinearMap.adjoint (m.rep g)) (m.basis (b 0)), m.basis (a 0)⟫_ℂ := by
              rw [adjoint_rep_eq_inv_of_isUnitary]
        _ = ⟪m.basis (b 0), m.rep g (m.basis (a 0))⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = (starRingEnd ℂ) ⟪m.rep g (m.basis (a 0)), m.basis (b 0)⟫_ℂ :=
              (inner_conj_symm _ _).symm
    · intro h _ hh; simp [Y, PMF.pure_apply, hh]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hadj_inner : ∀ u v : Fin m.dim,
      ⟪m.rep g (m.basis v), m.basis u⟫_ℂ = ⟪m.basis v, m.rep g⁻¹ (m.basis u)⟫_ℂ := by
    intro u v
    rw [← adjoint_rep_eq_inv_of_isUnitary, ContinuousLinearMap.adjoint_inner_right]
  have hlhs :
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
          (m.fourierOp (pmfToContinuous (interleavedDist X Y))).toLinearMap =
        (Fintype.card G : ℂ)⁻¹ * (m.dim : ℂ) := by
    rw [trace_fourierOp_interleavedDist_eq]
    simp_rw [hX, hY]
    have h01 : ∀ a : Fin 1 → Fin m.dim, a ((0 : Fin 1) + 1) = a 0 := fun a ↦ by
      rw [Subsingleton.elim ((0 : Fin 1) + 1) 0]
    simp_rw [h01]
    have hreidx :
        (∑ a : Fin 1 → Fin m.dim, ∑ b : Fin 1 → Fin m.dim,
            ((Fintype.card G : ℂ)⁻¹ * ⟪m.rep g (m.basis (b 0)), m.basis (a 0)⟫_ℂ) *
              ((Fintype.card G : ℂ)⁻¹ *
                (starRingEnd ℂ) ⟪m.rep g (m.basis (b 0)), m.basis (a 0)⟫_ℂ)) =
          ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
            ∑ u : Fin m.dim, ∑ v : Fin m.dim,
              ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
                (starRingEnd ℂ) ⟪m.rep g (m.basis v), m.basis u⟫_ℂ := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv
        ((Equiv.funUnique (Fin 1) (Fin m.dim)).prodCongr (Equiv.funUnique (Fin 1) (Fin m.dim)))
        _
        (fun q : Fin m.dim × Fin m.dim ↦
          ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
            (⟪m.rep g (m.basis q.2), m.basis q.1⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis q.2), m.basis q.1⟫_ℂ))
        fun p ↦ ?_).trans ?_
      · rcases p with ⟨a, b⟩
        simp only [Equiv.prodCongr_apply, Equiv.funUnique_apply,
          Fin.default_eq_zero, Prod.map_apply]
        ring
      · rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
    rw [hreidx]
    have hrow : ∀ u : Fin m.dim,
        (∑ v : Fin m.dim,
            ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis v), m.basis u⟫_ℂ) = 1 := by
      intro u
      have hu_norm : ‖m.rep g⁻¹ (m.basis u)‖ ^ 2 = 1 := by
        rw [m.isUnitary.norm_map, m.basis.orthonormal.norm_eq_one, one_pow]
      have hparseval := m.basis.sum_sq_norm_inner_right (m.rep g⁻¹ (m.basis u))
      rw [hu_norm] at hparseval
      have hterm : ∀ v : Fin m.dim,
          ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis v), m.basis u⟫_ℂ =
            ((‖⟪m.basis v, m.rep g⁻¹ (m.basis u)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        intro v
        rw [hadj_inner u v, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      exact_mod_cast hparseval
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    simp only [pow_one]
    field_simp
  have hrhs :
      ((Fintype.card G : ℝ) ^ (2 * 1 - 1) : ℂ) *
          ∑ a : Fin 1 → Fin m.dim, ∑ b : Fin 1 → Fin m.dim,
            tensorFourierCoeff m 1 X a b * tensorFourierCoeff m 1 Y a b =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ u : Fin m.dim, ∑ v : Fin m.dim,
            ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ := by
    simp_rw [hX, hY]
    have hreidx :
        (∑ a : Fin 1 → Fin m.dim, ∑ b : Fin 1 → Fin m.dim,
            ((Fintype.card G : ℂ)⁻¹ * ⟪m.rep g (m.basis (b 0)), m.basis (a 0)⟫_ℂ) *
              ((Fintype.card G : ℂ)⁻¹ *
                (starRingEnd ℂ) ⟪m.rep g (m.basis (a 0)), m.basis (b 0)⟫_ℂ)) =
          ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
            ∑ u : Fin m.dim, ∑ v : Fin m.dim,
              ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
                (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv
        ((Equiv.funUnique (Fin 1) (Fin m.dim)).prodCongr (Equiv.funUnique (Fin 1) (Fin m.dim)))
        _
        (fun q : Fin m.dim × Fin m.dim ↦
          ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
            (⟪m.rep g (m.basis q.2), m.basis q.1⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis q.1), m.basis q.2⟫_ℂ))
        fun p ↦ ?_).trans ?_
      · rcases p with ⟨a, b⟩
        simp only [Equiv.prodCongr_apply, Equiv.funUnique_apply,
          Fin.default_eq_zero, Prod.map_apply]
        ring
      · rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
    rw [hreidx]
    push_cast
    simp only [pow_one]
    field_simp
  rw [hlhs, hrhs] at heq
  have hsum_eq :
      (m.dim : ℂ) = ∑ u : Fin m.dim, ∑ v : Fin m.dim,
        ⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
          (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ :=
    mul_left_cancel₀ (inv_ne_zero hG_ne) heq
  have hdiff_sum :
      ∑ u : Fin m.dim, ∑ v : Fin m.dim,
        ‖⟪m.rep g (m.basis v), m.basis u⟫_ℂ - ⟪m.rep g (m.basis u), m.basis v⟫_ℂ‖ ^ 2 = 0 := by
    have hnorm_id : ∀ u v : Fin m.dim,
        ‖⟪m.rep g (m.basis v), m.basis u⟫_ℂ - ⟪m.rep g (m.basis u), m.basis v⟫_ℂ‖ ^ 2 =
          ‖⟪m.rep g (m.basis v), m.basis u⟫_ℂ‖ ^ 2 +
            ‖⟪m.rep g (m.basis u), m.basis v⟫_ℂ‖ ^ 2 -
            2 * (⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ).re := by
      intro u v
      have hre_symm :
          (⟪m.rep g (m.basis u), m.basis v⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis v), m.basis u⟫_ℂ).re =
            (⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ).re := by
        rw [← Complex.conj_re]
        congr 1
        rw [map_mul, starRingEnd_self_apply, mul_comm]
      rw [norm_sub_sq_real, Complex.inner, mul_comm, hre_symm]
      ring
    simp_rw [hnorm_id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htot1 :
        ∑ u : Fin m.dim, ∑ v : Fin m.dim, ‖⟪m.rep g (m.basis v), m.basis u⟫_ℂ‖ ^ 2 =
          (m.dim : ℝ) := by
      have hrow : ∀ u : Fin m.dim,
          ∑ v : Fin m.dim, ‖⟪m.rep g (m.basis v), m.basis u⟫_ℂ‖ ^ 2 = 1 := by
        intro u
        have hu_norm : ‖m.rep g⁻¹ (m.basis u)‖ ^ 2 = 1 := by
          rw [m.isUnitary.norm_map, m.basis.orthonormal.norm_eq_one, one_pow]
        have hparseval := m.basis.sum_sq_norm_inner_right (m.rep g⁻¹ (m.basis u))
        rw [hu_norm] at hparseval
        simp_rw [hadj_inner u]
        exact hparseval
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have htot2 :
        ∑ u : Fin m.dim, ∑ v : Fin m.dim, ‖⟪m.rep g (m.basis u), m.basis v⟫_ℂ‖ ^ 2 =
          (m.dim : ℝ) := by
      rw [Finset.sum_comm]
      exact htot1
    have hre :
        (∑ u : Fin m.dim, ∑ v : Fin m.dim,
            (⟪m.rep g (m.basis v), m.basis u⟫_ℂ *
              (starRingEnd ℂ) ⟪m.rep g (m.basis u), m.basis v⟫_ℂ).re) = (m.dim : ℝ) := by
      have hre_eq := congrArg Complex.re hsum_eq
      simpa [Complex.natCast_re, Complex.re_sum] using hre_eq.symm
    rw [htot1, htot2, hre]
    ring
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ sq_nonneg _)).mp hdiff_sum u₀ (Finset.mem_univ u₀)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ sq_nonneg _)).mp
    hrow0 v₀ (Finset.mem_univ v₀)
  have hsub0 : ⟪m.rep g (m.basis v₀), m.basis u₀⟫_ℂ - ⟪m.rep g (m.basis u₀), m.basis v₀⟫_ℂ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
  exact huv₀ (sub_eq_zero.mp hsub0)

end ErrataCounterexamples

end Papers.arxiv_2206_10603
