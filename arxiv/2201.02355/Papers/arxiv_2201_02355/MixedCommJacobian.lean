module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02355.VectorJacobian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Projective Embedding of Dynamical Systems: Mixed Commutative Fixed-Point Jacobian

Formalizes Proposition 3.10 (, `Draft_JNS.tex:1070-1130`) of Caravelli,
Traversa, Bonnin, and Bonani, *Projective Embedding of Dynamical Systems: uniform mean field
equations* (`arXiv:2201.02355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.differentiableAt_uncurriedMvPedsMixedCommField_at_uniform`,
  `Papers.arxiv_2201_02355.prop_generale`.
- `Papers.arxiv_2201_02355.realCubeRoot`, `Papers.arxiv_2201_02355.realCubeRoot_pow_three`,
  `Papers.arxiv_2201_02355.mixedComm_partialDeriv_ne_claimed_at_boundary_equilibrium`.

## Source correspondence

- `Draft_JNS.tex:1070-1130` (Proposition 3.10, ): `prop_generale`,
  `mixedComm_partialDeriv_ne_claimed_at_boundary_equilibrium`.

## Formalization Notes

Proposition 3.10 holds on the positive orthant `∀ r, 0 < xStar r`; at a
boundary equilibrium with a vanishing coordinate (`x* = (0, 1)` for `f₀(x) = x₀ x₁²`,
`f₁(x) = x₁ - 1`), cancelling `0^{j_j/k}` against `0^{j_j/k - 1}` fails even under the everywhere
defined real cube root `realCubeRoot` (`mixedComm_partialDeriv_ne_claimed_at_boundary_equilibrium`;
see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter Set
open scoped BigOperators Topology

/-! ### Proposition 3.8 on the positive orthant -/

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ r ∈ s, 0 < y r) (p : ℝ) :
    (∏ r ∈ s, y r) ^ p = ∏ r ∈ s, y r ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hy a (Finset.mem_insert_self a t)).le
        (Finset.prod_nonneg fun r hr ↦ (hy r (Finset.mem_insert_of_mem hr)).le),
      ih fun r hr ↦ hy r (Finset.mem_insert_of_mem hr)]

private noncomputable def mixedCoordRoot {m N : ℕ} (α : Fin m →₀ ℕ) (k : ℕ)
    (z : Fin m × Fin N → ℝ) (s : Fin N) : ℝ :=
  (∏ r : Fin m, z (r, s) ^ α r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)

private noncomputable def mixedCoordRootFDeriv {m N : ℕ} (α : Fin m →₀ ℕ) (k : ℕ)
    (z : Fin m × Fin N → ℝ) (s : Fin N) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ :=
  let p : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  ∑ r : Fin m,
    (∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p)) •
      (((α r : ℝ) * p) * z (r, s) ^ ((α r : ℝ) * p - 1)) •
        ContinuousLinearMap.proj (r, s)

private lemma hasFDerivAt_mixedCoordRoot {m N : ℕ} (α : Fin m →₀ ℕ) (k : ℕ)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, 0 < z p) (s : Fin N) :
    HasFDerivAt (fun w ↦ mixedCoordRoot α k w s) (mixedCoordRootFDeriv α k z s) z := by
  have hprod_eq : ∀ {w : Fin m × Fin N → ℝ}, (∀ p, 0 < w p) →
      mixedCoordRoot α k w s = ∏ r : Fin m, w (r, s) ^ ((α r : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) := by
    intro w hw
    rw [mixedCoordRoot, finset_prod_rpow_of_pos Finset.univ (fun r _ ↦ pow_pos (hw (r, s)) _)]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hw (r, s)).le]
  have hev : (fun w ↦ mixedCoordRoot α k w s) =ᶠ[𝓝 z]
      fun w ↦ ∏ r : Fin m, w (r, s) ^ ((α r : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) := by
    filter_upwards [(isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).mem_nhds
      fun p _ ↦ hz p] with w hw using hprod_eq fun p ↦ hw p trivial
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let φ : Fin m → ℝ → ℝ := fun r y ↦ y ^ ((α r : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹)
  have hprod := TauCeti.hasFDerivAt_prod_comp_eval (φ := φ) (y := coordSliceCLM m N s z)
    fun r ↦ Real.hasDerivAt_rpow_const (Or.inl (by rw [coordSliceCLM_apply]; exact (hz (r, s)).ne'))
  refine ((hprod.comp z (coordSliceCLM m N s).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp [coordSliceCLM_apply, φ])).congr_fderiv ?_
  ext v; simp [mixedCoordRootFDeriv, coordSliceCLM_apply, φ]

private lemma mixedCoordRoot_bounds {m N k : ℕ} {α : Fin m →₀ ℕ}
    (hα : α ∈ homogeneousFinsupps m (k + 1)) {δ R : ℝ} (hδ0 : 0 < δ) (hR1 : 1 ≤ R)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, δ < z p ∧ z p < R) (s : Fin N) :
    0 ≤ mixedCoordRoot α k z s ∧ mixedCoordRoot α k z s ≤ R := by
  have hsum : ∑ r : Fin m, α r = k + 1 := mem_homogeneousFinsupps_iff.mp hα
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hprod0 : 0 ≤ ∏ r : Fin m, z (r, s) ^ α r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (hδ0.trans (hz (r, s)).1).le _
  have hprodR : ∏ r : Fin m, z (r, s) ^ α r ≤ R ^ (k + 1) := by
    calc ∏ r : Fin m, z (r, s) ^ α r
        ≤ ∏ r : Fin m, R ^ α r :=
          finset_prod_le_prod _ (fun r _ ↦ pow_nonneg (hδ0.trans (hz (r, s)).1).le _)
            (fun r _ ↦ pow_le_pow_left₀ (hδ0.trans (hz (r, s)).1).le (hz (r, s)).2.le _)
      _ = R ^ (k + 1) := by rw [Finset.prod_pow_eq_pow_sum Finset.univ α R, hsum]
  refine ⟨Real.rpow_nonneg hprod0 _, ?_⟩
  calc (∏ r : Fin m, z (r, s) ^ α r) ^ (((k + 1 : ℕ) : ℝ)⁻¹)
      ≤ (R ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow hprod0 hprodR (inv_nonneg.mpr hkpos.le)
    _ = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hR1),
          mul_inv_cancel₀ hkpos.ne', Real.rpow_one]

private lemma norm_mixedCoordRootFDeriv_le {m N k : ℕ} {α : Fin m →₀ ℕ}
    (hα : α ∈ homogeneousFinsupps m (k + 1)) {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, δ < z p ∧ z p < R) (s : Fin N) :
    ‖mixedCoordRootFDeriv α k z s‖ ≤ (m : ℝ) * R ^ m * δ⁻¹ := by
  have hsum : ∑ r : Fin m, α r = k + 1 := mem_homogeneousFinsupps_iff.mp hα
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let p : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hp0 : 0 < p := inv_pos.mpr hkpos
  have har_le1 : ∀ r' : Fin m, (α r' : ℝ) * p ≤ 1 := fun r' ↦ by
    have hle : α r' ≤ k + 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r')
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hp0.le).trans_eq
      (mul_inv_cancel₀ hkpos.ne')
  calc ‖mixedCoordRootFDeriv α k z s‖
      ≤ ∑ r : Fin m,
          ‖(∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p)) •
            (((α r : ℝ) * p) * z (r, s) ^ ((α r : ℝ) * p - 1)) •
              (ContinuousLinearMap.proj (r, s) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r : Fin m, R ^ m * δ⁻¹ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rcases Nat.eq_zero_or_pos (α r) with hr0 | hrpos
        · simp only [hr0, Nat.cast_zero, zero_mul, zero_smul, smul_zero, norm_zero]; positivity
        · have hz_neg : z (r, s) ^ ((α r : ℝ) * p - 1) ≤ δ⁻¹ :=
            (Real.rpow_le_rpow_of_nonpos hδ0 (hz (r, s)).1.le (by linarith [har_le1 r])).trans
              ((Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
                (by linarith [show 0 ≤ (α r : ℝ) * p by positivity])).trans_eq
                (Real.rpow_neg_one δ))
          have herase : ∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p) ≤ R ^ m := by
            calc ∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p)
                ≤ ∏ _r' ∈ Finset.univ.erase r, R :=
                  finset_prod_le_prod _
                    (fun r' _ ↦ Real.rpow_nonneg (hδ0.trans (hz (r', s)).1).le _)
                    (fun r' _ ↦ (Real.rpow_le_rpow (hδ0.trans (hz (r', s)).1).le (hz (r', s)).2.le
                      (by positivity)).trans
                      ((Real.rpow_le_rpow_of_exponent_le hR1 (har_le1 r')).trans_eq
                        (Real.rpow_one R)))
              _ = R ^ (Finset.univ.erase r).card := by simp
              _ ≤ R ^ m := pow_le_pow_right₀ hR1
                  ((Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (Fintype.card_fin m))
          have hpos_r : ∀ r' : Fin m, 0 < z (r', s) := fun r' ↦ hδ0.trans (hz (r', s)).1
          have hrpow_nn : 0 ≤ z (r, s) ^ ((α r : ℝ) * p - 1) := Real.rpow_nonneg (hpos_r r).le _
          have hmid : ((α r : ℝ) * p) * z (r, s) ^ ((α r : ℝ) * p - 1) ≤ 1 * δ⁻¹ :=
            mul_le_mul (har_le1 r) hz_neg hrpow_nn zero_le_one
          calc ‖(∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p)) •
                  (((α r : ℝ) * p) * z (r, s) ^ ((α r : ℝ) * p - 1)) •
                    (ContinuousLinearMap.proj (r, s) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ)‖
              = (∏ r' ∈ Finset.univ.erase r, z (r', s) ^ ((α r' : ℝ) * p)) *
                  (((α r : ℝ) * p) * z (r, s) ^ ((α r : ℝ) * p - 1)) *
                    ‖(ContinuousLinearMap.proj (r, s) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ)‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (Finset.prod_nonneg fun r' _ ↦
                    Real.rpow_nonneg (hpos_r r').le _),
                  abs_of_nonneg (mul_nonneg (by positivity) hrpow_nn), ← mul_assoc]
            _ ≤ R ^ m * (1 * δ⁻¹) * 1 :=
                mul_le_mul (mul_le_mul herase hmid (mul_nonneg (by positivity) hrpow_nn)
                  (pow_nonneg (zero_le_one.trans hR1) m))
                  (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                    simpa using norm_le_pi_norm v (r, s))
                  (norm_nonneg _) (by positivity)
            _ = R ^ m * δ⁻¹ := by ring
    _ = (m : ℝ) * R ^ m * δ⁻¹ := by simp [mul_assoc]

private noncomputable def mixedTermCLM {m N : ℕ} (α : Fin m →₀ ℕ) (k : ℕ)
    (z : Fin m × Fin N → ℝ) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ :=
  ((k + 1 : ℝ) * meanVal (mixedCoordRoot α k z) ^ k) •
    ((meanValCLM N).comp
      (ContinuousLinearMap.pi fun s : Fin N ↦ mixedCoordRootFDeriv α k z s))

private lemma hasFDerivAt_mixedTerm {m N : ℕ} (α : Fin m →₀ ℕ) (k : ℕ)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, 0 < z p) :
    HasFDerivAt (fun w ↦ meanVal (mixedCoordRoot α k w) ^ (k + 1)) (mixedTermCLM α k z) z := by
  have hpi := hasFDerivAt_pi.mpr fun s ↦ hasFDerivAt_mixedCoordRoot α k hz s
  simpa [mixedTermCLM, Function.comp_def, meanValCLM_apply] using
    ((meanValCLM N).hasFDerivAt.comp z hpi).pow (k + 1)

private lemma norm_mixedTermCLM_le {m N k : ℕ} [NeZero N] {α : Fin m →₀ ℕ}
    (hα : α ∈ homogeneousFinsupps m (k + 1)) {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, δ < z p ∧ z p < R) :
    ‖mixedTermCLM α k z‖ ≤ (m : ℝ) * R ^ m * δ⁻¹ * ((k + 1 : ℝ) * R ^ k) := by
  have hroot_le := mixedCoordRoot_bounds hα hδ0 hR1 hz
  have hmean0 := meanVal_nonneg_of_nonneg fun s ↦ (hroot_le s).1
  have hmeanR := meanVal_le_of_le fun s ↦ (hroot_le s).2
  have hpi_norm : ‖ContinuousLinearMap.pi fun s : Fin N ↦ mixedCoordRootFDeriv α k z s‖ ≤
      (m : ℝ) * R ^ m * δ⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg v))).mpr fun s ↦
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (norm_mixedCoordRootFDeriv_le hα hδ0 hδ1 hR1 hz s)
            (norm_nonneg v))
  calc ‖mixedTermCLM α k z‖
      = ((k + 1 : ℝ) * meanVal (mixedCoordRoot α k z) ^ k) *
          ‖(meanValCLM N).comp
            (ContinuousLinearMap.pi fun s : Fin N ↦ mixedCoordRootFDeriv α k z s)‖ := by
        rw [mixedTermCLM, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ((k + 1 : ℝ) * R ^ k) * (1 * ((m : ℝ) * R ^ m * δ⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmean0 hmeanR k) (by positivity))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul norm_meanValCLM_le hpi_norm
            (norm_nonneg _) zero_le_one))
          (norm_nonneg _) (by positivity)
    _ = (m : ℝ) * R ^ m * δ⁻¹ * ((k + 1 : ℝ) * R ^ k) := by ring

private lemma norm_sum_mixedTermCLM_le {m N : ℕ} [NeZero N] (ψ : MvPowerSeries (Fin m) ℝ)
    {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, δ < z p ∧ z p < R) (k : ℕ) :
    ‖∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α ψ • mixedTermCLM α k z‖ ≤
      (m : ℝ) * R ^ m * δ⁻¹ * (mvDegreeNorm ψ (k + 1) * ((k + 1 : ℝ) * R ^ k)) := by
  calc ‖∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α ψ • mixedTermCLM α k z‖
      ≤ ∑ α ∈ homogeneousFinsupps m (k + 1),
          |MvPowerSeries.coeff α ψ| * ((m : ℝ) * R ^ m * δ⁻¹ * ((k + 1 : ℝ) * R ^ k)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_mixedTermCLM_le hα hδ0 hδ1 hR1 hz) (abs_nonneg _))
    _ = (m : ℝ) * R ^ m * δ⁻¹ * (mvDegreeNorm ψ (k + 1) * ((k + 1 : ℝ) * R ^ k)) := by
        rw [← Finset.sum_mul, mvDegreeNorm_def]; ring

private lemma mixedTermCLM_at_uniform_single {m N : ℕ} [NeZero N] (α : Fin m →₀ ℕ) (k : ℕ)
    {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r) (j : Fin m) (s₀ : Fin N) :
    mixedTermCLM α k (uniformVecState N xStar) (Pi.single (j, s₀) 1) =
      (N : ℝ)⁻¹ * ((∏ r' ∈ Finset.univ.erase j, xStar r' ^ α r') *
        ((α j : ℝ) * xStar j ^ (α j - 1))) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let p : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hp1 : (k + 1 : ℝ) * p = 1 := by simpa [p] using mul_inv_cancel₀ hkpos.ne'
  have hmean : meanVal (mixedCoordRoot α k (uniformVecState N xStar)) =
      (∏ r : Fin m, xStar r ^ α r) ^ p := by
    have hroot : mixedCoordRoot α k (uniformVecState N xStar) =
        ((∏ r : Fin m, xStar r ^ α r) ^ p) • onesVec N := by
      ext s; simp [mixedCoordRoot, uniformVecState_apply, p]
    rw [hroot, meanVal_smul_ones]
  have hderiv_s : ∀ s : Fin N, mixedCoordRootFDeriv α k (uniformVecState N xStar) s
      (Pi.single (j, s₀) 1) =
      if s = s₀ then
        (∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * p)) *
          (((α j : ℝ) * p) * xStar j ^ ((α j : ℝ) * p - 1))
      else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp [mixedCoordRootFDeriv, Pi.single_apply, smul_eq_mul, p, mul_comm]
    · simp [mixedCoordRootFDeriv, hs]
  have hproj_val : (meanValCLM N)
      ((ContinuousLinearMap.pi fun s : Fin N ↦
        mixedCoordRootFDeriv α k (uniformVecState N xStar) s) (Pi.single (j, s₀) 1)) =
      (N : ℝ)⁻¹ * ((∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * p)) *
        (((α j : ℝ) * p) * xStar j ^ ((α j : ℝ) * p - 1))) := by
    rw [meanValCLM_apply, meanVal_def]
    simp only [ContinuousLinearMap.pi_apply, hderiv_s]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro hs; exact (hs (Finset.mem_univ s₀)).elim
  simp only [mixedTermCLM, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hmean,
    hproj_val]
  rcases Nat.eq_zero_or_pos (α j) with hj0 | hjpos
  · simp [hj0]
  · have hprod0 : 0 ≤ ∏ r : Fin m, xStar r ^ α r :=
      Finset.prod_nonneg fun r _ ↦ pow_nonneg (hx r).le _
    have hpow_k : ((∏ r : Fin m, xStar r ^ α r) ^ p) ^ k =
        ∏ r : Fin m, xStar r ^ ((α r : ℝ) * (p * k)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod0,
        finset_prod_rpow_of_pos Finset.univ (fun r _ ↦ pow_pos (hx r) _)]
      exact Finset.prod_congr rfl fun r _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hx r).le, ← mul_assoc]
    rw [hpow_k, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have herase_comb :
        (∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * (p * k))) *
          (∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * p)) =
        ∏ r' ∈ Finset.univ.erase j, xStar r' ^ α r' := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r' _ ↦ by
        rw [← Real.rpow_add (hx r'),
          show (α r' : ℝ) * (p * k) + (α r' : ℝ) * p = (α r' : ℝ) * ((k + 1 : ℝ) * p) by ring,
          hp1, mul_one, Real.rpow_natCast]
    have hj_comb :
        xStar j ^ ((α j : ℝ) * (p * k)) * xStar j ^ ((α j : ℝ) * p - 1) =
          xStar j ^ (α j - 1) := by
      rw [← Real.rpow_add (hx j),
        show (α j : ℝ) * (p * k) + ((α j : ℝ) * p - 1) =
          (α j : ℝ) * ((k + 1 : ℝ) * p) - 1 by ring,
        hp1, mul_one, ← Nat.cast_one, ← Nat.cast_sub hjpos, Real.rpow_natCast]
    calc ((k + 1 : ℝ) *
            (xStar j ^ ((α j : ℝ) * (p * k)) *
              ∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * (p * k)))) *
          ((N : ℝ)⁻¹ *
            ((∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * p)) *
              (((α j : ℝ) * p) * xStar j ^ ((α j : ℝ) * p - 1))))
        = (N : ℝ)⁻¹ *
            (((∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * (p * k))) *
              (∏ r' ∈ Finset.univ.erase j, xStar r' ^ ((α r' : ℝ) * p))) *
              (((α j : ℝ) * ((k + 1 : ℝ) * p)) *
                (xStar j ^ ((α j : ℝ) * (p * k)) * xStar j ^ ((α j : ℝ) * p - 1)))) := by ring
      _ = (N : ℝ)⁻¹ * ((∏ r' ∈ Finset.univ.erase j, xStar r' ^ α r') *
            ((α j : ℝ) * xStar j ^ (α j - 1))) := by rw [herase_comb, hp1, mul_one, hj_comb]

private lemma uncurriedMvPedsMixedCommField_eq_on_box {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) {δ R : ℝ} (hδ0 : 0 < δ) (hR1 : 1 ≤ R)
    {z : Fin m × Fin N → ℝ} (hz : ∀ p : Fin m × Fin N, δ < z p ∧ z p < R)
    (i : Fin m) (r₀ : Fin N) :
    uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
      (fun _ ↦ onesVec N) z (i, r₀) =
      MvPowerSeries.constantCoeff (φ i) +
        (∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α (φ i) *
          meanVal (mixedCoordRoot α k z) ^ (k + 1)) +
        linearDecayRowCLM Q i r₀ z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hinv1 : (N : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)))
  have hentry_le : ∀ (k : ℕ) (α : Fin m →₀ ℕ) (_ : α ∈ homogeneousFinsupps m (k + 1))
      (a b : Fin N),
      |((uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1)) a b| ≤
        R ^ (k + 1) := by
    intro k α hα a b
    have hroot_le := mixedCoordRoot_bounds hα hδ0 hR1 hz
    have hmean0 := meanVal_nonneg_of_nonneg fun s ↦ (hroot_le s).1
    have hmeanR := meanVal_le_of_le fun s ↦ (hroot_le s).2
    rw [pow_succ_uniformMeanFieldProj_mul_diagMat, Matrix.smul_apply, smul_eq_mul,
      uniformMeanFieldProj_mul_diagMat_apply, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hmean0 k), abs_of_pos (inv_pos.mpr hNpos),
      abs_of_nonneg (hroot_le b).1]
    calc meanVal (mixedCoordRoot α k z) ^ k * ((N : ℝ)⁻¹ * mixedCoordRoot α k z b)
        ≤ R ^ k * (1 * R) := mul_le_mul (pow_le_pow_left₀ hmean0 hmeanR k)
          (mul_le_mul hinv1 (hroot_le b).2 (hroot_le b).1 zero_le_one)
          (mul_nonneg (inv_nonneg.mpr hNpos.le) (hroot_le b).1)
          (pow_nonneg (zero_le_one.trans hR1) k)
      _ = R ^ (k + 1) := by rw [one_mul, pow_succ]
  have hsum_mat : Summable fun k : ℕ ↦ ∑ α ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff α (φ i) •
        (uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1) := by
    change Summable fun k : ℕ ↦ fun a b ↦ (∑ α ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff α (φ i) •
        (uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1)) a b
    rw [Pi.summable]; intro a; rw [Pi.summable]; intro b
    refine Summable.of_norm_bounded
      ((summable_nat_add_iff 1).mpr (hconv i R (zero_le_one.trans hR1))) fun k ↦ ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α (φ i) *
            ((uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1)) a b|
        ≤ ∑ α ∈ homogeneousFinsupps m (k + 1), |MvPowerSeries.coeff α (φ i)| * R ^ (k + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hentry_le k α hα a b) (abs_nonneg _))
      _ = mvDegreeNorm (φ i) (k + 1) * R ^ (k + 1) := by rw [← Finset.sum_mul, mvDegreeNorm_def]
  rw [uncurriedMvPedsMixedCommField_apply]; dsimp only
  rw [mvPedsMixedCommField_apply, mvMixedCommMatrixMap_def,
    Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.one_mulVec, uniformMeanFieldProj_mulVec_ones, Pi.smul_apply,
    onesVec_apply, smul_eq_mul, mul_one]
  change MvPowerSeries.constantCoeff (φ i) +
      (uniformMeanFieldProj N *ᵥ ((∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1),
        MvPowerSeries.coeff α (φ i) •
          (uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1)) *ᵥ onesVec N)) r₀ +
      (Q i *ᵥ Function.curry z i) r₀ = _
  rw [← (hasSum_uniformMeanFieldProj_mulVec_ones hsum_mat r₀).tsum_eq]
  have htsum_eq :
      (∑' k : ℕ, (uniformMeanFieldProj N *ᵥ ((∑ α ∈ homogeneousFinsupps m (k + 1),
        MvPowerSeries.coeff α (φ i) •
          (uniformMeanFieldProj N * diagMat (mixedCoordRoot α k z)) ^ (k + 1)) *ᵥ
            onesVec N)) r₀) =
      ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1),
        MvPowerSeries.coeff α (φ i) * meanVal (mixedCoordRoot α k z) ^ (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    simp only [Matrix.sum_mulVec, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones,
      Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones, Pi.smul_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, smul_eq_mul, mul_one]
  rw [htsum_eq]
  simp [linearDecayRowCLM_apply, Matrix.mulVec, dotProduct]

private lemma exists_box_around_pos {m : ℕ} {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r) :
    ∃ δ R : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ R ∧ ∀ r : Fin m, δ < xStar r ∧ xStar r < R := by
  let S : Finset ℝ := Finset.univ.image xStar ∪ {1}
  have hSne : S.Nonempty := by simp [S]
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_image.mp hy1 with ⟨r, _, rfl⟩; exact hx r
    · rw [Finset.mem_singleton.mp hy2]; exact zero_lt_one
  refine ⟨S.min' hSne / 2, 2 * S.max' hSne,
    by linarith [hSpos _ (Finset.min'_mem S hSne)],
    by linarith [Finset.min'_le S 1 (by simp [S])],
    by linarith [Finset.le_max' S 1 (by simp [S])], fun r ↦ ?_⟩
  have hmin := Finset.min'_le S (xStar r) (by simp [S])
  have hmax := Finset.le_max' S (xStar r) (by simp [S])
  exact ⟨by linarith [hSpos _ (Finset.min'_mem S hSne)],
    by linarith [Finset.le_max' S 1 (by simp [S])]⟩

private lemma hasFDerivAt_uncurriedMvPedsMixedCommField_at_uniform {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r) :
    HasFDerivAt
      (uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (ContinuousLinearMap.pi fun p : Fin m × Fin N ↦
        (∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1),
          MvPowerSeries.coeff α (φ p.1) • mixedTermCLM α k (uniformVecState N xStar)) +
        linearDecayRowCLM Q p.1 p.2)
      (uniformVecState N xStar) := by
  obtain ⟨δ, R, hδ0, hδ1, hR1, hbox⟩ := exists_box_around_pos hx
  let U : Set (Fin m × Fin N → ℝ) := Set.pi Set.univ fun _ : Fin m × Fin N ↦ Set.Ioo δ R
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hz₀ : uniformVecState N xStar ∈ U := fun p _ ↦ by
    rw [uniformVecState_apply]; exact hbox p.1
  rw [hasFDerivAt_pi]
  rintro ⟨i, r₀⟩
  have hu := (summable_mvDegreeNorm_succ_mul_pow (hconv i) (zero_le_one.trans hR1)).mul_left
    ((m : ℝ) * R ^ m * δ⁻¹)
  have hsum0 : Summable fun k : ℕ ↦ ∑ α ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff α (φ i) *
        meanVal (mixedCoordRoot α k (uniformVecState N xStar)) ^ (k + 1) := by
    refine Summable.of_norm_bounded
      ((summable_nat_add_iff 1).mpr (hconv i R (zero_le_one.trans hR1))) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α (φ i) *
            meanVal (mixedCoordRoot α k (uniformVecState N xStar)) ^ (k + 1)|
        ≤ ∑ α ∈ homogeneousFinsupps m (k + 1), |MvPowerSeries.coeff α (φ i)| * R ^ (k + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ by
            have hroot_le := mixedCoordRoot_bounds hα hδ0 hR1 (fun p ↦ hz₀ p trivial)
            have hmean0 := meanVal_nonneg_of_nonneg fun s ↦ (hroot_le s).1
            rw [abs_mul, abs_pow, abs_of_nonneg hmean0]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hmean0 (meanVal_le_of_le fun s ↦ (hroot_le s).2) (k + 1))
              (abs_nonneg _))
      _ = mvDegreeNorm (φ i) (k + 1) * R ^ (k + 1) := by rw [← Finset.sum_mul, mvDegreeNorm_def]
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu hU_open
    ((convex_pi fun _ _ ↦ convex_Ioo δ R).isPreconnected)
    (fun k w hw ↦ HasFDerivAt.fun_sum fun α _ ↦
      (hasFDerivAt_mixedTerm α k (fun p ↦ hδ0.trans (hw p trivial).1)).const_smul
        (MvPowerSeries.coeff α (φ i)))
    (fun k w hw ↦ norm_sum_mixedTermCLM_le (φ i) hδ0 hδ1 hR1 (fun p ↦ hw p trivial) k)
    hz₀ hsum0 hz₀
  refine ((htsum.const_add (MvPowerSeries.constantCoeff (φ i))).add
    (linearDecayRowCLM Q i r₀).hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hz₀] with z hz
  exact uncurriedMvPedsMixedCommField_eq_on_box hconv Q hδ0 hR1 (fun p ↦ hz p trivial) i r₀

/-- Differentiability of `uncurriedMvPedsMixedCommField` at every positive uniform equilibrium
state `xStar ∈ (0, ∞)^m` under the uniform mean-field projector. -/
theorem differentiableAt_uncurriedMvPedsMixedCommField_at_uniform {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r) :
    DifferentiableAt ℝ
      (uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (uniformVecState N xStar) :=
  (hasFDerivAt_uncurriedMvPedsMixedCommField_at_uniform hconv Q hx).differentiableAt

/-- On the positive orthant `∀ r, 0 < xStar r`, for the mixed commutative multivariate PEDS under
`Ω₁`, at `X_r* = x_r* 1`, the `(i, j)` Jacobian block equals `(∂f_i/∂x_j)(x*) Ω₁ + δ_{ij} Q_i`,
independent of any variable ordering. -/
theorem prop_generale {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r)
    (i j : Fin m) :
    jacobianBlock
        (jacobianMatrix
          (uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
            (fun _ ↦ onesVec N))
          (uniformVecState N xStar))
        i j =
      partialDeriv j (f i) xStar • uniformMeanFieldProj N + (if i = j then Q i else 0) := by
  rw [jacobianBlock_eq_of_hasFDerivAt
    (hasFDerivAt_uncurriedMvPedsMixedCommField_at_uniform hconv Q hx) i j]
  obtain ⟨δ, R, hδ0, hδ1, hR1, hbox⟩ := exists_box_around_pos hx
  have hsum_clm : Summable fun k : ℕ ↦ ∑ α ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff α (φ i) • mixedTermCLM α k (uniformVecState N xStar) :=
    Summable.of_norm_bounded
      ((summable_mvDegreeNorm_succ_mul_pow (hconv i) (zero_le_one.trans hR1)).mul_left
        ((m : ℝ) * R ^ m * δ⁻¹))
      (norm_sum_mixedTermCLM_le (φ i) hδ0 hδ1 hR1 fun p ↦ by
        rw [uniformVecState_apply]; exact hbox p.1)
  ext k s₀
  rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    uniformMeanFieldProj_apply]
  simp only [ContinuousLinearMap.pi_apply, add_apply, linearDecayRowCLM_apply_single]
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (Pi.single (j, s₀) 1),
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single (j, s₀) 1)).map_tsum hsum_clm]
  have htsum_eq :
      (∑' n : ℕ, (ContinuousLinearMap.apply ℝ ℝ (Pi.single (j, s₀) 1))
        (∑ α ∈ homogeneousFinsupps m (n + 1),
          MvPowerSeries.coeff α (φ i) • mixedTermCLM α n (uniformVecState N xStar))) =
      partialDeriv j (f i) xStar * (N : ℝ)⁻¹ := by
    rw [partialDeriv_of_entire_mvSeries (hconv i) (hf i) j xStar, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, sum_apply, smul_apply, smul_eq_mul,
      mixedTermCLM_at_uniform_single _ _ hx j s₀, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [htsum_eq]
  by_cases hij : i = j <;> simp [hij]

/-! ### Boundary equilibrium counterexample to unrestricted mixed-commutative Jacobian formula -/

/-- Real cube root `y ↦ y^{1/3}` defined on all of `ℝ` and satisfying `(realCubeRoot y)^3 = y`. -/
noncomputable def realCubeRoot (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (3⁻¹ : ℝ) else -((-y) ^ (3⁻¹ : ℝ))

theorem realCubeRoot_def (y : ℝ) :
    realCubeRoot y = if 0 ≤ y then y ^ (3⁻¹ : ℝ) else -((-y) ^ (3⁻¹ : ℝ)) := by rfl

theorem realCubeRoot_pow_three (y : ℝ) : realCubeRoot y ^ 3 = y := by
  rw [realCubeRoot_def]
  split_ifs with hy
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  · have hny : 0 ≤ -y := by linarith
    have h1 : ((-y) ^ (3⁻¹ : ℝ)) ^ (3 : ℕ) = -y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hny]; norm_num
    calc (-((-y) ^ (3⁻¹ : ℝ))) ^ 3 = -(((-y) ^ (3⁻¹ : ℝ)) ^ (3 : ℕ)) := by ring
      _ = y := by rw [h1, neg_neg]

/-- Boundary equilibrium counterexample for the mixed commutative Jacobian at a vanishing
equilibrium coordinate: for `m = 2`, `N = 2`, target system `f₀(x) = x₀ x₁²`, `f₁(x) = x₁ - 1`,
and standard decay `Q_i = -(1 - Ω₁)` at `x* = (0, 1)`, varying `X_{0,0} = s` gives exact
two-sided derivative `-(3 / 8)` (via `realCubeRoot`) and right-hand derivative `-(3 / 8)` on
`[0, ∞)` (for `uncurriedMvPedsMixedCommField`), whereas `(∂f₀/∂x₀)(x*) Ω₁_{0,0} + Q_{0,0,0}`
evaluates to `1 · (1/2) - 1/2 = 0`. -/
theorem mixedComm_partialDeriv_ne_claimed_at_boundary_equilibrium :
    let α₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let α₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let φ : Fin 2 → MvPowerSeries (Fin 2) ℝ := fun r ↦
      if r = 0 then MvPowerSeries.monomial α₀ 1
      else MvPowerSeries.monomial α₁ 1 - MvPowerSeries.C 1
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun r x ↦ if r = 0 then x 0 * x 1 ^ 2 else x 1 - 1
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -(1 - uniformMeanFieldProj 2)
    let xStar : Fin 2 → ℝ := fun r ↦ if r = 0 then 0 else 1
    let perturb : ℝ → Fin 2 × Fin 2 → ℝ := fun s ↦
      Function.update (uniformVecState 2 xStar) (0, 0) s
    let realMixedZeroZero : ℝ → ℝ := fun s ↦
      (uniformMeanFieldProj 2 *ᵥ
          (((uniformMeanFieldProj 2 * diagMat (fun t : Fin 2 ↦
              realCubeRoot (Function.curry (perturb s) 0 t ^ 1 *
                Function.curry (perturb s) 1 t ^ 2))) ^ 3) *ᵥ onesVec 2) +
        Q 0 *ᵥ Function.curry (perturb s) 0) 0
    (∀ (i : Fin 2) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k)) ∧
    (∀ (i : Fin 2) (x : Fin 2 → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x)) ∧
    (f 0 xStar = 0 ∧ f 1 xStar = 0) ∧
    partialDeriv 0 (f 0) xStar = 1 ∧
    HasDerivAt realMixedZeroZero (-(3 / 8 : ℝ)) 0 ∧
    HasDerivWithinAt
      (fun s ↦ uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj 2) (fun i X_i ↦ Q i *ᵥ X_i)
        (fun _ ↦ onesVec 2) (perturb s) (0, 0))
      (-(3 / 8 : ℝ)) (Set.Ici 0) 0 ∧
    (-(3 / 8 : ℝ)) ≠ partialDeriv 0 (f 0) xStar * uniformMeanFieldProj 2 0 0 + Q 0 0 0 := by
  intro α₀ α₁ φ f Q xStar perturb realMixedZeroZero
  have hα₀_sum : ∑ r : Fin 2, α₀ r = 3 := by simp [α₀, Fin.sum_univ_two]
  have hα₁_sum : ∑ r : Fin 2, α₁ r = 1 := by simp [α₁]
  have hα₁0 : α₁ ≠ 0 := by
    intro h; have := congr_arg (fun a : Fin 2 →₀ ℕ ↦ a 1) h; simp [α₁] at this
  have hα₀0 : α₀ ≠ 0 := by
    intro h; have := congr_arg (fun a : Fin 2 →₀ ℕ ↦ a 0) h; simp [α₀] at this
  have heval0 : ∀ (k : ℕ) (x : Fin 2 → ℝ),
      mvHomogeneousEval (φ 0) k x = if k = 3 then x 0 * x 1 ^ 2 else 0 := fun k x ↦ by
    rw [mvHomogeneousEval_def]
    by_cases hk : k = 3
    · subst hk; rw [Finset.sum_eq_single α₀]
      · simp [φ, α₀, Fin.prod_univ_two]
      · intro α _ hα; simp [φ, MvPowerSeries.coeff_monomial, hα]
      · intro hnot; exact (hnot (mem_homogeneousFinsupps_iff.mpr hα₀_sum)).elim
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ α₀ := fun h ↦
        hk ((mem_homogeneousFinsupps_iff.mp hα).symm.trans (h ▸ hα₀_sum))
      simp [φ, MvPowerSeries.coeff_monomial, hne]
  have heval1 : ∀ (k : ℕ) (x : Fin 2 → ℝ),
      mvHomogeneousEval (φ 1) k x = if k = 0 then -1 else if k = 1 then x 1 else 0 := fun k x ↦ by
    rcases k with _ | _ | k
    · rw [mvHomogeneousEval_zero_deg, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [φ, one_ne_zero, ↓reduceIte, map_sub, map_one]
      rw [MvPowerSeries.coeff_monomial_ne hα₁0.symm, MvPowerSeries.coeff_one]; simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [mvHomogeneousEval_def, Finset.sum_eq_single α₁]
      · simp [φ, α₁, Fin.prod_univ_two, MvPowerSeries.coeff_one, hα₁0]
      · intro α hα_mem hα
        have hne0 : α ≠ 0 := fun h ↦ by
          have := mem_homogeneousFinsupps_iff.mp hα_mem; simp [h] at this
        simp [φ, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one, hα, hne0]
      · intro hnot; exact (hnot (mem_homogeneousFinsupps_iff.mpr hα₁_sum)).elim
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_eq_right]
      rw [mvHomogeneousEval_def]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hsum := mem_homogeneousFinsupps_iff.mp hα
      have hne1 : α ≠ α₁ := fun h ↦ by rw [h, hα₁_sum] at hsum; omega
      have hne0 : α ≠ 0 := fun h ↦ by simp [h] at hsum
      simp [φ, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one, hne1, hne0]
  have hconv : ∀ (i : Fin 2) (R : ℝ), 0 ≤ R →
      Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k) := by
    intro i R _; fin_cases i
    · refine summable_of_ne_finset_zero (s := {3}) fun k hk ↦ ?_
      have hk3 : k ≠ 3 := by simpa using hk
      have h0 : mvDegreeNorm (φ 0) k = 0 := by
        rw [mvDegreeNorm_def]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hne : α ≠ α₀ := fun h ↦
          hk3 ((mem_homogeneousFinsupps_iff.mp hα).symm.trans (h ▸ hα₀_sum))
        simp [φ, MvPowerSeries.coeff_monomial, hne]
      simp [h0]
    · refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h0 : mvDegreeNorm (φ 1) k = 0 := by
        rw [mvDegreeNorm_def]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hsum := mem_homogeneousFinsupps_iff.mp hα
        have hne1 : α ≠ α₁ := fun h ↦ hk.2 (hsum.symm.trans (h ▸ hα₁_sum))
        have hne0 : α ≠ 0 := fun h ↦ hk.1 (by simp [h] at hsum; exact hsum.symm)
        simp [φ, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one, hne1, hne0]
      simp [h0]
  have hf : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x) := by
    intro i x; fin_cases i
    · have h : HasSum (fun k ↦ mvHomogeneousEval (φ 0) k x)
          (∑ k ∈ ({3} : Finset ℕ), mvHomogeneousEval (φ 0) k x) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hk3 : k ≠ 3 := by simpa using hk
          simp [heval0 k x, hk3]
      simpa [heval0 3 x, f] using h
    · have h : HasSum (fun k ↦ mvHomogeneousEval (φ 1) k x)
          (∑ k ∈ ({0, 1} : Finset ℕ), mvHomogeneousEval (φ 1) k x) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [heval1 k x, hk.1, hk.2]
      have hsum01 : ∑ k ∈ ({0, 1} : Finset ℕ), mvHomogeneousEval (φ 1) k x = f 1 x := by
        rw [Finset.sum_pair (by decide)]; simp [heval1 0 x, heval1 1 x, f]; ring
      rwa [hsum01] at h
  have hpd : partialDeriv 0 (f 0) xStar = 1 := by
    have h0 :=
      (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := xStar)
    have h1 := HasFDerivAt.pow (f := ContinuousLinearMap.proj (1 : Fin 2)) (x := xStar)
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt 2
    have hd : HasFDerivAt (f 0)
        ((1 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (0 : ℝ) • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) xStar := by
      refine ((h0.mul h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by simp [f])).congr_fderiv ?_
      ext v; simp [xStar]
    rw [partialDeriv_def, hd.fderiv]; simp
  have hreal_formula : ∀ s : ℝ, realMixedZeroZero s = -(3 / 8 : ℝ) * s := fun s ↦ by
    let u : Fin 2 → ℝ := fun t ↦ realCubeRoot (Function.curry (perturb s) 0 t ^ 1 *
      Function.curry (perturb s) 1 t ^ 2)
    have hrc0 : realCubeRoot 0 = 0 := by simp [realCubeRoot_def]
    have hmean_u : meanVal u = (2 : ℝ)⁻¹ * realCubeRoot s := by
      simp [meanVal_def, Fin.sum_univ_two, u, perturb, uniformVecState_apply, xStar, hrc0]
    have hmat_part : (uniformMeanFieldProj 2 *ᵥ
        (((uniformMeanFieldProj 2 * diagMat u) ^ 3) *ᵥ onesVec 2)) 0 = (1 / 8 : ℝ) * s := by
      rw [pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, Matrix.mulVec_smul,
        uniformMeanFieldProj_mulVec_ones, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
        hmean_u]
      calc ((2 : ℝ)⁻¹ * realCubeRoot s) ^ 3 = (1 / 8 : ℝ) * (realCubeRoot s ^ 3) := by ring
        _ = (1 / 8 : ℝ) * s := by rw [realCubeRoot_pow_three]
    have hdec_part : (Q 0 *ᵥ Function.curry (perturb s) 0) 0 = -(1 / 2 : ℝ) * s := by
      simp only [Q, Matrix.neg_mulVec, Pi.neg_apply, one_sub_uniformMeanFieldProj_mulVec,
        Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
      rw [meanVal_def, Fin.sum_univ_two]
      simp only [Function.curry_apply, perturb, uniformVecState_apply, xStar,
        Function.update_self, ne_eq, Prod.mk.injEq, one_ne_zero, and_false, not_false_eq_true,
        Function.update_of_ne, ↓reduceIte, add_zero]
      ring
    change (uniformMeanFieldProj 2 *ᵥ (((uniformMeanFieldProj 2 * diagMat u) ^ 3) *ᵥ onesVec 2) +
      Q 0 *ᵥ Function.curry (perturb s) 0) 0 = -(3 / 8 : ℝ) * s
    rw [Pi.add_apply, hmat_part, hdec_part]; ring
  have hreal_deriv : HasDerivAt realMixedZeroZero (-(3 / 8 : ℝ)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(3 / 8 : ℝ) * s) (-(3 / 8 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(3 / 8 : ℝ))
    exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall hreal_formula)
  have hfield_nonneg : ∀ s ∈ Set.Ici (0 : ℝ),
      uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj 2) (fun i X_i ↦ Q i *ᵥ X_i)
        (fun _ ↦ onesVec 2) (perturb s) (0, 0) = realMixedZeroZero s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs
    rw [uncurriedMvPedsMixedCommField_apply, mvPedsMixedCommField_apply, mvMixedCommMatrixMap_def]
    have hcc : MvPowerSeries.constantCoeff (φ 0) = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp only [φ, ↓reduceIte]
      exact MvPowerSeries.coeff_monomial_ne hα₀0.symm _
    rw [hcc, zero_smul, zero_add]
    have htsum_single : (∑' k : ℕ, ∑ α ∈ homogeneousFinsupps 2 (k + 1),
        MvPowerSeries.coeff α (φ 0) •
          (uniformMeanFieldProj 2 * diagMat (fun t : Fin 2 ↦
            (∏ r : Fin 2, Function.curry (perturb s) r t ^ α r) ^
              (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1)) =
        (uniformMeanFieldProj 2 * diagMat (fun t : Fin 2 ↦
          realCubeRoot (Function.curry (perturb s) 0 t ^ 1 *
            Function.curry (perturb s) 1 t ^ 2))) ^ 3 := by
      rw [tsum_eq_single (2 : ℕ)]
      · rw [Finset.sum_eq_single α₀]
        · have hcoeff1 : MvPowerSeries.coeff α₀ (φ 0) = 1 := by simp [φ]
          rw [hcoeff1, one_smul]
          have hdiag : diagMat (fun t : Fin 2 ↦
              (∏ r : Fin 2, Function.curry (perturb s) r t ^ α₀ r) ^ (((2 + 1 : ℕ) : ℝ)⁻¹)) =
              diagMat (fun t : Fin 2 ↦ realCubeRoot (Function.curry (perturb s) 0 t ^ 1 *
                Function.curry (perturb s) 1 t ^ 2)) := by
            congr 1; ext t
            have hnonneg_t : 0 ≤ Function.curry (perturb s) 0 t ^ 1 *
                Function.curry (perturb s) 1 t ^ 2 := by
              fin_cases t <;> simp [perturb, uniformVecState_apply, xStar, hs0]
            have hprod_t : ∏ r : Fin 2, Function.curry (perturb s) r t ^ α₀ r =
                Function.curry (perturb s) 0 t ^ 1 * Function.curry (perturb s) 1 t ^ 2 := by
              simp [α₀, Fin.prod_univ_two]
            simp only [hprod_t, realCubeRoot_def, hnonneg_t, ↓reduceIte]; norm_num
          rw [hdiag]
        · intro α _ hα; simp [φ, MvPowerSeries.coeff_monomial, hα]
        · intro hnot; exact (hnot (mem_homogeneousFinsupps_iff.mpr hα₀_sum)).elim
      · intro k hk
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hsum := mem_homogeneousFinsupps_iff.mp hα
        have hne : α ≠ α₀ := fun h ↦ hk (by have := h ▸ hα₀_sum; omega)
        simp [φ, MvPowerSeries.coeff_monomial, hne]
    rw [htsum_single]
  refine ⟨hconv, hf, by simp [f, xStar], hpd, hreal_deriv,
    (hreal_deriv.hasDerivWithinAt).congr hfield_nonneg (hfield_nonneg 0 le_rfl), ?_⟩
  rw [hpd]
  simp only [Q, uniformMeanFieldProj_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.one_apply_eq]
  norm_num

end Papers.arxiv_2201_02355
