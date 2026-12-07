module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.MainBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# Asymptotic Variance for Block-Localized Stratified Estimators

Asymptotic variance constants $\widehat{\sigma}^2_{f,r}$, $\widetilde{\sigma}^2_{f,r}$
(`eq:clt_condition`) and the variance convergence theorem
$k^{s+2r} \mathrm{Var}(\widehat{\mathcal{I}}_{r,k}(f)) \to \widehat{\sigma}^2_{f,r}$
(`lemma:var`) for Chopin & Gerber (2022), *Higher-order stochastic integration through cubic
stratification* (`arXiv:2210.01554v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.01554».refMonomial`, `Papers.«arxiv-2210.01554».asympVarMain`,
  `Papers.«arxiv-2210.01554».asympVarTilde`.
- `Papers.«arxiv-2210.01554».lemma_var_estMain`,
  `Papers.«arxiv-2210.01554».lemma_var_estTilde`,
  `Papers.«arxiv-2210.01554».asympVarMain_nonneg`,
  `Papers.«arxiv-2210.01554».asympVarTilde_nonneg`.

## Source correspondence

- `paper.tex:1084-1141` (`\label{lemma:var}`, `\label{eq:clt_condition}`, `\label{eq:lim_var}`)
  and Appendix C.3 (`paper.tex:2145-2368`, `\label{app:p-thm:clt}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Reference Monomials and Asymptotic Variance (`eq:clt_condition`) -/
section AsymptoticVarianceDefs

/-- Centered reference monomial $g_\alpha(u) := \prod_{i=1}^s (u_i - 1/2)^{\alpha_i}$ on
$[0, 1]^s$ (`paper.tex:1101-1102`). -/
def refMonomial {s : ℕ} (α : MultiIndex s) (u : Fin s → ℝ) : ℝ :=
  MultiIndex.monomial (fun i ↦ u i - 1 / 2) α

theorem refMonomial_def {s : ℕ} (α : MultiIndex s) (u : Fin s → ℝ) :
    refMonomial α u = MultiIndex.monomial (fun i ↦ u i - 1 / 2) α := by rw [refMonomial]

@[simp, grind =] theorem refMonomial_apply {s : ℕ} (α : MultiIndex s) (u : Fin s → ℝ) :
    refMonomial α u = ∏ i : Fin s, (u i - 1 / 2) ^ (α i) := by
  rw [refMonomial, MultiIndex.monomial_def]

/-- Asymptotic variance constant $\widehat{\sigma}^2_{f,r}$ (`eq:clt_condition`,
`paper.tex:1103-1106`) for `estMain`. -/
def asympVarMain {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (r : ℝ) ^ (2 * r + s) *
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      ∑ α' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        (covariance (estMain r r (refMonomial α)) (estMain r r (refMonomial α'))
            (stratMeasure s 0 r) /
          ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
          ∫ u in QMC.unitCube s, partialDerivCube α f u * partialDerivCube α' f u

theorem asympVarMain_def {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) :
    asympVarMain r f = (r : ℝ) ^ (2 * r + s) *
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        ∑ α' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (covariance (estMain r r (refMonomial α)) (estMain r r (refMonomial α'))
              (stratMeasure s 0 r) /
            ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
            ∫ u in QMC.unitCube s, partialDerivCube α f u * partialDerivCube α' f u := by
  rw [asympVarMain]

/-- Asymptotic variance constant $\widetilde{\sigma}^2_{f,r}$ (`eq:clt_condition`,
`paper.tex:1103-1114`) for `estTilde`. -/
def asympVarTilde {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (r : ℝ) ^ (2 * r + s) *
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      ∑ α' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        (covariance (estTilde r r (refMonomial α)) (estTilde r r (refMonomial α'))
            (stratMeasure s 0 r) /
          ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
          ∫ u in QMC.unitCube s, partialDerivCube α f u * partialDerivCube α' f u

theorem asympVarTilde_def {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) :
    asympVarTilde r f = (r : ℝ) ^ (2 * r + s) *
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        ∑ α' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (covariance (estTilde r r (refMonomial α)) (estTilde r r (refMonomial α'))
              (stratMeasure s 0 r) /
            ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
            ∫ u in QMC.unitCube s, partialDerivCube α f u * partialDerivCube α' f u := by
  rw [asympVarTilde]

private lemma piAntidiag_dim0_empty {n : ℕ} (hn : 1 ≤ n) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 0)) n = ∅ := by
  ext α; simp only [Finset.mem_piAntidiag, Finset.notMem_empty, iff_false, not_and]
  intro h; rw [Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i)] at h; omega

theorem asympVarMain_eq_zero_of_dim_zero {r : ℕ} (hr : 1 ≤ r) (f : (Fin 0 → ℝ) → ℝ) :
    asympVarMain r f = 0 := by rw [asympVarMain_def, piAntidiag_dim0_empty hr]; simp

theorem asympVarTilde_eq_zero_of_dim_zero {r : ℕ} (hr : 1 ≤ r) (f : (Fin 0 → ℝ) → ℝ) :
    asympVarTilde r f = 0 := by rw [asympVarTilde_def, piAntidiag_dim0_empty hr]; simp

private lemma contDiff_refMonomial {s : ℕ} (α : MultiIndex s) {n : ℕ∞ω} :
    ContDiff ℝ n (refMonomial α) := by
  have heq : refMonomial α = fun u ↦ MultiIndex.monomial (u - fun _ ↦ (1 : ℝ) / 2) α := rfl
  rw [heq]; exact MultiIndex.contDiff_shiftedMonomial (fun _ ↦ (1 : ℝ) / 2) α

private lemma continuous_refMonomial {s : ℕ} (α : MultiIndex s) : Continuous (refMonomial α) :=
  (contDiff_refMonomial α (n := 0)).continuous

private lemma abs_refMonomial_le_one {s : ℕ} {u : Fin s → ℝ} (hu : u ∈ QMC.unitCube s)
    (α : MultiIndex s) : |refMonomial α u| ≤ 1 := by
  rw [QMC.unitCube_def] at hu; rw [refMonomial_apply, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hui := hu i (mem_univ i); rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hui.1], by linarith [hui.2]⟩)

end AsymptoticVarianceDefs

/-! ### Polynomial `crNorm` Vanishing -/
section PolyExactness

private lemma hasFDerivAt_prod_shifted {s : ℕ} (a : Fin s → ℝ) (β : MultiIndex s)
    (T : Finset (Fin s)) (x : Fin s → ℝ) :
    HasFDerivAt (fun u ↦ ∏ i ∈ T, (u i - a i) ^ β i)
      (∑ i ∈ T, (((β i : ℝ) * (x i - a i) ^ (β i - 1)) *
        ∏ j ∈ T.erase i, (x j - a j) ^ β j) •
        (ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ)) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert i T hi ih =>
    simp_rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hi_pow : HasFDerivAt (fun u : Fin s → ℝ ↦ (u i - a i) ^ β i)
        (((β i : ℝ) * (x i - a i) ^ (β i - 1)) •
          (ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ)) x := by
      simpa [nsmul_eq_mul] using
        ((ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ).hasFDerivAt.sub_const
          (a i)).pow (β i)
    convert hi_pow.mul ih using 1; ext v
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.erase_insert hi]
    have hterm : ∀ j ∈ T, (x i - a i) ^ β i * (((β j : ℝ) * (x j - a j) ^ (β j - 1) *
        ∏ k ∈ T.erase j, (x k - a k) ^ β k) * v j) = ((β j : ℝ) * (x j - a j) ^ (β j - 1) *
        ∏ k ∈ (insert i T).erase j, (x k - a k) ^ β k) * v j := fun j hj ↦ by
      rw [Finset.erase_insert_of_ne (fun h : i = j ↦ hi (h ▸ hj)),
        Finset.prod_insert (mt Finset.mem_of_mem_erase hi)]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]; ring

private lemma fderiv_refMonomial {s : ℕ} (β : MultiIndex s) (x : Fin s → ℝ) :
    fderiv ℝ (refMonomial β) x = ∑ i : Fin s,
      (ContinuousLinearMap.toSpanSingleton ℝ
        ((β i : ℝ) • (ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ)))
        (refMonomial (Function.update β i (β i - 1)) x) := by
  have h := (hasFDerivAt_prod_shifted (fun _ ↦ (1 : ℝ) / 2) β Finset.univ x).fderiv
  rw [show (fun u : Fin s → ℝ ↦ ∏ i : Fin s, (u i - 1 / 2) ^ β i) = refMonomial β from
    funext fun u ↦ (refMonomial_apply β u).symm] at h
  rw [h]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, refMonomial_apply]
  by_cases hi : β i = 0
  · simp [hi]
  · have hprod : (x i - 1 / 2) ^ (β i - 1) * ∏ j ∈ Finset.univ.erase i, (x j - 1 / 2) ^ β j =
        ∏ j : Fin s, (x j - 1 / 2) ^ Function.update β i (β i - 1) j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦
        by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    rw [← hprod]; ring

private lemma iteratedFDeriv_refMonomial_eq_zero {s : ℕ} :
    ∀ (k : ℕ) (β : MultiIndex s), β.degree < k → ∀ x, iteratedFDeriv ℝ k (refMonomial β) x = 0
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, β, hlt, x => by
    by_cases hβ : β = 0
    · subst hβ
      have h1 : refMonomial (0 : MultiIndex s) = fun _ ↦ (1 : ℝ) := by ext u; simp
      rw [h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (1 : ℝ)]; rfl
    · have hm : 1 ≤ m := by
        have := Nat.pos_of_ne_zero fun h0 ↦ hβ (MultiIndex.degree_eq_zero_iff.mp h0); omega
      let L (i : Fin s) : ℝ →L[ℝ] ((Fin s → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingleton ℝ
        ((β i : ℝ) • (ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ))
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        show (fun y ↦ fderiv ℝ (refMonomial β) y) = fun y ↦ ∑ i : Fin s,
            (L i ∘ refMonomial (Function.update β i (β i - 1))) y from
          funext (fderiv_refMonomial β),
        iteratedFDeriv_sum (fun i _ ↦ (L i).contDiff.comp (contDiff_refMonomial _))]
      have hzero : (∑ i : Fin s, iteratedFDeriv ℝ m
          (L i ∘ refMonomial (Function.update β i (β i - 1)))) x = 0 := by
        simp only [Finset.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : β i = 0
        · have hL0 : L i ∘ refMonomial (Function.update β i (β i - 1)) = fun _ ↦ 0 :=
            funext fun y ↦ by simp [L, hi]
          rw [hL0]; exact congrFun (iteratedFDeriv_const_of_ne (by omega : m ≠ 0)
            (0 : (Fin s → ℝ) →L[ℝ] ℝ)) x
        · rw [(L i).iteratedFDeriv_comp_left (contDiff_refMonomial (n := ⊤) _).contDiffAt le_top]
          have hdeg : MultiIndex.degree (Function.update β i (β i - 1)) < m := by
            have hadd : Function.update β i (β i - 1) + Pi.single i 1 = β := by
              ext j; by_cases hj : j = i <;> simp [hj, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
            have hd := congrArg MultiIndex.degree hadd
            rw [MultiIndex.degree_add, MultiIndex.degree_single] at hd; omega
          rw [iteratedFDeriv_refMonomial_eq_zero m _ hdeg x]; ext v; simp
      rw [hzero, LinearIsometryEquiv.map_zero]

private lemma crNorm_refMonomial_eq_zero {s r : ℕ} {β : MultiIndex s}
    (hβ : β.degree < r) : crNorm r (refMonomial β) = 0 := by
  refine le_antisymm (crNorm_le_of_forall (contDiff_refMonomial β).contDiffOn le_rfl
    fun α hα u hu ↦ ?_) (crNorm_nonneg r _)
  rw [partialDerivCube_def, partialDerivWithin_def,
    iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_unitCube
      (contDiff_refMonomial β).contDiffAt hu,
    iteratedFDeriv_refMonomial_eq_zero α.degree β (hα ▸ hβ) u]
  simp

end PolyExactness

/-! ### Measure-Preserving Scaling, Block Transport, and Unified Residual Variance -/
section BlockTransport

private lemma smul_mem_localCube_iff {s r k : ℕ} (hr : 0 < r) (hk : 0 < k) (v : Fin s → ℝ) :
    ((r : ℝ) / (k : ℝ)) • v ∈ localCube s k ↔ v ∈ localCube s r := by
  have hc : (0 : ℝ) < (r : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hk)
  simp only [mem_localCube_iff, Pi.smul_apply, smul_eq_mul]
  have h1 : (r : ℝ) / (k : ℝ) * (1 / (2 * (r : ℝ))) = 1 / (2 * (k : ℝ)) := by field_simp
  have h2 : (r : ℝ) / (k : ℝ) * -(1 / (2 * (r : ℝ))) = -(1 / (2 * (k : ℝ))) := by field_simp
  exact forall_congr' fun _ ↦
    ⟨fun ⟨_, _⟩ ↦ ⟨le_of_mul_le_mul_left (by nlinarith) hc,
      le_of_mul_le_mul_left (by nlinarith) hc⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma measurePreserving_smul_cellUniformMeasure {s r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    MeasurePreserving (fun v : Fin s → ℝ ↦ ((r : ℝ) / (k : ℝ)) • v)
      (cellUniformMeasure s r) (cellUniformMeasure s k) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hc_pos : (0 : ℝ) < (r : ℝ) / (k : ℝ) := div_pos hr_pos (Nat.cast_pos.mpr hk)
  have hmeas : Measurable (fun v : Fin s → ℝ ↦ ((r : ℝ) / (k : ℝ)) • v) := by fun_prop
  refine ⟨hmeas, ?_⟩
  rw [cellUniformMeasure_eq_smul_restrict hr, cellUniformMeasure_eq_smul_restrict hk,
    Measure.map_smul _ hmeas.aemeasurable]
  have hpre : (fun v : Fin s → ℝ ↦ ((r : ℝ) / (k : ℝ)) • v) ⁻¹' localCube s k = localCube s r :=
    Set.ext fun v ↦ smul_mem_localCube_iff hr hk v
  have hvol : Measure.map (fun v : Fin s → ℝ ↦ ((r : ℝ) / (k : ℝ)) • v) volume =
      ENNReal.ofReal (((k : ℝ) / (r : ℝ)) ^ s) • (volume : Measure (Fin s → ℝ)) := by
    ext S hS
    rw [Measure.map_apply hmeas hS, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_smul (volume : Measure (Fin s → ℝ)) hc_pos.ne' S,
      Module.finrank_fin_fun]
    congr 2; rw [abs_of_pos (by positivity), ← inv_pow, inv_div]
  rw [← hpre, ← Measure.restrict_map hmeas (measurableSet_localCube s k), hvol,
    Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    show ((r : ℝ) ^ s) * ((k : ℝ) / (r : ℝ)) ^ s = (k : ℝ) ^ s by
      rw [div_pow]; field_simp [hr_pos.ne']]

private def blockMap {s : ℕ} (r k : ℕ) (q : Fin s → Fin (k / r)) (y : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ ((r : ℝ) * (q i : ℝ) + (r : ℝ) * y i) / (k : ℝ)

private def blockCenter {s : ℕ} (r k : ℕ) (q : Fin s → Fin (k / r)) : Fin s → ℝ :=
  blockMap r k q (fun _ ↦ (1 : ℝ) / 2)

private lemma continuous_blockMap {s : ℕ} (r k : ℕ) (q : Fin s → Fin (k / r)) :
    Continuous (blockMap r k q) :=
  continuous_pi fun _ ↦ by dsimp only [blockMap]; fun_prop

private lemma blockMap_mem_unitCube {s r k : ℕ} (hk : 0 < k) (q : Fin s → Fin (k / r))
    {y : Fin s → ℝ} (hy : y ∈ QMC.unitCube s) : blockMap r k q y ∈ QMC.unitCube s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [QMC.unitCube_def] at hy ⊢; intro i _; have hyi := hy i (mem_univ i)
  have hq_le : (r : ℝ) * ((q i : ℕ) : ℝ) + (r : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_trans (Nat.mul_le_mul_left r (q i).2 : r * ((q i : ℕ) + 1) ≤ r * (k / r))
      (Nat.mul_div_le k r) |>.trans_eq' (by ring)
  exact ⟨div_nonneg (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg r) hyi.1)) hk_pos.le,
    (div_le_one hk_pos).mpr (by nlinarith [hyi.2, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])⟩

private lemma blockCenter_mem_unitCube {s r k : ℕ} (hk : 0 < k) (q : Fin s → Fin (k / r)) :
    blockCenter r k q ∈ QMC.unitCube s :=
  blockMap_mem_unitCube hk q fun _ _ ↦ ⟨by norm_num, by norm_num⟩

private lemma blockMap_sub_blockCenter {s : ℕ} (r k : ℕ) (q : Fin s → Fin (k / r))
    (y : Fin s → ℝ) :
    blockMap r k q y - blockCenter r k q = ((r : ℝ) / (k : ℝ)) • (y - fun _ ↦ (1 : ℝ) / 2) := by
  ext i; simp only [blockMap, blockCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private def blockGridPoint {s : ℕ} (r k : ℕ) (q : Fin s → Fin (k / r)) (b : Fin s → Fin r) :
    Fin s → ℝ := gridPoint k (fun i ↦ (r : ℤ) * (q i : ℤ) + (b i : ℤ))

private lemma blockGridPoint_mem_gridFinset {s r k : ℕ} (q : Fin s → Fin (k / r))
    (b : Fin s → Fin r) : blockGridPoint r k q b ∈ gridFinset s 0 k := by
  rw [blockGridPoint, mem_gridFinset_iff]
  refine ⟨_, mem_gridIndexFinset_iff.mpr fun i ↦ ⟨by positivity, ?_⟩, rfl⟩
  have h1 : (r : ℕ) * (q i : ℕ) + (b i : ℕ) < k := calc
    r * (q i : ℕ) + (b i : ℕ) < r * (q i : ℕ) + r := by have := (b i).2; omega
    _ = r * ((q i : ℕ) + 1) := by ring
    _ ≤ r * (k / r) := Nat.mul_le_mul_left r (q i).2
    _ ≤ k := Nat.mul_div_le k r
  simp only [Nat.cast_zero, add_zero]; exact_mod_cast h1

private lemma blockMap_gridPoint {s r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (q : Fin s → Fin (k / r)) (b : Fin s → Fin r) :
    blockMap r k q (gridPoint r (fun i ↦ (b i : ℤ))) = blockGridPoint r k q b := by
  ext i; simp only [blockMap, blockGridPoint, gridPoint_apply]
  field_simp [(Nat.cast_pos.mpr hr).ne', (Nat.cast_pos.mpr hk).ne']; push_cast; ring

private def prodToGrid {s r k : ℕ} (p : (Fin s → Fin (k / r)) × (Fin s → Fin r)) :
    gridFinset s 0 k := ⟨blockGridPoint r k p.1 p.2, blockGridPoint_mem_gridFinset p.1 p.2⟩

private lemma prodToGrid_injective {s r k : ℕ} (hrk : r ≤ k) (hr : 0 < r) :
    Function.Injective (prodToGrid (s := s) (r := r) (k := k)) := by
  intro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
  have hj := gridPoint_injective (by omega : 0 < k) (congrArg Subtype.val h)
  have hnat : ∀ i : Fin s, r * (q₁ i : ℕ) + (b₁ i : ℕ) = r * (q₂ i : ℕ) + (b₂ i : ℕ) :=
    fun i ↦ by exact_mod_cast (congrFun hj i : (r : ℤ) * _ + _ = _)
  have hq : q₁ = q₂ := by
    ext i; have hdiv := congrArg (· / r) (hnat i)
    rwa [Nat.mul_add_div hr, Nat.mul_add_div hr,
      Nat.div_eq_of_lt (b₁ i).2, Nat.div_eq_of_lt (b₂ i).2, add_zero, add_zero] at hdiv
  have hb : b₁ = b₂ := by
    ext i; have hi := hnat i; rw [congrArg (fun f ↦ (f i : ℕ)) hq] at hi; omega
  exact Prod.ext hq hb

private def finToGrid {s r : ℕ} (b : Fin s → Fin r) : gridFinset s 0 r :=
  ⟨gridPoint r (fun i ↦ (b i : ℤ)), mem_gridFinset_iff.mpr
    ⟨_, mem_gridIndexFinset_iff.mpr fun i ↦ ⟨by positivity, by simp [(b i).2]⟩, rfl⟩⟩

private def finGridEquiv {s r : ℕ} (hr : 0 < r) : (Fin s → Fin r) ≃ gridFinset s 0 r :=
  Equiv.ofBijective finToGrid
    ⟨fun b₁ b₂ h ↦ by
      have hj := gridPoint_injective hr (congrArg Subtype.val h)
      ext i; exact_mod_cast (congrFun hj i : ((b₁ i : ℕ) : ℤ) = ((b₂ i : ℕ) : ℤ)),
    fun ⟨c, hc⟩ ↦ by
      rcases mem_gridFinset_iff.mp hc with ⟨j, hj, rfl⟩
      have hmem : ∀ i : Fin s, 0 ≤ j i ∧ j i < (r : ℤ) := fun i ↦ by
        simpa using mem_gridIndexFinset_iff.mp hj i
      refine ⟨fun i ↦ ⟨(j i).toNat, (Int.toNat_lt (hmem i).1).mpr (hmem i).2⟩, Subtype.ext ?_⟩
      dsimp only [finToGrid]; congr 1; ext i; exact Int.toNat_of_nonneg (hmem i).1⟩

private noncomputable def interiorGridFinset (s r k : ℕ) : Finset (gridFinset s 0 k) :=
  Finset.univ.image (prodToGrid (s := s) (r := r) (k := k))

private noncomputable def boundaryGridFinset (s r k : ℕ) : Finset (gridFinset s 0 k) :=
  Finset.univ \ interiorGridFinset s r k

private lemma card_boundaryGridFinset {s r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) :
    (boundaryGridFinset s r k).card = k ^ s - (r * (k / r)) ^ s := by
  rw [boundaryGridFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_coe, card_gridFinset (by omega : 0 < k), interiorGridFinset,
    Finset.card_image_of_injective _ (prodToGrid_injective hrk hr), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin, Nat.mul_zero, Nat.add_zero, ← Nat.mul_pow, Nat.mul_comm (k / r) r]

private lemma sum_gridFinset_split {s r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (G : gridFinset s 0 k → ℝ) :
    ∑ c : gridFinset s 0 k, G c =
      (∑ q : Fin s → Fin (k / r), ∑ b : Fin s → Fin r, G (prodToGrid (q, b))) +
        ∑ c ∈ boundaryGridFinset s r k, G c := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (interiorGridFinset s r k)), add_comm]; congr 1
  rw [interiorGridFinset, Finset.sum_image (fun _ _ _ _ h ↦ prodToGrid_injective hrk hr h)]
  exact Fintype.sum_prod_type _

private noncomputable def truncLocal {s : ℕ} (k : ℕ) (g : (Fin s → ℝ) → ℝ) :
    (Fin s → ℝ) → ℝ := fun u ↦ by classical exact if u ∈ localCube s k then g u else 0

private lemma truncLocal_eq_piecewise {s k : ℕ} (g : (Fin s → ℝ) → ℝ) :
    truncLocal k g = by classical exact (localCube s k).piecewise g 0 := by
  classical
  ext u; simp [truncLocal, Set.piecewise]

private lemma truncLocal_of_mem {s k : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hu : u ∈ localCube s k) : truncLocal k g u = g u := by
  classical
  simp [truncLocal, hu]

private lemma ae_memLp_of_continuousOn_localCube {s k : ℕ} (hk : 0 < k) {g : (Fin s → ℝ) → ℝ}
    (hg : ContinuousOn g (localCube s k)) :
    Measurable (truncLocal k g) ∧ (∃ M : ℝ, ∀ u, |truncLocal k g u| ≤ M) ∧
    MemLp (truncLocal k g) 2 (cellUniformMeasure s k) := by
  classical
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  have hm : Measurable (truncLocal k g) := by
    rw [truncLocal_eq_piecewise]
    exact hg.measurable_piecewise continuous_zero.continuousOn (measurableSet_localCube s k)
  have hcomp : IsCompact (localCube s k) := by
    rw [localCube_def, cubeCell_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0 : (0 : Fin s → ℝ) ∈ localCube s k := mem_localCube_iff.mpr fun _ ↦ by
    simp only [Pi.zero_apply]; constructor <;> linarith [show (0 : ℝ) ≤ 1 / (2 * k) by positivity]
  have hbdd := (hcomp.image_of_continuousOn hg.abs).bddAbove
  let M : ℝ := sSup ((fun u ↦ |g u|) '' localCube s k)
  have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (le_csSup hbdd ⟨0, h0, rfl⟩)
  have hbound : ∀ u, |truncLocal k g u| ≤ M := fun u ↦ by
    dsimp only [truncLocal]; split_ifs with hu; exacts [le_csSup hbdd ⟨u, hu, rfl⟩, by simpa]
  exact ⟨hm, ⟨M, hbound⟩, MemLp.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hbound u)⟩

private def estOf (isMain : Bool) {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) : ℝ := if isMain then estMain r k f η else estTilde r k f η

private def barOf (isMain : Bool) {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c u : Fin s → ℝ) : ℝ := if isMain then mainBarCell r k f c u else tildeBarCell r k f c u

private def resOf (isMain : Bool) {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) :
    ℝ := if isMain then mainCellResidual r k f c u else tildeCellResidual r k f c u

private def constOf (isMain : Bool) (s r : ℕ) : ℝ :=
  if isMain then mainConst s r else tildeConst s r

private def asympVarOf (isMain : Bool) {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  if isMain then asympVarMain r f else asympVarTilde r f

private lemma numDerivCube_add {s : ℕ} (r k : ℕ) (f g : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ)
    (α : MultiIndex s) : numDerivCube r k (fun x ↦ f x + g x) c α =
      numDerivCube r k f c α + numDerivCube r k g c α := by
  simp only [numDerivCube_def, mul_add, Finset.sum_add_distrib]

private lemma numDerivCube_smul {s : ℕ} (r k : ℕ) (a : ℝ) (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ)
    (α : MultiIndex s) : numDerivCube r k (fun x ↦ a * f x) c α = a * numDerivCube r k f c α := by
  simp only [numDerivCube_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma estOf_add (isMain : Bool) {s : ℕ} (r k : ℕ) (f g : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) :
    estOf isMain r k (fun x ↦ f x + g x) η = estOf isMain r k f η + estOf isMain r k g η := by
  cases isMain <;> simp only [estOf, Bool.false_eq_true, ↓reduceIte, estTilde_apply,
    estMain_apply, symCell_apply] <;>
  · rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [numDerivCube_add, add_div, add_mul, Finset.sum_add_distrib]; ring

private lemma estOf_const_mul (isMain : Bool) {s : ℕ} (r k : ℕ) (a : ℝ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) :
    estOf isMain r k (fun x ↦ a * f x) η = a * estOf isMain r k f η := by
  cases isMain <;> simp only [estOf, Bool.false_eq_true, ↓reduceIte, estTilde_apply,
    estMain_apply, symCell_apply] <;>
  · rw [mul_left_comm a ((k : ℝ) ^ s)⁻¹]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [numDerivCube_smul, div_eq_mul_inv, mul_assoc]; simp_rw [← Finset.mul_sum]; ring

private lemma estOf_sum (isMain : Bool) {s : ℕ} {ι : Type*} (t : Finset ι) (r k : ℕ)
    (F : ι → (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estOf isMain r k (fun x ↦ ∑ i ∈ t, F i x) η = ∑ i ∈ t, estOf isMain r k (F i) η := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    cases isMain <;> simp [estOf, estMain_apply, estTilde_apply, symCell_apply, numDerivCube_def]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (estOf_add isMain r k (F i) (fun x ↦ ∑ j ∈ t, F j x) η).trans (by rw [ih])

private noncomputable def stencilL1Max (s r : ℕ) (α : MultiIndex s) : ℝ :=
  (gridFinset s 0 r).fold max 0 fun c ↦
    ∑ q : Fin (numDerivNodeCount r α), |(numDerivStencil r r c α q).1|

private lemma stencilL1Max_nonneg (s r : ℕ) (α : MultiIndex s) : 0 ≤ stencilL1Max s r α := by
  rw [stencilL1Max, Finset.le_fold_max]; exact Or.inl le_rfl

private noncomputable def estSupConst (isMain : Bool) (s r : ℕ) : ℝ :=
  let L : Finset ℕ := if isMain then Finset.Icc 1 ((r - 1) / 2) else Finset.Icc 1 (r - 1)
  let m : ℕ := if isMain then 2 else 1
  1 + ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
    (2 * stencilL1Max s r α) / (MultiIndex.factorial α : ℝ)

private lemma estSupConst_nonneg (isMain : Bool) (s r : ℕ) : 0 ≤ estSupConst isMain s r :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun α _ ↦
    div_nonneg (mul_nonneg two_pos.le (stencilL1Max_nonneg s r α))
      (MultiIndex.cast_factorial_pos α).le)

private lemma abs_estOf_le_sup (isMain : Bool) {s r : ℕ} (hr : 2 ≤ r)
    {h : (Fin s → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x ∈ QMC.unitCube s, |h x| ≤ M) :
    ∀ᵐ η ∂stratMeasure s 0 r, |estOf isMain r r h η| ≤ estSupConst isMain s r * M := by
  have hr_pos : 0 < r := by omega
  have hr_one : 1 ≤ r := by omega
  filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hr_pos] with η hη
  have hterm : ∀ (c : gridFinset s 0 r) (α : MultiIndex s), MultiIndex.degree α < r →
      |(numDerivCube r r h c.1 α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD r (α j))| ≤
        ((2 * stencilL1Max s r α) / (MultiIndex.factorial α : ℝ)) * M := fun c α hdeg ↦ by
    have hnum : |numDerivCube r r h c.1 α| ≤ (r : ℝ) ^ α.degree * stencilL1Max s r α * M := by
      rw [numDerivCube_def, abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ q : Fin (numDerivNodeCount r α),
          (numDerivStencil r r c.1 α q).1 * h (numDerivStencil r r c.1 α q).2| ≤
          stencilL1Max s r α * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun q ↦
          |(numDerivStencil r r c.1 α q).1| * M) fun q _ ↦ ?_).trans ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd _ (mem_unitCube_of_mem_gridFinset
            hr_pos (numDerivStencil_snd_mem_gridFinset hr le_rfl c.2 hdeg q))) (abs_nonneg _)
        · rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ hM
          rw [stencilL1Max, Finset.le_fold_max]; exact Or.inr ⟨c.1, c.2, le_rfl⟩
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    have hmom : |MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD r (α j)| ≤
        2 * ((r : ℝ) ^ α.degree)⁻¹ := by
      have h1 : |MultiIndex.monomial (η c) α| ≤ ((r : ℝ) ^ α.degree)⁻¹ :=
        (abs_monomial_le_norm_pow (η c) α).trans (((pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_of_mem_localCube hr_pos (hη c)) _).trans (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (Nat.cast_pos.mpr hr_pos) (by linarith)) _)).trans_eq (inv_pow _ _))
      have h2 : |∏ j : Fin s, momentD r (α j)| ≤ ((r : ℝ) ^ α.degree)⁻¹ := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ momentD_nonneg r _)]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ momentD_nonneg r _) fun j _ ↦
          momentD_le_inv_pow hr_one (α j)).trans_eq ?_
        simp_rw [← inv_pow]; rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def, inv_pow]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_div, abs_of_pos (a := (MultiIndex.factorial α : ℝ))
      (MultiIndex.cast_factorial_pos α)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hnum (MultiIndex.cast_factorial_pos α).le)
      hmom (abs_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (stencilL1Max_nonneg s r α)) hM) (MultiIndex.cast_factorial_pos α).le)).trans_eq ?_
    have hr_ne : (r : ℝ) ^ α.degree ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hr_pos.ne')
    field_simp [hr_ne]
  have hr_s_pos : (0 : ℝ) < (r : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr hr_pos) s
  have havg : ∀ g : gridFinset s 0 r → ℝ, (∀ c, |g c| ≤ estSupConst isMain s r * M) →
      |((r : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 r, g c| ≤ estSupConst isMain s r * M :=
    fun g hg ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr_s_pos)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun c _ ↦ hg c).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, card_gridFinset hr_pos, Nat.mul_zero, Nat.add_zero, nsmul_eq_mul,
          Nat.cast_pow]))) (inv_pos.mpr hr_s_pos).le).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hr_s_pos.ne', one_mul])
  have hsum_deg : ∀ L : Finset ℕ, ∀ m : ℕ, (∀ l ∈ L, m * l < r) → ∀ c : gridFinset s 0 r,
      |∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
        (numDerivCube r r h c.1 α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD r (α j))| ≤
        (∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
          ((2 * stencilL1Max s r α) / (MultiIndex.factorial α : ℝ))) * M := fun L m hL c ↦ by
    simp_rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ hterm c α ?_))
    rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1 ▸ hL l hl
  cases isMain
  · simp only [estOf, Bool.false_eq_true, ↓reduceIte, estTilde_apply]
    refine havg _ fun c ↦ (abs_sub _ _).trans ?_
    have hf_le := hbdd _ (add_mem_unitCube_of_mem_localCube hr_pos c.2 (hη c))
    have hs_le := hsum_deg (Finset.Icc 1 (r - 1)) 1
      (fun l hl ↦ by have := (Finset.mem_Icc.mp hl).2; omega) c
    simp only [one_mul, estSupConst, Bool.false_eq_true, ↓reduceIte] at hs_le ⊢; linarith
  · simp only [estOf, ↓reduceIte, estMain_apply]
    refine havg _ fun c ↦ (abs_sub _ _).trans ?_
    have hsym_le : |symCell h c.1 (η c)| ≤ M := by
      rw [symCell_apply, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
      linarith [hbdd _ (add_mem_unitCube_of_mem_localCube hr_pos c.2 (hη c)),
        hbdd _ (sub_mem_unitCube_of_mem_localCube hr_pos c.2 (hη c)),
        abs_add_le (h (c.1 + η c)) (h (c.1 - η c))]
    have hs_le := hsum_deg (Finset.Icc 1 ((r - 1) / 2)) 2
      (fun l hl ↦ by have := (Finset.mem_Icc.mp hl).2; omega) c
    dsimp only [estSupConst]; simp only [↓reduceIte]; linarith

private lemma momentD_scale {r k i : ℕ} (hr : 0 < r) (hk : 0 < k) :
    momentD k i = ((r : ℝ) / (k : ℝ)) ^ i * momentD r i := by
  rw [momentD_def, momentD_def]; split_ifs
  · rw [div_pow, mul_pow, mul_pow]
    field_simp [(Nat.cast_pos.mpr hr).ne', (Nat.cast_pos.mpr hk).ne']
  · simp

private lemma continuousOn_barOf (isMain : Bool) {s r k : ℕ} (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) : ContinuousOn (barOf isMain r k f c) (localCube s k) := by
  have hpoly : ∀ L : Finset ℕ, ∀ d : ℕ → ℕ, Continuous (fun u : Fin s → ℝ ↦ ∑ l ∈ L,
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (d l),
        (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j))) := fun _ _ ↦
    continuous_sum_finset _ _ fun _ _ ↦ continuous_sum_finset _ _ fun α _ ↦ continuous_const.mul
      ((MultiIndex.contDiff_monomial (𝕜 := ℝ) (n := (0 : ℕ)) α).continuous.sub continuous_const)
  change ContinuousOn (fun u ↦ barOf isMain r k f c u) (localCube s k)
  cases isMain
  · simp only [barOf, Bool.false_eq_true, ↓reduceIte, tildeBarCell_apply]
    exact (hf.comp (continuous_const.add continuous_id).continuousOn fun _ hu ↦
      add_mem_unitCube_of_mem_localCube hk hc hu).sub (hpoly _ id).continuousOn
  · simp only [barOf, ↓reduceIte, mainBarCell_apply, symCell_apply]
    exact (((hf.comp (continuous_const.add continuous_id).continuousOn fun _ hu ↦
      add_mem_unitCube_of_mem_localCube hk hc hu).add (hf.comp (continuous_const.sub
      continuous_id).continuousOn fun _ hu ↦
      sub_mem_unitCube_of_mem_localCube hk hc hu)).div_const 2).sub (hpoly _ (2 * ·)).continuousOn

private lemma barOf_block_transport (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (f : (Fin s → ℝ) → ℝ) (q : Fin s → Fin (k / r)) (b : Fin s → Fin r) (v : Fin s → ℝ) :
    barOf isMain r k f (blockGridPoint r k q b) (((r : ℝ) / (k : ℝ)) • v) =
      barOf isMain r r (f ∘ blockMap r k q) (finToGrid b).1 v := by
  have hr_pos : 0 < r := by omega
  have hk_pos : 0 < k := by omega
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  let c₁ := blockGridPoint r k q b; let c₂ := (finToGrid b).1
  have hc₁_mem : c₁ ∈ gridFinset s 0 k := blockGridPoint_mem_gridFinset q b
  have hc₂_mem : c₂ ∈ gridFinset s 0 r := (finToGrid b).2
  have hmap_add : ∀ w : Fin s → ℝ, blockMap r k q (c₂ + w) = c₁ + ((r : ℝ) / (k : ℝ)) • w := by
    intro w; ext i; have h0 := congrFun (blockMap_gridPoint hr_pos hk_pos q b) i
    dsimp only [c₁, c₂, finToGrid] at h0 ⊢
    simp only [blockMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; rw [← h0]; ring
  have hmap_sub : blockMap r k q (c₂ - v) = c₁ - ((r : ℝ) / (k : ℝ)) • v := by
    simpa [sub_eq_add_neg, smul_neg] using hmap_add (-v)
  have hnum : ∀ (α : MultiIndex s), α.degree < r → numDerivCube r k f c₁ α =
        ((k : ℝ) / (r : ℝ)) ^ α.degree * numDerivCube r r (f ∘ blockMap r k q) c₂ α := by
    intro α hdeg
    have hblk : ∀ i : Fin s, r * ((gridCoordIdx k (c₁ i)).toNat / r) + r ≤ k ∧
        r * ((gridCoordIdx r (c₂ i)).toNat / r) + r ≤ r ∧
        (gridCoordIdx k (c₁ i)).toNat % r = (gridCoordIdx r (c₂ i)).toNat % r := fun i ↦ by
      have hidx₁ := gridCoordIdx_gridPoint hk_pos (fun j ↦ (r : ℤ) * (q j : ℤ) + (b j : ℤ)) i
      have hidx₂ := gridCoordIdx_gridPoint hr_pos (fun j ↦ (b j : ℤ)) i
      have hnat₁ : (gridCoordIdx k (c₁ i)).toNat = r * (q i : ℕ) + (b i : ℕ) := by
        change (gridCoordIdx k (gridPoint k _ i)).toNat = _; rw [hidx₁]; omega
      have hnat₂ : (gridCoordIdx r (c₂ i)).toNat = (b i : ℕ) := by
        change (gridCoordIdx r (gridPoint r _ i)).toNat = _; rw [hidx₂]; omega
      have hle₁ : r * (q i : ℕ) + r ≤ k := calc
        r * (q i : ℕ) + r = r * ((q i : ℕ) + 1) := by ring
        _ ≤ r * (k / r) := Nat.mul_le_mul_left r (q i).2
        _ ≤ k := Nat.mul_div_le k r
      exact ⟨by simp [hnat₁, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (b i).2, hle₁],
        by simp [hnat₂, Nat.div_eq_of_lt (b i).2],
        by simp [hnat₁, hnat₂, Nat.mod_eq_of_lt (b i).2]⟩
    rw [numDerivCube_def, numDerivCube_def, show (k : ℝ) ^ α.degree =
        ((k : ℝ) / (r : ℝ)) ^ α.degree * (r : ℝ) ^ α.degree by rw [div_pow]; field_simp [hr_ne],
      mul_assoc]
    congr 2; refine Finset.sum_congr rfl fun t _ ↦ ?_
    obtain ⟨hw, hpt⟩ := numDerivStencil_block_invariant hr hrk le_rfl hc₁_mem hc₂_mem hdeg hblk t
    have hnode : (numDerivStencil r k c₁ α t).2 =
        blockMap r k q (numDerivStencil r r c₂ α t).2 := by
      ext i; have hi := congrFun hpt i
      have h0 := congrFun (blockMap_gridPoint hr_pos hk_pos q b) i
      dsimp only [c₁, c₂, finToGrid] at hi h0 ⊢
      simp only [blockMap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi h0 ⊢
      field_simp [hk_ne] at hi h0 ⊢; linarith
    rw [hw, hnode, Function.comp_apply]
  have hterm : ∀ (α : MultiIndex s), α.degree < r →
      (numDerivCube r k f c₁ α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial (((r : ℝ) / (k : ℝ)) • v) α - ∏ j : Fin s, momentD k (α j)) =
      (numDerivCube r r (f ∘ blockMap r k q) c₂ α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial v α - ∏ j : Fin s, momentD r (α j)) := fun α hdeg ↦ by
    rw [hnum α hdeg, MultiIndex.monomial_smul]
    have hmom_prod : ∏ j : Fin s, momentD k (α j) =
        ((r : ℝ) / (k : ℝ)) ^ α.degree * ∏ j : Fin s, momentD r (α j) := by
      simp_rw [momentD_scale hr_pos hk_pos]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def]
    have hcancel : ((k : ℝ) / (r : ℝ)) ^ α.degree * ((r : ℝ) / (k : ℝ)) ^ α.degree = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hr_ne, div_self hk_ne, one_pow]
    rw [hmom_prod, ← mul_sub]
    calc (((k : ℝ) / r) ^ α.degree * numDerivCube r r (f ∘ blockMap r k q) c₂ α /
          (MultiIndex.factorial α : ℝ)) * (((r : ℝ) / k) ^ α.degree *
            (MultiIndex.monomial v α - ∏ j : Fin s, momentD r (α j)))
        = (((k : ℝ) / r) ^ α.degree * ((r : ℝ) / k) ^ α.degree) *
            ((numDerivCube r r (f ∘ blockMap r k q) c₂ α / (MultiIndex.factorial α : ℝ)) *
              (MultiIndex.monomial v α - ∏ j : Fin s, momentD r (α j))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hsum_eq : ∀ L : Finset ℕ, ∀ m : ℕ, (∀ l ∈ L, m * l < r) →
      ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
        (numDerivCube r k f c₁ α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial (((r : ℝ) / k) • v) α - ∏ j : Fin s, momentD k (α j)) =
      ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m * l),
        (numDerivCube r r (f ∘ blockMap r k q) c₂ α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial v α - ∏ j : Fin s, momentD r (α j)) := fun L m hL ↦
    Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun α hα ↦ hterm α (by
      rw [MultiIndex.degree_def, (Finset.mem_piAntidiag.mp hα).1]; exact hL l hl)
  cases isMain
  · simp only [barOf, Bool.false_eq_true, ↓reduceIte, tildeBarCell_apply, Function.comp_apply]
    rw [← hmap_add v]; congr 1
    simpa only [one_mul] using
      hsum_eq _ 1 fun l hl ↦ by have := (Finset.mem_Icc.mp hl).2; omega
  · simp only [barOf, ↓reduceIte, mainBarCell_apply, symCell_apply, Function.comp_apply]
    rw [← hmap_add v, ← hmap_sub,
      hsum_eq _ 2 fun l hl ↦ by have := (Finset.mem_Icc.mp hl).2; omega]

private lemma resOf_block_transport (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s))
    (q : Fin s → Fin (k / r)) (b : Fin s → Fin r) (v : Fin s → ℝ) :
    resOf isMain r k f (blockGridPoint r k q b) (((r : ℝ) / (k : ℝ)) • v) =
      resOf isMain r r (f ∘ blockMap r k q) (finToGrid b).1 v := by
  obtain ⟨hr_pos, hk_pos⟩ : 0 < r ∧ 0 < k := ⟨by omega, by omega⟩
  have hmp := measurePreserving_smul_cellUniformMeasure (s := s) hr_pos hk_pos
  have hae_m : AEStronglyMeasurable (barOf isMain r k f (blockGridPoint r k q b))
      (cellUniformMeasure s k) := by
    refine (ae_memLp_of_continuousOn_localCube hk_pos (continuousOn_barOf isMain (r := r) hk_pos
      hf (blockGridPoint_mem_gridFinset q b))).1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with u hu
    exact truncLocal_of_mem hu
  have hint_eq :
      (∫ u, barOf isMain r k f (blockGridPoint r k q b) u ∂cellUniformMeasure s k) =
        ∫ w, barOf isMain r r (f ∘ blockMap r k q) (finToGrid b).1 w ∂cellUniformMeasure s r := by
    have hm := hmp.map_eq; rw [← hm, integral_map hmp.measurable.aemeasurable (hm ▸ hae_m)]
    exact integral_congr_ae (Eventually.of_forall (barOf_block_transport isMain hr hrk f q b))
  have hb1 := barOf_block_transport isMain hr hrk f q b v
  cases isMain <;> simp only [resOf, barOf, Bool.false_eq_true, ↓reduceIte,
    tildeCellResidual_apply, mainCellResidual_apply] at hb1 hint_eq ⊢ <;> rw [hb1, hint_eq]

private lemma variance_estOf_eq_sum (isMain : Bool) {s r k : ℕ} (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) :
    variance (estOf isMain r k f) (stratMeasure s 0 k) =
      ((k : ℝ) ^ s)⁻¹ ^ 2 * ∑ c : gridFinset s 0 k,
        variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k) := by
  have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) hk
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  have hf_int : IntegrableOn f (QMC.unitCube s) := hf.integrableOn_compact isCompact_unitCube
  have hsub : ∀ η : StratSample s 0 k, estOf isMain r k f η - cubeIntegral f =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, resOf isMain r k f c.1 (η c) := fun η ↦ by
    cases isMain <;> [exact estTilde_sub_cubeIntegral_eq_sum hk hf_int η;
      exact estMain_sub_cubeIntegral_eq_sum hk hf_int η]
  have hcont : ∀ c : gridFinset s 0 k, ContinuousOn (resOf isMain r k f c.1) (localCube s k) :=
    fun c ↦ by cases isMain <;> [exact continuousOn_tildeCellResidual hk c.2 hf;
      exact continuousOn_mainCellResidual hk c.2 hf]
  let X (c : gridFinset s 0 k) (η : StratSample s 0 k) : ℝ :=
    truncLocal k (resOf isMain r k f c.1) (η c)
  have hmeas : ∀ c : gridFinset s 0 k, Measurable (truncLocal k (resOf isMain r k f c.1)) :=
    fun c ↦ (ae_memLp_of_continuousOn_localCube hk (hcont c)).1
  have hmem : ∀ c, MemLp (X c) 2 (stratMeasure s 0 k) := fun c ↦ by
    obtain ⟨_, ⟨M, hM⟩, _⟩ := ae_memLp_of_continuousOn_localCube hk (hcont c)
    exact MemLp.of_bound ((hmeas c).comp (measurable_pi_apply c)).aestronglyMeasurable M
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hM (η c))
  have hae : (fun η ↦ estOf isMain r k f η - cubeIntegral f) =ᵐ[stratMeasure s 0 k]
      fun η ↦ ∑ c : gridFinset s 0 k, ((k : ℝ) ^ s)⁻¹ * X c η := by
    filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hk] with η hη
    rw [hsub η, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [X]; rw [truncLocal_of_mem (hη c)]
  let g' : StratSample s 0 k → ℝ := fun η ↦
    (∑ c : gridFinset s 0 k, ((k : ℝ) ^ s)⁻¹ * X c η) + cubeIntegral f
  have hg' : Measurable g' :=
    (Finset.measurable_sum _ fun c _ ↦ ((hmeas c).comp (measurable_pi_apply c)).const_mul _).add
      measurable_const
  have haest : AEMeasurable (estOf isMain r k f) (stratMeasure s 0 k) :=
    hg'.aemeasurable.congr (by filter_upwards [hae] with η hη; dsimp only [g']; linarith)
  rw [← variance_sub_const haest.aestronglyMeasurable (cubeIntegral f), variance_congr hae,
    TauCeti.Probability.variance_weighted_coordinate_sum (fun _ ↦ ((k : ℝ) ^ s)⁻¹) hmem
      (fun _ _ hij ↦ ((iIndepFun_stratSample s 0 k hk).comp (fun c u ↦ truncLocal k
        (resOf isMain r k f c.1) u) hmeas).indepFun hij), ← Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmp := measurePreserving_eval_stratMeasure (s := s) (m := 0) hk c; dsimp only [X]
  rw [← hmp.map_eq, variance_map (hmp.map_eq ▸ (hmeas c).aemeasurable)
    hmp.measurable.aemeasurable]; rfl

private lemma variance_estOf_block_decomp (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) :
    variance (estOf isMain r k f) (stratMeasure s 0 k) =
      ((r : ℝ) / (k : ℝ)) ^ (2 * s) * (∑ q : Fin s → Fin (k / r),
          variance (estOf isMain r r (f ∘ blockMap r k q)) (stratMeasure s 0 r)) +
        ((k : ℝ) ^ s)⁻¹ ^ 2 * ∑ c ∈ boundaryGridFinset s r k,
          variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k) := by
  obtain ⟨hr_pos, hk_pos⟩ : 0 < r ∧ 0 < k := ⟨by omega, by omega⟩
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  rw [variance_estOf_eq_sum isMain hk_pos hf, sum_gridFinset_split hr_pos hrk, mul_add]; congr 1
  have hmp := measurePreserving_smul_cellUniformMeasure (s := s) hr_pos hk_pos
  have hcell : ∀ (q : Fin s → Fin (k / r)) (b : Fin s → Fin r),
      variance (truncLocal k (resOf isMain r k f (prodToGrid (q, b)).1))
          (cellUniformMeasure s k) =
        variance (truncLocal r (resOf isMain r r (f ∘ blockMap r k q) (finToGrid b).1))
          (cellUniformMeasure s r) := fun q b ↦ by
    have hcont : ContinuousOn (resOf isMain r k f (blockGridPoint r k q b)) (localCube s k) := by
      cases isMain
      · exact continuousOn_tildeCellResidual hk_pos (blockGridPoint_mem_gridFinset q b) hf
      · exact continuousOn_mainCellResidual hk_pos (blockGridPoint_mem_gridFinset q b) hf
    have hm := hmp.map_eq
    rw [← hm, variance_map (hm ▸ (ae_memLp_of_continuousOn_localCube hk_pos hcont).1.aemeasurable)
      hmp.measurable.aemeasurable]
    refine variance_congr (Eventually.of_forall fun v ↦ ?_)
    have hmem_iff := smul_mem_localCube_iff hr_pos hk_pos v
    by_cases hv : v ∈ localCube s r
    · rw [Function.comp_apply, truncLocal_of_mem (hmem_iff.mpr hv), truncLocal_of_mem hv]
      exact resOf_block_transport isMain hr hrk hf q b v
    · have hv' : ((r : ℝ) / (k : ℝ)) • v ∉ localCube s k := fun h ↦ hv (hmem_iff.mp h)
      dsimp only [Function.comp_apply, truncLocal]; simp [hv, hv']
  have hq_sum : ∀ q : Fin s → Fin (k / r),
      (∑ b : Fin s → Fin r, variance (truncLocal r (resOf isMain r r (f ∘ blockMap r k q)
        (finToGrid b).1)) (cellUniformMeasure s r)) = ((r : ℝ) ^ s) ^ 2 *
          variance (estOf isMain r r (f ∘ blockMap r k q)) (stratMeasure s 0 r) := fun q ↦ by
    have hfq : ContinuousOn (f ∘ blockMap r k q) (QMC.unitCube s) :=
      hf.comp (continuous_blockMap r k q).continuousOn
        fun _ hy ↦ blockMap_mem_unitCube hk_pos q hy
    rw [variance_estOf_eq_sum isMain hr_pos hfq, ← (finGridEquiv hr_pos).sum_comp]
    change _ = ((r : ℝ) ^ s) ^ 2 * (((r : ℝ) ^ s)⁻¹ ^ 2 * _)
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (pow_ne_zero s hr_ne)), one_mul]; rfl
  simp_rw [hcell, hq_sum, ← Finset.mul_sum]; rw [← mul_assoc]; congr 1
  rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm s 2, pow_mul, pow_mul, mul_comm]
  field_simp [hr_ne, hk_ne]

end BlockTransport

/-! ### Uniform Taylor Remainder and Block Riemann Sum Convergence -/
section TaylorAndRiemannSum

private lemma taylor_block_remainder_bound {s r : ℕ} (hr : 1 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ : ℕ, r ≤ K₁ ∧ ∀ k ≥ K₁, ∀ (q : Fin s → Fin (k / r)) (u : Fin s → ℝ),
      u ∈ QMC.unitCube s →
      |f (blockMap r k q u) -
        ∑ l ∈ Finset.range (r + 1), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
          (((r : ℝ) / (k : ℝ)) ^ l *
            (partialDerivCube α f (blockCenter r k q) / (MultiIndex.factorial α : ℝ))) *
          refMonomial α u| ≤
        ε * taylorFactorialSum s r * ((r : ℝ) / (k : ℝ)) ^ r := by
  have huc : ∀ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      UniformContinuousOn (partialDerivCube α f) (QMC.unitCube s) := fun α hα ↦
    isCompact_unitCube.uniformContinuousOn_of_continuous (continuousOn_partialDerivCube hf
      (by rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1.le))
  have hdelta : ∀ T : Finset (MultiIndex s),
      (∀ α ∈ T, UniformContinuousOn (partialDerivCube α f) (QMC.unitCube s)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ T, ∀ x ∈ QMC.unitCube s, ∀ y ∈ QMC.unitCube s,
        ‖y - x‖ < δ → |partialDerivCube α f y - partialDerivCube α f x| ≤ ε := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, one_pos, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert α T _ ih =>
      intro hT
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih fun β hβ ↦ hT β (Finset.mem_insert_of_mem hβ)
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff.mp
        (hT α (Finset.mem_insert_self α T)) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ x hx y hy hxy ↦ ?_⟩
      rcases Finset.mem_insert.mp hβ with rfl | hβT
      exacts [(h₂ y hy x hx (by simpa [dist_eq_norm] using hxy.trans_le (min_le_right _ _))).le,
        h₁ β hβT x hx y hy (hxy.trans_le (min_le_left _ _))]
  obtain ⟨δ, hδ_pos, hδ⟩ := hdelta _ huc
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((r : ℝ) / δ)
  refine ⟨max r K₁, le_max_left _ _, fun k hk q u hu ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  have hrk_lt : (r : ℝ) / (k : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr
    ((div_lt_iff₀ hδ_pos).mp (hK₁.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hk))
      |>.trans_eq (mul_comm _ _))
  let c := blockCenter r k q; let y := blockMap r k q u
  have hc_mem := blockCenter_mem_unitCube hk_pos q
  have hy_mem := blockMap_mem_unitCube hk_pos q hu
  obtain ⟨τ, hτ, hlag⟩ := taylor_cube hr hf hc_mem hy_mem
  have hsub_eq := blockMap_sub_blockCenter r k q u
  have hnorm_yc : ‖y - c‖ ≤ (r : ℝ) / (k : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    rw [show y - c = ((r : ℝ) / k) • (u - fun _ ↦ (1 : ℝ) / 2) from hsub_eq, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rcases (QMC.unitCube_def s ▸ hu) i (mem_univ i) with ⟨hu0, hu1⟩
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hmon : ∀ l (α : MultiIndex s), α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l →
      MultiIndex.monomial (y - c) α = ((r : ℝ) / (k : ℝ)) ^ l * refMonomial α u :=
    fun l α hα ↦ by
      rw [show y - c = ((r : ℝ) / k) • (u - fun _ ↦ (1 : ℝ) / 2) from hsub_eq,
        MultiIndex.monomial_smul, MultiIndex.degree_def, (Finset.mem_piAntidiag.mp hα).1]; rfl
  have hsum_r : ∑ l ∈ Finset.range (r + 1),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        (((r : ℝ) / (k : ℝ)) ^ l *
          (partialDerivCube α f c / (MultiIndex.factorial α : ℝ))) * refMonomial α u =
      (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        MultiIndex.monomial (y - c) α * (partialDerivCube α f c / (MultiIndex.factorial α : ℝ))) +
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial (y - c) α := by
    rw [Finset.sum_range_succ]; refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun α hα ↦ by rw [hmon l α hα]; ring)
      (Finset.sum_congr rfl fun α hα ↦ by rw [hmon r α hα]; ring)
  rw [show f (blockMap r k q u) = f y from rfl, hsum_r, hlag,
    show ∀ a b d : ℝ, (a + b) - (a + d) = b - d from fun _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun α ↦
      ((MultiIndex.factorial α : ℝ))⁻¹ * (ε * ((r : ℝ) / (k : ℝ)) ^ r)) fun α hα ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, ← taylorFactorialSum_def]; ring))
  have hseg : c + τ • (y - c) ∈ QMC.unitCube s := by
    rw [show c + τ • (y - c) = (1 - τ) • c + τ • y by ext i; simp; ring]
    exact convex_unitCube hc_mem hy_mem (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hnorm_seg : ‖(c + τ • (y - c)) - c‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt (hnorm_yc.trans_lt hrk_lt)
  have hmon_le : |MultiIndex.monomial (y - c) α| ≤ ((r : ℝ) / (k : ℝ)) ^ r := by
    rw [hmon r α hα, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_refMonomial_le_one hu α)
  rw [show (partialDerivCube α f (c + τ • (y - c)) / (MultiIndex.factorial α : ℝ)) *
      MultiIndex.monomial (y - c) α -
      (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial (y - c) α =
      ((MultiIndex.factorial α : ℝ))⁻¹ * ((partialDerivCube α f (c + τ • (y - c)) -
        partialDerivCube α f c) * MultiIndex.monomial (y - c) α) by ring,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (MultiIndex.cast_factorial_pos α).le), abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hδ α hα c hc_mem _ hseg hnorm_seg) hmon_le
    (abs_nonneg _) hε.le) (inv_nonneg.mpr (MultiIndex.cast_factorial_pos α).le)

private lemma tendsto_one_sub_block_ratio {s r : ℕ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ 1 - (((r * (k / r) : ℕ) : ℝ) / (k : ℝ)) ^ s) atTop (𝓝 0) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hlim : Tendsto (fun k : ℕ ↦ ((r * (k / r) : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun k : ℕ ↦ 1 - (r : ℝ) / (k : ℝ)) atTop (𝓝 1) by
          simpa using tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))))
        tendsto_const_nhds (eventually_atTop.mpr ⟨max r 1, fun k hk ↦ ?_⟩)
        (eventually_atTop.mpr ⟨1, fun k hk ↦ (div_le_one (Nat.cast_pos.mpr hk)).mpr
          (by exact_mod_cast Nat.mul_div_le k r)⟩)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 : k ≤ r * (k / r) + r := by
        have := Nat.div_add_mod k r; have := Nat.mod_lt k hr; omega
      have h1' : (k : ℝ) ≤ ((r * (k / r) : ℕ) : ℝ) + r := by exact_mod_cast h1
      rw [show 1 - (r : ℝ) / k = ((k : ℝ) - r) / k by field_simp [hk_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.pow s)

private lemma tendsto_riemannSum_block {s r : ℕ} (hr : 0 < r)
    {ψ : (Fin s → ℝ) → ℝ} (hψ : ContinuousOn ψ (QMC.unitCube s)) :
    Tendsto (fun k : ℕ ↦ ((r : ℝ) / (k : ℝ)) ^ s *
      ∑ q : Fin s → Fin (k / r), ψ (blockCenter r k q))
      atTop (𝓝 (∫ u in QMC.unitCube s, ψ u)) := by
  have hbdd := (isCompact_unitCube.image_of_continuousOn hψ.abs).bddAbove
  let M : ℝ := sSup ((fun u ↦ |ψ u|) '' QMC.unitCube s)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, zero_mem_unitCube, rfl⟩)
  have hψ_bdd : ∀ u ∈ QMC.unitCube s, |ψ u| ≤ M := fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  have hψ_int : IntegrableOn ψ (QMC.unitCube s) := hψ.integrableOn_compact isCompact_unitCube
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_unitCube.uniformContinuousOn_of_continuous hψ) (ε / 2) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((r : ℝ) / δ)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (tendsto_one_sub_block_ratio (s := s) hr)
    (ε / (2 * (M + 1))) (by positivity)
  refine ⟨max r (max K₁ K₂), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hrk_lt : (r : ℝ) / (k : ℝ) < δ := (div_lt_iff₀ hk_real).mpr ((div_lt_iff₀ hδ_pos).mp
    (hK₁.trans_le (by exact_mod_cast (by omega : K₁ ≤ k))) |>.trans_eq (mul_comm _ _))
  let openBlock (q : Fin s → Fin (k / r)) : Set (Fin s → ℝ) := Set.pi Set.univ fun i ↦
    Ioo (((r : ℝ) * (q i : ℝ)) / k) (((r : ℝ) * ((q i : ℝ) + 1)) / k)
  have hmeas_b : ∀ q, MeasurableSet (openBlock q) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hsub_b : ∀ q, openBlock q ⊆ QMC.unitCube s := fun q x hx ↦ by
    rw [QMC.unitCube_def]; intro i _; have hxi := hx i (mem_univ i)
    have hq_le : (r : ℝ) * ((q i : ℕ) : ℝ) + r ≤ k := by
      exact_mod_cast (calc r * (q i : ℕ) + r = r * ((q i : ℕ) + 1) := by ring
        _ ≤ r * (k / r) := Nat.mul_le_mul_left r (q i).2
        _ ≤ k := Nat.mul_div_le k r)
    exact ⟨le_trans (by positivity) hxi.1.le,
      hxi.2.le.trans ((div_le_one hk_real).mpr (by linarith))⟩
  have hdisj_b : ((Finset.univ : Finset (Fin s → Fin (k / r))) : Set _).PairwiseDisjoint
      openBlock := fun q₁ _ q₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
    have h1 := hx₁ i (mem_univ i); have h2 := hx₂ i (mem_univ i)
    have h12 : (q₁ i : ℕ) < (q₂ i : ℕ) + 1 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_left hr_pos).mp
        ((div_lt_div_iff_of_pos_right hk_real).mp (h1.1.trans h2.2))
    have h21 : (q₂ i : ℕ) < (q₁ i : ℕ) + 1 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_left hr_pos).mp
        ((div_lt_div_iff_of_pos_right hk_real).mp (h2.1.trans h1.2))
    omega
  have hvol_b : ∀ q, volume (openBlock q) = ENNReal.ofReal (((r : ℝ) / k) ^ s) := fun q ↦ by
    dsimp only [openBlock]; rw [MeasureTheory.volume_pi_pi]
    simp_rw [Real.volume_Ioo, show ∀ i : Fin s,
        ((r : ℝ) * ((q i : ℝ) + 1)) / k - ((r : ℝ) * (q i : ℝ)) / k = (r : ℝ) / k from
      fun _ ↦ by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  let U : Set (Fin s → ℝ) := ⋃ q ∈ (Finset.univ : Finset (Fin s → Fin (k / r))), openBlock q
  have hmeas_U : MeasurableSet U := Finset.measurableSet_biUnion _ fun q _ ↦ hmeas_b q
  have hU_sub : U ⊆ QMC.unitCube s := iUnion₂_subset fun q _ ↦ hsub_b q
  have hvol_U : volume U = ENNReal.ofReal ((((r * (k / r) : ℕ) : ℝ) / k) ^ s) := by
    rw [measure_biUnion_finset hdisj_b fun q _ ↦ hmeas_b q]
    simp_rw [hvol_b, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; simp_rw [div_pow, mul_pow]; ring
  have hvol_diff : volume (QMC.unitCube s \ U) =
      ENNReal.ofReal (1 - (((r * (k / r) : ℕ) : ℝ) / k) ^ s) := by
    have hvol_cube : volume (QMC.unitCube s) = 1 := by
      rw [QMC.unitCube_def, MeasureTheory.volume_pi_pi]; simp
    rw [measure_sdiff hU_sub hmeas_U.nullMeasurableSet
        (by rw [hvol_U]; exact ENNReal.ofReal_ne_top),
      hvol_cube, hvol_U, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  have hratio_le : (((r * (k / r) : ℕ) : ℝ) / k) ^ s ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hk_real).mpr (by exact_mod_cast Nat.mul_div_le k r))
  have hU_sum : (∫ u in U, ψ u) = ∑ q : Fin s → Fin (k / r), ∫ u in openBlock q, ψ u :=
    MeasureTheory.integral_biUnion_finset _ (fun q _ ↦ hmeas_b q) hdisj_b
      fun q _ ↦ hψ_int.mono_set (hsub_b q)
  have hconst_sum :
      ((r : ℝ) / k) ^ s * ∑ q : Fin s → Fin (k / r), ψ (blockCenter r k q) =
        ∑ q : Fin s → Fin (k / r), ∫ _ in openBlock q, ψ (blockCenter r k q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [setIntegral_const, Measure.real, hvol_b,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have herr_U : |(∫ u in U, ψ u) - ((r : ℝ) / k) ^ s *
      ∑ q : Fin s → Fin (k / r), ψ (blockCenter r k q)| ≤ ε / 2 := by
    rw [hU_sum, hconst_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      ((r : ℝ) / k) ^ s * (ε / 2)) fun q _ ↦ ?_).trans ?_)
    · have hfin : IntegrableOn (fun _ ↦ ψ (blockCenter r k q)) (openBlock q) :=
        integrableOn_const (by rw [hvol_b]; exact ENNReal.ofReal_ne_top)
      have hfin2 : IntegrableOn (fun _ ↦ ε / 2) (openBlock q) :=
        integrableOn_const (by rw [hvol_b]; exact ENNReal.ofReal_ne_top)
      rw [← integral_sub (hψ_int.mono_set (hsub_b q)) hfin]
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
        ((hψ_int.mono_set (hsub_b q)).sub hfin).abs hfin2 (hmeas_b q) fun u hu ↦ ?_).trans_eq
        (by rw [setIntegral_const, Measure.real, hvol_b,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]))
      refine (hδ u (hsub_b q hu) _ (blockCenter_mem_unitCube hk_pos q) ?_).le.trans_eq'
        (by simp [Real.dist_eq])
      rw [dist_eq_norm]; refine (pi_norm_lt_iff hδ_pos).mpr fun i ↦ ?_
      have hui := hu i (mem_univ i)
      simp only [blockCenter, blockMap, Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      have hmid : ((r : ℝ) * (q i : ℝ) + (r : ℝ) * ((1 : ℝ) / 2)) / k =
          ((r : ℝ) * (q i : ℝ)) / k + (r : ℝ) / (2 * k) := by ring
      have hrk_pos : (0 : ℝ) < (r : ℝ) / k := div_pos hr_pos hk_real
      rw [hmid]; constructor <;>
        linarith [hui.1, hui.2, hrk_lt, hrk_pos, show (r : ℝ) / (2 * k) = (r : ℝ) / k / 2 by ring,
          show ((r : ℝ) * ((q i : ℝ) + 1)) / k = ((r : ℝ) * (q i : ℝ)) / k + (r : ℝ) / k by ring]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]; simp_rw [Fintype.card_fin]
      rw [nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
      have hcard_le : ((k / r : ℕ) : ℝ) ^ s * ((r : ℝ) / k) ^ s ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (by positivity)
          (by rw [mul_div_assoc', div_le_one hk_real]; exact_mod_cast Nat.div_mul_le_self k r)
      exact mul_le_of_le_one_left (by positivity) hcard_le
  have herr_diff : |∫ u in QMC.unitCube s \ U, ψ u| < ε / 2 := by
    have hle := abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (hψ_int.mono_set sdiff_subset).abs (integrableOn_const (by rw [hvol_diff]; exact
      ENNReal.ofReal_ne_top)) (isCompact_unitCube.measurableSet.diff hmeas_U)
      fun u hu ↦ hψ_bdd u hu.1)
    rw [setIntegral_const, Measure.real, hvol_diff,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hratio_le), smul_eq_mul] at hle
    have hk2 := hK₂ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hratio_le)] at hk2
    have hlt1 := mul_lt_mul' hk2.le (by linarith : M < M + 1) (by positivity) (by positivity)
    have hne : M + 1 ≠ 0 := by linarith
    have h_eq : (ε / (2 * (M + 1))) * (M + 1) = ε / 2 := by field_simp [hne]
    linarith
  have hsplit_int : (∫ u in QMC.unitCube s, ψ u) =
      (∫ u in U, ψ u) + ∫ u in QMC.unitCube s \ U, ψ u := by
    rw [← setIntegral_union disjoint_sdiff_self_right
      (isCompact_unitCube.measurableSet.diff hmeas_U)
      (hψ_int.mono_set hU_sub) (hψ_int.mono_set sdiff_subset), union_sdiff_cancel hU_sub]
  rw [Real.dist_eq, abs_sub_comm, hsplit_int, add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [herr_U, herr_diff])

end TaylorAndRiemannSum

/-! ### Main Convergence Theorem (`lemma:var`, `paper.tex:1096-1114`) -/
section LemmaVar

private def blockQ {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (q : Fin s → Fin (k / r))
    (u : Fin s → ℝ) : ℝ :=
  ((r : ℝ) / (k : ℝ)) ^ r *
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      (partialDerivCube α f (blockCenter r k q) / (MultiIndex.factorial α : ℝ)) * refMonomial α u

private def blockRem {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (q : Fin s → Fin (k / r))
    (u : Fin s → ℝ) : ℝ :=
  f (blockMap r k q u) -
    ∑ l ∈ Finset.range (r + 1), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
      (((r : ℝ) / (k : ℝ)) ^ l *
        (partialDerivCube α f (blockCenter r k q) / (MultiIndex.factorial α : ℝ))) *
        refMonomial α u

private lemma continuousOn_blockQ {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (q : Fin s → Fin (k / r)) : ContinuousOn (blockQ r k f q) (QMC.unitCube s) :=
  continuousOn_const.mul (continuous_sum_finset _ _ fun α _ ↦
    continuous_const.mul (continuous_refMonomial α)).continuousOn

private lemma continuousOn_blockRem {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (QMC.unitCube s)) (q : Fin s → Fin (k / r)) :
    ContinuousOn (blockRem r k f q) (QMC.unitCube s) :=
  (hf.comp (continuous_blockMap r k q).continuousOn
    fun _ hy ↦ blockMap_mem_unitCube hk q hy).sub
    (continuous_sum_finset _ _ fun _ _ ↦ continuous_sum_finset _ _ fun α _ ↦
      continuous_const.mul (continuous_refMonomial α)).continuousOn

private lemma abs_covariance_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hX_bdd : ∀ᵐ x ∂μ, |X x| ≤ M₁) (hY_bdd : ∀ᵐ x ∂μ, |Y x| ≤ M₂) :
    |covariance X Y μ| ≤ 2 * M₁ * M₂ := by
  have hint : ∀ (Z : Ω → ℝ) (B : ℝ), (∀ᵐ x ∂μ, |Z x| ≤ B) → |∫ x, Z x ∂μ| ≤ B :=
    fun Z B hZ ↦ abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const B) hZ).trans_eq (by simp))
  have hxy_bdd : ∀ᵐ x ∂μ, |(X * Y) x| ≤ M₁ * M₂ := by
    filter_upwards [hX_bdd, hY_bdd] with x hx hy
    rw [Pi.mul_apply, abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hM₁
  rw [covariance_eq_sub hX hY]
  have hmul : |(∫ x, X x ∂μ) * (∫ x, Y x ∂μ)| ≤ M₁ * M₂ := by
    rw [abs_mul]; exact mul_le_mul (hint X M₁ hX_bdd) (hint Y M₂ hY_bdd) (abs_nonneg _) hM₁
  linarith [abs_sub (∫ x, (X * Y) x ∂μ) ((∫ x, X x ∂μ) * (∫ x, Y x ∂μ)), hint (X * Y) _ hxy_bdd]

private lemma memLp_estOf_of_continuousOn (isMain : Bool) {s r : ℕ} (hr : 2 ≤ r)
    {h : (Fin s → ℝ) → ℝ} (hh : ContinuousOn h (QMC.unitCube s)) :
    MemLp (estOf isMain r r h) 2 (stratMeasure s 0 r) := by
  have hr_pos : 0 < r := by omega
  have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) hr_pos
  have hbdd := (isCompact_unitCube.image_of_continuousOn hh.abs).bddAbove
  let M : ℝ := sSup ((fun u ↦ |h u|) '' QMC.unitCube s)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, zero_mem_unitCube, rfl⟩)
  have h_ae := abs_estOf_le_sup isMain hr hM fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  have hm : ∀ c ∈ gridFinset s 0 r, Measurable (truncLocal r (resOf isMain r r h c)) :=
    fun c hc ↦ (ae_memLp_of_continuousOn_localCube hr_pos (by
      cases isMain
      · exact continuousOn_tildeCellResidual hr_pos hc hh
      · exact continuousOn_mainCellResidual hr_pos hc hh)).1
  let g' : StratSample s 0 r → ℝ := fun η ↦ cubeIntegral h +
    ((r : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 r, truncLocal r (resOf isMain r r h c.1) (η c)
  have hg'_m : Measurable g' := measurable_const.add
    ((Finset.measurable_sum _ fun c _ ↦ (hm c.1 c.2).comp (measurable_pi_apply c)).const_mul _)
  have h_meas : AEMeasurable (estOf isMain r r h) (stratMeasure s 0 r) := by
    refine hg'_m.aemeasurable.congr ?_
    filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hr_pos] with η hη
    have hsub : estOf isMain r r h η - cubeIntegral h =
        ((r : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 r, resOf isMain r r h c.1 (η c) := by
      cases isMain <;> [exact estTilde_sub_cubeIntegral_eq_sum hr_pos
        (hh.integrableOn_compact isCompact_unitCube) η; exact estMain_sub_cubeIntegral_eq_sum
        hr_pos (hh.integrableOn_compact isCompact_unitCube) η]
    dsimp only [g']; rw [Finset.sum_congr rfl fun c _ ↦ truncLocal_of_mem (hη c), ← hsub]; ring
  exact MemLp.of_bound h_meas.aestronglyMeasurable (estSupConst isMain s r * M)
    (by filter_upwards [h_ae] with η hη; rw [Real.norm_eq_abs]; exact hη)

private lemma variance_block_split (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) (q : Fin s → Fin (k / r)) :
    variance (estOf isMain r r (f ∘ blockMap r k q)) (stratMeasure s 0 r) =
      ((r : ℝ) / (k : ℝ)) ^ (2 * r) *
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          ∑ α' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
            (covariance (estOf isMain r r (refMonomial α)) (estOf isMain r r (refMonomial α'))
                (stratMeasure s 0 r) /
              ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
              (partialDerivCube α f (blockCenter r k q) *
                partialDerivCube α' f (blockCenter r k q)) +
      2 * covariance (estOf isMain r r (blockQ r k f q)) (estOf isMain r r (blockRem r k f q))
          (stratMeasure s 0 r) +
        variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r) := by
  have hr_one : 1 ≤ r := by omega
  have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) (by omega : 0 < r)
  let P_q : (Fin s → ℝ) → ℝ := fun u ↦ ∑ l ∈ Finset.range r,
    ∑ β ∈ Finset.piAntidiag Finset.univ l, (((r : ℝ) / (k : ℝ)) ^ l *
      (partialDerivCube β f (blockCenter r k q) / (MultiIndex.factorial β : ℝ))) * refMonomial β u
  have hest_eq : estOf isMain r r (f ∘ blockMap r k q) = estOf isMain r r P_q +
      (estOf isMain r r (blockQ r k f q) + estOf isMain r r (blockRem r k f q)) := by
    have hd : f ∘ blockMap r k q = fun u ↦ P_q u + (blockQ r k f q u + blockRem r k f q u) :=
      funext fun u ↦ by
        dsimp [P_q, blockQ, blockRem]; rw [Finset.sum_range_succ, Finset.mul_sum]; ring
    ext η; rw [hd, Pi.add_apply, Pi.add_apply, estOf_add, estOf_add]
  let C_P : ℝ := ∑ l ∈ Finset.range r, ∑ β ∈ Finset.piAntidiag Finset.univ l,
    (((r : ℝ) / (k : ℝ)) ^ l * (partialDerivCube β f (blockCenter r k q) /
      (MultiIndex.factorial β : ℝ))) * cubeIntegral (refMonomial β)
  have hP_ae : ∀ᵐ η ∂stratMeasure s 0 r, estOf isMain r r P_q η = C_P := by
    have hall : ∀ᵐ η ∂stratMeasure s 0 r, ∀ l ∈ Finset.range r,
        ∀ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
          estOf isMain r r (refMonomial β) η = cubeIntegral (refMonomial β) :=
      (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun l hl ↦
        (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun β hβ ↦ by
          have hdeg : MultiIndex.degree β < r := by
            rw [MultiIndex.degree_def]
            exact (Finset.mem_piAntidiag.mp hβ).1 ▸ Finset.mem_range.mp hl
          cases isMain <;> [exact ae_estTilde_eq_cubeIntegral_of_crNorm_eq_zero hr_one (by omega)
            (contDiff_refMonomial β).contDiffOn (crNorm_refMonomial_eq_zero hdeg);
            exact ae_estMain_eq_cubeIntegral_of_crNorm_eq_zero hr_one (by omega)
            (contDiff_refMonomial β).contDiffOn (crNorm_refMonomial_eq_zero hdeg)]
    filter_upwards [hall] with η hη
    dsimp only [P_q, C_P]; rw [estOf_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [estOf_sum]; exact Finset.sum_congr rfl fun β hβ ↦ by rw [estOf_const_mul, hη l hl β hβ]
  have hQ_mem := memLp_estOf_of_continuousOn isMain hr (continuousOn_blockQ r k f q)
  have hr_mem := memLp_estOf_of_continuousOn isMain hr (continuousOn_blockRem hk hf q)
  have hest_ae : estOf isMain r r (f ∘ blockMap r k q) =ᵐ[stratMeasure s 0 r] fun η ↦
      C_P + (estOf isMain r r (blockQ r k f q) + estOf isMain r r (blockRem r k f q)) η := by
    filter_upwards [hP_ae] with η hη; simp only [hest_eq, Pi.add_apply, hη]
  rw [variance_congr hest_ae, variance_const_add (hQ_mem.add hr_mem).aestronglyMeasurable,
    variance_add hQ_mem hr_mem]
  have hQ_fun : estOf isMain r r (blockQ r k f q) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r, fun η ↦
        (((r : ℝ) / k) ^ r * (partialDerivCube α f (blockCenter r k q) /
          (MultiIndex.factorial α : ℝ))) * estOf isMain r r (refMonomial α) η := by
    ext η; rw [show blockQ r k f q = fun u ↦ ((r : ℝ) / k) ^ r *
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (partialDerivCube α f (blockCenter r k q) / (MultiIndex.factorial α : ℝ)) *
            refMonomial α u from rfl, estOf_const_mul, estOf_sum, Finset.mul_sum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [estOf_const_mul]; ring
  rw [hQ_fun, variance_sum' fun α _ ↦
    (memLp_estOf_of_continuousOn isMain hr (continuous_refMonomial α).continuousOn).const_mul _]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [Finset.mul_sum]; refine congrArg (· + _ + _) (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [show (2 * r : ℕ) = r + r by omega, pow_add]; ring

private lemma rem_sum_bound (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hrem_sup : ∀ (q : Fin s → Fin (k / r)) (u : Fin s → ℝ), u ∈ QMC.unitCube s →
      |blockRem r k f q u| ≤ δ₀ * taylorFactorialSum s r * ((r : ℝ) / (k : ℝ)) ^ r) :
    let Ck := estSupConst isMain s r; let C_A := Ck * taylorFactorialSum s r * crNorm r f
    |(k : ℝ) ^ (s + 2 * r) * ((r : ℝ) / (k : ℝ)) ^ (2 * s) * ∑ q : Fin s → Fin (k / r),
      (2 * covariance (estOf isMain r r (blockQ r k f q)) (estOf isMain r r (blockRem r k f q))
          (stratMeasure s 0 r) +
        variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r))| ≤
      (r : ℝ) ^ (s + 2 * r) * (4 * C_A * (Ck * δ₀ * taylorFactorialSum s r) +
        (Ck * δ₀ * taylorFactorialSum s r) ^ 2) := by
  have hr_pos : 0 < r := by omega
  have hk_pos : 0 < k := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) hr_pos
  let Ck := estSupConst isMain s r; have hCk := estSupConst_nonneg isMain s r
  have hT_nn := taylorFactorialSum_nonneg s r; have hN_nn := crNorm_nonneg r f
  let C_A := Ck * taylorFactorialSum s r * crNorm r f
  have hQ_nn : 0 ≤ taylorFactorialSum s r * crNorm r f * ((r : ℝ) / k) ^ r := by positivity
  have hr_nn : 0 ≤ δ₀ * taylorFactorialSum s r * ((r : ℝ) / k) ^ r := by positivity
  have hq : ∀ q : Fin s → Fin (k / r),
      |2 * covariance (estOf isMain r r (blockQ r k f q)) (estOf isMain r r (blockRem r k f q))
          (stratMeasure s 0 r) +
        variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r)| ≤
      (4 * C_A * (Ck * δ₀ * taylorFactorialSum s r) +
        (Ck * δ₀ * taylorFactorialSum s r) ^ 2) * ((r : ℝ) / k) ^ (2 * r) := fun q ↦ by
    have hQ_mem := memLp_estOf_of_continuousOn isMain hr (continuousOn_blockQ r k f q)
    have hr_mem := memLp_estOf_of_continuousOn isMain hr
      (continuousOn_blockRem hk_pos hf.continuousOn q)
    have hQ_sup : ∀ u ∈ QMC.unitCube s,
        |blockQ r k f q u| ≤ taylorFactorialSum s r * crNorm r f * ((r : ℝ) / k) ^ r :=
      fun u hu ↦ by
        dsimp only [blockQ]; rw [abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (g := fun α ↦ crNorm r f / (MultiIndex.factorial α : ℝ))
            fun α hα ↦ ?_)) (by positivity)).trans_eq
          (by simp_rw [div_eq_mul_inv, ← Finset.mul_sum, ← taylorFactorialSum_def]; ring)
        rw [abs_mul, abs_div, abs_of_pos (a := (MultiIndex.factorial α : ℝ))
          (MultiIndex.cast_factorial_pos α)]
        exact (mul_le_mul (div_le_div_of_nonneg_right (abs_partialDerivCube_le_crNorm hf
          (by rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1)
          (blockCenter_mem_unitCube hk_pos q)) (MultiIndex.cast_factorial_pos α).le)
          (abs_refMonomial_le_one hu α) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hQ_ae := abs_estOf_le_sup isMain hr hQ_nn hQ_sup
    have hr_ae := abs_estOf_le_sup isMain hr hr_nn (hrem_sup q)
    have hcov : |covariance (estOf isMain r r (blockQ r k f q))
        (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r)| ≤
        2 * (C_A * ((r : ℝ) / k) ^ r) * (Ck * δ₀ * taylorFactorialSum s r * ((r : ℝ) / k) ^ r) :=
      by simpa [C_A, Ck, mul_assoc] using
        abs_covariance_le_two_mul hQ_mem hr_mem (mul_nonneg hCk hQ_nn) hQ_ae hr_ae
    have hvar_r : variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r) ≤
        (Ck * δ₀ * taylorFactorialSum s r * ((r : ℝ) / k) ^ r) ^ 2 :=
      (variance_le_expectation_sq hr_mem.aestronglyMeasurable).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const ((Ck * δ₀ * taylorFactorialSum s r * ((r : ℝ) / k) ^ r) ^ 2))
          (by filter_upwards [hr_ae] with η hη; rw [Pi.pow_apply, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Ck, mul_assoc] using hη) 2)).trans_eq (by simp))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (variance_nonneg _ _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hcov two_pos.le) hvar_r).trans_eq ?_
    dsimp only [C_A, Ck]; rw [show (2 * r : ℕ) = r + r by omega, pow_add]; ring
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le : |∑ q : Fin s → Fin (k / r), (2 * covariance (estOf isMain r r (blockQ r k f q))
        (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r) +
        variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r))| ≤
      ((k / r : ℕ) : ℝ) ^ s * ((4 * C_A * (Ck * δ₀ * taylorFactorialSum s r) +
        (Ck * δ₀ * taylorFactorialSum s r) ^ 2) * ((r : ℝ) / k) ^ (2 * r)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ ↦ hq q).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]; simp_rw [Fintype.card_fin]
      rw [nsmul_eq_mul, Nat.cast_pow]))
  have hcard : ((k / r : ℕ) : ℝ) ^ s ≤ ((k : ℝ) / r) ^ s := pow_le_pow_left₀
    (Nat.cast_nonneg _) (by rw [le_div_iff₀ hr_real]; exact_mod_cast Nat.div_mul_le_self k r) s
  have hpow_k : (k : ℝ) ^ (s + 2 * r) * ((r : ℝ) / k) ^ (2 * s) *
      (((k : ℝ) / r) ^ s * ((r : ℝ) / k) ^ (2 * r)) = (r : ℝ) ^ (s + 2 * r) := by
    rw [div_pow, div_pow, div_pow, pow_add (k : ℝ) s (2 * r), pow_add (r : ℝ) s (2 * r),
      show 2 * s = s + s by omega, pow_add (r : ℝ) s s, pow_add (k : ℝ) s s]
    field_simp [hk_real.ne', hr_real.ne']
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
      (by positivity)).trans_eq (by rw [← mul_assoc]; rw [← hpow_k]; ring))

private lemma boundary_var_bound (isMain : Bool) {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    (k : ℝ) ^ (s + 2 * r) * (((k : ℝ) ^ s)⁻¹ ^ 2 * ∑ c ∈ boundaryGridFinset s r k,
        variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k)) ≤
      (constOf isMain s r * crNorm r f) ^ 2 * (1 - (((r * (k / r) : ℕ) : ℝ) / (k : ℝ)) ^ s) := by
  have hr_pos : 0 < r := by omega
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  let C_B := constOf isMain s r * crNorm r f
  have hcell_b : ∀ c ∈ boundaryGridFinset s r k,
      variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k) ≤
        (C_B * ((k : ℝ) ^ r)⁻¹) ^ 2 := fun c _ ↦ by
    have := isProbabilityMeasure_cellUniformMeasure (s := s) hk_pos
    have hcont : ContinuousOn (resOf isMain r k f c.1) (localCube s k) := by
      cases isMain <;> [exact continuousOn_tildeCellResidual hk_pos c.2 hf.continuousOn;
        exact continuousOn_mainCellResidual hk_pos c.2 hf.continuousOn]
    refine (variance_le_expectation_sq (ae_memLp_of_continuousOn_localCube hk_pos
      hcont).1.aestronglyMeasurable).trans ((integral_mono_of_nonneg (Eventually.of_forall
      fun _ ↦ sq_nonneg _) (integrable_const ((C_B * ((k : ℝ) ^ r)⁻¹) ^ 2)) ?_).trans_eq
      (by simp))
    filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with u hu
    rw [Pi.pow_apply, ← sq_abs, truncLocal_of_mem hu]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    cases isMain
    · exact (abs_tildeCellResidual_le hr hrk hf c.2 hu).trans_eq (by simp [C_B, constOf])
    · exact (abs_mainCellResidual_le hr hrk hf c.2 hu).trans_eq (by simp [C_B, constOf])
  have hsum_b := (Finset.sum_le_sum hcell_b).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, card_boundaryGridFinset hr_pos hrk])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_b (by positivity))
    (by positivity)).trans_eq ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.mul_div_le k r) s), Nat.cast_pow, Nat.cast_pow,
    div_pow]; field_simp [hk_ne]; ring

private lemma var_main_sum_split (isMain : Bool) {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (QMC.unitCube s)) :
    let Sr := Finset.piAntidiag (Finset.univ : Finset (Fin s)) r
    (k : ℝ) ^ (s + 2 * r) * variance (estOf isMain r k f) (stratMeasure s 0 k) -
      asympVarOf isMain r f =
      (((r : ℝ) ^ (2 * r + s) * ∑ α ∈ Sr, ∑ α' ∈ Sr,
        (covariance (estOf isMain r r (refMonomial α)) (estOf isMain r r (refMonomial α'))
            (stratMeasure s 0 r) /
          ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
          (((r : ℝ) / (k : ℝ)) ^ s * ∑ q : Fin s → Fin (k / r),
            partialDerivCube α f (blockCenter r k q) *
              partialDerivCube α' f (blockCenter r k q))) - asympVarOf isMain r f) +
      (k : ℝ) ^ (s + 2 * r) * ((r : ℝ) / (k : ℝ)) ^ (2 * s) * ∑ q : Fin s → Fin (k / r),
        (2 * covariance (estOf isMain r r (blockQ r k f q)) (estOf isMain r r (blockRem r k f q))
            (stratMeasure s 0 r) +
          variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r)) +
      (k : ℝ) ^ (s + 2 * r) * (((k : ℝ) ^ s)⁻¹ ^ 2 *
        ∑ c ∈ boundaryGridFinset s r k,
          variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k)) := by
  have hr_pos : 0 < r := by omega
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
  let Sr := Finset.piAntidiag (Finset.univ : Finset (Fin s)) r
  rw [variance_estOf_block_decomp isMain hr hrk hf, mul_add]
  simp_rw [variance_block_split isMain hr hk_pos hf, add_assoc, Finset.sum_add_distrib, mul_add]
  have hfactor : (k : ℝ) ^ (s + 2 * r) * ((r : ℝ) / k) ^ (2 * s) * ((r : ℝ) / k) ^ (2 * r) =
      (r : ℝ) ^ (2 * r + s) * ((r : ℝ) / k) ^ s := by
    rw [div_pow, div_pow, div_pow, pow_add (k : ℝ) s (2 * r), pow_add (r : ℝ) (2 * r) s,
      show 2 * s = s + s by omega, pow_add (r : ℝ) s s, pow_add (k : ℝ) s s]
    field_simp [hk_ne, hr_ne]
  let A (α α' : MultiIndex s) : ℝ :=
    covariance (estOf isMain r r (refMonomial α)) (estOf isMain r r (refMonomial α'))
        (stratMeasure s 0 r) / ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))
  let B (q : Fin s → Fin (k / r)) (α α' : MultiIndex s) : ℝ :=
    partialDerivCube α f (blockCenter r k q) * partialDerivCube α' f (blockCenter r k q)
  have hsum_swap : (k : ℝ) ^ (s + 2 * r) * (((r : ℝ) / k) ^ (2 * s) *
      ∑ q : Fin s → Fin (k / r), (((r : ℝ) / k) ^ (2 * r) *
        ∑ α ∈ Sr, ∑ α' ∈ Sr, A α α' * B q α α')) =
      (r : ℝ) ^ (2 * r + s) * ∑ α ∈ Sr, ∑ α' ∈ Sr,
        A α α' * (((r : ℝ) / k) ^ s * ∑ q : Fin s → Fin (k / r), B q α α') := by
    rw [← mul_assoc, Finset.mul_sum]; simp_rw [← mul_assoc, hfactor, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [A, B] at hsum_swap; linarith

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (t : Finset ι)
    (f : ι → α → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, L i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lemma_var_gen (isMain : Bool) {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) *
      variance (estOf isMain r k f) (stratMeasure s 0 k)) atTop (𝓝 (asympVarOf isMain r f)) := by
  have hr_one : 1 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hasymp : asympVarOf isMain r f = 0 := by
      cases isMain <;> [exact asympVarTilde_eq_zero_of_dim_zero hr_one f;
        exact asympVarMain_eq_zero_of_dim_zero hr_one f]
    refine hasymp ▸ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have := isProbabilityMeasure_stratMeasure (s := 0) (m := 0) hk
    let f0 : StratSample 0 0 k → ℝ := 0
    have hconst : estOf isMain r k f = fun x ↦ estOf isMain r k f (fun _ _ ↦ 0) + f0 x :=
      funext fun x ↦ by simpa [f0] using congrArg (estOf isMain r k f) (Subsingleton.elim x _)
    dsimp only; symm
    rw [hconst, variance_const_add aestronglyMeasurable_zero, variance_zero, mul_zero]
  · have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) hr_pos
    let Sr := Finset.piAntidiag (Finset.univ : Finset (Fin s)) r
    let Ck := estSupConst isMain s r; have hCk := estSupConst_nonneg isMain s r
    have hT_nn := taylorFactorialSum_nonneg s r; have hN_nn := crNorm_nonneg r f
    let C_A := Ck * taylorFactorialSum s r * crNorm r f
    have hC_A : 0 ≤ C_A := by positivity
    let C_B := constOf isMain s r * crNorm r f
    have hmain_lim : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ (2 * r + s) * ∑ α ∈ Sr, ∑ α' ∈ Sr,
        (covariance (estOf isMain r r (refMonomial α)) (estOf isMain r r (refMonomial α'))
            (stratMeasure s 0 r) /
          ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
          (((r : ℝ) / k) ^ s * ∑ q : Fin s → Fin (k / r),
            partialDerivCube α f (blockCenter r k q) *
              partialDerivCube α' f (blockCenter r k q))) atTop (𝓝 (asympVarOf isMain r f)) := by
      have h_eq : asympVarOf isMain r f = (r : ℝ) ^ (2 * r + s) * ∑ α ∈ Sr, ∑ α' ∈ Sr,
          (covariance (estOf isMain r r (refMonomial α)) (estOf isMain r r (refMonomial α'))
              (stratMeasure s 0 r) /
            ((MultiIndex.factorial α : ℝ) * (MultiIndex.factorial α' : ℝ))) *
            ∫ u in QMC.unitCube s, partialDerivCube α f u * partialDerivCube α' f u := by
        cases isMain <;> simp only [asympVarOf, ↓reduceIte, Bool.false_eq_true]
        exacts [asympVarTilde_def r f, asympVarMain_def r f]
      rw [h_eq]; refine tendsto_const_nhds.mul (tendsto_sum_finset Sr _ _ fun α hα ↦
        tendsto_sum_finset Sr _ _ fun α' hα' ↦ tendsto_const_nhds.mul ?_)
      have hd1 : MultiIndex.degree α ≤ r := by
        rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα).1.le
      have hd2 : MultiIndex.degree α' ≤ r := by
        rw [MultiIndex.degree_def]; exact (Finset.mem_piAntidiag.mp hα').1.le
      exact tendsto_riemannSum_block hr_pos
        ((continuousOn_partialDerivCube hf hd1).mul (continuousOn_partialDerivCube hf hd2))
    rw [Metric.tendsto_atTop] at hmain_lim ⊢; intro ε hε
    obtain ⟨K_m, hK_m⟩ := hmain_lim (ε / 4) (by positivity)
    let K_const : ℝ := (r : ℝ) ^ (s + 2 * r) * Ck ^ 2 * taylorFactorialSum s r ^ 2 +
      4 * (r : ℝ) ^ (s + 2 * r) * C_A * Ck * taylorFactorialSum s r + 1
    have hK_const : 0 < K_const := by dsimp only [K_const]; positivity
    let δ₀ : ℝ := min 1 (ε / (4 * K_const))
    have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
    obtain ⟨K_t, _, hrem⟩ := taylor_block_remainder_bound hr_one hf hδ₀_pos
    have hδ₀_sq : δ₀ ^ 2 ≤ δ₀ := by have : δ₀ ≤ 1 := min_le_left _ _; nlinarith
    obtain ⟨K_b, hK_b⟩ := Metric.tendsto_atTop.mp (tendsto_one_sub_block_ratio (s := s) hr_pos)
      (ε / (4 * (C_B ^ 2 + 1))) (by positivity)
    refine ⟨max r (max K_m (max K_t K_b)), fun k hk ↦ ?_⟩
    have hrk : r ≤ k := le_trans (le_max_left _ _) hk
    have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hrpow : (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) = (k : ℝ) ^ (s + 2 * r) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hrpow, Real.dist_eq, var_main_sum_split isMain hr hrk hf.continuousOn]
    have h1 := hK_m k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    rw [Real.dist_eq] at h1
    have h2 : |(k : ℝ) ^ (s + 2 * r) * ((r : ℝ) / k) ^ (2 * s) * ∑ q : Fin s → Fin (k / r),
        (2 * covariance (estOf isMain r r (blockQ r k f q)) (estOf isMain r r (blockRem r k f q))
            (stratMeasure s 0 r) +
          variance (estOf isMain r r (blockRem r k f q)) (stratMeasure s 0 r))| ≤ ε / 4 := by
      have hrb := rem_sum_bound isMain hr hrk hf hδ₀_pos.le (hrem k (by omega))
      have hstep2 : (r : ℝ) ^ (s + 2 * r) * (4 * C_A * (Ck * δ₀ * taylorFactorialSum s r) +
          (Ck * δ₀ * taylorFactorialSum s r) ^ 2) ≤ K_const * δ₀ := by
        have hsq := mul_le_mul_of_nonneg_left hδ₀_sq
          (show 0 ≤ (r : ℝ) ^ (s + 2 * r) * Ck ^ 2 * taylorFactorialSum s r ^ 2 by positivity)
        dsimp only [K_const]; nlinarith
      exact hrb.trans (hstep2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
        hK_const.le).trans_eq (by field_simp [hK_const.ne'])))
    have h3 : |(k : ℝ) ^ (s + 2 * r) * (((k : ℝ) ^ s)⁻¹ ^ 2 *
        ∑ c ∈ boundaryGridFinset s r k,
          variance (truncLocal k (resOf isMain r k f c.1)) (cellUniformMeasure s k))| <
        ε / 4 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)))]
      have hsub_nn : 0 ≤ 1 - (((r * (k / r) : ℕ) : ℝ) / k) ^ s := sub_nonneg.mpr
        (pow_le_one₀ (by positivity) ((div_le_one hk_real).mpr
          (by exact_mod_cast Nat.mul_div_le k r)))
      have hkb := hK_b k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsub_nn] at hkb
      have hne : C_B ^ 2 + 1 ≠ 0 := by positivity
      exact (boundary_var_bound isMain hr_one hrk hf).trans_lt ((mul_lt_mul'
        (by linarith : C_B ^ 2 ≤ C_B ^ 2 + 1) hkb hsub_nn (by positivity)).trans_eq
        (by field_simp [hne]))
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
      (abs_add_le (a + b) c).trans (by linarith [abs_add_le a b])
    have hsum3 : (ε / 4 + ε / 4) + ε / 4 ≤ ε := by linarith
    exact (htri _ _ _).trans_lt ((add_lt_add (add_lt_add_of_lt_of_le h1 h2) h3).trans_le hsum3)

/-- **Lemma 5 (`lemma:var`) for `estMain`** (`paper.tex:1096-1114`, `2145-2368`): for
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 2$ and block-localized numerical derivatives
(`numDerivStencil_block_invariant`),
$k^{s+2r} \mathrm{Var}(\widehat{\mathcal{I}}_{r,k}(f)) \to \widehat{\sigma}^2_{f,r}$ as
$k \to \infty$. -/
theorem lemma_var_estMain {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) *
      variance (estMain r k f) (stratMeasure s 0 k)) atTop (𝓝 (asympVarMain r f)) :=
  lemma_var_gen true hr hf

/-- **Lemma 5 (`lemma:var`) for `estTilde`** (`paper.tex:1112-1114`, `2145-2368`): for
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 2$ and block-localized numerical derivatives
(`numDerivStencil_block_invariant`),
$k^{s+2r} \mathrm{Var}(\widetilde{\mathcal{I}}_{r,k}(f)) \to \widetilde{\sigma}^2_{f,r}$ as
$k \to \infty$. -/
theorem lemma_var_estTilde {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) *
      variance (estTilde r k f) (stratMeasure s 0 k)) atTop (𝓝 (asympVarTilde r f)) :=
  lemma_var_gen false hr hf

/-- Non-negativity of the asymptotic variance constant $\widehat{\sigma}^2_{f,r}$ for
$f \in \mathcal{C}^r([0,1]^s)$ ($r \ge 2$). -/
theorem asympVarMain_nonneg {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) : 0 ≤ asympVarMain r f :=
  ge_of_tendsto (lemma_var_estMain hr hf)
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (variance_nonneg _ _))

/-- Non-negativity of the asymptotic variance constant $\widetilde{\sigma}^2_{f,r}$ for
$f \in \mathcal{C}^r([0,1]^s)$ ($r \ge 2$). -/
theorem asympVarTilde_nonneg {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) : 0 ≤ asympVarTilde r f :=
  ge_of_tendsto (lemma_var_estTilde hr hf)
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (variance_nonneg _ _))

end LemmaVar

end Papers.arxiv_2210_01554
