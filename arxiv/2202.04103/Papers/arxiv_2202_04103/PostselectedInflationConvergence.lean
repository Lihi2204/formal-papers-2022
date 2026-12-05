module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs
public import Papers.arxiv_2202_04103.PostselectedInflationMain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Convergence Rate and Asymptotic Exactness of Postselected Inflation

Formalizes the postselection approximation lemma, the normalized scenario $\ell_1$ metric,
the $O(n^{-1/2})$ convergence rate theorem for the postselected inflation hierarchy, and
its asymptotic convergence corollary under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_04103.postselectedTensorPMF`,
  `Papers.arxiv_2202_04103.unpostselectedTensorPMF`,
  `Papers.arxiv_2202_04103.postselectionError`: postselected vs. unpostselected tensor
  contractions and exact $\ell_1$ upper bound.
- `Papers.arxiv_2202_04103.pmfL1Dist_postselected_unpostselected_le`,
  `Papers.arxiv_2202_04103.postselectionError_le`,
  `Papers.arxiv_2202_04103.postselectionError_sub_isBigO`,
  `Papers.arxiv_2202_04103.postselection_approx`: quantitative postselection approximation.
- `Papers.arxiv_2202_04103.scenarioDist`,
  `Papers.arxiv_2202_04103.scenarioMetricSpace`: averaged $\ell_1$ distance and metric space on
  multi-network correlation tuples.
- `Papers.arxiv_2202_04103.convergenceRadicand`,
  `Papers.arxiv_2202_04103.convergence_rate_nonasymp`,
  `Papers.arxiv_2202_04103.convergence_rate`: non-asymptotic and asymptotic convergence rate.
- `Papers.arxiv_2202_04103.corollary_convergence`,
  `Papers.arxiv_2202_04103.corollary_convergence_of_pos_sources`: asymptotic convergence
  $\mathcal{L} \subseteq \bigcap_{n \ge n_0} \mathcal{I}(n, m) \subseteq \overline{\mathcal{L}}$.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- : `pmfL1Dist_postselected_unpostselected_le`,
  `postselectionError_le`, `postselectionError_sub_isBigO`, `postselection_approx`.
- : `convergenceRadicand`,
  `convergence_rate_nonasymp`, `convergence_rate`.
- : `scenarioDist`, `scenarioMetricSpace`,
  `corollary_convergence`, `corollary_convergence_of_pos_sources`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open Asymptotics Filter MeasureTheory Set

universe u

section PostselectionApprox

/-- Output distribution obtained by contracting a channel `M : (Fin S → Fin n) → PMF α` with
`S` postselected-distinct uniform discrete sources `uniformDistinctPMF (Fin S) n`. -/
def postselectedTensorPMF (S n : ℕ) (hSn : S ≤ n) (hn : 0 < n) {α : Type*}
    (M : (Fin S → Fin n) → PMF α) : PMF α :=
  (uniformDistinctPMF (Fin S) n (by simpa using hSn) hn).bind M

/-- Definitional unfolding of `postselectedTensorPMF`. -/
theorem postselectedTensorPMF_def (S n : ℕ) (hSn : S ≤ n) (hn : 0 < n) {α : Type*}
    (M : (Fin S → Fin n) → PMF α) :
    postselectedTensorPMF S n hSn hn M =
      (uniformDistinctPMF (Fin S) n (by simpa using hSn) hn).bind M := by rfl

/-- Output distribution obtained by contracting a channel `M : (Fin S → Fin n) → PMF α` with
`S` independent unpostselected uniform discrete sources `Fin n`. -/
def unpostselectedTensorPMF (S n : ℕ) (hn : 0 < n) {α : Type*}
    (M : (Fin S → Fin n) → PMF α) : PMF α :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (powPMF S (PMF.uniformFintype (Fin n))).bind M

/-- Definitional unfolding of `unpostselectedTensorPMF`. -/
theorem unpostselectedTensorPMF_def (S n : ℕ) (hn : 0 < n) {α : Type*}
    (M : (Fin S → Fin n) → PMF α) :
    unpostselectedTensorPMF S n hn M =
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (powPMF S (PMF.uniformFintype (Fin n))).bind M := by rfl

/-- Exact postselection $\ell_1$-approximation upper bound
$2(1 - n^{\underline{S}} / n^S)$. -/
def postselectionError (S n : ℕ) : ℝ :=
  2 * (1 - (Nat.descFactorial n S : ℝ) / (n : ℝ) ^ S)

/-- Definitional unfolding of `postselectionError`. -/
theorem postselectionError_def (S n : ℕ) :
    postselectionError S n = 2 * (1 - (Nat.descFactorial n S : ℝ) / (n : ℝ) ^ S) := by rfl

private lemma toReal_postselectedTensorPMF_apply (S n : ℕ) (hSn : S ≤ n) (hn : 0 < n)
    {α : Type*} (M : (Fin S → Fin n) → PMF α) (a : α) :
    (postselectedTensorPMF S n hSn hn M a).toReal =
      ∑ u : Fin S → Fin n,
        if Function.Injective u then (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal else 0 := by
  classical
  rw [postselectedTensorPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_uniformDistinctPMF_apply, Fintype.card_fin]
  by_cases hu : Function.Injective u <;> simp [hu]

private lemma toReal_unpostselectedTensorPMF_apply (S n : ℕ) (hn : 0 < n)
    {α : Type*} (M : (Fin S → Fin n) → PMF α) (a : α) :
    (unpostselectedTensorPMF S n hn M a).toReal =
      ∑ u : Fin S → Fin n, ((n : ℝ) ^ S)⁻¹ * (M u a).toReal := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [unpostselectedTensorPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_powPMF_apply]
  have huni : ∀ i : Fin S, (PMF.uniformFintype (Fin n) (u i)).toReal = (n : ℝ)⁻¹ := fun i ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [huni, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]

private lemma sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : ∑ a : α, p a = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top p a, h1, ENNReal.toReal_one]

private lemma card_injective_fin_fun (S n : ℕ) :
    Finset.card (Finset.univ.filter (fun u : Fin S → Fin n ↦ Function.Injective u)) =
      Nat.descFactorial n S := by
  classical
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr
    ({ toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
       invFun := fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
       left_inv := fun _ ↦ Subtype.ext rfl
       right_inv := fun _ ↦ DFunLike.ext' rfl } :
      {u : Fin S → Fin n // u ∈ Finset.univ.filter Function.Injective} ≃ (Fin S ↪ Fin n))).trans
    ?_
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma descFactorial_le_pow_local (n S : ℕ) : Nat.descFactorial n S ≤ n ^ S := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n S) ih

/-- **Postselection $\ell_1$-distance bound**: contracting
a channel `M` with `S` distinct uniform sources versus `S` i.i.d. uniform sources differs in
`pmfL1Dist` by at most `postselectionError S n`. -/
theorem pmfL1Dist_postselected_unpostselected_le {S n : ℕ} (hSn : S ≤ n) (hn : 0 < n)
    {α : Type*} [Fintype α] (M : (Fin S → Fin n) → PMF α) :
    InformationTheory.pmfL1Dist (postselectedTensorPMF S n hSn hn M)
        (unpostselectedTensorPMF S n hn M) ≤
      postselectionError S n := by
  classical
  let injSet : Finset (Fin S → Fin n) := Finset.univ.filter Function.Injective
  let nonInjSet : Finset (Fin S → Fin n) := Finset.univ.filter (fun u ↦ ¬Function.Injective u)
  have hsplit : ∀ f : (Fin S → Fin n) → ℝ,
      ∑ u, f u = ∑ u ∈ injSet, f u + ∑ u ∈ nonInjSet, f u :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective f).symm
  have hdf_pos : (0 : ℝ) < Nat.descFactorial n S :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hSn)
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ S := pow_pos (Nat.cast_pos.mpr hn) S
  have hle_pow : (Nat.descFactorial n S : ℝ) ≤ (n : ℝ) ^ S := by
    exact_mod_cast descFactorial_le_pow_local n S
  have hcoeff_nn : 0 ≤ (Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hdf_pos hle_pow)
  have hpoint : ∀ a : α,
      |(postselectedTensorPMF S n hSn hn M a).toReal -
          (unpostselectedTensorPMF S n hn M a).toReal| ≤
        ∑ u ∈ injSet, (M u a).toReal * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) +
          ∑ u ∈ nonInjSet, (M u a).toReal * ((n : ℝ) ^ S)⁻¹ := by
    intro a
    rw [toReal_postselectedTensorPMF_apply, toReal_unpostselectedTensorPMF_apply, hsplit, hsplit]
    have hpi : (∑ u ∈ injSet, if Function.Injective u then
          (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal else 0) =
        ∑ u ∈ injSet, (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal :=
      Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
    have hpn : (∑ u ∈ nonInjSet, if Function.Injective u then
          (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
    rw [hpi, hpn, add_zero]
    have hdiff :
        (∑ u ∈ injSet, (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal) -
          (∑ u ∈ injSet, ((n : ℝ) ^ S)⁻¹ * (M u a).toReal +
            ∑ u ∈ nonInjSet, ((n : ℝ) ^ S)⁻¹ * (M u a).toReal) =
          (∑ u ∈ injSet,
              (M u a).toReal * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹)) -
            ∑ u ∈ nonInjSet, (M u a).toReal * ((n : ℝ) ^ S)⁻¹ := by
      have h1 : ∑ u ∈ injSet, (Nat.descFactorial n S : ℝ)⁻¹ * (M u a).toReal -
            ∑ u ∈ injSet, ((n : ℝ) ^ S)⁻¹ * (M u a).toReal =
          ∑ u ∈ injSet, (M u a).toReal * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      have h2 : ∑ u ∈ nonInjSet, ((n : ℝ) ^ S)⁻¹ * (M u a).toReal =
          ∑ u ∈ nonInjSet, (M u a).toReal * ((n : ℝ) ^ S)⁻¹ :=
        Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
      linarith
    rw [hdiff]
    have h1_nn : 0 ≤ ∑ u ∈ injSet,
        (M u a).toReal * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg hcoeff_nn
    have h2_nn : 0 ≤ ∑ u ∈ nonInjSet, (M u a).toReal * ((n : ℝ) ^ S)⁻¹ :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hn_pos.le)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn])
  rw [InformationTheory.pmfL1Dist_def]
  calc ∑ a : α, |(postselectedTensorPMF S n hSn hn M a).toReal -
          (unpostselectedTensorPMF S n hn M a).toReal|
      ≤ ∑ a : α, (∑ u ∈ injSet,
            (M u a).toReal * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) +
          ∑ u ∈ nonInjSet, (M u a).toReal * ((n : ℝ) ^ S)⁻¹) :=
        Finset.sum_le_sum fun a _ ↦ hpoint a
    _ = ∑ u ∈ injSet, (∑ a : α, (M u a).toReal) *
            ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) +
          ∑ u ∈ nonInjSet, (∑ a : α, (M u a).toReal) * ((n : ℝ) ^ S)⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
        simp_rw [← Finset.sum_mul]
    _ = (injSet.card : ℝ) * ((Nat.descFactorial n S : ℝ)⁻¹ - ((n : ℝ) ^ S)⁻¹) +
          (nonInjSet.card : ℝ) * ((n : ℝ) ^ S)⁻¹ := by
        simp_rw [sum_toReal_pmf, one_mul, Finset.sum_const, nsmul_eq_mul]
    _ = postselectionError S n := by
        have hinj : injSet.card = Nat.descFactorial n S := card_injective_fin_fun S n
        have htot : injSet.card + nonInjSet.card = n ^ S := by
          have hc := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin S → Fin n))
            Function.Injective (fun _ ↦ (1 : ℕ))
          simpa [injSet, nonInjSet, Fintype.card_fun, Fintype.card_fin] using hc
        have hnoninj : (nonInjSet.card : ℝ) = (n : ℝ) ^ S - Nat.descFactorial n S := by
          have : nonInjSet.card = n ^ S - Nat.descFactorial n S := by omega
          rw [this, Nat.cast_sub (descFactorial_le_pow_local n S), Nat.cast_pow]
        rw [hinj, hnoninj, postselectionError_def]
        field_simp [hdf_pos.ne', hn_pos.ne']
        ring

private lemma two_mul_sum_range_cast (S : ℕ) :
    2 * ∑ k ∈ Finset.range S, (k : ℝ) = (S : ℝ) * ((S : ℝ) - 1) := by
  induction S with
  | zero => simp
  | succ S ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma descFactorial_div_pow_eq_prod {S n : ℕ} (hSn : S ≤ n) (hn : 0 < n) :
    (Nat.descFactorial n S : ℝ) / (n : ℝ) ^ S =
      ∏ k ∈ Finset.range S, (1 - (k : ℝ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction S with
  | zero => simp
  | succ S ih =>
    have hSn' : S ≤ n := Nat.le_of_succ_le hSn
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul,
      Nat.cast_sub hSn', pow_succ', mul_div_mul_comm, ih hSn', mul_comm]
    congr 1; field_simp [hn0]

private lemma prod_one_sub_div_bounds {S n : ℕ} (hSn : S ≤ n) (hn : 0 < n) :
    0 ≤ ∏ k ∈ Finset.range S, (1 - (k : ℝ) / n) -
        (1 - ∑ k ∈ Finset.range S, (k : ℝ) / n) ∧
      ∏ k ∈ Finset.range S, (1 - (k : ℝ) / n) -
          (1 - ∑ k ∈ Finset.range S, (k : ℝ) / n) ≤
        (S : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  induction S with
  | zero => simp
  | succ S ih =>
    have hSn' : S ≤ n := Nat.le_of_succ_le hSn
    rcases ih hSn' with ⟨ih0, ih1⟩
    set P : ℝ := ∏ k ∈ Finset.range S, (1 - (k : ℝ) / n)
    set A : ℝ := ∑ k ∈ Finset.range S, (k : ℝ) / n
    set E : ℝ := P - (1 - A)
    have hE_eq : ∏ k ∈ Finset.range (S + 1), (1 - (k : ℝ) / n) -
        (1 - ∑ k ∈ Finset.range (S + 1), (k : ℝ) / n) =
        ((S : ℝ) / n) * A + (1 - (S : ℝ) / n) * E := by
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      change P * (1 - (S : ℝ) / n) - (1 - (A + (S : ℝ) / n)) = _
      have hP : P = 1 - A + E := by dsimp [E]; ring
      rw [hP]; ring
    have hx_nn : 0 ≤ (S : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hx_le : (S : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hSn') hn_pos.le
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hA_le : A ≤ (S : ℝ) ^ 2 / n := by
      rw [show A = (∑ k ∈ Finset.range S, (k : ℝ)) / n by simp [A, Finset.sum_div]]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      calc ∑ k ∈ Finset.range S, (k : ℝ)
          ≤ ∑ _k ∈ Finset.range S, (S : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ Nat.cast_le.mpr (Finset.mem_range.mp hk).le
        _ = (S : ℝ) ^ 2 := by simp [sq]
    rw [hE_eq]
    refine ⟨add_nonneg (mul_nonneg hx_nn hA_nn) (mul_nonneg (sub_nonneg.mpr hx_le) ih0), ?_⟩
    have h1 : ((S : ℝ) / n) * A ≤ (S : ℝ) ^ 3 / (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hA_le hx_nn).trans_eq (by ring)
    have h2 : (1 - (S : ℝ) / n) * E ≤ (S : ℝ) ^ 4 / (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) ih0).trans ((one_mul E).trans_le ih1)
    have hpoly : ((S : ℝ) ^ 3 + (S : ℝ) ^ 4) / (n : ℝ) ^ 2 ≤
        ((S + 1 : ℕ) : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg (n : ℝ))
      push_cast; nlinarith [sq_nonneg (S : ℝ), Nat.cast_nonneg (α := ℝ) S]
    exact (add_le_add h1 h2).trans_eq (by ring) |>.trans hpoly

/-- Non-asymptotic upper bound on `postselectionError`: for `S ≤ n` and `0 < n`,
`postselectionError S n ≤ S * (S - 1) / n`. -/
theorem postselectionError_le {S n : ℕ} (hSn : S ≤ n) (hn : 0 < n) :
    postselectionError S n ≤ (S : ℝ) * ((S : ℝ) - 1) / n := by
  have h0 := (prod_one_sub_div_bounds hSn hn).1
  rw [postselectionError_def, descFactorial_div_pow_eq_prod hSn hn]
  have hsum : 2 * ∑ k ∈ Finset.range S, (k : ℝ) / n = (S : ℝ) * ((S : ℝ) - 1) / n := by
    rw [← Finset.sum_div, mul_div_assoc', two_mul_sum_range_cast S]
  linarith

/-- Asymptotic $O(n^{-2})$ bound on the residual
`postselectionError S n - S * (S - 1) / n`. -/
theorem postselectionError_sub_isBigO (S : ℕ) :
    (fun n : ℕ ↦ postselectionError S n - (S : ℝ) * ((S : ℝ) - 1) / n) =O[Filter.atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (2 * (S : ℝ) ^ 4) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max S 1, fun n hn ↦ ?_⟩
  have hSn : S ≤ n := le_trans (le_max_left S 1) hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right S 1) hn)
  have hb := prod_one_sub_div_bounds hSn hn_pos
  have hsum : 2 * ∑ k ∈ Finset.range S, (k : ℝ) / n = (S : ℝ) * ((S : ℝ) - 1) / n := by
    rw [← Finset.sum_div, mul_div_assoc', two_mul_sum_range_cast S]
  have heq : postselectionError S n - (S : ℝ) * ((S : ℝ) - 1) / n =
      -2 * (∏ k ∈ Finset.range S, (1 - (k : ℝ) / n) -
        (1 - ∑ k ∈ Finset.range S, (k : ℝ) / n)) := by
    rw [postselectionError_def, descFactorial_div_pow_eq_prod hSn hn_pos, ← hsum]; ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hb.1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb.2 (by norm_num)).trans_eq (by ring)

/-- **Postselection approximation lemma**: for each `S : ℕ`,
there exists a residual `r =O[atTop] (1 / n ^ 2)` such that for all `S ≤ n`, `0 < n`, and
channels `M`, `pmfL1Dist (postselectedTensorPMF S n hSn hn M) (unpostselectedTensorPMF S n hn M) ≤
S * (S - 1) / n + r n`. -/
theorem postselection_approx (S : ℕ) :
    ∃ r : ℕ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) ∧
      ∀ {n : ℕ} (hSn : S ≤ n) (hn : 0 < n) {α : Type*} [Fintype α]
        (M : (Fin S → Fin n) → PMF α),
        InformationTheory.pmfL1Dist (postselectedTensorPMF S n hSn hn M)
            (unpostselectedTensorPMF S n hn M) ≤
          (S : ℝ) * ((S : ℝ) - 1) / n + r n := by
  refine ⟨fun n ↦ postselectionError S n - (S : ℝ) * ((S : ℝ) - 1) / n,
    postselectionError_sub_isBigO S, fun hSn hn α _ M ↦ ?_⟩
  simpa using pmfL1Dist_postselected_unpostselected_le hSn hn M

end PostselectionApprox

section ScenarioMetric

/-- Normalized scenario $\ell_1$ distance
$C^{-1} \sum_{c=1}^C \|p_c - q_c\|_1$ between two multi-network correlation tuples. -/
def scenarioDist (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)]
    (p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) : ℝ :=
  (1 / (M.numConfigs : ℝ)) * ∑ c : Fin M.numConfigs, InformationTheory.pmfL1Dist (p c) (q c)

/-- Definitional unfolding of `scenarioDist`. -/
theorem scenarioDist_def (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)]
    (p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    scenarioDist M Out p q =
      (1 / (M.numConfigs : ℝ)) *
        ∑ c : Fin M.numConfigs, InformationTheory.pmfL1Dist (p c) (q c) := by rfl

@[simp, grind =] theorem scenarioDist_self (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    scenarioDist M Out p p = 0 := by simp [scenarioDist_def]

/-- Symmetry of `scenarioDist`. -/
theorem scenarioDist_comm (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)]
    (p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    scenarioDist M Out p q = scenarioDist M Out q p := by
  simp only [scenarioDist_def, InformationTheory.pmfL1Dist_comm]

/-- Nonnegativity of `scenarioDist`. -/
theorem scenarioDist_nonneg (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)]
    (p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    0 ≤ scenarioDist M Out p q :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ InformationTheory.pmfL1Dist_nonneg _ _)

/-- Triangle inequality for `scenarioDist`. -/
theorem scenarioDist_triangle (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)]
    (p q r : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    scenarioDist M Out p r ≤ scenarioDist M Out p q + scenarioDist M Out q r := by
  rw [scenarioDist_def, scenarioDist_def, scenarioDist_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg _))
  exact InformationTheory.pmfL1Dist_triangle (p c) (q c) (r c)

/-- Identity of indiscernibles for `scenarioDist` when `0 < M.numConfigs`. -/
theorem scenarioDist_eq_zero_iff (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (hC : 0 < M.numConfigs)
    {p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)} :
    scenarioDist M Out p q = 0 ↔ p = q := by
  have hC_pos : (0 : ℝ) < 1 / (M.numConfigs : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hC)
  rw [scenarioDist_def, mul_eq_zero, or_iff_right hC_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ InformationTheory.pmfL1Dist_nonneg _ _]
  simp only [Finset.mem_univ, forall_true_left, InformationTheory.pmfL1Dist_eq_zero_iff,
    funext_iff]

/-- Non-orphan metric space on multi-network correlation tuples induced by `scenarioDist` when
`0 < M.numConfigs`. -/
@[instance_reducible]
def scenarioMetricSpace (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (hC : 0 < M.numConfigs) :
    MetricSpace (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) where
  dist := scenarioDist M Out
  dist_self := scenarioDist_self M Out
  dist_comm := scenarioDist_comm M Out
  dist_triangle := scenarioDist_triangle M Out
  eq_of_dist_eq_zero h := (scenarioDist_eq_zero_iff M Out hC).mp h
  toUniformSpace := UniformSpace.ofDist (scenarioDist M Out)
    (scenarioDist_self M Out) (scenarioDist_comm M Out) (scenarioDist_triangle M Out)
  toBornology := Bornology.ofDist (scenarioDist M Out)
    (scenarioDist_comm M Out) (scenarioDist_triangle M Out)

/-- The distance function of `scenarioMetricSpace` agrees definitionally with `scenarioDist`. -/
theorem scenarioMetricSpace_dist (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)] (hC : 0 < M.numConfigs)
    (p q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    @dist _ (scenarioMetricSpace M Out hC).toDist p q = scenarioDist M Out p q := by rfl

/-- Exact outcome count $d_c = \prod_{p=1}^{P_c} |\mathrm{Out}_{\nu_c(p)}|$ for configuration
`c`. -/
theorem card_configOutcome_eq (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (c : Fin M.numConfigs) :
    Fintype.card (ConfigOutcome M Out c) =
      ∏ p : Fin (M.numAgents c), Fintype.card (Out (M.strategyMap c p)) := by
  rw [Fintype.card_pi]

end ScenarioMetric

section ConvergenceRate

/-- Scenario-dependent constant under the square root in :
$12 C^{-1} \sum_{c=1}^C d_c S_c (S_c - \frac{1}{2})$. -/
def convergenceRadicand (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] : ℝ :=
  12 * (M.numConfigs : ℝ)⁻¹ *
    ∑ c : Fin M.numConfigs,
      (Fintype.card (ConfigOutcome M Out c) : ℝ) * (M.numSources c : ℝ) *
        ((M.numSources c : ℝ) - 1 / 2)

/-- Definitional unfolding of `convergenceRadicand`. -/
theorem convergenceRadicand_def (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] :
    convergenceRadicand M Out =
      12 * (M.numConfigs : ℝ)⁻¹ *
        ∑ c : Fin M.numConfigs,
          (Fintype.card (ConfigOutcome M Out c) : ℝ) * (M.numSources c : ℝ) *
            ((M.numSources c : ℝ) - 1 / 2) := by rfl

/-- Nonnegativity of `convergenceRadicand`. -/
theorem convergenceRadicand_nonneg (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] :
    0 ≤ convergenceRadicand M Out := by
  rw [convergenceRadicand_def]
  refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have hS : 0 ≤ (M.numSources c : ℝ) * ((M.numSources c : ℝ) - 1 / 2) := by
    rcases Nat.eq_zero_or_pos (M.numSources c) with h0 | hpos
    · simp [h0]
    · have hge : (1 : ℝ) ≤ M.numSources c := by exact_mod_cast hpos
      exact mul_nonneg (by linarith) (by linarith)
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _) hS

/-- Passing from the infimum of normalized $\ell_1$ distances over `causalCompatibleSet M Out`
to the square root of the infimum of dimension-weighted $\ell_2^2$ distances. -/
theorem l1_to_weighted_l2_inf (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (hC : 0 < M.numConfigs)
    (hX : (causalCompatibleSet M Out).Nonempty)
    (p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    sInf ((scenarioDist M Out p) '' causalCompatibleSet M Out) ≤
      √(sInf ((fun q ↦ (M.numConfigs : ℝ)⁻¹ *
        ∑ c : Fin M.numConfigs,
          (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q c) ^ 2) ''
        causalCompatibleSet M Out)) := by
  let f : (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) → ℝ := scenarioDist M Out p
  let g : (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) → ℝ := fun q ↦
    (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
      (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q c) ^ 2
  have hf_bdd : BddBelow (f '' causalCompatibleSet M Out) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact scenarioDist_nonneg M Out p q⟩
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hs_nn : 0 ≤ sInf (f '' causalCompatibleSet M Out) :=
    Real.sInf_nonneg (by rintro _ ⟨q, _, rfl⟩; exact scenarioDist_nonneg M Out p q)
  have hl2_nn : ∀ (c : Fin M.numConfigs)
      (q : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)), 0 ≤ pmfL2Dist (p c) (q c) :=
    fun c q ↦ by rw [pmfL2Dist_def]; exact pNorm_nonneg (by norm_num) _
  have hpoint : ∀ q, f q ≤ √(g q) := by
    intro q
    let x : Fin M.numConfigs → ℝ := fun c ↦
      √(Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q c)
    have hx_nn : ∀ c, 0 ≤ x c := fun c ↦ mul_nonneg (Real.sqrt_nonneg _) (hl2_nn c q)
    have hstep1 :
        ∑ c : Fin M.numConfigs, InformationTheory.pmfL1Dist (p c) (q c) ≤ pNorm 1 x := by
      rw [pNorm_one_eq_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [abs_of_nonneg (hx_nn c), pmfL1Dist_eq_pNorm_one]
      simpa [x, pmfL2Dist_def] using l1Norm_le_sqrt_mul_l2Norm
        (fun i ↦ ((p c) i).toReal - ((q c) i).toReal)
    have hstep2 : pNorm 1 x ≤ √(M.numConfigs : ℝ) * pNorm 2 x := by
      simpa [Fintype.card_fin] using l1Norm_le_sqrt_mul_l2Norm x
    have hC_pos : (0 : ℝ) < M.numConfigs := Nat.cast_pos.mpr hC
    have hsqrt_inv : (M.numConfigs : ℝ)⁻¹ * √(M.numConfigs : ℝ) = √(M.numConfigs : ℝ)⁻¹ := by
      rw [Real.sqrt_inv]
      have hsq : √(M.numConfigs : ℝ) * √(M.numConfigs : ℝ) = M.numConfigs :=
        Real.mul_self_sqrt hC_pos.le
      have hne : √(M.numConfigs : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      field_simp [hC_pos.ne', hne]; linarith [hsq]
    have hx_sq : pNorm 2 x ^ 2 = ∑ c : Fin M.numConfigs,
        (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q c) ^ 2 := by
      rw [pNorm_two_sq]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc f q
        = (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
            InformationTheory.pmfL1Dist (p c) (q c) := by simp [f, scenarioDist_def, one_div]
      _ ≤ (M.numConfigs : ℝ)⁻¹ * (√(M.numConfigs : ℝ) * pNorm 2 x) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (inv_nonneg.mpr hC_pos.le)
      _ = √(M.numConfigs : ℝ)⁻¹ * √(pNorm 2 x ^ 2) := by
          rw [← mul_assoc, hsqrt_inv, Real.sqrt_sq (pNorm_nonneg (by norm_num) _)]
      _ = √(g q) := by rw [← Real.sqrt_mul (inv_nonneg.mpr hC_pos.le), hx_sq]
  refine Real.le_sqrt_of_sq_le (le_csInf (hX.image g) ?_)
  rintro _ ⟨q, hq, rfl⟩
  have hsq : sInf (f '' causalCompatibleSet M Out) ≤ √(g q) :=
    (csInf_le hf_bdd ⟨q, hq, rfl⟩).trans (hpoint q)
  exact (pow_le_pow_left₀ hs_nn hsq 2).trans_eq (Real.sq_sqrt (hg_nn q))

private lemma map_prod_pmfProd {α β : Type*} (μ₁ μ₂ : PMF α) (g : α → β) :
    (μ₁.prod μ₂).map (fun x ↦ (g x.1, g x.2)) = (μ₁.map g).prod (μ₂.map g) := by
  classical
  ext ⟨b₁, b₂⟩
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a₁ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a₂ ↦ ?_
  by_cases h1 : b₁ = g a₁ <;> by_cases h2 : b₂ = g a₂ <;> simp [h1, h2]

private lemma powPMF_mul_two_map_split {α : Type*} (S : ℕ) (μ : PMF α) :
    (powPMF (2 * S) μ).map
        (fun u : Fin (2 * S) → α ↦
          (fun s : Fin S ↦ u (finProdFinEquiv (0, s)),
           fun s : Fin S ↦ u (finProdFinEquiv (1, s)))) =
      (powPMF S μ).prod (powPMF S μ) := by
  let e : Fin 2 × Fin S ≃ Fin (2 * S) := finProdFinEquiv
  let Φ : (Fin (2 * S) → α) ≃ (Fin S → α) × (Fin S → α) :=
    { toFun := fun u ↦ (fun s ↦ u (e (0, s)), fun s ↦ u (e (1, s)))
      invFun := fun v k ↦ if (e.symm k).1 = 0 then v.1 (e.symm k).2 else v.2 (e.symm k).2
      left_inv := fun u ↦ funext fun k ↦ by
        have hk : e (e.symm k) = k := e.apply_symm_apply k
        by_cases h1 : (e.symm k).1 = 0
        · simp only [h1, ↓reduceIte]
          conv_rhs => rw [← hk]
          exact congrArg u (congrArg e (Prod.ext h1.symm rfl))
        · have h1' : (e.symm k).1 = 1 := by omega
          simp only [h1, ↓reduceIte]
          conv_rhs => rw [← hk]
          exact congrArg u (congrArg e (Prod.ext h1'.symm rfl))
      right_inv := fun v ↦ Prod.ext
        (funext fun s ↦ by simp [e.symm_apply_apply])
        (funext fun s ↦ by simp [e.symm_apply_apply]) }
  classical
  ext v
  change ((powPMF (2 * S) μ).map Φ) v = (powPMF S μ).prod (powPMF S μ) v
  rw [PMF.map_apply, tsum_eq_single (Φ.symm v)]
  · simp only [Φ.apply_symm_apply, ↓reduceIte, powPMF_apply, PMF.prod_apply]
    rw [← Fintype.prod_equiv e (fun gp ↦ μ (Φ.symm v (e gp))) (fun k ↦ μ (Φ.symm v k))
      (fun _ ↦ rfl), Fintype.prod_prod_type, Fin.prod_univ_two]
    have h0 : ∀ s : Fin S, Φ.symm v (e (0, s)) = v.1 s := fun s ↦
      congrFun (congrArg Prod.fst (Φ.apply_symm_apply v)) s
    have h1 : ∀ s : Fin S, Φ.symm v (e (1, s)) = v.2 s := fun s ↦
      congrFun (congrArg Prod.snd (Φ.apply_symm_apply v)) s
    simp_rw [h0, h1]
  · intro u hu
    have hne : v ≠ Φ u := fun h ↦ hu (Φ.injective (by rw [← h, Φ.apply_symm_apply]))
    simp [hne]

/-- **Non-asymptotic convergence rate**: for `0 < M.numConfigs`,
`2 ≤ m`, and `p ∈ postselectedInflationSet M Out n m`, the $\ell_1$ distance from `p` to
`causalCompatibleSet M Out` is bounded above by `√(convergenceRadicand M Out) / √n`. -/
theorem convergence_rate_nonasymp (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (hC : 0 < M.numConfigs) {n m : ℕ} (hm : 2 ≤ m)
    {p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)}
    (hp : p ∈ postselectedInflationSet M Out n m) :
    sInf ((scenarioDist M Out p) '' causalCompatibleSet M Out) ≤
      √(convergenceRadicand M Out) / √(n : ℝ) := by
  classical
  have hp2 : p ∈ postselectedInflationSet M Out n 2 :=
    postselectedInflationSet_mono_m M Out hm hp
  rw [mem_postselectedInflationSet_iff_LP] at hp2
  rcases hp2 with ⟨hn, hnm2, Λ, heq⟩
  obtain ⟨f₀, _⟩ := Λ.support_nonempty
  have hX : (causalCompatibleSet M Out).Nonempty :=
    ⟨fun c ↦ unpostselectedDetPMF M n hn c f₀,
      unpostselectedDetPMF_mem_causalCompatibleSet M n hn f₀⟩
  let _ : MeasurableSpace (DetInflationStrategy M Out n) := ⊤
  have _ : MeasurableSingletonClass (DetInflationStrategy M Out n) := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure Λ.toMeasure := inferInstance
  let g : (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) → ℝ := fun q ↦
    (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
      (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q c) ^ 2
  have hg_bdd : BddBelow (g '' causalCompatibleSet M Out) :=
    ⟨0, by
      rintro _ ⟨q, _, rfl⟩
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))⟩
  let q_det : ∀ c : Fin M.numConfigs,
      DetInflationStrategy M Out n → PMF (ConfigOutcome M Out c) :=
    fun c f ↦ unpostselectedDetPMF M n hn c f
  have hq_meas : ∀ c a, Measurable (fun f : DetInflationStrategy M Out n ↦ q_det c f a) :=
    fun _ _ _ _ ↦ MeasurableSpace.measurableSet_top
  have hpoint_inf : ∀ f : DetInflationStrategy M Out n,
      sInf (g '' causalCompatibleSet M Out) ≤
        (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
          (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q_det c f) ^ 2 :=
    fun f ↦ csInf_le hg_bdd
      ⟨fun c ↦ q_det c f, unpostselectedDetPMF_mem_causalCompatibleSet M n hn f, rfl⟩
  have hint_fn : ∀ φ : DetInflationStrategy M Out n → ℝ, Integrable φ Λ.toMeasure :=
    fun _ ↦ Integrable.of_finite
  have hint_mono : sInf (g '' causalCompatibleSet M Out) ≤
      (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
        (Fintype.card (ConfigOutcome M Out c) : ℝ) *
          ∫ f, pmfL2Dist (p c) (q_det c f) ^ 2 ∂Λ.toMeasure := by
    have h1 := integral_mono (hint_fn _) (hint_fn _) hpoint_inf
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul, integral_const_mul] at h1
    have hswap :
        (∫ f, ∑ c : Fin M.numConfigs,
            (Fintype.card (ConfigOutcome M Out c) : ℝ) * pmfL2Dist (p c) (q_det c f) ^ 2
            ∂Λ.toMeasure) =
          ∑ c : Fin M.numConfigs, (Fintype.card (ConfigOutcome M Out c) : ℝ) *
            ∫ f, pmfL2Dist (p c) (q_det c f) ^ 2 ∂Λ.toMeasure := by
      rw [integral_fintype (hint_fn _)]
      simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_fintype (hint_fn _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by rw [smul_eq_mul]; ring
    exact h1.trans_eq (congrArg _ hswap)
  have hchannel : ∀ c : Fin M.numConfigs,
      InformationTheory.pmfL1Dist ((p c).prod (p c))
          (mixProdPMF Λ.toMeasure (hq_meas c)) ≤
        4 * (M.numSources c : ℝ) * ((M.numSources c : ℝ) - 1 / 2) / n := by
    intro c
    set S : ℕ := M.numSources c
    have h2S : 2 * S ≤ n := by simpa [Nat.mul_comm] using hnm2 c
    let e : Fin 2 × Fin S ≃ Fin (2 * S) := finProdFinEquiv
    let eval : DetInflationStrategy M Out n → (Fin (2 * S) → Fin n) →
        ConfigOutcome M Out c × ConfigOutcome M Out c := fun f u ↦
      (postselectedEval M n 2 c f (u ∘ e) 0, postselectedEval M n 2 c f (u ∘ e) 1)
    let Mc : (Fin (2 * S) → Fin n) → PMF (ConfigOutcome M Out c × ConfigOutcome M Out c) :=
      fun u ↦ Λ.bind (fun f ↦ PMF.pure (eval f u))
    have hpost_eq : postselectedTensorPMF (2 * S) n h2S hn Mc = (p c).prod (p c) := by
      rw [postselectedTensorPMF_def]; dsimp only [Mc]; rw [PMF.bind_comm]
      have hinner : ∀ f : DetInflationStrategy M Out n,
          (uniformDistinctPMF (Fin (2 * S)) n (by simpa using h2S) hn).bind
              (fun u ↦ PMF.pure (eval f u)) =
            (detPostselectedPMF M n 2 hn c (hnm2 c) f).map (fun x ↦ (x 0, x 1)) := by
        intro f
        rw [show (fun u ↦ PMF.pure (eval f u)) = PMF.pure ∘ eval f from rfl,
          PMF.bind_pure_comp, detPostselectedPMF_def, PMF.map_comp]
        have hcomp : eval f = (fun x : Fin 2 → ConfigOutcome M Out c ↦ (x 0, x 1)) ∘
            postselectedEval M n 2 c f ∘ (fun u gp ↦ u (e.toEmbedding gp)) := rfl
        rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
          uniformDistinctPMF_map_embedding _ hn e.toEmbedding, PMF.map_comp]
      simp_rw [hinner]
      rw [← PMF.map_bind, heq c, powPMF_two_map_prod]
    have hunpost_eq : unpostselectedTensorPMF (2 * S) n hn Mc =
        mixProdPMF Λ.toMeasure (hq_meas c) := by
      rw [unpostselectedTensorPMF_def]; dsimp only [Mc]; rw [PMF.bind_comm]
      have hinner : ∀ f : DetInflationStrategy M Out n,
          (have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩;
            powPMF (2 * S) (PMF.uniformFintype (Fin n))).bind (fun u ↦ PMF.pure (eval f u)) =
            (q_det c f).prod (q_det c f) := by
        intro f
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rw [show (fun u ↦ PMF.pure (eval f u)) = PMF.pure ∘ eval f from rfl,
          PMF.bind_pure_comp]
        let g_c : (Fin S → Fin n) → ConfigOutcome M Out c :=
          fun v p ↦ f (M.strategyMap c p) (fun i ↦ v (M.connMap c p i))
        have hsplit_eq : eval f = (fun xy : (Fin S → Fin n) × (Fin S → Fin n) ↦
            (g_c xy.1, g_c xy.2)) ∘ (fun u : Fin (2 * S) → Fin n ↦
              (fun s : Fin S ↦ u (e (0, s)), fun s : Fin S ↦ u (e (1, s)))) := by
          funext u
          ext p <;> exact postselectedEval_apply M n 2 c f (u ∘ e) _ p
        rw [hsplit_eq, ← PMF.map_comp, powPMF_mul_two_map_split, map_prod_pmfProd]
        exact congrArg₂ PMF.prod (unpostselectedDetPMF_def M n hn c f).symm
          (unpostselectedDetPMF_def M n hn c f).symm
      simp_rw [hinner]
      ext ⟨a₁, a₂⟩
      rw [PMF.bind_apply, tsum_fintype, mixProdPMF_apply, MeasureTheory.lintegral_fintype]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [PMF.prod_apply, PMF.toMeasure_apply_singleton Λ f MeasurableSpace.measurableSet_top,
        mul_comm]
    have hbound := pmfL1Dist_postselected_unpostselected_le h2S hn Mc
    rw [hpost_eq, hunpost_eq] at hbound
    exact hbound.trans ((postselectionError_le h2S hn).trans_eq (by push_cast; ring))
  have hquad : sInf (g '' causalCompatibleSet M Out) ≤ convergenceRadicand M Out / (n : ℝ) := by
    calc sInf (g '' causalCompatibleSet M Out)
        ≤ (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
            (Fintype.card (ConfigOutcome M Out c) : ℝ) *
              ∫ f, pmfL2Dist (p c) (q_det c f) ^ 2 ∂Λ.toMeasure := hint_mono
      _ ≤ (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
            (Fintype.card (ConfigOutcome M Out c) : ℝ) *
              (3 * InformationTheory.pmfL1Dist ((p c).prod (p c))
                (mixProdPMF Λ.toMeasure (hq_meas c))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist Λ.toMeasure (p c) (hq_meas c))
            (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (M.numConfigs : ℝ)⁻¹ * ∑ c : Fin M.numConfigs,
            (Fintype.card (ConfigOutcome M Out c) : ℝ) *
              (3 * (4 * (M.numSources c : ℝ) * ((M.numSources c : ℝ) - 1 / 2) / n)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hchannel c) (by norm_num)) (Nat.cast_nonneg _))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = convergenceRadicand M Out / (n : ℝ) := by
          rw [convergenceRadicand_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
  calc sInf ((scenarioDist M Out p) '' causalCompatibleSet M Out)
      ≤ √(sInf (g '' causalCompatibleSet M Out)) := l1_to_weighted_l2_inf M Out hC hX p
    _ ≤ √(convergenceRadicand M Out / (n : ℝ)) := Real.sqrt_le_sqrt hquad
    _ = √(convergenceRadicand M Out) / √(n : ℝ) :=
        Real.sqrt_div (convergenceRadicand_nonneg M Out) (n : ℝ)

/-- **Convergence rate theorem**:
for `0 < M.numConfigs` and `2 ≤ m`, there exists `r =O[atTop] (1 / (n * √n))` such that every
`p ∈ postselectedInflationSet M Out n m` lies within `√(convergenceRadicand M Out) / √n + r n`
of `causalCompatibleSet M Out`. -/
theorem convergence_rate (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (hC : 0 < M.numConfigs) {m : ℕ} (hm : 2 ≤ m) :
    ∃ r : ℕ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * √(n : ℝ))) ∧
      ∀ (n : ℕ), ∀ p ∈ postselectedInflationSet M Out n m,
        sInf ((scenarioDist M Out p) '' causalCompatibleSet M Out) ≤
          √(convergenceRadicand M Out) / √(n : ℝ) + r n := by
  refine ⟨fun _ ↦ 0, Asymptotics.isBigO_zero _ _, fun n p hp ↦ ?_⟩
  simpa using convergence_rate_nonasymp M Out hC hm hp

end ConvergenceRate

section CorollaryConvergence

private lemma subset_iInter_of_pos_bound (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    {m n₀ : ℕ} (hn₀ : 0 < n₀)
    (hbound : (Finset.univ.sup M.numSources) * m ≤ n₀) :
    causalCompatibleSet M Out ⊆
      (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) := by
  intro p hp
  simp only [Set.mem_iInter, Set.mem_Ici]
  intro n hn
  have hnm : ∀ c, M.numSources c * m ≤ n := fun c ↦
    (Nat.mul_le_mul_right m (Finset.le_sup (Finset.mem_univ c))).trans (hbound.trans hn)
  exact causalCompatibleSet_subset_postselectedInflationSet M Out (lt_of_lt_of_le hn₀ hn) hnm hp

private lemma iInter_subset_closure_of_pos (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (hC : 0 < M.numConfigs) {m n₀ : ℕ} (hn₀ : 0 < n₀) (hm : 2 ≤ m) :
    (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) ⊆
      @closure _ (scenarioMetricSpace M Out hC).toUniformSpace.toTopologicalSpace
        (causalCompatibleSet M Out) := by
  let _ : MetricSpace (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :=
    scenarioMetricSpace M Out hC
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  set R : ℝ := √(convergenceRadicand M Out)
  obtain ⟨N, hN⟩ := exists_nat_ge ((R / (ε / 2)) ^ 2 + 1)
  let n : ℕ := max n₀ N
  have hn₀_le : n₀ ≤ n := le_max_left n₀ N
  have hsqrt_pos : 0 < √(n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ hn₀_le))
  have hp_n : p ∈ postselectedInflationSet M Out n m := by
    simp only [Set.mem_iInter, Set.mem_Ici] at hp
    exact hp n hn₀_le
  have hR_lt : R / √(n : ℝ) < ε / 2 := by
    have hsq_lt : (R / (ε / 2)) ^ 2 < n := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₀ N
      linarith
    have hlt_sqrt : R / (ε / 2) < √(n : ℝ) := Real.lt_sqrt_of_sq_lt hsq_lt
    exact (div_lt_iff₀ hsqrt_pos).mpr
      ((div_lt_iff₀ (half_pos hε)).mp hlt_sqrt |>.trans_eq (mul_comm _ _))
  have hrate := (convergence_rate_nonasymp M Out hC hm hp_n).trans_lt
    (hR_lt.trans (half_lt_self hε))
  have hp2 : p ∈ postselectedInflationSet M Out n 2 :=
    postselectedInflationSet_mono_m M Out hm hp_n
  rw [mem_postselectedInflationSet_iff_LP] at hp2
  rcases hp2 with ⟨hn', _, Λ, _⟩
  obtain ⟨f₀, _⟩ := Λ.support_nonempty
  have hX : (causalCompatibleSet M Out).Nonempty :=
    ⟨fun c ↦ unpostselectedDetPMF M n hn' c f₀,
      unpostselectedDetPMF_mem_causalCompatibleSet M n hn' f₀⟩
  have hf_bdd : BddBelow ((scenarioDist M Out p) '' causalCompatibleSet M Out) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact scenarioDist_nonneg M Out p q⟩
  obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := (csInf_lt_iff hf_bdd (hX.image _)).mp hrate
  exact ⟨q, hq, hy⟩

/-- **Asymptotic convergence corollary**: for
`0 < M.numConfigs`, `2 ≤ m`, and `n₀ := max 1 ((Finset.univ.sup M.numSources) * m)`, the
postselected inflation sets sandwich `causalCompatibleSet M Out` inside its closure under
`scenarioMetricSpace`. -/
theorem corollary_convergence (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (hC : 0 < M.numConfigs) {m : ℕ} (hm : 2 ≤ m) :
    let n₀ := max 1 ((Finset.univ.sup M.numSources) * m)
    causalCompatibleSet M Out ⊆
      (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) ∧
    (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) ⊆
      @closure _ (scenarioMetricSpace M Out hC).toUniformSpace.toTopologicalSpace
        (causalCompatibleSet M Out) := by
  intro n₀
  have hn₀ : 0 < n₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  exact ⟨subset_iInter_of_pos_bound M Out hn₀ (le_max_right 1 _),
    iInter_subset_closure_of_pos M Out hC hn₀ hm⟩

/-- **Asymptotic convergence corollary (, positive-source case)**:
when at least one configuration has `0 < M.numSources c`, the exact threshold
`n₀ := (Finset.univ.sup M.numSources) * m` is strictly positive and yields the sandwiching
inclusion into the metric closure. -/
theorem corollary_convergence_of_pos_sources (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (hC : 0 < M.numConfigs) (hS : ∃ c, 0 < M.numSources c)
    {m : ℕ} (hm : 2 ≤ m) :
    let n₀ := (Finset.univ.sup M.numSources) * m
    causalCompatibleSet M Out ⊆
      (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) ∧
    (⋂ n ∈ Set.Ici n₀, postselectedInflationSet M Out n m) ⊆
      @closure _ (scenarioMetricSpace M Out hC).toUniformSpace.toTopologicalSpace
        (causalCompatibleSet M Out) := by
  intro n₀
  rcases hS with ⟨c₀, hc₀⟩
  have hsup : 0 < Finset.univ.sup M.numSources :=
    lt_of_lt_of_le hc₀ (Finset.le_sup (Finset.mem_univ c₀))
  have hn₀ : 0 < n₀ := Nat.mul_pos hsup (lt_of_lt_of_le (by norm_num) hm)
  exact ⟨subset_iInter_of_pos_bound M Out hn₀ le_rfl,
    iInter_subset_closure_of_pos M Out hC hn₀ hm⟩

end CorollaryConvergence

end Papers.arxiv_2202_04103
