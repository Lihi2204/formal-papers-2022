module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Rate Objective, Fenchel-Legendre Pairwise Infimum, and Optimal KKT Allocation

Formalizes the large-deviations contextual rate objective and its optimal static sampling
allocation in Lean with standard axioms for *Contextual Ranking and Selection with Gaussian
Processes* (`arXiv:2201.07782v1`).

## Main declarations

- `IsSimplexAllocation`, `IsPositiveAllocation`, `isCompact_isSimplexAllocation`,
  `uniformAllocation`: allocation simplices on `K × C`.
- `rateTerm`, `etaRatio`, `suboptimalPairs`, `contextualRate`, `minEtaRatio`,
  `contextualRateExt`: pairwise rate terms, minimax contextual rate objective, and extensions.
- `pairRateObjective`, `pairRateHarmonicMean`, `sInf_pairRateObjective_eq`: Fenchel-Legendre
  two-arm variational infimum over `x₁ ≤ x₂` and unique attainment.
- `IsKKTAllocation`, `optimalAllocation`, `optimalEta`, `optimalRate`,
  `existsUnique_isKKTAllocation`, `isMaxOn_contextualRate_iff_isKKTAllocation`,
  `contextualRate_le_optimalRate`, `contextualRate_eq_optimalRate_iff`: KKT existence, uniqueness,
  and global minimax optimality.
- `tendsto_optimalAllocation_of_asymptotic_kkt`: sequential compactness convergence for asymptotic
  KKT allocation sequences.

## Source correspondence

- Section 4 and Appendix A (,
  eq. `\ref{eq-final-rate-function}`): `rateTerm`, `contextualRate`, `sInf_pairRateObjective_eq`.
- Section 6.2:
  `IsKKTAllocation`, `optimalAllocation`, `existsUnique_isKKTAllocation`,
  `isMaxOn_contextualRate_iff_isKKTAllocation`, `tendsto_optimalAllocation_of_asymptotic_kkt`.

## Formalization Notes

- Appendix A (`main.tex` line 834, ): the Fenchel-Legendre infimum is
  written over `x_{\pi^*(c)} \geq x_k` rather than `x_{\pi^*(c)} \leq x_k`; `(F(\pi^*(c), c),
  F(k, c))` gives infimum `0` on `{x₁ ≥ x₂}` (`sInf_pairRateObjective_ge_eq_zero`), whereas
  `{x₁ ≤ x₂}` gives the positive rate term (`sInf_pairRateObjective_eq`).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2201_07782

/-! ### Allocation simplices on `K × C` -/

section Simplex

variable {K C : Type*}

/-- Nonnegative allocation simplex on `K × C`: nonnegative entries summing to `1`. -/
def IsSimplexAllocation [Fintype K] [Fintype C] (p : K → C → ℝ) : Prop :=
  (∀ k c, 0 ≤ p k c) ∧ ∑ k, ∑ c, p k c = 1

/-- Definitional unfolding of `IsSimplexAllocation`. -/
theorem isSimplexAllocation_def [Fintype K] [Fintype C] (p : K → C → ℝ) :
    IsSimplexAllocation p = ((∀ k c, 0 ≤ p k c) ∧ ∑ k, ∑ c, p k c = 1) := rfl

/-- Characterization of `IsSimplexAllocation`. -/
@[simp, grind =]
theorem isSimplexAllocation_iff [Fintype K] [Fintype C] {p : K → C → ℝ} :
    IsSimplexAllocation p ↔ (∀ k c, 0 ≤ p k c) ∧ ∑ k, ∑ c, p k c = 1 := Iff.rfl

/-- Every coordinate of a simplex allocation is nonnegative. -/
theorem IsSimplexAllocation.nonneg [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsSimplexAllocation p) (k : K) (c : C) : 0 ≤ p k c := hp.1 k c

/-- The entries of a simplex allocation sum to `1`. -/
theorem IsSimplexAllocation.sum_eq_one [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsSimplexAllocation p) : ∑ k, ∑ c, p k c = 1 := hp.2

/-- Every coordinate of a simplex allocation is at most `1`. -/
theorem IsSimplexAllocation.le_one [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsSimplexAllocation p) (k : K) (c : C) : p k c ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact (Finset.single_le_sum (fun c' _ ↦ hp.nonneg k c') (Finset.mem_univ c)).trans
    (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun c' _ ↦ hp.nonneg k' c')
      (Finset.mem_univ k))

/-- Every coordinate of a simplex allocation belongs to `[0, 1]`. -/
theorem IsSimplexAllocation.mem_Icc [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsSimplexAllocation p) (k : K) (c : C) : p k c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg k c, hp.le_one k c⟩

/-- The nonnegative allocation simplex `{p : K → C → ℝ | IsSimplexAllocation p}` is compact. -/
theorem isCompact_isSimplexAllocation [Fintype K] [Fintype C] :
    IsCompact {p : K → C → ℝ | IsSimplexAllocation p} := by
  let box : Set (K → C → ℝ) := Set.univ.pi (fun _ ↦ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1))
  have hbox : IsCompact box :=
    isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  have hclosed : IsClosed {p : K → C → ℝ | IsSimplexAllocation p} := by
    have h1 : IsClosed {p : K → C → ℝ | ∀ k c, 0 ≤ p k c} := by
      have heq : {p : K → C → ℝ | ∀ k c, 0 ≤ p k c} =
          ⋂ k, ⋂ c, (fun p : K → C → ℝ ↦ p k c) ⁻¹' Set.Ici 0 := by ext p; simp
      rw [heq]; exact isClosed_iInter fun k ↦ isClosed_iInter fun c ↦
        isClosed_Ici.preimage ((continuous_apply c).comp (continuous_apply k))
    have h2 : IsClosed {p : K → C → ℝ | ∑ k, ∑ c, p k c = 1} :=
      isClosed_singleton.preimage (continuous_finsetSum _ fun k _ ↦
        continuous_finsetSum _ fun c _ ↦ (continuous_apply c).comp (continuous_apply k))
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed fun _ hp _ _ _ _ ↦ hp.mem_Icc _ _

/-- Strictly positive allocation simplex on `K × C`: strictly positive entries summing to `1`. -/
def IsPositiveAllocation [Fintype K] [Fintype C] (p : K → C → ℝ) : Prop :=
  (∀ k c, 0 < p k c) ∧ ∑ k, ∑ c, p k c = 1

/-- Definitional unfolding of `IsPositiveAllocation`. -/
theorem isPositiveAllocation_def [Fintype K] [Fintype C] (p : K → C → ℝ) :
    IsPositiveAllocation p = ((∀ k c, 0 < p k c) ∧ ∑ k, ∑ c, p k c = 1) := rfl

/-- Characterization of `IsPositiveAllocation`. -/
@[simp, grind =]
theorem isPositiveAllocation_iff [Fintype K] [Fintype C] {p : K → C → ℝ} :
    IsPositiveAllocation p ↔ (∀ k c, 0 < p k c) ∧ ∑ k, ∑ c, p k c = 1 := Iff.rfl

/-- Every coordinate of a positive allocation is strictly positive. -/
theorem IsPositiveAllocation.pos [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsPositiveAllocation p) (k : K) (c : C) : 0 < p k c := hp.1 k c

/-- Every coordinate of a positive allocation is nonnegative. -/
theorem IsPositiveAllocation.nonneg [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsPositiveAllocation p) (k : K) (c : C) : 0 ≤ p k c := (hp.pos k c).le

/-- The entries of a positive allocation sum to `1`. -/
theorem IsPositiveAllocation.sum_eq_one [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsPositiveAllocation p) : ∑ k, ∑ c, p k c = 1 := hp.2

/-- Every positive allocation lies in the nonnegative allocation simplex. -/
theorem IsPositiveAllocation.isSimplexAllocation [Fintype K] [Fintype C] {p : K → C → ℝ}
    (hp : IsPositiveAllocation p) : IsSimplexAllocation p := ⟨hp.nonneg, hp.sum_eq_one⟩

/-- Uniform allocation over `K × C`. -/
noncomputable def uniformAllocation [Fintype K] [Fintype C] : K → C → ℝ :=
  fun _ _ ↦ 1 / ((Fintype.card K : ℝ) * (Fintype.card C : ℝ))

/-- Pointwise evaluation of `uniformAllocation`. -/
@[simp, grind =]
theorem uniformAllocation_apply [Fintype K] [Fintype C] (k : K) (c : C) :
    (uniformAllocation : K → C → ℝ) k c = 1 / ((Fintype.card K : ℝ) * (Fintype.card C : ℝ)) := rfl

/-- On nonempty finite `K` and `C`, `uniformAllocation` is a positive allocation. -/
theorem isPositiveAllocation_uniformAllocation [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] :
    IsPositiveAllocation (uniformAllocation : K → C → ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ _ ↦ div_pos one_pos (mul_pos hK hC), ?_⟩
  simp only [uniformAllocation_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

end Simplex

/-! ### Pairwise rate terms, scaled rate ratios, and minimax objective -/

section RateObjective

variable {K C : Type*}

/-- Pairwise large-deviations rate term for alternative `k` under context `c` at allocation `p`. -/
noncomputable def rateTerm (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    (k : K) (c : C) : ℝ :=
  (F (πStar c) c - F k c) ^ 2 / (2 * (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c))

/-- Definitional unfolding of `rateTerm`. -/
theorem rateTerm_def (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    rateTerm F σSq πStar p = fun k c ↦
      (F (πStar c) c - F k c) ^ 2 / (2 * (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c)) :=
  rfl

/-- Pointwise evaluation of `rateTerm`. -/
@[simp, grind =]
theorem rateTerm_apply (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) (k : K) (c : C) :
    rateTerm F σSq πStar p k c =
      (F (πStar c) c - F k c) ^ 2 / (2 * (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c)) :=
  rfl

/-- Scaled pairwise rate ratio `η(k, c; p)` (twice `rateTerm`). -/
noncomputable def etaRatio (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    (k : K) (c : C) : ℝ :=
  (F (πStar c) c - F k c) ^ 2 / (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c)

/-- Definitional unfolding of `etaRatio`. -/
theorem etaRatio_def (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    etaRatio F σSq πStar p = fun k c ↦
      (F (πStar c) c - F k c) ^ 2 / (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c) := rfl

/-- Pointwise evaluation of `etaRatio`. -/
@[simp, grind =]
theorem etaRatio_apply (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) (k : K) (c : C) :
    etaRatio F σSq πStar p k c =
      (F (πStar c) c - F k c) ^ 2 / (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c) := rfl

/-- `rateTerm` equals half of `etaRatio`. -/
theorem rateTerm_eq_etaRatio_div_two (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    (k : K) (c : C) : rateTerm F σSq πStar p k c = etaRatio F σSq πStar p k c / 2 := by
  rw [rateTerm_apply, etaRatio_apply, div_div, mul_comm _ 2]

/-- `etaRatio` equals twice `rateTerm`. -/
theorem etaRatio_eq_two_mul_rateTerm (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    (k : K) (c : C) : etaRatio F σSq πStar p k c = 2 * rateTerm F σSq πStar p k c := by
  rw [rateTerm_eq_etaRatio_div_two]; ring

/-- Nonnegativity of `etaRatio` for nonnegative variances and weights. -/
theorem etaRatio_nonneg {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} {k : K} {c : C}
    (hσ1 : 0 ≤ σSq (πStar c) c) (hσ2 : 0 ≤ σSq k c) (hp1 : 0 ≤ p (πStar c) c) (hp2 : 0 ≤ p k c) :
    0 ≤ etaRatio F σSq πStar p k c := by rw [etaRatio_apply]; positivity

/-- Strict positivity of `etaRatio` under nonzero reward gap and positive variances and weights. -/
theorem etaRatio_pos {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} {k : K} {c : C}
    (hF : F k c ≠ F (πStar c) c) (hσ1 : 0 < σSq (πStar c) c) (hσ2 : 0 < σSq k c)
    (hp1 : 0 < p (πStar c) c) (hp2 : 0 < p k c) : 0 < etaRatio F σSq πStar p k c := by
  rw [etaRatio_apply]
  have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hF.symm)
  positivity

/-- `etaRatio` is homogeneous of degree `1` in `p`. -/
theorem etaRatio_smul (F σSq : K → C → ℝ) (πStar : C → K) (t : ℝ) (p : K → C → ℝ)
    (k : K) (c : C) :
    etaRatio F σSq πStar (fun k' c' ↦ t * p k' c') k c = t * etaRatio F σSq πStar p k c := by
  simp only [etaRatio_apply]
  by_cases ht : t = 0
  · subst ht; simp
  · have hden : σSq (πStar c) c / (t * p (πStar c) c) + σSq k c / (t * p k c) =
        (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c) / t := by field_simp
    rw [hden, div_div_eq_mul_div, mul_comm _ t, mul_div_assoc]

/-- `rateTerm` is homogeneous of degree `1` in `p`. -/
theorem rateTerm_smul (F σSq : K → C → ℝ) (πStar : C → K) (t : ℝ) (p : K → C → ℝ)
    (k : K) (c : C) :
    rateTerm F σSq πStar (fun k' c' ↦ t * p k' c') k c = t * rateTerm F σSq πStar p k c := by
  rw [rateTerm_eq_etaRatio_div_two, rateTerm_eq_etaRatio_div_two, etaRatio_smul]; ring

private lemma etaRatio_le_mul_left {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    {k : K} {c : C} (hσ1 : 0 < σSq (πStar c) c) (hσ2 : 0 ≤ σSq k c)
    (hp1 : 0 < p (πStar c) c) (hp2 : 0 < p k c) :
    etaRatio F σSq πStar p k c ≤
      ((F (πStar c) c - F k c) ^ 2 / σSq (πStar c) c) * p (πStar c) c := by
  rw [etaRatio_apply]
  have hden := le_add_of_nonneg_right (a := σSq (πStar c) c / p (πStar c) c) (div_nonneg hσ2 hp2.le)
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos hσ1 hp1) hden).trans_eq (by field_simp)

private lemma etaRatio_le_mul_right {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    {k : K} {c : C} (hσ1 : 0 ≤ σSq (πStar c) c) (hσ2 : 0 < σSq k c)
    (hp1 : 0 < p (πStar c) c) (hp2 : 0 < p k c) :
    etaRatio F σSq πStar p k c ≤ ((F (πStar c) c - F k c) ^ 2 / σSq k c) * p k c := by
  rw [etaRatio_apply]
  have hden : σSq k c / p k c ≤ σSq (πStar c) c / p (πStar c) c + σSq k c / p k c :=
    le_add_of_nonneg_left (div_nonneg hσ1 hp1.le)
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos hσ2 hp2) hden).trans_eq (by field_simp)

/-- Continuity of `etaRatio` at strictly positive allocation limits. -/
theorem tendsto_etaRatio_of_pos {F σSq : K → C → ℝ} {πStar : C → K}
    {pHat : ℕ → K → C → ℝ} {q : K → C → ℝ} {k : K} {c : C}
    (hσ1 : 0 < σSq (πStar c) c) (hσ2 : 0 < σSq k c)
    (hq1 : 0 < q (πStar c) c) (hq2 : 0 < q k c)
    (hp1 : Tendsto (fun n ↦ pHat n (πStar c) c) atTop (nhds (q (πStar c) c)))
    (hp2 : Tendsto (fun n ↦ pHat n k c) atTop (nhds (q k c))) :
    Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c) atTop
      (nhds (etaRatio F σSq πStar q k c)) := by
  simp only [etaRatio_apply]
  have hden_ne : σSq (πStar c) c / q (πStar c) c + σSq k c / q k c ≠ 0 := by positivity
  exact tendsto_const_nhds.div
    ((tendsto_const_nhds.div hp1 hq1.ne').add (tendsto_const_nhds.div hp2 hq2.ne')) hden_ne

private lemma tendsto_etaRatio_zero_of_tendsto_zero_left {F σSq : K → C → ℝ} {πStar : C → K}
    {pHat : ℕ → K → C → ℝ} {k : K} {c : C} (hσ1 : 0 < σSq (πStar c) c) (hσ2 : 0 ≤ σSq k c)
    (hp1_pos : ∀ᶠ n in atTop, 0 < pHat n (πStar c) c) (hp2_pos : ∀ᶠ n in atTop, 0 < pHat n k c)
    (hp1_zero : Tendsto (fun n ↦ pHat n (πStar c) c) atTop (nhds 0)) :
    Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c) atTop (nhds 0) := by
  have htop : Tendsto (fun n ↦ ((F (πStar c) c - F k c) ^ 2 / σSq (πStar c) c) *
      pHat n (πStar c) c) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (F (πStar c) c - F k c) ^ 2 / σSq (πStar c) c)).mul
      hp1_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hp1_pos, hp2_pos] with n h1 h2; exact etaRatio_nonneg hσ1.le hσ2 h1.le h2.le
  · filter_upwards [hp1_pos, hp2_pos] with n h1 h2; exact etaRatio_le_mul_left hσ1 hσ2 h1 h2

private lemma tendsto_etaRatio_zero_of_tendsto_zero_right {F σSq : K → C → ℝ} {πStar : C → K}
    {pHat : ℕ → K → C → ℝ} {k : K} {c : C} (hσ1 : 0 ≤ σSq (πStar c) c) (hσ2 : 0 < σSq k c)
    (hp1_pos : ∀ᶠ n in atTop, 0 < pHat n (πStar c) c) (hp2_pos : ∀ᶠ n in atTop, 0 < pHat n k c)
    (hp2_zero : Tendsto (fun n ↦ pHat n k c) atTop (nhds 0)) :
    Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c) atTop (nhds 0) := by
  have htop : Tendsto (fun n ↦ ((F (πStar c) c - F k c) ^ 2 / σSq k c) *
      pHat n k c) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (F (πStar c) c - F k c) ^ 2 / σSq k c)).mul hp2_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hp1_pos, hp2_pos] with n h1 h2; exact etaRatio_nonneg hσ1 hσ2.le h1.le h2.le
  · filter_upwards [hp1_pos, hp2_pos] with n h1 h2; exact etaRatio_le_mul_right hσ1 hσ2 h1 h2

/-- Finset of all suboptimal alternative-context pairs `(k, c)` with `k ≠ πStar c`. -/
def suboptimalPairs [Fintype K] [DecidableEq K] [Fintype C] (πStar : C → K) : Finset (K × C) :=
  (Finset.univ : Finset (K × C)).filter (fun kc ↦ kc.1 ≠ πStar kc.2)

/-- Definitional unfolding of `suboptimalPairs`. -/
theorem suboptimalPairs_def [Fintype K] [DecidableEq K] [Fintype C] (πStar : C → K) :
    suboptimalPairs πStar = (Finset.univ : Finset (K × C)).filter (fun kc ↦ kc.1 ≠ πStar kc.2) :=
  rfl

/-- Membership characterization for `suboptimalPairs`. -/
@[simp, grind =]
theorem mem_suboptimalPairs [Fintype K] [DecidableEq K] [Fintype C] (πStar : C → K)
    (kc : K × C) : kc ∈ suboptimalPairs πStar ↔ kc.1 ≠ πStar kc.2 := by simp [suboptimalPairs_def]

/-- `suboptimalPairs` is nonempty whenever `K` is nontrivial and `C` is nonempty. -/
theorem suboptimalPairs_nonempty [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (πStar : C → K) : (suboptimalPairs πStar).Nonempty :=
  let ⟨c⟩ := ‹Nonempty C›; let ⟨k, hk⟩ := exists_ne (πStar c)
  ⟨(k, c), (mem_suboptimalPairs πStar (k, c)).mpr hk⟩

/-- Contextual minimax large-deviations rate objective `min_{(k, c) : k ≠ π*(c)} G_{(k, c)}(p)`. -/
noncomputable def contextualRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) : ℝ :=
  (suboptimalPairs πStar).inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ rateTerm F σSq πStar p kc.1 kc.2)

/-- Definitional unfolding of `contextualRate`. -/
theorem contextualRate_def [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    contextualRate F σSq πStar p = (suboptimalPairs πStar).inf' (suboptimalPairs_nonempty πStar)
      (fun kc ↦ rateTerm F σSq πStar p kc.1 kc.2) := rfl

/-- Minimum scaled rate ratio `min_{(k, c) : k ≠ π*(c)} η(k, c; p)`. -/
noncomputable def minEtaRatio [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) : ℝ :=
  (suboptimalPairs πStar).inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ etaRatio F σSq πStar p kc.1 kc.2)

/-- Definitional unfolding of `minEtaRatio`. -/
theorem minEtaRatio_def [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    minEtaRatio F σSq πStar p = (suboptimalPairs πStar).inf' (suboptimalPairs_nonempty πStar)
      (fun kc ↦ etaRatio F σSq πStar p kc.1 kc.2) := rfl

/-- `contextualRate` bounds every suboptimal `rateTerm` from below. -/
theorem contextualRate_le [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    {k : K} {c : C} (hk : k ≠ πStar c) :
    contextualRate F σSq πStar p ≤ rateTerm F σSq πStar p k c :=
  Finset.inf'_le _ ((mem_suboptimalPairs πStar (k, c)).mpr hk)

/-- Lower-bound characterization for `contextualRate`. -/
theorem le_contextualRate_iff [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} {r : ℝ} :
    r ≤ contextualRate F σSq πStar p ↔ ∀ k c, k ≠ πStar c → r ≤ rateTerm F σSq πStar p k c := by
  rw [contextualRate_def, Finset.le_inf'_iff]
  exact ⟨fun h k c hk ↦ h (k, c) ((mem_suboptimalPairs πStar (k, c)).mpr hk),
    fun h kc hkc ↦ h kc.1 kc.2 ((mem_suboptimalPairs πStar kc).mp hkc)⟩

/-- `contextualRate` is attained by at least one suboptimal pair `(k, c)`. -/
theorem exists_contextualRate_eq [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    ∃ k c, k ≠ πStar c ∧ contextualRate F σSq πStar p = rateTerm F σSq πStar p k c :=
  let ⟨kc, hkc, heq⟩ := Finset.exists_mem_eq_inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ rateTerm F σSq πStar p kc.1 kc.2)
  ⟨kc.1, kc.2, (mem_suboptimalPairs πStar kc).mp hkc, heq⟩

/-- `minEtaRatio` bounds every suboptimal `etaRatio` from below. -/
theorem minEtaRatio_le [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    {k : K} {c : C} (hk : k ≠ πStar c) :
    minEtaRatio F σSq πStar p ≤ etaRatio F σSq πStar p k c :=
  Finset.inf'_le _ ((mem_suboptimalPairs πStar (k, c)).mpr hk)

/-- `minEtaRatio` is attained by at least one suboptimal pair `(k, c)`. -/
theorem exists_minEtaRatio_eq [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    ∃ k c, k ≠ πStar c ∧ minEtaRatio F σSq πStar p = etaRatio F σSq πStar p k c :=
  let ⟨kc, hkc, heq⟩ := Finset.exists_mem_eq_inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ etaRatio F σSq πStar p kc.1 kc.2)
  ⟨kc.1, kc.2, (mem_suboptimalPairs πStar kc).mp hkc, heq⟩

/-- `minEtaRatio` equals twice `contextualRate`. -/
theorem minEtaRatio_eq_two_mul_contextualRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    minEtaRatio F σSq πStar p = 2 * contextualRate F σSq πStar p := by
  apply le_antisymm
  · obtain ⟨k, c, hk, heq⟩ := exists_contextualRate_eq F σSq πStar p
    rw [heq, ← etaRatio_eq_two_mul_rateTerm]; exact minEtaRatio_le F σSq πStar p hk
  · obtain ⟨k, c, hk, heq⟩ := exists_minEtaRatio_eq F σSq πStar p
    have hle := contextualRate_le F σSq πStar p hk
    rw [rateTerm_eq_etaRatio_div_two, ← heq] at hle; linarith

/-- `contextualRate` equals half of `minEtaRatio`. -/
theorem contextualRate_eq_minEtaRatio_div_two [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    contextualRate F σSq πStar p = minEtaRatio F σSq πStar p / 2 := by
  rw [minEtaRatio_eq_two_mul_contextualRate]; ring

/-- Nonnegative scaling of `minEtaRatio`. -/
theorem minEtaRatio_smul [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) {t : ℝ} (ht : 0 ≤ t)
    (p : K → C → ℝ) :
    minEtaRatio F σSq πStar (fun k c ↦ t * p k c) = t * minEtaRatio F σSq πStar p := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [minEtaRatio_def]
  · apply le_antisymm
    · obtain ⟨k, c, hk, heq⟩ := exists_minEtaRatio_eq F σSq πStar p
      calc minEtaRatio F σSq πStar (fun k' c' ↦ t * p k' c')
          ≤ etaRatio F σSq πStar (fun k' c' ↦ t * p k' c') k c := minEtaRatio_le _ _ _ _ hk
        _ = t * minEtaRatio F σSq πStar p := by rw [etaRatio_smul, heq]
    · obtain ⟨k, c, hk, heq⟩ := exists_minEtaRatio_eq F σSq πStar (fun k' c' ↦ t * p k' c')
      have hmul := mul_le_mul_of_nonneg_left (minEtaRatio_le F σSq πStar p hk) ht_pos.le
      rw [← etaRatio_smul, ← heq] at hmul; exact hmul

/-- Zero-extended `etaRatio` returning `0` if either allocation weight is nonpositive. -/
noncomputable def etaRatioExt (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ)
    (k : K) (c : C) : ℝ :=
  if 0 < p (πStar c) c ∧ 0 < p k c then etaRatio F σSq πStar p k c else 0

/-- `etaRatioExt` agrees with `etaRatio` when both pair weights are positive. -/
@[simp, grind =]
theorem etaRatioExt_eq_etaRatio_of_pos (F σSq : K → C → ℝ) (πStar : C → K) {p : K → C → ℝ}
    {k : K} {c : C} (hp1 : 0 < p (πStar c) c) (hp2 : 0 < p k c) :
    etaRatioExt F σSq πStar p k c = etaRatio F σSq πStar p k c := by simp [etaRatioExt, hp1, hp2]

/-- Zero-extended minimum scaled rate ratio over `suboptimalPairs`. -/
noncomputable def minEtaRatioExt [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) : ℝ :=
  (suboptimalPairs πStar).inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ etaRatioExt F σSq πStar p kc.1 kc.2)

/-- Zero-extended contextual minimax rate objective over `suboptimalPairs`. -/
noncomputable def contextualRateExt [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) : ℝ :=
  minEtaRatioExt F σSq πStar p / 2

/-- `minEtaRatioExt` agrees with `minEtaRatio` on strictly positive allocations. -/
theorem minEtaRatioExt_eq_minEtaRatio_of_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c) : minEtaRatioExt F σSq πStar p = minEtaRatio F σSq πStar p := by
  simp only [minEtaRatioExt, minEtaRatio]; congr 1; ext kc
  exact etaRatioExt_eq_etaRatio_of_pos F σSq πStar (hp _ _) (hp _ _)

/-- `contextualRateExt` equals half of `minEtaRatioExt`. -/
theorem contextualRateExt_eq_minEtaRatioExt_div_two [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    contextualRateExt F σSq πStar p = minEtaRatioExt F σSq πStar p / 2 := rfl

/-- `contextualRateExt` agrees with `contextualRate` on strictly positive allocations. -/
theorem contextualRateExt_eq_contextualRate_of_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) {p : K → C → ℝ}
    (hp : ∀ k c, 0 < p k c) : contextualRateExt F σSq πStar p = contextualRate F σSq πStar p := by
  rw [contextualRateExt, minEtaRatioExt_eq_minEtaRatio_of_pos F σSq πStar hp,
    contextualRate_eq_minEtaRatio_div_two]

end RateObjective

/-! ### Glynn-Juneja Fenchel-Legendre two-arm variational identity -/

section FenchelLegendre

/-- Two-arm quadratic rate function `p₁ (x₁ - F₁)² / (2 σ₁) + p₂ (x₂ - F₂)² / (2 σ₂)`. -/
noncomputable def pairRateObjective (F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  p₁ * (x₁ - F₁) ^ 2 / (2 * σ₁) + p₂ * (x₂ - F₂) ^ 2 / (2 * σ₂)

/-- Definitional unfolding of `pairRateObjective`. -/
theorem pairRateObjective_def (F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ : ℝ) :
    pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ =
      p₁ * (x₁ - F₁) ^ 2 / (2 * σ₁) + p₂ * (x₂ - F₂) ^ 2 / (2 * σ₂) := rfl

/-- Precision-weighted harmonic-mean point minimizing the constrained two-arm objective. -/
noncomputable def pairRateHarmonicMean (F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ) : ℝ :=
  (p₁ / σ₁ * F₁ + p₂ / σ₂ * F₂) / (p₁ / σ₁ + p₂ / σ₂)

/-- Definitional unfolding of `pairRateHarmonicMean`. -/
theorem pairRateHarmonicMean_def (F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ) :
    pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂ =
      (p₁ / σ₁ * F₁ + p₂ / σ₂ * F₂) / (p₁ / σ₁ + p₂ / σ₂) := rfl

/-- Exact orthogonal completing-the-square decomposition of `pairRateObjective`. -/
theorem pairRateObjective_decomp {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (x₁ x₂ : ℝ) :
    pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ =
      ((F₁ - F₂) + (x₂ - x₁)) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) +
        (p₁ / σ₁ * (x₁ - F₁) + p₂ / σ₂ * (x₂ - F₂)) ^ 2 / (2 * (p₁ / σ₁ + p₂ / σ₂)) := by
  simp only [pairRateObjective_def]
  have hden1 : σ₁ / p₁ + σ₂ / p₂ ≠ 0 := by positivity
  have hden2 : p₁ / σ₁ + p₂ / σ₂ ≠ 0 := by positivity
  field_simp; ring

/-- Evaluation of `pairRateObjective` at the precision-weighted harmonic mean. -/
theorem pairRateObjective_harmonicMean {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂) :
    let xStar := pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂
    pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ xStar xStar =
      (F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) := by
  intro xStar
  rw [pairRateObjective_decomp hσ1 hσ2 hp1 hp2 xStar xStar]
  have hden2 : p₁ / σ₁ + p₂ / σ₂ ≠ 0 := by positivity
  have hzero : p₁ / σ₁ * (xStar - F₁) + p₂ / σ₂ * (xStar - F₂) = 0 := by
    simp only [xStar, pairRateHarmonicMean_def]; field_simp; ring
  rw [sub_self, add_zero, hzero, zero_pow (by norm_num), zero_div, add_zero]

/-- Sharp lower bound for `pairRateObjective` over the half-space `x₁ ≤ x₂`. -/
theorem le_pairRateObjective_of_le {F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂)
    (hF : F₂ ≤ F₁) (hx : x₁ ≤ x₂) :
    (F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) ≤
      pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ := by
  rw [pairRateObjective_decomp hσ1 hσ2 hp1 hp2 x₁ x₂]
  have hF0 : 0 ≤ F₁ - F₂ := sub_nonneg.mpr hF
  have hx0 : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hx
  have hden1 : 0 < 2 * (σ₁ / p₁ + σ₂ / p₂) := by positivity
  have h1 := div_le_div_of_nonneg_right
    (by nlinarith : (F₁ - F₂) ^ 2 ≤ ((F₁ - F₂) + (x₂ - x₁)) ^ 2) hden1.le
  have h2 : 0 ≤ (p₁ / σ₁ * (x₁ - F₁) + p₂ / σ₂ * (x₂ - F₂)) ^ 2 / (2 * (p₁ / σ₁ + p₂ / σ₂)) := by
    positivity
  linarith

/-- Unique attainment of the two-arm infimum on `x₁ ≤ x₂` at `pairRateHarmonicMean`. -/
theorem pairRateObjective_eq_iff_eq_harmonicMean {F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂)
    (hF : F₂ ≤ F₁) (hx : x₁ ≤ x₂) :
    pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x₁ x₂ = (F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) ↔
      x₁ = pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂ ∧
        x₂ = pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · rw [pairRateObjective_decomp hσ1 hσ2 hp1 hp2 x₁ x₂] at heq
    have hden1 : 0 < 2 * (σ₁ / p₁ + σ₂ / p₂) := by positivity
    have hden2 : 0 < 2 * (p₁ / σ₁ + p₂ / σ₂) := by positivity
    have hF0 := sub_nonneg.mpr hF; have hx0 := sub_nonneg.mpr hx
    have hterm1 := div_le_div_of_nonneg_right
      (by nlinarith : (F₁ - F₂) ^ 2 ≤ ((F₁ - F₂) + (x₂ - x₁)) ^ 2) hden1.le
    have hterm2 : 0 ≤ (p₁ / σ₁ * (x₁ - F₁) + p₂ / σ₂ * (x₂ - F₂)) ^ 2 /
        (2 * (p₁ / σ₁ + p₂ / σ₂)) := by positivity
    have ht1_eq : ((F₁ - F₂) + (x₂ - x₁)) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) =
        (F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) := by linarith
    have ht2_eq : (p₁ / σ₁ * (x₁ - F₁) + p₂ / σ₂ * (x₂ - F₂)) ^ 2 /
        (2 * (p₁ / σ₁ + p₂ / σ₂)) = 0 := by linarith
    have hsq1_eq : ((F₁ - F₂) + (x₂ - x₁)) ^ 2 = (F₁ - F₂) ^ 2 := by
      have := congrArg (· * (2 * (σ₁ / p₁ + σ₂ / p₂))) ht1_eq; field_simp at this; linarith
    have hxeq : x₁ = x₂ := by
      rcases mul_eq_zero.mp (by nlinarith : (x₂ - x₁) * (2 * (F₁ - F₂) + (x₂ - x₁)) = 0)
        with h0 | h0 <;> linarith
    have hlin_zero := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ht2_eq).resolve_right hden2.ne')
    have hx1 : x₁ = pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂ := by
      rw [← hxeq] at hlin_zero; simp only [pairRateHarmonicMean_def]
      have : p₁ / σ₁ + p₂ / σ₂ ≠ 0 := by positivity
      field_simp at hlin_zero ⊢; linarith
    exact ⟨hx1, hxeq ▸ hx1⟩
  · subst hx1 hx2; exact pairRateObjective_harmonicMean hσ1 hσ2 hp1 hp2

/-- `IsLeast` characterization of the two-arm Fenchel-Legendre infimum on `x₁ ≤ x₂`. -/
theorem isLeast_pairRateObjective {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hF : F₂ ≤ F₁) :
    IsLeast ((fun x : ℝ × ℝ ↦ pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x.1 x.2) ''
        {x : ℝ × ℝ | x.1 ≤ x.2}) ((F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂))) := by
  refine ⟨⟨(pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂, pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂),
      ?_, pairRateObjective_harmonicMean hσ1 hσ2 hp1 hp2⟩,
      fun r ⟨x, hx, hr⟩ ↦ hr ▸ le_pairRateObjective_of_le hσ1 hσ2 hp1 hp2 hF hx⟩
  change pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂ ≤ pairRateHarmonicMean F₁ F₂ σ₁ σ₂ p₁ p₂
  exact le_rfl

/-- Exact `sInf` formula for the two-arm Fenchel-Legendre variational problem over `x₁ ≤ x₂`. -/
theorem sInf_pairRateObjective_eq {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hF : F₂ ≤ F₁) :
    sInf ((fun x : ℝ × ℝ ↦ pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x.1 x.2) ''
        {x : ℝ × ℝ | x.1 ≤ x.2}) = (F₁ - F₂) ^ 2 / (2 * (σ₁ / p₁ + σ₂ / p₂)) :=
  (isLeast_pairRateObjective hσ1 hσ2 hp1 hp2 hF).csInf_eq

/-- On the opposite half-space `{x : ℝ × ℝ | x.2 ≤ x.1}` when `F₂ ≤ F₁`, `pairRateObjective`
has minimum `0` attained at `(F₁, F₂)`. -/
theorem sInf_pairRateObjective_ge_eq_zero {F₁ F₂ σ₁ σ₂ p₁ p₂ : ℝ}
    (hσ1 : 0 < σ₁) (hσ2 : 0 < σ₂) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hF : F₂ ≤ F₁) :
    sInf ((fun x : ℝ × ℝ ↦ pairRateObjective F₁ F₂ σ₁ σ₂ p₁ p₂ x.1 x.2) ''
        {x : ℝ × ℝ | x.2 ≤ x.1}) = 0 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(F₁, F₂), hF, by simp [pairRateObjective_def]⟩, ?_⟩
  rintro r ⟨x, _, rfl⟩; simp only [pairRateObjective_def]; positivity

end FenchelLegendre

/-! ### KKT characterization, existence, and uniqueness -/

section KKT

variable {K C : Type*}

/-- KKT optimality conditions: positive simplex, per-context quadratic balance, and equalized
`etaRatio` within and across all contexts. -/
def IsKKTAllocation [Fintype K] [DecidableEq K] [Fintype C]
    (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) : Prop :=
  IsPositiveAllocation p ∧
  (∀ c, (p (πStar c) c) ^ 2 / σSq (πStar c) c =
    ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c) ∧
  (∀ c k k', k ≠ πStar c → k' ≠ πStar c →
    etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c) ∧
  (∀ c c' k k', k ≠ πStar c → k' ≠ πStar c' →
    etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c')

/-- Definitional unfolding of `IsKKTAllocation`. -/
theorem isKKTAllocation_def [Fintype K] [DecidableEq K] [Fintype C]
    (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    IsKKTAllocation F σSq πStar p = (IsPositiveAllocation p ∧
      (∀ c, (p (πStar c) c) ^ 2 / σSq (πStar c) c =
        ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c) ∧
      (∀ c k k', k ≠ πStar c → k' ≠ πStar c →
        etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c) ∧
      (∀ c c' k k', k ≠ πStar c → k' ≠ πStar c' →
        etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c')) := rfl

/-- Characterization of `IsKKTAllocation`. -/
@[simp, grind =]
theorem isKKTAllocation_iff [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} :
    IsKKTAllocation F σSq πStar p ↔ IsPositiveAllocation p ∧
      (∀ c, (p (πStar c) c) ^ 2 / σSq (πStar c) c =
        ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c) ∧
      (∀ c k k', k ≠ πStar c → k' ≠ πStar c →
        etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c) ∧
      (∀ c c' k k', k ≠ πStar c → k' ≠ πStar c' →
        etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c') := Iff.rfl

/-- Every KKT allocation lies in the positive simplex. -/
theorem IsKKTAllocation.isPositiveAllocation [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    (hp : IsKKTAllocation F σSq πStar p) : IsPositiveAllocation p := hp.1

/-- Per-context variance-weighted quadratic balance of a KKT allocation. -/
theorem IsKKTAllocation.balance [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    (hp : IsKKTAllocation F σSq πStar p) (c : C) :
    (p (πStar c) c) ^ 2 / σSq (πStar c) c =
      ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c := hp.2.1 c

/-- Within-context equalization of `etaRatio` for a KKT allocation. -/
theorem IsKKTAllocation.etaRatio_eq_within [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    (hp : IsKKTAllocation F σSq πStar p) {c : C} {k k' : K}
    (hk : k ≠ πStar c) (hk' : k' ≠ πStar c) :
    etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c := hp.2.2.1 c k k' hk hk'

/-- Global equalization of `etaRatio` across all suboptimal pairs for a KKT allocation. -/
theorem IsKKTAllocation.etaRatio_eq [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ}
    (hp : IsKKTAllocation F σSq πStar p) {c c' : C} {k k' : K}
    (hk : k ≠ πStar c) (hk' : k' ≠ πStar c') :
    etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c' := hp.2.2.2 c c' k k' hk hk'

/-- Constructor for `IsKKTAllocation` from within-context equality and `c ≠ c'` cross equality. -/
theorem isKKTAllocation_of_cross_ne [Fintype K] [DecidableEq K] [Fintype C]
    {F σSq : K → C → ℝ} {πStar : C → K} {p : K → C → ℝ} (hpos : IsPositiveAllocation p)
    (hbal : ∀ c, (p (πStar c) c) ^ 2 / σSq (πStar c) c =
      ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c)
    (hwithin : ∀ c k k', k ≠ πStar c → k' ≠ πStar c →
      etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c)
    (hcross : ∀ c c' k k', c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
      etaRatio F σSq πStar p k c = etaRatio F σSq πStar p k' c') :
    IsKKTAllocation F σSq πStar p := by
  refine ⟨hpos, hbal, hwithin, fun c c' k k' hk hk' ↦ ?_⟩
  by_cases hcc : c = c'
  · subst hcc; exact hwithin c k k' hk hk'
  · exact hcross c c' k k' hcc hk hk'

section PrivateExistence

private lemma erase_nonempty [Fintype K] [DecidableEq K] [Nontrivial K]
    (πStar : C → K) (c : C) : (Finset.univ.erase (πStar c)).Nonempty :=
  let ⟨k, hk⟩ := exists_ne (πStar c); ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩

private noncomputable def ctxThresh [Fintype K] [DecidableEq K] [Nontrivial K]
    (F σSq : K → C → ℝ) (πStar : C → K) (c : C) : ℝ :=
  (Finset.univ.erase (πStar c)).sup' (erase_nonempty πStar c)
    (fun k ↦ σSq (πStar c) c / (F (πStar c) c - F k c) ^ 2)

private lemma ctxThresh_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) (c : C) :
    0 < ctxThresh F σSq πStar c := by
  obtain ⟨k₀, hk₀⟩ := erase_nonempty πStar c
  have hgap : 0 < (F (πStar c) c - F k₀ c) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (hF c k₀ (Finset.mem_erase.mp hk₀).1))
  exact (div_pos (hσ _ c) hgap).trans_le
    (Finset.le_sup' (fun k ↦ σSq (πStar c) c / (F (πStar c) c - F k c) ^ 2) hk₀)

private lemma subDenom_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {c : C} {k : K} (hk : k ≠ πStar c) {t : ℝ} (ht : ctxThresh F σSq πStar c < t) :
    0 < (F (πStar c) c - F k c) ^ 2 - σSq (πStar c) c / t := by
  have hle : σSq (πStar c) c / (F (πStar c) c - F k c) ^ 2 < t :=
    (Finset.le_sup' (fun k' ↦ σSq (πStar c) c / (F (πStar c) c - F k' c) ^ 2)
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).trans_lt ht
  have htpos := (ctxThresh_pos hF hσ c).trans ht
  have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k hk))
  rw [div_lt_iff₀ hgap] at hle; rw [sub_pos, div_lt_iff₀ htpos]; linarith

private noncomputable def subWt (F σSq : K → C → ℝ) (πStar : C → K) (c : C) (k : K) (t : ℝ) : ℝ :=
  σSq k c / ((F (πStar c) c - F k c) ^ 2 - σSq (πStar c) c / t)

private noncomputable def balDiff [Fintype K] [DecidableEq K]
    (F σSq : K → C → ℝ) (πStar : C → K) (c : C) (t : ℝ) : ℝ :=
  t ^ 2 / σSq (πStar c) c -
    ∑ k ∈ Finset.univ.erase (πStar c), (subWt F σSq πStar c k t) ^ 2 / σSq k c

private lemma existsUnique_balDiff_eq_zero [Fintype K] [DecidableEq K] [Nontrivial K]
    {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) (c : C) :
    ∃! t, ctxThresh F σSq πStar c < t ∧ balDiff F σSq πStar c t = 0 := by
  let L := ctxThresh F σSq πStar c
  have hLpos : 0 < L := ctxThresh_pos hF hσ c
  have hσ_best := hσ (πStar c) c
  have hmono : StrictMonoOn (balDiff F σSq πStar c) (Set.Ioi L) := by
    intro t₁ ht₁ t₂ ht₂ ht; have ht₁_pos : 0 < t₁ := hLpos.trans ht₁
    have hLHS : t₁ ^ 2 / σSq (πStar c) c < t₂ ^ 2 / σSq (πStar c) c :=
      div_lt_div_of_pos_right (sq_lt_sq' (by linarith) ht) hσ_best
    have hRHS : ∑ k ∈ Finset.univ.erase (πStar c), (subWt F σSq πStar c k t₂) ^ 2 / σSq k c <
        ∑ k ∈ Finset.univ.erase (πStar c), (subWt F σSq πStar c k t₁) ^ 2 / σSq k c := by
      refine Finset.sum_lt_sum_of_nonempty (erase_nonempty πStar c) fun k hk ↦ ?_
      have hk_ne := (Finset.mem_erase.mp hk).1
      have hd1 := subDenom_pos hF hσ hk_ne ht₁; have hd2 := subDenom_pos hF hσ hk_ne (ht₁.trans ht)
      have hw2_pos : 0 < subWt F σSq πStar c k t₂ := div_pos (hσ k c) hd2
      have hdiv := div_lt_div_of_pos_left hσ_best ht₁_pos ht
      have hw_lt : subWt F σSq πStar c k t₂ < subWt F σSq πStar c k t₁ :=
        div_lt_div_of_pos_left (hσ k c) hd1 (by linarith)
      exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) hw_lt) (hσ k c)
    simp only [balDiff]; linarith
  have hcont : ContinuousOn (balDiff F σSq πStar c) (Set.Ioi L) := by
    refine ((continuous_pow 2).div_const _).continuousOn.sub
      (continuousOn_finsetSum _ fun k hk ↦ ?_)
    have hk_ne := (Finset.mem_erase.mp hk).1
    exact ((continuousOn_const.div (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id fun t ht ↦ (hLpos.trans ht).ne'))
      fun t ht ↦ (subDenom_pos hF hσ hk_ne ht).ne').pow 2).div_const _
  obtain ⟨k₀, hk₀_mem, hL_eq⟩ := Finset.exists_mem_eq_sup' (erase_nonempty πStar c)
    (fun k ↦ σSq (πStar c) c / (F (πStar c) c - F k c) ^ 2)
  have hk₀_ne := (Finset.mem_erase.mp hk₀_mem).1
  have hgap₀ : 0 < (F (πStar c) c - F k₀ c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k₀ hk₀_ne))
  have hL_eq' : L = σSq (πStar c) c / (F (πStar c) c - F k₀ c) ^ 2 := by
    dsimp only [L, ctxThresh]; exact hL_eq
  let R : ℝ := σSq k₀ c * L ^ 2 / (4 * σSq (πStar c) c)
  have hR_pos : 0 < R :=
    div_pos (mul_pos (hσ k₀ c) (sq_pos_of_pos hLpos)) (mul_pos (by norm_num) hσ_best)
  let ε : ℝ := min L (min (1 / 2) (R / 2))
  have hε_pos : 0 < ε := lt_min hLpos (lt_min (by norm_num) (half_pos hR_pos))
  have hε_leL : ε ≤ L := min_le_left _ _
  have hε_leHalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leR : ε ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_sq_lt : ε ^ 2 < R := by nlinarith
  let a : ℝ := L + ε
  have ha_gt : L < a := by linarith
  have ha_neg : balDiff F σSq πStar c a < 0 := by
    have hLHS : a ^ 2 / σSq (πStar c) c ≤ 4 * L ^ 2 / σSq (πStar c) c :=
      (div_le_div_of_nonneg_right (by nlinarith : a ^ 2 ≤ (2 * L) ^ 2) hσ_best.le).trans_eq
        (by ring)
    have hgap_eq : (F (πStar c) c - F k₀ c) ^ 2 = σSq (πStar c) c / L := by
      rw [eq_div_iff hLpos.ne']; rw [eq_div_iff hgap₀.ne'] at hL_eq'; linarith
    have hdenom_eq : (F (πStar c) c - F k₀ c) ^ 2 - σSq (πStar c) c / a =
        σSq (πStar c) c * ε / (L * a) := by
      rw [hgap_eq]; have := (hLpos.trans ha_gt).ne'; have := hLpos.ne'
      dsimp only [a]; field_simp; ring
    have hden_pos : 0 < σSq (πStar c) c * ε / (L * a) := by positivity
    have hw_eq : (subWt F σSq πStar c k₀ a) ^ 2 / σSq k₀ c =
        σSq k₀ c * (L * a) ^ 2 / (σSq (πStar c) c * ε) ^ 2 := by
      simp only [subWt, hdenom_eq]; have := (hσ k₀ c).ne'; field_simp
    have hLL_lt : L * L < L * a := mul_lt_mul_of_pos_left ha_gt hLpos
    have hLL_pos : 0 < L * L := mul_pos hLpos hLpos
    have hbound1 : σSq k₀ c * (L * L) ^ 2 / (σSq (πStar c) c * ε) ^ 2 <
        σSq k₀ c * (L * a) ^ 2 / (σSq (πStar c) c * ε) ^ 2 :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hLL_lt) (hσ k₀ c)) (by positivity)
    have hbound2 : 4 * L ^ 2 / σSq (πStar c) c <
        σSq k₀ c * (L * L) ^ 2 / (σSq (πStar c) c * ε) ^ 2 := by
      rw [div_lt_div_iff₀ hσ_best (by positivity)]
      have hR' : 4 * σSq (πStar c) c * ε ^ 2 < σSq k₀ c * L ^ 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * σSq (πStar c) c)).mp hε_sq_lt; linarith
      calc 4 * L ^ 2 * (σSq (πStar c) c * ε) ^ 2
          = (L ^ 2 * σSq (πStar c) c) * (4 * σSq (πStar c) c * ε ^ 2) := by ring
        _ < (L ^ 2 * σSq (πStar c) c) * (σSq k₀ c * L ^ 2) :=
            mul_lt_mul_of_pos_left hR' (by positivity)
        _ = σSq k₀ c * (L * L) ^ 2 * σSq (πStar c) c := by ring
    have hRHS := Finset.single_le_sum (f := fun k ↦ (subWt F σSq πStar c k a) ^ 2 / σSq k c)
      (fun k _ ↦ div_nonneg (sq_nonneg _) (hσ k c).le) hk₀_mem
    have hterm_gt : 4 * L ^ 2 / σSq (πStar c) c < (subWt F σSq πStar c k₀ a) ^ 2 / σSq k₀ c := by
      rw [hw_eq]; exact hbound2.trans hbound1
    simp only [balDiff]; linarith
  let M : ℝ := ∑ k ∈ Finset.univ.erase (πStar c),
    (2 * σSq k c / (F (πStar c) c - F k c) ^ 2) ^ 2 / σSq k c
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hσ k c).le
  let b : ℝ := max (2 * L) (max 1 (σSq (πStar c) c * M + 1))
  have hb_ge1 : 1 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb_ge2L : 2 * L ≤ b := le_max_left _ _
  have hb_gt : L < b := by linarith
  have hb_geM : σSq (πStar c) c * M + 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hb_pos : 0 < balDiff F σSq πStar c b := by
    have hLHS : M < b ^ 2 / σSq (πStar c) c := by
      rw [lt_div_iff₀ hσ_best]
      have hb_sq : b ≤ b ^ 2 := by nlinarith
      linarith
    have hRHS : ∑ k ∈ Finset.univ.erase (πStar c), (subWt F σSq πStar c k b) ^ 2 / σSq k c ≤ M := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ne := (Finset.mem_erase.mp hk).1
      have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k hk_ne))
      have hbound : σSq (πStar c) c / (F (πStar c) c - F k c) ^ 2 ≤ L :=
        Finset.le_sup' (fun k' ↦ σSq (πStar c) c / (F (πStar c) c - F k' c) ^ 2) hk
      have hdiv_le : σSq (πStar c) c / b ≤ (F (πStar c) c - F k c) ^ 2 / 2 := by
        refine (div_le_div_of_nonneg_left hσ_best.le (by linarith) hb_ge2L).trans ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; rw [div_le_iff₀ hgap] at hbound; linarith
      have hd_ge : (F (πStar c) c - F k c) ^ 2 / 2 ≤
          (F (πStar c) c - F k c) ^ 2 - σSq (πStar c) c / b := by linarith
      have hw_pos : 0 < subWt F σSq πStar c k b :=
        div_pos (hσ k c) (subDenom_pos hF hσ hk_ne hb_gt)
      have hw_le : subWt F σSq πStar c k b ≤ 2 * σSq k c / (F (πStar c) c - F k c) ^ 2 :=
        (div_le_div_of_nonneg_left (hσ k c).le (half_pos hgap) hd_ge).trans_eq
          (by rw [div_div_eq_mul_div, mul_comm _ 2])
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hw_le) (hσ k c).le
    simp only [balDiff]; linarith
  have hab : a ≤ b := by by_contra hba; have := hmono hb_gt ha_gt (lt_of_not_ge hba); linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hab
    (hcont.mono fun _ ht ↦ ha_gt.trans_le ht.1) ⟨ha_neg.le, hb_pos.le⟩
  refine ⟨t, ⟨ha_gt.trans_le ht_mem.1, ht_eq⟩, fun t' ⟨ht'_gt, ht'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have := hmono ht'_gt (ha_gt.trans_le ht_mem.1) hlt; linarith
  · rfl
  · have := hmono (ha_gt.trans_le ht_mem.1) ht'_gt hgt; linarith

private lemma existsUnique_isKKTAllocation_aux [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    ∃! p, IsKKTAllocation F σSq πStar p := by
  choose tBest htBest_prop htBest_uniq using fun c ↦ existsUnique_balDiff_eq_zero hF hσ c
  let w : K → C → ℝ := fun k c ↦
    if k = πStar c then tBest c else subWt F σSq πStar c k (tBest c)
  have hw_pos : ∀ k c, 0 < w k c := fun k c ↦ by
    by_cases hk : k = πStar c
    · simp only [w, hk, ↓reduceIte]; exact (ctxThresh_pos hF hσ c).trans (htBest_prop c).1
    · simp only [w, hk, ↓reduceIte]
      exact div_pos (hσ k c) (subDenom_pos hF hσ hk (htBest_prop c).1)
  have hw_eta : ∀ c k, k ≠ πStar c → etaRatio F σSq πStar w k c = 1 := fun c k hk ↦ by
    have hd_pos := subDenom_pos hF hσ hk (htBest_prop c).1
    have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k hk))
    have ht_pos := (ctxThresh_pos hF hσ c).trans (htBest_prop c).1
    have hw_best : w (πStar c) c = tBest c := by simp [w]
    have hw_k : w k c = subWt F σSq πStar c k (tBest c) := by simp [w, hk]
    rw [etaRatio_apply, hw_best, hw_k]; simp only [subWt]
    have := (hσ k c).ne'; have := (hσ (πStar c) c).ne'; field_simp; ring
  have hw_bal : ∀ c, (w (πStar c) c) ^ 2 / σSq (πStar c) c =
      ∑ k ∈ Finset.univ.erase (πStar c), (w k c) ^ 2 / σSq k c := fun c ↦ by
    have hsum : ∑ k ∈ Finset.univ.erase (πStar c), (w k c) ^ 2 / σSq k c =
        ∑ k ∈ Finset.univ.erase (πStar c), (subWt F σSq πStar c k (tBest c)) ^ 2 / σSq k c :=
      Finset.sum_congr rfl fun k hk ↦ by simp [w, (Finset.mem_erase.mp hk).1]
    have hdiff := (htBest_prop c).2; simp only [balDiff] at hdiff
    have hw_best : w (πStar c) c = tBest c := by simp [w]
    rw [hw_best, hsum]; linarith
  let W : ℝ := ∑ k, ∑ c, w k c
  have hW_pos : 0 < W := by
    obtain ⟨c₀⟩ := ‹Nonempty C›
    exact Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun c _ ↦ (hw_pos k c).le)
      ⟨πStar c₀, Finset.mem_univ _, Finset.sum_pos (fun c _ ↦ hw_pos _ c) ⟨c₀, Finset.mem_univ c₀⟩⟩
  let pStar : K → C → ℝ := fun k c ↦ (1 / W) * w k c
  have hpStar_kkt : IsKKTAllocation F σSq πStar pStar := by
    refine ⟨⟨fun k c ↦ mul_pos (one_div_pos.mpr hW_pos) (hw_pos k c), ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [pStar]; simp_rw [← Finset.mul_sum]; exact one_div_mul_cancel hW_pos.ne'
    · intro c
      have hLHS : (pStar (πStar c) c) ^ 2 / σSq (πStar c) c =
          (1 / W) ^ 2 * ((w (πStar c) c) ^ 2 / σSq (πStar c) c) := by simp only [pStar]; ring
      have hRHS : ∑ k ∈ Finset.univ.erase (πStar c), (pStar k c) ^ 2 / σSq k c =
          (1 / W) ^ 2 * ∑ k ∈ Finset.univ.erase (πStar c), (w k c) ^ 2 / σSq k c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [pStar]; ring
      rw [hLHS, hRHS, hw_bal c]
    · intro c k k' hk hk'; simp only [pStar, etaRatio_smul, hw_eta c k hk, hw_eta c k' hk']
    · intro c c' k k' hk hk'; simp only [pStar, etaRatio_smul, hw_eta c k hk, hw_eta c' k' hk']
  refine ⟨pStar, hpStar_kkt, fun p hp ↦ ?_⟩
  obtain ⟨c₀⟩ := ‹Nonempty C›; obtain ⟨k₀, hk₀⟩ := exists_ne (πStar c₀)
  let η : ℝ := etaRatio F σSq πStar p k₀ c₀
  have hη_pos := etaRatio_pos (hF c₀ k₀ hk₀).ne (hσ _ _) (hσ _ _)
    (hp.isPositiveAllocation.pos _ _) (hp.isPositiveAllocation.pos _ _)
  let u : K → C → ℝ := fun k c ↦ (1 / η) * p k c
  have hu_pos : ∀ k c, 0 < u k c :=
    fun k c ↦ mul_pos (one_div_pos.mpr hη_pos) (hp.isPositiveAllocation.pos k c)
  have hu_eta : ∀ c k, k ≠ πStar c → etaRatio F σSq πStar u k c = 1 := fun c k hk ↦ by
    rw [etaRatio_smul, hp.etaRatio_eq hk hk₀]; exact one_div_mul_cancel hη_pos.ne'
  have hu_best_gt : ∀ c, ctxThresh F σSq πStar c < u (πStar c) c := fun c ↦ by
    rw [ctxThresh, Finset.sup'_lt_iff]; intro k hk_mem
    have hk_ne := (Finset.mem_erase.mp hk_mem).1
    have h1 := hu_eta c k hk_ne; rw [etaRatio_apply] at h1
    have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k hk_ne))
    have hden_pos := add_pos (div_pos (hσ (πStar c) c) (hu_pos (πStar c) c))
      (div_pos (hσ k c) (hu_pos k c))
    have hsum_eq : (F (πStar c) c - F k c) ^ 2 =
        σSq (πStar c) c / u (πStar c) c + σSq k c / u k c := by
      have h1' := (div_eq_iff hden_pos.ne').mp h1; linarith
    have huk := div_pos (hσ k c) (hu_pos k c)
    have hlt : σSq (πStar c) c / u (πStar c) c < (F (πStar c) c - F k c) ^ 2 := by linarith
    rw [div_lt_iff₀ (hu_pos (πStar c) c)] at hlt; rw [div_lt_iff₀ hgap]; linarith
  have hu_sub_eq : ∀ c k, k ≠ πStar c → u k c = subWt F σSq πStar c k (u (πStar c) c) :=
    fun c k hk ↦ by
    have h1 := hu_eta c k hk; rw [etaRatio_apply] at h1
    have hden_pos := add_pos (div_pos (hσ (πStar c) c) (hu_pos (πStar c) c))
      (div_pos (hσ k c) (hu_pos k c))
    have hsum_eq : (F (πStar c) c - F k c) ^ 2 =
        σSq (πStar c) c / u (πStar c) c + σSq k c / u k c := by
      have h1' := (div_eq_iff hden_pos.ne').mp h1; linarith
    simp only [subWt]; rw [eq_div_iff (subDenom_pos hF hσ hk (hu_best_gt c)).ne']
    calc u k c * ((F (πStar c) c - F k c) ^ 2 - σSq (πStar c) c / u (πStar c) c)
        = u k c * (σSq k c / u k c) := by rw [hsum_eq]; ring
      _ = σSq k c := mul_div_cancel₀ _ (hu_pos k c).ne'
  have hu_best_eq : ∀ c, u (πStar c) c = tBest c := fun c ↦ by
    apply htBest_uniq c (u (πStar c) c) ⟨hu_best_gt c, ?_⟩
    simp only [balDiff]
    have hLHS : (u (πStar c) c) ^ 2 / σSq (πStar c) c =
        (1 / η) ^ 2 * ((p (πStar c) c) ^ 2 / σSq (πStar c) c) := by simp only [u]; ring
    have hRHS : ∑ k ∈ Finset.univ.erase (πStar c),
        (subWt F σSq πStar c k (u (πStar c) c)) ^ 2 / σSq k c =
        (1 / η) ^ 2 * ∑ k ∈ Finset.univ.erase (πStar c), (p k c) ^ 2 / σSq k c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← hu_sub_eq c k (Finset.mem_erase.mp hk).1]; simp only [u]; ring
    rw [hLHS, hRHS, hp.balance c, sub_self]
  have hu_eq_w : ∀ k c, u k c = w k c := fun k c ↦ by
    by_cases hk : k = πStar c
    · subst hk; simp [w, hu_best_eq c]
    · simp [w, hk, hu_sub_eq c k hk, hu_best_eq c]
  have hη_eq : η = 1 / W := by
    have hsum_u : ∑ k, ∑ c, u k c = 1 / η := by
      dsimp only [u]; simp_rw [← Finset.mul_sum]
      rw [hp.isPositiveAllocation.sum_eq_one, mul_one]
    have hinv : 1 / η = W :=
      hsum_u.symm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ hu_eq_w k c)
    calc η = 1 / (1 / η) := (one_div_one_div η).symm
      _ = 1 / W := by rw [hinv]
  ext k c
  have hp_eq : p k c = η * u k c := by
    dsimp only [u]; rw [← mul_assoc, mul_one_div_cancel hη_pos.ne', one_mul]
  rw [hp_eq, hu_eq_w k c, hη_eq]

end PrivateExistence

/-- Existence and uniqueness of the KKT allocation. -/
theorem existsUnique_isKKTAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    ∃! p, IsKKTAllocation F σSq πStar p := existsUnique_isKKTAllocation_aux hF hσ

/-- The unique optimal static allocation maximizing the contextual rate function. -/
noncomputable def optimalAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) : K → C → ℝ :=
  Classical.choose (existsUnique_isKKTAllocation F σSq πStar hF hσ).exists

/-- The common optimal scaled rate ratio `η*` achieved by `optimalAllocation`. -/
noncomputable def optimalEta [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) : ℝ :=
  minEtaRatio F σSq πStar (optimalAllocation F σSq πStar hF hσ)

/-- The optimal contextual minimax large-deviations rate `G* = η* / 2`. -/
noncomputable def optimalRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) : ℝ :=
  contextualRate F σSq πStar (optimalAllocation F σSq πStar hF hσ)

/-- `optimalAllocation` satisfies `IsKKTAllocation`. -/
theorem isKKTAllocation_optimalAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    IsKKTAllocation F σSq πStar (optimalAllocation F σSq πStar hF hσ) :=
  Classical.choose_spec (existsUnique_isKKTAllocation F σSq πStar hF hσ).exists

/-- `optimalAllocation` is a strictly positive simplex allocation. -/
theorem isPositiveAllocation_optimalAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    IsPositiveAllocation (optimalAllocation F σSq πStar hF hσ) :=
  (isKKTAllocation_optimalAllocation F σSq πStar hF hσ).isPositiveAllocation

/-- Every KKT allocation equals `optimalAllocation`. -/
theorem eq_optimalAllocation_of_isKKTAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsKKTAllocation F σSq πStar p) :
    p = optimalAllocation F σSq πStar hF hσ :=
  (existsUnique_isKKTAllocation F σSq πStar hF hσ).unique hp
    (isKKTAllocation_optimalAllocation F σSq πStar hF hσ)

/-- `optimalRate` equals half of `optimalEta`. -/
theorem optimalRate_eq_optimalEta_div_two [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    optimalRate F σSq πStar hF hσ = optimalEta F σSq πStar hF hσ / 2 :=
  contextualRate_eq_minEtaRatio_div_two F σSq πStar _

/-- At `optimalAllocation`, every suboptimal pair achieves `etaRatio = optimalEta`. -/
theorem etaRatio_optimalAllocation_eq_optimalEta [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {k : K} {c : C} (hk : k ≠ πStar c) :
    etaRatio F σSq πStar (optimalAllocation F σSq πStar hF hσ) k c =
      optimalEta F σSq πStar hF hσ := by
  obtain ⟨k₀, c₀, hk₀, heq⟩ :=
    exists_minEtaRatio_eq F σSq πStar (optimalAllocation F σSq πStar hF hσ)
  rw [optimalEta, heq]
  exact (isKKTAllocation_optimalAllocation F σSq πStar hF hσ).etaRatio_eq hk hk₀

/-- At `optimalAllocation`, every suboptimal pair achieves `rateTerm = optimalRate`. -/
theorem rateTerm_optimalAllocation_eq_optimalRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {k : K} {c : C} (hk : k ≠ πStar c) :
    rateTerm F σSq πStar (optimalAllocation F σSq πStar hF hσ) k c =
      optimalRate F σSq πStar hF hσ := by
  rw [rateTerm_eq_etaRatio_div_two, optimalRate_eq_optimalEta_div_two,
    etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk]

/-- `optimalEta` is strictly positive. -/
theorem optimalEta_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    0 < optimalEta F σSq πStar hF hσ := by
  obtain ⟨c⟩ := ‹Nonempty C›; obtain ⟨k, hk⟩ := exists_ne (πStar c)
  rw [← etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk]
  have hpos := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  exact etaRatio_pos (hF c k hk).ne (hσ _ _) (hσ _ _) (hpos.pos _ _) (hpos.pos _ _)

/-- `optimalRate` is strictly positive. -/
theorem optimalRate_pos [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c) :
    0 < optimalRate F σSq πStar hF hσ := by
  rw [optimalRate_eq_optimalEta_div_two]
  exact div_pos (optimalEta_pos F σSq πStar hF hσ) (by norm_num)

end KKT

/-! ### Global minimax optimality and strict uniqueness -/

section GlobalOptimality

variable {K C : Type*}

private lemma sq_mul_inv_sub_add_sub_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ^ 2 * (1 / x - 1 / y) + (x - y) = (x - y) ^ 2 / x := by field_simp; ring

/-- Any positive allocation whose `minEtaRatio` is at least `optimalEta` equals
`optimalAllocation`. -/
theorem eq_optimalAllocation_of_optimalEta_le_minEtaRatio [Fintype K] [DecidableEq K]
    [Nontrivial K] [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsPositiveAllocation p)
    (hle : optimalEta F σSq πStar hF hσ ≤ minEtaRatio F σSq πStar p) :
    p = optimalAllocation F σSq πStar hF hσ := by
  let pStar := optimalAllocation F σSq πStar hF hσ
  have hpStar_kkt := isKKTAllocation_optimalAllocation F σSq πStar hF hσ
  have hpStar_pos := hpStar_kkt.isPositiveAllocation
  have hpair_le : ∀ c k, k ≠ πStar c →
      σSq (πStar c) c * (1 / p (πStar c) c - 1 / pStar (πStar c) c) +
        σSq k c * (1 / p k c - 1 / pStar k c) ≤ 0 := fun c k hk ↦ by
    have heta_le : etaRatio F σSq πStar pStar k c ≤ etaRatio F σSq πStar p k c := by
      rw [etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk]
      exact hle.trans (minEtaRatio_le F σSq πStar p hk)
    rw [etaRatio_apply, etaRatio_apply] at heta_le
    have hgap : 0 < (F (πStar c) c - F k c) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hF c k hk))
    have hden_p := add_pos (div_pos (hσ (πStar c) c) (hp.pos (πStar c) c))
      (div_pos (hσ k c) (hp.pos k c))
    have hden_ps := add_pos (div_pos (hσ (πStar c) c) (hpStar_pos.pos (πStar c) c))
      (div_pos (hσ k c) (hpStar_pos.pos k c))
    rw [div_le_div_iff₀ hden_ps hden_p] at heta_le
    have hinv : σSq (πStar c) c / p (πStar c) c + σSq k c / p k c ≤
        σSq (πStar c) c / pStar (πStar c) c + σSq k c / pStar k c := by nlinarith
    calc σSq (πStar c) c * (1 / p (πStar c) c - 1 / pStar (πStar c) c) +
          σSq k c * (1 / p k c - 1 / pStar k c)
        = (σSq (πStar c) c / p (πStar c) c + σSq k c / p k c) -
            (σSq (πStar c) c / pStar (πStar c) c + σSq k c / pStar k c) := by ring
      _ ≤ 0 := sub_nonpos.mpr hinv
  have hctx_le : ∀ c, ∑ k : K, (pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c) ≤ 0 := fun c ↦ by
    have hsum_erase : ∑ k ∈ Finset.univ.erase (πStar c),
        ((pStar k c) ^ 2 / σSq k c * σSq (πStar c) c *
          (1 / p (πStar c) c - 1 / pStar (πStar c) c) +
        (pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c)) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hk_ne := (Finset.mem_erase.mp hk).1
      have hlam : 0 < (pStar k c) ^ 2 / σSq k c :=
        div_pos (sq_pos_of_pos (hpStar_pos.pos k c)) (hσ k c)
      have hσ_ne := (hσ k c).ne'
      calc (pStar k c) ^ 2 / σSq k c * σSq (πStar c) c *
            (1 / p (πStar c) c - 1 / pStar (πStar c) c) +
            (pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c)
          = (pStar k c) ^ 2 / σSq k c * (σSq (πStar c) c *
              (1 / p (πStar c) c - 1 / pStar (πStar c) c) +
              σSq k c * (1 / p k c - 1 / pStar k c)) := by field_simp
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le (hpair_le c k hk_ne)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← hpStar_kkt.balance c] at hsum_erase
    rw [div_mul_cancel₀ _ (hσ (πStar c) c).ne', Finset.add_sum_erase Finset.univ
      (fun k ↦ (pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c))
      (Finset.mem_univ (πStar c))] at hsum_erase
    exact hsum_erase
  have hsq_le : ∑ k : K, ∑ c : C, (p k c - pStar k c) ^ 2 / p k c ≤ 0 := by
    have hsum1 : ∑ k : K, ∑ c : C, (pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c) ≤ 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_nonpos fun c _ ↦ hctx_le c
    have hsum2 : ∑ k : K, ∑ c : C, (p k c - pStar k c) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [hp.sum_eq_one, hpStar_pos.sum_eq_one, sub_self]
    have heq : ∑ k : K, ∑ c : C, (p k c - pStar k c) ^ 2 / p k c =
        ∑ k : K, ∑ c : C, ((pStar k c) ^ 2 * (1 / p k c - 1 / pStar k c) + (p k c - pStar k c)) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
        (sq_mul_inv_sub_add_sub_eq (hp.pos k c).ne' (hpStar_pos.pos k c).ne').symm
    rw [heq]; simp_rw [Finset.sum_add_distrib]; linarith
  have hsq_zero : ∑ k : K, ∑ c : C, (p k c - pStar k c) ^ 2 / p k c = 0 :=
    le_antisymm hsq_le (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun c _ ↦
      div_nonneg (sq_nonneg _) (hp.nonneg k c))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun c _ ↦
    div_nonneg (sq_nonneg _) (hp.nonneg k c))] at hsq_zero
  ext k c
  have hc_zero := hsq_zero k (Finset.mem_univ k)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦
    div_nonneg (sq_nonneg _) (hp.nonneg k c'))] at hc_zero
  have hsq := (div_eq_zero_iff.mp (hc_zero c (Finset.mem_univ c))).resolve_right (hp.pos k c).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Global minimax upper bound on `minEtaRatio` over positive allocations. -/
theorem minEtaRatio_le_optimalEta [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsPositiveAllocation p) :
    minEtaRatio F σSq πStar p ≤ optimalEta F σSq πStar hF hσ := by
  by_contra hlt
  have heq := eq_optimalAllocation_of_optimalEta_le_minEtaRatio hF hσ hp (lt_of_not_ge hlt).le
  rw [heq] at hlt; exact hlt (le_refl _)

/-- Global minimax upper bound on `contextualRate` over positive allocations. -/
theorem contextualRate_le_optimalRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsPositiveAllocation p) :
    contextualRate F σSq πStar p ≤ optimalRate F σSq πStar hF hσ := by
  rw [contextualRate_eq_minEtaRatio_div_two, optimalRate_eq_optimalEta_div_two]
  exact div_le_div_of_nonneg_right (minEtaRatio_le_optimalEta hF hσ hp) (by norm_num)

/-- Strict uniqueness of the global maximizer over `IsPositiveAllocation`. -/
theorem contextualRate_eq_optimalRate_iff [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsPositiveAllocation p) :
    contextualRate F σSq πStar p = optimalRate F σSq πStar hF hσ ↔
      p = optimalAllocation F σSq πStar hF hσ := by
  constructor
  · intro heq; apply eq_optimalAllocation_of_optimalEta_le_minEtaRatio hF hσ hp
    rw [minEtaRatio_eq_two_mul_contextualRate, heq, optimalRate_eq_optimalEta_div_two]; linarith
  · intro heq; rw [heq]; rfl

/-- Equivalence between global minimax optimality over `IsPositiveAllocation` and
`IsKKTAllocation`. -/
theorem isMaxOn_contextualRate_iff_isKKTAllocation [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsPositiveAllocation p) :
    (∀ q, IsPositiveAllocation q →
        contextualRate F σSq πStar q ≤ contextualRate F σSq πStar p) ↔
      IsKKTAllocation F σSq πStar p := by
  constructor
  · intro hmax
    have hge := hmax _ (isPositiveAllocation_optimalAllocation F σSq πStar hF hσ)
    have hle := contextualRate_le_optimalRate hF hσ hp
    rw [(contextualRate_eq_optimalRate_iff hF hσ hp).mp (le_antisymm hle hge)]
    exact isKKTAllocation_optimalAllocation F σSq πStar hF hσ
  · intro hkkt q hq
    rw [eq_optimalAllocation_of_isKKTAllocation hF hσ hkkt]
    exact contextualRate_le_optimalRate hF hσ hq

/-- Any simplex allocation achieving `optimalEta ≤ minEtaRatioExt` equals `optimalAllocation`. -/
theorem eq_optimalAllocation_of_optimalEta_le_minEtaRatioExt [Fintype K] [DecidableEq K]
    [Nontrivial K] [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsSimplexAllocation p)
    (hle : optimalEta F σSq πStar hF hσ ≤ minEtaRatioExt F σSq πStar p) :
    p = optimalAllocation F σSq πStar hF hσ := by
  have hη_pos := optimalEta_pos F σSq πStar hF hσ
  have hpos_entries : ∀ k c, 0 < p k c := fun k c ↦ by
    by_contra hle0
    obtain ⟨k', hk', hzero⟩ : ∃ k', k' ≠ πStar c ∧ etaRatioExt F σSq πStar p k' c = 0 := by
      by_cases hk : k = πStar c
      · obtain ⟨k', hk'⟩ := exists_ne (πStar c)
        refine ⟨k', hk', ?_⟩; simp only [etaRatioExt]; split_ifs with h
        · exact absurd (hk ▸ h.1) hle0
        · rfl
      · refine ⟨k, hk, ?_⟩; simp only [etaRatioExt]; split_ifs with h
        · exact absurd h.2 hle0
        · rfl
    have := hη_pos.trans_le
      (hle.trans (Finset.inf'_le _ ((mem_suboptimalPairs πStar (k', c)).mpr hk')))
    linarith
  rw [minEtaRatioExt_eq_minEtaRatio_of_pos F σSq πStar hpos_entries] at hle
  exact eq_optimalAllocation_of_optimalEta_le_minEtaRatio hF hσ ⟨hpos_entries, hp.sum_eq_one⟩ hle

/-- Global minimax upper bound for `contextualRateExt` over the closed simplex. -/
theorem contextualRateExt_le_optimalRate [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsSimplexAllocation p) :
    contextualRateExt F σSq πStar p ≤ optimalRate F σSq πStar hF hσ := by
  by_contra hlt; have hge := lt_of_not_ge hlt
  have hle : optimalEta F σSq πStar hF hσ ≤ minEtaRatioExt F σSq πStar p := by
    rw [optimalRate_eq_optimalEta_div_two, contextualRateExt_eq_minEtaRatioExt_div_two] at hge
    linarith
  rw [eq_optimalAllocation_of_optimalEta_le_minEtaRatioExt hF hσ hp hle,
    contextualRateExt_eq_contextualRate_of_pos F σSq πStar
      (isPositiveAllocation_optimalAllocation F σSq πStar hF hσ).pos] at hlt
  exact hlt (le_refl _)

/-- Strict uniqueness of the global maximizer over the closed simplex for `contextualRateExt`. -/
theorem contextualRateExt_eq_optimalRate_iff [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] {F σSq : K → C → ℝ} {πStar : C → K}
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    {p : K → C → ℝ} (hp : IsSimplexAllocation p) :
    contextualRateExt F σSq πStar p = optimalRate F σSq πStar hF hσ ↔
      p = optimalAllocation F σSq πStar hF hσ := by
  refine ⟨fun heq ↦ eq_optimalAllocation_of_optimalEta_le_minEtaRatioExt hF hσ hp ?_, fun heq ↦ ?_⟩
  · rw [contextualRateExt_eq_minEtaRatioExt_div_two, optimalRate_eq_optimalEta_div_two] at heq
    linarith
  · rw [heq, contextualRateExt_eq_contextualRate_of_pos F σSq πStar
      (isPositiveAllocation_optimalAllocation F σSq πStar hF hσ).pos]; rfl

end GlobalOptimality

/-! ### Sequential compactness convergence for asymptotic KKT sequences -/

section Convergence

variable {K C : Type*}

/-- Sequential compactness bridge: any sequence eventually in `IsPositiveAllocation` that
asymptotically satisfies the balance and within- and cross-context `etaRatio` equations converges
to `optimalAllocation`, with every suboptimal `etaRatio` converging to `optimalEta`. -/
theorem tendsto_optimalAllocation_of_asymptotic_kkt [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    (pHat : ℕ → K → C → ℝ) (hp_pos : ∀ᶠ n in atTop, IsPositiveAllocation (pHat n))
    (hBal : ∀ c, Tendsto (fun n ↦ (pHat n (πStar c) c) ^ 2 / σSq (πStar c) c -
      ∑ k ∈ Finset.univ.erase (πStar c), (pHat n k c) ^ 2 / σSq k c) atTop (nhds 0))
    (hWithin : ∀ c k k', k ≠ πStar c → k' ≠ πStar c →
      Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c -
        etaRatio F σSq πStar (pHat n) k' c) atTop (nhds 0))
    (hCross : ∀ c c' k k', c ≠ c' → k ≠ πStar c → k' ≠ πStar c' →
      Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c -
        etaRatio F σSq πStar (pHat n) k' c') atTop (nhds 0)) :
    (∀ k c, Tendsto (fun n ↦ pHat n k c) atTop
        (nhds (optimalAllocation F σSq πStar hF hσ k c))) ∧
      (∀ c k, k ≠ πStar c → Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c) atTop
        (nhds (optimalEta F σSq πStar hF hσ))) := by
  let pStar := optimalAllocation F σSq πStar hF hσ
  have hDiffAll : ∀ c c' k k', k ≠ πStar c → k' ≠ πStar c' →
      Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c -
        etaRatio F σSq πStar (pHat n) k' c') atTop (nhds 0) := fun c c' k k' hk hk' ↦ by
    by_cases hcc : c = c'; · subst hcc; exact hWithin c k k' hk hk'
    · exact hCross c c' k k' hcc hk hk'
  have hp_tendsto : Tendsto pHat atTop (nhds pStar) := by
    by_contra hnot
    obtain ⟨U, hU⟩ := not_forall.mp (mt tendsto_nhds.mpr hnot)
    obtain ⟨hU_open, hU⟩ := not_imp.mp hU; obtain ⟨hU_mem, hnot_ev⟩ := not_imp.mp hU
    have hfreq_not : ∃ᶠ n in atTop, pHat n ∉ U := Filter.not_eventually.mp hnot_ev
    let S : Set (K → C → ℝ) := {p | IsSimplexAllocation p}
    have hSU : IsCompact (S \ U) := isCompact_isSimplexAllocation.diff hU_open
    have hfreq_SU : ∃ᶠ n in atTop, pHat n ∈ S \ U :=
      hfreq_not.mp ((hp_pos.mono fun _ hn ↦ hn.isSimplexAllocation).mono fun _ hS hU ↦ ⟨hS, hU⟩)
    obtain ⟨q, hq_mem, φ, hφ_mono, hφ_lim⟩ := hSU.isSeqCompact.subseq_of_frequently_in hfreq_SU
    have hq_simp := hq_mem.1
    have hq_coord : ∀ k c, Tendsto (fun j ↦ pHat (φ j) k c) atTop (nhds (q k c)) :=
      fun k c ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_lim k) c
    have hq_bal : ∀ c, (q (πStar c) c) ^ 2 / σSq (πStar c) c =
        ∑ k ∈ Finset.univ.erase (πStar c), (q k c) ^ 2 / σSq k c := fun c ↦ by
      have h0 := (hBal c).comp hφ_mono.tendsto_atTop
      have hlim : Tendsto (fun j ↦ (pHat (φ j) (πStar c) c) ^ 2 / σSq (πStar c) c -
          ∑ k ∈ Finset.univ.erase (πStar c), (pHat (φ j) k c) ^ 2 / σSq k c)
          atTop (nhds ((q (πStar c) c) ^ 2 / σSq (πStar c) c -
            ∑ k ∈ Finset.univ.erase (πStar c), (q k c) ^ 2 / σSq k c)) :=
        (((hq_coord (πStar c) c).pow 2).div_const _).sub
          (tendsto_finsetSum _ fun k _ ↦ ((hq_coord k c).pow 2).div_const _)
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim h0)
    have hex_nz : ∃ k₀ c₀, 0 < q k₀ c₀ := by
      by_contra hnone; push Not at hnone
      have h0 : ∀ k c, q k c = 0 := fun k c ↦ le_antisymm (hnone k c) (hq_simp.nonneg k c)
      have hsum : ∑ k, ∑ c, q k c = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ h0 k c
      linarith [hq_simp.sum_eq_one]
    obtain ⟨k₀, c₀, hk₀_pos⟩ := hex_nz
    have hex_pair : ∃ k₁, k₁ ≠ πStar c₀ ∧ 0 < q (πStar c₀) c₀ ∧ 0 < q k₁ c₀ := by
      by_cases hk₀ : k₀ = πStar c₀
      · subst hk₀
        have hLHS_pos := div_pos (sq_pos_of_pos hk₀_pos) (hσ (πStar c₀) c₀)
        have hRHS_pos : 0 < ∑ k ∈ Finset.univ.erase (πStar c₀), (q k c₀) ^ 2 / σSq k c₀ := by
          linarith [hq_bal c₀]
        by_contra hno; push Not at hno
        have hsum0 : ∑ k ∈ Finset.univ.erase (πStar c₀), (q k c₀) ^ 2 / σSq k c₀ = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hq0 := le_antisymm (hno k (Finset.mem_erase.mp hk).1 hk₀_pos) (hq_simp.nonneg k c₀)
            simp [hq0]
        linarith
      · have hterm_pos := div_pos (sq_pos_of_pos hk₀_pos) (hσ k₀ c₀)
        have hRHS_pos : 0 < ∑ k ∈ Finset.univ.erase (πStar c₀), (q k c₀) ^ 2 / σSq k c₀ :=
          hterm_pos.trans_le (Finset.single_le_sum (f := fun k ↦ (q k c₀) ^ 2 / σSq k c₀)
            (fun k _ ↦ div_nonneg (sq_nonneg _) (hσ k c₀).le)
            (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩))
        have hLHS_pos : 0 < (q (πStar c₀) c₀) ^ 2 / σSq (πStar c₀) c₀ := by linarith [hq_bal c₀]
        have hne0 : q (πStar c₀) c₀ ≠ 0 := by intro h0; simp [h0] at hLHS_pos
        exact ⟨k₀, hk₀, lt_of_le_of_ne (hq_simp.nonneg _ _) hne0.symm, hk₀_pos⟩
    obtain ⟨k₁, hk₁_ne, hq_best_pos, hq_k₁_pos⟩ := hex_pair
    let ηLim : ℝ := etaRatio F σSq πStar q k₁ c₀
    have hηLim_pos := etaRatio_pos (hF c₀ k₁ hk₁_ne).ne (hσ _ _) (hσ _ _) hq_best_pos hq_k₁_pos
    have heta_k₁ := tendsto_etaRatio_of_pos (F := F) (hσ _ _) (hσ _ _) hq_best_pos hq_k₁_pos
      (hq_coord (πStar c₀) c₀) (hq_coord k₁ c₀)
    have heta_all : ∀ c k, k ≠ πStar c →
        Tendsto (fun j ↦ etaRatio F σSq πStar (pHat (φ j)) k c) atTop (nhds ηLim) := fun c k hk ↦ by
      dsimp only [ηLim]
      simpa only [Function.comp_apply, zero_add, sub_add_cancel] using
        ((hDiffAll c c₀ k k₁ hk hk₁_ne).comp hφ_mono.tendsto_atTop).add heta_k₁
    have hsub_pos : ∀ᶠ j in atTop, ∀ k c, 0 < pHat (φ j) k c :=
      (hφ_mono.tendsto_atTop.eventually hp_pos).mono fun j hj k c ↦ hj.pos k c
    have hq_pos : ∀ k c, 0 < q k c := fun k c ↦ by
      by_contra hle0
      have hq0 : q k c = 0 := le_antisymm (not_lt.mp hle0) (hq_simp.nonneg k c)
      by_cases hk : k = πStar c
      · obtain ⟨k', hk'⟩ := exists_ne (πStar c)
        have h0 := tendsto_etaRatio_zero_of_tendsto_zero_left (F := F) (hσ (πStar c) c)
          (hσ k' c).le (hsub_pos.mono fun j hj ↦ hj (πStar c) c) (hsub_pos.mono fun j hj ↦ hj k' c)
          (hk ▸ hq0 ▸ hq_coord k c)
        linarith [tendsto_nhds_unique (heta_all c k' hk') h0]
      · have h0 := tendsto_etaRatio_zero_of_tendsto_zero_right (F := F) (hσ (πStar c) c).le
          (hσ k c) (hsub_pos.mono fun j hj ↦ hj (πStar c) c) (hsub_pos.mono fun j hj ↦ hj k c)
          (hq0 ▸ hq_coord k c)
        linarith [tendsto_nhds_unique (heta_all c k hk) h0]
    have hq_eta : ∀ c k, k ≠ πStar c → etaRatio F σSq πStar q k c = ηLim := fun c k hk ↦
      tendsto_nhds_unique (tendsto_etaRatio_of_pos (F := F) (hσ _ _) (hσ _ _) (hq_pos _ _)
        (hq_pos _ _) (hq_coord (πStar c) c) (hq_coord k c)) (heta_all c k hk)
    have hq_kkt : IsKKTAllocation F σSq πStar q :=
      ⟨⟨hq_pos, hq_simp.sum_eq_one⟩, hq_bal,
        fun c k k' hk hk' ↦ by rw [hq_eta c k hk, hq_eta c k' hk'],
        fun c c' k k' hk hk' ↦ by rw [hq_eta c k hk, hq_eta c' k' hk']⟩
    exact hq_mem.2 (eq_optimalAllocation_of_isKKTAllocation hF hσ hq_kkt ▸ hU_mem)
  refine ⟨fun k c ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp_tendsto k) c, fun c k hk ↦ ?_⟩
  have hpStar_pos := isPositiveAllocation_optimalAllocation F σSq πStar hF hσ
  rw [← etaRatio_optimalAllocation_eq_optimalEta F σSq πStar hF hσ hk]
  exact tendsto_etaRatio_of_pos (F := F) (hσ _ _) (hσ _ _) (hpStar_pos.pos _ _) (hpStar_pos.pos _ _)
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp_tendsto (πStar c)) c)
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp_tendsto k) c)

/-- Simplified variant of `tendsto_optimalAllocation_of_asymptotic_kkt` taking a unified
all-pairs `etaRatio` difference limit. -/
theorem tendsto_optimalAllocation_of_etaRatio_diff [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K)
    (hF : ∀ c k, k ≠ πStar c → F k c < F (πStar c) c) (hσ : ∀ k c, 0 < σSq k c)
    (pHat : ℕ → K → C → ℝ) (hp_pos : ∀ᶠ n in atTop, IsPositiveAllocation (pHat n))
    (hBal : ∀ c, Tendsto (fun n ↦ (pHat n (πStar c) c) ^ 2 / σSq (πStar c) c -
      ∑ k ∈ Finset.univ.erase (πStar c), (pHat n k c) ^ 2 / σSq k c) atTop (nhds 0))
    (hDiff : ∀ c c' k k', k ≠ πStar c → k' ≠ πStar c' →
      Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c -
        etaRatio F σSq πStar (pHat n) k' c') atTop (nhds 0)) :
    (∀ k c, Tendsto (fun n ↦ pHat n k c) atTop
        (nhds (optimalAllocation F σSq πStar hF hσ k c))) ∧
      (∀ c k, k ≠ πStar c → Tendsto (fun n ↦ etaRatio F σSq πStar (pHat n) k c) atTop
        (nhds (optimalEta F σSq πStar hF hσ))) :=
  tendsto_optimalAllocation_of_asymptotic_kkt F σSq πStar hF hσ pHat hp_pos hBal
    (fun c k k' hk hk' ↦ hDiff c c k k' hk hk')
    (fun c c' k k' _ hk hk' ↦ hDiff c c' k k' hk hk')

end Convergence

/-! ### Benchmark sanity checks -/

section Benchmarks

/-- Reward function for the two-arm unequal-variance benchmark. -/
noncomputable def benchF1 : Fin 2 → Unit → ℝ := fun k _ ↦ if k = 0 then 1 else 0

/-- Variance function `(4, 1)` for the two-arm unequal-variance benchmark. -/
noncomputable def benchSigma1 : Fin 2 → Unit → ℝ := fun k _ ↦ if k = 0 then 4 else 1

/-- Optimal decision policy selecting arm `0` on `Unit`. -/
def benchPi1 : Unit → Fin 2 := fun _ ↦ 0

/-- Strict optimality of `benchPi1` for `benchF1`. -/
lemma benchF1_lt (c : Unit) (k : Fin 2) (hk : k ≠ benchPi1 c) :
    benchF1 k c < benchF1 (benchPi1 c) c := by
  fin_cases k <;> first | exact absurd rfl hk | norm_num [benchF1, benchPi1]

/-- Strict positivity of `benchSigma1`. -/
lemma benchSigma1_pos (k : Fin 2) (c : Unit) : 0 < benchSigma1 k c := by
  fin_cases k <;> norm_num [benchSigma1]

/-- Closed-form optimal allocation `(2/3, 1/3)` for the unequal-variance benchmark. -/
noncomputable def benchAlloc1 : Fin 2 → Unit → ℝ := fun k _ ↦ if k = 0 then 2 / 3 else 1 / 3

/-- Two-arm unequal-variance benchmark: `optimalAllocation` assigns `(2/3, 1/3)` with
`optimalEta = 1/9` and `optimalRate = 1/18`. -/
theorem benchmark_unequal_variance :
    optimalAllocation benchF1 benchSigma1 benchPi1 benchF1_lt benchSigma1_pos = benchAlloc1 ∧
      optimalEta benchF1 benchSigma1 benchPi1 benchF1_lt benchSigma1_pos = 1 / 9 ∧
      optimalRate benchF1 benchSigma1 benchPi1 benchF1_lt benchSigma1_pos = 1 / 18 := by
  have hkkt : IsKKTAllocation benchF1 benchSigma1 benchPi1 benchAlloc1 := by
    refine isKKTAllocation_of_cross_ne
      ⟨fun k _ ↦ by fin_cases k <;> norm_num [benchAlloc1], ?_⟩ ?_ ?_ ?_
    · simp [Fin.sum_univ_two, benchAlloc1]; norm_num
    · intro c; cases c
      simp [benchPi1, show Finset.univ.erase (0 : Fin 2) = {1} by decide, benchAlloc1, benchSigma1]
      norm_num
    · intro _ k k' hk hk'; fin_cases k <;> fin_cases k' <;> simp_all [benchPi1]
    · intro c c' _ _ hcc; cases c; cases c'; exact absurd rfl hcc
  have heq := (eq_optimalAllocation_of_isKKTAllocation benchF1_lt benchSigma1_pos hkkt).symm
  have heta : optimalEta benchF1 benchSigma1 benchPi1 benchF1_lt benchSigma1_pos = 1 / 9 := by
    rw [← etaRatio_optimalAllocation_eq_optimalEta benchF1 benchSigma1 benchPi1 benchF1_lt
      benchSigma1_pos (k := 1) (c := ()) (by decide), heq]
    norm_num [etaRatio_apply, benchF1, benchSigma1, benchPi1, benchAlloc1]
  refine ⟨heq, heta, ?_⟩; rw [optimalRate_eq_optimalEta_div_two, heta]; norm_num

/-- Uniform allocation `(1/2, 1/2)` fails the KKT balance condition under unequal variances. -/
theorem benchmark_uniform_not_isKKT :
    ¬ IsKKTAllocation benchF1 benchSigma1 benchPi1 (uniformAllocation : Fin 2 → Unit → ℝ) := by
  intro hkkt; have hbal := hkkt.balance ()
  simp only [benchPi1, show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    at hbal
  norm_num [uniformAllocation_apply, benchSigma1] at hbal

/-- Reward function for the two-context asymmetric-gap benchmark. -/
noncomputable def benchF2 : Fin 2 → Fin 2 → ℝ :=
  fun k c ↦ if k = 0 then (if c = 0 then 1 else 2) else 0

/-- Unit variance function for the two-context benchmark. -/
noncomputable def benchSigma2 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Optimal decision policy selecting arm `0` in both contexts. -/
def benchPi2 : Fin 2 → Fin 2 := fun _ ↦ 0

/-- Strict optimality of `benchPi2` for `benchF2`. -/
lemma benchF2_lt (c k : Fin 2) (hk : k ≠ benchPi2 c) :
    benchF2 k c < benchF2 (benchPi2 c) c := by
  fin_cases k <;> fin_cases c <;> first | exact absurd rfl hk | norm_num [benchF2, benchPi2]

/-- Strict positivity of `benchSigma2`. -/
lemma benchSigma2_pos (k c : Fin 2) : 0 < benchSigma2 k c := by norm_num [benchSigma2]

/-- Closed-form optimal allocation `(2/5, 2/5; 1/10, 1/10)` for the two-context benchmark. -/
noncomputable def benchAlloc2 : Fin 2 → Fin 2 → ℝ := fun _ c ↦ if c = 0 then 2 / 5 else 1 / 10

/-- Two-context asymmetric-gap benchmark: `optimalAllocation` assigns `2/5` per arm in context `0`
and `1/10` per arm in context `1`, achieving `optimalEta = 1/5` and `optimalRate = 1/10`. -/
theorem benchmark_two_context :
    optimalAllocation benchF2 benchSigma2 benchPi2 benchF2_lt benchSigma2_pos = benchAlloc2 ∧
      optimalEta benchF2 benchSigma2 benchPi2 benchF2_lt benchSigma2_pos = 1 / 5 ∧
      optimalRate benchF2 benchSigma2 benchPi2 benchF2_lt benchSigma2_pos = 1 / 10 := by
  have hkkt : IsKKTAllocation benchF2 benchSigma2 benchPi2 benchAlloc2 := by
    refine ⟨⟨fun k c ↦ by fin_cases k <;> fin_cases c <;> norm_num [benchAlloc2], ?_⟩, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two, benchAlloc2]; norm_num
    · intro c; fin_cases c <;>
        simp [benchPi2, show Finset.univ.erase (0 : Fin 2) = {1} by decide, benchAlloc2,
          benchSigma2]
    · intro _ k k' hk hk'; fin_cases k <;> fin_cases k' <;> simp_all [benchPi2]
    · intro c c' k k' hk hk'
      have hk1 : k = 1 := by fin_cases k <;> simp_all [benchPi2]
      have hk'1 : k' = 1 := by fin_cases k' <;> simp_all [benchPi2]
      subst hk1 hk'1; fin_cases c <;> fin_cases c' <;>
        norm_num [etaRatio_apply, benchF2, benchSigma2, benchPi2, benchAlloc2]
  have heq := (eq_optimalAllocation_of_isKKTAllocation benchF2_lt benchSigma2_pos hkkt).symm
  have heta : optimalEta benchF2 benchSigma2 benchPi2 benchF2_lt benchSigma2_pos = 1 / 5 := by
    rw [← etaRatio_optimalAllocation_eq_optimalEta benchF2 benchSigma2 benchPi2 benchF2_lt
      benchSigma2_pos (k := 1) (c := 0) (by decide), heq]
    norm_num [etaRatio_apply, benchF2, benchSigma2, benchPi2, benchAlloc2]
  refine ⟨heq, heta, ?_⟩; rw [optimalRate_eq_optimalEta_div_two, heta]; norm_num

end Benchmarks

end Papers.arxiv_2201_07782
