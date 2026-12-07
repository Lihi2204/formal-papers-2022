module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.OnionPartition

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Online Linear Programming Formulation, Duality, and First/Second-Order Decompositions

Formalization of the primal and dual Online Linear Program (OLP), compactness and geometry of the
dual region `omegaP`, a canonical Borel-measurable empirical dual optimizer `olpDualOptSelector`,
weak/strong LP duality and complementary slackness, the first/second-order dual decompositions
(Lemmas A.1, A.3 and Proposition Q1), and the counterexample to the verbatim `\lambda` factor in
Proposition Q1 for Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v2`).

## Main declarations
- Primal & dual OLP: `olpPrimalFeasible`, `olpPrimalObj`, `olpH`, `olpDualObj`, `olpSubgrad`,
  `omegaP`, `convex_omegaP`, `isCompact_omegaP`, `omegaP_subset_barOmega`, `olp_weak_duality`,
  `olp_strong_duality`, `olpDualOpt_mem_omegaP`, `olpDualOpt_sum_lt`,
  `olp_complementary_slackness_of_eq`, `olp_complementary_slackness`, `convexOn_olpH`,
  `convexOn_olpDualObj`.
- Canonical measurable empirical dual optimizers: `olpDualOptSelector`,
  `olpDualOptSelector_mem_omegaP`, `olpDualOptSelector_le_of_mem_omegaP`,
  `olpDualOptSelector_isGlobalMin`, `measurable_olpDualOptSelector`, `olpDualOptSelectorOrthant`,
  `olpDualOptSelectorOrthant_nonneg`, `olpDualOptSelectorOrthant_isGlobalMin`,
  `measurable_olpDualOptSelectorOrthant`.
- First/second-order identities: `secondOrderKernel`, `secondOrderKernel_eq_secondOrderIntegral`,
  `secondOrderKernel_self`, `secondOrderKernel_nonneg`, `secondOrderKernel_le_abs_inner_sub`,
  `olpH_sub_eq_inner_add_secondOrderKernel`, `olpDualObj_sub_eq`, `iid_dualObj_sub_eq`,
  `cycleDualObj`, `cycleDualSubgrad`, `prop_Q1_cycle_decomp`, `prop_Q1_marginal_decomp`,
  `not_propQ1_with_lambda_factor`.
- Shared cycle & integrability helpers: `integrable_tau_of_le`, `sum_lt_div_of_inner_le`,
  `integrable_olpH`, `integrable_secondOrderKernel_of`, `measurable_secondOrderKernel`,
  `measurable_secondOrderKernel_snd`, `integrable_cycleSum`, `integral_cycleSum_eq`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v2`):
- Sec. 3.1 (Eqs. (3.1)–(3.2), L339–408): `olpPrimalFeasible`, `olpPrimalObj`,
  `olpH`, `olpDualObj`, `olpSubgrad`, `omegaP`, `olp_weak_duality`, `olp_strong_duality`,
  `olpDualOpt_mem_omegaP`, `olp_complementary_slackness`, `convexOn_olpH`, `convexOn_olpDualObj`.
- Sec. 3.2 Prop. 3.8 (L506–515, L1253–1266), Lem. A.3 (L1713–1719), Lem. A.5
  (L1729–1735): `secondOrderKernel`, `olpH_sub_eq_inner_add_secondOrderKernel`,
  `olpDualObj_sub_eq`, `iid_dualObj_sub_eq`, `prop_Q1_cycle_decomp`, `prop_Q1_marginal_decomp`,
  `not_propQ1_with_lambda_factor`.

## Formalization notes
- Proposition 3.8 (L509, L1257) writes `\lambda \sum` (`\lambda = \mathbb{E}\tau_1`)
  instead of `(1 / \mathbb{E}\tau_1) \sum`. Refuted on `m = 2` in `not_propQ1_with_lambda_factor`
  and repaired in `prop_Q1_cycle_decomp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

/-- Integrability of a bounded measurable cycle length `τ : Ω → ℕ`. -/
theorem integrable_tau_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {τ : Ω → ℕ} (T : ℕ) (hτ : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    Integrable (fun ω ↦ (τ ω : ℝ)) μ :=
  Integrable.of_bound (measurable_from_top.comp hτ).aestronglyMeasurable (T : ℝ)
    (hτ_le.mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr hω)

/-! ### 1. Primal & Dual Online Linear Program -/

section OLPFormulation

variable {m n : ℕ}

/-- Primal feasibility predicate for the OLP: `∑ j, a j i * x j ≤ b i` and `0 ≤ x j ≤ 1`. -/
def olpPrimalFeasible (a : Fin n → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, a j i * x j ≤ b i) ∧ ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1

theorem olpPrimalFeasible_def (a : Fin n → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) :
    olpPrimalFeasible a b x =
      ((∀ i : Fin m, ∑ j : Fin n, a j i * x j ≤ b i) ∧ ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) := by
  rfl

@[grind =]
theorem olpPrimalFeasible_iff {a : Fin n → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {x : Fin n → ℝ} :
    olpPrimalFeasible a b x ↔
      (∀ i : Fin m, ∑ j : Fin n, a j i * x j ≤ b i) ∧ ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1 := by
  rfl

/-- Primal objective `∑ j, r j * x j` for the OLP. -/
def olpPrimalObj (r x : Fin n → ℝ) : ℝ := ∑ j : Fin n, r j * x j

theorem olpPrimalObj_def (r x : Fin n → ℝ) : olpPrimalObj r x = ∑ j : Fin n, r j * x j := by rfl

/-- Single-observation Lagrangian dual term `⟪d, p⟫_ℝ + max (r - ⟪a, p⟫_ℝ) 0`. -/
def olpH (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ := ⟪d, p⟫_ℝ + max (r - ⟪a, p⟫_ℝ) 0

theorem olpH_def (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    olpH d p a r = ⟪d, p⟫_ℝ + max (r - ⟪a, p⟫_ℝ) 0 := by rfl

/-- Sample-average OLP dual objective `⟪d, p⟫_ℝ + (1 / n) * ∑ j, max (r j - ⟪a j, p⟫_ℝ) 0`. -/
def olpDualObj (d : EuclideanSpace ℝ (Fin m)) (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪d, p⟫_ℝ + (1 / (n : ℝ)) * ∑ j : Fin n, max (r j - ⟪a j, p⟫_ℝ) 0

theorem olpDualObj_def (d : EuclideanSpace ℝ (Fin m)) (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    olpDualObj d a r p = ⟪d, p⟫_ℝ + (1 / (n : ℝ)) * ∑ j : Fin n, max (r j - ⟪a j, p⟫_ℝ) 0 := by
  rfl

/-- For `1 ≤ n`, `olpDualObj` is the empirical average of `olpH`. -/
theorem olpDualObj_eq_avg_olpH (hn : 1 ≤ n) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    olpDualObj d a r p = (1 / (n : ℝ)) * ∑ j : Fin n, olpH d p (a j) (r j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [olpDualObj_def, olpH_def, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add]; field_simp [hn0]

/-- Partial subgradient `d - I(⟪a, p⟫_ℝ < r) • a` of `olpH d · a r` at `p`. -/
def olpSubgrad (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ d i - a i * (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0)

theorem olpSubgrad_def (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    olpSubgrad d p a r =
      WithLp.toLp 2 fun i : Fin m ↦ d i - a i * (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
theorem olpSubgrad_apply (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) (i : Fin m) :
    olpSubgrad d p a r i = d i - a i * (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) := by rfl

/-- Vector representation `olpSubgrad d p a r = d - (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) • a`. -/
theorem olpSubgrad_eq_sub_smul (d p a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    olpSubgrad d p a r = d - (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) • a := by
  ext i; by_cases h : ⟪a, p⟫_ℝ < r <;> simp [olpSubgrad_apply, h]

/-- Dual feasible compact region `Ω_p = {p ≥ 0 | ∑ i, p i ≤ rbar / d_under}`. -/
def omegaP (d_under rbar : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ rbar / d_under}

theorem omegaP_def (d_under rbar : ℝ) :
    omegaP (m := m) d_under rbar = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ rbar / d_under} := by rfl

@[grind =]
theorem mem_omegaP_iff {d_under rbar : ℝ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ omegaP d_under rbar ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ rbar / d_under := by rfl

/-- `omegaP d_under rbar` is convex. -/
theorem convex_omegaP (d_under rbar : ℝ) : Convex ℝ (omegaP (m := m) d_under rbar) := by
  intro p hp q hq a b ha hb hab; rw [mem_omegaP_iff] at hp hq ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hp.2 ha
  have h2 := mul_le_mul_of_nonneg_left hq.2 hb
  have h3 : a * (rbar / d_under) + b * (rbar / d_under) = rbar / d_under := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- `omegaP d_under rbar` is compact. -/
theorem isCompact_omegaP (d_under rbar : ℝ) : IsCompact (omegaP (m := m) d_under rbar) := by
  let B : ℝ := max 0 (rbar / d_under)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toHomeomorph
  have hbox : IsCompact (e ⁻¹' Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) B) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsub : omegaP (m := m) d_under rbar ⊆ e ⁻¹' Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) B :=
    fun p hp i _ ↦ ⟨hp.1 i, (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans
      (hp.2.trans (le_max_right 0 _))⟩
  have hsum_cont : Continuous (fun p : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, p i) := by
    have hi : ∀ i : Fin m, Continuous (fun p : EuclideanSpace ℝ (Fin m) ↦ p i) :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
    fun_prop
  have hclosed : IsClosed (omegaP (m := m) d_under rbar) := by
    rw [show omegaP (m := m) d_under rbar =
        (⋂ i : Fin m, {p : EuclideanSpace ℝ (Fin m) | (0 : ℝ) ≤ p i}) ∩
          {p : EuclideanSpace ℝ (Fin m) | ∑ i : Fin m, p i ≤ rbar / d_under} by
      ext p; simp [mem_omegaP_iff]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)).inter
      (isClosed_le hsum_cont continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Every point of `omegaP d_under rbar` lies in `barOmega pStar (rbar / d_under)` whenever
`pStar ∈ omegaP d_under rbar`. -/
theorem omegaP_subset_barOmega {d_under rbar : ℝ} {pStar : EuclideanSpace ℝ (Fin m)}
    (hpStar : pStar ∈ omegaP d_under rbar) :
    omegaP d_under rbar ⊆ barOmega pStar (rbar / d_under) := fun p hp ↦ mem_barOmega.mpr fun i ↦ by
  rw [mem_omegaP_iff] at hp hpStar
  have hpi : p i ≤ rbar / d_under :=
    (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans hp.2
  have hsi : pStar i ≤ rbar / d_under :=
    (Finset.single_le_sum (fun j _ ↦ hpStar.1 j) (Finset.mem_univ i)).trans hpStar.2
  exact abs_le.mpr ⟨by linarith [hp.1 i], by linarith [hpStar.1 i]⟩

private lemma inner_eq_sum (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma olp_duality_gap_identity (hn : 1 ≤ n) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r x : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    (n : ℝ) * olpDualObj d a r p - olpPrimalObj r x =
      (∑ i : Fin m, ((n : ℝ) * d i - ∑ j : Fin n, a j i * x j) * p i) +
        ∑ j : Fin n, (max (r j - ⟪a j, p⟫_ℝ) 0 - (r j - ⟪a j, p⟫_ℝ) * x j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : ∑ i : Fin m, (∑ j : Fin n, a j i * x j) * p i = ∑ j : Fin n, ⟪a j, p⟫_ℝ * x j := by
    simp_rw [sum_mul, inner_eq_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  rw [olpDualObj_def, mul_add, ← mul_assoc, show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn0],
    one_mul, olpPrimalObj_def, show (n : ℝ) * ⟪d, p⟫_ℝ = ∑ i : Fin m, ((n : ℝ) * d i) * p i by
      rw [inner_eq_sum, mul_sum]; simp_rw [mul_assoc]]
  simp_rw [sub_mul, sum_sub_distrib, hswap]
  rw [show ∑ j : Fin n, r j * x j = ∑ j : Fin n, ((r j - ⟪a j, p⟫_ℝ) * x j + ⟪a j, p⟫_ℝ * x j)
    from sum_congr rfl fun j _ ↦ by ring, sum_add_distrib]; ring

private lemma olp_duality_term_nonneg {c x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ max c 0 - c * x := by
  linarith [mul_le_mul_of_nonneg_right (le_max_left c 0) hx0,
    show max c 0 * x ≤ max c 0 by simpa using mul_le_mul_of_nonneg_left hx1 (le_max_right c 0)]

/-- **Weak LP duality for the OLP**: for `1 ≤ n`, any primal feasible `x` for capacity
`b = n • d` and any `p ≥ 0` satisfy `olpPrimalObj r x ≤ n * olpDualObj d a r p`. -/
theorem olp_weak_duality (hn : 1 ≤ n)
    {d : EuclideanSpace ℝ (Fin m)} {a : Fin n → EuclideanSpace ℝ (Fin m)}
    {r x : Fin n → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hx : olpPrimalFeasible a ((n : ℝ) • d) x) (hp : ∀ i, 0 ≤ p i) :
    olpPrimalObj r x ≤ (n : ℝ) * olpDualObj d a r p := by
  rw [← sub_nonneg, olp_duality_gap_identity hn d a r x p]
  exact add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
    (by simpa [PiLp.smul_apply, smul_eq_mul] using hx.1 i)) (hp i))
    (sum_nonneg fun j _ ↦ olp_duality_term_nonneg (hx.2 j).1 (hx.2 j).2)

/-- **Strong LP duality and attainment for the OLP**: for `1 ≤ n` and `∀ i, 0 < d i`, there
exist a primal optimal allocation `xStar` and a dual optimal multiplier `pStar ≥ 0` with zero
duality gap `olpPrimalObj r xStar = n * olpDualObj d a r pStar`. -/
theorem olp_strong_duality (hn : 1 ≤ n) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 < d i)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃ (xStar : Fin n → ℝ) (pStar : EuclideanSpace ℝ (Fin m)),
      olpPrimalFeasible a ((n : ℝ) • d) xStar ∧
      (∀ x, olpPrimalFeasible a ((n : ℝ) • d) x → olpPrimalObj r x ≤ olpPrimalObj r xStar) ∧
      (∀ i, 0 ≤ pStar i) ∧
      (∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p) ∧
      olpPrimalObj r xStar = (n : ℝ) * olpDualObj d a r pStar := by
  classical
  let A : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ := Matrix.of fun row j ↦
    match row with | .inl i => -a j i | .inr j' => if j' = j then -1 else 0
  let b : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i ↦ -((n : ℝ) * d i)) (fun _ ↦ -1)
  let c : Fin n → ℝ := fun j ↦ -r j
  have hfeas_iff (x) : LinearProgramming.IsIneqPrimalFeasible A b x ↔
      olpPrimalFeasible a ((n : ℝ) • d) x := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, olpPrimalFeasible_iff, Sum.forall]
    simp_rw [show ∀ i, (A *ᵥ x) (.inl i) = -∑ j : Fin n, a j i * x j from fun i ↦ by
        simp [A, Matrix.mulVec, dotProduct, neg_mul, sum_neg_distrib],
      show ∀ j', (A *ᵥ x) (.inr j') = -x j' from fun j' ↦ by simp [A, Matrix.mulVec, dotProduct],
      b, Sum.elim_inl, Sum.elim_inr, neg_le_neg_iff, PiLp.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨⟨hi, hj⟩, hx0⟩ ↦ ⟨hi, fun j ↦ ⟨hx0 j, hj j⟩⟩,
      fun ⟨hi, h01⟩ ↦ ⟨⟨hi, fun j ↦ (h01 j).2⟩, fun j ↦ (h01 j).1⟩⟩
  have hP : ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x := ⟨0, (hfeas_iff 0).mpr ⟨fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using mul_nonneg (Nat.cast_nonneg n) (hd i).le,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsIneqPrimalFeasible A b x}) :=
    ⟨-(∑ j : Fin n, |r j|), by
      rintro _ ⟨x, hx, rfl⟩; have hx' := (hfeas_iff x).mp hx
      change -(∑ j : Fin n, |r j|) ≤ ∑ j : Fin n, c j * x j; rw [← sum_neg_distrib]
      exact sum_le_sum fun j _ ↦ by
        have := (mul_le_mul_of_nonneg_right (le_abs_self _) (hx'.2 j).1).trans
          (by simpa using mul_le_mul_of_nonneg_left (hx'.2 j).2 (abs_nonneg (r j)))
        simp only [c, neg_mul]; linarith⟩
  obtain ⟨xStar, yStar, hxStar, hyStar, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  have hxStar' := (hfeas_iff xStar).mp hxStar.isIneqPrimalFeasible
  let pStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ yStar (.inl i)
  have hpStar_nn : ∀ i, 0 ≤ pStar i := fun i ↦ hyStar.isIneqDualFeasible.nonneg (.inl i)
  have hc_eq (x) : c ⬝ᵥ x = -olpPrimalObj r x := by
    simp [c, olpPrimalObj_def, dotProduct, neg_mul, sum_neg_distrib]
  have hAT (p : EuclideanSpace ℝ (Fin m)) (y_inr : Fin n → ℝ) (j : Fin n) :
      (Aᵀ *ᵥ Sum.elim p y_inr) j = -⟪a j, p⟫_ℝ - y_inr j := by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, ite_mul,
      one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_eq_sum]; ring
  have hdual_eq (p : EuclideanSpace ℝ (Fin m)) (y_inr : Fin n → ℝ) :
      -(b ⬝ᵥ Sum.elim p y_inr) = (n : ℝ) * ⟪d, p⟫_ℝ + ∑ j : Fin n, y_inr j ∧
      (n : ℝ) * olpDualObj d a r p = (n : ℝ) * ⟪d, p⟫_ℝ + ∑ j : Fin n, max (r j - ⟪a j, p⟫_ℝ) 0 :=
    ⟨by simp only [b, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
      one_mul, sum_neg_distrib, inner_eq_sum, neg_add_rev, neg_neg, mul_assoc, mul_sum]; ring,
     by rw [olpDualObj_def, mul_add, ← mul_assoc,
       show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)],
       one_mul]⟩
  have hyStar_eq : yStar = Sum.elim pStar (fun j ↦ yStar (.inr j)) :=
    funext fun row ↦ by cases row <;> rfl
  have hyStar_ge : (n : ℝ) * olpDualObj d a r pStar ≤ -(b ⬝ᵥ yStar) := by
    have hyf := hyStar.isIneqDualFeasible
    obtain ⟨hb1, hnd1⟩ := hdual_eq pStar (fun j ↦ yStar (.inr j)); rw [hyStar_eq, hb1, hnd1]
    refine add_le_add_right (sum_le_sum fun j _ ↦ ?_) _
    have hj := hyf.le j; rw [hyStar_eq, hAT] at hj
    exact max_le (by simp only [c] at hj; linarith) (hyf.nonneg (.inr j))
  refine ⟨xStar, pStar, hxStar', fun x hx ↦ ?_, hpStar_nn, fun p hp ↦ ?_,
    le_antisymm (olp_weak_duality hn hxStar' hpStar_nn) (by
      have : olpPrimalObj r xStar = -(b ⬝ᵥ yStar) := by rw [← hgap, hc_eq, neg_neg]
      linarith)⟩
  · have hle := hxStar.le_dotProduct ((hfeas_iff x).mpr hx); rw [hc_eq, hc_eq] at hle; linarith
  · have hy_feas : LinearProgramming.IsIneqDualFeasible A c
        (Sum.elim p (fun j ↦ max (r j - ⟪a j, p⟫_ℝ) 0)) := by
      rw [LinearProgramming.isIneqDualFeasible_iff]
      refine ⟨fun j ↦ ?_, fun row ↦ by rcases row with i | j; exacts [hp i, le_max_right _ _]⟩
      rw [hAT]; simp only [c]; linarith [le_max_left (r j - ⟪a j, p⟫_ℝ) 0]
    have hle := hyStar.dotProduct_le hy_feas
    obtain ⟨hb1, hnd1⟩ := hdual_eq p (fun j ↦ max (r j - ⟪a j, p⟫_ℝ) 0)
    exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp
      (by linarith [hb1, hnd1, hyStar_ge])

private lemma olpDualObj_zero_le {d : EuclideanSpace ℝ (Fin m)}
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ} {rbar : ℝ}
    (hr : ∀ j, |r j| ≤ rbar) (hrbar_nn : 0 ≤ rbar) : olpDualObj d a r 0 ≤ rbar := by
  rw [olpDualObj_def, inner_zero_right, zero_add]
  have hsum : ∑ j : Fin n, max (r j - ⟪a j, 0⟫_ℝ) 0 ≤ (n : ℝ) * rbar :=
    (sum_le_sum fun j _ ↦ by simpa only [inner_zero_right, sub_zero, max_le_iff] using
      ⟨(le_abs_self (r j)).trans (hr j), hrbar_nn⟩).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hrbar_nn
  · exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [(Nat.cast_pos.mpr hn).ne'])

private lemma inner_le_rbar_of_min {d : EuclideanSpace ℝ (Fin m)}
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ} {pStar : EuclideanSpace ℝ (Fin m)}
    {rbar : ℝ} (hp_min : ∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p)
    (hr : ∀ j, |r j| ≤ rbar) (hrbar_nn : 0 ≤ rbar) : ⟪d, pStar⟫_ℝ ≤ rbar := by
  have h1 : ⟪d, pStar⟫_ℝ ≤ olpDualObj d a r pStar := by
    rw [olpDualObj_def]
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ le_max_right _ _))
  exact h1.trans ((hp_min 0 (fun _ ↦ le_rfl)).trans (olpDualObj_zero_le hr hrbar_nn))

/-- Strict coordinate-sum bound from `⟪d, pStar⟫_ℝ ≤ rbar` when `0 < d_under < d j` and
`0 < rbar`. -/
theorem sum_lt_div_of_inner_le {d pStar : EuclideanSpace ℝ (Fin m)} {d_under rbar : ℝ}
    (hp : ∀ j, 0 ≤ pStar j) (hd : ∀ j, d_under < d j) (hd_pos : 0 < d_under)
    (hrbar : 0 < rbar) (hin : ⟪d, pStar⟫_ℝ ≤ rbar) : ∑ j : Fin m, pStar j < rbar / d_under := by
  by_cases hz : ∀ j : Fin m, pStar j = 0
  · simp only [hz, sum_const_zero]; exact div_pos hrbar hd_pos
  · push Not at hz; obtain ⟨j₀, hj₀⟩ := hz
    have hlt : d_under * ∑ j : Fin m, pStar j < ⟪d, pStar⟫_ℝ := by
      rw [mul_sum, inner_eq_sum]
      exact sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hd j).le (hp j))
        ⟨j₀, mem_univ j₀, mul_lt_mul_of_pos_right (hd j₀) (lt_of_le_of_ne (hp j₀) hj₀.symm)⟩
    exact (lt_div_iff₀ hd_pos).mpr ((mul_comm _ d_under ▸ hlt).trans_le hin)

/-- Any minimizer `pStar` of `olpDualObj d a r` on `{p | ∀ i, 0 ≤ p i}` lies in
`omegaP d_under rbar` whenever `|r j| ≤ rbar` and `0 < d_under ≤ d i`. -/
theorem olpDualOpt_mem_omegaP {d : EuclideanSpace ℝ (Fin m)}
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin m)} {d_under rbar : ℝ} (hp_nn : ∀ i, 0 ≤ pStar i)
    (hp_min : ∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p)
    (hr : ∀ j, |r j| ≤ rbar) (hd : ∀ i, d_under ≤ d i)
    (hd_pos : 0 < d_under) (hrbar_nn : 0 ≤ rbar) : pStar ∈ omegaP d_under rbar :=
  ⟨hp_nn, (le_div_iff₀ hd_pos).mpr ((mul_comm _ d_under ▸ (show d_under * ∑ i, pStar i ≤
    ⟪d, pStar⟫_ℝ by rw [mul_sum, inner_eq_sum]; exact sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hd i) (hp_nn i))).trans
        (inner_le_rbar_of_min hp_min hr hrbar_nn))⟩

/-- Strict dual sum bound `∑ i, pStar i < rbar / d_under` when `∀ i, d_under < d i` and
`0 < rbar`. -/
theorem olpDualOpt_sum_lt {d : EuclideanSpace ℝ (Fin m)}
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin m)} {d_under rbar : ℝ} (hp_nn : ∀ i, 0 ≤ pStar i)
    (hp_min : ∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p)
    (hr : ∀ j, |r j| ≤ rbar) (hd : ∀ i, d_under < d i)
    (hd_pos : 0 < d_under) (hrbar_pos : 0 < rbar) : ∑ i : Fin m, pStar i < rbar / d_under :=
  sum_lt_div_of_inner_le hp_nn hd hd_pos hrbar_pos (inner_le_rbar_of_min hp_min hr hrbar_pos.le)

/-- **Complementary slackness from zero duality gap**: at any feasible `(xStar, pStar)` with
`olpPrimalObj r xStar = n * olpDualObj d a r pStar`, `r j > ⟪a j, pStar⟫_ℝ → xStar j = 1` and
`r j < ⟪a j, pStar⟫_ℝ → xStar j = 0`. -/
theorem olp_complementary_slackness_of_eq (hn : 1 ≤ n)
    {d : EuclideanSpace ℝ (Fin m)} {a : Fin n → EuclideanSpace ℝ (Fin m)}
    {r xStar : Fin n → ℝ} {pStar : EuclideanSpace ℝ (Fin m)}
    (hx : olpPrimalFeasible a ((n : ℝ) • d) xStar) (hp : ∀ i, 0 ≤ pStar i)
    (heq : olpPrimalObj r xStar = (n : ℝ) * olpDualObj d a r pStar) :
    (∀ j, ⟪a j, pStar⟫_ℝ < r j → xStar j = 1) ∧ ∀ j, r j < ⟪a j, pStar⟫_ℝ → xStar j = 0 := by
  have hgap := olp_duality_gap_identity hn d a r xStar pStar; rw [← heq, sub_self] at hgap
  have hterm1 : 0 ≤ ∑ i : Fin m, ((n : ℝ) * d i - ∑ j : Fin n, a j i * xStar j) * pStar i :=
    sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
      (by simpa [PiLp.smul_apply, smul_eq_mul] using hx.1 i)) (hp i)
  have hterm2_nn (j) := olp_duality_term_nonneg (c := r j - ⟪a j, pStar⟫_ℝ) (hx.2 j).1 (hx.2 j).2
  have hterm2_zero := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm2_nn j).mp
    (le_antisymm (by linarith) (sum_nonneg fun j _ ↦ hterm2_nn j))
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h0 := hterm2_zero j (mem_univ j); rw [max_eq_left (sub_pos.mpr hj).le] at h0
    nlinarith [hx.2 j]
  · have h0 := hterm2_zero j (mem_univ j); rw [max_eq_right (sub_neg.mpr hj).le, zero_sub] at h0
    nlinarith [hx.2 j]

/-- **Complementary slackness at optimal primal-dual pair**: for `1 ≤ n` and `∀ i, 0 < d i`,
any primal optimal `xStar` and dual optimal `pStar` satisfy `r j > ⟪a j, pStar⟫_ℝ → xStar j = 1`
and `r j < ⟪a j, pStar⟫_ℝ → xStar j = 0`. -/
theorem olp_complementary_slackness (hn : 1 ≤ n) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 < d i)
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r xStar : Fin n → ℝ} {pStar : EuclideanSpace ℝ (Fin m)}
    (hx_opt : olpPrimalFeasible a ((n : ℝ) • d) xStar ∧
      ∀ x, olpPrimalFeasible a ((n : ℝ) • d) x → olpPrimalObj r x ≤ olpPrimalObj r xStar)
    (hp_opt : (∀ i, 0 ≤ pStar i) ∧
      ∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p) :
    (∀ j, ⟪a j, pStar⟫_ℝ < r j → xStar j = 1) ∧ ∀ j, r j < ⟪a j, pStar⟫_ℝ → xStar j = 0 := by
  obtain ⟨x0, p0, hx0, hx0_opt, hp0, hp0_opt, heq0⟩ := olp_strong_duality hn hd a r
  exact olp_complementary_slackness_of_eq hn hx_opt.1 hp_opt.1 (by
    rw [le_antisymm (hx0_opt xStar hx_opt.1) (hx_opt.2 x0 hx0),
      le_antisymm (hp_opt.2 p0 hp0) (hp0_opt pStar hp_opt.1), heq0])

/-- Convexity of `p ↦ olpH d p a r` on `Set.univ`. -/
theorem convexOn_olpH (d a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    ConvexOn ℝ Set.univ (fun p ↦ olpH d p a r) :=
  ((innerSL ℝ d).toLinearMap.convexOn convex_univ).add (((convexOn_const r convex_univ).add
    ((-(innerSL ℝ a).toLinearMap).convexOn convex_univ)).sup (convexOn_const 0 convex_univ))

/-- Convexity of `olpDualObj d a r` on `Set.univ`. -/
theorem convexOn_olpDualObj (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (olpDualObj d a r) :=
  ((innerSL ℝ d).toLinearMap.convexOn convex_univ).add
    (ConvexOn.smul (by positivity) ⟨convex_univ, fun p _ q _ s t hs ht hst ↦ by
      simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun j _ ↦ (((convexOn_const (r j) convex_univ).add
        ((-(innerSL ℝ (a j)).toLinearMap).convexOn convex_univ)).sup
        (convexOn_const 0 convex_univ)).2 trivial trivial hs ht hst⟩)

/-! ### 1b. Canonical Borel-Measurable Empirical Dual Optimizer -/

private lemma midpoint_norm_sq (u v : EuclideanSpace ℝ (Fin m)) :
    ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
  have h1 := norm_add_sq_real ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v)
  have h2 := norm_sub_sq_real u v
  rw [norm_smul, norm_smul, inner_smul_left, inner_smul_right] at h1
  norm_num [Real.norm_eq_abs] at h1; linarith

private lemma continuous_olpDualObj_triple_form :
    Continuous (fun zp : (EuclideanSpace ℝ (Fin m) ×
        (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      olpDualObj zp.1.1 zp.1.2.1 zp.1.2.2 zp.2) := by
  simp_rw [olpDualObj_def]
  let Z := EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
  have hd : Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦ zp.1.1) :=
    continuous_fst.comp continuous_fst
  have ha : ∀ j : Fin n, Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦ zp.1.2.1 j) :=
    fun j ↦ (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hr : ∀ j : Fin n, Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦ zp.1.2.2 j) :=
    fun j ↦ (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hterm : ∀ j : Fin n, Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦
      max (zp.1.2.2 j - ⟪zp.1.2.1 j, zp.2⟫_ℝ) 0) :=
    fun j ↦ ((hr j).sub ((ha j).inner continuous_snd)).max continuous_const
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦ ∑ j ∈ s,
        max (zp.1.2.2 j - ⟪zp.1.2.1 j, zp.2⟫_ℝ) 0) := fun s ↦
    Finset.induction_on s (by simp_rw [Finset.sum_empty]; exact continuous_const)
      fun j s hj ih ↦ by simp_rw [Finset.sum_insert hj]; exact (hterm j).add ih
  exact (hd.inner continuous_snd).add (continuous_const.mul (hsum Finset.univ))

private lemma continuous_olpDualObj (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) : Continuous (olpDualObj d a r) :=
  continuous_olpDualObj_triple_form.comp (continuous_const (y := (d, a, r)) |>.prodMk continuous_id)

private lemma exists_unique_minNorm_olpDualOpt (d : EuclideanSpace ℝ (Fin m))
    {d_under rbar : ℝ} (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃! pStar, pStar ∈ omegaP d_under rbar ∧
      (∀ p ∈ omegaP d_under rbar, olpDualObj d a r pStar ≤ olpDualObj d a r p) ∧
      ∀ p ∈ omegaP d_under rbar,
        (∀ q ∈ omegaP d_under rbar, olpDualObj d a r p ≤ olpDualObj d a r q) →
        ‖pStar‖ ^ 2 ≤ ‖p‖ ^ 2 := by
  have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ omegaP d_under rbar :=
    mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
  have hK_cpt : IsCompact (omegaP (m := m) d_under rbar) := isCompact_omegaP d_under rbar
  obtain ⟨p₀, hp₀K, hp₀_min⟩ :=
    hK_cpt.exists_isMinOn ⟨0, h0K⟩ (continuous_olpDualObj d a r).continuousOn
  let M : Set (EuclideanSpace ℝ (Fin m)) :=
    {p ∈ omegaP d_under rbar | ∀ q ∈ omegaP d_under rbar, olpDualObj d a r p ≤ olpDualObj d a r q}
  have hp₀M : p₀ ∈ M := ⟨hp₀K, fun q hq ↦ hp₀_min hq⟩
  have hM_eq : M = omegaP d_under rbar ∩ {p | olpDualObj d a r p ≤ olpDualObj d a r p₀} := by
    ext p; exact ⟨fun h ↦ ⟨h.1, h.2 p₀ hp₀K⟩, fun h ↦ ⟨h.1, fun q hq ↦ h.2.trans (hp₀_min hq)⟩⟩
  have hM_cpt : IsCompact M :=
    hK_cpt.of_isClosed_subset (hM_eq ▸ hK_cpt.isClosed.inter
      (isClosed_le (continuous_olpDualObj d a r) continuous_const)) fun _ h ↦ h.1
  obtain ⟨pStar, hpStarM, hpStar_norm⟩ :=
    hM_cpt.exists_isMinOn ⟨p₀, hp₀M⟩ (continuous_norm.pow 2).continuousOn
  refine ⟨pStar, ⟨hpStarM.1, hpStarM.2, fun p hp hp_min ↦ hpStar_norm ⟨hp, hp_min⟩⟩, ?_⟩
  rintro p ⟨hpK, hp_min, hp_norm⟩
  have hnorm_eq : ‖p‖ ^ 2 = ‖pStar‖ ^ 2 :=
    le_antisymm (hp_norm pStar hpStarM.1 hpStarM.2) (hpStar_norm ⟨hpK, hp_min⟩)
  let w := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • pStar
  have hwK : w ∈ omegaP d_under rbar :=
    convex_omegaP d_under rbar hpK hpStarM.1 (by norm_num) (by norm_num) (by norm_num)
  have hw_min : ∀ q ∈ omegaP d_under rbar, olpDualObj d a r w ≤ olpDualObj d a r q := fun q hq ↦ by
    have hconv := (convexOn_olpDualObj d a r).2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (x := p) (y := pStar)
    simp only [smul_eq_mul] at hconv
    linarith [hp_min q hq, hpStarM.2 q hq]
  have hsq : ‖p - pStar‖ ^ 2 ≤ 0 := by linarith [hp_norm w hwK hw_min, midpoint_norm_sq p pStar]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private lemma exists_unique_tikhonov_olpDualOpt (d : EuclideanSpace ℝ (Fin m))
    {d_under rbar : ℝ} (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (k : ℕ)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃! pStar, pStar ∈ omegaP d_under rbar ∧
      ∀ q ∈ omegaP d_under rbar,
        olpDualObj d a r pStar + (1 / (k + 1 : ℝ)) * ‖pStar‖ ^ 2 ≤
          olpDualObj d a r q + (1 / (k + 1 : ℝ)) * ‖q‖ ^ 2 := by
  have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ omegaP d_under rbar :=
    mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
  have hK_cpt : IsCompact (omegaP (m := m) d_under rbar) := isCompact_omegaP d_under rbar
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hcont : Continuous (fun p ↦ olpDualObj d a r p + ε * ‖p‖ ^ 2) :=
    (continuous_olpDualObj d a r).add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨pStar, hpStarK, hpStar_min⟩ := hK_cpt.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨pStar, ⟨hpStarK, fun q hq ↦ hpStar_min hq⟩, ?_⟩
  rintro p ⟨hpK, hp_min⟩
  have hval_eq : olpDualObj d a r p + ε * ‖p‖ ^ 2 = olpDualObj d a r pStar + ε * ‖pStar‖ ^ 2 :=
    le_antisymm (hp_min pStar hpStarK) (hpStar_min hpK)
  let w := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • pStar
  have hwK : w ∈ omegaP d_under rbar :=
    convex_omegaP d_under rbar hpK hpStarK (by norm_num) (by norm_num) (by norm_num)
  have hconv := (convexOn_olpDualObj d a r).2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (x := p) (y := pStar)
  simp only [smul_eq_mul] at hconv
  have hsq : ε * ((1 / 4 : ℝ) * ‖p - pStar‖ ^ 2) ≤ 0 := by
    have hmid := midpoint_norm_sq p pStar
    have hle := hp_min w hwK
    nlinarith
  have hsq0 : ‖p - pStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Canonical Borel-measurable empirical dual optimizer: when `0 < d_under` and `0 ≤ rbar`,
the unique minimum-norm minimizer of `olpDualObj d a r` on `omegaP d_under rbar` (else `0`). -/
def olpDualOptSelector (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  if h : 0 < d_under ∧ 0 ≤ rbar then
    Classical.choose (exists_unique_minNorm_olpDualOpt d h.1 h.2 a r)
  else 0

/-- For `0 < d_under` and `0 ≤ rbar`, `olpDualOptSelector` lies in `omegaP d_under rbar`. -/
theorem olpDualOptSelector_mem_omegaP (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    olpDualOptSelector d d_under rbar a r ∈ omegaP d_under rbar := by
  simp only [olpDualOptSelector, hd_pos, hrbar, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_minNorm_olpDualOpt d hd_pos hrbar a r)).1.1

/-- For `0 < d_under` and `0 ≤ rbar`, `olpDualOptSelector` minimizes `olpDualObj d a r` over
`omegaP d_under rbar`. -/
theorem olpDualOptSelector_le_of_mem_omegaP (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar) :
    olpDualObj d a r (olpDualOptSelector d d_under rbar a r) ≤ olpDualObj d a r p := by
  simp only [olpDualOptSelector, hd_pos, hrbar, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_minNorm_olpDualOpt d hd_pos hrbar a r)).1.2.1 p hp

/-- Under `0 < d_under ≤ d i` and `|r j| ≤ rbar`, `olpDualOptSelector` is a global minimizer of
`olpDualObj d a r` on the nonnegative orthant `{p | ∀ i, 0 ≤ p i}`. -/
theorem olpDualOptSelector_isGlobalMin {d : EuclideanSpace ℝ (Fin m)} {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (hd : ∀ i, d_under ≤ d i)
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ} (hr : ∀ j, |r j| ≤ rbar)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    olpDualObj d a r (olpDualOptSelector d d_under rbar a r) ≤ olpDualObj d a r p := by
  by_cases hmem : p ∈ omegaP d_under rbar
  · exact olpDualOptSelector_le_of_mem_omegaP d hd_pos hrbar a r hmem
  · have hsum_gt : rbar / d_under < ∑ i : Fin m, p i := by
      by_contra! hle; exact hmem ⟨hp, hle⟩
    have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ omegaP d_under rbar :=
      mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
    have hopt_le : olpDualObj d a r (olpDualOptSelector d d_under rbar a r) ≤ rbar :=
      (olpDualOptSelector_le_of_mem_omegaP d hd_pos hrbar a r h0K).trans
        (olpDualObj_zero_le hr hrbar)
    have hdp_ge : d_under * ∑ i : Fin m, p i ≤ ⟪d, p⟫_ℝ := by
      rw [mul_sum, inner_eq_sum]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (hp i)
    have hrbar_lt : rbar < d_under * ∑ i : Fin m, p i := by
      rw [mul_comm]; exact (div_lt_iff₀ hd_pos).mp hsum_gt
    have hp_ge : ⟪d, p⟫_ℝ ≤ olpDualObj d a r p := by
      rw [olpDualObj_def]
      exact le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ le_max_right _ _))
    linarith

/-- Joint Borel measurability of `(d, a, r) ↦ olpDualOptSelector d d_under rbar a r`, proved via
Tikhonov regularization and pointwise convergence of unique regularized minimizers. -/
theorem measurable_olpDualOptSelector_joint (d_under rbar : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) ×
        (Fin n → ℝ) ↦ olpDualOptSelector z.1 d_under rbar z.2.1 z.2.2) := by
  by_cases h : 0 < d_under ∧ 0 ≤ rbar
  · let Z := EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
    let pSeq : ℕ → Z → EuclideanSpace ℝ (Fin m) := fun k z ↦
      Classical.choose (exists_unique_tikhonov_olpDualOpt z.1 h.1 h.2 k z.2.1 z.2.2)
    have hpSeq_spec (k : ℕ) (z : Z) :=
      Classical.choose_spec (exists_unique_tikhonov_olpDualOpt z.1 h.1 h.2 k z.2.1 z.2.2)
    have hK_cpt : IsCompact (omegaP (m := m) d_under rbar) := isCompact_omegaP d_under rbar
    have hcont_k (k : ℕ) : Continuous (pSeq k) := by
      refine continuous_iff_seqContinuous.mpr fun u z hu ↦ ?_
      refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
      obtain ⟨y, hyK, ψ, hψ, hlim⟩ := hK_cpt.tendsto_subseq fun j ↦ (hpSeq_spec k (u (φ j))).1.1
      refine ⟨ψ, ?_⟩
      have hu_sub : Tendsto (fun j ↦ u (φ (ψ j))) atTop (𝓝 z) :=
        hu.comp (hφ.comp hψ.tendsto_atTop)
      let ε : ℝ := 1 / (k + 1 : ℝ)
      have hf_joint : Continuous (fun zp : Z × EuclideanSpace ℝ (Fin m) ↦
          olpDualObj zp.1.1 zp.1.2.1 zp.1.2.2 zp.2 + ε * ‖zp.2‖ ^ 2) :=
        continuous_olpDualObj_triple_form.add
          (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))
      have hy_min : ∀ q ∈ omegaP d_under rbar,
          olpDualObj z.1 z.2.1 z.2.2 y + ε * ‖y‖ ^ 2 ≤
            olpDualObj z.1 z.2.1 z.2.2 q + ε * ‖q‖ ^ 2 :=
        fun q hq ↦ le_of_tendsto_of_tendsto
          (hf_joint.continuousAt.tendsto.comp (hu_sub.prodMk_nhds hlim))
          (hf_joint.continuousAt.tendsto.comp (hu_sub.prodMk_nhds tendsto_const_nhds))
          (Eventually.of_forall fun j ↦ (hpSeq_spec k (u (φ (ψ j)))).1.2 q hq)
      have hy_eq : y = pSeq k z := (hpSeq_spec k z).2 y ⟨hyK, hy_min⟩
      rw [← hy_eq]; exact hlim
    have hlim_z (z : Z) :
        Tendsto (fun k ↦ pSeq k z) atTop
          (𝓝 (olpDualOptSelector z.1 d_under rbar z.2.1 z.2.2)) := by
      refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
      obtain ⟨y, hyK, ψ, hψ, hlim⟩ := hK_cpt.tendsto_subseq fun j ↦ (hpSeq_spec (φ j) z).1.1
      refine ⟨ψ, ?_⟩
      have hsub_top : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
        hφ.comp hψ.tendsto_atTop
      have hε_zero : Tendsto (fun j ↦ (1 : ℝ) / ((φ (ψ j) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_top
      have hy_min : ∀ q ∈ omegaP d_under rbar,
          olpDualObj z.1 z.2.1 z.2.2 y ≤ olpDualObj z.1 z.2.1 z.2.2 q := by
        intro q hq
        have hle_j : ∀ j, olpDualObj z.1 z.2.1 z.2.2 (pSeq (φ (ψ j)) z) ≤
            olpDualObj z.1 z.2.1 z.2.2 q + (1 / ((φ (ψ j) : ℝ) + 1)) * ‖q‖ ^ 2 := fun j ↦ by
          have h1 := (hpSeq_spec (φ (ψ j)) z).1.2 q hq
          have h2 : 0 ≤ (1 / ((φ (ψ j) : ℝ) + 1)) * ‖pSeq (φ (ψ j)) z‖ ^ 2 := by positivity
          linarith
        have hrhs : Tendsto (fun j ↦ olpDualObj z.1 z.2.1 z.2.2 q +
            (1 / ((φ (ψ j) : ℝ) + 1)) * ‖q‖ ^ 2) atTop (𝓝 (olpDualObj z.1 z.2.1 z.2.2 q)) := by
          simpa using tendsto_const_nhds.add (hε_zero.mul_const (‖q‖ ^ 2))
        exact le_of_tendsto_of_tendsto
          ((continuous_olpDualObj z.1 z.2.1 z.2.2).continuousAt.tendsto.comp hlim) hrhs
          (Eventually.of_forall hle_j)
      have hy_norm : ∀ q ∈ omegaP d_under rbar,
          (∀ w ∈ omegaP d_under rbar,
            olpDualObj z.1 z.2.1 z.2.2 q ≤ olpDualObj z.1 z.2.1 z.2.2 w) →
          ‖y‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        intro q hq hq_min
        have hle_j : ∀ j, ‖pSeq (φ (ψ j)) z‖ ^ 2 ≤ ‖q‖ ^ 2 := fun j ↦ by
          have h1 := (hpSeq_spec (φ (ψ j)) z).1.2 q hq
          have h2 := hq_min (pSeq (φ (ψ j)) z) (hpSeq_spec (φ (ψ j)) z).1.1
          have hεp : 0 < (1 : ℝ) / ((φ (ψ j) : ℝ) + 1) := by positivity
          nlinarith
        exact le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp hlim)
          (Eventually.of_forall hle_j)
      have huniq := Classical.choose_spec (exists_unique_minNorm_olpDualOpt z.1 h.1 h.2 z.2.1 z.2.2)
      have hy_eq : y = olpDualOptSelector z.1 d_under rbar z.2.1 z.2.2 := by
        simp only [olpDualOptSelector, h]
        exact huniq.2 y ⟨hyK, hy_min, hy_norm⟩
      rw [← hy_eq]; exact hlim
    exact measurable_of_tendsto_metrizable (fun k ↦ (hcont_k k).measurable)
      (tendsto_pi_nhds.mpr hlim_z)
  · simp only [olpDualOptSelector, h]
    exact measurable_const

/-- Borel measurability of `(a, r) ↦ olpDualOptSelector d d_under rbar a r`, proved via
`measurable_olpDualOptSelector_joint`. -/
theorem measurable_olpDualOptSelector (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      olpDualOptSelector d d_under rbar z.1 z.2) := by
  have hg : Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦ (d, z)) :=
    measurable_const.prodMk measurable_id
  have hcomp := (measurable_olpDualOptSelector_joint (m := m) (n := n) d_under rbar).comp hg
  have heq :
      ((fun z : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
          olpDualOptSelector z.1 d_under rbar z.2.1 z.2.2) ∘
        fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦ (d, z)) =
      (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
        olpDualOptSelector d d_under rbar z.1 z.2) := by
    funext z; simp only [Function.comp_apply]
  rwa [← heq]

private lemma olpDualObj_nonneg_of_nonneg {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ olpDualObj d a r p := by
  rw [olpDualObj_def, inner_eq_sum]
  exact add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hd i) (hp i))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ le_max_right _ _))

private lemma exists_olpDualOpt_nonneg {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃ pStar : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ pStar i) ∧
      ∀ p : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ p i) →
        olpDualObj d a r pStar ≤ olpDualObj d a r p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun _ ↦ le_rfl, fun p hp ↦ ?_⟩
    simp only [olpDualObj_def, Nat.cast_zero, div_zero, zero_mul, add_zero, inner_zero_right]
    rw [inner_eq_sum]
    exact sum_nonneg fun i _ ↦ mul_nonneg (hd i) (hp i)
  · classical
    let A : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ := Matrix.of fun row j ↦
      match row with | .inl i => -a j i | .inr j' => if j' = j then -1 else 0
    let b : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i ↦ -((n : ℝ) * d i)) (fun _ ↦ -1)
    let c : Fin n → ℝ := fun j ↦ -r j
    have hfeas_iff (x) : LinearProgramming.IsIneqPrimalFeasible A b x ↔
        olpPrimalFeasible a ((n : ℝ) • d) x := by
      rw [LinearProgramming.isIneqPrimalFeasible_iff, olpPrimalFeasible_iff, Sum.forall]
      simp_rw [show ∀ i, (A *ᵥ x) (.inl i) = -∑ j : Fin n, a j i * x j from fun i ↦ by
          simp [A, Matrix.mulVec, dotProduct, neg_mul, sum_neg_distrib],
        show ∀ j', (A *ᵥ x) (.inr j') = -x j' from fun j' ↦ by simp [A, Matrix.mulVec, dotProduct],
        b, Sum.elim_inl, Sum.elim_inr, neg_le_neg_iff, PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun ⟨⟨hi, hj⟩, hx0⟩ ↦ ⟨hi, fun j ↦ ⟨hx0 j, hj j⟩⟩,
        fun ⟨hi, h01⟩ ↦ ⟨⟨hi, fun j ↦ (h01 j).2⟩, fun j ↦ (h01 j).1⟩⟩
    have hP : ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x :=
      ⟨0, (hfeas_iff 0).mpr ⟨fun i ↦ by
        simpa [PiLp.smul_apply, smul_eq_mul] using mul_nonneg (Nat.cast_nonneg n) (hd i),
        fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
    have hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsIneqPrimalFeasible A b x}) :=
      ⟨-(∑ j : Fin n, |r j|), by
        rintro _ ⟨x, hx, rfl⟩; have hx' := (hfeas_iff x).mp hx
        change -(∑ j : Fin n, |r j|) ≤ ∑ j : Fin n, c j * x j; rw [← sum_neg_distrib]
        exact sum_le_sum fun j _ ↦ by
          have := (mul_le_mul_of_nonneg_right (le_abs_self _) (hx'.2 j).1).trans
            (by simpa using mul_le_mul_of_nonneg_left (hx'.2 j).2 (abs_nonneg (r j)))
          simp only [c, neg_mul]; linarith⟩
    obtain ⟨_xStar, yStar, _hxStar, hyStar, _hgap⟩ :=
      LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
    let pStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ yStar (.inl i)
    have hpStar_nn : ∀ i, 0 ≤ pStar i := fun i ↦ hyStar.isIneqDualFeasible.nonneg (.inl i)
    have hAT (p : EuclideanSpace ℝ (Fin m)) (y_inr : Fin n → ℝ) (j : Fin n) :
        (Aᵀ *ᵥ Sum.elim p y_inr) j = -⟪a j, p⟫_ℝ - y_inr j := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, ite_mul,
        one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_eq_sum]; ring
    have hdual_eq (p : EuclideanSpace ℝ (Fin m)) (y_inr : Fin n → ℝ) :
        -(b ⬝ᵥ Sum.elim p y_inr) = (n : ℝ) * ⟪d, p⟫_ℝ + ∑ j : Fin n, y_inr j ∧
        (n : ℝ) * olpDualObj d a r p = (n : ℝ) * ⟪d, p⟫_ℝ + ∑ j : Fin n, max (r j - ⟪a j, p⟫_ℝ) 0 :=
      ⟨by simp only [b, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
        one_mul, sum_neg_distrib, inner_eq_sum, neg_add_rev, neg_neg, mul_assoc, mul_sum]; ring,
       by rw [olpDualObj_def, mul_add, ← mul_assoc,
         show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)],
         one_mul]⟩
    have hyStar_eq : yStar = Sum.elim pStar (fun j ↦ yStar (.inr j)) :=
      funext fun row ↦ by cases row <;> rfl
    have hyStar_ge : (n : ℝ) * olpDualObj d a r pStar ≤ -(b ⬝ᵥ yStar) := by
      have hyf := hyStar.isIneqDualFeasible
      obtain ⟨hb1, hnd1⟩ := hdual_eq pStar (fun j ↦ yStar (.inr j)); rw [hyStar_eq, hb1, hnd1]
      refine add_le_add_right (sum_le_sum fun j _ ↦ ?_) _
      have hj := hyf.le j; rw [hyStar_eq, hAT] at hj
      exact max_le (by simp only [c] at hj; linarith) (hyf.nonneg (.inr j))
    refine ⟨pStar, hpStar_nn, fun p hp ↦ ?_⟩
    have hy_feas : LinearProgramming.IsIneqDualFeasible A c
        (Sum.elim p (fun j ↦ max (r j - ⟪a j, p⟫_ℝ) 0)) := by
      rw [LinearProgramming.isIneqDualFeasible_iff]
      refine ⟨fun j ↦ ?_, fun row ↦ by rcases row with i | j; exacts [hp i, le_max_right _ _]⟩
      rw [hAT]; simp only [c]; linarith [le_max_left (r j - ⟪a j, p⟫_ℝ) 0]
    have hle := hyStar.dotProduct_le hy_feas
    obtain ⟨hb1, hnd1⟩ := hdual_eq p (fun j ↦ max (r j - ⟪a j, p⟫_ℝ) 0)
    exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
      (by linarith [hb1, hnd1, hyStar_ge])

private lemma exists_unique_minNorm_olpDualOpt_orthant {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃! pStar, (∀ i, 0 ≤ pStar i) ∧
      (∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p) ∧
      ∀ p, (∀ i, 0 ≤ p i) →
        (∀ q, (∀ i, 0 ≤ q i) → olpDualObj d a r p ≤ olpDualObj d a r q) →
        ‖pStar‖ ^ 2 ≤ ‖p‖ ^ 2 := by
  obtain ⟨p₀, hp₀_nn, hp₀_min⟩ := exists_olpDualOpt_nonneg hd a r
  let K : Set (EuclideanSpace ℝ (Fin m)) := {p | ∀ i, 0 ≤ p i}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ i : Fin m, {p : EuclideanSpace ℝ (Fin m) | (0 : ℝ) ≤ p i} by ext p; simp [K]]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)
  let M : Set (EuclideanSpace ℝ (Fin m)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖p₀‖ ∩ K ∩
      {p | olpDualObj d a r p ≤ olpDualObj d a r p₀}
  have hp₀M : p₀ ∈ M :=
    ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, hp₀_nn⟩,
      show olpDualObj d a r p₀ ≤ olpDualObj d a r p₀ from le_rfl⟩
  have hM_closed : IsClosed M :=
    (Metric.isClosed_closedBall.inter hK_closed).inter
      (isClosed_le (continuous_olpDualObj d a r) continuous_const)
  have hM_cpt : IsCompact M :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖p₀‖).of_isClosed_subset hM_closed
      fun _ h ↦ h.1.1
  obtain ⟨pStar, hpStarM, hpStar_norm⟩ :=
    hM_cpt.exists_isMinOn ⟨p₀, hp₀M⟩ (continuous_norm.pow 2).continuousOn
  have hpStar_nn : ∀ i, 0 ≤ pStar i := hpStarM.1.2
  have hpStar_min : ∀ p, (∀ i, 0 ≤ p i) → olpDualObj d a r pStar ≤ olpDualObj d a r p :=
    fun p hp ↦ hpStarM.2.trans (hp₀_min p hp)
  have hpStar_norm_all : ∀ p, (∀ i, 0 ≤ p i) →
      (∀ q, (∀ i, 0 ≤ q i) → olpDualObj d a r p ≤ olpDualObj d a r q) →
      ‖pStar‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    intro p hp hp_min
    by_cases hnorm : ‖p‖ ≤ ‖p₀‖
    · exact hpStar_norm ⟨⟨mem_closedBall_zero_iff.mpr hnorm, hp⟩, hp_min p₀ hp₀_nn⟩
    · have h1 : ‖pStar‖ ≤ ‖p₀‖ := mem_closedBall_zero_iff.mp hpStarM.1.1
      exact sq_le_sq' (by linarith [norm_nonneg pStar, norm_nonneg p])
        (h1.trans (le_of_not_ge hnorm))
  refine ⟨pStar, ⟨hpStar_nn, hpStar_min, hpStar_norm_all⟩, ?_⟩
  rintro p ⟨hp_nn, hp_min, hp_norm⟩
  have hnorm_eq : ‖p‖ ^ 2 = ‖pStar‖ ^ 2 :=
    le_antisymm (hp_norm pStar hpStar_nn hpStar_min) (hpStar_norm_all p hp_nn hp_min)
  let w := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • pStar
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    add_nonneg (mul_nonneg (by norm_num) (hp_nn i)) (mul_nonneg (by norm_num) (hpStar_nn i))
  have hw_min : ∀ q, (∀ i, 0 ≤ q i) → olpDualObj d a r w ≤ olpDualObj d a r q := fun q hq ↦ by
    have hconv := (convexOn_olpDualObj d a r).2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (x := p) (y := pStar)
    simp only [smul_eq_mul] at hconv; linarith [hp_min q hq, hpStar_min q hq]
  have hsq : ‖p - pStar‖ ^ 2 ≤ 0 := by linarith [hp_norm w hw_nn hw_min, midpoint_norm_sq p pStar]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private lemma exists_unique_tikhonov_olpDualOpt_orthant {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (k : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    ∃! pStar, (∀ i, 0 ≤ pStar i) ∧
      ∀ q, (∀ i, 0 ≤ q i) →
        olpDualObj d a r pStar + (1 / (k + 1 : ℝ)) * ‖pStar‖ ^ 2 ≤
          olpDualObj d a r q + (1 / (k + 1 : ℝ)) * ‖q‖ ^ 2 := by
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  let R : ℝ := Real.sqrt (olpDualObj d a r 0 / ε)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let K : Set (EuclideanSpace ℝ (Fin m)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R ∩ {p | ∀ i, 0 ≤ p i}
  have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ K :=
    ⟨Metric.mem_closedBall_self hR_nonneg, fun _ ↦ le_rfl⟩
  have hK_closed : IsClosed K := by
    rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R ∩
        ⋂ i : Fin m, {p : EuclideanSpace ℝ (Fin m) | (0 : ℝ) ≤ p i} by ext p; simp [K]]
    exact Metric.isClosed_closedBall.inter (isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset hK_closed
      fun _ h ↦ h.1
  have hcont : Continuous (fun p ↦ olpDualObj d a r p + ε * ‖p‖ ^ 2) :=
    (continuous_olpDualObj d a r).add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨pStar, hpStarK, hpStar_min⟩ := hK_cpt.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hpStar_all : ∀ q, (∀ i, 0 ≤ q i) →
      olpDualObj d a r pStar + ε * ‖pStar‖ ^ 2 ≤ olpDualObj d a r q + ε * ‖q‖ ^ 2 := by
    intro q hq
    by_cases hball : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
    · exact hpStar_min ⟨hball, hq⟩
    · have hR_lt : R < ‖q‖ := not_le.mp (fun hle ↦ hball (mem_closedBall_zero_iff.mpr hle))
      have h0_nn : 0 ≤ olpDualObj d a r 0 := olpDualObj_nonneg_of_nonneg hd a r fun _ ↦ le_rfl
      have hR_sq : R ^ 2 = olpDualObj d a r 0 / ε := Real.sq_sqrt (div_nonneg h0_nn hε_pos.le)
      have hsq_lt : olpDualObj d a r 0 / ε < ‖q‖ ^ 2 := by
        rw [← hR_sq]; exact pow_lt_pow_left₀ hR_lt hR_nonneg two_ne_zero
      have hmul_lt : olpDualObj d a r 0 < ε * ‖q‖ ^ 2 := by
        rw [mul_comm]; exact (div_lt_iff₀ hε_pos).mp hsq_lt
      have hq_nn : 0 ≤ olpDualObj d a r q := olpDualObj_nonneg_of_nonneg hd a r hq
      have hp_le0 : olpDualObj d a r pStar + ε * ‖pStar‖ ^ 2 ≤ olpDualObj d a r 0 := by
        simpa using hpStar_min h0K
      linarith
  refine ⟨pStar, ⟨hpStarK.2, hpStar_all⟩, ?_⟩
  rintro p ⟨hp_nn, hp_min⟩
  let w := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • pStar
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    add_nonneg (mul_nonneg (by norm_num) (hp_nn i)) (mul_nonneg (by norm_num) (hpStarK.2 i))
  have hconv := (convexOn_olpDualObj d a r).2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (x := p) (y := pStar)
  simp only [smul_eq_mul] at hconv
  have hsq : ε * ((1 / 4 : ℝ) * ‖p - pStar‖ ^ 2) ≤ 0 := by
    have hmid := midpoint_norm_sq p pStar
    have hle1 := hp_min w hw_nn
    have hle2 := hp_min pStar hpStarK.2
    have hle3 := hpStar_all p hp_nn
    nlinarith
  have hsq0 : ‖p - pStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Canonical jointly Borel-measurable empirical dual optimizer over the full nonnegative orthant
`{p | ∀ i, 0 ≤ p i}`: when `∀ i, 0 ≤ d i`, returns the unique minimum-norm global minimizer of
`olpDualObj d a r` on `{p | ∀ i, 0 ≤ p i}` (falling back to `0` otherwise). -/
def olpDualOptSelectorOrthant (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  if hd : ∀ i, 0 ≤ d i then
    Classical.choose (exists_unique_minNorm_olpDualOpt_orthant hd a r)
  else 0

/-- Every coordinate of `olpDualOptSelectorOrthant d a r` is nonnegative. -/
theorem olpDualOptSelectorOrthant_nonneg (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (i : Fin m) :
    0 ≤ olpDualOptSelectorOrthant d a r i := by
  dsimp only [olpDualOptSelectorOrthant]
  split_ifs with hd
  · exact (Classical.choose_spec (exists_unique_minNorm_olpDualOpt_orthant hd a r)).1.1 i
  · exact le_rfl

/-- For `∀ i, 0 ≤ d i`, `olpDualOptSelectorOrthant d a r` minimizes `olpDualObj d a r` over the
nonnegative orthant `{p | ∀ i, 0 ≤ p i}`. -/
theorem olpDualOptSelectorOrthant_isGlobalMin {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    olpDualObj d a r (olpDualOptSelectorOrthant d a r) ≤ olpDualObj d a r p := by
  dsimp only [olpDualOptSelectorOrthant]; split_ifs with hd'
  · exact (Classical.choose_spec (exists_unique_minNorm_olpDualOpt_orthant hd' a r)).1.2.1 p hp
  · exact absurd hd hd'

/-- Joint Borel measurability of `(d, a, r) ↦ olpDualOptSelectorOrthant d a r` over all inputs,
proved via Tikhonov regularization and pointwise convergence on the closed nonnegative orthant
`∀ i, 0 ≤ d i`. -/
theorem measurable_olpDualOptSelectorOrthant :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) ×
        (Fin n → ℝ) ↦ olpDualOptSelectorOrthant z.fst z.snd.fst z.snd.snd) := by
  let Z := EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
  let D : Set Z := {z : Z | ∀ i, 0 ≤ z.1 i}
  have hD_closed : IsClosed D := by
    rw [show D = ⋂ i : Fin m, {z : Z | (0 : ℝ) ≤ z.1 i} by ext z; simp [D]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst)
  have hD_meas : MeasurableSet D := hD_closed.measurableSet
  let pSeq : ℕ → Z → EuclideanSpace ℝ (Fin m) := fun k z ↦
    if hd : ∀ i, 0 ≤ z.1 i then
      Classical.choose (exists_unique_tikhonov_olpDualOpt_orthant hd k z.2.1 z.2.2)
    else 0
  have hpSeq_spec (k : ℕ) {z : Z} (hz : ∀ i, 0 ≤ z.1 i) :
      (∀ i, 0 ≤ pSeq k z i) ∧
        ∀ q, (∀ i, 0 ≤ q i) →
          olpDualObj z.1 z.2.1 z.2.2 (pSeq k z) + (1 / (k + 1 : ℝ)) * ‖pSeq k z‖ ^ 2 ≤
            olpDualObj z.1 z.2.1 z.2.2 q + (1 / (k + 1 : ℝ)) * ‖q‖ ^ 2 := by
    dsimp only [pSeq]; split_ifs with hz'
    · exact (Classical.choose_spec (exists_unique_tikhonov_olpDualOpt_orthant hz' k z.2.1 z.2.2)).1
    · exact absurd hz hz'
  have hcont_sub (k : ℕ) : Continuous (fun z : D ↦ pSeq k z.1) := by
    refine continuous_iff_seqContinuous.mpr fun u z hu ↦ ?_
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hε_pos : 0 < ε := by positivity
    have hf0_cont : Continuous (fun w : Z ↦ olpDualObj w.1 w.2.1 w.2.2 0) :=
      continuous_olpDualObj_triple_form.comp (continuous_id.prodMk continuous_const)
    have hu_val : Tendsto (fun j ↦ (u j : Z)) atTop (𝓝 (z : Z)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hu
    have hf0_tend : Tendsto (fun j ↦ olpDualObj (u j : Z).1 (u j : Z).2.1 (u j : Z).2.2 0)
        atTop (𝓝 (olpDualObj (z : Z).1 (z : Z).2.1 (z : Z).2.2 0)) :=
      hf0_cont.continuousAt.tendsto.comp hu_val
    obtain ⟨B, hB⟩ := hf0_tend.bddAbove_range
    let R : ℝ := Real.sqrt (max B 0 / ε)
    have hp_ball : ∀ j, pSeq k (u j : Z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      intro j
      have hspec := hpSeq_spec k (u j).2
      have hnn := olpDualObj_nonneg_of_nonneg (u j).2 (u j : Z).2.1 (u j : Z).2.2 hspec.1
      have hle0 : olpDualObj (u j : Z).1 (u j : Z).2.1 (u j : Z).2.2 (pSeq k (u j : Z)) +
          ε * ‖pSeq k (u j : Z)‖ ^ 2 ≤
          olpDualObj (u j : Z).1 (u j : Z).2.1 (u j : Z).2.2 0 := by
        simpa [ε] using hspec.2 0 fun _ ↦ le_rfl
      have hBj : olpDualObj (u j : Z).1 (u j : Z).2.1 (u j : Z).2.2 0 ≤ max B 0 :=
        (hB ⟨j, rfl⟩).trans (le_max_left B 0)
      have hsq : ‖pSeq k (u j : Z)‖ ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (le_max_right B 0) hε_pos.le), le_div_iff₀ hε_pos, mul_comm]
        linarith
      exact mem_closedBall_zero_iff.mpr (le_of_sq_le_sq hsq (Real.sqrt_nonneg _))
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨y, _, ψ, hψ, hlim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq
        fun j ↦ hp_ball (φ j)
    refine ⟨ψ, ?_⟩
    have hu_sub : Tendsto (fun j ↦ (u (φ (ψ j)) : Z)) atTop (𝓝 (z : Z)) :=
      hu_val.comp (hφ.comp hψ.tendsto_atTop)
    have hy_nn : ∀ i, 0 ≤ y i := fun i ↦
      ge_of_tendsto ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun j ↦ (hpSeq_spec k (u (φ (ψ j))).2).1 i)
    have hf_joint : Continuous (fun wp : Z × EuclideanSpace ℝ (Fin m) ↦
        olpDualObj wp.1.1 wp.1.2.1 wp.1.2.2 wp.2 + ε * ‖wp.2‖ ^ 2) :=
      continuous_olpDualObj_triple_form.add
        (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))
    have hy_min : ∀ q, (∀ i, 0 ≤ q i) →
        olpDualObj (z : Z).1 (z : Z).2.1 (z : Z).2.2 y + ε * ‖y‖ ^ 2 ≤
          olpDualObj (z : Z).1 (z : Z).2.1 (z : Z).2.2 q + ε * ‖q‖ ^ 2 :=
      fun q hq ↦ le_of_tendsto_of_tendsto
        (hf_joint.continuousAt.tendsto.comp (hu_sub.prodMk_nhds hlim))
        (hf_joint.continuousAt.tendsto.comp (hu_sub.prodMk_nhds tendsto_const_nhds))
        (Eventually.of_forall fun j ↦ (hpSeq_spec k (u (φ (ψ j))).2).2 q hq)
    have hy_eq : y = pSeq k (z : Z) := by
      dsimp only [pSeq]; split_ifs with hz'
      · exact (Classical.choose_spec
          (exists_unique_tikhonov_olpDualOpt_orthant hz' k (z : Z).2.1 (z : Z).2.2)).2
          y ⟨hy_nn, hy_min⟩
      · exact absurd z.2 hz'
    change Tendsto (fun j ↦ pSeq k (u (φ (ψ j)) : Z)) atTop (𝓝 (pSeq k (z : Z)))
    rw [← hy_eq]; exact hlim
  have hmeas_k (k : ℕ) : Measurable (pSeq k) := by
    intro s hs
    have hpre : pSeq k ⁻¹' s =
        ((↑) '' ((fun z : D ↦ pSeq k z.1) ⁻¹' s)) ∪
          (Dᶜ ∩ (fun _ : Z ↦ (0 : EuclideanSpace ℝ (Fin m))) ⁻¹' s) := by
      ext z
      by_cases hz : z ∈ D
      · simp [hz]
      · have hp0 : pSeq k z = 0 := by
          dsimp only [pSeq]; split_ifs with hz'
          · exact absurd hz' hz
          · rfl
        simp [hz, hp0]
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hD_meas).measurableSet_image.mpr
        ((hcont_sub k).measurable hs) |>.union
      (hD_meas.compl.inter (measurable_const hs))
  have hlim_z (z : Z) :
      Tendsto (fun k ↦ pSeq k z) atTop
        (𝓝 (olpDualOptSelectorOrthant z.1 z.2.1 z.2.2)) := by
    by_cases hz : ∀ i, 0 ≤ z.1 i
    · let pOpt := olpDualOptSelectorOrthant z.1 z.2.1 z.2.2
      have hpOpt_nn : ∀ i, 0 ≤ pOpt i := olpDualOptSelectorOrthant_nonneg z.1 z.2.1 z.2.2
      have hball : ∀ k, pSeq k z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖pOpt‖ := by
        intro k
        have h1 := (hpSeq_spec k hz).2 pOpt hpOpt_nn
        have h2 := olpDualOptSelectorOrthant_isGlobalMin hz z.2.1 z.2.2 (hpSeq_spec k hz).1
        have hεp : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        have hsq : ‖pSeq k z‖ ^ 2 ≤ ‖pOpt‖ ^ 2 := by nlinarith
        exact mem_closedBall_zero_iff.mpr (le_of_sq_le_sq hsq (norm_nonneg pOpt))
      refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
      obtain ⟨y, _, ψ, hψ, hlim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖pOpt‖).tendsto_subseq
          fun j ↦ hball (φ j)
      refine ⟨ψ, ?_⟩
      have hsub_top : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
        hφ.comp hψ.tendsto_atTop
      have hε_zero : Tendsto (fun j ↦ (1 : ℝ) / ((φ (ψ j) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_top
      have hy_nn : ∀ i, 0 ≤ y i := fun i ↦
        ge_of_tendsto
          ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousAt.tendsto.comp hlim)
          (Eventually.of_forall fun j ↦ (hpSeq_spec (φ (ψ j)) hz).1 i)
      have hy_min : ∀ q, (∀ i, 0 ≤ q i) →
          olpDualObj z.1 z.2.1 z.2.2 y ≤ olpDualObj z.1 z.2.1 z.2.2 q := by
        intro q hq
        have hle_j : ∀ j, olpDualObj z.1 z.2.1 z.2.2 (pSeq (φ (ψ j)) z) ≤
            olpDualObj z.1 z.2.1 z.2.2 q + (1 / ((φ (ψ j) : ℝ) + 1)) * ‖q‖ ^ 2 := fun j ↦ by
          have h1 := (hpSeq_spec (φ (ψ j)) hz).2 q hq
          have h2 : 0 ≤ (1 / ((φ (ψ j) : ℝ) + 1)) * ‖pSeq (φ (ψ j)) z‖ ^ 2 := by positivity
          linarith
        have hrhs : Tendsto (fun j ↦ olpDualObj z.1 z.2.1 z.2.2 q +
            (1 / ((φ (ψ j) : ℝ) + 1)) * ‖q‖ ^ 2) atTop (𝓝 (olpDualObj z.1 z.2.1 z.2.2 q)) := by
          simpa using tendsto_const_nhds.add (hε_zero.mul_const (‖q‖ ^ 2))
        exact le_of_tendsto_of_tendsto
          ((continuous_olpDualObj z.1 z.2.1 z.2.2).continuousAt.tendsto.comp hlim) hrhs
          (Eventually.of_forall hle_j)
      have hy_norm : ∀ q, (∀ i, 0 ≤ q i) →
          (∀ w, (∀ i, 0 ≤ w i) →
            olpDualObj z.1 z.2.1 z.2.2 q ≤ olpDualObj z.1 z.2.1 z.2.2 w) →
          ‖y‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        intro q hq hq_min
        have hle_j : ∀ j, ‖pSeq (φ (ψ j)) z‖ ^ 2 ≤ ‖q‖ ^ 2 := fun j ↦ by
          have h1 := (hpSeq_spec (φ (ψ j)) hz).2 q hq
          have h2 := hq_min (pSeq (φ (ψ j)) z) (hpSeq_spec (φ (ψ j)) hz).1
          have hεp : 0 < (1 / ((φ (ψ j) : ℝ) + 1)) := by positivity
          nlinarith
        exact le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp hlim)
          (Eventually.of_forall hle_j)
      have hy_eq : y = pOpt := by
        dsimp only [pOpt, olpDualOptSelectorOrthant]; split_ifs with hz'
        · exact (Classical.choose_spec
            (exists_unique_minNorm_olpDualOpt_orthant hz' z.2.1 z.2.2)).2
            y ⟨hy_nn, hy_min, hy_norm⟩
        · exact absurd hz hz'
      change Tendsto (fun j ↦ pSeq (φ (ψ j)) z) atTop (𝓝 pOpt)
      rw [← hy_eq]; exact hlim
    · dsimp only [pSeq, olpDualOptSelectorOrthant]
      split_ifs <;> first | contradiction | exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hmeas_k (tendsto_pi_nhds.mpr hlim_z)

end OLPFormulation

/-! ### 2. First- and Second-Order Identities (Lemma A.1, Lemma A.3, Proposition Q1) -/

section SecondOrderIdentities

variable {m n : ℕ}

/-- Second-order integral remainder kernel
`∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ, (I(v < r) - I(⟪a, pStar⟫_ℝ < r))`. -/
def secondOrderKernel (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  ∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ,
    ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))

theorem secondOrderKernel_def (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    secondOrderKernel a p pStar r = ∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) := by rfl

/-- Identification of `secondOrderKernel` with `secondOrderIntegral` from `OnionPartition`. -/
@[simp]
theorem secondOrderKernel_eq_secondOrderIntegral (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    secondOrderKernel a p pStar r = secondOrderIntegral a p pStar r := by
  rw [secondOrderKernel_def, secondOrderIntegral_def]

theorem secondOrderKernel_self (a pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    secondOrderKernel a pStar pStar r = 0 := by
  rw [secondOrderKernel_def, intervalIntegral.integral_same]

/-- Nonnegativity of `secondOrderKernel` for arbitrary `a, p, pStar, r`. -/
theorem secondOrderKernel_nonneg (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    0 ≤ secondOrderKernel a p pStar r := by
  rw [secondOrderKernel_def]
  rcases le_total ⟪a, p⟫_ℝ ⟪a, pStar⟫_ℝ with h | h
  · refine intervalIntegral.integral_nonneg h fun v hv ↦ ?_
    by_cases h1 : v < r <;> by_cases h2 : ⟪a, pStar⟫_ℝ < r <;> simp only [h1, h2, ↓reduceIte] <;>
      first | (norm_num; done) | exact absurd (lt_of_le_of_lt hv.2 h2) h1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h fun v hv ↦ ?_
    by_cases h1 : v < r <;> by_cases h2 : ⟪a, pStar⟫_ℝ < r <;> simp only [h1, h2, ↓reduceIte] <;>
      first | (norm_num; done) | exact absurd (lt_of_le_of_lt hv.1 h1) h2

/-- Upper bound `secondOrderKernel a p pStar r ≤ |⟪a, p⟫_ℝ - ⟪a, pStar⟫_ℝ|`. -/
theorem secondOrderKernel_le_abs_inner_sub (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    secondOrderKernel a p pStar r ≤ |⟪a, p⟫_ℝ - ⟪a, pStar⟫_ℝ| := by
  have hint (x y) : IntervalIntegrable (fun v ↦ (if v < r then (1 : ℝ) else 0) -
      if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0) volume x y :=
    Antitone.intervalIntegrable fun _ _ _ ↦ sub_le_sub_right (by split_ifs <;> linarith) _
  rw [secondOrderKernel_def]
  rcases le_total ⟪a, p⟫_ℝ ⟪a, pStar⟫_ℝ with h | h
  · exact (intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ)) h (hint _ _)
      intervalIntegrable_const fun _ _ ↦ by split_ifs <;> norm_num).trans_eq (by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)])
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ)) h (hint _ _).neg
      intervalIntegrable_const fun _ _ ↦ by dsimp only [Pi.neg_apply]; split_ifs <;> norm_num
      ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        abs_of_nonneg (sub_nonneg.mpr h)])

private lemma intervalIntegral_indicator_lt_max (r u uStar : ℝ) :
    ∫ v in u..uStar, (if v < r then (1 : ℝ) else 0) = max (r - u) 0 - max (r - uStar) 0 := by
  have h := intervalIntegral_step_sub_eq u uStar (r + 1) r
  simp only [show ¬ (r + 1 < r) by linarith, ↓reduceIte, sub_zero, mul_zero] at h
  rw [h]; simp only [min_def, max_def]; split_ifs <;> linarith

/-- **Exact pointwise first/second-order identity**: for all `d, a, p, pStar` and `r`,
`olpH d p a r - olpH d pStar a r` equals
`⟪olpSubgrad d pStar a r, p - pStar⟫_ℝ + secondOrderKernel a p pStar r`. -/
theorem olpH_sub_eq_inner_add_secondOrderKernel (d a p pStar : EuclideanSpace ℝ (Fin m))
    (r : ℝ) : olpH d p a r - olpH d pStar a r =
      ⟪olpSubgrad d pStar a r, p - pStar⟫_ℝ + secondOrderKernel a p pStar r := by
  have hint : IntervalIntegrable (fun v ↦ if v < r then (1 : ℝ) else 0)
      volume ⟪a, p⟫_ℝ ⟪a, pStar⟫_ℝ :=
    Antitone.intervalIntegrable fun _ _ _ ↦ by split_ifs <;> linarith
  have hker : secondOrderKernel a p pStar r = max (r - ⟪a, p⟫_ℝ) 0 - max (r - ⟪a, pStar⟫_ℝ) 0 -
      (⟪a, pStar⟫_ℝ - ⟪a, p⟫_ℝ) * (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0) := by
    rw [secondOrderKernel_def, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral_indicator_lt_max, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : ⟪olpSubgrad d pStar a r, p - pStar⟫_ℝ =
      ⟪d, p - pStar⟫_ℝ - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0) * ⟪a, p - pStar⟫_ℝ := by
    rw [olpSubgrad_eq_sub_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [olpH_def, olpH_def, hsub, hker, inner_sub_right, inner_sub_right]; ring

/-- **Lemma A.3**: exact first/second-order decomposition of the sample dual objective. -/
theorem olpDualObj_sub_eq (hn : 1 ≤ n) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (p pStar : EuclideanSpace ℝ (Fin m)) :
    olpDualObj d a r p - olpDualObj d a r pStar =
      ⟪(1 / (n : ℝ)) • ∑ j : Fin n, olpSubgrad d pStar (a j) (r j), p - pStar⟫_ℝ +
        (1 / (n : ℝ)) * ∑ j : Fin n, secondOrderKernel (a j) p pStar (r j) := by
  rw [olpDualObj_eq_avg_olpH hn, olpDualObj_eq_avg_olpH hn, ← mul_sub, ← sum_sub_distrib]
  simp_rw [olpH_sub_eq_inner_add_secondOrderKernel, sum_add_distrib, ← sum_inner,
    inner_smul_left, RCLike.conj_to_real]; ring

private lemma continuous_olpH (d p : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpH d p z.1 z.2) :=
  continuous_const.add ((continuous_snd.sub
    (continuous_inner.comp (continuous_fst.prodMk continuous_const))).max continuous_const)

private lemma measurable_olpSubgrad_pair (d pStar : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpSubgrad d pStar z.1 z.2) := by
  have hind : Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
      if ⟪z.1, pStar⟫_ℝ < z.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt ((continuous_inner.comp
      (continuous_fst.prodMk continuous_const)).measurable) measurable_snd)
      measurable_const measurable_const
  rw [show (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpSubgrad d pStar z.1 z.2) =
    fun z ↦ d - (if ⟪z.1, pStar⟫_ℝ < z.2 then (1 : ℝ) else 0) • z.1 from
    funext fun z ↦ olpSubgrad_eq_sub_smul d pStar z.1 z.2]
  exact measurable_const.sub (hind.smul measurable_fst)

private lemma integrable_olpSubgrad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (d pStar : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : AEMeasurable r μ) :
    Integrable (fun ω ↦ olpSubgrad d pStar (a ω) (r ω)) μ := by
  refine Integrable.mono' ((integrable_const ‖d‖).add ha.norm)
    ((measurable_olpSubgrad_pair d pStar).comp_aemeasurable
      (ha.aemeasurable.prodMk hr)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [olpSubgrad_eq_sub_smul]; refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp

/-- Bochner integrability of `ω ↦ olpH d p (a ω) (r ω)`. -/
theorem integrable_olpH {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (d p : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : Integrable r μ) :
    Integrable (fun ω ↦ olpH d p (a ω) (r ω)) μ := by
  refine Integrable.mono' ((integrable_const |⟪d, p⟫_ℝ|).add (hr.norm.add (ha.norm.smul ‖p‖)))
    ((continuous_olpH d p).measurable.comp_aemeasurable
      (ha.aemeasurable.prodMk hr.aemeasurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [olpH_def, Real.norm_eq_abs]; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_of_nonneg (le_max_right _ _), max_le_iff]
  exact ⟨(le_abs_self _).trans ((abs_sub _ _).trans (by
    have := abs_real_inner_le_norm (a ω) p; rw [Real.norm_eq_abs] at *; linarith)), by positivity⟩

/-- Bochner integrability of `ω ↦ secondOrderKernel (a ω) p pStar (r ω)`. -/
theorem integrable_secondOrderKernel_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (d p pStar : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : Integrable r μ) :
    Integrable (fun ω ↦ secondOrderKernel (a ω) p pStar (r ω)) μ := by
  rw [show (fun ω ↦ secondOrderKernel (a ω) p pStar (r ω)) = fun ω ↦
      (olpH d p (a ω) (r ω) - olpH d pStar (a ω) (r ω)) -
        ⟪olpSubgrad d pStar (a ω) (r ω), p - pStar⟫_ℝ from
    funext fun ω ↦ by linarith [olpH_sub_eq_inner_add_secondOrderKernel d (a ω) p pStar (r ω)]]
  exact ((integrable_olpH d p ha hr).sub (integrable_olpH d pStar ha hr)).sub
    (((innerSL ℝ).flip (p - pStar)).integrable_comp
      (integrable_olpSubgrad d pStar ha hr.aemeasurable))

/-- Joint Borel measurability of `(a, r) ↦ secondOrderKernel a p pStar r`. -/
theorem measurable_secondOrderKernel (p pStar : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ secondOrderKernel z.1 p pStar z.2) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ secondOrderKernel z.1 p pStar z.2) =
    fun z ↦ (olpH 0 p z.1 z.2 - olpH 0 pStar z.1 z.2) - ⟪olpSubgrad 0 pStar z.1 z.2, p - pStar⟫_ℝ
    from funext fun z ↦ by linarith [olpH_sub_eq_inner_add_secondOrderKernel 0 z.1 p pStar z.2]]
  exact ((continuous_olpH 0 p).measurable.sub (continuous_olpH 0 pStar).measurable).sub
    (((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable).comp
      (measurable_olpSubgrad_pair 0 pStar))

/-- Borel measurability of `r ↦ secondOrderKernel a p pStar r`. -/
theorem measurable_secondOrderKernel_snd (a p pStar : EuclideanSpace ℝ (Fin m)) :
    Measurable (secondOrderKernel a p pStar) := by
  rw [show secondOrderKernel a p pStar = (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦
    secondOrderKernel z.1 p pStar z.2) ∘ (fun y : ℝ ↦ (a, y)) from rfl]
  exact (measurable_secondOrderKernel p pStar).comp (measurable_const.prodMk measurable_id)

/-- **Lemma A.1**: exact first/second-order decomposition of the population OLP dual objective. -/
theorem iid_dualObj_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d p pStar : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : Integrable r μ) :
    (∫ ω, olpH d p (a ω) (r ω) ∂μ) - (∫ ω, olpH d pStar (a ω) (r ω) ∂μ) =
      ⟪∫ ω, olpSubgrad d pStar (a ω) (r ω) ∂μ, p - pStar⟫_ℝ +
        ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ := by
  have hsg := integrable_olpSubgrad d pStar ha hr.aemeasurable
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (innerSL ℝ).flip (p - pStar)
  have hLin : Integrable (fun ω ↦ ⟪olpSubgrad d pStar (a ω) (r ω), p - pStar⟫_ℝ) μ :=
    L.integrable_comp hsg
  have hcomm : ∫ ω, ⟪olpSubgrad d pStar (a ω) (r ω), p - pStar⟫_ℝ ∂μ =
      ⟪∫ ω, olpSubgrad d pStar (a ω) (r ω) ∂μ, p - pStar⟫_ℝ := L.integral_comp_comm hsg
  rw [← integral_sub (integrable_olpH d p ha hr) (integrable_olpH d pStar ha hr),
    show (fun ω ↦ olpH d p (a ω) (r ω) - olpH d pStar (a ω) (r ω)) = fun ω ↦
      ⟪olpSubgrad d pStar (a ω) (r ω), p - pStar⟫_ℝ + secondOrderKernel (a ω) p pStar (r ω)
      from funext fun ω ↦ olpH_sub_eq_inner_add_secondOrderKernel d (a ω) p pStar (r ω),
    integral_add hLin (integrable_secondOrderKernel_of d p pStar ha hr), hcomm]

/-- Cycle-averaged OLP dual objective `(1 / E[τ]) * E[∑_{i=1}^τ olpH d p (a_i) (r_i)]`. -/
def cycleDualObj {Ω : Type*} [MeasurableSpace Ω] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (μ : Measure Ω) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / ∫ ω, (τ ω : ℝ) ∂μ) * ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) ∂μ

theorem cycleDualObj_def {Ω : Type*} [MeasurableSpace Ω] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (μ : Measure Ω)
    (p : EuclideanSpace ℝ (Fin m)) : cycleDualObj d a r τ μ p = (1 / ∫ ω, (τ ω : ℝ) ∂μ) *
      ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) ∂μ := by rfl

/-- Cycle-averaged OLP dual subgradient `(1 / E[τ]) • E[∑_{i=1}^τ olpSubgrad d p (a_i) (r_i)]`. -/
def cycleDualSubgrad {Ω : Type*} [MeasurableSpace Ω] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (μ : Measure Ω) (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (1 / ∫ ω, (τ ω : ℝ) ∂μ) • ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d p (a i ω) (r i ω) ∂μ

theorem cycleDualSubgrad_def {Ω : Type*} [MeasurableSpace Ω] (d : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (μ : Measure Ω)
    (p : EuclideanSpace ℝ (Fin m)) : cycleDualSubgrad d a r τ μ p = (1 / ∫ ω, (τ ω : ℝ) ∂μ) •
      ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d p (a i ω) (r i ω) ∂μ := by rfl

private lemma cycleSum_ae_eq_sum_indicator {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommMonoid F] {τ τ₀ : Ω → ℕ} (T : ℕ) (hτ_eq : τ =ᵐ[μ] τ₀)
    (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (g : ℕ → Ω → F) :
    (fun ω ↦ ∑ i ∈ Finset.Icc 1 (τ ω), g i ω) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.Icc 1 T, ({ω' | i ≤ τ₀ ω'} : Set Ω).indicator (g i) ω := by
  filter_upwards [hτ_le, hτ_eq] with ω hω hmk
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp only [Finset.mem_filter, Finset.mem_Icc, ← hmk]
  exact ⟨fun ⟨h1, hi⟩ ↦ ⟨⟨h1, hi.trans hω⟩, hi⟩, fun ⟨⟨h1, _⟩, hi⟩ ↦ ⟨h1, hi⟩⟩

/-- Integrability of a cycle sum `ω ↦ ∑ i ∈ Icc 1 (τ ω), g i ω` when `τ ≤ T` a.e. -/
theorem integrable_cycleSum {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] {τ : Ω → ℕ} (T : ℕ) (hτ : AEMeasurable τ μ)
    (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T) (g : ℕ → Ω → F) (hg : ∀ i ∈ Finset.Icc 1 T, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 (τ ω), g i ω) μ :=
  (integrable_finsetSum (Finset.Icc 1 T) fun i hi ↦
    (hg i hi).indicator (measurableSet_Ici.preimage hτ.measurable_mk)).congr
    (cycleSum_ae_eq_sum_indicator T hτ.ae_eq_mk hτ_le g).symm

/-- Decomposition of a cycle-sum expectation into restricted integrals over `{ω | i ≤ τ ω}`. -/
theorem integral_cycleSum_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : Ω → ℕ} (T : ℕ) (hτ_meas : Measurable τ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (g : ℕ → Ω → ℝ) (hg : ∀ i ∈ Finset.Icc 1 T, Integrable (g i) μ) :
    ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), g i ω ∂μ =
      ∑ i ∈ Finset.Icc 1 T, ∫ ω in {ω | i ≤ τ ω}, g i ω ∂μ := by
  have hs (i : ℕ) : MeasurableSet {ω | i ≤ τ ω} := measurableSet_Ici.preimage hτ_meas
  rw [integral_congr_ae (cycleSum_ae_eq_sum_indicator T .rfl hτ_le g),
    integral_finsetSum _ fun i hi ↦ (hg i hi).indicator (hs i)]
  exact sum_congr rfl fun i _ ↦ integral_indicator (hs i)

/-- **Repaired Proposition Q1 (cycle identity)**: replaces the erroneous factor `λ = E[τ]` in
line 509 with `1 / E[τ]`. -/
theorem prop_Q1_cycle_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d p pStar : EuclideanSpace ℝ (Fin m))
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (τ : Ω → ℕ) (T : ℕ)
    (hτ_meas : AEMeasurable τ μ) (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ T)
    (ha : ∀ i ∈ Finset.Icc 1 T, Integrable (a i) μ)
    (hr : ∀ i ∈ Finset.Icc 1 T, Integrable (r i) μ) :
    cycleDualObj d a r τ μ p - cycleDualObj d a r τ μ pStar =
      ⟪cycleDualSubgrad d a r τ μ pStar, p - pStar⟫_ℝ +
        (1 / ∫ ω, (τ ω : ℝ) ∂μ) *
          ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), secondOrderKernel (a i ω) p pStar (r i ω) ∂μ := by
  have hsg := integrable_cycleSum T hτ_meas hτ_le (fun i ω ↦ olpSubgrad d pStar (a i ω) (r i ω))
    fun i hi ↦ integrable_olpSubgrad d pStar (ha i hi) (hr i hi).aemeasurable
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (innerSL ℝ).flip (p - pStar)
  have hLin : Integrable
      (fun ω ↦ ⟪∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d pStar (a i ω) (r i ω), p - pStar⟫_ℝ) μ :=
    L.integrable_comp hsg
  have hcomm : ∫ ω, ⟪∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d pStar (a i ω) (r i ω), p - pStar⟫_ℝ ∂μ =
      ⟪∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d pStar (a i ω) (r i ω) ∂μ, p - pStar⟫_ℝ :=
    L.integral_comp_comm hsg
  have hint_sub : (∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d p (a i ω) (r i ω) ∂μ) -
      (∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpH d pStar (a i ω) (r i ω) ∂μ) =
      ⟪∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), olpSubgrad d pStar (a i ω) (r i ω) ∂μ, p - pStar⟫_ℝ +
        ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), secondOrderKernel (a i ω) p pStar (r i ω) ∂μ := by
    rw [← integral_sub (integrable_cycleSum T hτ_meas hτ_le _ fun i hi ↦
          integrable_olpH d p (ha i hi) (hr i hi))
        (integrable_cycleSum T hτ_meas hτ_le _ fun i hi ↦
          integrable_olpH d pStar (ha i hi) (hr i hi)),
      ← hcomm, ← integral_add hLin (integrable_cycleSum T hτ_meas hτ_le _ fun i hi ↦
        integrable_secondOrderKernel_of d p pStar (ha i hi) (hr i hi))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp_rw [← sum_sub_distrib, olpH_sub_eq_inner_add_secondOrderKernel, sum_add_distrib, sum_inner]
  rw [cycleDualObj_def, cycleDualObj_def, cycleDualSubgrad_def, ← mul_sub, hint_sub, mul_add,
    inner_smul_left, RCLike.conj_to_real]

/-- **Proposition Q1 (marginal identity)**: exact first/second-order decomposition of the
single-step marginal dual expectation. -/
theorem prop_Q1_marginal_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d p pStar : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : Integrable r μ) :
    (∫ ω, olpH d p (a ω) (r ω) ∂μ) - (∫ ω, olpH d pStar (a ω) (r ω) ∂μ) =
      ⟪∫ ω, olpSubgrad d pStar (a ω) (r ω) ∂μ, p - pStar⟫_ℝ +
        ∫ ω, secondOrderKernel (a ω) p pStar (r ω) ∂μ :=
  iid_dualObj_sub_eq d p pStar ha hr

/-- **Source-statement counterexample for Proposition Q1 (L509)**: replacing `1 / E[τ]` by
`λ = E[τ]` fails on a non-degenerate `m = 2` instance with constant cycle length `τ = 2` and
optimal multiplier `pStar = 0`. -/
theorem not_propQ1_with_lambda_factor :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (d p pStar : EuclideanSpace ℝ (Fin 2)) (a : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (r : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      (∀ ω, τ ω = 2) ∧ (∀ i, Integrable (a i) μ) ∧ (∀ i, Integrable (r i) μ) ∧
      (∀ i, 0 < d i) ∧ (∀ i ω, |r i ω| ≤ 1) ∧ p ∈ omegaP 1 1 ∧ pStar ∈ omegaP 1 1 ∧
      (∀ q, (∀ i, 0 ≤ q i) → cycleDualObj d a r τ μ pStar ≤ cycleDualObj d a r τ μ q) ∧
      cycleDualObj d a r τ μ p - cycleDualObj d a r τ μ pStar ≠
        ⟪cycleDualSubgrad d a r τ μ pStar, p - pStar⟫_ℝ +
          (∫ ω, (τ ω : ℝ) ∂μ) *
            ∫ ω, ∑ i ∈ Finset.Icc 1 (τ ω), secondOrderKernel (a i ω) p pStar (r i ω) ∂μ := by
  let Ω := Unit; let μ : Measure Ω := Measure.dirac ()
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let pStar : EuclideanSpace ℝ (Fin 2) := 0
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ p
  let r : ℕ → Ω → ℝ := fun _ _ ↦ 1 / 2; let τ : Ω → ℕ := fun _ ↦ 2
  have hτ_int : ∫ ω, (τ ω : ℝ) ∂μ = 2 := by simp [τ, μ]
  refine ⟨Ω, inferInstance, μ, inferInstance, d, p, pStar, a, r, τ, fun _ ↦ rfl,
    fun _ ↦ integrable_const _, fun _ ↦ integrable_const _, fun i ↦ by fin_cases i <;> norm_num [d],
    fun _ _ ↦ by norm_num [r],
    ⟨fun i ↦ by fin_cases i <;> simp [p], by simp [p]⟩,
    ⟨fun _ ↦ le_rfl, by simp [pStar]⟩, fun q hq ↦ ?_, ?_⟩
  · rw [cycleDualObj_def, cycleDualObj_def, hτ_int]
    simp only [τ, μ, integral_dirac, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), olpH_def, d, a, r, pStar, p, inner_eq_sum,
      Fin.sum_univ_two, PiLp.single_apply]
    norm_num; linarith [le_max_left (1 / 2 - q 0) 0, hq 1]
  · have hker (k) : secondOrderKernel (a k ()) p pStar (r k ()) = 1 / 2 := by
      rw [secondOrderKernel_def, show ⟪a k (), p⟫_ℝ = 1 by simp [a, p],
        show ⟪a k (), pStar⟫_ℝ = 0 by simp [pStar], intervalIntegral.integral_sub
        (Antitone.intervalIntegrable fun _ _ _ ↦ by split_ifs <;> linarith)
        intervalIntegrable_const]
      simp [r, intervalIntegral_indicator_lt_max, intervalIntegral.integral_const]
      norm_num
    rw [cycleDualObj_def, cycleDualObj_def, cycleDualSubgrad_def, hτ_int]
    simp only [τ, μ, integral_dirac, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    have hsg : ⟪(1 / (2 : ℝ)) • (olpSubgrad d pStar (a 1 ()) (r 1 ()) +
        olpSubgrad d pStar (a 2 ()) (r 2 ())), p - pStar⟫_ℝ = 0 := by
      rw [inner_eq_sum, Fin.sum_univ_two]
      simp [olpSubgrad_apply, d, p, pStar, a, r]
    rw [hsg, zero_add, hker 1]
    have hdp : ⟪d, p⟫_ℝ = 1 := by rw [inner_eq_sum, Fin.sum_univ_two]; simp [d, p]
    have hp_norm : ‖p‖ = 1 := by simp [p]
    norm_num [olpH_def, a, r, pStar, hdp, hp_norm]

end SecondOrderIdentities

end Papers.arxiv_2209_08657

end
