module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.MeasureKorovkin
public import Mathlib.MeasureTheory.Function.LpOrder

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Korovkin Theorem in `L^p`-Norm (`1 ≤ p < ∞`)

Formalization of Theorem `\label{thmLp}` (Section 4, lines 776–914) of Sorin G. Gal and
Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`).

## Main declarations

- `instLpPosSMulMono`, `memLp_of_continuous_of_compact_support`, `continuousToLp`,
  `coeFn_continuousToLp`, `testOneLp`, `testCoordProjLp`, `testSumSqNormLp`,
  `coeFn_testOneLp`, `coeFn_testCoordProjLp`, `coeFn_testSumSqNormLp`,
  `MemKorovkinTestSetLp`, `memKorovkinTestSetLp_iff`: scoped nonnegative scalar-monotonicity
  instance on `Lp ℝ p μ` and canonical `L^p` embeddings of continuous test functions on `ℝ^N` for
  compactly supported locally finite Borel measures.
- `tendsto_Lp_of_isSublinear_of_monotone`, `tendsto_Lp_of_isWeaklyNonlinear_of_monotone`:
  convergence in `L^p(μ)` (`1 ≤ p < ∞`) for uniformly bounded sequences of sublinear/weakly
  nonlinear monotone operators on `Lp ℝ p μ`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 4 (lines 776–914):
  Theorem `\label{thmLp}`.

## Formalization Notes

- In the proof of Theorem `\label{thmLp}` (lines 815 and 840–889), the pointwise evaluation
  `T_n(|g - g(x)|)(x)` varies the input function with the output coordinate `x` over an
  uncountable support `K`, and `α = max_{x ∈ K} {pr_1(x), …, pr_N(x), 0}` fails to bound
  `|pr_k(x)|` when coordinates on `K` are negative; Theorem `\label{thmLp}` itself holds and is
  proved here using a finite cover of `K` and `R = sup_{x ∈ K} ‖x‖`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Section 4 — Korovkin Theorem in `L^p`-Norm (`1 ≤ p < ∞`) -/

section LpKorovkin

/-- Local nonnegative scalar-multiplication monotonicity on `Lp ℝ p μ`, completing the
Banach-lattice typeclass stack alongside Mathlib's `Lattice`, `IsOrderedAddMonoid`, and
`HasSolidNorm`. -/
local instance instLpPosSMulMono {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} {μ : Measure α} : PosSMulMono ℝ (Lp ℝ p μ) where
  smul_le_smul_of_nonneg_left {c} hc {f g} hfg := by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, hfg] with x hcf hcg hle
    rw [hcf, hcg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle hc

section CompactlySupportedMeasure

variable {N : ℕ} {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin N))}

private lemma isFiniteMeasure_of_compact_support [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) :
    IsFiniteMeasure μ := by
  obtain ⟨K, hK, hKc⟩ := hsupp
  refine ⟨?_⟩
  have hle : μ Set.univ ≤ μ K + μ Kᶜ := by
    rw [← Set.union_compl_self K]; exact measure_union_le K Kᶜ
  rw [hKc, add_zero] at hle
  exact hle.trans_lt hK.measure_lt_top

/-- Any continuous function `h : EuclideanSpace ℝ (Fin N) → ℝ` belongs to `ℒ^p(μ)` when `μ` is a
locally finite Borel measure with compact support. -/
theorem memLp_of_continuous_of_compact_support [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh : Continuous h) :
    MemLp h p μ := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_compact_support hsupp
  obtain ⟨K, hK, hKc⟩ := hsupp
  obtain ⟨C, hC⟩ := (hK.image hh).isBounded.subset_closedBall 0
  refine MemLp.of_bound hh.aestronglyMeasurable (max C 0) ?_
  have haeK : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; simpa only [Set.compl_def] using hKc
  filter_upwards [haeK] with x hx
  have hmem : h x ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left C 0)

/-- Canonical `L^p(μ)` embedding of a continuous function `h : EuclideanSpace ℝ (Fin N) → ℝ` for a
compactly supported locally finite Borel measure `μ`. -/
noncomputable def continuousToLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (hh : Continuous h) : Lp ℝ p μ :=
  (memLp_of_continuous_of_compact_support hsupp hh).toLp h

/-- Almost everywhere evaluation of `continuousToLp`. -/
theorem coeFn_continuousToLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h : EuclideanSpace ℝ (Fin N) → ℝ) (hh : Continuous h) :
    (continuousToLp (p := p) hsupp h hh : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] h :=
  MemLp.coeFn_toLp _

/-- The constant-`1` test function in `Lp ℝ p μ`. -/
noncomputable def testOneLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) : Lp ℝ p μ :=
  continuousToLp hsupp (fun _ ↦ (1 : ℝ)) continuous_const

/-- The `k`-th coordinate projection `pr_k` in `Lp ℝ p μ`. -/
noncomputable def testCoordProjLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) (k : Fin N) :
    Lp ℝ p μ :=
  continuousToLp hsupp (fun x ↦ x.ofLp k) ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

/-- The sum-of-squares test function `∑_{k=1}^N pr_k^2` in `Lp ℝ p μ`. -/
noncomputable def testSumSqNormLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) : Lp ℝ p μ :=
  continuousToLp hsupp (fun x ↦ ∑ k : Fin N, (x.ofLp k) ^ 2) (by fun_prop)

/-- Almost everywhere evaluation of `testOneLp`. -/
theorem coeFn_testOneLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) :
    (testOneLp (p := p) hsupp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
  coeFn_continuousToLp hsupp _ _

/-- Almost everywhere evaluation of `testCoordProjLp`. -/
theorem coeFn_testCoordProjLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) (k : Fin N) :
    (testCoordProjLp (p := p) hsupp k : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
      fun x ↦ x.ofLp k :=
  coeFn_continuousToLp hsupp _ _

/-- Almost everywhere evaluation of `testSumSqNormLp`. -/
theorem coeFn_testSumSqNormLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0) :
    (testSumSqNormLp (p := p) hsupp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
      fun x ↦ ∑ k : Fin N, (x.ofLp k) ^ 2 :=
  coeFn_continuousToLp hsupp _ _

/-- Membership in the `(2N + 2)`-element Euclidean Korovkin test set inside `Lp ℝ p μ`. -/
def MemKorovkinTestSetLp [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h : Lp ℝ p μ) : Prop :=
  h = testOneLp hsupp ∨ (∃ k : Fin N, h = testCoordProjLp hsupp k) ∨
    (∃ k : Fin N, h = -testCoordProjLp hsupp k) ∨ h = testSumSqNormLp hsupp

/-- Definitional characterization of `MemKorovkinTestSetLp`. -/
@[simp, grind =]
theorem memKorovkinTestSetLp_iff [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {h : Lp ℝ p μ} :
    MemKorovkinTestSetLp hsupp h ↔
      h = testOneLp hsupp ∨ (∃ k : Fin N, h = testCoordProjLp hsupp k) ∨
        (∃ k : Fin N, h = -testCoordProjLp hsupp k) ∨ h = testSumSqNormLp hsupp :=
  Iff.rfl

private lemma norm_sub_nonneg_continuous_le_of_nonneg
    {f : Lp ℝ p μ} (hf0 : 0 ≤ f) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemLp g p μ) :
    ‖f - (hg.sup (MemLp.zero (p := p) (μ := μ))).toLp (g ⊔ 0)‖ ≤ ‖f - hg.toLp g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  have hf_ae : 0 ≤ᵐ[μ] f := (Lp.coeFn_nonneg f).mpr hf0
  filter_upwards [hf_ae, Lp.coeFn_sub f ((hg.sup MemLp.zero).toLp (g ⊔ 0)),
    Lp.coeFn_sub f (hg.toLp g), MemLp.coeFn_toLp (hg.sup MemLp.zero),
    MemLp.coeFn_toLp hg] with x hfx hsub1 hsub2 hto1 hto2
  rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hto1, hto2, Pi.sup_apply, Pi.zero_apply,
    Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp only [Pi.zero_apply] at hfx
  rcases le_total (g x) 0 with hgx | hgx
  · rw [sup_eq_right.mpr hgx, sub_zero, abs_of_nonneg hfx, abs_of_nonneg (by linarith)]; linarith
  · rw [sup_eq_left.mpr hgx]

private lemma lp_center_order_bound [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : Lp ℝ p μ → Lp ℝ p μ} (hsub : IsSublinearOperator T) (hmono : Monotone T)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g)
    {c : EuclideanSpace ℝ (Fin N)} (hgc0 : 0 ≤ g c)
    {R α δ : ℝ} (hR0 : 0 ≤ R) (hRc : ∀ k : Fin N, |c.ofLp k| ≤ R)
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hquad : ∀ y, |g y - g c| ≤ α + δ * ‖y - c‖ ^ 2) :
    let gLp := continuousToLp (p := p) hsupp g hg_cont
    let u1 := testOneLp (p := p) hsupp
    let upr : Fin N → Lp ℝ p μ := fun k ↦ testCoordProjLp hsupp k
    let unpr : Fin N → Lp ℝ p μ := fun k ↦ -upr k
    let usq := testSumSqNormLp (p := p) hsupp
    |T gLp - g c • T u1| ≤
      α • T u1 + δ • (T usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k)) +
        (2 * R) • (∑ k : Fin N, T (unpr k)) + ‖c‖ ^ 2 • T u1) := by
  intro gLp u1 upr unpr usq
  let comb : Lp ℝ p μ :=
    usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k) +
      (2 * R) • (∑ k : Fin N, unpr k) + ‖c‖ ^ 2 • u1
  have hdom : |gLp - g c • u1| ≤ α • u1 + δ • comb := by
    rw [← Lp.coeFn_le]
    have hsmul_pr : ∀ᵐ y ∂μ, ∀ k : Fin N,
        ((R - c.ofLp k) • upr k) y = (R - c.ofLp k) * y.ofLp k :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_smul (R - c.ofLp k) (upr k),
          coeFn_testCoordProjLp (p := p) hsupp k] with y hs hv
        rw [hs, Pi.smul_apply, smul_eq_mul, hv]
    have hnpr_ae : ∀ᵐ y ∂μ, ∀ k : Fin N, unpr k y = -y.ofLp k :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_neg (upr k), coeFn_testCoordProjLp (p := p) hsupp k] with y hn hv
        rw [hn, Pi.neg_apply, hv]
    have hlhs : (⇑|gLp - g c • u1| : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦ |g y - g c| := by
      filter_upwards [Lp.coeFn_abs (gLp - g c • u1), Lp.coeFn_sub gLp (g c • u1),
        coeFn_continuousToLp hsupp g hg_cont, Lp.coeFn_smul (g c) u1,
        coeFn_testOneLp (p := p) hsupp] with y h1 h2 h3 h4 h5
      rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, smul_eq_mul, h5, mul_one]
    have hinner : (⇑comb : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦ ‖y - c‖ ^ 2 := by
      filter_upwards [
        Lp.coeFn_add (usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k) +
          (2 * R) • (∑ k : Fin N, unpr k)) (‖c‖ ^ 2 • u1),
        Lp.coeFn_add (usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k))
          ((2 * R) • (∑ k : Fin N, unpr k)),
        Lp.coeFn_add usq ((2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k)),
        Lp.coeFn_smul (2 : ℝ) (∑ k : Fin N, (R - c.ofLp k) • upr k),
        Lp.coeFn_smul (2 * R) (∑ k : Fin N, unpr k), Lp.coeFn_smul (‖c‖ ^ 2) u1,
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (R - c.ofLp k) • upr k),
        Lp.coeFn_finsetSum Finset.univ unpr, coeFn_testSumSqNormLp (p := p) hsupp,
        coeFn_testOneLp (p := p) hsupp, hsmul_pr, hnpr_ae]
        with y ha1 ha2 ha3 hs2 hs2R hsc2 hsum1 hsum2 hsq hu1 hpr hnpr
      dsimp only [comb]
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
        hs2, Pi.smul_apply, smul_eq_mul, hs2R, Pi.smul_apply, smul_eq_mul,
        hsc2, Pi.smul_apply, smul_eq_mul, hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
        hsq, hu1, mul_one, Finset.sum_congr rfl fun k _ ↦ hpr k,
        Finset.sum_congr rfl fun k _ ↦ hnpr k]
      have hcomb := EuclideanSpace.norm_sub_sq_eq_test_combination
        (X := Set.univ) ⟨y, Set.mem_univ y⟩ ⟨c, Set.mem_univ c⟩ R
      simp only [EuclideanSpace.sumSqNorm_apply, EuclideanSpace.coordProj_apply, Pi.one_apply,
        mul_one] at hcomb
      exact hcomb.symm
    filter_upwards [hlhs, hinner, Lp.coeFn_add (α • u1) (δ • comb), Lp.coeFn_smul α u1,
      Lp.coeFn_smul δ comb, coeFn_testOneLp (p := p) hsupp] with y hL hI ha hsα hsδ hu1
    rw [hL, ha, Pi.add_apply, hsα, Pi.smul_apply, smul_eq_mul, hu1, mul_one,
      hsδ, Pi.smul_apply, smul_eq_mul, hI]
    exact hquad y
  have h1 : |T gLp - g c • T u1| ≤ T |gLp - g c • u1| := by
    rw [← hsub.map_smul_of_nonneg hgc0 u1]
    exact hsub.abs_sub_le_of_monotone hmono gLp (g c • u1)
  have h4 : T comb ≤ T usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k)) +
        (2 * R) • (∑ k : Fin N, T (unpr k)) + ‖c‖ ^ 2 • T u1 := by
    have ha1 := hsub.map_add_le
      (usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k) +
        (2 * R) • (∑ k : Fin N, unpr k)) (‖c‖ ^ 2 • u1)
    have ha2 := hsub.map_add_le
      (usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k)) ((2 * R) • (∑ k : Fin N, unpr k))
    have ha3 := hsub.map_add_le usq ((2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k))
    have hs1 : T ((2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • upr k)) ≤
        (2 : ℝ) • ∑ k : Fin N, (R - c.ofLp k) • T (upr k) := by
      rw [hsub.map_smul_of_nonneg (by norm_num)]
      refine smul_le_smul_of_nonneg_left ((hsub.sum_le Finset.univ _).trans_eq ?_) (by norm_num)
      exact Finset.sum_congr rfl fun k _ ↦
        hsub.map_smul_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hRc k))) (upr k)
    have hs2 : T ((2 * R) • (∑ k : Fin N, unpr k)) ≤ (2 * R) • ∑ k : Fin N, T (unpr k) := by
      rw [hsub.map_smul_of_nonneg (by linarith)]
      exact smul_le_smul_of_nonneg_left (hsub.sum_le Finset.univ _) (by linarith)
    have hs3 : T (‖c‖ ^ 2 • u1) = ‖c‖ ^ 2 • T u1 := hsub.map_smul_of_nonneg (sq_nonneg _) u1
    exact ha1.trans (add_le_add
      (ha2.trans (add_le_add (ha3.trans (add_le_add_right hs1 _)) hs2)) hs3.le)
  exact h1.trans ((hmono hdom).trans ((hsub.map_convex_le hα0 hδ0 u1 comb).trans
    (add_le_add_right (smul_le_smul_of_nonneg_left h4 hδ0) _)))

private lemma lp_center_ae_error_bound [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : Lp ℝ p μ → Lp ℝ p μ} (hsub : IsSublinearOperator T) (hmono : Monotone T)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g)
    {c : EuclideanSpace ℝ (Fin N)} (hgc0 : 0 ≤ g c)
    {R α δ : ℝ} (hR0 : 0 ≤ R) (hRc : ∀ k : Fin N, |c.ofLp k| ≤ R)
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hquad : ∀ y, |g y - g c| ≤ α + δ * ‖y - c‖ ^ 2) :
    let gLp := continuousToLp (p := p) hsupp g hg_cont
    let u1 := testOneLp (p := p) hsupp
    let upr : Fin N → Lp ℝ p μ := fun k ↦ testCoordProjLp hsupp k
    let unpr : Fin N → Lp ℝ p μ := fun k ↦ -upr k
    let usq := testSumSqNormLp (p := p) hsupp
    ∀ᵐ y ∂μ, |T gLp y - g c * T u1 y| ≤
      α * T u1 y + δ * (
        (T usq y - ∑ k : Fin N, (y.ofLp k) ^ 2) +
        2 * ∑ k : Fin N, (R - c.ofLp k) * (T (upr k) y - y.ofLp k) +
        (2 * R) * ∑ k : Fin N, (T (unpr k) y - (-y.ofLp k)) +
        ‖c‖ ^ 2 * (T u1 y - 1) + ‖y - c‖ ^ 2) := by
  intro gLp u1 upr unpr usq
  let Tcomb : Lp ℝ p μ :=
    T usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k)) +
      (2 * R) • (∑ k : Fin N, T (unpr k)) + ‖c‖ ^ 2 • T u1
  have hord := (Lp.coeFn_le _ _).mpr
    (lp_center_order_bound hsupp hsub hmono hg_cont hgc0 hR0 hRc hα0 hδ0 hquad)
  have hTsmul : ∀ᵐ y ∂μ, ∀ k : Fin N, ((R - c.ofLp k) • T (upr k)) y =
      (R - c.ofLp k) * T (upr k) y :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [Lp.coeFn_smul (R - c.ofLp k) (T (upr k))] with y hs
      rw [hs, Pi.smul_apply, smul_eq_mul]
  have hrhs : (⇑Tcomb : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦
        (T usq y - ∑ k : Fin N, (y.ofLp k) ^ 2) +
        2 * ∑ k : Fin N, (R - c.ofLp k) * (T (upr k) y - y.ofLp k) +
        (2 * R) * ∑ k : Fin N, (T (unpr k) y - (-y.ofLp k)) +
        ‖c‖ ^ 2 * (T u1 y - 1) + ‖y - c‖ ^ 2 := by
    filter_upwards [
      Lp.coeFn_add (T usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k)) +
        (2 * R) • (∑ k : Fin N, T (unpr k))) (‖c‖ ^ 2 • T u1),
      Lp.coeFn_add (T usq + (2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k)))
        ((2 * R) • (∑ k : Fin N, T (unpr k))),
      Lp.coeFn_add (T usq) ((2 : ℝ) • (∑ k : Fin N, (R - c.ofLp k) • T (upr k))),
      Lp.coeFn_smul (2 : ℝ) (∑ k : Fin N, (R - c.ofLp k) • T (upr k)),
      Lp.coeFn_smul (2 * R) (∑ k : Fin N, T (unpr k)), Lp.coeFn_smul (‖c‖ ^ 2) (T u1),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (R - c.ofLp k) • T (upr k)),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ T (unpr k)), hTsmul]
      with y ha1 ha2 ha3 hs2 hs2R hsc2 hsum1 hsum2 hpr
    dsimp only [Tcomb]
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
      hs2, Pi.smul_apply, smul_eq_mul, hs2R, Pi.smul_apply, smul_eq_mul,
      hsc2, Pi.smul_apply, smul_eq_mul, hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun k _ ↦ hpr k]
    have hcomb := EuclideanSpace.norm_sub_sq_eq_test_combination
      (X := Set.univ) ⟨y, Set.mem_univ y⟩ ⟨c, Set.mem_univ c⟩ R
    simp only [EuclideanSpace.sumSqNorm_apply, EuclideanSpace.coordProj_apply, Pi.one_apply,
      mul_one] at hcomb
    rw [hcomb]
    have h1 : ∑ k : Fin N, (R - c.ofLp k) * (T (upr k) y - y.ofLp k) +
        ∑ k : Fin N, (R - c.ofLp k) * y.ofLp k = ∑ k : Fin N, (R - c.ofLp k) * T (upr k) y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k : Fin N, (T (unpr k) y - -y.ofLp k) + ∑ k : Fin N, -y.ofLp k =
        ∑ k : Fin N, T (unpr k) y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2' : 2 * R * ∑ k : Fin N, (T (unpr k) y - -y.ofLp k) + 2 * R * ∑ k : Fin N, -y.ofLp k =
        2 * R * ∑ k : Fin N, T (unpr k) y := by rw [← mul_add, h2]
    linarith
  filter_upwards [hord, hrhs, Lp.coeFn_abs (T gLp - g c • T u1),
    Lp.coeFn_sub (T gLp) (g c • T u1), Lp.coeFn_smul (g c) (T u1),
    Lp.coeFn_add (α • T u1) (δ • Tcomb), Lp.coeFn_smul α (T u1), Lp.coeFn_smul δ Tcomb]
    with y ho hR' habs hsubT hsmul hadd0 hαT hδT
  rw [habs, hsubT, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    hadd0, Pi.add_apply, hαT, Pi.smul_apply, smul_eq_mul,
    hδT, Pi.smul_apply, smul_eq_mul, hR'] at ho
  exact ho

private lemma lp_dominator_norm_le [Fact (1 ≤ p)] [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (T : Lp ℝ p μ → Lp ℝ p μ) {α Bg' R δ : ℝ}
    (hα : 0 < α) (hBg'0 : 0 ≤ Bg') (hR0 : 0 ≤ R) (hδpos : 0 < δ) :
    let u1 := testOneLp (p := p) hsupp
    let upr : Fin N → Lp ℝ p μ := fun k ↦ testCoordProjLp hsupp k
    let unpr : Fin N → Lp ℝ p μ := fun k ↦ -upr k
    let usq := testSumSqNormLp (p := p) hsupp
    ‖(2 * α + Bg') • |T u1 - u1| + (3 * α) • u1 +
      δ • (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|) + R ^ 2 • |T u1 - u1|)‖ ≤
      (2 * α + Bg') * ‖T u1 - u1‖ + 3 * α * ‖u1‖ +
      δ * (‖T usq - usq‖ + (4 * R) * ∑ k : Fin N, ‖T (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T (unpr k) - unpr k‖ + R ^ 2 * ‖T u1 - u1‖) := by
  intro u1 upr unpr usq
  have h1 : ‖(2 * α + Bg') • |T u1 - u1| + (3 * α) • u1‖ ≤
      (2 * α + Bg') * ‖T u1 - u1‖ + 3 * α * ‖u1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 2 * α + Bg'),
      abs_of_nonneg (by linarith : 0 ≤ 3 * α), norm_abs_eq_norm]
  have h2 : ‖δ • (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|) + R ^ 2 • |T u1 - u1|)‖ ≤
      δ * (‖T usq - usq‖ + (4 * R) * ∑ k : Fin N, ‖T (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T (unpr k) - unpr k‖ + R ^ 2 * ‖T u1 - u1‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    refine mul_le_mul_of_nonneg_left ?_ hδpos.le
    have ha1 := norm_add_le (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|)) (R ^ 2 • |T u1 - u1|)
    have ha2 := norm_add_le (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|))
      ((2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|))
    have ha3 := norm_add_le |T usq - usq| ((4 * R) • (∑ k : Fin N, |T (upr k) - upr k|))
    have hs1 : ‖(4 * R) • ∑ k : Fin N, |T (upr k) - upr k|‖ ≤
        (4 * R) * ∑ k : Fin N, ‖T (upr k) - upr k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by linarith)
      exact Finset.sum_congr rfl fun k _ ↦ norm_abs_eq_norm _
    have hs2 : ‖(2 * R) • ∑ k : Fin N, |T (unpr k) - unpr k|‖ ≤
        (2 * R) * ∑ k : Fin N, ‖T (unpr k) - unpr k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by linarith)
      exact Finset.sum_congr rfl fun k _ ↦ norm_abs_eq_norm _
    have hs3 : ‖R ^ 2 • |T u1 - u1|‖ = R ^ 2 * ‖T u1 - u1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R), norm_abs_eq_norm]
    rw [norm_abs_eq_norm] at ha3
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma lp_dominator_ae_eval [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (T : Lp ℝ p μ → Lp ℝ p μ) (α Bg' R δ : ℝ) :
    let u1 := testOneLp (p := p) hsupp
    let upr : Fin N → Lp ℝ p μ := fun k ↦ testCoordProjLp hsupp k
    let unpr : Fin N → Lp ℝ p μ := fun k ↦ -upr k
    let usq := testSumSqNormLp (p := p) hsupp
    (⇑((2 * α + Bg') • |T u1 - u1| + (3 * α) • u1 +
      δ • (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|) + R ^ 2 • |T u1 - u1|)) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦
      (2 * α + Bg') * |T u1 y - 1| + 3 * α +
      δ * (|T usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| +
        (4 * R) * ∑ k : Fin N, |T (upr k) y - y.ofLp k| +
        (2 * R) * ∑ k : Fin N, |T (unpr k) y - (-y.ofLp k)| +
        R ^ 2 * |T u1 y - 1|) := by
  intro u1 upr unpr usq
  let E2 : Lp ℝ p μ := |T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
    (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|) + R ^ 2 • |T u1 - u1|
  have hpr_diff : ∀ᵐ y ∂μ, ∀ k : Fin N, |T (upr k) - upr k| y = |T (upr k) y - y.ofLp k| :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [Lp.coeFn_abs (T (upr k) - upr k), Lp.coeFn_sub (T (upr k)) (upr k),
        coeFn_testCoordProjLp (p := p) hsupp k] with y ha hs hv
      rw [ha, hs, Pi.sub_apply, hv]
  have hnpr_diff : ∀ᵐ y ∂μ, ∀ k : Fin N, |T (unpr k) - unpr k| y = |T (unpr k) y - (-y.ofLp k)| :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [Lp.coeFn_abs (T (unpr k) - unpr k), Lp.coeFn_sub (T (unpr k)) (unpr k),
        Lp.coeFn_neg (upr k), coeFn_testCoordProjLp (p := p) hsupp k] with y ha hs hn hv
      rw [ha, hs, Pi.sub_apply, hn, Pi.neg_apply, hv]
  have hpart1 : (⇑((2 * α + Bg') • |T u1 - u1| + (3 * α) • u1) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦ (2 * α + Bg') * |T u1 y - 1| + 3 * α := by
    filter_upwards [Lp.coeFn_add ((2 * α + Bg') • |T u1 - u1|) ((3 * α) • u1),
      Lp.coeFn_smul (2 * α + Bg') |T u1 - u1|, Lp.coeFn_smul (3 * α) u1,
      Lp.coeFn_abs (T u1 - u1), Lp.coeFn_sub (T u1) u1,
      coeFn_testOneLp (p := p) hsupp] with y h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4, h5, Pi.sub_apply, h6,
      h3, Pi.smul_apply, smul_eq_mul, h6, mul_one]
  have hpart2 : (⇑E2 : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦
      |T usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| +
      (4 * R) * ∑ k : Fin N, |T (upr k) y - y.ofLp k| +
      (2 * R) * ∑ k : Fin N, |T (unpr k) y - (-y.ofLp k)| +
      R ^ 2 * |T u1 y - 1| := by
    filter_upwards [
      Lp.coeFn_add (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|)) (R ^ 2 • |T u1 - u1|),
      Lp.coeFn_add (|T usq - usq| + (4 * R) • (∑ k : Fin N, |T (upr k) - upr k|))
        ((2 * R) • (∑ k : Fin N, |T (unpr k) - unpr k|)),
      Lp.coeFn_add |T usq - usq| ((4 * R) • (∑ k : Fin N, |T (upr k) - upr k|)),
      Lp.coeFn_smul (4 * R) (∑ k : Fin N, |T (upr k) - upr k|),
      Lp.coeFn_smul (2 * R) (∑ k : Fin N, |T (unpr k) - unpr k|),
      Lp.coeFn_smul (R ^ 2) |T u1 - u1|,
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ |T (upr k) - upr k|),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ |T (unpr k) - unpr k|),
      Lp.coeFn_abs (T usq - usq), Lp.coeFn_sub (T usq) usq, coeFn_testSumSqNormLp (p := p) hsupp,
      Lp.coeFn_abs (T u1 - u1), Lp.coeFn_sub (T u1) u1, coeFn_testOneLp (p := p) hsupp,
      hpr_diff, hnpr_diff] with y ha1 ha2 ha3 hs1 hs2 hs3 hsum1 hsum2
        hasq hssq hsq ha1' hs1' hu1 hprd hnprd
    dsimp only [E2]
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
      hasq, hssq, Pi.sub_apply, hsq, hs1, Pi.smul_apply, smul_eq_mul,
      hs2, Pi.smul_apply, smul_eq_mul, hs3, Pi.smul_apply, smul_eq_mul,
      ha1', hs1', Pi.sub_apply, hu1, hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun k _ ↦ hprd k, Finset.sum_congr rfl fun k _ ↦ hnprd k]
  filter_upwards [Lp.coeFn_add ((2 * α + Bg') • |T u1 - u1| + (3 * α) • u1) (δ • E2),
    Lp.coeFn_smul δ E2, hpart1, hpart2] with y hadd hsmul hp1 hp2
  rw [hadd, Pi.add_apply, hp1, hsmul, Pi.smul_apply, smul_eq_mul, hp2]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ}
    (ha : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, a i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, add_zero] using
      (ha i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private lemma tendsto_Lp_nonneg_continuous_aux [Fact (1 ≤ p)] [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h → Tendsto (fun n ↦ T n h) atTop (𝓝 h))
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg_bdd : ∃ Bg : ℝ, ∀ x, |g x| ≤ Bg) :
    Tendsto (fun n ↦ T n (continuousToLp hsupp g hg_cont)) atTop
      (𝓝 (continuousToLp hsupp g hg_cont)) := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_compact_support hsupp
  have ⟨K, hK, hKc⟩ := hsupp
  have haeK : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; simpa only [Set.compl_def] using hKc
  let gLp : Lp ℝ p μ := continuousToLp hsupp g hg_cont
  let u1 : Lp ℝ p μ := testOneLp hsupp
  let upr : Fin N → Lp ℝ p μ := fun k ↦ testCoordProjLp hsupp k
  let unpr : Fin N → Lp ℝ p μ := fun k ↦ -upr k
  let usq : Lp ℝ p μ := testSumSqNormLp hsupp
  have ht1 : Tendsto (fun n ↦ T n u1) atTop (𝓝 u1) := htest u1 (Or.inl rfl)
  have htpr : ∀ k : Fin N, Tendsto (fun n ↦ T n (upr k)) atTop (𝓝 (upr k)) :=
    fun k ↦ htest (upr k) (Or.inr (Or.inl ⟨k, rfl⟩))
  have htnpr : ∀ k : Fin N, Tendsto (fun n ↦ T n (unpr k)) atTop (𝓝 (unpr k)) :=
    fun k ↦ htest (unpr k) (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have htsq : Tendsto (fun n ↦ T n usq) atTop (𝓝 usq) := htest usq (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max C 0
  have hR0 : 0 ≤ R := le_max_right C 0
  have hR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) C := hC hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C 0)
  have hcoord_le : ∀ x ∈ K, ∀ k : Fin N, |x.ofLp k| ≤ R := fun x hx k ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k : |x.ofLp k| ≤ ‖x‖).trans
      (hR x hx)
  obtain ⟨Bg, hBg⟩ := hg_bdd
  set Bg' : ℝ := max Bg 0
  have hBg'0 : 0 ≤ Bg' := le_max_right Bg 0
  have hBg' : ∀ x, |g x| ≤ Bg' := fun x ↦ (hBg x).trans (le_max_left Bg 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set α : ℝ := ε / (6 * (‖u1‖ + 1))
  have hα : 0 < α := by positivity
  have hquad_aux : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : EuclideanSpace ℝ (Fin N),
      |g y - g x| ≤ α + δ * ‖y - x‖ ^ 2 := by
    let U : Set (EuclideanSpace ℝ (Fin N)) := Set.univ
    let K_sub : Set U := Subtype.val ⁻¹' K
    have hK_sub : IsCompact K_sub :=
      (isClosed_univ.isClosedEmbedding_subtypeVal).isCompact_preimage hK
    obtain ⟨δ, hδpos, hq⟩ := exists_quad_bound_compact hK_sub
      (hg_cont.comp continuous_subtype_val) (fun z ↦ hBg z.1) hα
    exact ⟨δ, hδpos, fun x hx y ↦ hq ⟨x, Set.mem_univ x⟩ hx ⟨y, Set.mem_univ y⟩⟩
  obtain ⟨δ, hδpos, hquad⟩ := hquad_aux
  have hrad_ex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ (∀ y, dist y x < r → |g y - g x| < α) ∧
      δ * r ^ 2 ≤ α := fun x _ ↦ by
    obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt α hα
    set r₂ : ℝ := Real.sqrt (α / δ)
    have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (div_pos hα hδpos)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun y hy ↦ by simpa only [Real.dist_eq] using hball (lt_of_lt_of_le hy (min_le_left _ _)),
      ?_⟩
    have hle : (min r₁ r₂) ^ 2 ≤ r₂ ^ 2 :=
      pow_le_pow_left₀ (lt_min hr₁ hr₂).le (min_le_right _ _) 2
    calc
      δ * (min r₁ r₂) ^ 2 ≤ δ * r₂ ^ 2 := mul_le_mul_of_nonneg_left hle hδpos.le
      _ = α := by rw [Real.sq_sqrt (div_nonneg hα.le hδpos.le)]; field_simp [hδpos.ne']
  choose r hr_pos hr_g hr_sq using hrad_ex
  have hcover : K ⊆ ⋃ x : {z // z ∈ K}, Metric.ball x.1 (r x.1 x.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : {z // z ∈ K} ↦ Metric.ball x.1 (r x.1 x.2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hnorm_bound : ∀ n : ℕ, ‖T n gLp - gLp‖ ≤
      (2 * α + Bg') * ‖T n u1 - u1‖ + 3 * α * ‖u1‖ +
      δ * (‖T n usq - usq‖ + (4 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖ + R ^ 2 * ‖T n u1 - u1‖) := fun n ↦ by
    let D : Lp ℝ p μ :=
      (2 * α + Bg') • |T n u1 - u1| + (3 * α) • u1 +
      δ • (|T n usq - usq| + (4 * R) • (∑ k : Fin N, |T n (upr k) - upr k|) +
        (2 * R) • (∑ k : Fin N, |T n (unpr k) - unpr k|) + R ^ 2 • |T n u1 - u1|)
    refine (Lp.norm_le_norm_of_ae_le ?_).trans
      (lp_dominator_norm_le hsupp (T n) hα hBg'0 hR0 hδpos)
    have hfin_ae := (ae_ball_iff t.countable_toSet).mpr fun c _ ↦
      lp_center_ae_error_bound hsupp (hsub n) (hmono n) hg_cont (hg0 c.1) hR0
        (hcoord_le c.1 c.2) hα.le hδpos.le (hquad c.1 c.2)
    have hTu1_nonneg : 0 ≤ᵐ[μ] T n u1 := (Lp.coeFn_nonneg (T n u1)).mpr
      ((hsub n).map_nonneg_of_monotone (hmono n) ((Lp.coeFn_nonneg u1).mp <| by
        filter_upwards [coeFn_testOneLp (p := p) hsupp] with y hy
        rw [Pi.zero_apply, hy]; exact zero_le_one))
    filter_upwards [haeK, hfin_ae, hTu1_nonneg, Lp.coeFn_sub (T n gLp) gLp,
      coeFn_continuousToLp hsupp g hg_cont, lp_dominator_ae_eval hsupp (T n) α Bg' R δ]
      with y hyK hfin hTu10 hsub_g hg_y hDy
    rw [hsub_g, Pi.sub_apply, hg_y, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (ht hyK)
    have hyc_dist : dist y c.1 < r c.1 c.2 := Metric.mem_ball.mp hyc
    have hgy_gc : |g y - g c.1| < α := hr_g c.1 c.2 y hyc_dist
    have hsq_small : δ * ‖y - c.1‖ ^ 2 ≤ α := by
      have hle : ‖y - c.1‖ ^ 2 ≤ (r c.1 c.2) ^ 2 := by
        rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hyc_dist.le 2
      exact (mul_le_mul_of_nonneg_left hle hδpos.le).trans (hr_sq c.1 c.2)
    have hTu1_le : T n u1 y ≤ 1 + |T n u1 y - 1| := by linarith [le_abs_self (T n u1 y - 1)]
    have htri1 : |T n gLp y - g y| ≤
        |T n gLp y - g c.1 * T n u1 y| + |g c.1 - g y| * T n u1 y + g y * |T n u1 y - 1| := by
      rw [show T n gLp y - g y =
        (T n gLp y - g c.1 * T n u1 y) + (g c.1 - g y) * T n u1 y + g y * (T n u1 y - 1) by ring]
      calc
        |(T n gLp y - g c.1 * T n u1 y) + (g c.1 - g y) * T n u1 y + g y * (T n u1 y - 1)|
            ≤ |(T n gLp y - g c.1 * T n u1 y) + (g c.1 - g y) * T n u1 y| +
              |g y * (T n u1 y - 1)| := abs_add_le _ _
        _ ≤ |T n gLp y - g c.1 * T n u1 y| + |(g c.1 - g y) * T n u1 y| +
              |g y * (T n u1 y - 1)| := add_le_add_left (abs_add_le _ _) _
        _ = |T n gLp y - g c.1 * T n u1 y| + |g c.1 - g y| * T n u1 y +
              g y * |T n u1 y - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hTu10, abs_of_nonneg (hg0 y)]
    have hmid : |g c.1 - g y| * T n u1 y ≤ α * T n u1 y := by
      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right hgy_gc.le hTu10
    have hgy_le : g y * |T n u1 y - 1| ≤ Bg' * |T n u1 y - 1| :=
      mul_le_mul_of_nonneg_right ((le_abs_self (g y)).trans (hBg' y)) (abs_nonneg _)
    have hc_est := hfin c hct
    have hsum1_le : 2 * ∑ k : Fin N, (R - c.1.ofLp k) * (T n (upr k) y - y.ofLp k) ≤
        (4 * R) * ∑ k : Fin N, |T n (upr k) y - y.ofLp k| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hRk0 : 0 ≤ R - c.1.ofLp k :=
        sub_nonneg.mpr ((le_abs_self _).trans (hcoord_le c.1 c.2 k))
      have hRk2 : R - c.1.ofLp k ≤ 2 * R := by
        linarith [neg_abs_le (c.1.ofLp k), hcoord_le c.1 c.2 k]
      calc
        2 * ((R - c.1.ofLp k) * (T n (upr k) y - y.ofLp k))
            ≤ 2 * ((R - c.1.ofLp k) * |T n (upr k) y - y.ofLp k|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hRk0) (by norm_num)
        _ ≤ 2 * ((2 * R) * |T n (upr k) y - y.ofLp k|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRk2 (abs_nonneg _)) (by norm_num)
        _ = 4 * R * |T n (upr k) y - y.ofLp k| := by ring
    have hsum2_le : (2 * R) * ∑ k : Fin N, (T n (unpr k) y - (-y.ofLp k)) ≤
        (2 * R) * ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ le_abs_self _) (by linarith)
    have hc2_le : ‖c.1‖ ^ 2 * (T n u1 y - 1) ≤ R ^ 2 * |T n u1 y - 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hR c.1 c.2) 2)
          (abs_nonneg _))
    have hsq_le : T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2 ≤
        |T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| := le_abs_self _
    have hDy_nonneg : 0 ≤ D y := by
      change 0 ≤ _ at *
      rw [hDy]
      have hsp0 : 0 ≤ ∑ k : Fin N, |T n (upr k) y - y.ofLp k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsnp0 : 0 ≤ ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    change |T n gLp y - g y| ≤ |D y|
    rw [abs_of_nonneg hDy_nonneg, hDy]
    nlinarith
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      (2 * α + Bg') * ‖T n u1 - u1‖ + 3 * α * ‖u1‖ +
      δ * (‖T n usq - usq‖ + (4 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖ + R ^ 2 * ‖T n u1 - u1‖))
      atTop (𝓝 (3 * α * ‖u1‖)) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ht1
    have hsq := tendsto_iff_norm_sub_tendsto_zero.mp htsq
    have hpr := tendsto_finset_sum_zero Finset.univ fun k _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (htpr k)
    have hnpr := tendsto_finset_sum_zero Finset.univ fun k _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (htnpr k)
    simpa only [mul_zero, zero_add, add_zero] using
      (((tendsto_const_nhds.mul h1).add tendsto_const_nhds).add
        (tendsto_const_nhds.mul (((hsq.add (tendsto_const_nhds.mul hpr)).add
          (tendsto_const_nhds.mul hnpr)).add (tendsto_const_nhds.mul h1))))
  have hlim_lt : 3 * α * ‖u1‖ < ε := by
    dsimp only [α]
    have hpos : 0 < ‖u1‖ + 1 := by positivity
    have hfac : 0 < 3 * (ε / (6 * (‖u1‖ + 1))) := by positivity
    have heq : 3 * (ε / (6 * (‖u1‖ + 1))) * (‖u1‖ + 1) = ε / 2 := by field_simp [hpos.ne']; ring
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hRHS_lim.eventually (Iio_mem_nhds hlim_lt))
  exact ⟨N₀, fun n hn ↦ by rw [dist_eq_norm]; exact (hnorm_bound n).trans_lt (hN₀ n hn)⟩

private lemma norm_sub_three_step [Fact (1 ≤ p)] {T : Lp ℝ p μ → Lp ℝ p μ} {M : ℝ}
    (hsub : IsSublinearOperator T) (hmono : Monotone T) (hM : sublinearOpNorm T ≤ M)
    (f g : Lp ℝ p μ) :
    ‖T f - f‖ ≤ (M + 1) * ‖f - g‖ + ‖T g - g‖ := by
  have hlip : ‖T f - T g‖ ≤ M * ‖f - g‖ :=
    (hsub.norm_sub_le_opNorm_mul_of_monotone hmono f g).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have htri : ‖T f - f‖ ≤ ‖T f - T g‖ + ‖T g - g‖ + ‖g - f‖ := by
    calc
      ‖T f - f‖ = ‖(T f - T g) + (T g - g) + (g - f)‖ := by abel_nf
      _ ≤ ‖(T f - T g) + (T g - g)‖ + ‖g - f‖ := norm_add_le _ _
      _ ≤ ‖T f - T g‖ + ‖T g - g‖ + ‖g - f‖ := add_le_add_left (norm_add_le _ _) _
  rw [norm_sub_rev g f] at htri
  linarith

/-- **Theorem `\label{thmLp}`, Part (i)**: let `μ` be a locally finite Borel measure on
`EuclideanSpace ℝ (Fin N)` with compact support and `1 ≤ p < ∞`. If `(T_n)` is a sequence of
sublinear and monotone operators on `Lp ℝ p μ` with uniformly bounded operator norms
(`sup_n ‖T_n‖ < ∞`) such that `T_n(h) → h` in `Lp ℝ p μ` for every Euclidean Korovkin test
function `h ∈ {1, ±pr_1, …, ±pr_N, ∑ pr_k^2}`, then `T_n(f) → f` in `Lp ℝ p μ` for every
nonnegative `f ∈ Lp ℝ p μ`. -/
theorem tendsto_Lp_of_isSublinear_of_monotone [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (hbdd_norm : BddAbove (Set.range (fun n ↦ sublinearOpNorm (T n))))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h → Tendsto (fun n ↦ T n h) atTop (𝓝 h))
    {f : Lp ℝ p μ} (hf0 : 0 ≤ f) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_compact_support hsupp
  have ⟨M₀, hM₀⟩ := hbdd_norm
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM_le : ∀ n : ℕ, sublinearOpNorm (T n) ≤ M := fun n ↦
    (hM₀ ⟨n, rfl⟩).trans (le_max_left M₀ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨g₀, hg₀_dist, hg₀_mem⟩ :=
    (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le hp_top (ENNReal.ofReal_pos.mpr hη).ne'
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g₀ x ⊔ 0
  have hg_cont : Continuous g := g₀.continuous.sup continuous_const
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ le_sup_right
  have hg_bdd : ∃ Bg : ℝ, ∀ x, |g x| ≤ Bg :=
    ⟨‖g₀‖, fun x ↦ by
      rw [abs_of_nonneg (hg0 x)]
      exact sup_le ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using g₀.norm_coe_le_norm x)) (norm_nonneg g₀)⟩
  let gLp : Lp ℝ p μ := continuousToLp hsupp g hg_cont
  have hf_g_le : ‖f - gLp‖ ≤ η := by
    have hmem_sup : MemLp (⇑g₀ ⊔ 0) p μ := hg₀_mem.sup MemLp.zero
    rw [show gLp = hmem_sup.toLp (⇑g₀ ⊔ 0) from MemLp.toLp_congr _ _ EventuallyEq.rfl]
    refine (norm_sub_nonneg_continuous_le_of_nonneg hf0 hg₀_mem).trans ?_
    rw [Lp.norm_def]
    have hae : (⇑(f - hg₀_mem.toLp g₀) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
        (⇑f - (g₀ : EuclideanSpace ℝ (Fin N) → ℝ)) := by
      filter_upwards [Lp.coeFn_sub f (hg₀_mem.toLp g₀), MemLp.coeFn_toLp hg₀_mem] with x h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_dist).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_Lp_nonneg_continuous_aux hsupp hsub hmono htest hg_cont hg0 hg_bdd)
    (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hstep := norm_sub_three_step (hsub n) (hmono n) (hM_le n) f gLp
  have hg_close : ‖T n gLp - gLp‖ < ε / 3 := by simpa only [dist_eq_norm] using hN₀ n hn
  have hMη : (M + 1) * ‖f - gLp‖ ≤ ε / 2 := by
    have hpos : M + 1 ≠ 0 := by linarith
    calc (M + 1) * ‖f - gLp‖ ≤ (M + 1) * η := mul_le_mul_of_nonneg_left hf_g_le (by linarith)
      _ = ε / 2 := by dsimp only [η]; field_simp [hpos]
  linarith

/-- **Theorem `\label{thmLp}`, Part (ii)**: under the hypotheses of
`tendsto_Lp_of_isSublinear_of_monotone`, if each `T_n` is weakly nonlinear (sublinear and
translatable along `testOneLp hsupp`) and monotone, then `T_n(f) → f` in `Lp ℝ p μ` for every
`f ∈ Lp ℝ p μ`. -/
theorem tendsto_Lp_of_isWeaklyNonlinear_of_monotone [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hwn : ∀ n, IsWeaklyNonlinear (testOneLp hsupp) (T n)) (hmono : ∀ n, Monotone (T n))
    (hbdd_norm : BddAbove (Set.range (fun n ↦ sublinearOpNorm (T n))))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h → Tendsto (fun n ↦ T n h) atTop (𝓝 h))
    (f : Lp ℝ p μ) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_compact_support hsupp
  have ⟨M₀, hM₀⟩ := hbdd_norm
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM_le : ∀ n : ℕ, sublinearOpNorm (T n) ≤ M := fun n ↦
    (hM₀ ⟨n, rfl⟩).trans (le_max_left M₀ 0)
  let u1 : Lp ℝ p μ := testOneLp hsupp
  have ht1 : Tendsto (fun n ↦ T n u1) atTop (𝓝 u1) := htest u1 (Or.inl rfl)
  have hbc_lim : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin N)) ℝ,
      Tendsto (fun n ↦ T n (continuousToLp hsupp g g.continuous)) atTop
        (𝓝 (continuousToLp hsupp g g.continuous)) := fun g ↦ by
    let gLp : Lp ℝ p μ := continuousToLp hsupp g g.continuous
    set B : ℝ := ‖g‖
    have hB0 : 0 ≤ B := norm_nonneg g
    have hshift_nonneg : 0 ≤ gLp + B • u1 := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_add gLp (B • u1), coeFn_continuousToLp hsupp g g.continuous,
        Lp.coeFn_smul B u1, coeFn_testOneLp (p := p) hsupp]
        with x hadd hg_x hsmul hu1_x
      rw [Pi.zero_apply, hadd, Pi.add_apply, hg_x, hsmul, Pi.smul_apply, smul_eq_mul, hu1_x,
        mul_one]
      have hle : |g x| ≤ B := by
        simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
      linarith [neg_abs_le (g x)]
    have hshift_lim := tendsto_Lp_of_isSublinear_of_monotone hp_top hsupp
      (fun n ↦ (hwn n).1) hmono hbdd_norm htest hshift_nonneg
    have hB_lim : Tendsto (fun n ↦ B • T n u1) atTop (𝓝 (B • u1)) := ht1.const_smul B
    have heq : ∀ n : ℕ, T n (gLp + B • u1) - B • T n u1 = T n gLp := fun n ↦ by
      rw [(hwn n).2 gLp B hB0, add_sub_cancel_right]
    simpa only [heq, add_sub_cancel_right] using hshift_lim.sub hB_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨g, hg_dist, hg_mem⟩ :=
    (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le hp_top (ENNReal.ofReal_pos.mpr hη).ne'
  let gLp : Lp ℝ p μ := continuousToLp hsupp g g.continuous
  have hf_g_le : ‖f - gLp‖ ≤ η := by
    rw [show gLp = hg_mem.toLp g from MemLp.toLp_congr _ _ EventuallyEq.rfl, Lp.norm_def]
    have hae : (⇑(f - hg_mem.toLp g) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
        (⇑f - (g : EuclideanSpace ℝ (Fin N) → ℝ)) := by
      filter_upwards [Lp.coeFn_sub f (hg_mem.toLp g), MemLp.coeFn_toLp hg_mem] with x h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hbc_lim g) (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hstep := norm_sub_three_step (hwn n).1 (hmono n) (hM_le n) f gLp
  have hg_close : ‖T n gLp - gLp‖ < ε / 3 := by simpa only [dist_eq_norm] using hN₀ n hn
  have hMη : (M + 1) * ‖f - gLp‖ ≤ ε / 2 := by
    have hpos : M + 1 ≠ 0 := by linarith
    calc (M + 1) * ‖f - gLp‖ ≤ (M + 1) * η := mul_le_mul_of_nonneg_left hf_g_le (by linarith)
      _ = ε / 2 := by dsimp only [η]; field_simp [hpos]
  linarith

end CompactlySupportedMeasure

end LpKorovkin

end arxiv_2206_14102

end Papers
