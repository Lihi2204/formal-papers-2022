module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.AlmostEverywhereKorovkin
public import Papers.arxiv_2206_14102.LpKorovkin
public import Papers.arxiv_2206_14102.Preliminaries

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Variable-Sign Convergence and Counterexamples Without Translatability

Complete analysis of the closing remark of Section 5 (lines 992–1004) of Sorin G. Gal and
Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`), characterizing when Theorems `\ref{thm_a.e.Conv}`, `\ref{thm-measure}`, and
`\ref{thmLp}` hold or fail for variable-sign functions in the absence of translatability:

1. **Automatic variable-sign convergence when `μ({0}) = 0`**:
   At any nonzero point `ω ∈ X ⊆ ℝ^N` (`ω ≠ 0`), the quadratic identity
   `-1 ≤ ‖ω‖⁻² (‖x - ω‖² - ‖ω‖²)` expresses an upper dominator of `-1` (attaining `-1` at `x = ω`)
   as a nonnegative linear combination of `{∑ pr_k², ±pr_k}`, while subadditivity `0 = T_n(1 + (-1))
   ≤ T_n(1) + T_n(-1)` gives `-T_n(1) ≤ T_n(-1)`. Consequently `T_n(-1) → -1` whenever `μ({0}) = 0`
   (in particular on `(0, 1)` where `0 ∉ (0, 1)`), and shifting any bounded `f` to `g = f + M • 1 ≥
   0` yields `T_n(g) - M T_n(1) ≤ T_n(f) ≤ T_n(g) + M T_n(-1)`, forcing variable-sign convergence
   **without** translatability in almost-everywhere, in-measure, and `L^p(μ)` modes.
2. **Repaired counterexamples when `μ({0}) > 0`**:
   On `[0, 1]` equipped with `δ_0 + ℒ|_{[0, 1]}` (`μ({0}) ≥ 1 > 0`), the non-translatable sublinear
   monotone operators `originPosBumpOp` on `C([0, 1], ℝ)` and `originPosLpOp` on `L^p([0, 1], μ)`
   converge on `{1, ±pr_1, pr_1^2}` yet fail to converge on `-1` across all three modes.

## Main declarations

- **Automatic variable-sign convergence without translatability (`μ({0}) = 0`)**:
  `tendsto_neg_one_of_isSublinear_of_monotone_of_ne_zero`,
  `tendsto_scalar_varSign_of_isSublinear_of_monotone_of_ne_zero`,
  `tendsto_ae_varSign_of_isSublinear_of_monotone_of_origin_null`,
  `openUnitIntervalEuclidSet`,
  `tendsto_ae_varSign_openUnitInterval_of_isSublinear_of_monotone`,
  `tendstoInMeasure_varSign_of_isSublinear_of_monotone_of_origin_null`,
  `tendsto_Lp_varSign_of_isSublinear_of_monotone_of_origin_null`.
- **Repaired variable-sign counterexamples when `μ({0}) > 0`**:
  `unitIntervalEuclidSet`, `originUnitIntervalEuclid`, `originAtomSubMeasure`,
  `originPosBumpOp`, `isSublinearOperator_originPosBumpOp`, `monotone_originPosBumpOp`,
  `not_isTranslatable_originPosBumpOp`, `tendsto_originPosBumpOp_korovkinTestSet`,
  `tendsto_ae_originPosBumpOp_korovkinTestSet`,
  `tendstoInMeasure_originPosBumpOp_korovkinTestSet`,
  `not_tendsto_ae_originPosBumpOp_neg_one`, `not_tendstoInMeasure_originPosBumpOp_neg_one`,
  `originAtomEuclidMeasure`, `originAtomEuclidMeasure_compact_support`, `originPosLpOp`,
  `isSublinearOperator_originPosLpOp`, `monotone_originPosLpOp`,
  `not_isTranslatable_originPosLpOp`, `sublinearOpNorm_originPosLpOp_le_one`,
  `originPosLpOp_eq_self_of_memKorovkinTestSetLp`, `not_tendsto_originPosLpOp_neg_one`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 5 closing remark
  (lines 992–1004).

## Formalization Notes

- On `(0, 1)` with Lebesgue measure (`μ({0}) = 0`), `posTruncAvgOp` fails `T_n(-pr_1) → -pr_1`
  (`not_tendsto_posTruncAvgOp_neg_id` in `LebesgueDifferentiation.lean`), and in fact **no**
  counterexample on `(0, 1)` can exist because `μ({0}) = 0` forces variable-sign convergence without
  translatability (`tendsto_ae_varSign_openUnitInterval_of_isSublinear_of_monotone`,
  `tendstoInMeasure_varSign_of_isSublinear_of_monotone_of_origin_null`,
  `tendsto_Lp_varSign_of_isSublinear_of_monotone_of_origin_null`). Including `0` with positive
  atomic mass (`μ({0}) > 0`) restores genuine counterexamples (`originPosBumpOp`, `originPosLpOp`)
  in all three modes.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2206_14102

local instance instContinuousMapPosSMulMonoVarSign {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ C(X, ℝ) where
  smul_le_smul_of_nonneg_left {_c} hc {_f _g} hfg x :=
    mul_le_mul_of_nonneg_left (hfg x) hc

local instance instLpPosSMulMonoVarSign {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} {μ : Measure α} : PosSMulMono ℝ (Lp ℝ p μ) where
  smul_le_smul_of_nonneg_left {c} hc {f g} hfg := by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, hfg] with x hcf hcg hle
    rw [hcf, hcg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle hc

/-! ### 1. Automatic Variable-Sign Convergence Without Translatability When `μ({0}) = 0` -/

private lemma sublat_coe_add {X : Type*} {E : VectorSublattice (X → ℝ)} (f g : E) (x : X) :
    (f + g).1 x = f.1 x + g.1 x := rfl

private lemma sublat_coe_smul {X : Type*} {E : VectorSublattice (X → ℝ)} (c : ℝ) (f : E) (x : X) :
    (c • f).1 x = c * f.1 x := rfl

private lemma sublat_coe_finsetSum {X ι : Type*} {E : VectorSublattice (X → ℝ)}
    (s : Finset ι) (g : ι → E) (x : X) :
    (∑ i ∈ s, g i).1 x = ∑ i ∈ s, (g i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sublat_coe_add, ih]

private lemma norm_sub_sq_sub_norm_sq_eq {N : ℕ} (x ω : EuclideanSpace ℝ (Fin N)) :
    ‖x - ω‖ ^ 2 - ‖ω‖ ^ 2 =
      (∑ k : Fin N, (x.ofLp k) ^ 2) +
        (∑ k : Fin N, (2 * max (-ω.ofLp k) 0) * x.ofLp k) +
        ∑ k : Fin N, (2 * max (ω.ofLp k) 0) * (-x.ofLp k) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ k : Fin N, (x.ofLp k - ω.ofLp k) ^ 2 - (ω.ofLp k) ^ 2 =
      (x.ofLp k) ^ 2 + (2 * max (-ω.ofLp k) 0) * x.ofLp k +
        (2 * max (ω.ofLp k) 0) * (-x.ofLp k) := fun k ↦ by
    rcases le_total 0 (ω.ofLp k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -ω.ofLp k ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -ω.ofLp k)]; ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- At any nonzero point `ω ∈ X` (`ω.1 ≠ 0`), every sequence of sublinear monotone functionals
converging to point evaluation at `ω` on `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}` automatically satisfies
`φ_n(-1) → -1` without any translatability hypothesis. -/
theorem tendsto_neg_one_of_isSublinear_of_monotone_of_ne_zero
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {E : VectorSublattice (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {φ : ℕ → E → ℝ} (hsub : ∀ n, IsSublinearOperator (φ n)) (hmono : ∀ n, Monotone (φ n))
    {ω : X} (hω : ω.1 ≠ 0)
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ φ n h) atTop (𝓝 (h.1 ω))) :
    Tendsto (fun n ↦ φ n ⟨-1, neg_mem h1⟩) atTop (𝓝 (-1)) := by
  let u1 : E := ⟨1, h1⟩
  let uneg1 : E := ⟨-1, neg_mem h1⟩
  let upr : Fin N → E := fun k ↦ ⟨EuclideanSpace.coordProj X k, hpr k⟩
  let unpr : Fin N → E := fun k ↦ ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩
  let usq : E := ⟨EuclideanSpace.sumSqNorm X, hsq⟩
  have hsq_pos : 0 < ‖ω.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω)
  have h0_eq : u1 + uneg1 = 0 := Subtype.ext (add_neg_cancel (1 : X → ℝ))
  have hlow : ∀ n : ℕ, -φ n u1 ≤ φ n uneg1 := fun n ↦ by
    have h := (hsub n).map_add_le u1 uneg1
    rw [h0_eq, (hsub n).map_zero] at h
    linarith
  let ψ : E := (‖ω.1‖ ^ 2)⁻¹ • (usq +
    (∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) • upr k) +
    ∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) • unpr k)
  have hle_ψ : uneg1 ≤ ψ := fun x ↦ by
    change (-1 : ℝ) ≤ ψ.1 x
    dsimp only [ψ]
    rw [sublat_coe_smul, sublat_coe_add, sublat_coe_add, sublat_coe_finsetSum,
      sublat_coe_finsetSum]
    simp only [usq, upr, unpr, sublat_coe_smul, EuclideanSpace.sumSqNorm_apply,
      EuclideanSpace.coordProj_apply, Pi.neg_apply]
    rw [← norm_sub_sq_sub_norm_sq_eq x.1 ω.1]
    have hsub_ge : -‖ω.1‖ ^ 2 ≤ ‖x.1 - ω.1‖ ^ 2 - ‖ω.1‖ ^ 2 := by linarith [sq_nonneg ‖x.1 - ω.1‖]
    calc
      (-1 : ℝ) = (‖ω.1‖ ^ 2)⁻¹ * (-‖ω.1‖ ^ 2) := by field_simp [hsq_pos.ne']
      _ ≤ (‖ω.1‖ ^ 2)⁻¹ * (‖x.1 - ω.1‖ ^ 2 - ‖ω.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr hsq_pos.le)
  let U : ℕ → ℝ := fun n ↦ (‖ω.1‖ ^ 2)⁻¹ * (φ n usq +
    (∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) * φ n (upr k)) +
    ∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) * φ n (unpr k))
  have hupp : ∀ n : ℕ, φ n uneg1 ≤ U n := fun n ↦ by
    refine (hmono n hle_ψ).trans ?_
    dsimp only [ψ, U]
    rw [(hsub n).map_smul_of_nonneg (inv_nonneg.mpr hsq_pos.le), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsq_pos.le)
    have ha1 := (hsub n).map_add_le
      (usq + ∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) • upr k)
      (∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) • unpr k)
    have ha2 := (hsub n).map_add_le usq (∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) • upr k)
    have hs1 : φ n (∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) • upr k) ≤
        ∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) * φ n (upr k) := by
      refine ((hsub n).sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [(hsub n).map_smul_of_nonneg (by positivity), smul_eq_mul]
    have hs2 : φ n (∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) • unpr k) ≤
        ∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) * φ n (unpr k) := by
      refine ((hsub n).sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [(hsub n).map_smul_of_nonneg (by positivity), smul_eq_mul]
    linarith
  have hlow_lim : Tendsto (fun n ↦ -φ n u1) atTop (𝓝 (-1)) := by
    have ht1 : Tendsto (fun n ↦ φ n u1) atTop (𝓝 1) := htest u1 (Or.inl rfl)
    exact ht1.neg
  have hU_lim : Tendsto U atTop (𝓝 (-1)) := by
    have htsq := htest usq (Or.inr (Or.inr (Or.inr rfl)))
    have htpr : ∀ k : Fin N, Tendsto (fun n ↦ φ n (upr k)) atTop (𝓝 (ω.1.ofLp k)) :=
      fun k ↦ htest (upr k) (Or.inr (Or.inl ⟨k, rfl⟩))
    have htnpr : ∀ k : Fin N, Tendsto (fun n ↦ φ n (unpr k)) atTop (𝓝 (-ω.1.ofLp k)) :=
      fun k ↦ htest (unpr k) (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
    have hsum1 := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      (tendsto_const_nhds (x := 2 * max (-ω.1.ofLp k) 0)).mul (htpr k)
    have hsum2 := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
      (tendsto_const_nhds (x := 2 * max (ω.1.ofLp k) 0)).mul (htnpr k)
    have hcomb := (tendsto_const_nhds (x := (‖ω.1‖ ^ 2)⁻¹)).mul ((htsq.add hsum1).add hsum2)
    have hval : (‖ω.1‖ ^ 2)⁻¹ * (usq.1 ω +
        (∑ k : Fin N, (2 * max (-ω.1.ofLp k) 0) * ω.1.ofLp k) +
        ∑ k : Fin N, (2 * max (ω.1.ofLp k) 0) * (-ω.1.ofLp k)) = -1 := by
      change (‖ω.1‖ ^ 2)⁻¹ * ((∑ k : Fin N, (ω.1.ofLp k) ^ 2) + _ + _) = -1
      rw [← norm_sub_sq_sub_norm_sq_eq ω.1 ω.1, sub_self, norm_zero, zero_pow two_ne_zero,
        zero_sub]
      field_simp [hsq_pos.ne']
    simpa only [U, hval] using hcomb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hU_lim hlow hupp

/-- At any nonzero continuity point `ω ∈ X` (`ω.1 ≠ 0`), sublinear monotone functionals converging
on `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}` converge on **arbitrary variable-sign** bounded functions
`f ∈ E` without translatability. -/
theorem tendsto_scalar_varSign_of_isSublinear_of_monotone_of_ne_zero
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {E : VectorSublattice (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {φ : ℕ → E → ℝ} (hsub : ∀ n, IsSublinearOperator (φ n)) (hmono : ∀ n, Monotone (φ n))
    {ω : X} (hω : ω.1 ≠ 0)
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ φ n h) atTop (𝓝 (h.1 ω)))
    {f : E} (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ φ n f) atTop (𝓝 (f.1 ω)) := by
  obtain ⟨B, hB⟩ := hbdd
  set M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  have hM_abs : ∀ x : X, |f.1 x| ≤ M := fun x ↦ (hB x).trans (le_max_left B 0)
  let u1 : E := ⟨1, h1⟩
  let uneg1 : E := ⟨-1, neg_mem h1⟩
  let g : E := f + M • u1
  have hg0 : 0 ≤ g := fun x ↦ by
    change 0 ≤ f.1 x + M * 1
    linarith [neg_abs_le (f.1 x), hM_abs x]
  have hgbdd : ∃ B' : ℝ, ∀ x : X, |g.1 x| ≤ B' :=
    ⟨2 * M, fun x ↦ by
      change |f.1 x + M * 1| ≤ 2 * M
      exact (abs_add_le _ _).trans (by rw [mul_one, abs_of_nonneg hM0]; linarith [hM_abs x])⟩
  have hgcont : ContinuousAt g.1 ω := hcont.add continuousAt_const
  have hg_lim := tendsto_scalar_of_isSublinear_of_monotone h1 hpr hsq hsub hmono htest hg0 hgbdd
    hgcont
  have ht1 : Tendsto (fun n ↦ φ n u1) atTop (𝓝 1) := htest u1 (Or.inl rfl)
  have htneg1 := tendsto_neg_one_of_isSublinear_of_monotone_of_ne_zero h1 hpr hsq hsub hmono hω
    htest
  have hf_eq : f = g + M • uneg1 := Subtype.ext (funext fun x ↦ by
    change f.1 x = (f.1 x + M * 1) + M * (-1); ring)
  have hlow : ∀ n : ℕ, φ n g - M * φ n u1 ≤ φ n f := fun n ↦ by
    have h := (hsub n).map_add_le f (M • u1)
    rw [(hsub n).map_smul_of_nonneg hM0 u1, smul_eq_mul] at h
    linarith
  have hupp : ∀ n : ℕ, φ n f ≤ φ n g + M * φ n uneg1 := fun n ↦ by
    have h := (hsub n).map_add_le g (M • uneg1)
    rw [← hf_eq, (hsub n).map_smul_of_nonneg hM0 uneg1, smul_eq_mul] at h
    exact h
  have hlow_lim : Tendsto (fun n ↦ φ n g - M * φ n u1) atTop (𝓝 (f.1 ω)) := by
    have h := hg_lim.sub ((tendsto_const_nhds (x := M)).mul ht1)
    have heq : g.1 ω - M * 1 = f.1 ω := by change (f.1 ω + M * 1) - M * 1 = f.1 ω; ring
    rwa [heq] at h
  have hupp_lim : Tendsto (fun n ↦ φ n g + M * φ n uneg1) atTop (𝓝 (f.1 ω)) := by
    have h := hg_lim.add ((tendsto_const_nhds (x := M)).mul htneg1)
    have heq : g.1 ω + M * (-1) = f.1 ω := by change (f.1 ω + M * 1) + M * (-1) = f.1 ω; ring
    rwa [heq] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hupp_lim hlow hupp

/-- **Automatic variable-sign a.e. convergence without translatability (`μ({0}) = 0`)**:
whenever the origin carries `μ`-measure zero, every sequence of sublinear monotone operators on `E`
converging `μ`-almost everywhere on `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}` converges `μ`-almost
everywhere for **every** variable-sign bounded `μ`-a.e.-continuous function `f ∈ E`. -/
theorem tendsto_ae_varSign_of_isSublinear_of_monotone_of_origin_null
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] {μ : Measure X}
    (h0 : μ {x : X | x.1 = 0} = 0)
    {E : VectorSublattice (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  have hne0 : ∀ᵐ x ∂μ, x.1 ≠ 0 := by rw [ae_iff]; simpa only [not_ne_iff] using h0
  have h_one := htest ⟨1, h1⟩ (Or.inl rfl)
  have h_pr := ae_all_iff.mpr fun k : Fin N ↦
    htest ⟨EuclideanSpace.coordProj X k, hpr k⟩ (Or.inr (Or.inl ⟨k, rfl⟩))
  have h_npr := ae_all_iff.mpr fun k : Fin N ↦
    htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
  have h_sq := htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr (Or.inr rfl)))
  filter_upwards [hne0, h_one, h_pr, h_npr, h_sq, hf.2]
    with ω hω0 hx1 hxpr hxnpr hxsq hωcont
  refine tendsto_scalar_varSign_of_isSublinear_of_monotone_of_ne_zero h1 hpr hsq
    (φ := fun n g ↦ (T n g).1 ω)
    (fun n ↦ ⟨fun a b ↦ (hsub n).map_add_le a b ω,
      fun α hα a ↦ by dsimp only; rw [(hsub n).map_smul_of_nonneg hα a]; rfl⟩)
    (fun n a b hab ↦ hmono n hab ω) hω0 (fun h hh ↦ ?_) hf.1 hωcont
  rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
  · obtain rfl : h = ⟨1, h1⟩ := Subtype.ext hh; exact hx1
  · obtain rfl : h = ⟨EuclideanSpace.coordProj X k, hpr k⟩ := Subtype.ext hh; exact hxpr k
  · obtain rfl : h = ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ := Subtype.ext hh
    exact hxnpr k
  · obtain rfl : h = ⟨EuclideanSpace.sumSqNorm X, hsq⟩ := Subtype.ext hh; exact hxsq

/-- The open unit interval `(0, 1)` inside `EuclideanSpace ℝ (Fin 1)` from the Section 5 remark. -/
def openUnitIntervalEuclidSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1}

/-- On `(0, 1)` (`openUnitIntervalEuclidSet`), `{x | x.1 = 0} = ∅`, so variable-sign a.e.
convergence holds unconditionally without translatability for **every** measure `μ`. -/
theorem tendsto_ae_varSign_openUnitInterval_of_isSublinear_of_monotone
    {μ : Measure openUnitIntervalEuclidSet}
    {E : VectorSublattice (openUnitIntervalEuclidSet → ℝ)}
    (h1 : (1 : openUnitIntervalEuclidSet → ℝ) ∈ E)
    (hpr : ∀ k : Fin 1, EuclideanSpace.coordProj openUnitIntervalEuclidSet k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm openUnitIntervalEuclidSet ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet openUnitIntervalEuclidSet h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := by
  refine tendsto_ae_varSign_of_isSublinear_of_monotone_of_origin_null ?_ h1 hpr hsq hsub hmono
    htest hf
  have hemp : {x : openUnitIntervalEuclidSet | x.1 = 0} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx0
    have hlt : (0 : ℝ) < x.1.ofLp 0 := x.2.1
    rw [hx0] at hlt
    exact lt_irrefl 0 hlt
  rw [hemp, measure_empty]

private def continuousVectorSublattice (X : Type*) [TopologicalSpace X] :
    VectorSublattice (X → ℝ) where
  carrier := {f : X → ℝ | Continuous f}
  zero_mem' := continuous_const
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := continuous_const.smul hf
  sup_mem' _ _ hf hg := hf.max hg
  inf_mem' _ _ hf hg := hf.min hg

/-- **Automatic variable-sign convergence in measure without translatability (`μ({0}) = 0`)**:
on a compact subset `X ⊆ ℝ^N` with a finite Borel measure `μ` satisfying `μ {x | x.1 = 0} = 0`,
every sequence of sublinear monotone operators on `C(X, ℝ)` converging in `μ`-measure on
`{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}` converges in `μ`-measure for **every** variable-sign `f ∈ C(X, ℝ)`.
-/
theorem tendstoInMeasure_varSign_of_isSublinear_of_monotone_of_origin_null
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h0 : μ {x : X | x.1 = 0} = 0)
    {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
      TendstoInMeasure μ (fun n x ↦ T n h x) atTop h)
    (f : C(X, ℝ)) :
    TendstoInMeasure μ (fun n x ↦ T n f x) atTop f := by
  let u1 : C(X, ℝ) := 1
  let upr : Fin N → C(X, ℝ) := fun k ↦ ⟨EuclideanSpace.coordProj X k,
    EuclideanSpace.continuous_coordProj X k⟩
  let unpr : Fin N → C(X, ℝ) := fun k ↦ -upr k
  let usq : C(X, ℝ) := ⟨EuclideanSpace.sumSqNorm X, EuclideanSpace.continuous_sumSqNorm X⟩
  have habs_tm : ∀ {g : ℕ → X → ℝ} {h : X → ℝ}, TendstoInMeasure μ g atTop h →
      TendstoInMeasure μ (fun n x ↦ |g n x - h x|) atTop (fun _ ↦ (0 : ℝ)) := fun hg ↦ by
    rw [tendstoInMeasure_real_iff] at hg ⊢
    intro ε hε
    simpa only [sub_zero, abs_abs] using hg ε hε
  have hadd_tm : ∀ {g₁ g₂ : ℕ → X → ℝ},
      TendstoInMeasure μ g₁ atTop (fun _ ↦ (0 : ℝ)) →
      TendstoInMeasure μ g₂ atTop (fun _ ↦ (0 : ℝ)) →
      TendstoInMeasure μ (fun n x ↦ g₁ n x + g₂ n x) atTop (fun _ ↦ (0 : ℝ)) := by
    intro g₁ g₂ h₁ h₂
    rw [tendstoInMeasure_real_iff] at h₁ h₂ ⊢
    intro ε hε
    have hsum : Tendsto (fun n ↦ μ {x | ε / 2 ≤ |g₁ n x - 0|} + μ {x | ε / 2 ≤ |g₂ n x - 0|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun n ↦ (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union, sub_zero] at hx ⊢
    by_contra hnot; push Not at hnot
    linarith [abs_add_le (g₁ n x) (g₂ n x)]
  have hsum_tm : ∀ (F : Fin N → ℕ → X → ℝ),
      (∀ k : Fin N, TendstoInMeasure μ (F k) atTop (fun _ ↦ (0 : ℝ))) →
      TendstoInMeasure μ (fun n x ↦ ∑ k : Fin N, F k n x) atTop (fun _ ↦ (0 : ℝ)) := fun F hF ↦ by
    classical
    suffices ∀ s : Finset (Fin N),
        TendstoInMeasure μ (fun n x ↦ ∑ k ∈ s, F k n x) atTop (fun _ ↦ (0 : ℝ)) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [tendstoInMeasure_real_iff]; intro ε hε
      have hemp : {x : X | ε ≤ |(0 : ℝ) - 0|} = ∅ := by ext _; simp [not_le.mpr hε]
      simp only [Finset.sum_empty]; rw [hemp, measure_empty]; exact tendsto_const_nhds
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using hadd_tm (hF k) ih
  let errSum : ℕ → X → ℝ := fun n x ↦
    |T n u1 x - 1| + (∑ k : Fin N, |T n (upr k) x - upr k x|) +
      (∑ k : Fin N, |T n (unpr k) x - unpr k x|) + |T n usq x - usq x|
  have herr_tm : TendstoInMeasure μ errSum atTop (fun _ ↦ (0 : ℝ)) :=
    hadd_tm (hadd_tm (hadd_tm (habs_tm (htest u1 (Or.inl rfl)))
      (hsum_tm _ fun k ↦ habs_tm (htest (upr k) (Or.inr (Or.inl ⟨k, rfl⟩)))))
      (hsum_tm _ fun k ↦ habs_tm (htest (unpr k) (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))))
      (habs_tm (htest usq (Or.inr (Or.inr (Or.inr rfl)))))
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (T n f).continuous.aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ns', hns', hae_err⟩ := (herr_tm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  have hne0 : ∀ᵐ x ∂μ, x.1 ≠ 0 := by rw [ae_iff]; simpa only [not_ne_iff] using h0
  let E : VectorSublattice (X → ℝ) := continuousVectorSublattice X
  have h1E : (1 : X → ℝ) ∈ E := continuous_const
  have hprE : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E :=
    fun k ↦ EuclideanSpace.continuous_coordProj X k
  have hsqE : EuclideanSpace.sumSqNorm X ∈ E := EuclideanSpace.continuous_sumSqNorm X
  have hfbdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B :=
    ⟨‖f‖, fun x ↦ by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x⟩
  filter_upwards [hae_err, hne0] with ω hω_err hω0
  have hle_err : ∀ {h : C(X, ℝ)}, (∀ i : ℕ, |T (ns (ns' i)) h ω - h ω| ≤ errSum (ns (ns' i)) ω) →
      Tendsto (fun i ↦ T (ns (ns' i)) h ω) atTop (𝓝 (h ω)) := fun hle ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω_err
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    dsimp only [Function.comp_def]
    simpa only [Real.norm_eq_abs] using hle i
  refine tendsto_scalar_varSign_of_isSublinear_of_monotone_of_ne_zero h1E hprE hsqE
    (φ := fun i (g : E) ↦ T (ns (ns' i)) ⟨g.1, g.2⟩ ω)
    (fun i ↦ ⟨fun a b ↦ (hsub (ns (ns' i))).map_add_le ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ω,
      fun α hα a ↦ by
        dsimp only
        rw [show (⟨(α • a).1, (α • a).2⟩ : C(X, ℝ)) = α • ⟨a.1, a.2⟩ from
          ContinuousMap.ext fun _ ↦ rfl]
        simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
          DFunLike.congr_fun ((hsub (ns (ns' i))).map_smul_of_nonneg hα ⟨a.1, a.2⟩) ω⟩)
    (fun i a b hab ↦ hmono (ns (ns' i)) (fun x ↦ hab x) ω) hω0
    (fun h hh ↦ ?_) (f := ⟨f, f.continuous⟩) hfbdd f.continuous.continuousAt
  have hsum1_nn : ∀ i : ℕ, 0 ≤ ∑ k : Fin N, |T (ns (ns' i)) (upr k) ω - upr k ω| :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum2_nn : ∀ i : ℕ, 0 ≤ ∑ k : Fin N, |T (ns (ns' i)) (unpr k) ω - unpr k ω| :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  change Tendsto (fun i ↦ T (ns (ns' i)) ⟨h.1, h.2⟩ ω) atTop (𝓝 ((⟨h.1, h.2⟩ : C(X, ℝ)) ω))
  rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
  · have heq : (⟨h.1, h.2⟩ : C(X, ℝ)) = u1 := ContinuousMap.ext fun x ↦ congr_fun hh x
    rw [heq]
    refine hle_err fun i ↦ ?_
    change |T (ns (ns' i)) u1 ω - 1| ≤ errSum (ns (ns' i)) ω
    dsimp only [errSum]
    linarith [hsum1_nn i, hsum2_nn i, abs_nonneg (T (ns (ns' i)) usq ω - usq ω)]
  · have heq : (⟨h.1, h.2⟩ : C(X, ℝ)) = upr k := ContinuousMap.ext fun x ↦ congr_fun hh x
    rw [heq]
    refine hle_err fun i ↦ ?_
    have hk := Finset.single_le_sum
      (f := fun j : Fin N ↦ |T (ns (ns' i)) (upr j) ω - upr j ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    dsimp only [errSum]
    linarith [abs_nonneg (T (ns (ns' i)) u1 ω - 1), hsum2_nn i,
      abs_nonneg (T (ns (ns' i)) usq ω - usq ω), hk]
  · have heq : (⟨h.1, h.2⟩ : C(X, ℝ)) = unpr k := ContinuousMap.ext fun x ↦ congr_fun hh x
    rw [heq]
    refine hle_err fun i ↦ ?_
    have hk := Finset.single_le_sum
      (f := fun j : Fin N ↦ |T (ns (ns' i)) (unpr j) ω - unpr j ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    dsimp only [errSum]
    linarith [abs_nonneg (T (ns (ns' i)) u1 ω - 1), hsum1_nn i,
      abs_nonneg (T (ns (ns' i)) usq ω - usq ω), hk]
  · have heq : (⟨h.1, h.2⟩ : C(X, ℝ)) = usq := ContinuousMap.ext fun x ↦ congr_fun hh x
    rw [heq]
    refine hle_err fun i ↦ ?_
    dsimp only [errSum]; linarith [abs_nonneg (T (ns (ns' i)) u1 ω - 1), hsum1_nn i, hsum2_nn i]

private lemma tendsto_norm_radialTent_zero {N : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h0 : μ {0} = 0) :
    Tendsto (fun m : ℕ ↦ ‖continuousToLp (p := p) hsupp
      (fun y ↦ max (1 - ((m : ℝ) + 1) * ‖y‖) 0) (by fun_prop)‖) atTop (𝓝 0) := by
  have _ : IsFiniteMeasure μ := by
    obtain ⟨K, hK, hKc⟩ := hsupp
    refine ⟨?_⟩
    have hle : μ Set.univ ≤ μ K + μ Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le K Kᶜ
    rw [hKc, add_zero] at hle
    exact hle.trans_lt hK.measure_lt_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hpos_p : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let tent : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m y ↦ max (1 - ((m : ℝ) + 1) * ‖y‖) 0
  have htent_cont : ∀ m, Continuous (tent m) := fun _ ↦ by unfold tent; fun_prop
  have htent_0 : ∀ m y, 0 ≤ tent m y := fun _ _ ↦ le_max_right _ _
  have htent_1 : ∀ m y, tent m y ≤ 1 := fun m y ↦ by
    dsimp only [tent]
    have hnn : 0 ≤ ((m : ℝ) + 1) * ‖y‖ := mul_nonneg (by positivity) (norm_nonneg y)
    exact max_le (by linarith) zero_le_one
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun m y ↦ ‖tent m y‖ₑ ^ p.toReal
  have hF_meas : ∀ m, Measurable (F m) := fun m ↦ ((htent_cont m).measurable.eNorm).pow_const _
  have hF_le : ∀ m, F m ≤ᵐ[μ] fun _ ↦ (1 : ℝ≥0∞) := fun m ↦ Eventually.of_forall fun y ↦ by
    dsimp only [F]
    have h1 : ‖tent m y‖ₑ ≤ 1 := by
      rw [Real.eNorm_of_nonneg (htent_0 m y)]
      exact ENNReal.ofReal_le_one.mpr (htent_1 m y)
    exact (ENNReal.rpow_le_rpow h1 hpos_p.le).trans_eq (ENNReal.one_rpow _)
  have hne0 : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]; simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using h0
  have hF_ae : ∀ᵐ y ∂μ, Tendsto (fun m ↦ F m y) atTop (𝓝 0) := by
    filter_upwards [hne0] with y hy0
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ‖y‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
    have hgt : 1 < ((m : ℝ) + 1) * ‖y‖ := by
      have hm' : 1 / ‖y‖ < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      rwa [div_lt_iff₀ hypos] at hm'
    have hzero : tent m y = 0 := max_eq_right (by linarith)
    simp [F, hzero, ENNReal.zero_rpow_of_pos hpos_p]
  have hlint := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hF_meas hF_le
    (by simp [measure_ne_top μ Set.univ]) hF_ae
  rw [lintegral_zero] at hlint
  have hrpow : Tendsto (fun m ↦ (∫⁻ y, F m y ∂μ) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto (0 : ℝ≥0∞)).comp hlint
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos_p)] using h
  have htoReal : Tendsto (fun m ↦ ((∫⁻ y, F m y ∂μ) ^ (1 / p.toReal)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrpow
  refine htoReal.congr fun m ↦ ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_continuousToLp hsupp (tent m) (htent_cont m)),
    eLpNorm_eq_eLpNorm' hp0 hp_top (htent_cont m).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]

private lemma tendsto_Lp_neg_one_of_origin_null {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h0 : μ {0} = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h → Tendsto (fun n ↦ T n h) atTop (𝓝 h)) :
    Tendsto (fun n ↦ T n (-testOneLp hsupp)) atTop (𝓝 (-testOneLp hsupp)) := by
  have ⟨K, hK, hKc⟩ := hsupp
  have haeK : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; simpa only [Set.compl_def] using hKc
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
  have hcoord_le : ∀ x ∈ K, ∀ k : Fin N, |x.ofLp k| ≤ R := fun x hx k ↦ by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) C := hC hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k : |x.ofLp k| ≤ ‖x‖).trans
      (hmem.trans (le_max_left C 0))
  let w : ℕ → Lp ℝ p μ := fun n ↦ T n (-u1) + T n u1
  suffices hw_lim : Tendsto w atTop (𝓝 0) by
    have hdiff : Tendsto (fun n ↦ -u1 + (w n - (T n u1 - u1))) atTop
        (𝓝 (-u1 + (0 - (u1 - u1)))) :=
      tendsto_const_nhds.add (hw_lim.sub (ht1.sub tendsto_const_nhds))
    have heq_fn : (fun n ↦ -u1 + (w n - (T n u1 - u1))) = fun n ↦ T n (-u1) :=
      funext fun n ↦ by dsimp only [w]; abel
    rw [heq_fn, sub_self, sub_zero, add_zero] at hdiff
    exact hdiff
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by
    have h := (hsub n).map_add_le (-u1) u1
    rwa [neg_add_cancel, (hsub n).map_zero] at h
  have hw_le_Tu1 : ∀ n : ℕ, w n ≤ T n u1 := fun n ↦ by
    have hu1_nn : 0 ≤ u1 := (Lp.coeFn_nonneg u1).mp <| by
      filter_upwards [coeFn_testOneLp (p := p) hsupp] with y hy
      rw [Pi.zero_apply, hy]; exact zero_le_one
    have hneg_le : T n (-u1) ≤ 0 := by
      simpa only [(hsub n).map_zero] using hmono n (neg_nonpos.mpr hu1_nn)
    exact add_le_of_nonpos_left hneg_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (6 * (‖u1‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨m, hm⟩ := eventually_atTop.mp <|
    (tendsto_norm_radialTent_zero (p := p) hp_top hsupp h0).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
  let tent_m : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (1 - ((m : ℝ) + 1) * ‖y‖) 0
  let tentLp : Lp ℝ p μ := continuousToLp hsupp tent_m (by unfold tent_m; fun_prop)
  have htent_small : ‖tentLp‖ < ε / 6 := hm m le_rfl
  set r : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  let L : Set (EuclideanSpace ℝ (Fin N)) := K \ Metric.ball 0 r
  have hL_comp : IsCompact L := hK.diff Metric.isOpen_ball
  set δ : ℝ := r * Real.sqrt η
  have hδ_pos : 0 < δ := mul_pos hr_pos (Real.sqrt_pos.mpr hη)
  have hcover : L ⊆ ⋃ c : {z // z ∈ L}, Metric.ball c.1 δ := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hδ_pos⟩
  obtain ⟨t, ht⟩ := hL_comp.elim_finite_subcover
    (fun c : {z // z ∈ L} ↦ Metric.ball c.1 δ) (fun _ ↦ Metric.isOpen_ball) hcover
  have hc_bound : ∀ (n : ℕ) (c : {z // z ∈ L}), ∀ᵐ y ∂μ,
      w n y ≤ |T n u1 y - 1| + (r ^ 2)⁻¹ * (
        |T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| +
        (2 * R) * ∑ k : Fin N, |T n (upr k) y - y.ofLp k| +
        (2 * R) * ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| + ‖y - c.1‖ ^ 2) := fun n c ↦ by
    have hc_norm : r ≤ ‖c.1‖ := by
      have hnot : c.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r := c.2.2
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hnot
    have hc_sq_pos : 0 < ‖c.1‖ ^ 2 := sq_pos_of_pos (hr_pos.trans_le hc_norm)
    have hinv_le : (‖c.1‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hr_pos) (pow_le_pow_left₀ hr_pos.le hc_norm 2)
    let ψc : Lp ℝ p μ := (‖c.1‖ ^ 2)⁻¹ • (usq +
      (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k) +
      ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • unpr k)
    have hle_ψc : -u1 ≤ ψc := by
      rw [← Lp.coeFn_le]
      have hs1 : ∀ᵐ y ∂μ, ∀ k : Fin N,
          ((2 * max (-c.1.ofLp k) 0) • upr k) y = (2 * max (-c.1.ofLp k) 0) * y.ofLp k :=
        ae_all_iff.mpr fun k ↦ by
          filter_upwards [Lp.coeFn_smul (2 * max (-c.1.ofLp k) 0) (upr k),
            coeFn_testCoordProjLp (p := p) hsupp k] with y hs hv
          rw [hs, Pi.smul_apply, smul_eq_mul, hv]
      have hs2 : ∀ᵐ y ∂μ, ∀ k : Fin N,
          ((2 * max (c.1.ofLp k) 0) • unpr k) y = (2 * max (c.1.ofLp k) 0) * (-y.ofLp k) :=
        ae_all_iff.mpr fun k ↦ by
          filter_upwards [Lp.coeFn_smul (2 * max (c.1.ofLp k) 0) (unpr k),
            Lp.coeFn_neg (upr k), coeFn_testCoordProjLp (p := p) hsupp k] with y hs hn hv
          rw [hs, Pi.smul_apply, smul_eq_mul, hn, Pi.neg_apply, hv]
      filter_upwards [Lp.coeFn_neg u1, coeFn_testOneLp (p := p) hsupp,
        Lp.coeFn_smul ((‖c.1‖ ^ 2)⁻¹) (usq +
          (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k) +
          ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • unpr k),
        Lp.coeFn_add (usq + ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k)
          (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • unpr k),
        Lp.coeFn_add usq (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k),
        coeFn_testSumSqNormLp (p := p) hsupp,
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (2 * max (-c.1.ofLp k) 0) • upr k),
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (2 * max (c.1.ofLp k) 0) • unpr k),
        hs1, hs2] with y hnu1 hu1 hsm ha1 ha2 hsq hsum1 hsum2 hp1 hp2
      dsimp only [ψc]
      rw [hnu1, Pi.neg_apply, hu1, hsm, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply,
        ha2, Pi.add_apply, hsq, hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_congr rfl fun k _ ↦ hp1 k, Finset.sum_congr rfl fun k _ ↦ hp2 k,
        ← norm_sub_sq_sub_norm_sq_eq y c.1]
      have hge : -‖c.1‖ ^ 2 ≤ ‖y - c.1‖ ^ 2 - ‖c.1‖ ^ 2 := by linarith [sq_nonneg ‖y - c.1‖]
      calc
        (-1 : ℝ) = (‖c.1‖ ^ 2)⁻¹ * (-‖c.1‖ ^ 2) := by
          rw [mul_neg, inv_mul_cancel₀ hc_sq_pos.ne']
        _ ≤ (‖c.1‖ ^ 2)⁻¹ * (‖y - c.1‖ ^ 2 - ‖c.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc_sq_pos.le)
    let Tψ : Lp ℝ p μ := (‖c.1‖ ^ 2)⁻¹ • (T n usq +
      (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • T n (upr k)) +
      ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • T n (unpr k))
    have hT_ord : T n (-u1) ≤ Tψ := by
      refine (hmono n hle_ψc).trans ?_
      dsimp only [ψc, Tψ]
      rw [(hsub n).map_smul_of_nonneg (inv_nonneg.mpr hc_sq_pos.le)]
      refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr hc_sq_pos.le)
      have ha1 := (hsub n).map_add_le
        (usq + ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k)
        (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • unpr k)
      have ha2 := (hsub n).map_add_le usq (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k)
      have hs1 : T n (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • upr k) ≤
          ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • T n (upr k) :=
        ((hsub n).sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦
          (hsub n).map_smul_of_nonneg (by positivity) _)
      have hs2 : T n (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • unpr k) ≤
          ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • T n (unpr k) :=
        ((hsub n).sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦
          (hsub n).map_smul_of_nonneg (by positivity) _)
      exact ha1.trans (add_le_add (ha2.trans (add_le_add_right hs1 _)) hs2)
    have hTs1 : ∀ᵐ y ∂μ, ∀ k : Fin N,
        ((2 * max (-c.1.ofLp k) 0) • T n (upr k)) y =
          (2 * max (-c.1.ofLp k) 0) * T n (upr k) y :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_smul (2 * max (-c.1.ofLp k) 0) (T n (upr k))] with y hs
        rw [hs, Pi.smul_apply, smul_eq_mul]
    have hTs2 : ∀ᵐ y ∂μ, ∀ k : Fin N,
        ((2 * max (c.1.ofLp k) 0) • T n (unpr k)) y =
          (2 * max (c.1.ofLp k) 0) * T n (unpr k) y :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_smul (2 * max (c.1.ofLp k) 0) (T n (unpr k))] with y hs
        rw [hs, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_add (T n (-u1)) (T n u1), (Lp.coeFn_le _ _).mpr hT_ord,
      Lp.coeFn_smul ((‖c.1‖ ^ 2)⁻¹) (T n usq +
        (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • T n (upr k)) +
        ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • T n (unpr k)),
      Lp.coeFn_add (T n usq + ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • T n (upr k))
        (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) • T n (unpr k)),
      Lp.coeFn_add (T n usq) (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) • T n (upr k)),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (2 * max (-c.1.ofLp k) 0) • T n (upr k)),
      Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ (2 * max (c.1.ofLp k) 0) • T n (unpr k)),
      hTs1, hTs2] with y hw_y hle_y hsm ha1 ha2 hsum1 hsum2 hp1 hp2
    rw [hw_y, Pi.add_apply]
    rw [hsm, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, ha2, Pi.add_apply,
      hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun k _ ↦ hp1 k, Finset.sum_congr rfl fun k _ ↦ hp2 k] at hle_y
    have hsplit : T n usq y + (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * T n (upr k) y) +
        (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * T n (unpr k) y) =
        (T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2) +
          (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * (T n (upr k) y - y.ofLp k)) +
          (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * (T n (unpr k) y - (-y.ofLp k))) +
          (‖y - c.1‖ ^ 2 - ‖c.1‖ ^ 2) := by
      rw [norm_sub_sq_sub_norm_sq_eq y c.1]
      have h1 : (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * (T n (upr k) y - y.ofLp k)) +
          ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * y.ofLp k =
          ∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * T n (upr k) y := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * (T n (unpr k) y - (-y.ofLp k))) +
          ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * (-y.ofLp k) =
          ∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * T n (unpr k) y := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hsplit] at hle_y
    have hs1_le : (∑ k : Fin N, (2 * max (-c.1.ofLp k) 0) * (T n (upr k) y - y.ofLp k)) ≤
        (2 * R) * ∑ k : Fin N, |T n (upr k) y - y.ofLp k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hck : max (-c.1.ofLp k) 0 ≤ R :=
        max_le ((neg_le_abs _).trans (hcoord_le c.1 c.2.1 k)) hR0
      calc
        (2 * max (-c.1.ofLp k) 0) * (T n (upr k) y - y.ofLp k)
            ≤ (2 * max (-c.1.ofLp k) 0) * |T n (upr k) y - y.ofLp k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 * R) * |T n (upr k) y - y.ofLp k| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hs2_le : (∑ k : Fin N, (2 * max (c.1.ofLp k) 0) * (T n (unpr k) y - (-y.ofLp k))) ≤
        (2 * R) * ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hck : max (c.1.ofLp k) 0 ≤ R :=
        max_le ((le_abs_self _).trans (hcoord_le c.1 c.2.1 k)) hR0
      calc
        (2 * max (c.1.ofLp k) 0) * (T n (unpr k) y - (-y.ofLp k))
            ≤ (2 * max (c.1.ofLp k) 0) * |T n (unpr k) y - (-y.ofLp k)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 * R) * |T n (unpr k) y - (-y.ofLp k)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    set E_pos : ℝ := |T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| +
      (2 * R) * ∑ k : Fin N, |T n (upr k) y - y.ofLp k| +
      (2 * R) * ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| + ‖y - c.1‖ ^ 2
    have hE_nn : 0 ≤ E_pos := by
      dsimp only [E_pos]
      have hp1_nn : 0 ≤ ∑ k : Fin N, |T n (upr k) y - y.ofLp k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hp2_nn : 0 ≤ ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    have h1_cancel : (‖c.1‖ ^ 2)⁻¹ * (E_pos - ‖c.1‖ ^ 2) = (‖c.1‖ ^ 2)⁻¹ * E_pos - 1 := by
      rw [mul_sub, inv_mul_cancel₀ hc_sq_pos.ne']
    have hT_le_E : T n (-u1) y ≤ (r ^ 2)⁻¹ * E_pos - 1 := by
      have hstep : T n (-u1) y ≤ (‖c.1‖ ^ 2)⁻¹ * (E_pos - ‖c.1‖ ^ 2) :=
        hle_y.trans (mul_le_mul_of_nonneg_left
          (by dsimp only [E_pos]; linarith [le_abs_self (T n usq y - ∑ k, (y.ofLp k) ^ 2)])
          (inv_nonneg.mpr hc_sq_pos.le))
      rw [h1_cancel] at hstep
      exact hstep.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hinv_le hE_nn) 1)
    linarith [le_abs_self (T n u1 y - 1)]
  have hnorm_w : ∀ n : ℕ, ‖w n‖ ≤
      ‖T n u1 - u1‖ + 2 * ‖tentLp‖ + η * ‖u1‖ +
      (r ^ 2)⁻¹ * (‖T n usq - usq‖ + (2 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖) := fun n ↦ by
    let ErrLp : Lp ℝ p μ := |T n usq - usq| + (2 * R) • (∑ k : Fin N, |T n (upr k) - upr k|) +
      (2 * R) • ∑ k : Fin N, |T n (unpr k) - unpr k|
    let Dom : Lp ℝ p μ := |T n u1 - u1| + (2 : ℝ) • tentLp + η • u1 + (r ^ 2)⁻¹ • ErrLp
    have hDom_norm : ‖Dom‖ ≤ ‖T n u1 - u1‖ + 2 * ‖tentLp‖ + η * ‖u1‖ +
        (r ^ 2)⁻¹ * (‖T n usq - usq‖ + (2 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
          (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖) := by
      have hd1 := norm_add_le (|T n u1 - u1| + (2 : ℝ) • tentLp + η • u1) ((r ^ 2)⁻¹ • ErrLp)
      have hd2 := norm_add_le (|T n u1 - u1| + (2 : ℝ) • tentLp) (η • u1)
      have hd3 := (norm_add_le |T n u1 - u1| ((2 : ℝ) • tentLp)).trans_eq
        (by rw [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hd2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr_pos))] at hd1
      have he1 := norm_add_le (|T n usq - usq| + (2 * R) • ∑ k : Fin N, |T n (upr k) - upr k|)
        ((2 * R) • ∑ k : Fin N, |T n (unpr k) - unpr k|)
      have he2 := (norm_add_le |T n usq - usq|
        ((2 * R) • ∑ k : Fin N, |T n (upr k) - upr k|)).trans_eq (by rw [norm_abs_eq_norm])
      have hs1 : ‖(2 * R) • ∑ k : Fin N, |T n (upr k) - upr k|‖ ≤
          (2 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ norm_abs_eq_norm _)) (by linarith)
      have hs2 : ‖(2 * R) • ∑ k : Fin N, |T n (unpr k) - unpr k|‖ ≤
          (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ norm_abs_eq_norm _)) (by linarith)
      have hErr_le : ‖ErrLp‖ ≤ ‖T n usq - usq‖ + (2 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
          (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖ := by
        dsimp only [ErrLp] at he1 ⊢; linarith
      have hmul_Err := mul_le_mul_of_nonneg_left hErr_le (inv_nonneg.mpr (sq_nonneg r))
      dsimp only [Dom] at hd1 ⊢; linarith
    refine (Lp.norm_le_norm_of_ae_le ?_).trans hDom_norm
    have hfin_c := (ae_ball_iff t.countable_toSet).mpr fun c _ ↦ hc_bound n c
    have hpr_d : ∀ᵐ y ∂μ, ∀ k : Fin N, |T n (upr k) - upr k| y = |T n (upr k) y - y.ofLp k| :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_abs (T n (upr k) - upr k), Lp.coeFn_sub (T n (upr k)) (upr k),
          coeFn_testCoordProjLp (p := p) hsupp k] with y ha hs hv
        rw [ha, hs, Pi.sub_apply, hv]
    have hnpr_d : ∀ᵐ y ∂μ, ∀ k : Fin N,
        |T n (unpr k) - unpr k| y = |T n (unpr k) y - (-y.ofLp k)| :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_abs (T n (unpr k) - unpr k), Lp.coeFn_sub (T n (unpr k)) (unpr k),
          Lp.coeFn_neg (upr k), coeFn_testCoordProjLp (p := p) hsupp k] with y ha hs hn hv
        rw [ha, hs, Pi.sub_apply, hn, Pi.neg_apply, hv]
    have hErr_ae : (⇑ErrLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun y ↦
        |T n usq y - ∑ k : Fin N, (y.ofLp k) ^ 2| +
        (2 * R) * ∑ k : Fin N, |T n (upr k) y - y.ofLp k| +
        (2 * R) * ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| := by
      filter_upwards [
        Lp.coeFn_add (|T n usq - usq| + (2 * R) • ∑ k : Fin N, |T n (upr k) - upr k|)
          ((2 * R) • ∑ k : Fin N, |T n (unpr k) - unpr k|),
        Lp.coeFn_add |T n usq - usq| ((2 * R) • ∑ k : Fin N, |T n (upr k) - upr k|),
        Lp.coeFn_abs (T n usq - usq), Lp.coeFn_sub (T n usq) usq,
        coeFn_testSumSqNormLp (p := p) hsupp,
        Lp.coeFn_smul (2 * R) (∑ k : Fin N, |T n (upr k) - upr k|),
        Lp.coeFn_smul (2 * R) (∑ k : Fin N, |T n (unpr k) - unpr k|),
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ |T n (upr k) - upr k|),
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin N ↦ |T n (unpr k) - unpr k|),
        hpr_d, hnpr_d] with y ha1 ha2 hasq hssq hsq hs1 hs2 hsum1 hsum2 hd1 hd2
      dsimp only [ErrLp]
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hasq, hssq, Pi.sub_apply, hsq,
        hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul,
        hsum1, hsum2, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_congr rfl fun k _ ↦ hd1 k, Finset.sum_congr rfl fun k _ ↦ hd2 k]
    filter_upwards [haeK, hfin_c, (Lp.coeFn_nonneg (w n)).mpr (hw_nonneg n),
      (Lp.coeFn_le _ _).mpr (hw_le_Tu1 n),
      Lp.coeFn_add (|T n u1 - u1| + (2 : ℝ) • tentLp + η • u1) ((r ^ 2)⁻¹ • ErrLp),
      Lp.coeFn_add (|T n u1 - u1| + (2 : ℝ) • tentLp) (η • u1),
      Lp.coeFn_add |T n u1 - u1| ((2 : ℝ) • tentLp),
      Lp.coeFn_abs (T n u1 - u1), Lp.coeFn_sub (T n u1) u1, coeFn_testOneLp (p := p) hsupp,
      Lp.coeFn_smul (2 : ℝ) tentLp, coeFn_continuousToLp hsupp tent_m (by unfold tent_m; fun_prop),
      Lp.coeFn_smul η u1, Lp.coeFn_smul ((r ^ 2)⁻¹) ErrLp, hErr_ae]
      with y hyK hfc hwn0 hwTu1 hd1 hd2 hd3 ha1 hs1 hu1 hst htent hsη hsE hEy
    rw [Real.norm_eq_abs, abs_of_nonneg hwn0, Real.norm_eq_abs]
    have hDom_y : Dom y = |T n u1 y - 1| + 2 * tent_m y + η + (r ^ 2)⁻¹ * ErrLp y := by
      dsimp only [Dom] at hd1 ⊢
      rw [hd1, Pi.add_apply, hd2, Pi.add_apply, hd3, Pi.add_apply, ha1, hs1, Pi.sub_apply, hu1,
        hst, Pi.smul_apply, smul_eq_mul, htent, hsη, Pi.smul_apply, smul_eq_mul, hu1, mul_one,
        hsE, Pi.smul_apply, smul_eq_mul]
    have hErr_nn : 0 ≤ (r ^ 2)⁻¹ * ErrLp y := by
      rw [hEy]
      have hp1 : 0 ≤ ∑ k : Fin N, |T n (upr k) y - y.ofLp k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hp2 : 0 ≤ ∑ k : Fin N, |T n (unpr k) y - (-y.ofLp k)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    have htent_nn : 0 ≤ tent_m y := le_max_right _ _
    have hDom_nn : 0 ≤ Dom y := by rw [hDom_y]; positivity
    rw [abs_of_nonneg hDom_nn, hDom_y]
    by_cases hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r
    · rw [Metric.mem_ball, dist_zero_right] at hy_ball
      have hmul_lt : ((m : ℝ) + 1) * ‖y‖ < 1 / 2 := by
        have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        calc
          ((m : ℝ) + 1) * ‖y‖ < ((m : ℝ) + 1) * r := mul_lt_mul_of_pos_left hy_ball hpos_m
          _ = 1 / 2 := by dsimp only [r]; field_simp [hpos_m.ne']
      have htent_ge : 1 ≤ 2 * tent_m y := by
        dsimp only [tent_m]
        have hle : 1 / 2 ≤ max (1 - ((m : ℝ) + 1) * ‖y‖) 0 :=
          (by linarith : 1 / 2 ≤ 1 - ((m : ℝ) + 1) * ‖y‖).trans (le_max_left _ _)
        linarith
      linarith [hwTu1, le_abs_self (T n u1 y - 1)]
    · obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (ht ⟨hyK, hy_ball⟩)
      have hyc_lt : ‖y - c.1‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hyc
      have hsq_eta : (r ^ 2)⁻¹ * ‖y - c.1‖ ^ 2 ≤ η := by
        have hle : ‖y - c.1‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyc_lt.le 2
        calc
          (r ^ 2)⁻¹ * ‖y - c.1‖ ^ 2 ≤ (r ^ 2)⁻¹ * δ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sq_nonneg r))
          _ = η := by
            dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hη.le]; field_simp [hr_pos.ne']
      have hc_est := hfc c hct
      rw [hEy]
      linarith
  have hsum_zero : ∀ F : Fin N → ℕ → ℝ, (∀ k, Tendsto (F k) atTop (𝓝 0)) →
      Tendsto (fun n ↦ ∑ k : Fin N, F k n) atTop (𝓝 0) := fun F hF ↦ by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hF k
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      ‖T n u1 - u1‖ + 2 * ‖tentLp‖ + η * ‖u1‖ +
      (r ^ 2)⁻¹ * (‖T n usq - usq‖ + (2 * R) * ∑ k : Fin N, ‖T n (upr k) - upr k‖ +
        (2 * R) * ∑ k : Fin N, ‖T n (unpr k) - unpr k‖))
      atTop (𝓝 (2 * ‖tentLp‖ + η * ‖u1‖)) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ht1
    have hsq := tendsto_iff_norm_sub_tendsto_zero.mp htsq
    have hpr := hsum_zero _ fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mp (htpr k)
    have hnpr := hsum_zero _ fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mp (htnpr k)
    simpa only [zero_add, mul_zero, add_zero] using
      (((h1.add tendsto_const_nhds).add tendsto_const_nhds).add
        (tendsto_const_nhds.mul ((hsq.add (tendsto_const_nhds.mul hpr)).add
          (tendsto_const_nhds.mul hnpr))))
  have hlim_lt : 2 * ‖tentLp‖ + η * ‖u1‖ < ε := by
    have hpos : 0 < ‖u1‖ + 1 := by positivity
    have hη_le : η * ‖u1‖ ≤ ε / 6 := by
      calc
        η * ‖u1‖ ≤ η * (‖u1‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
        _ = ε / 6 := by dsimp only [η]; field_simp [hpos.ne']
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hRHS_lim.eventually (Iio_mem_nhds hlim_lt))
  exact ⟨N₀, fun n hn ↦ by rw [dist_zero_right]; exact (hnorm_w n).trans_lt (hN₀ n hn)⟩

/-- **Automatic variable-sign `L^p(μ)` convergence without translatability (`μ({0}) = 0`)**:
for `1 ≤ p < ∞` and any locally finite compactly supported Borel measure `μ` on
`EuclideanSpace ℝ (Fin N)` with `μ {0} = 0`, every uniformly bounded sequence of sublinear monotone
operators on `Lp ℝ p μ` converging in `Lp ℝ p μ` on `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}` converges in
`Lp ℝ p μ` for **every** variable-sign `f ∈ Lp ℝ p μ`. -/
theorem tendsto_Lp_varSign_of_isSublinear_of_monotone_of_origin_null
    {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    (h0 : μ {0} = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (hbdd_norm : BddAbove (Set.range (fun n ↦ sublinearOpNorm (T n))))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h → Tendsto (fun n ↦ T n h) atTop (𝓝 h))
    (f : Lp ℝ p μ) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  have _ : IsFiniteMeasure μ := by
    obtain ⟨K, hK, hKc⟩ := hsupp
    refine ⟨?_⟩
    have hle : μ Set.univ ≤ μ K + μ Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le K Kᶜ
    rw [hKc, add_zero] at hle
    exact hle.trans_lt hK.measure_lt_top
  obtain ⟨M₀, hM₀⟩ := hbdd_norm
  set M : ℝ := max M₀ 0
  have hM_le : ∀ n : ℕ, sublinearOpNorm (T n) ≤ M := fun n ↦
    (hM₀ ⟨n, rfl⟩).trans (le_max_left M₀ 0)
  let u1 : Lp ℝ p μ := testOneLp hsupp
  have ht1 : Tendsto (fun n ↦ T n u1) atTop (𝓝 u1) := htest u1 (Or.inl rfl)
  have htneg1 := tendsto_Lp_neg_one_of_origin_null hp_top hsupp h0 hsub hmono htest
  have hbc_lim : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin N)) ℝ,
      Tendsto (fun n ↦ T n (continuousToLp hsupp g g.continuous)) atTop
        (𝓝 (continuousToLp hsupp g g.continuous)) := fun g ↦ by
    let gLp : Lp ℝ p μ := continuousToLp hsupp g g.continuous
    set B : ℝ := ‖g‖
    have hB0 : 0 ≤ B := norm_nonneg g
    let g_shift : Lp ℝ p μ := gLp + B • u1
    have hshift_nn : 0 ≤ g_shift := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_add gLp (B • u1), coeFn_continuousToLp hsupp g g.continuous,
        Lp.coeFn_smul B u1, coeFn_testOneLp (p := p) hsupp] with x ha hgx hs hu1
      rw [Pi.zero_apply, ha, Pi.add_apply, hgx, hs, Pi.smul_apply, smul_eq_mul, hu1, mul_one]
      have hle : |g x| ≤ B := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
      linarith [neg_abs_le (g x)]
    have hshift_lim := tendsto_Lp_of_isSublinear_of_monotone hp_top hsupp hsub hmono
      ⟨M₀, hM₀⟩ htest hshift_nn
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom_lim : Tendsto (fun n ↦ ‖T n g_shift - g_shift‖ + B * ‖T n u1 - u1‖ +
        B * ‖T n (-u1) - (-u1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hshift_lim).add
          (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp ht1))).add
          (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp htneg1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hlow_ord : T n g_shift - B • T n u1 ≤ T n gLp := by
      have h := (hsub n).map_add_le gLp (B • u1)
      rw [(hsub n).map_smul_of_nonneg hB0 u1] at h
      exact sub_le_iff_le_add.mpr h
    have hupp_ord : T n gLp ≤ T n g_shift + B • T n (-u1) := by
      have heq : gLp = g_shift + B • (-u1) := by
        dsimp only [g_shift]; rw [smul_neg, add_neg_cancel_right]
      have h := (hsub n).map_add_le g_shift (B • (-u1))
      rwa [← heq, (hsub n).map_smul_of_nonneg hB0 (-u1)] at h
    let D : Lp ℝ p μ := |T n g_shift - g_shift| + B • |T n u1 - u1| + B • |T n (-u1) - (-u1)|
    have hD_norm : ‖D‖ ≤ ‖T n g_shift - g_shift‖ + B * ‖T n u1 - u1‖ +
        B * ‖T n (-u1) - (-u1)‖ := by
      have h1 := norm_add_le (|T n g_shift - g_shift| + B • |T n u1 - u1|) (B • |T n (-u1) - (-u1)|)
      have h2 := (norm_add_le |T n g_shift - g_shift| (B • |T n u1 - u1|)).trans_eq
        (by rw [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0, norm_abs_eq_norm])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0, norm_abs_eq_norm] at h1
      dsimp only [D] at h1 ⊢; linarith
    refine (Lp.norm_le_norm_of_ae_le ?_).trans hD_norm
    filter_upwards [(Lp.coeFn_le _ _).mpr hlow_ord, (Lp.coeFn_le _ _).mpr hupp_ord,
      Lp.coeFn_sub (T n g_shift) (B • T n u1), Lp.coeFn_add (T n g_shift) (B • T n (-u1)),
      Lp.coeFn_smul B (T n u1), Lp.coeFn_smul B (T n (-u1)),
      Lp.coeFn_add gLp (B • u1), Lp.coeFn_smul B u1,
      Lp.coeFn_sub (T n gLp) gLp,
      Lp.coeFn_add (|T n g_shift - g_shift| + B • |T n u1 - u1|) (B • |T n (-u1) - (-u1)|),
      Lp.coeFn_add |T n g_shift - g_shift| (B • |T n u1 - u1|),
      Lp.coeFn_abs (T n g_shift - g_shift), Lp.coeFn_sub (T n g_shift) g_shift,
      Lp.coeFn_smul B |T n u1 - u1|, Lp.coeFn_abs (T n u1 - u1), Lp.coeFn_sub (T n u1) u1,
      Lp.coeFn_smul B |T n (-u1) - (-u1)|, Lp.coeFn_abs (T n (-u1) - (-u1)),
      Lp.coeFn_sub (T n (-u1)) (-u1), Lp.coeFn_neg u1]
      with y hlo hhi hs1 ha1 hBT1 hBTn1 hgsh hBu1 hsub_g hd1 hd2 hags hsgs
        hBs1 haT1 hsT1 hBsn1 haTn1 hsTn1 hnu1
    rw [hs1, Pi.sub_apply, hBT1, Pi.smul_apply, smul_eq_mul] at hlo
    rw [ha1, Pi.add_apply, hBTn1, Pi.smul_apply, smul_eq_mul] at hhi
    have hgsh_y : g_shift y = gLp y + B * u1 y := by
      dsimp only [g_shift] at hgsh ⊢
      rw [hgsh, Pi.add_apply, hBu1, Pi.smul_apply, smul_eq_mul]
    have hDy : D y = |T n g_shift y - g_shift y| + B * |T n u1 y - u1 y| +
        B * |T n (-u1) y - (-u1 y)| := by
      dsimp only [D] at hd1 ⊢
      rw [hd1, Pi.add_apply, hd2, Pi.add_apply, hags, hsgs, Pi.sub_apply,
        hBs1, Pi.smul_apply, smul_eq_mul, haT1, hsT1, Pi.sub_apply,
        hBsn1, Pi.smul_apply, smul_eq_mul, haTn1, hsTn1, Pi.sub_apply, hnu1, Pi.neg_apply]
    have hDy_nn : 0 ≤ D y := by rw [hDy]; positivity
    rw [hsub_g, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hDy_nn, hDy,
      abs_le]
    constructor
    · have h1 : -(T n g_shift y - g_shift y) ≤ |T n g_shift y - g_shift y| := neg_le_abs _
      have h2 : B * (T n u1 y - u1 y) ≤ B * |T n u1 y - u1 y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hB0
      have h3 : 0 ≤ B * |T n (-u1) y - (-u1 y)| := by positivity
      linarith
    · have h1 : T n g_shift y - g_shift y ≤ |T n g_shift y - g_shift y| := le_abs_self _
      have h2 : B * (T n (-u1) y - (-u1 y)) ≤ B * |T n (-u1) y - (-u1 y)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hB0
      have h3 : 0 ≤ B * |T n u1 y - u1 y| := by positivity
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM0 : 0 ≤ M := le_max_right M₀ 0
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
  have hlip : ‖T n f - T n gLp‖ ≤ M * ‖f - gLp‖ :=
    ((hsub n).norm_sub_le_opNorm_mul_of_monotone (hmono n) f gLp).trans
      (mul_le_mul_of_nonneg_right (hM_le n) (norm_nonneg _))
  have htri : ‖T n f - f‖ ≤ ‖T n f - T n gLp‖ + ‖T n gLp - gLp‖ + ‖gLp - f‖ := by
    calc
      ‖T n f - f‖ = ‖(T n f - T n gLp) + (T n gLp - gLp) + (gLp - f)‖ := by abel_nf
      _ ≤ ‖(T n f - T n gLp) + (T n gLp - gLp)‖ + ‖gLp - f‖ := norm_add_le _ _
      _ ≤ ‖T n f - T n gLp‖ + ‖T n gLp - gLp‖ + ‖gLp - f‖ :=
        add_le_add_left (norm_add_le _ _) _
  rw [norm_sub_rev gLp f] at htri
  have hg_close : ‖T n gLp - gLp‖ < ε / 3 := by simpa only [dist_eq_norm] using hN₀ n hn
  have hMη : (M + 1) * ‖f - gLp‖ ≤ ε / 2 := by
    have hpos : M + 1 ≠ 0 := by linarith
    calc
      (M + 1) * ‖f - gLp‖ ≤ (M + 1) * η := mul_le_mul_of_nonneg_left hf_g_le (by linarith)
      _ = ε / 2 := by dsimp only [η]; field_simp [hpos]
  linarith

/-! ### 2. Repaired Variable-Sign Counterexamples When `μ({0}) > 0` -/

/-- The compact unit interval `[0, 1]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuclidSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 1)

/-- Compactness of `unitIntervalEuclidSet`. -/
instance instCompactSpaceUnitIntervalEuclidSet : CompactSpace unitIntervalEuclidSet :=
  isCompact_iff_compactSpace.mp (BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1))

/-- The origin `0 ∈ [0, 1]` inside `unitIntervalEuclidSet`. -/
def originUnitIntervalEuclid : unitIntervalEuclidSet :=
  ⟨0, by
    rw [unitIntervalEuclidSet, BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]
    exact fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Finite Borel measure `δ_0 + ℒ|_{[0, 1]}` on `unitIntervalEuclidSet` with a positive-measure atom
at the origin (`μ {0} ≥ 1 > 0`). -/
noncomputable def originAtomSubMeasure : Measure unitIntervalEuclidSet :=
  Measure.dirac originUnitIntervalEuclid +
    volume.comap (Subtype.val : unitIntervalEuclidSet → EuclideanSpace ℝ (Fin 1))

/-- Finiteness of `originAtomSubMeasure`. -/
instance instIsFiniteMeasureOriginAtomSubMeasure : IsFiniteMeasure originAtomSubMeasure := by
  unfold originAtomSubMeasure
  have hmeas : MeasurableSet unitIntervalEuclidSet :=
    (BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1)).isClosed.measurableSet
  have _ : IsFiniteMeasure
      (volume.comap (Subtype.val : unitIntervalEuclidSet → EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨?_⟩
    rw [Measure.comap_apply _ Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hmeas).measurableSet_image.mpr hs) _
      MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact (BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1)).measure_lt_top
  infer_instance

/-- Continuous non-translatable sublinear monotone operator on `C([0, 1], ℝ)` interpolating between
`f(x)` on `[1/(n+1), 1]` and `max(f(0), 0)` at the origin `0`. -/
noncomputable def originPosBumpOp (n : ℕ) (f : C(unitIntervalEuclidSet, ℝ)) :
    C(unitIntervalEuclidSet, ℝ) where
  toFun x :=
    let φ := max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0
    (1 - φ) * f x + φ * max (f originUnitIntervalEuclid) 0
  continuous_toFun := by
    have hc : Continuous fun x : unitIntervalEuclidSet ↦ x.1.ofLp 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    fun_prop

private lemma originBump_bounds (n : ℕ) (x : unitIntervalEuclidSet) :
    let φ := max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0
    0 ≤ φ ∧ φ ≤ 1 ∧ φ * x.1.ofLp 0 ≤ 1 / ((n : ℝ) + 1) := by
  have hx : x.1.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 :=
    (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp x.2)) 0
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨le_max_right _ _, max_le (by linarith [mul_nonneg hn_pos.le hx.1]) zero_le_one, ?_⟩
  by_cases h : 1 - ((n : ℝ) + 1) * x.1.ofLp 0 ≤ 0
  · rw [max_eq_right h, zero_mul]; positivity
  · push Not at h
    have hle_t : x.1.ofLp 0 ≤ 1 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have hφ1 : max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0 ≤ 1 :=
      max_le (by linarith [mul_nonneg hn_pos.le hx.1]) zero_le_one
    exact (mul_le_of_le_one_left hx.1 hφ1).trans hle_t

/-- Each `originPosBumpOp n` is a sublinear operator on `C([0, 1], ℝ)`. -/
theorem isSublinearOperator_originPosBumpOp (n : ℕ) :
    IsSublinearOperator (originPosBumpOp n) := by
  refine ⟨fun f g x ↦ ?_, fun α hα f ↦ ContinuousMap.ext fun x ↦ ?_⟩
  · obtain ⟨hφ0, hφ1, _⟩ := originBump_bounds n x
    change (1 - _) * (f x + g x) + _ * max (f _ + g _) 0 ≤
      ((1 - _) * f x + _ * max (f _) 0) + ((1 - _) * g x + _ * max (g _) 0)
    have hmax : max (f originUnitIntervalEuclid + g originUnitIntervalEuclid) 0 ≤
        max (f originUnitIntervalEuclid) 0 + max (g originUnitIntervalEuclid) 0 :=
      max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left hmax hφ0]
  · change (1 - _) * (α * f x) + _ * max (α * f _) 0 =
      α * ((1 - _) * f x + _ * max (f _) 0)
    have hm : max (α * f originUnitIntervalEuclid) 0 =
        α * max (f originUnitIntervalEuclid) 0 := by
      rw [← mul_zero α, ← mul_max_of_nonneg _ _ hα, mul_zero]
    rw [hm]; ring

/-- Each `originPosBumpOp n` is monotone on `C([0, 1], ℝ)`. -/
theorem monotone_originPosBumpOp (n : ℕ) : Monotone (originPosBumpOp n) := by
  intro f g hfg x
  obtain ⟨hφ0, hφ1, _⟩ := originBump_bounds n x
  change (1 - _) * f x + _ * max (f _) 0 ≤ (1 - _) * g x + _ * max (g _) 0
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg x) (by linarith))
    (mul_le_mul_of_nonneg_left (max_le_max_right 0 (hfg originUnitIntervalEuclid)) hφ0)

/-- Each `originPosBumpOp n` fails translatability along `1` on `C([0, 1], ℝ)`. -/
theorem not_isTranslatable_originPosBumpOp (n : ℕ) :
    ¬ IsTranslatable (1 : C(unitIntervalEuclidSet, ℝ)) (originPosBumpOp n) := by
  intro htr
  have h0 := DFunLike.congr_fun (htr (-1) 1 zero_le_one) originUnitIntervalEuclid
  simp only [originPosBumpOp, originUnitIntervalEuclid, WithLp.ofLp_zero, Pi.zero_apply,
    mul_zero, sub_zero, max_eq_left zero_le_one, sub_self, zero_mul, zero_add, one_mul,
    one_smul, neg_add_cancel, ContinuousMap.zero_apply, max_self, ContinuousMap.add_apply,
    ContinuousMap.coe_mk, ContinuousMap.neg_apply, ContinuousMap.one_apply] at h0
  have hneg : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  rw [hneg, zero_add] at h0
  norm_num at h0

/-- Pointwise convergence of `originPosBumpOp n` at every `x ∈ [0, 1]` on the 1D Euclidean Korovkin
test family `{1, ±pr_1, pr_1^2}`. -/
theorem tendsto_originPosBumpOp_korovkinTestSet
    {h : C(unitIntervalEuclidSet, ℝ)}
    (hh : EuclideanSpace.MemKorovkinTestSet unitIntervalEuclidSet h)
    (x : unitIntervalEuclidSet) :
    Tendsto (fun n ↦ originPosBumpOp n h x) atTop (𝓝 (h x)) := by
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  obtain ⟨hφ0, _, hφ_prod⟩ := originBump_bounds n x
  have hx : x.1.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 :=
    (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp x.2)) 0
  have horig0 : (originUnitIntervalEuclid : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
  rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
  · have hval : ∀ y, h y = 1 := fun y ↦ congr_fun hh y
    change |(1 - _) * h x + _ * max (h originUnitIntervalEuclid) 0 - h x| ≤ _
    rw [hval x, hval originUnitIntervalEuclid, max_eq_left zero_le_one]
    have heq : (1 - max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0) * 1 +
        max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0 * 1 - 1 = 0 := by ring
    rw [heq, abs_zero]; positivity
  · rw [Fin.eq_zero k] at hh
    have hval : ∀ y, h y = y.1.ofLp 0 := fun y ↦ congr_fun hh y
    change |(1 - _) * h x + _ * max (h originUnitIntervalEuclid) 0 - h x| ≤ _
    rw [hval x, hval originUnitIntervalEuclid, horig0, max_self, mul_zero, add_zero,
      show (1 - max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0) * x.1.ofLp 0 - x.1.ofLp 0 =
        -(max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0 * x.1.ofLp 0) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hφ0 hx.1)]
    exact hφ_prod
  · rw [Fin.eq_zero k] at hh
    have hval : ∀ y, h y = -y.1.ofLp 0 := fun y ↦ congr_fun hh y
    change |(1 - _) * h x + _ * max (h originUnitIntervalEuclid) 0 - h x| ≤ _
    rw [hval x, hval originUnitIntervalEuclid, horig0, neg_zero, max_self, mul_zero, add_zero,
      show (1 - max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0) * (-x.1.ofLp 0) - (-x.1.ofLp 0) =
        max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0 * x.1.ofLp 0 by ring,
      abs_of_nonneg (mul_nonneg hφ0 hx.1)]
    exact hφ_prod
  · have hval : ∀ y : unitIntervalEuclidSet, h y = (y.1.ofLp 0) ^ 2 := fun y ↦ by
      simpa [EuclideanSpace.sumSqNorm_apply] using congr_fun hh y
    change |(1 - _) * h x + _ * max (h originUnitIntervalEuclid) 0 - h x| ≤ _
    rw [hval x, hval originUnitIntervalEuclid, horig0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, max_self, mul_zero,
      add_zero]
    rw [sq, show (1 - max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0) * (x.1.ofLp 0 * x.1.ofLp 0) -
          x.1.ofLp 0 * x.1.ofLp 0 =
        -(max (1 - ((n : ℝ) + 1) * x.1.ofLp 0) 0 * (x.1.ofLp 0 * x.1.ofLp 0)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hφ0 (mul_nonneg hx.1 hx.1))]
    have hsq_le : x.1.ofLp 0 * x.1.ofLp 0 ≤ x.1.ofLp 0 := mul_le_of_le_one_right hx.1 hx.2
    exact (mul_le_mul_of_nonneg_left hsq_le hφ0).trans hφ_prod

/-- Almost-everywhere test-set convergence of `originPosBumpOp` with respect to
`originAtomSubMeasure`. -/
theorem tendsto_ae_originPosBumpOp_korovkinTestSet
    {h : C(unitIntervalEuclidSet, ℝ)}
    (hh : EuclideanSpace.MemKorovkinTestSet unitIntervalEuclidSet h) :
    ∀ᵐ x ∂originAtomSubMeasure, Tendsto (fun n ↦ originPosBumpOp n h x) atTop (𝓝 (h x)) :=
  Eventually.of_forall (tendsto_originPosBumpOp_korovkinTestSet hh)

/-- In-measure test-set convergence of `originPosBumpOp` with respect to `originAtomSubMeasure`. -/
theorem tendstoInMeasure_originPosBumpOp_korovkinTestSet
    {h : C(unitIntervalEuclidSet, ℝ)}
    (hh : EuclideanSpace.MemKorovkinTestSet unitIntervalEuclidSet h) :
    TendstoInMeasure originAtomSubMeasure (fun n x ↦ originPosBumpOp n h x) atTop h :=
  tendstoInMeasure_of_tendsto_ae_finite
    (fun n ↦ (originPosBumpOp n h).continuous.aestronglyMeasurable)
    (tendsto_ae_originPosBumpOp_korovkinTestSet hh)

private lemma originPosBumpOp_neg_one_origin (n : ℕ) :
    originPosBumpOp n (-1) originUnitIntervalEuclid = 0 := by
  change (1 - max (1 - ((n : ℝ) + 1) * 0) 0) * (-1) +
    max (1 - ((n : ℝ) + 1) * 0) 0 * max (-1 : ℝ) 0 = 0
  rw [mul_zero, sub_zero, max_eq_left zero_le_one, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

private lemma one_le_originAtomSubMeasure_singleton :
    (1 : ℝ≥0∞) ≤ originAtomSubMeasure {originUnitIntervalEuclid} := by
  rw [originAtomSubMeasure, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' originUnitIntervalEuclid (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _)]
  exact le_self_add

/-- **Repaired counterexample to Theorem `\label{thm_a.e.Conv}` without translatability**:
with respect to `originAtomSubMeasure` (`μ({0}) ≥ 1 > 0`), `originPosBumpOp n (-1)` fails to
converge `μ`-almost everywhere to `-1`. -/
theorem not_tendsto_ae_originPosBumpOp_neg_one :
    ¬ ∀ᵐ x ∂originAtomSubMeasure,
      Tendsto (fun n ↦ originPosBumpOp n (-1) x) atTop
        (𝓝 ((-1 : C(unitIntervalEuclidSet, ℝ)) x)) := by
  intro hae
  rw [ae_iff] at hae
  have hmem : originUnitIntervalEuclid ∈
      {x : unitIntervalEuclidSet | ¬ Tendsto (fun n ↦ originPosBumpOp n (-1) x) atTop
        (𝓝 ((-1 : C(unitIntervalEuclidSet, ℝ)) x))} := by
    simp only [Set.mem_ofPred_eq, originPosBumpOp_neg_one_origin, ContinuousMap.neg_apply,
      ContinuousMap.one_apply]
    intro hlim
    linarith [tendsto_nhds_unique hlim tendsto_const_nhds]
  have hle : (1 : ℝ≥0∞) ≤ 0 :=
    one_le_originAtomSubMeasure_singleton.trans
      ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hae)
  exact absurd hle (by simp)

/-- **Repaired counterexample to Theorem `\label{thm-measure}` without translatability**:
with respect to `originAtomSubMeasure` (`μ({0}) ≥ 1 > 0`), `originPosBumpOp n (-1)` fails to
converge in `μ`-measure to `-1`. -/
theorem not_tendstoInMeasure_originPosBumpOp_neg_one :
    ¬ TendstoInMeasure originAtomSubMeasure (fun n x ↦ originPosBumpOp n (-1) x) atTop
      (-1 : C(unitIntervalEuclidSet, ℝ)) := by
  intro htm
  have hhalf := tendstoInMeasure_real_iff.mp htm (1 / 2) (by norm_num)
  have hge1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ originAtomSubMeasure
      {x | (1 / 2 : ℝ) ≤ |originPosBumpOp n (-1) x - (-1 : C(unitIntervalEuclidSet, ℝ)) x|} :=
    fun n ↦ one_le_originAtomSubMeasure_singleton.trans <| measure_mono <|
      Set.singleton_subset_iff.mpr <| by
        simp only [Set.mem_ofPred_eq, originPosBumpOp_neg_one_origin, ContinuousMap.neg_apply,
          ContinuousMap.one_apply]; norm_num
  have hle0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hhalf hge1
  exact absurd hle0 (by simp)

/-- Locally finite Borel measure `δ_0 + ℒ|_{[0, 1]}` on `EuclideanSpace ℝ (Fin 1)` with compact
support `[0, 1]` and an atom at `0`. -/
noncomputable def originAtomEuclidMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.dirac 0 + volume.restrict unitIntervalEuclidSet

/-- Finiteness of `originAtomEuclidMeasure`. -/
instance instIsFiniteMeasureOriginAtomEuclidMeasure :
    IsFiniteMeasure originAtomEuclidMeasure := by
  unfold originAtomEuclidMeasure
  have _ : Fact (volume unitIntervalEuclidSet < ∞) :=
    ⟨(BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1)).measure_lt_top⟩
  infer_instance

/-- Local finiteness of `originAtomEuclidMeasure`. -/
instance instIsLocallyFiniteMeasureOriginAtomEuclidMeasure :
    IsLocallyFiniteMeasure originAtomEuclidMeasure :=
  inferInstance

/-- Compact-support witness for `originAtomEuclidMeasure` on `unitIntervalEuclidSet`. -/
theorem originAtomEuclidMeasure_compact_support :
    ∃ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K ∧ originAtomEuclidMeasure Kᶜ = 0 := by
  refine ⟨unitIntervalEuclidSet, BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1), ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIntervalEuclidSet :=
    originUnitIntervalEuclid.2
  have hmeas : MeasurableSet unitIntervalEuclidSet :=
    (BoxIntegral.isCompact_euclidBoxSet (BoxIntegral.unitBox 1)).isClosed.measurableSet
  rw [originAtomEuclidMeasure, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' 0 hmeas.compl,
    Set.indicator_of_notMem (by simp [h0_mem]), Measure.restrict_apply hmeas.compl,
    Set.compl_inter_self, measure_empty, add_zero]

private lemma one_le_originAtomEuclidMeasure_zero :
    (1 : ℝ≥0∞) ≤ originAtomEuclidMeasure {0} := by
  rw [originAtomEuclidMeasure, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' 0 (measurableSet_singleton 0), Set.indicator_of_mem (Set.mem_singleton 0)]
  exact le_self_add

private lemma ae_originAtomEuclidMeasure_zero {P : EuclideanSpace ℝ (Fin 1) → Prop}
    (h : ∀ᵐ x ∂originAtomEuclidMeasure, P x) : P 0 := by
  by_contra hnot
  rw [ae_iff] at h
  have hle : (1 : ℝ≥0∞) ≤ 0 :=
    one_le_originAtomEuclidMeasure_zero.trans
      ((measure_mono (Set.singleton_subset_iff.mpr hnot)).trans_eq h)
  exact absurd hle (by simp)

/-- Non-translatable sublinear monotone operator on `Lp ℝ p originAtomEuclidMeasure` replacing the
atomic value at `0` by `max(f(0), 0)` while leaving `f(x)` unchanged for `x ≠ 0`. -/
noncomputable def originPosLpOp {p : ℝ≥0∞} (f : Lp ℝ p originAtomEuclidMeasure) :
    Lp ℝ p originAtomEuclidMeasure :=
  have _ : IsFiniteMeasure originAtomEuclidMeasure := by
    obtain ⟨K, hK, hKc⟩ := originAtomEuclidMeasure_compact_support
    refine ⟨?_⟩
    have hle : originAtomEuclidMeasure Set.univ ≤
        originAtomEuclidMeasure K + originAtomEuclidMeasure Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le K Kᶜ
    rw [hKc, add_zero] at hle
    exact hle.trans_lt hK.measure_lt_top
  have hmem_ind : MemLp (({0} : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ ↦ (1 : ℝ)))
      p originAtomEuclidMeasure :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x = 0 <;> simp [hx])
  f + (max ((f : EuclideanSpace ℝ (Fin 1) → ℝ) 0) 0 -
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) 0) • hmem_ind.toLp _

private lemma coeFn_originPosLpOp {p : ℝ≥0∞} (f : Lp ℝ p originAtomEuclidMeasure) :
    (originPosLpOp f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[originAtomEuclidMeasure]
      fun x ↦ if x = 0 then max (f 0) 0 else f x := by
  have _ : IsFiniteMeasure originAtomEuclidMeasure := by
    obtain ⟨K, hK, hKc⟩ := originAtomEuclidMeasure_compact_support
    refine ⟨?_⟩
    have hle : originAtomEuclidMeasure Set.univ ≤
        originAtomEuclidMeasure K + originAtomEuclidMeasure Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le K Kᶜ
    rw [hKc, add_zero] at hle
    exact hle.trans_lt hK.measure_lt_top
  have hmem_ind : MemLp (({0} : Set (EuclideanSpace ℝ (Fin 1))).indicator (fun _ ↦ (1 : ℝ)))
      p originAtomEuclidMeasure :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x = 0 <;> simp [hx])
  set c : ℝ := max ((f : EuclideanSpace ℝ (Fin 1) → ℝ) 0) 0 - (f : EuclideanSpace ℝ (Fin 1) → ℝ) 0
  filter_upwards [Lp.coeFn_add f (c • hmem_ind.toLp _), Lp.coeFn_smul c (hmem_ind.toLp _),
    MemLp.coeFn_toLp hmem_ind] with x ha hs hi
  change (f + c • hmem_ind.toLp _) x = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hi]
  by_cases hx : x = 0
  · subst hx; simp [c]
  · simp [hx]

/-- `originPosLpOp` is a sublinear operator on `Lp ℝ p originAtomEuclidMeasure`. -/
theorem isSublinearOperator_originPosLpOp {p : ℝ≥0∞} :
    IsSublinearOperator (originPosLpOp (p := p)) := by
  refine ⟨fun f g ↦ ?_, fun α hα f ↦ ?_⟩
  · rw [← Lp.coeFn_le]
    have hfg0 : (f + g) 0 = f 0 + g 0 := ae_originAtomEuclidMeasure_zero (Lp.coeFn_add f g)
    filter_upwards [coeFn_originPosLpOp (f + g), Lp.coeFn_add (originPosLpOp f) (originPosLpOp g),
      coeFn_originPosLpOp f, coeFn_originPosLpOp g, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, hfg0]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    · simp only [hx, ↓reduceIte]; rw [h5, Pi.add_apply]
  · refine Lp.ext_iff.mpr ?_
    have hαf0 : (α • f) 0 = α * f 0 := by
      have h := ae_originAtomEuclidMeasure_zero (Lp.coeFn_smul α f)
      simpa only [Pi.smul_apply, smul_eq_mul] using h
    filter_upwards [coeFn_originPosLpOp (α • f), Lp.coeFn_smul α (originPosLpOp f),
      coeFn_originPosLpOp f, Lp.coeFn_smul α f] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, hαf0]
      rw [← mul_zero α, ← mul_max_of_nonneg _ _ hα, mul_zero]
    · simp only [hx, ↓reduceIte]; rw [h4, Pi.smul_apply, smul_eq_mul]

/-- `originPosLpOp` is monotone on `Lp ℝ p originAtomEuclidMeasure`. -/
theorem monotone_originPosLpOp {p : ℝ≥0∞} :
    Monotone (originPosLpOp (p := p)) := by
  intro f g hfg
  rw [← Lp.coeFn_le] at hfg ⊢
  have hfg0 : f 0 ≤ g 0 := ae_originAtomEuclidMeasure_zero hfg
  filter_upwards [coeFn_originPosLpOp f, coeFn_originPosLpOp g, hfg] with x hf hg hle
  rw [hf, hg]
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte]; exact max_le_max_right 0 hfg0
  · simp only [hx, ↓reduceIte]; exact hle

/-- `originPosLpOp` has sublinear operator norm at most `1` (`|originPosLpOp f| ≤ |f|`). -/
theorem sublinearOpNorm_originPosLpOp_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    sublinearOpNorm (originPosLpOp (p := p)) ≤ 1 := by
  refine sublinearOpNorm_le_of_bound zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_originPosLpOp f] with x hx
  rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceIte]
    rcases le_total (f 0) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h]
  · simp [hx0]

/-- `originPosLpOp` is not translatable along `testOneLp originAtomEuclidMeasure_compact_support`.
-/
theorem not_isTranslatable_originPosLpOp {p : ℝ≥0∞} :
    ¬ IsTranslatable (testOneLp (p := p) originAtomEuclidMeasure_compact_support)
      (originPosLpOp (p := p)) := by
  intro htr
  let u1 := testOneLp (p := p) originAtomEuclidMeasure_compact_support
  have hu1_0 : u1 0 = 1 :=
    ae_originAtomEuclidMeasure_zero (coeFn_testOneLp originAtomEuclidMeasure_compact_support)
  have hnu1_0 : (-u1) 0 = -1 := by
    have h := ae_originAtomEuclidMeasure_zero (Lp.coeFn_neg u1)
    rw [h, Pi.neg_apply, hu1_0]
  have hzero_0 : (0 : Lp ℝ p originAtomEuclidMeasure) 0 = 0 :=
    ae_originAtomEuclidMeasure_zero (Lp.coeFn_zero ℝ p originAtomEuclidMeasure)
  have heq := htr (-u1) 1 zero_le_one
  rw [one_smul, neg_add_cancel, one_smul] at heq
  have hae := Filter.EventuallyEq.trans
    (Filter.EventuallyEq.trans (coeFn_originPosLpOp 0).symm (Lp.ext_iff.mp heq))
    ((Lp.coeFn_add (originPosLpOp (-u1)) (originPosLpOp u1)).trans
      (Filter.EventuallyEq.add (coeFn_originPosLpOp (-u1)) (coeFn_originPosLpOp u1)))
  have h0 := ae_originAtomEuclidMeasure_zero hae
  simp only [↓reduceIte, hzero_0, max_self, Pi.add_apply, hnu1_0, hu1_0,
    max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_left zero_le_one] at h0
  norm_num at h0

/-- `originPosLpOp` fixes every element of `MemKorovkinTestSetLp`. -/
theorem originPosLpOp_eq_self_of_memKorovkinTestSetLp {p : ℝ≥0∞}
    {h : Lp ℝ p originAtomEuclidMeasure}
    (hh : MemKorovkinTestSetLp originAtomEuclidMeasure_compact_support h) :
    originPosLpOp h = h := by
  have hh0_nn : 0 ≤ h 0 := by
    rcases hh with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · have hv := ae_originAtomEuclidMeasure_zero
        (coeFn_testOneLp (p := p) originAtomEuclidMeasure_compact_support)
      linarith
    · have hv := ae_originAtomEuclidMeasure_zero
        (coeFn_testCoordProjLp (p := p) originAtomEuclidMeasure_compact_support k)
      simp at hv; linarith
    · have hv1 := ae_originAtomEuclidMeasure_zero
        (Lp.coeFn_neg (testCoordProjLp (p := p) originAtomEuclidMeasure_compact_support k))
      have hv2 := ae_originAtomEuclidMeasure_zero
        (coeFn_testCoordProjLp (p := p) originAtomEuclidMeasure_compact_support k)
      rw [hv1, Pi.neg_apply, hv2]; simp
    · have hv := ae_originAtomEuclidMeasure_zero
        (coeFn_testSumSqNormLp (p := p) originAtomEuclidMeasure_compact_support)
      simp at hv; linarith
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_originPosLpOp h] with x hx
  rw [hx]
  by_cases hx0 : x = 0
  · subst hx0; simp [max_eq_left hh0_nn]
  · simp [hx0]

/-- **Repaired counterexample to Theorem `\label{thmLp}` without translatability**:
for `1 ≤ p < ∞`, the uniformly bounded non-translatable sublinear monotone sequence
`fun _ : ℕ ↦ originPosLpOp` fixes every test function in `MemKorovkinTestSetLp`, yet fails to
converge to `-testOneLp` on `-testOneLp`. -/
theorem not_tendsto_originPosLpOp_neg_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ Tendsto (fun _ : ℕ ↦ originPosLpOp
        (-testOneLp (p := p) originAtomEuclidMeasure_compact_support))
      atTop (𝓝 (-testOneLp (p := p) originAtomEuclidMeasure_compact_support)) := by
  intro hlim
  let u1 := testOneLp (p := p) originAtomEuclidMeasure_compact_support
  have heq : originPosLpOp (-u1) = -u1 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hu1_0 : u1 0 = 1 :=
    ae_originAtomEuclidMeasure_zero (coeFn_testOneLp originAtomEuclidMeasure_compact_support)
  have hnu1_0 : (-u1) 0 = -1 := by
    have h := ae_originAtomEuclidMeasure_zero (Lp.coeFn_neg u1)
    rw [h, Pi.neg_apply, hu1_0]
  have h0 := ae_originAtomEuclidMeasure_zero
    ((coeFn_originPosLpOp (-u1)).symm.trans (Lp.ext_iff.mp heq))
  simp only [↓reduceIte, hnu1_0, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at h0
  norm_num at h0

end arxiv_2206_14102

end Papers
