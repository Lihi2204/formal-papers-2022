module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Bounds on Irrationality
   Measures and the Flint-Hills Series", arXiv:2208.13356 (v1),
   https://arxiv.org/abs/2208.13356. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2208_13356.Density

import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Convergence of Generalized Flint–Hills Series

This module formalizes the convergence and divergence theorems from Sections 2 and 3 of Alex
Meiburg, *Bounds on Irrationality Measures and the Flint–Hills Series* (`arXiv:2208.13356`), proved
under standard Lean axioms on top of `Papers.arxiv_2208_13356.Defs` and
`Papers.arxiv_2208_13356.Density`:

1. **Pointwise term bounds** (`flintHillsTerm_le_of_approxExponent`,
   `flintHillsTerm_le_of_approxExponent_le`):
   `A_{u,v}(q) ≤ (α * B₁) ^ (-v) * q ^ (-(u + v - v * b))` for `q ≥ 2`, `v > 0`, `r_α(q) ≤ b`.
2. **Partition bridges and partial sums** (`finite_setOf_le_approxExponent`,
   `subset_goodApproxDens_inv_of_Ico`, `summable_flintHillsTerm_on_approxExponent_Ico`,
   `tendsto_flintHillsPartialSum_of_summable`, `summable_flintHillsTerm_iff_tendsto_partialSum`):
   finiteness of `S₁`, slice summability, and equivalence of summability with partial-sum
   convergence.
3. **Necessary conditions for term and partial-sum convergence**
   (`irrationalityMeasure_le_of_tendsto_flintHillsTerm`,
   `le_irrationalityMeasure_of_not_tendsto_flintHillsTerm_zero`,
   `le_irrationalityMeasure_of_not_exists_tendsto_flintHillsTerm`,
   `irrationalityMeasure_le_of_tendsto_flintHillsPartialSum`,
   `irrationalityMeasure_le_of_summable_flintHillsTerm`, Theorems 2.6 and 2.7
   `[Alekseyev, Corollaries 3 and 4]`): convergence of `A_{u,v}` or `S_{u,v}` for `u, v > 0`
   forces `μ(α) ≤ 1 + u / v`.
4. **Background bound** (`summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev`,
   `tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt_alekseyev`, Theorem 2.8
   `[Alekseyev, Theorem 5]`): convergence for `v > 0` and `μ(α) < 1 + (u - 1) / v` (where `u > 1`
   follows from `μ(α) ≥ 2`).
5. **Weaker criterion** (`weak_partition_solvable_iff`, `summable_flintHillsTerm_weak`,
   `tendsto_flintHillsPartialSum_weak`, Fact 2.10 `\label{thm:weak}`, and classical weak
   corollary `flintHills_summable_of_irrationalityMeasure_lt_weak` for `μ(π) < (3 + √3) / 2`):
   convergence for `v ≥ 1` and `μ(α) < (√((u + 3)(u - 1)) + u - 1) / (2v) + 1`.
6. **Main theorem and witnesses** (`summable_flintHillsTerm_of_irrationalityMeasure_lt`,
   `tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt`, Theorem 2.9 `\label{thm:main}`,
   `flintHills_summable_of_irrationalityMeasure_lt`, and unconditional golden-ratio witnesses for
   Theorems 2.6, 2.8, 2.9, and Fact 2.10).
-/

public section

namespace Papers.arxiv_2208_13356

open Filter Set
open scoped ENNReal Topology

/-! ### Helper lemmas for rational denominators and set unions -/

private theorem rat_den_div_nat_le (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ((p : ℚ) / (q : ℚ)).den ≤ q := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hmulQ : r * (q : ℚ) = (p : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')
  have hmulZ : r.num * (q : ℤ) = p * (r.den : ℤ) := by
    have h1 : ((r.num * (q : ℤ) : ℤ) : ℚ) = ((p * (r.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc (r.num : ℚ) * (q : ℚ)
          = (r * (r.den : ℚ)) * (q : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (r * (q : ℚ)) * (r.den : ℚ) := by ring
        _ = (p : ℚ) * (r.den : ℚ) := by rw [hmulQ]
    exact Int.cast_injective h1
  have habs_eq : r.num.natAbs * q = r.den * p.natAbs := by
    have h1 := congrArg Int.natAbs hmulZ
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    linarith
  have hdvd : r.den ∣ q := r.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, habs_eq⟩
  exact Nat.le_of_dvd hq hdvd

private theorem IsSineLike.nonneg_nat {P : ℝ → ℝ} {α B₁ B₂ : ℝ} (hP : IsSineLike P α B₁ B₂)
    (hα : Irrational α) (n : ℕ) :
    0 ≤ P (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨hα_pos, _, _, _, hsand⟩ := isSineLike_iff.mp hP
    have h0 : |(0 : ℝ)| ≤ α / 2 := by rw [abs_zero]; positivity
    have h1 := (hsand 0 h0).1
    simp only [abs_zero, mul_zero] at h1
    simpa using h1
  · exact (hP.pos_nat hα (Nat.one_le_iff_ne_zero.mpr hn)).le

private theorem summable_union_of_nonneg {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n)
    {S T : Set ℕ} (hS : Summable (fun q : S ↦ f q)) (hT : Summable (fun q : T ↦ f q)) :
    Summable (fun q : (S ∪ T : Set ℕ) ↦ f q) := by
  classical
  have hS' : Summable (f ∘ Subtype.val : S → ℝ) := hS
  have hT' : Summable (f ∘ Subtype.val : T → ℝ) := hT
  rw [summable_subtype_iff_indicator] at hS' hT'
  change Summable (f ∘ Subtype.val : (S ∪ T : Set ℕ) → ℝ)
  rw [summable_subtype_iff_indicator]
  refine Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun k _ ↦ hf k) n)
    (fun n ↦ ?_) (hS'.add hT')
  simp only [Set.indicator_apply, Set.mem_union]
  split_ifs with h1 h2 h3 <;> first | tauto | linarith [hf n]

private theorem summable_biUnion_finset_of_nonneg {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n)
    (I : Finset ℕ) (T : ℕ → Set ℕ) (hT : ∀ i ∈ I, Summable (fun q : T i ↦ f q)) :
    Summable (fun q : (⋃ i ∈ I, T i : Set ℕ) ↦ f q) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ℕ), T i) = (∅ : Set ℕ) := by simp
    rw [hempty]
    exact Summable.of_finite
  | @insert a I ha ih =>
    have hunion : (⋃ i ∈ insert a I, T i) = T a ∪ (⋃ i ∈ I, T i) := by
      ext x
      simp
    rw [hunion]
    exact summable_union_of_nonneg hf (hT a (Finset.mem_insert_self a I))
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-! ### Pointwise term bounds in terms of approximation exponents -/

/-- Pointwise upper bound `A_{u,v}(q) ≤ (α * B₁) ^ (-v) * q ^ (-(u + v - v * r_α(q)))` for
`q ≥ 2` and `v > 0` (equations (2)–(6) of `arXiv:2208.13356`). -/
theorem flintHillsTerm_le_of_approxExponent {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v) {q : ℕ} (hq : 2 ≤ q) :
    flintHillsTerm P u v q ≤
      (α * B₁) ^ (-v) * (q : ℝ) ^ (-(u + v - v * approxExponent α q)) := by
  obtain ⟨hα_pos, hB₁, _, _, _⟩ := isSineLike_iff.mp hP
  have hq_ne : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow := (hP.bound_approxExponent hα hq).1
  have hlow_pos : 0 < B₁ * α * (q : ℝ) ^ (1 - approxExponent α q) := by positivity
  have hrpow_le : (P (q : ℝ)) ^ (-v) ≤
      (B₁ * α * (q : ℝ) ^ (1 - approxExponent α q)) ^ (-v) :=
    Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)
  have hrpow_split : (B₁ * α * (q : ℝ) ^ (1 - approxExponent α q)) ^ (-v) =
      (α * B₁) ^ (-v) * (q : ℝ) ^ ((1 - approxExponent α q) * (-v)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, mul_comm B₁ α]
  rw [flintHillsTerm_of_ne_zero P u v hq_ne]
  calc (q : ℝ) ^ (-u) * (P (q : ℝ)) ^ (-v)
      ≤ (q : ℝ) ^ (-u) * ((α * B₁) ^ (-v) * (q : ℝ) ^ ((1 - approxExponent α q) * (-v))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hq_pos.le _)
        rwa [hrpow_split] at hrpow_le
    _ = (α * B₁) ^ (-v) * ((q : ℝ) ^ (-u) * (q : ℝ) ^ ((1 - approxExponent α q) * (-v))) := by
        ring
    _ = (α * B₁) ^ (-v) * (q : ℝ) ^ (-u + (1 - approxExponent α q) * (-v)) := by
        rw [← Real.rpow_add hq_pos]
    _ = (α * B₁) ^ (-v) * (q : ℝ) ^ (-(u + v - v * approxExponent α q)) := by
        congr 2
        ring

/-- Monotone upper bound `A_{u,v}(q) ≤ (α * B₁) ^ (-v) * q ^ (-(u + v - v * b))` whenever
`approxExponent α q ≤ b` and `v > 0`. -/
theorem flintHillsTerm_le_of_approxExponent_le {P : ℝ → ℝ} {α B₁ B₂ u v b : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v) {q : ℕ} (hq : 2 ≤ q)
    (hb : approxExponent α q ≤ b) :
    flintHillsTerm P u v q ≤ (α * B₁) ^ (-v) * (q : ℝ) ^ (-(u + v - v * b)) := by
  obtain ⟨hα_pos, hB₁, _, _, _⟩ := isSineLike_iff.mp hP
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hexp : -(u + v - v * approxExponent α q) ≤ -(u + v - v * b) := by nlinarith
  calc flintHillsTerm P u v q
      ≤ (α * B₁) ^ (-v) * (q : ℝ) ^ (-(u + v - v * approxExponent α q)) :=
        flintHillsTerm_le_of_approxExponent hP hα hv hq
    _ ≤ (α * B₁) ^ (-v) * (q : ℝ) ^ (-(u + v - v * b)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp)
          (Real.rpow_nonneg (by positivity) _)

private theorem summable_flintHillsTerm_of_approxExponent_lt {P : ℝ → ℝ} {α B₁ B₂ u v a : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v)
    (hγ : 1 < u + v - v * a) :
    Summable (fun q : {q : ℕ | 2 ≤ q ∧ approxExponent α q < a} ↦ flintHillsTerm P u v q) := by
  obtain ⟨hα_pos, hB₁, _, _, _⟩ := isSineLike_iff.mp hP
  set p : ℝ := u + v - v * a
  have hbase : Summable (fun n : ℕ ↦ (α * B₁) ^ (-v) * (n : ℝ) ^ (-p)) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hγ
    have h2 : ∀ n : ℕ, (n : ℝ) ^ (-p) = ((n : ℝ) ^ p)⁻¹ :=
      fun n ↦ Real.rpow_neg (Nat.cast_nonneg n) p
    simp_rw [h2]
    exact h1.mul_left _
  refine Summable.of_nonneg_of_le
    (fun q ↦ flintHillsTerm_nonneg (hP.nonneg_nat hα) u v q)
    (fun q ↦ ?_) (hbase.subtype (· ∈ {q : ℕ | 2 ≤ q ∧ approxExponent α q < a}))
  have hq := q.2
  rw [mem_ofPred_eq] at hq
  exact flintHillsTerm_le_of_approxExponent_le hP hα hv hq.1 hq.2.le

private theorem exists_eps2_for_slice {μ u v ε₁ b : ℝ} (hμ1 : 0 < μ - 1) (hε₁ : 0 < ε₁)
    (hε₁_lt : ε₁ < μ - 1) (hgap : ε₁ / (μ - 1) < u + v - v * b) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ < 1 ∧ 1 + ε₁ / (1 - ε₂) < μ ∧ 1 - ε₂ < u + v - v * b := by
  set eps2Lo : ℝ := max 0 (1 - (u + v - v * b))
  set eps2Hi : ℝ := 1 - ε₁ / (μ - 1)
  have heps2_gap : eps2Lo < eps2Hi := by
    refine max_lt ?_ ?_
    · dsimp only [eps2Hi]
      have : ε₁ / (μ - 1) < 1 := (div_lt_one hμ1).mpr hε₁_lt
      linarith
    · dsimp only [eps2Hi]; linarith
  have heps2Hi_lt : eps2Hi < 1 := by
    dsimp only [eps2Hi]; have : 0 < ε₁ / (μ - 1) := div_pos hε₁ hμ1; linarith
  have h1m : 0 < 1 - (eps2Lo + eps2Hi) / 2 := by linarith
  refine ⟨(eps2Lo + eps2Hi) / 2, ?_, by linarith, ?_, ?_⟩
  · have : 0 ≤ eps2Lo := le_max_left _ _; linarith
  · have hε₂_lt_hi : (eps2Lo + eps2Hi) / 2 < eps2Hi := by linarith
    have hdiv_lt : ε₁ / (μ - 1) < 1 - (eps2Lo + eps2Hi) / 2 := by
      dsimp only [eps2Hi] at hε₂_lt_hi; linarith
    have hmul : ε₁ < (1 - (eps2Lo + eps2Hi) / 2) * (μ - 1) := (div_lt_iff₀ hμ1).mp hdiv_lt
    have hdiv2 : ε₁ / (1 - (eps2Lo + eps2Hi) / 2) < μ - 1 := (div_lt_iff₀ h1m).mpr (by linarith)
    linarith
  · have hlo_lt : eps2Lo < (eps2Lo + eps2Hi) / 2 := by linarith
    have h1 : 1 - (u + v - v * b) < (eps2Lo + eps2Hi) / 2 :=
      lt_of_le_of_lt (le_max_right _ _) hlo_lt
    linarith

/-! ### Bridges between approximation exponents and `goodApproxDens (1 / α)` -/

/-- For irrational `α > 0` with `μ(α) < ∞` and any `y > 0`, only finitely many denominators
`q ≥ 2` satisfy `r_α(q) ≥ μ(α) + y` (finiteness of `S₁` in `arXiv:2208.13356`). -/
theorem finite_setOf_le_approxExponent {α y : ℝ} (hα : Irrational α) (hα_pos : 0 < α)
    (hfin : irrationalityMeasure α ≠ ⊤) (hy : 0 < y) :
    {q : ℕ | 2 ≤ q ∧ (irrationalityMeasure α).toReal + y ≤ approxExponent α q}.Finite := by
  classical
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ2 : 2 ≤ μ := ENNReal.toReal_mono hfin (two_le_irrationalityMeasure hα)
  set s : ℝ := μ + y / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_gt : irrationalityMeasure (1 / α) < ENNReal.ofReal s := by
    rw [one_div, irrationalityMeasure_inv, ← ENNReal.ofReal_toReal hfin]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
    change μ < s
    dsimp only [s]; linarith
  set R : Set ℚ := {r : ℚ | |1 / α - (r : ℝ)| < (r.den : ℝ) ^ (-s)}
  have hR_fin : R.Finite := finite_rat_of_gt_irrationalityMeasure hs_gt
  set S : Set ℕ := {q : ℕ | 2 ≤ q ∧ μ + y ≤ approxExponent α q}
  let φ : ℕ → ℚ := fun q ↦ (round ((q : ℝ) / α) : ℚ) / (q : ℚ)
  have hfibers : ∀ r : ℚ, (S ∩ φ ⁻¹' {r}).Finite := by
    intro r
    by_cases hr_eq : (r : ℝ) = 1 / α
    · exfalso
      have hr_ne : r ≠ 0 := by
        intro hr0
        rw [hr0, Rat.cast_zero] at hr_eq
        exact one_div_ne_zero hα_pos.ne' hr_eq.symm
      have hα_rat : ((r⁻¹ : ℚ) : ℝ) = α := by
        push_cast
        rw [hr_eq, one_div, inv_inv]
      exact hα.ne_rat r⁻¹ hα_rat.symm
    · set B : ℕ := ⌈(1 / 2 : ℝ) / |1 / α - (r : ℝ)|⌉₊
      refine (Set.finite_Iic B).subset fun q hq ↦ ?_
      rcases hq with ⟨hqS, hφ⟩
      rw [mem_ofPred_eq] at hqS
      rw [mem_preimage, mem_singleton_iff] at hφ
      rw [mem_Iic]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hround_eq : (round ((q : ℝ) / α) : ℝ) = (r : ℝ) * (q : ℝ) := by
        have h1 : ((φ q : ℚ) : ℝ) = (r : ℝ) := congrArg (fun t : ℚ ↦ (t : ℝ)) hφ
        dsimp only [φ] at h1
        push_cast at h1
        exact (div_eq_iff hq_pos.ne').mp h1
      have hhalf : |(q : ℝ) / α - (round ((q : ℝ) / α) : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have habs_mul : |(q : ℝ) / α - (round ((q : ℝ) / α) : ℝ)| =
          (q : ℝ) * |1 / α - (r : ℝ)| := by
        rw [hround_eq]
        have h2 : (q : ℝ) / α - (r : ℝ) * (q : ℝ) = (q : ℝ) * (1 / α - (r : ℝ)) := by ring
        rw [h2, abs_mul, abs_of_pos hq_pos]
      have habs_pos : 0 < |1 / α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hr_eq))
      have hq_le : (q : ℝ) ≤ (1 / 2 : ℝ) / |1 / α - (r : ℝ)| := by
        rw [le_div_iff₀ habs_pos]
        linarith
      rw [← Nat.ceil_natCast (R := ℝ) q]
      exact Nat.ceil_mono hq_le
  have hsub : S ⊆ ⋃ r ∈ R, (S ∩ φ ⁻¹' {r}) := by
    intro q hq
    rw [mem_ofPred_eq] at hq
    obtain ⟨hq2, hlexp⟩ := hq
    refine mem_iUnion₂.mpr ⟨φ q, ?_, ⟨hq2, hlexp⟩, rfl⟩
    rw [mem_ofPred_eq]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hφ_cast : ((φ q : ℚ) : ℝ) = (round ((q : ℝ) / α) : ℝ) / (q : ℝ) := by
      dsimp only [φ]; push_cast; rfl
    rw [hφ_cast, ← rpow_neg_approxExponent hα hα_pos hq2]
    have hden_le : (φ q).den ≤ q := rat_den_div_nat_le _ (by omega)
    calc (q : ℝ) ^ (-approxExponent α q)
        < (q : ℝ) ^ (-s) :=
          Real.rpow_lt_rpow_of_exponent_lt hq1 (by dsimp only [s]; linarith)
      _ ≤ ((φ q).den : ℝ) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (φ q).pos)
            (by exact_mod_cast hden_le) (by linarith)
  exact (hR_fin.biUnion fun r _ ↦ hfibers r).subset hsub

/-- Denominators `q ≥ 2` with `q > α / 2` whose approximation exponent lies in `(μ(α) - ε₁, b)`
belong to `goodApproxDens (1 / α) ε₁`. -/
theorem subset_goodApproxDens_inv_of_Ico {α ε₁ b : ℝ} (hα : Irrational α) (hα_pos : 0 < α)
    (hfin : irrationalityMeasure α ≠ ⊤) :
    {q : ℕ | 2 ≤ q ∧ α / 2 < (q : ℝ) ∧
      (irrationalityMeasure α).toReal - ε₁ < approxExponent α q ∧ approxExponent α q < b} ⊆
      goodApproxDens (1 / α) ε₁ := by
  intro q hq
  rw [mem_ofPred_eq] at hq
  obtain ⟨hq2, hq_gt_half, hlo, _⟩ := hq
  rw [mem_goodApproxDens_iff]
  have hfin_inv : irrationalityMeasure (1 / α) ≠ ⊤ := by
    rwa [one_div, irrationalityMeasure_inv]
  refine ⟨hfin_inv, by omega, round ((q : ℝ) / α), ?_,
    abs_inv_sub_round_div_pos hα hα_pos (by omega), ?_⟩
  · have hdiv_gt : (1 / 2 : ℝ) < (q : ℝ) / α := by
      rw [div_lt_div_iff₀ (by norm_num) hα_pos]
      linarith
    have hround_abs : (q : ℝ) / α - (round ((q : ℝ) / α) : ℝ) ≤ 1 / 2 :=
      (abs_le.mp (abs_sub_round ((q : ℝ) / α))).2
    have hround_pos : (0 : ℝ) < (round ((q : ℝ) / α) : ℝ) := by linarith
    exact Int.cast_pos.mp hround_pos
  · have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    rw [← rpow_neg_approxExponent hα hα_pos hq2]
    simp only [one_div, irrationalityMeasure_inv]
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)

/-- Summability of `flintHillsTerm P u v` restricted to any slice `a ≤ approxExponent α q < b`
compatible with Theorem 2.5 (`summable_rpow_neg_of_subset_goodApproxDens`). -/
theorem summable_flintHillsTerm_on_approxExponent_Ico {P : ℝ → ℝ} {α B₁ B₂ u v ε₁ ε₂ a b : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v)
    (hfin : irrationalityMeasure α ≠ ⊤) (hε₁ : 0 < ε₁) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ < 1)
    (hμ : 1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal)
    (ha : (irrationalityMeasure α).toReal - ε₁ ≤ a)
    (hγ : 1 - ε₂ < u + v - v * b) :
    Summable (fun q : {q : ℕ | 2 ≤ q ∧ a ≤ approxExponent α q ∧ approxExponent α q < b} ↦
      flintHillsTerm P u v q) := by
  obtain ⟨hα_pos, hB₁, _, _, _⟩ := isSineLike_iff.mp hP
  set μ : ℝ := (irrationalityMeasure α).toReal
  have h1m : 0 < 1 - ε₂ := sub_pos.mpr hε₂1
  set gap : ℝ := μ - (1 + ε₁ / (1 - ε₂))
  have hgap : 0 < gap := sub_pos.mpr hμ
  set ε₁' : ℝ := ε₁ + gap * (1 - ε₂) / 2
  have hε₁' : 0 < ε₁' := by dsimp only [ε₁']; positivity
  have hε₁_lt : ε₁ < ε₁' := by dsimp only [ε₁']; linarith [mul_pos hgap h1m]
  have hμ' : 1 + ε₁' / (1 - ε₂) < μ := by
    have h1 : ε₁' / (1 - ε₂) = ε₁ / (1 - ε₂) + gap / 2 := by
      dsimp only [ε₁']; field_simp [h1m.ne']
    dsimp only [gap] at h1
    linarith
  set T : Set ℕ := {q : ℕ | 2 ≤ q ∧ a ≤ approxExponent α q ∧ approxExponent α q < b}
  set T_small : Set ℕ := T ∩ {q : ℕ | (q : ℝ) ≤ α / 2}
  set T_large : Set ℕ := T ∩ {q : ℕ | α / 2 < (q : ℝ)}
  have hT_eq : T = T_small ∪ T_large := by
    ext q
    simp only [T_small, T_large, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hq
      rcases le_or_gt (q : ℝ) (α / 2) with hle | hgt
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, hgt⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hT_small_fin : T_small.Finite := by
    refine (Set.finite_Iic ⌈α / 2⌉₊).subset fun q hq ↦ ?_
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq] at hq
    rw [← Nat.ceil_natCast (R := ℝ) q]
    exact Nat.ceil_mono hq.2
  have hsum_small : Summable (fun q : T_small ↦ flintHillsTerm P u v q) := by
    have : Finite T_small := hT_small_fin.to_subtype
    exact Summable.of_finite
  have hT_large_sub : T_large ⊆ goodApproxDens (1 / α) ε₁' := by
    refine (subset_goodApproxDens_inv_of_Ico (b := b) hα hα_pos hfin).trans' fun q hq ↦ ?_
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq] at hq
    rw [mem_ofPred_eq]
    refine ⟨hq.1.1, hq.2, ?_, hq.1.2.2⟩
    have h1 : μ - ε₁' < μ - ε₁ := by linarith
    exact h1.trans_le (ha.trans hq.1.2.1)
  have hfin_inv : irrationalityMeasure (1 / α) ≠ ⊤ := by
    rwa [one_div, irrationalityMeasure_inv]
  have hμ_inv : 1 + ε₁' / (1 - ε₂) < (irrationalityMeasure (1 / α)).toReal := by
    rwa [one_div, irrationalityMeasure_inv]
  have hbase : Summable (fun q : T_large ↦ ((q : ℕ) : ℝ) ^ (-(u + v - v * b))) :=
    summable_rpow_neg_of_subset_goodApproxDens (one_div_pos.mpr hα_pos) hε₁' hε₂0 hε₂1
      hfin_inv hμ_inv hT_large_sub hγ
  have hsum_large : Summable (fun q : T_large ↦ flintHillsTerm P u v q) := by
    refine Summable.of_nonneg_of_le
      (fun q ↦ flintHillsTerm_nonneg (hP.nonneg_nat hα) u v q)
      (fun q ↦ ?_) (hbase.mul_left ((α * B₁) ^ (-v)))
    have hq := q.2
    rw [mem_inter_iff, mem_ofPred_eq] at hq
    exact flintHillsTerm_le_of_approxExponent_le hP hα hv hq.1.1 hq.1.2.2.le
  rw [hT_eq]
  exact summable_union_of_nonneg (flintHillsTerm_nonneg (hP.nonneg_nat hα) u v)
    hsum_small hsum_large

private theorem toReal_lt_of_irrationalityMeasure_lt {α B : ℝ}
    (hμ : irrationalityMeasure α < ENNReal.ofReal B) :
    (irrationalityMeasure α).toReal < B := by
  have hfin : irrationalityMeasure α ≠ ⊤ := ne_top_of_lt hμ
  have hpos : 0 < B := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by positivity) hμ)
  rw [← ENNReal.ofReal_toReal hfin] at hμ
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hμ

private theorem summable_flintHillsTerm_of_decomp {P : ℝ → ℝ} {α B₁ B₂ u v y a₀ : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hfin : irrationalityMeasure α ≠ ⊤)
    (hy : 0 < y)
    (hmid : Summable (fun q : {q : ℕ | 2 ≤ q ∧ a₀ ≤ approxExponent α q ∧
      approxExponent α q < (irrationalityMeasure α).toReal + y} ↦ flintHillsTerm P u v q))
    (hlow : Summable (fun q : {q : ℕ | 2 ≤ q ∧ approxExponent α q < a₀} ↦
      flintHillsTerm P u v q)) :
    Summable (flintHillsTerm P u v) := by
  obtain ⟨hα_pos, _, _, _, _⟩ := isSineLike_iff.mp hP
  set ak : ℝ := (irrationalityMeasure α).toReal + y
  set S₀ : Set ℕ := {q : ℕ | q < 2}
  set S₁ : Set ℕ := {q : ℕ | 2 ≤ q ∧ ak ≤ approxExponent α q}
  set S₂ : Set ℕ := {q : ℕ | 2 ≤ q ∧ a₀ ≤ approxExponent α q ∧ approxExponent α q < ak}
  set S₃ : Set ℕ := {q : ℕ | 2 ≤ q ∧ approxExponent α q < a₀}
  have hsum₀ : Summable (fun q : S₀ ↦ flintHillsTerm P u v q) := by
    have : Finite S₀ := (Set.finite_Iio 2).to_subtype
    exact Summable.of_finite
  have hsum₁ : Summable (fun q : S₁ ↦ flintHillsTerm P u v q) := by
    have : Finite S₁ := (finite_setOf_le_approxExponent hα hα_pos hfin hy).to_subtype
    exact Summable.of_finite
  have huniv : (Set.univ : Set ℕ) = S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) := by
    ext q
    simp only [S₀, S₁, S₂, S₃, mem_univ, mem_union, mem_ofPred_eq, true_iff]
    by_cases hq2 : q < 2
    · exact Or.inl hq2
    · rcases le_or_gt ak (approxExponent α q) with h1 | h1
      · exact Or.inr (Or.inl ⟨by omega, h1⟩)
      · rcases le_or_gt a₀ (approxExponent α q) with h2 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))
  have hnonneg := flintHillsTerm_nonneg (hP.nonneg_nat hα) u v
  have hall := summable_union_of_nonneg hnonneg hsum₀
    (summable_union_of_nonneg hnonneg hsum₁ (summable_union_of_nonneg hnonneg hmid hlow))
  rw [← huniv] at hall
  exact (summable_subtype_iff_indicator).mp hall |>.congr fun n ↦ by simp

/-- Whenever the generalized Flint–Hills series `∑ A_{u,v}(n)` converges, its partial sums
`flintHillsPartialSum P u v N` converge as `N → ∞`. -/
theorem tendsto_flintHillsPartialSum_of_summable {P : ℝ → ℝ} {u v : ℝ}
    (hsum : Summable (flintHillsTerm P u v)) :
    ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) := by
  refine ⟨∑' n : ℕ, flintHillsTerm P u v n, ?_⟩
  have heq : flintHillsPartialSum P u v =
      fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), flintHillsTerm P u v i := by
    ext N
    rw [flintHillsPartialSum_def,
      show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by ext i; simp; omega,
      Finset.sum_insert (by simp), flintHillsTerm_zero, zero_add]
  rw [heq]
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- For a sine-like function `P` with irrational period `α`, summability of `flintHillsTerm P u v`
is equivalent to convergence of its partial sums `flintHillsPartialSum P u v N` as `N → ∞`. -/
theorem summable_flintHillsTerm_iff_tendsto_partialSum {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) :
    Summable (flintHillsTerm P u v) ↔
      ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) := by
  refine ⟨tendsto_flintHillsPartialSum_of_summable, ?_⟩
  rintro ⟨S, hS⟩
  have hnonneg := flintHillsTerm_nonneg (hP.nonneg_nat hα) u v
  have hmono : Monotone (flintHillsPartialSum P u v) := by
    intro m n hmn
    rw [flintHillsPartialSum_def, flintHillsPartialSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun i _ _ ↦ hnonneg i
  have hle_S : ∀ m : ℕ, flintHillsPartialSum P u v m ≤ S := fun m ↦
    ge_of_tendsto hS (eventually_atTop.mpr ⟨m, fun k hk ↦ hmono hk⟩)
  have hS_nonneg : 0 ≤ S := by
    have h0 : flintHillsPartialSum P u v 0 = 0 := by simp [flintHillsPartialSum_def]
    linarith [hle_S 0]
  refine summable_of_sum_range_le (c := S) hnonneg fun n ↦ ?_
  rcases n with _ | m
  · simpa using hS_nonneg
  · rw [show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) by ext i; simp; omega,
      Finset.sum_insert (by simp), flintHillsTerm_zero, zero_add, ← flintHillsPartialSum_def]
    exact hle_S m

/-! ### Theorems 2.6 and 2.7 (Alekseyev, Corollaries 3 and 4) -/

/-- **Theorem 2.6 (`[Alekseyev, Corollary 3]`, convergence direction)**: for `u, v > 0` and a
sine-like function `P` with irrational period `α`, if `flintHillsTerm P u v n → L` as `n → ∞`,
then `μ(α) ≤ 1 + u / v`. -/
theorem irrationalityMeasure_le_of_tendsto_flintHillsTerm {P : ℝ → ℝ}
    {α B₁ B₂ u v L : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α)
    (hu : 0 < u) (hv : 0 < v)
    (ht : Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 L)) :
    irrationalityMeasure α ≤ ENNReal.ofReal (1 + u / v) := by
  obtain ⟨hα_pos, _, hB₂, hper, hsand⟩ := isSineLike_iff.mp hP
  by_contra hgt
  push Not at hgt
  obtain ⟨s, _, hs1, hs2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hgt
  have hs_pos : 0 < s :=
    ENNReal.ofReal_pos.mp (lt_trans (ENNReal.ofReal_pos.mpr (by positivity)) hs1)
  have hs_gt : 1 + u / v < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hs1
  have hs_gt1 : 1 < s := by have : 0 < u / v := div_pos hu hv; linarith
  have hs2_inv : ENNReal.ofReal s < irrationalityMeasure (1 / α) := by
    rwa [one_div, irrationalityMeasure_inv]
  have hS_inf : {r : ℚ | |1 / α - (r : ℝ)| < (r.den : ℝ) ^ (-s)}.Infinite :=
    infinite_rat_of_lt_irrationalityMeasure hs2_inv
  set δ : ℝ := v * (s - (1 + u / v))
  have hδ : 0 < δ := mul_pos hv (sub_pos.mpr hs_gt)
  set M : ℝ := max 1 (L + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfreq : Filter.Frequently (fun q : ℕ ↦ L + 1 < flintHillsTerm P u v q) Filter.atTop := by
    rw [Filter.frequently_atTop]
    intro N₀
    set N : ℕ := max N₀ (max ⌈(2 : ℝ) ^ (1 / (s - 1))⌉₊ (⌊(M * (α * B₂) ^ v) ^ (1 / δ)⌋₊ + 1))
    obtain ⟨r, hr_approx, hN_le⟩ := TauCeti.exists_le_den_of_infinite hS_inf N
    set q : ℕ := r.den
    set p : ℤ := r.num
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr r.pos
    have hq_rpow_half : (q : ℝ) ^ (1 - s) ≤ 1 / 2 := by
      have hs1_pos : 0 < s - 1 := sub_pos.mpr hs_gt1
      have hge : (2 : ℝ) ^ (1 / (s - 1)) ≤ (q : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN_le)
      have h1 := Real.rpow_le_rpow (by positivity) hge hs1_pos.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs1_pos.ne', Real.rpow_one] at h1
      rw [show (1 - s : ℝ) = -(s - 1) by ring, Real.rpow_neg hq_pos.le]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hM_lt : M < (α * B₂) ^ (-v) * (q : ℝ) ^ δ := by
      have hge : (⌊(M * (α * B₂) ^ v) ^ (1 / δ)⌋₊ + 1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le
      have hgt_pow : (M * (α * B₂) ^ v) ^ (1 / δ) < (q : ℝ) := by
        linarith [Nat.lt_floor_add_one ((M * (α * B₂) ^ v) ^ (1 / δ))]
      have h1 := Real.rpow_lt_rpow (by positivity) hgt_pow hδ
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
      have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos (mul_pos hα_pos hB₂) (-v))
      have hcancel : (α * B₂) ^ (-v) * (M * (α * B₂) ^ v) = M := by
        rw [mul_left_comm, ← Real.rpow_add (mul_pos hα_pos hB₂), neg_add_cancel, Real.rpow_zero,
          mul_one]
      rwa [hcancel] at h2
    have hdist_lt : |(q : ℝ) - α * (p : ℝ)| < α * (q : ℝ) ^ (1 - s) := by
      have h1 : (q : ℝ) - α * (p : ℝ) = α * (q : ℝ) * (1 / α - (p : ℝ) / (q : ℝ)) := by
        field_simp [hα_pos.ne', hq_pos.ne']
      rw [h1, abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hq_pos, ← Rat.cast_def]
      calc α * (q : ℝ) * |1 / α - (r : ℝ)|
          < α * (q : ℝ) * (q : ℝ) ^ (-s) :=
            mul_lt_mul_of_pos_left hr_approx (mul_pos hα_pos hq_pos)
        _ = α * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-s)) := by rw [Real.rpow_one]; ring
        _ = α * (q : ℝ) ^ (1 - s) := by rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
    have habs_le_half : |(q : ℝ) - α * (p : ℝ)| ≤ α / 2 := by
      have := mul_le_mul_of_nonneg_left hq_rpow_half hα_pos.le; linarith
    have hP_lt : P (q : ℝ) < (α * B₂) * (q : ℝ) ^ (1 - s) := by
      have hshift : P (q : ℝ) = P ((q : ℝ) - α * (p : ℝ)) := by
        have h1 := hper ((q : ℝ) - α * (p : ℝ)) p
        rwa [show (q : ℝ) - α * (p : ℝ) + (p : ℝ) * α = (q : ℝ) by ring] at h1
      rw [hshift]
      calc P ((q : ℝ) - α * (p : ℝ))
          ≤ B₂ * |(q : ℝ) - α * (p : ℝ)| := (hsand _ habs_le_half).2
        _ < B₂ * (α * (q : ℝ) ^ (1 - s)) := mul_lt_mul_of_pos_left hdist_lt hB₂
        _ = (α * B₂) * (q : ℝ) ^ (1 - s) := by ring
    have hrpow_gt : ((α * B₂) * (q : ℝ) ^ (1 - s)) ^ (-v) < (P (q : ℝ)) ^ (-v) :=
      Real.rpow_lt_rpow_of_neg (hP.pos_nat hα r.pos) hP_lt (neg_lt_zero.mpr hv)
    have hterm_gt : (α * B₂) ^ (-v) * (q : ℝ) ^ δ < flintHillsTerm P u v q := by
      rw [flintHillsTerm_of_ne_zero P u v r.pos.ne']
      have hsplit : ((α * B₂) * (q : ℝ) ^ (1 - s)) ^ (-v) =
          (α * B₂) ^ (-v) * (q : ℝ) ^ ((1 - s) * (-v)) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
      have hexp : -u + (1 - s) * (-v) = δ := by dsimp only [δ]; field_simp [hv.ne']; ring
      calc (α * B₂) ^ (-v) * (q : ℝ) ^ δ
          = (α * B₂) ^ (-v) * (q : ℝ) ^ (-u + (1 - s) * (-v)) := by rw [hexp]
        _ = (q : ℝ) ^ (-u) * ((α * B₂) * (q : ℝ) ^ (1 - s)) ^ (-v) := by
            rw [Real.rpow_add hq_pos, hsplit]; ring
        _ < (q : ℝ) ^ (-u) * (P (q : ℝ)) ^ (-v) :=
            mul_lt_mul_of_pos_left hrpow_gt (Real.rpow_pos_of_pos hq_pos _)
    exact ⟨q, (le_max_left _ _).trans hN_le,
      lt_of_le_of_lt (le_max_right 1 (L + 1)) (hM_lt.trans hterm_gt)⟩
  obtain ⟨q, hq1, hq2⟩ :=
    (hfreq.and_eventually (ht.eventually (eventually_lt_nhds (by linarith : L < L + 1)))).exists
  linarith

/-- **Theorem 2.6 (`[Alekseyev, Corollary 3]`, non-vanishing divergence direction)**: if
`flintHillsTerm P u v n` does not tend to `0` as `n → ∞`, then `μ(α) ≥ 1 + u / v`. -/
theorem le_irrationalityMeasure_of_not_tendsto_flintHillsTerm_zero {P : ℝ → ℝ}
    {α B₁ B₂ u v : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α)
    (hu : 0 < u) (hv : 0 < v)
    (hnt : ¬Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 0)) :
    ENNReal.ofReal (1 + u / v) ≤ irrationalityMeasure α := by
  classical
  by_contra hlt
  push Not at hlt
  apply hnt
  obtain ⟨hα_pos, hB₁, _, _, _⟩ := isSineLike_iff.mp hP
  have hfin : irrationalityMeasure α ≠ ⊤ := ne_top_of_lt hlt
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ_lt : μ < 1 + u / v := toReal_lt_of_irrationalityMeasure_lt hlt
  set s : ℝ := (μ + (1 + u / v)) / 2
  have hs_pos : 0 < s := by
    have : 0 < u / v := div_pos hu hv
    dsimp only [s]; linarith [ENNReal.toReal_nonneg (a := irrationalityMeasure α)]
  have hs_gt : irrationalityMeasure (1 / α) < ENNReal.ofReal s := by
    rw [one_div, irrationalityMeasure_inv, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp only [s]; linarith)
  have hF_fin : {r : ℚ | |1 / α - (r : ℝ)| < (r.den : ℝ) ^ (-s)}.Finite :=
    finite_rat_of_gt_irrationalityMeasure hs_gt
  set boundRat : ℚ → ℕ := fun r ↦ ⌈|1 / α - (r : ℝ)|⁻¹ ^ (1 / s)⌉₊
  set N₀ : ℕ := max 2 (hF_fin.toFinset.sup boundRat)
  have hexp_le : ∀ q : ℕ, N₀ < q → approxExponent α q ≤ s := by
    intro q hq_gt
    have hq2 : 2 ≤ q := le_trans (le_max_left 2 _) hq_gt.le
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    set r : ℚ := (round ((q : ℝ) / α) : ℚ) / (q : ℚ)
    have hlow : (q : ℝ) ^ (-s) ≤ |1 / α - (r : ℝ)| := by
      by_cases hrF : |1 / α - (r : ℝ)| < (r.den : ℝ) ^ (-s)
      · have hr_ne : (r : ℝ) ≠ 1 / α := by
          intro heq
          by_cases hr0 : r = 0
          · rw [hr0, Rat.cast_zero] at heq; exact one_div_ne_zero hα_pos.ne' heq.symm
          · exact hα.ne_rat r⁻¹ (by push_cast; rw [heq, one_div, inv_inv])
        have hbr_lt : (boundRat r : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast ((Finset.le_sup (hF_fin.mem_toFinset.mpr hrF)).trans
            (le_max_right _ _)).trans hq_gt.le
        have h2 := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans hbr_lt) hs_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_pos.ne', Real.rpow_one] at h2
        rw [Real.rpow_neg (zero_lt_one.trans hq1).le]
        exact inv_le_of_inv_le₀ (abs_pos.mpr (sub_ne_zero.mpr hr_ne.symm)) h2
      · push Not at hrF
        have hr_den_le : r.den ≤ q := rat_den_div_nat_le (round ((q : ℝ) / α)) (by omega)
        exact (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast r.pos)
          (by exact_mod_cast hr_den_le) (by linarith)).trans hrF
    rw [show (r : ℝ) = (round ((q : ℝ) / α) : ℝ) / (q : ℝ) by dsimp only [r]; push_cast; rfl,
      ← rpow_neg_approxExponent hα hα_pos hq2] at hlow
    by_contra hlt_exp
    push Not at hlt_exp
    exact (Real.rpow_lt_rpow_of_exponent_lt hq1 (neg_lt_neg hlt_exp)).not_ge hlow
  set γ : ℝ := u + v - v * s
  have hγ_pos : 0 < γ := by
    have h1 : v * s < v * (1 + u / v) := mul_lt_mul_of_pos_left (by dsimp only [s]; linarith) hv
    have h2 : v * (1 + u / v) = v + u := by field_simp [hv.ne']
    dsimp only [γ]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_rpow_neg_atTop hγ_pos).comp
      tendsto_natCast_atTop_atTop).const_mul ((α * B₁) ^ (-v)))
    (Eventually.of_forall fun q ↦ flintHillsTerm_nonneg (hP.nonneg_nat hα) u v q) ?_
  rw [eventually_atTop]
  refine ⟨N₀ + 1, fun q hq ↦ ?_⟩
  exact flintHillsTerm_le_of_approxExponent_le hP hα hv
    ((le_max_left 2 _).trans (by omega : N₀ ≤ q)) (hexp_le q (by omega))

/-- **Theorem 2.6 (`[Alekseyev, Corollary 3]`, general divergence direction)**: if
`flintHillsTerm P u v` has no finite limit as `n → ∞`, then `μ(α) ≥ 1 + u / v`. -/
theorem le_irrationalityMeasure_of_not_exists_tendsto_flintHillsTerm {P : ℝ → ℝ}
    {α B₁ B₂ u v : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α)
    (hu : 0 < u) (hv : 0 < v)
    (hnt : ¬∃ L : ℝ, Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 L)) :
    ENNReal.ofReal (1 + u / v) ≤ irrationalityMeasure α :=
  le_irrationalityMeasure_of_not_tendsto_flintHillsTerm_zero hP hα hu hv
    fun ht ↦ hnt ⟨0, ht⟩

/-- **Theorem 2.7 (`[Alekseyev, Corollary 4]`)**: for `u, v > 0` and a sine-like function `P`
with irrational period `α`, if the partial sums `flintHillsPartialSum P u v N` converge as
`N → ∞`, then `μ(α) ≤ 1 + u / v`. -/
theorem irrationalityMeasure_le_of_tendsto_flintHillsPartialSum {P : ℝ → ℝ}
    {α B₁ B₂ u v S : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α)
    (hu : 0 < u) (hv : 0 < v)
    (ht : Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S)) :
    irrationalityMeasure α ≤ ENNReal.ofReal (1 + u / v) := by
  have hdiff : ∀ N : ℕ, flintHillsPartialSum P u v (N + 1) - flintHillsPartialSum P u v N =
      flintHillsTerm P u v (N + 1) := fun N ↦ by
    rw [flintHillsPartialSum_def, flintHillsPartialSum_def,
      show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext i; simp; omega,
      Finset.sum_insert (by simp), add_sub_cancel_right]
  have ht_sub := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  rw [sub_self] at ht_sub
  exact irrationalityMeasure_le_of_tendsto_flintHillsTerm hP hα hu hv
    ((tendsto_add_atTop_iff_nat 1).mp (ht_sub.congr hdiff))

/-- **Theorem 2.7 (`[Alekseyev, Corollary 4]`, summability form)**: if `flintHillsTerm P u v`
is summable for `u, v > 0`, then `μ(α) ≤ 1 + u / v`. -/
theorem irrationalityMeasure_le_of_summable_flintHillsTerm {P : ℝ → ℝ}
    {α B₁ B₂ u v : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α)
    (hu : 0 < u) (hv : 0 < v)
    (hsum : Summable (flintHillsTerm P u v)) :
    irrationalityMeasure α ≤ ENNReal.ofReal (1 + u / v) :=
  let ⟨_, ht⟩ := tendsto_flintHillsPartialSum_of_summable hsum
  irrationalityMeasure_le_of_tendsto_flintHillsPartialSum hP hα hu hv ht

/-! ### Theorem 2.8 (Alekseyev, Theorem 5) -/

/-- **Theorem 2.8 (`[Alekseyev, Theorem 5]`)**: for a sine-like function `P` with irrational
period `α` and `v > 0`, if `μ(α) < 1 + (u - 1) / v`, then `∑ A_{u,v}(n)` converges
(note `0 < u` follows automatically from `2 ≤ μ(α) < 1 + (u - 1) / v` and `0 < v`). -/
theorem summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev {P : ℝ → ℝ}
    {α B₁ B₂ u v : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v)
    (hμ : irrationalityMeasure α < ENNReal.ofReal (1 + (u - 1) / v)) :
    Summable (flintHillsTerm P u v) := by
  have hfin : irrationalityMeasure α ≠ ⊤ := ne_top_of_lt hμ
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ_lt : μ < 1 + (u - 1) / v := toReal_lt_of_irrationalityMeasure_lt hμ
  set y : ℝ := (1 + (u - 1) / v - μ) / 2
  have hγ : 1 < u + v - v * (μ + y) := by
    have h2 : v * (μ + y) < v * (1 + (u - 1) / v) :=
      mul_lt_mul_of_pos_left (by dsimp only [y]; linarith) hv
    have h3 : v * (1 + (u - 1) / v) = v + u - 1 := by field_simp [hv.ne']; ring
    linarith
  have hmid : Summable (fun q : {q : ℕ | 2 ≤ q ∧ μ + y ≤ approxExponent α q ∧
      approxExponent α q < μ + y} ↦ flintHillsTerm P u v q) := by
    rw [show {q : ℕ | 2 ≤ q ∧ μ + y ≤ approxExponent α q ∧ approxExponent α q < μ + y} = ∅ by
      ext q; simp]
    exact Summable.of_finite
  exact summable_flintHillsTerm_of_decomp hP hα hfin (by dsimp only [y]; linarith) hmid
    (summable_flintHillsTerm_of_approxExponent_lt hP hα hv hγ)

/-- **Theorem 2.8 (`[Alekseyev, Theorem 5]`, partial sum convergence)**: under the hypotheses of
`summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev`, the partial sums
`flintHillsPartialSum P u v N` converge as `N → ∞`. -/
theorem tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt_alekseyev {P : ℝ → ℝ}
    {α B₁ B₂ u v : ℝ} (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 0 < v)
    (hμ : irrationalityMeasure α < ENNReal.ofReal (1 + (u - 1) / v)) :
    ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) :=
  tendsto_flintHillsPartialSum_of_summable
    (summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev hP hα hv hμ)

/-! ### Fact 2.10: Weaker three-set partition convergence criterion -/

/-- Algebraic equivalence characterizing solvability of the three-set partition inequalities in
Fact 2.10 (`arXiv:2208.13356`, equations (10)–(12)). -/
theorem weak_partition_solvable_iff {u v μ : ℝ} (hv : 1 ≤ v) (hu : 1 < u) (hμ : 2 ≤ μ) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      x < (u + v * (1 - μ - y)) * (μ - 1) ∧
      μ + (1 - u) / v - 1 < x) ↔
      μ < (Real.sqrt ((u + 3) * (u - 1)) + u - 1) / (2 * v) + 1 := by
  have hv_pos : 0 < v := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  have hdisc_pos : 0 < (u + 3) * (u - 1) := mul_pos (by linarith) (by linarith)
  set t : ℝ := v * (μ - 1)
  have ht_pos : 0 < t := mul_pos hv_pos hμ1
  set r : ℝ := Real.sqrt ((u + 3) * (u - 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc_pos
  have hr_sq : r ^ 2 = (u + 3) * (u - 1) := Real.sq_sqrt hdisc_pos.le
  have hquad_iff : t ^ 2 - (u - 1) * t - (u - 1) < 0 ↔ μ < (r + u - 1) / (2 * v) + 1 := by
    have hfac : t ^ 2 - (u - 1) * t - (u - 1) =
        (t - (r + u - 1) / 2) * (t + (r - (u - 1)) / 2) := by
      have : r ^ 2 = (u + 3) * (u - 1) := hr_sq; nlinarith
    have hroot2_pos : 0 < t + (r - (u - 1)) / 2 := by
      have : (u - 1) ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith
    rw [hfac, mul_neg_iff]
    refine ⟨?_, fun hμ_lt ↦ Or.inr ⟨?_, hroot2_pos⟩⟩
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · have ht_lt : t < (r + u - 1) / 2 := by linarith
        dsimp only [t] at ht_lt
        have : μ - 1 < (r + u - 1) / (2 * v) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
    · have h1 := (lt_div_iff₀ (by positivity)).mp (show μ - 1 < (r + u - 1) / (2 * v) by linarith)
      dsimp only [t]; linarith
  have h0_iff : μ + (1 - u) / v - 1 < (u + v * (1 - μ)) * (μ - 1) ↔
      t ^ 2 - (u - 1) * t - (u - 1) < 0 := by
    have hmul : v * (μ + (1 - u) / v - 1) = t + 1 - u := by
      dsimp only [t]; field_simp [hv_pos.ne']; ring
    have hrhs : v * ((u + v * (1 - μ)) * (μ - 1)) = u * t - t ^ 2 := by dsimp only [t]; ring
    exact ⟨fun hlt ↦ by have h1 :=
      mul_lt_mul_of_pos_left hlt hv_pos; rw [hmul, hrhs] at h1; linarith,
      fun hlt ↦ lt_of_mul_lt_mul_left (by rw [hmul, hrhs]; linarith) hv_pos.le⟩
  constructor
  · rintro ⟨x, y, hx, hy, hx_hi, hx_lo⟩
    have : (u + v * (1 - μ - y)) * (μ - 1) < (u + v * (1 - μ)) * (μ - 1) := by nlinarith
    exact hquad_iff.mp (h0_iff.mp (by linarith))
  · intro hμ_lt
    have h0_lt := h0_iff.mpr (hquad_iff.mpr hμ_lt)
    set L : ℝ := max 0 (μ + (1 - u) / v - 1)
    have hL_lt : L < (u + v * (1 - μ)) * (μ - 1) := by
      refine max_lt ?_ h0_lt
      have hr_lt : r < u + 1 := by nlinarith
      have h1 := (lt_div_iff₀ (by positivity)).mp (show μ - 1 < (r + u - 1) / (2 * v) by linarith)
      have hmul : v * (μ - 1) < u := by linarith
      nlinarith
    set gap : ℝ := (u + v * (1 - μ)) * (μ - 1) - L
    have hgap : 0 < gap := sub_pos.mpr hL_lt
    set y : ℝ := gap / (2 * v * (μ - 1))
    have hy : 0 < y := div_pos hgap (by positivity)
    have hy_bound : v * y * (μ - 1) = gap / 2 := by
      dsimp only [y]; field_simp [hv_pos.ne', hμ1.ne']
    have hL_lt_y : L < (u + v * (1 - μ - y)) * (μ - 1) := by
      have hid : (u + v * (1 - μ - y)) * (μ - 1) =
          (u + v * (1 - μ)) * (μ - 1) - v * y * (μ - 1) := by ring
      rw [hid, hy_bound]; dsimp only [gap]; linarith
    refine ⟨(L + (u + v * (1 - μ - y)) * (μ - 1)) / 2, y,
      by linarith [le_max_left (0 : ℝ) (μ + (1 - u) / v - 1)], hy, by linarith,
      by linarith [le_max_right (0 : ℝ) (μ + (1 - u) / v - 1)]⟩

/-- **Fact 2.10 (`\label{thm:weak}`, Weaker main result)**: for a sine-like function `P` with
irrational period `α` and `v ≥ 1`, if
`μ(α) < (√((u + 3)(u - 1)) + u - 1) / (2v) + 1`, then `∑ A_{u,v}(n)` converges via the
three-set partition `S₁, S₂, S₃`. -/
theorem summable_flintHillsTerm_weak {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 1 ≤ v)
    (hμ : irrationalityMeasure α <
      ENNReal.ofReal ((Real.sqrt ((u + 3) * (u - 1)) + u - 1) / (2 * v) + 1)) :
    Summable (flintHillsTerm P u v) := by
  have hv_pos : 0 < v := by linarith
  have hfin : irrationalityMeasure α ≠ ⊤ := ne_top_of_lt hμ
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ2 : 2 ≤ μ := ENNReal.toReal_mono hfin (two_le_irrationalityMeasure hα)
  have hμ1 : 0 < μ - 1 := by linarith
  have hμ_lt : μ < (Real.sqrt ((u + 3) * (u - 1)) + u - 1) / (2 * v) + 1 :=
    toReal_lt_of_irrationalityMeasure_lt hμ
  have hu : 1 < u := by
    have hmul : 1 * (2 * v) < Real.sqrt ((u + 3) * (u - 1)) + u - 1 :=
      (lt_div_iff₀ (by positivity)).mp (by linarith)
    have h3u : 3 - u < Real.sqrt ((u + 3) * (u - 1)) := by linarith
    by_contra hu_le
    push Not at hu_le
    rcases le_or_gt ((u + 3) * (u - 1)) 0 with hdisc | hdisc
    · rw [Real.sqrt_eq_zero_of_nonpos hdisc] at h3u; linarith
    · have hsq : (3 - u) ^ 2 < Real.sqrt ((u + 3) * (u - 1)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hdisc.le] at hsq; nlinarith
  obtain ⟨x, y, hx, hy, hx_hi, hx_lo⟩ :=
    (weak_partition_solvable_iff hv hu hμ2).mpr hμ_lt
  set L₀ : ℝ := max 0 (μ + (1 - u) / v - 1)
  have hL₀_lt_μ1 : L₀ < μ - 1 := by
    refine max_lt hμ1 ?_
    have : (1 - u) / v < 0 := div_neg_of_neg_of_pos (by linarith) hv_pos
    linarith
  set x₀ : ℝ := min x ((L₀ + (μ - 1)) / 2)
  have hx₀_gt_L₀ : L₀ < x₀ := lt_min (max_lt hx hx_lo) (by linarith)
  have hx₀ : 0 < x₀ := lt_of_le_of_lt (le_max_left _ _) hx₀_gt_L₀
  have hx₀_lo : μ + (1 - u) / v - 1 < x₀ := lt_of_le_of_lt (le_max_right _ _) hx₀_gt_L₀
  have hx₀_hi : x₀ < (u + v * (1 - μ - y)) * (μ - 1) := lt_of_le_of_lt (min_le_left _ _) hx_hi
  have hx₀_lt_μ1 : x₀ < μ - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgap : x₀ / (μ - 1) < u + v - v * (μ + y) := by
    have : x₀ / (μ - 1) < u + v * (1 - μ - y) := (div_lt_iff₀ hμ1).mpr hx₀_hi
    linarith
  obtain ⟨ε₂, hε₂0, hε₂1, hμ_eps, hγ_S₂⟩ := exists_eps2_for_slice hμ1 hx₀ hx₀_lt_μ1 hgap
  have hγ_S₃ : 1 < u + v - v * (μ - x₀) := by
    have h1 : v * (μ + (1 - u) / v - 1) < v * x₀ := mul_lt_mul_of_pos_left hx₀_lo hv_pos
    have h2 : v * (μ + (1 - u) / v - 1) = v * μ + 1 - u - v := by
      field_simp [hv_pos.ne']; ring
    linarith
  exact summable_flintHillsTerm_of_decomp hP hα hfin hy
    (summable_flintHillsTerm_on_approxExponent_Ico hP hα hv_pos hfin hx₀ hε₂0 hε₂1
      hμ_eps le_rfl hγ_S₂)
    (summable_flintHillsTerm_of_approxExponent_lt hP hα hv_pos hγ_S₃)

/-- **Fact 2.10 (`\label{thm:weak}`, partial sum convergence)**: under the hypotheses of
`summable_flintHillsTerm_weak`, the partial sums `flintHillsPartialSum P u v N` converge as
`N → ∞`. -/
theorem tendsto_flintHillsPartialSum_weak {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 1 ≤ v)
    (hμ : irrationalityMeasure α <
      ENNReal.ofReal ((Real.sqrt ((u + 3) * (u - 1)) + u - 1) / (2 * v) + 1)) :
    ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) :=
  tendsto_flintHillsPartialSum_of_summable (summable_flintHillsTerm_weak hP hα hv hμ)

/-- **Classical Flint–Hills convergence corollary (weak bound, `main.tex` line 195)**: if
`μ(π) < (3 + √3) / 2`, then the classical Flint–Hills series `∑_{n=1}^∞ 1 / (n ^ 3 * sin(n) ^ 2)`
converges. -/
theorem flintHills_summable_of_irrationalityMeasure_lt_weak
    (hπ : irrationalityMeasure Real.pi < ENNReal.ofReal ((3 + Real.sqrt 3) / 2)) :
    Summable flintHillsClassicalTerm ∧
      ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum (fun x ↦ |Real.sin x|) 3 2)
        Filter.atTop (𝓝 S) := by
  have hsqrt : Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) = 2 * Real.sqrt 3 := by
    rw [show ((3 : ℝ) + 3) * (3 - 1) = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hπ' : irrationalityMeasure Real.pi <
      ENNReal.ofReal ((Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) + 3 - 1) / (2 * 2) + 1) := by
    convert hπ using 2; rw [hsqrt]; ring
  have hsum := summable_flintHillsTerm_weak
    isSineLike_abs_sin irrational_pi (by norm_num : (1 : ℝ) ≤ 2) hπ'
  exact ⟨hsum.congr flintHillsTerm_abs_sin_three_two,
    tendsto_flintHillsPartialSum_of_summable hsum⟩

/-! ### Theorem 2.9: Main convergence theorem and classical Flint–Hills corollary -/

/-- **Theorem 2.9 (`\label{thm:main}`, Main result — summability)**: for any sine-like function
`P` with irrational period `α`, exponent `v ≥ 1`, and `μ(α) < 1 + u / v`, the generalized
Flint–Hills series `∑ A_{u,v}(n)` converges. -/
theorem summable_flintHillsTerm_of_irrationalityMeasure_lt {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 1 ≤ v)
    (hμ : irrationalityMeasure α < ENNReal.ofReal (1 + u / v)) :
    Summable (flintHillsTerm P u v) := by
  have hv_pos : 0 < v := by linarith
  have hfin : irrationalityMeasure α ≠ ⊤ := ne_top_of_lt hμ
  set μ : ℝ := (irrationalityMeasure α).toReal
  have hμ2 : 2 ≤ μ := ENNReal.toReal_mono hfin (two_le_irrationalityMeasure hα)
  have hμ1 : 0 < μ - 1 := by linarith
  have hμ_lt : μ < 1 + u / v := toReal_lt_of_irrationalityMeasure_lt hμ
  have hbase_gt1 : 1 < 1 + (u - 1) / v := by
    have h1 : (1 + u / v) - 1 / v = 1 + (u - 1) / v := by field_simp [hv_pos.ne']; ring
    have h2 : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv_pos.le
    linarith
  set y : ℝ := min (min ((1 + u / v - μ) / 2) ((1 + (u - 1) / v - 1) / 2)) (1 / 2)
  have hy : 0 < y := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hy_le_uv : y ≤ (1 + u / v - μ) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hy_le_base : y ≤ (1 + (u - 1) / v - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hy_le_half : y ≤ 1 / 2 := min_le_right _ _
  set a₀ : ℝ := min (1 + (u - 1) / v - y) (μ - y)
  set ak : ℝ := μ + y
  have ha₀_lt_ak : a₀ < ak := lt_of_le_of_lt (min_le_right _ _) (by dsimp only [ak]; linarith)
  set δ : ℝ := y / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set k : ℕ := ⌈(ak - a₀) / δ⌉₊ + 1
  let t : ℕ → ℝ := fun i ↦ min ak (a₀ + (i : ℝ) * δ)
  have ht_zero : t 0 = a₀ := by
    dsimp only [t]; simp [ha₀_lt_ak.le]
  have ht_k : t k = ak := by
    dsimp only [t]
    refine min_eq_left ?_
    have hk_ge : (ak - a₀) / δ ≤ (k : ℝ) := by
      have h1 : (ak - a₀) / δ ≤ (⌈(ak - a₀) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(ak - a₀) / δ⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    have hmul := (div_le_iff₀ hδ).mp hk_ge
    linarith
  have ht_mono : Monotone t := by
    intro i j hij
    refine min_le_min le_rfl ?_
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith
  have ht_step : ∀ i : ℕ, t (i + 1) - t i ≤ δ := by
    intro i
    dsimp only [t]
    rcases le_total ak (a₀ + (i : ℝ) * δ) with h1 | h1
    · have h2 : ak ≤ a₀ + ((i + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      rw [min_eq_left h2, min_eq_left h1]
      linarith
    · rw [min_eq_right h1]
      have h2 : min ak (a₀ + ((i + 1 : ℕ) : ℝ) * δ) ≤ a₀ + ((i + 1 : ℕ) : ℝ) * δ := min_le_right _ _
      push_cast at h2 ⊢
      linarith
  let T : ℕ → Set ℕ := fun i ↦
    {q : ℕ | 2 ≤ q ∧ t i ≤ approxExponent α q ∧ approxExponent α q < t (i + 1)}
  have hslice_sum : ∀ i ∈ Finset.range k, Summable (fun q : T i ↦ flintHillsTerm P u v q) := by
    intro i _
    set ti : ℝ := t i
    set ti1 : ℝ := t (i + 1)
    have hti_ge : a₀ ≤ ti := by rw [← ht_zero]; exact ht_mono (Nat.zero_le i)
    have hti_le : ti ≤ ak := min_le_left _ _
    have hti1_le : ti1 ≤ ak := min_le_left _ _
    have hti_step : ti1 - ti ≤ δ := ht_step i
    set s_lo : ℝ := min ti (μ - y / 2)
    set ε₁ : ℝ := μ - s_lo
    have hε₁ : 0 < ε₁ := by
      have : s_lo ≤ μ - y / 2 := min_le_right _ _
      dsimp only [ε₁]; linarith
    have ha_cond : μ - ε₁ ≤ ti := by
      have : s_lo ≤ ti := min_le_left _ _
      dsimp only [ε₁]; linarith
    have hs_lo_gt1 : 1 < s_lo := by
      refine lt_min ?_ (by linarith)
      refine lt_of_lt_of_le ?_ hti_ge
      refine lt_min ?_ (by linarith)
      linarith
    have hgap_slice : ε₁ / (μ - 1) < u + v - v * ti1 := by
      have hvμ1_pos : 0 < v * (μ - 1) := mul_pos hv_pos hμ1
      have hvμ1_ge1 : 1 ≤ v * (μ - 1) := by nlinarith
      rcases le_total ti (μ - y / 2) with hle | hge
      · have hs_eq : s_lo = ti := min_eq_left hle
        have hε₁_eq : ε₁ = μ - ti := by dsimp only [ε₁]; rw [hs_eq]
        rw [hε₁_eq, div_lt_iff₀ hμ1]
        have hid : (u + v - v * ti1) * (μ - 1) - (μ - ti) =
            v * (μ - 1) * (1 + u / v - μ) - (v * (μ - 1) - 1) * y +
              (v * (μ - 1) - 1) * (μ + y - ti) - v * (μ - 1) * (ti1 - ti) := by
          field_simp [hv_pos.ne']; ring
        set W : ℝ := v * (μ - 1) * y
        have hW : 0 < W := mul_pos hvμ1_pos hy
        have h1 : v * (μ - 1) * (ti1 - ti) ≤ W / 2 := by
          calc v * (μ - 1) * (ti1 - ti)
              ≤ v * (μ - 1) * δ := mul_le_mul_of_nonneg_left hti_step hvμ1_pos.le
            _ = W / 2 := by dsimp only [W, δ]; ring
        have h2 : 0 ≤ (v * (μ - 1) - 1) * (μ + y - ti) := by
          dsimp only [ak] at hti_le
          exact mul_nonneg (by linarith) (by linarith)
        have h3 : 2 * W ≤ v * (μ - 1) * (1 + u / v - μ) := by
          calc 2 * W = v * (μ - 1) * (2 * y) := by dsimp only [W]; ring
            _ ≤ v * (μ - 1) * (1 + u / v - μ) :=
                mul_le_mul_of_nonneg_left (by linarith) hvμ1_pos.le
        have h4 : (v * (μ - 1) - 1) * y = W - y := by dsimp only [W]; ring
        linarith
      · have hs_eq : s_lo = μ - y / 2 := min_eq_right hge
        have hε₁_eq : ε₁ = y / 2 := by dsimp only [ε₁]; rw [hs_eq]; ring
        rw [hε₁_eq, div_lt_iff₀ hμ1]
        have h1 : u + v - v * (μ + y) ≤ u + v - v * ti1 := by
          dsimp only [ak] at hti1_le; nlinarith
        have h2 : v * y ≤ u + v - v * (μ + y) := by
          have hmul : v * (1 + u / v - μ - y) = u + v - v * (μ + y) := by
            field_simp [hv_pos.ne']; ring
          rw [← hmul]
          exact mul_le_mul_of_nonneg_left (by linarith) hv_pos.le
        have h3 : y ≤ (u + v - v * ti1) * (μ - 1) := by nlinarith
        linarith
    have hε₁_lt : ε₁ < μ - 1 := by dsimp only [ε₁]; linarith
    obtain ⟨ε₂, hε₂0, hε₂1, hμ_eps, hγ_slice⟩ :=
      exists_eps2_for_slice hμ1 hε₁ hε₁_lt hgap_slice
    exact summable_flintHillsTerm_on_approxExponent_Ico hP hα hv_pos hfin hε₁ hε₂0 hε₂1
      hμ_eps ha_cond hγ_slice
  have hcover_Ico : ∀ {r : ℝ}, a₀ ≤ r → r < ak →
      ∃ i ∈ Finset.range k, t i ≤ r ∧ r < t (i + 1) := by
    intro r hr_lo hr_hi
    rw [← ht_k] at hr_hi
    have hind : ∀ m : ℕ, r < t m → ∃ i < m, t i ≤ r ∧ r < t (i + 1) := by
      intro m
      induction m with
      | zero =>
        intro h0
        rw [ht_zero] at h0
        linarith
      | succ m ih =>
        intro hm1
        rcases lt_or_ge r (t m) with hm | hm
        · obtain ⟨i, him, h1, h2⟩ := ih hm
          exact ⟨i, Nat.lt_succ_of_lt him, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, hm, hm1⟩
    obtain ⟨i, hik, h1, h2⟩ := hind k hr_hi
    exact ⟨i, Finset.mem_range.mpr hik, h1, h2⟩
  have hmid : Summable (fun q : {q : ℕ | 2 ≤ q ∧ a₀ ≤ approxExponent α q ∧
      approxExponent α q < ak} ↦ flintHillsTerm P u v q) := by
    have heq : {q : ℕ | 2 ≤ q ∧ a₀ ≤ approxExponent α q ∧ approxExponent α q < ak} =
        ⋃ i ∈ Finset.range k, T i := by
      ext q
      simp only [T, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨hq2, h1, h2⟩ ↦
          let ⟨i, hi, hti, hti1⟩ := hcover_Ico h1 h2; ⟨i, hi, hq2, hti, hti1⟩,
        fun ⟨i, _, hq2, hti, hti1⟩ ↦ ⟨hq2, (ht_zero ▸ ht_mono (Nat.zero_le i)).trans hti,
          hti1.trans_le (min_le_left _ _)⟩⟩
    rw [heq]
    exact summable_biUnion_finset_of_nonneg (flintHillsTerm_nonneg (hP.nonneg_nat hα) u v)
      (Finset.range k) T hslice_sum
  have hγ_S₃ : 1 < u + v - v * a₀ := by
    have ha₀_le : a₀ ≤ 1 + (u - 1) / v - y := min_le_left _ _
    have hmul : v * (1 + (u - 1) / v - y) = v + u - 1 - v * y := by
      field_simp [hv_pos.ne']; ring
    nlinarith
  exact summable_flintHillsTerm_of_decomp hP hα hfin hy hmid
    (summable_flintHillsTerm_of_approxExponent_lt hP hα hv_pos hγ_S₃)

/-- **Theorem 2.9 (`\label{thm:main}`, Main result — partial sum convergence)**: under the
hypotheses of `summable_flintHillsTerm_of_irrationalityMeasure_lt`, the partial sums
`flintHillsPartialSum P u v N` converge as `N → ∞`. -/
theorem tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt {P : ℝ → ℝ} {α B₁ B₂ u v : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (hv : 1 ≤ v)
    (hμ : irrationalityMeasure α < ENNReal.ofReal (1 + u / v)) :
    ∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) :=
  tendsto_flintHillsPartialSum_of_summable
    (summable_flintHillsTerm_of_irrationalityMeasure_lt hP hα hv hμ)

/-- **Classical Flint–Hills convergence corollary**: if `μ(π) < 5 / 2`, then the classical
Flint–Hills series `∑_{n=1}^∞ 1 / (n ^ 3 * sin(n) ^ 2)` and its partial sums converge. -/
theorem flintHills_summable_of_irrationalityMeasure_lt
    (hπ : irrationalityMeasure Real.pi < ENNReal.ofReal (5 / 2)) :
    Summable flintHillsClassicalTerm ∧
      ∃ S : ℝ,
        Filter.Tendsto (flintHillsPartialSum (fun x ↦ |Real.sin x|) 3 2) Filter.atTop (𝓝 S) ∧
        Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, flintHillsClassicalTerm i)
          Filter.atTop (𝓝 S) := by
  have hπ' : irrationalityMeasure Real.pi < ENNReal.ofReal (1 + (3 : ℝ) / 2) := by
    convert hπ using 2
    norm_num
  have hsum := summable_flintHillsTerm_of_irrationalityMeasure_lt
    isSineLike_abs_sin irrational_pi (by norm_num : (1 : ℝ) ≤ 2) hπ'
  obtain ⟨S, hS⟩ := tendsto_flintHillsPartialSum_of_summable hsum
  have hS_class : Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, flintHillsClassicalTerm i)
      Filter.atTop (𝓝 S) := by
    refine hS.congr fun N ↦ ?_
    rw [flintHillsPartialSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ flintHillsTerm_abs_sin_three_two i
  exact ⟨hsum.congr flintHillsTerm_abs_sin_three_two, ⟨S, hS, hS_class⟩⟩

private theorem irrationalityMeasure_goldenRatio_eq_two :
    irrationalityMeasure Real.goldenRatio = 2 := by
  rw [irrationalityMeasure_def, ← Real.ofContFract_one_one,
    Real.irrationalityExponent_ofContFract_one_one]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.6 at
`α = Real.goldenRatio`, `P(x) = |sin(π x / Real.goldenRatio)|`, `u = 3`, `v = 2`, and `L = 0`. -/
theorem irrationalityMeasure_le_of_tendsto_flintHillsTerm_goldenRatio_witness :
    IsSineLike (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|)
      Real.goldenRatio (Real.pi / (2 * Real.goldenRatio)) (Real.pi / Real.goldenRatio) ∧
    Irrational Real.goldenRatio ∧
    (0 : ℝ) < 3 ∧
    (0 : ℝ) < 2 ∧
    Filter.Tendsto (flintHillsTerm (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2)
      Filter.atTop (𝓝 0) ∧
    irrationalityMeasure Real.goldenRatio ≤ ENNReal.ofReal (1 + (3 : ℝ) / 2) := by
  have hP := isSineLike_abs_sin_scaled Real.goldenRatio_pos
  have hμ : irrationalityMeasure Real.goldenRatio < ENNReal.ofReal (1 + (3 : ℝ) / 2) := by
    rw [irrationalityMeasure_goldenRatio_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have ht : Filter.Tendsto
      (flintHillsTerm (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2)
      Filter.atTop (𝓝 0) :=
    (summable_flintHillsTerm_of_irrationalityMeasure_lt hP Real.goldenRatio_irrational
      (by norm_num) hμ).tendsto_atTop_zero
  exact ⟨hP, Real.goldenRatio_irrational, by norm_num, by norm_num, ht,
    irrationalityMeasure_le_of_tendsto_flintHillsTerm hP Real.goldenRatio_irrational
      (by norm_num) (by norm_num) ht⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.8 at
`α = Real.goldenRatio`, `P(x) = |sin(π x / Real.goldenRatio)|`, `u = 4`, and `v = 2`,
where `μ(Real.goldenRatio) = 2 < 1 + (4 - 1) / 2 = 5 / 2`. -/
theorem summable_flintHillsTerm_alekseyev_goldenRatio_witness :
    IsSineLike (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|)
      Real.goldenRatio (Real.pi / (2 * Real.goldenRatio)) (Real.pi / Real.goldenRatio) ∧
    Irrational Real.goldenRatio ∧
    (0 : ℝ) < 2 ∧
    irrationalityMeasure Real.goldenRatio < ENNReal.ofReal (1 + ((4 : ℝ) - 1) / 2) ∧
    Summable (flintHillsTerm (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 4 2) ∧
    ∃ S : ℝ, Filter.Tendsto
      (flintHillsPartialSum (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 4 2)
      Filter.atTop (𝓝 S) := by
  have hP := isSineLike_abs_sin_scaled Real.goldenRatio_pos
  have hμ : irrationalityMeasure Real.goldenRatio < ENNReal.ofReal (1 + ((4 : ℝ) - 1) / 2) := by
    rw [irrationalityMeasure_goldenRatio_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsum := summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev
    hP Real.goldenRatio_irrational (by norm_num) hμ
  exact ⟨hP, Real.goldenRatio_irrational, by norm_num, hμ, hsum,
    tendsto_flintHillsPartialSum_of_summable hsum⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Fact 2.10 at
`α = Real.goldenRatio`, `P(x) = |sin(π x / Real.goldenRatio)|`, `u = 3`, and `v = 2`,
where `μ(Real.goldenRatio) = 2 < (√12 + 2) / 4 + 1 = (3 + √3) / 2`. -/
theorem summable_flintHillsTerm_weak_goldenRatio_witness :
    IsSineLike (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|)
      Real.goldenRatio (Real.pi / (2 * Real.goldenRatio)) (Real.pi / Real.goldenRatio) ∧
    Irrational Real.goldenRatio ∧
    (1 : ℝ) ≤ 2 ∧
    irrationalityMeasure Real.goldenRatio <
      ENNReal.ofReal ((Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) + 3 - 1) / (2 * 2) + 1) ∧
    Summable (flintHillsTerm (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2) ∧
    ∃ S : ℝ, Filter.Tendsto
      (flintHillsPartialSum (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2)
      Filter.atTop (𝓝 S) := by
  have hP := isSineLike_abs_sin_scaled Real.goldenRatio_pos
  have hgt : (2 : ℝ) < (Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) + 3 - 1) / (2 * 2) + 1 := by
    have hsqrt_gt : (2 : ℝ) < Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    set r := Real.sqrt (((3 : ℝ) + 3) * (3 - 1))
    linarith
  have hμ : irrationalityMeasure Real.goldenRatio <
      ENNReal.ofReal ((Real.sqrt (((3 : ℝ) + 3) * (3 - 1)) + 3 - 1) / (2 * 2) + 1) := by
    rw [irrationalityMeasure_goldenRatio_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
  have hsum := summable_flintHillsTerm_weak
    hP Real.goldenRatio_irrational (by norm_num) hμ
  exact ⟨hP, Real.goldenRatio_irrational, by norm_num, hμ, hsum,
    tendsto_flintHillsPartialSum_of_summable hsum⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.9 at
`α = Real.goldenRatio`, `P(x) = |sin(π x / Real.goldenRatio)|`, `u = 3`, and `v = 2`,
where `μ(Real.goldenRatio) = 2 < 5 / 2`. -/
theorem summable_flintHillsTerm_goldenRatio_witness :
    IsSineLike (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|)
      Real.goldenRatio (Real.pi / (2 * Real.goldenRatio)) (Real.pi / Real.goldenRatio) ∧
    Irrational Real.goldenRatio ∧
    (1 : ℝ) ≤ 2 ∧
    irrationalityMeasure Real.goldenRatio < ENNReal.ofReal (1 + (3 : ℝ) / 2) ∧
    Summable (flintHillsTerm (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2) ∧
    ∃ S : ℝ, Filter.Tendsto
      (flintHillsPartialSum (fun x ↦ |Real.sin (Real.pi * x / Real.goldenRatio)|) 3 2)
      Filter.atTop (𝓝 S) := by
  have hP := isSineLike_abs_sin_scaled Real.goldenRatio_pos
  have hμ : irrationalityMeasure Real.goldenRatio < ENNReal.ofReal (1 + (3 : ℝ) / 2) := by
    rw [irrationalityMeasure_goldenRatio_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsum := summable_flintHillsTerm_of_irrationalityMeasure_lt hP Real.goldenRatio_irrational
    (by norm_num) hμ
  exact ⟨hP, Real.goldenRatio_irrational, by norm_num, hμ, hsum,
    tendsto_flintHillsPartialSum_of_summable hsum⟩

end Papers.arxiv_2208_13356
