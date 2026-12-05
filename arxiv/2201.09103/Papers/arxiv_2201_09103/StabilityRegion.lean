module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import Papers.arxiv_2201_09103.Preliminaries

import PaperLib.Analysis.BanachAlgebra.CoronaOperator

/-!
# Perturbation Stability and Repaired Lubich Linear Stability Regions for FLMMs

Formalizes Definition 1 (perturbation stability and asymptotic stability of recurrence relations),
the discrete FLMM linear test recurrence and stability region $S$, the causal $\ell^1(\mathbb{N},
\mathbb{C})$ Paley–Wiener unit theorem via `DiscreteConvolution.MonoidLpOneAlgebra`, the repaired
characterization $S = \mathbb{C} \setminus \{\delta(\xi) : \|\xi\| \le 1\}$ for Grünwald and
NFLMM2 weights across $0 < \beta \le 1$, and counterexample witnesses for the inverted inequality
$|\xi| > 1$ in Theorem 1 from Section 2.4 of H. M. Nasir and Khadija Al Hasani, *Analysis of a
new type of fractional linear multistep method of order two with improved stability*,
`arXiv:2201.09103v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.IsStableRecurrenceAt`,
  `Papers.arxiv_2201_09103.IsAsymptoticallyStableRecurrenceAt`,
  `Papers.arxiv_2201_09103.isAsymptoticallyStableRecurrenceAt_linearMap`:
  perturbation stability and asymptotic stability of discrete recurrences.
- `Papers.arxiv_2201_09103.SolvesFLMMTestRecurrence`,
  `Papers.arxiv_2201_09103.flmmStabilityRegion`,
  `Papers.arxiv_2201_09103.mem_flmmStabilityRegion_imp_ne_w0`:
  FLMM scalar linear test recurrence $\sum_{k=0}^n w_k y_{n-k} = z y_n$ and its stability region.
- `Papers.arxiv_2201_09103.isUnit_ell1_iff_forall_disk_ne_zero`,
  `Papers.arxiv_2201_09103.mem_flmmStabilityRegion_of_forall_closedDisk_ne`:
  causal $\ell^1(\mathbb{N}, \mathbb{C})$ Paley–Wiener invertibility criterion and sufficiency of
  closed-unit-disk non-vanishing for membership in `flmmStabilityRegion w`.
- `Papers.arxiv_2201_09103.flmmStabilityRegion_grunwaldWeight`,
  `Papers.arxiv_2201_09103.flmmStabilityRegion_nflmm2Weight`,
  `Papers.arxiv_2201_09103.errata_thm1_nflmm2_one`,
  `Papers.arxiv_2201_09103.errata_thm1_grunwald_half`:
  exact stability region characterization $S = \mathbb{C} \setminus \{\delta(\xi) : \|\xi\| \le 1\}$
  for Grünwald and NFLMM2 weights across $0 < \beta \le 1$ and counterexamples to $|\xi| > 1$.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  Section 2.4 (Definition 1, , lines 354–380).

## Formalization Notes

- In Section 2.4 (`arXiv:2201.09103v1`, , lines 375–380), Theorem 1 writes the
  stability region as $\{\delta(\xi) : |\xi| > 1\}$ instead of
  $\mathbb{C} \setminus \{\delta(\xi) : |\xi| \le 1\}$, inverting the condition on the closed unit
  disk; witnessed by `errata_thm1_nflmm2_one` and `errata_thm1_grunwald_half`, and repaired in
  `flmmStabilityRegion_grunwaldWeight` and `flmmStabilityRegion_nflmm2Weight`.
-/

@[expose] public section

open DiscreteConvolution Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Perturbation Stability of Recurrences (Definition 1) -/

section PerturbationStability

/-- A recurrence solution map `sol : (Fin d → ℂ) → ℕ → ℂ` is stable at initial vector `y₀` if
every initial perturbation `δy₀` induces a uniformly bounded response `sol (y₀ + δy₀) n - sol y₀ n`.
-/
def IsStableRecurrenceAt {d : ℕ} (sol : (Fin d → ℂ) → ℕ → ℂ) (y₀ : Fin d → ℂ) : Prop :=
  ∀ δy₀ : Fin d → ℂ, ∃ M : ℝ, ∀ n : ℕ, ‖sol (y₀ + δy₀) n - sol y₀ n‖ ≤ M

lemma isStableRecurrenceAt_def {d : ℕ} (sol : (Fin d → ℂ) → ℕ → ℂ) (y₀ : Fin d → ℂ) :
    IsStableRecurrenceAt sol y₀ ↔
      ∀ δy₀ : Fin d → ℂ, ∃ M : ℝ, ∀ n : ℕ, ‖sol (y₀ + δy₀) n - sol y₀ n‖ ≤ M := Iff.rfl

/-- A recurrence solution map `sol : (Fin d → ℂ) → ℕ → ℂ` is asymptotically stable at initial
vector `y₀` if it is stable at `y₀` and every perturbation response vanishes as `n → ∞`. -/
def IsAsymptoticallyStableRecurrenceAt {d : ℕ} (sol : (Fin d → ℂ) → ℕ → ℂ)
    (y₀ : Fin d → ℂ) : Prop :=
  IsStableRecurrenceAt sol y₀ ∧
    ∀ δy₀ : Fin d → ℂ, Tendsto (fun n : ℕ ↦ sol (y₀ + δy₀) n - sol y₀ n) atTop (𝓝 0)

lemma isAsymptoticallyStableRecurrenceAt_def {d : ℕ} (sol : (Fin d → ℂ) → ℕ → ℂ)
    (y₀ : Fin d → ℂ) :
    IsAsymptoticallyStableRecurrenceAt sol y₀ ↔
      IsStableRecurrenceAt sol y₀ ∧
        ∀ δy₀ : Fin d → ℂ, Tendsto (fun n : ℕ ↦ sol (y₀ + δy₀) n - sol y₀ n) atTop (𝓝 0) :=
  Iff.rfl

/-- Asymptotic stability of a recurrence at `y₀` implies stability at `y₀`. -/
theorem IsAsymptoticallyStableRecurrenceAt.isStableRecurrenceAt {d : ℕ}
    {sol : (Fin d → ℂ) → ℕ → ℂ} {y₀ : Fin d → ℂ}
    (h : IsAsymptoticallyStableRecurrenceAt sol y₀) :
    IsStableRecurrenceAt sol y₀ :=
  h.1

private lemma bounded_of_tendsto_zero {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M := by
  have hnorm : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually (Iio_mem_nhds one_pos))
  let B : ℝ := (Finset.range (N + 1)).sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩)
    (fun n ↦ ‖f n‖)
  refine ⟨max 1 B, fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn).le.trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun k ↦ ‖f k‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)

/-- For a linear recurrence solution map `sol`, asymptotic vanishing of every homogeneous trajectory
`sol δy₀ n → 0` is equivalent to `IsAsymptoticallyStableRecurrenceAt sol y₀` at any `y₀`. -/
theorem isAsymptoticallyStableRecurrenceAt_linearMap {d : ℕ}
    (sol : (Fin d → ℂ) →ₗ[ℂ] ℕ → ℂ) (y₀ : Fin d → ℂ) :
    IsAsymptoticallyStableRecurrenceAt sol y₀ ↔
      ∀ δy₀ : Fin d → ℂ, Tendsto (fun n : ℕ ↦ sol δy₀ n) atTop (𝓝 0) := by
  have hdiff : ∀ δy₀ : Fin d → ℂ, (fun n : ℕ ↦ sol (y₀ + δy₀) n - sol y₀ n) =
      fun n ↦ sol δy₀ n := fun δy₀ ↦ by
    ext n; simp [map_add]
  refine ⟨fun h δy₀ ↦ ?_, fun h ↦ ?_⟩
  · simpa only [hdiff δy₀] using h.2 δy₀
  · refine ⟨fun δy₀ ↦ ?_, fun δy₀ ↦ ?_⟩
    · obtain ⟨M, hM⟩ := bounded_of_tendsto_zero (h δy₀)
      refine ⟨M, fun n ↦ ?_⟩
      have hn : sol (y₀ + δy₀) n - sol y₀ n = sol δy₀ n := congrFun (hdiff δy₀) n
      rw [hn]
      exact hM n
    · simpa only [hdiff δy₀] using h δy₀

end PerturbationStability

/-! ### 2. Causal $\ell^1$ Paley–Wiener Criterion and Repaired Theorem 1 -/

section LinearStabilityRegion

/-- Predicate stating that `y : ℕ → ℂ` solves the FLMM linear test recurrence
`∑_{k=0}^n w_k y_{n-k} = z y_n` for `n ≥ 1` with initial value `y 0 = y₀`. -/
def SolvesFLMMTestRecurrence (w : ℕ → ℝ) (z y₀ : ℂ) (y : ℕ → ℂ) : Prop :=
  y 0 = y₀ ∧ ∀ n ≥ 1, (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * y (n - k)) = z * y n

lemma solvesFLMMTestRecurrence_def (w : ℕ → ℝ) (z y₀ : ℂ) (y : ℕ → ℂ) :
    SolvesFLMMTestRecurrence w z y₀ y ↔
      y 0 = y₀ ∧ ∀ n ≥ 1, (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * y (n - k)) = z * y n :=
  Iff.rfl

/-- Stability region of an FLMM with weights `w : ℕ → ℝ`: the set of nonzero complex parameters
`z = λ h^β ≠ 0` such that the linear test recurrence has solutions for every initial datum `y₀` and
every solution converges to `0`. -/
def flmmStabilityRegion (w : ℕ → ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧
    (∀ y₀ : ℂ, (∃ y : ℕ → ℂ, SolvesFLMMTestRecurrence w z y₀ y) ∧
      ∀ y : ℕ → ℂ, SolvesFLMMTestRecurrence w z y₀ y → Tendsto y atTop (𝓝 0))}

lemma mem_flmmStabilityRegion_iff (w : ℕ → ℝ) (z : ℂ) :
    z ∈ flmmStabilityRegion w ↔ z ≠ 0 ∧
      (∀ y₀ : ℂ, (∃ y : ℕ → ℂ, SolvesFLMMTestRecurrence w z y₀ y) ∧
        ∀ y : ℕ → ℂ, SolvesFLMMTestRecurrence w z y₀ y → Tendsto y atTop (𝓝 0)) := Iff.rfl

/-- Every parameter `z` in `flmmStabilityRegion w` is distinct from `w 0`. -/
theorem mem_flmmStabilityRegion_imp_ne_w0 {w : ℕ → ℝ} {z : ℂ} (hz : z ∈ flmmStabilityRegion w) :
    (w 0 : ℂ) ≠ z := by
  intro hw0
  by_cases htail : ∀ k ≥ 1, w k = 0
  · let y : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1
    have hsol : SolvesFLMMTestRecurrence w z 0 y := by
      refine ⟨rfl, fun n hn ↦ ?_⟩
      rw [Finset.sum_range_succ', Nat.sub_zero]
      have hyn : y n = 1 := ite_eq_right (by omega : n ≠ 0)
      have hrest : ∑ k ∈ Finset.range n, (w (k + 1) : ℂ) * y (n - (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [htail (k + 1) (by omega)]
      rw [hrest, hyn, hw0, zero_add, mul_one]
    have hlim := (hz.2 0).2 y hsol
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 0) := by
      refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp [y]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)
  · have hex : ∃ k : ℕ, 1 ≤ k ∧ w k ≠ 0 := by
      push Not at htail; exact htail
    let k₀ : ℕ := Nat.find hex
    have hk₀_spec : 1 ≤ k₀ ∧ w k₀ ≠ 0 := Nat.find_spec hex
    have hk₀_min : ∀ m < k₀, ¬ (1 ≤ m ∧ w m ≠ 0) := fun m hm ↦ Nat.find_min hex hm
    obtain ⟨y, hy⟩ := (hz.2 1).1
    have hstep : (∑ j ∈ Finset.range (k₀ + 1), (w j : ℂ) * y (k₀ - j)) = z * y k₀ :=
      hy.2 k₀ hk₀_spec.1
    have hsplit : (∑ j ∈ Finset.range (k₀ + 1), (w j : ℂ) * y (k₀ - j)) =
        (w 0 : ℂ) * y k₀ + ∑ j ∈ Finset.range k₀, (w (j + 1) : ℂ) * y (k₀ - (j + 1)) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
    have hsum0 : ∑ j ∈ Finset.range k₀, (w (j + 1) : ℂ) * y (k₀ - (j + 1)) = 0 := by
      rw [hsplit, hw0] at hstep
      exact add_left_cancel (by rw [add_zero]; exact hstep)
    have hsum_single : ∑ j ∈ Finset.range k₀, (w (j + 1) : ℂ) * y (k₀ - (j + 1)) =
        (w k₀ : ℂ) * y 0 := by
      refine (Finset.sum_eq_single (k₀ - 1) ?_ ?_).trans ?_
      · intro j hj hne
        have hj1 : j + 1 < k₀ := by rw [Finset.mem_range] at hj; omega
        have hwj : w (j + 1) = 0 := by
          by_contra hnz
          exact hk₀_min (j + 1) hj1 ⟨by omega, hnz⟩
        simp [hwj]
      · intro hmem
        rw [Finset.mem_range] at hmem
        omega
      · have hsub1 : k₀ - 1 + 1 = k₀ := by omega
        rw [hsub1, Nat.sub_self]
    rw [hsum_single, hy.1, mul_one] at hsum0
    exact hk₀_spec.2 (Complex.ofReal_eq_zero.mp hsum0)

private noncomputable def ell1OfSeq (u : ℕ → ℂ) (hu : Summable (fun n : ℕ ↦ ‖u n‖)) :
    MonoidLpOneAlgebra ℂ (Multiplicative ℕ) :=
  MonoidLpOneAlgebra.toConv ⟨fun m ↦ u (Multiplicative.toAdd m), by
    refine memℓp_gen (p := 1) ?_
    have hs : Summable ((fun n : ℕ ↦ ‖u n‖) ∘ Multiplicative.toAdd) :=
      (Equiv.summable_iff Multiplicative.toAdd).mpr hu
    simpa only [ENNReal.toReal_one, Real.rpow_one, Function.comp_def] using hs⟩

private lemma ofConv_ell1OfSeq (u : ℕ → ℂ) (hu : Summable (fun n : ℕ ↦ ‖u n‖)) (n : ℕ) :
    (ell1OfSeq u hu).ofConv (Multiplicative.ofAdd n) = u n := rfl

private lemma ofConv_mul_eq_sum_range (a b : MonoidLpOneAlgebra ℂ (Multiplicative ℕ)) (n : ℕ) :
    (a * b).ofConv (Multiplicative.ofAdd n) =
      ∑ k ∈ Finset.range (n + 1),
        a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k)) := by
  rw [MonoidLpOneAlgebra.ofConv_mul_apply]
  let f : {p : ℕ × ℕ // p.1 + p.2 = n} →
      {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = Multiplicative.ofAdd n} :=
    fun p ↦ ⟨(Multiplicative.ofAdd p.1.1, Multiplicative.ofAdd p.1.2), by
      rw [← ofAdd_add, p.2]⟩
  let g : {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = Multiplicative.ofAdd n} →
      {p : ℕ × ℕ // p.1 + p.2 = n} :=
    fun p ↦ ⟨(Multiplicative.toAdd p.1.1, Multiplicative.toAdd p.1.2), by
      simpa using congrArg Multiplicative.toAdd p.2⟩
  let e : {p : ℕ × ℕ // p.1 + p.2 = n} ≃
      {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = Multiplicative.ofAdd n} :=
    { toFun := f
      invFun := g
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
  have he_sum : (∑' p : {p : Multiplicative ℕ × Multiplicative ℕ //
        p.1 * p.2 = Multiplicative.ofAdd n}, a.ofConv p.1.1 * b.ofConv p.1.2) =
      ∑' q : {p : ℕ × ℕ // p.1 + p.2 = n},
        a.ofConv (Multiplicative.ofAdd q.1.1) * b.ofConv (Multiplicative.ofAdd q.1.2) :=
    (e.tsum_eq (fun p ↦ a.ofConv p.1.1 * b.ofConv p.1.2)).symm
  rw [he_sum]
  have hf_sum : (∑' q : {p : ℕ × ℕ // p.1 + p.2 = n},
      a.ofConv (Multiplicative.ofAdd q.1.1) * b.ofConv (Multiplicative.ofAdd q.1.2)) =
      ∑ k ∈ Finset.range (n + 1),
        a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k)) := by
    let e_fin : Fin (n + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = n} :=
      { toFun := fun k ↦ ⟨(k.1, n - k.1), Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)⟩
        invFun := fun q ↦ ⟨q.1.1, Nat.lt_succ_of_le (by omega : q.1.1 ≤ n)⟩
        left_inv := fun k ↦ Fin.ext rfl
        right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by ext <;> simp; omega }
    rw [← e_fin.tsum_eq, tsum_fintype]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k))) (n + 1)
  exact hf_sum

private noncomputable def diskEvalCLM (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) :
    MonoidLpOneAlgebra ℂ (Multiplicative ℕ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k
      map_add' := fun a b ↦ by
        have ha : Summable (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) * ξ ^ k) := by
          refine Summable.of_norm_bounded ((Equiv.summable_iff (f := fun m ↦ ‖a.ofConv m‖)
            Multiplicative.toAdd).mp (MonoidLpOneAlgebra.summable_norm_ofConv a)) fun k ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
        have hb : Summable (fun k : ℕ ↦ b.ofConv (Multiplicative.ofAdd k) * ξ ^ k) := by
          refine Summable.of_norm_bounded ((Equiv.summable_iff (f := fun m ↦ ‖b.ofConv m‖)
            Multiplicative.toAdd).mp (MonoidLpOneAlgebra.summable_norm_ofConv b)) fun k ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
        simp only [MonoidLpOneAlgebra.ofConv_add_apply, add_mul]
        exact ha.tsum_add hb
      map_smul' := fun c a ↦ by
        simp only [MonoidLpOneAlgebra.ofConv_smul_apply, RingHom.id_apply, mul_assoc,
          tsum_mul_left, smul_eq_mul] }
    1 fun a ↦ by
      have ha : Summable (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) * ξ ^ k) := by
        refine Summable.of_norm_bounded ((Equiv.summable_iff (f := fun m ↦ ‖a.ofConv m‖)
          Multiplicative.toAdd).mp (MonoidLpOneAlgebra.summable_norm_ofConv a)) fun k ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
      have hna : Summable (fun k : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd k) * ξ ^ k‖) :=
        ha.norm
      have hnb : Summable (fun k : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd k)‖) :=
        (Equiv.summable_iff (f := fun m ↦ ‖a.ofConv m‖) Multiplicative.toAdd).mp
          (MonoidLpOneAlgebra.summable_norm_ofConv a)
      calc ‖∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k‖
          ≤ ∑' k : ℕ, ‖a.ofConv (Multiplicative.ofAdd k) * ξ ^ k‖ := norm_tsum_le_tsum_norm hna
        _ ≤ ∑' k : ℕ, ‖a.ofConv (Multiplicative.ofAdd k)‖ :=
            hasSum_le (fun k ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ))
              hna.hasSum hnb.hasSum
        _ = ‖a‖ := by
            rw [← MonoidLpOneAlgebra.tsum_norm_ofConv a]
            exact (Equiv.tsum_eq Multiplicative.toAdd _).symm
        _ = 1 * ‖a‖ := (one_mul _).symm

private lemma diskEvalCLM_apply (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1)
    (a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ)) :
    diskEvalCLM ξ hξ a = ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k := rfl

private lemma diskEvalCLM_single (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) (n : ℕ) (c : ℂ) :
    diskEvalCLM ξ hξ (MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) c) = c * ξ ^ n := by
  rw [diskEvalCLM_apply, tsum_eq_single n]
  · simp
  · intro k hk
    have hne : Multiplicative.ofAdd k ≠ Multiplicative.ofAdd n := by
      intro heq; exact hk (congrArg Multiplicative.toAdd heq)
    rw [MonoidLpOneAlgebra.ofConv_single_of_ne c hne, zero_mul]

private noncomputable def diskEvalCharacter (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1) :
    WeakDual.characterSpace ℂ (MonoidLpOneAlgebra ℂ (Multiplicative ℕ)) :=
  ⟨(diskEvalCLM ξ hξ : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) →L[ℂ] ℂ), by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, fun a b ↦ ?_⟩
    · change diskEvalCLM ξ hξ (MonoidLpOneAlgebra.single (Multiplicative.ofAdd 0) 1) = 1
      rw [diskEvalCLM_single, pow_zero, mul_one]
    · have hfa : Summable (fun k : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd k) * ξ ^ k‖) := by
        have ha_norm : Summable (fun k : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd k)‖) :=
          (Equiv.summable_iff (f := fun m ↦ ‖a.ofConv m‖) Multiplicative.toAdd).mp
            (MonoidLpOneAlgebra.summable_norm_ofConv a)
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ha_norm
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
      have hfb : Summable (fun k : ℕ ↦ ‖b.ofConv (Multiplicative.ofAdd k) * ξ ^ k‖) := by
        have hb_norm : Summable (fun k : ℕ ↦ ‖b.ofConv (Multiplicative.ofAdd k)‖) :=
          (Equiv.summable_iff (f := fun m ↦ ‖b.ofConv m‖) Multiplicative.toAdd).mp
            (MonoidLpOneAlgebra.summable_norm_ofConv b)
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hb_norm
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
      have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfa hfb
      change (∑' n : ℕ, (a * b).ofConv (Multiplicative.ofAdd n) * ξ ^ n) =
        (∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k) *
          (∑' k : ℕ, b.ofConv (Multiplicative.ofAdd k) * ξ ^ k)
      rw [hcp]
      congr 1; ext n
      rw [ofConv_mul_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      rw [show ξ ^ n = ξ ^ k * ξ ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
      ring⟩

private lemma character_eq_diskEval
    (φ : WeakDual.characterSpace ℂ (MonoidLpOneAlgebra ℂ (Multiplicative ℕ))) :
    let e₁ := MonoidLpOneAlgebra.single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ)
    ‖φ e₁‖ ≤ 1 ∧
      ∀ a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ),
        φ a = ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * (φ e₁) ^ k := by
  intro e₁
  have hnorm : ‖φ e₁‖ ≤ 1 := by
    simpa [e₁, MonoidLpOneAlgebra.norm_single] using
      AlgHom.norm_apply_le_self (WeakDual.CharacterSpace.toAlgHom φ) e₁
  refine ⟨hnorm, fun a ↦ ?_⟩
  have hhas : HasSum (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) * (φ e₁) ^ k) (φ a) := by
    have ha_sum := (MonoidLpOneAlgebra.hasSum_single a).mapL (WeakDual.CharacterSpace.toCLM φ)
    have ha_nat : HasSum (fun k : ℕ ↦ φ (MonoidLpOneAlgebra.single (Multiplicative.ofAdd k)
        (a.ofConv (Multiplicative.ofAdd k)))) (φ a) :=
      (Equiv.hasSum_iff (f := fun m ↦ φ (MonoidLpOneAlgebra.single m (a.ofConv m)))
        Multiplicative.toAdd).mp ha_sum
    refine ha_nat.congr_fun fun k ↦ ?_
    have hpow : MonoidLpOneAlgebra.single (Multiplicative.ofAdd k) (1 : ℂ) = e₁ ^ k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, ← ih, MonoidLpOneAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    have hsm : MonoidLpOneAlgebra.single (Multiplicative.ofAdd k)
        (a.ofConv (Multiplicative.ofAdd k)) =
        a.ofConv (Multiplicative.ofAdd k) • e₁ ^ k := by
      rw [← hpow, ← MonoidLpOneAlgebra.single_smul, mul_one]
    change _ = φ (MonoidLpOneAlgebra.single (Multiplicative.ofAdd k)
      (a.ofConv (Multiplicative.ofAdd k)))
    rw [hsm, map_smul, smul_eq_mul, map_pow]
  exact hhas.tsum_eq.symm

/-- **Causal $\ell^1(\mathbb{N}, \mathbb{C})$ Paley–Wiener (Wiener–Lévy / Gelfand) unit theorem**:
an element `a` of `MonoidLpOneAlgebra ℂ (Multiplicative ℕ)` is invertible in $\ell^1(\mathbb{N},
\mathbb{C})$ if and only if its closed-disk generating function $\sum_{k=0}^\infty a_k \xi^k$ has
no zeros on $\|\xi\| \le 1$. -/
theorem isUnit_ell1_iff_forall_disk_ne_zero (a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ)) :
    IsUnit a ↔ ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
      (∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k) ≠ 0 := by
  constructor
  · intro ha ξ hξ
    have hmem := ha.map (WeakDual.CharacterSpace.toAlgHom (diskEvalCharacter ξ hξ))
    exact hmem.ne_zero
  · intro hne
    by_contra hnu
    have hspan : Ideal.span (Set.range fun _ : Fin 1 ↦ a) ≠ ⊤ := by
      simpa [Set.range_const, Ideal.span_singleton_eq_top] using hnu
    obtain ⟨φ, hφ⟩ :=
      (BanachAlgebra.ideal_span_ne_top_iff_exists_character_apply_eq_zero (fun _ : Fin 1 ↦ a)).mp
        hspan
    obtain ⟨hξ, heval⟩ := character_eq_diskEval φ
    have h0 : φ a = 0 := hφ 0
    rw [heval a] at h0
    exact hne _ hξ h0

private lemma hasSum_ite_eq_zero_mul (z ξ : ℂ) :
    HasSum (fun k : ℕ ↦ (if k = 0 then z else 0) * ξ ^ k) z := by
  refine (hasSum_ite_eq 0 z).congr_fun fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk]

private lemma summable_norm_ite_eq_zero_mul (z ξ : ℂ) :
    Summable (fun k : ℕ ↦ ‖(if k = 0 then z else 0) * ξ ^ k‖) := by
  refine (hasSum_ite_eq 0 ‖z‖).summable.congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk]

/-- Sufficiency half of Repaired Theorem 1 for arbitrary $\ell^1$-summable FLMM weights `w`: if
`z ≠ 0` is outside the image of the closed unit disk under $\delta(\xi) = \sum_{k=0}^\infty w_k
\xi^k$, then `z ∈ flmmStabilityRegion w`. -/
theorem mem_flmmStabilityRegion_of_forall_closedDisk_ne {w : ℕ → ℝ}
    (hw : Summable (fun k : ℕ ↦ |w k|)) {z : ℂ} (hz0 : z ≠ 0)
    (hne : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → (∑' k : ℕ, (w k : ℂ) * ξ ^ k) ≠ z) :
    z ∈ flmmStabilityRegion w := by
  let a₀ : ℕ → ℂ := fun k ↦ (w k : ℂ) - if k = 0 then z else 0
  have ha₀ : Summable (fun k : ℕ ↦ ‖a₀ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hw.add (summable_norm_ite_eq_zero_mul z 1))
    dsimp [a₀]
    calc ‖(w k : ℂ) - if k = 0 then z else 0‖
        ≤ ‖(w k : ℂ)‖ + ‖if k = 0 then z else 0‖ := norm_sub_le _ _
      _ = |w k| + ‖(if k = 0 then z else 0) * (1 : ℂ) ^ k‖ := by simp [Complex.norm_real]
  let a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) := ell1OfSeq a₀ ha₀
  have ha_unit : IsUnit a := by
    rw [isUnit_ell1_iff_forall_disk_ne_zero]
    intro ξ hξ hzero
    have hsub : (∑' k : ℕ, (w k : ℂ) * ξ ^ k) - z =
        ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * ξ ^ k := by
      have hw_sum : Summable (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) := by
        refine Summable.of_norm_bounded hw fun k ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
      have hz_sum := hasSum_ite_eq_zero_mul z ξ
      rw [(hw_sum.hasSum.sub hz_sum).tsum_eq.symm]
      refine tsum_congr fun k ↦ ?_
      rw [ofConv_ell1OfSeq]
      dsimp [a₀]
      ring
    rw [← hsub, sub_eq_zero] at hzero
    exact hne ξ hξ hzero
  obtain ⟨u, hu⟩ := ha_unit
  let b : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) := (u⁻¹).val
  have hba : b * a = 1 := by rw [← hu]; exact Units.inv_mul u
  have ha0_nz : a₀ 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) ↦
      x.ofConv (1 : Multiplicative ℕ)) hba
    rw [MonoidLpOneAlgebra.ofConv_one_one, MonoidLpOneAlgebra.ofConv_mul_apply] at h1
    have hprod0 : (∑' p : {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = 1},
        b.ofConv p.1.1 * a.ofConv p.1.2) = 0 := by
      refine (tsum_congr fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_).trans tsum_zero
      have hadd : Multiplicative.toAdd x + Multiplicative.toAdd y = 0 := by
        simpa using congrArg Multiplicative.toAdd hxy
      have hy0 : Multiplicative.toAdd y = 0 := by omega
      have ha_zero : a.ofConv y = 0 := by
        have hy_eq : y = Multiplicative.ofAdd 0 := by
          apply Multiplicative.toAdd.injective; simpa using hy0
        rw [hy_eq, ofConv_ell1OfSeq, h0]
      rw [ha_zero, mul_zero]
    rw [hprod0] at h1
    exact zero_ne_one h1
  have hwz_nz : (w 0 : ℂ) - z ≠ 0 := by simpa [a₀] using ha0_nz
  refine ⟨hz0, fun y₀ ↦ ⟨?_, ?_⟩⟩
  · let c : ℂ := ((w 0 : ℂ) - z) * y₀
    let y : ℕ → ℂ := fun n ↦ c * b.ofConv (Multiplicative.ofAdd n)
    refine ⟨y, ?_, ?_⟩
    · have hb0 : b.ofConv (Multiplicative.ofAdd 0) * a.ofConv (Multiplicative.ofAdd 0) = 1 := by
        have h1 := congrArg (fun x : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) ↦
          x.ofConv (1 : Multiplicative ℕ)) hba
        rw [MonoidLpOneAlgebra.ofConv_one_one, MonoidLpOneAlgebra.ofConv_mul_apply] at h1
        have hsing : (∑' p : {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = 1},
            b.ofConv p.1.1 * a.ofConv p.1.2) =
            b.ofConv (Multiplicative.ofAdd 0) * a.ofConv (Multiplicative.ofAdd 0) := by
          let p₀ : {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = 1} :=
            ⟨((1 : Multiplicative ℕ), (1 : Multiplicative ℕ)), mul_one 1⟩
          refine tsum_eq_single p₀ fun ⟨⟨x, y⟩, hxy⟩ hp ↦ ?_
          exfalso; apply hp
          have hadd : Multiplicative.toAdd x + Multiplicative.toAdd y = 0 := by
            simpa using congrArg Multiplicative.toAdd hxy
          have hx0 : x = 1 := by
            apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd x = 0
            omega
          have hy0 : y = 1 := by
            apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd y = 0
            omega
          exact Subtype.ext (Prod.ext hx0 hy0)
        rwa [hsing] at h1
      dsimp [y, c]
      have ha0_eq : a.ofConv (Multiplicative.ofAdd 0) = (w 0 : ℂ) - z := by
        rw [ofConv_ell1OfSeq]; simp [a₀]
      rw [ha0_eq] at hb0
      calc ((w 0 : ℂ) - z) * y₀ * b.ofConv (Multiplicative.ofAdd 0)
          = (b.ofConv (Multiplicative.ofAdd 0) * ((w 0 : ℂ) - z)) * y₀ := by ring
        _ = 1 * y₀ := by rw [hb0]
        _ = y₀ := one_mul y₀
    · intro n hn
      have hconv0 : (∑ k ∈ Finset.range (n + 1), a₀ k * b.ofConv (Multiplicative.ofAdd (n - k))) =
          0 := by
        have hab_one : a * b = 1 := by rw [mul_comm]; exact hba
        have hn1 : Multiplicative.ofAdd n ≠ (1 : Multiplicative ℕ) := by
          intro heq
          have hadd := congrArg Multiplicative.toAdd heq
          simp at hadd; omega
        have hcomp : (a * b).ofConv (Multiplicative.ofAdd n) = 0 := by
          rw [hab_one, MonoidLpOneAlgebra.ofConv_one_of_ne hn1]
        rw [ofConv_mul_eq_sum_range] at hcomp
        change (∑ k ∈ Finset.range (n + 1), a₀ k * b.ofConv (Multiplicative.ofAdd (n - k))) = 0
          at hcomp
        exact hcomp
      have hsplit_a : (∑ k ∈ Finset.range (n + 1),
            a₀ k * b.ofConv (Multiplicative.ofAdd (n - k))) =
          (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k))) -
            z * b.ofConv (Multiplicative.ofAdd n) := by
        have hz_sing : z * b.ofConv (Multiplicative.ofAdd n) =
            ∑ k ∈ Finset.range (n + 1),
              (if k = 0 then z else 0) * b.ofConv (Multiplicative.ofAdd (n - k)) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [hk]
          · intro h0; exfalso; apply h0; exact Finset.mem_range.mpr (by omega)
        calc (∑ k ∈ Finset.range (n + 1), a₀ k * b.ofConv (Multiplicative.ofAdd (n - k)))
            = ∑ k ∈ Finset.range (n + 1),
                ((w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k)) -
                  (if k = 0 then z else 0) * b.ofConv (Multiplicative.ofAdd (n - k))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp [a₀]; ring
          _ = (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k))) -
                ∑ k ∈ Finset.range (n + 1),
                  (if k = 0 then z else 0) * b.ofConv (Multiplicative.ofAdd (n - k)) :=
              Finset.sum_sub_distrib
                (f := fun k ↦ (w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k)))
                (g := fun k ↦ (if k = 0 then z else 0) * b.ofConv (Multiplicative.ofAdd (n - k)))
          _ = (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k))) -
                z * b.ofConv (Multiplicative.ofAdd n) := by rw [← hz_sing]
      rw [hsplit_a, sub_eq_zero] at hconv0
      have hmul := congrArg (c * ·) hconv0
      rw [Finset.mul_sum] at hmul
      dsimp [y]
      calc (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * (c * b.ofConv (Multiplicative.ofAdd (n - k))))
          = ∑ k ∈ Finset.range (n + 1),
              c * ((w k : ℂ) * b.ofConv (Multiplicative.ofAdd (n - k))) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = c * (z * b.ofConv (Multiplicative.ofAdd n)) := hmul
        _ = z * (c * b.ofConv (Multiplicative.ofAdd n)) := by ring
  · intro y hy
    let c : ℂ := ((w 0 : ℂ) - z) * y₀
    have hy_eq : ∀ n : ℕ, y n = c * b.ofConv (Multiplicative.ofAdd n) := by
      intro n
      have hconv_ay : ∀ m : ℕ,
          (∑ k ∈ Finset.range (m + 1), a₀ k * y (m - k)) = if m = 0 then c else 0 := by
        intro m
        rcases m with _ | m
        · simp [a₀, c, hy.1]
        · rw [ite_eq_right (Nat.succ_ne_zero m)]
          have hstep := hy.2 (m + 1) (by omega)
          have hdiff : (∑ k ∈ Finset.range (m + 2), a₀ k * y (m + 1 - k)) =
              (∑ k ∈ Finset.range (m + 2), (w k : ℂ) * y (m + 1 - k)) - z * y (m + 1) := by
            have hz_sing : z * y (m + 1) =
                ∑ k ∈ Finset.range (m + 2), (if k = 0 then z else 0) * y (m + 1 - k) := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro k _ hk; simp [hk]
              · intro h0; exfalso; apply h0; exact Finset.mem_range.mpr (by omega)
            rw [hz_sing, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [a₀]; ring
          rw [hdiff, hstep, sub_self]
      have hsum_ba : y n = ∑ j ∈ Finset.range (n + 1),
          b.ofConv (Multiplicative.ofAdd j) *
            (∑ k ∈ Finset.range (n - j + 1), a₀ k * y (n - j - k)) := by
        have hswap : (∑ j ∈ Finset.range (n + 1), b.ofConv (Multiplicative.ofAdd j) *
            ∑ k ∈ Finset.range (n - j + 1), a₀ k * y (n - j - k)) =
            ∑ m ∈ Finset.range (n + 1),
              (∑ j ∈ Finset.range (m + 1), b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j)) *
                y (n - m) := by
          have hL : (∑ j ∈ Finset.range (n + 1), b.ofConv (Multiplicative.ofAdd j) *
              ∑ k ∈ Finset.range (n - j + 1), a₀ k * y (n - j - k)) =
              ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)),
                b.ofConv (Multiplicative.ofAdd p.1) * a₀ p.2 * y (n - (p.1 + p.2)) := by
            have heq_in : ∀ j ∈ Finset.range (n + 1),
                b.ofConv (Multiplicative.ofAdd j) *
                  ∑ k ∈ Finset.range (n - j + 1), a₀ k * y (n - j - k) =
                ∑ k ∈ Finset.range (n - j + 1),
                  b.ofConv (Multiplicative.ofAdd j) * a₀ k * y (n - (j + k)) := by
              intro j _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Nat.sub_add_eq, mul_assoc]
            rw [Finset.sum_congr rfl heq_in, Finset.sum_sigma']
          have hR : (∑ m ∈ Finset.range (n + 1),
              (∑ j ∈ Finset.range (m + 1), b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j)) *
                y (n - m)) =
              ∑ q ∈ (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (m + 1)),
                b.ofConv (Multiplicative.ofAdd q.2) * a₀ (q.1 - q.2) * y (n - q.1) := by
            have heq_in : ∀ m ∈ Finset.range (n + 1),
                (∑ j ∈ Finset.range (m + 1), b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j)) *
                  y (n - m) =
                ∑ j ∈ Finset.range (m + 1),
                  b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j) * y (n - m) := by
              intro m _
              rw [Finset.sum_mul]
            rw [Finset.sum_congr rfl heq_in, Finset.sum_sigma']
          rw [hL, hR]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
          · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            omega
          · cases p₁; cases p₂
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            rcases h with ⟨h1, rfl⟩
            congr 1; omega
          · simp only [Finset.mem_sigma, Finset.mem_range] at hq
            refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · refine Sigma.ext ?_ ?_
              · simp; omega
              · simp
          · rw [Nat.add_sub_cancel_left]
        rw [hswap]
        have hzero_term : ∑ m ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (m + 1), b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j)) *
              y (n - m) =
            (∑ j ∈ Finset.range 1, b.ofConv (Multiplicative.ofAdd j) * a₀ (0 - j)) * y (n - 0) := by
          refine Finset.sum_eq_single 0 ?_ ?_
          · intro m hm hm0
            have hm_ne : Multiplicative.ofAdd m ≠ (1 : Multiplicative ℕ) := by
              intro heq; exact hm0 (by simpa using congrArg Multiplicative.toAdd heq)
            have hba_m : (b * a).ofConv (Multiplicative.ofAdd m) = 0 := by
              rw [hba, MonoidLpOneAlgebra.ofConv_one_of_ne hm_ne]
            rw [ofConv_mul_eq_sum_range] at hba_m
            change (∑ j ∈ Finset.range (m + 1),
              b.ofConv (Multiplicative.ofAdd j) * a₀ (m - j)) = 0 at hba_m
            rw [hba_m, zero_mul]
          · intro h0; exfalso; apply h0; exact Finset.mem_range.mpr (Nat.succ_pos n)
        have hba_0 : (b * a).ofConv (Multiplicative.ofAdd 0) = 1 := by
          rw [hba]; exact MonoidLpOneAlgebra.ofConv_one_one
        rw [ofConv_mul_eq_sum_range] at hba_0
        change (∑ j ∈ Finset.range 1, b.ofConv (Multiplicative.ofAdd j) * a₀ (0 - j)) = 1 at hba_0
        rw [hzero_term, hba_0, one_mul, Nat.sub_zero]
      rw [hsum_ba]
      refine (Finset.sum_eq_single n ?_ ?_).trans ?_
      · intro j hj hjn
        have hnj : n - j ≠ 0 := by rw [Finset.mem_range] at hj; omega
        rw [hconv_ay (n - j), ite_eq_right hnj, mul_zero]
      · intro hn_mem; exfalso; apply hn_mem; exact Finset.mem_range.mpr (Nat.lt_succ_self n)
      · rw [Nat.sub_self, hconv_ay 0, ite_eq_left rfl, mul_comm]
    have hb_tend : Tendsto (fun n : ℕ ↦ b.ofConv (Multiplicative.ofAdd n)) atTop (𝓝 0) :=
      ((Equiv.summable_iff (f := fun m ↦ ‖b.ofConv m‖) Multiplicative.toAdd).mp
        (MonoidLpOneAlgebra.summable_norm_ofConv b)).of_norm.tendsto_atTop_zero
    have hy_eq_fun : y = fun n : ℕ ↦ c * b.ofConv (Multiplicative.ofAdd n) := funext hy_eq
    simpa [hy_eq_fun] using hb_tend.const_mul c

/-- For any weights `w`, if there is `ξ₀ : ℂ` with `‖ξ₀‖ < 1` such that `∑_{k=0}^∞ w_k ξ₀^k = z`,
then `z ∉ flmmStabilityRegion w`. -/
private theorem not_mem_flmmStabilityRegion_of_lt_one {w : ℕ → ℝ}
    (hw : Summable (fun k : ℕ ↦ |w k|)) {z ξ₀ : ℂ} (hξ₀ : ‖ξ₀‖ < 1)
    (hgen : (∑' k : ℕ, (w k : ℂ) * ξ₀ ^ k) = z) :
    z ∉ flmmStabilityRegion w := by
  intro hz
  have hw0z : (w 0 : ℂ) ≠ z := mem_flmmStabilityRegion_imp_ne_w0 hz
  obtain ⟨y, hy⟩ := (hz.2 1).1
  have hy_lim : Tendsto y atTop (𝓝 0) := (hz.2 1).2 y hy
  obtain ⟨M, hM⟩ := bounded_of_tendsto_zero hy_lim
  have hy_sum : Summable (fun n : ℕ ↦ ‖y n * ξ₀ ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg ξ₀) hξ₀).mul_left M)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg ξ₀) n)
  let a₀ : ℕ → ℂ := fun k ↦ (w k : ℂ) - if k = 0 then z else 0
  have ha₀_sum : Summable (fun k : ℕ ↦ ‖a₀ k * ξ₀ ^ k‖) := by
    have hpow : Summable (fun k : ℕ ↦ ‖(w k : ℂ) * ξ₀ ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ₀.le)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hpow.add (summable_norm_ite_eq_zero_mul z ξ₀))
    rw [norm_mul]
    calc ‖a₀ k‖ * ‖ξ₀ ^ k‖
        ≤ (‖(w k : ℂ)‖ + ‖if k = 0 then z else 0‖) * ‖ξ₀ ^ k‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ = ‖(w k : ℂ) * ξ₀ ^ k‖ + ‖(if k = 0 then z else 0) * ξ₀ ^ k‖ := by
          rw [norm_mul, norm_mul]; ring
  have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha₀_sum hy_sum
  have htsum_a : (∑' k : ℕ, a₀ k * ξ₀ ^ k) = 0 := by
    have hw_sum : Summable (fun k : ℕ ↦ (w k : ℂ) * ξ₀ ^ k) := by
      refine Summable.of_norm_bounded hw fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ₀.le)
    have hz_sum := hasSum_ite_eq_zero_mul z ξ₀
    rw [show (fun k : ℕ ↦ a₀ k * ξ₀ ^ k) =
        fun k ↦ (w k : ℂ) * ξ₀ ^ k - (if k = 0 then z else 0) * ξ₀ ^ k by
      ext k; dsimp [a₀]; ring, (hw_sum.hasSum.sub hz_sum).tsum_eq, hgen, sub_self]
  rw [htsum_a, zero_mul] at hcp
  have hterm : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a₀ k * ξ₀ ^ k * (y (n - k) * ξ₀ ^ (n - k))) =
      ((w 0 : ℂ) - z) * 1 := by
    rw [tsum_eq_single 0]
    · simp [a₀, hy.1]
    · intro n hn
      have hpos : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn
      have hsum_ay : (∑ k ∈ Finset.range (n + 1), a₀ k * y (n - k)) = 0 := by
        have hstep := hy.2 n hpos
        have hz_sing : z * y n =
            ∑ k ∈ Finset.range (n + 1), (if k = 0 then z else 0) * y (n - k) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [hk]
          · intro h0; exfalso; apply h0; exact Finset.mem_range.mpr (by omega)
        calc ∑ k ∈ Finset.range (n + 1), a₀ k * y (n - k)
            = ∑ k ∈ Finset.range (n + 1), ((w k : ℂ) * y (n - k) -
                (if k = 0 then z else 0) * y (n - k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [a₀]; ring
          _ = (∑ k ∈ Finset.range (n + 1), (w k : ℂ) * y (n - k)) - z * y n := by
              rw [Finset.sum_sub_distrib, ← hz_sing]
          _ = 0 := sub_eq_zero.mpr hstep
      have hfact : (∑ k ∈ Finset.range (n + 1), a₀ k * ξ₀ ^ k * (y (n - k) * ξ₀ ^ (n - k))) =
          (∑ k ∈ Finset.range (n + 1), a₀ k * y (n - k)) * ξ₀ ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
        rw [show ξ₀ ^ n = ξ₀ ^ k * ξ₀ ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
        ring
      rw [hfact, hsum_ay, zero_mul]
  rw [hterm, mul_one] at hcp
  exact hw0z (sub_eq_zero.mp hcp.symm)

private lemma abs_grunwaldWeight_antitone {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∀ k ≥ 1, |grunwaldWeight β (k + 1)| ≤ |grunwaldWeight β k| := by
  intro k hk
  rw [grunwaldWeight_succ, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_le]
  have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
  have hdiv_pos : 0 ≤ (β + 1) / ((k : ℝ) + 1) := by positivity
  have hdiv_le : (β + 1) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma grunwald_abel_factor {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {ξ₀ : ℂ}
    (hξ₀ : ‖ξ₀‖ = 1) (hne1 : ξ₀ ≠ 1) :
    ∃ q : ℕ → ℂ, Summable (fun j : ℕ ↦ ‖q j‖) ∧
      q 0 = (grunwaldWeight β 0 : ℂ) - (1 - ξ₀) ^ (β : ℂ) ∧
      ∀ j : ℕ, q (j + 1) - ξ₀⁻¹ * q j = (grunwaldWeight β (j + 1) : ℂ) := by
  have hξ0_ne : ξ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ₀; norm_num at hξ₀
  let q : ℕ → ℂ := fun j ↦ -∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)
  have hsum_tail : ∀ j : ℕ,
      Summable (fun m : ℕ ↦ (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) := by
    intro j
    have hg : Summable (fun k : ℕ ↦ |grunwaldWeight β k|) :=
      summable_abs_grunwaldWeight hβ₀.le hβ₁
    refine Summable.of_norm_bounded ((summable_nat_add_iff (j + 1)).mpr hg) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hξ₀, one_pow, mul_one]
    exact le_of_eq (by rw [add_comm m (j + 1)])
  have hq_rec : ∀ j : ℕ, q (j + 1) - ξ₀⁻¹ * q j = (grunwaldWeight β (j + 1) : ℂ) := by
    intro j
    have hsplit : (∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) =
        (grunwaldWeight β (j + 1) : ℂ) * ξ₀ +
          ξ₀ * ∑' m : ℕ, (grunwaldWeight β (j + 2 + m) : ℂ) * ξ₀ ^ (m + 1) := by
      rw [(hsum_tail j).tsum_eq_zero_add, add_zero, pow_one]
      congr 1
      rw [← (hsum_tail (j + 1)).tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [pow_succ', show j + 1 + (m + 1) = j + 2 + m by omega]; ring
    dsimp [q]
    rw [show j + 1 + 1 = j + 2 by omega, hsplit]
    field_simp [hξ0_ne]
    ring
  have hq0 : q 0 = (grunwaldWeight β 0 : ℂ) - (1 - ξ₀) ^ (β : ℂ) := by
    have hdisk := (hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ₀.le).tsum_eq
    have hsum0 : Summable (fun k : ℕ ↦ (grunwaldWeight β k : ℂ) * ξ₀ ^ k) :=
      summable_grunwaldWeight_closedDisk hβ₀.le hβ₁ hξ₀.le
    rw [hsum0.tsum_eq_zero_add, pow_zero, mul_one] at hdisk
    have htail_eq : (∑' m : ℕ, (grunwaldWeight β (0 + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) =
        (1 - ξ₀) ^ (β : ℂ) - (grunwaldWeight β 0 : ℂ) := by
      rw [← hdisk, add_sub_cancel_left]
      refine tsum_congr fun m ↦ ?_
      rw [show 0 + 1 + m = m + 1 by omega]
    dsimp [q]
    rw [htail_eq, neg_sub]
  have hq_bound : ∀ j : ℕ, ‖q j‖ ≤ (2 / ‖1 - ξ₀‖) * |grunwaldWeight β (j + 1)| := by
    intro j
    have h1ξ : 1 - ξ₀ ≠ 0 := sub_ne_zero.mpr hne1.symm
    have hnorm_pos : 0 < ‖1 - ξ₀‖ := norm_pos_iff.mpr h1ξ
    have hsum_diff : (1 - ξ₀) * q j =
        -(grunwaldWeight β (j + 1) : ℂ) * ξ₀ +
          ∑' m : ℕ,
            ((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
              ξ₀ ^ (m + 2) := by
      have hterm1 := (hsum_tail j).tsum_eq_zero_add
      have hshift : ξ₀ * (∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) =
          ∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 2) := by
        rw [← (hsum_tail j).tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [pow_succ']; ring
      have hsub_sum : (∑' m : ℕ, (grunwaldWeight β (j + 2 + m) : ℂ) * ξ₀ ^ (m + 2)) -
          (∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 2)) =
          ∑' m : ℕ,
            ((grunwaldWeight β (j + 2 + m) : ℂ) - (grunwaldWeight β (j + 1 + m) : ℂ)) *
              ξ₀ ^ (m + 2) := by
        have hs2 : Summable (fun m : ℕ ↦ (grunwaldWeight β (j + 2 + m) : ℂ) * ξ₀ ^ (m + 2)) := by
          have := (hsum_tail (j + 1)).mul_left ξ₀
          refine this.congr fun m ↦ ?_
          rw [pow_succ']; ring
        have hs1 : Summable (fun m : ℕ ↦ (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 2)) :=
          ((hsum_tail j).mul_left ξ₀).congr fun m ↦ by rw [pow_succ']; ring
        rw [← hs2.tsum_sub hs1]
        refine tsum_congr fun m ↦ ?_; ring
      have hreidx : (∑' m : ℕ, (grunwaldWeight β (j + 1 + (m + 1)) : ℂ) * ξ₀ ^ (m + 1 + 1)) =
          ∑' m : ℕ, (grunwaldWeight β (j + 2 + m) : ℂ) * ξ₀ ^ (m + 2) :=
        tsum_congr fun m ↦ by rw [show j + 1 + (m + 1) = j + 2 + m by omega]
      calc (1 - ξ₀) * q j
          = -(∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) +
              ξ₀ * (∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 1)) := by
            dsimp [q]; ring
        _ = -((grunwaldWeight β (j + 1) : ℂ) * ξ₀ ^ (0 + 1) +
              ∑' m : ℕ, (grunwaldWeight β (j + 2 + m) : ℂ) * ξ₀ ^ (m + 2)) +
              ∑' m : ℕ, (grunwaldWeight β (j + 1 + m) : ℂ) * ξ₀ ^ (m + 2) := by
            rw [hshift, hterm1, add_zero, hreidx]
        _ = -(grunwaldWeight β (j + 1) : ℂ) * ξ₀ +
              ∑' m : ℕ,
                ((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
                  ξ₀ ^ (m + 2) := by
            rw [pow_one, show -(grunwaldWeight β (j + 1) : ℂ) * ξ₀ +
                ∑' m : ℕ,
                  ((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
                    ξ₀ ^ (m + 2) =
                -(grunwaldWeight β (j + 1) : ℂ) * ξ₀ -
                  ∑' m : ℕ,
                    ((grunwaldWeight β (j + 2 + m) : ℂ) - (grunwaldWeight β (j + 1 + m) : ℂ)) *
                      ξ₀ ^ (m + 2) by
              rw [sub_eq_add_neg, ← tsum_neg]
              congr 1; refine tsum_congr fun m ↦ ?_; ring]
            rw [← hsub_sum]; ring
    have htele_sum : HasSum (fun m : ℕ ↦ |grunwaldWeight β (j + 1 + m)| -
          |grunwaldWeight β (j + 2 + m)|) |grunwaldWeight β (j + 1)| := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, (∑ m ∈ Finset.range N,
            (|grunwaldWeight β (j + 1 + m)| - |grunwaldWeight β (j + 2 + m)|)) =
            |grunwaldWeight β (j + 1)| - |grunwaldWeight β (j + 1 + N)| := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih, show j + 2 + N = j + 1 + (N + 1) by omega]; ring
        simp_rw [hpart]
        have hg0 : Tendsto (fun N : ℕ ↦ |grunwaldWeight β (j + 1 + N)|) atTop (𝓝 0) :=
          ((summable_nat_add_iff (j + 1)).mpr
            (summable_abs_grunwaldWeight hβ₀.le hβ₁)).tendsto_atTop_zero.congr
            fun N ↦ by rw [add_comm N (j + 1)]
        simpa using tendsto_const_nhds.sub hg0
      · intro m
        rw [show j + 2 + m = j + 1 + m + 1 by omega]
        exact sub_nonneg.mpr (abs_grunwaldWeight_antitone hβ₀ hβ₁ (j + 1 + m) (by omega))
    have hdiff_bound : ∀ m : ℕ,
        ‖((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
            ξ₀ ^ (m + 2)‖ ≤
          |grunwaldWeight β (j + 1 + m)| - |grunwaldWeight β (j + 2 + m)| := by
      intro m
      rw [norm_mul, norm_pow, hξ₀, one_pow, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hsign : ∀ k ≥ 1, grunwaldWeight β k ≤ 0 := by
        intro k hk
        rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
        · rcases k with _ | _ | k
          · omega
          · norm_num
          · simp
        · exact (grunwaldWeight_neg_of_pos hβ₀ hβ_lt hk).le
      have hle1 : grunwaldWeight β (j + 1 + m) ≤ 0 := hsign (j + 1 + m) (by omega)
      have hle2 : grunwaldWeight β (j + 2 + m) ≤ 0 := hsign (j + 2 + m) (by omega)
      have hanti := abs_grunwaldWeight_antitone hβ₀ hβ₁ (j + 1 + m) (by omega)
      rw [show j + 1 + m + 1 = j + 2 + m by omega] at hanti
      rw [abs_of_nonpos hle1, abs_of_nonpos hle2] at hanti ⊢
      have hdiff_le : grunwaldWeight β (j + 1 + m) - grunwaldWeight β (j + 2 + m) ≤ 0 := by
        linarith
      rw [abs_of_nonpos hdiff_le]; linarith
    have hnorm_sum : Summable (fun m : ℕ ↦
        ‖((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
          ξ₀ ^ (m + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_bound htele_sum.summable
    have htsum_le : ‖∑' m : ℕ,
        ((grunwaldWeight β (j + 1 + m) : ℂ) - (grunwaldWeight β (j + 2 + m) : ℂ)) *
          ξ₀ ^ (m + 2)‖ ≤ |grunwaldWeight β (j + 1)| := by
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
      exact hasSum_le hdiff_bound hnorm_sum.hasSum htele_sum
    have hprod_le : ‖(1 - ξ₀) * q j‖ ≤ 2 * |grunwaldWeight β (j + 1)| := by
      rw [hsum_diff]
      calc ‖-(grunwaldWeight β (j + 1) : ℂ) * ξ₀ +
            ∑' m : ℕ, ((grunwaldWeight β (j + 1 + m) : ℂ) -
              (grunwaldWeight β (j + 2 + m) : ℂ)) * ξ₀ ^ (m + 2)‖
          ≤ ‖-(grunwaldWeight β (j + 1) : ℂ) * ξ₀‖ +
              ‖∑' m : ℕ, ((grunwaldWeight β (j + 1 + m) : ℂ) -
                (grunwaldWeight β (j + 2 + m) : ℂ)) * ξ₀ ^ (m + 2)‖ := norm_add_le _ _
        _ ≤ |grunwaldWeight β (j + 1)| + |grunwaldWeight β (j + 1)| := by
            gcongr
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hξ₀, mul_one]
        _ = 2 * |grunwaldWeight β (j + 1)| := by ring
    rw [norm_mul] at hprod_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hnorm_pos, mul_comm ‖q j‖]
    exact hprod_le
  refine ⟨q, ?_, hq0, hq_rec⟩
  have hdom := ((summable_nat_add_iff 1).mpr
    (summable_abs_grunwaldWeight hβ₀.le hβ₁)).mul_left (2 / ‖1 - ξ₀‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hdom
  simpa only [add_comm 1 j] using hq_bound j

private lemma tendsto_conv_zero_of_ell1_c0 {q y : ℕ → ℂ} (hq : Summable (fun j : ℕ ↦ ‖q j‖))
    (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), q j * y (n - j)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := bounded_of_tendsto_zero hy
  have hM_nn : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have htail : Tendsto (fun J : ℕ ↦ ∑' j : ℕ, ‖q (j + J)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun j ↦ ‖q j‖)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds
    (div_pos (half_pos hε) (by positivity : 0 < M + 1))))
  have hJ_bound : (∑' j : ℕ, ‖q (j + J)‖) * (M + 1) < ε / 2 := by
    have hlt : ∑' j : ℕ, ‖q (j + J)‖ < (ε / 2) / (M + 1) := hJ J le_rfl
    exact (lt_div_iff₀ (by positivity)).mp hlt
  have hQ_pos : 0 < (∑ j ∈ Finset.range J, ‖q j‖) + 1 := by positivity
  have hy_norm : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hy
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hy_norm.eventually (Iio_mem_nhds
    (div_pos (half_pos hε) hQ_pos)))
  refine eventually_atTop.mpr ⟨J + K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsplit : (∑ j ∈ Finset.range (n + 1), q j * y (n - j)) =
      (∑ j ∈ Finset.range J, q j * y (n - j)) +
        ∑ j ∈ Finset.Ico J (n + 1), q j * y (n - j) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ n + 1)]
  have h1 : ‖∑ j ∈ Finset.range J, q j * y (n - j)‖ < ε / 2 := by
    calc ‖∑ j ∈ Finset.range J, q j * y (n - j)‖
        ≤ ∑ j ∈ Finset.range J, ‖q j * y (n - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range J, ‖q j‖ * ‖y (n - j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j ∈ Finset.range J, ‖q j‖ * ((ε / 2) / ((∑ i ∈ Finset.range J, ‖q i‖) + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < J := Finset.mem_range.mp hj
          have hkn : K ≤ n - j := by omega
          exact mul_le_mul_of_nonneg_left (hK (n - j) hkn).le (norm_nonneg _)
      _ = (∑ j ∈ Finset.range J, ‖q j‖) * ((ε / 2) / ((∑ i ∈ Finset.range J, ‖q i‖) + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ < ((∑ i ∈ Finset.range J, ‖q i‖) + 1) *
            ((ε / 2) / ((∑ i ∈ Finset.range J, ‖q i‖) + 1)) := by
          gcongr
          linarith
      _ = ε / 2 := mul_div_cancel₀ _ hQ_pos.ne'
  have h2 : ‖∑ j ∈ Finset.Ico J (n + 1), q j * y (n - j)‖ < ε / 2 := by
    have hIco : ∑ j ∈ Finset.Ico J (n + 1), ‖q j‖ ≤ ∑' j : ℕ, ‖q (j + J)‖ := by
      have him : Finset.Ico J (n + 1) =
          (Finset.range (n + 1 - J)).map ⟨(· + J), add_left_injective J⟩ := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hJj, hjn⟩; exact ⟨j - J, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [him, Finset.sum_map]
      exact ((summable_nat_add_iff J).mpr hq).sum_le_tsum (Finset.range (n + 1 - J))
        fun _ _ ↦ norm_nonneg _
    calc ‖∑ j ∈ Finset.Ico J (n + 1), q j * y (n - j)‖
        ≤ ∑ j ∈ Finset.Ico J (n + 1), ‖q j * y (n - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ico J (n + 1), ‖q j‖ * ‖y (n - j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j ∈ Finset.Ico J (n + 1), ‖q j‖ * M :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM (n - j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.Ico J (n + 1), ‖q j‖) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' j : ℕ, ‖q (j + J)‖) * (M + 1) := by
          refine mul_le_mul hIco (by linarith) hM_nn ?_
          exact tsum_nonneg fun _ ↦ norm_nonneg _
      _ < ε / 2 := hJ_bound
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma not_mem_flmmStabilityRegion_of_abel_factor {w : ℕ → ℝ} {z ξ₀ : ℂ}
    (hξ₀ : ‖ξ₀‖ = 1) (hq : ∃ q : ℕ → ℂ, Summable (fun j : ℕ ↦ ‖q j‖) ∧
      q 0 = (w 0 : ℂ) - z ∧ ∀ j : ℕ, q (j + 1) - ξ₀⁻¹ * q j = (w (j + 1) : ℂ)) :
    z ∉ flmmStabilityRegion w := by
  intro hz
  have hw0z : (w 0 : ℂ) ≠ z := mem_flmmStabilityRegion_imp_ne_w0 hz
  obtain ⟨q, hq_sum, hq0, hq_rec⟩ := hq
  obtain ⟨y, hy⟩ := (hz.2 1).1
  have hy_lim : Tendsto y atTop (𝓝 0) := (hz.2 1).2 y hy
  let u : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), q j * y (n - j)
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_conv_zero_of_ell1_c0 hq_sum hy_lim
  have hu_rec : ∀ n : ℕ, u (n + 1) - ξ₀⁻¹ * u n = 0 := by
    intro n
    have hsplit1 : u (n + 1) =
        q 0 * y (n + 1) + ∑ j ∈ Finset.range (n + 1), q (j + 1) * y (n - j) := by
      dsimp [u]
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ]
    have hsplit2 : ξ₀⁻¹ * u n =
        ∑ j ∈ Finset.range (n + 1), (ξ₀⁻¹ * q j) * y (n - j) := by
      dsimp [u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiff : u (n + 1) - ξ₀⁻¹ * u n =
        ((w 0 : ℂ) - z) * y (n + 1) + ∑ j ∈ Finset.range (n + 1), (w (j + 1) : ℂ) * y (n - j) := by
      rw [hsplit1, hsplit2, hq0, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_mul, hq_rec j]
    have hstep := hy.2 (n + 1) (by omega)
    have hsplit_w : (∑ k ∈ Finset.range (n + 2), (w k : ℂ) * y (n + 1 - k)) =
        (w 0 : ℂ) * y (n + 1) + ∑ j ∈ Finset.range (n + 1), (w (j + 1) : ℂ) * y (n - j) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ]
    rw [hsplit_w] at hstep
    rw [hdiff]
    linear_combination hstep
  have hu_pow : ∀ n : ℕ, u n = (ξ₀⁻¹) ^ n * u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := sub_eq_zero.mp (hu_rec n)
      rw [hn, ih, pow_succ']; ring
  have hu0 : u 0 = (w 0 : ℂ) - z := by simp [u, hq0, hy.1]
  have hun_norm : ∀ n : ℕ, ‖u n‖ = ‖(w 0 : ℂ) - z‖ := by
    intro n
    rw [hu_pow n, hu0, norm_mul, norm_pow, norm_inv, hξ₀, inv_one, one_pow, one_mul]
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hu_lim
  simp_rw [hun_norm] at hnorm_lim
  have hzero_norm : ‖(w 0 : ℂ) - z‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_lim
  exact hw0z (sub_eq_zero.mp (norm_eq_zero.mp hzero_norm))

/-- **Repaired Theorem 1 for Grünwald weights**: for $0 < \beta \le 1$, the FLMM stability region of
the Grünwald weights `grunwaldWeight β` equals $\mathbb{C} \setminus \{(1 - \xi)^\beta : \|\xi\|
\le 1\}$. -/
theorem flmmStabilityRegion_grunwaldWeight {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    flmmStabilityRegion (grunwaldWeight β) =
      ({z : ℂ | ∃ ξ : ℂ, ‖ξ‖ ≤ 1 ∧ (1 - ξ) ^ (β : ℂ) = z})ᶜ := by
  ext z
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · intro hz ⟨ξ₀, hξ₀, hgen⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hz.1 rfl
    rcases lt_or_eq_of_le hξ₀ with hlt | heq
    · refine not_mem_flmmStabilityRegion_of_lt_one (summable_abs_grunwaldWeight hβ₀.le hβ₁)
        hlt ?_ hz
      rw [(hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ₀).tsum_eq, hgen]
    · have hne1 : ξ₀ ≠ 1 := by
        intro h1
        rw [h1, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ₀.ne')] at hgen
        exact hz0 hgen.symm
      obtain ⟨q, hq_sum, hq0, hq_rec⟩ := grunwald_abel_factor hβ₀ hβ₁ heq hne1
      rw [hgen] at hq0
      exact not_mem_flmmStabilityRegion_of_abel_factor heq ⟨q, hq_sum, hq0, hq_rec⟩ hz
  · intro hnot
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hnot
      refine ⟨1, by simp, ?_⟩
      rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ₀.ne'), hz0]
    refine mem_flmmStabilityRegion_of_forall_closedDisk_ne
      (summable_abs_grunwaldWeight hβ₀.le hβ₁) hz0 ?_
    intro ξ hξ hsum
    rw [(hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ).tsum_eq] at hsum
    exact hnot ⟨ξ, hξ, hsum⟩

/-- **Repaired Theorem 1 for NFLMM2**: for $0 < \beta \le 1$, the FLMM stability region of the
NFLMM2 weights `nflmm2Weight β` equals $\mathbb{C} \setminus \{\delta(\xi) : \|\xi\| \le 1\}$. -/
theorem flmmStabilityRegion_nflmm2Weight {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    flmmStabilityRegion (nflmm2Weight β) =
      ({z : ℂ | ∃ ξ : ℂ, ‖ξ‖ ≤ 1 ∧ nflmm2Gen β ξ = z})ᶜ := by
  ext z
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · intro hz ⟨ξ₀, hξ₀, hgen⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hz.1 rfl
    rcases lt_or_eq_of_le hξ₀ with hlt | heq
    · refine not_mem_flmmStabilityRegion_of_lt_one (summable_abs_nflmm2Weight hβ₀.le hβ₁)
        hlt ?_ hz
      rw [(hasSum_nflmm2Weight_closedDisk hβ₀ hβ₁ hξ₀).tsum_eq, hgen]
    · have hne1 : ξ₀ ≠ 1 := by
        intro h1
        rw [h1, nflmm2Gen_def, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ₀.ne'),
          zero_mul] at hgen
        exact hz0 hgen.symm
      obtain ⟨q, hq_sum, hq0, hq_rec⟩ := grunwald_abel_factor hβ₀ hβ₁ heq hne1
      let p₀ : ℂ := 1 + (β : ℂ) / 2
      let p₁ : ℂ := -((β : ℂ) / 2)
      let qw : ℕ → ℂ := fun j ↦
        p₀ * q j + p₁ * (if j = 0 then (0 : ℂ) else q (j - 1)) -
          if j = 0 then p₁ * ξ₀ * ((1 - ξ₀) ^ (β : ℂ)) else 0
      have hqw_sum : Summable (fun j : ℕ ↦ ‖qw j‖) := by
        have hq_shift : Summable (fun j : ℕ ↦ ‖if j = 0 then (0 : ℂ) else q (j - 1)‖) := by
          rw [← summable_nat_add_iff 1]
          simpa using hq_sum
        have h0_sum :
            Summable (fun j : ℕ ↦ ‖if j = 0 then p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) else 0‖) :=
          (summable_norm_ite_eq_zero_mul (p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ)) 1).congr fun j ↦ by
            simp
        have hdom := ((hq_sum.mul_left ‖p₀‖).add (hq_shift.mul_left ‖p₁‖)).add h0_sum
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hdom
        dsimp [qw]
        calc ‖p₀ * q j + p₁ * (if j = 0 then (0 : ℂ) else q (j - 1)) -
              (if j = 0 then p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) else 0)‖
            ≤ ‖p₀ * q j + p₁ * (if j = 0 then (0 : ℂ) else q (j - 1))‖ +
                ‖if j = 0 then p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) else 0‖ := norm_sub_le _ _
          _ ≤ ‖p₀ * q j‖ + ‖p₁ * (if j = 0 then (0 : ℂ) else q (j - 1))‖ +
                ‖if j = 0 then p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) else 0‖ :=
              by gcongr; exact norm_add_le _ _
          _ = ‖p₀‖ * ‖q j‖ + ‖p₁‖ * ‖if j = 0 then (0 : ℂ) else q (j - 1)‖ +
                ‖if j = 0 then p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) else 0‖ := by rw [norm_mul, norm_mul]
      have hqw0 : qw 0 = (nflmm2Weight β 0 : ℂ) - z := by
        have hgen_eq : nflmm2Gen β ξ₀ = (p₀ + p₁ * ξ₀) * (1 - ξ₀) ^ (β : ℂ) := by
          rw [nflmm2Gen_def, nflmm2Poly_def]; dsimp [p₀, p₁]; ring
        change p₀ * q 0 + p₁ * 0 - p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ) = (nflmm2Weight β 0 : ℂ) - z
        rw [hq0, ← hgen, hgen_eq, nflmm2Weight_zero, grunwaldWeight_zero]
        dsimp [p₀, p₁]
        push_cast
        ring
      have hqw_rec : ∀ j : ℕ, qw (j + 1) - ξ₀⁻¹ * qw j = (nflmm2Weight β (j + 1) : ℂ) := by
        intro j
        have hξ0_ne : ξ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at heq; norm_num at heq
        rcases j with _ | j
        · change p₀ * q 1 + p₁ * q 0 - 0 -
              ξ₀⁻¹ * (p₀ * q 0 + p₁ * 0 - p₁ * ξ₀ * (1 - ξ₀) ^ (β : ℂ)) =
            (nflmm2Weight β 1 : ℂ)
          have h0 := hq_rec 0
          rw [nflmm2Weight_succ, grunwaldWeight_zero]
          dsimp [p₀, p₁]
          push_cast
          calc (1 + (β : ℂ) / 2) * q 1 + -((β : ℂ) / 2) * q 0 - 0 -
                ξ₀⁻¹ * ((1 + (β : ℂ) / 2) * q 0 + -((β : ℂ) / 2) * 0 -
                  -((β : ℂ) / 2) * ξ₀ * (1 - ξ₀) ^ (β : ℂ))
              = (1 + (β : ℂ) / 2) * (q 1 - ξ₀⁻¹ * q 0) -
                  ((β : ℂ) / 2) * (q 0 + (1 - ξ₀) ^ (β : ℂ)) := by
                field_simp [hξ0_ne]; ring
            _ = (1 + (β : ℂ) / 2) * (grunwaldWeight β 1 : ℂ) -
                  ((β : ℂ) / 2) * (grunwaldWeight β 0 : ℂ) := by
                rw [h0, hq0]; ring
            _ = (1 + (β : ℂ) / 2) * (grunwaldWeight β 1 : ℂ) - ((β : ℂ) / 2) * 1 := by
                rw [grunwaldWeight_zero, Complex.ofReal_one]
        · change p₀ * q (j + 1 + 1) + p₁ * q (j + 1) - 0 -
              ξ₀⁻¹ * (p₀ * q (j + 1) + p₁ * q j - 0) =
            (nflmm2Weight β (j + 1 + 1) : ℂ)
          have h1 := hq_rec (j + 1)
          have h2 := hq_rec j
          dsimp [p₀, p₁] at *
          rw [nflmm2Weight_succ]
          push_cast
          calc (1 + (β : ℂ) / 2) * q (j + 1 + 1) + -((β : ℂ) / 2) * q (j + 1) - 0 -
                ξ₀⁻¹ * ((1 + (β : ℂ) / 2) * q (j + 1) + -((β : ℂ) / 2) * q j - 0)
              = (1 + (β : ℂ) / 2) * (q (j + 1 + 1) - ξ₀⁻¹ * q (j + 1)) -
                  ((β : ℂ) / 2) * (q (j + 1) - ξ₀⁻¹ * q j) := by ring
            _ = (1 + (β : ℂ) / 2) * (grunwaldWeight β (j + 1 + 1) : ℂ) -
                  ((β : ℂ) / 2) * (grunwaldWeight β (j + 1) : ℂ) := by rw [h1, h2]
      exact not_mem_flmmStabilityRegion_of_abel_factor heq ⟨qw, hqw_sum, hqw0, hqw_rec⟩ hz
  · intro hnot
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hnot
      refine ⟨1, by simp, ?_⟩
      rw [nflmm2Gen_def, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ₀.ne'), zero_mul,
        hz0]
    refine mem_flmmStabilityRegion_of_forall_closedDisk_ne
      (summable_abs_nflmm2Weight hβ₀.le hβ₁) hz0 ?_
    intro ξ hξ hsum
    rw [(hasSum_nflmm2Weight_closedDisk hβ₀ hβ₁ hξ).tsum_eq] at hsum
    exact hnot ⟨ξ, hξ, hsum⟩

/-- **Errata Item 1 witness (NFLMM2 at $\beta = 1$)**: the inverted Theorem 1 display
$\{\delta(\xi) : |\xi| > 1\}$ fails on both sides: `(3 / 2 : ℂ) = δ(4)` lies in
$\{\delta(\xi) : |\xi| > 1\}$ yet is outside `flmmStabilityRegion (nflmm2Weight 1)`, while
`-1 = δ(2 + i)` lies inside `flmmStabilityRegion (nflmm2Weight 1)` AND also belongs to
$\{\delta(\xi) : |\xi| > 1\}$. -/
theorem errata_thm1_nflmm2_one :
    ((3 : ℂ) / 2 ∈ {z : ℂ | ∃ ξ : ℂ, 1 < ‖ξ‖ ∧ nflmm2Gen 1 ξ = z}) ∧
      ((3 : ℂ) / 2 ∉ flmmStabilityRegion (nflmm2Weight 1)) ∧
      ((-(1 : ℂ)) ∈ flmmStabilityRegion (nflmm2Weight 1)) ∧
      ((-(1 : ℂ)) ∈ {z : ℂ | ∃ ξ : ℂ, 1 < ‖ξ‖ ∧ nflmm2Gen 1 ξ = z}) := by
  refine ⟨⟨4, by norm_num, ?_⟩, ?_, ?_, ⟨2 + Complex.I, ?_, ?_⟩⟩
  · rw [nflmm2Gen_one]; norm_num
  · rw [flmmStabilityRegion_nflmm2Weight zero_lt_one le_rfl]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    refine ⟨0, by simp, ?_⟩
    rw [nflmm2Gen_one]; norm_num
  · rw [flmmStabilityRegion_nflmm2Weight zero_lt_one le_rfl]
    rintro ⟨ξ, hξ, hgen⟩
    rw [nflmm2Gen_one] at hgen
    have hsq : (ξ - 2) ^ 2 = -1 := by linear_combination 2 * hgen
    have hre_sq : (ξ - 2).re ^ 2 - (ξ - 2).im ^ 2 = -1 := by
      have h := congrArg Complex.re hsq
      simpa [sq, Complex.mul_re] using h
    have him_sq : 2 * (ξ - 2).re * (ξ - 2).im = 0 := by
      have h := congrArg Complex.im hsq
      rw [sq, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero] at h
      linarith
    have hmul0 : (ξ - 2).re * (ξ - 2).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hre0 | him0
    · have hnorm_sq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
      have hre_ξ : ξ.re = 2 := by simpa [Complex.sub_re] using sub_eq_zero.mp hre0
      have hre_le : ξ.re ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ξ.im]
      nlinarith
    · have him_sq' : (ξ - 2).im ^ 2 = 0 := by
        have him0' : (ξ - 2).im = 0 := by simpa [Complex.sub_im] using him0
        rw [him0', sq, mul_zero]
      nlinarith [sq_nonneg (ξ - 2).re]
  · have hnsq : ‖(2 : ℂ) + Complex.I‖ ^ 2 = 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg ((2 : ℂ) + Complex.I)]
  · rw [nflmm2Gen_one]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * hi

/-- **Errata Item 1 witness (Grünwald weights at $\beta = 1/2$)**: `1 ∉ flmmStabilityRegion` while
`2 * I ∈ flmmStabilityRegion` even though `2 * I = (1 - 5)^(1/2)` with `‖5‖ > 1`. -/
theorem errata_thm1_grunwald_half :
    ((1 : ℂ) ∉ flmmStabilityRegion (grunwaldWeight (1 / 2))) ∧
      ((2 * Complex.I) ∈ flmmStabilityRegion (grunwaldWeight (1 / 2))) ∧
      ((2 * Complex.I) ∈ {z : ℂ | ∃ ξ : ℂ, 1 < ‖ξ‖ ∧ (1 - ξ) ^ (((1 / 2 : ℝ) : ℂ)) = z}) := by
  refine ⟨?_, ?_, ⟨5, by norm_num, ?_⟩⟩
  · rw [flmmStabilityRegion_grunwaldWeight (by norm_num) (by norm_num)]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact ⟨0, by simp, by simp⟩
  · rw [flmmStabilityRegion_grunwaldWeight (by norm_num) (by norm_num)]
    rintro ⟨ξ, hξ, hgen⟩
    have hsq : ((1 - ξ) ^ (((1 / 2 : ℝ) : ℂ))) ^ 2 = (2 * Complex.I) ^ 2 := congrArg (· ^ 2) hgen
    have h1ξ : ((1 - ξ) ^ (((1 / 2 : ℝ) : ℂ))) ^ 2 = 1 - ξ := by
      rw [← Complex.cpow_nat_mul]
      norm_num
    rw [h1ξ, mul_pow, Complex.I_sq] at hsq
    have hξ_eq : ξ = 5 := by linear_combination -hsq
    rw [hξ_eq] at hξ
    norm_num at hξ
  · have hexp : Complex.exp (((Real.log 4 : ℂ) + Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        2 * Complex.I := by
      have harg : ((Real.log 4 : ℂ) + Real.pi * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
          (Real.log 2 : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [hlog4]; push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log zero_lt_two,
        Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    rw [show (1 - (5 : ℂ)) ^ (((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.log (-4 : ℂ) * ((1 / 2 : ℝ) : ℂ)) by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]; norm_num]
    have hlog_neg4 : Complex.log (-4 : ℂ) = (Real.log 4 : ℂ) + Real.pi * Complex.I := by
      have h4 : (-4 : ℂ) = ((4 : ℝ) : ℂ) * (-1 : ℂ) := by norm_num
      rw [h4, Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 4) (by norm_num : (-1 : ℂ) ≠ 0),
        Complex.log_neg_one, Complex.ofReal_log (by norm_num)]
    rw [hlog_neg4, hexp]

end LinearStabilityRegion

end Papers.arxiv_2201_09103
