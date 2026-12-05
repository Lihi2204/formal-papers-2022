module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Mitrofanov, "Total orders on compact
   metric spaces and covering dimension", arXiv:2206.06099, https://arxiv.org/abs/2206.06099v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2206_06099.Defs
public import Papers.arxiv_2206_06099.SegmentAndCircle
import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.HurewiczFiniteFiber
import PaperLib.Topology.Dimension.InductiveDimension
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Sequences
import Papers.arxiv_2206_06099.TheoremA
import Papers.arxiv_2206_06099.TheoremB
import PaperLib.Topology.Dimension.SeparableCoincidenceExt

/-! # Main Equivalence and Fiber Propositions

Formalizes Section 1 (`\label{thm:main}`, Theorem 1.4, and Proposition 1.5) of
`arXiv:2206.06099v1`, together with joint intended-domain non-vacuity checks on `[0, 1]^k` and
`Circle`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.theorem_main` and
  `Papers.arxiv_2206_06099.theorem_main_hasFiniteCoveringDim`: a compact metric space has finite
  covering dimension iff it admits a total order with finite snake number.
- `Papers.arxiv_2206_06099.hurewicz_cantorSet_strictMono`: ordered form of Hurewicz's
  finite-fiber theorem for closed subsets of `cantorSet`.
- `Papers.arxiv_2206_06099.exists_alternating_fiber_of_isClosed_real` and
  `Papers.arxiv_2206_06099.exists_alternating_fiber_of_isClosed_real_pair`: alternating-fiber
  proposition for continuous surjections from closed subsets of `ℝ` onto a compact metric space
  with `n ≤ coveringDim M`.
- `Papers.arxiv_2206_06099.natCast_le_snakeNumber_unitCube_pi`,
  `Papers.arxiv_2206_06099.exists_order_snakeNumber_unitCube_pi_bounds`,
  `Papers.arxiv_2206_06099.snakeNumber_lt_top_unitCube_pi`, and
  `Papers.arxiv_2206_06099.not_hasCoveringDimLE_zero_and_snakeNumber_bounds_circle`:
  intended-domain non-vacuity checks on `[0, 1]^k` and `Circle`.
-/

public section

namespace Papers.arxiv_2206_06099

/-! ### 1. Main equivalence theorem -/

/-- A compact metric space `M` has finite Lebesgue covering dimension iff it admits a total order
`T` with `snakeNumber M T < ⊤`. -/
theorem theorem_main_hasFiniteCoveringDim (M : Type*) [MetricSpace M] [CompactSpace M] :
    HasFiniteCoveringDim M ↔ ∃ T : LinearOrder M, snakeNumber M T < ⊤ := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨T, hT⟩ := theoremB hs
    exact ⟨T, lt_of_le_of_lt hT (ENat.natCast_lt_top (2 * s + 1))⟩
  · rintro ⟨T, hT⟩
    obtain ⟨s, hs⟩ := snakeNumber_lt_top_iff.mp hT
    exact ⟨s, theoremA T hs⟩

/-- A compact metric space `M` satisfies `coveringDim M < ⊤` iff it admits a total order `T` with
`snakeNumber M T < ⊤`. -/
theorem theorem_main (M : Type*) [MetricSpace M] [CompactSpace M] :
    coveringDim M < ⊤ ↔ ∃ T : LinearOrder M, snakeNumber M T < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, coveringDim_eq_top_iff, not_not]
  exact theorem_main_hasFiniteCoveringDim M

/-! ### 2. Ordered Hurewicz Cantor-set fiber theorem -/

/-- Ordered form of Hurewicz's theorem on closed subsets of the ternary Cantor set: if
`A ⊆ cantorSet` is closed in `ℝ` and `f : A → M` is a continuous surjection onto a compact metric
space `M` with `n ≤ coveringDim M`, then some fiber contains strictly increasing points
`x 0 < ... < x n` in `A`. -/
theorem hurewicz_cantorSet_strictMono {M : Type*} [MetricSpace M] [CompactSpace M]
    {A : Set ℝ} (hA_closed : IsClosed A) (hA_sub : A ⊆ cantorSet) {f : A → M}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) :
    ∃ y : M, ∃ x : Fin (n + 1) → A,
      StrictMono x ∧ ∀ i : Fin (n + 1), f (x i) = y := by
  have hn_ind : ¬ HasLargeInductiveDimensionLT M n := by
    rw [← largeInductiveDimension_lt_iff,
      Topology.largeInductiveDimension_eq_coveringDim_of_compactSpace]
    exact not_lt_of_ge hn
  have hn_cov : ¬ HasCoveringDimLT M n :=
    Topology.hasLargeInductiveDimensionLT_iff_hasCoveringDimLT_of_compactSpace.not.mp hn_ind
  have : CompactSpace A :=
    isCompact_iff_compactSpace.mp (isCompact_cantorSet.of_isClosed_subset hA_closed hA_sub)
  have : ZeroDimensionalSpace A := Topology.zeroDimensionalSpace_of_subset_cantorSet hA_sub
  obtain ⟨y, x₀, hx₀_inj, hx₀_eq⟩ :=
    Topology.hurewicz_finite_fiber_of_zeroDimensionalSpace hf_cont hf_surj hn_cov
  let S : Finset A := Finset.univ.image x₀
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hx₀_inj, Finset.card_fin]
  let xEmb : Fin (n + 1) ↪o A := S.orderEmbOfFin hcard
  refine ⟨y, xEmb, xEmb.strictMono, fun i ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard i)
  rw [← hj]
  exact hx₀_eq j

/-! ### 3. Alternating fiber proposition on closed subsets of `ℝ` -/

private lemma exists_alternating_fiber_of_isCompact_real_succ {M : Type*}
    [MetricSpace M] [CompactSpace M] (m : ℕ)
    (hm : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim M) {A : Set ℝ} (hA_cpt : IsCompact A)
    {f : A → M} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ y₀ y₁ : M, y₀ ≠ y₁ ∧ ∃ x : Fin (m + 2) → A,
      StrictMono x ∧ ∀ i : Fin (m + 2), f (x i) = if Even i.1 then y₀ else y₁ := by
  classical
  have hg_mem : ∀ y : M, sInf ((Subtype.val : A → ℝ) '' (f ⁻¹' {y})) ∈
      (Subtype.val : A → ℝ) '' (f ⁻¹' {y}) := by
    intro y
    obtain ⟨a₀, ha₀⟩ := hf_surj y
    have hfib_cpt : IsCompact (f ⁻¹' {y}) := by
      have : CompactSpace A := isCompact_iff_compactSpace.mp hA_cpt
      exact (isClosed_singleton.preimage hf_cont).isCompact
    exact (hfib_cpt.image continuous_subtype_val).sInf_mem ⟨(a₀ : ℝ), a₀, ha₀, rfl⟩
  choose g hg_fib hg_val using fun y ↦ hg_mem y
  have hg_inj : Function.Injective g := by
    intro y z hyz
    exact (hg_fib y).symm.trans ((congrArg f hyz).trans (hg_fib z))
  let T : LinearOrder M := LinearOrder.lift' g hg_inj
  have hT_lt : ∀ ⦃u v : M⦄, T.lt u v ↔ g u < g v := fun _ _ ↦ Iff.rfl
  have hnot_le : ¬ HasCoveringDimLE M m := by
    intro hle
    exact not_lt_of_ge hm (lt_of_le_of_lt (coveringDim_le_iff.mpr hle) (by
      exact_mod_cast Nat.lt_succ_self m))
  have hm1_le_sn : ((m + 1 : ℕ) : ℕ∞) ≤ snakeNumber M T := by
    by_contra hlt
    have hsn_le : snakeNumber M T ≤ (m : ℕ∞) := by
      have hlt' : snakeNumber M T < ((m + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
      exact ENat.lt_natCast_add_one_iff.mp (by simpa using hlt')
    exact hnot_le (theoremA T hsn_le)
  obtain ⟨y₀, y₁, hy₀₁, hsn⟩ :=
    (natCast_le_snakeNumber_iff (T := T) (n := m + 1) (by omega)).mp hm1_le_sn
  have hz_ex : ∀ k : ℕ, ∃ z : Fin (m + 2) → M,
      (∀ ⦃i j : Fin (m + 2)⦄, i < j → T.lt (z i) (z j)) ∧
      ∀ i : Fin (m + 2),
        if Even i.1 then z i ∈ Metric.ball y₀ (1 / (k + 1 : ℝ))
        else z i ∈ Metric.ball y₁ (1 / (k + 1 : ℝ)) := fun k ↦
    (containsSnake_iff T _ _ (m + 1)).mp (hsn (1 / (k + 1 : ℝ)) (by positivity))
  choose z hz_lt hz_mem using hz_ex
  let w : ℕ → Fin (m + 2) → A := fun k i ↦ g (z k i)
  have hw_lt : ∀ (k : ℕ) ⦃i j : Fin (m + 2)⦄, i < j → w k i < w k j := fun k i j hij ↦
    (hT_lt).mp (hz_lt k hij)
  have hw_fib : ∀ (k : ℕ) (i : Fin (m + 2)), f (w k i) = z k i := fun k i ↦ hg_fib (z k i)
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_cpt
  obtain ⟨x, -, φ, hφ_mono, hx_tend⟩ := isCompact_univ.isSeqCompact fun k ↦ Set.mem_univ (w k)
  have hx_tend_i : ∀ i : Fin (m + 2),
      Filter.Tendsto (fun r ↦ w (φ r) i) Filter.atTop (nhds (x i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp hx_tend
  have hf_val : ∀ i : Fin (m + 2), f (x i) = if Even i.1 then y₀ else y₁ := by
    intro i
    have h_lhs : Filter.Tendsto (fun r ↦ z (φ r) i) Filter.atTop (nhds (f (x i))) := by
      have hcomp := (hf_cont.continuousAt.tendsto.comp (hx_tend_i i))
      simpa only [Function.comp_def, hw_fib] using hcomp
    have h_rhs : Filter.Tendsto (fun r ↦ z (φ r) i) Filter.atTop
        (nhds (if Even i.1 then y₀ else y₁)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [Filter.eventually_atTop]
      refine ⟨N, fun r hr ↦ ?_⟩
      have hφ_ge : N ≤ φ r := hr.trans (hφ_mono.id_le r)
      have hinv : 1 / ((φ r : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      have hmem := hz_mem (φ r) i
      split_ifs with hev
      · have hball : dist (z (φ r) i) y₀ < 1 / ((φ r : ℝ) + 1) :=
          Metric.mem_ball.mp (by simpa [hev] using hmem)
        exact lt_of_le_of_lt (lt_of_lt_of_le hball hinv).le hN
      · have hball : dist (z (φ r) i) y₁ < 1 / ((φ r : ℝ) + 1) :=
          Metric.mem_ball.mp (by simpa [hev] using hmem)
        exact lt_of_le_of_lt (lt_of_lt_of_le hball hinv).le hN
    exact tendsto_nhds_unique h_lhs h_rhs
  have hx_mono : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hle : x i.castSucc ≤ x i.succ := by
      refine le_of_tendsto_of_tendsto (hx_tend_i i.castSucc) (hx_tend_i i.succ) ?_
      exact Filter.Eventually.of_forall fun r ↦ le_of_lt (hw_lt (φ r) Fin.castSucc_lt_succ)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hfeq : f (x i.castSucc) = f (x i.succ) := congrArg f heq
    rw [hf_val i.castSucc, hf_val i.succ] at hfeq
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.even_add_one] at hfeq
    by_cases hev : Even i.1
    · simp only [hev, ↓reduceIte] at hfeq
      exact hy₀₁ hfeq
    · simp only [hev, ↓reduceIte] at hfeq
      exact hy₀₁ hfeq.symm
  exact ⟨y₀, y₁, hy₀₁, x, hx_mono, hf_val⟩

/-- **Alternating fiber proposition (paired-value form)**: if `M` is a compact metric space with
`n ≤ coveringDim M` and `f : A → M` is a continuous surjection from a closed subset `A ⊆ ℝ` onto
`M`, then there exist `y₀, y₁ : M` (with `y₀ ≠ y₁` when `1 ≤ n`) and strictly increasing points
`x 0 < ... < x n` in `A` such that `f (x i) = if Even i.1 then y₀ else y₁` for all `i`. -/
theorem exists_alternating_fiber_of_isClosed_real_pair {M : Type*}
    [MetricSpace M] [CompactSpace M] {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) {A : Set ℝ} (hA : IsClosed A)
    {f : A → M} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ y₀ y₁ : M, (1 ≤ n → y₀ ≠ y₁) ∧ ∃ x : Fin (n + 1) → A,
      StrictMono x ∧ ∀ i : Fin (n + 1), f (x i) = if Even i.1 then y₀ else y₁ := by
  cases n with
  | zero =>
    have hne : Nonempty M := by
      rw [← not_isEmpty_iff]
      intro hEmpty
      have hbot : coveringDim M = ⊥ := coveringDim_of_isEmpty M
      rw [hbot] at hn
      exact absurd hn (by simp)
    obtain ⟨y₀⟩ := hne
    obtain ⟨a₀, ha₀⟩ := hf_surj y₀
    refine ⟨y₀, y₀, fun h ↦ by omega, fun _ ↦ a₀, ?_, fun i ↦ ?_⟩
    · intro i j hij
      omega
    · have hi : i.1 = 0 := by omega
      rw [hi]
      simpa using ha₀
  | succ m =>
    let Ak : ℕ → Set ℝ := fun k ↦ A ∩ Set.Icc (-(k : ℝ)) k
    have hAk_closed : ∀ k : ℕ, IsClosed (Ak k) := fun k ↦ hA.inter isClosed_Icc
    have hAk_cpt : ∀ k : ℕ, IsCompact (Ak k) := fun k ↦
      isCompact_Icc.of_isClosed_subset (hAk_closed k) Set.inter_subset_right
    let ek : ∀ k : ℕ, Ak k → A := fun k ↦ Set.inclusion Set.inter_subset_left
    let Kk : ℕ → Set M := fun k ↦ Set.range (f ∘ ek k)
    have hKk_cpt : ∀ k : ℕ, IsCompact (Kk k) := fun k ↦ by
      have : CompactSpace (Ak k) := isCompact_iff_compactSpace.mp (hAk_cpt k)
      exact isCompact_range (hf_cont.comp (continuous_inclusion Set.inter_subset_left))
    have hKk_closed : ∀ k : ℕ, IsClosed (Kk k) := fun k ↦ (hKk_cpt k).isClosed
    have hKk_cov : (⋃ k : ℕ, Kk k) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      obtain ⟨a, ha⟩ := hf_surj y
      obtain ⟨k, hk⟩ := exists_nat_ge |(a : ℝ)|
      obtain ⟨hk_lo, hk_hi⟩ := abs_le.mp hk
      refine Set.mem_iUnion.mpr ⟨k, ⟨⟨a.1, a.2, hk_lo, hk_hi⟩, ?_⟩⟩
      exact ha
    have hnot_all_lt : ¬ ∀ k : ℕ, HasCoveringDimLT (Kk k) (m + 1) := by
      intro hlt
      have hM_lt : HasCoveringDimLT M (m + 1) :=
        hasCoveringDimLT_of_countable_isClosed_cover hKk_closed hKk_cov hlt
      exact not_lt_of_ge hn (coveringDim_lt_iff.mpr hM_lt)
    push Not at hnot_all_lt
    obtain ⟨k, hk_not_lt⟩ := hnot_all_lt
    have hk_dim : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (Kk k) := by
      by_contra hlt
      exact hk_not_lt (coveringDim_lt_iff.mp (lt_of_not_ge hlt))
    let fk : Ak k → Kk k := Set.rangeFactorization (f ∘ ek k)
    have hfk_cont : Continuous fk :=
      (hf_cont.comp (continuous_inclusion Set.inter_subset_left)).rangeFactorization
    have hfk_surj : Function.Surjective fk := Set.rangeFactorization_surjective
    have : CompactSpace (Kk k) := isCompact_iff_compactSpace.mp (hKk_closed k).isCompact
    obtain ⟨z₀, z₁, hz₀₁, xk, hxk_mono, hxk_val⟩ :=
      exists_alternating_fiber_of_isCompact_real_succ m hk_dim (hAk_cpt k) hfk_cont hfk_surj
    refine ⟨z₀.1, z₁.1, fun _ h ↦ hz₀₁ (Subtype.ext h), fun i ↦ ek k (xk i), ?_, fun i ↦ ?_⟩
    · intro i j hij
      exact hxk_mono hij
    · have h1 : (fk (xk i) : M) = f (ek k (xk i)) := Set.rangeFactorization_coe (f ∘ ek k) (xk i)
      rw [← h1, hxk_val i]
      split_ifs <;> rfl

/-- **Alternating fiber proposition**: if `M` is a compact metric space with
`n ≤ coveringDim M` and `f : A → M` is a continuous surjection from a closed subset `A ⊆ ℝ` onto
`M`, then there exist strictly increasing points `x 0 < ... < x n` in `A` whose even-indexed
images under `f` are all equal and whose odd-indexed images under `f` are all equal. -/
theorem exists_alternating_fiber_of_isClosed_real {M : Type*}
    [MetricSpace M] [CompactSpace M] {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ coveringDim M) {A : Set ℝ} (hA : IsClosed A)
    {f : A → M} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ x : Fin (n + 1) → A,
      StrictMono x ∧
      (∀ ⦃i j : Fin (n + 1)⦄, Even i.1 → Even j.1 → f (x i) = f (x j)) ∧
      (∀ ⦃i j : Fin (n + 1)⦄, Odd i.1 → Odd j.1 → f (x i) = f (x j)) := by
  obtain ⟨y₀, y₁, -, x, hx_mono, hx_val⟩ :=
    exists_alternating_fiber_of_isClosed_real_pair hn hA hf_cont hf_surj
  refine ⟨x, hx_mono, ?_, ?_⟩
  · intro i j hi hj
    rw [hx_val i, hx_val j, ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  · intro i j hi hj
    have hi' : ¬ Even i.1 := Nat.not_even_iff_odd.mpr hi
    have hj' : ¬ Even j.1 := Nat.not_even_iff_odd.mpr hj
    rw [hx_val i, hx_val j, ite_eq_right_iff.mpr fun h ↦ (hi' h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hj' h).elim]

/-! ### 4. Concrete intended-domain non-vacuity checks -/

private lemma compactSpace_unitCube_pi (k : ℕ) :
    CompactSpace (Set.Icc (0 : Fin k → ℝ) 1) := by
  have heq : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Set.Icc, Pi.le_def, forall_and]
  have hcpt : IsCompact (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact isCompact_iff_compactSpace.mp hcpt

/-- Every total order `T` on the `k`-dimensional unit cube `[0, 1]^k` satisfies
`(k : ℕ∞) ≤ snakeNumber ([0, 1]^k) T`. -/
theorem natCast_le_snakeNumber_unitCube_pi (k : ℕ)
    (T : LinearOrder (Set.Icc (0 : Fin k → ℝ) 1)) :
    (k : ℕ∞) ≤ snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T := by
  have _ : CompactSpace (Set.Icc (0 : Fin k → ℝ) 1) := compactSpace_unitCube_pi k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_contra hlt
    have hlt' : snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T < (k : ℕ∞) := lt_of_not_ge hlt
    have hle : snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T ≤ ((k - 1 : ℕ) : ℕ∞) := by
      have hk1 : ((k - 1 + 1 : ℕ) : ℕ∞) = (k : ℕ∞) := congrArg Nat.cast (Nat.sub_add_cancel hk)
      rw [← hk1, Nat.cast_succ] at hlt'
      exact ENat.lt_natCast_add_one_iff.mp hlt'
    have hdim : coveringDim (Set.Icc (0 : Fin k → ℝ) 1) ≤ ((k - 1 : ℕ) : WithBot ℕ∞) :=
      theoremA_coveringDim T hle
    rw [coveringDim_unitCube_pi k] at hdim
    have hdim_nat : k ≤ k - 1 := WithBot.coe_le_coe.mp (by exact_mod_cast hdim)
    omega

/-- Simultaneous instantiation of Theorem A and Theorem B on `[0, 1]^k`: there exists a total
order `T` on `[0, 1]^k` with `k ≤ snakeNumber ([0, 1]^k) T ≤ 2 * k + 1` (in particular for
`k ≥ 2`). -/
theorem exists_order_snakeNumber_unitCube_pi_bounds (k : ℕ) :
    ∃ T : LinearOrder (Set.Icc (0 : Fin k → ℝ) 1),
      (k : ℕ∞) ≤ snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T ∧
      snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
  have _ : CompactSpace (Set.Icc (0 : Fin k → ℝ) 1) := compactSpace_unitCube_pi k
  obtain ⟨T, hT⟩ := theoremB (hasCoveringDimLE_unitCube_pi k)
  exact ⟨T, natCast_le_snakeNumber_unitCube_pi k T, hT⟩

/-- Instantiation of the main dimension-snake equivalence on `[0, 1]^k`: `[0, 1]^k` admits a total
order with finite snake number. -/
theorem snakeNumber_lt_top_unitCube_pi (k : ℕ) :
    ∃ T : LinearOrder (Set.Icc (0 : Fin k → ℝ) 1),
      snakeNumber (Set.Icc (0 : Fin k → ℝ) 1) T < ⊤ := by
  have _ : CompactSpace (Set.Icc (0 : Fin k → ℝ) 1) := compactSpace_unitCube_pi k
  exact (theorem_main_hasFiniteCoveringDim (Set.Icc (0 : Fin k → ℝ) 1)).mp
    ⟨k, hasCoveringDimLE_unitCube_pi k⟩

/-- Joint intended-domain check on `Circle`: `Circle` is connected and nontrivial so
`¬ HasCoveringDimLE Circle 0`, every total order `T` on `Circle` satisfies
`2 ≤ snakeNumber Circle T`, and `Circle` admits an explicit total order `circleGluedOrder` with
`snakeNumber Circle T = 2`. -/
theorem not_hasCoveringDimLE_zero_and_snakeNumber_bounds_circle :
    ¬ HasCoveringDimLE Circle 0 ∧
      (∀ T : LinearOrder Circle, (2 : ℕ∞) ≤ snakeNumber Circle T) ∧
      snakeNumber Circle circleGluedOrder = 2 := by
  have _ : Nontrivial Circle := ⟨⟨1, -1, (Circle.neg_ne_self (1 : Circle)).symm⟩⟩
  refine ⟨not_hasCoveringDimLE_zero_of_preconnectedSpace,
    two_le_snakeNumber_circle, snakeNumber_circleGluedOrder_eq_two⟩

end Papers.arxiv_2206_06099

end
