module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasa Krejic, Natasa Krklec Jerinkic,
   Tijana Ostojic, "Spectral Projected Subgradient Method for Nonsmooth Convex Optimization
   Problems", arXiv:2203.12681, https://arxiv.org/abs/2203.12681. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_12681.Convergence

import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Line Search Spectral Projected Subgradient Method (LS-SPS)

Formalization of Subsection 3.1 ("Improving the efficiency - Line Search SPS") of Krejic,
Krklec Jerinkic, and Ostojic, *Spectral Projected Subgradient Method for Nonsmooth Convex
Optimization Problems* (`arXiv:2203.12681v2`, August 8, 2022):

1. **Subgradient descent direction condition (`\eqref{descent}`)**:
   - Directional support function `subgradDirectionalSup` and descent direction predicate
     `IsSubgradDescentDir`, with boundedness of subgradient inner products on `Euc n`
     (`bddAbove_image_inner_hilbertSubdiff`) and pointwise inner-product decay bounds
     (`IsSubgradDescentDir.inner_le`).
2. **Nonmonotone Armijo-type line search (`\eqref{Armijo}`)**:
   - Lookback index window `armijoWindow` (guarded at `k = 0`), windowed reference value
     `armijoRefVal`, and the nonmonotone Armijo condition `SatisfiesArmijo`.
3. **Candidate step sizes, Algorithm 1: LS-SPS (, Steps S0–S6), and convergence**:
   - Candidate step sizes `lsCand1`, `lsCand2`, fallback `lsFallback`, and selector
     `selectLSStepSize`, with positivity, `[C₁ / k, C₂ / k]` safeguard bounds for `k ≥ 1`, and
     Armijo-or-fallback case characterization.
   - Trajectory predicate `IsLSSPSTraj` for Algorithm 1 (LS-SPS), embedding `IsLSSPSTraj.isSPSTraj`
     into the SPS framework (`IsSPSTraj`), the inherited convergence theorems for LS-SPS
     (`lsSps_convergence_compact`, `lsSps_convergence_finiteSum`, `lsSps_convergence_bounded`,
     `lsSps_iterates_compact_of_summable_error`, `lsSps_convergence_unbounded`), and concrete 2D
     $L_2$-regularized Hinge Loss SVM trajectory witnesses.

## Main declarations

- `Papers.arxiv_2203_12681.subgradDirectionalSup`,
  `Papers.arxiv_2203_12681.IsSubgradDescentDir`,
  `Papers.arxiv_2203_12681.isSubgradDescentDir_iff_forall`,
  `Papers.arxiv_2203_12681.IsSubgradDescentDir.inner_le`,
  `Papers.arxiv_2203_12681.bddAbove_image_inner_hilbertSubdiff`.
- `Papers.arxiv_2203_12681.armijoWindow`, `Papers.arxiv_2203_12681.armijoRefVal`,
  `Papers.arxiv_2203_12681.SatisfiesArmijo`.
- `Papers.arxiv_2203_12681.lsCand1`, `Papers.arxiv_2203_12681.lsCand2`,
  `Papers.arxiv_2203_12681.lsFallback`, `Papers.arxiv_2203_12681.selectLSStepSize`,
  `Papers.arxiv_2203_12681.selectLSStepSize_mem_Icc`,
  `Papers.arxiv_2203_12681.IsLSSPSTraj`, `Papers.arxiv_2203_12681.IsLSSPSTraj.isSPSTraj`,
  `Papers.arxiv_2203_12681.lsSps_convergence_compact`,
  `Papers.arxiv_2203_12681.lsSps_convergence_finiteSum`,
  `Papers.arxiv_2203_12681.lsSps_convergence_bounded`,
  `Papers.arxiv_2203_12681.lsSps_iterates_compact_of_summable_error`,
  `Papers.arxiv_2203_12681.lsSps_convergence_unbounded`,
  `Papers.arxiv_2203_12681.exists_nondegenerate_lsSpsTraj`,
  `Papers.arxiv_2203_12681.exists_convergent_lsSpsTraj`.

## Source correspondence

- Subsection 3.1 (`\eqref{descent}`): `subgradDirectionalSup`, `IsSubgradDescentDir`,
  `isSubgradDescentDir_iff_forall`, `IsSubgradDescentDir.inner_le`,
  `bddAbove_image_inner_hilbertSubdiff`.
- Subsection 3.1 (`\eqref{Armijo}`): `armijoWindow`, `armijoRefVal`, `SatisfiesArmijo`.
- Subsection 3.1 (, Steps S0–S6, Remark): `lsCand1`, `lsCand2`, `lsFallback`,
  `selectLSStepSize`, `selectLSStepSize_mem_Icc`, `IsLSSPSTraj`, `IsLSSPSTraj.isSPSTraj`,
  `lsSps_convergence_compact`, `lsSps_convergence_finiteSum`, `lsSps_convergence_bounded`,
  `lsSps_iterates_compact_of_summable_error`, `lsSps_convergence_unbounded`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Topology
open Filter MeasureTheory

namespace Papers.arxiv_2203_12681

/-! ### Subgradient Descent Direction Condition -/

section DescentDirection

/-- Supremum of directional inner products `sup_{g ∈ ∂fN(x)} ⟪g, p⟫_ℝ`. -/
def subgradDirectionalSup {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fN : E → ℝ) (x p : E) : ℝ :=
  sSup ((fun g ↦ ⟪g, p⟫_ℝ) '' Optimization.hilbertSubdiff fN x)

/-- Definitional unfolding of `subgradDirectionalSup`. -/
theorem subgradDirectionalSup_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fN : E → ℝ) (x p : E) :
    subgradDirectionalSup fN x p =
      sSup ((fun g ↦ ⟪g, p⟫_ℝ) '' Optimization.hilbertSubdiff fN x) := rfl

/-- Subgradient descent direction condition: `∂fN(x)` is nonempty and
`sup_{g ∈ ∂fN(x)} ⟪g, p⟫_ℝ ≤ -(m / 2) * ‖p‖ ^ 2` for some `m > 0`. -/
def IsSubgradDescentDir {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fN : E → ℝ) (x p : E) : Prop :=
  ∃ m : ℝ, 0 < m ∧ (Optimization.hilbertSubdiff fN x).Nonempty ∧
    subgradDirectionalSup fN x p ≤ -(m / 2) * ‖p‖ ^ 2

/-- Definitional unfolding of `IsSubgradDescentDir`. -/
theorem isSubgradDescentDir_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fN : E → ℝ) (x p : E) :
    IsSubgradDescentDir fN x p ↔
      ∃ m : ℝ, 0 < m ∧ (Optimization.hilbertSubdiff fN x).Nonempty ∧
        subgradDirectionalSup fN x p ≤ -(m / 2) * ‖p‖ ^ 2 := Iff.rfl

/-- Equivalence between `IsSubgradDescentDir` and the universal inner-product bound over
`Optimization.hilbertSubdiff fN x` when the directional inner products are bounded above. -/
theorem isSubgradDescentDir_iff_forall {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {fN : E → ℝ} {x p : E}
    (hbdd : BddAbove ((fun g ↦ ⟪g, p⟫_ℝ) '' Optimization.hilbertSubdiff fN x)) :
    IsSubgradDescentDir fN x p ↔
      ∃ m : ℝ, 0 < m ∧ (Optimization.hilbertSubdiff fN x).Nonempty ∧
        ∀ g ∈ Optimization.hilbertSubdiff fN x, ⟪g, p⟫_ℝ ≤ -(m / 2) * ‖p‖ ^ 2 := by
  rw [isSubgradDescentDir_def]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hne, hsup⟩ ↦ ⟨hne, fun g hg ↦ ?_⟩, fun ⟨hne, hall⟩ ↦ ⟨hne, ?_⟩⟩
  · exact le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hg)) hsup
  · rw [subgradDirectionalSup_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hall g hg

/-- Every subgradient `g ∈ ∂fN(x)` satisfies `⟪g, p⟫_ℝ ≤ -(m / 2) * ‖p‖ ^ 2` for some `m > 0`
whenever `p` is a subgradient descent direction. -/
theorem IsSubgradDescentDir.inner_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {fN : E → ℝ} {x p : E}
    (h : IsSubgradDescentDir fN x p) {g : E} (hg : g ∈ Optimization.hilbertSubdiff fN x) :
    ∃ m : ℝ, 0 < m ∧ ⟪g, p⟫_ℝ ≤ -(m / 2) * ‖p‖ ^ 2 := by
  rcases h with ⟨m, hm, _, hsup⟩
  refine ⟨m, hm, ?_⟩
  by_cases hbdd : BddAbove ((fun g' ↦ ⟪g', p⟫_ℝ) '' Optimization.hilbertSubdiff fN x)
  · exact le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hg)) hsup
  · rw [subgradDirectionalSup_def, Real.sSup_of_not_bddAbove hbdd] at hsup
    have hp0 : ‖p‖ = 0 := by
      by_contra hp_ne
      have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp_ne)
      have hp_sq : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp_pos
      have hneg : -(m / 2) * ‖p‖ ^ 2 < 0 := by nlinarith
      linarith
    have hinner0 : ⟪g, p⟫_ℝ = 0 := by
      have habs : |⟪g, p⟫_ℝ| ≤ ‖g‖ * ‖p‖ := abs_real_inner_le_norm g p
      rw [hp0, mul_zero] at habs
      exact abs_nonpos_iff.mp habs
    rw [hinner0, hp0]
    norm_num

/-- On finite-dimensional Euclidean space `Euc n`, the directional inner products over
`Optimization.hilbertSubdiff fN x` are bounded above whenever `fN` is continuous and convex. -/
theorem bddAbove_image_inner_hilbertSubdiff {n : ℕ} {fN : Euc n → ℝ}
    (hfN : Continuous fN) (hconv : ConvexOn ℝ Set.univ fN) (x p : Euc n) :
    BddAbove ((fun g ↦ ⟪g, p⟫_ℝ) '' Optimization.hilbertSubdiff fN x) := by
  obtain ⟨g₀, hg₀⟩ := hconv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).bddAbove_image hfN.continuousOn
  let B : ℝ := max |M| |fN x - ‖g₀‖|
  have hB : ∀ z ∈ Metric.closedBall x 1, |fN z| ≤ B := fun z hz ↦ by
    have hup : fN z ≤ M := hM (Set.mem_image_of_mem fN hz)
    have hdist : ‖z - x‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hinner : -‖g₀‖ ≤ inner ℝ (z - x) g₀ := by
      have habs : |inner ℝ (z - x) g₀| ≤ ‖z - x‖ * ‖g₀‖ := abs_real_inner_le_norm (z - x) g₀
      have hmul : ‖z - x‖ * ‖g₀‖ ≤ 1 * ‖g₀‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg g₀)
      linarith [(abs_le.mp habs).1]
    have hlow : fN x - ‖g₀‖ ≤ fN z := by
      have hsub := hg₀ z (Set.mem_univ z)
      linarith
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · exact le_trans (neg_le_neg (le_max_right |M| |fN x - ‖g₀‖|))
        (le_trans (neg_abs_le (fN x - ‖g₀‖)) hlow)
    · exact le_trans hup (le_trans (le_abs_self M) (le_max_left |M| |fN x - ‖g₀‖|))
  refine ⟨(2 * B) * ‖p‖, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hnorm : 1 * ‖g‖ ≤ 2 * B := by
    refine TauCeti.mul_norm_le_of_forall_add_inner_le zero_le_one (Set.subset_univ _) hB
      fun x' _ ↦ ?_
    rw [real_inner_comm]
    exact Optimization.mem_hilbertSubdiff_iff.mp hg x'
  rw [one_mul] at hnorm
  exact le_trans (real_inner_le_norm g p) (mul_le_mul_of_nonneg_right hnorm (norm_nonneg p))

end DescentDirection

/-! ### Nonmonotone Armijo-Type Line Search Condition -/

section NonmonotoneArmijo

/-- Lookback index window `[max 1 (k - c), k]` for `k ≥ 1` (and `{0}` at `k = 0`) in the
nonmonotone Armijo line search. -/
def armijoWindow (c k : ℕ) : Finset ℕ :=
  if k = 0 then {0} else Finset.Icc (max 1 (k - c)) k

/-- Definitional unfolding of `armijoWindow`. -/
theorem armijoWindow_def (c k : ℕ) :
    armijoWindow c k = if k = 0 then {0} else Finset.Icc (max 1 (k - c)) k := rfl

/-- At `k = 0`, `armijoWindow c 0` is `{0}`. -/
@[simp, grind =]
theorem armijoWindow_zero (c : ℕ) : armijoWindow c 0 = {0} := by
  simp [armijoWindow_def]

/-- For `k ≥ 1`, `armijoWindow c k` equals `Finset.Icc (max 1 (k - c)) k`. -/
theorem armijoWindow_eq_Icc (c : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    armijoWindow c k = Finset.Icc (max 1 (k - c)) k := by
  rw [armijoWindow_def, ite_eq_right (by omega)]

/-- Membership characterization for `armijoWindow c k` when `1 ≤ k`. -/
theorem mem_armijoWindow_iff (c : ℕ) {k i : ℕ} (hk : 1 ≤ k) :
    i ∈ armijoWindow c k ↔ max 1 (k - c) ≤ i ∧ i ≤ k := by
  rw [armijoWindow_eq_Icc c hk, Finset.mem_Icc]

/-- Every index `i ∈ armijoWindow c k` satisfies `i ≤ k`. -/
theorem le_of_mem_armijoWindow {c k i : ℕ} (hi : i ∈ armijoWindow c k) : i ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [armijoWindow_zero, Finset.mem_singleton] at hi
    omega
  · exact ((mem_armijoWindow_iff c (Nat.pos_of_ne_zero hk)).mp hi).2

/-- The current iteration index `k` always belongs to `armijoWindow c k`. -/
@[simp]
theorem mem_armijoWindow_self (c k : ℕ) : k ∈ armijoWindow c k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [armijoWindow_eq_Icc c (Nat.pos_of_ne_zero hk), Finset.mem_Icc]
    exact ⟨max_le (Nat.pos_of_ne_zero hk) (Nat.sub_le k c), le_rfl⟩

/-- The nonmonotone Armijo window `armijoWindow c k` is always nonempty. -/
theorem armijoWindow_nonempty (c k : ℕ) : (armijoWindow c k).Nonempty :=
  ⟨k, mem_armijoWindow_self c k⟩

/-- With lookback parameter `c = 0`, `armijoWindow 0 k` reduces to the singleton `{k}`. -/
@[simp]
theorem armijoWindow_zero_left (k : ℕ) : armijoWindow 0 k = {k} := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [armijoWindow_eq_Icc 0 (Nat.pos_of_ne_zero hk), Nat.sub_zero,
      max_eq_right (Nat.pos_of_ne_zero hk), Finset.Icc_self]

/-- Nonmonotone Armijo reference value `max_{i ∈ armijoWindow c k} fN i (x i)`. -/
def armijoRefVal {E : Type*} (fN : ℕ → E → ℝ) (x : ℕ → E) (c k : ℕ) : ℝ :=
  (armijoWindow c k).sup' (armijoWindow_nonempty c k) (fun i ↦ fN i (x i))

/-- Definitional unfolding of `armijoRefVal`. -/
theorem armijoRefVal_def {E : Type*} (fN : ℕ → E → ℝ) (x : ℕ → E) (c k : ℕ) :
    armijoRefVal fN x c k =
      (armijoWindow c k).sup' (armijoWindow_nonempty c k) (fun i ↦ fN i (x i)) := rfl

/-- Congruence for `armijoRefVal` when two iterate sequences agree on `armijoWindow c k`. -/
theorem armijoRefVal_congr {E : Type*} (fN : ℕ → E → ℝ) {x y : ℕ → E} (c k : ℕ)
    (hxy : ∀ i ∈ armijoWindow c k, x i = y i) :
    armijoRefVal fN x c k = armijoRefVal fN y c k := by
  rw [armijoRefVal_def, armijoRefVal_def]
  exact Finset.sup'_congr (armijoWindow_nonempty c k) rfl fun i hi ↦ by rw [hxy i hi]

/-- Every window iterate objective `fN i (x i)` (`i ∈ armijoWindow c k`) is bounded above by
`armijoRefVal fN x c k`. -/
theorem le_armijoRefVal {E : Type*} (fN : ℕ → E → ℝ) (x : ℕ → E) (c k : ℕ)
    {i : ℕ} (hi : i ∈ armijoWindow c k) :
    fN i (x i) ≤ armijoRefVal fN x c k :=
  Finset.le_sup' (fun j ↦ fN j (x j)) hi

/-- The current objective value `fN k (x k)` is bounded above by `armijoRefVal fN x c k`. -/
theorem self_le_armijoRefVal {E : Type*} (fN : ℕ → E → ℝ) (x : ℕ → E) (c k : ℕ) :
    fN k (x k) ≤ armijoRefVal fN x c k :=
  le_armijoRefVal fN x c k (mem_armijoWindow_self c k)

/-- With lookback parameter `c = 0`, `armijoRefVal fN x 0 k` equals `fN k (x k)`. -/
@[simp]
theorem armijoRefVal_zero_left {E : Type*} (fN : ℕ → E → ℝ) (x : ℕ → E) (k : ℕ) :
    armijoRefVal fN x 0 k = fN k (x k) := by
  simp [armijoRefVal_def]

/-- Nonmonotone Armijo-type line search condition at iteration `k`:
`fN k (x k + α • p k) ≤ armijoRefVal fN x c k - η * α * ‖p k‖ ^ 2`. -/
def SatisfiesArmijo {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (η : ℝ) (c k : ℕ) (α : ℝ) : Prop :=
  fN k (x k + α • p k) ≤ armijoRefVal fN x c k - η * α * ‖p k‖ ^ 2

/-- Definitional unfolding of `SatisfiesArmijo`. -/
theorem satisfiesArmijo_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (η : ℝ) (c k : ℕ) (α : ℝ) :
    SatisfiesArmijo fN x p η c k α =
      (fN k (x k + α • p k) ≤ armijoRefVal fN x c k - η * α * ‖p k‖ ^ 2) := rfl

/-- Characterization of `SatisfiesArmijo` by its defining inequality. -/
@[simp, grind =]
theorem satisfiesArmijo_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (η : ℝ) (c k : ℕ) (α : ℝ) :
    SatisfiesArmijo fN x p η c k α ↔
      fN k (x k + α • p k) ≤ armijoRefVal fN x c k - η * α * ‖p k‖ ^ 2 := Iff.rfl

/-- Congruence for `SatisfiesArmijo` when `x` and `p` agree on indices `≤ k`. -/
theorem satisfiesArmijo_congr {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) {x₁ x₂ p₁ p₂ : ℕ → E} (η : ℝ) (c k : ℕ) (α : ℝ)
    (hx : ∀ i ≤ k, x₁ i = x₂ i) (hp : p₁ k = p₂ k) :
    SatisfiesArmijo fN x₁ p₁ η c k α ↔ SatisfiesArmijo fN x₂ p₂ η c k α := by
  rw [satisfiesArmijo_def, satisfiesArmijo_def, hx k le_rfl, hp,
    armijoRefVal_congr fN c k fun i hi ↦ hx i (le_of_mem_armijoWindow hi)]

end NonmonotoneArmijo

/-! ### Candidate Step Sizes and Algorithm 1: LS-SPS -/

section LSSPSAlgorithm

/-- First candidate step size `d_k = min 1 (C₂ / max k 1)` in LS-SPS. -/
def lsCand1 (C₂ : ℝ) (k : ℕ) : ℝ :=
  min 1 (C₂ / ((max k 1 : ℕ) : ℝ))

/-- Definitional unfolding of `lsCand1`. -/
theorem lsCand1_def (C₂ : ℝ) (k : ℕ) :
    lsCand1 C₂ k = min 1 (C₂ / ((max k 1 : ℕ) : ℝ)) := rfl

/-- Second candidate step size `(d_k + 1 / max k 1) / 2` in LS-SPS. -/
def lsCand2 (C₂ : ℝ) (k : ℕ) : ℝ :=
  (lsCand1 C₂ k + 1 / ((max k 1 : ℕ) : ℝ)) / 2

/-- Definitional unfolding of `lsCand2`. -/
theorem lsCand2_def (C₂ : ℝ) (k : ℕ) :
    lsCand2 C₂ k = (lsCand1 C₂ k + 1 / ((max k 1 : ℕ) : ℝ)) / 2 := rfl

/-- Fallback step size `1 / max k 1` in LS-SPS when neither candidate satisfies Armijo. -/
def lsFallback (k : ℕ) : ℝ :=
  1 / ((max k 1 : ℕ) : ℝ)

/-- Definitional unfolding of `lsFallback`. -/
theorem lsFallback_def (k : ℕ) :
    lsFallback k = 1 / ((max k 1 : ℕ) : ℝ) := rfl

/-- Deterministic LS-SPS step-size selector: tries `lsCand1`, then `lsCand2`, else `lsFallback`. -/
def selectLSStepSize {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ) : ℝ :=
  @ite ℝ (SatisfiesArmijo fN x p η c k (lsCand1 C₂ k)) (Classical.propDecidable _)
    (lsCand1 C₂ k)
    (@ite ℝ (SatisfiesArmijo fN x p η c k (lsCand2 C₂ k)) (Classical.propDecidable _)
      (lsCand2 C₂ k) (lsFallback k))

/-- Definitional unfolding of `selectLSStepSize`. -/
theorem selectLSStepSize_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ) :
    selectLSStepSize fN x p C₂ η c k =
      @ite ℝ (SatisfiesArmijo fN x p η c k (lsCand1 C₂ k)) (Classical.propDecidable _)
        (lsCand1 C₂ k)
        (@ite ℝ (SatisfiesArmijo fN x p η c k (lsCand2 C₂ k)) (Classical.propDecidable _)
          (lsCand2 C₂ k) (lsFallback k)) := rfl

/-- Congruence for `selectLSStepSize` when `x` and `p` agree on indices `≤ k`. -/
theorem selectLSStepSize_congr {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) {x₁ x₂ p₁ p₂ : ℕ → E} (C₂ η : ℝ) (c k : ℕ)
    (hx : ∀ i ≤ k, x₁ i = x₂ i) (hp : p₁ k = p₂ k) :
    selectLSStepSize fN x₁ p₁ C₂ η c k = selectLSStepSize fN x₂ p₂ C₂ η c k := by
  have h1 : SatisfiesArmijo fN x₁ p₁ η c k (lsCand1 C₂ k) ↔
      SatisfiesArmijo fN x₂ p₂ η c k (lsCand1 C₂ k) :=
    satisfiesArmijo_congr fN η c k (lsCand1 C₂ k) hx hp
  have h2 : SatisfiesArmijo fN x₁ p₁ η c k (lsCand2 C₂ k) ↔
      SatisfiesArmijo fN x₂ p₂ η c k (lsCand2 C₂ k) :=
    satisfiesArmijo_congr fN η c k (lsCand2 C₂ k) hx hp
  rw [selectLSStepSize_def, selectLSStepSize_def]
  by_cases ha1 : SatisfiesArmijo fN x₁ p₁ η c k (lsCand1 C₂ k)
  · rw [ite_eq_left ha1, ite_eq_left (h1.mp ha1)]
  · rw [ite_eq_right ha1, ite_eq_right (mt h1.mpr ha1)]
    by_cases ha2 : SatisfiesArmijo fN x₁ p₁ η c k (lsCand2 C₂ k)
    · rw [ite_eq_left ha2, ite_eq_left (h2.mp ha2)]
    · rw [ite_eq_right ha2, ite_eq_right (mt h2.mpr ha2)]

private lemma max_nat_one_pos (k : ℕ) : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)

private lemma max_nat_one_eq {k : ℕ} (hk : k ≥ 1) : ((max k 1 : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.max_eq_left hk]

/-- The fallback step size `lsFallback k` is strictly positive for all `k`. -/
theorem lsFallback_pos (k : ℕ) : 0 < lsFallback k :=
  div_pos zero_lt_one (max_nat_one_pos k)

/-- The first candidate step size `lsCand1 C₂ k` is strictly positive whenever `0 < C₂`. -/
theorem lsCand1_pos {C₂ : ℝ} (hC2 : 0 < C₂) (k : ℕ) : 0 < lsCand1 C₂ k :=
  lt_min zero_lt_one (div_pos hC2 (max_nat_one_pos k))

/-- The first candidate step size `lsCand1 C₂ k` is nonnegative whenever `0 ≤ C₂`. -/
theorem lsCand1_nonneg {C₂ : ℝ} (hC2 : 0 ≤ C₂) (k : ℕ) : 0 ≤ lsCand1 C₂ k :=
  le_min zero_le_one (div_nonneg hC2 (max_nat_one_pos k).le)

/-- The second candidate step size `lsCand2 C₂ k` is strictly positive whenever `0 < C₂`. -/
theorem lsCand2_pos {C₂ : ℝ} (hC2 : 0 < C₂) (k : ℕ) : 0 < lsCand2 C₂ k :=
  div_pos (add_pos (lsCand1_pos hC2 k) (lsFallback_pos k)) zero_lt_two

/-- The second candidate step size `lsCand2 C₂ k` is nonnegative whenever `0 ≤ C₂`. -/
theorem lsCand2_nonneg {C₂ : ℝ} (hC2 : 0 ≤ C₂) (k : ℕ) : 0 ≤ lsCand2 C₂ k :=
  div_nonneg (add_nonneg (lsCand1_nonneg hC2 k) (lsFallback_pos k).le) zero_le_two

/-- The selected LS-SPS step size is strictly positive whenever `0 < C₂`. -/
theorem selectLSStepSize_pos {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) {C₂ : ℝ} (hC2 : 0 < C₂) (η : ℝ) (c k : ℕ) :
    0 < selectLSStepSize fN x p C₂ η c k := by
  rw [selectLSStepSize_def]
  split_ifs
  · exact lsCand1_pos hC2 k
  · exact lsCand2_pos hC2 k
  · exact lsFallback_pos k

/-- The selected LS-SPS step size is nonnegative whenever `0 ≤ C₂`. -/
theorem selectLSStepSize_nonneg {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) {C₂ : ℝ} (hC2 : 0 ≤ C₂) (η : ℝ) (c k : ℕ) :
    0 ≤ selectLSStepSize fN x p C₂ η c k := by
  rw [selectLSStepSize_def]
  split_ifs
  · exact lsCand1_nonneg hC2 k
  · exact lsCand2_nonneg hC2 k
  · exact (lsFallback_pos k).le

/-- Ordering `lsFallback k ≤ lsCand1 C₂ k` for `1 < C₂` and `k ≥ 1`. -/
theorem lsFallback_le_lsCand1 {C₂ : ℝ} (hC2 : 1 < C₂) {k : ℕ} (hk : k ≥ 1) :
    lsFallback k ≤ lsCand1 C₂ k := by
  rw [lsFallback_def, lsCand1_def, max_nat_one_eq hk]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact le_min ((div_le_one hk_pos).mpr hk_ge_one)
    (div_le_div_of_nonneg_right hC2.le hk_pos.le)

/-- Ordering `lsFallback k ≤ lsCand2 C₂ k` for `1 < C₂` and `k ≥ 1`. -/
theorem lsFallback_le_lsCand2 {C₂ : ℝ} (hC2 : 1 < C₂) {k : ℕ} (hk : k ≥ 1) :
    lsFallback k ≤ lsCand2 C₂ k := by
  have hle := lsFallback_le_lsCand1 hC2 hk
  rw [lsCand2_def, ← lsFallback_def]
  linarith

/-- Ordering `lsCand2 C₂ k ≤ lsCand1 C₂ k` for `1 < C₂` and `k ≥ 1`. -/
theorem lsCand2_le_lsCand1 {C₂ : ℝ} (hC2 : 1 < C₂) {k : ℕ} (hk : k ≥ 1) :
    lsCand2 C₂ k ≤ lsCand1 C₂ k := by
  have hle := lsFallback_le_lsCand1 hC2 hk
  rw [lsCand2_def, ← lsFallback_def]
  linarith

/-- For `0 < C₁ < 1 < C₂` and `k ≥ 1`, `lsFallback k` lies in `[C₁ / k, C₂ / k]`. -/
theorem lsFallback_mem_Icc {C₁ C₂ : ℝ} (hC1 : 0 < C₁) (hC1_lt : C₁ < 1) (hC2 : 1 < C₂)
    {k : ℕ} (hk : k ≥ 1) :
    lsFallback k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ)) := by
  rw [lsFallback_def, max_nat_one_eq hk, Set.mem_Icc]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hinv : 1 ≤ C₁⁻¹ := by simpa using one_div_le_one_div_of_le hC1 hC1_lt.le
  have hlow : C₁ / (k : ℝ) ≤ 1 / (k : ℝ) := calc
    C₁ / (k : ℝ) = (C₁ / (k : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (C₁ / (k : ℝ)) * C₁⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (div_pos hC1 hk_pos).le
    _ = 1 / (k : ℝ) := by field_simp [hC1.ne']
  exact ⟨hlow, div_le_div_of_nonneg_right hC2.le hk_pos.le⟩

/-- For `0 < C₁ < 1 < C₂` and `k ≥ 1`, `lsCand1 C₂ k` lies in `[C₁ / k, C₂ / k]`. -/
theorem lsCand1_mem_Icc {C₁ C₂ : ℝ} (hC1 : 0 < C₁) (hC1_lt : C₁ < 1) (hC2 : 1 < C₂)
    {k : ℕ} (hk : k ≥ 1) :
    lsCand1 C₂ k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ)) := by
  have hfb := lsFallback_mem_Icc hC1 hC1_lt hC2 hk
  refine ⟨le_trans hfb.1 (lsFallback_le_lsCand1 hC2 hk), ?_⟩
  rw [lsCand1_def, max_nat_one_eq hk]
  exact min_le_right _ _

/-- For `0 < C₁ < 1 < C₂` and `k ≥ 1`, `lsCand2 C₂ k` lies in `[C₁ / k, C₂ / k]`. -/
theorem lsCand2_mem_Icc {C₁ C₂ : ℝ} (hC1 : 0 < C₁) (hC1_lt : C₁ < 1) (hC2 : 1 < C₂)
    {k : ℕ} (hk : k ≥ 1) :
    lsCand2 C₂ k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ)) :=
  ⟨le_trans (lsFallback_mem_Icc hC1 hC1_lt hC2 hk).1 (lsFallback_le_lsCand2 hC2 hk),
    le_trans (lsCand2_le_lsCand1 hC2 hk) (lsCand1_mem_Icc hC1 hC1_lt hC2 hk).2⟩

/-- For `0 < C₁ < 1 < C₂` and `k ≥ 1`, `selectLSStepSize` lies in `[C₁ / k, C₂ / k]`. -/
theorem selectLSStepSize_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) {C₁ C₂ : ℝ}
    (hC1 : 0 < C₁) (hC1_lt : C₁ < 1) (hC2 : 1 < C₂) (η : ℝ) (c : ℕ) {k : ℕ} (hk : k ≥ 1) :
    selectLSStepSize fN x p C₂ η c k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ)) := by
  rw [selectLSStepSize_def]
  split_ifs
  · exact lsCand1_mem_Icc hC1 hC1_lt hC2 hk
  · exact lsCand2_mem_Icc hC1 hC1_lt hC2 hk
  · exact lsFallback_mem_Icc hC1 hC1_lt hC2 hk

/-- Exhaustive three-case characterization of `selectLSStepSize`. -/
theorem selectLSStepSize_mem_cases {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ) :
    selectLSStepSize fN x p C₂ η c k = lsCand1 C₂ k ∨
      selectLSStepSize fN x p C₂ η c k = lsCand2 C₂ k ∨
      selectLSStepSize fN x p C₂ η c k = lsFallback k := by
  rw [selectLSStepSize_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Whenever `selectLSStepSize` does not take the fallback value `lsFallback k`, the selected
step size satisfies the nonmonotone Armijo condition. -/
theorem selectLSStepSize_satisfiesArmijo_of_ne_fallback {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ)
    (hne : selectLSStepSize fN x p C₂ η c k ≠ lsFallback k) :
    SatisfiesArmijo fN x p η c k (selectLSStepSize fN x p C₂ η c k) := by
  by_cases h1 : SatisfiesArmijo fN x p η c k (lsCand1 C₂ k)
  · rw [selectLSStepSize_def, ite_eq_left h1]
    exact h1
  · by_cases h2 : SatisfiesArmijo fN x p η c k (lsCand2 C₂ k)
    · rw [selectLSStepSize_def, ite_eq_right h1, ite_eq_left h2]
      exact h2
    · rw [selectLSStepSize_def, ite_eq_right h1, ite_eq_right h2] at hne
      exact False.elim (hne rfl)

/-- When neither `lsCand1 C₂ k` nor `lsCand2 C₂ k` satisfies the nonmonotone Armijo condition,
`selectLSStepSize` equals `lsFallback k`. -/
theorem selectLSStepSize_eq_fallback_of_not_armijo {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ)
    (h1 : ¬ SatisfiesArmijo fN x p η c k (lsCand1 C₂ k))
    (h2 : ¬ SatisfiesArmijo fN x p η c k (lsCand2 C₂ k)) :
    selectLSStepSize fN x p C₂ η c k = lsFallback k := by
  rw [selectLSStepSize_def, ite_eq_right h1, ite_eq_right h2]

/-- Either the selected LS-SPS step size satisfies the nonmonotone Armijo condition, or it equals
the fallback step size `lsFallback k`. -/
theorem selectLSStepSize_satisfiesArmijo_or_eq_fallback {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    (fN : ℕ → E → ℝ) (x p : ℕ → E) (C₂ η : ℝ) (c k : ℕ) :
    SatisfiesArmijo fN x p η c k (selectLSStepSize fN x p C₂ η c k) ∨
      selectLSStepSize fN x p C₂ η c k = lsFallback k := by
  by_cases h : selectLSStepSize fN x p C₂ η c k = lsFallback k
  · exact Or.inr h
  · exact Or.inl (selectLSStepSize_satisfiesArmijo_of_ne_fallback fN x p C₂ η c k h)

/-- Trajectory predicate for Algorithm 1 (LS-SPS), recording Steps S0–S6 with Armijo parameter
`η ∈ (0, 1)`, lookback window `c : ℕ`, descent-direction preference in Step S1, and deterministic
nonmonotone Armijo step-size selection `selectLSStepSize` in Step S2. -/
structure IsLSSPSTraj {n m : ℕ} (Ω : Set (Euc n)) (F : Euc n → Euc m → ℝ) (ξ : ℕ → Euc m)
    (C₁ C₂ zetaUnder zetaBar η : ℝ) (c : ℕ) (x : ℕ → Euc n) (alpha zeta : ℕ → ℝ)
    (gBar gNext : ℕ → Euc n) (I : ℕ → Finset ℕ) : Prop where
  omega_nonempty : Ω.Nonempty
  omega_closed : IsClosed Ω
  omega_convex : Convex ℝ Ω
  c1_pos : 0 < C₁
  c1_lt_one : C₁ < 1
  one_lt_c2 : 1 < C₂
  zetaUnder_pos : 0 < zetaUnder
  zetaUnder_le_zetaBar : zetaUnder ≤ zetaBar
  eta_mem : η ∈ Set.Ioo 0 1
  sample_nonempty : ∀ k, (I k).Nonempty
  x0_mem : x 0 ∈ Ω
  zeta0_mem : zeta 0 ∈ Set.Icc zetaUnder zetaBar
  gBar_mem : ∀ k, gBar k ∈ Optimization.hilbertSubdiff (finsetSaaObj F (I k) ξ) (x k)
  gBar_descent : ∀ k,
    (∃ g ∈ Optimization.hilbertSubdiff (finsetSaaObj F (I k) ξ) (x k),
      IsSubgradDescentDir (finsetSaaObj F (I k) ξ) (x k) (-(zeta k • g))) →
    IsSubgradDescentDir (finsetSaaObj F (I k) ξ) (x k) (spsDir zeta gBar k)
  alpha_eq : ∀ k,
    alpha k = selectLSStepSize (fun i ↦ finsetSaaObj F (I i) ξ) x (spsDir zeta gBar) C₂ η c k
  x_succ : ∀ k, x (k + 1) = Optimization.metricProj Ω (x k - (alpha k * zeta k) • gBar k)
  gNext_mem : ∀ k, gNext k ∈ Optimization.hilbertSubdiff (finsetSaaObj F (I k) ξ) (x (k + 1))
  zeta_succ :
    ∀ k, zeta (k + 1) = spectralCoeff zetaUnder zetaBar (x (k + 1) - x k) (gNext k - gBar k)

namespace IsLSSPSTraj

variable {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m}
variable {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
variable {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}

/-- **Remark (LS-SPS as an SPS trajectory)**: Every trajectory of Algorithm 1 (LS-SPS) falls into
the framework of Algorithm 1 (SPS), satisfying `IsSPSTraj`. -/
theorem isSPSTraj
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) :
    IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I where
  omega_nonempty := htraj.omega_nonempty
  omega_closed := htraj.omega_closed
  omega_convex := htraj.omega_convex
  c1_pos := htraj.c1_pos
  c1_lt_one := htraj.c1_lt_one
  one_lt_c2 := htraj.one_lt_c2
  zetaUnder_pos := htraj.zetaUnder_pos
  zetaUnder_le_zetaBar := htraj.zetaUnder_le_zetaBar
  sample_nonempty := htraj.sample_nonempty
  x0_mem := htraj.x0_mem
  zeta0_mem := htraj.zeta0_mem
  gBar_mem := htraj.gBar_mem
  alpha_zero_nonneg := by
    rw [htraj.alpha_eq 0]
    exact selectLSStepSize_nonneg _ _ _
      (by linarith [htraj.c1_pos, htraj.c1_lt_one, htraj.one_lt_c2]) _ _ _
  alpha_mem := fun k hk ↦ by
    rw [htraj.alpha_eq k]
    exact selectLSStepSize_mem_Icc _ _ _ htraj.c1_pos htraj.c1_lt_one htraj.one_lt_c2 η c hk
  x_succ := htraj.x_succ
  gNext_mem := htraj.gNext_mem
  zeta_succ := htraj.zeta_succ

/-- Step S3 of LS-SPS written in terms of the search direction `spsDir zeta gBar k`. -/
theorem x_succ_eq_add_spsDir
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    x (k + 1) = Optimization.metricProj Ω (x k + alpha k • spsDir zeta gBar k) :=
  htraj.isSPSTraj.x_succ_eq_add_spsDir k

/-- Every iterate `x k` of LS-SPS remains in the feasible set `Ω`. -/
theorem x_mem
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    x k ∈ Ω :=
  htraj.isSPSTraj.x_mem k

/-- Every spectral coefficient `zeta k` of LS-SPS lies in `[zetaUnder, zetaBar]`. -/
theorem zeta_mem
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    zeta k ∈ Set.Icc zetaUnder zetaBar :=
  htraj.isSPSTraj.zeta_mem k

/-- Every spectral coefficient `zeta k` of LS-SPS is strictly positive. -/
theorem zeta_pos
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    0 < zeta k :=
  htraj.isSPSTraj.zeta_pos k

/-- Every step size `alpha k` of LS-SPS is strictly positive for all `k : ℕ`. -/
theorem alpha_pos
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    0 < alpha k := by
  rw [htraj.alpha_eq k]
  exact selectLSStepSize_pos _ _ _ (lt_trans one_pos htraj.one_lt_c2) _ _ _

/-- Every step size `alpha k` of LS-SPS is nonnegative. -/
theorem alpha_nonneg
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    0 ≤ alpha k :=
  (htraj.alpha_pos k).le

/-- Every LS-SPS step size `alpha k` satisfies the nonmonotone Armijo condition or equals
`lsFallback k`. -/
theorem armijo_or_fallback
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I) (k : ℕ) :
    SatisfiesArmijo (fun i ↦ finsetSaaObj F (I i) ξ) x (spsDir zeta gBar) η c k (alpha k) ∨
      alpha k = lsFallback k := by
  rw [htraj.alpha_eq k]
  exact selectLSStepSize_satisfiesArmijo_or_eq_fallback _ _ _ _ _ _ _

/-- Whenever `alpha k ≠ lsFallback k`, `alpha k` satisfies the nonmonotone Armijo condition. -/
theorem armijo_of_ne_fallback
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I)
    {k : ℕ} (hne : alpha k ≠ lsFallback k) :
    SatisfiesArmijo (fun i ↦ finsetSaaObj F (I i) ξ) x (spsDir zeta gBar) η c k (alpha k) := by
  rw [htraj.alpha_eq k] at hne ⊢
  exact selectLSStepSize_satisfiesArmijo_of_ne_fallback _ _ _ _ _ _ _ hne

end IsLSSPSTraj

export IsLSSPSTraj (isSPSTraj)

end LSSPSAlgorithm

/-! ### Concrete Non-Degenerate Witness on a 2D Hinge Loss SVM Problem -/

section ConcreteWitness

private def lsSvmFeasible : Set (Euc 2) := Metric.closedBall 0 1

private def lsSvmSample (i : ℕ) : Euc 2 :=
  if Even i then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 0]

private def lsSvmLoss (x w : Euc 2) : ℝ := 10 * ‖x‖ ^ 2 + max 0 (1 - ⟪x, w⟫_ℝ)

private def lsSvmSubgrad (x w : Euc 2) : Euc 2 :=
  (20 : ℝ) • x + if ⟪x, w⟫_ℝ ≤ 1 then -w else 0

private lemma inner_fin2 (u v : Euc 2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin2 (u : Euc 2) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

private lemma lsSvmSubgrad_mem_hilbertSubdiff (x w : Euc 2) :
    lsSvmSubgrad x w ∈ Optimization.hilbertSubdiff (fun z ↦ lsSvmLoss z w) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hquad : 10 * ‖x‖ ^ 2 + ⟪(20 : ℝ) • x, y - x⟫_ℝ ≤ 10 * ‖y‖ ^ 2 := by
    have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real x (y - x)
      rwa [add_sub_cancel] at h
    rw [real_inner_smul_left, hnorm]
    linarith [sq_nonneg ‖y - x‖]
  have hhinge :
      max 0 (1 - ⟪x, w⟫_ℝ) + ⟪if ⟪x, w⟫_ℝ ≤ 1 then -w else 0, y - x⟫_ℝ ≤
        max 0 (1 - ⟪y, w⟫_ℝ) := by
    split_ifs with hxw
    · rw [max_eq_right (sub_nonneg.mpr hxw), inner_neg_left, inner_sub_right,
        real_inner_comm y w, real_inner_comm x w]
      linarith [le_max_right (0 : ℝ) (1 - ⟪y, w⟫_ℝ)]
    · rw [max_eq_left (by linarith), inner_zero_left, add_zero]
      exact le_max_left _ _
  simp only [lsSvmLoss, lsSvmSubgrad, inner_add_left]
  linarith

private lemma mem_hilbertSubdiff_lsSvmLoss_coords {x g : Euc 2}
    (hg : g ∈ Optimization.hilbertSubdiff (fun z ↦ lsSvmLoss z (lsSvmSample 0)) x) :
    g 1 = 20 * x 1 ∧
      (x 0 < 1 → g 0 = 20 * x 0 - 1) ∧
      (1 < x 0 → g 0 = 20 * x 0) ∧
      (x 0 = 1 → 19 ≤ g 0 ∧ g 0 ≤ 20) := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hg
  have hw0 : lsSvmSample 0 0 = 1 := rfl
  have hw1 : lsSvmSample 0 1 = 0 := rfl
  have hcoord1 : g 1 = 20 * x 1 := by
    set d := g 1 - 20 * x 1
    have hquad : ∀ t : ℝ, d * t ≤ 10 * t ^ 2 := fun t ↦ by
      let y : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, x 1 + t]
      have hy0 : y 0 = x 0 := rfl
      have hy1 : y 1 = x 1 + t := rfl
      have h := hg y
      simp only [lsSvmLoss, norm_sq_fin2, inner_fin2, hw0, hw1, mul_one, mul_zero, add_zero,
        hy0, hy1] at h
      have hsub0 : (y - x) 0 = 0 := by simp [y]
      have hsub1 : (y - x) 1 = t := by simp [y]
      rw [hsub0, hsub1] at h
      dsimp only [d]
      linarith
    have h1 := hquad (d / 20)
    have hd0 : d = 0 := by nlinarith
    linarith
  have hprobe0 : ∀ t : ℝ,
      10 * x 0 ^ 2 + max 0 (1 - x 0) + g 0 * t ≤
        10 * (x 0 + t) ^ 2 + max 0 (1 - (x 0 + t)) := fun t ↦ by
    let y : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0 + t, x 1]
    have hy0 : y 0 = x 0 + t := rfl
    have hy1 : y 1 = x 1 := rfl
    have h := hg y
    simp only [lsSvmLoss, norm_sq_fin2, inner_fin2, hw0, hw1, mul_one, mul_zero, add_zero,
      hy0, hy1] at h
    have hsub0 : (y - x) 0 = t := by simp [y]
    have hsub1 : (y - x) 1 = 0 := by simp [y]
    rw [hsub0, hsub1, mul_zero, add_zero] at h
    linarith
  refine ⟨hcoord1, fun hxlt ↦ ?_, fun hxgt ↦ ?_, fun hxeq ↦ ?_⟩
  · set d := g 0 - (20 * x 0 - 1)
    have hle : ∀ t : ℝ, t ≤ 1 - x 0 → d * t ≤ 10 * t ^ 2 := fun t ht ↦ by
      have hp := hprobe0 t
      rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hp
      dsimp only [d]
      linarith
    have hd_nonpos : d ≤ 0 := by
      by_contra hd_pos
      push Not at hd_pos
      set t := min ((1 - x 0) / 2) (d / 20)
      have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
      have ht1 : d * t ≤ 10 * t ^ 2 := hle t (le_trans (min_le_left _ _) (by linarith))
      have ht2 : t ≤ d / 20 := min_le_right _ _
      nlinarith
    have hd_nonneg : 0 ≤ d := by
      by_contra hd_neg
      push Not at hd_neg
      have ht1 : d * (d / 20) ≤ 10 * (d / 20) ^ 2 := hle (d / 20) (by linarith)
      nlinarith
    linarith
  · set d := g 0 - 20 * x 0
    have hle : ∀ t : ℝ, 1 - x 0 ≤ t → d * t ≤ 10 * t ^ 2 := fun t ht ↦ by
      have hp := hprobe0 t
      rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hp
      dsimp only [d]
      linarith
    have hd_nonpos : d ≤ 0 := by
      by_contra hd_pos
      push Not at hd_pos
      have ht1 : d * (d / 20) ≤ 10 * (d / 20) ^ 2 := hle (d / 20) (by linarith)
      nlinarith
    have hd_nonneg : 0 ≤ d := by
      by_contra hd_neg
      push Not at hd_neg
      set t := max ((1 - x 0) / 2) (d / 20)
      have ht_neg : t < 0 := max_lt (by linarith) (by linarith)
      have ht1 : d * t ≤ 10 * t ^ 2 := hle t (le_trans (by linarith) (le_max_left _ _))
      have ht2 : d / 20 ≤ t := le_max_right _ _
      nlinarith
    linarith
  · constructor
    · by_contra hlt
      push Not at hlt
      have ht_neg : (g 0 - 19) / 20 < 0 := by linarith
      have hp := hprobe0 ((g 0 - 19) / 20)
      rw [hxeq, sub_self, max_self, show 1 - (1 + (g 0 - 19) / 20) = -((g 0 - 19) / 20) by ring,
        max_eq_right (by linarith)] at hp
      nlinarith
    · by_contra hgt
      push Not at hgt
      have ht_pos : 0 < (g 0 - 20) / 20 := by linarith
      have hp := hprobe0 ((g 0 - 20) / 20)
      rw [hxeq, sub_self, max_self, show 1 - (1 + (g 0 - 20) / 20) = -((g 0 - 20) / 20) by ring,
        max_eq_left (by linarith)] at hp
      nlinarith

private lemma lsSvmSubgrad_isSubgradDescentDir (x : Euc 2) {ζ : ℝ}
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ 10000) :
    IsSubgradDescentDir (fun z ↦ lsSvmLoss z (lsSvmSample 0)) x
      (-(ζ • lsSvmSubgrad x (lsSvmSample 0))) := by
  refine ⟨2 / 10000, by norm_num, ⟨_, lsSvmSubgrad_mem_hilbertSubdiff x _⟩, ?_⟩
  rw [subgradDirectionalSup_def]
  refine csSup_le ⟨_, ⟨_, lsSvmSubgrad_mem_hilbertSubdiff x _, rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨hg1, hlt, hgt, heq⟩ := mem_hilbertSubdiff_lsSvmLoss_coords hg
  set g₀ := lsSvmSubgrad x (lsSvmSample 0)
  have hw0 : lsSvmSample 0 0 = 1 := rfl
  have hw1 : lsSvmSample 0 1 = 0 := rfl
  have hinner_eq : ⟪g, -(ζ • g₀)⟫_ℝ = -ζ * (g 0 * g₀ 0 + g 1 * g₀ 1) := by
    rw [inner_neg_right, real_inner_smul_right, inner_fin2]
    ring
  have hnorm_eq : ‖-(ζ • g₀)‖ ^ 2 = ζ ^ 2 * (g₀ 0 ^ 2 + g₀ 1 ^ 2) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hζ_pos.le, mul_pow, norm_sq_fin2]
  have hg_inner : g 0 * g₀ 0 + g 1 * g₀ 1 ≥ g₀ 0 ^ 2 + g₀ 1 ^ 2 := by
    rcases lt_trichotomy (x 0) 1 with hxlt | hxeq | hxgt
    · have hle : ⟪x, lsSvmSample 0⟫_ℝ ≤ 1 := by
        rw [inner_fin2, hw0, hw1]
        linarith
      have hg0 : g 0 = 20 * x 0 - 1 := hlt hxlt
      have hg₀0 : g₀ 0 = 20 * x 0 - 1 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_left hle, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.neg_apply, hw0]
        ring
      have hg₀1 : g₀ 1 = 20 * x 1 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_left hle, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.neg_apply, hw1]
        ring
      rw [hg0, hg1, hg₀0, hg₀1]
      linarith
    · obtain ⟨hg0_lo, _⟩ := heq hxeq
      have hle : ⟪x, lsSvmSample 0⟫_ℝ ≤ 1 := by
        rw [inner_fin2, hw0, hw1, hxeq]
        norm_num
      have hg₀0 : g₀ 0 = 19 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_left hle, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.neg_apply, hw0, hxeq]
        norm_num
      have hg₀1 : g₀ 1 = 20 * x 1 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_left hle, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.neg_apply, hw1]
        ring
      rw [hg1, hg₀0, hg₀1]
      nlinarith
    · have hg0 : g 0 = 20 * x 0 := hgt hxgt
      have hnot : ¬ (⟪x, lsSvmSample 0⟫_ℝ ≤ 1) := by
        rw [inner_fin2, hw0, hw1]
        linarith
      have hg₀0 : g₀ 0 = 20 * x 0 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_right hnot, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply]
        ring
      have hg₀1 : g₀ 1 = 20 * x 1 := by
        simp only [g₀, lsSvmSubgrad, ite_eq_right hnot, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply]
        ring
      rw [hg0, hg1, hg₀0, hg₀1]
      linarith
  dsimp only
  rw [hinner_eq, hnorm_eq]
  have hsq_nonneg : 0 ≤ g₀ 0 ^ 2 + g₀ 1 ^ 2 := by positivity
  have h1 : -ζ * (g 0 * g₀ 0 + g 1 * g₀ 1) ≤ -ζ * (g₀ 0 ^ 2 + g₀ 1 ^ 2) := by nlinarith
  have h2 : -ζ * (g₀ 0 ^ 2 + g₀ 1 ^ 2) ≤ -(2 / 10000 / 2) * (ζ ^ 2 * (g₀ 0 ^ 2 + g₀ 1 ^ 2)) := by
    have hcoeff : (2 / 10000 / 2) * ζ ^ 2 ≤ ζ := by nlinarith
    nlinarith
  linarith

private def lsSvmStepState : ℕ → Euc 2 × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let xk := (lsSvmStepState k).1
    let zk := (lsSvmStepState k).2
    let gk := lsSvmSubgrad xk (lsSvmSample 0)
    let fN : ℕ → Euc 2 → ℝ := fun _ z ↦ lsSvmLoss z (lsSvmSample 0)
    let xSeq : ℕ → Euc 2 := fun i ↦ if i ≤ k then (lsSvmStepState i).1 else 0
    let pSeq : ℕ → Euc 2 := fun i ↦
      if i ≤ k then -((lsSvmStepState i).2 • lsSvmSubgrad (lsSvmStepState i).1 (lsSvmSample 0))
      else 0
    let ak := selectLSStepSize fN xSeq pSeq 100 (1 / 10000) 5 k
    let xnext := Optimization.metricProj lsSvmFeasible (xk - (ak * zk) • gk)
    let gnext := lsSvmSubgrad xnext (lsSvmSample 0)
    (xnext, spectralCoeff (1 / 10000) 10000 (xnext - xk) (gnext - gk))
termination_by k => k
decreasing_by all_goals omega

private lemma lsSvmStepState_zeta_mem (k : ℕ) :
    (lsSvmStepState k).2 ∈ Set.Icc (1 / 10000 : ℝ) 10000 := by
  cases k with
  | zero =>
    rw [lsSvmStepState]
    exact ⟨by norm_num, by norm_num⟩
  | succ k =>
    rw [lsSvmStepState]
    exact spectralCoeff_mem_Icc (by norm_num) _ _

private lemma lsSvmStepState_isLSSPSTraj (I : ℕ → Finset ℕ) (hI : ∀ k, I k = {0}) :
    IsLSSPSTraj lsSvmFeasible lsSvmLoss lsSvmSample (1 / 100) 100 (1 / 10000) 10000
      (1 / 10000) 5
      (fun k ↦ (lsSvmStepState k).1)
      (fun k ↦ selectLSStepSize (fun i ↦ finsetSaaObj lsSvmLoss (I i) lsSvmSample)
        (fun j ↦ (lsSvmStepState j).1)
        (spsDir (fun j ↦ (lsSvmStepState j).2)
          (fun j ↦ lsSvmSubgrad (lsSvmStepState j).1 (lsSvmSample 0)))
        100 (1 / 10000) 5 k)
      (fun k ↦ (lsSvmStepState k).2)
      (fun k ↦ lsSvmSubgrad (lsSvmStepState k).1 (lsSvmSample 0))
      (fun k ↦ lsSvmSubgrad (lsSvmStepState (k + 1)).1 (lsSvmSample 0))
      I := by
  let x : ℕ → Euc 2 := fun k ↦ (lsSvmStepState k).1
  let zeta : ℕ → ℝ := fun k ↦ (lsSvmStepState k).2
  let gBar : ℕ → Euc 2 := fun k ↦ lsSvmSubgrad (x k) (lsSvmSample 0)
  let alpha : ℕ → ℝ :=
    fun k ↦ selectLSStepSize (fun i ↦ finsetSaaObj lsSvmLoss (I i) lsSvmSample)
      x (spsDir zeta gBar) 100 (1 / 10000) 5 k
  have hfin : (fun i : ℕ ↦ finsetSaaObj lsSvmLoss (I i) lsSvmSample) =
      fun _ z ↦ lsSvmLoss z (lsSvmSample 0) := by
    ext i z
    simp [hI i, finsetSaaObj_def]
  have hp : spsDir zeta gBar =
      fun i ↦ -((lsSvmStepState i).2 • lsSvmSubgrad (lsSvmStepState i).1 (lsSvmSample 0)) := by
    ext i
    rw [spsDir_def]
  have hx0 : x 0 ∈ lsSvmFeasible := by
    change (lsSvmStepState 0).1 ∈ Metric.closedBall 0 1
    rw [lsSvmStepState]
    exact Metric.mem_closedBall_self zero_le_one
  have halpha : ∀ k, alpha k = selectLSStepSize (fun _ z ↦ lsSvmLoss z (lsSvmSample 0))
      (fun i ↦ if i ≤ k then (lsSvmStepState i).1 else 0)
      (fun i ↦ if i ≤ k then
        -((lsSvmStepState i).2 • lsSvmSubgrad (lsSvmStepState i).1 (lsSvmSample 0)) else 0)
      100 (1 / 10000) 5 k := fun k ↦ by
    dsimp only [alpha]
    rw [hfin, hp]
    exact selectLSStepSize_congr _ _ _ _ _
      (fun i hi ↦ (ite_eq_left hi).symm) (ite_eq_left le_rfl).symm
  have hx_succ : ∀ k,
      x (k + 1) = Optimization.metricProj lsSvmFeasible (x k - (alpha k * zeta k) • gBar k) :=
    fun k ↦ by
      change (lsSvmStepState (k + 1)).1 =
        Optimization.metricProj lsSvmFeasible (x k - (alpha k * zeta k) • gBar k)
      rw [lsSvmStepState, halpha k]
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun k ↦ ⟨0, by rw [hI k]; exact Finset.mem_singleton_self 0⟩,
    hx0, lsSvmStepState_zeta_mem 0, ?_, ?_, fun _ ↦ rfl, hx_succ, ?_, ?_⟩
  · intro k
    rw [congrFun hfin k]
    exact lsSvmSubgrad_mem_hilbertSubdiff _ _
  · intro k _
    rw [congrFun hfin k, spsDir_def]
    have hz := lsSvmStepState_zeta_mem k
    exact lsSvmSubgrad_isSubgradDescentDir (x k) (by linarith [hz.1]) hz.2
  · intro k
    rw [congrFun hfin k]
    exact lsSvmSubgrad_mem_hilbertSubdiff _ _
  · intro k
    change (lsSvmStepState (k + 1)).2 =
      spectralCoeff (1 / 10000) 10000 (x (k + 1) - x k)
        (lsSvmSubgrad (x (k + 1)) (lsSvmSample 0) - gBar k)
    rw [hx_succ k, lsSvmStepState, halpha k]

/-- Non-degenerate 2D witness verifying joint satisfiability of `IsLSSPSTraj` on the
$L_2$-regularized Hinge Loss SVM objective over the unit Euclidean ball in `ℝ²`. -/
theorem exists_nondegenerate_lsSpsTraj :
    ∃ (Ω : Set (Euc 2)) (F : Euc 2 → Euc 2 → ℝ) (ξ : ℕ → Euc 2)
      (C₁ C₂ zetaUnder zetaBar η : ℝ) (c : ℕ) (x : ℕ → Euc 2) (alpha zeta : ℕ → ℝ)
      (gBar gNext : ℕ → Euc 2) (I : ℕ → Finset ℕ),
      IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I :=
  ⟨lsSvmFeasible, lsSvmLoss, lsSvmSample, 1 / 100, 100, 1 / 10000, 10000, 1 / 10000, 5,
    _, _, _, _, _, fun _ ↦ {0}, lsSvmStepState_isLSSPSTraj _ (fun _ ↦ rfl)⟩

/-! ### Inherited Convergence Theorems for Algorithm LS-SPS (Remark) -/

section LSSPSConvergence

/-- Almost-sure convergence of Algorithm LS-SPS on a compact convex feasible set `Ω` under
Assumption A1, inherited via `IsLSSPSTraj.isSPSTraj`. -/
theorem lsSps_convergence_compact {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P) (hΩ_comp : IsCompact Ω)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb}
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P)
    (hξ_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (ξ i) (ξ j) μ)
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ}
    {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsLSSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar η c
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G) :
    (∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
    ((∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      saaSupError Ω F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
      ∀ᵐ ω ∂μ,
        ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)) :=
  sps_convergence_compact hA hΩ_comp hξ_meas hξ_map hξ_indep
    (fun ω ↦ (htraj ω).isSPSTraj) hN_pos hN_top hg_bdd

/-- Deterministic convergence of Algorithm LS-SPS on a finite-sum problem `saaObj F N ξ` over a
compact convex feasible set `Ω` once the full sample `Finset.range N` is eventually retained. -/
theorem lsSps_convergence_finiteSum {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} (hΩ_comp : IsCompact Ω)
    {N : ℕ} (hF_cont : ∀ i < N, Continuous (fun x ↦ F x (ξ i)))
    (hF_conv : ∀ i < N, ConvexOn ℝ Set.univ (fun x ↦ F x (ξ i)))
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ}
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I)
    (hI_event : ∃ k₀, ∀ k ≥ k₀, I k = Finset.range N) :
    ∃ xStar ∈ solSet Ω (saaObj F N ξ), Tendsto x atTop (𝓝 xStar) :=
  sps_convergence_finiteSum hΩ_comp hF_cont hF_conv htraj.isSPSTraj hI_event

/-- Almost-sure convergence of Algorithm LS-SPS on a closed convex feasible set `Ω` under
Assumption A1 when iterates remain in a bounded subset `ΩBar`. -/
theorem lsSps_convergence_bounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P)
    (hξ_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (ξ i) (ξ j) μ)
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ}
    {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsLSSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar η c
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hΩBar : ∃ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar ∧ ∀ k ω, x k ω ∈ ΩBar) :
    (∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
    (∀ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar → (∀ k ω, x k ω ∈ ΩBar) →
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
        saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
      ∀ᵐ ω ∂μ,
        ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)) :=
  sps_convergence_bounded hA hξ_meas hξ_map hξ_indep
    (fun ω ↦ (htraj ω).isSPSTraj) hN_pos hN_top hg_bdd hΩBar

/-- Existence of a deterministic compact feasible subset `ΩBar ⊆ Ω` containing all LS-SPS iterates
`{x_k}` almost surely under summable weighted pointwise SAA errors. -/
theorem lsSps_iterates_compact_of_summable_error {n m : ℕ} {Ω : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)}
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m}
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ}
    {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {I : ℕ → ΩProb → Finset ℕ}
    (htraj : ∀ ω, IsLSSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar η c
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (I · ω))
    (hbdd_f : BddBelow (expectedObj F P '' Ω))
    (hx₀ : ∃ x₀, ∀ ω, x 0 ω = x₀) (hα₀ : ∃ A₀, ∀ ω, alpha 0 ω ≤ A₀)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (herr_sum : ∃ xStar ∈ solSet Ω (expectedObj F P), ∃ C₄ : ℝ, ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ,
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ≤
        C₄) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar :=
  sps_iterates_compact_of_summable_error
    (fun ω ↦ (htraj ω).isSPSTraj) hbdd_f hx₀ hα₀ hg_bdd herr_sum

/-- Almost-sure convergence of Algorithm LS-SPS on an unbounded closed convex feasible set `Ω`
under Assumption A1 when weighted pointwise SAA errors at an optimal solution have uniformly
bounded series almost surely. -/
theorem lsSps_convergence_unbounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P)
    (hξ_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (ξ i) (ξ j) μ)
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ}
    {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsLSSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar η c
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hx₀ : ∃ x₀, ∀ ω, x 0 ω = x₀) (hα₀ : ∃ A₀, ∀ ω, alpha 0 ω ≤ A₀)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (herr_sum : ∃ xStar ∈ solSet Ω (expectedObj F P), ∃ C₄ : ℝ, ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦
        saaPointError F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar /
          ((k : ℝ) + 1)) ∧
      (∑' k : ℕ,
        saaPointError F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar /
          ((k : ℝ) + 1)) ≤ C₄) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ (∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar) ∧
      (∀ᵐ ω ∂μ,
        Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
      ((∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
        saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
        ∀ᵐ ω ∂μ,
          ∃ xStar' ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar')) :=
  sps_convergence_unbounded hA hξ_meas hξ_map hξ_indep
    (fun ω ↦ (htraj ω).isSPSTraj) hx₀ hα₀ hg_bdd hN_pos hN_top herr_sum

private lemma convexOn_lsSvmLoss (w : Euc 2) :
    ConvexOn ℝ Set.univ (fun z : Euc 2 ↦ lsSvmLoss z w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := lsSvmSubgrad_mem_hilbertSubdiff (a • x + b • y) w
  rw [Optimization.mem_hilbertSubdiff_iff] at h1
  have hx := h1 x
  have hy := h1 y
  have hlin : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
    calc
      a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (a • x + b • y) - (a + b) • (a • x + b • y) := by
            simp only [smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hcomb :
      a * lsSvmLoss (a • x + b • y) w + b * lsSvmLoss (a • x + b • y) w +
        ⟪lsSvmSubgrad (a • x + b • y) w,
          a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))⟫_ℝ ≤
        a * lsSvmLoss x w + b * lsSvmLoss y w := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith
  rw [hlin, inner_zero_right, add_zero] at hcomb
  have hsum_eq : a * lsSvmLoss (a • x + b • y) w + b * lsSvmLoss (a • x + b • y) w =
      lsSvmLoss (a • x + b • y) w := by
    calc
      a * lsSvmLoss (a • x + b • y) w + b * lsSvmLoss (a • x + b • y) w
          = (a + b) * lsSvmLoss (a • x + b • y) w := by ring
      _ = lsSvmLoss (a • x + b • y) w := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  exact hsum_eq ▸ hcomb

/-- Non-degenerate 2D witness establishing both joint satisfiability of `IsLSSPSTraj` and
convergence of the LS-SPS iterate sequence to `solSet` on the $L_2$-regularized Hinge Loss SVM
problem over the unit Euclidean ball. -/
theorem exists_convergent_lsSpsTraj :
    ∃ (Ω : Set (Euc 2)) (F : Euc 2 → Euc 2 → ℝ) (ξ : ℕ → Euc 2)
      (C₁ C₂ zetaUnder zetaBar η : ℝ) (c : ℕ) (x : ℕ → Euc 2) (alpha zeta : ℕ → ℝ)
      (gBar gNext : ℕ → Euc 2) (I : ℕ → Finset ℕ),
      IsLSSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I ∧
      (∃ xStar ∈ solSet Ω (saaObj F 1 ξ), Tendsto x atTop (𝓝 xStar)) := by
  have htraj := lsSvmStepState_isLSSPSTraj (fun _ ↦ Finset.range 1) (fun _ ↦ Finset.range_one)
  have hcont : ∀ i, Continuous (fun z : Euc 2 ↦ lsSvmLoss z (lsSvmSample i)) := fun i ↦
    (continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.max (continuous_const.sub (continuous_id.inner continuous_const)))
  exact ⟨lsSvmFeasible, lsSvmLoss, lsSvmSample, 1 / 100, 100, 1 / 10000, 10000,
    1 / 10000, 5, _, _, _, _, _, _, htraj,
    lsSps_convergence_finiteSum (isCompact_closedBall 0 1)
      (fun i _ ↦ hcont i) (fun i _ ↦ convexOn_lsSvmLoss (lsSvmSample i))
      htraj ⟨0, fun _ _ ↦ rfl⟩⟩

end LSSPSConvergence

end ConcreteWitness

end Papers.arxiv_2203_12681
