module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00252.WeightedShift
public import PaperLib.Analysis.InnerProductSpace.ExactSystem
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Infinite-Dimensional Invariant Subspace Lattices for Unicellular Weighted Shifts

This module formalizes under standard Lean axioms the infinite-dimensional theory of invariant
subspaces of forward weighted shifts $T$ from Section 3 of `arXiv:2205.00252v1` through
Separating Examples 3.7–3.8. (Infinite-dimensional $(T^\dagger)^2$-, $(T^\dagger)^3$-, and joint
$(T^\dagger)^2$/$(T^\dagger)^3$-invariant subspaces from Theorems 3.9–3.12 are formalized in
`Papers.arxiv_2205_00252.InfiniteDimPowers`.)

Using $\omega$-independence, quadratic closeness, compact finite-rank approximation, and the
Fredholm index-zero theorem (`TauCeti.isFredholm_one_add` and
`ContinuousLinearMap.index_one_add_eq_zero`), we prove Bari's theorem: every $\omega$-independent
sequence quadratically close to a Hilbert basis forms a Riesz basis. Applying Bari's theorem to
the forward shift orbits of vectors with minimal nonzero coordinate index $m_0$, we establish the
exact invariant subspace lattice $\mathrm{Lat}(T) = \{\bot\} \cup \{L_n : n \in \mathbb{N}\}$
and unicellularity for both Yadav–Chatterjee weights (`IsYadavChatterjeeWeight`, without the
redundant bounded-variation hypothesis) and Nikolskii weights (`IsNikolskiiWeight`), deduce
Donoghue's shift unicellularity, and separate the two weight classes via `harmonicShiftWeight`
and `alternatingDyadicWeight`.

## Main declarations

- `Papers.arxiv_2205_00252.IsOmegaIndependent`,
  `Papers.arxiv_2205_00252.not_isOmegaIndependent_zero`,
  `Papers.arxiv_2205_00252.omegaIndependent_forwardWeightedShift_orbit`,
  `Papers.arxiv_2205_00252.isOmegaIndependent_forwardWeightedShift_orbit_iff`,
  `Papers.arxiv_2205_00252.AreQuadraticallyClose`,
  `Papers.arxiv_2205_00252.IsBoundedVariationSeq`,
  `Papers.arxiv_2205_00252.isRieszBasis_of_areQuadraticallyClose_of_isOmegaIndependent`:
  $\omega$-independence of forward shift orbits, quadratic closeness, bounded variation, and
  Bari's theorem.
- `Papers.arxiv_2205_00252.IsYadavChatterjeeWeight`,
  `Papers.arxiv_2205_00252.IsNikolskiiWeight`,
  `Papers.arxiv_2205_00252.isYadavChatterjeeWeight_donoghueWeight`,
  `Papers.arxiv_2205_00252.isNikolskiiWeight_donoghueWeight`,
  `Papers.arxiv_2205_00252.latOp_forwardWeightedShift_of_yadavChatterjee`,
  `Papers.arxiv_2205_00252.latOp_forwardWeightedShift_of_nikolskii`,
  `Papers.arxiv_2205_00252.isUnicellular_forwardWeightedShift_of_yadavChatterjee`,
  `Papers.arxiv_2205_00252.isUnicellular_forwardWeightedShift_of_nikolskii`,
  `Papers.arxiv_2205_00252.isUnicellular_donoghueWeight`: unicellularity and lattice
  characterizations for Yadav–Chatterjee, Nikolskii, and Donoghue weights.
- `Papers.arxiv_2205_00252.harmonicShiftWeight`,
  `Papers.arxiv_2205_00252.harmonicShiftWeight_nikolskii_not_yadavChatterjee`,
  `Papers.arxiv_2205_00252.alternatingDyadicWeight`,
  `Papers.arxiv_2205_00252.isBoundedVariationSeq_alternatingDyadicWeight`,
  `Papers.arxiv_2205_00252.alternatingDyadicWeight_yadavChatterjee_not_nikolskii`:
  independence of the Yadav–Chatterjee and Nikolskii weight conditions.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 3, lines 684–800; Theorems 3.9–3.12 at
lines 805–1031 are in
`Papers.arxiv_2205_00252.InfiniteDimPowers` and
`Papers.arxiv_2205_00252.InfiniteDimCubeJoint`):
- Definitions and Remark 3.2 (`\label{rem 3.2}`, lines 687–701): `IsOmegaIndependent`,
  `not_isOmegaIndependent_zero`, `omegaIndependent_forwardWeightedShift_orbit`,
  `isOmegaIndependent_forwardWeightedShift_orbit_iff`, `AreQuadraticallyClose`,
  `IsBoundedVariationSeq`.
- Bari's Theorem (cited at line 736):
  `isRieszBasis_of_areQuadraticallyClose_of_isOmegaIndependent`.
- Condition, Theorem 3.5, and Theorem 3.6
  (`\label{thm 3.6}`, lines 703–743): `IsYadavChatterjeeWeight`,
  `latOp_forwardWeightedShift_of_yadavChatterjee`,
  `latOp_forwardWeightedShift_of_boundedVariation_of_yadavChatterjee`,
  `isUnicellular_forwardWeightedShift_of_yadavChatterjee`.
- Condition and Nikolskii's Theorem (lines 745–747, 936–939):
  `IsNikolskiiWeight`, `latOp_forwardWeightedShift_of_nikolskii`,
  `isUnicellular_forwardWeightedShift_of_nikolskii`.
- Example 3.7 (`\label{ex 3.7}`, lines 748–767): `harmonicShiftWeight`,
  `harmonicShiftWeight_nikolskii_not_yadavChatterjee`.
- Example 3.8 (`\label{ex 3.8}`, lines 769–800): `alternatingDyadicWeight`,
  `isBoundedVariationSeq_alternatingDyadicWeight`,
  `alternatingDyadicWeight_yadavChatterjee_not_nikolskii`.

## Formalization Notes

In Remark 3.2 (`\label{rem 3.2}`, lines 692–694), $\omega$-independence of $\{T^k x\}_{k \ge 0}$
requires $x \neq 0$ (`not_isOmegaIndependent_zero`,
`isOmegaIndependent_forwardWeightedShift_orbit_iff`, since for $x = 0$ the coefficients
$\alpha_0 = 1, \alpha_{k \ge 1} = 0$ give zero partial sums). The minor arithmetic slip
$17 + 15/16 = 272/16$ in Example 3.8 (line 796) affects only the numerical bound while leaving
$\delta < \infty$ valid. Errata for Theorems 3.9–3.11 are documented in
`Papers.arxiv_2205_00252.InfiniteDimPowers` and
`Papers.arxiv_2205_00252.InfiniteDimCubeJoint`.
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct BigOperators

namespace Papers.arxiv_2205_00252

/-! ### 1. $\omega$-Independence, Quadratic Closeness, Bounded Variation, and Bari's Theorem -/

section OmegaIndependentAndQuadraticallyClose

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E]

/-- A sequence `x : ℕ → H` is **$\omega$-independent** if whenever partial sums
`∑ k ∈ range N, α k • x k` converge to `0` as `N → ∞`, all scalars `α k` vanish. -/
def IsOmegaIndependent (x : ℕ → H) : Prop :=
  ∀ α : ℕ → ℂ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k • x k) atTop (𝓝 0) → ∀ k, α k = 0

lemma isOmegaIndependent_def (x : ℕ → H) :
    IsOmegaIndependent x =
      (∀ α : ℕ → ℂ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k • x k) atTop (𝓝 0) →
        ∀ k, α k = 0) := by rfl

@[simp, grind =] theorem isOmegaIndependent_iff (x : ℕ → H) :
    IsOmegaIndependent x ↔
      ∀ α : ℕ → ℂ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k • x k) atTop (𝓝 0) →
        ∀ k, α k = 0 := by rfl

/-- Unconditional-sum (`HasSum`) specialization of `IsOmegaIndependent`. -/
theorem IsOmegaIndependent.eq_zero_of_hasSum {x : ℕ → H} (hx : IsOmegaIndependent x)
    {α : ℕ → ℂ} (hsum : HasSum (fun k ↦ α k • x k) 0) (k : ℕ) : α k = 0 :=
  hx α hsum.tendsto_sum_nat k

/-- Scaling every term of an $\omega$-independent sequence by nonzero scalars preserves
$\omega$-independence. -/
theorem IsOmegaIndependent.smul {x : ℕ → H} (hx : IsOmegaIndependent x)
    {c : ℕ → ℂ} (hc : ∀ k, c k ≠ 0) : IsOmegaIndependent (fun k ↦ c k • x k) := by
  intro α hα k
  have hα' : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (α j * c j) • x j) atTop (𝓝 0) := by
    simpa only [smul_smul] using hα
  exact (mul_eq_zero.mp (hx (fun j ↦ α j * c j) hα' k)).resolve_right (hc k)

/-- Every nonzero vector `x : H` admits a least index `m₀ : ℕ` with `⟪e m₀, x⟫_ℂ ≠ 0`. -/
theorem exists_least_inner_basis_ne_zero (e : HilbertBasis ℕ ℂ H) {x : H} (hx : x ≠ 0) :
    ∃ m₀ : ℕ, ⟪e m₀, x⟫_ℂ ≠ 0 ∧ ∀ j < m₀, ⟪e j, x⟫_ℂ = 0 := by
  classical
  have hex : ∃ n : ℕ, ⟪e n, x⟫_ℂ ≠ 0 := by
    by_contra! hzero
    exact hx (by
      apply e.repr.injective
      rw [map_zero]
      ext n
      rw [e.repr_apply_apply]
      exact hzero n)
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ ?_⟩
  by_contra hne
  exact Nat.find_min hex hj hne

/-- For any nonzero vector `x : H` and forward weighted shift `T = forwardWeightedShift e w hw`,
the forward orbit `{x, T x, T² x, ...}` is $\omega$-independent. -/
theorem omegaIndependent_forwardWeightedShift_orbit (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {x : H} (hx : x ≠ 0) :
    IsOmegaIndependent (fun k ↦ ((forwardWeightedShift e w hw) ^ k) x) := by
  obtain ⟨m₀, hm₀_ne, hm₀_lt⟩ := exists_least_inner_basis_ne_zero e hx
  let T := forwardWeightedShift e w hw
  intro α hα k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hinner : Tendsto (fun N ↦ ⟪e (m₀ + k), ∑ j ∈ Finset.range N, α j • (T ^ j) x⟫_ℂ)
        atTop (𝓝 ⟪e (m₀ + k), (0 : H)⟫_ℂ) :=
      ((innerSL ℂ (e (m₀ + k))).continuous.tendsto 0).comp hα
    rw [inner_zero_right] at hinner
    have hev : ∀ᶠ N in atTop,
        ⟪e (m₀ + k), ∑ j ∈ Finset.range N, α j • (T ^ j) x⟫_ℂ =
          α k * (weightProd w m₀ (m₀ + k) : ℂ) * ⟪e m₀, x⟫_ℂ := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, inner_basis_forwardWeightedShift_pow_add]; ring
      · intro j hj hjk
        rw [inner_smul_right]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [ih j hlt, zero_mul]
        · by_cases hmk_lt : m₀ + k < j
          · rw [inner_basis_forwardWeightedShift_pow_lt e hw hmk_lt, mul_zero]
          · have hsplit : m₀ + k = (m₀ + k - j) + j := by omega
            have hlt_m₀ : m₀ + k - j < m₀ := by omega
            rw [hsplit, inner_basis_forwardWeightedShift_pow_add e hw (m₀ + k - j) j x,
              hm₀_lt _ hlt_m₀, mul_zero, mul_zero]
      · exact fun hkN ↦ absurd (Finset.mem_range.mpr (by omega)) hkN
    have hconst : Tendsto (fun _ : ℕ ↦ α k * (weightProd w m₀ (m₀ + k) : ℂ) * ⟪e m₀, x⟫_ℂ)
        atTop (𝓝 0) := hinner.congr' hev
    have hprod0 : α k * (weightProd w m₀ (m₀ + k) : ℂ) * ⟪e m₀, x⟫_ℂ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    have hwp : (weightProd w m₀ (m₀ + k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos m₀ (m₀ + k))
    exact ((mul_eq_zero.mp hprod0).resolve_right hm₀_ne |> mul_eq_zero.mp).resolve_right hwp

/-- The identically zero sequence is not $\omega$-independent. -/
theorem not_isOmegaIndependent_zero : ¬ IsOmegaIndependent (fun _ : ℕ ↦ (0 : H)) := fun h ↦
  one_ne_zero (h (fun k ↦ if k = 0 then 1 else 0) (by simp) 0)

/-- The forward shift orbit `{x, T x, T² x, ...}` is $\omega$-independent iff `x ≠ 0`. -/
theorem isOmegaIndependent_forwardWeightedShift_orbit_iff (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (x : H) :
    IsOmegaIndependent (fun k ↦ ((forwardWeightedShift e w hw) ^ k) x) ↔ x ≠ 0 :=
  ⟨fun h hx ↦ not_isOmegaIndependent_zero (H := H) (by simpa [hx] using h),
    omegaIndependent_forwardWeightedShift_orbit e hw⟩

/-- Two sequences `f, g : ℕ → E` are **quadratically close** if `∑' n, ‖f n - g n‖ ^ 2`
converges (`Summable (fun n ↦ ‖f n - g n‖ ^ 2)`). -/
def AreQuadraticallyClose (f g : ℕ → E) : Prop := Summable (fun n ↦ ‖f n - g n‖ ^ 2)

lemma areQuadraticallyClose_def (f g : ℕ → E) :
    AreQuadraticallyClose f g = Summable (fun n ↦ ‖f n - g n‖ ^ 2) := by rfl

@[simp, grind =] theorem areQuadraticallyClose_iff (f g : ℕ → E) :
    AreQuadraticallyClose f g ↔ Summable (fun n ↦ ‖f n - g n‖ ^ 2) := by rfl

theorem AreQuadraticallyClose.symm {f g : ℕ → E} (h : AreQuadraticallyClose f g) :
    AreQuadraticallyClose g f := by
  simpa only [areQuadraticallyClose_iff, norm_sub_rev] using h

/-- A sequence `w : ℕ → ℝ` is of **bounded variation** (in the sense of Yadav–Chatterjee) if
it is a positive bounded sequence satisfying `Summable (fun n ↦ |w n - w (n + 1)|)`. -/
def IsBoundedVariationSeq (w : ℕ → ℝ) : Prop :=
  IsPosBoundedWeight w ∧ Summable (fun n ↦ |w n - w (n + 1)|)

lemma isBoundedVariationSeq_def (w : ℕ → ℝ) :
    IsBoundedVariationSeq w = (IsPosBoundedWeight w ∧ Summable (fun n ↦ |w n - w (n + 1)|)) := by
  rfl

@[simp, grind =] theorem isBoundedVariationSeq_iff (w : ℕ → ℝ) :
    IsBoundedVariationSeq w ↔ IsPosBoundedWeight w ∧ Summable (fun n ↦ |w n - w (n + 1)|) := by
  rfl

end OmegaIndependentAndQuadraticallyClose

section BarisTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def perturbationFinRankOp (e : HilbertBasis ℕ ℂ H) (f : ℕ → H)
    (N : ℕ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range N, (innerSL ℂ (e n)).smulRight (f n - e n)

private lemma perturbationFinRankOp_apply (e : HilbertBasis ℕ ℂ H) (f : ℕ → H) (N : ℕ)
    (u : H) : perturbationFinRankOp e f N u = ∑ n ∈ Finset.range N, ⟪e n, u⟫_ℂ • (f n - e n) := by
  simp [perturbationFinRankOp, ContinuousLinearMap.smulRight_apply]

private lemma isCompactOperator_perturbationFinRankOp (e : HilbertBasis ℕ ℂ H) (f : ℕ → H)
    (N : ℕ) : IsCompactOperator (perturbationFinRankOp e f N) := by
  have hterm : ∀ n, IsCompactOperator ((innerSL ℂ (e n)).smulRight (f n - e n) : H → H) := by
    intro n
    rw [← ContinuousLinearMap.toSpanSingleton_comp]
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (f n - e n))).comp_clm (innerSL ℂ (e n))
  rw [perturbationFinRankOp]
  exact Finset.sum_induction _ (fun T : H →L[ℂ] H ↦ IsCompactOperator (T : H → H))
    (fun _ _ hf hg ↦ hf.add hg) isCompactOperator_zero (fun n _ ↦ hterm n)

private lemma cauchySeq_perturbationFinRankOp (e : HilbertBasis ℕ ℂ H) {f : ℕ → H}
    (hqc : AreQuadraticallyClose f e) : CauchySeq (perturbationFinRankOp e f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum : Summable (fun n ↦ ‖f n - e n‖ ^ 2) := hqc
  have htend : Tendsto (fun N : ℕ ↦ ∑' k, ‖f (k + N) - e (k + N)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n ↦ ‖f n - e n‖ ^ 2)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε))
  have hle : ∀ m n, N₀ ≤ m → m ≤ n →
      ‖perturbationFinRankOp e f m - perturbationFinRankOp e f n‖ < ε := by
    intro m n hm hmn
    have hdiff_le : ‖perturbationFinRankOp e f m - perturbationFinRankOp e f n‖ ≤
        √(∑' k, ‖f (k + m) - e (k + m)‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
      have hvec : (perturbationFinRankOp e f m - perturbationFinRankOp e f n) u =
          -(∑ k ∈ Finset.Ico m n, ⟪e k, u⟫_ℂ • (f k - e k)) := by
        simp only [sub_apply, perturbationFinRankOp_apply]
        rw [← Finset.sum_range_add_sum_Ico _ hmn]
        abel
      rw [hvec, norm_neg]
      have htri : ‖∑ k ∈ Finset.Ico m n, ⟪e k, u⟫_ℂ • (f k - e k)‖ ≤
          ∑ k ∈ Finset.Ico m n, ‖⟪e k, u⟫_ℂ‖ * ‖f k - e k‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico m n)
        (fun k ↦ ‖⟪e k, u⟫_ℂ‖) (fun k ↦ ‖f k - e k‖)
      have hparseval : ∑ k ∈ Finset.Ico m n, ‖⟪e k, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have hp := (InnerProductSpace.isHilbertFrame_iff.mp
          (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 u
        have htsum : ∑' k, ‖⟪e k, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 := by linarith [hp.2.1, hp.2.2]
        rw [← htsum]
        exact hp.1.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have htail_sum : ∑ k ∈ Finset.Ico m n, ‖f k - e k‖ ^ 2 ≤
          ∑' k, ‖f (k + m) - e (k + m)‖ ^ 2 := by
        have hshift : Summable (fun k ↦ ‖f (k + m) - e (k + m)‖ ^ 2) :=
          (summable_nat_add_iff m).mpr hsum
        have himg : Finset.Ico m n = (Finset.range (n - m)).image (· + m) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨hmk, hkn⟩ ↦ ⟨k - m, by omega, by omega⟩,
            fun ⟨j, hjn, hjk⟩ ↦ by omega⟩
        rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        exact hshift.sum_le_tsum (Finset.range (n - m)) fun _ _ ↦ sq_nonneg _
      calc ‖∑ k ∈ Finset.Ico m n, ⟪e k, u⟫_ℂ • (f k - e k)‖
          ≤ ∑ k ∈ Finset.Ico m n, ‖⟪e k, u⟫_ℂ‖ * ‖f k - e k‖ := htri
        _ ≤ √(∑ k ∈ Finset.Ico m n, ‖⟪e k, u⟫_ℂ‖ ^ 2) *
              √(∑ k ∈ Finset.Ico m n, ‖f k - e k‖ ^ 2) := hcs
        _ ≤ √(‖u‖ ^ 2) * √(∑' k, ‖f (k + m) - e (k + m)‖ ^ 2) := by
            gcongr
        _ = ‖u‖ * √(∑' k, ‖f (k + m) - e (k + m)‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg u)]
        _ = √(∑' k, ‖f (k + m) - e (k + m)‖ ^ 2) * ‖u‖ := mul_comm _ _
    have hlt_sq : ∑' k, ‖f (k + m) - e (k + m)‖ ^ 2 < ε ^ 2 := by
      have hd := hN₀ m hm
      rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hd
      exact hd
    exact hdiff_le.trans_lt (Real.sqrt_lt' hε |>.mpr hlt_sq)
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · exact hle m n hm hmn
  · rw [norm_sub_rev]
    exact hle n m hn hnm

private lemma one_add_limit_perturbation_apply_basis (e : HilbertBasis ℕ ℂ H) {f : ℕ → H}
    {K : H →L[ℂ] H} (hK : Tendsto (perturbationFinRankOp e f) atTop (𝓝 K)) (n : ℕ) :
    (1 + K) (e n) = f n := by
  have heval : Tendsto (fun N ↦ perturbationFinRankOp e f N (e n)) atTop (𝓝 (K (e n))) :=
    ((ContinuousLinearMap.apply ℂ H (e n)).continuous.tendsto K).comp hK
  have hev : ∀ᶠ N in atTop, perturbationFinRankOp e f N (e n) = f n - e n := by
    refine Filter.eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩
    rw [perturbationFinRankOp_apply, Finset.sum_eq_single n]
    · rw [orthonormal_iff_ite.mp e.orthonormal n n, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        one_smul]
    · intro k _ hkn
      rw [e.orthonormal.2 hkn, zero_smul]
    · exact fun hnN ↦ absurd (Finset.mem_range.mpr (by omega)) hnN
  have hKn : K (e n) = f n - e n :=
    tendsto_nhds_unique heval (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  simp [hKn]

/-- **Bari's Theorem**: If `e : HilbertBasis ℕ ℂ H`, `f : ℕ → H` is quadratically close to `e`,
and `f` is $\omega$-independent, then `f` is a Riesz basis of `H` (`IsRieszBasis ℂ f A B` for
some `0 < A ≤ B`) and in particular has dense span in `H`. -/
theorem isRieszBasis_of_areQuadraticallyClose_of_isOmegaIndependent [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) {f : ℕ → H} (hqc : AreQuadraticallyClose f e)
    (hω : IsOmegaIndependent f) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ f A B := by
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete (cauchySeq_perturbationFinRankOp e hqc)
  have hK_compact : IsCompactOperator K :=
    isCompactOperator_of_tendsto hK
      (Eventually.of_forall (isCompactOperator_perturbationFinRankOp e f))
  have h1K_fred : ContinuousLinearMap.IsFredholm (1 + K : H →L[ℂ] H) :=
    TauCeti.isFredholm_one_add hK_compact
  have h1K_idx : ContinuousLinearMap.index (1 + K : H →L[ℂ] H) = 0 :=
    ContinuousLinearMap.index_one_add_eq_zero hK_compact
  have h1K_inj : Function.Injective (1 + K : H →L[ℂ] H) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum_e : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ⟪e n, x⟫_ℂ • e n) atTop (𝓝 x) := by
      simpa only [← e.repr_apply_apply] using (e.hasSum_repr x).tendsto_sum_nat
    have hmap : Tendsto (fun N ↦ (1 + K) (∑ n ∈ Finset.range N, ⟪e n, x⟫_ℂ • e n))
        atTop (𝓝 ((1 + K) x)) := ((1 + K).continuous.tendsto x).comp hsum_e
    rw [hx] at hmap
    have hsum_f : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ⟪e n, x⟫_ℂ • f n) atTop (𝓝 0) := by
      refine hmap.congr fun N ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_smul, one_add_limit_perturbation_apply_basis e hK n]
    have hcoeff : ∀ n, ⟪e n, x⟫_ℂ = 0 := hω (fun n ↦ ⟪e n, x⟫_ℂ) hsum_f
    apply e.repr.injective
    rw [map_zero]
    ext n
    rw [e.repr_apply_apply]
    exact hcoeff n
  have _ : FiniteDimensional ℂ (H ⧸ LinearMap.range ((1 + K : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
    h1K_fred.finite_coker
  have h1K_bij : Function.Bijective (1 + K : H →L[ℂ] H) :=
    (1 + K).bijective_of_injective_of_index_eq_zero h1K_inj h1K_idx
  let V : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective (1 + K)
    (LinearMap.ker_eq_bot.mpr h1K_bij.1) (LinearMap.range_eq_top.mpr h1K_bij.2)
  have hfV : ∀ n, f n = V (e n) := fun n ↦
    (one_add_limit_perturbation_apply_basis e hK n).symm
  rw [funext hfV]
  exact ⟨_, _, e.isRieszBasis.map_continuousLinearEquiv V⟩

/-- Completeness corollary of Bari's theorem: any $\omega$-independent sequence quadratically
close to a Hilbert basis has dense closed span `⊤`. -/
theorem topologicalClosure_span_eq_top_of_areQuadraticallyClose_of_isOmegaIndependent
    [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) {f : ℕ → H} (hqc : AreQuadraticallyClose f e)
    (hω : IsOmegaIndependent f) : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤ := by
  obtain ⟨A, B, hriesz⟩ := isRieszBasis_of_areQuadraticallyClose_of_isOmegaIndependent e hqc hω
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp
    (InnerProductSpace.isRieszBasis_iff.mp hriesz).2

end BarisTheorem

/-! ### 2. Weight Conditions (3.1) and (3.4), Theorems 3.5–3.6, Nikolskii, and Examples 3.7–3.8 -/

section WeightClassesAndDonoghue

/-- Yadav–Chatterjee weight condition: positive weights `w : ℕ → ℝ` for which
`sup_{m ≥ 2, m ≤ n} ∑' k, (w_{k+m} ⋯ w_{k+n} / w_m ⋯ w_n)^2` is finite. -/
def IsYadavChatterjeeWeight (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧
  ∃ δ : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    Summable (fun k ↦ (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ∧
    (∑' k, (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ≤ δ

lemma isYadavChatterjeeWeight_def (w : ℕ → ℝ) :
    IsYadavChatterjeeWeight w =
      ((∀ n, 0 < w n) ∧
        ∃ δ : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
          Summable (fun k ↦ (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ∧
          (∑' k, (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ≤ δ) := by rfl

@[simp, grind =] theorem isYadavChatterjeeWeight_iff (w : ℕ → ℝ) :
    IsYadavChatterjeeWeight w ↔
      (∀ n, 0 < w n) ∧
      ∃ δ : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
        Summable (fun k ↦ (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ∧
        (∑' k, (weightProd w (k + m) (k + n + 1) / weightProd w m (n + 1)) ^ 2) ≤ δ := by rfl

theorem IsYadavChatterjeeWeight.pos {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) (n : ℕ) :
    0 < w n := hw.1 n

/-- Every Yadav–Chatterjee weight is square-summable (`w ∈ ℓ²`). -/
theorem IsYadavChatterjeeWeight.summable_sq {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) :
    Summable (fun n ↦ (w n) ^ 2) := by
  obtain ⟨hpos, δ, hδ⟩ := hw
  have hsum2 := (hδ 2 2 le_rfl le_rfl).1
  have hw2_ne : w 2 ≠ 0 := (hpos 2).ne'
  have hshift : Summable (fun k ↦ (w (k + 2)) ^ 2) := by
    have hmul := hsum2.mul_left ((w 2) ^ 2)
    refine hmul.congr fun k ↦ ?_
    simp only [weightProd_self_succ, div_pow]
    field_simp [hw2_ne]
  exact (summable_nat_add_iff 2).mp hshift

/-- Every Yadav–Chatterjee weight is bounded above and hence an `IsPosBoundedWeight`. -/
theorem IsYadavChatterjeeWeight.isPosBoundedWeight {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) :
    IsPosBoundedWeight w := by
  refine (isPosBoundedWeight_iff w).mpr ⟨hw.pos, ?_⟩
  have hsq : Summable (fun n ↦ (w n) ^ 2) := hw.summable_sq
  have htend : Tendsto (fun n ↦ (w n) ^ 2) atTop (𝓝 0) := hsq.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend 1 zero_lt_one)
  let S : Finset ℝ := insert 1 ((Finset.range N).image w)
  refine ⟨S.max' (Finset.insert_nonempty _ _), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  · have hlt : (w n) ^ 2 < 1 := by
      have hd := hN n (not_lt.mp hn)
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)] at hd
    have hw_lt : w n ≤ 1 := by
      by_contra! hgt
      have : 1 < (w n) ^ 2 := by nlinarith
      linarith
    exact hw_lt.trans (Finset.le_max' S 1 (Finset.mem_insert_self 1 _))

/-- Tail shift-invariance of `IsYadavChatterjeeWeight`: `fun j ↦ w (m₀ + j)` stays in the
Yadav–Chatterjee class for any `m₀ : ℕ`. -/
theorem IsYadavChatterjeeWeight.shift {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) (m₀ : ℕ) :
    IsYadavChatterjeeWeight (fun j ↦ w (m₀ + j)) := by
  obtain ⟨hpos, δ, hδ⟩ := hw
  refine ⟨fun j ↦ hpos (m₀ + j), δ, fun m n hm hmn ↦ ?_⟩
  have h := hδ (m₀ + m) (m₀ + n) (by omega) (by omega)
  have hprod : ∀ a b : ℕ,
      weightProd (fun j ↦ w (m₀ + j)) a b = weightProd w (m₀ + a) (m₀ + b) := by
    intro a b
    rw [weightProd_def, weightProd_def]
    have himg : Finset.Ico (m₀ + a) (m₀ + b) = (Finset.Ico a b).image (m₀ + ·) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_image]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨j - m₀, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨i, ⟨ha, hb⟩, hij⟩ ↦ by omega⟩
    rw [himg, Finset.prod_image (fun x _ y _ hxy ↦ by omega)]
  have hrew : (fun k ↦ (weightProd (fun j ↦ w (m₀ + j)) (k + m) (k + n + 1) /
      weightProd (fun j ↦ w (m₀ + j)) m (n + 1)) ^ 2) =
      fun k ↦ (weightProd w (k + (m₀ + m)) (k + (m₀ + n) + 1) /
        weightProd w (m₀ + m) (m₀ + n + 1)) ^ 2 := by
    ext k
    rw [hprod (k + m) (k + n + 1), hprod m (n + 1),
      show m₀ + (k + m) = k + (m₀ + m) by omega,
      show m₀ + (k + n + 1) = k + (m₀ + n) + 1 by omega,
      show m₀ + (n + 1) = m₀ + n + 1 by omega]
  rw [hrew]
  exact h

/-- Nikolskii weight condition: `w : ℕ → ℝ` is strictly positive, monotonically decreasing
(`Antitone w`), and square-summable (`Summable (fun n ↦ (w n) ^ 2)`). -/
def IsNikolskiiWeight (w : ℕ → ℝ) : Prop :=
  (∀ n, 0 < w n) ∧ Antitone w ∧ Summable (fun n ↦ (w n) ^ 2)

lemma isNikolskiiWeight_def (w : ℕ → ℝ) :
    IsNikolskiiWeight w = ((∀ n, 0 < w n) ∧ Antitone w ∧ Summable (fun n ↦ (w n) ^ 2)) := by rfl

@[simp, grind =] theorem isNikolskiiWeight_iff (w : ℕ → ℝ) :
    IsNikolskiiWeight w ↔ (∀ n, 0 < w n) ∧ Antitone w ∧ Summable (fun n ↦ (w n) ^ 2) := by rfl

theorem IsNikolskiiWeight.pos {w : ℕ → ℝ} (hw : IsNikolskiiWeight w) (n : ℕ) : 0 < w n := hw.1 n
theorem IsNikolskiiWeight.antitone {w : ℕ → ℝ} (hw : IsNikolskiiWeight w) : Antitone w := hw.2.1
theorem IsNikolskiiWeight.summable_sq {w : ℕ → ℝ} (hw : IsNikolskiiWeight w) :
    Summable (fun n ↦ (w n) ^ 2) := hw.2.2

/-- Every Nikolskii weight is bounded above by `w 0`, hence is an `IsPosBoundedWeight`. -/
theorem IsNikolskiiWeight.isPosBoundedWeight {w : ℕ → ℝ} (hw : IsNikolskiiWeight w) :
    IsPosBoundedWeight w :=
  (isPosBoundedWeight_iff w).mpr
    ⟨hw.pos, ⟨w 0, by rintro _ ⟨n, rfl⟩; exact hw.antitone (Nat.zero_le n)⟩⟩

/-- Tail shift-invariance of `IsNikolskiiWeight`: `fun j ↦ w (m₀ + j)` stays in the Nikolskii
class for any `m₀ : ℕ`. -/
theorem IsNikolskiiWeight.shift {w : ℕ → ℝ} (hw : IsNikolskiiWeight w) (m₀ : ℕ) :
    IsNikolskiiWeight (fun j ↦ w (m₀ + j)) :=
  (isNikolskiiWeight_iff _).mpr
    ⟨fun j ↦ hw.pos (m₀ + j), fun _ _ h ↦ hw.antitone (by omega),
      ((summable_nat_add_iff m₀).mpr hw.summable_sq).congr fun j ↦ by rw [add_comm m₀ j]⟩

/-- For a Nikolskii weight, `(1 / 2) ^ n` product ratios simplify via monotonicity. -/
private lemma weightProd_donoghue_ratio (k m n : ℕ) (hmn : m ≤ n) :
    weightProd donoghueWeight (k + m) (k + n + 1) / weightProd donoghueWeight m (n + 1) =
      ((1 / 2 : ℝ) ^ (n - m + 1)) ^ k := by
  have hshift : weightProd donoghueWeight (k + m) (k + n + 1) =
      ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) * weightProd donoghueWeight m (n + 1) := by
    rw [weightProd_def, weightProd_def]
    have himg : Finset.Ico (k + m) (k + n + 1) = (Finset.Ico m (n + 1)).image (k + ·) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_image]
      exact ⟨fun ⟨hmj, hjn⟩ ↦ ⟨j - k, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨i, ⟨hmi, hin⟩, hij⟩ ↦ by omega⟩
    rw [himg, Finset.prod_image (fun x _ y _ hxy ↦ by omega)]
    simp_rw [donoghueWeight_apply]
    calc ∏ i ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ (k + i)
        = ∏ i ∈ Finset.Ico m (n + 1), ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ i) :=
          Finset.prod_congr rfl fun i _ ↦ pow_add _ k i
      _ = (∏ _ ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ k) *
            ∏ i ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ i := Finset.prod_mul_distrib
      _ = ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) * ∏ i ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ i := by
          rw [Finset.prod_const, Nat.card_Ico, show n + 1 - m = n - m + 1 by omega]
  have hne : weightProd donoghueWeight m (n + 1) ≠ 0 :=
    weightProd_ne_zero isPosBoundedWeight_donoghueWeight.pos m (n + 1)
  rw [hshift, mul_div_cancel_right₀ _ hne, ← pow_mul, ← pow_mul, mul_comm]

/-- Donoghue's weight sequence `(1 / 2) ^ n` satisfies `IsYadavChatterjeeWeight`. -/
theorem isYadavChatterjeeWeight_donoghueWeight : IsYadavChatterjeeWeight donoghueWeight := by
  refine ⟨isPosBoundedWeight_donoghueWeight.pos, 4 / 3, fun m n hm hmn ↦ ?_⟩
  have hrew : (fun k ↦ (weightProd donoghueWeight (k + m) (k + n + 1) /
      weightProd donoghueWeight m (n + 1)) ^ 2) =
      fun k ↦ (((1 / 2 : ℝ) ^ (n - m + 1)) ^ 2) ^ k := by
    ext k; rw [weightProd_donoghue_ratio k m n hmn, pow_right_comm]
  rw [hrew]
  set r : ℝ := ((1 / 2 : ℝ) ^ (n - m + 1)) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_le : r ≤ 1 / 4 := by
    have hpow : (1 / 2 : ℝ) ^ (n - m + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by positivity) (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - m + 1) := by positivity
    dsimp only [r]
    nlinarith
  have hr_lt : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  refine ⟨summable_geometric_of_lt_one hr_nonneg hr_lt, ?_⟩
  rw [tsum_geometric_of_lt_one hr_nonneg hr_lt]
  have hdenom : (3 / 4 : ℝ) ≤ 1 - r := by linarith
  calc (1 - r)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hdenom
    _ = 4 / 3 := by norm_num

/-- Donoghue's weight sequence `(1 / 2) ^ n` satisfies `IsNikolskiiWeight`. -/
theorem isNikolskiiWeight_donoghueWeight : IsNikolskiiWeight donoghueWeight := by
  refine ⟨isPosBoundedWeight_donoghueWeight.pos, ?_, ?_⟩
  · intro m n hmn
    simp only [donoghueWeight_apply]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hmn
  · have hrew : (fun n : ℕ ↦ (donoghueWeight n) ^ 2) = fun n ↦ (1 / 4 : ℝ) ^ n := by
      ext n; rw [donoghueWeight_apply, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [hrew]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)

end WeightClassesAndDonoghue

section UnicellularityTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma weightProd_shift_div_le_of_yadavChatterjee {w : ℕ → ℝ}
    (hw : IsYadavChatterjeeWeight w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      Summable (fun k ↦ (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2) ∧
      (∑' k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2) ≤ C * (w n) ^ 2 := by
  obtain ⟨δ, hδ⟩ := hw.2
  obtain ⟨μ, hμ_pos, hμ⟩ := hw.isPosBoundedWeight.exists_upperBound
  refine ⟨max δ 0 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2), by positivity, fun n hn ↦ ?_⟩
  have h1 : Summable (fun k ↦ (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2) ∧
      (∑' k, (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2) ≤ δ :=
    hδ 2 n le_rfl hn
  have hterm : ∀ k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2 =
      ((w n) ^ 2 * (w (k + 1)) ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
        (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 := fun k ↦ by
    have h0n : weightProd w 0 n * w n = (w 0 * w 1) * weightProd w 2 (n + 1) := by
      rw [← weightProd_succ_right w (Nat.zero_le n), weightProd_succ_left w (by omega),
        weightProd_succ_left w (by omega), mul_assoc]
    have hk : weightProd w (k + 1) (k + 1 + n) * w (k + n + 1) =
        w (k + 1) * weightProd w (k + 2) (k + n + 1) * w (k + n + 1) := by
      have hsub : k + 1 + n = k + n + 1 := by omega
      rw [hsub, weightProd_succ_left w (by omega)]
    have hnum : weightProd w (k + 1) (k + 1 + n) = w (k + 1) * weightProd w (k + 2) (k + n + 1) :=
      mul_right_cancel₀ (hw.pos (k + n + 1)).ne' hk
    have hwn_ne : w n ≠ 0 := (hw.pos n).ne'
    have hw0_ne : w 0 ≠ 0 := (hw.pos 0).ne'
    have hw1_ne : w 1 ≠ 0 := (hw.pos 1).ne'
    have hw0n_ne : weightProd w 0 n ≠ 0 := weightProd_ne_zero hw.pos 0 n
    have hw2n_ne : weightProd w 2 (n + 1) ≠ 0 := weightProd_ne_zero hw.pos 2 (n + 1)
    have h0n' : weightProd w 0 n = (w 0 * w 1) * weightProd w 2 (n + 1) / w n :=
      eq_div_of_mul_eq hwn_ne h0n
    rw [hnum, h0n']
    field_simp [hw0_ne, hw1_ne, hwn_ne, hw2n_ne]
  have hbound : ∀ k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2 ≤
      ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
        (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 := fun k ↦ by
    rw [hterm k]
    have hsq : (w (k + 1)) ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ (hw.pos (k + 1)).le (hμ (k + 1)) 2
    gcongr
  have hsumm : Summable (fun k ↦ (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound (h1.1.mul_left _)
  refine ⟨hsumm, ?_⟩
  calc ∑' k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2
      ≤ ∑' k, ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
          (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 :=
        hsumm.tsum_le_tsum hbound (h1.1.mul_left _)
    _ = ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
          ∑' k, (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 := tsum_mul_left
    _ ≤ ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) * max δ 0 := by
        gcongr; exact h1.2.trans (le_max_left δ 0)
    _ = (max δ 0 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) * (w n) ^ 2 := by ring

omit [CompleteSpace H] in
/-- Parseval series identity for the normalized forward shift orbit of a vector `x` with
`⟪e 0, x⟫_ℂ ≠ 0`. -/
theorem norm_sub_normalized_orbit_sq_eq (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {x : H} (hx0 : ⟪e 0, x⟫_ℂ ≠ 0) (n : ℕ) :
    let T := forwardWeightedShift e w hw
    let f : ℕ → H := fun m ↦ (⟪e 0, x⟫_ℂ * (weightProd w 0 m : ℂ))⁻¹ • (T ^ m) x
    Summable (fun k ↦
      ((weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) *
        (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2) ∧
    ‖f n - e n‖ ^ 2 =
      ∑' k, ((weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) *
        (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2 := by
  intro T f
  have hp := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 (f n - e n)
  have hparseval : Summable (fun m ↦ ‖⟪e m, f n - e n⟫_ℂ‖ ^ 2) ∧
      ∑' m, ‖⟪e m, f n - e n⟫_ℂ‖ ^ 2 = ‖f n - e n‖ ^ 2 :=
    ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
  have hcoord : ∀ m : ℕ, ⟪e m, f n - e n⟫_ℂ =
      if n < m then
        ((weightProd w (m - n) m / weightProd w 0 n : ℝ) : ℂ) * (⟪e (m - n), x⟫_ℂ / ⟪e 0, x⟫_ℂ)
      else 0 := fun m ↦ by
    have hwp : (weightProd w 0 n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos 0 n)
    have hscalar : ⟪e m, f n⟫_ℂ =
        (⟪e 0, x⟫_ℂ * (weightProd w 0 n : ℂ))⁻¹ * ⟪e m, (T ^ n) x⟫_ℂ := by
      rw [inner_smul_right]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · split_ifs
      · omega
      · rw [inner_sub_right, hscalar, inner_basis_forwardWeightedShift_pow_lt e hw hlt, mul_zero,
          e.orthonormal.2 hlt.ne, sub_zero]
    · split_ifs
      · omega
      · rw [inner_sub_right, hscalar]
        have hmn := inner_basis_forwardWeightedShift_pow_add e hw 0 m x
        rw [zero_add] at hmn
        rw [hmn, orthonormal_iff_ite.mp e.orthonormal m m,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hne0 : ⟪e 0, x⟫_ℂ * (weightProd w 0 m : ℂ) ≠ 0 := mul_ne_zero hx0 hwp
        field_simp [hne0]
        simp
    · split_ifs
      · rw [inner_sub_right, hscalar]
        have hadd : (m - n) + n = m := by omega
        have hmn := inner_basis_forwardWeightedShift_pow_add e hw (m - n) n x
        rw [hadd] at hmn
        rw [hmn, e.orthonormal.2 hgt.ne', sub_zero, Complex.ofReal_div]
        ring
      · omega
  have hcoord_shift : ∀ k : ℕ, ‖⟪e (k + 1 + n), f n - e n⟫_ℂ‖ ^ 2 =
      ((weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) *
        (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2 := fun k ↦ by
    rw [hcoord (k + 1 + n)]
    split_ifs
    · rw [show k + 1 + n - n = k + 1 by omega, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg
          (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _)
          (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _))]
    · omega
  have hsumm_shift : Summable (fun k ↦ ‖⟪e (k + 1 + n), f n - e n⟫_ℂ‖ ^ 2) :=
    (summable_nat_add_iff (1 + n)).mpr hparseval.1 |>.congr fun k ↦ by
      rw [show k + (1 + n) = k + 1 + n by omega]
  have hsumm : Summable (fun k ↦
      ((weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) *
        (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2) :=
    hsumm_shift.congr hcoord_shift
  refine ⟨hsumm, ?_⟩
  rw [← hparseval.2]
  have hsplit := hparseval.1.sum_add_tsum_nat_add (n + 1)
  have hzero_head : ∑ i ∈ Finset.range (n + 1), ‖⟪e i, f n - e n⟫_ℂ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_lt : ¬ n < i := by have := Finset.mem_range.mp hi; omega
      rw [hcoord i]
      split_ifs
      simp
  rw [hzero_head, zero_add] at hsplit
  rw [← hsplit]
  refine tsum_congr fun k ↦ ?_
  rw [show k + (n + 1) = k + 1 + n by omega, hcoord_shift]

omit [CompleteSpace H] in
private lemma areQuadraticallyClose_orbit_of_yadavChatterjee (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsYadavChatterjeeWeight w) {x : H} (hx0 : ⟪e 0, x⟫_ℂ ≠ 0) :
    let T := forwardWeightedShift e w hw.isPosBoundedWeight
    AreQuadraticallyClose (fun n ↦ (⟪e 0, x⟫_ℂ * (weightProd w 0 n : ℂ))⁻¹ • (T ^ n) x) e := by
  intro T
  rw [areQuadraticallyClose_iff, ← summable_nat_add_iff 2]
  obtain ⟨C, hC_nonneg, hC⟩ := weightProd_shift_div_le_of_yadavChatterjee hw
  have hx_bound : ∀ k, ‖⟪e (k + 1), x⟫_ℂ‖ ≤ ‖x‖ := fun k ↦ by
    calc ‖⟪e (k + 1), x⟫_ℂ‖ ≤ ‖e (k + 1)‖ * ‖x‖ := norm_inner_le_norm _ _
      _ = 1 * ‖x‖ := by rw [e.orthonormal.norm_eq_one]
      _ = ‖x‖ := one_mul _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff 2).mpr hw.summable_sq).mul_left (C * (‖x‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2))
  have heq := norm_sub_normalized_orbit_sq_eq e hw.isPosBoundedWeight hx0 (n + 2)
  have hb := hC (n + 2) (by omega)
  dsimp only at heq
  rw [heq.2]
  calc ∑' k, ((weightProd w (k + 1) (k + 1 + (n + 2)) / weightProd w 0 (n + 2)) *
          (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2
      ≤ ∑' k, (weightProd w (k + 1) (k + 1 + (n + 2)) / weightProd w 0 (n + 2)) ^ 2 *
          (‖x‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 := by
        refine heq.1.tsum_le_tsum (fun k ↦ ?_) (hb.1.mul_right _)
        rw [mul_pow]
        gcongr
        exact hx_bound k
    _ = (∑' k, (weightProd w (k + 1) (k + 1 + (n + 2)) / weightProd w 0 (n + 2)) ^ 2) *
          (‖x‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 := tsum_mul_right
    _ ≤ (C * (w (n + 2)) ^ 2) * (‖x‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 := by gcongr; exact hb.2
    _ = C * (‖x‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 * (w (n + 2)) ^ 2 := by ring

omit [CompleteSpace H] in
private lemma areQuadraticallyClose_orbit_of_nikolskii (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsNikolskiiWeight w) {x : H} (hx0 : ⟪e 0, x⟫_ℂ ≠ 0) :
    let T := forwardWeightedShift e w hw.isPosBoundedWeight
    AreQuadraticallyClose (fun n ↦ (⟪e 0, x⟫_ℂ * (weightProd w 0 n : ℂ))⁻¹ • (T ^ n) x) e := by
  intro T
  rw [areQuadraticallyClose_iff, ← summable_nat_add_iff 1]
  have hparseval_x : Summable (fun k ↦ ‖⟪e (k + 1), x⟫_ℂ‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr
      ((InnerProductSpace.isHilbertFrame_iff.mp
        (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 x).1
  have hx_bound_sum : Summable (fun k ↦ (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2) := by
    refine (hparseval_x.div_const (‖⟪e 0, x⟫_ℂ‖ ^ 2)).congr fun k ↦ ?_
    rw [div_pow]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).mpr hw.summable_sq).mul_left
      ((∑' k, (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2) / (w 0) ^ 2))
  have heq := norm_sub_normalized_orbit_sq_eq e hw.isPosBoundedWeight hx0 (n + 1)
  dsimp only at heq
  rw [heq.2]
  have hratio_le : ∀ k : ℕ,
      (weightProd w (k + 1) (k + 1 + (n + 1)) / weightProd w 0 (n + 1)) ^ 2 ≤
        (w (n + 1) / w 0) ^ 2 := fun k ↦ by
    have hsplit_num : weightProd w (k + 1) (k + 1 + (n + 1)) =
        weightProd w (k + 1) (k + n + 1) * w (k + n + 1) := by
      rw [show k + 1 + (n + 1) = (k + n + 1) + 1 by omega]
      exact weightProd_succ_right w (by omega)
    have hsplit_den : weightProd w 0 (n + 1) = w 0 * weightProd w 1 (n + 1) :=
      weightProd_succ_left w (by omega)
    have hratio : weightProd w (k + 1) (k + n + 1) / weightProd w 1 (n + 1) ≤ 1 := by
      have himg : Finset.Ico (k + 1) (k + n + 1) = (Finset.Ico 1 (n + 1)).image (· + k) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - k, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨i, ⟨h1, h2⟩, hij⟩ ↦ by omega⟩
      rw [weightProd_def, weightProd_def, himg,
        Finset.prod_image (fun a _ b _ hab ↦ by omega), ← Finset.prod_div_distrib]
      refine Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (hw.pos _).le (hw.pos _).le) fun i _ ↦ ?_
      exact div_le_one_of_le₀ (hw.antitone (Nat.le_add_right i k)) (hw.pos i).le
    have hwn_kn : w (k + n + 1) ≤ w (n + 1) := hw.antitone (by omega)
    have hfrac : weightProd w (k + 1) (k + 1 + (n + 1)) / weightProd w 0 (n + 1) ≤
        w (n + 1) / w 0 := by
      rw [hsplit_num, hsplit_den, mul_comm (w 0), ← div_mul_div_comm]
      calc (weightProd w (k + 1) (k + n + 1) / weightProd w 1 (n + 1)) * (w (k + n + 1) / w 0)
          ≤ 1 * (w (n + 1) / w 0) := by
            gcongr
            · exact div_nonneg (hw.pos _).le (hw.pos _).le
            · exact (hw.pos 0).le
        _ = w (n + 1) / w 0 := one_mul _
    have hnn : 0 ≤ weightProd w (k + 1) (k + 1 + (n + 1)) / weightProd w 0 (n + 1) :=
      div_nonneg (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _)
        (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _)
    exact pow_le_pow_left₀ hnn hfrac 2
  calc ∑' k, ((weightProd w (k + 1) (k + 1 + (n + 1)) / weightProd w 0 (n + 1)) *
          (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖)) ^ 2
      ≤ ∑' k, (w (n + 1) / w 0) ^ 2 * (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 := by
        refine heq.1.tsum_le_tsum (fun k ↦ ?_) (hx_bound_sum.mul_left _)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hratio_le k) (sq_nonneg _)
    _ = (w (n + 1) / w 0) ^ 2 * ∑' k, (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2 := tsum_mul_left
    _ = (∑' k, (‖⟪e (k + 1), x⟫_ℂ‖ / ‖⟪e 0, x⟫_ℂ‖) ^ 2) / (w 0) ^ 2 * (w (n + 1)) ^ 2 := by
        rw [div_pow]; ring

omit [CompleteSpace H] in
/-- Orthonormality of the shifted basis `j ↦ e (m₀ + j)` on `tailSubspace e m₀`. -/
lemma tailBasis_orthonormal (e : HilbertBasis ℕ ℂ H) (m₀ : ℕ) :
    Orthonormal ℂ (fun j : ℕ ↦ (⟨e (m₀ + j), basis_mem_tailSubspace e (by omega)⟩ :
      tailSubspace e m₀)) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪e (m₀ + i), e (m₀ + j)⟫_ℂ = _
  rw [orthonormal_iff_ite.mp e.orthonormal]
  by_cases hij : i = j <;> simp [hij]

/-- Density of the shifted basis `j ↦ e (m₀ + j)` in `tailSubspace e m₀`. -/
lemma tailBasis_dense (e : HilbertBasis ℕ ℂ H) (m₀ : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun j : ℕ ↦
      (⟨e (m₀ + j), basis_mem_tailSubspace e (by omega)⟩ :
        tailSubspace e m₀))).topologicalClosure := by
  refine top_le_iff.mpr ((Submodule.topologicalClosure_eq_top_iff).mpr ?_)
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext1
  change (x : H) = 0
  have hlt : ∀ i < m₀, ⟪e i, (x : H)⟫_ℂ = 0 := (mem_tailSubspace_iff e m₀ x).mp x.2
  have hge : ∀ j : ℕ, ⟪e (m₀ + j), (x : H)⟫_ℂ = 0 := fun j ↦ by
    have h0 := (Submodule.mem_orthogonal _ x).mp hx
      ⟨e (m₀ + j), basis_mem_tailSubspace e (by omega)⟩ (Submodule.subset_span ⟨j, rfl⟩)
    exact h0
  apply e.repr.injective
  rw [map_zero]
  ext i
  rw [e.repr_apply_apply]
  change ⟪e i, (x : H)⟫_ℂ = 0
  by_cases hi : i < m₀
  · exact hlt i hi
  · rw [show i = m₀ + (i - m₀) by omega]; exact hge (i - m₀)

/-- Orthonormal Hilbert basis `j ↦ e (m₀ + j)` of the closed tail subspace `tailSubspace e m₀`. -/
noncomputable def tailBasis (e : HilbertBasis ℕ ℂ H) (m₀ : ℕ) :
    HilbertBasis ℕ ℂ (tailSubspace e m₀) :=
  HilbertBasis.mk (tailBasis_orthonormal e m₀) (tailBasis_dense e m₀)

lemma tailBasis_def (e : HilbertBasis ℕ ℂ H) (m₀ : ℕ) :
    tailBasis e m₀ = HilbertBasis.mk (tailBasis_orthonormal e m₀) (tailBasis_dense e m₀) := by rfl

@[simp, grind =] theorem tailBasis_apply (e : HilbertBasis ℕ ℂ H) (m₀ j : ℕ) :
    (tailBasis e m₀ j : H) = e (m₀ + j) := by
  change ((HilbertBasis.mk (tailBasis_orthonormal e m₀) (tailBasis_dense e m₀) j :
    tailSubspace e m₀) : H) = e (m₀ + j)
  rw [HilbertBasis.coe_mk]

/-- The closed forward-shift orbit of any nonzero vector `x : H` under a Yadav–Chatterjee or
Nikolskii weighted shift equals `tailSubspace e m₀`, where `m₀` is the least nonzero basis
coordinate index of `x`. -/
theorem closedSpan_orbit_eq_tailSubspace (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {x : H} (hx : x ≠ 0) :
    ∃ m₀ : ℕ, x ∈ tailSubspace e m₀ ∧ ⟪e m₀, x⟫_ℂ ≠ 0 ∧
      (Submodule.span ℂ
        (Set.range fun n : ℕ ↦ ((forwardWeightedShift e w hw) ^ n) x)).topologicalClosure =
        (tailSubspace e m₀).toSubmodule := by
  obtain ⟨m₀, hm₀_ne, hm₀_lt⟩ := exists_least_inner_basis_ne_zero e hx
  have hx_tail : x ∈ tailSubspace e m₀ := (mem_tailSubspace_iff e m₀ x).mpr hm₀_lt
  let T := forwardWeightedShift e w hw
  let L := tailSubspace e m₀
  let e' : HilbertBasis ℕ ℂ L := tailBasis e m₀
  let w' : ℕ → ℝ := fun j ↦ w (m₀ + j)
  have hw'_pos : IsPosBoundedWeight w' := by
    rcases hw_class with hyc | hnik
    · exact (hyc.shift m₀).isPosBoundedWeight
    · exact (hnik.shift m₀).isPosBoundedWeight
  let T' := forwardWeightedShift e' w' hw'_pos
  let x' : L := ⟨x, hx_tail⟩
  have hx'_ne : x' ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have hx'0 : ⟪e' 0, x'⟫_ℂ ≠ 0 := by
    change ⟪(e' 0 : H), x⟫_ℂ ≠ 0
    rw [tailBasis_apply e m₀ 0, add_zero]
    exact hm₀_ne
  have hT_pow_tail : ∀ n : ℕ, ((T ^ n) x : H) = ((T' ^ n) x' : H) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      apply e.repr.injective
      ext k
      rw [e.repr_apply_apply, e.repr_apply_apply]
      rcases k with _ | k
      · rw [inner_basis_forwardWeightedShift_zero]
        by_cases hm0 : 0 < m₀
        · exact ((mem_tailSubspace_iff e m₀ _).mp (T' ((T' ^ n) x')).2 0 hm0).symm
        · have hm0_eq : m₀ = 0 := by omega
          subst hm0_eq
          have h0 : ⟪e' 0, T' ((T' ^ n) x')⟫_ℂ = 0 :=
            inner_basis_forwardWeightedShift_zero e' hw'_pos _
          change ⟪(e' 0 : H), (T' ((T' ^ n) x') : H)⟫_ℂ = 0 at h0
          rw [tailBasis_apply e 0 0, add_zero] at h0
          exact h0.symm
      · rw [inner_basis_forwardWeightedShift_succ]
        by_cases hk : k + 1 < m₀
        · have hmem1 : ((T' ^ n) x' : H) ∈ tailSubspace e m₀ := ((T' ^ n) x').2
          have hmem2 : (T' ((T' ^ n) x') : H) ∈ tailSubspace e m₀ := (T' ((T' ^ n) x')).2
          rw [(mem_tailSubspace_iff e m₀ _).mp hmem1 k (by omega),
            (mem_tailSubspace_iff e m₀ _).mp hmem2 (k + 1) hk, mul_zero]
        · have hge : m₀ ≤ k + 1 := by omega
          by_cases hkm : k + 1 = m₀
          · have hk_lt : k < m₀ := by omega
            rw [(mem_tailSubspace_iff e m₀ _).mp ((T' ^ n) x').2 k hk_lt, mul_zero]
            have h0 : ⟪e' 0, T' ((T' ^ n) x')⟫_ℂ = 0 :=
              inner_basis_forwardWeightedShift_zero e' hw'_pos _
            change ⟪(e' 0 : H), (T' ((T' ^ n) x') : H)⟫_ℂ = 0 at h0
            rw [tailBasis_apply e m₀ 0, add_zero, ← hkm] at h0
            exact h0.symm
          · have hk_ge : m₀ ≤ k := by omega
            have h1 : ⟪e' (k - m₀ + 1), T' ((T' ^ n) x')⟫_ℂ =
                (w' (k - m₀) : ℂ) * ⟪e' (k - m₀), (T' ^ n) x'⟫_ℂ :=
              inner_basis_forwardWeightedShift_succ e' hw'_pos (k - m₀) _
            change ⟪(e' (k - m₀ + 1) : H), (T' ((T' ^ n) x') : H)⟫_ℂ =
                (w (m₀ + (k - m₀)) : ℂ) * ⟪(e' (k - m₀) : H), ((T' ^ n) x' : H)⟫_ℂ at h1
            rw [tailBasis_apply, tailBasis_apply, show m₀ + (k - m₀) = k by omega,
              show m₀ + (k - m₀ + 1) = k + 1 by omega] at h1
            exact h1.symm
  have hqc : AreQuadraticallyClose
      (fun n ↦ (⟪e' 0, x'⟫_ℂ * (weightProd w' 0 n : ℂ))⁻¹ • (T' ^ n) x') e' := by
    rcases hw_class with hyc | hnik
    · exact areQuadraticallyClose_orbit_of_yadavChatterjee e' (hyc.shift m₀) hx'0
    · exact areQuadraticallyClose_orbit_of_nikolskii e' (hnik.shift m₀) hx'0
  have hω : IsOmegaIndependent
      (fun n ↦ (⟪e' 0, x'⟫_ℂ * (weightProd w' 0 n : ℂ))⁻¹ • (T' ^ n) x') := by
    refine (omegaIndependent_forwardWeightedShift_orbit e' hw'_pos hx'_ne).smul fun n ↦ ?_
    exact inv_ne_zero (mul_ne_zero hx'0
      (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw'_pos.pos 0 n)))
  have htop_L : (Submodule.span ℂ (Set.range fun n : ℕ ↦
      (⟪e' 0, x'⟫_ℂ * (weightProd w' 0 n : ℂ))⁻¹ • (T' ^ n) x')).topologicalClosure = ⊤ :=
    topologicalClosure_span_eq_top_of_areQuadraticallyClose_of_isOmegaIndependent e' hqc hω
  have hspan_L :
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T' ^ n) x')).topologicalClosure = ⊤ := by
    refine top_le_iff.mp (htop_L ▸ Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨n, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hspan_map :
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x)).topologicalClosure =
        (tailSubspace e m₀).toSubmodule := by
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (tailSubspace e m₀).isClosed
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hT_pow_tail n]
      exact ((T' ^ n) x').2
    · intro y hy
      have hyL : (⟨y, hy⟩ : L) ∈
          (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T' ^ n) x')).topologicalClosure := by
        rw [hspan_L]; trivial
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hyL ⊢
      intro ε hε
      obtain ⟨z, hz_mem, hdist⟩ := hyL ε hε
      have hz_img : (z : H) ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x) := by
        have hsub : Submodule.map L.toSubmodule.subtype
            (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T' ^ n) x')) =
            Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x) := by
          rw [Submodule.map_span]
          congr 1
          ext v
          simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype]
          exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [hT_pow_tail n]; exact hn⟩,
            fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hT_pow_tail n]; exact hn⟩⟩
        rw [← hsub]
        exact Submodule.mem_map_of_mem hz_mem
      exact ⟨(z : H), hz_img, hdist⟩
  exact ⟨m₀, hx_tail, hm₀_ne, hspan_map⟩

private lemma latOp_forwardWeightedShift_of_class (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) :
    SubspaceLattice.latOp {forwardWeightedShift e w hw} = {⊥} ∪ Set.range (tailSubspace e) := by
  let T := forwardWeightedShift e w hw
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · by_cases hbot : M = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      have hne_set :
          {m₀ : ℕ | ∃ x ∈ M, x ≠ 0 ∧ x ∈ tailSubspace e m₀ ∧ ⟪e m₀, x⟫_ℂ ≠ 0}.Nonempty := by
        obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := M.toSubmodule)
          (fun h ↦ hbot (ClosedSubmodule.toSubmodule_injective h))
        obtain ⟨m₀, hm₀_tail, hm₀_ne, _⟩ :=
          closedSpan_orbit_eq_tailSubspace e hw_class hw hx0
        exact ⟨m₀, x, hxM, hx0, hm₀_tail, hm₀_ne⟩
      classical
      let m_min := Nat.find hne_set
      obtain ⟨x₀, hx₀M, hx₀_ne, hx₀_tail, hx₀_inner⟩ := Nat.find_spec hne_set
      have hmin : ∀ m < m_min, ¬ ∃ x ∈ M, x ≠ 0 ∧ x ∈ tailSubspace e m ∧ ⟪e m, x⟫_ℂ ≠ 0 :=
        fun m hm ↦ Nat.find_min hne_set hm
      refine ⟨m_min, ClosedSubmodule.toSubmodule_injective (le_antisymm ?_ ?_)⟩
      · obtain ⟨m', hx₀'_tail, hx₀'_ne, hspan_eq⟩ :=
          closedSpan_orbit_eq_tailSubspace e hw_class hw hx₀_ne
        have hm'_eq : m' = m_min := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin m' hlt ⟨x₀, hx₀M, hx₀_ne, hx₀'_tail, hx₀'_ne⟩
          · exact hx₀_inner ((mem_tailSubspace_iff e m' x₀).mp hx₀'_tail m_min hgt)
        rw [← hm'_eq, ← hspan_eq]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) M.isClosed
        rintro _ ⟨n, rfl⟩
        dsimp only
        induction n with
        | zero => simpa using hx₀M
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hM T rfl _ ih
      · intro y hyM
        by_cases hy0 : y = 0
        · rw [hy0]; exact zero_mem _
        · obtain ⟨my, hy_tail, hy_ne, _⟩ := closedSpan_orbit_eq_tailSubspace e hw_class hw hy0
          have hmy_ge : m_min ≤ my := by
            by_contra! hlt
            exact hmin my hlt ⟨y, hyM, hy0, hy_tail, hy_ne⟩
          exact tailSubspace_antitone e hmy_ge hy_tail
  · rcases hM with rfl | ⟨n, rfl⟩
    · exact (SubspaceLattice.isSubspaceLattice_latOp {T}).bot_mem
    · exact tailSubspace_mem_latOp e hw n

/-- If `w` satisfies `IsYadavChatterjeeWeight` (without any bounded-variation assumption), then
`latOp {forwardWeightedShift e w hw} = {⊥} ∪ Set.range (tailSubspace e)`. -/
theorem latOp_forwardWeightedShift_of_yadavChatterjee (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsYadavChatterjeeWeight w) :
    SubspaceLattice.latOp {forwardWeightedShift e w hw.isPosBoundedWeight} =
      {⊥} ∪ Set.range (tailSubspace e) :=
  latOp_forwardWeightedShift_of_class e (Or.inl hw) hw.isPosBoundedWeight

/-- Yadav–Chatterjee lattice characterization: if `w` is of bounded variation and satisfies
`IsYadavChatterjeeWeight`, then
`latOp {forwardWeightedShift e w hw} = {⊥} ∪ Set.range (tailSubspace e)`. -/
theorem latOp_forwardWeightedShift_of_boundedVariation_of_yadavChatterjee
    (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ} (_ : IsBoundedVariationSeq w)
    (hw : IsYadavChatterjeeWeight w) :
    SubspaceLattice.latOp {forwardWeightedShift e w hw.isPosBoundedWeight} =
      {⊥} ∪ Set.range (tailSubspace e) :=
  latOp_forwardWeightedShift_of_yadavChatterjee e hw

/-- Nikolskii's invariant-subspace lattice theorem: if `w` satisfies `IsNikolskiiWeight`, then
`latOp {forwardWeightedShift e w hw} = {⊥} ∪ Set.range (tailSubspace e)`. -/
theorem latOp_forwardWeightedShift_of_nikolskii (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsNikolskiiWeight w) :
    SubspaceLattice.latOp {forwardWeightedShift e w hw.isPosBoundedWeight} =
      {⊥} ∪ Set.range (tailSubspace e) :=
  latOp_forwardWeightedShift_of_class e (Or.inr hw) hw.isPosBoundedWeight

private lemma isUnicellular_of_latOp_eq_bot_union_tail (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    {hw : IsPosBoundedWeight w}
    (hlat : SubspaceLattice.latOp {forwardWeightedShift e w hw} =
      {⊥} ∪ Set.range (tailSubspace e)) :
    IsUnicellular (forwardWeightedShift e w hw) := by
  rw [isUnicellular_iff]
  intro U hU V hV _
  rw [hlat] at hU hV
  rcases hU with rfl | ⟨m, rfl⟩
  · exact Or.inl bot_le
  · rcases hV with rfl | ⟨n, rfl⟩
    · exact Or.inr bot_le
    · rcases le_total m n with hmn | hnm
      · exact Or.inr (tailSubspace_antitone e hmn)
      · exact Or.inl (tailSubspace_antitone e hnm)

/-- Every forward weighted shift with Yadav–Chatterjee weights is unicellular. -/
theorem isUnicellular_forwardWeightedShift_of_yadavChatterjee (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) :
    IsUnicellular (forwardWeightedShift e w hw.isPosBoundedWeight) :=
  isUnicellular_of_latOp_eq_bot_union_tail e (latOp_forwardWeightedShift_of_yadavChatterjee e hw)

/-- Every forward weighted shift with Nikolskii weights is unicellular. -/
theorem isUnicellular_forwardWeightedShift_of_nikolskii (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsNikolskiiWeight w) :
    IsUnicellular (forwardWeightedShift e w hw.isPosBoundedWeight) :=
  isUnicellular_of_latOp_eq_bot_union_tail e (latOp_forwardWeightedShift_of_nikolskii e hw)

/-- Donoghue's forward weighted shift `w_n = (1 / 2) ^ n` is unicellular. -/
theorem isUnicellular_donoghueWeight (e : HilbertBasis ℕ ℂ H) :
    IsUnicellular (forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight) :=
  isUnicellular_of_latOp_eq_bot_union_tail e
    (latOp_forwardWeightedShift_of_nikolskii e isNikolskiiWeight_donoghueWeight)

end UnicellularityTheorems

/-! ### 3. Separating Examples 3.7 and 3.8 -/

section SeparatingExamples

/-- Harmonic shift weight sequence `w_n = 1 / (n + 1)`: positive, monotonically decreasing, and
square-summable, yet violating `IsYadavChatterjeeWeight`. -/
noncomputable def harmonicShiftWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma harmonicShiftWeight_def (n : ℕ) :
    harmonicShiftWeight n = 1 / ((n : ℝ) + 1) := by rfl

@[simp, grind =] theorem harmonicShiftWeight_apply (n : ℕ) :
    harmonicShiftWeight n = 1 / ((n : ℝ) + 1) := by rfl

/-- `harmonicShiftWeight` satisfies `IsNikolskiiWeight` but fails `IsYadavChatterjeeWeight`. -/
theorem harmonicShiftWeight_nikolskii_not_yadavChatterjee :
    IsNikolskiiWeight harmonicShiftWeight ∧ ¬ IsYadavChatterjeeWeight harmonicShiftWeight := by
  refine ⟨⟨fun n ↦ by rw [harmonicShiftWeight_apply]; positivity, fun m n hmn ↦ ?_, ?_⟩, ?_⟩
  · simp only [harmonicShiftWeight_apply]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr h2
    refine hshift.congr fun n ↦ ?_
    rw [harmonicShiftWeight_apply, div_pow, one_pow, Nat.cast_add, Nat.cast_one]
  · intro ⟨_, δ, hδ⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * max δ 0)
    let m : ℕ := max 2 N
    have hm2 : 2 ≤ m := le_max_left 2 N
    have hmN : N ≤ m := le_max_right 2 N
    have hspec := hδ m m hm2 le_rfl
    have hsum_ge : ∑ k ∈ Finset.range (m + 1),
        (weightProd harmonicShiftWeight (k + m) (k + m + 1) /
          weightProd harmonicShiftWeight m (m + 1)) ^ 2 ≤
        ∑' k, (weightProd harmonicShiftWeight (k + m) (k + m + 1) /
          weightProd harmonicShiftWeight m (m + 1)) ^ 2 :=
      hspec.1.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ sq_nonneg _
    have hterm_ge : ∀ k ∈ Finset.range (m + 1),
        (1 / 4 : ℝ) ≤ (weightProd harmonicShiftWeight (k + m) (k + m + 1) /
          weightProd harmonicShiftWeight m (m + 1)) ^ 2 := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [weightProd_self_succ, weightProd_self_succ, harmonicShiftWeight_apply,
        harmonicShiftWeight_apply]
      have hratio : (1 / 2 : ℝ) ≤ (1 / ((k + m : ℝ) + 1)) / (1 / ((m : ℝ) + 1)) := by
        have hk_real : (k : ℝ) ≤ m := by exact_mod_cast hk_le
        have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        rw [le_div_iff₀ hpos_m]
        field_simp
        linarith
      have hsq : (1 / 4 : ℝ) ≤ ((1 / ((k + m : ℝ) + 1)) / (1 / ((m : ℝ) + 1))) ^ 2 := by
        nlinarith
      simpa [Nat.cast_add] using hsq
    have hfin_ge : ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1),
          (weightProd harmonicShiftWeight (k + m) (k + m + 1) /
            weightProd harmonicShiftWeight m (m + 1)) ^ 2 := by
      calc ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)
          = ∑ _ ∈ Finset.range (m + 1), (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have hm_real : 4 * max δ 0 < ((m + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ m := by exact_mod_cast hmN
      push_cast
      linarith
    have : δ < ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by
      calc δ ≤ max δ 0 := le_max_left _ _
        _ < ((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by linarith
    linarith [hfin_ge.trans (hsum_ge.trans hspec.2)]

/-- Alternating dyadic weight sequence (`w_{2k} = (1 / 2) ^ (2k + 1)`,
`w_{2k+1} = (1 / 2) ^ (2k)`): satisfies `IsYadavChatterjeeWeight` while failing Nikolskii's
monotonicity condition. -/
noncomputable def alternatingDyadicWeight (n : ℕ) : ℝ :=
  if Even n then (1 / 2 : ℝ) ^ (n + 1) else (1 / 2 : ℝ) ^ (n - 1)

lemma alternatingDyadicWeight_def (n : ℕ) :
    alternatingDyadicWeight n =
      if Even n then (1 / 2 : ℝ) ^ (n + 1) else (1 / 2 : ℝ) ^ (n - 1) := by rfl

@[simp, grind =] theorem alternatingDyadicWeight_apply (n : ℕ) :
    alternatingDyadicWeight n =
      if Even n then (1 / 2 : ℝ) ^ (n + 1) else (1 / 2 : ℝ) ^ (n - 1) := by rfl

private noncomputable def altDyadicFactor (r : ℕ) : ℝ := if Even r then (1 / 2 : ℝ) else 2

private lemma alternatingDyadicWeight_factor (n : ℕ) :
    alternatingDyadicWeight n = (1 / 2 : ℝ) ^ n * altDyadicFactor n := by
  rw [alternatingDyadicWeight_apply, altDyadicFactor]
  split_ifs with hev
  · rw [pow_succ]
  · rcases n with _ | k
    · exact absurd Even.zero hev
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring

private lemma altDyadicFactor_mem (r : ℕ) : altDyadicFactor r ∈ ({1 / 2, 1, 2} : Set ℝ) := by
  unfold altDyadicFactor; split_ifs <;> simp

private lemma altDyadicFactor_mul_succ (r : ℕ) :
    altDyadicFactor r * altDyadicFactor (r + 1) = 1 := by
  unfold altDyadicFactor
  simp only [Nat.even_add_one]
  split_ifs <;> norm_num

private lemma prod_altDyadicFactor_mem (d a : ℕ) :
    (∏ r ∈ Finset.Ico a (a + d), altDyadicFactor r) ∈ ({1 / 2, 1, 2} : Set ℝ) := by
  induction d using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    rcases d with _ | _ | d
    · simp
    · simpa [Nat.Ico_succ_singleton] using altDyadicFactor_mem a
    · have hsplit : Finset.Ico a (a + (d + 2)) =
          insert a (insert (a + 1) (Finset.Ico (a + 2) (a + 2 + d))) := by
        ext r
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        ← mul_assoc, altDyadicFactor_mul_succ, one_mul]
      exact ih d (by omega) (a + 2)

private lemma prod_altDyadicFactor_bounds (a b : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ r ∈ Finset.Ico a b, altDyadicFactor r ∧
      ∏ r ∈ Finset.Ico a b, altDyadicFactor r ≤ 2 := by
  have hmem : ∏ r ∈ Finset.Ico a b, altDyadicFactor r ∈ ({1 / 2, 1, 2} : Set ℝ) := by
    rcases le_or_gt a b with hab | hba
    · rw [show b = a + (b - a) by omega]
      exact prod_altDyadicFactor_mem (b - a) a
    · rw [Finset.Ico_eq_empty_of_le hba.le, Finset.prod_empty]
      simp
  rcases hmem with h1 | h2 | h3 <;> [rw [h1]; rw [h2]; rw [h3]] <;> constructor <;> norm_num

/-- `alternatingDyadicWeight` satisfies `IsYadavChatterjeeWeight` but fails
`IsNikolskiiWeight`. -/
theorem alternatingDyadicWeight_yadavChatterjee_not_nikolskii :
    IsYadavChatterjeeWeight alternatingDyadicWeight ∧
      ¬ IsNikolskiiWeight alternatingDyadicWeight := by
  refine ⟨(isYadavChatterjeeWeight_iff _).mpr ⟨fun n ↦ ?_, 64 / 3, fun m n hm hmn ↦ ?_⟩, ?_⟩
  · rw [alternatingDyadicWeight_apply]; split_ifs <;> positivity
  · have hwp_eq : ∀ a b : ℕ, weightProd alternatingDyadicWeight a b =
        (∏ r ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ r) *
          (∏ r ∈ Finset.Ico a b, altDyadicFactor r) := fun a b ↦ by
      rw [weightProd_def, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ alternatingDyadicWeight_factor r
    have hpow_prod : ∀ k : ℕ,
        ∏ r ∈ Finset.Ico (k + m) (k + n + 1), (1 / 2 : ℝ) ^ r =
          ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) * ∏ r ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ r := by
      intro k
      have himg : Finset.Ico (k + m) (k + n + 1) = (Finset.Ico m (n + 1)).image (k + ·) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - k, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨i, ⟨h1, h2⟩, hij⟩ ↦ by omega⟩
      rw [himg, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
      calc ∏ i ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ (k + i)
          = ∏ i ∈ Finset.Ico m (n + 1), ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ i) :=
            Finset.prod_congr rfl fun i _ ↦ pow_add _ k i
        _ = ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) * ∏ i ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ i := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
              show n + 1 - m = n - m + 1 by omega]
    have hsq_le : ∀ k : ℕ,
        (weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
          weightProd alternatingDyadicWeight m (n + 1)) ^ 2 ≤ 16 * (1 / 4 : ℝ) ^ k := fun k ↦ by
      have hnum_b := prod_altDyadicFactor_bounds (k + m) (k + n + 1)
      have hden_b := prod_altDyadicFactor_bounds m (n + 1)
      have hpow_ne : ∏ r ∈ Finset.Ico m (n + 1), (1 / 2 : ℝ) ^ r ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ by positivity).ne'
      have hratio_eq :
          weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
            weightProd alternatingDyadicWeight m (n + 1) =
            ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) *
              ((∏ r ∈ Finset.Ico (k + m) (k + n + 1), altDyadicFactor r) /
                (∏ r ∈ Finset.Ico m (n + 1), altDyadicFactor r)) := by
        rw [hwp_eq (k + m) (k + n + 1), hwp_eq m (n + 1), hpow_prod k]
        field_simp [hpow_ne, (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden_b.1).ne']
      have hpow_le : ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) (by omega)
      have hfac_le :
          (∏ r ∈ Finset.Ico (k + m) (k + n + 1), altDyadicFactor r) /
            (∏ r ∈ Finset.Ico m (n + 1), altDyadicFactor r) ≤ 4 := by
        calc (∏ r ∈ Finset.Ico (k + m) (k + n + 1), altDyadicFactor r) /
              (∏ r ∈ Finset.Ico m (n + 1), altDyadicFactor r)
            ≤ 2 / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) hnum_b.2 (by norm_num) hden_b.1
          _ = 4 := by norm_num
      have hle :
          weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
            weightProd alternatingDyadicWeight m (n + 1) ≤ 4 * (1 / 2 : ℝ) ^ k := by
        rw [hratio_eq]
        calc ((1 / 2 : ℝ) ^ k) ^ (n - m + 1) *
              ((∏ r ∈ Finset.Ico (k + m) (k + n + 1), altDyadicFactor r) /
                (∏ r ∈ Finset.Ico m (n + 1), altDyadicFactor r))
            ≤ (1 / 2 : ℝ) ^ k * 4 := by
              gcongr
              exact div_nonneg (by linarith [hnum_b.1]) (by linarith [hden_b.1])
          _ = 4 * (1 / 2 : ℝ) ^ k := mul_comm _ _
      have hnn : 0 ≤ weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
          weightProd alternatingDyadicWeight m (n + 1) := by
        rw [hratio_eq]
        exact mul_nonneg (by positivity)
          (div_nonneg (by linarith [hnum_b.1]) (by linarith [hden_b.1]))
      have hsq : (weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
          weightProd alternatingDyadicWeight m (n + 1)) ^ 2 ≤ (4 * (1 / 2 : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hgeom : Summable (fun k : ℕ ↦ 16 * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 16
    have hsumm : Summable (fun k ↦
        (weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
          weightProd alternatingDyadicWeight m (n + 1)) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le hgeom
    refine ⟨hsumm, ?_⟩
    calc ∑' k, (weightProd alternatingDyadicWeight (k + m) (k + n + 1) /
            weightProd alternatingDyadicWeight m (n + 1)) ^ 2
        ≤ ∑' k, 16 * (1 / 4 : ℝ) ^ k := hsumm.tsum_le_tsum hsq_le hgeom
      _ = 16 * (1 - 1 / 4 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = 64 / 3 := by norm_num
  · intro ⟨_, hanti, _⟩
    have hle := hanti (show (0 : ℕ) ≤ 1 by decide)
    norm_num [alternatingDyadicWeight_apply] at hle

/-- `alternatingDyadicWeight` is of bounded variation (`IsBoundedVariationSeq`), completing all
hypotheses of Yadav–Chatterjee's theorem. -/
theorem isBoundedVariationSeq_alternatingDyadicWeight :
    IsBoundedVariationSeq alternatingDyadicWeight := by
  have hyc : IsYadavChatterjeeWeight alternatingDyadicWeight :=
    alternatingDyadicWeight_yadavChatterjee_not_nikolskii.1
  refine (isBoundedVariationSeq_iff _).mpr ⟨hyc.isPosBoundedWeight, ?_⟩
  have hle : ∀ n : ℕ, |alternatingDyadicWeight n - alternatingDyadicWeight (n + 1)| ≤
      4 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hpos0 := hyc.pos n
    have hpos1 := hyc.pos (n + 1)
    have h0 : alternatingDyadicWeight n ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [alternatingDyadicWeight_factor]
      have hf : altDyadicFactor n ≤ 2 := by
        rw [altDyadicFactor]; split_ifs <;> norm_num
      nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    have h1 : alternatingDyadicWeight (n + 1) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [alternatingDyadicWeight_factor, pow_succ]
      have hf : altDyadicFactor (n + 1) ≤ 2 := by
        rw [altDyadicFactor]; split_ifs <;> norm_num
      nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    rw [abs_le]
    constructor <;> linarith
  have hgeom : Summable (fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hgeom

end SeparatingExamples

end Papers.arxiv_2205_00252
