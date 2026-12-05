module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.DLRSpecification
public import Papers.arxiv_2205_02025.TwoPeriodicMarkov

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Two-Periodic ($G_k^{(2)}$-Periodic) Gibbs Measures

This module formalizes Section 4 (`lines 561–765`) of R. M. Khakimov, M. T. Makhammadaliev, and
U. A. Rozikov, *Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*
(`arXiv:2205.02025v1`), proved under standard Lean axioms. The composite Markov chain analysis
(`lines 709–747`) lives in `Papers.arxiv_2205_02025.TwoPeriodicMarkov`.

## Main declarations

* `IsTwoPeriodicBoundaryLawEq`: the two-periodic boundary-law system `(4.1)`
  formulated in `ℝ≥0∞` so divergent series are handled without real `tsum` truncation.
* `lemma2_summable_of_isTwoPeriodicBoundaryLawEq`: `Lemma 2`, proving convergence of
  `∑ z_j`, `∑ \tilde{z}_j`, and `∑ λ_j` together with `(4.2)`.
* `proposition2_existsUnique_conjugate_twoPeriodic`: `Proposition 2` (`lines 620–654`), unique
  conjugate solution `\tilde{z}` and activity family `λ` for a given summable sequence `z` with
  `∑_{j ∈ ℤ₀} z_j ≠ 1 / (k - 1)`.
* `twoPeriodicEdgeLaw`, `remark6_summable_rpow_and_normalisable`, `twoPeriodicGibbsMeasure`,
  `isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure`, `not_isSubgroupInvariantMeasure_top_of_ne`:
  `G_k^{(2)}`-periodic boundary laws, root-independent Gibbs measures (`Remark 6`),
  `G_k^{(2)}`-invariance, and genuine non-translation-invariance on `(CayleyGroup k → ℤ)` when
  `z ≠ \tilde{z}`.
* `theorem2_twoPeriodicGibbsMeasures`, `remark7_k_eq_two`: `Theorem 2` (`lines 751–756`) and
  `Remark 7` (`lines 761–765`), establishing the phase transition at
  `Λ_cr(k) = k^k / (k - 1)^(k + 1)` between one translation-invariant DLR-compatible
  `G_k^{(2)}`-periodic Gibbs measure (`Λ ≤ Λ_cr(k)`) and three pairwise distinct DLR-compatible
  `G_k^{(2)}`-periodic Gibbs measures `μ₀, μ₁, μ₂` (`Λ > Λ_cr(k)`), with `μ₀` `G_k`-invariant and
  `μ₁, μ₂` non-`G_k`-invariant.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 4 (`\label{e14}`, `lines 592–598`): `IsTwoPeriodicBoundaryLawEq`.
  * Section 4, Lemma 2 (`\label{L2}`, `lines 602–608`):
    `lemma2_summable_of_isTwoPeriodicBoundaryLawEq`.
  * Section 4 (`\label{e15}`, `lines 616–618`): `lemma2_summable_of_isTwoPeriodicBoundaryLawEq`.
  * Section 4, Proposition 2 (`lines 620–654`):
    `proposition2_existsUnique_conjugate_twoPeriodic`.
  * Section 4, Remark 6 (`lines 703–705`): `twoPeriodicEdgeLaw`,
    `remark6_summable_rpow_and_normalisable`, `twoPeriodicGibbsMeasure`.
  * Section 4, Theorem 2 (`lines 751–756`): `theorem2_twoPeriodicGibbsMeasures`.
  * Section 4, Remark 7 (`\label{e19}`, `lines 761–765`): `remark7_k_eq_two`.

## Formalization Notes

* Section 4, `lines 682–684` (`arXiv:2205.02025v1`): the proof of `Theorem 2` invokes the claim
  that `h(x) = f(f(x))` (`f(x) = Λ / (1 + x)^k`) is $S$-shaped on `[0, ∞)` for every `Λ > 0`,
  whereas `h` is $S$-shaped if and only if `Λ > 1 / (k - 1)` (`isSShaped_hcIteratedMap_iff` in
  `FixedPointBifurcation.lean`). Since `1 / (k - 1) < Λ_cr(k)` for all `k ≥ 2`, `h` is genuinely
  $S$-shaped throughout the supercritical regime `Λ > Λ_cr(k)`, and `Theorem 2` holds without
  modification in both regimes via `TwoPeriodicBifurcation.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_02025

private lemma summable_of_tsum_ofReal_ne_top_tp {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hne : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) : Summable f := by
  let g : α → ℝ≥0 := fun a ↦ Real.toNNReal (f a)
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr fun a ↦
    Real.coe_toNNReal (f a) (hf a)

private lemma ofReal_branch_eq_iff {k : ℕ} (hk : 1 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1) {u v : SpinNonzero → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    (∀ i : SpinNonzero, ENNReal.ofReal (u i) =
      ENNReal.ofReal (lam i.1) * ((1 + ∑' j : SpinNonzero, ENNReal.ofReal (v j))⁻¹) ^ k) ↔
    Summable v ∧ ∀ i : SpinNonzero, u i = lam i.1 / (1 + ∑' j : SpinNonzero, v j) ^ k := by
  constructor
  · intro heq
    have hS_ne_top : (∑' j : SpinNonzero, ENNReal.ofReal (v j)) ≠ ⊤ := fun htop ↦ by
      have h0 := heq (posSpin 0)
      rw [htop, add_top, ENNReal.inv_top, zero_pow (by omega), mul_zero] at h0
      exact (ENNReal.ofReal_pos.mpr (hu (posSpin 0))).ne' h0
    have hsum : Summable v := summable_of_tsum_ofReal_ne_top_tp (fun j ↦ (hv j).le) hS_ne_top
    have hnn : 0 ≤ ∑' j : SpinNonzero, v j := tsum_nonneg fun j ↦ (hv j).le
    have hd : 0 < 1 + ∑' j : SpinNonzero, v j := by linarith
    refine ⟨hsum, fun i ↦ ?_⟩
    have hi := heq i
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hv j).le) hsum, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hnn, ← ENNReal.ofReal_inv_of_pos hd,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hd.le), ← ENNReal.ofReal_mul (hlam i).le,
      ENNReal.ofReal_eq_ofReal_iff (hu i).le
        (mul_nonneg (hlam i).le (pow_nonneg (inv_nonneg.mpr hd.le) k))] at hi
    rw [hi, div_eq_mul_inv, inv_pow]
  · rintro ⟨hsum, hform⟩ i
    have hnn : 0 ≤ ∑' j : SpinNonzero, v j := tsum_nonneg fun j ↦ (hv j).le
    have hd : 0 < 1 + ∑' j : SpinNonzero, v j := by linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hv j).le) hsum, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hnn, ← ENNReal.ofReal_inv_of_pos hd,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hd.le), ← ENNReal.ofReal_mul (hlam i).le,
      hform i, div_eq_mul_inv, inv_pow]

/-! ### Two-periodic boundary-law system `(4.1)`, `Lemma 2`, and `Proposition 2` -/

/-- The two-periodic boundary-law system `(4.1)` (`\label{e14}`, `lines 592–598`):
`z_i > 0`, `\tilde{z}_i > 0` for all `i ∈ ℤ₀`, and
$$z_i = \lambda_i \left(\frac{1}{1 + \sum_{j \in \mathbb{Z}_0} \tilde{z}_j}\right)^k, \qquad
\tilde{z}_i = \lambda_i \left(\frac{1}{1 + \sum_{j \in \mathbb{Z}_0} z_j}\right)^k$$
in `[0, ∞]`. -/
def IsTwoPeriodicBoundaryLawEq (k : ℕ) (lam : ℤ → ℝ) (z ztilde : SpinNonzero → ℝ) : Prop :=
  (∀ i : SpinNonzero, 0 < z i) ∧
  (∀ i : SpinNonzero, 0 < ztilde i) ∧
  (∀ i : SpinNonzero,
    ENNReal.ofReal (z i) =
      ENNReal.ofReal (lam i.1) * ((1 + ∑' j : SpinNonzero, ENNReal.ofReal (ztilde j))⁻¹) ^ k) ∧
  (∀ i : SpinNonzero,
    ENNReal.ofReal (ztilde i) =
      ENNReal.ofReal (lam i.1) * ((1 + ∑' j : SpinNonzero, ENNReal.ofReal (z j))⁻¹) ^ k)

theorem isTwoPeriodicBoundaryLawEq_symm {k : ℕ} {lam : ℤ → ℝ} {z ztilde : SpinNonzero → ℝ}
    (h : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    IsTwoPeriodicBoundaryLawEq k lam ztilde z :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem isTwoPeriodicBoundaryLawEq_iff_summable {k : ℕ} (hk : 1 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1) {z ztilde : SpinNonzero → ℝ} :
    IsTwoPeriodicBoundaryLawEq k lam z ztilde ↔
      (∀ i : SpinNonzero, 0 < z i) ∧
      (∀ i : SpinNonzero, 0 < ztilde i) ∧
      Summable z ∧ Summable ztilde ∧
      (∀ i : SpinNonzero, z i = lam i.1 / (1 + ∑' j : SpinNonzero, ztilde j) ^ k) ∧
      (∀ i : SpinNonzero, ztilde i = lam i.1 / (1 + ∑' j : SpinNonzero, z j) ^ k) := by
  refine ⟨fun ⟨hz, hzt, h1, h2⟩ ↦ ?_, fun ⟨hz, hzt, hsz, hszt, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hszt, h1'⟩ := (ofReal_branch_eq_iff hk hlam hz hzt).mp h1
    obtain ⟨hsz, h2'⟩ := (ofReal_branch_eq_iff hk hlam hzt hz).mp h2
    exact ⟨hz, hzt, hsz, hszt, h1', h2'⟩
  · exact ⟨hz, hzt, (ofReal_branch_eq_iff hk hlam hz hzt).mpr ⟨hszt, h1⟩,
      (ofReal_branch_eq_iff hk hlam hzt hz).mpr ⟨hsz, h2⟩⟩

/-- **`Lemma 2` (`\label{L2}`, `lines 602–608`) and `(4.2)`.** For `k ≥ 2`, if
`(z, \tilde{z})` is a positive solution of `(4.1)` for `{λ_j}_{j ∈ ℤ₀}` (`λ_j > 0`), then
`∑_{j ∈ ℤ₀} z_j`, `∑_{j ∈ ℤ₀} \tilde{z}_j`, and `∑_{j ∈ ℤ₀} λ_j` all converge, and
`A (1 + B)^k = ∑_{j ∈ ℤ₀} λ_j = B (1 + A)^k` where `A = ∑ z_j` and `B = ∑ \tilde{z}_j`. -/
theorem lemma2_summable_of_isTwoPeriodicBoundaryLawEq {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    Summable z ∧ Summable ztilde ∧ Summable (fun j : SpinNonzero ↦ lam j.1) ∧
      (∑' j : SpinNonzero, z j) * (1 + ∑' j : SpinNonzero, ztilde j) ^ k =
        (∑' j : SpinNonzero, lam j.1) ∧
      (∑' j : SpinNonzero, ztilde j) * (1 + ∑' j : SpinNonzero, z j) ^ k =
        (∑' j : SpinNonzero, lam j.1) := by
  obtain ⟨hz_pos, hzt_pos, hsum_z, hsum_zt, h1, h2⟩ :=
    (isTwoPeriodicBoundaryLawEq_iff_summable (by omega) hlam).mp hz
  set A := ∑' j : SpinNonzero, z j
  set B := ∑' j : SpinNonzero, ztilde j
  have hA_nn : 0 ≤ A := tsum_nonneg fun j ↦ (hz_pos j).le
  have hB_nn : 0 ≤ B := tsum_nonneg fun j ↦ (hzt_pos j).le
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  have hlam1 : (fun j : SpinNonzero ↦ lam j.1) = fun j ↦ (1 + B) ^ k * z j :=
    funext fun j ↦ by rw [h1 j, mul_div_cancel₀ _ (pow_ne_zero k h1B.ne')]
  have hlam2 : (fun j : SpinNonzero ↦ lam j.1) = fun j ↦ (1 + A) ^ k * ztilde j :=
    funext fun j ↦ by rw [h2 j, mul_div_cancel₀ _ (pow_ne_zero k h1A.ne')]
  refine ⟨hsum_z, hsum_zt, hlam1 ▸ hsum_z.const_smul ((1 + B) ^ k), ?_, ?_⟩
  · rw [hlam1, tsum_mul_left, mul_comm]
  · rw [hlam2, tsum_mul_left, mul_comm]

/-- **`Proposition 2` (`lines 620–654`).** For `k ≥ 2`, if `{z_j}_{j ∈ ℤ₀}` is a positive
summable sequence with `A = ∑_{j ∈ ℤ₀} z_j ≠ 1 / (k - 1)`, there exists a unique pair
`(\tilde{z}, λ)` of positive sequences on `ℤ₀` such that `\tilde{z}` is summable with
`∑_{j ∈ ℤ₀} \tilde{z}_j ≠ A` (hence `\tilde{z} ≠ z`) and `(z, \tilde{z})` (and by symmetry
`(\tilde{z}, z)`) solves `(4.1)` for `λ` (`λ_0 = 1`). -/
theorem proposition2_existsUnique_conjugate_twoPeriodic {k : ℕ} (hk : 2 ≤ k)
    {z : SpinNonzero → ℝ} (hz_pos : ∀ i : SpinNonzero, 0 < z i) (hsum_z : Summable z)
    (hne : (∑' j : SpinNonzero, z j) ≠ 1 / ((k : ℝ) - 1)) :
    ∃! p : (SpinNonzero → ℝ) × (SpinNonzero → ℝ),
      (∀ i : SpinNonzero, 0 < p.1 i) ∧
      Summable p.1 ∧
      (∑' j : SpinNonzero, p.1 j) ≠ (∑' j : SpinNonzero, z j) ∧
      (∀ i : SpinNonzero, 0 < p.2 i) ∧
      IsTwoPeriodicBoundaryLawEq k (fun i : ℤ ↦ if hi : i = 0 then 1 else p.2 ⟨i, hi⟩) z p.1 := by
  set A := ∑' j : SpinNonzero, z j
  have hA_pos : 0 < A := hsum_z.tsum_pos (fun j ↦ (hz_pos j).le) (posSpin 0) (hz_pos (posSpin 0))
  obtain ⟨B, ⟨hB_pos, hB_ne, hAB_eq⟩, hB_uniq⟩ := existsUnique_pos_conjugate_of_ne hk hA_pos hne
  have h1B : 0 < 1 + B := by linarith
  have h1A : 0 < 1 + A := by linarith
  let lamNZ : SpinNonzero → ℝ := fun i ↦ z i * (1 + B) ^ k
  let ztilde : SpinNonzero → ℝ := fun i ↦ lamNZ i / (1 + A) ^ k
  have hlamNZ_pos : ∀ i, 0 < lamNZ i := fun i ↦ mul_pos (hz_pos i) (pow_pos h1B k)
  have hzt_pos : ∀ i, 0 < ztilde i := fun i ↦ div_pos (hlamNZ_pos i) (pow_pos h1A k)
  have hsum_zt : Summable ztilde := (hsum_z.mul_right ((1 + B) ^ k)).div_const ((1 + A) ^ k)
  have htsum_zt : (∑' j : SpinNonzero, ztilde j) = B := by
    dsimp only [ztilde, lamNZ]
    rw [tsum_div_const, tsum_mul_right, hAB_eq, mul_div_cancel_right₀ _ (pow_ne_zero k h1A.ne')]
  let lamFull : (SpinNonzero → ℝ) → ℤ → ℝ := fun lNZ i ↦ if hi : i = 0 then 1 else lNZ ⟨i, hi⟩
  refine ⟨(ztilde, lamNZ), ⟨hzt_pos, hsum_zt, by rw [htsum_zt]; exact hB_ne, hlamNZ_pos, ?_⟩, ?_⟩
  · rw [isTwoPeriodicBoundaryLawEq_iff_summable (by omega)
      (fun j ↦ by simp only [j.2, ↓reduceDIte]; exact hlamNZ_pos j)]
    refine ⟨hz_pos, hzt_pos, hsum_z, hsum_zt, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [i.2, ↓reduceDIte, htsum_zt, lamNZ]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero k h1B.ne')]
    · simp only [i.2, ↓reduceDIte]; rfl
  · rintro ⟨zt', lNZ'⟩ ⟨hzt'_pos, hsum_zt', hsum_ne', hlNZ'_pos, heq'⟩
    have hl_pos : ∀ j : SpinNonzero, 0 < lamFull lNZ' j.1 :=
      fun j ↦ by simp only [lamFull, j.2, ↓reduceDIte]; exact hlNZ'_pos j
    obtain ⟨_, _, _, _, h1', h2'⟩ := (isTwoPeriodicBoundaryLawEq_iff_summable (by omega) hl_pos).mp
      heq'
    obtain ⟨_, _, _, hAB1', hAB2'⟩ := lemma2_summable_of_isTwoPeriodicBoundaryLawEq hk hl_pos heq'
    set B' := ∑' j : SpinNonzero, zt' j
    have hB'_pos : 0 < B' :=
      hsum_zt'.tsum_pos (fun j ↦ (hzt'_pos j).le) (posSpin 0) (hzt'_pos (posSpin 0))
    have hB'_eq : B' = B := hB_uniq B' ⟨hB'_pos, hsum_ne', hAB1'.trans hAB2'.symm⟩
    have hlNZ'_eq : lNZ' = lamNZ := funext fun i ↦ by
      have hi := h1' i
      simp only [lamFull, i.2, ↓reduceDIte] at hi
      dsimp only [lamNZ]
      rw [hi, ← hB'_eq, div_mul_cancel₀ _ (pow_ne_zero k (by linarith : 1 + B' ≠ 0))]
    have hzt'_eq : zt' = ztilde := funext fun i ↦ by
      have hi := h2' i
      simp only [lamFull, i.2, ↓reduceDIte, hlNZ'_eq] at hi
      exact hi
    exact Prod.ext hzt'_eq hlNZ'_eq

/-! ### $G_k^{(2)}$-periodic boundary laws and Gibbs measures (`Remark 6`) -/

/-- Two-periodic edge-indexed family `l_{xy}(i)` on `CayleyGroup k` (`lines 583–589`):
`l_{xy}(0) = 1`, `l_{xy}(i) = z_i` when `|x|` is even, and `l_{xy}(i) = \tilde{z}_i` when
`|x|` is odd. -/
noncomputable def twoPeriodicEdgeLaw (k : ℕ) (z ztilde : SpinNonzero → ℝ)
    (x _y : CayleyGroup k) (i : ℤ) : ℝ :=
  if hi : i = 0 then 1
  else if Even (cayleyWordLength x) then z ⟨i, hi⟩ else ztilde ⟨i, hi⟩

theorem isNormalizedBoundaryLaw_twoPeriodicEdgeLaw (k : ℕ) (z ztilde : SpinNonzero → ℝ) :
    IsNormalizedBoundaryLaw (cayleyGroupGraph k) (twoPeriodicEdgeLaw k z ztilde) :=
  fun _ _ _ ↦ by simp [twoPeriodicEdgeLaw]

theorem isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw (k : ℕ) (z ztilde : SpinNonzero → ℝ) :
    IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) (twoPeriodicEdgeLaw k z ztilde) := by
  intro y hy x u _ i
  have hiff : Even (cayleyWordLength (y * x)) ↔ Even (cayleyWordLength x) := by
    rw [← mem_evenWordSubgroup_iff, ← mem_evenWordSubgroup_iff]
    exact (evenWordSubgroup k).mul_mem_cancel_left hy
  simp only [twoPeriodicEdgeLaw, hiff]

theorem isBoundaryLaw_twoPeriodicEdgeLaw {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    IsBoundaryLaw (cayleyGroupGraph k) lam (twoPeriodicEdgeLaw k z ztilde) := by
  classical
  obtain ⟨hz_pos, hzt_pos, hsum_z, hsum_zt, h1, h2⟩ :=
    (isTwoPeriodicBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)).mp hz
  rw [isBoundaryLaw_hc_iff (cayleyGroupGraph k) hlam.1
    (isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z ztilde)]
  refine ⟨fun x y _ i ↦ ?_, fun x y hxy ↦ ?_⟩
  · dsimp only [twoPeriodicEdgeLaw]; split_ifs
    · exact zero_lt_one
    · exact hz_pos _
    · exact hzt_pos _
  · have hcard : (((cayleyGroupGraph k).neighborFinset x).erase y).card = k :=
      card_neighborFinset_erase (isCayleyTree_cayleyGroupGraph k) hxy
    refine ⟨fun w _ ↦ ?_, fun i ↦ ?_⟩
    · by_cases hw : Even (cayleyWordLength w)
      · exact hsum_z.congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hw]
      · exact hsum_zt.congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hw]
    · by_cases hx : Even (cayleyWordLength x)
      · rw [Finset.prod_congr rfl (g := fun _ ↦ (1 + ∑' j : SpinNonzero, ztilde j)⁻¹)
            fun w hw ↦ ?_, Finset.prod_const, hcard, inv_pow]
        · simp only [twoPeriodicEdgeLaw, i.2, ↓reduceDIte, hx, ↓reduceIte, hlam.2, h1 i,
            div_eq_mul_inv]; ring
        · have hw_odd := (cayleyGroupGraph_adj_parity_iff ((mem_neighborFinset _ x w).mp
            (Finset.mem_of_mem_erase hw)).symm).mp hx
          congr 2
          exact tsum_congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hw_odd]
      · rw [Finset.prod_congr rfl (g := fun _ ↦ (1 + ∑' j : SpinNonzero, z j)⁻¹)
            fun w hw ↦ ?_, Finset.prod_const, hcard, inv_pow]
        · simp only [twoPeriodicEdgeLaw, i.2, ↓reduceDIte, hx, ↓reduceIte, hlam.2, h2 i,
            div_eq_mul_inv]; ring
        · have hw_ev := (cayleyGroupGraph_adj_parity_iff ((mem_neighborFinset _ x w).mp
            (Finset.mem_of_mem_erase hw))).mpr hx
          congr 2
          exact tsum_congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hw_ev]

/-- **`Remark 6` (`lines 703–705`).** Every positive solution `(z, \tilde{z})` of `(4.1)` has
convergent `((k + 1) / k)`-power series and defines a normalisable `G_k^{(2)}`-periodic boundary
law on `cayleyGroupGraph k`. -/
theorem remark6_summable_rpow_and_normalisable {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsPositiveActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    Summable (fun j : SpinNonzero ↦ (z j) ^ (((k : ℝ) + 1) / (k : ℝ))) ∧
      Summable (fun j : SpinNonzero ↦ (ztilde j) ^ (((k : ℝ) + 1) / (k : ℝ))) ∧
      IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam (twoPeriodicEdgeLaw k z ztilde) := by
  obtain ⟨hsum_z, hsum_zt, hsum_lam, _, _⟩ :=
    lemma2_summable_of_isTwoPeriodicBoundaryLawEq hk (fun j ↦ hlam j.1) hz
  have hp : (1 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := (one_le_div (by positivity)).mpr (by linarith)
  exact ⟨summable_rpow_of_summable_nonneg (fun j ↦ (hz.1 j).le) hsum_z hp,
    summable_rpow_of_summable_nonneg (fun j ↦ (hz.2.1 j).le) hsum_zt hp,
    isNormalisableBoundaryLaw_of_summable_activity (cayleyGroupGraph k) hsum_lam
      (isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z ztilde)
      (fun x _ _ ↦ by
        by_cases hx : Even (cayleyWordLength x)
        · exact hsum_z.congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hx]
        · exact hsum_zt.congr fun j ↦ by simp [twoPeriodicEdgeLaw, j.2, hx])⟩

/-- The root-independent `G_k^{(2)}`-periodic Gibbs measure (`Remark 6`, `Theorem 2`) associated
to a positive solution `(z, \tilde{z})` of `(4.1)` on `CayleyGroup k`. -/
noncomputable def twoPeriodicGibbsMeasure {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    Measure (CayleyGroup k → ℤ) :=
  boundaryLawGibbsMeasure (by omega : 1 ≤ k) (isCayleyTree_cayleyGroupGraph k) hlam.1
    (isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz)
    (remark6_summable_rpow_and_normalisable hk hlam.1 hz).2.2
    (isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z ztilde)

theorem twoPeriodicGibbsMeasure_def {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    twoPeriodicGibbsMeasure hk hlam hz =
      boundaryLawGibbsMeasure (by omega : 1 ≤ k) (isCayleyTree_cayleyGroupGraph k) hlam.1
        (isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz)
        (remark6_summable_rpow_and_normalisable hk hlam.1 hz).2.2
        (isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z ztilde) := rfl

instance instIsProbabilityMeasureTwoPeriodicGibbsMeasure {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    IsProbabilityMeasure (twoPeriodicGibbsMeasure hk hlam hz) :=
  instIsProbabilityMeasureBoundaryLawGibbsMeasure _ _ _ _ _ _

/-- Every two-periodic Gibbs measure `twoPeriodicGibbsMeasure hk hlam hz` is
`G_k^{(2)}`-invariant (`Definition 2`, `Remark 6`). -/
theorem isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) :
    IsSubgroupInvariantMeasure (evenWordSubgroup k) (twoPeriodicGibbsMeasure hk hlam hz) :=
  isSubgroupInvariantMeasure_boundaryLawGibbsMeasure _ _ _ _ _ _
    (isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw k z ztilde)

/-- When `z ≠ \tilde{z}`, the two-periodic Gibbs measure `twoPeriodicGibbsMeasure hk hlam hz` is
not `G_k`-invariant (not translation-invariant) as a measure on `CayleyGroup k → ℤ`. -/
theorem not_isSubgroupInvariantMeasure_top_of_ne {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {z ztilde : SpinNonzero → ℝ}
    (hz : IsTwoPeriodicBoundaryLawEq k lam z ztilde) (hne : z ≠ ztilde) :
    ¬ IsSubgroupInvariantMeasure ⊤ (twoPeriodicGibbsMeasure hk hlam hz) := by
  intro hinv
  let r0 : Fin (k + 1) := ⟨0, by omega⟩
  let a0 : CayleyGroup k := cayleyGen k r0
  have hnorm_sub : (evenWordSubgroup k).Normal := Group.instNormalSubsetParitySubgroup Set.univ
  have hpar_left : ∀ x : CayleyGroup k,
      Even (cayleyWordLength (a0 * x)) ↔ ¬ Even (cayleyWordLength x) := fun x ↦ by
    rw [← mem_evenWordSubgroup_iff, ← mem_evenWordSubgroup_iff]
    have hcomm : a0 * x ∈ evenWordSubgroup k ↔ x * a0 ∈ evenWordSubgroup k :=
      ⟨fun h ↦ by simpa [mul_assoc] using hnorm_sub.conj_mem' (a0 * x) h a0,
        fun h ↦ by simpa [mul_assoc] using hnorm_sub.conj_mem (x * a0) h a0⟩
    rw [hcomm]
    exact Group.not_mem_evenParitySubgroup_mul_involutionGen_iff x r0
  have hswap : (twoPeriodicGibbsMeasure hk hlam hz).map (fun σ x ↦ σ (a0⁻¹ * x)) =
      twoPeriodicGibbsMeasure hk hlam (isTwoPeriodicBoundaryLawEq_symm hz) := by
    simpa only [twoPeriodicGibbsMeasure_def, SimpleGraph.involutionCayleyMulLeftIso_symm_apply]
      using boundaryLawGibbsMeasure_map_iso (by omega : 1 ≤ k) (isCayleyTree_cayleyGroupGraph k)
        (isCayleyTree_cayleyGroupGraph k) hlam.1 _ _ _ _ _ _
        (SimpleGraph.involutionCayleyMulLeftIso a0) (fun x y _ i ↦ by
          by_cases hi : i = 0
          · simp [twoPeriodicEdgeLaw, hi]
          · by_cases hx : Even (cayleyWordLength x) <;>
              simp [SimpleGraph.involutionCayleyMulLeftIso_apply, twoPeriodicEdgeLaw, hi, hx,
                hpar_left])
  have hl_eq := boundaryLawGibbsMeasure_injective (by omega : 1 ≤ k)
    (isCayleyTree_cayleyGroupGraph k) hlam.1 _ _ _ _ _ _
    ((hinv a0 (Subgroup.mem_top a0)).symm.trans hswap)
  have h1a0 : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) a0 :=
    cayleyGroupGraph_adj_iff.mpr ⟨r0, by simp [a0]⟩
  exact hne (funext fun j ↦ by
    simpa [twoPeriodicEdgeLaw, j.2, cayleyWordLength_one] using hl_eq 1 a0 h1a0 j.1)

/-! ### `Theorem 2` and `Remark 7`: Classification of $G_k^{(2)}$-periodic Gibbs measures -/

private lemma subgroupPeriodic_twoPeriodic_characterization {k : ℕ} (hk : 2 ≤ k)
    {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hper : IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l) :
    ∃ (z ztilde : SpinNonzero → ℝ),
      IsTwoPeriodicBoundaryLawEq k lam z ztilde ∧
      (∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
        l x y i = twoPeriodicEdgeLaw k z ztilde x y i) := by
  classical
  let r0 : Fin (k + 1) := ⟨0, by omega⟩
  let a0 : CayleyGroup k := cayleyGen k r0
  have h1r : ∀ r : Fin (k + 1), (cayleyGroupGraph k).Adj (1 : CayleyGroup k) (cayleyGen k r) :=
    fun r ↦ cayleyGroupGraph_adj_iff.mpr ⟨r, by simp⟩
  have hr1 : ∀ r : Fin (k + 1), (cayleyGroupGraph k).Adj (cayleyGen k r) (1 : CayleyGroup k) :=
    fun r ↦ (h1r r).symm
  obtain ⟨hpos, heq⟩ := (isBoundaryLaw_hc_iff (cayleyGroupGraph k) hlam.1 hnorm).mp hBL
  have hsum_edge : ∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y →
      Summable (fun j : SpinNonzero ↦ l x y j.1) := fun x y hxy ↦ by
    have hcard := card_neighborFinset_erase (isCayleyTree_cayleyGroupGraph k) hxy.symm
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by omega : 0 < (((cayleyGroupGraph k).neighborFinset y).erase x).card)
    have hwy : (cayleyGroupGraph k).Adj w y :=
      ((mem_neighborFinset (cayleyGroupGraph k) y w).mp (Finset.mem_of_mem_erase hw)).symm
    exact (heq y w hwy.symm).1 x (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1.symm,
      (mem_neighborFinset (cayleyGroupGraph k) y x).mpr hxy.symm⟩)
  have heven_edge : ∀ (x : CayleyGroup k) (_hx : Even (cayleyWordLength x))
      (r : Fin (k + 1)) (i : ℤ), l x (x * cayleyGen k r) i = l 1 (cayleyGen k r) i :=
    fun x hx r i ↦ by
      simpa only [mul_one] using hper x (mem_evenWordSubgroup_iff.mpr hx) 1 (cayleyGen k r)
        (h1r r) i
  have hodd_edge : ∀ (x : CayleyGroup k) (_hx : ¬ Even (cayleyWordLength x))
      (r : Fin (k + 1)) (i : ℤ), l x (x * cayleyGen k r) i = l (cayleyGen k r) 1 i :=
    fun x hx r i ↦ by
      set y := x * cayleyGen k r
      have hy_mem : y ∈ evenWordSubgroup k :=
        mem_evenWordSubgroup_iff.mpr
          ((cayleyGroupGraph_adj_parity_iff (cayleyGroupGraph_adj_iff.mpr ⟨r, rfl⟩)).mpr hx)
      have hyr : y * cayleyGen k r = x := by simp [y, mul_assoc]
      simpa only [hyr, mul_one] using hper y hy_mem (cayleyGen k r) 1 (hr1 r) i
  let U : Fin (k + 1) → ℝ := fun r ↦ 1 + ∑' j : SpinNonzero, l 1 (cayleyGen k r) j.1
  let V : Fin (k + 1) → ℝ := fun r ↦ 1 + ∑' j : SpinNonzero, l (cayleyGen k r) 1 j.1
  have hU_gt1 : ∀ r, 1 < U r := fun r ↦ by
    have h := (hsum_edge 1 (cayleyGen k r) (h1r r)).tsum_pos
      (fun j ↦ (hpos 1 (cayleyGen k r) (h1r r) j.1).le) (posSpin 0)
      (hpos 1 (cayleyGen k r) (h1r r) (posSpin 0).1)
    dsimp only [U]; linarith
  have hV_gt1 : ∀ r, 1 < V r := fun r ↦ by
    have h := (hsum_edge (cayleyGen k r) 1 (hr1 r)).tsum_pos
      (fun j ↦ (hpos (cayleyGen k r) 1 (hr1 r) j.1).le) (posSpin 0)
      (hpos (cayleyGen k r) 1 (hr1 r) (posSpin 0).1)
    dsimp only [V]; linarith
  have hl_1r : ∀ (r : Fin (k + 1)) (i : SpinNonzero),
      l 1 (cayleyGen k r) i.1 = lam i.1 * ∏ m ∈ Finset.univ.erase r, (V m)⁻¹ := fun r i ↦ by
    have hform := (heq 1 (cayleyGen k r) (h1r r)).2 i
    rw [hlam.2, div_one] at hform
    rw [hform]; congr 1
    have hnb : ((cayleyGroupGraph k).neighborFinset 1).erase (cayleyGen k r) =
        (Finset.univ.erase r).image (fun m : Fin (k + 1) ↦ cayleyGen k m) := by
      ext w
      rw [Finset.mem_erase, mem_neighborFinset, Finset.mem_image]
      refine ⟨fun ⟨hne, h1w⟩ ↦ ?_, fun ⟨m, hm, hw⟩ ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := cayleyGroupGraph_adj_iff.mp h1w
        rw [one_mul] at hne ⊢
        exact ⟨m, Finset.mem_erase.mpr ⟨fun hmr ↦ hne (congrArg _ hmr), Finset.mem_univ m⟩, rfl⟩
      · subst hw
        exact ⟨fun hw ↦ (Finset.mem_erase.mp hm).1 (cayleyGen_injective k hw), h1r m⟩
    rw [hnb, Finset.prod_image (fun m _ n _ hmn ↦ cayleyGen_injective k hmn)]
  have hl_r1 : ∀ (r : Fin (k + 1)) (i : SpinNonzero),
      l (cayleyGen k r) 1 i.1 = lam i.1 * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹ := fun r i ↦ by
    have hform := (heq (cayleyGen k r) 1 (hr1 r)).2 i
    rw [hlam.2, div_one] at hform
    rw [hform]; congr 1
    have hnb : ((cayleyGroupGraph k).neighborFinset (cayleyGen k r)).erase 1 =
        (Finset.univ.erase r).image (fun m : Fin (k + 1) ↦ cayleyGen k r * cayleyGen k m) := by
      ext w
      rw [Finset.mem_erase, mem_neighborFinset, Finset.mem_image]
      refine ⟨fun ⟨hne, hrw⟩ ↦ ?_, fun ⟨m, hm, hw⟩ ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := cayleyGroupGraph_adj_iff.mp hrw
        exact ⟨m, Finset.mem_erase.mpr ⟨fun hmr ↦ hne (by rw [hmr, cayleyGen_mul_self]),
          Finset.mem_univ m⟩, rfl⟩
      · subst hw
        refine ⟨fun hw ↦ (Finset.mem_erase.mp hm).1 (cayleyGen_injective k ?_),
          cayleyGroupGraph_adj_iff.mpr ⟨m, rfl⟩⟩
        simpa only [← mul_assoc, cayleyGen_mul_self, one_mul, mul_one] using
          congrArg (cayleyGen k r * ·) hw
    rw [hnb, Finset.prod_image (fun m _ n _ hmn ↦ cayleyGen_injective k (mul_left_cancel hmn))]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hodd_r : ¬ Even (cayleyWordLength (cayleyGen k r)) := by simp
    have hrew : ∀ j : SpinNonzero, l (cayleyGen k r * cayleyGen k m) (cayleyGen k r) j.1 =
        l 1 (cayleyGen k m) j.1 := fun j ↦ by
      have hadj : (cayleyGroupGraph k).Adj (cayleyGen k r) (cayleyGen k r * cayleyGen k m) :=
        cayleyGroupGraph_adj_iff.mpr ⟨m, rfl⟩
      simpa only [mul_assoc, cayleyGen_mul_self, mul_one] using
        heven_edge (cayleyGen k r * cayleyGen k m)
          ((cayleyGroupGraph_adj_parity_iff hadj).mpr hodd_r) m j.1
    dsimp only [U]; simp_rw [hrew]
  set Λ := ∑' j : SpinNonzero, lam j.1
  have hprod_mul : ∀ (f : Fin (k + 1) → ℝ) r,
      (Λ * ∏ m ∈ Finset.univ.erase r, (f m)⁻¹) * (f r)⁻¹ = Λ * ∏ m : Fin (k + 1), (f m)⁻¹ :=
    fun f r ↦ by
      rw [mul_comm _ (f r)⁻¹, ← mul_assoc, mul_comm (f r)⁻¹ Λ, mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun m ↦ (f m)⁻¹) (Finset.mem_univ r)]
  have hU_eq : ∀ r, U r - 1 = Λ * ∏ m ∈ Finset.univ.erase r, (V m)⁻¹ := fun r ↦ by
    dsimp only [U]; rw [add_sub_cancel_left]; simp_rw [hl_1r r]; rw [tsum_mul_right]
  have hV_eq : ∀ r, V r - 1 = Λ * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹ := fun r ↦ by
    dsimp only [V]; rw [add_sub_cancel_left]; simp_rw [hl_r1 r]; rw [tsum_mul_right]
  have hdiv_U : ∀ r, (U r - 1) * (V r)⁻¹ = (U r0 - 1) * (V r0)⁻¹ := fun r ↦ by
    rw [hU_eq r, hU_eq r0, hprod_mul V r, hprod_mul V r0]
  have hdiv_V : ∀ r, (V r - 1) * (U r)⁻¹ = (V r0 - 1) * (U r0)⁻¹ := fun r ↦ by
    rw [hV_eq r, hV_eq r0, hprod_mul U r, hprod_mul U r0]
  have hU_all : ∀ r, U r = U r0 := fun r ↦ by
    have hU1 := hU_gt1 r; have hU01 := hU_gt1 r0; have hV1 := hV_gt1 r; have hV01 := hV_gt1 r0
    have hrel_U : (U r - 1) * V r0 = (U r0 - 1) * V r := by
      have h1 := congrArg (· * (V r * V r0)) (hdiv_U r)
      field_simp [show V r ≠ 0 by linarith, show V r0 ≠ 0 by linarith] at h1; linarith
    have hrel_V : (V r - 1) * U r0 = (V r0 - 1) * U r := by
      have h1 := congrArg (· * (U r * U r0)) (hdiv_V r)
      field_simp [show U r ≠ 0 by linarith, show U r0 ≠ 0 by linarith] at h1; linarith
    rcases lt_trichotomy (U r) (U r0) with hlt | heq_u | hgt
    · have : V r < V r0 := by nlinarith
      nlinarith
    · exact heq_u
    · have : V r0 < V r := by nlinarith
      nlinarith
  have hV_all : ∀ r, V r = V r0 := fun r ↦ by
    have h := hdiv_U r
    rw [hU_all r] at h
    exact inv_injective (mul_left_cancel₀ (by linarith [hU_gt1 r0]) h)
  let z : SpinNonzero → ℝ := fun i ↦ l 1 a0 i.1
  let ztilde : SpinNonzero → ℝ := fun i ↦ l a0 1 i.1
  have hl_1r_eq : ∀ (r : Fin (k + 1)) (i : SpinNonzero), l 1 (cayleyGen k r) i.1 = z i :=
    fun r i ↦ by
      change l 1 (cayleyGen k r) i.1 = l 1 (cayleyGen k r0) i.1
      rw [hl_1r r i, hl_1r r0 i]; simp_rw [hV_all]
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_erase_of_mem (Finset.mem_univ r0)]
  have hl_r1_eq : ∀ (r : Fin (k + 1)) (i : SpinNonzero), l (cayleyGen k r) 1 i.1 = ztilde i :=
    fun r i ↦ by
      change l (cayleyGen k r) 1 i.1 = l (cayleyGen k r0) 1 i.1
      rw [hl_r1 r i, hl_r1 r0 i]; simp_rw [hU_all]
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_erase_of_mem (Finset.mem_univ r0)]
  have h_edge_eq : ∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
      l x y i = twoPeriodicEdgeLaw k z ztilde x y i := fun x y hxy i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [hnorm x y hxy, isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z ztilde x y hxy]
    · obtain ⟨r, rfl⟩ := cayleyGroupGraph_adj_iff.mp hxy
      by_cases hx : Even (cayleyWordLength x)
      · rw [heven_edge x hx r i]; simpa [twoPeriodicEdgeLaw, hi, hx] using hl_1r_eq r ⟨i, hi⟩
      · rw [hodd_edge x hx r i]; simpa [twoPeriodicEdgeLaw, hi, hx] using hl_r1_eq r ⟨i, hi⟩
  refine ⟨z, ztilde, ?_, h_edge_eq⟩
  rw [isTwoPeriodicBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)]
  have hcard_er : (Finset.univ.erase r0).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_fin]; omega
  refine ⟨fun i ↦ hpos 1 a0 (h1r r0) i.1, fun i ↦ hpos a0 1 (hr1 r0) i.1,
    hsum_edge 1 a0 (h1r r0), hsum_edge a0 1 (hr1 r0), fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [z]
    rw [hl_1r r0 i, Finset.prod_congr rfl (fun m _ ↦ by rw [hV_all m]), Finset.prod_const,
      hcard_er, inv_pow, ← div_eq_mul_inv]
  · dsimp only [ztilde]
    rw [hl_r1 r0 i, Finset.prod_congr rfl (fun m _ ↦ by rw [hU_all m]), Finset.prod_const,
      hcard_er, inv_pow, ← div_eq_mul_inv]

private lemma subgroupPeriodic_to_hcMap_cycle {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hper : IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l) :
    ∃ (z ztilde : SpinNonzero → ℝ),
      0 ≤ (∑' j : SpinNonzero, z j) ∧
      0 ≤ (∑' j : SpinNonzero, ztilde j) ∧
      (∑' j : SpinNonzero, z j) =
        hcMap k (∑' j : SpinNonzero, lam j.1) (∑' j : SpinNonzero, ztilde j) ∧
      (∑' j : SpinNonzero, ztilde j) =
        hcMap k (∑' j : SpinNonzero, lam j.1) (∑' j : SpinNonzero, z j) ∧
      (∀ i : SpinNonzero, z i = lam i.1 / (1 + ∑' j : SpinNonzero, ztilde j) ^ k) ∧
      (∀ i : SpinNonzero, ztilde i = lam i.1 / (1 + ∑' j : SpinNonzero, z j) ^ k) ∧
      (∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
        normalizeBoundaryLaw l x y i = twoPeriodicEdgeLaw k z ztilde x y i) := by
  obtain ⟨z, ztilde, hz_eq, h_edge⟩ := subgroupPeriodic_twoPeriodic_characterization hk hlam
    (isBoundaryLaw_normalizeBoundaryLaw hBL)
    (isNormalizedBoundaryLaw_normalizeBoundaryLaw (fun x y hxy ↦ hBL.1 x y hxy 0))
    (isSubgroupPeriodicBoundaryLaw_normalizeBoundaryLaw hper)
  obtain ⟨_, _, _, hAB1, hAB2⟩ :=
    lemma2_summable_of_isTwoPeriodicBoundaryLawEq hk (fun j ↦ hlam.1 j.1) hz_eq
  obtain ⟨_, _, _, _, h1, h2⟩ :=
    (isTwoPeriodicBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)).mp hz_eq
  have hA_nn : 0 ≤ ∑' j : SpinNonzero, z j := tsum_nonneg fun j ↦ (hz_eq.1 j).le
  have hB_nn : 0 ≤ ∑' j : SpinNonzero, ztilde j := tsum_nonneg fun j ↦ (hz_eq.2.1 j).le
  refine ⟨z, ztilde, hA_nn, hB_nn, ?_, ?_, h1, h2, h_edge⟩
  · rw [hcMap_def, ← hAB1, mul_div_cancel_right₀ _ (pow_ne_zero k (by linarith))]
  · rw [hcMap_def, ← hAB2, mul_div_cancel_right₀ _ (pow_ne_zero k (by linarith))]

/-- **`Theorem 2` (`lines 751–756`).** Let `k ≥ 2`, `Λ_cr(k) = k^k / (k - 1)^(k + 1)`, and let
`λ` be normalized positive activities (`λ_0 = 1`, `λ_i > 0`):
1. Suppose `∑_{j ∈ ℤ₀} λ_j` converges with sum `Λ = ∑_{j ∈ ℤ₀} λ_j`:
   * If `Λ ≤ Λ_cr(k)`, there is a unique (up to normalization) `G_k^{(2)}`-periodic normalisable
     boundary law `l₀` (which is translation-invariant), its root-independent Gibbs measure `μ₀`
     is a DLR-compatible `G_k`-invariant probability measure, and every `G_k^{(2)}`-periodic
     normalisable boundary law `l` normalizes to `l₀` and induces `μ₀`.
   * If `Λ > Λ_cr(k)`, there exist three pairwise distinct `G_k^{(2)}`-periodic normalized
     normalisable boundary laws `l₀, l₁, l₂` inducing **pairwise distinct**, root-independent,
     DLR-compatible, `G_k^{(2)}`-invariant Gibbs probability measures `μ₀, μ₁, μ₂`, where `l₀`
     (`μ₀`) is `G_k`-invariant (translation-invariant) and `l₁, l₂` (`μ₁, μ₂`) are genuinely
     non-`G_k`-invariant, and every `G_k^{(2)}`-periodic normalisable boundary law induces `μ₀`,
     `μ₁`, or `μ₂`.
2. If `∑_{j ∈ ℤ₀} λ_j` diverges, there is no `G_k^{(2)}`-periodic boundary law on `G_k`
   (and no positive solution to `(4.1)`). -/
theorem theorem2_twoPeriodicGibbsMeasures {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) :
    (Summable (fun j : SpinNonzero ↦ lam j.1) →
      let Λ := ∑' j : SpinNonzero, lam j.1
      let γ := hcVolKernel (cayleyGroupGraph k) hlam.1
      (Λ ≤ hcCriticalActivity k →
        ∃ (l₀ : CayleyGroup k → CayleyGroup k → ℤ → ℝ)
          (hBL₀ : IsBoundaryLaw (cayleyGroupGraph k) lam l₀)
          (hnorm_bl₀ : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l₀)
          (hnorm₀ : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l₀),
          IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l₀ ∧
          IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l₀ ∧
          let μ₀ := boundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL₀ hnorm_bl₀ hnorm₀
          IsProbabilityMeasure μ₀ ∧
          ProbabilityTheory.IsVolDLRCompatible γ μ₀ ∧
          ProbabilityTheory.IsSiteDLRCompatible (ProbabilityTheory.inducedSiteKernel γ) μ₀ ∧
          IsSubgroupInvariantMeasure ⊤ μ₀ ∧
          IsSubgroupInvariantMeasure (evenWordSubgroup k) μ₀ ∧
          ∀ (l : CayleyGroup k → CayleyGroup k → ℤ → ℝ)
            (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
            (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l),
            IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l →
            (∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
              normalizeBoundaryLaw l x y i = l₀ x y i) ∧
            generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
              (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl = μ₀ ∧
            ∀ hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l,
              (∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
                l x y i = l₀ x y i) ∧
              boundaryLawGibbsMeasure (by omega : 1 ≤ k)
                (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl hnorm = μ₀) ∧
      (hcCriticalActivity k < Λ →
        ∃ (l₀ l₁ l₂ : CayleyGroup k → CayleyGroup k → ℤ → ℝ)
          (hBL₀ : IsBoundaryLaw (cayleyGroupGraph k) lam l₀)
          (hnorm_bl₀ : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l₀)
          (hnorm₀ : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l₀)
          (hBL₁ : IsBoundaryLaw (cayleyGroupGraph k) lam l₁)
          (hnorm_bl₁ : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l₁)
          (hnorm₁ : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l₁)
          (hBL₂ : IsBoundaryLaw (cayleyGroupGraph k) lam l₂)
          (hnorm_bl₂ : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l₂)
          (hnorm₂ : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l₂),
          IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l₀ ∧
          IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l₀ ∧
          IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l₁ ∧
          IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l₂ ∧
          ¬ IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l₁ ∧
          ¬ IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l₂ ∧
          let μ₀ := boundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL₀ hnorm_bl₀ hnorm₀
          let μ₁ := boundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL₁ hnorm_bl₁ hnorm₁
          let μ₂ := boundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL₂ hnorm_bl₂ hnorm₂
          IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
          ProbabilityTheory.IsVolDLRCompatible γ μ₀ ∧
          ProbabilityTheory.IsSiteDLRCompatible (ProbabilityTheory.inducedSiteKernel γ) μ₀ ∧
          ProbabilityTheory.IsVolDLRCompatible γ μ₁ ∧
          ProbabilityTheory.IsSiteDLRCompatible (ProbabilityTheory.inducedSiteKernel γ) μ₁ ∧
          ProbabilityTheory.IsVolDLRCompatible γ μ₂ ∧
          ProbabilityTheory.IsSiteDLRCompatible (ProbabilityTheory.inducedSiteKernel γ) μ₂ ∧
          IsSubgroupInvariantMeasure ⊤ μ₀ ∧
          IsSubgroupInvariantMeasure (evenWordSubgroup k) μ₀ ∧
          IsSubgroupInvariantMeasure (evenWordSubgroup k) μ₁ ∧
          IsSubgroupInvariantMeasure (evenWordSubgroup k) μ₂ ∧
          ¬ IsSubgroupInvariantMeasure ⊤ μ₁ ∧
          ¬ IsSubgroupInvariantMeasure ⊤ μ₂ ∧
          (μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂) ∧
          ∀ (l : CayleyGroup k → CayleyGroup k → ℤ → ℝ)
            (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
            (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l),
            IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l →
            let μ := generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
              (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl
            (μ = μ₀ ∨ μ = μ₁ ∨ μ = μ₂) ∧
            ∀ hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l,
              let μ' := boundaryLawGibbsMeasure (by omega : 1 ≤ k)
                (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl hnorm
              μ' = μ₀ ∨ μ' = μ₁ ∨ μ' = μ₂)) ∧
    (¬ Summable (fun j : SpinNonzero ↦ lam j.1) →
      (∀ l : CayleyGroup k → CayleyGroup k → ℤ → ℝ,
        ¬ (IsBoundaryLaw (cayleyGroupGraph k) lam l ∧
          IsSubgroupPeriodicBoundaryLaw (evenWordSubgroup k) l)) ∧
      (∀ z ztilde : SpinNonzero → ℝ, ¬ IsTwoPeriodicBoundaryLawEq k lam z ztilde)) := by
  classical
  let r0 : Fin (k + 1) := ⟨0, by omega⟩
  let a0 : CayleyGroup k := cayleyGen k r0
  have h1a0 : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) a0 :=
    cayleyGroupGraph_adj_iff.mpr ⟨r0, by simp [a0]⟩
  refine ⟨fun hsum ↦ ?_, fun hnot_sum ↦ ?_⟩
  · set Λ := ∑' j : SpinNonzero, lam j.1
    have hΛ : 0 < Λ := hsum.tsum_pos (fun j ↦ (hlam.1 j.1).le) (posSpin 0) (hlam.1 1)
    let z0 := tiBoundaryLawNonzero k lam (fun j ↦ hlam.1 j.1) hsum
    have hz0_eq : IsTwoPeriodicBoundaryLawEq k lam z0 z0 := by
      rw [isTwoPeriodicBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)]
      refine ⟨tiBoundaryLawNonzero_pos k lam _ hsum, tiBoundaryLawNonzero_pos k lam _ hsum,
        summable_tiBoundaryLawNonzero k lam _ hsum, summable_tiBoundaryLawNonzero k lam _ hsum,
        fun i ↦ ?_, fun i ↦ ?_⟩ <;> · rw [tsum_tiBoundaryLawNonzero]; rfl
    let l₀ := twoPeriodicEdgeLaw k z0 z0
    have hl₀_ti : IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l₀ :=
      fun _ _ _ _ _ _ _ ↦ by dsimp only [l₀, twoPeriodicEdgeLaw]; split_ifs <;> rfl
    have hinv_top0 : IsSubgroupInvariantMeasure ⊤ (twoPeriodicGibbsMeasure hk hlam hz0_eq) :=
      isSubgroupInvariantMeasure_boundaryLawGibbsMeasure (by omega : 1 ≤ k) ⊤ hlam.1 _ _ _
        (fun _ _ _ _ _ _ ↦ by dsimp only [twoPeriodicEdgeLaw]; split_ifs <;> rfl)
    refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · refine ⟨l₀, isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz0_eq,
        (remark6_summable_rpow_and_normalisable hk hlam.1 hz0_eq).2.2,
        isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z0 z0,
        hl₀_ti, isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw k z0 z0, inferInstance,
        isVolDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isSiteDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        hinv_top0, isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure hk hlam hz0_eq,
        fun l hBL hnorm_bl hper ↦ ?_⟩
      obtain ⟨z, ztilde, hA_nn, _, hAB_map, hBA_map, h1, h2, h_edge⟩ :=
        subgroupPeriodic_to_hcMap_cycle hk hlam hBL hper
      obtain ⟨hA_eq, hB_eq⟩ :=
        hcMap_two_cycle_eq_of_le_hcCriticalActivity hk hΛ hle hA_nn hAB_map hBA_map
      have h_norm_eq : ∀ x y : CayleyGroup k, (cayleyGroupGraph k).Adj x y → ∀ i : ℤ,
          normalizeBoundaryLaw l x y i = l₀ x y i := fun x y hxy i ↦ by
        rw [h_edge x y hxy i]
        simp [l₀, (funext fun j ↦ by rw [h1 j, hB_eq]; rfl : z = z0),
          (funext fun j ↦ by rw [h2 j, hA_eq]; rfl : ztilde = z0)]
      have hgen_eq : generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl =
          twoPeriodicGibbsMeasure hk hlam hz0_eq :=
        boundaryLawGibbsMeasure_congr _ _ _ _ _ _ _ _ _ h_norm_eq
      refine ⟨h_norm_eq, hgen_eq, fun hnorm ↦ ⟨fun x y hxy i ↦ ?_, ?_⟩⟩
      · have h := h_norm_eq x y hxy i
        rwa [normalizeBoundaryLaw_def, hnorm x y hxy, div_one] at h
      · rwa [← generalBoundaryLawGibbsMeasure_eq_of_isNormalized (by omega : 1 ≤ k)
          (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl hnorm]
    · set A₁ := hcLowerFixedPoint k Λ
      set A₂ := hcUpperFixedPoint k Λ
      have hA₁_pos : 0 < A₁ := hcLowerFixedPoint_pos hk hΛ
      obtain ⟨hlt1, hlt2⟩ := hcLowerFixedPoint_lt_hcUniqueFixedPoint_lt_hcUpperFixedPoint hk hgt
      have hA₂_pos : 0 < A₂ := hA₁_pos.trans (hlt1.trans hlt2)
      let z1 : SpinNonzero → ℝ := fun i ↦ lam i.1 / (1 + A₂) ^ k
      let z2 : SpinNonzero → ℝ := fun i ↦ lam i.1 / (1 + A₁) ^ k
      have htsum_z1 : (∑' j : SpinNonzero, z1 j) = A₁ := by
        dsimp only [z1]; rw [tsum_div_const, ← hcMap_def, hcMap_hcUpperFixedPoint hk hΛ]
      have htsum_z2 : (∑' j : SpinNonzero, z2 j) = A₂ := by
        dsimp only [z2]; rw [tsum_div_const, ← hcMap_def, hcMap_hcLowerFixedPoint hk hΛ]
      have hz12_eq : IsTwoPeriodicBoundaryLawEq k lam z1 z2 := by
        rw [isTwoPeriodicBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)]
        exact ⟨fun i ↦ div_pos (hlam.1 i.1) (pow_pos (by linarith) k),
          fun i ↦ div_pos (hlam.1 i.1) (pow_pos (by linarith) k),
          hsum.div_const _, hsum.div_const _,
          fun i ↦ by rw [htsum_z2], fun i ↦ by rw [htsum_z1]⟩
      have hz21_eq : IsTwoPeriodicBoundaryLawEq k lam z2 z1 :=
        isTwoPeriodicBoundaryLawEq_symm hz12_eq
      have htsum_z0 : (∑' j : SpinNonzero, z0 j) = hcUniqueFixedPoint k Λ hΛ :=
        tsum_tiBoundaryLawNonzero k lam (fun j ↦ hlam.1 j.1) hsum
      have hz1_ne_z2 : z1 ≠ z2 :=
        fun h ↦ by linarith [show A₁ = A₂ by rw [← htsum_z1, ← htsum_z2, h]]
      have hz0_ne_z1 : z0 ≠ z1 := fun h ↦ by
        linarith [show hcUniqueFixedPoint k Λ hΛ = A₁ by rw [← htsum_z0, h, htsum_z1]]
      have hz0_ne_z2 : z0 ≠ z2 := fun h ↦ by
        linarith [show hcUniqueFixedPoint k Λ hΛ = A₂ by rw [← htsum_z0, h, htsum_z2]]
      have hnot_ti_pair : ∀ (za zb : SpinNonzero → ℝ), za ≠ zb →
          ¬ IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) (twoPeriodicEdgeLaw k za zb) :=
        fun za zb hne hti ↦ hne (funext fun j ↦ by
          simpa [twoPeriodicEdgeLaw, j.2, cayleyWordLength_one, a0] using
            hti 1 a0 a0 1 h1a0 h1a0.symm j.1)
      have hdistinct : ∀ {za zb zc zd : SpinNonzero → ℝ}
          (h1 : IsTwoPeriodicBoundaryLawEq k lam za zb)
          (h2 : IsTwoPeriodicBoundaryLawEq k lam zc zd), za ≠ zc →
          twoPeriodicGibbsMeasure hk hlam h1 ≠ twoPeriodicGibbsMeasure hk hlam h2 :=
        fun h1 h2 hne hμ ↦ hne (funext fun j ↦ by
          simpa [twoPeriodicEdgeLaw, j.2, cayleyWordLength_one] using
            boundaryLawGibbsMeasure_injective _ _ _ _ _ _ _ _ _ hμ 1 a0 h1a0 j.1)
      refine ⟨l₀, twoPeriodicEdgeLaw k z1 z2, twoPeriodicEdgeLaw k z2 z1,
        isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz0_eq,
        (remark6_summable_rpow_and_normalisable hk hlam.1 hz0_eq).2.2,
        isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z0 z0,
        isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz12_eq,
        (remark6_summable_rpow_and_normalisable hk hlam.1 hz12_eq).2.2,
        isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z1 z2,
        isBoundaryLaw_twoPeriodicEdgeLaw hk hlam hz21_eq,
        (remark6_summable_rpow_and_normalisable hk hlam.1 hz21_eq).2.2,
        isNormalizedBoundaryLaw_twoPeriodicEdgeLaw k z2 z1,
        hl₀_ti, isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw k z0 z0,
        isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw k z1 z2,
        isSubgroupPeriodicBoundaryLaw_twoPeriodicEdgeLaw k z2 z1,
        hnot_ti_pair z1 z2 hz1_ne_z2, hnot_ti_pair z2 z1 hz1_ne_z2.symm,
        inferInstance, inferInstance, inferInstance,
        isVolDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isSiteDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isVolDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isSiteDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isVolDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        isSiteDLRCompatible_boundaryLawGibbsMeasure _ _ _ _ _ _,
        hinv_top0, isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure hk hlam hz0_eq,
        isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure hk hlam hz12_eq,
        isSubgroupInvariantMeasure_twoPeriodicGibbsMeasure hk hlam hz21_eq,
        not_isSubgroupInvariantMeasure_top_of_ne hk hlam hz12_eq hz1_ne_z2,
        not_isSubgroupInvariantMeasure_top_of_ne hk hlam hz21_eq hz1_ne_z2.symm,
        ⟨hdistinct hz0_eq hz12_eq hz0_ne_z1, hdistinct hz0_eq hz21_eq hz0_ne_z2,
          hdistinct hz12_eq hz21_eq hz1_ne_z2⟩,
        fun l hBL hnorm_bl hper ↦ ?_⟩
      obtain ⟨z, ztilde, hA_nn, hB_nn, hAB_map, hBA_map, h1, h2, h_edge⟩ :=
        subgroupPeriodic_to_hcMap_cycle hk hlam hBL hper
      have hcongr_tp : ∀ {za zb : SpinNonzero → ℝ} (hz : IsTwoPeriodicBoundaryLawEq k lam za zb),
          z = za → ztilde = zb →
          generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k) (isCayleyTree_cayleyGroupGraph k)
            hlam.1 hBL hnorm_bl = twoPeriodicGibbsMeasure hk hlam hz :=
        fun _ hza hzb ↦ boundaryLawGibbsMeasure_congr _ _ _ _ _ _ _ _ _
          fun u v huv i ↦ by rw [h_edge u v huv i, hza, hzb]
      have htri : generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl =
          twoPeriodicGibbsMeasure hk hlam hz0_eq ∨
          generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl =
          twoPeriodicGibbsMeasure hk hlam hz12_eq ∨
          generalBoundaryLawGibbsMeasure (by omega : 1 ≤ k)
            (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl =
          twoPeriodicGibbsMeasure hk hlam hz21_eq := by
        rcases (hcMap_two_cycle_iff_of_gt_hcCriticalActivity hk hgt).mp
            ⟨hA_nn, hB_nn, hAB_map, hBA_map⟩ with
          ⟨hA_eq, hB_eq⟩ | ⟨hA_eq, hB_eq⟩ | ⟨hA_eq, hB_eq⟩
        · exact Or.inl (hcongr_tp hz0_eq (funext fun j ↦ (h1 j).trans (hB_eq ▸ rfl))
            (funext fun j ↦ (h2 j).trans (hA_eq ▸ rfl)))
        · exact Or.inr (Or.inl (hcongr_tp hz12_eq (funext fun j ↦ (h1 j).trans (hB_eq ▸ rfl))
            (funext fun j ↦ (h2 j).trans (hA_eq ▸ rfl))))
        · exact Or.inr (Or.inr (hcongr_tp hz21_eq (funext fun j ↦ (h1 j).trans (hB_eq ▸ rfl))
            (funext fun j ↦ (h2 j).trans (hA_eq ▸ rfl))))
      exact ⟨htri, fun hnorm ↦ by
        simpa only [generalBoundaryLawGibbsMeasure_eq_of_isNormalized (by omega : 1 ≤ k)
          (isCayleyTree_cayleyGroupGraph k) hlam.1 hBL hnorm_bl hnorm,
          twoPeriodicGibbsMeasure_def] using htri⟩
  · refine ⟨fun l ⟨hBL, hper⟩ ↦ ?_, fun z ztilde hz ↦ ?_⟩
    · obtain ⟨z, ztilde, hz_eq, _⟩ := subgroupPeriodic_twoPeriodic_characterization hk hlam
        (isBoundaryLaw_normalizeBoundaryLaw hBL)
        (isNormalizedBoundaryLaw_normalizeBoundaryLaw (fun x y hxy ↦ hBL.1 x y hxy 0))
        (isSubgroupPeriodicBoundaryLaw_normalizeBoundaryLaw hper)
      exact hnot_sum
        (lemma2_summable_of_isTwoPeriodicBoundaryLawEq hk (fun j ↦ hlam.1 j.1) hz_eq).2.2.1
    · exact hnot_sum
        (lemma2_summable_of_isTwoPeriodicBoundaryLawEq hk (fun j ↦ hlam.1 j.1) hz).2.2.1

/-- **`Remark 7` (`\label{e19}`, `lines 761–765`).** For `k = 2`, the critical activity is
`Λ_cr(2) = 4`, and in the supercritical regime `Λ > 4` the two non-translation-invariant
`G_2^{(2)}`-periodic boundary-law series sums are
$$A_0(\Lambda) = \frac{\Lambda - 2 - \sqrt{\Lambda(\Lambda - 4)}}{2}, \qquad
B_0(\Lambda) = \frac{\Lambda - 2 + \sqrt{\Lambda(\Lambda - 4)}}{2}.$$ -/
theorem remark7_k_eq_two {Λ : ℝ} (hΛ : 4 < Λ) :
    hcCriticalActivity 2 = 4 ∧
      hcLowerFixedPoint 2 Λ = (Λ - 2 - Real.sqrt (Λ * (Λ - 4))) / 2 ∧
      hcUpperFixedPoint 2 Λ = (Λ - 2 + Real.sqrt (Λ * (Λ - 4))) / 2 :=
  ⟨hcCriticalActivity_two, hcLowerFixedPoint_two_eq hΛ, hcUpperFixedPoint_two_eq hΛ⟩

end Papers.arxiv_2205_02025
