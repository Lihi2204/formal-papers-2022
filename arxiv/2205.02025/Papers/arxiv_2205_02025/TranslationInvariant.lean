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

public import Papers.arxiv_2205_02025.CayleyTreeHC
public import Papers.arxiv_2205_02025.FixedPointBifurcation
public import Papers.arxiv_2205_02025.GibbsMeasureProperties
public import Papers.arxiv_2205_02025.DLRSpecification
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Reachability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Translation-Invariant Gibbs Measures and Associated Markov Chain

This module formalizes Section 3 (`lines 408–503`) of R. M. Khakimov, M. T. Makhammadaliev, and
U. A. Rozikov, *Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*
(`arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `IsTIBoundaryLawEq`: the translation-invariant boundary-law equation `(3.1)`
  formulated in `ℝ≥0∞` so divergent series `∑_{j ∈ ℤ₀} z_j = ∞` are treated without truncation.
* `lemma1_summable_of_isTIBoundaryLawEq`: `Lemma 1`, proving convergence of
  `∑_{j ∈ ℤ₀} z_j` and `∑_{j ∈ ℤ₀} λ_j` for any positive solution to `(3.1)`.
* `proposition1_existsUnique_tiSolution`, `tiBoundaryLawNonzero`, `tiBoundaryLaw`: `Proposition
  1`, existence and uniqueness of the positive solution to `(3.1)` when
  `∑_{j ∈ ℤ₀} λ_j < ∞`.
* `remark3_isNormalisableBoundaryLaw_tiBoundaryLaw`, `tiGibbsMeasure`: `Remark 3` (`lines 440–441`),
  normalisability and root-independent construction of the translation-invariant Gibbs measure `μ₀`.
* `tiTransitionPMF`, `tiMarkovKernel`, `tiStationaryPMF`,
  `tiMarkovKernel_invariant_tiStationaryPMF`, `instIsIrreducibleTiMarkovKernel`,
  `corollary1_tiMarkovKernel_positiveRecurrent`, `corollary1_tiSolution_positiveRecurrent`:
  Markov chain transition kernel `ℙ`, stationary distribution `(3.3)`,
  irreducibility, positive recurrence of every state (`Corollary 1`), and uniqueness of the
  stationary law.
* `theorem1_tiGibbsMeasure`: `Theorem 1` (`lines 497–503`), complete existence and uniqueness
  characterization of translation-invariant boundary laws and Gibbs measures.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 3 (`\label{e11}`, `lines 414–416`): `IsTIBoundaryLawEq`.
  * Section 3, Lemma 1 (`\label{L1}`, `lines 418–424`): `lemma1_summable_of_isTIBoundaryLawEq`.
  * Section 3, Proposition 1 (`\label{P1}`, `lines 428–439`):
    `proposition1_existsUnique_tiSolution`, `tiBoundaryLawNonzero`, `tiBoundaryLaw`.
  * Section 3, Remark 3 (`lines 440–441`): `remark3_isNormalisableBoundaryLaw_tiBoundaryLaw`,
    `tiGibbsMeasure`.
  * Section 3 (`\label{e13}`, `lines 445–487`): `tiTransitionPMF`, `tiMarkovKernel`,
    `tiStationaryPMF`, `tiMarkovKernel_invariant_tiStationaryPMF`.
  * Section 3, Corollary 1 (`lines 491–493`): `instIsIrreducibleTiMarkovKernel`,
    `corollary1_tiMarkovKernel_positiveRecurrent`, `corollary1_tiSolution_positiveRecurrent`.
  * Section 3, Theorem 1 (`lines 497–503`): `theorem1_tiGibbsMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_02025

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hne : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤) : Summable f := by
  let g : α → ℝ≥0 := fun a ↦ Real.toNNReal (f a)
  have hcoe : (∑' a, (g a : ℝ≥0∞)) ≠ ⊤ := hne
  have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe
  exact (NNReal.summable_coe.mpr hg).congr fun a ↦ Real.coe_toNNReal (f a) (hf a)

/-! ### Translation-invariant boundary-law equation `(3.1)`, `Lemma 1`, and `Proposition 1` -/

/-- The translation-invariant boundary-law system `(3.1)` (`\label{e11}`, `lines 414–416`):
`z_i > 0` for all `i ∈ ℤ₀` and
$$z_i = \lambda_i \left(\frac{1}{1 + \sum_{j \in \mathbb{Z}_0} z_j}\right)^k$$
in `[0, ∞]`, faithfully capturing the divergent case `∑_{j ∈ ℤ₀} z_j = +∞` without real `tsum`
truncation. -/
def IsTIBoundaryLawEq (k : ℕ) (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) : Prop :=
  (∀ i : SpinNonzero, 0 < z i) ∧
    ∀ i : SpinNonzero,
      ENNReal.ofReal (z i) =
        ENNReal.ofReal (lam i.1) * ((1 + ∑' j : SpinNonzero, ENNReal.ofReal (z j))⁻¹) ^ k

theorem isTIBoundaryLawEq_iff_summable {k : ℕ} (hk : 1 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1) {z : SpinNonzero → ℝ} :
    IsTIBoundaryLawEq k lam z ↔
      (∀ i : SpinNonzero, 0 < z i) ∧ Summable z ∧
        ∀ i : SpinNonzero, z i = lam i.1 / (1 + ∑' j : SpinNonzero, z j) ^ k := by
  refine ⟨fun ⟨hz_pos, heq⟩ ↦ ?_, fun ⟨hz_pos, hsum, heq⟩ ↦ ⟨hz_pos, fun i ↦ ?_⟩⟩
  · set S : ℝ≥0∞ := ∑' j : SpinNonzero, ENNReal.ofReal (z j)
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      have h0 := heq (posSpin 0)
      change ENNReal.ofReal (z (posSpin 0)) = ENNReal.ofReal (lam 1) * ((1 + S)⁻¹) ^ k at h0
      rw [htop, add_top, ENNReal.inv_top, zero_pow (by omega), mul_zero] at h0
      exact (ENNReal.ofReal_pos.mpr (hz_pos (posSpin 0))).ne' h0
    have hsum : Summable z :=
      summable_of_tsum_ofReal_ne_top (fun j ↦ (hz_pos j).le) hS_ne_top
    have hS_eq : S = ENNReal.ofReal (∑' j : SpinNonzero, z j) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hz_pos j).le) hsum).symm
    refine ⟨hz_pos, hsum, fun i ↦ ?_⟩
    have hi := heq i
    change ENNReal.ofReal (z i) = ENNReal.ofReal (lam i.1) * ((1 + S)⁻¹) ^ k at hi
    have hden_pos : 0 < 1 + ∑' j : SpinNonzero, z j := by
      have : 0 ≤ ∑' j : SpinNonzero, z j := tsum_nonneg fun j ↦ (hz_pos j).le
      linarith
    rw [hS_eq, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun j ↦ (hz_pos j).le),
      ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_pow (inv_nonneg.mpr hden_pos.le),
      ← ENNReal.ofReal_mul (hlam i).le,
      ENNReal.ofReal_eq_ofReal_iff (hz_pos i).le
        (mul_nonneg (hlam i).le (pow_nonneg (inv_nonneg.mpr hden_pos.le) k))] at hi
    rw [hi, div_eq_mul_inv, inv_pow]
  · have hden_pos : 0 < 1 + ∑' j : SpinNonzero, z j := by
      have : 0 ≤ ∑' j : SpinNonzero, z j := tsum_nonneg fun j ↦ (hz_pos j).le
      linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hz_pos j).le) hsum, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun j ↦ (hz_pos j).le),
      ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_pow (inv_nonneg.mpr hden_pos.le),
      ← ENNReal.ofReal_mul (hlam i).le, heq i, div_eq_mul_inv, inv_pow]

/-- **`Lemma 1` (`\label{L1}`, `lines 418–424`).** For `k ≥ 2`, if `{z_j}_{j ∈ ℤ₀}` is a positive
solution of `(3.1)` for `{λ_j}_{j ∈ ℤ₀}` (`λ_j > 0`), then both `∑_{j ∈ ℤ₀} z_j` and
`∑_{j ∈ ℤ₀} λ_j` converge, and `∑_{j ∈ ℤ₀} λ_j = A (1 + A)^k` where `A = ∑_{j ∈ ℤ₀} z_j`. -/
theorem lemma1_summable_of_isTIBoundaryLawEq {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1) {z : SpinNonzero → ℝ}
    (hz : IsTIBoundaryLawEq k lam z) :
    Summable z ∧ Summable (fun j : SpinNonzero ↦ lam j.1) ∧
      (∑' j : SpinNonzero, lam j.1) =
        (∑' j : SpinNonzero, z j) * (1 + ∑' j : SpinNonzero, z j) ^ k := by
  obtain ⟨hz_pos, hsum_z, hformula⟩ := (isTIBoundaryLawEq_iff_summable (by omega) hlam).mp hz
  set A := ∑' j : SpinNonzero, z j
  have hA_nonneg : 0 ≤ A := tsum_nonneg fun j ↦ (hz_pos j).le
  have hden_pos : 0 < 1 + A := by linarith
  have hlam_eq : (fun j : SpinNonzero ↦ lam j.1) = fun j ↦ (1 + A) ^ k * z j := by
    ext j
    rw [hformula j, mul_div_cancel₀ _ (pow_ne_zero k hden_pos.ne')]
  have hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1) := by
    rw [hlam_eq]
    exact hsum_z.const_smul ((1 + A) ^ k)
  refine ⟨hsum_z, hsum_lam, ?_⟩
  rw [hlam_eq, tsum_mul_left, mul_comm]

/-- Canonical positive solution `{z_j}_{j ∈ ℤ₀}` of `(3.1)` (`Proposition 1`) for a summable
activity family `λ`. -/
noncomputable def tiBoundaryLawNonzero (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) (i : SpinNonzero) : ℝ :=
  have hΛ : 0 < ∑' j : SpinNonzero, lam j.1 :=
    hsum_lam.tsum_pos (fun j ↦ (hlam j).le) (posSpin 0) (hlam (posSpin 0))
  lam i.1 / (1 + hcUniqueFixedPoint k (∑' j : SpinNonzero, lam j.1) hΛ) ^ k

theorem tiBoundaryLawNonzero_apply (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) (i : SpinNonzero) :
    tiBoundaryLawNonzero k lam hlam hsum_lam i =
      lam i.1 /
        (1 + hcUniqueFixedPoint k (∑' j : SpinNonzero, lam j.1)
          (hsum_lam.tsum_pos (fun j ↦ (hlam j).le) (posSpin 0) (hlam (posSpin 0)))) ^ k := rfl

theorem tiBoundaryLawNonzero_pos (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) (i : SpinNonzero) :
    0 < tiBoundaryLawNonzero k lam hlam hsum_lam i := by
  dsimp only [tiBoundaryLawNonzero]
  have hΛ : 0 < ∑' j : SpinNonzero, lam j.1 :=
    hsum_lam.tsum_pos (fun j ↦ (hlam j).le) (posSpin 0) (hlam (posSpin 0))
  have hA := hcUniqueFixedPoint_pos k hΛ
  exact div_pos (hlam i) (pow_pos (by linarith) k)

theorem summable_tiBoundaryLawNonzero (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    Summable (tiBoundaryLawNonzero k lam hlam hsum_lam) :=
  hsum_lam.div_const _

theorem tsum_tiBoundaryLawNonzero (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    ∑' j : SpinNonzero, tiBoundaryLawNonzero k lam hlam hsum_lam j =
      hcUniqueFixedPoint k (∑' j : SpinNonzero, lam j.1)
        (hsum_lam.tsum_pos (fun j ↦ (hlam j).le) (posSpin 0) (hlam (posSpin 0))) := by
  dsimp only [tiBoundaryLawNonzero]
  rw [tsum_div_const, ← hcMap_def, hcMap_hcUniqueFixedPoint]

/-- **`Proposition 1` (`\label{P1}`, `lines 428–439`).** For `k ≥ 2`, if `∑_{j ∈ ℤ₀} λ_j` converges
(`λ_j > 0`), there exists a unique positive solution `{z_j}_{j ∈ ℤ₀}` of `(3.1)`. -/
theorem proposition1_existsUnique_tiSolution {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    ∃! z : SpinNonzero → ℝ, IsTIBoundaryLawEq k lam z := by
  have hk1 : 1 ≤ k := by omega
  have hΛ : 0 < ∑' j : SpinNonzero, lam j.1 :=
    hsum_lam.tsum_pos (fun j ↦ (hlam j).le) (posSpin 0) (hlam (posSpin 0))
  refine ⟨tiBoundaryLawNonzero k lam hlam hsum_lam, ?_, ?_⟩
  · change IsTIBoundaryLawEq k lam (tiBoundaryLawNonzero k lam hlam hsum_lam)
    rw [isTIBoundaryLawEq_iff_summable hk1 hlam]
    refine ⟨tiBoundaryLawNonzero_pos k lam hlam hsum_lam,
      summable_tiBoundaryLawNonzero k lam hlam hsum_lam, fun i ↦ ?_⟩
    rw [tsum_tiBoundaryLawNonzero]
    rfl
  · intro z hz
    obtain ⟨hz_pos, hsum_z, hformula⟩ := (isTIBoundaryLawEq_iff_summable hk1 hlam).mp hz
    obtain ⟨_, _, hΛ_eq⟩ := lemma1_summable_of_isTIBoundaryLawEq hk hlam hz
    set A := ∑' j : SpinNonzero, z j
    have hA_pos : 0 < A := hsum_z.tsum_pos (fun j ↦ (hz_pos j).le) (posSpin 0) (hz_pos (posSpin 0))
    have hfix : hcMap k (∑' j : SpinNonzero, lam j.1) A = A := by
      rw [hcMap_def, hΛ_eq, mul_div_cancel_right₀ _ (pow_ne_zero k (by linarith : 1 + A ≠ 0))]
    have hA_eq : A = hcUniqueFixedPoint k (∑' j : SpinNonzero, lam j.1) hΛ :=
      (existsUnique_pos_fixedPoint_hcMap k hΛ).unique ⟨hA_pos, hΛ_eq.symm⟩
        ⟨hcUniqueFixedPoint_pos k hΛ,
          ((div_eq_iff (pow_ne_zero k (by linarith [hcUniqueFixedPoint_pos k hΛ]))).mp
            (hcMap_hcUniqueFixedPoint k hΛ)).symm⟩
    ext i
    rw [hformula i, hA_eq]
    rfl

/-- Normalized translation-invariant boundary law `l_{xy}(i)` on any graph (`l_{xy}(0) = 1` and
`l_{xy}(i) = z_i` for `i ∈ ℤ₀`). -/
noncomputable def tiBoundaryLaw {V : Type*} (k : ℕ) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) (_x _y : V) (i : ℤ) : ℝ :=
  if hi : i = 0 then 1 else tiBoundaryLawNonzero k lam hlam hsum_lam ⟨i, hi⟩

theorem isNormalizedBoundaryLaw_tiBoundaryLaw {V : Type*} (Γ : SimpleGraph V) (k : ℕ)
    (lam : ℤ → ℝ) (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsNormalizedBoundaryLaw Γ (tiBoundaryLaw k lam hlam hsum_lam) :=
  fun _ _ _ ↦ by simp [tiBoundaryLaw]

theorem isTranslationInvariantBoundaryLaw_tiBoundaryLaw {V : Type*} (Γ : SimpleGraph V) (k : ℕ)
    (lam : ℤ → ℝ) (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsTranslationInvariantBoundaryLaw Γ (tiBoundaryLaw k lam hlam hsum_lam) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem isBoundaryLaw_tiBoundaryLaw {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsBoundaryLaw Γ lam (tiBoundaryLaw k lam (fun j ↦ hlam.1 j.1) hsum_lam) := by
  have hlam0 : lam 0 = 1 := hlam.2
  rw [isBoundaryLaw_hc_iff Γ hlam.1 (isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam _ hsum_lam)]
  refine ⟨fun x y _ i ↦ ?_, fun x y hxy ↦ ?_⟩
  · dsimp only [tiBoundaryLaw]
    split_ifs with hi
    · exact zero_lt_one
    · exact tiBoundaryLawNonzero_pos k lam _ hsum_lam ⟨i, hi⟩
  · have hsum_z : Summable (tiBoundaryLawNonzero k lam (fun j ↦ hlam.1 j.1) hsum_lam) :=
      summable_tiBoundaryLawNonzero k lam _ hsum_lam
    have hti_nz : ∀ (u v : V) (j : SpinNonzero),
        tiBoundaryLaw k lam (fun j ↦ hlam.1 j.1) hsum_lam u v j.1 =
          tiBoundaryLawNonzero k lam (fun j ↦ hlam.1 j.1) hsum_lam j :=
      fun _ _ j ↦ by simp [tiBoundaryLaw, j.2]
    refine ⟨fun _ _ ↦ by simp_rw [hti_nz]; exact hsum_z, fun i ↦ ?_⟩
    have hcard : ((Γ.neighborFinset x).erase y).card = k := card_neighborFinset_erase hΓ hxy
    simp_rw [hti_nz]
    rw [tsum_tiBoundaryLawNonzero, Finset.prod_const, hcard]
    dsimp only [tiBoundaryLawNonzero]
    simp only [hlam0, div_eq_mul_inv, inv_pow, inv_one, mul_one]

/-- **`Remark 3` (`lines 440–441`).** The translation-invariant solution `{z_j}_{j ∈ ℤ₀}` satisfies
`∑_{j ∈ ℤ₀} z_j^{(k+1)/k} < ∞` and defines a normalisable boundary law on `Γ^k`. -/
theorem remark3_summable_rpow_tiBoundaryLawNonzero {k : ℕ} (hk : 1 ≤ k) (lam : ℤ → ℝ)
    (hlam : ∀ j : SpinNonzero, 0 < lam j.1)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    Summable (fun j : SpinNonzero ↦
      (tiBoundaryLawNonzero k lam hlam hsum_lam j) ^ (((k : ℝ) + 1) / (k : ℝ))) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hp : (1 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := (one_le_div hk0).mpr (by linarith)
  exact summable_rpow_of_summable_nonneg
    (fun j ↦ (tiBoundaryLawNonzero_pos k lam hlam hsum_lam j).le)
    (summable_tiBoundaryLawNonzero k lam hlam hsum_lam) hp

theorem remark3_isNormalisableBoundaryLaw_tiBoundaryLaw {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (k : ℕ) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsNormalisableBoundaryLaw Γ lam (tiBoundaryLaw k lam (fun j ↦ hlam j.1) hsum_lam) :=
  isNormalisableBoundaryLaw_of_summable_activity Γ hsum_lam
    (isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam j.1) hsum_lam)
    (fun _ _ _ ↦ (summable_tiBoundaryLawNonzero k lam (fun j ↦ hlam j.1) hsum_lam).congr
      fun j ↦ by simp [tiBoundaryLaw, j.2])

/-- The unique translation-invariant Gibbs measure `μ₀` (`Remark 3`, `Theorem 1(1)`) on a Cayley
tree `Γ^k` (`k ≥ 2`) when `∑_{j ∈ ℤ₀} λ_j < ∞`. -/
noncomputable def tiGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    Measure (V → ℤ) :=
  boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1
    (isBoundaryLaw_tiBoundaryLaw hΓ hlam hsum_lam)
    (remark3_isNormalisableBoundaryLaw_tiBoundaryLaw Γ k hlam.1 hsum_lam)
    (isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam.1 j.1) hsum_lam)

theorem tiGibbsMeasure_def {V : Type*} [DecidableEq V] [Nonempty V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    tiGibbsMeasure hk hΓ hlam hsum_lam =
      boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1
        (isBoundaryLaw_tiBoundaryLaw hΓ hlam hsum_lam)
        (remark3_isNormalisableBoundaryLaw_tiBoundaryLaw Γ k hlam.1 hsum_lam)
        (isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam.1 j.1) hsum_lam) := rfl

instance instIsProbabilityMeasureTiGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsProbabilityMeasure (tiGibbsMeasure hk hΓ hlam hsum_lam) :=
  instIsProbabilityMeasureBoundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1
    (isBoundaryLaw_tiBoundaryLaw hΓ hlam hsum_lam)
    (remark3_isNormalisableBoundaryLaw_tiBoundaryLaw Γ k hlam.1 hsum_lam)
    (isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam.1 j.1) hsum_lam)

/-! ### Markov chain for the translation-invariant Gibbs measure (`(3.3)`, `Corollary 1`) -/

section TIMarkovChain

/-- Summability of `∑_{j ∈ ℤ₀} λ_j z_j` whenever `z` is nonnegative and `∑ λ_j < ∞` and `∑ z_j < ∞`.
-/
theorem summable_mul_of_summable_nonneg {α : Type*} {a b : α → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hsuma : Summable a) (hsumb : Summable b) :
    Summable (fun j ↦ a j * b j) := by
  have hev : ∀ᶠ j in cofinite, a j ≤ 1 :=
    hsuma.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)
  refine hsumb.of_norm_bounded_eventually ?_
  filter_upwards [hev] with j hj1
  rw [Real.norm_of_nonneg (mul_nonneg (ha j) (hb j))]
  exact mul_le_of_le_one_left (hb j) hj1

/-- Transition weights `p_{ij}` (`lines 456–472`) on `ℤ` for a normalized activity `λ` (`λ_0 = 1`)
and positive sequence `z : ℤ₀ → (0, ∞)` with `S = ∑_{l ∈ ℤ₀} λ_l z_l < ∞`. -/
noncomputable def tiTransitionWeight (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) (i j : ℤ) : ℝ :=
  if i = 0 then
    if hj : j = 0 then
      1 / (1 + ∑' l : SpinNonzero, lam l.1 * z l)
    else
      (lam j * z ⟨j, hj⟩) / (1 + ∑' l : SpinNonzero, lam l.1 * z l)
  else
    if j = 0 then 1 else 0

theorem tiTransitionWeight_nonneg {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j) (i j : ℤ) :
    0 ≤ tiTransitionWeight lam z i j := by
  have hS_nn : 0 ≤ ∑' l : SpinNonzero, lam l.1 * z l :=
    tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  dsimp only [tiTransitionWeight]
  split_ifs with hi hj
  · exact div_nonneg zero_le_one (by linarith)
  · exact div_nonneg (mul_nonneg (hlam.1 j).le (hz ⟨j, hj⟩).le) (by linarith)
  · exact zero_le_one
  · exact le_rfl

theorem tiTransitionWeight_zero_zero (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) :
    tiTransitionWeight lam z 0 0 = 1 / (1 + ∑' l : SpinNonzero, lam l.1 * z l) := by
  simp [tiTransitionWeight]

theorem tiTransitionWeight_zero_nonzero (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) (j : SpinNonzero) :
    tiTransitionWeight lam z 0 j.1 =
      (lam j.1 * z j) / (1 + ∑' l : SpinNonzero, lam l.1 * z l) := by
  simp [tiTransitionWeight, j.2]

theorem tiTransitionWeight_nonzero_zero (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) (i : SpinNonzero) :
    tiTransitionWeight lam z i.1 0 = 1 := by
  simp [tiTransitionWeight, i.2]

theorem tiTransitionWeight_nonzero_nonzero (lam : ℤ → ℝ) (z : SpinNonzero → ℝ)
    (i j : SpinNonzero) : tiTransitionWeight lam z i.1 j.1 = 0 := by
  simp [tiTransitionWeight, i.2, j.2]

theorem hasSum_tiTransitionWeight {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) (i : ℤ) :
    HasSum (fun j : ℤ ↦ ENNReal.ofReal (tiTransitionWeight lam z i j)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  have hsum_row : Summable (fun j : ℤ ↦ tiTransitionWeight lam z i j) := by
    rw [summable_int_iff_summable_spinNonzero]
    by_cases hi : i = 0
    · subst hi
      simpa [tiTransitionWeight_zero_nonzero] using hsum.div_const _
    · have h0 : (fun j : SpinNonzero ↦ tiTransitionWeight lam z i j.1) = fun _ ↦ 0 := by
        ext j; exact tiTransitionWeight_nonzero_nonzero lam z ⟨i, hi⟩ j
      rw [h0]; exact summable_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg (tiTransitionWeight_nonneg hlam hz i) hsum_row,
    tsum_int_eq_zero_add_spinNonzero
      ((summable_int_iff_summable_spinNonzero).mp hsum_row)]
  by_cases hi : i = 0
  · subst hi
    simp only [tiTransitionWeight_zero_zero, tiTransitionWeight_zero_nonzero, tsum_div_const]
    set S := ∑' l : SpinNonzero, lam l.1 * z l
    have hS_nn : 0 ≤ S := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
    have h1 : 1 / (1 + S) + S / (1 + S) = 1 := by
      rw [← add_div, div_self (by linarith)]
    rw [h1, ENNReal.ofReal_one]
  · have h0 : (fun j : SpinNonzero ↦ tiTransitionWeight lam z i j.1) = fun _ ↦ 0 := by
      ext j; exact tiTransitionWeight_nonzero_nonzero lam z ⟨i, hi⟩ j
    have h1 : tiTransitionWeight lam z i 0 = 1 := tiTransitionWeight_nonzero_zero lam z ⟨i, hi⟩
    rw [h1, h0, tsum_zero, add_zero, ENNReal.ofReal_one]

/-- Transition probability mass functions `p_i(·)` (`lines 456–472`) on `ℤ`. -/
noncomputable def tiTransitionPMF {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) (i : ℤ) : PMF ℤ :=
  ⟨fun j ↦ ENNReal.ofReal (tiTransitionWeight lam z i j),
    hasSum_tiTransitionWeight hlam hz hsum i⟩

/-- Transition Markov kernel `ℙ` (`lines 464–472`) corresponding to the translation-invariant
Gibbs measure `μ₀`. -/
noncomputable def tiMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) : Kernel ℤ ℤ :=
  Kernel.ofPMF (tiTransitionPMF hlam hz hsum)

theorem tiMarkovKernel_def {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    tiMarkovKernel hlam hz hsum = Kernel.ofPMF (tiTransitionPMF hlam hz hsum) := rfl

instance instIsMarkovKernelTiMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    IsMarkovKernel (tiMarkovKernel hlam hz hsum) := by
  unfold tiMarkovKernel
  infer_instance

/-- Stationary distribution `X = (x_j)_{j ∈ ℤ}` (`(3.3)` / `lines 481–486`) for `ℙ`:
`x_0 = (1 + S) / (1 + 2S)` and `x_j = (λ_j z_j) / (1 + 2S)` (`j ∈ ℤ₀`), where
`S = ∑_{l ∈ ℤ₀} λ_l z_l`. -/
noncomputable def tiStationaryWeight (lam : ℤ → ℝ) (z : SpinNonzero → ℝ) (j : ℤ) : ℝ :=
  if hj : j = 0 then
    (1 + ∑' l : SpinNonzero, lam l.1 * z l) / (1 + 2 * ∑' l : SpinNonzero, lam l.1 * z l)
  else
    (lam j * z ⟨j, hj⟩) / (1 + 2 * ∑' l : SpinNonzero, lam l.1 * z l)

theorem tiStationaryWeight_nonneg {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j) (j : ℤ) :
    0 ≤ tiStationaryWeight lam z j := by
  have hS_nn : 0 ≤ ∑' l : SpinNonzero, lam l.1 * z l :=
    tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  dsimp only [tiStationaryWeight]
  split_ifs with hj
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg (mul_nonneg (hlam.1 j).le (hz ⟨j, hj⟩).le) (by linarith)

theorem hasSum_tiStationaryWeight {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    HasSum (fun j : ℤ ↦ ENNReal.ofReal (tiStationaryWeight lam z j)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  have hnz_eq : (fun j : SpinNonzero ↦ tiStationaryWeight lam z j.1) =
      fun j : SpinNonzero ↦ (lam j.1 * z j) / (1 + 2 * ∑' l : SpinNonzero, lam l.1 * z l) := by
    ext j; simp [tiStationaryWeight, j.2]
  have hsum_row : Summable (fun j : ℤ ↦ tiStationaryWeight lam z j) := by
    rw [summable_int_iff_summable_spinNonzero, hnz_eq]
    exact hsum.div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg (tiStationaryWeight_nonneg hlam hz) hsum_row,
    tsum_int_eq_zero_add_spinNonzero
      ((summable_int_iff_summable_spinNonzero).mp hsum_row), hnz_eq, tsum_div_const]
  simp only [tiStationaryWeight, ↓reduceDIte]
  set S := ∑' l : SpinNonzero, lam l.1 * z l
  have hS_nn : 0 ≤ S := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have h1 : (1 + S) / (1 + 2 * S) + S / (1 + 2 * S) = 1 := by
    rw [← add_div, show 1 + S + S = 1 + 2 * S by ring, div_self (by linarith)]
  rw [h1, ENNReal.ofReal_one]

/-- Stationary probability mass function `(3.3)` (`lines 481–486`) for `tiMarkovKernel`. -/
noncomputable def tiStationaryPMF {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) : PMF ℤ :=
  ⟨fun j ↦ ENNReal.ofReal (tiStationaryWeight lam z j),
    hasSum_tiStationaryWeight hlam hz hsum⟩

/-- **`(3.3)` (`lines 474–487`).** `tiStationaryPMF` is an invariant probability measure for
`tiMarkovKernel`. -/
theorem tiMarkovKernel_invariant_tiStationaryPMF {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    (tiMarkovKernel hlam hz hsum).Invariant (tiStationaryPMF hlam hz hsum).toMeasure := by
  rw [tiMarkovKernel, Kernel.invariant_ofPMF_toMeasure_iff]
  set S := ∑' l : SpinNonzero, lam l.1 * z l
  have hS_nn : 0 ≤ S := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have h1S : 0 < 1 + S := by linarith
  have h12S : 0 < 1 + 2 * S := by linarith
  intro y
  have hterm : ∀ x : ℤ,
      tiStationaryPMF hlam hz hsum x * tiTransitionPMF hlam hz hsum x y =
        ENNReal.ofReal (tiStationaryWeight lam z x * tiTransitionWeight lam z x y) := fun x ↦ by
    change ENNReal.ofReal (tiStationaryWeight lam z x) *
      ENNReal.ofReal (tiTransitionWeight lam z x y) = _
    rw [← ENNReal.ofReal_mul (tiStationaryWeight_nonneg hlam hz x)]
  simp_rw [hterm]
  have hsum_prod : Summable (fun x : ℤ ↦
      tiStationaryWeight lam z x * tiTransitionWeight lam z x y) := by
    rw [summable_int_iff_summable_spinNonzero]
    by_cases hy : y = 0
    · subst hy
      have heq : (fun x : SpinNonzero ↦
          tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 0) =
          fun x : SpinNonzero ↦ (lam x.1 * z x) / (1 + 2 * S) := by
        ext x
        rw [tiTransitionWeight_nonzero_zero]
        simp [tiStationaryWeight, x.2, S]
      rw [heq]
      exact hsum.div_const _
    · have heq : (fun x : SpinNonzero ↦
          tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 y) = fun _ ↦ 0 := by
        ext x
        rw [tiTransitionWeight_nonzero_nonzero lam z x ⟨y, hy⟩, mul_zero]
      rw [heq]
      exact summable_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (tiStationaryWeight_nonneg hlam hz x)
        (tiTransitionWeight_nonneg hlam hz x y)) hsum_prod,
    tsum_int_eq_zero_add_spinNonzero ((summable_int_iff_summable_spinNonzero).mp hsum_prod)]
  congr 1
  by_cases hy : y = 0
  · subst hy
    have hsp : ∑' x : SpinNonzero,
        tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 0 =
        S / (1 + 2 * S) := by
      have heq : (fun x : SpinNonzero ↦
          tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 0) =
          fun x : SpinNonzero ↦ (lam x.1 * z x) / (1 + 2 * S) := by
        ext x
        rw [tiTransitionWeight_nonzero_zero]
        simp [tiStationaryWeight, x.2, S]
      rw [heq, tsum_div_const]
    rw [hsp]
    simp only [tiStationaryWeight, ↓reduceDIte, tiTransitionWeight_zero_zero, S]
    dsimp only [S] at h1S h12S
    field_simp
  · have hsp : ∑' x : SpinNonzero,
        tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 y = 0 := by
      have heq : (fun x : SpinNonzero ↦
          tiStationaryWeight lam z x.1 * tiTransitionWeight lam z x.1 y) = fun _ ↦ 0 := by
        ext x
        rw [tiTransitionWeight_nonzero_nonzero lam z x ⟨y, hy⟩, mul_zero]
      rw [heq, tsum_zero]
    rw [hsp, add_zero]
    have hy_wt := tiTransitionWeight_zero_nonzero lam z ⟨y, hy⟩
    change tiStationaryWeight lam z 0 * tiTransitionWeight lam z 0 y = tiStationaryWeight lam z y
    rw [hy_wt]
    simp only [tiStationaryWeight, ↓reduceDIte, hy]
    dsimp only [S] at h1S h12S
    field_simp

/-- Irreducibility of `tiMarkovKernel` on `ℤ` with respect to counting measure: `0 → y` in `1`
step (`p_{0y} > 0`) and `x → 0` in `1` step (`p_{x0} = 1 > 0`). -/
instance instIsIrreducibleTiMarkovKernel {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    Kernel.IsIrreducible Measure.count (tiMarkovKernel hlam hz hsum) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  set S := ∑' l : SpinNonzero, lam l.1 * z l
  have hS_nn : 0 ≤ S := tsum_nonneg fun l ↦ mul_nonneg (hlam.1 l.1).le (hz l).le
  have h1S : 0 < 1 + S := by linarith
  have h0_to : ∀ y : ℤ, (tiMarkovKernel hlam hz hsum).Reaches 0 y := by
    intro y
    refine Kernel.reaches_of_pos ?_
    rw [tiMarkovKernel, Kernel.ofPMF_apply_singleton]
    change 0 < ENNReal.ofReal (tiTransitionWeight lam z 0 y)
    rw [ENNReal.ofReal_pos]
    by_cases hy : y = 0
    · subst hy
      rw [tiTransitionWeight_zero_zero]
      exact div_pos zero_lt_one h1S
    · have hy' := tiTransitionWeight_zero_nonzero lam z ⟨y, hy⟩
      change 0 < tiTransitionWeight lam z 0 y
      rw [hy']
      exact div_pos (mul_pos (hlam.1 y) (hz ⟨y, hy⟩)) h1S
  have h_to_0 : ∀ x : ℤ, (tiMarkovKernel hlam hz hsum).Reaches x 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact Kernel.Reaches.refl 0
    · refine Kernel.reaches_of_pos ?_
      rw [tiMarkovKernel, Kernel.ofPMF_apply_singleton]
      have hx' := tiTransitionWeight_nonzero_zero lam z ⟨x, hx⟩
      change 0 < ENNReal.ofReal (tiTransitionWeight lam z x 0)
      rw [hx', ENNReal.ofReal_one]
      exact zero_lt_one
  exact fun x y ↦ (h_to_0 x).trans (h0_to y)

/-- **`Corollary 1` (`lines 491–493`).** On `ℤ`, the Markov chain with transition matrix `ℙ`
(`tiMarkovKernel`) has a single positive recurrent communicating class (all of `ℤ`), every state
`x : ℤ` is positive recurrent, and `tiStationaryPMF` is its unique stationary probability
measure. -/
theorem corollary1_tiMarkovKernel_positiveRecurrent {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam)
    {z : SpinNonzero → ℝ} (hz : ∀ j : SpinNonzero, 0 < z j)
    (hsum : Summable (fun l : SpinNonzero ↦ lam l.1 * z l)) :
    (∀ x y : ℤ, (tiMarkovKernel hlam hz hsum).Communicates x y) ∧
      (∀ x : ℤ, (tiMarkovKernel hlam hz hsum).IsPositiveRecurrent x) ∧
      (∃! π : Measure ℤ, IsProbabilityMeasure π ∧ (tiMarkovKernel hlam hz hsum).Invariant π) := by
  have hinv := tiMarkovKernel_invariant_tiStationaryPMF hlam hz hsum
  refine ⟨Kernel.isIrreducible_count_iff_forall_communicates.mp inferInstance,
    fun x ↦ hinv.isPositiveRecurrent_of_isIrreducible x,
    ⟨(tiStationaryPMF hlam hz hsum).toMeasure, ⟨inferInstance, hinv⟩,
      fun π ⟨hprob, hinv'⟩ ↦ by
        have := hprob
        exact hinv'.eq_of_isProbabilityMeasure hinv⟩⟩

/-- Specialization of `Corollary 1` (`lines 491–493`) to the canonical positive solution
`z = tiBoundaryLawNonzero k lam _ hsum_lam` of `(3.1)`. -/
theorem corollary1_tiSolution_positiveRecurrent (k : ℕ) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    let hz := tiBoundaryLawNonzero_pos k lam (fun j ↦ hlam.1 j.1) hsum_lam
    let hsum := summable_mul_of_summable_nonneg (fun j ↦ (hlam.1 j.1).le)
      (fun j ↦ (hz j).le) hsum_lam
      (summable_tiBoundaryLawNonzero k lam (fun j ↦ hlam.1 j.1) hsum_lam)
    (∀ x y : ℤ, (tiMarkovKernel hlam hz hsum).Communicates x y) ∧
      (∀ x : ℤ, (tiMarkovKernel hlam hz hsum).IsPositiveRecurrent x) ∧
      (∃! π : Measure ℤ, IsProbabilityMeasure π ∧ (tiMarkovKernel hlam hz hsum).Invariant π) :=
  corollary1_tiMarkovKernel_positiveRecurrent hlam _ _

end TIMarkovChain

/-! ### `Theorem 1`: Complete classification of translation-invariant Gibbs measures -/

/-- **`Theorem 1` (`lines 497–503`).** Let `k ≥ 2` and let `Γ` be a Cayley tree of order `k`
(`IsCayleyTree k Γ`) on a nonempty vertex set `V`, with normalized positive activities `λ`
(`λ_0 = 1`, `λ_i > 0`):
1. If `∑_{j ∈ ℤ₀} λ_j` converges, there exists a normalized normalisable translation-invariant
   boundary law `l₀` whose induced root-independent Gibbs measure `μ₀` is a probability measure
   compatible with the finite-volume and single-site DLR specifications (`hcVolKernel`) and
   invariant under every graph automorphism `φ : Γ ≃g Γ`; moreover, every normalisable
   translation-invariant boundary law `l` normalizes to `l₀` and induces `μ₀` (with `l = l₀` on
   edges whenever `l` is normalized).
2. If `∑_{j ∈ ℤ₀} λ_j` diverges, there is no translation-invariant boundary law on `Γ` (and no
   positive solution to `(3.1)`). -/
theorem theorem1_tiGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 2 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsNormalizedActivity lam) :
    (Summable (fun j : SpinNonzero ↦ lam j.1) →
      ∃ (l₀ : V → V → ℤ → ℝ) (hBL₀ : IsBoundaryLaw Γ lam l₀)
        (hnorm_bl₀ : IsNormalisableBoundaryLaw Γ lam l₀)
        (hnorm₀ : IsNormalizedBoundaryLaw Γ l₀),
        IsTranslationInvariantBoundaryLaw Γ l₀ ∧
        let μ₀ := boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1 hBL₀ hnorm_bl₀ hnorm₀
        IsProbabilityMeasure μ₀ ∧
        IsVolDLRCompatible (hcVolKernel Γ hlam.1) μ₀ ∧
        IsSiteDLRCompatible (inducedSiteKernel (hcVolKernel Γ hlam.1)) μ₀ ∧
        (∀ φ : Γ ≃g Γ, μ₀.map (fun σ v ↦ σ (φ.symm v)) = μ₀) ∧
        ∀ (l : V → V → ℤ → ℝ) (hBL : IsBoundaryLaw Γ lam l)
          (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l),
          IsTranslationInvariantBoundaryLaw Γ l →
          (∀ x y : V, Γ.Adj x y → ∀ i : ℤ, normalizeBoundaryLaw l x y i = l₀ x y i) ∧
          boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1
            (isBoundaryLaw_normalizeBoundaryLaw hBL)
            (isNormalisableBoundaryLaw_normalizeBoundaryLaw hBL hnorm_bl)
            (isNormalizedBoundaryLaw_normalizeBoundaryLaw (fun x y hxy ↦ hBL.1 x y hxy 0)) = μ₀ ∧
          ∀ hnorm : IsNormalizedBoundaryLaw Γ l,
            (∀ x y : V, Γ.Adj x y → ∀ i : ℤ, l x y i = l₀ x y i) ∧
            boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1 hBL hnorm_bl hnorm = μ₀) ∧
    (¬ Summable (fun j : SpinNonzero ↦ lam j.1) →
      (∀ l : V → V → ℤ → ℝ,
        ¬ (IsBoundaryLaw Γ lam l ∧ IsTranslationInvariantBoundaryLaw Γ l)) ∧
      (∀ z : SpinNonzero → ℝ, ¬ IsTIBoundaryLawEq k lam z)) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdeg : (Γ.neighborFinset x₀).card = k + 1 :=
    (Γ.card_neighborFinset_eq_degree x₀).trans (hΓ.2 x₀)
  have hne_nb : (Γ.neighborFinset x₀).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y₀, hy₀_mem⟩ := hne_nb
  have hx₀y₀ : Γ.Adj x₀ y₀ := (mem_neighborFinset Γ x₀ y₀).mp hy₀_mem
  have restrict_sol : ∀ {l : V → V → ℤ → ℝ},
      IsBoundaryLaw Γ lam l → IsNormalizedBoundaryLaw Γ l →
      IsTranslationInvariantBoundaryLaw Γ l →
      IsTIBoundaryLawEq k lam (fun i : SpinNonzero ↦ l x₀ y₀ i.1) := by
    intro l hBL hnorm hti
    obtain ⟨hpos, heq⟩ := (isBoundaryLaw_hc_iff Γ hlam.1 hnorm).mp hBL
    obtain ⟨hsum_branch, hformula⟩ := heq x₀ y₀ hx₀y₀
    have hcard_er : ((Γ.neighborFinset x₀).erase y₀).card = k := card_neighborFinset_erase hΓ hx₀y₀
    have hsum_z : Summable (fun j : SpinNonzero ↦ l x₀ y₀ j.1) := by
      have hne_er : ((Γ.neighborFinset x₀).erase y₀).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z₀, hz₀⟩ := hne_er
      have hz₀x₀ : Γ.Adj z₀ x₀ :=
        ((mem_neighborFinset Γ x₀ z₀).mp (Finset.mem_of_mem_erase hz₀)).symm
      refine (hsum_branch z₀ hz₀).congr fun j ↦ ?_
      exact hti z₀ x₀ x₀ y₀ hz₀x₀ hx₀y₀ j.1
    rw [isTIBoundaryLawEq_iff_summable (by omega) (fun j ↦ hlam.1 j.1)]
    refine ⟨fun i ↦ hpos x₀ y₀ hx₀y₀ i.1, hsum_z, fun i ↦ ?_⟩
    have hi := hformula i
    have hprod : (∏ z ∈ (Γ.neighborFinset x₀).erase y₀,
        (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹) =
        ((1 + ∑' j : SpinNonzero, l x₀ y₀ j.1) ^ k)⁻¹ := by
      have hcongr : ∀ z ∈ (Γ.neighborFinset x₀).erase y₀,
          (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹ =
            (1 + ∑' j : SpinNonzero, l x₀ y₀ j.1)⁻¹ := by
        intro z hz
        have hzx : Γ.Adj z x₀ := ((mem_neighborFinset Γ x₀ z).mp (Finset.mem_of_mem_erase hz)).symm
        have heq_tsum : (∑' j : SpinNonzero, l z x₀ j.1) = ∑' j : SpinNonzero, l x₀ y₀ j.1 :=
          tsum_congr fun j ↦ hti z x₀ x₀ y₀ hzx hx₀y₀ j.1
        rw [heq_tsum]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_er, inv_pow]
    rw [hi, hprod, hlam.2, div_one, div_eq_mul_inv]
  refine ⟨fun hsum_lam ↦ ?_, fun hnot_sum ↦ ?_⟩
  · let l₀ : V → V → ℤ → ℝ := tiBoundaryLaw k lam (fun j ↦ hlam.1 j.1) hsum_lam
    have hBL₀ : IsBoundaryLaw Γ lam l₀ := isBoundaryLaw_tiBoundaryLaw hΓ hlam hsum_lam
    have hnorm_bl₀ : IsNormalisableBoundaryLaw Γ lam l₀ :=
      remark3_isNormalisableBoundaryLaw_tiBoundaryLaw Γ k hlam.1 hsum_lam
    have hnorm₀ : IsNormalizedBoundaryLaw Γ l₀ :=
      isNormalizedBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam.1 j.1) hsum_lam
    have hti₀ : IsTranslationInvariantBoundaryLaw Γ l₀ :=
      isTranslationInvariantBoundaryLaw_tiBoundaryLaw Γ k lam (fun j ↦ hlam.1 j.1) hsum_lam
    refine ⟨l₀, hBL₀, hnorm_bl₀, hnorm₀, hti₀, inferInstance,
      isVolDLRCompatible_boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1 hBL₀ hnorm_bl₀ hnorm₀,
      isSiteDLRCompatible_boundaryLawGibbsMeasure (by omega : 1 ≤ k) hΓ hlam.1 hBL₀ hnorm_bl₀
        hnorm₀,
      fun φ ↦ boundaryLawGibbsMeasure_map_iso (by omega : 1 ≤ k) hΓ hΓ hlam.1 hBL₀ hnorm_bl₀
        hnorm₀ hBL₀ hnorm_bl₀ hnorm₀ φ (fun _ _ _ _ ↦ rfl),
      fun l hBL hnorm_bl hti ↦ ?_⟩
    let l' := normalizeBoundaryLaw l
    have hBL' : IsBoundaryLaw Γ lam l' := isBoundaryLaw_normalizeBoundaryLaw hBL
    have hnorm_bl' : IsNormalisableBoundaryLaw Γ lam l' :=
      isNormalisableBoundaryLaw_normalizeBoundaryLaw hBL hnorm_bl
    have hnorm' : IsNormalizedBoundaryLaw Γ l' :=
      isNormalizedBoundaryLaw_normalizeBoundaryLaw (fun x y hxy ↦ hBL.1 x y hxy 0)
    have hti' : IsTranslationInvariantBoundaryLaw Γ l' :=
      isTranslationInvariantBoundaryLaw_normalizeBoundaryLaw hti
    have hsol := restrict_sol hBL' hnorm' hti'
    have huniq := (proposition1_existsUnique_tiSolution hk (fun j ↦ hlam.1 j.1) hsum_lam).unique
      hsol (proposition1_existsUnique_tiSolution hk (fun j ↦ hlam.1 j.1) hsum_lam).choose_spec.1
    have huniq0 := (proposition1_existsUnique_tiSolution hk (fun j ↦ hlam.1 j.1) hsum_lam).unique
      (restrict_sol hBL₀ hnorm₀ hti₀)
      (proposition1_existsUnique_tiSolution hk (fun j ↦ hlam.1 j.1) hsum_lam).choose_spec.1
    have h_norm_eq : ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, normalizeBoundaryLaw l x y i = l₀ x y i := by
      intro x y hxy i
      change l' x y i = l₀ x y i
      by_cases hi : i = 0
      · subst hi
        rw [hnorm' x y hxy, hnorm₀ x y hxy]
      · rw [hti' x y x₀ y₀ hxy hx₀y₀ i, hti₀ x y x₀ y₀ hxy hx₀y₀ i]
        exact congrFun (huniq.trans huniq0.symm) ⟨i, hi⟩
    refine ⟨h_norm_eq,
      boundaryLawGibbsMeasure_congr (by omega) hΓ hlam.1 hBL' hnorm_bl' hnorm'
        hBL₀ hnorm_bl₀ hnorm₀ h_norm_eq,
      fun hnorm ↦ ?_⟩
    have h_eq : ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, l x y i = l₀ x y i := by
      intro x y hxy i
      have h1 := h_norm_eq x y hxy i
      rwa [normalizeBoundaryLaw_def, hnorm x y hxy, div_one] at h1
    exact ⟨h_eq, boundaryLawGibbsMeasure_congr (by omega) hΓ hlam.1 hBL hnorm_bl hnorm
      hBL₀ hnorm_bl₀ hnorm₀ h_eq⟩
  · refine ⟨fun l ⟨hBL, hti⟩ ↦ ?_, fun z hz ↦ ?_⟩
    · exact hnot_sum (lemma1_summable_of_isTIBoundaryLawEq hk (fun j ↦ hlam.1 j.1)
        (restrict_sol (isBoundaryLaw_normalizeBoundaryLaw hBL)
          (isNormalizedBoundaryLaw_normalizeBoundaryLaw (fun x y hxy ↦ hBL.1 x y hxy 0))
          (isTranslationInvariantBoundaryLaw_normalizeBoundaryLaw hti))).2.1
    · exact hnot_sum (lemma1_summable_of_isTIBoundaryLawEq hk (fun j ↦ hlam.1 j.1) hz).2.1

/-- Group-translation invariance (`IsSubgroupInvariantMeasure ⊤`) of `tiGibbsMeasure` on
`CayleyGroup k` (`Definition 2`, `lines 574–575`). -/
theorem isSubgroupInvariantMeasure_top_tiGibbsMeasure {k : ℕ} (hk : 2 ≤ k) {lam : ℤ → ℝ}
    (hlam : IsNormalizedActivity lam) (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1)) :
    IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup k))
      (tiGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hsum_lam) :=
  isSubgroupInvariantMeasure_boundaryLawGibbsMeasure (by omega : 1 ≤ k) ⊤ hlam.1
    (isBoundaryLaw_tiBoundaryLaw (isCayleyTree_cayleyGroupGraph k) hlam hsum_lam)
    (remark3_isNormalisableBoundaryLaw_tiBoundaryLaw (cayleyGroupGraph k) k hlam.1 hsum_lam)
    (isNormalizedBoundaryLaw_tiBoundaryLaw (cayleyGroupGraph k) k lam (fun j ↦ hlam.1 j.1)
      hsum_lam)
    (fun _ _ _ _ _ _ ↦ rfl)

end Papers.arxiv_2205_02025
