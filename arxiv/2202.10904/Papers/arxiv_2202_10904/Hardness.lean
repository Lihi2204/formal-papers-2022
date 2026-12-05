module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Defs
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.MaxKCover.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation for $\mathrm{MEP}$ and $\Delta$-$\mathrm{NEBC}$ (`arXiv:2202.10904v1`)

Formalizes Section 2 (Theorems 1 and 2) of Asaf Levin, "The near exact bin covering problem":
unless $\mathrm{P} = \mathrm{NP}$ (`¬ Computability.PEqNP`), neither the Maximum Exact Partition
problem ($\mathrm{MEP}$, i.e., $\Delta = 0$) nor $\Delta$-$\mathrm{NEBC}$ with $\Delta > 0$
encoded in binary as part of the input admits a polynomial-time approximation algorithm with any
constant asymptotic approximation ratio $\rho$.

## Main declarations

- `MEPInstance`, `MEPInstance.IsValid`, `MEPInstance.sizes`, `encodeMEPInstance`: binary-encoded
  rational $\mathrm{MEP}$ instances and encodings under `Computability.encodeBinaryNatList`.
- `NEBCInstance`, `NEBCInstance.IsValid`, `NEBCInstance.deltaVal`, `NEBCInstance.sizes`,
  `encodeNEBCInstance`: binary-encoded rational $\Delta$-$\mathrm{NEBC}$ instances.
- `mepOpt`, `mepReward_le_mepOpt`, `exists_optimal_mep`, `mepOpt_le_nebcOpt`: optimal
  $\mathrm{MEP}$ value and monotonicity.
- `HasAsymptoticApproxRatioMEP`, `HasAsymptoticApproxRatioNEBC`,
  `hasAsymptoticApproxRatioMEP_of_additive_bound`,
  `hasAsymptoticApproxRatioNEBC_of_additive_bound`: asymptotic approximation ratio definitions and
  additive-constant sufficiency lemmas.
- `mepReduction`, `nebcReduction`, `mepReduction_isValid`, `nebcReduction_isValid`,
  `mepReduction_opt_ge_of_mem`, `mepReduction_opt_eq_zero_of_not_mem`,
  `nebcReduction_opt_eq_mepReduction_opt`, `computableInPolyTime_mepReduction`,
  `computableInPolyTime_nebcReduction`: polynomial-time gap-creating reductions from
  `Computability.posPartitionLanguage`.
- `not_exists_polyTime_asymptotic_approx_mep`, `not_exists_polyTime_asymptotic_approx_nebc`:
  asymptotic inapproximability of $\mathrm{MEP}$ and $\Delta$-$\mathrm{NEBC}$ under
  `¬ Computability.PEqNP`.
- `thm1_proof_l134_counterexample`, `mep_nebc_reduction_yes_witness_5522`,
  `mep_nebc_reduction_no_witness_433`: compiled-source proof erratum counterexample and concrete
  non-vacuity benchmarks.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 1 (asymptotic approximation ratio criterion), Section 2 (: Theorem 1
  for $\mathrm{MEP}$ and Theorem 2 for $\Delta$-$\mathrm{NEBC}$).

## Formalization Notes

- Section 2, proof of Theorem 1 (line 134): claims `a_{i, j} > 1/2 ↔ i = n + 1` for all `i, j`;
  refuted by `a = [5, 1]` (`B = 3`, `j = 1`, `a_{1, 1} = 5/9 > 1/2`) in
  `thm1_proof_l134_counterexample`. Theorem 1 remains true because the proof only requires
  `a_{n+1, j} > 1/2` and `∑_{j=1}^T ∑_{i=1}^n a_{i,j} < 1`.
-/

public section

namespace Papers.arxiv_2202_10904

open Computability

section InstancesAndOpt

/-- Binary-encoded rational instance of Maximum Exact Partition ($\mathrm{MEP}$), representing
item sizes `nums[j] / denom`. -/
@[ext]
structure MEPInstance where
  /-- Common positive denominator of item sizes. -/
  denom : ℕ
  /-- Numerators of the item sizes. -/
  nums : List ℕ
  deriving DecidableEq

/-- Validity predicate for `MEPInstance`: positive denominator and item sizes in `(0, 1]`. -/
def MEPInstance.IsValid (I : MEPInstance) : Prop :=
  0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom

/-- Definitional unfolding of `MEPInstance.IsValid`. -/
theorem MEPInstance.isValid_def (I : MEPInstance) :
    I.IsValid = (0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom) := by rfl

/-- Equivalence characterization of `MEPInstance.IsValid`. -/
@[simp]
theorem MEPInstance.isValid_iff {I : MEPInstance} :
    I.IsValid ↔ 0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom := Iff.rfl

/-- Real-valued item-size vector of `I : MEPInstance`. -/
noncomputable def MEPInstance.sizes (I : MEPInstance) : Fin I.nums.length → ℝ :=
  fun j ↦ ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ)

/-- Definitional unfolding of `MEPInstance.sizes`. -/
theorem MEPInstance.sizes_def (I : MEPInstance) :
    I.sizes = fun j ↦ ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ) := by rfl

/-- Pointwise evaluation of `MEPInstance.sizes`. -/
@[simp]
theorem MEPInstance.sizes_apply (I : MEPInstance) (j : Fin I.nums.length) :
    I.sizes j = ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ) := by rfl

/-- Every valid `MEPInstance` has item sizes in `(0, 1]`. -/
theorem MEPInstance.IsValid.isValidSizes {I : MEPInstance} (hI : I.IsValid) :
    IsValidSizes I.sizes := by
  rw [isValidSizes_iff]
  intro j
  obtain ⟨hden, hnums⟩ := hI
  have hj := hnums I.nums[j.1] (List.getElem_mem j.2)
  have hdenPos : (0 : ℝ) < I.denom := by exact_mod_cast hden
  rw [MEPInstance.sizes_apply]
  refine ⟨div_pos (by exact_mod_cast hj.1) hdenPos, ?_⟩
  rw [div_le_one hdenPos]
  exact_mod_cast hj.2

/-- Prefix-free binary encoding of `MEPInstance` via `encodeBinaryNatList`. -/
def encodeMEPInstance (I : MEPInstance) : List Bool :=
  encodeBinaryNatList (I.denom :: I.nums)

/-- Definitional unfolding of `encodeMEPInstance`. -/
theorem encodeMEPInstance_def (I : MEPInstance) :
    encodeMEPInstance I = encodeBinaryNatList (I.denom :: I.nums) := by rfl

/-- `encodeMEPInstance` is injective. -/
theorem encodeMEPInstance_injective : Function.Injective encodeMEPInstance := by
  intro I₁ I₂ h
  have hl := encodeBinaryNatList_injective h
  simp only [List.cons.injEq] at hl
  exact MEPInstance.ext hl.1 hl.2

/-- Binary-encoded rational instance of $\Delta$-$\mathrm{NEBC}$, where `Δ = deltaNum / deltaDen`
is given as part of the input and item sizes are `nums[j] / denom`. -/
@[ext]
structure NEBCInstance where
  /-- Numerator of the tolerance parameter `Δ`. -/
  deltaNum : ℕ
  /-- Denominator of the tolerance parameter `Δ`. -/
  deltaDen : ℕ
  /-- Common positive denominator of item sizes. -/
  denom : ℕ
  /-- Numerators of the item sizes. -/
  nums : List ℕ
  deriving DecidableEq

/-- Validity predicate for `NEBCInstance`: positive tolerance `Δ > 0` and item sizes in
`(0, 1]`. -/
def NEBCInstance.IsValid (I : NEBCInstance) : Prop :=
  0 < I.deltaNum ∧ 0 < I.deltaDen ∧ 0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom

/-- Definitional unfolding of `NEBCInstance.IsValid`. -/
theorem NEBCInstance.isValid_def (I : NEBCInstance) :
    I.IsValid =
      (0 < I.deltaNum ∧ 0 < I.deltaDen ∧ 0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom) := by
  rfl

/-- Equivalence characterization of `NEBCInstance.IsValid`. -/
@[simp]
theorem NEBCInstance.isValid_iff {I : NEBCInstance} :
    I.IsValid ↔
      0 < I.deltaNum ∧ 0 < I.deltaDen ∧ 0 < I.denom ∧ ∀ a ∈ I.nums, 0 < a ∧ a ≤ I.denom :=
  Iff.rfl

/-- Real-valued tolerance parameter `Δ = deltaNum / deltaDen` of `I : NEBCInstance`. -/
noncomputable def NEBCInstance.deltaVal (I : NEBCInstance) : ℝ :=
  (I.deltaNum : ℝ) / (I.deltaDen : ℝ)

/-- Definitional unfolding of `NEBCInstance.deltaVal`. -/
theorem NEBCInstance.deltaVal_def (I : NEBCInstance) :
    I.deltaVal = (I.deltaNum : ℝ) / (I.deltaDen : ℝ) := by rfl

/-- Real-valued item-size vector of `I : NEBCInstance`. -/
noncomputable def NEBCInstance.sizes (I : NEBCInstance) : Fin I.nums.length → ℝ :=
  fun j ↦ ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ)

/-- Definitional unfolding of `NEBCInstance.sizes`. -/
theorem NEBCInstance.sizes_def (I : NEBCInstance) :
    I.sizes = fun j ↦ ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ) := by rfl

/-- Pointwise evaluation of `NEBCInstance.sizes`. -/
@[simp]
theorem NEBCInstance.sizes_apply (I : NEBCInstance) (j : Fin I.nums.length) :
    I.sizes j = ((I.nums[j.1]'j.2 : ℕ) : ℝ) / (I.denom : ℝ) := by rfl

/-- Every valid `NEBCInstance` has strictly positive tolerance `I.deltaVal > 0`. -/
theorem NEBCInstance.IsValid.deltaVal_pos {I : NEBCInstance} (hI : I.IsValid) :
    0 < I.deltaVal := by
  rw [NEBCInstance.deltaVal_def]
  exact div_pos (by exact_mod_cast hI.1) (by exact_mod_cast hI.2.1)

/-- Every valid `NEBCInstance` has item sizes in `(0, 1]`. -/
theorem NEBCInstance.IsValid.isValidSizes {I : NEBCInstance} (hI : I.IsValid) :
    IsValidSizes I.sizes := by
  rw [isValidSizes_iff]
  intro j
  obtain ⟨_, _, hden, hnums⟩ := hI
  have hj := hnums I.nums[j.1] (List.getElem_mem j.2)
  have hdenPos : (0 : ℝ) < I.denom := by exact_mod_cast hden
  rw [NEBCInstance.sizes_apply]
  refine ⟨div_pos (by exact_mod_cast hj.1) hdenPos, ?_⟩
  rw [div_le_one hdenPos]
  exact_mod_cast hj.2

/-- Prefix-free binary encoding of `NEBCInstance` via `encodeBinaryNatList`. -/
def encodeNEBCInstance (I : NEBCInstance) : List Bool :=
  encodeBinaryNatList ([I.deltaNum, I.deltaDen, I.denom] ++ I.nums)

/-- Definitional unfolding of `encodeNEBCInstance`. -/
theorem encodeNEBCInstance_def (I : NEBCInstance) :
    encodeNEBCInstance I = encodeBinaryNatList ([I.deltaNum, I.deltaDen, I.denom] ++ I.nums) :=
  by rfl

/-- `encodeNEBCInstance` is injective. -/
theorem encodeNEBCInstance_injective : Function.Injective encodeNEBCInstance := by
  intro I₁ I₂ h
  have hl := encodeBinaryNatList_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
  exact NEBCInstance.ext hl.1 hl.2.1 hl.2.2.1 hl.2.2.2

/-- Optimal $\mathrm{MEP}$ value on item sizes `s`: maximum number of exact bins of total size
`1`. -/
noncomputable def mepOpt {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  Finset.univ.sup (mepReward s)

/-- Definitional unfolding of `mepOpt`. -/
theorem mepOpt_def {n : ℕ} (s : Fin n → ℝ) :
    mepOpt s = Finset.univ.sup (mepReward s) := by rfl

/-- Every partition's $\mathrm{MEP}$ reward is bounded above by `mepOpt s`. -/
theorem mepReward_le_mepOpt {n : ℕ} (s : Fin n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    mepReward s P ≤ mepOpt s :=
  Finset.le_sup (Finset.mem_univ P)

/-- Existence of a partition achieving `mepOpt s`. -/
theorem exists_optimal_mep {n : ℕ} (s : Fin n → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), mepReward s P = mepOpt s := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset
    (Finpartition (Finset.univ : Finset (Fin n)))) Finset.univ_nonempty (mepReward s)
  exact ⟨P, hP.symm⟩

/-- Upper bound `mepOpt s ≤ n`. -/
theorem mepOpt_le {n : ℕ} (s : Fin n → ℝ) : mepOpt s ≤ n := by
  rw [mepOpt_def]
  refine Finset.sup_le fun P _ ↦ ?_
  rw [mepReward_def]
  exact partitionReward_le (IsExactBin s) P

/-- Every exact bin is near-exact covered when `0 < Δ`, so `mepOpt s ≤ nebcOpt Δ s`. -/
theorem mepOpt_le_nebcOpt {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (s : Fin n → ℝ) :
    mepOpt s ≤ nebcOpt Δ s := by
  rw [mepOpt_def]
  refine Finset.sup_le fun P _ ↦ ?_
  rw [mepReward_def]
  refine (partitionReward_mono (p₂ := IsNearExactBin Δ s) P fun B _ hB ↦ ?_).trans ?_
  · rw [isExactBin_iff] at hB
    rw [isNearExactBin_iff, hB]
    exact ⟨le_rfl, by linarith⟩
  · rw [← nebcReward_def]
    exact nebcReward_le_nebcOpt Δ s P

end InstancesAndOpt

section AsymptoticApproxRatio

private lemma hasAsymptoticApproxRatio_of_additive {ι : Type*} (valid : ι → Prop)
    (opt alg : ι → ℕ) (ρ : ℝ)
    (hC : ∃ C : ℝ, ∀ x : ι, valid x → (opt x : ℝ) ≤ ρ * (alg x : ℝ) + C) :
    ∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ x : ι, valid x → T ≤ opt x →
      (opt x : ℝ) ≤ (ρ + ε) * (alg x : ℝ) := by
  obtain ⟨C, hC⟩ := hC
  let C' : ℝ := max C 0
  have hC' : ∀ x : ι, valid x → (opt x : ℝ) ≤ ρ * (alg x : ℝ) + C' :=
    fun x hx ↦ (hC x hx).trans (add_le_add_right (le_max_left C 0) _)
  intro ε hε
  by_cases hρpos : 0 < ρ
  · refine ⟨max 1 (Nat.ceil (C' + C' * ρ / ε)),
      Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun x hx hT ↦ ?_⟩
    have hopt := hC' x hx
    have h1 : C' + C' * ρ / ε ≤ (opt x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
    have h3 : C' * ρ / ε ≤ ρ * (alg x : ℝ) := by linarith
    have h4 : ρ * C' ≤ ρ * (ε * (alg x : ℝ)) := by
      have hdiv := (div_le_iff₀ hε).mp h3; linarith
    have h5 : C' ≤ ε * (alg x : ℝ) := le_of_mul_le_mul_left h4 hρpos
    linarith
  · refine ⟨max 1 (Nat.ceil C' + 1), Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      fun x hx hT ↦ ?_⟩
    have hopt := hC' x hx
    have hmul : ρ * (alg x : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hρpos) (Nat.cast_nonneg _)
    have h1 : (Nat.ceil C' + 1 : ℝ) ≤ (opt x : ℝ) := by exact_mod_cast (le_max_right _ _).trans hT
    have h2 : C' ≤ (Nat.ceil C' : ℝ) := Nat.le_ceil C'
    linarith

/-- Asymptotic approximation ratio criterion for $\mathrm{MEP}$:
`limsup_{opt(I) → ∞} opt(I) / alg(I) ≤ ρ`, expressed multiplicatively as
`∀ ε > 0, ∃ T > 0, ∀ valid I, T ≤ opt(I) → opt(I) ≤ (ρ + ε) * alg(I)`. -/
def HasAsymptoticApproxRatioMEP (alg : MEPInstance → ℕ) (ρ : ℝ) : Prop :=
  ∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : MEPInstance, I.IsValid → T ≤ mepOpt I.sizes →
    (mepOpt I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ)

/-- Definitional unfolding of `HasAsymptoticApproxRatioMEP`. -/
theorem hasAsymptoticApproxRatioMEP_def (alg : MEPInstance → ℕ) (ρ : ℝ) :
    HasAsymptoticApproxRatioMEP alg ρ =
      (∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : MEPInstance, I.IsValid → T ≤ mepOpt I.sizes →
        (mepOpt I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ)) := by rfl

/-- Equivalence characterization of `HasAsymptoticApproxRatioMEP`. -/
@[simp]
theorem hasAsymptoticApproxRatioMEP_iff {alg : MEPInstance → ℕ} {ρ : ℝ} :
    HasAsymptoticApproxRatioMEP alg ρ ↔
      ∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : MEPInstance, I.IsValid → T ≤ mepOpt I.sizes →
        (mepOpt I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ) := Iff.rfl

/-- An additive-constant bound `mepOpt I.sizes ≤ ρ * alg I + C` implies asymptotic approximation
ratio `ρ` for $\mathrm{MEP}$. -/
theorem hasAsymptoticApproxRatioMEP_of_additive_bound {alg : MEPInstance → ℕ} {ρ : ℝ}
    (hC : ∃ C : ℝ, ∀ I : MEPInstance, I.IsValid →
      (mepOpt I.sizes : ℝ) ≤ ρ * (alg I : ℝ) + C) :
    HasAsymptoticApproxRatioMEP alg ρ :=
  hasAsymptoticApproxRatio_of_additive MEPInstance.IsValid (fun I ↦ mepOpt I.sizes) alg ρ hC

/-- Asymptotic approximation ratio criterion for $\Delta$-$\mathrm{NEBC}$ (where `Δ` is encoded
in the input instance `I : NEBCInstance`). -/
def HasAsymptoticApproxRatioNEBC (alg : NEBCInstance → ℕ) (ρ : ℝ) : Prop :=
  ∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : NEBCInstance, I.IsValid →
    T ≤ nebcOpt I.deltaVal I.sizes → (nebcOpt I.deltaVal I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ)

/-- Definitional unfolding of `HasAsymptoticApproxRatioNEBC`. -/
theorem hasAsymptoticApproxRatioNEBC_def (alg : NEBCInstance → ℕ) (ρ : ℝ) :
    HasAsymptoticApproxRatioNEBC alg ρ =
      (∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : NEBCInstance, I.IsValid →
        T ≤ nebcOpt I.deltaVal I.sizes →
        (nebcOpt I.deltaVal I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ)) := by rfl

/-- Equivalence characterization of `HasAsymptoticApproxRatioNEBC`. -/
@[simp]
theorem hasAsymptoticApproxRatioNEBC_iff {alg : NEBCInstance → ℕ} {ρ : ℝ} :
    HasAsymptoticApproxRatioNEBC alg ρ ↔
      ∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ I : NEBCInstance, I.IsValid →
        T ≤ nebcOpt I.deltaVal I.sizes →
        (nebcOpt I.deltaVal I.sizes : ℝ) ≤ (ρ + ε) * (alg I : ℝ) := Iff.rfl

/-- An additive-constant bound `nebcOpt I.deltaVal I.sizes ≤ ρ * alg I + C` implies asymptotic
approximation ratio `ρ` for $\Delta$-$\mathrm{NEBC}$. -/
theorem hasAsymptoticApproxRatioNEBC_of_additive_bound {alg : NEBCInstance → ℕ} {ρ : ℝ}
    (hC : ∃ C : ℝ, ∀ I : NEBCInstance, I.IsValid →
      (nebcOpt I.deltaVal I.sizes : ℝ) ≤ ρ * (alg I : ℝ) + C) :
    HasAsymptoticApproxRatioNEBC alg ρ :=
  hasAsymptoticApproxRatio_of_additive NEBCInstance.IsValid
    (fun I ↦ nebcOpt I.deltaVal I.sizes) alg ρ hC

end AsymptoticApproxRatio

section ReductionFromPartition

/-- Precondition on `ds : List ℕ` for the gap reduction from `posPartitionLanguage`: at least two
elements, all positive, with even sum. -/
def partitionValidInput (ds : List ℕ) : Prop :=
  2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0

/-- Definitional unfolding of `partitionValidInput`. -/
theorem partitionValidInput_def (ds : List ℕ) :
    partitionValidInput ds = (2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0) := by rfl

/-- Equivalence characterization of `partitionValidInput`. -/
@[simp]
theorem partitionValidInput_iff {ds : List ℕ} :
    partitionValidInput ds ↔ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 := Iff.rfl

/-- Numerators of the `ds.length + 1` items in generation `j` (0-indexed, `0 ≤ j < T`) with
half-sum `B = ds.sum / 2`, scaled by common denominator `(3 * B) ^ T`. -/
def mepGenItems (B T : ℕ) (ds : List ℕ) (j : ℕ) : List ℕ :=
  ds.map (fun a ↦ a * (3 * B) ^ (T - 1 - j)) ++ [(3 * B) ^ T - B * (3 * B) ^ (T - 1 - j)]

/-- Definitional unfolding of `mepGenItems`. -/
theorem mepGenItems_def (B T : ℕ) (ds : List ℕ) (j : ℕ) :
    mepGenItems B T ds j =
      ds.map (fun a ↦ a * (3 * B) ^ (T - 1 - j)) ++
        [(3 * B) ^ T - B * (3 * B) ^ (T - 1 - j)] := by rfl

/-- Length of `mepGenItems B T ds j` is `ds.length + 1`. -/
@[simp]
theorem length_mepGenItems (B T : ℕ) (ds : List ℕ) (j : ℕ) :
    (mepGenItems B T ds j).length = ds.length + 1 := by
  simp [mepGenItems_def]

/-- Gap-creating reduction from `posPartitionLanguage` to $\mathrm{MEP}$ parameterized by `T : ℕ`:
valid even-sum positive lists map to `T` generations of `ds.length + 1` items; invalid inputs map
to a single-item valid instance of size `1 / 2` with `mepOpt = 0`. -/
def mepReduction (T : ℕ) (ds : List ℕ) : MEPInstance :=
  if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
    let B := ds.sum / 2
    { denom := (3 * B) ^ T, nums := (List.range T).flatMap (mepGenItems B T ds) }
  else
    { denom := 2, nums := [1] }

/-- Definitional unfolding of `mepReduction`. -/
theorem mepReduction_def (T : ℕ) (ds : List ℕ) :
    mepReduction T ds =
      if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
        let B := ds.sum / 2
        { denom := (3 * B) ^ T, nums := (List.range T).flatMap (mepGenItems B T ds) }
      else
        { denom := 2, nums := [1] } := by rfl

/-- Gap-creating reduction from `posPartitionLanguage` to $\Delta$-$\mathrm{NEBC}$ parameterized by
`T : ℕ`, setting `Δ = 1 / (3 * B) ^ (T + 1)` on valid inputs and reusing `mepReduction T ds` for
item sizes. -/
def nebcReduction (T : ℕ) (ds : List ℕ) : NEBCInstance :=
  let M := mepReduction T ds
  { deltaNum := 1
    deltaDen := if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
      (3 * (ds.sum / 2)) ^ (T + 1) else 2
    denom := M.denom
    nums := M.nums }

/-- Definitional unfolding of `nebcReduction`. -/
theorem nebcReduction_def (T : ℕ) (ds : List ℕ) :
    nebcReduction T ds =
      let M := mepReduction T ds
      { deltaNum := 1
        deltaDen := if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
          (3 * (ds.sum / 2)) ^ (T + 1) else 2
        denom := M.denom
        nums := M.nums } := by rfl

private lemma list_length_le_sum (ds : List ℕ) (hpos : ∀ d ∈ ds, 1 ≤ d) :
    ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : 1 ≤ d := hpos d (by simp)
    have htail : ds.length ≤ ds.sum := ih fun a ha ↦ hpos a (by simp [ha])
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma mem_le_list_sum {a : ℕ} {ds : List ℕ} (ha : a ∈ ds) : a ≤ ds.sum := by
  induction ds with
  | nil => simp at ha
  | cons d ds ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · have := ih ha; simp only [List.sum_cons]; omega

private lemma half_sum_pos {ds : List ℕ} (hlen : 2 ≤ ds.length) (hpos : ∀ d ∈ ds, 1 ≤ d) :
    1 ≤ ds.sum / 2 := by
  have hs := list_length_le_sum ds hpos; omega

private lemma three_b_mul_pow_le_pow {B T j : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T) :
    3 * B * (3 * B) ^ (T - 1 - j) ≤ (3 * B) ^ T := by
  have hpowle : (3 * B) ^ (T - 1 - j) ≤ (3 * B) ^ (T - 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hpowT : (3 * B) ^ T = (3 * B) * (3 * B) ^ (T - 1) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
  exact (Nat.mul_le_mul_left (3 * B) hpowle).trans_eq hpowT.symm

private lemma b_mul_pow_lt_pow {B T j : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T) :
    B * (3 * B) ^ (T - 1 - j) < (3 * B) ^ T :=
  (Nat.mul_lt_mul_of_pos_right (by omega : B < 3 * B) (Nat.pow_pos (by omega))).trans_le
    (three_b_mul_pow_le_pow hB hT)

/-- Every instance produced by `mepReduction` is valid (`denom > 0` and sizes in `(0, 1]`). -/
theorem mepReduction_isValid (T : ℕ) (ds : List ℕ) : (mepReduction T ds).IsValid := by
  rw [mepReduction_def]
  split_ifs with hcond
  · rcases hcond with ⟨hT, hlen, hpos, heven⟩
    set B := ds.sum / 2
    have hB : 1 ≤ B := half_sum_pos hlen hpos
    have hsum : ds.sum = 2 * B := by omega
    refine ⟨Nat.pow_pos (by omega), fun a ha ↦ ?_⟩
    rw [List.mem_flatMap] at ha
    obtain ⟨j, _, ha'⟩ := ha
    rw [mepGenItems_def, List.mem_append, List.mem_map, List.mem_singleton] at ha'
    rcases ha' with ⟨d, hd, rfl⟩ | rfl
    · have hdle : d ≤ 2 * B := hsum ▸ mem_le_list_sum hd
      refine ⟨Nat.mul_pos (hpos d hd) (Nat.pow_pos (by omega)), ?_⟩
      exact (Nat.mul_le_mul_right _ hdle).trans
        ((Nat.mul_le_mul_right _ (by omega : 2 * B ≤ 3 * B)).trans (three_b_mul_pow_le_pow hB hT))
    · exact ⟨Nat.sub_pos_of_lt (b_mul_pow_lt_pow hB hT), Nat.sub_le _ _⟩
  · refine ⟨by decide, fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha; subst ha; decide

/-- Every instance produced by `nebcReduction` is valid (`Δ > 0` and sizes in `(0, 1]`). -/
theorem nebcReduction_isValid (T : ℕ) (ds : List ℕ) : (nebcReduction T ds).IsValid := by
  have hm := mepReduction_isValid T ds
  rw [MEPInstance.isValid_iff] at hm
  rw [nebcReduction_def, NEBCInstance.isValid_iff]
  refine ⟨Nat.zero_lt_one, ?_, hm.1, hm.2⟩
  dsimp only
  split_ifs with hcond
  · exact Nat.pow_pos (by have := half_sum_pos hcond.2.1 hcond.2.2.1; omega)
  · exact Nat.zero_lt_succ 1

private lemma length_flatMap_range_of_const_len (f : ℕ → List ℕ) (m : ℕ)
    (hlen : ∀ j, (f j).length = m) (t : ℕ) :
    ((List.range t).flatMap f).length = t * m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hlen, Nat.succ_mul]

private lemma getD_flatMap_range_of_const_len (f : ℕ → List ℕ) (m : ℕ)
    (hlen : ∀ j, (f j).length = m) (t k : ℕ) (hk : k < t * m) :
    ((List.range t).flatMap f).getD k 0 = (f (k / m)).getD (k % m) 0 := by
  induction t with
  | zero => simp at hk
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlenL : ((List.range t).flatMap f).length = t * m :=
      length_flatMap_range_of_const_len f m hlen t
    by_cases hlt : k < t * m
    · have h1 : (((List.range t).flatMap f) ++ f t).getD k 0 =
          ((List.range t).flatMap f).getD k 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlt.trans_eq hlenL.symm)]
      rw [h1, ih hlt]
    · have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hk
        · exact h
      have hsub : k - t * m < m := by
        have hlt' : k < t * m + m := by simpa [Nat.succ_mul] using hk
        omega
      have hk_eq : k = (k - t * m) + m * t := by rw [mul_comm m t]; omega
      have hdiv : k / m = t := by
        conv_lhs => rw [hk_eq]
        rw [Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt hsub, zero_add]
      have hmod : k % m = k - t * m := by
        conv_lhs => rw [hk_eq]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
      have h2 : (((List.range t).flatMap f) ++ f t).getD k 0 = (f t).getD (k - t * m) 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlenL.le.trans (le_of_not_gt hlt)), hlenL]
      rw [h2, hdiv, hmod]

private lemma getD_mepGenItems (B T : ℕ) (ds : List ℕ) (j i : ℕ) (hi : i < ds.length + 1) :
    (mepGenItems B T ds j).getD i 0 =
      if i < ds.length then ds.getD i 0 * (3 * B) ^ (T - 1 - j)
      else (3 * B) ^ T - B * (3 * B) ^ (T - 1 - j) := by
  rw [mepGenItems_def]
  have hlen : (ds.map (fun a ↦ a * (3 * B) ^ (T - 1 - j))).length = ds.length := List.length_map _
  split_ifs with hid
  · have h1 : (ds.map (fun a ↦ a * (3 * B) ^ (T - 1 - j)) ++
        [(3 * B) ^ T - B * (3 * B) ^ (T - 1 - j)]).getD i 0 =
        (ds.map (fun a ↦ a * (3 * B) ^ (T - 1 - j))).getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hid.trans_eq hlen.symm)]
    rw [h1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hid]
  · have hieq : i = ds.length := by omega
    subst hieq; simp [List.getD_eq_getElem?_getD, hlen]

private def divModEquiv (T m : ℕ) (hm : 0 < m) : Fin (T * m) ≃ Fin T × Fin m where
  toFun k := (⟨k.1 / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (mul_comm T m))⟩,
    ⟨k.1 % m, Nat.mod_lt _ hm⟩)
  invFun p := ⟨p.1.1 * m + p.2.1, by
    calc p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * m := by ring
      _ ≤ T * m := Nat.mul_le_mul_right m p.1.2⟩
  left_inv k := by ext; dsimp only; rw [mul_comm, Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]

private def mepItemNum (B T : ℕ) (ds : List ℕ) (j : Fin T) (i : Fin (ds.length + 1)) : ℕ :=
  if i.1 < ds.length then ds.getD i.1 0 * (3 * B) ^ (T - 1 - j.1)
  else (3 * B) ^ T - B * (3 * B) ^ (T - 1 - j.1)

private lemma mepReduction_item_eq {T : ℕ} {ds : List ℕ}
    (hcond : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0) :
    let B := ds.sum / 2
    let I := mepReduction T ds
    I.denom = (3 * B) ^ T ∧
    I.nums = (List.range T).flatMap (mepGenItems B T ds) ∧
    I.nums.length = T * (ds.length + 1) := by
  have hI : mepReduction T ds =
      { denom := (3 * (ds.sum / 2)) ^ T
        nums := (List.range T).flatMap (mepGenItems (ds.sum / 2) T ds) } := by
    rw [mepReduction_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  refine ⟨congrArg MEPInstance.denom hI, congrArg MEPInstance.nums hI, ?_⟩
  rw [congrArg MEPInstance.nums hI,
    length_flatMap_range_of_const_len _ _ (length_mepGenItems (ds.sum / 2) T ds) T]

private lemma mepReduction_getD_eq {T : ℕ} {ds : List ℕ}
    (hcond : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)
    (hlen_nums : (mepReduction T ds).nums.length = T * (ds.length + 1))
    (k : Fin (mepReduction T ds).nums.length) :
    let e := (Fin.castOrderIso hlen_nums).toEquiv.trans
      (divModEquiv T (ds.length + 1) (Nat.succ_pos _))
    (mepReduction T ds).nums.getD k.1 0 = mepItemNum (ds.sum / 2) T ds (e k).1 (e k).2 := by
  have hspec := mepReduction_item_eq hcond
  have hk_lt : k.1 < T * (ds.length + 1) := hlen_nums ▸ k.2
  have hnums : (mepReduction T ds).nums.getD k.1 0 =
      ((List.range T).flatMap (mepGenItems (ds.sum / 2) T ds)).getD k.1 0 :=
    congrArg (fun l ↦ l.getD k.1 0) hspec.2.1
  dsimp only
  rw [hnums, getD_flatMap_range_of_const_len _ _ (length_mepGenItems _ T ds) T k.1 hk_lt,
    getD_mepGenItems _ _ _ _ _ (Nat.mod_lt _ (Nat.succ_pos _))]
  rfl

private lemma sum_fin_eq_list_sum (ds : List ℕ) :
    ∑ i : Fin ds.length, ds.getD i.1 0 = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons, Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]

private lemma maskedSum_eq_sum_fin_getD (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) (side : Bool) :
    maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.1 false = side then ds.getD i.1 0 else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [maskedSum_cons, List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ih bs (by simpa using hlen)]

private lemma sum_filter_lt_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n), f i =
      ∑ i : Fin n, f i.castSucc := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]; simp [Fin.last]

private lemma sum_prod_castSucc_le {T n : ℕ} (f : Fin T → Fin (n + 1) → ℕ)
    {S : Finset (Fin T × Fin (n + 1))} {J : Finset (Fin T)}
    (hsub : S ⊆ J ×ˢ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n)) :
    ∑ p ∈ S, f p.1 p.2 ≤ ∑ j ∈ J, ∑ i : Fin n, f j i.castSucc := by
  refine (Finset.sum_le_sum_of_subset hsub).trans_eq ?_
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun j _ ↦ sum_filter_lt_castSucc (f j)

private lemma pow_sub_one_mul_sum_range (q m : ℕ) (hq : 1 ≤ q) :
    (q - 1) * ∑ r ∈ Finset.range m, q ^ r + 1 = q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((q - 1) * q ^ m) 1, ← add_assoc, ih]
    have hpow : q ^ m ≤ q * q ^ m := Nat.le_mul_of_pos_left (q ^ m) hq
    rw [Nat.sub_mul, one_mul, pow_succ', Nat.add_sub_of_le hpow]

private lemma two_mul_B_sum_range_lt {B m : ℕ} (hB : 1 ≤ B) :
    2 * B * ∑ r ∈ Finset.range m, (3 * B) ^ r < (3 * B) ^ m := by
  have hq : 1 ≤ 3 * B := by omega
  have h1 := Nat.mul_le_mul_right (∑ r ∈ Finset.range m, (3 * B) ^ r) (by omega : 2 * B ≤ 3 * B - 1)
  have h2 := pow_sub_one_mul_sum_range (3 * B) m hq
  omega

private lemma isExactBin_mep_iff {I : MEPInstance} (hden : 0 < I.denom)
    (S : Finset (Fin I.nums.length)) :
    IsExactBin I.sizes S ↔ ∑ k ∈ S, I.nums.getD k.1 0 = I.denom := by
  rw [isExactBin_iff, binSize_def]
  have hsum : (∑ k ∈ S, I.sizes k) =
      ((∑ k ∈ S, I.nums.getD k.1 0 : ℕ) : ℝ) / (I.denom : ℝ) := by
    have hcongr : ∑ k ∈ S, I.sizes k = ∑ k ∈ S, (I.nums.getD k.1 0 : ℝ) / (I.denom : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MEPInstance.sizes_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]
      rfl
    rw [hcongr, ← Finset.sum_div, Nat.cast_sum]
  rw [hsum, div_eq_one_iff_eq (by exact_mod_cast hden.ne')]
  exact Nat.cast_inj

private lemma fallback_singleton_binSize {s : Fin 1 → ℝ} (hs0 : s ⟨0, by decide⟩ = 1 / 2)
    (P : Finpartition (Finset.univ : Finset (Fin 1))) {B : Finset (Fin 1)} (hB : B ∈ P.parts) :
    binSize s B = 1 / 2 := by
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB)
  have hBeq : B = {k} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun x _ ↦ Subsingleton.elim x k⟩
  rw [hBeq, binSize_singleton, Subsingleton.elim k ⟨0, by decide⟩, hs0]

private lemma fallback_mepOpt_eq_zero :
    mepOpt ({ denom := 2, nums := [1] } : MEPInstance).sizes = 0 := by
  classical
  rw [mepOpt_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun P _ ↦ ?_)
  rw [mepReward_def, partitionReward_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro B hB hex
  have hsz := fallback_singleton_binSize (s := ({ denom := 2, nums := [1] } : MEPInstance).sizes)
    (by simp [MEPInstance.sizes_apply]) P hB
  rw [isExactBin_iff, hsz] at hex
  norm_num at hex

/-- YES-direction of the reduction: if `1 ≤ T` and `ds ∈ posPartitionLanguage`, then
`T ≤ mepOpt (mepReduction T ds).sizes`. -/
theorem mepReduction_opt_ge_of_mem {T : ℕ} (hT : 1 ≤ T) {ds : List ℕ}
    (hmem : ds ∈ posPartitionLanguage) :
    T ≤ mepOpt (mepReduction T ds).sizes := by
  classical
  rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff] at hmem
  rcases hmem with ⟨hlen, hpos, mask, hmlen, heq⟩
  have htot := maskedSum_true_add_false ds mask hmlen
  have heven : ds.sum % 2 = 0 := by omega
  set B := ds.sum / 2
  have hB : 1 ≤ B := half_sum_pos hlen hpos
  have hBmask : maskedSum ds mask true = B := by omega
  have hcond : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 :=
    ⟨hT, hlen, hpos, heven⟩
  obtain ⟨hI_denom, _, hlen_nums⟩ := mepReduction_item_eq hcond
  set I := mepReduction T ds
  let e : Fin I.nums.length ≃ Fin T × Fin (ds.length + 1) :=
    (Fin.castOrderIso hlen_nums).toEquiv.trans (divModEquiv T (ds.length + 1) (Nat.succ_pos _))
  have hitem : ∀ k : Fin I.nums.length, I.nums.getD k.1 0 = mepItemNum B T ds (e k).1 (e k).2 :=
    fun k ↦ mepReduction_getD_eq hcond hlen_nums k
  let c : Fin I.nums.length → Fin T ⊕ (Fin T × Fin (ds.length + 1)) := fun k ↦
    let p := e k
    if p.2.1 < ds.length then
      if mask.getD p.2.1 false then Sum.inl p.1 else Sum.inr p
    else Sum.inl p.1
  let P := partitionOfColoring c
  let binOf : Fin T → Finset (Fin I.nums.length) := fun j ↦
    Finset.univ.filter (fun k ↦ c k = Sum.inl j)
  refine le_trans ?_ (mepReward_le_mepOpt I.sizes P)
  rw [mepReward_def, partitionReward_def]
  have hcardT : (Finset.univ : Finset (Fin T)).card = T := Fintype.card_fin T
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn binOf ?_ ?_
  · intro j _
    rw [Finset.mem_coe, Finset.mem_filter]
    let last : Fin (ds.length + 1) := ⟨ds.length, Nat.lt_succ_self _⟩
    let kLast : Fin I.nums.length := e.symm (j, last)
    have hkLast : kLast ∈ binOf j := by
      simp only [binOf, Finset.mem_filter, Finset.mem_univ, true_and, c, kLast,
        Equiv.apply_symm_apply, last, lt_self_iff_false, ↓reduceIte]
    refine ⟨filter_fiber_mem_partitionOfColoring c (Sum.inl j) ⟨kLast, hkLast⟩, ?_⟩
    rw [isExactBin_mep_iff (hI_denom ▸ Nat.pow_pos (by omega)), hI_denom]
    have hsum_e : ∑ k ∈ binOf j, I.nums.getD k.1 0 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin T × Fin (ds.length + 1) ↦
          p.1 = j ∧ (p.2.1 < ds.length → mask.getD p.2.1 false = true)),
          mepItemNum B T ds p.1 p.2 := by
      refine Finset.sum_nbij' (fun k ↦ e k) (fun p ↦ e.symm p) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [binOf, Finset.mem_filter, Finset.mem_univ, true_and, c] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : (e k).2.1 < ds.length
        · by_cases hb : mask.getD (e k).2.1 false = true
          · simp only [hlt, hb, ↓reduceIte, Sum.inl.injEq] at hk; exact ⟨hk, fun _ ↦ hb⟩
          · simp only [hlt, hb, ↓reduceIte] at hk; cases hk
        · simp only [hlt, ↓reduceIte, Sum.inl.injEq] at hk
          exact ⟨hk, fun h ↦ absurd h hlt⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [binOf, Finset.mem_filter, Finset.mem_univ, true_and, c, Equiv.apply_symm_apply]
        split_ifs with hlt hb
        · rw [hp.1]
        · exact absurd (hp.2 hlt) hb
        · rw [hp.1]
      · intro k _; exact e.symm_apply_apply k
      · intro p _; exact e.apply_symm_apply p
      · intro k _; exact hitem k
    rw [hsum_e]
    let filtI : Finset (Fin (ds.length + 1)) :=
      Finset.univ.filter (fun i ↦ i.1 < ds.length → mask.getD i.1 false = true)
    have hprod : Finset.univ.filter (fun p : Fin T × Fin (ds.length + 1) ↦
        p.1 = j ∧ (p.2.1 < ds.length → mask.getD p.2.1 false = true)) = {j} ×ˢ filtI := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, filtI]
    rw [hprod, Finset.sum_product, Finset.sum_singleton]
    dsimp only [filtI]
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    have hfirst : (∑ i : Fin ds.length,
        if (i.castSucc.1 < ds.length → mask.getD i.castSucc.1 false = true) then
          mepItemNum B T ds j i.castSucc else 0) = B * (3 * B) ^ (T - 1 - j.1) := by
      have hcongr : (∑ i : Fin ds.length,
          if (i.castSucc.1 < ds.length → mask.getD i.castSucc.1 false = true) then
            mepItemNum B T ds j i.castSucc else 0) =
          ∑ i : Fin ds.length,
            (if mask.getD i.1 false = true then ds.getD i.1 0 else 0) *
              (3 * B) ^ (T - 1 - j.1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_castSucc, i.2, forall_true_left, mepItemNum, ↓reduceIte]
        split_ifs <;> simp
      rw [hcongr, ← Finset.sum_mul, ← maskedSum_eq_sum_fin_getD ds mask hmlen true, hBmask]
    have hlast : (if ((Fin.last ds.length).1 < ds.length →
          mask.getD (Fin.last ds.length).1 false = true) then
        mepItemNum B T ds j (Fin.last ds.length) else 0) =
        (3 * B) ^ T - B * (3 * B) ^ (T - 1 - j.1) := by simp [mepItemNum]
    rw [hfirst, hlast]
    exact Nat.add_sub_of_le (b_mul_pow_lt_pow hB hT).le
  · intro j₁ _ j₂ _ heq'
    let last : Fin (ds.length + 1) := ⟨ds.length, Nat.lt_succ_self _⟩
    let k₁ : Fin I.nums.length := e.symm (j₁, last)
    have hk₁ : k₁ ∈ binOf j₁ := by
      simp only [binOf, Finset.mem_filter, Finset.mem_univ, true_and, c, k₁,
        Equiv.apply_symm_apply, last, lt_self_iff_false, ↓reduceIte]
    have hk₂ : k₁ ∈ binOf j₂ := heq' ▸ hk₁
    simp only [binOf, Finset.mem_filter, Finset.mem_univ, true_and, c, k₁,
      Equiv.apply_symm_apply, last, lt_self_iff_false, ↓reduceIte, Sum.inl.injEq] at hk₂
    exact hk₂

/-- NO-direction of the reduction: for every `T` and every `ds ∉ posPartitionLanguage` (valid
even-sum or invalid), `mepOpt (mepReduction T ds).sizes = 0`. -/
theorem mepReduction_opt_eq_zero_of_not_mem (T : ℕ) {ds : List ℕ}
    (hnot : ds ∉ posPartitionLanguage) :
    mepOpt (mepReduction T ds).sizes = 0 := by
  classical
  by_cases hcond : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · rcases hcond with ⟨hT, hlen, hpos, heven⟩
    set B := ds.sum / 2
    have hB : 1 ≤ B := half_sum_pos hlen hpos
    have hsum : ds.sum = 2 * B := by omega
    have hcondFull : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 :=
      ⟨hT, hlen, hpos, heven⟩
    obtain ⟨hI_denom, _, hlen_nums⟩ := mepReduction_item_eq hcondFull
    set I := mepReduction T ds
    let e : Fin I.nums.length ≃ Fin T × Fin (ds.length + 1) :=
      (Fin.castOrderIso hlen_nums).toEquiv.trans (divModEquiv T (ds.length + 1) (Nat.succ_pos _))
    have hitem : ∀ k : Fin I.nums.length, I.nums.getD k.1 0 = mepItemNum B T ds (e k).1 (e k).2 :=
      fun k ↦ mepReduction_getD_eq hcondFull hlen_nums k
    rw [mepOpt_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun P _ ↦ ?_)
    rw [mepReward_def, partitionReward_def, Nat.le_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro bin _ hex
    rw [isExactBin_mep_iff (hI_denom ▸ Nat.pow_pos (by omega)), hI_denom] at hex
    let S' : Finset (Fin T × Fin (ds.length + 1)) := bin.image e
    have hS'_sum : ∑ p ∈ S', mepItemNum B T ds p.1 p.2 = (3 * B) ^ T := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ e.injective h)]
      exact (Finset.sum_congr rfl fun k _ ↦ (hitem k).symm).trans hex
    have hsmall_gen : ∀ j : Fin T,
        ∑ i : Fin ds.length, mepItemNum B T ds j i.castSucc = 2 * B * (3 * B) ^ (T - 1 - j.1) := by
      intro j
      have hcongr : ∑ i : Fin ds.length, mepItemNum B T ds j i.castSucc =
          ∑ i : Fin ds.length, ds.getD i.1 0 * (3 * B) ^ (T - 1 - j.1) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [mepItemNum, i.2]
      rw [hcongr, ← Finset.sum_mul, sum_fin_eq_list_sum, hsum]
    have hex_large : ∃ p ∈ S', p.2.1 = ds.length := by
      by_contra hnone; push Not at hnone
      have hle_all := sum_prod_castSucc_le (mepItemNum B T ds) (S := S') (J := Finset.univ)
        fun p hp ↦ by
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
          have := hnone p hp; omega
      have hsum_rev : ∑ j : Fin T, (3 * B) ^ (T - 1 - j.1) = ∑ r ∈ Finset.range T, (3 * B) ^ r := by
        have h1 : ∑ j : Fin T, (3 * B) ^ (T - 1 - j.1) = ∑ j : Fin T, (3 * B) ^ j.1 :=
          Fintype.sum_equiv Fin.revPerm _ (fun j ↦ (3 * B) ^ j.1) fun j ↦ by
            simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
        rw [h1, Fin.sum_univ_eq_sum_range]
      have htot_lt : (∑ j : Fin T, ∑ i : Fin ds.length, mepItemNum B T ds j i.castSucc) <
          (3 * B) ^ T := by
        simp_rw [hsmall_gen, ← Finset.mul_sum, hsum_rev]; exact two_mul_B_sum_range_lt hB
      omega
    obtain ⟨⟨j₀, i₀⟩, hj₀S, hi₀eq⟩ := hex_large
    have hi₀_last : i₀ = Fin.last ds.length := Fin.ext hi₀eq
    subst hi₀_last
    have hlarge_gt : ∀ j : Fin T, (3 * B) ^ T < 2 * mepItemNum B T ds j (Fin.last ds.length) := by
      intro j
      have hlt2 : 2 * (B * (3 * B) ^ (T - 1 - j.1)) < (3 * B) ^ T := by
        calc 2 * (B * (3 * B) ^ (T - 1 - j.1)) = 2 * B * (3 * B) ^ (T - 1 - j.1) := by ring
          _ < 3 * B * (3 * B) ^ (T - 1 - j.1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ ≤ (3 * B) ^ T := three_b_mul_pow_le_pow hB hT
      have hval : mepItemNum B T ds j (Fin.last ds.length) =
          (3 * B) ^ T - B * (3 * B) ^ (T - 1 - j.1) := by simp [mepItemNum]
      rw [hval]; omega
    have huniq : ∀ p ∈ S', p.2.1 = ds.length → p = (j₀, Fin.last ds.length) := by
      intro p hp hpeq; by_contra hne
      have hsub2 : {p, (j₀, Fin.last ds.length)} ⊆ S' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair := Finset.sum_le_sum_of_subset (f := fun q : Fin T × Fin (ds.length + 1) ↦
        mepItemNum B T ds q.1 q.2) hsub2
      rw [Finset.sum_pair hne] at hpair
      have hp2 : p.2 = Fin.last ds.length := Fin.ext hpeq
      rw [hp2] at hpair
      dsimp only at hpair
      have h1 := hlarge_gt p.1; have h2 := hlarge_gt j₀; omega
    let S_small := S'.erase (j₀, Fin.last ds.length)
    have hsmall_sum : ∑ p ∈ S_small, mepItemNum B T ds p.1 p.2 = B * (3 * B) ^ (T - 1 - j₀.1) := by
      have hsplit := Finset.add_sum_erase S' (fun p ↦ mepItemNum B T ds p.1 p.2) hj₀S
      have hval0 : mepItemNum B T ds j₀ (Fin.last ds.length) =
          (3 * B) ^ T - B * (3 * B) ^ (T - 1 - j₀.1) := by simp [mepItemNum]
      have hle_sub := (b_mul_pow_lt_pow hB hT (j := j₀.1)).le
      change mepItemNum B T ds j₀ (Fin.last ds.length) +
        ∑ p ∈ S_small, mepItemNum B T ds p.1 p.2 = ∑ p ∈ S', mepItemNum B T ds p.1 p.2 at hsplit
      rw [hval0, hS'_sum] at hsplit; omega
    have hsmall_lt_n : ∀ p ∈ S_small, p.2.1 < ds.length := by
      intro p hp; rw [Finset.mem_erase] at hp
      by_contra hge; exact hp.1 (huniq p hp.2 (by omega))
    have hno_lt_j0 : ∀ p ∈ S_small, j₀.1 ≤ p.1.1 := by
      intro p hp; by_contra hltj
      have hpi : p.2.1 < ds.length := hsmall_lt_n p hp
      have hds_ge1 : 1 ≤ ds.getD p.2.1 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
        exact hpos ds[p.2.1] (List.getElem_mem hpi)
      have hp_val : B * (3 * B) ^ (T - 1 - j₀.1) < mepItemNum B T ds p.1 p.2 := by
        simp only [mepItemNum, hpi, ↓reduceIte]
        calc B * (3 * B) ^ (T - 1 - j₀.1)
            < (3 * B) * (3 * B) ^ (T - 1 - j₀.1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ = (3 * B) ^ (T - 1 - j₀.1 + 1) := (pow_succ' _ _).symm
          _ ≤ (3 * B) ^ (T - 1 - p.1.1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ ds.getD p.2.1 0 * (3 * B) ^ (T - 1 - p.1.1) := Nat.le_mul_of_pos_left _ hds_ge1
      have hle_sum : mepItemNum B T ds p.1 p.2 ≤ ∑ q ∈ S_small, mepItemNum B T ds q.1 q.2 :=
        Finset.single_le_sum (f := fun q : Fin T × Fin (ds.length + 1) ↦
          mepItemNum B T ds q.1 q.2) (fun _ _ ↦ Nat.zero_le _) hp
      omega
    let S_eq := S_small.filter (fun p ↦ p.1 = j₀)
    let S_gt := S_small.filter (fun p ↦ j₀.1 < p.1.1)
    have hsplit_eq_gt : ∑ p ∈ S_small, mepItemNum B T ds p.1 p.2 =
        (∑ p ∈ S_eq, mepItemNum B T ds p.1 p.2) + ∑ p ∈ S_gt, mepItemNum B T ds p.1 p.2 := by
      have hdisj : Disjoint S_eq S_gt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S_eq, S_gt, Finset.mem_filter] at h1 h2; omega
      have hunion : S_small = S_eq ∪ S_gt := by
        ext p; simp only [S_eq, S_gt, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        rcases eq_or_lt_of_le (hno_lt_j0 p hp) with h | h
        · exact Or.inl ⟨hp, Fin.ext h.symm⟩
        · exact Or.inr ⟨hp, h⟩
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have hS_gt_lt : ∑ p ∈ S_gt, mepItemNum B T ds p.1 p.2 < (3 * B) ^ (T - 1 - j₀.1) := by
      have hle_prod := sum_prod_castSucc_le (mepItemNum B T ds) (S := S_gt)
        (J := Finset.univ.filter (fun j : Fin T ↦ j₀.1 < j.1)) fun p hp ↦ by
          simp only [S_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp ⊢
          exact ⟨hp.2, hsmall_lt_n p hp.1⟩
      have hsum_gt : (∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ j₀.1 < j.1),
            ∑ i : Fin ds.length, mepItemNum B T ds j i.castSucc) ≤
          2 * B * ∑ r ∈ Finset.range (T - 1 - j₀.1), (3 * B) ^ r := by
        simp_rw [hsmall_gen, ← Finset.mul_sum]
        refine Nat.mul_le_mul_left _ ?_
        have hinj : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin T ↦ j₀.1 < j.1),
            ∀ j₂ ∈ Finset.univ.filter (fun j : Fin T ↦ j₀.1 < j.1),
            T - 1 - j₁.1 = T - 1 - j₂.1 → j₁ = j₂ := fun j₁ _ j₂ _ heq' ↦ by ext; omega
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
        rw [Finset.mem_image] at hr; obtain ⟨j, hj, rfl⟩ := hr
        rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
      exact (hle_prod.trans hsum_gt).trans_lt (two_mul_B_sum_range_lt hB)
    let D := (3 * B) ^ (T - 1 - j₀.1)
    have hDpos : 0 < D := Nat.pow_pos (by omega)
    let coeffSum := ∑ p ∈ S_eq, ds.getD p.2.1 0
    have hS_eq_val : ∑ p ∈ S_eq, mepItemNum B T ds p.1 p.2 = coeffSum * D := by
      have hcongr : ∑ p ∈ S_eq, mepItemNum B T ds p.1 p.2 = ∑ p ∈ S_eq, ds.getD p.2.1 0 * D := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        simp only [mepItemNum, hsmall_lt_n p hp.1, ↓reduceIte, hp.2, D]
      rw [hcongr, Finset.sum_mul]
    have hcoeff_eq : coeffSum = B := by
      have heqD : coeffSum * D + ∑ p ∈ S_gt, mepItemNum B T ds p.1 p.2 = B * D := by
        rw [← hS_eq_val, ← hsplit_eq_gt, hsmall_sum]
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Nat.mul_le_mul_right D hlt; rw [Nat.succ_mul] at h1; omega
      · have h1 := Nat.mul_le_mul_right D hgt; rw [Nat.succ_mul] at h1; omega
    let T_idx : Finset (Fin ds.length) :=
      S_eq.attach.image fun p ↦ ⟨p.1.2.1, hsmall_lt_n p.1 (Finset.mem_filter.mp p.2).1⟩
    have hT_sum : ∑ i ∈ T_idx, ds.getD i.1 0 = B := by
      have hinj : ∀ p₁ ∈ S_eq.attach, ∀ p₂ ∈ S_eq.attach,
          (⟨p₁.1.2.1, hsmall_lt_n p₁.1 (Finset.mem_filter.mp p₁.2).1⟩ : Fin ds.length) =
          ⟨p₂.1.2.1, hsmall_lt_n p₂.1 (Finset.mem_filter.mp p₂.2).1⟩ → p₁ = p₂ := by
        intro p₁ _ p₂ _ heq'
        exact Subtype.ext (Prod.ext
          ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm)
          (Fin.ext (congrArg (Fin.val : Fin ds.length → ℕ) heq')))
      rw [← hcoeff_eq]
      change ∑ i ∈ T_idx, ds.getD i.1 0 = ∑ p ∈ S_eq, ds.getD p.2.1 0
      rw [Finset.sum_image hinj]; exact Finset.sum_attach S_eq (fun p ↦ ds.getD p.2.1 0)
    let mask : List Bool := (List.finRange ds.length).map fun i ↦ decide (i ∈ T_idx)
    have hmlen : mask.length = ds.length := by simp [mask]
    have hmget : ∀ i : Fin ds.length, mask.getD i.1 false = decide (i ∈ T_idx) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    have hT_mask : maskedSum ds mask true = B := by
      rw [maskedSum_eq_sum_fin_getD ds mask hmlen true]
      have h1 : (∑ i : Fin ds.length, if mask.getD i.1 false = true then ds.getD i.1 0 else 0) =
          ∑ i ∈ T_idx, ds.getD i.1 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmget, decide_eq_true_eq]
      rw [h1, hT_sum]
    have htot := maskedSum_true_add_false ds mask hmlen
    apply hnot
    rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
    exact ⟨hlen, hpos, mask, hmlen, by omega⟩
  · have hEq : mepReduction T ds = { denom := 2, nums := [1] } := by
      rw [mepReduction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    rw [hEq]; exact fallback_mepOpt_eq_zero

/-- Exact equivalence between $\Delta$-$\mathrm{NEBC}$ and $\mathrm{MEP}$ on the reduced instances
`nebcReduction T ds` and `mepReduction T ds`: every near-exact bin has exact sum `1`. -/
theorem nebcReduction_opt_eq_mepReduction_opt (T : ℕ) (ds : List ℕ) :
    nebcOpt (nebcReduction T ds).deltaVal (nebcReduction T ds).sizes =
      mepOpt (mepReduction T ds).sizes := by
  classical
  change nebcOpt (nebcReduction T ds).deltaVal (mepReduction T ds).sizes =
    mepOpt (mepReduction T ds).sizes
  by_cases hcond : 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · set B := ds.sum / 2
    have hB : 1 ≤ B := half_sum_pos hcond.2.1 hcond.2.2.1
    have hden_mep : (mepReduction T ds).denom = (3 * B) ^ T := (mepReduction_item_eq hcond).1
    have hdeltaNum : (nebcReduction T ds).deltaNum = 1 := rfl
    have hdeltaDen : (nebcReduction T ds).deltaDen = (3 * B) ^ (T + 1) := by
      rw [nebcReduction_def]; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    have hbin_iff : ∀ S : Finset (Fin (mepReduction T ds).nums.length),
        IsNearExactBin (nebcReduction T ds).deltaVal (mepReduction T ds).sizes S ↔
          IsExactBin (mepReduction T ds).sizes S := by
      intro S
      have h3B : (1 : ℝ) < 3 * (B : ℝ) := by exact_mod_cast (by omega : 1 < 3 * B)
      rw [isNearExactBin_iff, isExactBin_mep_iff (hden_mep ▸ Nat.pow_pos (by omega))]
      have hsumR : binSize (mepReduction T ds).sizes S =
          ((∑ k ∈ S, (mepReduction T ds).nums.getD k.1 0 : ℕ) : ℝ) / ((3 * (B : ℝ)) ^ T) := by
        have hcongr : ∑ k ∈ S, (mepReduction T ds).sizes k =
            ∑ k ∈ S, ((mepReduction T ds).nums.getD k.1 0 : ℝ) / ((3 * (B : ℝ)) ^ T) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MEPInstance.sizes_apply, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem k.2, hden_mep]
          push_cast; rfl
        rw [binSize_def, hcongr, ← Finset.sum_div, Nat.cast_sum]
      have hdeltaR : (nebcReduction T ds).deltaVal = 1 / ((3 * (B : ℝ)) ^ (T + 1)) := by
        rw [NEBCInstance.deltaVal_def, hdeltaNum, hdeltaDen]; push_cast; rfl
      rw [hsumR, hdeltaR, hden_mep]
      set N : ℕ := ∑ k ∈ S, (mepReduction T ds).nums.getD k.1 0
      have hDpos : (0 : ℝ) < (3 * (B : ℝ)) ^ T := by positivity
      constructor
      · rintro ⟨hlo, hhi⟩
        have hlo' : (3 * (B : ℝ)) ^ T ≤ (N : ℝ) := (one_le_div hDpos).mp hlo
        have hhi' : (N : ℝ) < (3 * (B : ℝ)) ^ T + 1 / (3 * (B : ℝ)) := by
          have hmul : (N : ℝ) < (3 * (B : ℝ)) ^ T * (1 + 1 / (3 * (B : ℝ)) ^ (T + 1)) := by
            rw [mul_comm]; exact (div_lt_iff₀ hDpos).mp hhi
          calc (N : ℝ) < (3 * (B : ℝ)) ^ T * (1 + 1 / (3 * (B : ℝ)) ^ (T + 1)) := hmul
            _ = (3 * (B : ℝ)) ^ T + (3 * (B : ℝ)) ^ T / (3 * (B : ℝ)) ^ (T + 1) := by ring
            _ = (3 * (B : ℝ)) ^ T + 1 / (3 * (B : ℝ)) := by
                rw [pow_succ', mul_comm (3 * (B : ℝ))]
                have hpow0 : ((3 * (B : ℝ)) ^ T) ≠ 0 := by positivity
                field_simp
        have hinv : (1 : ℝ) / (3 * (B : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; exact h3B
        have hlt1 : (N : ℝ) < ((3 * (B : ℝ)) ^ T) + 1 := by linarith
        have hloN : (3 * B) ^ T ≤ N := by exact_mod_cast hlo'
        have hltN : N < (3 * B) ^ T + 1 := by exact_mod_cast hlt1
        omega
      · intro heq
        rw [heq]; push_cast; rw [div_self hDpos.ne']
        exact ⟨le_rfl, lt_add_of_pos_right 1 (by positivity)⟩
    refine le_antisymm ?_ (mepOpt_le_nebcOpt (nebcReduction_isValid T ds).deltaVal_pos _)
    rw [nebcOpt_def]
    refine Finset.sup_le fun P _ ↦ ?_
    rw [nebcReward_def]
    refine (partitionReward_mono P fun B _ hB ↦ (hbin_iff B).mp hB).trans ?_
    rw [← mepReward_def]
    exact mepReward_le_mepOpt _ P
  · have hmep : mepReduction T ds = { denom := 2, nums := [1] } := by
      rw [mepReduction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    rw [hmep, fallback_mepOpt_eq_zero, nebcOpt_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun P _ ↦ ?_)
    rw [nebcReward_def, partitionReward_def, Nat.le_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro bin hbin hnear
    have hsz := fallback_singleton_binSize (s := ({ denom := 2, nums := [1] } : MEPInstance).sizes)
      (by simp [MEPInstance.sizes_apply]) P hbin
    rw [isNearExactBin_iff, hsz] at hnear
    norm_num at hnear

/-- YES-direction for `nebcReduction`: if `1 ≤ T` and `ds ∈ posPartitionLanguage`, then
`T ≤ nebcOpt (nebcReduction T ds).deltaVal (nebcReduction T ds).sizes`. -/
theorem nebcReduction_opt_ge_of_mem {T : ℕ} (hT : 1 ≤ T) {ds : List ℕ}
    (hmem : ds ∈ posPartitionLanguage) :
    T ≤ nebcOpt (nebcReduction T ds).deltaVal (nebcReduction T ds).sizes := by
  rw [nebcReduction_opt_eq_mepReduction_opt]
  exact mepReduction_opt_ge_of_mem hT hmem

/-- NO-direction for `nebcReduction`: if `ds ∉ posPartitionLanguage`, then
`nebcOpt (nebcReduction T ds).deltaVal (nebcReduction T ds).sizes = 0`. -/
theorem nebcReduction_opt_eq_zero_of_not_mem (T : ℕ) {ds : List ℕ}
    (hnot : ds ∉ posPartitionLanguage) :
    nebcOpt (nebcReduction T ds).deltaVal (nebcReduction T ds).sizes = 0 := by
  rw [nebcReduction_opt_eq_mepReduction_opt]
  exact mepReduction_opt_eq_zero_of_not_mem T hnot

end ReductionFromPartition

section PolyTimeCombinators

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev CP := @ComputableInPolyTime

private lemma pfst [Finite αΓ] [Finite βΓ] : CP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma plt {f g : α → ℕ} (hf : CP ea unaryUnit f) (hg : CP ea unaryUnit g) :
    CP ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma pbmul {f g : α → ℕ} (hf : CP ea encodeBinaryNat f) (hg : CP ea encodeBinaryNat g) :
    CP ea encodeBinaryNat (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pbsub {f g : α → ℕ} (hf : CP ea encodeBinaryNat f) (hg : CP ea encodeBinaryNat g) :
    CP ea encodeBinaryNat (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_binary

end LocalCombinators

private lemma poly_reencode {α αΓ β γ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List βΓ}
    {f : α → β} {g : α → γ} (h : ComputableInPolyTime ea eb f)
    (heq : ∀ x, ec (g x) = eb (f x)) : ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by rw [heq x]; exact M.outputsFun x }⟩

private lemma computableInPolyTime_pow_three_mul (k : ℕ) :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun B ↦ (3 * B) ^ k) := by
  induction k with
  | zero => exact (pconst 1).of_eq fun _ ↦ by simp
  | succ k ih =>
    have h3B : ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun B ↦ 3 * B) :=
      pbmul (pconst 3) (computableInPolyTime_id encodeBinaryNat)
    exact (pbmul ih h3B).of_eq fun B ↦ by rw [pow_succ]

private lemma computableInPolyTime_pow_three_mul_sub (m : ℕ) :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun q : ℕ × ℕ ↦ (3 * q.1) ^ (m - q.2)) := by
  induction m with
  | zero => exact (pconst 1).of_eq fun _ ↦ by simp
  | succ m ih =>
    have h0 : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
        (fun q : ℕ × ℕ ↦ (3 * q.1) ^ (m + 1)) :=
      pfst.comp (computableInPolyTime_pow_three_mul (m + 1))
    have hsub : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
        (fun q : ℕ × ℕ ↦ (3 * q.1) ^ (m - (q.2 - 1))) :=
      (pfst.prodMk (psub psnd (pconst 1))).comp ih
    refine (ComputableInPolyTime.ite (peq psnd (pconst 0)) h0 hsub).of_eq fun ⟨B, j⟩ ↦ ?_
    cases j <;> simp

private lemma computableInPolyTime_partitionCond :
    ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length) &&
        ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        !(decide (ds.sum % 2 = 1))) := by
  have hLen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binaryNatList).comp
      computableInPolyTime_le_unary
  have hPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) :=
    computableInPolyTime_length_binaryNatList.forall_lt
      (((pconst 1).prodMk computableInPolyTime_getD_binaryNatList).comp
        computableInPolyTime_le_binary)
  have hEven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ !(decide (ds.sum % 2 = 1))) :=
    (computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_modTwo_binary).not
  exact (hLen2.and hPos).and hEven

private lemma partitionCond_iff (ds : List ℕ) :
    (decide (2 ≤ ds.length) &&
      ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
      !(decide (ds.sum % 2 = 1))) = true ↔
      2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not]
  have hposIff : (∀ j < ds.length, 1 ≤ ds.getD j 0) ↔ ∀ d ∈ ds, 1 ≤ d := by
    constructor
    · intro h d hd; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h j hj
    · intro h j hj
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
        h (ds[j]'hj) (List.getElem_mem hj)
  have hevenIff : ¬ds.sum % 2 = 1 ↔ ds.sum % 2 = 0 := by omega
  rw [hposIff, hevenIff, and_assoc]

/-- For every fixed `T : ℕ`, `mepReduction T` is computable in polynomial time from
`encodeBinaryNatList` to `encodeMEPInstance`. -/
theorem computableInPolyTime_mepReduction (T : ℕ) :
    ComputableInPolyTime encodeBinaryNatList encodeMEPInstance (mepReduction T) := by
  by_cases hT : 1 ≤ T
  · have hHalf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.sum / 2) :=
      computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_divTwo_binary
    have hThenLen : ComputableInPolyTime encodeBinaryNatList unaryUnit
        (fun ds ↦ 1 + T * (ds.length + 1)) :=
      padd (pconst 1) (pmul (pconst T) (padd computableInPolyTime_length_binaryNatList (pconst 1)))
    let elem : List ℕ × ℕ → ℕ := fun q ↦
      if q.2 = 0 then (3 * (q.1.sum / 2)) ^ T
      else
        if (q.2 - 1) % (q.1.length + 1) < q.1.length then
          q.1.getD ((q.2 - 1) % (q.1.length + 1)) 0 *
            (3 * (q.1.sum / 2)) ^ (T - 1 - (q.2 - 1) / (q.1.length + 1))
        else
          (3 * (q.1.sum / 2)) ^ T -
            (q.1.sum / 2) * (3 * (q.1.sum / 2)) ^ (T - 1 - (q.2 - 1) / (q.1.length + 1))
    have hElem : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
        elem := by
      let enc := encodeProdList encodeBinaryNatList unaryUnit
      have hB : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ q.1.sum / 2) := pfst.comp hHalf
      have hPowT : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ (3 * (q.1.sum / 2)) ^ T) :=
        hB.comp (computableInPolyTime_pow_three_mul T)
      have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2 - 1) := psub psnd (pconst 1)
      have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.length + 1) :=
        padd (pfst.comp computableInPolyTime_length_binaryNatList) (pconst 1)
      have hj : ComputableInPolyTime enc unaryUnit (fun q ↦ (q.2 - 1) / (q.1.length + 1)) :=
        pdiv hk hm
      have hi : ComputableInPolyTime enc unaryUnit (fun q ↦ (q.2 - 1) % (q.1.length + 1)) :=
        pmod hk hm
      have hp : ComputableInPolyTime enc encodeBinaryNat
          (fun q ↦ (3 * (q.1.sum / 2)) ^ ((T - 1) - (q.2 - 1) / (q.1.length + 1))) :=
        (hB.prodMk hj).comp (computableInPolyTime_pow_three_mul_sub (T - 1))
      have hget : ComputableInPolyTime enc encodeBinaryNat
          (fun q ↦ q.1.getD ((q.2 - 1) % (q.1.length + 1)) 0) :=
        (pfst.prodMk hi).comp computableInPolyTime_getD_binaryNatList
      have hBranch1 := pbmul hget hp
      have hBranch2 := pbsub hPowT (pbmul hB hp)
      have hIteInner := ComputableInPolyTime.ite
        (plt hi (pfst.comp computableInPolyTime_length_binaryNatList)) hBranch1 hBranch2
      exact (ComputableInPolyTime.ite (peq psnd (pconst 0)) hPowT hIteInner).of_eq fun q ↦ by
        dsimp only [Function.comp_apply]; simp only [elem, decide_eq_true_eq]
    have hThenBuild := hThenLen.build_binaryNatList hElem
    have hThenEq : ∀ ds : List ℕ,
        (List.range (1 + T * (ds.length + 1))).map (fun idx ↦ elem (ds, idx)) =
          (3 * (ds.sum / 2)) ^ T :: (List.range T).flatMap (mepGenItems (ds.sum / 2) T ds) := by
      intro ds
      refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
      · simp [length_flatMap_range_of_const_len _ _ (length_mepGenItems (ds.sum / 2) T ds) T,
          Nat.add_comm 1]
      · simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range]
        cases idx with
        | zero => simp [elem]
        | succ k =>
          have hk_lt : k < T * (ds.length + 1) := by omega
          have hlen_fm : k < ((List.range T).flatMap (mepGenItems (ds.sum / 2) T ds)).length := by
            rw [length_flatMap_range_of_const_len _ _ (length_mepGenItems (ds.sum / 2) T ds) T]
            exact hk_lt
          have hget : ((List.range T).flatMap (mepGenItems (ds.sum / 2) T ds))[k]'hlen_fm =
              ((List.range T).flatMap (mepGenItems (ds.sum / 2) T ds)).getD k 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_fm]
          rw [List.getElem_cons_succ, hget,
            getD_flatMap_range_of_const_len _ _ (length_mepGenItems (ds.sum / 2) T ds) T k hk_lt,
            getD_mepGenItems _ _ _ _ _ (Nat.mod_lt _ (Nat.succ_pos _))]
          simp [elem]
    have hFlat : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
        (fun ds ↦ (mepReduction T ds).denom :: (mepReduction T ds).nums) := by
      refine (ComputableInPolyTime.ite computableInPolyTime_partitionCond
        (hThenBuild.of_eq hThenEq) (pconst ([2, 1] : List ℕ))).of_eq fun ds ↦ ?_
      rw [mepReduction_def]
      split_ifs with hct hc hc
      · rfl
      · exact absurd ⟨hT, (partitionCond_iff ds).mp hct⟩ hc
      · exact absurd ((partitionCond_iff ds).mpr hc.2) hct
      · rfl
    exact poly_reencode hFlat fun ds ↦ (encodeMEPInstance_def _).symm
  · refine (pconst ({ denom := 2, nums := [1] } : MEPInstance)).of_eq fun ds ↦ ?_
    rw [mepReduction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hT)]

/-- For every fixed `T : ℕ`, `nebcReduction T` is computable in polynomial time from
`encodeBinaryNatList` to `encodeNEBCInstance`. -/
theorem computableInPolyTime_nebcReduction (T : ℕ) :
    ComputableInPolyTime encodeBinaryNatList encodeNEBCInstance (nebcReduction T) := by
  have hMepId : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds ↦ encodeMEPInstance (mepReduction T ds)) :=
    poly_reencode (computableInPolyTime_mepReduction T) fun _ ↦ rfl
  have hHalf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.sum / 2) :=
    computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_divTwo_binary
  have hPowSucc := hHalf.comp (computableInPolyTime_pow_three_mul (T + 1))
  have hDeltaDen : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun ds ↦ (nebcReduction T ds).deltaDen) := by
    by_cases hT : 1 ≤ T
    · refine (ComputableInPolyTime.ite computableInPolyTime_partitionCond hPowSucc
        (pconst 2)).of_eq fun ds ↦ ?_
      rw [nebcReduction_def]; dsimp only
      split_ifs with hct hc hc
      · rfl
      · exact absurd ⟨hT, (partitionCond_iff ds).mp hct⟩ hc
      · exact absurd ((partitionCond_iff ds).mpr hc.2) hct
      · rfl
    · refine (pconst 2).of_eq fun ds ↦ ?_
      rw [nebcReduction_def]; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hT)]
  let elemPre : List ℕ × ℕ → ℕ := fun q ↦ if q.2 = 0 then 1 else (nebcReduction T q.1).deltaDen
  have hElemPre : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit)
      encodeBinaryNat elemPre :=
    (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pconst 1)
      (pfst.comp hDeltaDen)).of_eq fun q ↦ by simp [elemPre]
  have hPrefixList : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ [1, (nebcReduction T ds).deltaDen]) := by
    refine ((pconst 2).build_binaryNatList hElemPre).of_eq fun ds ↦ ?_
    simp [List.range_succ, elemPre]
  have hPrefixId : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds ↦ encodeBinaryNatList [1, (nebcReduction T ds).deltaDen]) :=
    poly_reencode hPrefixList fun _ ↦ rfl
  refine poly_reencode
    ((hPrefixId.prodMk hMepId).comp computableInPolyTime_list_append) fun ds ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [encodeNEBCInstance_def, encodeMEPInstance_def, nebcReduction_def]; dsimp only
  rw [show [1, (if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
        (3 * (ds.sum / 2)) ^ (T + 1) else 2), (mepReduction T ds).denom] ++
        (mepReduction T ds).nums =
      [1, (if 1 ≤ T ∧ 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
        (3 * (ds.sum / 2)) ^ (T + 1) else 2)] ++
        ((mepReduction T ds).denom :: (mepReduction T ds).nums) by simp]
  rw [encodeBinaryNatList_def, List.flatMap_append, ← encodeBinaryNatList_def,
    ← encodeBinaryNatList_def]

end PolyTimeCombinators

section MainInapproximabilityTheorems

/-- $\mathrm{P} = \mathrm{NP}$ (for `ThreeSATInstance` under `encodeThreeSAT`). -/
def PEqNP : Prop :=
  {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
    {S : Set ThreeSATInstance | InNP encodeThreeSAT S}

private lemma computableInPolyTime_one_le :
    ComputableInPolyTime encodeBinaryNat encodeBool (fun n : ℕ ↦ decide (1 ≤ n)) :=
  ((computableInPolyTime_const encodeBinaryNat encodeBinaryNat 1).prodMk
    (computableInPolyTime_id encodeBinaryNat)).comp computableInPolyTime_le_binary

private lemma not_exists_approx_of_red {ι : Type} {eι : ι → List Bool}
    (isValid : ι → Prop) (opt : ι → ℕ) (isFeasOut : ι → ℕ → Prop)
    (hle_opt : ∀ x y, isValid x → isFeasOut x y → y ≤ opt x)
    (red : ℕ → List ℕ → ι)
    (hredPoly : ∀ T, ComputableInPolyTime encodeBinaryNatList eι (red T))
    (hredValid : ∀ T ds, isValid (red T ds))
    (hredYes : ∀ {T}, 1 ≤ T → ∀ {ds}, ds ∈ posPartitionLanguage → T ≤ opt (red T ds))
    (hredNo : ∀ T {ds}, ds ∉ posPartitionLanguage → opt (red T ds) = 0)
    (hPneNP : ¬ PEqNP) (ρ : ℝ) :
    ¬ ∃ alg : ι → ℕ, ComputableInPolyTime eι encodeBinaryNat alg ∧
        (∀ x, isValid x → isFeasOut x (alg x)) ∧
        (∀ ε > 0, ∃ T : ℕ, 0 < T ∧ ∀ x, isValid x → T ≤ opt x →
          (opt x : ℝ) ≤ (ρ + ε) * (alg x : ℝ)) := by
  rintro ⟨alg, halgPoly, halgFeas, halgRatio⟩
  let ε : ℝ := max 1 (1 - ρ)
  have hε : 0 < ε := by positivity
  obtain ⟨T, hT, hbound⟩ := halgRatio ε hε
  let d : List ℕ → Bool := fun ds ↦ decide (1 ≤ alg (red T ds))
  have hdPoly : ComputableInPolyTime encodeBinaryNatList encodeBool d :=
    ((hredPoly T).comp halgPoly).comp computableInPolyTime_one_le
  have hd_iff : ∀ ds : List ℕ, ds ∈ posPartitionLanguage ↔ d ds = true := by
    intro ds
    simp only [d, decide_eq_true_eq]
    have hvalid := hredValid T ds
    constructor
    · intro hmem
      have hge := hredYes hT hmem
      have hopt := hbound (red T ds) hvalid hge
      have hpos : (0 : ℝ) < (opt (red T ds) : ℝ) := by exact_mod_cast lt_of_lt_of_le hT hge
      by_contra hlt
      have halg0 : alg (red T ds) = 0 := by omega
      rw [halg0, Nat.cast_zero, mul_zero] at hopt
      linarith
    · intro hge1
      by_contra hnot
      have hopt0 := hredNo T hnot
      have hle := hle_opt (red T ds) (alg (red T ds)) hvalid (halgFeas (red T ds) hvalid)
      omega
  have hInP : InP encodeBinaryNatList posPartitionLanguage := inP_iff.mpr ⟨d, hd_iff, hdPoly⟩
  have hPEqNP : PEqNP :=
    inP_threeSATLanguage_iff_eq.mp
      (InP.of_manyOneReducible polyTimeManyOneReducible_threeSAT_posPartition hInP)
  exact hPneNP hPEqNP

/-- **Theorem 1 (Inapproximability of $\mathrm{MEP}$)**: unless $\mathrm{P} = \mathrm{NP}$,
for every constant `ρ : ℝ`, there is no polynomial-time algorithm computing a feasible partition
for $\mathrm{MEP}$ with asymptotic approximation ratio at most `ρ`. -/
theorem not_exists_polyTime_asymptotic_approx_mep (hPneNP : ¬ PEqNP) (ρ : ℝ) :
    ¬ ∃ alg : MEPInstance → ℕ,
        ComputableInPolyTime encodeMEPInstance encodeBinaryNat alg ∧
        (∀ I : MEPInstance, I.IsValid →
          ∃ P : Finpartition (Finset.univ : Finset (Fin I.nums.length)),
            mepReward I.sizes P = alg I) ∧
        HasAsymptoticApproxRatioMEP alg ρ := by
  refine not_exists_approx_of_red MEPInstance.IsValid (fun I ↦ mepOpt I.sizes)
    (fun I y ↦ ∃ P : Finpartition (Finset.univ : Finset (Fin I.nums.length)),
      mepReward I.sizes P = y)
    (fun I _ _ ⟨P, hP⟩ ↦ hP ▸ mepReward_le_mepOpt I.sizes P)
    mepReduction computableInPolyTime_mepReduction mepReduction_isValid
    (fun hT _ hmem ↦ mepReduction_opt_ge_of_mem hT hmem) mepReduction_opt_eq_zero_of_not_mem
    hPneNP ρ

/-- **Theorem 2 (Inapproximability of $\Delta$-$\mathrm{NEBC}$)**:
unless $\mathrm{P} = \mathrm{NP}$, for every constant `ρ : ℝ`, there is no polynomial-time
algorithm computing a feasible partition for $\Delta$-$\mathrm{NEBC}$ (with $\Delta > 0$
encoded in the input) with asymptotic approximation ratio at most `ρ`. -/
theorem not_exists_polyTime_asymptotic_approx_nebc (hPneNP : ¬ PEqNP) (ρ : ℝ) :
    ¬ ∃ alg : NEBCInstance → ℕ,
        ComputableInPolyTime encodeNEBCInstance encodeBinaryNat alg ∧
        (∀ I : NEBCInstance, I.IsValid →
          ∃ P : Finpartition (Finset.univ : Finset (Fin I.nums.length)),
            nebcReward I.deltaVal I.sizes P = alg I) ∧
        HasAsymptoticApproxRatioNEBC alg ρ := by
  refine not_exists_approx_of_red NEBCInstance.IsValid (fun I ↦ nebcOpt I.deltaVal I.sizes)
    (fun I y ↦ ∃ P : Finpartition (Finset.univ : Finset (Fin I.nums.length)),
      nebcReward I.deltaVal I.sizes P = y)
    (fun I _ _ ⟨P, hP⟩ ↦ hP ▸ nebcReward_le_nebcOpt I.deltaVal I.sizes P)
    nebcReduction computableInPolyTime_nebcReduction nebcReduction_isValid
    (fun hT _ hmem ↦ nebcReduction_opt_ge_of_mem hT hmem) nebcReduction_opt_eq_zero_of_not_mem
    hPneNP ρ

end MainInapproximabilityTheorems

section ErratumAndBenchmarks

/-- Counterexample to the claim in the proof of Theorem 1 that `a_{i, j} > 1/2 ↔ i = n + 1`:
for `ds = [5, 1]` (`B = 3`) and `T = 1`, all input preconditions hold and `mepReduction 1 [5, 1]`
is valid, yet item `0` (generation `j = 1`, `i = 1 < n + 1 = 3`) has size `5 / 9 > 1 / 2`. -/
theorem thm1_proof_l134_counterexample :
    let ds : List ℕ := [5, 1]
    let I := mepReduction 1 ds
    partitionValidInput ds ∧
    I.IsValid ∧
    I.nums.length = 3 ∧
    I.sizes ⟨0, by decide⟩ = (5 : ℝ) / 9 ∧
    (1 : ℝ) / 2 < I.sizes ⟨0, by decide⟩ ∧
    ¬ (∀ k : Fin I.nums.length,
        (1 : ℝ) / 2 < I.sizes k ↔ k.1 % (ds.length + 1) = ds.length) := by
  have hcond : partitionValidInput [5, 1] := by
    rw [partitionValidInput_iff]
    refine ⟨by decide, fun d hd ↦ ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  have hvalid : (mepReduction 1 [5, 1]).IsValid := mepReduction_isValid 1 [5, 1]
  have hEq : mepReduction 1 [5, 1] = { denom := 9, nums := [5, 1, 6] } := by
    rw [mepReduction_def]
    split_ifs with hc
    · norm_num [mepGenItems_def]
    · exact absurd ⟨by decide, by decide, hcond.2.1, by decide⟩ hc
  have hlen : (mepReduction 1 [5, 1]).nums.length = 3 := by rw [hEq]; rfl
  have hval0 : (mepReduction 1 [5, 1]).sizes ⟨0, by rw [hlen]; decide⟩ = (5 : ℝ) / 9 := by
    simp only [MEPInstance.sizes_apply, hEq]; norm_num
  have hgt : (1 : ℝ) / 2 < (mepReduction 1 [5, 1]).sizes ⟨0, by rw [hlen]; decide⟩ := by
    rw [hval0]; norm_num
  refine ⟨hcond, hvalid, hlen, hval0, hgt, fun hclaim ↦ ?_⟩
  have h0 := (hclaim ⟨0, by rw [hlen]; decide⟩).mp hgt
  norm_num at h0

/-- Concrete YES-instance benchmark for `mepReduction` and `nebcReduction` on `[5, 5, 2, 2]` with
`T = 2`: both reduced instances are valid and have optimal value at least `2`. -/
theorem mep_nebc_reduction_yes_witness_5522 :
    let ds : List ℕ := [5, 5, 2, 2]
    let I := mepReduction 2 ds
    let J := nebcReduction 2 ds
    I.IsValid ∧ J.IsValid ∧ 2 ≤ mepOpt I.sizes ∧ 2 ≤ nebcOpt J.deltaVal J.sizes := by
  have hmem : ([5, 5, 2, 2] : List ℕ) ∈ posPartitionLanguage := partition_witness_5522.2.2.1
  exact ⟨mepReduction_isValid 2 [5, 5, 2, 2], nebcReduction_isValid 2 [5, 5, 2, 2],
    mepReduction_opt_ge_of_mem (by decide) hmem,
    nebcReduction_opt_ge_of_mem (by decide) hmem⟩

/-- Concrete NO-instance benchmark for `mepReduction` and `nebcReduction` on `[4, 3, 3]` with
`T = 2`: `[4, 3, 3]` satisfies `partitionValidInput` and `∉ posPartitionLanguage`, and both
reduced instances are valid with optimal value `0`. -/
theorem mep_nebc_reduction_no_witness_433 :
    let ds : List ℕ := [4, 3, 3]
    let I := mepReduction 2 ds
    let J := nebcReduction 2 ds
    partitionValidInput ds ∧ I.IsValid ∧ J.IsValid ∧
      mepOpt I.sizes = 0 ∧ nebcOpt J.deltaVal J.sizes = 0 := by
  have hcond : partitionValidInput [4, 3, 3] := by
    rw [partitionValidInput_iff]
    refine ⟨by decide, fun d hd ↦ ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  have hnot : ([4, 3, 3] : List ℕ) ∉ posPartitionLanguage := fun h ↦
    partition_witness_433.2.2.1 ((mem_posPartitionLanguage_iff _).mp h).2.2
  exact ⟨hcond, mepReduction_isValid 2 [4, 3, 3], nebcReduction_isValid 2 [4, 3, 3],
    mepReduction_opt_eq_zero_of_not_mem 2 hnot, nebcReduction_opt_eq_zero_of_not_mem 2 hnot⟩

end ErratumAndBenchmarks

end Papers.arxiv_2202_10904
