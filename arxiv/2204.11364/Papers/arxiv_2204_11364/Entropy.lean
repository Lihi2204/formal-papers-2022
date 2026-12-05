module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Base-`q` Entropy, Chain Rules, and Data Processing

Discrete Shannon entropy, conditional entropy, mutual information, and conditional mutual
information measured in base `q = Fintype.card F` (`[Field F] [Fintype F]`), together with
measurability-friendly equivalence invariance, chain rules, and data-processing inequalities
supporting the secure aggregation proofs (`arXiv:2204.11364`).

## Main declarations

- Definitions: `entQ`, `entQ_def`, `condEntQ`, `condEntQ_def`, `mutQ`, `mutQ_def`,
  `condMutQ`, `condMutQ_def`.
- Field normalization: `log_card_field_pos`, `log_card_field_ne_zero`.
- Basic bounds and equivalence invariance: `entQ_nonneg`, `condEntQ_nonneg`, `mutQ_nonneg`,
  `condMutQ_nonneg`, `entQ_le_log_card`, `entQ_le_pow_card`, `entQ_uniform_fin_fun`,
  `entQ_comp_equiv`, `condEntQ_comp_equiv_left`, `condEntQ_comp_equiv_right`.
- Chain rules and conditioning: `entQ_prod_eq_right`, `entQ_prod_eq_left`,
  `condEntQ_prod_left`, `condEntQ_prod_left_swap`, `condMutQ_comm`, `condMutQ_eq_add_sub`,
  `condMutQ_eq_cond_sub`, `condMutQ_eq_cond_sub_right`, `condMutQ_le_condEntQ_left`,
  `condMutQ_le_condEntQ_right`, `condMutQ_chain_right`, `condMutQ_chain_left`,
  `mutQ_eq_sub_condEntQ`, `mutQ_eq_add_sub_joint`, `mutQ_eq_zero_iff_indepFun`, `condEntQ_le_entQ`,
  `condEntQ_eq_entQ_iff`, `condEntQ_prod_right_le`, `condEntQ_prod_right_le_left`,
  `condEntQ_le_comp_right`, `condEntQ_comp_self`, `condMutQ_le_comp_right`,
  `condMutQ_le_comp_left`, `condEntQ_congr_left`, `condEntQ_comp_right_pair_self`,
  `condEntQ_comp_right_self_pair`, `condEntQ_eq_zero_of_eq`, `condEntQ_eq_zero_of_ae_eq`,
  `condMutQ_eq_zero_of_comp_left`, `condMutQ_eq_zero_of_comp_right`,
  `condMutQ_eq_zero_of_indepFun_comp`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II: base-$q$ entropies `entQ`, `condEntQ`, `mutQ`, `condMutQ`.
  - Appendix C: `condMutQ_eq_zero_of_indepFun_comp`,
    `condMutQ_eq_zero_of_comp_right`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2204_11364

private noncomputable def prodLeftCommEquiv (α β γ : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (α × β) × γ ≃ᵐ β × (α × γ) :=
  { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
    invFun := fun p ↦ ((p.2.1, p.1), p.2.2)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    measurable_invFun := ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd) }

section Definitions

variable (F : Type*) [Fintype F]
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- Base-`q` Shannon entropy $H_q(U) = H_{\mathbb{R}}(U) / \log |F|$. -/
def entQ [Fintype X] (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log (Fintype.card F)

/-- Definitional unfolding of `entQ`. -/
lemma entQ_def [Fintype X] (U : Ω → X) (P : Measure Ω) :
    entQ F U P = shannonEntropyRVReal U P / Real.log (Fintype.card F) := rfl

/-- Base-`q` conditional Shannon entropy $H_q(U \mid V) = H_{\mathbb{R}}(U \mid V) / \log |F|$. -/
def condEntQ [Fintype X] [Fintype Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log (Fintype.card F)

/-- Definitional unfolding of `condEntQ`. -/
lemma condEntQ_def [Fintype X] [Fintype Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntQ F U V P = condEntropyRVReal U V P / Real.log (Fintype.card F) := rfl

/-- Base-`q` mutual information $I_q(U; V) = I(U; V)_{\mathbb{R}} / \log |F|$. -/
def mutQ (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log (Fintype.card F)

/-- Definitional unfolding of `mutQ`. -/
lemma mutQ_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutQ F U V P = (mutualInfoRV U V P).toReal / Real.log (Fintype.card F) := rfl

/-- Base-`q` conditional mutual information
$I_q(U; V \mid W) = I_{\mathbb{R}}(U; V \mid W) / \log |F|$. -/
def condMutQ [Fintype X] [Fintype Y] [Fintype Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log (Fintype.card F)

/-- Definitional unfolding of `condMutQ`. -/
lemma condMutQ_def [Fintype X] [Fintype Y] [Fintype Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutQ F U V W P = condMutualInfoRVReal U V W P / Real.log (Fintype.card F) := rfl

end Definitions

section FieldLog

/-- For any finite field `F`, `0 < Real.log (Fintype.card F)`. -/
theorem log_card_field_pos (F : Type*) [Field F] [Fintype F] :
    0 < Real.log (Fintype.card F) := by
  exact Real.log_pos (by exact_mod_cast Fintype.one_lt_card (α := F))

/-- For any finite field `F`, `Real.log (Fintype.card F) ≠ 0`. -/
theorem log_card_field_ne_zero (F : Type*) [Field F] [Fintype F] :
    Real.log (Fintype.card F) ≠ 0 :=
  (log_card_field_pos F).ne'

end FieldLog

section MutQBasic

variable (F : Type*) [Fintype F]
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Base-`q` mutual information is nonnegative. -/
theorem mutQ_nonneg [Field F] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutQ F U V P :=
  div_nonneg ENNReal.toReal_nonneg (log_card_field_pos F).le

/-- Base-`q` mutual information vanishes if and only if the two random variables are independent. -/
theorem mutQ_eq_zero_iff_indepFun [Field F] [Finite X] [Finite Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutQ F U V P = 0 ↔ U ⟂ᵢ[P] V := by
  rw [mutQ_def, div_eq_zero_iff, or_iff_left (log_card_field_ne_zero F),
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype U V P),
    mutualInfoRV_eq_zero_iff_indepFun hU hV]

end MutQBasic

section Properties

variable (F : Type*) [Fintype F]
variable {Ω X Y Z X' Y' Z' : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace Z']

/-- Base-`q` entropy of a random variable under a probability measure is nonnegative. -/
theorem entQ_nonneg [Field F] (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ entQ F U P :=
  div_nonneg (shannonEntropyReal_nonneg _) (log_card_field_pos F).le

/-- Base-`q` conditional entropy under a probability measure is nonnegative. -/
theorem condEntQ_nonneg [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntQ F U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (log_card_field_pos F).le

/-- Strong subadditivity in base `q`: $0 \le I_q(U; V \mid W)$. -/
theorem condMutQ_nonneg [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : 0 ≤ condMutQ F U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (log_card_field_pos F).le

/-- Base-`q` entropy is bounded above by $\log |X| / \log |F|$. -/
theorem entQ_le_log_card [Field F] [MeasurableSingletonClass X] (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    entQ F U P ≤ Real.log (Fintype.card X) / Real.log (Fintype.card F) :=
  div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card _) (log_card_field_pos F).le

/-- Base-`q` entropy of a variable valued in a type of cardinality $\le |F|^k$ is at most `k`. -/
theorem entQ_le_pow_card [Field F] [MeasurableSingletonClass X] (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (hcard : Fintype.card X ≤ Fintype.card F ^ k) :
    entQ F U P ≤ k := by
  have hlog_pos := log_card_field_pos F
  have hle : Real.log (Fintype.card X) ≤ Real.log ((Fintype.card F : ℝ) ^ k) := by
    have hX_pos : (0 : ℝ) < Fintype.card X := by
      have := nonempty_of_isProbabilityMeasure (P.map U)
      exact_mod_cast Fintype.card_pos (α := X)
    exact Real.log_le_log hX_pos (by exact_mod_cast hcard)
  rw [Real.log_pow] at hle
  calc entQ F U P ≤ Real.log (Fintype.card X) / Real.log (Fintype.card F) :=
        entQ_le_log_card F U P
    _ ≤ (k : ℝ) * Real.log (Fintype.card F) / Real.log (Fintype.card F) :=
        div_le_div_of_nonneg_right hle hlog_pos.le
    _ = k := mul_div_cancel_right₀ _ hlog_pos.ne'

/-- A random vector uniformly distributed on `Fin n → F` has base-`q` entropy equal to `n`. -/
theorem entQ_uniform_fin_fun [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {n : ℕ} {U : Ω → Fin n → F} {P : Measure Ω}
    (hmap : P.map U = (PMF.uniformFintype (Fin n → F)).toMeasure) :
    entQ F U P = n := by
  rw [entQ_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin n → F))).mpr rfl,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (log_card_field_ne_zero F)]

/-- Base-`q` entropy is invariant under post-composition by a measurable equivalence. -/
theorem entQ_comp_equiv [MeasurableSingletonClass X'] (e : X ≃ᵐ X') {U : Ω → X}
    {P : Measure Ω} (hU : AEMeasurable U P) :
    entQ F (e ∘ U) P = entQ F U P := by
  rw [entQ_def, entQ_def, shannonEntropyRVReal_comp_equiv e hU]

/-- Base-`q` conditional entropy is invariant under measurable equivalence on the first
variable. -/
theorem condEntQ_comp_equiv_left [MeasurableSingletonClass X'] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) :
    condEntQ F (e ∘ U) V P = condEntQ F U V P := by
  rw [condEntQ_def, condEntQ_def, condEntropyRVReal_comp_equiv_left e hU hV]

/-- Base-`q` conditional entropy is invariant under measurable equivalence on the conditioning
variable. -/
theorem condEntQ_comp_equiv_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y']
    (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {P : Measure Ω} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) :
    condEntQ F U (e ∘ V) P = condEntQ F U V P := by
  rw [condEntQ_def, condEntQ_def, condEntropyRVReal_comp_equiv_right e hU hV]

/-- Binary chain rule in base `q`: $H_q(U, V) = H_q(V) + H_q(U \mid V)$. -/
theorem entQ_prod_eq_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    entQ F (fun ω ↦ (U ω, V ω)) P = entQ F V P + condEntQ F U V P := by
  rw [entQ_def, entQ_def, condEntQ_def, shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Symmetric binary chain rule in base `q`: $H_q(U, V) = H_q(U) + H_q(V \mid U)$. -/
theorem entQ_prod_eq_left [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    entQ F (fun ω ↦ (U ω, V ω)) P = entQ F U P + condEntQ F V U P := by
  rw [entQ_def, entQ_def, condEntQ_def, shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Conditional chain rule in base `q`:
$H_q((U, V) \mid W) = H_q(V \mid W) + H_q(U \mid V, W)$. -/
theorem condEntQ_prod_left [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntQ F (fun ω ↦ (U ω, V ω)) W P =
      condEntQ F V W P + condEntQ F U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntQ_def, condEntQ_def, condEntQ_def, condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Symmetric conditional chain rule in base `q`:
$H_q((U, V) \mid W) = H_q(U \mid W) + H_q(V \mid U, W)$. -/
theorem condEntQ_prod_left_swap [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntQ F (fun ω ↦ (U ω, V ω)) W P =
      condEntQ F U W P + condEntQ F V (fun ω ↦ (U ω, W ω)) P := by
  have hcomp : (fun ω ↦ (U ω, V ω)) = MeasurableEquiv.prodComm ∘ fun ω ↦ (V ω, U ω) := rfl
  have hswap1 : condEntQ F (fun ω ↦ (U ω, V ω)) W P = condEntQ F (fun ω ↦ (V ω, U ω)) W P := by
    rw [hcomp, condEntQ_comp_equiv_left F MeasurableEquiv.prodComm (hV.prodMk hU) hW]
  rw [hswap1, condEntQ_prod_left F hV hU hW]

/-- Conditional mutual information in base `q` is symmetric in its first two arguments. -/
theorem condMutQ_comm [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutQ F U V W P = condMutQ F V U W P := by
  rw [condMutQ_def, condMutQ_def, condMutualInfoRVReal_comm hU hV hW]

/-- Conditional entropy difference decomposition:
$I_q(U; V \mid W) = H_q(U \mid W) + H_q(V \mid W) - H_q(U, V \mid W)$. -/
theorem condMutQ_eq_add_sub (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutQ F U V W P =
      condEntQ F U W P + condEntQ F V W P - condEntQ F (fun ω ↦ (U ω, V ω)) W P := by
  rw [condMutQ_def, condMutualInfoRVReal_def, condEntQ_def, condEntQ_def, condEntQ_def,
    sub_div, add_div]

/-- Difference of conditional entropies formula for conditional mutual information:
$I_q(U; V \mid W) = H_q(U \mid W) - H_q(U \mid V, W)$. -/
theorem condMutQ_eq_cond_sub [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutQ F U V W P = condEntQ F U W P - condEntQ F U (fun ω ↦ (V ω, W ω)) P := by
  rw [condMutQ_def, condEntQ_def, condEntQ_def, condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div]

/-- Symmetric difference formula for conditional mutual information:
$I_q(U; V \mid W) = H_q(V \mid W) - H_q(V \mid U, W)$. -/
theorem condMutQ_eq_cond_sub_right [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutQ F U V W P = condEntQ F V W P - condEntQ F V (fun ω ↦ (U ω, W ω)) P := by
  rw [condMutQ_comm F hU hV hW, condMutQ_eq_cond_sub F hV hU hW]

/-- Conditional mutual information is bounded above by the first conditional entropy:
$I_q(U; V \mid W) \le H_q(U \mid W)$. -/
theorem condMutQ_le_condEntQ_left [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutQ F U V W P ≤ condEntQ F U W P := by
  linarith [condMutQ_eq_cond_sub F hU hV hW,
    condEntQ_nonneg F U (fun ω ↦ (V ω, W ω)) P]

/-- Conditional mutual information is bounded above by the second conditional entropy:
$I_q(U; V \mid W) \le H_q(V \mid W)$. -/
theorem condMutQ_le_condEntQ_right [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutQ F U V W P ≤ condEntQ F V W P := by
  rw [condMutQ_comm F hU hV hW]
  exact condMutQ_le_condEntQ_left F hV hU hW

/-- Chain rule for conditional mutual information on the second argument:
$I_q(U; (V_1, V_2) \mid W) = I_q(U; V_1 \mid W) + I_q(U; V_2 \mid V_1, W)$. -/
theorem condMutQ_chain_right {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂] [MeasurableSingletonClass Z]
    {U : Ω → X} {V₁ : Ω → Y₁} {V₂ : Ω → Y₂} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P)
    (hV₂ : AEMeasurable V₂ P) (hW : AEMeasurable W P) :
    condMutQ F U (fun ω ↦ (V₁ ω, V₂ ω)) W P =
      condMutQ F U V₁ W P + condMutQ F U V₂ (fun ω ↦ (V₁ ω, W ω)) P := by
  let e : (Y₁ × Y₂) × Z ≃ᵐ Y₂ × (Y₁ × Z) := prodLeftCommEquiv Y₁ Y₂ Z
  have hcomp : (fun ω ↦ (V₂ ω, (V₁ ω, W ω))) = e ∘ fun ω ↦ ((V₁ ω, V₂ ω), W ω) := rfl
  have hsw : condEntQ F U (fun ω ↦ (V₂ ω, (V₁ ω, W ω))) P =
      condEntQ F U (fun ω ↦ ((V₁ ω, V₂ ω), W ω)) P := by
    rw [hcomp, condEntQ_comp_equiv_right F e hU ((hV₁.prodMk hV₂).prodMk hW)]
  rw [condMutQ_eq_cond_sub F hU (hV₁.prodMk hV₂) hW, condMutQ_eq_cond_sub F hU hV₁ hW,
    condMutQ_eq_cond_sub F hU hV₂ (hV₁.prodMk hW), hsw]
  ring

/-- Chain rule for conditional mutual information on the first argument:
$I_q((U_1, U_2); V \mid W) = I_q(U_1; V \mid W) + I_q(U_2; V \mid U_1, W)$. -/
theorem condMutQ_chain_left {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₁]
    [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    {U₁ : Ω → X₁} {U₂ : Ω → X₂} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutQ F (fun ω ↦ (U₁ ω, U₂ ω)) V W P =
      condMutQ F U₁ V W P + condMutQ F U₂ V (fun ω ↦ (U₁ ω, W ω)) P := by
  rw [condMutQ_comm F (hU₁.prodMk hU₂) hV hW, condMutQ_comm F hU₁ hV hW,
    condMutQ_comm F hU₂ hV (hU₁.prodMk hW)]
  exact condMutQ_chain_right F hV hU₁ hU₂ hW

/-- Base-`q` mutual information as entropy minus conditional entropy:
$I_q(U; V) = H_q(U) - H_q(U \mid V)$. -/
theorem mutQ_eq_sub_condEntQ [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutQ F U V P = entQ F U P - condEntQ F U V P := by
  rw [mutQ_def, entQ_def, condEntQ_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div]

/-- Joint-entropy formula for base-`q` mutual information:
$I_q(U; V) = H_q(U) + H_q(V) - H_q(U, V)$. -/
theorem mutQ_eq_add_sub_joint [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutQ F U V P = entQ F U P + entQ F V P - entQ F (fun ω ↦ (U ω, V ω)) P := by
  rw [mutQ_def, entQ_def, entQ_def, entQ_def, toReal_mutualInfoRV_eq_add_sub_joint hU hV,
    sub_div, add_div]

/-- Conditioning cannot increase base-`q` entropy: $H_q(U \mid V) \le H_q(U)$. -/
theorem condEntQ_le_entQ [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntQ F U V P ≤ entQ F U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (log_card_field_pos F).le

/-- $H_q(U \mid V) = H_q(U)$ if and only if $U$ and $V$ are independent under $P$. -/
theorem condEntQ_eq_entQ_iff [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntQ F U V P = entQ F U P ↔ U ⟂ᵢ[P] V := by
  rw [condEntQ_def, entQ_def, div_left_inj₀ (log_card_field_ne_zero F),
    condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV]

/-- Adding a conditioning variable cannot increase conditional entropy:
$H_q(U \mid V, W) \le H_q(U \mid W)$. -/
theorem condEntQ_prod_right_le [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntQ F U (fun ω ↦ (V ω, W ω)) P ≤ condEntQ F U W P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW) (log_card_field_pos F).le

/-- Symmetric conditioning-reduces-entropy bound: $H_q(U \mid V, W) \le H_q(U \mid V)$. -/
theorem condEntQ_prod_right_le_left [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntQ F U (fun ω ↦ (V ω, W ω)) P ≤ condEntQ F U V P := by
  have hcomp : (fun ω ↦ (V ω, W ω)) = MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V ω) := rfl
  have hswap : condEntQ F U (fun ω ↦ (V ω, W ω)) P = condEntQ F U (fun ω ↦ (W ω, V ω)) P := by
    rw [hcomp, condEntQ_comp_equiv_right F MeasurableEquiv.prodComm hU (hW.prodMk hV)]
  rw [hswap]
  exact condEntQ_prod_right_le F hU hW hV

/-- Conditional data-processing inequality in base `q`:
if $h : Y \to Z$ is measurable, then $H_q(U \mid V) \le H_q(U \mid h \circ V)$. -/
theorem condEntQ_le_comp_right [Field F] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    condEntQ F U V P ≤ condEntQ F U (h ∘ V) P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh) (log_card_field_pos F).le

/-- Deterministic function of the conditioning variable has zero conditional entropy:
$H_q(g \circ V \mid V) = 0$. -/
@[simp] theorem condEntQ_comp_self [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {g : Y → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntQ F (g ∘ V) V P = 0 := by
  rw [condEntQ_def, condEntropyRVReal_comp_self hg hV, zero_div]

/-- Data processing for conditional mutual information on the second argument:
$I_q(U; h \circ V \mid W) \le I_q(U; V \mid W)$. -/
theorem condMutQ_le_comp_right [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass X']
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    {h : Y → X'} (hh : Measurable h) :
    condMutQ F U (h ∘ V) W P ≤ condMutQ F U V W P := by
  rw [condMutQ_eq_cond_sub F hU (hh.comp_aemeasurable hV) hW,
    condMutQ_eq_cond_sub F hU hV hW]
  have hh_prod : Measurable (fun p : Y × Z ↦ (h p.1, p.2)) :=
    (hh.comp measurable_fst).prodMk measurable_snd
  have hdp := condEntQ_le_comp_right F hU (hV.prodMk hW) hh_prod
  have hcomp : (fun p : Y × Z ↦ (h p.1, p.2)) ∘ (fun ω ↦ (V ω, W ω)) =
      fun ω ↦ ((h ∘ V) ω, W ω) := rfl
  rw [hcomp] at hdp
  linarith

/-- Data processing for conditional mutual information on the first argument:
$I_q(h \circ U; V \mid W) \le I_q(U; V \mid W)$. -/
theorem condMutQ_le_comp_left [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass X']
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    {h : X → X'} (hh : Measurable h) :
    condMutQ F (h ∘ U) V W P ≤ condMutQ F U V W P := by
  rw [condMutQ_comm F (hh.comp_aemeasurable hU) hV hW, condMutQ_comm F hU hV hW]
  exact condMutQ_le_comp_right F hV hU hW hh

/-- Any two almost-everywhere equal random variables have the same base-`q` conditional entropy. -/
theorem condEntQ_congr_left {U U' : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : U =ᵐ[P] U') : condEntQ F U V P = condEntQ F U' V P := by
  have hpair : (fun ω ↦ (U ω, V ω)) =ᵐ[P] fun ω ↦ (U' ω, V ω) :=
    hU.mono fun ω h ↦ Prod.ext h rfl
  rw [condEntQ_def, condEntQ_def, condEntropyRVReal_def, condEntropyRVReal_def,
    Measure.map_congr hpair]

/-- Adding a deterministic function of `V` on the left of `V` leaves `condEntQ` unchanged. -/
theorem condEntQ_comp_right_pair_self [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) {g : Y → Z} (hg : Measurable g)
    (heq : ∀ ω, W ω = g (V ω)) :
    condEntQ F U (fun ω ↦ (W ω, V ω)) P = condEntQ F U V P := by
  refine le_antisymm (condEntQ_prod_right_le F hU hW hV) ?_
  have hfun : (fun ω ↦ (W ω, V ω)) = (fun y : Y ↦ (g y, y)) ∘ V := by
    funext ω; simp [heq ω]
  rw [hfun]
  exact condEntQ_le_comp_right F hU hV (hg.prodMk measurable_id)

/-- Adding a deterministic function of `V` on the right of `V` leaves `condEntQ` unchanged. -/
theorem condEntQ_comp_right_self_pair [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) {g : Y → Z} (hg : Measurable g)
    (heq : ∀ ω, W ω = g (V ω)) :
    condEntQ F U (fun ω ↦ (V ω, W ω)) P = condEntQ F U V P := by
  have hcomp : (fun ω ↦ (V ω, W ω)) = MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V ω) := rfl
  have hswap : condEntQ F U (fun ω ↦ (V ω, W ω)) P =
      condEntQ F U (fun ω ↦ (W ω, V ω)) P := by
    rw [hcomp, condEntQ_comp_equiv_right F MeasurableEquiv.prodComm hU (hW.prodMk hV)]
  rw [hswap]
  exact condEntQ_comp_right_pair_self F hU hV hW hg heq

/-- If $U = V$ almost everywhere under `P`, then $H_q(U \mid V) = 0$. -/
theorem condEntQ_eq_zero_of_ae_eq [MeasurableSingletonClass X] {U V : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (heq : U =ᵐ[P] V) :
    condEntQ F U V P = 0 := by
  rw [condEntQ_congr_left F heq]
  simpa only [Function.id_comp] using condEntQ_comp_self F (X := X) (Y := X) measurable_id
    (hU.congr heq)

/-- If $U = V$ pointwise, then $H_q(U \mid V) = 0$. -/
theorem condEntQ_eq_zero_of_eq [MeasurableSingletonClass X] {U V : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (heq : ∀ ω, U ω = V ω) :
    condEntQ F U V P = 0 :=
  condEntQ_eq_zero_of_ae_eq F hU (Filter.Eventually.of_forall heq)

/-- Conditional mutual information vanishes when the first argument is a measurable function
of the conditioning variable: $I_q(g \circ W; V \mid W) = 0$. -/
theorem condMutQ_eq_zero_of_comp_left [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {g : Z → X}
    {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutQ F (g ∘ W) V W P = 0 := by
  refine le_antisymm ?_ (condMutQ_nonneg F (hg.comp_aemeasurable hW) hV hW)
  calc
    condMutQ F (g ∘ W) V W P ≤ condEntQ F (g ∘ W) W P :=
      condMutQ_le_condEntQ_left F (hg.comp_aemeasurable hW) hV hW
    _ = 0 := condEntQ_comp_self F hg hW

/-- Conditional mutual information vanishes when the second argument is a measurable function
of the conditioning variable: $I_q(U; h \circ W \mid W) = 0$. -/
theorem condMutQ_eq_zero_of_comp_right [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {U : Ω → X} {h : Z → Y}
    {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hh : Measurable h) (hW : AEMeasurable W P) :
    condMutQ F U (h ∘ W) W P = 0 := by
  rw [condMutQ_comm F hU (hh.comp_aemeasurable hW) hW]
  exact condMutQ_eq_zero_of_comp_left F hh hU hW

/-- If `W` and `X` are independent under `P` and `g : Z → Y` is measurable, then
$I_q(W; X \mid g \circ W) = 0$. -/
theorem condMutQ_eq_zero_of_indepFun_comp [Field F] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {W : Ω → Z} {X : Ω → X}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW : AEMeasurable W P) (hX : AEMeasurable X P)
    (hind : W ⟂ᵢ[P] X) {g : Z → Y} (hg : Measurable g) :
    condMutQ F W X (g ∘ W) P = 0 := by
  have hgW := hg.comp_aemeasurable hW
  have h1 := condMutQ_eq_cond_sub_right F hW hX hgW
  have h2 := condEntQ_le_entQ F hX hgW
  have h3 := condEntQ_comp_right_self_pair F hX hW hgW hg fun _ ↦ rfl
  have h4 := (condEntQ_eq_entQ_iff F hX hW).mpr hind.symm
  linarith [condMutQ_nonneg F hW hX hgW]

end Properties

end Papers.arxiv_2204_11364
