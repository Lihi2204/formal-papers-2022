module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications",
   arXiv:2210.12040 (v1), https://arxiv.org/abs/2210.12040. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12040.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Source Coding and Semantic Fano Bounds (`arXiv:2210.12040v1`)

Formalization of the sound source-coding and semantic Fano theorems together with formal
refutations of the literal inequalities in Eqs. (15)-(17) of Thomas and Saad
(`arXiv:2210.12040v1`):

1. **Repaired context-aware coding bounds** (`theorem2_repaired_context_lower_bound`,
   `theorem2_repaired_context_upper_bound`, `theorem2_repaired_context_bounds`,
   `theorem2_context_entropy_le_marginal`, `theorem2_pmf_reduction_entropy_le`,
   `theorem2_signal_marginal_lower_bound`, `theorem2_repaired_esc_le_classical_upper_bound`):
   under uniquely decodable (resp. prefix-free) binary codes per context `c` (and injective
   context-aware signal encoders `enc c : W → U`), marginal and context-averaged codeword length
   is bounded below by `∑ c, π(c) H_2(p_Z(c))` and achieved below `∑ c, π(c) H_2(p_Z(c)) + 1`
   via Shannon ceiling lengths `⌈-log_2 π(z | c)⌉₊`, bounded above by the repaired classical
   entity-sum ceiling bound, while conditioning and semantic reduction reduce entropy
   (`H(Z | C) ≤ H(Z)` and `H(Φ(Z)) ≤ H(Z)`).
2. **Refutations of literal Eqs. (15)-(16)** (`theorem2_eq15_upper_bound_false`,
   `theorem2_eq16_upper_bound_false`, `theorem2_eq15_lower_bound_false_partial_pooling`): the
   omitted inner minus signs in the ceilings of Eqs. (15)-(16) make the upper bounds strictly
   less than optimal prefix-free expected length `1`, and partial pooling invalidates the Eq. (15)
   lower bound.
3. **Repaired classical and semantic Fano bounds** (`theorem3_classical_fano`,
   `theorem3_classical_fano_base2`, `theorem3_repaired_semantic_fano`,
   `theorem3_markov_data_processing`): Fano's bound on the classical alphabet `W` with `3 ≤ |W|`
   (in natural and base-2 logarithms) and on the nontrivial semantic range `Set.range H`, plus
   data-processing contraction `H(H ∘ Z | ZHat) ≤ H(Z | ZHat)` and Markov chain data processing
   `I(Φ; ZHat) ≤ I(Φ; Z)`.
4. **Refutations of literal Eq. (17)** (`theorem3_eq17_semantic_bound_false`,
   `theorem3_eq17_comparison_false`): omitting the `log 2` term and using `H(Z | ZHat)` in the
   numerator falsifies the literal semantic error lower bound on a strict copresheaf chain on
   `Fin 3`, and a noiseless classical channel violates the claimed comparison inequality.

## Source correspondence

- `main.tex` (`arXiv:2210.12040v1`):
  - `theorem_se_representation` (`main.tex:719-731`, Appendix E `main.tex:1214-1248`,
    Eqs. (15)-(16)): `theorem2_repaired_context_lower_bound`,
    `theorem2_repaired_context_upper_bound`, `theorem2_repaired_context_bounds`,
    `theorem2_context_entropy_le_marginal`, `theorem2_pmf_reduction_entropy_le`,
    `theorem2_signal_marginal_lower_bound`, `theorem2_repaired_esc_le_classical_upper_bound`,
    `theorem2_eq15_upper_bound_false`, `theorem2_eq16_upper_bound_false`,
    `theorem2_eq15_lower_bound_false_partial_pooling`.
  - `theorem_se_error` (`main.tex:736-749`, Appendix F `main.tex:1250-1266`, Eq. (17)):
    `theorem3_classical_fano`, `theorem3_classical_fano_base2`,
    `theorem3_repaired_semantic_fano`, `theorem3_markov_data_processing`,
    `theorem3_eq17_semantic_bound_false`, `theorem3_eq17_comparison_false`.

## Formalization notes

See `Papers/arxiv_2210_12040/README.md` (`## Formalization Notes`) for detailed discussion of
Eqs. (15)-(17).
-/

public section

namespace Papers.arxiv_2210_12040

open InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Repaired Context-Aware Source Coding Bounds -/

section RepairedTheorem2

/-- Context-averaged Shannon converse lower bound for any family of injective uniquely decodable
binary codes conditioned on communication context `c`. -/
theorem theorem2_repaired_context_lower_bound {C W : Type*} [Fintype C] [Fintype W]
    (pC : PMF C) (pZ : C → PMF W) (code : ∀ _ : C, W → List Bool)
    (hcode : ∀ c : C, IsUniquelyDecodableCode (code c)) :
    ∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c) ≤
      ∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) := by
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hle := (hcode c).pmfEntropyBase_le_expectedCodeLength (by simp) (pZ c)
  rw [Fintype.card_bool] at hle
  exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

/-- Existence of context-aware injective prefix-free binary codes realizing the Shannon ceiling
lengths and satisfying the strict `H + 1` expected-length upper bound. -/
theorem theorem2_repaired_context_upper_bound {C W : Type*} [Fintype C] [Fintype W]
    (pC : PMF C) (pZ : C → PMF W) (hpZ : ∀ c : C, ∀ z : W, pZ c z ≠ 0) :
    ∃ code : ∀ _ : C, W → List Bool,
      (∀ c : C, IsPrefixFreeCode (code c)) ∧
      (∀ c : C, ∀ z : W, (code c z).length = shannonCodeLength 2 (pZ c) z) ∧
      (∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) ≤
        ∑ c : C, (pC c).toReal *
          ∑ z : W, (pZ c z).toReal * (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ)) ∧
      (∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) <
        ∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c) + 1) := by
  have hex : ∀ c : C, ∃ code_c : W → List Bool, IsPrefixFreeCode code_c ∧
      (∀ z : W, (code_c z).length = shannonCodeLength 2 (pZ c) z) ∧
      expectedCodeLength (pZ c) (fun z ↦ (code_c z).length) < pmfEntropyBase 2 (pZ c) + 1 := by
    intro c
    obtain ⟨code_c, hpf, hlen, _, hlt⟩ :=
      exists_isPrefixFreeCode_shannon_bounds (A := Bool) (by simp) (hpZ c)
    rw [Fintype.card_bool] at hlen hlt
    exact ⟨code_c, hpf, hlen, hlt⟩
  let code : ∀ _ : C, W → List Bool := fun c ↦ Classical.choose (hex c)
  have hspec : ∀ c : C, IsPrefixFreeCode (code c) ∧
      (∀ z : W, (code c z).length = shannonCodeLength 2 (pZ c) z) ∧
      expectedCodeLength (pZ c) (fun z ↦ (code c z).length) < pmfEntropyBase 2 (pZ c) + 1 :=
    fun c ↦ Classical.choose_spec (hex c)
  refine ⟨code, fun c ↦ (hspec c).1, fun c z ↦ (hspec c).2.1 z, ?_, ?_⟩
  · refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [expectedCodeLength_def]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [(hspec c).2.1 z, shannonCodeLength_of_ne_zero 2 (hpZ c z)]; norm_num
  · obtain ⟨c₀, hc₀⟩ := pC.support_nonempty
    have hc₀_pos : 0 < (pC c₀).toReal :=
      ENNReal.toReal_pos ((pC.mem_support_iff c₀).mp hc₀) (pC.apply_ne_top c₀)
    have hsum_lt :
        ∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) <
          ∑ c : C, (pC c).toReal * (pmfEntropyBase 2 (pZ c) + 1) :=
      Finset.sum_lt_sum
        (fun c _ ↦ mul_le_mul_of_nonneg_left (hspec c).2.2.le ENNReal.toReal_nonneg)
        ⟨c₀, Finset.mem_univ c₀, mul_lt_mul_of_pos_left (hspec c₀).2.2 hc₀_pos⟩
    have hsplit :
        ∑ c : C, (pC c).toReal * (pmfEntropyBase 2 (pZ c) + 1) =
          (∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c)) + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, pC.sum_toReal_eq_one]
    exact hsum_lt.trans_eq hsplit

/-- Repaired context-aware source coding bounds: combines the uniquely decodable converse lower
bound with prefix-free Shannon ceiling achievability across contexts. -/
theorem theorem2_repaired_context_bounds {C W : Type*} [Fintype C] [Fintype W]
    (pC : PMF C) (pZ : C → PMF W) (hpZ : ∀ c : C, ∀ z : W, pZ c z ≠ 0) :
    (∀ code : ∀ _ : C, W → List Bool,
      (∀ c : C, IsUniquelyDecodableCode (code c)) →
      ∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c) ≤
        ∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length)) ∧
    (∃ code : ∀ _ : C, W → List Bool,
      (∀ c : C, IsPrefixFreeCode (code c)) ∧
      (∀ c : C, ∀ z : W, (code c z).length = shannonCodeLength 2 (pZ c) z) ∧
      (∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) ≤
        ∑ c : C, (pC c).toReal *
          ∑ z : W, (pZ c z).toReal * (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ)) ∧
      (∑ c : C, (pC c).toReal * expectedCodeLength (pZ c) (fun z ↦ (code c z).length) <
        ∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c) + 1)) :=
  ⟨fun code hcode ↦ theorem2_repaired_context_lower_bound pC pZ code hcode,
    theorem2_repaired_context_upper_bound pC pZ hpZ⟩

/-- Conditioning on context and applying a deterministic semantic reduction both reduce discrete
Shannon entropy: `H(Z | C) ≤ H(Z)` and `H(Φ(Z)) ≤ H(Z)`. -/
theorem theorem2_context_entropy_le_marginal {Ω C W S : Type*} [MeasurableSpace Ω]
    [Fintype C] [Fintype W] [Fintype S]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → W} {C_rv : Ω → C} (hZ : AEMeasurable Z P) (hC : AEMeasurable C_rv P)
    (Φ : W → S) (hΦ : Measurable Φ) :
    condEntropyRVReal Z C_rv P ≤ shannonEntropyRVReal Z P ∧
      shannonEntropyRVReal (Φ ∘ Z) P ≤ shannonEntropyRVReal Z P := by
  refine ⟨condEntropyRVReal_le_shannonEntropyRVReal hZ hC, ?_⟩
  have hmap_prob : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hpush : shannonEntropyRVReal (Φ ∘ Z) P =
      pmfShannonEntropyReal ((P.map Z).toPMF.map Φ) := by
    rw [shannonEntropyRVReal_def, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hZ]
    conv_lhs => rw [← (P.map Z).toPMF_toMeasure, PMF.toMeasure_map Φ (P.map Z).toPMF hΦ]
    exact shannonEntropyReal_toMeasure ((P.map Z).toPMF.map Φ)
  have hmarg : shannonEntropyRVReal Z P = pmfShannonEntropyReal (P.map Z).toPMF := by
    rw [shannonEntropyRVReal_def]
    conv_lhs => rw [← (P.map Z).toPMF_toMeasure]
    exact shannonEntropyReal_toMeasure (P.map Z).toPMF
  rw [hpush, hmarg]
  exact pmfShannonEntropyReal_map_le (P.map Z).toPMF Φ

/-- Deterministic state-space reduction does not increase Shannon entropy in nats or base 2 for
probability mass functions. -/
theorem theorem2_pmf_reduction_entropy_le {W S : Type*} [Fintype W] [Fintype S]
    (p : PMF W) (Φ : W → S) :
    pmfShannonEntropyReal (p.map Φ) ≤ pmfShannonEntropyReal p ∧
      pmfEntropyBase 2 (p.map Φ) ≤ pmfEntropyBase 2 p := by
  have hnat := pmfShannonEntropyReal_map_le p Φ
  refine ⟨hnat, ?_⟩
  rw [pmfEntropyBase_def, pmfEntropyBase_def]
  exact div_le_div_of_nonneg_right
    (by simpa [pmfShannonEntropyReal_def] using hnat) (Real.log_pos (by norm_num)).le

/-- Marginal signal expected codeword length lower bound: when context-aware deterministic
encoders `enc c : W → U` are injective on each context `c` and `codeU : U → List Bool` is
uniquely decodable, the expected codeword length under the marginal signal distribution
`pU = pC.bind fun c ↦ (pZ c).map (enc c)` is bounded below by the context-averaged conditional
entropy `∑ c, π(c) H_2(p_Z(c))` (`main.tex:723`, Eq. (15)). -/
theorem theorem2_signal_marginal_lower_bound {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (pC : PMF C) (pZ : C → PMF W) (enc : C → W → U)
    (henc : ∀ c : C, Function.Injective (enc c))
    (codeU : U → List Bool) (hcodeU : IsUniquelyDecodableCode codeU) :
    let pU : PMF U := pC.bind fun c ↦ (pZ c).map (enc c)
    ∑ c : C, (pC c).toReal * pmfEntropyBase 2 (pZ c) ≤
      expectedCodeLength pU (fun u ↦ (codeU u).length) := by
  intro pU
  classical
  have hcode : ∀ c : C, IsUniquelyDecodableCode (codeU ∘ enc c) := fun c ↦
    ⟨hcodeU.injective.comp (henc c), fun L₁ L₂ hL₁ hL₂ hflat ↦
      hcodeU.isUniquelyDecodable_range L₁ L₂
        (fun w hw ↦ Set.range_comp_subset_range (enc c) codeU (hL₁ w hw))
        (fun w hw ↦ Set.range_comp_subset_range (enc c) codeU (hL₂ w hw)) hflat⟩
  have hpU_toReal : ∀ u : U, (pU u).toReal =
      ∑ c : C, (pC c).toReal * ∑ z : W, if u = enc c z then (pZ c z).toReal else 0 := by
    intro u
    have hbind : pU u = ∑ c : C, pC c * ∑ z : W, if u = enc c z then pZ c z else 0 := by
      simp only [pU, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [hbind, ENNReal.toReal_sum fun c _ ↦ ENNReal.mul_ne_top (pC.apply_ne_top c)
      (ENNReal.sum_ne_top.mpr fun z _ ↦ by split_ifs <;> [exact (pZ c).apply_ne_top z; simp])]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun z _ ↦ by
      split_ifs <;> [exact (pZ c).apply_ne_top z; simp]]
    refine congrArg ((pC c).toReal * ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
    split_ifs <;> simp
  have hexp_eq : expectedCodeLength pU (fun u ↦ (codeU u).length) =
      ∑ c : C, (pC c).toReal *
        expectedCodeLength (pZ c) (fun z ↦ ((codeU ∘ enc c) z).length) := by
    rw [expectedCodeLength_def]
    simp_rw [hpU_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [expectedCodeLength_def]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply]
  exact (theorem2_repaired_context_lower_bound pC pZ (fun c ↦ codeU ∘ enc c) hcode).trans_eq
    hexp_eq.symm

/-- Context-averaged joint Shannon ceiling bound is at most the repaired classical worst-case
entity-sum ceiling bound (`main.tex:729-735`, Eq. (16) with restored minus sign). -/
theorem theorem2_repaired_esc_le_classical_upper_bound
    {C : Type*} [Fintype C] [Nonempty C]
    {N : ℕ} {W_k : Fin N → Type*} [∀ k, Fintype (W_k k)]
    (pC : PMF C) (pEnt : C → ∀ k : Fin N, PMF (W_k k))
    (hpEnt : ∀ c k s_k, pEnt c k s_k ≠ 0) :
    let pZ : C → PMF (∀ k, W_k k) := fun c ↦ PMF.pi (pEnt c)
    ∑ c : C, (pC c).toReal *
        ∑ z : ∀ k, W_k k, (pZ c z).toReal * (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun c : C ↦ ∑ z : ∀ k, W_k k, (pZ c z).toReal *
          ∑ k : Fin N, (⌈-Real.log (pEnt c k (z k)).toReal / Real.log 2⌉₊ : ℝ)) := by
  intro pZ
  have hceil_sum : ∀ (m : ℕ) (f : Fin m → ℝ), ⌈∑ k : Fin m, f k⌉₊ ≤ ∑ k : Fin m, ⌈f k⌉₊ := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hadd : ⌈f 0 + ∑ k : Fin m, f k.succ⌉₊ ≤ ⌈f 0⌉₊ + ⌈∑ k : Fin m, f k.succ⌉₊ :=
        Nat.ceil_le.mpr (by push_cast; exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _))
      exact hadd.trans (Nat.add_le_add_left (ih _) _)
  have hpt : ∀ (c : C) (z : ∀ k, W_k k),
      (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ) ≤
        ∑ k : Fin N, (⌈-Real.log (pEnt c k (z k)).toReal / Real.log 2⌉₊ : ℝ) := by
    intro c z
    have hpz_prod : (pZ c z).toReal = ∏ k : Fin N, (pEnt c k (z k)).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    have hne : ∀ k ∈ (Finset.univ : Finset (Fin N)), (pEnt c k (z k)).toReal ≠ 0 := fun k _ ↦
      (ENNReal.toReal_pos (hpEnt c k (z k)) ((pEnt c k).apply_ne_top (z k))).ne'
    have hlog_eq : -Real.log (pZ c z).toReal / Real.log 2 =
        ∑ k : Fin N, -Real.log (pEnt c k (z k)).toReal / Real.log 2 := by
      rw [hpz_prod, Real.log_prod hne, ← Finset.sum_neg_distrib, Finset.sum_div]
    rw [hlog_eq]
    exact_mod_cast hceil_sum N (fun k ↦ -Real.log (pEnt c k (z k)).toReal / Real.log 2)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun c : C ↦ ∑ z : ∀ k, W_k k, (pZ c z).toReal *
      ∑ k : Fin N, (⌈-Real.log (pEnt c k (z k)).toReal / Real.log 2⌉₊ : ℝ))
  have hc_le : ∀ c : C,
      ∑ z : ∀ k, W_k k, (pZ c z).toReal * (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ) ≤ M :=
    fun c ↦
      (Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (hpt c z) ENNReal.toReal_nonneg).trans
        (Finset.le_sup' (fun c' : C ↦ ∑ z : ∀ k, W_k k, (pZ c' z).toReal *
          ∑ k : Fin N, (⌈-Real.log (pEnt c' k (z k)).toReal / Real.log 2⌉₊ : ℝ))
          (Finset.mem_univ c))
  calc
    ∑ c : C, (pC c).toReal *
        ∑ z : ∀ k, W_k k, (pZ c z).toReal * (⌈-Real.log (pZ c z).toReal / Real.log 2⌉₊ : ℝ)
      ≤ ∑ c : C, (pC c).toReal * M :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hc_le c) ENNReal.toReal_nonneg
    _ = (∑ c : C, (pC c).toReal) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [pC.sum_toReal_eq_one, one_mul]

end RepairedTheorem2

/-! ### 2. Refutations of Literal Eqs. (15) and (16) -/

section RefutationsTheorem2

private noncomputable def finTwoPMF (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    PMF (Fin 2) :=
  PMF.ofFintype (fun i ↦ if i = 0 then ENNReal.ofReal a else ENNReal.ofReal b) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : (1 : Fin 2) ≠ 0) h),
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one])

private lemma finTwoPMF_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (finTwoPMF a b ha hb hab 0).toReal = a := by
  simp [finTwoPMF, ENNReal.toReal_ofReal ha]

private lemma finTwoPMF_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (finTwoPMF a b ha hb hab 1).toReal = b := by
  simp [finTwoPMF, ENNReal.toReal_ofReal hb]

private lemma finTwoPMF_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (i : Fin 2) : finTwoPMF a b ha.le hb.le hab i ≠ 0 := by
  fin_cases i <;> simp [finTwoPMF, ha, hb]

private lemma finTwoCode_isPrefixFree :
    IsPrefixFreeCode (fun i : Fin 2 ↦ if i = 0 then [false] else [true]) := by
  refine isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at ht ⊢

private lemma expectedCodeLength_ge_one_of_isUniquelyDecodable {W : Type*} [Fintype W]
    (p : PMF W) {code : W → List Bool} (hcode : IsUniquelyDecodableCode code) :
    1 ≤ expectedCodeLength p (fun z ↦ (code z).length) := by
  rw [expectedCodeLength_def]
  calc (1 : ℝ) = ∑ z : W, (p z).toReal * 1 := by simp [p.sum_toReal_eq_one]
    _ ≤ ∑ z : W, (p z).toReal * ((code z).length : ℝ) := by
      refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast List.length_pos_of_ne_nil (hcode.ne_nil z)

private lemma logb_two_one_half : Real.logb 2 (1 / 2) = -1 := by
  rw [Real.logb, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, Real.log_zpow]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]; norm_num

private lemma logb_two_one_quarter : Real.logb 2 (1 / 4) = -2 := by
  rw [Real.logb, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]; norm_num

private lemma logb_two_three_quarters : Real.logb 2 (3 / 4) ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hlt1 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have hlt2 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
    (by norm_num : (3 / 4 : ℝ) < 1)
  rw [logb_two_one_half] at hlt1
  rw [Real.logb_one] at hlt2
  exact ⟨hlt1, hlt2⟩

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith

private lemma log_three_quarters_bounds : Real.log (3 / 4) ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 1) (by norm_num)]
    exact exp_one_gt_two
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr (hexp_neg1.trans (by norm_num)),
    Real.log_neg (by norm_num) (by norm_num)⟩

private lemma log_one_quarter_bounds : Real.log (1 / 4) ∈ Set.Ioo (-2 : ℝ) (-1 : ℝ) := by
  have hexp_gt2 := exp_one_gt_two
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq,
      inv_eq_one_div, one_div_lt_one_div (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
    nlinarith
  have hexp_neg1 : (1 / 4 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (by norm_num) (Real.exp_pos 1)]
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_neg2,
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_neg1⟩

private lemma log_one_half_bounds : Real.log (1 / 2) ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 1) (by norm_num)]
    exact exp_one_gt_two
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_neg1,
    Real.log_neg (by norm_num) (by norm_num)⟩

/-- Refutation of the literal upper bound in Eq. (15): omitting the inner minus sign inside the
ceiling yields `1 / 2` in base 2 and `1 / 4` in natural logarithms on `(3/4, 1/4)`, both strictly
below the optimal prefix-free expected length `1`. -/
theorem theorem2_eq15_upper_bound_false :
    ∃ (pC : PMF Unit) (pZ : Unit → PMF (Fin 2)) (code : Fin 2 → List Bool),
      (∀ c : Unit, ∀ z : Fin 2, pZ c z ≠ 0) ∧
      IsPrefixFreeCode code ∧ IsUniquelyDecodableCode code ∧
      expectedCodeLength (pZ ()) (fun z ↦ (code z).length) = 1 ∧
      (∀ code' : Fin 2 → List Bool, IsUniquelyDecodableCode code' →
        1 ≤ expectedCodeLength (pZ ()) (fun z ↦ (code' z).length)) ∧
      (-∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.logb 2 (pZ c z).toReal⌉ : ℝ) = 1 / 2) ∧
      (-∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.logb 2 (pZ c z).toReal⌉ : ℝ) <
        expectedCodeLength (pZ ()) (fun z ↦ (code z).length)) ∧
      (-∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.log (pZ c z).toReal⌉ : ℝ) = 1 / 4) ∧
      (-∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.log (pZ c z).toReal⌉ : ℝ) <
        expectedCodeLength (pZ ()) (fun z ↦ (code z).length)) := by
  let pC : PMF Unit := PMF.pure ()
  let p0 : PMF (Fin 2) := finTwoPMF (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let pZ : Unit → PMF (Fin 2) := fun _ ↦ p0
  let code : Fin 2 → List Bool := fun i ↦ if i = 0 then [false] else [true]
  have hp0_ne : ∀ z : Fin 2, p0 z ≠ 0 :=
    finTwoPMF_ne_zero (by norm_num) (by norm_num) (by norm_num)
  have hpf : IsPrefixFreeCode code := finTwoCode_isPrefixFree
  have hud : IsUniquelyDecodableCode code := hpf.isUniquelyDecodableCode
  have hlen1 : expectedCodeLength p0 (fun z ↦ (code z).length) = 1 := by
    rw [expectedCodeLength_def, Fin.sum_univ_two]
    simp [code, p0, finTwoPMF_zero, finTwoPMF_one]; norm_num
  have hpz0 : (p0 0).toReal = 3 / 4 := finTwoPMF_zero (by norm_num) (by norm_num) (by norm_num)
  have hpz1 : (p0 1).toReal = 1 / 4 := finTwoPMF_one (by norm_num) (by norm_num) (by norm_num)
  have hclb0 : ⌈Real.logb 2 (3 / 4)⌉ = 0 := Int.ceil_eq_iff.mpr
    ⟨by linarith [logb_two_three_quarters.1], by linarith [logb_two_three_quarters.2]⟩
  have hclb1 : ⌈Real.logb 2 (1 / 4)⌉ = -2 := Int.ceil_eq_iff.mpr
    ⟨by linarith [logb_two_one_quarter], by linarith [logb_two_one_quarter]⟩
  have hcl0 : ⌈Real.log (3 / 4)⌉ = 0 := Int.ceil_eq_iff.mpr
    ⟨by linarith [log_three_quarters_bounds.1], by linarith [log_three_quarters_bounds.2]⟩
  have hcl1 : ⌈Real.log (1 / 4)⌉ = -1 := Int.ceil_eq_iff.mpr
    ⟨by linarith [log_one_quarter_bounds.1], by linarith [log_one_quarter_bounds.2]⟩
  have hrhs_logb :
      -∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.logb 2 (pZ c z).toReal⌉ : ℝ) = 1 / 2 := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pC,
      PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, pZ, Fin.sum_univ_two, hpz0, hpz1,
      hclb0, hclb1]
    norm_num
  have hrhs_log :
      -∑ c : Unit, (pC c).toReal *
          ∑ z : Fin 2, (pZ c z).toReal * (⌈Real.log (pZ c z).toReal⌉ : ℝ) = 1 / 4 := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pC,
      PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, pZ, Fin.sum_univ_two, hpz0, hpz1,
      hcl0, hcl1]
    norm_num
  refine ⟨pC, pZ, code, fun _ z ↦ hp0_ne z, hpf, hud, hlen1,
    fun _ h ↦ expectedCodeLength_ge_one_of_isUniquelyDecodable p0 h,
    hrhs_logb, ?_, hrhs_log, ?_⟩
  · rw [hrhs_logb, hlen1]; norm_num
  · rw [hrhs_log, hlen1]; norm_num

/-- Refutation of the literal upper bound in Eq. (16): omitting the minus sign inside the
ceilings makes every ceiling nonpositive (`≤ 0`) on `(1/2, 1/2)`, strictly below optimal
prefix-free expected length `1`. -/
theorem theorem2_eq16_upper_bound_false :
    ∃ (pZ : Unit → PMF (Fin 2)) (code : Fin 2 → List Bool),
      (∀ c : Unit, ∀ z : Fin 2, pZ c z ≠ 0) ∧
      IsPrefixFreeCode code ∧ IsUniquelyDecodableCode code ∧
      expectedCodeLength (pZ ()) (fun z ↦ (code z).length) = 1 ∧
      (∀ code' : Fin 2 → List Bool, IsUniquelyDecodableCode code' →
        1 ≤ expectedCodeLength (pZ ()) (fun z ↦ (code' z).length)) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.log (pZ c s).toReal⌉ : ℝ)) = 0) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.log (pZ c s).toReal⌉ : ℝ)) <
        expectedCodeLength (pZ ()) (fun z ↦ (code z).length)) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.logb 2 (pZ c s).toReal⌉ : ℝ)) = -1) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.logb 2 (pZ c s).toReal⌉ : ℝ)) <
        expectedCodeLength (pZ ()) (fun z ↦ (code z).length)) := by
  let p0 : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let pZ : Unit → PMF (Fin 2) := fun _ ↦ p0
  let code : Fin 2 → List Bool := fun i ↦ if i = 0 then [false] else [true]
  have hp0_ne : ∀ z : Fin 2, p0 z ≠ 0 := fun z ↦ by simp [p0, PMF.uniformFintype_apply]
  have hpf : IsPrefixFreeCode code := finTwoCode_isPrefixFree
  have hud : IsUniquelyDecodableCode code := hpf.isUniquelyDecodableCode
  have hpz : ∀ z : Fin 2, (p0 z).toReal = 1 / 2 := fun z ↦ by simp [p0, PMF.uniformFintype_apply]
  have hlen1 : expectedCodeLength p0 (fun z ↦ (code z).length) = 1 := by
    rw [expectedCodeLength_def, Fin.sum_univ_two]; simp [code, hpz]; norm_num
  have hcl : ⌈Real.log (1 / 2)⌉ = 0 := Int.ceil_eq_iff.mpr
    ⟨by linarith [log_one_half_bounds.1], by linarith [log_one_half_bounds.2]⟩
  have hclb : ⌈Real.logb 2 (1 / 2)⌉ = -1 := Int.ceil_eq_iff.mpr
    ⟨by linarith [logb_two_one_half], by linarith [logb_two_one_half]⟩
  have hsup_unit : ∀ f : Unit → ℝ, Finset.univ.sup' Finset.univ_nonempty f = f () := fun f ↦
    le_antisymm (Finset.sup'_le _ _ fun u _ ↦ by cases u; exact le_rfl)
      (Finset.le_sup' f (Finset.mem_univ ()))
  have hsup_log :
      Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.log (pZ c s).toReal⌉ : ℝ)) = 0 := by
    rw [hsup_unit]
    simp only [Fin.sum_univ_two, Finset.sum_singleton, pZ, hpz, hcl]
    norm_num
  have hsup_logb :
      Finset.univ.sup' Finset.univ_nonempty (fun c : Unit ↦
        ∑ z : Fin 2, (pZ c z).toReal *
          ∑ s ∈ ({z} : Finset (Fin 2)), (⌈Real.logb 2 (pZ c s).toReal⌉ : ℝ)) = -1 := by
    rw [hsup_unit]
    simp only [Fin.sum_univ_two, Finset.sum_singleton, pZ, hpz, hclb, Int.cast_neg, Int.cast_one]
    norm_num
  refine ⟨pZ, code, fun _ z ↦ hp0_ne z, hpf, hud, hlen1,
    fun _ h ↦ expectedCodeLength_ge_one_of_isUniquelyDecodable p0 h,
    hsup_log, ?_, hsup_logb, ?_⟩
  · rw [hsup_log, hlen1]; norm_num
  · rw [hsup_logb, hlen1]; norm_num

/-- Refutation of the Eq. (15) lower bound under partial pooling: merging two states of a uniform
distribution on `Fin 3` into `Fin 2` via `SignalingGame.IsPartialPoolingPolicy` allows a
prefix-free binary code on `U` of expected length `1 < Real.logb 2 3` (and `< Real.log 3`). -/
theorem theorem2_eq15_lower_bound_false_partial_pooling :
    ∃ (p : PMF (Fin 3)) (f : Fin 3 → Fin 2) (πs : Fin 3 → Fin 2 → ℝ)
      (codeU : Fin 2 → List Bool),
      (∀ z : Fin 3, p z ≠ 0) ∧
      IsValidSpeakerPolicy πs ∧
      SignalingGame.IsPartialPoolingPolicy πs ∧
      IsPrefixFreeCode codeU ∧ IsUniquelyDecodableCode codeU ∧
      expectedCodeLength (p.map f) (fun u ↦ (codeU u).length) = 1 ∧
      (∑ z : Fin 3, (p z).toReal * ((codeU (f z)).length : ℝ) = 1) ∧
      pmfEntropyBase 2 p = Real.logb 2 3 ∧
      pmfShannonEntropyReal p = Real.log 3 ∧
      expectedCodeLength (p.map f) (fun u ↦ (codeU u).length) < pmfEntropyBase 2 p ∧
      expectedCodeLength (p.map f) (fun u ↦ (codeU u).length) < pmfShannonEntropyReal p := by
  let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let f : Fin 3 → Fin 2 := fun z ↦ if z = 0 then 0 else 1
  let πs : Fin 3 → Fin 2 → ℝ := fun z u ↦ if u = f z then 1 else 0
  let codeU : Fin 2 → List Bool := fun i ↦ if i = 0 then [false] else [true]
  have hp_ne : ∀ z : Fin 3, p z ≠ 0 := fun z ↦ by simp [p, PMF.uniformFintype_apply]
  have hvalid : IsValidSpeakerPolicy πs := by
    rw [isValidSpeakerPolicy_iff]; intro z
    refine isProbDist_iff.mpr ⟨fun u ↦ by dsimp [πs]; split_ifs <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]; dsimp [πs, f]; fin_cases z <;> simp
  have hnot_pool : ¬ SignalingGame.IsPoolingPolicy πs := by
    rw [SignalingGame.isPoolingPolicy_def]; rintro ⟨u₀, hu₀⟩
    have h0 := hu₀ 0; have h1 := hu₀ 1
    dsimp [πs, f] at h0 h1
    fin_cases u₀
    · norm_num at h1
    · norm_num at h0
  have hpart : SignalingGame.IsPartialPoolingPolicy πs := by
    rw [SignalingGame.isPartialPoolingPolicy_def]
    exact ⟨by decide, hnot_pool, f, fun z ↦ by simp [πs]⟩
  have hpf : IsPrefixFreeCode codeU := finTwoCode_isPrefixFree
  have hud : IsUniquelyDecodableCode codeU := hpf.isUniquelyDecodableCode
  have hlen_map : expectedCodeLength (p.map f) (fun u ↦ (codeU u).length) = 1 := by
    have hconst : (fun u : Fin 2 ↦ (codeU u).length) = fun _ ↦ 1 := by
      funext u; fin_cases u <;> simp [codeU]
    rw [hconst, expectedCodeLength_const]; norm_num
  have hlen_z : ∑ z : Fin 3, (p z).toReal * ((codeU (f z)).length : ℝ) = 1 := by
    have hconst : ∀ z : Fin 3, ((codeU (f z)).length : ℝ) = 1 := fun z ↦ by
      fin_cases z <;> simp [codeU, f]
    simp_rw [hconst, mul_one, p.sum_toReal_eq_one]
  have hent_nat : pmfShannonEntropyReal p = Real.log 3 := by
    simpa [Fintype.card_fin] using (pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl
  have hent_base : pmfEntropyBase 2 p = Real.logb 2 3 := by
    rw [pmfEntropyBase_def, show (∑ z : Fin 3, Real.negMulLog (p z).toReal) =
        pmfShannonEntropyReal p from rfl, hent_nat, Real.logb]
    norm_num
  have hlt_base : 1 < Real.logb 2 3 := by
    rw [Real.logb, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt_nat : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))
  refine ⟨p, f, πs, codeU, hp_ne, hvalid, hpart, hpf, hud, hlen_map, hlen_z,
    hent_base, hent_nat, ?_, ?_⟩
  · rw [hlen_map, hent_base]; exact hlt_base
  · rw [hlen_map, hent_nat]; exact hlt_nat

end RefutationsTheorem2

/-! ### 3. Repaired Classical and Semantic Fano Bounds -/

section RepairedTheorem3

/-- Classical Fano error probability lower bound on a finite alphabet `W` with `3 ≤ |W|`. -/
theorem theorem3_classical_fano {Ω W : Type*} [MeasurableSpace Ω] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (hcard : 3 ≤ Fintype.card W)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_c ZHat_c : Ω → W}
    (hZc : AEMeasurable Z_c P) (hZHatc : AEMeasurable ZHat_c P) :
    (condEntropyRVReal Z_c ZHat_c P - Real.log 2) / Real.log ((Fintype.card W : ℝ) - 1) ≤
      P.real {ω | ZHat_c ω ≠ Z_c ω} :=
  div_log_card_sub_one_le_error hcard hZc hZHatc measurable_id

/-- Conditional entropy on a finite measurable singleton space is invariant under embedding via
an injective map. -/
private lemma condEntropyRVReal_comp_inj {Ω A B Y : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [Fintype Y]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → A} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {j : A → B} (hj : Function.Injective j) :
    condEntropyRVReal (j ∘ U) V P = condEntropyRVReal U V P := by
  classical
  have hj_meas : Measurable j := Measurable.of_discrete
  have hfst : shannonEntropyRVReal (fun ω ↦ (j (U ω), V ω)) P =
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def]
    have hmap : P.map (fun ω ↦ (j (U ω), V ω)) =
        ((P.map (fun ω ↦ (U ω, V ω))).toPMF.map (Prod.map j id)).toMeasure := by
      rw [← PMF.toMeasure_map (Prod.map j id) _ Measurable.of_discrete,
        (P.map (fun ω ↦ (U ω, V ω))).toPMF_toMeasure,
        AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable (hU.prodMk hV)]
      rfl
    rw [hmap, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective _ (hj.prodMap Function.injective_id)]
    conv_rhs => rw [← (P.map (fun ω ↦ (U ω, V ω))).toPMF_toMeasure, shannonEntropyReal_toMeasure]
  have h1 := shannonEntropyRVReal_prod_eq_right (hj_meas.comp_aemeasurable hU) hV
  have h2 := shannonEntropyRVReal_prod_eq_right hU hV
  change shannonEntropyRVReal (fun ω ↦ (j (U ω), V ω)) P =
    shannonEntropyRVReal V P + condEntropyRVReal (j ∘ U) V P at h1
  linarith

/-- Repaired semantic Fano bound and semantic data-processing contraction: for any semantic
support map `H : W → Finset W` assuming at least two distinct semantic sets, the semantic range
`Set.range H` has cardinality `2 ≤ |Set.range H| ≤ |W|`, satisfies the affine semantic Fano
bound `H(H(Z) | ZHat) - log 2 ≤ S_e * log(|W| - 1)`, and satisfies
`H(H ∘ Z | ZHat) ≤ H(Z | ZHat)`. -/
theorem theorem3_repaired_semantic_fano {Ω W : Type*} [MeasurableSpace Ω] [Fintype W]
    [DecidableEq W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z ZHat : Ω → W} (hZ : AEMeasurable Z P) (hZHat : AEMeasurable ZHat P)
    (H : W → Finset W) (hH : ∃ z₁ z₂ : W, H z₁ ≠ H z₂) :
    (2 ≤ Fintype.card (Set.range H) ∧ Fintype.card (Set.range H) ≤ Fintype.card W) ∧
    (condEntropyRVReal (fun ω ↦ (⟨H (Z ω), ⟨Z ω, rfl⟩⟩ : Set.range H)) ZHat P - Real.log 2 ≤
      P.real {ω | H (ZHat ω) ≠ H (Z ω)} * Real.log ((Fintype.card W : ℝ) - 1)) ∧
    (condEntropyRVReal (H ∘ Z) ZHat P =
      condEntropyRVReal (fun ω ↦ (⟨H (Z ω), ⟨Z ω, rfl⟩⟩ : Set.range H)) ZHat P) ∧
    (condEntropyRVReal (H ∘ Z) ZHat P ≤ condEntropyRVReal Z ZHat P) := by
  let S := Set.range H
  let semZ : Ω → S := fun ω ↦ ⟨H (Z ω), ⟨Z ω, rfl⟩⟩
  let gHat : W → S := fun zHat ↦ ⟨H zHat, ⟨zHat, rfl⟩⟩
  have hS_nontriv : Nontrivial S := by
    obtain ⟨z₁, z₂, hne⟩ := hH
    exact ⟨⟨⟨H z₁, ⟨z₁, rfl⟩⟩, ⟨H z₂, ⟨z₂, rfl⟩⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hS_ge2 : 2 ≤ Fintype.card S := Fintype.one_lt_card
  have hS_le : Fintype.card S ≤ Fintype.card W :=
    Fintype.card_le_of_surjective gHat fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩
  have hgHat_meas : Measurable gHat := Measurable.of_discrete
  have hsemZ_meas : AEMeasurable semZ P := hgHat_meas.comp_aemeasurable hZ
  have herr_eq : {ω | gHat (ZHat ω) ≠ semZ ω} = {ω | H (ZHat ω) ≠ H (Z ω)} := by
    ext ω; simp [gHat, semZ, Subtype.ext_iff]
  have hfano_S := condEntropyRVReal_le_binEntropy_add_mul_log hS_ge2 hsemZ_meas hZHat hgHat_meas
  rw [herr_eq] at hfano_S
  have hbin : Real.binEntropy (P.real {ω | H (ZHat ω) ≠ H (Z ω)}) ≤ Real.log 2 :=
    Real.binEntropy_le_log_two
  have hS_sub_pos : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS_ge2
    linarith
  have hS_sub_le : (Fintype.card S : ℝ) - 1 ≤ (Fintype.card W : ℝ) - 1 := by
    have : (Fintype.card S : ℝ) ≤ Fintype.card W := by exact_mod_cast hS_le
    linarith
  have hmul_le :
      P.real {ω | H (ZHat ω) ≠ H (Z ω)} * Real.log ((Fintype.card S : ℝ) - 1) ≤
        P.real {ω | H (ZHat ω) ≠ H (Z ω)} * Real.log ((Fintype.card W : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hS_sub_pos hS_sub_le) measureReal_nonneg
  have hfano_bound :
      condEntropyRVReal semZ ZHat P - Real.log 2 ≤
        P.real {ω | H (ZHat ω) ≠ H (Z ω)} * Real.log ((Fintype.card W : ℝ) - 1) := by
    linarith
  have hEq : condEntropyRVReal (H ∘ Z) ZHat P = condEntropyRVReal semZ ZHat P := by
    change condEntropyRVReal (Subtype.val ∘ semZ) ZHat P = condEntropyRVReal semZ ZHat P
    exact condEntropyRVReal_comp_inj hsemZ_meas hZHat Subtype.val_injective
  have hDPI : condEntropyRVReal (H ∘ Z) ZHat P ≤ condEntropyRVReal Z ZHat P := by
    have hH_meas : Measurable H := Measurable.of_discrete
    have h1 := shannonEntropyRVReal_prod_eq_right (hH_meas.comp_aemeasurable hZ) hZHat
    have h2 := shannonEntropyRVReal_prod_eq_right hZ hZHat
    have hcomp : shannonEntropyRVReal (fun ω ↦ ((H ∘ Z) ω, ZHat ω)) P ≤
        shannonEntropyRVReal (fun ω ↦ (Z ω, ZHat ω)) P := by
      change shannonEntropyRVReal ((Prod.map H id) ∘ fun ω ↦ (Z ω, ZHat ω)) P ≤
        shannonEntropyRVReal (fun ω ↦ (Z ω, ZHat ω)) P
      exact shannonEntropyRVReal_comp_le (hZ.prodMk hZHat) Measurable.of_discrete
    linarith
  exact ⟨⟨hS_ge2, hS_le⟩, hfano_bound, hEq, hDPI⟩

/-- Base-2 classical Fano error probability lower bound on a finite alphabet `W` with `3 ≤ |W|`.
-/
theorem theorem3_classical_fano_base2 {Ω W : Type*} [MeasurableSpace Ω] [Fintype W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (hcard : 3 ≤ Fintype.card W)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_c ZHat_c : Ω → W}
    (hZc : AEMeasurable Z_c P) (hZHatc : AEMeasurable ZHat_c P) :
    ((condEntropyRVReal Z_c ZHat_c P / Real.log 2) - 1) /
        Real.logb 2 ((Fintype.card W : ℝ) - 1) ≤
      P.real {ω | ZHat_c ω ≠ Z_c ω} := by
  have hc : (3 : ℝ) ≤ Fintype.card W := by exact_mod_cast hcard
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogW : Real.log ((Fintype.card W : ℝ) - 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have heq :
      ((condEntropyRVReal Z_c ZHat_c P / Real.log 2) - 1) /
          Real.logb 2 ((Fintype.card W : ℝ) - 1) =
        (condEntropyRVReal Z_c ZHat_c P - Real.log 2) / Real.log ((Fintype.card W : ℝ) - 1) := by
    rw [Real.logb]
    field_simp [hlog2, hlogW]
  exact heq.trans_le (theorem3_classical_fano hcard hZc hZHatc)

/-- Markov chain Data Processing Inequality (`main.tex:1254-1256`): if `Φ` and `ZHat` are
conditionally independent given `Z` (`condMutualInfoRVReal Φ ZHat Z P = 0`), then
`I(Φ; ZHat) ≤ I(Φ; Z)`. -/
theorem theorem3_markov_data_processing {Ω S W W' : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype W] [Fintype W']
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace W'] [MeasurableSingletonClass W']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : Ω → S} {Z : Ω → W} {ZHat : Ω → W'}
    (hΦ : AEMeasurable Φ P) (hZ : AEMeasurable Z P) (hZHat : AEMeasurable ZHat P)
    (hMarkov : condMutualInfoRVReal Φ ZHat Z P = 0) :
    (mutualInfoRV Φ ZHat P).toReal ≤ (mutualInfoRV Φ Z P).toReal := by
  have hmi1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hΦ hZHat
  have hmi2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hΦ hZ
  have hcmi := condMutualInfoRVReal_eq_cond_sub hΦ hZHat hZ
  have hswap : condEntropyRVReal Φ (fun ω ↦ (ZHat ω, Z ω)) P =
      condEntropyRVReal Φ (fun ω ↦ (Z ω, ZHat ω)) P := by
    change condEntropyRVReal Φ (MeasurableEquiv.prodComm ∘ fun ω ↦ (Z ω, ZHat ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hΦ (hZ.prodMk hZHat)
  have hle := condEntropyRVReal_prod_right_le hΦ hZ hZHat
  linarith

end RepairedTheorem3

/-! ### 4. Refutations of Literal Eq. (17) -/

section RefutationsTheorem3

private noncomputable def eq17PMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ≥0∞) else 1 / 4) (by
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have h22 : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      rw [one_div, one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
    rw [add_assoc, h22, one_div, ENNReal.inv_two_add_inv_two])

private lemma eq17PMF_toReal_zero : (eq17PMF 0).toReal = 1 / 2 := by simp [eq17PMF]

private lemma eq17PMF_toReal_one : (eq17PMF 1).toReal = 1 / 4 := by
  change ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4; norm_num

private lemma eq17PMF_toReal_two : (eq17PMF 2).toReal = 1 / 4 := by
  change ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4; norm_num

private lemma eq17PMF_shannonEntropyReal :
    pmfShannonEntropyReal eq17PMF = (3 / 2) * Real.log 2 := by
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, eq17PMF_toReal_zero, eq17PMF_toReal_one,
    eq17PMF_toReal_two]
  have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  simp only [Real.negMulLog_def, hlog2, hlog4]; ring

private noncomputable def eq17CondProb (x y : Fin 3) : ℝ :=
  if x ≤ y then 1 / ((3 - x.val : ℕ) : ℝ) else 0

private lemma eq17CondProb_isProbDist (x : Fin 3) : IsProbDist (eq17CondProb x) := by
  refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · dsimp [eq17CondProb]; split_ifs <;> positivity
  · rw [Fin.sum_univ_three]; fin_cases x <;> simp [eq17CondProb] <;> norm_num

private lemma eq17_three_log2_div_two_log3_gt_half :
    (1 / 2 : ℝ) < (3 * Real.log 2) / (2 * Real.log 3) := by
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  have hlog_lt : Real.log (3 : ℝ) < 3 * Real.log (2 : ℝ) := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 3) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Refutation of the literal semantic Fano bound in Eq. (17): on `(Fin 3, (1/2, 1/4, 1/4))`
with a strict copresheaf support chain `H 0 = {0, 1, 2}`, `H 1 = {1, 2}`, `H 2 = {2}` and
constant estimator `ZHat ≡ 0`, the semantic error set `E` vanishes identically
(`H(E | ZHat) = 0`), while `(H(Z | ZHat) - H(E | ZHat)) / log 3 = (3 log 2) / (2 log 3) >
1 / 2 = S_e` in both natural and base-2 logarithms. -/
theorem theorem3_eq17_semantic_bound_false :
    ∃ (P : ProbabilityMeasure (Fin 3)) (condProb : Fin 3 → Fin 3 → ℝ)
      (H : Fin 3 → Finset (Fin 3)) (Z ZHat : Fin 3 → Fin 3) (E : Fin 3 → Finset (Fin 3)),
      (∀ x : Fin 3, IsProbDist (condProb x)) ∧
      H = copresheafSupport (· ≤ ·) condProb ∧
      H 0 = {0, 1, 2} ∧ H 1 = {1, 2} ∧ H 2 = {2} ∧
      Z = id ∧ ZHat = (fun _ ↦ 0) ∧
      (∀ ω : Fin 3, E ω = H (Z ω) \ (H (Z ω) ∩ H (ZHat ω))) ∧
      (P : Measure (Fin 3)).real {0} = 1 / 2 ∧
      (P : Measure (Fin 3)).real {1} = 1 / 4 ∧
      (P : Measure (Fin 3)).real {2} = 1 / 4 ∧
      (∀ ω : Fin 3, E ω = ∅) ∧
      (P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} = 1 / 2 ∧
      condEntropyRVReal E ZHat (P : Measure (Fin 3)) = 0 ∧
      condEntropyRVReal Z ZHat (P : Measure (Fin 3)) = (3 / 2) * Real.log 2 ∧
      (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3)) =
        (3 * Real.log 2) / (2 * Real.log 3) ∧
      ((P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3))) ∧
      ((P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) / Real.log 2 -
          condEntropyRVReal E ZHat (P : Measure (Fin 3)) / Real.log 2) /
          Real.logb 2 (Fintype.card (Fin 3))) := by
  let P : ProbabilityMeasure (Fin 3) := ⟨eq17PMF.toMeasure, inferInstance⟩
  let H : Fin 3 → Finset (Fin 3) := copresheafSupport (· ≤ ·) eq17CondProb
  let Z : Fin 3 → Fin 3 := id
  let ZHat : Fin 3 → Fin 3 := fun _ ↦ 0
  let E : Fin 3 → Finset (Fin 3) := fun ω ↦ H (Z ω) \ (H (Z ω) ∩ H (ZHat ω))
  have hP0 : (P : Measure (Fin 3)).real {0} = 1 / 2 := by
    change eq17PMF.toMeasure.real {0} = 1 / 2
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact eq17PMF_toReal_zero
  have hP1 : (P : Measure (Fin 3)).real {1} = 1 / 4 := by
    change eq17PMF.toMeasure.real {1} = 1 / 4
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact eq17PMF_toReal_one
  have hP2 : (P : Measure (Fin 3)).real {2} = 1 / 4 := by
    change eq17PMF.toMeasure.real {2} = 1 / 4
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact eq17PMF_toReal_two
  have hH0 : H 0 = {0, 1, 2} := by
    ext y; simp only [H, mem_copresheafSupport, eq17CondProb, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases y <;> simp
  have hH1 : H 1 = {1, 2} := by
    ext y; simp only [H, mem_copresheafSupport, eq17CondProb, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases y <;> simp
  have hH2 : H 2 = {2} := by
    ext y; simp only [H, mem_copresheafSupport, eq17CondProb, Finset.mem_singleton]
    fin_cases y <;> simp
  have hE_empty : ∀ ω : Fin 3, E ω = ∅ := by
    intro ω; dsimp [E, Z, ZHat]; fin_cases ω
    · change H 0 \ (H 0 ∩ H 0) = ∅; rw [hH0]; decide
    · change H 1 \ (H 1 ∩ H 0) = ∅; rw [hH0, hH1]; decide
    · change H 2 \ (H 2 ∩ H 0) = ∅; rw [hH0, hH2]; decide
  have hSe_set : {ω : Fin 3 | H (ZHat ω) ≠ H (Z ω)} = {1, 2} := by
    ext ω; dsimp [Z, ZHat]; fin_cases ω
    · change H 0 ≠ H 0 ↔ _; simp
    · change H 0 ≠ H 1 ↔ _; simp [hH0, hH1]
    · change H 0 ≠ H 2 ↔ _; rw [hH0, hH2, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
  have hSe : (P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} = 1 / 2 := by
    rw [hSe_set, Measure.real, show ({1, 2} : Set (Fin 3)) = {1} ∪ {2} from rfl,
      measure_union (by simp) (measurableSet_singleton 2),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (P : Measure (Fin 3)).real {1} + (P : Measure (Fin 3)).real {2} = 1 / 2
    rw [hP1, hP2]; norm_num
  have hEntE : condEntropyRVReal E ZHat (P : Measure (Fin 3)) = 0 := by
    rw [show E = fun _ ↦ (∅ : Finset (Fin 3)) from funext hE_empty]
    exact condEntropyRVReal_const_left (∅ : Finset (Fin 3)) measurable_const.aemeasurable
  have hEntZ : condEntropyRVReal Z ZHat (P : Measure (Fin 3)) = (3 / 2) * Real.log 2 := by
    change condEntropyRVReal id (fun _ ↦ (0 : Fin 3)) (P : Measure (Fin 3)) = _
    rw [condEntropyRVReal_const_right 0 measurable_id.aemeasurable, shannonEntropyRVReal_def,
      Measure.map_id]
    change shannonEntropyReal eq17PMF.toMeasure = _
    rw [shannonEntropyReal_toMeasure, eq17PMF_shannonEntropyReal]
  have hratio :
      (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3)) =
        (3 * Real.log 2) / (2 * Real.log 3) := by
    rw [hEntZ, hEntE, sub_zero, Fintype.card_fin]; norm_num; ring
  have hratio_gt :
      (P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3)) := by
    rw [hSe, hratio]; exact eq17_three_log2_div_two_log3_gt_half
  have hratio_logb :
      (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) / Real.log 2 -
          condEntropyRVReal E ZHat (P : Measure (Fin 3)) / Real.log 2) /
          Real.logb 2 (Fintype.card (Fin 3)) =
        (3 * Real.log 2) / (2 * Real.log 3) := by
    rw [hEntZ, hEntE, zero_div, sub_zero, Fintype.card_fin, Real.logb]
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num; field_simp [hlog2_ne, hlog3_ne]
  have hratio_logb_gt :
      (P : Measure (Fin 3)).real {ω | H (ZHat ω) ≠ H (Z ω)} <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) / Real.log 2 -
          condEntropyRVReal E ZHat (P : Measure (Fin 3)) / Real.log 2) /
          Real.logb 2 (Fintype.card (Fin 3)) := by
    rw [hSe, hratio_logb]; exact eq17_three_log2_div_two_log3_gt_half
  exact ⟨P, eq17CondProb, H, Z, ZHat, E, eq17CondProb_isProbDist, rfl, hH0, hH1, hH2, rfl, rfl,
    fun _ ↦ rfl, hP0, hP1, hP2, hE_empty, hSe, hEntE, hEntZ, hratio, hratio_gt, hratio_logb_gt⟩

/-- Refutation of the Eq. (17) comparison inequality: with a noiseless classical channel
`ZHat_c = Z_c` on the same `(Fin 3, (1/2, 1/4, 1/4))` distribution, the classical lower bound is
strictly negative while the literal semantic lower bound is strictly positive. -/
theorem theorem3_eq17_comparison_false :
    ∃ (P : ProbabilityMeasure (Fin 3)) (Z_c ZHat_c Z ZHat : Fin 3 → Fin 3)
      (H E : Fin 3 → Finset (Fin 3)),
      ZHat_c = Z_c ∧
      H 0 = {0, 1, 2} ∧ H 1 = {1, 2} ∧ H 2 = {2} ∧
      Z = id ∧ ZHat = (fun _ ↦ 0) ∧
      (∀ ω : Fin 3, E ω = H (Z ω) \ (H (Z ω) ∩ H (ZHat ω))) ∧
      (P : Measure (Fin 3)).real {ω | ZHat_c ω ≠ Z_c ω} = 0 ∧
      condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) = 0 ∧
      condEntropyRVReal Z_c ZHat_c (P : Measure (Fin 3)) = 0 ∧
      ((condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) - 1) /
          Real.log (Fintype.card (Fin 3)) = -1 / Real.log 3) ∧
      ((condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) - 1) /
          Real.log (Fintype.card (Fin 3)) < 0) ∧
      (0 < (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3))) ∧
      ((condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) - 1) /
          Real.log (Fintype.card (Fin 3)) <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3))) ∧
      ((condEntropyRVReal Z_c ZHat_c (P : Measure (Fin 3)) - Real.log 2) /
          Real.log ((Fintype.card (Fin 3) : ℝ) - 1) <
        (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3))) := by
  obtain ⟨P, _, H, Z, ZHat, E, _, _, hH0, hH1, hH2, hZ_eq, hZHat_eq, hE_def, _, _, _, _, _, _, _,
    hratio, _, _⟩ := theorem3_eq17_semantic_bound_false
  let Z_c : Fin 3 → Fin 3 := id
  let ZHat_c : Fin 3 → Fin 3 := id
  have herr_c : (P : Measure (Fin 3)).real {ω | ZHat_c ω ≠ Z_c ω} = 0 := by simp [Z_c, ZHat_c]
  have hEnt_c1 : condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) = 0 := by
    change condEntropyRVReal (id ∘ Z_c) Z_c (P : Measure (Fin 3)) = 0
    exact condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable
  have hEnt_c2 : condEntropyRVReal Z_c ZHat_c (P : Measure (Fin 3)) = 0 := by
    change condEntropyRVReal (id ∘ ZHat_c) ZHat_c (P : Measure (Fin 3)) = 0
    exact condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hclass_eq :
      (condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) - 1) /
          Real.log (Fintype.card (Fin 3)) = -1 / Real.log 3 := by
    rw [hEnt_c1, Fintype.card_fin]; norm_num
  have hclass_neg :
      (condEntropyRVReal ZHat_c Z_c (P : Measure (Fin 3)) - 1) /
          Real.log (Fintype.card (Fin 3)) < 0 := by
    rw [hclass_eq]; exact div_neg_of_neg_of_pos (by norm_num) hlog3_pos
  have hsem_pos :
      0 < (condEntropyRVReal Z ZHat (P : Measure (Fin 3)) -
          condEntropyRVReal E ZHat (P : Measure (Fin 3))) / Real.log (Fintype.card (Fin 3)) := by
    rw [hratio]; positivity
  have hclass_repaired_neg :
      (condEntropyRVReal Z_c ZHat_c (P : Measure (Fin 3)) - Real.log 2) /
          Real.log ((Fintype.card (Fin 3) : ℝ) - 1) < 0 := by
    rw [hEnt_c2, Fintype.card_fin, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlog2_pos) (by norm_num; exact hlog2_pos)
  exact ⟨P, Z_c, ZHat_c, Z, ZHat, H, E, rfl, hH0, hH1, hH2, hZ_eq, hZHat_eq, hE_def, herr_c,
    hEnt_c1, hEnt_c2, hclass_eq, hclass_neg, hsem_pos, hclass_neg.trans hsem_pos,
    hclass_repaired_neg.trans hsem_pos⟩

end RefutationsTheorem3

end Papers.arxiv_2210_12040
