module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.RademacherSeriesCLT
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Foundations for Rademacher Walks, Conditional Borel–Cantelli, and Azuma–Hoeffding

This module sets up the core objects and foundational concentration and Borel–Cantelli tools for
the study of Rademacher series $S(n) = \sum_{k=0}^{n-1} a_k X_k$:

1. **Rademacher sequences and $\mathbf{a}$-walks** (`IsRademacherSeq`, `aWalk`, `IsCRecurrentAt`,
   `IsRecurrentAt`, `IsTransientAt`): states definitions over any probability space `(Ω, mΩ, P)`
   equipped with a sequence `X : ℕ → Ω → ℝ` of i.i.d. symmetric `±1` Rademacher random variables
   (`P.map (X k) = TauCeti.Probability.rademacherMeasure`), and establishes pushforward equivalence
   with the canonical product space `(RademacherSeq ℕ, rademacherSeqMeasure ℕ)` along with
   measurability and scaling properties.
2. **Modified conditional Borel–Cantelli lemma** (`prob_limsup_eq_one_of_cond_ge_of_summable`,
   `prob_limsup_eq_one_of_condExp_ge_of_summable`): if $A_m, E_m \in \mathcal{F}_m$ satisfy
   $\mathbb{P}(A_{m+1} \mid E_m, \mathcal{F}_m) \ge \alpha_{m+1}$ with $\sum_m \alpha_m = \infty$
   and $\mathbb{P}(E_m^c) \le \varepsilon_m$ with $\sum_m \varepsilon_m < \infty$, then
   $\mathbb{P}(\limsup_{m \to \infty} A_m) = 1$.
3. **Azuma–Hoeffding inequality for Rademacher sums** (`azuma_hoeffding_rademacher`,
   `azuma_hoeffding_aWalk`): exponential tail bound
   $\mathbb{P}(|\sum_{k \in s} b_k X_k| \ge A) \le 2 \exp(-A^2 / (2 \sum_{k \in s} b_k^2))$ for
   every $A > 0$ and arbitrary real weights $b_k$.

## Main declarations

- `Papers.arxiv_2205_14996.IsRademacherSeq`: predicate asserting that `X : ℕ → Ω → ℝ` is an
  i.i.d. sequence with marginal `TauCeti.Probability.rademacherMeasure`.
- `Papers.arxiv_2205_14996.aWalk`: partial sum $S(n) = \sum_{k=0}^{n-1} a_k X_k$ of an
  $\mathbf{a}$-walk.
- `Papers.arxiv_2205_14996.IsCRecurrentAt`, `Papers.arxiv_2205_14996.IsRecurrentAt`,
  `Papers.arxiv_2205_14996.IsTransientAt`: pathwise $C$-recurrence, recurrence ($0$-recurrence),
  and transience predicates, together with 0-based index-shift equivalences
  `Papers.arxiv_2205_14996.ae_isCRecurrentAt_succ_iff` and
  `Papers.arxiv_2205_14996.ae_isRecurrentAt_succ_iff` when `a 0 = 0`.
- `Papers.arxiv_2205_14996.prob_limsup_eq_one_of_cond_ge_of_summable`,
  `Papers.arxiv_2205_14996.prob_limsup_eq_one_of_condExp_ge_of_summable`: modified conditional
  Borel–Cantelli lemmas.
- `Papers.arxiv_2205_14996.azuma_hoeffding_rademacher`,
  `Papers.arxiv_2205_14996.azuma_hoeffding_aWalk`: Azuma–Hoeffding concentration bounds for
  weighted Rademacher sums.

## Source correspondence

- `main.tex` (`arXiv:2205.14996`):
  -  (Section 1): `IsRademacherSeq`, `aWalk`, `IsCRecurrentAt`, `IsRecurrentAt`,
    `IsTransientAt`.
  -  (Section 1): `azuma_hoeffding_rademacher`, `azuma_hoeffding_aWalk`.
  -  (Appendix 1): `prob_limsup_eq_one_of_cond_ge_of_summable`,
    `prob_limsup_eq_one_of_condExp_ge_of_summable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

/-! ### Rademacher Sequences and $\mathbf{a}$-Walks -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A sequence `X : ℕ → Ω → ℝ` is an i.i.d. Rademacher sequence under `P` if each `X k` is
measurable, the family `X` is mutually independent under `P`, and each `X k` has marginal law
`TauCeti.Probability.rademacherMeasure`. -/
def IsRademacherSeq (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ k : ℕ, Measurable (X k)) ∧
    iIndepFun X P ∧
    (∀ k : ℕ, P.map (X k) = TauCeti.Probability.rademacherMeasure)

/-- Definitional unfolding of `IsRademacherSeq`. -/
theorem isRademacherSeq_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsRademacherSeq X P ↔
      (∀ k : ℕ, Measurable (X k)) ∧
        iIndepFun X P ∧
        (∀ k : ℕ, P.map (X k) = TauCeti.Probability.rademacherMeasure) :=
  Iff.rfl

/-- Coordinate projections on the canonical product space `RademacherSeq ℕ` form an i.i.d.
Rademacher sequence under `rademacherSeqMeasure ℕ`. -/
theorem isRademacherSeq_eval :
    IsRademacherSeq (fun (k : ℕ) (ω : RademacherSeq ℕ) ↦ ω k) (rademacherSeqMeasure ℕ) :=
  ⟨fun k ↦ measurable_pi_apply k,
    iIndepFun_rademacherSeq ℕ,
    fun k ↦ measure_map_eval_rademacherSeq ℕ k⟩

namespace IsRademacherSeq

variable {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- An i.i.d. Rademacher sequence induces a probability measure on the ambient space. -/
theorem isProbabilityMeasure (hX : IsRademacherSeq X P) : IsProbabilityMeasure P :=
  hX.2.1.isProbabilityMeasure

/-- The joint sequence map `ω ↦ fun k ↦ X k ω` pushes `P` forward to `rademacherSeqMeasure ℕ`. -/
theorem hasLaw_rademacherSeq (hX : IsRademacherSeq X P) :
    HasLaw (fun ω (k : ℕ) ↦ X k ω) (rademacherSeqMeasure ℕ) P where
  aemeasurable := (measurable_pi_iff.mpr hX.1).aemeasurable
  map_eq := by
    rw [hX.2.1.map_fun_eq_infinitePi_map hX.1, rademacherSeqMeasure_def]
    simp_rw [hX.2.2]

/-- Every coordinate `X k` takes values in `{-1, 1}` almost surely. -/
theorem ae_eq_one_or_neg_one (hX : IsRademacherSeq X P) (k : ℕ) :
    ∀ᵐ ω ∂P, X k ω = 1 ∨ X k ω = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX.2.2 k)

/-- Every coordinate `X k` satisfies `|X k ω| = 1` almost surely. -/
theorem ae_abs_eq_one (hX : IsRademacherSeq X P) (k : ℕ) :
    ∀ᵐ ω ∂P, |X k ω| = 1 := by
  filter_upwards [hX.ae_eq_one_or_neg_one k] with ω hω
  rcases hω with h | h <;> simp [h]

/-- Negating an i.i.d. Rademacher sequence yields an i.i.d. Rademacher sequence. -/
theorem neg (hX : IsRademacherSeq X P) :
    IsRademacherSeq (fun k ω ↦ -X k ω) P := by
  refine ⟨fun k ↦ (hX.1 k).neg, ?_, fun k ↦ ?_⟩
  · exact hX.2.1.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  · change Measure.map ((fun x : ℝ ↦ -x) ∘ X k) P = TauCeti.Probability.rademacherMeasure
    rw [← Measure.map_map measurable_neg (hX.1 k), hX.2.2 k,
      TauCeti.Probability.rademacherMeasure_map_neg]

/-- Reindexing an i.i.d. Rademacher sequence along an injective map `f : ℕ → ℕ` preserves the
i.i.d. Rademacher property. -/
theorem comp_injective (hX : IsRademacherSeq X P) {f : ℕ → ℕ} (hf : Function.Injective f) :
    IsRademacherSeq (fun k ω ↦ X (f k) ω) P :=
  ⟨fun k ↦ hX.1 (f k), hX.2.1.precomp hf, fun k ↦ hX.2.2 (f k)⟩

end IsRademacherSeq

/-- The $\mathbf{a}$-walk $S(n) = \sum_{k=0}^{n-1} a_k X_k$ associated with weights `a : ℕ → ℝ`
and Rademacher variables `X : ℕ → Ω → ℝ`, with convention `aWalk a X 0 ω = 0`. -/
def aWalk (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, a k * X k ω

/-- Definitional unfolding of `aWalk`. -/
theorem aWalk_def (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    aWalk a X n ω = ∑ k ∈ Finset.range n, a k * X k ω :=
  rfl

/-- At step `0`, the $\mathbf{a}$-walk vanishes. -/
@[simp]
theorem aWalk_zero (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    aWalk a X 0 ω = 0 := by
  simp [aWalk]

/-- Step recurrence for `aWalk`. -/
@[simp]
theorem aWalk_succ (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    aWalk a X (n + 1) ω = aWalk a X n ω + a n * X n ω := by
  simp [aWalk, Finset.sum_range_succ]

/-- Measurability of `aWalk a X n`. -/
theorem measurable_aWalk (a : ℕ → ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (aWalk a X n) :=
  Finset.measurable_sum (Finset.range n) fun k _ ↦ (measurable_const_mul (a k)).comp (hX k)

/-- An $\mathbf{a}$-walk is $C$-recurrent at sample point `ω` if `|S(n, ω)| ≤ C` holds for
infinitely many `n : ℕ`. -/
def IsCRecurrentAt (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (C : ℝ) (ω : Ω) : Prop :=
  ∃ᶠ n in atTop, |aWalk a X n ω| ≤ C

/-- Definitional unfolding of `IsCRecurrentAt`. -/
theorem isCRecurrentAt_def (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (C : ℝ) (ω : Ω) :
    IsCRecurrentAt a X C ω ↔ ∃ᶠ n in atTop, |aWalk a X n ω| ≤ C :=
  Iff.rfl

/-- Monotonicity of $C$-recurrence in the threshold `C`. -/
theorem IsCRecurrentAt.mono {a : ℕ → ℝ} {X : ℕ → Ω → ℝ} {C₁ C₂ : ℝ} {ω : Ω}
    (h : IsCRecurrentAt a X C₁ ω) (hC : C₁ ≤ C₂) :
    IsCRecurrentAt a X C₂ ω :=
  Filter.Frequently.mono h fun _ hn ↦ le_trans hn hC

/-- Positive scaling equivalence for $C$-recurrence: for `α > 0`, `(α • a)`-walk is
`(α * C)`-recurrent iff `a`-walk is `C`-recurrent. -/
theorem isCRecurrentAt_const_mul_iff {α : ℝ} (hα : 0 < α) (a : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (C : ℝ) (ω : Ω) :
    IsCRecurrentAt (fun k ↦ α * a k) X (α * C) ω ↔ IsCRecurrentAt a X C ω := by
  have hwalk : ∀ n, |aWalk (fun k ↦ α * a k) X n ω| = α * |aWalk a X n ω| := fun n ↦ by
    simp only [aWalk, mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_pos hα]
  simp only [IsCRecurrentAt, hwalk, mul_le_mul_iff_right₀ hα]

/-- Measurability of the $C$-recurrence event `{ω | IsCRecurrentAt a X C ω}`. -/
theorem measurableSet_isCRecurrentAt (a : ℕ → ℝ) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (C : ℝ) :
    MeasurableSet {ω | IsCRecurrentAt a X C ω} := by
  have heq : {ω | IsCRecurrentAt a X C ω} =
      ⋂ N : ℕ, ⋃ n ≥ N, {ω | |aWalk a X n ω| ≤ C} := by
    ext ω; simp [IsCRecurrentAt, Filter.frequently_atTop]
  rw [heq]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
    measurableSet_le (measurable_norm.comp (measurable_aWalk a hX n)) measurable_const

/-- An $\mathbf{a}$-walk is recurrent at `ω` if `S(n, ω) = 0` for infinitely many `n`. -/
def IsRecurrentAt (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ᶠ n in atTop, aWalk a X n ω = 0

/-- Definitional unfolding of `IsRecurrentAt`. -/
theorem isRecurrentAt_def (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsRecurrentAt a X ω ↔ ∃ᶠ n in atTop, aWalk a X n ω = 0 :=
  Iff.rfl

/-- $0$-recurrence coincides with recurrence (`S(n, ω) = 0` infinitely often). -/
theorem isCRecurrentAt_zero_iff (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsCRecurrentAt a X 0 ω ↔ IsRecurrentAt a X ω := by
  simp [IsCRecurrentAt, IsRecurrentAt]

/-- Measurability of the recurrence event `{ω | IsRecurrentAt a X ω}`. -/
theorem measurableSet_isRecurrentAt (a : ℕ → ℝ) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) :
    MeasurableSet {ω | IsRecurrentAt a X ω} := by
  have heq : {ω | IsRecurrentAt a X ω} = {ω | IsCRecurrentAt a X 0 ω} := by
    ext ω; exact (isCRecurrentAt_zero_iff a X ω).symm
  rw [heq]
  exact measurableSet_isCRecurrentAt a hX 0

/-- An $\mathbf{a}$-walk is transient at `ω` if it is not $C$-recurrent for any `C ≥ 0`. -/
def IsTransientAt (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ C ≥ 0, ¬ IsCRecurrentAt a X C ω

/-- Definitional unfolding of `IsTransientAt`. -/
theorem isTransientAt_def (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsTransientAt a X ω ↔ ∀ C ≥ 0, ¬ IsCRecurrentAt a X C ω :=
  Iff.rfl

/-- Transience at `ω` is equivalent to `|aWalk a X n ω| → +∞` as `n → ∞`. -/
theorem isTransientAt_iff_tendsto_abs (a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsTransientAt a X ω ↔ Tendsto (fun n ↦ |aWalk a X n ω|) atTop atTop := by
  rw [tendsto_atTop]
  constructor
  · intro h B
    have hnot := h (max B 0) (le_max_right B 0)
    rw [IsCRecurrentAt, Filter.not_frequently] at hnot
    filter_upwards [hnot] with n hn
    exact le_of_lt (lt_of_le_of_lt (le_max_left B 0) (not_le.mp hn))
  · intro h C hC hrec
    rw [IsCRecurrentAt, Filter.frequently_atTop] at hrec
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (C + 1))
    obtain ⟨n, hnN, hnC⟩ := hrec N
    linarith [hN n hnN]

/-- Measurability of the transience event `{ω | IsTransientAt a X ω}`. -/
theorem measurableSet_isTransientAt (a : ℕ → ℝ) {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) :
    MeasurableSet {ω | IsTransientAt a X ω} := by
  have heq : {ω | IsTransientAt a X ω} =
      ⋂ k : ℕ, {ω | IsCRecurrentAt a X (k : ℝ) ω}ᶜ := by
    ext ω
    simp only [IsTransientAt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    refine ⟨fun h k ↦ h k (Nat.cast_nonneg k), fun h C hC ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact fun hrec ↦ h k (hrec.mono hk)
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ (measurableSet_isCRecurrentAt a hX k).compl

/-- When `a 0 = 0`, step `n + 1` of the `a`-walk driven by `X` coincides with step `n` of the
shifted weight walk `i ↦ a (i + 1)` driven by `i ↦ X (i + 1)`. -/
theorem aWalk_succ_of_zero_eq {a : ℕ → ℝ} (ha0 : a 0 = 0) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    aWalk a X (n + 1) ω = aWalk (fun i ↦ a (i + 1)) (fun i ω' ↦ X (i + 1) ω') n ω := by
  rw [aWalk, Finset.sum_range_succ', ha0, zero_mul, add_zero, aWalk]

/-- When `a 0 = 0`, pathwise $C$-recurrence of `a` along `X` is equivalent to pathwise
$C$-recurrence of `i ↦ a (i + 1)` along `i ↦ X (i + 1)`. -/
theorem isCRecurrentAt_iff_succ_shift {a : ℕ → ℝ} (ha0 : a 0 = 0) (X : ℕ → Ω → ℝ)
    (C : ℝ) (ω : Ω) :
    IsCRecurrentAt a X C ω ↔
      IsCRecurrentAt (fun i ↦ a (i + 1)) (fun i ω' ↦ X (i + 1) ω') C ω := by
  simp only [IsCRecurrentAt, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨m, hm, hC⟩ := h (N + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hm_eq : m = (m - 1) + 1 := by omega
    rwa [hm_eq, aWalk_succ_of_zero_eq ha0] at hC
  · intro h N
    obtain ⟨n, hn, hC⟩ := h N
    refine ⟨n + 1, by omega, ?_⟩
    rwa [aWalk_succ_of_zero_eq ha0]

/-- When `a 0 = 0`, almost sure $C$-recurrence of `i ↦ a (i + 1)` is equivalent to almost sure
$C$-recurrence of `a` under any i.i.d. Rademacher sequence `X`. -/
theorem ae_isCRecurrentAt_succ_iff {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ} (ha0 : a 0 = 0) (C : ℝ) :
    (∀ᵐ ω ∂P, IsCRecurrentAt (fun i ↦ a (i + 1)) X C ω) ↔
      (∀ᵐ ω ∂P, IsCRecurrentAt a X C ω) := by
  let b : ℕ → ℝ := fun i ↦ a (i + 1)
  let X' : ℕ → Ω → ℝ := fun i ω ↦ X (i + 1) ω
  have hX' : IsRademacherSeq X' P := hX.comp_injective fun _ _ h ↦ by omega
  let E₀ : Set (RademacherSeq ℕ) := {ξ | ¬ IsCRecurrentAt b (fun j η ↦ η j) C ξ}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_isCRecurrentAt b (fun j ↦ measurable_pi_apply j) C).compl
  have hpreX : {ω | ¬ IsCRecurrentAt (fun i ↦ a (i + 1)) X C ω} =
      (fun ω (j : ℕ) ↦ X j ω) ⁻¹' E₀ := rfl
  have hpreX' : {ω | ¬ IsCRecurrentAt a X C ω} = (fun ω (j : ℕ) ↦ X' j ω) ⁻¹' E₀ := by
    ext ω
    exact not_congr (isCRecurrentAt_iff_succ_shift ha0 X C ω)
  have hmeasX : P ((fun ω (j : ℕ) ↦ X j ω) ⁻¹' E₀) = rademacherSeqMeasure ℕ E₀ := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr hX.1) hE₀_meas, hX.hasLaw_rademacherSeq.map_eq]
  have hmeasX' : P ((fun ω (j : ℕ) ↦ X' j ω) ⁻¹' E₀) = rademacherSeqMeasure ℕ E₀ := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr hX'.1) hE₀_meas, hX'.hasLaw_rademacherSeq.map_eq]
  rw [ae_iff, ae_iff, hpreX, hpreX', hmeasX, hmeasX']

/-- When `a 0 = 0`, almost sure recurrence of `i ↦ a (i + 1)` is equivalent to almost sure
recurrence of `a` under any i.i.d. Rademacher sequence `X`. -/
theorem ae_isRecurrentAt_succ_iff {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    (∀ᵐ ω ∂P, IsRecurrentAt (fun i ↦ a (i + 1)) X ω) ↔
      (∀ᵐ ω ∂P, IsRecurrentAt a X ω) := by
  simp only [← isCRecurrentAt_zero_iff]
  exact ae_isCRecurrentAt_succ_iff hX ha0 0

end Definitions

/-! ### Appendix 1: Modified Conditional Borel–Cantelli Lemma -/

section ConditionalBorelCantelli

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Modified conditional Borel–Cantelli lemma** (setwise conditioning form, Appendix 1,
Lemma `lem:likeBC`): if `ℱ` is a filtration, `A m` and `E m` are `ℱ m`-measurable events with
`P.real (E m)ᶜ ≤ ε m` and `α (m + 1) * P.real G ≤ P.real (A (m + 1) ∩ G)` for every
`ℱ m`-measurable `G ⊆ E m`, where `α m ≥ 0`, `ε m ≥ 0`, `¬ Summable α`, and `Summable ε`, then
`P (Filter.limsup A atTop) = 1`. -/
theorem prob_limsup_eq_one_of_cond_ge_of_summable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A E : ℕ → Set Ω}
    (hA : ∀ m, MeasurableSet[ℱ m] (A m))
    (hE : ∀ m, MeasurableSet[ℱ m] (E m))
    {α ε : ℕ → ℝ} (hα_nonneg : ∀ m, 0 ≤ α m) (hε_nonneg : ∀ m, 0 ≤ ε m)
    (hα_div : ¬ Summable α) (hε_sum : Summable ε)
    (hE_prob : ∀ m, P.real (E m)ᶜ ≤ ε m)
    (hcond : ∀ m, ∀ G : Set Ω, MeasurableSet[ℱ m] G → G ⊆ E m →
      α (m + 1) * P.real G ≤ P.real (A (m + 1) ∩ G)) :
    P (Filter.limsup A atTop) = 1 := by
  have hAm : ∀ m, MeasurableSet (A m) := fun m ↦ ℱ.le m _ (hA m)
  have hEm : ∀ m, MeasurableSet (E m) := fun m ↦ ℱ.le m _ (hE m)
  let B : ℕ → ℕ → Set Ω := fun l m ↦ ⋂ i ∈ Finset.Icc l m, (A i)ᶜ
  have hB_meas : ∀ l m, MeasurableSet[ℱ m] (B l m) := by
    intro l m
    refine MeasurableSet.biInter (Finset.Icc l m).countable_toSet fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    exact ℱ.mono him _ (hA i).compl
  have hB_succ : ∀ l m, l ≤ m → B l (m + 1) = (A (m + 1))ᶜ ∩ B l m := by
    intro l m hlm
    ext ω
    simp only [B, Finset.mem_Icc, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro h
      refine ⟨h (m + 1) ⟨by omega, le_rfl⟩, fun i hi ↦ h i ⟨hi.1, by omega⟩⟩
    · rintro ⟨h1, h2⟩ i ⟨hli, him1⟩
      rcases eq_or_lt_of_le him1 with rfl | hlt
      · exact h1
      · exact h2 i ⟨hli, Nat.lt_succ_iff.mp hlt⟩
  have hstep : ∀ l m, l ≤ m →
      P.real (B l (m + 1)) ≤ Real.exp (-α (m + 1)) * P.real (B l m) + ε m := by
    intro l m hlm
    have hBm_meas : MeasurableSet (B l m) := ℱ.le m _ (hB_meas l m)
    have hsplit : B l (m + 1) ⊆ ((A (m + 1))ᶜ ∩ (B l m ∩ E m)) ∪ (E m)ᶜ := by
      intro ω hω
      rw [hB_succ l m hlm] at hω
      by_cases hωE : ω ∈ E m
      · exact Or.inl ⟨hω.1, hω.2, hωE⟩
      · exact Or.inr hωE
    have hpart1 :
        P.real ((A (m + 1))ᶜ ∩ (B l m ∩ E m)) + P.real (A (m + 1) ∩ (B l m ∩ E m)) =
          P.real (B l m ∩ E m) := by
      have hdisj : Disjoint ((A (m + 1))ᶜ ∩ (B l m ∩ E m)) (A (m + 1) ∩ (B l m ∩ E m)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
      have hunion : ((A (m + 1))ᶜ ∩ (B l m ∩ E m)) ∪ (A (m + 1) ∩ (B l m ∩ E m)) =
          B l m ∩ E m := by
        ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      rw [← measureReal_union hdisj ((hAm (m + 1)).inter (hBm_meas.inter (hEm m))), hunion]
    have hG_meas : MeasurableSet[ℱ m] (B l m ∩ E m) := (hB_meas l m).inter (hE m)
    have hcond_m := hcond m (B l m ∩ E m) hG_meas Set.inter_subset_right
    have hBE_le : P.real (B l m ∩ E m) ≤ P.real (B l m) :=
      measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
    have hone_sub : 1 - α (m + 1) ≤ Real.exp (-α (m + 1)) := by
      linarith [Real.add_one_le_exp (-α (m + 1))]
    calc P.real (B l (m + 1))
        ≤ P.real (((A (m + 1))ᶜ ∩ (B l m ∩ E m)) ∪ (E m)ᶜ) :=
          measureReal_mono hsplit (measure_ne_top _ _)
      _ ≤ P.real ((A (m + 1))ᶜ ∩ (B l m ∩ E m)) + P.real (E m)ᶜ :=
          measureReal_union_le _ _
      _ ≤ (1 - α (m + 1)) * P.real (B l m ∩ E m) + ε m := by
          linarith [hE_prob m]
      _ ≤ Real.exp (-α (m + 1)) * P.real (B l m) + ε m := by
          gcongr
  have h_inf_zero : ∀ l : ℕ, P (⋂ i ≥ l, (A i)ᶜ) = 0 := by
    intro l
    have hanti : Antitone (fun m ↦ B l (l + m)) := by
      intro m₁ m₂ hm
      simp only [B, Finset.mem_Icc, Set.subset_iInter_iff]
      intro i hi ω hω
      simp only [Set.mem_iInter] at hω
      exact hω i ⟨hi.1, by omega⟩
    have h_iInter_eq : (⋂ i ≥ l, (A i)ᶜ) = ⋂ m : ℕ, B l (l + m) := by
      ext ω
      simp only [B, Set.mem_iInter, Finset.mem_Icc]
      exact ⟨fun h m i hi ↦ h i hi.1, fun h i hli ↦ h (i - l) i ⟨hli, by omega⟩⟩
    rw [h_iInter_eq]
    have ht1 : Tendsto (fun m ↦ P (B l (l + m))) atTop (𝓝 (P (⋂ m : ℕ, B l (l + m)))) :=
      MeasureTheory.tendsto_measure_iInter_atTop
        (fun m ↦ (MeasurableSet.biInter (Finset.Icc l (l + m)).countable_toSet
          fun i _ ↦ (hAm i).compl).nullMeasurableSet)
        hanti ⟨0, measure_ne_top P _⟩
    suffices hreal : Tendsto (fun m ↦ P.real (B l (l + m))) atTop (𝓝 0) by
      have henn : Tendsto (fun m ↦ P (B l (l + m))) atTop (𝓝 0) := by
        have h1 := ENNReal.tendsto_ofReal hreal
        simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using h1
      exact tendsto_nhds_unique ht1 henn
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have h_tsum_tail : Tendsto (fun M : ℕ ↦ ∑' i : ℕ, ε (i + M)) atTop (𝓝 0) :=
      tendsto_sum_nat_add ε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp h_tsum_tail) (δ / 2) (half_pos hδ)
    let M : ℕ := max (l + 1) M₀
    have hM_tail : ∑' i : ℕ, ε (i + M) < δ / 2 := by
      have := hM₀ M (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun i ↦ hε_nonneg _)] at this
      exact this
    let C_M : ℝ := 1 + ∑ i ∈ Finset.Ico l M, ε i
    have hCM_pos : 0 < C_M := by
      have : 0 ≤ ∑ i ∈ Finset.Ico l M, ε i := Finset.sum_nonneg fun i _ ↦ hε_nonneg i
      linarith
    have h_not_sum_shift : ¬ Summable (fun j : ℕ ↦ α (M + 1 + j)) := by
      intro hs
      have hs' : Summable (fun j : ℕ ↦ α (j + (M + 1))) := by
        simpa [Nat.add_comm] using hs
      exact hα_div ((summable_nat_add_iff (M + 1)).mp hs')
    have h_sum_unbdd : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, α (M + 1 + j)) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ hα_nonneg _).mp h_not_sum_shift
    have h_exp_zero :
        Tendsto (fun K : ℕ ↦ Real.exp (-(∑ j ∈ Finset.range K, α (M + 1 + j)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h_sum_unbdd)
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp h_exp_zero) (δ / (2 * C_M)) (by positivity)
    refine ⟨(M - l) + K₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have h_ind : ∀ k : ℕ,
        P.real (B l (M + k)) ≤
          Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) * P.real (B l M) +
            ∑ j ∈ Finset.range k, ε (M + j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have hst := hstep l (M + k) (by omega)
          have h_exp_le_one : Real.exp (-α (M + k + 1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hα_nonneg (M + k + 1)])
          have h_sum_split :
              ∑ j ∈ Finset.range (k + 1), α (M + 1 + j) =
                α (M + k + 1) + ∑ j ∈ Finset.range k, α (M + 1 + j) := by
            rw [Finset.sum_range_succ, add_comm]
            ring_nf
          have h_eps_split :
              ∑ j ∈ Finset.range (k + 1), ε (M + j) =
                (∑ j ∈ Finset.range k, ε (M + j)) + ε (M + k) :=
            Finset.sum_range_succ _ k
          calc P.real (B l (M + (k + 1)))
              = P.real (B l (M + k + 1)) := by ring_nf
            _ ≤ Real.exp (-α (M + k + 1)) * P.real (B l (M + k)) + ε (M + k) := hst
            _ ≤ Real.exp (-α (M + k + 1)) *
                  (Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) * P.real (B l M) +
                    ∑ j ∈ Finset.range k, ε (M + j)) + ε (M + k) := by
                  gcongr
            _ ≤ Real.exp (-α (M + k + 1)) *
                  Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) * P.real (B l M) +
                  1 * (∑ j ∈ Finset.range k, ε (M + j)) + ε (M + k) := by
                  have h_nonneg : 0 ≤ ∑ j ∈ Finset.range k, ε (M + j) :=
                    Finset.sum_nonneg fun j _ ↦ hε_nonneg _
                  nlinarith
            _ = Real.exp (-(∑ j ∈ Finset.range (k + 1), α (M + 1 + j))) * P.real (B l M) +
                  ∑ j ∈ Finset.range (k + 1), ε (M + j) := by
                  rw [h_sum_split, neg_add, Real.exp_add, h_eps_split]
                  ring
    have hBM_le : P.real (B l M) ≤ C_M := by
      have h1 : P.real (B l M) ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ ∑ i ∈ Finset.Ico l M, ε i := Finset.sum_nonneg fun i _ ↦ hε_nonneg i
      dsimp only [C_M]; linarith
    let k : ℕ := l + n - M
    have hMk : M + k = l + n := by omega
    have hk_ge : K₀ ≤ k := by omega
    have h_exp_small : Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) < δ / (2 * C_M) := by
      have := hK₀ k hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.exp_nonneg _)] at this
      exact this
    have h_eps_small : ∑ j ∈ Finset.range k, ε (M + j) < δ / 2 := by
      have hsum_eq : ∑ j ∈ Finset.range k, ε (M + j) = ∑ j ∈ Finset.range k, ε (j + M) :=
        Finset.sum_congr rfl fun j _ ↦ by ring_nf
      rw [hsum_eq]
      exact lt_of_le_of_lt
        ((summable_nat_add_iff M |>.mpr hε_sum).sum_le_tsum (Finset.range k)
          fun j _ ↦ hε_nonneg _) hM_tail
    calc P.real (B l (l + n))
        = P.real (B l (M + k)) := by rw [hMk]
      _ ≤ Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) * P.real (B l M) +
            ∑ j ∈ Finset.range k, ε (M + j) := h_ind k
      _ ≤ Real.exp (-(∑ j ∈ Finset.range k, α (M + 1 + j))) * C_M +
            ∑ j ∈ Finset.range k, ε (M + j) := by
            gcongr
      _ < (δ / (2 * C_M)) * C_M + δ / 2 := by
            gcongr
      _ = δ := by field_simp [hCM_pos.ne']; ring
  have h_compl_zero : P (Filter.limsup A atTop)ᶜ = 0 := by
    have h_eq : (Filter.limsup A atTop)ᶜ = ⋃ l : ℕ, ⋂ i ≥ l, (A i)ᶜ := by
      ext ω; simp [Filter.limsup_eq_iInf_iSup_of_nat]
    rw [h_eq]
    exact measure_iUnion_null h_inf_zero
  have h_limsup_meas : MeasurableSet (Filter.limsup A atTop) := by
    have heq : Filter.limsup A atTop = ⋂ N : ℕ, ⋃ n ≥ N, A n := by
      ext ω; simp [Filter.limsup_eq_iInf_iSup_of_nat]
    rw [heq]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hAm n
  have huniv := measure_add_measure_compl h_limsup_meas (μ := P)
  rw [measure_univ, h_compl_zero, add_zero] at huniv
  exact huniv

/-- Conditional-expectation form of `prob_limsup_eq_one_of_cond_ge_of_summable`: if
`α (m + 1) ≤ P[(A (m + 1)).indicator 1 | ℱ m]` a.s. on `E m`, then `P (Filter.limsup A atTop) = 1`.
-/
theorem prob_limsup_eq_one_of_condExp_ge_of_summable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A E : ℕ → Set Ω}
    (hA : ∀ m, MeasurableSet[ℱ m] (A m))
    (hE : ∀ m, MeasurableSet[ℱ m] (E m))
    {α ε : ℕ → ℝ} (hα_nonneg : ∀ m, 0 ≤ α m) (hε_nonneg : ∀ m, 0 ≤ ε m)
    (hα_div : ¬ Summable α) (hε_sum : Summable ε)
    (hE_prob : ∀ m, P.real (E m)ᶜ ≤ ε m)
    (hcondExp : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m →
      α (m + 1) ≤ P[(A (m + 1)).indicator (1 : Ω → ℝ) | ℱ m] ω) :
    P (Filter.limsup A atTop) = 1 := by
  refine prob_limsup_eq_one_of_cond_ge_of_summable hA hE hα_nonneg hε_nonneg hα_div hε_sum
    hE_prob fun m G hG hGE ↦ ?_
  have hGm : MeasurableSet G := ℱ.le m _ hG
  have hAm1 : MeasurableSet (A (m + 1)) := ℱ.le (m + 1) _ (hA (m + 1))
  have hint_const : IntegrableOn (fun _ : Ω ↦ α (m + 1)) G P := integrableOn_const
  have hint_ce : IntegrableOn (P[(A (m + 1)).indicator (1 : Ω → ℝ) | ℱ m]) G P :=
    integrable_condExp.integrableOn
  have h_le_ce : α (m + 1) * P.real G ≤
      ∫ ω in G, P[(A (m + 1)).indicator (1 : Ω → ℝ) | ℱ m] ω ∂P := by
    have h_const_eq : ∫ _ in G, α (m + 1) ∂P = α (m + 1) * P.real G := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h_const_eq]
    refine setIntegral_mono_ae_restrict hint_const hint_ce ?_
    filter_upwards [ae_restrict_of_ae (hcondExp m), ae_restrict_mem hGm] with ω hω hωG
    exact hω (hGE hωG)
  have h_ce_eq : ∫ ω in G, P[(A (m + 1)).indicator (1 : Ω → ℝ) | ℱ m] ω ∂P =
      P.real (A (m + 1) ∩ G) := by
    have hind_int : Integrable ((A (m + 1)).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hAm1
    simp [setIntegral_condExp (ℱ.le m) hind_int hG, integral_indicator hAm1,
      Measure.restrict_apply hAm1, Measure.real]
  linarith

end ConditionalBorelCantelli

/-! ### Lemma 1: Azuma–Hoeffding Inequality for Weighted Rademacher Sums -/

section AzumaHoeffding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Azuma–Hoeffding concentration inequality for weighted Rademacher sums** (Section 1,
Lemma `lem:AH`): for any i.i.d. Rademacher sequence `X`, any finite index set `s : Finset ℕ`,
arbitrary real weights `b : ℕ → ℝ`, and any `A > 0`,
`P.real {ω | A ≤ |∑ k ∈ s, b k * X k ω|} ≤ 2 * Real.exp (-A ^ 2 / (2 * ∑ k ∈ s, b k ^ 2))`. -/
theorem azuma_hoeffding_rademacher {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (s : Finset ℕ) (b : ℕ → ℝ) {A : ℝ} (hA : 0 < A) :
    P.real {ω | A ≤ |∑ k ∈ s, b k * X k ω|} ≤
      2 * Real.exp (-A ^ 2 / (2 * ∑ k ∈ s, b k ^ 2)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let V : ℝ := ∑ k ∈ s, b k ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
  by_cases hV : V = 0
  · have hb0 : ∀ k ∈ s, b k = 0 := fun k hk ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (b i)).mp hV k hk)
    have hzero : ∀ ω, |∑ k ∈ s, b k * X k ω| = 0 := fun ω ↦ by
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hb0 k hk], abs_zero]
    have hemp : {ω | A ≤ |∑ k ∈ s, b k * X k ω|} = ∅ := by
      ext ω; simp [hzero ω, not_le_of_gt hA]
    rw [hemp, measureReal_empty]
    positivity
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV)
    have h_one_side : ∀ (w : ℕ → ℝ), (∑ k ∈ s, w k ^ 2) = V →
        P.real {ω | A ≤ ∑ k ∈ s, w k * X k ω} ≤ Real.exp (-A ^ 2 / (2 * V)) := by
      intro w hwV
      let t : ℝ := A / V
      have ht_pos : 0 < t := div_pos hA hV_pos
      have hind : iIndepFun (fun (k : s) (ω : Ω) ↦ Real.exp (t * (w k.1 * X k.1 ω))) P := by
        have h1 : iIndepFun (fun (k : ℕ) (ω : Ω) ↦ Real.exp (t * (w k * X k ω))) P :=
          hX.2.1.comp (fun k x ↦ Real.exp (t * (w k * x))) fun k ↦
            Real.measurable_exp.comp (measurable_const_mul _ |>.comp (measurable_const_mul _))
        exact h1.precomp Subtype.val_injective
      have hm_term : ∀ k : ℕ, Measurable (fun ω ↦ Real.exp (t * (w k * X k ω))) := fun k ↦
        Real.measurable_exp.comp (measurable_const_mul t |>.comp
          (measurable_const_mul (w k) |>.comp (hX.1 k)))
      have h_prod_int :
          (∫ ω, ∏ k ∈ s, Real.exp (t * (w k * X k ω)) ∂P) =
            ∏ k ∈ s, ∫ ω, Real.exp (t * (w k * X k ω)) ∂P := by
        have h_eq : (fun ω ↦ ∏ k ∈ s, Real.exp (t * (w k * X k ω))) =
            ∏ k : s, fun ω ↦ Real.exp (t * (w k.1 * X k.1 ω)) := by
          ext ω
          rw [Finset.prod_apply]
          exact (Finset.prod_attach s (fun k ↦ Real.exp (t * (w k * X k ω)))).symm
        rw [h_eq, hind.integral_prod_eq_prod_integral fun k ↦ (hm_term k.1).aestronglyMeasurable]
        exact Finset.prod_attach s (fun k ↦ ∫ ω, Real.exp (t * (w k * X k ω)) ∂P)
      have h_term_le : ∀ k ∈ s,
          (∫ ω, Real.exp (t * (w k * X k ω)) ∂P) ≤ Real.exp ((t * w k) ^ 2 / 2) := by
        intro k _
        have hmap : (∫ ω, Real.exp (t * (w k * X k ω)) ∂P) =
            ∫ x : ℝ, Real.exp ((t * w k) * x) ∂TauCeti.Probability.rademacherMeasure := by
          have hrew : (∫ ω, Real.exp (t * (w k * X k ω)) ∂P) =
              ∫ ω, Real.exp ((t * w k) * X k ω) ∂P :=
            integral_congr_ae (.of_forall fun ω ↦ by ring_nf)
          rw [hrew, ← hX.2.2 k,
            integral_map (f := fun x : ℝ ↦ Real.exp ((t * w k) * x)) (hX.1 k).aemeasurable
              (Real.measurable_exp.comp (measurable_const_mul (t * w k))).aestronglyMeasurable]
        have hmgf_eq :
            (∫ x : ℝ, Real.exp ((t * w k) * x) ∂TauCeti.Probability.rademacherMeasure) =
              mgf id TauCeti.Probability.rademacherMeasure (t * w k) := by
          simp [mgf]
        rw [hmap, hmgf_eq, TauCeti.Probability.mgf_id_rademacherMeasure]
        exact Real.cosh_le_exp_half_sq (t * w k)
      have h_mgf_bound :
          (∫ ω, Real.exp (t * ∑ k ∈ s, w k * X k ω) ∂P) ≤ Real.exp (t ^ 2 * V / 2) := by
        have h_exp_prod : (fun ω ↦ Real.exp (t * ∑ k ∈ s, w k * X k ω)) =
            fun ω ↦ ∏ k ∈ s, Real.exp (t * (w k * X k ω)) := by
          ext ω; rw [Finset.mul_sum, Real.exp_sum]
        rw [h_exp_prod, h_prod_int]
        calc ∏ k ∈ s, ∫ ω, Real.exp (t * (w k * X k ω)) ∂P
            ≤ ∏ k ∈ s, Real.exp ((t * w k) ^ 2 / 2) :=
              Finset.prod_le_prod₀ (fun k _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _) h_term_le
          _ = Real.exp (∑ k ∈ s, (t * w k) ^ 2 / 2) := (Real.exp_sum _ _).symm
          _ = Real.exp (t ^ 2 * V / 2) := by
              congr 1
              simp_rw [mul_pow, ← div_mul_eq_mul_div, ← Finset.mul_sum, hwV]
      have h_prod_int_all : Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ s, w k * X k ω)) P := by
        refine Integrable.of_bound
          (Real.measurable_exp.comp (measurable_const_mul t |>.comp
            (Finset.measurable_sum s fun k _ ↦
              (measurable_const_mul (w k)).comp (hX.1 k)))).aestronglyMeasurable
          (Real.exp (∑ k ∈ s, |t * w k|)) ?_
        have h_all : ∀ᵐ ω ∂P, ∀ k ∈ s, |X k ω| = 1 :=
          ae_ball_iff (Finset.countable_toSet s) |>.mpr fun k _ ↦ hX.ae_abs_eq_one k
        filter_upwards [h_all] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        calc t * ∑ k ∈ s, w k * X k ω
            = ∑ k ∈ s, (t * w k) * X k ω := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ∑ k ∈ s, |(t * w k) * X k ω| := Finset.sum_le_sum fun k _ ↦ le_abs_self _
          _ = ∑ k ∈ s, |t * w k| := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [abs_mul, hω k hk, mul_one]
      have h_markov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun _ ↦ Real.exp_nonneg _) h_prod_int_all (Real.exp (t * A))
      have h_set_eq : {ω | Real.exp (t * A) ≤ Real.exp (t * ∑ k ∈ s, w k * X k ω)} =
          {ω | A ≤ ∑ k ∈ s, w k * X k ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ ht_pos]
      rw [h_set_eq] at h_markov
      have h_real_markov : Real.exp (t * A) * P.real {ω | A ≤ ∑ k ∈ s, w k * X k ω} ≤
          Real.exp (t ^ 2 * V / 2) :=
        h_markov.trans h_mgf_bound
      calc P.real {ω | A ≤ ∑ k ∈ s, w k * X k ω}
          ≤ Real.exp (t ^ 2 * V / 2) / Real.exp (t * A) :=
            (le_div_iff₀' (Real.exp_pos _)).mpr h_real_markov
        _ = Real.exp (t ^ 2 * V / 2 - t * A) := (Real.exp_sub _ _).symm
        _ = Real.exp (-A ^ 2 / (2 * V)) := by
            congr 1; dsimp only [t]; field_simp [hV_pos.ne']; ring
    have h_union : {ω | A ≤ |∑ k ∈ s, b k * X k ω|} ⊆
        {ω | A ≤ ∑ k ∈ s, b k * X k ω} ∪ {ω | A ≤ ∑ k ∈ s, (-b k) * X k ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases le_abs.mp hω with hpos | hneg
      · exact Or.inl hpos
      · refine Or.inr ?_
        simpa [Finset.sum_neg_distrib] using hneg
    calc P.real {ω | A ≤ |∑ k ∈ s, b k * X k ω|}
        ≤ P.real ({ω | A ≤ ∑ k ∈ s, b k * X k ω} ∪ {ω | A ≤ ∑ k ∈ s, (-b k) * X k ω}) :=
          measureReal_mono h_union (measure_ne_top _ _)
      _ ≤ P.real {ω | A ≤ ∑ k ∈ s, b k * X k ω} + P.real {ω | A ≤ ∑ k ∈ s, (-b k) * X k ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-A ^ 2 / (2 * V)) + Real.exp (-A ^ 2 / (2 * V)) :=
          add_le_add (h_one_side b rfl) (h_one_side (fun k ↦ -b k) (by simp [V]))
      _ = 2 * Real.exp (-A ^ 2 / (2 * ∑ k ∈ s, b k ^ 2)) := by ring

/-- Azuma–Hoeffding tail bound specialized to `aWalk a X n`. -/
theorem azuma_hoeffding_aWalk {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (a : ℕ → ℝ) (n : ℕ) {A : ℝ} (hA : 0 < A) :
    P.real {ω | A ≤ |aWalk a X n ω|} ≤
      2 * Real.exp (-A ^ 2 / (2 * ∑ k ∈ Finset.range n, a k ^ 2)) :=
  azuma_hoeffding_rademacher hX (Finset.range n) a hA

end AzumaHoeffding

end Papers.arxiv_2205_14996
