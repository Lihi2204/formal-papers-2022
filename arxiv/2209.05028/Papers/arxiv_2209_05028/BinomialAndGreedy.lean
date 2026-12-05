module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05028.Defs

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Bounds, Random-Subset Equidistribution, and the Greedy Assignment Method

Combinatorial and probabilistic estimates for Mikhail Lifshits and Gilles Mordant,
*Extrema of multinomial assignment process* (`arXiv:2209.05028v1`), under standard Lean axioms:

1. **Lemma 9**: joint-to-conditional factorization of
   `uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)`, exchangeability of subset extrema, and
   equidistribution of `(J X₁).sup' X₂` (and `inf'`) with `J₀.sup' X₂` for any deterministic
   fixed-cardinality subset selector `J`.
2. **Greedy permutations $\sigma^*$, $\sigma_*$, and expectation bounds (`\eqref{greedy}`)**:
   inductive greedy construction `greedyMaxPerm` and `greedyMinPerm`, exact expectation bounds
   comparing `maxAssignment` and `minAssignment` against sums of row-prefix extrema `prefixSup`
   and `prefixInf`, window monotonicity, and truncated bounds at $v_0$.
3. **Binomial MGF (`\eqref{Eexp}`), Chernoff tails (`\eqref{Cheb}`), Poisson approximation
   (`Step 1`), and factorial bounds**: exact exponential moments, exponential Chebyshev tails
   for `Bin(m, p)` and negatively associated binomial families, tail-integral expectation bounds,
   non-asymptotic and asymptotic Binomial-to-Poisson ratio bounds, and Stirling bounds.

## Source correspondence

* `main.tex`, Section 2 (, lines 695–759);
  Section 2 (`\eqref{greedy}`, lines 665–714); Section 2 (`\eqref{Eexp}`, `\eqref{Cheb}`, Step 1,
  lines 328–433, 464–562, 843–994).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Section 1: Conditional factorization, exchangeability, and Lemma 9 -/

section RandomSetsLemma

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (E : Set α) :
    (∑ b ∈ s, μ b) E = ∑ b ∈ s, μ b E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ite_true_of {α : Sort*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma uniformMultinomialMeasure_real_pred {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (m : ℕ) (P : (ι → ℕ) → Prop) [DecidablePred P] :
    (uniformMultinomialMeasure m ι).real {k | P k} =
      ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter P,
        TauCeti.Probability.multinomialWeightReal (uniformSimplex ι).weights k := by
  have hterm : ∀ k ∈ (Finset.piAntidiag Finset.univ m : Finset (ι → ℕ)),
      ((TauCeti.Probability.multinomialWeight (uniformSimplex ι).weights k • Measure.dirac k)
        {k | P k}).toReal =
      if P k then TauCeti.Probability.multinomialWeightReal (uniformSimplex ι).weights k
      else 0 := by
    intro k _
    by_cases hk : P k <;>
      simp [hk, TauCeti.Probability.multinomialWeight_toReal]
  rw [measureReal_def, uniformMultinomialMeasure_def, TauCeti.Probability.multinomialMeasure_def,
    finset_sum_measure_apply,
    ENNReal.toReal_sum (fun k _ ↦ by
      by_cases hk : P k <;> simp [hk, TauCeti.Probability.multinomialWeight_ne_top]),
    Finset.sum_filter]
  convert Finset.sum_congr rfl hterm

private lemma uniformMultinomialMeasure_real_singleton_of_sum {ι : Type*} [Fintype ι]
    [Nonempty ι] {m : ℕ} {x : ι → ℕ} (hx : ∑ i, x i = m) :
    (uniformMultinomialMeasure m ι).real {x} =
      TauCeti.Probability.multinomialWeightReal (uniformSimplex ι).weights x := by
  rw [uniformMultinomialMeasure_real_singleton, ite_true_of _ hx]

private noncomputable def blockCondFactor (N₁ N₂ m : ℕ) (x₁ : Fin N₁ → ℕ) : ℝ :=
  if ∑ i, x₁ i ≤ m then
    ((m.factorial : ℝ) / (((m - ∑ i, x₁ i).factorial : ℝ) * ∏ i, ((x₁ i).factorial : ℝ))) *
      ((N₂ : ℝ) ^ (m - ∑ i, x₁ i) / ((N₁ + N₂ : ℕ) : ℝ) ^ m)
  else 0

private lemma uniformMultinomialMeasure_real_singleton_sumElim_eq_mul
    (N₁ N₂ : ℕ) [NeZero N₂] (m : ℕ) (x₁ : Fin N₁ → ℕ) (x₂ : Fin N₂ → ℕ) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real {Sum.elim x₁ x₂} =
      blockCondFactor N₁ N₂ m x₁ *
        (if ∑ i, x₁ i ≤ m then
          (uniformMultinomialMeasure (m - ∑ i, x₁ i) (Fin N₂)).real {x₂}
        else 0) := by
  let _ : Nonempty (Fin N₂) := ⟨0⟩
  let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
  dsimp only
  rw [uniformMultinomialMeasure_def, TauCeti.Probability.multinomialMeasure_real_singleton]
  simp only [Fintype.sum_sum_type, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    uniformSimplex_weights_apply, Fintype.card_sum, Fintype.card_fin, NNReal.coe_inv,
    NNReal.coe_natCast]
  by_cases hs : ∑ i, x₁ i ≤ m
  · simp only [blockCondFactor, hs, ↓reduceIte]
    rw [uniformMultinomialMeasure_def, TauCeti.Probability.multinomialMeasure_real_singleton]
    simp only [uniformSimplex_weights_apply, Fintype.card_fin, NNReal.coe_inv, NNReal.coe_natCast]
    by_cases hr : ∑ j, x₂ j = m - ∑ i, x₁ i
    · have htot : ∑ i, x₁ i + ∑ j, x₂ j = m := by omega
      rw [ite_true_of _ htot, ite_true_of _ hr,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        hr, ← pow_add, show ∑ i, x₁ i + (m - ∑ i, x₁ i) = m by omega]
      have hN₂ : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
      have hN₁₂ : ((N₁ + N₂ : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := NeZero.ne N₂; omega)
      have hfr : ((m - ∑ i, x₁ i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfx₁ : (∏ i, ((x₁ i).factorial : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have hfx₂ : (∏ j, ((x₂ j).factorial : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      field_simp [hN₂, hN₁₂, hfr, hfx₁, hfx₂]
      simp only [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hN₁₂),
        mul_inv_cancel₀ (pow_ne_zero _ hN₂)]
    · simp [show ∑ i, x₁ i + ∑ j, x₂ j ≠ m by omega, hr]
  · simp [blockCondFactor, hs, show ∑ i, x₁ i + ∑ j, x₂ j ≠ m by omega]

private lemma uniformMultinomialMeasure_real_fstBlock_eq_blockCondFactor
    (N₁ N₂ : ℕ) [NeZero N₂] (m : ℕ) (x₁ : Fin N₁ → ℕ) :
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
        {z : Fin N₁ ⊕ Fin N₂ → ℕ | (fun i ↦ z (.inl i)) = x₁} =
      blockCondFactor N₁ N₂ m x₁ := by
  classical
  let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
  dsimp only; rw [uniformMultinomialMeasure_real_pred]
  by_cases hs : ∑ i, x₁ i ≤ m
  · have hbij :
        ((Finset.piAntidiag Finset.univ m).filter
          (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦ (fun i ↦ z (.inl i)) = x₁)) =
        (Finset.piAntidiag Finset.univ (m - ∑ i, x₁ i)).image (Sum.elim x₁) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff,
        and_true, Finset.mem_image, Fintype.sum_sum_type]
      refine ⟨fun ⟨hsum, hfst⟩ ↦ ⟨fun j ↦ z (.inr j), ?_, ?_⟩, ?_⟩
      · have hsum' : ∑ i, z (.inl i) + ∑ j, z (.inr j) = m := hsum
        rw [← hfst]; dsimp only; omega
      · subst hfst; ext s; cases s <;> rfl
      · rintro ⟨x₂, hx₂, rfl⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hx₂' : ∑ j, x₂ j = m - ∑ i, x₁ i := hx₂
        exact ⟨by omega, trivial⟩
    rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ funext fun j ↦ congrFun hab (.inr j))]
    have hterm (x₂ : Fin N₂ → ℕ) (hx₂ : x₂ ∈ Finset.piAntidiag Finset.univ (m - ∑ i, x₁ i)) :
        TauCeti.Probability.multinomialWeightReal
            (uniformSimplex (Fin N₁ ⊕ Fin N₂)).weights (Sum.elim x₁ x₂) =
          blockCondFactor N₁ N₂ m x₁ *
            TauCeti.Probability.multinomialWeightReal
              (uniformSimplex (Fin N₂)).weights x₂ := by
      have hx₂_sum : ∑ j, x₂ j = m - ∑ i, x₁ i := (Finset.mem_piAntidiag.mp hx₂).1
      have htot : ∑ s, Sum.elim x₁ x₂ s = m := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; omega
      rw [← uniformMultinomialMeasure_real_singleton_of_sum htot,
        ← uniformMultinomialMeasure_real_singleton_of_sum hx₂_sum,
        uniformMultinomialMeasure_real_singleton_sumElim_eq_mul, ite_true_of _ hs]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    calc blockCondFactor N₁ N₂ m x₁ *
          ∑ i ∈ Finset.piAntidiag Finset.univ (m - ∑ i, x₁ i),
            TauCeti.Probability.multinomialWeightReal (uniformSimplex (Fin N₂)).weights i
        = blockCondFactor N₁ N₂ m x₁ * 1 := by
          congr 1
          convert TauCeti.Probability.sum_multinomialWeightReal_eq_one (m - ∑ i, x₁ i)
            (uniformSimplex (Fin N₂))
      _ = blockCondFactor N₁ N₂ m x₁ := mul_one _
  · have hemp :
        ((Finset.piAntidiag Finset.univ m).filter
          (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦ (fun i ↦ z (.inl i)) = x₁)) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff,
        and_true, Fintype.sum_sum_type, Finset.notMem_empty, iff_false, not_and]
      intro hsum hfst; subst hfst; exact hs (Nat.le.intro hsum)
    rw [hemp]; simp [blockCondFactor, hs]

/-- **Joint-to-conditional factorization** for `uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)`:
the probability of observing `(x₁, x₂)` factors into the marginal probability of `x₁` times the
conditional `uniformMultinomialMeasure (m - ∑ i, x₁ i) (Fin N₂)` mass at `x₂`. -/
theorem uniformMultinomialMeasure_real_singleton_sumElim (N₁ N₂ : ℕ) [NeZero N₂] (m : ℕ)
    (x₁ : Fin N₁ → ℕ) (x₂ : Fin N₂ → ℕ) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real {Sum.elim x₁ x₂} =
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
          {z : Fin N₁ ⊕ Fin N₂ → ℕ | (fun i ↦ z (.inl i)) = x₁} *
        (if ∑ i, x₁ i ≤ m then
          (uniformMultinomialMeasure (m - ∑ i, x₁ i) (Fin N₂)).real {x₂}
        else 0) := by
  dsimp only
  rw [uniformMultinomialMeasure_real_singleton_sumElim_eq_mul,
    uniformMultinomialMeasure_real_fstBlock_eq_blockCondFactor]

private lemma exists_perm_map_finset_eq {α : Type*} {J₁ J₂ : Finset α}
    (hcard : J₁.card = J₂.card) : ∃ e : Equiv.Perm α, J₁.map e.toEmbedding = J₂ := by
  classical
  let eJ : J₁ ≃ J₂ := Fintype.equivOfCardEq (by simpa using hcard)
  refine ⟨Equiv.extendSubtype eJ, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (Equiv.extendSubtype_apply_of_mem eJ x hx ▸ (eJ ⟨x, hx⟩).2),
    fun hy ↦ ⟨(eJ.symm ⟨y, hy⟩ : α), (eJ.symm ⟨y, hy⟩).2, by
      rw [Equiv.extendSubtype_apply_of_mem eJ _ (eJ.symm ⟨y, hy⟩).2]; simp⟩⟩

private lemma identDistrib_finset_agg_uniformMultinomialMeasure (r N₂ : ℕ) [NeZero N₂]
    (agg : (s : Finset (Fin N₂)) → s.Nonempty → (Fin N₂ → ℕ) → ℕ)
    (hagg_map : ∀ (s : Finset (Fin N₂)) (hs : s.Nonempty) (e : Equiv.Perm (Fin N₂))
      (x₂ : Fin N₂ → ℕ),
      agg (s.map e.toEmbedding) (hs.map (f := e.toEmbedding)) x₂ = agg s hs (fun j ↦ x₂ (e j)))
    {J₁ J₂ : Finset (Fin N₂)} (h₁ : J₁.Nonempty) (h₂ : J₂.Nonempty) (hcard : J₁.card = J₂.card) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    IdentDistrib (fun x₂ : Fin N₂ → ℕ ↦ agg J₁ h₁ x₂) (fun x₂ : Fin N₂ → ℕ ↦ agg J₂ h₂ x₂)
      (uniformMultinomialMeasure r (Fin N₂)) (uniformMultinomialMeasure r (Fin N₂)) := by
  obtain ⟨e, he⟩ := exists_perm_map_finset_eq hcard
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : (fun x₂ : Fin N₂ → ℕ ↦ agg J₂ h₂ x₂) =
      (fun x₂ : Fin N₂ → ℕ ↦ agg J₁ h₁ x₂) ∘ (fun x₂ j ↦ x₂ (e j)) := by
    funext x₂
    have hmap : agg J₂ h₂ x₂ =
        agg (J₁.map e.toEmbedding) (h₁.map (f := e.toEmbedding)) x₂ := by subst he; rfl
    rw [hmap, hagg_map]; rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_comp_equiv_uniformMultinomialMeasure]

/-- **Exchangeability of subset maxima**: under `uniformMultinomialMeasure r (Fin N₂)`, the
maximum over any two subsets `J₁, J₂ : Finset (Fin N₂)` of equal cardinality are identically
distributed. -/
theorem identDistrib_finset_sup'_uniformMultinomialMeasure (r N₂ : ℕ) [NeZero N₂]
    {J₁ J₂ : Finset (Fin N₂)} (h₁ : J₁.Nonempty) (h₂ : J₂.Nonempty) (hcard : J₁.card = J₂.card) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    IdentDistrib (fun x₂ : Fin N₂ → ℕ ↦ J₁.sup' h₁ x₂) (fun x₂ : Fin N₂ → ℕ ↦ J₂.sup' h₂ x₂)
      (uniformMultinomialMeasure r (Fin N₂)) (uniformMultinomialMeasure r (Fin N₂)) :=
  identDistrib_finset_agg_uniformMultinomialMeasure r N₂ (fun s hs f ↦ s.sup' hs f)
    (fun _ _ _ _ ↦ Finset.sup'_map _ _) h₁ h₂ hcard

/-- **Exchangeability of subset minima**: under `uniformMultinomialMeasure r (Fin N₂)`, the
minimum over any two subsets `J₁, J₂ : Finset (Fin N₂)` of equal cardinality are identically
distributed. -/
theorem identDistrib_finset_inf'_uniformMultinomialMeasure (r N₂ : ℕ) [NeZero N₂]
    {J₁ J₂ : Finset (Fin N₂)} (h₁ : J₁.Nonempty) (h₂ : J₂.Nonempty) (hcard : J₁.card = J₂.card) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    IdentDistrib (fun x₂ : Fin N₂ → ℕ ↦ J₁.inf' h₁ x₂) (fun x₂ : Fin N₂ → ℕ ↦ J₂.inf' h₂ x₂)
      (uniformMultinomialMeasure r (Fin N₂)) (uniformMultinomialMeasure r (Fin N₂)) :=
  identDistrib_finset_agg_uniformMultinomialMeasure r N₂ (fun s hs f ↦ s.inf' hs f)
    (fun _ _ _ _ ↦ Finset.inf'_map _ _) h₁ h₂ hcard

private lemma uniformMultinomialMeasure_real_block_event (N₁ N₂ : ℕ) [NeZero N₂] (m : ℕ)
    (P : (Fin N₁ → ℕ) → (Fin N₂ → ℕ) → Prop) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
        {z : Fin N₁ ⊕ Fin N₂ → ℕ | P (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))} =
      ∑ s ∈ Finset.Iic m, ∑ x₁ ∈ Finset.piAntidiag Finset.univ s,
        (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
            {z : Fin N₁ ⊕ Fin N₂ → ℕ | (fun i ↦ z (.inl i)) = x₁} *
          (uniformMultinomialMeasure (m - s) (Fin N₂)).real {x₂ : Fin N₂ → ℕ | P x₁ x₂} := by
  classical
  let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
  dsimp only; rw [uniformMultinomialMeasure_real_pred]
  let φ : (Σ s : Finset.Iic m, Σ x₁ : Finset.piAntidiag Finset.univ s.1,
      ((Finset.piAntidiag Finset.univ (m - s.1)).filter (P x₁.1))) → (Fin N₁ ⊕ Fin N₂ → ℕ) :=
    fun t ↦ Sum.elim t.2.1.1 t.2.2.1
  have hbij : Finset.univ.image φ =
      (Finset.piAntidiag Finset.univ m).filter
        (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦ P (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff, and_true, Fintype.sum_sum_type, φ]
    refine ⟨?_, fun ⟨hsum, hP⟩ ↦ ?_⟩
    · rintro ⟨⟨⟨s, hs⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, rfl⟩
      simp only [Finset.mem_Iic] at hs
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff, and_true,
        Finset.mem_filter] at hx₁ hx₂
      have hx₁_sum : ∑ i, x₁ i = s := hx₁
      have hx₂_sum : ∑ j, x₂ j = m - s := hx₂.1
      exact ⟨by simp only [Sum.elim_inl, Sum.elim_inr]; omega, hx₂.2⟩
    · refine ⟨⟨⟨∑ i, z (.inl i), Finset.mem_Iic.mpr (by omega)⟩,
        ⟨_, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩,
        ⟨_, Finset.mem_filter.mpr
          ⟨Finset.mem_piAntidiag.mpr ⟨by dsimp only; omega, fun _ _ ↦ Finset.mem_univ _⟩,
            hP⟩⟩⟩, ?_⟩
      ext u; cases u <;> rfl
  have hinj : ∀ a ∈ (Finset.univ : Finset _), ∀ b ∈ (Finset.univ : Finset _),
      φ a = φ b → a = b := by
    rintro ⟨⟨s, hs⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ _ ⟨⟨s', hs'⟩, ⟨x₁', hx₁'⟩, ⟨x₂', hx₂'⟩⟩ _ hab
    have hx₁_eq : x₁ = x₁' := funext fun i ↦ congrFun hab (.inl i)
    have hx₂_eq : x₂ = x₂' := funext fun j ↦ congrFun hab (.inr j)
    dsimp only at hx₁ hx₁'
    have hs_eq : s = s' := by
      rw [← (Finset.mem_piAntidiag.mp hx₁).1, ← (Finset.mem_piAntidiag.mp hx₁').1, hx₁_eq]
    subst hs_eq; obtain rfl := hx₁_eq; obtain rfl := hx₂_eq; rfl
  rw [← hbij, Finset.sum_image hinj, Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Iic m)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.piAntidiag Finset.univ s.1)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  have hs_eq : ∑ i, x₁.1 i = s.1 := (Finset.mem_piAntidiag.mp x₁.2).1
  have hs_le : ∑ i, x₁.1 i ≤ m := by rw [hs_eq]; exact Finset.mem_Iic.mp s.2
  dsimp only [φ]
  rw [Finset.sum_coe_sort ((Finset.piAntidiag Finset.univ (m - s.1)).filter (P x₁.1))
      (fun y ↦ TauCeti.Probability.multinomialWeightReal
        (uniformSimplex (Fin N₁ ⊕ Fin N₂)).weights (Sum.elim x₁.1 y)),
    Finset.sum_filter, uniformMultinomialMeasure_real_pred (m - s.1) (P x₁.1),
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ hx₂ ↦ ?_
  split_ifs with hP
  · have hx₂_sum : ∑ j, x₂ j = m - s.1 := (Finset.mem_piAntidiag.mp hx₂).1
    have htot : ∑ u, Sum.elim x₁.1 x₂ u = m := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; omega
    have h3 : (uniformMultinomialMeasure (m - ∑ i, x₁.1 i) (Fin N₂)).real {x₂} =
        (uniformMultinomialMeasure (m - s.1) (Fin N₂)).real {x₂} := by rw [hs_eq]
    rw [← uniformMultinomialMeasure_real_singleton_of_sum htot,
      uniformMultinomialMeasure_real_singleton_sumElim, ite_true_of _ hs_le, h3,
      uniformMultinomialMeasure_real_singleton_of_sum hx₂_sum]
  · simp

private lemma identDistrib_randomSet_aux (N₁ N₂ : ℕ) [NeZero N₂] (m q : ℕ) (hq1 : 1 ≤ q)
    (agg : (s : Finset (Fin N₂)) → s.Nonempty → (Fin N₂ → ℕ) → ℕ)
    (hexch : ∀ (r : ℕ) (J₁ J₂ : Finset (Fin N₂)) (h₁ : J₁.Nonempty) (h₂ : J₂.Nonempty),
      J₁.card = J₂.card →
      let _ : Nonempty (Fin N₂) := ⟨0⟩
      IdentDistrib (fun x₂ : Fin N₂ → ℕ ↦ agg J₁ h₁ x₂) (fun x₂ : Fin N₂ → ℕ ↦ agg J₂ h₂ x₂)
        (uniformMultinomialMeasure r (Fin N₂)) (uniformMultinomialMeasure r (Fin N₂)))
    (J : (Fin N₁ → ℕ) → Finset (Fin N₂)) (hJ : ∀ x₁, (J x₁).card = q)
    (J₀ : Finset (Fin N₂)) (hJ₀ : J₀.card = q) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    IdentDistrib
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        agg (J (fun i ↦ z (.inl i)))
          (Finset.card_pos.mp (by have := hJ (fun i ↦ z (.inl i)); omega))
          (fun j ↦ z (.inr j)))
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        agg J₀ (Finset.card_pos.mp (by omega)) (fun j ↦ z (.inr j)))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)) := by
  let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
  have hJ_ne (x₁ : Fin N₁ → ℕ) : (J x₁).Nonempty := Finset.card_pos.mp (by have := hJ x₁; omega)
  have hJ₀_ne : J₀.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun α ↦ (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
  rw [← measureReal_def, ← measureReal_def,
    map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton α),
    map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton α)]
  change (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
      {z : Fin N₁ ⊕ Fin N₂ → ℕ |
        agg (J (fun i ↦ z (.inl i))) (hJ_ne _) (fun j ↦ z (.inr j)) = α} =
    (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)).real
      {z : Fin N₁ ⊕ Fin N₂ → ℕ | agg J₀ hJ₀_ne (fun j ↦ z (.inr j)) = α}
  rw [uniformMultinomialMeasure_real_block_event N₁ N₂ m
      (fun x₁ x₂ ↦ agg (J x₁) (hJ_ne x₁) x₂ = α),
    uniformMultinomialMeasure_real_block_event N₁ N₂ m
      (fun _ x₂ ↦ agg J₀ hJ₀_ne x₂ = α)]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  congr 1
  have hmap_eq := (hexch (m - s) (J x₁) J₀ (hJ_ne x₁) hJ₀_ne ((hJ x₁).trans hJ₀.symm)).map_eq
  have h1 := map_measureReal_apply (μ := uniformMultinomialMeasure (m - s) (Fin N₂))
    (f := fun x₂ ↦ agg (J x₁) (hJ_ne x₁) x₂) Measurable.of_discrete (MeasurableSet.singleton α)
  have h2 := map_measureReal_apply (μ := uniformMultinomialMeasure (m - s) (Fin N₂))
    (f := fun x₂ ↦ agg J₀ hJ₀_ne x₂) Measurable.of_discrete (MeasurableSet.singleton α)
  change (uniformMultinomialMeasure (m - s) (Fin N₂)).real
      ((fun x₂ ↦ agg (J x₁) (hJ_ne x₁) x₂) ⁻¹' {α}) =
    (uniformMultinomialMeasure (m - s) (Fin N₂)).real ((fun x₂ ↦ agg J₀ hJ₀_ne x₂) ⁻¹' {α})
  rw [← h1, ← h2, hmap_eq]

/-- **Lemma 9 (, maximum version)**: if `J : (Fin N₁ → ℕ) → Finset (Fin N₂)`
is any deterministic subset selector of constant cardinality `q` (`1 ≤ q ≤ N₂`), and `J₀` is any
fixed subset of `Fin N₂` of cardinality `q`, then `(J X₁).sup' _ X₂` and `J₀.sup' _ X₂` are
identically distributed under `uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)`. -/
theorem identDistrib_randomSet_sup' (N₁ N₂ : ℕ) [NeZero N₂] (m q : ℕ) (hq1 : 1 ≤ q)
    (_hq2 : q ≤ N₂) (J : (Fin N₁ → ℕ) → Finset (Fin N₂)) (hJ : ∀ x₁, (J x₁).card = q)
    (J₀ : Finset (Fin N₂)) (hJ₀ : J₀.card = q) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    IdentDistrib
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        (J (fun i ↦ z (.inl i))).sup'
          (Finset.card_pos.mp (by have := hJ (fun i ↦ z (.inl i)); omega))
          (fun j ↦ z (.inr j)))
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        J₀.sup' (Finset.card_pos.mp (by omega)) (fun j ↦ z (.inr j)))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)) :=
  identDistrib_randomSet_aux N₁ N₂ m q hq1 (fun s hs f ↦ s.sup' hs f)
    (fun r _ _ h₁ h₂ hc ↦ identDistrib_finset_sup'_uniformMultinomialMeasure r N₂ h₁ h₂ hc)
    J hJ J₀ hJ₀

/-- **Lemma 9 (, minimum version)**: if `J : (Fin N₁ → ℕ) → Finset (Fin N₂)`
is any deterministic subset selector of constant cardinality `q` (`1 ≤ q ≤ N₂`), and `J₀` is any
fixed subset of `Fin N₂` of cardinality `q`, then `(J X₁).inf' _ X₂` and `J₀.inf' _ X₂` are
identically distributed under `uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)`. -/
theorem identDistrib_randomSet_inf' (N₁ N₂ : ℕ) [NeZero N₂] (m q : ℕ) (hq1 : 1 ≤ q)
    (_hq2 : q ≤ N₂) (J : (Fin N₁ → ℕ) → Finset (Fin N₂)) (hJ : ∀ x₁, (J x₁).card = q)
    (J₀ : Finset (Fin N₂)) (hJ₀ : J₀.card = q) :
    let _ : Nonempty (Fin N₂) := ⟨0⟩
    let _ : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨.inr 0⟩
    IdentDistrib
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        (J (fun i ↦ z (.inl i))).inf'
          (Finset.card_pos.mp (by have := hJ (fun i ↦ z (.inl i)); omega))
          (fun j ↦ z (.inr j)))
      (fun z : Fin N₁ ⊕ Fin N₂ → ℕ ↦
        J₀.inf' (Finset.card_pos.mp (by omega)) (fun j ↦ z (.inr j)))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂))
      (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin N₂)) :=
  identDistrib_randomSet_aux N₁ N₂ m q hq1 (fun s hs f ↦ s.inf' hs f)
    (fun r _ _ h₁ h₂ hc ↦ identDistrib_finset_inf'_uniformMultinomialMeasure r N₂ h₁ h₂ hc)
    J hJ J₀ hJ₀

end RandomSetsLemma

/-! ### Section 2: Greedy permutations and greedy expectation bounds -/

section GreedyMethod

/-- The prefix subset `{j : Fin n | j.1 < v}` of the first `v` columns. -/
def rowPrefixFinset (n v : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.1 < v

/-- Definitional formula for `rowPrefixFinset`. -/
theorem rowPrefixFinset_def (n v : ℕ) :
    rowPrefixFinset n v = Finset.univ.filter fun j : Fin n ↦ j.1 < v := (rfl)

/-- Membership characterization for `rowPrefixFinset n v`. -/
@[simp, grind =]
theorem mem_rowPrefixFinset_iff {n v : ℕ} {j : Fin n} :
    j ∈ rowPrefixFinset n v ↔ j.1 < v := by simp [rowPrefixFinset]

/-- Cardinality of `rowPrefixFinset n v` when `v ≤ n`. -/
theorem card_rowPrefixFinset {n v : ℕ} (hvn : v ≤ n) : (rowPrefixFinset n v).card = v := by
  have hbij : (Finset.univ : Finset (Fin v)).image (Fin.castLE hvn) = rowPrefixFinset n v := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_rowPrefixFinset_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hvn), Finset.card_univ,
    Fintype.card_fin]

/-- Nonemptiness of `rowPrefixFinset n v` when `1 ≤ v ≤ n`. -/
theorem rowPrefixFinset_nonempty {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    (rowPrefixFinset n v).Nonempty :=
  ⟨⟨0, by omega⟩, by simp only [mem_rowPrefixFinset_iff]; omega⟩

/-- Maximum over the first `v` columns of row `0` (`0` outside `1 ≤ v ≤ n`). -/
def prefixSup (n v : ℕ) (X : Fin n → Fin n → ℕ) : ℕ :=
  if h : 1 ≤ v ∧ v ≤ n then
    (rowPrefixFinset n v).sup' (rowPrefixFinset_nonempty h.1 h.2) (fun j ↦ X ⟨0, by omega⟩ j)
  else 0

/-- Definitional formula for `prefixSup`. -/
theorem prefixSup_def (n v : ℕ) (X : Fin n → Fin n → ℕ) :
    prefixSup n v X =
      if h : 1 ≤ v ∧ v ≤ n then
        (rowPrefixFinset n v).sup' (rowPrefixFinset_nonempty h.1 h.2) (fun j ↦ X ⟨0, by omega⟩ j)
      else 0 := (rfl)

/-- Unfolding `prefixSup n v X` as `Finset.sup'` when `1 ≤ v ≤ n`. -/
theorem prefixSup_eq_sup' {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (X : Fin n → Fin n → ℕ) :
    prefixSup n v X =
      (rowPrefixFinset n v).sup'
        (rowPrefixFinset_nonempty hv1 hvn) (fun j ↦ X ⟨0, by omega⟩ j) := by
  simp only [prefixSup_def, hv1, hvn, and_self, ↓reduceDIte]

/-- Monotonicity of `prefixSup n v X` in `v` on `1 ≤ v₁ ≤ v₂ ≤ n`. -/
theorem prefixSup_mono {n v₁ v₂ : ℕ} (hv1 : 1 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2 : v₂ ≤ n)
    (X : Fin n → Fin n → ℕ) : prefixSup n v₁ X ≤ prefixSup n v₂ X := by
  rw [prefixSup_eq_sup' hv1 (hv12.trans hv2), prefixSup_eq_sup' (hv1.trans hv12) hv2]
  exact Finset.sup'_mono (fun j ↦ X ⟨0, by omega⟩ j)
    (fun j hj ↦ mem_rowPrefixFinset_iff.mpr (lt_of_lt_of_le (mem_rowPrefixFinset_iff.mp hj) hv12))
    (rowPrefixFinset_nonempty hv1 (hv12.trans hv2))

/-- Minimum over the first `v` columns of row `0` (`0` outside `1 ≤ v ≤ n`). -/
def prefixInf (n v : ℕ) (X : Fin n → Fin n → ℕ) : ℕ :=
  if h : 1 ≤ v ∧ v ≤ n then
    (rowPrefixFinset n v).inf' (rowPrefixFinset_nonempty h.1 h.2) (fun j ↦ X ⟨0, by omega⟩ j)
  else 0

/-- Definitional formula for `prefixInf`. -/
theorem prefixInf_def (n v : ℕ) (X : Fin n → Fin n → ℕ) :
    prefixInf n v X =
      if h : 1 ≤ v ∧ v ≤ n then
        (rowPrefixFinset n v).inf' (rowPrefixFinset_nonempty h.1 h.2) (fun j ↦ X ⟨0, by omega⟩ j)
      else 0 := (rfl)

/-- Unfolding `prefixInf n v X` as `Finset.inf'` when `1 ≤ v ≤ n`. -/
theorem prefixInf_eq_inf' {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (X : Fin n → Fin n → ℕ) :
    prefixInf n v X =
      (rowPrefixFinset n v).inf'
        (rowPrefixFinset_nonempty hv1 hvn) (fun j ↦ X ⟨0, by omega⟩ j) := by
  simp only [prefixInf_def, hv1, hvn, and_self, ↓reduceDIte]

/-- Antitonicity of `prefixInf n v X` in `v` on `1 ≤ v₁ ≤ v₂ ≤ n`. -/
theorem prefixInf_anti {n v₁ v₂ : ℕ} (hv1 : 1 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2 : v₂ ≤ n)
    (X : Fin n → Fin n → ℕ) : prefixInf n v₂ X ≤ prefixInf n v₁ X := by
  rw [prefixInf_eq_inf' (hv1.trans hv12) hv2, prefixInf_eq_inf' hv1 (hv12.trans hv2)]
  exact Finset.inf'_mono (fun j ↦ X ⟨0, by omega⟩ j)
    (fun j hj ↦ mem_rowPrefixFinset_iff.mpr (lt_of_lt_of_le (mem_rowPrefixFinset_iff.mp hj) hv12))
    (rowPrefixFinset_nonempty hv1 (hv12.trans hv2))

/-- For `1 ≤ v ≤ n`, `prefixInf n v X ≤ X 0 0`. -/
theorem prefixInf_le_entry_zero {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (X : Fin n → Fin n → ℕ) :
    prefixInf n v X ≤ X ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [prefixInf_eq_inf' hv1 hvn]
  exact Finset.inf'_le _ (by simp only [mem_rowPrefixFinset_iff]; omega)

private lemma availFinset_nonempty {n k : ℕ} (hk : k < n) (f : Fin k → Fin n) :
    (Finset.univ \ Finset.univ.image f).Nonempty := by
  rw [← Finset.card_pos]
  have hcard : (Finset.univ.image f).card ≤ k :=
    (Finset.card_image_le).trans (by simp [Fintype.card_fin])
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def greedyChoice (isMax : Bool) {n : ℕ} (avail : Finset (Fin n))
    (havail : avail.Nonempty) (row : Fin n → ℕ) : Fin n :=
  if isMax then Classical.choose (Finset.exists_max_image avail row havail)
  else Classical.choose (Finset.exists_min_image avail row havail)

private lemma greedyChoice_mem (isMax : Bool) {n : ℕ} (avail : Finset (Fin n))
    (havail : avail.Nonempty) (row : Fin n → ℕ) :
    greedyChoice isMax avail havail row ∈ avail := by
  unfold greedyChoice; split_ifs
  · exact (Classical.choose_spec (Finset.exists_max_image avail row havail)).1
  · exact (Classical.choose_spec (Finset.exists_min_image avail row havail)).1

private noncomputable def greedyAux (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) :
    (k : ℕ) → k ≤ n → Fin k → Fin n
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := greedyAux isMax X k (Nat.le_of_succ_le hk)
    fun i : Fin (k + 1) ↦
      if hi : i.1 < k then prev ⟨i.1, hi⟩
      else
        greedyChoice isMax (Finset.univ \ Finset.univ.image prev)
          (availFinset_nonempty hk prev) (fun j ↦ X ⟨k, hk⟩ j)

private lemma greedyAux_mem_avail (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) {k : ℕ}
    (hk : k < n) :
    greedyAux isMax X (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ ∈
      Finset.univ \ Finset.univ.image (greedyAux isMax X k (Nat.le_of_lt hk)) := by
  simp only [greedyAux, lt_irrefl, ↓reduceDIte]; exact greedyChoice_mem isMax _ _ _

private lemma greedyAux_injective (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) {k : ℕ}
    (hk : k ≤ n) : Function.Injective (greedyAux isMax X k hk) := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro a b hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [greedyAux, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (ih (Nat.le_of_succ_le hk) hab))
    · have hb_eq : b = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hb) b.isLt)
      subst hb_eq
      have hmem := greedyAux_mem_avail isMax X hk
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      exact False.elim (hmem ⟨⟨a.1, ha⟩, by simpa [greedyAux, ha] using hab⟩)
    · have ha_eq : a = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp ha) a.isLt)
      subst ha_eq
      have hmem := greedyAux_mem_avail isMax X hk
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      exact False.elim (hmem ⟨⟨b.1, hb⟩, by simpa [greedyAux, hb] using hab.symm⟩)
    · exact Fin.ext ((Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp ha) a.isLt).trans
        (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hb) b.isLt).symm)

private lemma greedyAux_congr (isMax : Bool) {n : ℕ} {X Y : Fin n → Fin n → ℕ} {k : ℕ}
    (hk : k ≤ n) (hXY : ∀ r : Fin n, r.1 < k → X r = Y r) :
    greedyAux isMax X k hk = greedyAux isMax Y k hk := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    simp only [greedyAux, ih (Nat.le_of_succ_le hk) fun r hr ↦ hXY r (by omega),
      hXY ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma greedyAux_eq_of_lt (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ n) (i : Fin k) :
    greedyAux isMax X m hm ⟨i.1, lt_of_lt_of_le i.2 hkm⟩ =
      greedyAux isMax X k (hkm.trans hm) i := by
  induction hkm with
  | refl => rfl
  | @step m' hkm' ih =>
    simp only [greedyAux, lt_of_lt_of_le i.2 hkm', ↓reduceDIte]
    exact ih (Nat.le_of_succ_le hm)

/-- Greedy maximizing permutation $\sigma^*$ (`\eqref{greedy}`), choosing at each row $i$ an
available column $j \notin \{\sigma^*(0), \dots, \sigma^*(i-1)\}$ maximizing $X_{ij}$. -/
def greedyMaxPerm {n : ℕ} (X : Fin n → Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (greedyAux true X n le_rfl)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨greedyAux_injective true X le_rfl, rfl⟩)

/-- Greedy minimizing permutation $\sigma_*$, choosing at each row $i$ an available column
$j \notin \{\sigma_*(0), \dots, \sigma_*(i-1)\}$ minimizing $X_{ij}$. -/
def greedyMinPerm {n : ℕ} (X : Fin n → Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (greedyAux false X n le_rfl)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨greedyAux_injective false X le_rfl, rfl⟩)

private noncomputable def greedyAvail (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ \ Finset.univ.image (greedyAux isMax X i.1 (Nat.le_of_lt i.2))

private lemma card_greedyAvail (isMax : Bool) {n : ℕ} (X : Fin n → Fin n → ℕ) (i : Fin n) :
    (greedyAvail isMax X i).card = n - i.1 := by
  simp only [greedyAvail, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (greedyAux_injective isMax X (Nat.le_of_lt i.2)),
    Finset.card_univ, Fintype.card_fin]

private lemma greedyMaxPerm_entry_eq_sup' {n : ℕ} (X : Fin n → Fin n → ℕ) (i : Fin n) :
    X i (greedyMaxPerm X i) =
      (greedyAvail true X i).sup'
        (availFinset_nonempty i.2 (greedyAux true X i.1 (Nat.le_of_lt i.2)))
        (fun j ↦ X i j) := by
  change X i (Equiv.ofBijective (greedyAux true X n le_rfl) _ i) = _
  rw [Equiv.ofBijective_apply,
    greedyAux_eq_of_lt true X (Nat.succ_le_of_lt i.2) le_rfl ⟨i.1, Nat.lt_succ_self i.1⟩]
  simp only [greedyAux, lt_irrefl, ↓reduceDIte, greedyAvail, greedyChoice, ↓reduceIte]
  have hspec := Classical.choose_spec (Finset.exists_max_image _ (fun j ↦ X i j)
    (availFinset_nonempty i.2 (greedyAux true X i.1 (Nat.le_of_lt i.2))))
  exact le_antisymm (Finset.le_sup' _ hspec.1) ((Finset.sup'_le_iff _ _).mpr hspec.2)

private lemma greedyMinPerm_entry_eq_inf' {n : ℕ} (X : Fin n → Fin n → ℕ) (i : Fin n) :
    X i (greedyMinPerm X i) =
      (greedyAvail false X i).inf'
        (availFinset_nonempty i.2 (greedyAux false X i.1 (Nat.le_of_lt i.2)))
        (fun j ↦ X i j) := by
  change X i (Equiv.ofBijective (greedyAux false X n le_rfl) _ i) = _
  rw [Equiv.ofBijective_apply,
    greedyAux_eq_of_lt false X (Nat.succ_le_of_lt i.2) le_rfl ⟨i.1, Nat.lt_succ_self i.1⟩]
  simp only [greedyAux, lt_irrefl, ↓reduceDIte, greedyAvail, greedyChoice,
    Bool.false_eq_true, ↓reduceIte]
  have hspec := Classical.choose_spec (Finset.exists_min_image _ (fun j ↦ X i j)
    (availFinset_nonempty i.2 (greedyAux false X i.1 (Nat.le_of_lt i.2))))
  exact le_antisymm ((Finset.le_inf'_iff _ _).mpr hspec.2) (Finset.inf'_le _ hspec.1)

private noncomputable def rowSplitEquiv {n : ℕ} (i : Fin n) :
    {p : Fin n × Fin n // p.1 ≠ i} ⊕ Fin n ≃ Fin n × Fin n where
  toFun | .inl p => p.1 | .inr j => (i, j)
  invFun p := if h : p.1 = i then .inr p.2 else .inl ⟨p, h⟩
  left_inv s := by cases s with | inl p => simp [p.2] | inr j => simp
  right_inv p := by by_cases h : p.1 = i <;> simp [h, Prod.ext_iff]

private def matOfSplit {N₁ n : ℕ} (eSplit : Fin N₁ ⊕ Fin n ≃ Fin n × Fin n)
    (z : Fin N₁ ⊕ Fin n → ℕ) (r j : Fin n) : ℕ :=
  z (eSplit.symm (r, j))

private lemma identDistrib_greedyStep_aux (isMax : Bool) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (agg : (s : Finset (Fin n)) → s.Nonempty → (Fin n → ℕ) → ℕ)
    (hstep_eq : ∀ X : Fin n → Fin n → ℕ,
      (if isMax then X i (greedyMaxPerm X i) else X i (greedyMinPerm X i)) =
        agg (greedyAvail isMax X i)
          (availFinset_nonempty i.2 (greedyAux isMax X i.1 (Nat.le_of_lt i.2)))
          (fun j ↦ X i j))
    (hL9_agg : ∀ (N₁ : ℕ) (J : (Fin N₁ → ℕ) → Finset (Fin n)) (hJ : ∀ x₁, (J x₁).card = n - i.1),
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let _ : Nonempty (Fin N₁ ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
      IdentDistrib
        (fun z : Fin N₁ ⊕ Fin n → ℕ ↦
          agg (J (fun u ↦ z (.inl u)))
            (Finset.card_pos.mp (by have := hJ (fun u ↦ z (.inl u)); omega))
            (fun j ↦ z (.inr j)))
        (fun z : Fin N₁ ⊕ Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ z (.inr j)))
        (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin n))
        (uniformMultinomialMeasure m (Fin N₁ ⊕ Fin n))) :
    IdentDistrib
      (fun X : Fin n → Fin n → ℕ ↦
        if isMax then X i (greedyMaxPerm X i) else X i (greedyMinPerm X i))
      (fun X : Fin n → Fin n → ℕ ↦
        agg (rowPrefixFinset n (n - i.1))
          (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X ⟨0, hn⟩ j))
      (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨N₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin {p : Fin n × Fin n // p.1 ≠ i}
  let e₁' := e₁.symm
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let _ : Nonempty (Fin N₁ ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
  let eSplit : Fin N₁ ⊕ Fin n ≃ Fin n × Fin n :=
    (e₁'.sumCongr (Equiv.refl (Fin n))).trans (rowSplitEquiv i)
  have hmat_row (z : Fin N₁ ⊕ Fin n → ℕ) (j : Fin n) : matOfSplit eSplit z i j = z (.inr j) := by
    have he : eSplit (.inr j) = (i, j) := by simp [eSplit, rowSplitEquiv]
    dsimp [matOfSplit]; conv_lhs => rw [← he]; exact congrArg z (Equiv.symm_apply_apply eSplit _)
  have hmat_other (z : Fin N₁ ⊕ Fin n → ℕ) (r : Fin n) (hr : r ≠ i) (j : Fin n) :
      matOfSplit eSplit z r j = z (.inl (e₁'.symm ⟨(r, j), hr⟩)) := by
    have he : eSplit (.inl (e₁'.symm ⟨(r, j), hr⟩)) = (r, j) := by simp [eSplit, rowSplitEquiv]
    dsimp [matOfSplit]; conv_lhs => rw [← he]; exact congrArg z (Equiv.symm_apply_apply eSplit _)
  let J : (Fin N₁ → ℕ) → Finset (Fin n) :=
    fun x₁ ↦ greedyAvail isMax (matOfSplit eSplit (Sum.elim x₁ (fun _ ↦ 0))) i
  have hJ_card (x₁ : Fin N₁ → ℕ) : (J x₁).card = n - i.1 := card_greedyAvail isMax _ i
  have hJ_eq (z : Fin N₁ ⊕ Fin n → ℕ) :
      greedyAvail isMax (matOfSplit eSplit z) i = J (fun u ↦ z (.inl u)) := by
    dsimp [J, greedyAvail]; congr 2
    exact greedyAux_congr isMax (Nat.le_of_lt i.2) fun r hr ↦ funext fun j ↦ by
      have hri : r ≠ i := fun h ↦ by subst h; omega
      rw [hmat_other z r hri j,
        hmat_other (Sum.elim (fun u ↦ z (.inl u)) (fun _ ↦ 0)) r hri j]; rfl
  have hsplit_map :
      (multinomialMatrixMeasure m n).map (fun X : Fin n → Fin n → ℕ ↦ fun s : Fin N₁ ⊕ Fin n ↦
        X (eSplit s).1 (eSplit s).2) = uniformMultinomialMeasure m (Fin N₁ ⊕ Fin n) := by
    have hm_curry : Measurable (Function.curry : (Fin n × Fin n → ℕ) → (Fin n → Fin n → ℕ)) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r, j)
    rw [multinomialMatrixMeasure_of_pos m hn, Measure.map_map Measurable.of_discrete hm_curry]
    exact map_precomp_equiv_uniformMultinomialMeasure m eSplit
  have hmat_id (X : Fin n → Fin n → ℕ) :
      matOfSplit eSplit (fun s : Fin N₁ ⊕ Fin n ↦ X (eSplit s).1 (eSplit s).2) = X := by
    funext r j; dsimp [matOfSplit]
    have h := Equiv.apply_symm_apply eSplit (r, j)
    exact congrArg₂ X (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hrow_i :
      IdentDistrib
        (fun X : Fin n → Fin n → ℕ ↦
          if isMax then X i (greedyMaxPerm X i) else X i (greedyMinPerm X i))
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X i j))
        (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n) := by
    refine ⟨(Measurable.of_discrete : Measurable _).aemeasurable,
      (Measurable.of_discrete : Measurable _).aemeasurable, ?_⟩
    have hf1 :
        (fun X : Fin n → Fin n → ℕ ↦
          if isMax then X i (greedyMaxPerm X i) else X i (greedyMinPerm X i)) =
        (fun z : Fin N₁ ⊕ Fin n → ℕ ↦
          agg (J (fun u ↦ z (.inl u)))
            (Finset.card_pos.mp (by rw [hJ_card]; omega)) (fun j ↦ z (.inr j))) ∘
          (fun X : Fin n → Fin n → ℕ ↦ fun s : Fin N₁ ⊕ Fin n ↦ X (eSplit s).1 (eSplit s).2) := by
      funext X; simp only [Function.comp_apply]
      conv_lhs => rw [← hmat_id X, hstep_eq]; simp only [hJ_eq, hmat_row]
    have hf2 :
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X i j)) =
        (fun z : Fin N₁ ⊕ Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ z (.inr j))) ∘
          (fun X : Fin n → Fin n → ℕ ↦ fun s : Fin N₁ ⊕ Fin n ↦ X (eSplit s).1 (eSplit s).2) := by
      funext X; simp only [Function.comp_apply]; conv_lhs => rw [← hmat_id X]; simp only [hmat_row]
    rw [hf1, hf2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hsplit_map,
      (hL9_agg N₁ J hJ_card).map_eq]
  have hswap :
      IdentDistrib
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X i j))
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X ⟨0, hn⟩ j))
        (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n) := by
    refine ⟨(Measurable.of_discrete : Measurable _).aemeasurable,
      (Measurable.of_discrete : Measurable _).aemeasurable, ?_⟩
    have hf :
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X i j)) =
        (fun X : Fin n → Fin n → ℕ ↦
          agg (rowPrefixFinset n (n - i.1))
            (rowPrefixFinset_nonempty (by omega) (by omega)) (fun j ↦ X ⟨0, hn⟩ j)) ∘
          (fun X : Fin n → Fin n → ℕ ↦ fun r j ↦
            X (Equiv.swap ⟨0, hn⟩ i r) (Equiv.refl (Fin n) j)) := by
      funext X; simp [Function.comp_apply]
    rw [hf, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      map_perm_multinomialMatrixMeasure m n (Equiv.swap ⟨0, hn⟩ i) (Equiv.refl (Fin n))]
  exact hrow_i.trans hswap

/-- **Greedy step equidistribution (maximum)**: for `1 ≤ n` and any step `i : Fin n`, the greedy
choice `X i (greedyMaxPerm X i)` is identically distributed with `prefixSup n (n - i.1)` under
`multinomialMatrixMeasure m n`. -/
theorem identDistrib_greedyMaxPerm_entry (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    IdentDistrib (fun X : Fin n → Fin n → ℕ ↦ X i (greedyMaxPerm X i))
      (prefixSup n (n - i.1)) (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n) := by
  have : NeZero n := ⟨by omega⟩
  have h := identDistrib_greedyStep_aux true m hn i (fun s hs f ↦ s.sup' hs f)
    (fun X ↦ by simp [greedyMaxPerm_entry_eq_sup'])
    (fun N₁ J hJ ↦ identDistrib_randomSet_sup' N₁ n m (n - i.1) (by omega) (by omega) J hJ
      (rowPrefixFinset n (n - i.1)) (card_rowPrefixFinset (by omega)))
  rwa [show (fun X : Fin n → Fin n → ℕ ↦
      (rowPrefixFinset n (n - i.1)).sup' (rowPrefixFinset_nonempty (by omega) (by omega))
        (fun j ↦ X ⟨0, hn⟩ j)) = prefixSup n (n - i.1) from
    funext fun X ↦ (prefixSup_eq_sup' (by omega) (by omega) X).symm] at h

/-- **Greedy step equidistribution (minimum)**: for `1 ≤ n` and any step `i : Fin n`, the greedy
choice `X i (greedyMinPerm X i)` is identically distributed with `prefixInf n (n - i.1)` under
`multinomialMatrixMeasure m n`. -/
theorem identDistrib_greedyMinPerm_entry (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    IdentDistrib (fun X : Fin n → Fin n → ℕ ↦ X i (greedyMinPerm X i))
      (prefixInf n (n - i.1)) (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n) := by
  have : NeZero n := ⟨by omega⟩
  have h := identDistrib_greedyStep_aux false m hn i (fun s hs f ↦ s.inf' hs f)
    (fun X ↦ by simp [greedyMinPerm_entry_eq_inf'])
    (fun N₁ J hJ ↦ identDistrib_randomSet_inf' N₁ n m (n - i.1) (by omega) (by omega) J hJ
      (rowPrefixFinset n (n - i.1)) (card_rowPrefixFinset (by omega)))
  rwa [show (fun X : Fin n → Fin n → ℕ ↦
      (rowPrefixFinset n (n - i.1)).inf' (rowPrefixFinset_nonempty (by omega) (by omega))
        (fun j ↦ X ⟨0, hn⟩ j)) = prefixInf n (n - i.1) from
    funext fun X ↦ (prefixInf_eq_inf' (by omega) (by omega) X).symm] at h

private lemma sum_fin_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∑ i : Fin n, g (n - i.1) = ∑ v ∈ Finset.Icc 1 n, g v := by
  refine Finset.sum_nbij' (fun i : Fin n ↦ n - i.1) (fun v ↦ ⟨n - max v 1, by omega⟩)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ by apply Fin.ext; dsimp; omega) ?_ (fun _ _ ↦ rfl)
  intro v hv; rw [Finset.mem_Icc] at hv; dsimp; omega

private lemma sum_integral_greedy_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (perm : (Fin n → Fin n → ℕ) → Equiv.Perm (Fin n)) (pref : ℕ → (Fin n → Fin n → ℕ) → ℕ)
    (hid : ∀ i : Fin n, IdentDistrib (fun X ↦ X i (perm X i)) (pref (n - i.1))
      (multinomialMatrixMeasure m n) (multinomialMatrixMeasure m n)) :
    ∑ v ∈ Finset.Icc 1 n, ∫ X, (pref v X : ℝ) ∂multinomialMatrixMeasure m n =
      ∫ X, assignmentSum X (perm X) ∂multinomialMatrixMeasure m n := by
  have hterm (i : Fin n) :
      ∫ X, (pref (n - i.1) X : ℝ) ∂multinomialMatrixMeasure m n =
        ∫ X, (X i (perm X i) : ℝ) ∂multinomialMatrixMeasure m n :=
    ((hid i).comp (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))).integral_eq.symm
  rw [← sum_fin_eq_sum_Icc hn, Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp_rw [assignmentSum_apply]
  exact (integral_finsetSum Finset.univ fun i _ ↦ integrable_multinomialMatrixMeasure m n _).symm

/-- **Greedy maximum bound (`\eqref{greedy}`)**: under `multinomialMatrixMeasure m n` (`1 ≤ n`),
`∑ v ∈ Finset.Icc 1 n, E[prefixSup n v X] ≤ E[maxAssignment X]`. -/
theorem sum_integral_prefixSup_le_integral_maxAssignment (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ v ∈ Finset.Icc 1 n, ∫ X, (prefixSup n v X : ℝ) ∂multinomialMatrixMeasure m n ≤
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := by
  rw [sum_integral_greedy_eq m hn greedyMaxPerm (prefixSup n)
    (identDistrib_greedyMaxPerm_entry m hn)]
  exact integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ assignmentSum_le_maxAssignment X (greedyMaxPerm X)

/-- **Greedy maximum bound (`\eqref{greedy}`, explicit `Finset.sup'` form)**: under
`multinomialMatrixMeasure m n` (`1 ≤ n`), the sum of expected row-prefix maxima over
`v ∈ Finset.Icc 1 n` is at most `∫ X, maxAssignment X ∂multinomialMatrixMeasure m n`. -/
theorem sum_integral_rowPrefixSup_le_integral_maxAssignment (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ v ∈ (Finset.Icc 1 n).attach,
      ∫ X, ((Finset.univ.filter fun j : Fin n ↦ j.1 < v.1).sup'
        (rowPrefixFinset_def n v.1 ▸
          rowPrefixFinset_nonempty (Finset.mem_Icc.mp v.2).1 (Finset.mem_Icc.mp v.2).2)
        fun j ↦ (X ⟨0, hn⟩ j : ℝ)) ∂multinomialMatrixMeasure m n ≤
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := by
  refine le_trans ?_ (sum_integral_prefixSup_le_integral_maxAssignment m hn)
  rw [← Finset.sum_attach (Finset.Icc 1 n)]
  refine Finset.sum_le_sum fun v _ ↦ le_of_eq (integral_congr_ae (Eventually.of_forall fun X ↦ ?_))
  have hv := Finset.mem_Icc.mp v.2
  simp_rw [← rowPrefixFinset_def]; rw [prefixSup_eq_sup' hv.1 hv.2, cast_finset_sup_nat]

/-- **Greedy minimum bound (`\eqref{greedy}`)**: under `multinomialMatrixMeasure m n` (`1 ≤ n`),
`E[minAssignment X] ≤ ∑ v ∈ Finset.Icc 1 n, E[prefixInf n v X]`. -/
theorem integral_minAssignment_le_sum_integral_prefixInf (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, minAssignment X ∂multinomialMatrixMeasure m n ≤
      ∑ v ∈ Finset.Icc 1 n, ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n := by
  rw [sum_integral_greedy_eq m hn greedyMinPerm (prefixInf n)
    (identDistrib_greedyMinPerm_entry m hn)]
  exact integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ minAssignment_le_assignmentSum X (greedyMinPerm X)

/-- **Greedy minimum bound (`\eqref{greedy}`, explicit `Finset.inf'` form)**: under
`multinomialMatrixMeasure m n` (`1 ≤ n`), `∫ X, minAssignment X ∂multinomialMatrixMeasure m n` is at
most the sum of expected row-prefix minima over `v ∈ Finset.Icc 1 n`. -/
theorem integral_minAssignment_le_sum_integral_rowPrefixInf (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, minAssignment X ∂multinomialMatrixMeasure m n ≤
      ∑ v ∈ (Finset.Icc 1 n).attach,
        ∫ X, ((Finset.univ.filter fun j : Fin n ↦ j.1 < v.1).inf'
          (rowPrefixFinset_def n v.1 ▸
            rowPrefixFinset_nonempty (Finset.mem_Icc.mp v.2).1 (Finset.mem_Icc.mp v.2).2)
          fun j ↦ (X ⟨0, hn⟩ j : ℝ)) ∂multinomialMatrixMeasure m n := by
  refine (integral_minAssignment_le_sum_integral_prefixInf m hn).trans ?_
  rw [← Finset.sum_attach (Finset.Icc 1 n)]
  refine Finset.sum_le_sum fun v _ ↦ le_of_eq (integral_congr_ae (Eventually.of_forall fun X ↦ ?_))
  have hv := Finset.mem_Icc.mp v.2
  simp_rw [← rowPrefixFinset_def]; rw [prefixInf_eq_inf' hv.1 hv.2, cast_finset_inf_nat]

/-- Monotonicity in `v` of `∫ X, (prefixSup n v X : ℝ) ∂multinomialMatrixMeasure m n`. -/
theorem integral_prefixSup_mono (m : ℕ) {n v₁ v₂ : ℕ} (hv1 : 1 ≤ v₁) (hv12 : v₁ ≤ v₂)
    (hv2 : v₂ ≤ n) :
    ∫ X, (prefixSup n v₁ X : ℝ) ∂multinomialMatrixMeasure m n ≤
      ∫ X, (prefixSup n v₂ X : ℝ) ∂multinomialMatrixMeasure m n :=
  integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ Nat.cast_le.mpr (prefixSup_mono hv1 hv12 hv2 X)

/-- Antitonicity in `v` of `∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n`. -/
theorem integral_prefixInf_anti (m : ℕ) {n v₁ v₂ : ℕ} (hv1 : 1 ≤ v₁) (hv12 : v₁ ≤ v₂)
    (hv2 : v₂ ≤ n) :
    ∫ X, (prefixInf n v₂ X : ℝ) ∂multinomialMatrixMeasure m n ≤
      ∫ X, (prefixInf n v₁ X : ℝ) ∂multinomialMatrixMeasure m n :=
  integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ Nat.cast_le.mpr (prefixInf_anti hv1 hv12 hv2 X)

private lemma sum_Icc_tail_const_mul {v₀ n : ℕ} (hvn : v₀ ≤ n) (c : ℝ) :
    ∑ _ ∈ Finset.Icc v₀ n, c = ((n - v₀ + 1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  exact congrArg (· * c) (by exact_mod_cast (by omega : n + 1 - v₀ = n - v₀ + 1))

/-- **Truncated greedy maximum lower bound**: for `1 ≤ v₀ ≤ n`,
`(n - v₀ + 1) * E[prefixSup n v₀ X] ≤ E[maxAssignment X]`. -/
theorem mul_integral_prefixSup_le_integral_maxAssignment (m : ℕ) {n v₀ : ℕ} (hv0 : 1 ≤ v₀)
    (hvn : v₀ ≤ n) :
    ((n - v₀ + 1 : ℕ) : ℝ) * (∫ X, (prefixSup n v₀ X : ℝ) ∂multinomialMatrixMeasure m n) ≤
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := by
  calc ((n - v₀ + 1 : ℕ) : ℝ) * (∫ X, (prefixSup n v₀ X : ℝ) ∂multinomialMatrixMeasure m n)
      = ∑ _ ∈ Finset.Icc v₀ n, ∫ X, (prefixSup n v₀ X : ℝ) ∂multinomialMatrixMeasure m n :=
        (sum_Icc_tail_const_mul hvn _).symm
    _ ≤ ∑ v ∈ Finset.Icc v₀ n, ∫ X, (prefixSup n v X : ℝ) ∂multinomialMatrixMeasure m n :=
        Finset.sum_le_sum fun v hv ↦
          integral_prefixSup_mono m hv0 (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2
    _ ≤ ∑ v ∈ Finset.Icc 1 n, ∫ X, (prefixSup n v X : ℝ) ∂multinomialMatrixMeasure m n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hv0 le_rfl) fun _ _ _ ↦
          integral_nonneg fun _ ↦ Nat.cast_nonneg _
    _ ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n :=
        sum_integral_prefixSup_le_integral_maxAssignment m (by omega)

/-- **Truncated greedy minimum upper bound**: for `1 ≤ v₀ ≤ n`,
`E[minAssignment X] ≤ (v₀ - 1) * (m / n^2) + (n - v₀ + 1) * E[prefixInf n v₀ X]`. -/
theorem integral_minAssignment_le_add_mul_integral_prefixInf (m : ℕ) {n v₀ : ℕ} (hv0 : 1 ≤ v₀)
    (hvn : v₀ ≤ n) :
    ∫ X, minAssignment X ∂multinomialMatrixMeasure m n ≤
      ((v₀ - 1 : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ) ^ 2) +
        ((n - v₀ + 1 : ℕ) : ℝ) * (∫ X, (prefixInf n v₀ X : ℝ) ∂multinomialMatrixMeasure m n) := by
  have hn : 1 ≤ n := by omega
  have h00 :
      ∫ X, (X ⟨0, hn⟩ ⟨0, hn⟩ : ℝ) ∂multinomialMatrixMeasure m n = (m : ℝ) / (n : ℝ) ^ 2 := by
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, matrixCellProb n) Bin(m, matrixCellProb n) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    rw [integral_of_hasLaw_binomial (hcast.fun_comp (hasLaw_eval_multinomialMatrixMeasure m _ _)),
      coe_matrixCellProb_of_one_le hn, mul_comm, div_eq_mul_inv]
  have hhead :
      ∑ v ∈ Finset.Icc 1 (v₀ - 1), ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n ≤
        ((v₀ - 1 : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ) ^ 2) := by
    calc ∑ v ∈ Finset.Icc 1 (v₀ - 1), ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n
        ≤ ∑ _ ∈ Finset.Icc 1 (v₀ - 1),
            ∫ X, (X ⟨0, hn⟩ ⟨0, hn⟩ : ℝ) ∂multinomialMatrixMeasure m n :=
          Finset.sum_le_sum fun v hv ↦ by
            obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
            exact integral_mono (integrable_multinomialMatrixMeasure m n _)
              (integrable_multinomialMatrixMeasure m n _)
              fun X ↦ Nat.cast_le.mpr (prefixInf_le_entry_zero hv1 (by omega) X)
      _ = ((v₀ - 1 : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, h00]
          exact congrArg (· * _) (by exact_mod_cast (by omega : v₀ - 1 = v₀ - 1 + 1 - 1))
  have htail :
      ∑ v ∈ Finset.Icc v₀ n, ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n ≤
        ((n - v₀ + 1 : ℕ) : ℝ) * (∫ X, (prefixInf n v₀ X : ℝ) ∂multinomialMatrixMeasure m n) :=
    (Finset.sum_le_sum fun v hv ↦ integral_prefixInf_anti m hv0 (Finset.mem_Icc.mp hv).1
      (Finset.mem_Icc.mp hv).2).trans_eq (sum_Icc_tail_const_mul hvn _)
  calc ∫ X, minAssignment X ∂multinomialMatrixMeasure m n
      ≤ ∑ v ∈ Finset.Icc 1 n, ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n :=
        integral_minAssignment_le_sum_integral_prefixInf m hn
    _ = ∑ v ∈ Finset.Icc 1 (v₀ - 1), ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n +
          ∑ v ∈ Finset.Icc v₀ n, ∫ X, (prefixInf n v X : ℝ) ∂multinomialMatrixMeasure m n := by
        rw [show Finset.Icc 1 n = Finset.Icc 1 (v₀ - 1) ∪ Finset.Icc v₀ n by
              ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
            simp only [Finset.mem_Icc] at hv1 hv2; omega)]
    _ ≤ ((v₀ - 1 : ℕ) : ℝ) * ((m : ℝ) / (n : ℝ) ^ 2) +
          ((n - v₀ + 1 : ℕ) : ℝ) * (∫ X, (prefixInf n v₀ X : ℝ) ∂multinomialMatrixMeasure m n) :=
        add_le_add hhead htail

end GreedyMethod

/-! ### Section 3: Binomial MGF, Chernoff tail bounds, Poisson approximation, and factorials -/

section BinomialAndPoissonBounds

/-- **Exact binomial moment generating function (`\eqref{Eexp}`)**:
`∫ k, Real.exp (γ * k) ∂Bin(m, p) = (1 + p * (Real.exp γ - 1)) ^ m`. -/
theorem integral_exp_mul_binomial (m : ℕ) (p : unitInterval) (γ : ℝ) :
    ∫ k : ℕ, Real.exp (γ * (k : ℝ)) ∂Bin(m, p) = (1 + (p : ℝ) * (Real.exp γ - 1)) ^ m := by
  have hmgf := TauCeti.Probability.mgf_id_map_cast_binomial m p γ
  rw [mgf, integral_map Measurable.of_discrete.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))] at hmgf
  simpa [id, show 1 - (p : ℝ) + (p : ℝ) * Real.exp γ = 1 + (p : ℝ) * (Real.exp γ - 1) by ring]
    using hmgf

/-- Exact exponential moment for any random variable `X` with law `Bin(m, p)`. -/
theorem integral_exp_mul_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} {p : unitInterval} (hX : HasLaw X Bin(m, p) P) (γ : ℝ) :
    ∫ ω, Real.exp (γ * (X ω : ℝ)) ∂P = (1 + (p : ℝ) * (Real.exp γ - 1)) ^ m := by
  have hcomp := hX.integral_comp (f := fun k : ℕ ↦ Real.exp (γ * (k : ℝ)))
    (Continuous.aestronglyMeasurable (by fun_prop))
  simpa [Function.comp_def, integral_exp_mul_binomial] using hcomp

/-- **Poisson upper bound on the binomial MGF**:
`∫ k, Real.exp (γ * k) ∂Bin(m, p) ≤ Real.exp (m * p * (Real.exp γ - 1))`. -/
theorem integral_exp_mul_binomial_le_exp (m : ℕ) (p : unitInterval) (γ : ℝ) :
    ∫ k : ℕ, Real.exp (γ * (k : ℝ)) ∂Bin(m, p) ≤
      Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp γ - 1)) := by
  rw [integral_exp_mul_binomial]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hexp : 0 < Real.exp γ := Real.exp_pos γ
  calc (1 + (p : ℝ) * (Real.exp γ - 1)) ^ m
      ≤ (Real.exp ((p : ℝ) * (Real.exp γ - 1))) ^ m :=
        pow_le_pow_left₀ (by nlinarith)
          (by linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp γ - 1))]) m
    _ = Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp γ - 1)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma binomial_real_markov_aux (m : ℕ) (p : unitInterval) (c t : ℝ) (E : Set ℕ)
    (hmE : MeasurableSet E) (hind : ∀ k ∈ E, t ≤ c * (k : ℝ)) :
    Bin(m, p).real E ≤ Real.exp (-t) * (1 + (p : ℝ) * (Real.exp c - 1)) ^ m := by
  have hmarkov : Real.exp t * Bin(m, p).real E ≤
      ∫ k : ℕ, Real.exp (c * (k : ℝ)) ∂Bin(m, p) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hmE]
    refine integral_mono (Integrable.indicator (integrable_const _) hmE)
      (integrable_binomial _) fun k ↦ ?_
    by_cases hk : k ∈ E
    · rw [Set.indicator_of_mem hk]; exact Real.exp_le_exp.mpr (hind k hk)
    · rw [Set.indicator_of_notMem hk]; exact (Real.exp_pos _).le
  rw [integral_exp_mul_binomial] at hmarkov
  calc Bin(m, p).real E
      = Real.exp (-t) * (Real.exp t * Bin(m, p).real E) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t) * (1 + (p : ℝ) * (Real.exp c - 1)) ^ m :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

private lemma binomial_real_poisson_of_mgf_le {m : ℕ} {p : unitInterval} {E : Set ℕ} {c u : ℝ}
    (hmgf : Bin(m, p).real E ≤ Real.exp u * (1 + (p : ℝ) * (Real.exp c - 1)) ^ m) :
    Bin(m, p).real E ≤ Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp c - 1) + u) := by
  have hbound := integral_exp_mul_binomial_le_exp m p c
  rw [integral_exp_mul_binomial] at hbound
  calc Bin(m, p).real E
      ≤ Real.exp u * (1 + (p : ℝ) * (Real.exp c - 1)) ^ m := hmgf
    _ ≤ Real.exp u * Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp c - 1)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp c - 1) + u) := by rw [← Real.exp_add]; ring_nf

/-- **Exponential Chebyshev upper tail bound (`\eqref{Cheb}`)**: for `0 ≤ γ` and `a : ℝ`,
`Bin(m, p).real {k : ℕ | a ≤ (k : ℝ)} ≤ Real.exp (-γ * a) * (1 + p * (Real.exp γ - 1)) ^ m`. -/
theorem binomial_real_ge_le_exp_mul_mgf (m : ℕ) (p : unitInterval) {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Bin(m, p).real {k : ℕ | a ≤ (k : ℝ)} ≤
      Real.exp (-γ * a) * (1 + (p : ℝ) * (Real.exp γ - 1)) ^ m := by
  simpa [neg_mul] using binomial_real_markov_aux m p γ (γ * a) {k : ℕ | a ≤ (k : ℝ)}
    ((measurable_of_countable _ : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Ici)
    fun _ hk ↦ mul_le_mul_of_nonneg_left hk hγ

/-- **Poisson-form exponential Chebyshev upper tail bound**: for `0 ≤ γ` and `a : ℝ`,
`Bin(m, p).real {k : ℕ | a ≤ (k : ℝ)} ≤ Real.exp (m * p * (Real.exp γ - 1) - γ * a)`. -/
theorem binomial_real_ge_le_exp_poisson (m : ℕ) (p : unitInterval) {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Bin(m, p).real {k : ℕ | a ≤ (k : ℝ)} ≤
      Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp γ - 1) - γ * a) := by
  simpa [sub_eq_add_neg] using
    binomial_real_poisson_of_mgf_le (binomial_real_ge_le_exp_mul_mgf m p hγ a)

/-- **Exponential Chebyshev lower tail bound**: for `0 ≤ γ` and `a : ℝ`,
`Bin(m, p).real {k : ℕ | (k : ℝ) ≤ a} ≤ Real.exp (γ * a) * (1 + p * (Real.exp (-γ) - 1)) ^ m`. -/
theorem binomial_real_le_le_exp_mul_mgf (m : ℕ) (p : unitInterval) {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Bin(m, p).real {k : ℕ | (k : ℝ) ≤ a} ≤
      Real.exp (γ * a) * (1 + (p : ℝ) * (Real.exp (-γ) - 1)) ^ m := by
  simpa [neg_mul] using binomial_real_markov_aux m p (-γ) (-γ * a) {k : ℕ | (k : ℝ) ≤ a}
    ((measurable_of_countable _ : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Iic)
    fun k hk ↦ by nlinarith [show (k : ℝ) ≤ a from hk]

/-- **Poisson-form exponential Chebyshev lower tail bound**: for `0 ≤ γ` and `a : ℝ`,
`Bin(m, p).real {k : ℕ | (k : ℝ) ≤ a} ≤ Real.exp (m * p * (Real.exp (-γ) - 1) + γ * a)`. -/
theorem binomial_real_le_le_exp_poisson (m : ℕ) (p : unitInterval) {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Bin(m, p).real {k : ℕ | (k : ℝ) ≤ a} ≤
      Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp (-γ) - 1) + γ * a) :=
  binomial_real_poisson_of_mgf_le (binomial_real_le_le_exp_mul_mgf m p hγ a)

private lemma measureReal_union_le_mul_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v m : ℕ} {p : unitInterval} {X : Fin v → Ω → ℕ}
    (hX : ∀ j, HasLaw (X j) Bin(m, p) P) {E : Set Ω} {S : Set ℕ} (hmS : MeasurableSet S)
    (hsub : E ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin v)), {ω | X j ω ∈ S}) :
    P.real E ≤ (v : ℝ) * Bin(m, p).real S := by
  calc P.real E
      ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin v)), {ω | X j ω ∈ S}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin v)), P.real {ω | X j ω ∈ S} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ = (v : ℝ) * Bin(m, p).real S := by
        simp [fun j ↦ (hX j).measureReal_eq (p := (· ∈ S)) hmS]

/-- Union upper-tail bound for `v` arbitrarily dependent `Bin(m, p)` variables:
`P(max_j X_j ≥ a) ≤ v * P(Bin(m, p) ≥ a)`. -/
theorem measureReal_sup'_ge_le_mul_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ} (hX : ∀ j, HasLaw (X j) Bin(m, p) P) (a : ℝ) :
    P.real {ω | a ≤ Finset.univ.sup' h (fun j ↦ (X j ω : ℝ))} ≤
      (v : ℝ) * Bin(m, p).real {k : ℕ | a ≤ (k : ℝ)} :=
  measureReal_union_le_mul_binomial hX
    ((measurable_of_countable _ : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Ici)
    fun _ hω ↦ let ⟨j, _, hj⟩ := (Finset.le_sup'_iff h (f := fun j ↦ (X j _ : ℝ))).mp hω
      Set.mem_biUnion (Finset.mem_univ j) hj

/-- Union lower-tail bound for `v` arbitrarily dependent `Bin(m, p)` variables:
`P(min_j X_j ≤ a) ≤ v * P(Bin(m, p) ≤ a)`. -/
theorem measureReal_inf'_le_le_mul_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ} (hX : ∀ j, HasLaw (X j) Bin(m, p) P) (a : ℝ) :
    P.real {ω | Finset.univ.inf' h (fun j ↦ (X j ω : ℝ)) ≤ a} ≤
      (v : ℝ) * Bin(m, p).real {k : ℕ | (k : ℝ) ≤ a} :=
  measureReal_union_le_mul_binomial hX
    ((measurable_of_countable _ : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Iic)
    fun _ hω ↦ let ⟨j, _, hj⟩ := (Finset.inf'_le_iff h (f := fun j ↦ (X j _ : ℝ))).mp hω
      Set.mem_biUnion (Finset.mem_univ j) hj

private lemma one_sub_probReal_pow_le_exp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) (v : ℕ) :
    (1 - μ.real S) ^ v ≤ Real.exp (-(v : ℝ) * μ.real S) := by
  calc (1 - μ.real S) ^ v
      ≤ (Real.exp (-μ.real S)) ^ v :=
        pow_le_pow_left₀ (by linarith [measureReal_le_one (μ := μ) (s := S)])
          (by linarith [Real.add_one_le_exp (-μ.real S)]) v
    _ = Real.exp (-(v : ℝ) * μ.real S) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Negative-association exponential maximum-tail bound (`\eqref{step3_a}`)**:
for a negatively associated `Bin(m, p)` family `X : Fin v → Ω → ℕ`,
`P(max_j X_j ≤ t) ≤ exp (-v * P(t < Bin(m, p)))`. -/
theorem measureReal_sup'_le_le_exp_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ}
    (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P) (t : ℕ) :
    P.real {ω | Finset.univ.sup' h (fun j ↦ X j ω) ≤ t} ≤
      Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Ioi t)) := by
  rw [show {ω | Finset.univ.sup' h (fun j ↦ X j ω) ≤ t} = {ω | ∀ j : Fin v, X j ω ≤ t} by
    ext ω; simp [Finset.sup'_le_iff]]
  calc P.real {ω | ∀ j : Fin v, X j ω ≤ t}
      ≤ (Bin(m, p).real (Set.Iic t)) ^ v :=
        measureReal_forall_le_of_isNegAssociated_binomial hna hX t
    _ = (1 - Bin(m, p).real (Set.Ioi t)) ^ v := by
        rw [show (Set.Iic t : Set ℕ) = (Set.Ioi t)ᶜ by ext k; simp,
          probReal_compl_eq_one_sub measurableSet_Ioi]
    _ ≤ Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Ioi t)) :=
        one_sub_probReal_pow_le_exp Bin(m, p) (Set.Ioi t) v

/-- **Negative-association exponential minimum-tail bound**:
for a negatively associated `Bin(m, p)` family `X : Fin v → Ω → ℕ`,
`P(t < min_j X_j) ≤ exp (-v * P(Bin(m, p) ≤ t))`. -/
theorem measureReal_lt_inf'_le_exp_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ}
    (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P) (t : ℕ) :
    P.real {ω | t < Finset.univ.inf' h (fun j ↦ X j ω)} ≤
      Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic t)) := by
  rw [show {ω | t < Finset.univ.inf' h (fun j ↦ X j ω)} = {ω | ∀ j : Fin v, t < X j ω} by
    ext ω; simp [Finset.lt_inf'_iff]]
  calc P.real {ω | ∀ j : Fin v, t < X j ω}
      ≤ (Bin(m, p).real (Set.Ioi t)) ^ v :=
        measureReal_forall_gt_of_isNegAssociated_binomial hna hX t
    _ = (1 - Bin(m, p).real (Set.Iic t)) ^ v := by
        rw [show (Set.Ioi t : Set ℕ) = (Set.Iic t)ᶜ by ext k; simp,
          probReal_compl_eq_one_sub measurableSet_Iic]
    _ ≤ Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic t)) :=
        one_sub_probReal_pow_le_exp Bin(m, p) (Set.Iic t) v

/-- **Expectation-via-tail-integral upper bound (`ℝ≥0∞` form)**: for any integrable `Z : Ω → ℝ` on
a probability space `(Ω, P)` and threshold `t : ℝ`,
`ENNReal.ofReal (∫ ω, Z ω ∂P - t) ≤ ∫⁻ u in Set.Ioi 0, P {ω | t + u ≤ Z ω}`. -/
theorem ofReal_integral_sub_le_lintegral_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) (t : ℝ) :
    ENNReal.ofReal (∫ ω, Z ω ∂P - t) ≤ ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | t + u ≤ Z ω} := by
  let Y : Ω → ℝ := fun ω ↦ max (Z ω - t) 0
  have hY_int : Integrable Y P := (hZ.sub (integrable_const t)).sup (integrable_const 0)
  have hY_nn : 0 ≤ᵐ[P] Y := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hY_eq : ∫ ω, Y ω ∂P = ENNReal.toReal (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY_int]
    have hneg : (∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hY_nn] with ω hω; simp [ENNReal.ofReal_eq_zero, show 0 ≤ Y ω from hω]
    simp [hneg]
  have hlayer : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | t + u ≤ Z ω} := by
    rw [lintegral_eq_lintegral_meas_lt P hY_nn hY_int.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 0 < u) ↦ measure_mono fun ω hω ↦ ?_
    change u < Y ω at hω; change t + u ≤ Z ω
    rcases lt_max_iff.mp hω with h1 | h2 <;> linarith
  have hsub : ∫ ω, Z ω ∂P - t ≤ ∫ ω, Y ω ∂P := by
    have ht : ∫ _ : Ω, t ∂P = t := by simp
    rw [← ht, ← integral_sub hZ (integrable_const t)]
    exact integral_mono (hZ.sub (integrable_const t)) hY_int fun _ ↦ le_max_left _ _
  exact (ENNReal.ofReal_le_ofReal hsub).trans
    ((hY_eq ▸ ENNReal.ofReal_toReal_le).trans hlayer)

/-- **Exponential-tail expectation bound**: if `P.real {ω | t + u ≤ Z ω} ≤ C * Real.exp (-γ * u)`
for all `u > 0` (`0 ≤ C`, `0 < γ`), then `∫ ω, Z ω ∂P ≤ t + C / γ`. -/
theorem integral_le_add_div_of_tail_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) {t C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (htail : ∀ u : ℝ, 0 < u → P.real {ω | t + u ≤ Z ω} ≤ C * Real.exp (-γ * u)) :
    ∫ ω, Z ω ∂P ≤ t + C / γ := by
  have hg := integral_exp_neg_mul_rpow (p := (1 : ℝ)) zero_lt_one hγ
  simp only [Real.rpow_one, inv_one, one_div] at hg
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one,
    show (-1 : ℝ) / 1 = -1 by norm_num] at hg
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-γ * u)) (Set.Ioi (0 : ℝ)) := by
    by_contra hnot; rw [integral_undef hnot] at hg
    have : 0 < γ ^ (-1 : ℝ) := Real.rpow_pos_of_pos hγ _; linarith
  have hval_exp : (∫ u in Set.Ioi (0 : ℝ), C * Real.exp (-γ * u)) = C / γ := by
    rw [integral_const_mul, hg, Real.rpow_neg_one, div_eq_mul_inv]
  have hle_lint : (∫⁻ u in Set.Ioi (0 : ℝ), P {ω | t + u ≤ Z ω}) ≤ ENNReal.ofReal (C / γ) := by
    calc (∫⁻ u in Set.Ioi (0 : ℝ), P {ω | t + u ≤ Z ω})
        ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-γ * u)) :=
          setLIntegral_mono' measurableSet_Ioi fun u hu ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
            exact ENNReal.ofReal_le_ofReal (htail u hu)
      _ = ENNReal.ofReal (C / γ) := by
          rw [← hval_exp, ofReal_integral_eq_lintegral_ofReal (h1.const_mul C)
            (Eventually.of_forall fun _ ↦ by positivity)]
  have hsub := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_sub_le_lintegral_tail hZ t).trans hle_lint)
  linarith

/-- Poisson probability mass $e^{-\lambda} \lambda^k / k!$. -/
def poissonPmf (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Definitional formula for `poissonPmf`. -/
theorem poissonPmf_def (lam : ℝ) (k : ℕ) :
    poissonPmf lam k = Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := (rfl)

/-- Nonnegativity of `poissonPmf lam k` for `0 ≤ lam`. -/
theorem poissonPmf_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poissonPmf lam k := by
  rw [poissonPmf_def]; positivity

/-- Positivity of `poissonPmf lam k` when `0 < lam` or `k = 0`. -/
theorem poissonPmf_pos {lam : ℝ} {k : ℕ} (h : 0 < lam ∨ k = 0) : 0 < poissonPmf lam k := by
  rw [poissonPmf_def]; rcases h with hlam | rfl
  · positivity
  · simp [Real.exp_pos]

private lemma binomial_real_singleton_eq_descFactorial (m k : ℕ) (p : unitInterval) :
    Bin(m, p).real {k} =
      ((m.descFactorial k : ℕ) : ℝ) * (p : ℝ) ^ k / (k.factorial : ℝ) *
        (1 - (p : ℝ)) ^ (m - k) := by
  rw [binomial_real_singleton, Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial m k)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  ring

/-- **Non-asymptotic Binomial-to-Poisson upper bound (`Step 1`)**: for `k ≤ m`,
`Bin(m, p).real {k} ≤ poissonPmf (m * p) k * Real.exp (p * k)`. -/
theorem binomial_real_singleton_le_poissonPmf_mul_exp {m k : ℕ} (hkm : k ≤ m)
    (p : unitInterval) :
    Bin(m, p).real {k} ≤ poissonPmf ((m : ℝ) * (p : ℝ)) k * Real.exp ((p : ℝ) * (k : ℝ)) := by
  rw [binomial_real_singleton_eq_descFactorial, poissonPmf_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1p_le : (1 - (p : ℝ)) ^ (m - k) ≤
      Real.exp (-((m : ℝ) * (p : ℝ))) * Real.exp ((p : ℝ) * (k : ℝ)) := by
    calc (1 - (p : ℝ)) ^ (m - k)
        ≤ (Real.exp (-(p : ℝ))) ^ (m - k) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) (m - k)
      _ = Real.exp (-((m : ℝ) * (p : ℝ))) * Real.exp ((p : ℝ) * (k : ℝ)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hkm, ← Real.exp_add]; congr 1; ring
  have hdesc : ((m.descFactorial k : ℕ) : ℝ) * (p : ℝ) ^ k / (k.factorial : ℝ) ≤
      ((m : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ) := by
    rw [mul_pow]; gcongr; exact_mod_cast Nat.descFactorial_le_pow m k
  calc ((m.descFactorial k : ℕ) : ℝ) * (p : ℝ) ^ k / (k.factorial : ℝ) *
        (1 - (p : ℝ)) ^ (m - k)
      ≤ (((m : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-((m : ℝ) * (p : ℝ))) * Real.exp ((p : ℝ) * (k : ℝ))) :=
        mul_le_mul hdesc h1p_le (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp (-((m : ℝ) * (p : ℝ))) * ((m : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ) *
          Real.exp ((p : ℝ) * (k : ℝ)) := by ring

private lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hd_g : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivAt g ((-1) / (1 - t) + 1 + 2 * t) t := by
    intro t ht; rw [interior_Icc] at ht
    have hd1 : HasDerivAt (fun s ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (((hd1.log (by linarith [ht.2])).add (hasDerivAt_id t)).add
      (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_
      (fun t ht ↦ (hd_g t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) (continuousOn_pow 2)
      refine Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_
      intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.2]
    · rw [(hd_g t ht).deriv]; rw [interior_Icc] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      rw [show (-1) / (1 - t) + 1 + 2 * t = (t * (1 - 2 * t)) / (1 - t) by
        field_simp [hpos.ne']; ring]
      exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) hpos.le
  have hg0 : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hg0
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))

private lemma exp_neg_sq_div_le_descFactorial_div_pow {m k : ℕ} (hm : 1 ≤ m) (hkm : 2 * k ≤ m) :
    (m : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2 / (m : ℝ))) ≤ ((m.descFactorial k : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2k : 2 * (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hprod_eq : ((m.descFactorial k : ℕ) : ℝ) =
      (m : ℝ) ^ k * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (m : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
        ((m - j : ℕ) : ℝ) = (m : ℝ) * (1 - (j : ℝ) / (m : ℝ)) := by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]; field_simp [hm_pos.ne']
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm_pos.le k)
  have hterm_le (j : ℕ) (hj : j ∈ Finset.range k) :
      Real.exp (-((j : ℝ) / (m : ℝ)) - ((j : ℝ) / (m : ℝ)) ^ 2) ≤ 1 - (j : ℝ) / (m : ℝ) := by
    have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
    exact exp_neg_sub_sq_le_one_sub (by positivity)
      ((div_le_div_iff₀ hm_pos (by norm_num)).mpr (by linarith))
  have hcast : (∑ j ∈ Finset.range k, (j : ℝ)) * 2 = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul,
      Finset.sum_range_id_mul_two]
  have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
  have hsum_j : (∑ j ∈ Finset.range k, (j : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hkm_half : (k : ℝ) / (m : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hm_pos (by norm_num)).mpr (by linarith)
  have hsum_lin : (∑ j ∈ Finset.range k, (j : ℝ) / (m : ℝ)) ≤ (k : ℝ) ^ 2 / (2 * (m : ℝ)) := by
    rw [← Finset.sum_div, div_le_div_iff₀ hm_pos (by positivity)]; nlinarith [hm_pos]
  have hsum_sq : (∑ j ∈ Finset.range k, ((j : ℝ) / (m : ℝ)) ^ 2) ≤
      (k : ℝ) ^ 2 / (2 * (m : ℝ)) := by
    calc ∑ j ∈ Finset.range k, ((j : ℝ) / (m : ℝ)) ^ 2
        ≤ ∑ _ ∈ Finset.range k, ((k : ℝ) / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_range.mp hj).le; gcongr
      _ = ((k : ℝ) / (m : ℝ)) * ((k : ℝ) ^ 2 / (m : ℝ)) := by simp; ring
      _ ≤ (1 / 2) * ((k : ℝ) ^ 2 / (m : ℝ)) := mul_le_mul_of_nonneg_right hkm_half (by positivity)
      _ = (k : ℝ) ^ 2 / (2 * (m : ℝ)) := by ring
  have hhalf : (k : ℝ) ^ 2 / (2 * (m : ℝ)) + (k : ℝ) ^ 2 / (2 * (m : ℝ)) =
      (k : ℝ) ^ 2 / (m : ℝ) := by ring
  have hexp_le : -((k : ℝ) ^ 2 / (m : ℝ)) ≤
      ∑ j ∈ Finset.range k, (-((j : ℝ) / (m : ℝ)) - ((j : ℝ) / (m : ℝ)) ^ 2) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; linarith
  have hprod_le :
      ∏ j ∈ Finset.range k, Real.exp (-((j : ℝ) / (m : ℝ)) - ((j : ℝ) / (m : ℝ)) ^ 2) ≤
        ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (m : ℝ)) := by
    suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < k) →
        ∏ j ∈ s, Real.exp (-((j : ℝ) / (m : ℝ)) - ((j : ℝ) / (m : ℝ)) ^ 2) ≤
          ∏ j ∈ s, (1 - (j : ℝ) / (m : ℝ)) from
      this (Finset.range k) fun _ hj ↦ Finset.mem_range.mp hj
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le := hterm_le a (Finset.mem_range.mpr (hs a (Finset.mem_insert_self a s)))
      exact mul_le_mul ha_le (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) ((Real.exp_pos _).le.trans ha_le)
  exact (Real.exp_le_exp.mpr hexp_le).trans ((Real.exp_sum _ _).trans_le hprod_le)

/-- **Non-asymptotic Binomial-to-Poisson lower bound (`Step 1`)**: for `1 ≤ m`, `2 * k ≤ m`, and
`p ≤ 1 / 2`,
`poissonPmf (m * p) k * Real.exp (-(p ^ 2 * m + k ^ 2 / m)) ≤ Bin(m, p).real {k}`. -/
theorem poissonPmf_mul_exp_le_binomial_real_singleton {m k : ℕ} (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    poissonPmf ((m : ℝ) * (p : ℝ)) k *
        Real.exp (-((p : ℝ) ^ 2 * (m : ℝ) + (k : ℝ) ^ 2 / (m : ℝ))) ≤
      Bin(m, p).real {k} := by
  rw [binomial_real_singleton_eq_descFactorial, poissonPmf_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p_ge : Real.exp (-((m : ℝ) * (p : ℝ)) - (p : ℝ) ^ 2 * (m : ℝ)) ≤
      (1 - (p : ℝ)) ^ (m - k) := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_sq_le_one_sub hp0 hp) (m - k)
    rw [← Real.exp_nat_mul] at hpow
    have hmk_le : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
    exact (Real.exp_le_exp.mpr (by nlinarith [show -(p : ℝ) - (p : ℝ) ^ 2 ≤ 0 by nlinarith])).trans
      hpow
  have hdiv : ((m : ℝ) * (p : ℝ)) ^ k * Real.exp (-((k : ℝ) ^ 2 / (m : ℝ))) / (k.factorial : ℝ) ≤
      ((m.descFactorial k : ℕ) : ℝ) * (p : ℝ) ^ k / (k.factorial : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [mul_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (exp_neg_sq_div_le_descFactorial_div_pow hm hkm)
      (pow_nonneg hp0 k)
  calc Real.exp (-((m : ℝ) * (p : ℝ))) * ((m : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((p : ℝ) ^ 2 * (m : ℝ) + (k : ℝ) ^ 2 / (m : ℝ)))
      = (((m : ℝ) * (p : ℝ)) ^ k * Real.exp (-((k : ℝ) ^ 2 / (m : ℝ))) / (k.factorial : ℝ)) *
          Real.exp (-((m : ℝ) * (p : ℝ)) - (p : ℝ) ^ 2 * (m : ℝ)) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; congr 1
        rw [mul_comm (Real.exp (-((m : ℝ) * (p : ℝ)))), mul_assoc, mul_assoc,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ (((m.descFactorial k : ℕ) : ℝ) * (p : ℝ) ^ k / (k.factorial : ℝ)) *
          (1 - (p : ℝ)) ^ (m - k) :=
        mul_le_mul hdiv h1p_ge (Real.exp_pos _).le (by positivity)

/-- **Asymptotic Binomial-to-Poisson point-mass equivalence (`Step 1`, line 540)**:
along any filter `l` where `p_n^2 m_n → 0`, `p_n k_n → 0`, `k_n^2 / m_n → 0`, and
`0 < m_n * p_n ∨ k_n = 0` eventually, `Bin(m_n, p_n).real {k_n} / poissonPmf (m_n * p_n) k_n → 1`.
-/
theorem tendsto_binomial_real_singleton_div_poissonPmf {α : Type*} {l : Filter α}
    {m k : α → ℕ} {p : α → unitInterval}
    (hp2m : Tendsto (fun n ↦ (p n : ℝ) ^ 2 * (m n : ℝ)) l (𝓝 0))
    (hpk : Tendsto (fun n ↦ (p n : ℝ) * (k n : ℝ)) l (𝓝 0))
    (hk2m : Tendsto (fun n ↦ ((k n : ℝ) ^ 2) / (m n : ℝ)) l (𝓝 0))
    (hpos : ∀ᶠ n in l, 0 < (m n : ℝ) * (p n : ℝ) ∨ k n = 0) :
    Tendsto (fun n ↦ Bin(m n, p n).real {k n} / poissonPmf ((m n : ℝ) * (p n : ℝ)) (k n))
      l (𝓝 1) := by
  have hev_bounds :
      ∀ᶠ n in l,
        Real.exp (-((p n : ℝ) ^ 2 * (m n : ℝ) + (k n : ℝ) ^ 2 / (m n : ℝ))) ≤
          Bin(m n, p n).real {k n} / poissonPmf ((m n : ℝ) * (p n : ℝ)) (k n) ∧
        Bin(m n, p n).real {k n} / poissonPmf ((m n : ℝ) * (p n : ℝ)) (k n) ≤
          Real.exp ((p n : ℝ) * (k n : ℝ)) := by
    filter_upwards [(tendsto_order.mp hk2m).2 (1 / 4) (by norm_num),
      (tendsto_order.mp hp2m).2 (1 / 4) (by norm_num), hpos] with n hk2 hn_p2 hpos_n
    have hpois : 0 < poissonPmf ((m n : ℝ) * (p n : ℝ)) (k n) := poissonPmf_pos hpos_n
    by_cases hm0 : m n = 0
    · have hk0 : k n = 0 := by rcases hpos_n with hmp | hk0 <;> simp_all
      simp [hm0, hk0, binomial_zero, poissonPmf_def]
    · have hm1 : 1 ≤ m n := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm1
      have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm1
      have hp_le : (p n : ℝ) ≤ 1 / 2 := by
        have := le_mul_of_one_le_right (sq_nonneg (p n : ℝ)) hm_ge1; nlinarith [(p n).2.1]
      have h2k : 2 * k n ≤ m n := by
        by_contra hlt
        have hgt : (m n : ℝ) < 2 * (k n : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hlt
        have hsq : (m n : ℝ) ^ 2 < 4 * (k n : ℝ) ^ 2 := by nlinarith
        have h1 : (m n : ℝ) ≤ (m n : ℝ) ^ 2 := le_self_pow₀ hm_ge1 (by omega)
        rw [div_lt_iff₀ hm_pos] at hk2; linarith
      refine ⟨(le_div_iff₀ hpois).mpr ?_, (div_le_iff₀ hpois).mpr ?_⟩
      · rw [mul_comm]; exact poissonPmf_mul_exp_le_binomial_real_singleton hm1 h2k hp_le
      · rw [mul_comm]; exact binomial_real_singleton_le_poissonPmf_mul_exp (by omega) (p n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (hp2m.add hk2m).neg)
    (by simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hpk)
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

/-- **Elementary Stirling factorial lower bound**: `((k : ℝ) / Real.exp 1) ^ k ≤ k.factorial` for
all `k : ℕ`. -/
theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ k =>
    have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.one_le_sqrt]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    exact (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right h2pi (by positivity)).trans (Stirling.le_factorial_stirling _))

/-- **Stirling-monotone factorial upper bound**: for `1 ≤ k`,
`(k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k`. -/
theorem factorial_le_exp_mul_sqrt_mul_pow_div_exp {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hant := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hant
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity),
    Real.sqrt_mul (by norm_num)] at hant
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact hant.trans_eq (by field_simp [hrt2])

/-- **Elementary polynomial-factor factorial upper bound**: for `1 ≤ k`,
`(k.factorial : ℝ) ≤ Real.exp 1 * k * ((k : ℝ) / Real.exp 1) ^ k`. -/
theorem factorial_le_exp_mul_self_mul_pow_div_exp {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  exact (factorial_le_exp_mul_sqrt_mul_pow_div_exp hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos 1).le)
      (by positivity))

end BinomialAndPoissonBounds

end Papers.arxiv_2209_05028
