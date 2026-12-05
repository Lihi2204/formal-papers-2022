module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v1),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_15162.CycleEnum
public import Papers.arxiv_2210_15162.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2210_15162.Switching
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Expected Short-Cycle Bounds and High-Probability Sparsity in Random Regular Graphs

This module formalizes the short-cycle expectation bound and high-probability cycle-sparsity theorem
for random `d`-regular simple graphs:

1. **Unoriented cycle-presence probability bound**: for any candidate `t`-cycle edge set `s` in the
   complete graph on `Fin n` with `1 ≤ d` and `8 * d ^ 2 + 2 * t < n`, the probability under
   `Papers.arxiv_2210_15162.uniformRegularMeasure n d` that `s ⊆ G.edgeSet` is strictly less than
   `(d / n) ^ t` (`Papers.arxiv_2210_15162.uniformRegularMeasure_real_cycle_lt_div_pow`).
2. **Expected short-cycle sum and `O(1)` upper bounds**: the upper-bound sum
   `Papers.arxiv_2210_15162.blakesleeCycleSum n d m` over cycle lengths `2 ≤ t ≤ m`, its
   `n`-independent bound `Papers.arxiv_2210_15162.blakesleeCycleSum_le_const` valid for all
   `d, m : ℕ`, the largest-term bound `m * (d ^ m / (2 * m)) = d ^ m / 2` for `2 ≤ d` and `1 ≤ m`
   (`Papers.arxiv_2210_15162.blakesleeCycleSum_le_mul_max_term`), and the expectation inequality
   `∫ G, (shortCycleCount G m : ℝ) ∂(uniformRegularMeasure n d) ≤ blakesleeCycleSum n d m`
   (`Papers.arxiv_2210_15162.integral_shortCycleCount_le_blakesleeCycleSum`).
3. **Markov's inequality and sublinear short-cycle count with high probability**: Markov's
   inequality for nonnegative graph observables under `uniformRegularMeasure`
   (`Papers.arxiv_2210_15162.markov_uniformRegularMeasure_real_ge_le`), the high-probability bound
   showing that a random `d`-regular graph has fewer than `c * n` cycles of length at most `m` for
   every `m > 0` and `c > 0`
   (`Papers.arxiv_2210_15162.shortCycleCount_lt_mul_withHighProbability`), and its `o(n)`
   packaging (`Papers.arxiv_2210_15162.isLittleOWithHighProbability_shortCycleCount`).

## Main declarations

- `Papers.arxiv_2210_15162.uniformRegularMeasure_real_cycle_lt_div_pow`.
- `Papers.arxiv_2210_15162.blakesleeCycleSum`,
  `Papers.arxiv_2210_15162.blakesleeCycleSum_def`,
  `Papers.arxiv_2210_15162.blakesleeCycleSum_le_const`,
  `Papers.arxiv_2210_15162.blakesleeCycleSum_le_mul_max_term`,
  `Papers.arxiv_2210_15162.shortCycleCount_mono`,
  `Papers.arxiv_2210_15162.integral_shortCycleCount_le_blakesleeCycleSum`.
- `Papers.arxiv_2210_15162.markov_uniformRegularMeasure_real_ge_le`,
  `Papers.arxiv_2210_15162.shortCycleCount_lt_mul_withHighProbability`,
  `Papers.arxiv_2210_15162.isLittleOWithHighProbability_shortCycleCount`.

## Source correspondence

`arXiv:2210.15162v1`, Section 2 (Results):
- `\label{thm:one}`, cycle-appearance probability `< (d / n) ^ t`:
  `uniformRegularMeasure_real_cycle_lt_div_pow`.
- `\label{thm:one}`, expected short-cycle upper-bound sum
  `∑_{t = 2}^m (n.choose t) * (t! / (2 * t)) * (d / n) ^ t` and largest-term bound
  `m * (d ^ m / (2 * m))`: `blakesleeCycleSum`, `blakesleeCycleSum_le_const`,
  `blakesleeCycleSum_le_mul_max_term`, `integral_shortCycleCount_le_blakesleeCycleSum`.
- `\label{thm:one}`, Markov's inequality and high-probability bound `< c * n` for cycles of length
  at most `m`: `markov_uniformRegularMeasure_real_ge_le`,
  `shortCycleCount_lt_mul_withHighProbability`, `isLittleOWithHighProbability_shortCycleCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Cycle-appearance probability bound under `uniformRegularMeasure` -/

section CycleProbability

/-- For `1 ≤ d` and any `t`-cycle edge set `s` of the complete graph on `Fin n` with
`8 * d ^ 2 + 2 * t < n`, the probability under `uniformRegularMeasure n d` that a random
`d`-regular simple graph contains all edges of `s` is strictly less than `(d / n) ^ t`. -/
theorem uniformRegularMeasure_real_cycle_lt_div_pow {n d t : ℕ}
    {s : Set (Sym2 (Fin n))} (hd : 1 ≤ d)
    (hs : IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s) (ht : s.ncard = t)
    (hN : 8 * d ^ 2 + 2 * t < n) :
    (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | s ⊆ G.edgeSet} <
      ((d : ℝ) / (n : ℝ)) ^ t := by
  obtain ⟨ht3, f, rfl⟩ := hs.exists_injective_fin ht
  rw [uniformRegularMeasure_def, regularDegreeSeq_def]
  have hcard : 8 * d ^ 2 + 2 * t < Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using hN
  simpa [Fintype.card_fin] using
    uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow (V := Fin n) hd ht3 hcard f

end CycleProbability

/-! ### 2. Expected short-cycle upper-bound sum and `O(1)` estimates -/

section ExpectationBound

/-- Upper-bound sum `∑ t ∈ Finset.Icc 2 m, (n.choose t) * (t! / (2 * t)) * (d / n) ^ t` for the
expected number of simple cycles of length at most `m` in a random `d`-regular graph on `n`
vertices. -/
noncomputable def blakesleeCycleSum (n d m : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 2 m,
    (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) * ((d : ℝ) / (n : ℝ)) ^ t

/-- Definitional equality for `Papers.arxiv_2210_15162.blakesleeCycleSum`. -/
theorem blakesleeCycleSum_def (n d m : ℕ) :
    blakesleeCycleSum n d m =
      ∑ t ∈ Finset.Icc 2 m,
        (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) * ((d : ℝ) / (n : ℝ)) ^ t := by
  rfl

private lemma blakesleeCycleTerm_le (n d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) * ((d : ℝ) / (n : ℝ)) ^ t ≤
      (d : ℝ) ^ t / (2 * (t : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht0 : t ≠ 0 := by omega
    simp only [Nat.cast_zero, div_zero, zero_pow ht0, mul_zero]
    positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ t := pow_pos hnR t
    have hdesc_nat : n.choose t * t.factorial ≤ n ^ t := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n t
    have hdesc : (n.choose t : ℝ) * (t.factorial : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast hdesc_nat
    have hratio : ((n.choose t : ℝ) * (t.factorial : ℝ)) / (n : ℝ) ^ t ≤ 1 :=
      (div_le_one hpow_pos).mpr hdesc
    have hrew :
        (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) * ((d : ℝ) / (n : ℝ)) ^ t =
          (((n.choose t : ℝ) * (t.factorial : ℝ)) / (n : ℝ) ^ t) *
            ((d : ℝ) ^ t / (2 * (t : ℝ))) := by
      rw [div_pow]
      ring
    rw [hrew]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ (d : ℝ) ^ t / (2 * (t : ℝ)))

/-- Uniform `n`-independent upper bound on `blakesleeCycleSum n d m`, valid for all `n d m : ℕ`. -/
theorem blakesleeCycleSum_le_const (n d m : ℕ) :
    blakesleeCycleSum n d m ≤ ∑ t ∈ Finset.Icc 2 m, (d : ℝ) ^ t / (2 * (t : ℝ)) := by
  rw [blakesleeCycleSum_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  exact blakesleeCycleTerm_le n d (by omega)

private lemma pow_div_two_mul_mono {d : ℕ} (hd : 2 ≤ d) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      (d : ℝ) ^ a / (2 * (a : ℝ)) ≤ (d : ℝ) ^ b / (2 * (b : ℝ)) := by
  intro a b ha1 hab
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih =>
    refine ih.trans ?_
    have hk1 : 1 ≤ k := ha1.trans hak
    have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hk1pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hkpos hk1pos, pow_succ]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hdk : (k : ℝ) + 1 ≤ (d : ℝ) * (k : ℝ) := by nlinarith
    have hpow_nn : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hdk hpow_nn]

/-- For `2 ≤ d` and `1 ≤ m`, `blakesleeCycleSum n d m` is bounded above by `m` times its largest
upper-bound term `d ^ m / (2 * m)`, which equals `d ^ m / 2`. -/
theorem blakesleeCycleSum_le_mul_max_term {n d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    blakesleeCycleSum n d m ≤ (m : ℝ) * ((d : ℝ) ^ m / (2 * (m : ℝ))) ∧
      (m : ℝ) * ((d : ℝ) ^ m / (2 * (m : ℝ))) = (d : ℝ) ^ m / 2 := by
  refine ⟨?_, ?_⟩
  · have hsum_le :
        ∑ t ∈ Finset.Icc 2 m, (d : ℝ) ^ t / (2 * (t : ℝ)) ≤
          ∑ _ ∈ Finset.Icc 2 m, (d : ℝ) ^ m / (2 * (m : ℝ)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      obtain ⟨ht2, htm⟩ := Finset.mem_Icc.mp ht
      exact pow_div_two_mul_mono hd (by omega) htm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_le : (#(Finset.Icc 2 m) : ℝ) ≤ (m : ℝ) := by
      have hnat : #(Finset.Icc 2 m) ≤ m := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast hnat
    exact (blakesleeCycleSum_le_const n d m).trans
      (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
  · have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp

private instance instIsFiniteMeasureUniformRegularMeasure (n d : ℕ) :
    IsFiniteMeasure (uniformRegularMeasure n d) := by
  rw [uniformRegularMeasure_eq_uniformOn]
  by_cases hne : (prescribedDegreeSet (regularDegreeSeq n d)).Nonempty
  · have : IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (prescribedDegreeSet (regularDegreeSeq n d))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) hne
    infer_instance
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, ProbabilityTheory.uniformOn_empty_meas]
    infer_instance

/-- Monotonicity of `shortCycleCount G m` in the cycle-length cutoff `m` on a finite vertex
type. -/
theorem shortCycleCount_mono {V : Type*} [Finite V] (G : SimpleGraph V) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    shortCycleCount G m₁ ≤ shortCycleCount G m₂ := by
  have : Fintype V := Fintype.ofFinite V
  rw [shortCycleCount_def, shortCycleCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨hs, hle⟩ ↦ ⟨hs, hle.trans hm⟩) (Set.toFinite _)

private lemma integral_shortCycleCount_eq_sum (n d m : ℕ) :
    ∫ G, (shortCycleCount G m : ℝ) ∂(uniformRegularMeasure n d) =
      ∑ t ∈ Finset.Icc 3 m,
        ∑ s ∈ ({s : Set (Sym2 (Fin n)) |
            IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.toFinite).toFinset,
          (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | s ⊆ G.edgeSet} := by
  classical
  let μ := uniformRegularMeasure n d
  let Cyc (t : ℕ) : Finset (Set (Sym2 (Fin n))) :=
    ({s : Set (Sym2 (Fin n)) |
      IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.toFinite).toFinset
  have hcount (G : SimpleGraph (Fin n)) (t : ℕ) :
      ({s : Set (Sym2 (Fin n)) | IsCycleEdgeSet G s ∧ s.ncard = t}.ncard : ℝ) =
        ∑ s ∈ Cyc t, if s ⊆ G.edgeSet then (1 : ℝ) else 0 := by
    have hset : {s : Set (Sym2 (Fin n)) | IsCycleEdgeSet G s ∧ s.ncard = t} =
        (((Cyc t).filter fun s ↦ s ⊆ G.edgeSet : Finset (Set (Sym2 (Fin n)))) :
          Set (Set (Sym2 (Fin n)))) := by
      ext s
      simp only [Cyc, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      rw [isCycleEdgeSet_iff_top_and_subset]
      tauto
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  have hG (G : SimpleGraph (Fin n)) :
      (shortCycleCount G m : ℝ) =
        ∑ t ∈ Finset.Icc 3 m, ∑ s ∈ Cyc t, if s ⊆ G.edgeSet then (1 : ℝ) else 0 := by
    rw [shortCycleCount_eq_sum_Icc, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hcount G t
  change ∫ G, (shortCycleCount G m : ℝ) ∂μ =
    ∑ t ∈ Finset.Icc 3 m, ∑ s ∈ Cyc t, μ.real {G : SimpleGraph (Fin n) | s ⊆ G.edgeSet}
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hite (G : SimpleGraph (Fin n)) :
      μ.real {G} * (if s ⊆ G.edgeSet then (1 : ℝ) else 0) =
        if s ⊆ G.edgeSet then μ.real {G} else 0 := by
    split_ifs <;> ring
  simp_rw [hite, ← Finset.sum_filter]
  rw [sum_measureReal_singleton]
  congr 1
  ext G
  simp

/-- **Expected short-cycle upper bound**: for `1 ≤ d`, `2 ≤ m`, and `8 * d ^ 2 + 2 * m < n`, the
expected number of unoriented simple cycles of length at most `m` in a random `d`-regular graph on
`Fin n` is at most `blakesleeCycleSum n d m`. -/
theorem integral_shortCycleCount_le_blakesleeCycleSum {n d m : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hN : 8 * d ^ 2 + 2 * m < n) :
    ∫ G, (shortCycleCount G m : ℝ) ∂(uniformRegularMeasure n d) ≤
      blakesleeCycleSum n d m := by
  classical
  rw [integral_shortCycleCount_eq_sum, blakesleeCycleSum_def]
  have hIcc : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2not : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
  rw [hIcc, Finset.sum_insert h2not]
  have hterm2_nn :
      0 ≤ (n.choose 2 : ℝ) * (((2 : ℕ).factorial : ℝ) / (2 * (2 : ℝ))) *
        ((d : ℝ) / (n : ℝ)) ^ 2 := by
    positivity
  have hsum3 :
      ∑ t ∈ Finset.Icc 3 m,
          ∑ s ∈ ({s : Set (Sym2 (Fin n)) |
              IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.toFinite).toFinset,
            (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | s ⊆ G.edgeSet} ≤
        ∑ t ∈ Finset.Icc 3 m,
          (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) *
            ((d : ℝ) / (n : ℝ)) ^ t := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht3, htm⟩ := Finset.mem_Icc.mp ht
    have htN : 8 * d ^ 2 + 2 * t < n := by omega
    have htn : t ≤ n := by omega
    let Cyc : Finset (Set (Sym2 (Fin n))) :=
      ({s : Set (Sym2 (Fin n)) |
        IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.toFinite).toFinset
    have hinner :
        ∑ s ∈ Cyc, (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | s ⊆ G.edgeSet} ≤
          ∑ _ ∈ Cyc, ((d : ℝ) / (n : ℝ)) ^ t := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      simp only [Cyc, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
      exact (uniformRegularMeasure_real_cycle_lt_div_pow hd hs.1 hs.2 htN).le
    rw [Finset.sum_const, nsmul_eq_mul] at hinner
    have hcard_cast :
        (#Cyc : ℝ) = (n.choose t : ℝ) * ((t.factorial : ℝ) / (2 * (t : ℝ))) := by
      have hnc : {s : Set (Sym2 (Fin n)) |
          IsCycleEdgeSet (⊤ : SimpleGraph (Fin n)) s ∧ s.ncard = t}.ncard = #Cyc :=
        Set.ncard_eq_toFinset_card _ _
      rw [← Nat.cast_inj (R := ℝ)] at hnc
      rw [← hnc]
      exact ncard_isCycleEdgeSet_top_cast ht3 htn
    exact hinner.trans_eq (by rw [hcard_cast])
  linarith

end ExpectationBound

/-! ### 3. Markov's inequality and high-probability short-cycle sparsity -/

section HighProbabilitySparsity

/-- **Markov's inequality for `uniformRegularMeasure`**: for any nonnegative graph observable
`X : SimpleGraph (Fin n) → ℝ` and threshold `t > 0`, the probability under
`uniformRegularMeasure n d` that `t ≤ X G` is at most `(∫ G, X G ∂(uniformRegularMeasure n d)) / t`.
-/
theorem markov_uniformRegularMeasure_real_ge_le {n d : ℕ}
    {X : SimpleGraph (Fin n) → ℝ} {t : ℝ} (hX : ∀ G, 0 ≤ X G) (ht : 0 < t) :
    (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | t ≤ X G} ≤
      (∫ G, X G ∂(uniformRegularMeasure n d)) / t := by
  rw [le_div_iff₀' ht]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX) Integrable.of_finite t

private lemma shortCycleCount_eq_zero_of_mem_regularDegreeSeq_zero {n m : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ prescribedDegreeSet (regularDegreeSeq n 0)) :
    shortCycleCount G m = 0 := by
  have hdeg : ∀ v : Fin n, (G.neighborSet v).ncard = 0 :=
    mem_prescribedDegreeSet_regularDegreeSeq.mp hG
  have hedge : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hnb0 : G.neighborSet u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (hdeg u)
    have hmem : v ∈ G.neighborSet u := hadj
    rw [hnb0] at hmem
    exact hmem
  rw [shortCycleCount_def]
  have hempty : {s : Set (Sym2 (Fin n)) | IsCycleEdgeSet G s ∧ s.ncard ≤ m} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs _
    have hsub : s ⊆ ∅ := hedge ▸ hs.subset_edgeSet
    have hs0 : s = ∅ := Set.subset_empty_iff.mp hsub
    have h3 := hs.three_le_ncard
    rw [hs0, Set.ncard_empty] at h3
    omega
  rw [hempty, Set.ncard_empty]

private lemma integral_shortCycleCount_zero_degree (n m : ℕ) :
    ∫ G, (shortCycleCount G m : ℝ) ∂(uniformRegularMeasure n 0) = 0 := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_eq_zero fun G _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hG : G ∈ prescribedDegreeSet (regularDegreeSeq n 0)
  · rw [shortCycleCount_eq_zero_of_mem_regularDegreeSeq_zero hG]
    simp
  · have hmeas0 : (uniformRegularMeasure n 0).real {G} = 0 := by
      rw [uniformRegularMeasure_eq_uniformOn]
      have hmeas : MeasurableSet (prescribedDegreeSet (regularDegreeSeq n 0)) :=
        (Set.toFinite _).measurableSet
      have hinter : prescribedDegreeSet (regularDegreeSeq n 0) ∩ {G} = ∅ := by
        ext H
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro hH rfl
        exact hG hH
      simp [Measure.real, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hmeas, hinter]
    rw [hmeas0, zero_mul]

/-- In a random `d`-regular simple graph on `n` vertices, for any positive integer `m` and any real
constant `c > 0`, there are fewer than `c * n` simple cycles of length `m` or less with high
probability. -/
theorem shortCycleCount_lt_mul_withHighProbability (d m : ℕ) (hm : 0 < m)
    (c : ℝ) (hc : 0 < c) :
    WithHighProbability d (fun n G ↦ (shortCycleCount G m : ℝ) < c * (n : ℝ)) := by
  set M : ℕ := m + 1
  have hM2 : 2 ≤ M := Nat.succ_le_succ hm
  let C : ℝ := ∑ t ∈ Finset.Icc 2 M, (d : ℝ) ^ t / (2 * (t : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun t _ ↦ by positivity
  let N : ℕ := 8 * d ^ 2 + 2 * M + 1
  let b : ℕ → ℝ := fun n ↦ (C / c) * (n : ℝ)⁻¹
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [b, mul_zero] using hinv.const_mul (C / c)
  refine withHighProbability_of_eventually_compl_le (N := N) hb fun n hn _ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by dsimp only [N] at hn; omega
    exact Nat.cast_pos.mpr this
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hsub :
      {G : SimpleGraph (Fin n) | ¬ (shortCycleCount G m : ℝ) < c * (n : ℝ)} ⊆
        {G : SimpleGraph (Fin n) | c * (n : ℝ) ≤ (shortCycleCount G M : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_lt] at hG ⊢
    have hmono : (shortCycleCount G m : ℝ) ≤ (shortCycleCount G M : ℝ) := by
      exact_mod_cast shortCycleCount_mono G (Nat.le_succ m)
    exact hG.trans hmono
  have hexp_le : ∫ G, (shortCycleCount G M : ℝ) ∂(uniformRegularMeasure n d) ≤ C := by
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · rw [integral_shortCycleCount_zero_degree]
      exact hC_nn
    · have hN_lt : 8 * d ^ 2 + 2 * M < n := by dsimp only [N] at hn; omega
      exact (integral_shortCycleCount_le_blakesleeCycleSum hd1 hM2 hN_lt).trans
        (blakesleeCycleSum_le_const n d M)
  calc (uniformRegularMeasure n d).real
          {G : SimpleGraph (Fin n) | ¬ (shortCycleCount G m : ℝ) < c * (n : ℝ)}
      ≤ (uniformRegularMeasure n d).real
          {G : SimpleGraph (Fin n) | c * (n : ℝ) ≤ (shortCycleCount G M : ℝ)} :=
        measureReal_mono hsub
    _ ≤ (∫ G, (shortCycleCount G M : ℝ) ∂(uniformRegularMeasure n d)) / (c * (n : ℝ)) :=
        markov_uniformRegularMeasure_real_ge_le (fun G ↦ Nat.cast_nonneg _) hcn_pos
    _ ≤ C / (c * (n : ℝ)) := div_le_div_of_nonneg_right hexp_le hcn_pos.le
    _ = b n := by dsimp only [b]; ring

/-- For every degree `d : ℕ` and positive integer `m`, the short-cycle count `shortCycleCount G m`
is `o(n)` with high probability under the uniform `d`-regular simple graph law. -/
theorem isLittleOWithHighProbability_shortCycleCount (d m : ℕ) (hm : 0 < m) :
    IsLittleOWithHighProbability d
      (fun _ G ↦ (shortCycleCount G m : ℝ)) (fun n ↦ (n : ℝ)) := by
  rw [isLittleOWithHighProbability_iff]
  intro c hc
  exact shortCycleCount_lt_mul_withHighProbability d m hm c hc

end HighProbabilitySparsity

end Papers.arxiv_2210_15162
