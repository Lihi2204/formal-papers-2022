module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2208_04216.BasicGraph
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Sampling, Scattering Lemma, and Concentration Tools

This module formalizes the probabilistic primitives used throughout Sections 3.2–3.3 and Section 4
of `arXiv:2208.04216`, building directly on `Cslib.Probability.PMF` and
`CslibFrontier.Probability.Concentration`:

## Main definitions

- `sampleFinset`: `m` i.i.d. uniform draws (with replacement) from a nonempty `Finset Y`.
- `sampleCount`: empirical count `count(u, X)` over a tuple of `K` vertices `X : Fin K → V`.
- `iterProcess`: `T`-step adaptive randomized process tracking a binary progress indicator.

## Main results

- `sampleFinset_miss_le_exp`: exact exponential hitting bound
  `Pr[S ∩ R = ∅] ≤ exp(-m |R| / |Y|)` for `R ⊆ Y`.
- `lemma_elements_scattered`: **Lemma `lem:elements_scattered`** (`main.tex:541-553`) — a sample
  of `m ≥ 4 √|V|` elements from a union `Y` of `c ≤ |V|` directed paths leaves every sample-free
  subsegment of every path of length `< 2 s` (where `s = ⌈|Y| log |V| / √|V|⌉`) with probability
  at least `1 - 1 / |V|²`.
- `eq1a_hoeffding`, `eq1b_hoeffding`, `eq2a_hoeffding`, `eq2b_hoeffding`: **Equations (1)–(2)**
  (`main.tex:1211-1225`) — concentration of `count(s, X_s)` for descendant-count estimation.
- `adaptive_bernoulli_tail_le`: MGF Chernoff tail bound for adaptive `PMF` processes with uniform
  conditional step-progress probability `≥ p`.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

section Sampling

variable {V : Type*} [Fintype V]

/-- `m` independent uniform draws (with replacement) from a nonempty finite set `Y`. -/
noncomputable def sampleFinset (Y : Finset V) (hY : Y.Nonempty) (m : ℕ) : PMF (Fin m → V) :=
  Cslib.Probability.PMF.pi fun _ : Fin m => Cslib.Probability.PMF.uniformOfFinset Y hY

/-- Support of `sampleFinset Y hY m`: tuples whose coordinates all lie in `Y`. -/
theorem mem_support_sampleFinset_iff {Y : Finset V} (hY : Y.Nonempty) {m : ℕ}
    (s : Fin m → V) :
    s ∈ (sampleFinset Y hY m).support ↔ ∀ i : Fin m, s i ∈ Y := by
  simp only [sampleFinset, PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply, ne_eq,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  refine forall_congr' fun i => ?_
  by_cases hi : s i ∈ Y
  · simp [hi]
  · simp [hi]

/-- Exact probability that `m` i.i.d. uniform draws from `Y` all avoid `R ⊆ Y` is at most
`exp (-m * |R| / |Y|)`. -/
theorem sampleFinset_miss_le_exp {Y R : Finset V} (hY : Y.Nonempty)
    (hRY : R ⊆ Y) (m : ℕ) :
    ((sampleFinset Y hY m).toOuterMeasure {s : Fin m → V | ∀ i : Fin m, s i ∉ R}).toReal ≤
      Real.exp (-((m : ℝ) * (R.card : ℝ) / (Y.card : ℝ))) := by
  classical
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hRle : (R.card : ℝ) ≤ (Y.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hRY)
  have hprob : ((sampleFinset Y hY m).toOuterMeasure
      {s : Fin m → V | ∀ i : Fin m, s i ∉ R}).toReal =
      (1 - (R.card : ℝ) / (Y.card : ℝ)) ^ m := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hterm : ∀ s : Fin m → V,
        (if s ∈ {s : Fin m → V | ∀ i : Fin m, s i ∉ R} then
          ((sampleFinset Y hY m) s).toReal else 0) =
        ∏ i : Fin m,
          if s i ∈ Y \ R then ((Y.card : ℝ))⁻¹ else 0 := by
      intro s
      simp only [Set.mem_ofPred_eq, sampleFinset, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod, Cslib.Probability.PMF.uniformOfFinset_apply]
      by_cases hall : ∀ i : Fin m, s i ∈ Y \ R
      · have hnotR : ∀ i : Fin m, s i ∉ R := fun i => (Finset.mem_sdiff.mp (hall i)).2
        rw [ite_eq_left hnotR]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hiY : s i ∈ Y := (Finset.mem_sdiff.mp (hall i)).1
        simp [hall i, hiY, ENNReal.toReal_inv]
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hprod0 : (∏ i : Fin m, if s i ∈ Y \ R then ((Y.card : ℝ))⁻¹ else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        rw [hprod0]
        split_ifs with hnotR
        · have hi0notY : s i0 ∉ Y := fun h => hi0 (Finset.mem_sdiff.mpr ⟨h, hnotR i0⟩)
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0notY])
        · rfl
    trans (∑ s : Fin m → V, ∏ i : Fin m, if s i ∈ Y \ R then ((Y.card : ℝ))⁻¹ else 0)
    · refine Finset.sum_congr rfl fun s _ => ?_
      convert hterm s
    rw [← Fintype.prod_sum (f := fun (_ : Fin m) (a : V) =>
      if a ∈ Y \ R then ((Y.card : ℝ))⁻¹ else 0)]
    have hsum_single : ∑ a : V, (if a ∈ Y \ R then ((Y.card : ℝ))⁻¹ else 0) =
        1 - (R.card : ℝ) / (Y.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hRY, Nat.cast_sub (Finset.card_le_card hRY)]
      field_simp
    simp only [hsum_single, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprob]
  have hp1 : (R.card : ℝ) / (Y.card : ℝ) ≤ 1 := (div_le_one hYpos).mpr hRle
  have hle : (m : ℝ) * (R.card : ℝ) / (Y.card : ℝ) ≤ (m : ℝ) * ((R.card : ℝ) / (Y.card : ℝ)) := by
    rw [mul_div_assoc]
  exact Real.one_sub_pow_le_exp hp1 hle

/-- **Lemma `lem:elements_scattered` (`main.tex:541-553`)**:
Let `Y` be covered by a family `P` of at most `c ≤ |V|` duplicate-free paths (`p ∈ P` with
`∀ x ∈ p, x ∈ Y`), and let `m` satisfy `4 √|V| ≤ m`. For `s = max 1 ⌈|Y| log |V| / √|V|⌉₊`, an
i.i.d. uniform sample `S : Fin m → V` from `Y` satisfies with probability at least `1 - 1 / |V|²`
that on every path `p ∈ P`, every sample-free contiguous subsegment `[a, b)` of `p` has length
strictly less than `2 * s` (so in particular consecutive sample nodes along `p`, as well as the
prefix before the first sample and suffix after the last sample, are within distance `2 * s`). -/
theorem lemma_elements_scattered
    {Y : Finset V} (hY : Y.Nonempty)
    {P : Finset (List V)} {c m : ℕ}
    (hn : 2 ≤ Fintype.card V)
    (hPcard : P.card ≤ c) (hc : c ≤ Fintype.card V)
    (hPnd : ∀ p ∈ P, p.Nodup ∧ ∀ x ∈ p, x ∈ Y)
    (hm : 4 * Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ)) :
    let s := max 1 ⌈(Y.card : ℝ) * Real.log (Fintype.card V : ℝ) /
      Real.sqrt (Fintype.card V : ℝ)⌉₊
    1 - 1 / ((Fintype.card V : ℝ) ^ 2) ≤
      ((sampleFinset Y hY m).toOuterMeasure
        {S : Fin m → V | ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
          (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
          b - a < 2 * s}).toReal := by
  classical
  intro s
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hs_pos : 1 ≤ s := le_max_left 1 _
  have hs_ge : (Y.card : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let block (p : List V) (k : ℕ) : Finset V := ((p.drop (k * s)).take s).toFinset
  let badPair (pk : List V × Fin n) : Set (Fin m → V) :=
    if (pk.2.1 + 1) * s ≤ pk.1.length then {S | ∀ j : Fin m, S j ∉ block pk.1 pk.2.1} else ∅
  let good : Set (Fin m → V) :=
    {S : Fin m → V | ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
      b - a < 2 * s}
  have hcompl_sub : goodᶜ ⊆ ⋃ pk ∈ P ×ˢ (Finset.univ : Finset (Fin n)), badPair pk := by
    intro S hS
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hS
    obtain ⟨p, hpP, a, b, hab, hbp, hmiss, hge2s⟩ := hS
    let k := (a + s - 1) / s
    have hmod : k * s + (a + s - 1) % s = a + s - 1 := by
      simpa [k, Nat.mul_comm] using Nat.div_add_mod (a + s - 1) s
    have hlt_mod : (a + s - 1) % s < s := Nat.mod_lt (a + s - 1) (by omega)
    have hks_ge : a ≤ k * s := by omega
    have hks_le : k * s ≤ a + s - 1 := by omega
    have hk1s_le : (k + 1) * s ≤ p.length := by
      have : (k + 1) * s = k * s + s := by ring
      omega
    have hplen_le_n : p.length ≤ n := (hPnd p hpP).1.length_le_card
    have hk_lt_n : k < n := by
      have : k + 1 ≤ (k + 1) * s := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine Set.mem_biUnion (x := (p, (⟨k, hk_lt_n⟩ : Fin n)))
      (Finset.mem_product.mpr ⟨hpP, Finset.mem_univ _⟩) ?_
    simp only [badPair, hk1s_le, ↓reduceIte, Set.mem_ofPred_eq]
    intro j hj
    have hj_list : S j ∈ (p.drop (k * s)).take s := List.mem_toFinset.mp hj
    obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem hj_list
    have ht_lt_s : t < s := by
      have := List.length_take_le s (p.drop (k * s))
      omega
    have hidx_lt : k * s + t < p.length := by
      have : (k + 1) * s = k * s + s := by ring
      omega
    have hget : ((p.drop (k * s)).take s)[t] = p[k * s + t] := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget] at hEq
    exact hmiss (k * s + t) hidx_lt (by omega) (by
      have : (k + 1) * s = k * s + s := by ring
      omega) j hEq.symm
  have hbad_le : ∀ pk ∈ P ×ˢ (Finset.univ : Finset (Fin n)),
      ((sampleFinset Y hY m).toOuterMeasure (badPair pk)).toReal ≤ 1 / (n : ℝ) ^ 4 := by
    intro ⟨p, k⟩ hpk
    have hpP : p ∈ P := (Finset.mem_product.mp hpk).1
    by_cases hlen : (k.1 + 1) * s ≤ p.length
    · simp only [badPair, hlen, ↓reduceIte]
      have hsubY : block p k.1 ⊆ Y := by
        intro x hx
        have hx' : x ∈ p := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx))
        exact (hPnd p hpP).2 x hx'
      have hcard_blk : (block p k.1).card = s := by
        have hnd_blk : ((p.drop (k.1 * s)).take s).Nodup :=
          ((hPnd p hpP).1.drop).take
        rw [List.toFinset_card_of_nodup hnd_blk, List.length_take, List.length_drop]
        have : (k.1 + 1) * s = k.1 * s + s := by ring
        omega
      have hexp := sampleFinset_miss_le_exp hY hsubY m
      rw [hcard_blk] at hexp
      refine hexp.trans ?_
      have hrate : 4 * Real.log (n : ℝ) ≤ (m : ℝ) * (s : ℝ) / (Y.card : ℝ) := by
        have hms : 4 * Real.sqrt (n : ℝ) * ((Y.card : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
            (m : ℝ) * (s : ℝ) :=
          mul_le_mul hm hs_ge (by positivity) (by positivity)
        have hsimp : 4 * Real.sqrt (n : ℝ) *
            ((Y.card : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
            4 * (Y.card : ℝ) * Real.log (n : ℝ) := by
          field_simp [hsqrt_pos.ne']
        rw [hsimp] at hms
        rw [le_div_iff₀ hY_pos]
        linarith
      calc Real.exp (-((m : ℝ) * (s : ℝ) / (Y.card : ℝ)))
          ≤ Real.exp (-(4 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (4 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
            congr 1
            rw [show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              ← Real.log_pow, Real.exp_log (by positivity)]
        _ = 1 / (n : ℝ) ^ 4 := by rw [one_div]
    · simp only [badPair, hlen, ↓reduceIte]
      simp
  -- Union bound over at most `c * n ≤ n^2` pairs gives failure probability `≤ n^2 / n^4 = 1 / n^2`
  have hfail : ((sampleFinset Y hY m).toOuterMeasure goodᶜ).toReal ≤ 1 / (n : ℝ) ^ 2 := by
    have hmono : ((sampleFinset Y hY m).toOuterMeasure goodᶜ).toReal ≤
        ((sampleFinset Y hY m).toOuterMeasure
          (⋃ pk ∈ P ×ˢ (Finset.univ : Finset (Fin n)), badPair pk)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hcompl_sub)
    have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
      (sampleFinset Y hY m) (P ×ˢ (Finset.univ : Finset (Fin n))) badPair
    have hsum_le : ∑ pk ∈ P ×ˢ (Finset.univ : Finset (Fin n)),
        ((sampleFinset Y hY m).toOuterMeasure (badPair pk)).toReal ≤
        ((P ×ˢ (Finset.univ : Finset (Fin n))).card : ℝ) * (1 / (n : ℝ) ^ 4) := by
      calc _ ≤ ∑ _pk ∈ P ×ˢ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ) ^ 4) :=
            Finset.sum_le_sum hbad_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((P ×ˢ (Finset.univ : Finset (Fin n))).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : (P ×ˢ (Finset.univ : Finset (Fin n))).card ≤ n * n := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right n (hPcard.trans hc)
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    calc ((sampleFinset Y hY m).toOuterMeasure goodᶜ).toReal
        ≤ ((P ×ˢ (Finset.univ : Finset (Fin n))).card : ℝ) * (1 / (n : ℝ) ^ 4) :=
          hmono.trans (hunion.trans hsum_le)
      _ ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) := by
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 / (n : ℝ) ^ 2 := by field_simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (sampleFinset Y hY m) good
  linarith

end Sampling

/-! ## Equations (1)–(2): Degree-Estimation Concentration Bounds (`main.tex:1211-1225`) -/

section DegreeEstimation

variable {V : Type*} [Fintype V]

/-- Empirical descendant count `count(u, X) = |{i : Fin K | path(u, X i) = true}|`. -/
noncomputable def sampleCount (G : Digraph V) (u : V) {K : ℕ} (X : Fin K → V) : ℕ :=
  (Finset.univ.filter fun i : Fin K => pathQuery G u (X i) = true).card

omit [Fintype V] in
/-- Semantic characterization of `sampleCount` as a filtered cardinality. -/
theorem sampleCount_eq_card_filter (G : Digraph V) (u : V) {K : ℕ} (X : Fin K → V) :
    sampleCount G u X = (Finset.univ.filter fun i : Fin K => pathQuery G u (X i) = true).card := by
  rfl

/-- Expectation of a single indicator `path(u, a)` under `uniformOfFinset univ` equals
`pathCount G u univ / |V|`. -/
private theorem sum_uniform_pathQuery_eq (G : Digraph V) [Nonempty V] (u : V) :
    ∑ a : V, ((Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty a).toReal *
      if pathQuery G u a = true then (1 : ℝ) else 0) =
      (pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) := by
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  simp only [Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte,
    hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    pathCount_eq_card_filter, div_eq_mul_inv]

omit [Fintype V] in
/-- Sample count equals the sum of `0/1` indicator scores. -/
private theorem sampleCount_eq_sum_score (G : Digraph V) (u : V) {K : ℕ} (X : Fin K → V) :
    (sampleCount G u X : ℝ) = ∑ i : Fin K, if pathQuery G u (X i) = true then (1 : ℝ) else 0 := by
  simp [sampleCount, Finset.sum_boole]

/-- Core lower-tail Hoeffding inequality for `sampleCount G u X`. -/
theorem sampleCount_lower_tail_le [Nonempty V] (G : Digraph V) (u : V) {K : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V | (sampleCount G u X : ℝ) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ)}).toReal ≤
      Real.exp (-2 * (K : ℝ) * γ ^ 2) := by
  let p : Fin K → PMF V := fun _ =>
    Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
  let score : Fin K → V → ℝ := fun _ a => if pathQuery G u a = true then 1 else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
    simp only [score]; split_ifs <;> norm_num
  have h := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul p score hscore hγ
  have hmean : ∑ i : Fin K, ∑ a : V, (p i a).toReal * score i a =
      (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ)) := by
    simp only [p, score, sum_uniform_pathQuery_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hmean, Fintype.card_fin] at h
  have hset : {X : Fin K → V | (sampleCount G u X : ℝ) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ)} =
      {X : Fin K → V | ∑ i : Fin K, score i (X i) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ)) - (K : ℝ) * γ} := by
    ext X
    simp only [Set.mem_ofPred_eq, sampleCount_eq_sum_score, score, mul_sub]
  rw [hset]
  exact h

/-- Core upper-tail Hoeffding inequality for `sampleCount G u X`. -/
theorem sampleCount_upper_tail_le [Nonempty V] (G : Digraph V) (u : V) {K : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V |
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
          (sampleCount G u X : ℝ)}).toReal ≤
      Real.exp (-2 * (K : ℝ) * γ ^ 2) := by
  let p : Fin K → PMF V := fun _ =>
    Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
  let score : Fin K → V → ℝ := fun _ a => if pathQuery G u a = true then 1 else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ => by
    simp only [score]; split_ifs <;> norm_num
  have h := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul p score hscore hγ
  have hmean : ∑ i : Fin K, ∑ a : V, (p i a).toReal * score i a =
      (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ)) := by
    simp only [p, score, sum_uniform_pathQuery_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hmean, Fintype.card_fin] at h
  have hset : {X : Fin K → V |
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
          (sampleCount G u X : ℝ)} =
      {X : Fin K → V |
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ)) + (K : ℝ) * γ ≤
          ∑ i : Fin K, score i (X i)} := by
    ext X
    simp only [Set.mem_ofPred_eq, sampleCount_eq_sum_score, score, mul_add]
  rw [hset]
  exact h

/-- Helper converting `K ≥ 24 * (d + 2)^4 * log n` with `γ = 1 / (2 * (d + 2)^2)` into
`exp (-2 K γ^2) ≤ 1 / (2 n^2)`. -/
private theorem exp_hoeffding_le_half_inv_sq {d K n : ℕ} (hn : 2 ≤ n)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ) ≤ (K : ℝ)) :
    Real.exp (-2 * (K : ℝ) * (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hrate : 3 * Real.log (n : ℝ) ≤ 2 * (K : ℝ) * (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2 := by
    have hsimp : 2 * (24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) *
        (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2 = 12 * Real.log (n : ℝ) := by
      field_simp [hd2_pos.ne']
      ring
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hle : 2 * (24 * ((d : ℝ) + 2) ^ 4 * Real.log (n : ℝ)) *
        (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2 ≤
        2 * (K : ℝ) * (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (by positivity)
    linarith
  calc Real.exp (-2 * (K : ℝ) * (1 / (2 * ((d : ℝ) + 2) ^ 2)) ^ 2)
      ≤ Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
        congr 1
        rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ 1 / (2 * (n : ℝ) ^ 2) := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [sq_nonneg (n : ℝ)]

private theorem sampleFinset_toReal_le_of_subset [Nonempty V] {K : ℕ} {A B : Set (Fin K → V)}
    {bound : ℝ} (hsub : A ⊆ B)
    (hB : ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure B).toReal ≤
      bound) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure A).toReal ≤
      bound :=
  (ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top
      (sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K) _)
    (MeasureTheory.measure_mono
      (μ := (sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure)
      hsub)).trans hB

/-- **Equation (1a) (`main.tex:1214`)** (holding for both literal even-separators `|D(s)| ≥ n / d`
and repaired even-separators `|D(s)| ≥ (n - 1) / d` whenever `n ≥ 2 (d + 1)`):
if `count(s, V) ≥ n (2d + 1) / (2 d (d + 1))`, then
`Pr[count(s, X_s) < K / (d + 1)] ≤ 1 / (2 n^2)`. -/
theorem eq1a_hoeffding [Nonempty V] (G : Digraph V) (u : V) {d K : ℕ}
    (hd : 1 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    (hcnt : (Fintype.card V : ℝ) * (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
      (pathCount G u Finset.univ : ℝ)) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V | (sampleCount G u X : ℝ) < (K : ℝ) / ((d : ℝ) + 1)}).toReal ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let γ : ℝ := 1 / (2 * ((d : ℝ) + 2) ^ 2)
  have hsub : {X : Fin K → V | (sampleCount G u X : ℝ) < (K : ℝ) / ((d : ℝ) + 1)} ⊆
      {X : Fin K → V | (sampleCount G u X : ℝ) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hq : (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) ≤
        (pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) * (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by ring
      linarith
    have hgap : 1 / ((d : ℝ) + 1) ≤ (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) - γ := by
      have hdiff : (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) - 1 / ((d : ℝ) + 1) =
          1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp
        ring
      have hγle : γ ≤ 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (K : ℝ) / ((d : ℝ) + 1) = (K : ℝ) * (1 / ((d : ℝ) + 1)) := by ring
    have h2 : (K : ℝ) * (1 / ((d : ℝ) + 1)) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    linarith
  exact sampleFinset_toReal_le_of_subset hsub
    ((sampleCount_lower_tail_le G u (by positivity)).trans (exp_hoeffding_le_half_inv_sq hn hK))

/-- **Equation (1b) (`main.tex:1215`)**: if `count(s, V) ≤ n (d - 1) / d`, then
`Pr[count(s, X_s) > K d / (d + 1)] ≤ 1 / (2 n^2)`. -/
theorem eq1b_hoeffding [Nonempty V] (G : Digraph V) (u : V) {d K : ℕ}
    (hd : 1 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    (hcnt : (pathCount G u Finset.univ : ℝ) ≤
      (Fintype.card V : ℝ) * ((d : ℝ) - 1) / (d : ℝ)) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V | (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (sampleCount G u X : ℝ)}).toReal ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let γ : ℝ := 1 / (2 * ((d : ℝ) + 2) ^ 2)
  have hsub : {X : Fin K → V | (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) < (sampleCount G u X : ℝ)} ⊆
      {X : Fin K → V |
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
          (sampleCount G u X : ℝ)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hq : (pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : ((d : ℝ) - 1) / (d : ℝ) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) * ((d : ℝ) - 1) / (d : ℝ) := by ring
      linarith
    have hgap : ((d : ℝ) - 1) / (d : ℝ) + γ ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      have hdiff : (d : ℝ) / ((d : ℝ) + 1) - ((d : ℝ) - 1) / (d : ℝ) =
          1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
        field_simp
        ring
      have hγle : γ ≤ 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
        (K : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    have h2 : (K : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) = (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) := by ring
    linarith
  exact sampleFinset_toReal_le_of_subset hsub
    ((sampleCount_upper_tail_le G u (by positivity)).trans (exp_hoeffding_le_half_inv_sq hn hK))

/-- **Equation (2a) (`main.tex:1221`)**: if `count(s, V) < n / (d + 2)`, then
`Pr[count(s, X_s) ≥ K / (d + 1)] ≤ 1 / (2 n^2)`. -/
theorem eq2a_hoeffding [Nonempty V] (G : Digraph V) (u : V) {d K : ℕ}
    (hn : 2 ≤ Fintype.card V)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    (hcnt : (pathCount G u Finset.univ : ℝ) < (Fintype.card V : ℝ) / ((d : ℝ) + 2)) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V | (K : ℝ) / ((d : ℝ) + 1) ≤ (sampleCount G u X : ℝ)}).toReal ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  let γ : ℝ := 1 / (2 * ((d : ℝ) + 2) ^ 2)
  have hsub : {X : Fin K → V | (K : ℝ) / ((d : ℝ) + 1) ≤ (sampleCount G u X : ℝ)} ⊆
      {X : Fin K → V |
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
          (sampleCount G u X : ℝ)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hq : (pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) ≤ 1 / ((d : ℝ) + 2) := by
      rw [div_le_iff₀ hn_pos]
      have : (1 / ((d : ℝ) + 2)) * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 2) := by
        ring
      linarith
    have hgap : 1 / ((d : ℝ) + 2) + γ ≤ 1 / ((d : ℝ) + 1) := by
      have hdiff : 1 / ((d : ℝ) + 1) - 1 / ((d : ℝ) + 2) = 1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        field_simp
        ring
      have hγle : γ ≤ 1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) + γ) ≤
        (K : ℝ) * (1 / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    have h2 : (K : ℝ) * (1 / ((d : ℝ) + 1)) = (K : ℝ) / ((d : ℝ) + 1) := by ring
    linarith
  exact sampleFinset_toReal_le_of_subset hsub
    ((sampleCount_upper_tail_le G u (by positivity)).trans (exp_hoeffding_le_half_inv_sq hn hK))

/-- **Equation (2b) (`main.tex:1222`)**: if `count(s, V) > n (d + 1) / (d + 2)`, then
`Pr[count(s, X_s) ≤ K d / (d + 1)] ≤ 1 / (2 n^2)`. -/
theorem eq2b_hoeffding [Nonempty V] (G : Digraph V) (u : V) {d K : ℕ}
    (hn : 2 ≤ Fintype.card V)
    (hK : 24 * ((d : ℝ) + 2) ^ 4 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ))
    (hcnt : (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2) <
      (pathCount G u Finset.univ : ℝ)) :
    ((sampleFinset (Finset.univ : Finset V) Finset.univ_nonempty K).toOuterMeasure
      {X : Fin K → V | (sampleCount G u X : ℝ) ≤ (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1)}).toReal ≤
      1 / (2 * (Fintype.card V : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  let γ : ℝ := 1 / (2 * ((d : ℝ) + 2) ^ 2)
  have hsub : {X : Fin K → V | (sampleCount G u X : ℝ) ≤ (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1)} ⊆
      {X : Fin K → V | (sampleCount G u X : ℝ) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hq : ((d : ℝ) + 1) / ((d : ℝ) + 2) ≤
        (pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (((d : ℝ) + 1) / ((d : ℝ) + 2)) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) * ((d : ℝ) + 1) / ((d : ℝ) + 2) := by ring
      linarith
    have hgap : (d : ℝ) / ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) / ((d : ℝ) + 2) - γ := by
      have hdiff : ((d : ℝ) + 1) / ((d : ℝ) + 2) - (d : ℝ) / ((d : ℝ) + 1) =
          1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        field_simp
        ring
      have hγle : γ ≤ 1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (K : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) = (K : ℝ) * (d : ℝ) / ((d : ℝ) + 1) := by ring
    have h2 : (K : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) ≤
        (K : ℝ) * ((pathCount G u Finset.univ : ℝ) / (Fintype.card V : ℝ) - γ) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    linarith
  exact sampleFinset_toReal_le_of_subset hsub
    ((sampleCount_lower_tail_le G u (by positivity)).trans (exp_hoeffding_le_half_inv_sq hn hK))

end DegreeEstimation

/-! ## Adaptive-Step Chernoff MGF Bound for Iterated `PMF` Processes -/

section AdaptiveChernoff

/-- Run an adaptive `T`-step randomized process `step : ℕ → σ → PMF (σ × Bool)` from state `s₀`,
counting how many steps produced `true`. -/
noncomputable def iterProcess {σ : Type*} (step : ℕ → σ → PMF (σ × Bool)) :
    ℕ → σ → PMF (σ × ℕ)
  | 0, s => PMF.pure (s, 0)
  | T + 1, s =>
      (step T s).bind fun ⟨s', b⟩ =>
        (iterProcess step T s').map fun ⟨s'', cnt⟩ => (s'', cnt + if b then 1 else 0)

theorem iterProcess_zero {σ : Type*} (step : ℕ → σ → PMF (σ × Bool)) (s : σ) :
    iterProcess step 0 s = PMF.pure (s, 0) := by rfl

theorem iterProcess_succ {σ : Type*} (step : ℕ → σ → PMF (σ × Bool)) (T : ℕ) (s : σ) :
    iterProcess step (T + 1) s =
      (step T s).bind fun ⟨s', b⟩ =>
        (iterProcess step T s').map fun ⟨s'', cnt⟩ => (s'', cnt + if b then 1 else 0) := by rfl

/-- Exponential moment bound `∑' x, (μ x).toReal * (1 / 2) ^ x.2 ≤ (1 - p / 2) ^ T` for any
adaptive `PMF` process whose every step succeeds with conditional probability at least `p`. -/
private theorem iterProcess_mgf_le {σ : Type*} (step : ℕ → σ → PMF (σ × Bool))
    {p : ℝ} (hp1 : p ≤ 1)
    (hstep : ∀ (t : ℕ) (s : σ),
      p ≤ ((step t s).toOuterMeasure {x : σ × Bool | x.2 = true}).toReal) :
    ∀ (T : ℕ) (s : σ),
      ∑' x : σ × ℕ, ((iterProcess step T s) x).toReal * ((1 / 2 : ℝ) ^ x.2) ≤
        (1 - p / 2) ^ T := by
  classical
  intro T
  induction T with
  | zero =>
    intro s
    simp only [iterProcess, pow_zero]
    rw [tsum_eq_single (s, 0)]
    · simp
    · intro x hx
      simp [PMF.pure_apply, hx]
  | succ T ih =>
    intro s
    -- Rewrite `tsum` over `bind` via `tsum_bind` on `ENNReal` -> `ℝ`
    have hbound_enn :
        ∑' x : σ × ℕ, (iterProcess step (T + 1) s) x * ENNReal.ofReal ((1 / 2 : ℝ) ^ x.2) ≤
          ENNReal.ofReal ((1 - p / 2) ^ (T + 1)) := by
      have hih_enn : ∀ s' : σ,
          ∑' y : σ × ℕ, (iterProcess step T s') y * ENNReal.ofReal ((1 / 2 : ℝ) ^ y.2) ≤
            ENNReal.ofReal ((1 - p / 2) ^ T) := by
        intro s'
        have hsum_top : ∀ y : σ × ℕ,
            (iterProcess step T s') y * ENNReal.ofReal ((1 / 2 : ℝ) ^ y.2) =
              ENNReal.ofReal (((iterProcess step T s') y).toReal * ((1 / 2 : ℝ) ^ y.2)) := by
          intro y
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        simp_rw [hsum_top]
        have hsumm : Summable fun y : σ × ℕ =>
            ((iterProcess step T s') y).toReal * ((1 / 2 : ℝ) ^ y.2) :=
          Summable.of_nonneg_of_le (fun _ => by positivity)
            (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg
              (pow_le_one₀ (by norm_num) (by norm_num)))
            (Cslib.Probability.PMF.summable_toReal _)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
        exact ENNReal.ofReal_le_ofReal (ih s')
      -- Expand `iterProcess (T + 1)` using `PMF.bind_apply` and `PMF.map_apply`
      have hexpand : ∑' x : σ × ℕ,
            (iterProcess step (T + 1) s) x * ENNReal.ofReal ((1 / 2 : ℝ) ^ x.2) =
          ∑' a : σ × Bool, (step T s) a *
            ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1) *
            (∑' y : σ × ℕ, (iterProcess step T a.1) y * ENNReal.ofReal ((1 / 2 : ℝ) ^ y.2)) := by
        simp only [iterProcess, PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun ⟨s', b⟩ => ?_
        rw [mul_assoc, ← ENNReal.tsum_mul_left]
        trans (step T s) (s', b) * ∑' x : σ × ℕ,
            (∑' y : σ × ℕ, @ite ℝ≥0∞ (x = (y.1, y.2 + if b = true then 1 else 0))
              (Classical.propDecidable _) ((iterProcess step T s') y) 0) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ x.2)
        · rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun x => mul_assoc _ _ _
        · congr 1
          simp_rw [← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun y => ?_
          rw [tsum_eq_single (y.1, y.2 + if b then 1 else 0)]
          · cases b
            · simp
            · simp [pow_succ]; ring
          · intro x hx
            simp_all
      rw [hexpand]
      calc ∑' a : σ × Bool, (step T s) a * ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1) *
              (∑' y : σ × ℕ, (iterProcess step T a.1) y * ENNReal.ofReal ((1 / 2 : ℝ) ^ y.2))
          ≤ ∑' a : σ × Bool, (step T s) a * ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1) *
              ENNReal.ofReal ((1 - p / 2) ^ T) := by
            refine tsum_le_tsum fun a => ?_
            gcongr
            exact hih_enn a.1
        _ = (∑' a : σ × Bool, (step T s) a * ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1)) *
              ENNReal.ofReal ((1 - p / 2) ^ T) := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (1 - p / 2) * ENNReal.ofReal ((1 - p / 2) ^ T) := by
            gcongr
            -- Compute `∑' a, (step T s) a * (if a.2 then 1/2 else 1) = 1 - q / 2 ≤ 1 - p / 2`
            have hq_sum : ∑' a : σ × Bool, (step T s) a *
                ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1) =
                ENNReal.ofReal (1 - ((step T s).toOuterMeasure {x | x.2 = true}).toReal / 2) := by
              have hterm : ∀ a : σ × Bool, (step T s) a *
                  ENNReal.ofReal (if a.2 then (1 / 2 : ℝ) else 1) =
                  ENNReal.ofReal (((step T s) a).toReal * (if a.2 then (1 / 2 : ℝ) else 1)) := by
                intro a
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
              simp_rw [hterm]
              have hsumm1 : Summable fun a : σ × Bool =>
                  ((step T s) a).toReal * (if a.2 then (1 / 2 : ℝ) else 1) :=
                Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
                    (by split_ifs <;> norm_num))
                  (Cslib.Probability.PMF.summable_toReal _)
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> positivity) hsumm1]
              congr 1
              have hsplit : ∀ a : σ × Bool,
                  ((step T s) a).toReal * (if a.2 then (1 / 2 : ℝ) else 1) =
                  ((step T s) a).toReal -
                    ((step T s) a).toReal * (if a.2 = true then (1 / 2 : ℝ) else 0) := by
                rintro ⟨s', b⟩; cases b <;> simp; ring
              simp_rw [hsplit]
              have hsumm2 : Summable fun a : σ × Bool =>
                  ((step T s) a).toReal * (if a.2 = true then (1 / 2 : ℝ) else 0) :=
                Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
                    (by split_ifs <;> norm_num))
                  (Cslib.Probability.PMF.summable_toReal _)
              rw [Summable.tsum_sub (Cslib.Probability.PMF.summable_toReal _) hsumm2,
                Cslib.Probability.PMF.tsum_toReal]
              congr 1
              have hmeas : ((step T s).toOuterMeasure {x : σ × Bool | x.2 = true}).toReal =
                  ∑' a : σ × Bool, ((step T s) a).toReal * (if a.2 = true then (1 : ℝ) else 0) := by
                rw [PMF.toOuterMeasure_apply]
                have hconv : ∀ a : σ × Bool,
                    Set.indicator {x : σ × Bool | x.2 = true} (⇑(step T s)) a =
                    ENNReal.ofReal (((step T s) a).toReal *
                      (if a.2 = true then (1 : ℝ) else 0)) := by
                  intro a
                  by_cases ha : a.2 = true
                  · simp [ha, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                  · simp [ha]
                simp_rw [hconv]
                have hsumm3 : Summable fun a : σ × Bool =>
                    ((step T s) a).toReal * (if a.2 = true then (1 : ℝ) else 0) :=
                  Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                    (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
                      (by split_ifs <;> norm_num))
                    (Cslib.Probability.PMF.summable_toReal _)
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> positivity) hsumm3,
                  ENNReal.toReal_ofReal (tsum_nonneg fun _ => by split_ifs <;> positivity)]
              rw [hmeas, ← tsum_div_const]
              refine tsum_congr fun ⟨s', b⟩ => by cases b <;> simp; ring
            rw [hq_sum]
            exact ENNReal.ofReal_le_ofReal (by linarith [hstep T s])
        _ = ENNReal.ofReal ((1 - p / 2) ^ (T + 1)) := by
            rw [← ENNReal.ofReal_mul (by linarith), pow_succ']
    have hsumm : Summable fun x : σ × ℕ =>
        ((iterProcess step (T + 1) s) x).toReal * ((1 / 2 : ℝ) ^ x.2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (pow_le_one₀ (by norm_num) (by norm_num)))
        (Cslib.Probability.PMF.summable_toReal _)
    have hconv : ∀ x : σ × ℕ,
        (iterProcess step (T + 1) s) x * ENNReal.ofReal ((1 / 2 : ℝ) ^ x.2) =
        ENNReal.ofReal (((iterProcess step (T + 1) s) x).toReal * ((1 / 2 : ℝ) ^ x.2)) := by
      intro x
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp_rw [hconv] at hbound_enn
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm] at hbound_enn
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) _)).mp hbound_enn

/-- **Adaptive-step Chernoff tail bound**: if each step of `iterProcess step T s₀` succeeds with
conditional probability at least `p ∈ [0, 1]`, then the probability of observing at most `k`
successes in `T` steps is at most `2 ^ k * exp (-p * T / 2)`. -/
theorem adaptive_bernoulli_tail_le {σ : Type*} (step : ℕ → σ → PMF (σ × Bool))
    {p : ℝ} (hp1 : p ≤ 1)
    (hstep : ∀ (t : ℕ) (s : σ),
      p ≤ ((step t s).toOuterMeasure {x : σ × Bool | x.2 = true}).toReal)
    (T k : ℕ) (s₀ : σ) :
    ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal ≤
      (2 : ℝ) ^ k * Real.exp (-(p * (T : ℝ) / 2)) := by
  have hmgf := iterProcess_mgf_le step hp1 hstep T s₀
  have hmarkov : ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal *
      (1 / 2 : ℝ) ^ k ≤
      ∑' x : σ × ℕ, ((iterProcess step T s₀) x).toReal * ((1 / 2 : ℝ) ^ x.2) := by
    have hsumm : Summable fun x : σ × ℕ =>
        ((iterProcess step T s₀) x).toReal * ((1 / 2 : ℝ) ^ x.2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (pow_le_one₀ (by norm_num) (by norm_num)))
        (Cslib.Probability.PMF.summable_toReal _)
    have hsumm_ind : Summable fun x : σ × ℕ =>
        (if x.2 ≤ k then ((iterProcess step T s₀) x).toReal else 0) * (1 / 2 : ℝ) ^ k :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun x => by
          split_ifs
          · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (pow_le_one₀ (by norm_num) (by norm_num))
          · simp [ENNReal.toReal_nonneg])
        (Cslib.Probability.PMF.summable_toReal _)
    have hmeas : ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal =
        ∑' x : σ × ℕ, if x.2 ≤ k then ((iterProcess step T s₀) x).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply]
      have hconv : ∀ x : σ × ℕ,
          Set.indicator {x : σ × ℕ | x.2 ≤ k} (⇑(iterProcess step T s₀)) x =
          ENNReal.ofReal (if x.2 ≤ k then ((iterProcess step T s₀) x).toReal else 0) := by
        intro x
        by_cases hx : x.2 ≤ k
        · simp [hx, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        · simp [hx]
      simp_rw [hconv]
      have hsumm_i : Summable fun x : σ × ℕ =>
          if x.2 ≤ k then ((iterProcess step T s₀) x).toReal else 0 :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun x => by
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg)
          (Cslib.Probability.PMF.summable_toReal _)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> positivity) hsumm_i,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ => by split_ifs <;> positivity)]
    rw [hmeas, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun x => ?_) hsumm_ind hsumm
    by_cases hx : x.2 ≤ k
    · simp only [hx, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hx) ENNReal.toReal_nonneg
    · simp only [hx, ↓reduceIte, zero_mul]
      positivity
  have hpow : (1 - p / 2) ^ T ≤ Real.exp (-(p * (T : ℝ) / 2)) :=
    Real.one_sub_pow_le_exp (by linarith) (by ring_nf; exact le_rfl)
  have h1 : ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal *
      (1 / 2 : ℝ) ^ k ≤ Real.exp (-(p * (T : ℝ) / 2)) :=
    hmarkov.trans (hmgf.trans hpow)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal
      = ((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal *
          ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [hinv, mul_one]
    _ = (((iterProcess step T s₀).toOuterMeasure {x : σ × ℕ | x.2 ≤ k}).toReal *
          (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by ring
    _ ≤ Real.exp (-(p * (T : ℝ) / 2)) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h1 h2pos.le
    _ = (2 : ℝ) ^ k * Real.exp (-(p * (T : ℝ) / 2)) := mul_comm _ _

end AdaptiveChernoff

end Papers.arxiv_2208_04216
