module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.WordValuedSource

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Edge Prefix Law, Unique Parsing, and Entropy Rate (`arXiv:2205.03731v1`)

This module formalizes the finite-horizon edge-sequence probability law `edgePrefixPMF` ($Q_n$),
prefix-free unique parsing, and Lemma 3 (`state::lemma::entropyrate`) from Section III.B of
Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`):
1. Vector prefix `wordValuedEdgePrefixVec`, finite-to-infinite extension `extendWords`,
   finite-horizon law `edgePrefixPMF` on `Fin n → V × V`, and its pushforward identification
   `edgePrefixPMF_toMeasure_eq_map` under `Measure.infinitePi`.
2. Prefix-free unique parsing (`eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq`,
   `blockOfEdgeIndex_eq_of_wordValuedEdgePrefix_eq`,
   `drop_cumCodewordLength_isPrefix_of_wordValuedEdgePrefix_eq`) and the exact block-prefix
   factorization `toReal_edgePrefixPMF_wordValuedEdgePrefixVec`.
3. Stopping-time factorization `stoppingTime_sum_negLogb_eq`, non-asymptotic entropy sandwich bounds
   (`pmfEntropyBase_edgePrefixPMF_ge`, `pmfEntropyBase_edgePrefixPMF_le`), and Lemma 3
   (`tendsto_codewordEntropyRate`):
   $n^{-1} H_2(E_1^n) \to H_2(\mathbf{X}) / f = q H_2(\mathbf{X}) / \mathbb{E}[L]$.

See `WordValuedKL.lean` for `hatEdgeKernel`, `hatEdgePrefixPMF`, Lemma 4, Remark 1, and the
shaping feasibility entropy bound.

## Main declarations

- `wordValuedEdgePrefixVec`, `extendWords`, `edgePrefixPMF`, `edgePrefixPMF_toMeasure_eq_map`.
- `blockOfEdgeIndex_eq_of_wordValuedEdgePrefix_eq`,
  `eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq`,
  `drop_cumCodewordLength_isPrefix_of_wordValuedEdgePrefix_eq`,
  `toReal_edgePrefixPMF_wordValuedEdgePrefixVec`.
- `minWordProb`, `stoppingTime_sum_negLogb_eq`, `pmfEntropyBase_edgePrefixPMF_ge`,
  `pmfEntropyBase_edgePrefixPMF_le`, `tendsto_codewordEntropyRate_div_expectedCodewordLength`,
  `tendsto_codewordEntropyRate`.

## Source correspondence

- `paper.tex:580, 597, 621-631`: $Q(e_1^n)$, $H(\mathbf{E})$, and
  Lemma 3 (`state::lemma::entropyrate`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators ENNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section FiniteHorizonEdgePMF

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

/-- Vector representation $E_1^n : \mathrm{Fin}\,n \to V \times V$ of the length-`n` edge prefix
of the word-valued encoder output along `xs`. -/
def wordValuedEdgePrefixVec (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    Fin n → (V × V) :=
  fun i ↦ wordValuedEdgeAt φ xs i.1

lemma wordValuedEdgePrefixVec_def (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    wordValuedEdgePrefixVec φ xs n = fun i ↦ wordValuedEdgeAt φ xs i.1 := by
  funext i; simp only [wordValuedEdgePrefixVec]

@[simp]
lemma wordValuedEdgePrefixVec_apply (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ)
    (i : Fin n) : wordValuedEdgePrefixVec φ xs n i = wordValuedEdgeAt φ xs i.1 := by
  simp only [wordValuedEdgePrefixVec]

@[simp]
lemma list_ofFn_wordValuedEdgePrefixVec (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    List.ofFn (wordValuedEdgePrefixVec φ xs n) = wordValuedEdgePrefix φ xs n := by
  simp only [wordValuedEdgePrefix_def, wordValuedEdgePrefixVec_def]

/-- Extend a finite word tuple `w : Fin (n + 1) → W` to an infinite stream `ℕ → W` by padding
beyond `n` with `w₀`. -/
def extendWords {W : Type*} (w₀ : W) {n : ℕ} (w : Fin (n + 1) → W) : ℕ → W :=
  fun i ↦ if h : i < n + 1 then w ⟨i, h⟩ else w₀

lemma extendWords_def {W : Type*} (w₀ : W) {n : ℕ} (w : Fin (n + 1) → W) :
    extendWords w₀ w = fun i ↦ if h : i < n + 1 then w ⟨i, h⟩ else w₀ := by
  ext i; simp only [extendWords]

@[simp]
lemma extendWords_apply {W : Type*} (w₀ : W) {n : ℕ} (w : Fin (n + 1) → W) (i : ℕ) :
    extendWords w₀ w i = if h : i < n + 1 then w ⟨i, h⟩ else w₀ := by
  simp only [extendWords]

lemma extendWords_of_lt {W : Type*} (w₀ : W) {n : ℕ} (w : Fin (n + 1) → W) {i : ℕ}
    (h : i < n + 1) : extendWords w₀ w i = w ⟨i, h⟩ := by
  simp [h]

lemma extendWords_fin {W : Type*} (w₀ : W) {n : ℕ} (w : Fin (n + 1) → W) (i : Fin (n + 1)) :
    extendWords w₀ w i.1 = w i := by
  simp [i.isLt]

private lemma seq_cum_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} : ∀ m : ℕ,
    (∀ i < m, xs i = ys i) → encodeStateSeq φ xs m = encodeStateSeq φ ys m ∧
      cumCodewordLength φ xs m = cumCodewordLength φ ys m
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨hs, hc⟩ := seq_cum_congr φ m fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hm := h m (Nat.lt_succ_self m)
    exact ⟨by rw [encodeStateSeq_succ, encodeStateSeq_succ, hs, hm],
      by rw [cumCodewordLength_succ, cumCodewordLength_succ, hc, hs, hm]⟩

private lemma walkEdges_codewalk_congr (φ : FSCode ch X q) {s₁ s₂ : V} (hs : s₁ = s₂)
    {w₁ w₂ : Fin q → X} (hw : w₁ = w₂) :
    walkEdges ch (φ.codewalk s₁ w₁) = walkEdges ch (φ.codewalk s₂ w₂) := hs ▸ hw ▸ rfl

private lemma flatMap_range_congr {α : Type*} (f g : ℕ → List α) : ∀ m : ℕ,
    (∀ i < m, f i = g i) → (List.range m).flatMap f = (List.range m).flatMap g
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, flatMap_range_congr f g m fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h m (Nat.lt_succ_self m)]

lemma wordValuedEdgePrefix_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} (n : ℕ)
    (h : ∀ i < n, xs i = ys i) : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n := by
  have hflat : (List.range n).flatMap (encodeWordSeq φ xs) =
      (List.range n).flatMap (encodeWordSeq φ ys) :=
    flatMap_range_congr _ _ n fun i hi ↦ by
      rw [encodeWordSeq_def, encodeWordSeq_def]
      exact walkEdges_codewalk_congr φ
        (seq_cum_congr φ i fun j hj ↦ h j (lt_trans hj hi)).1 (h i hi)
  rw [← take_wordValuedEdgePrefix φ xs (le_cumCodewordLength φ xs n),
    ← take_wordValuedEdgePrefix φ ys (le_cumCodewordLength φ ys n),
    wordValuedEdgePrefix_cumCodewordLength, wordValuedEdgePrefix_cumCodewordLength, hflat]

lemma wordValuedEdgePrefixVec_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} (n : ℕ)
    (h : ∀ i < n, xs i = ys i) :
    wordValuedEdgePrefixVec φ xs n = wordValuedEdgePrefixVec φ ys n :=
  List.ofFn_injective (by
    simpa only [list_ofFn_wordValuedEdgePrefixVec] using wordValuedEdgePrefix_congr φ n h)

/-- Independence of `wordValuedEdgePrefixVec φ (extendWords w₀ w) n` from the padding word `w₀`. -/
lemma wordValuedEdgePrefixVec_extendWords_congr (φ : FSCode ch X q) (w₀ w₁ : Fin q → X)
    {n : ℕ} (w : Fin (n + 1) → (Fin q → X)) :
    wordValuedEdgePrefixVec φ (extendWords w₀ w) n =
      wordValuedEdgePrefixVec φ (extendWords w₁ w) n :=
  wordValuedEdgePrefixVec_congr φ n fun i hi ↦ by simp [Nat.lt_succ_of_lt hi]

/-- Finite-horizon edge-sequence probability mass function $Q_n$ on `Fin n → V × V`, induced by
i.i.d. `wordPMF src q` inputs (`paper.tex:580`). -/
def edgePrefixPMF [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    PMF (Fin n → V × V) :=
  (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)).map
    (fun w ↦ wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n)

lemma edgePrefixPMF_def [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    edgePrefixPMF φ src n =
      (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)).map
        (fun w ↦ wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n) := by
  simp only [edgePrefixPMF]

/-- `edgePrefixPMF φ src n` is independent of the choice of padding word `w₀`. -/
lemma edgePrefixPMF_eq_map [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ)
    (w₀ : Fin q → X) :
    edgePrefixPMF φ src n =
      (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)).map
        (fun w ↦ wordValuedEdgePrefixVec φ (extendWords w₀ w) n) := by
  rw [edgePrefixPMF_def]
  have hfun : (fun w ↦ wordValuedEdgePrefixVec φ
        (extendWords (fun _ : Fin q ↦ src.nonempty.some) w) n) =
      fun w ↦ wordValuedEdgePrefixVec φ (extendWords w₀ w) n :=
    funext fun w ↦ wordValuedEdgePrefixVec_extendWords_congr φ _ w₀ w
  rw [hfun]

@[simp]
lemma edgePrefixPMF_apply [Fintype X] [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    (n : ℕ) (v : Fin n → V × V) :
    edgePrefixPMF φ src n v =
      ∑ w : Fin (n + 1) → (Fin q → X),
        if v = wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n
        then ∏ i : Fin (n + 1), wordPMF src q (w i) else 0 := by
  classical
  rw [edgePrefixPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [PMF.pi_apply]; congr!

lemma toMeasure_pi_wordPMF_eq_map [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (src : IIDSource X) (n : ℕ) :
    (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)).toMeasure =
      (Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)).map
        (fun (xs : ℕ → (Fin q → X)) (i : Fin (n + 1)) ↦ xs i.1) := by
  have hpi : (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)).toMeasure =
      Measure.pi (fun _ : Fin (n + 1) ↦ (wordPMF src q).toMeasure) := by
    refine Measure.ext_of_singleton fun w ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w), PMF.pi_apply,
      ← Set.univ_pi_singleton, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(wordPMF src q).toMeasure_apply_singleton (w i) (measurableSet_singleton _)]
  rw [hpi, ← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]

lemma measurable_wordValuedEdgePrefixVec [Finite X] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSingletonClass X] (φ : FSCode ch X q) (n : ℕ) :
    Measurable (fun xs : ℕ → (Fin q → X) ↦ wordValuedEdgePrefixVec φ xs n) := by
  let _ := Fintype.ofFinite X
  by_cases hNE : Nonempty (Fin q → X)
  · obtain ⟨w₀⟩ := hNE
    have hcomp : (fun xs : ℕ → (Fin q → X) ↦ wordValuedEdgePrefixVec φ xs n) =
        (fun w : Fin (n + 1) → (Fin q → X) ↦
          wordValuedEdgePrefixVec φ (extendWords w₀ w) n) ∘ (fun xs i ↦ xs i.1) := by
      ext1 xs
      exact wordValuedEdgePrefixVec_congr φ n fun i hi ↦ by simp [Nat.lt_succ_of_lt hi]
    rw [hcomp]
    exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  · intro s _; convert MeasurableSet.empty; ext xs; exact False.elim (hNE ⟨xs 0⟩)

/-- Under `Measure.infinitePi`, the pushforward law of `wordValuedEdgePrefixVec φ xs n` equals
`(edgePrefixPMF φ src n).toMeasure`. -/
theorem edgePrefixPMF_toMeasure_eq_map [Fintype X] [MeasurableSpace V] [MeasurableSpace X]
    [MeasurableSingletonClass X] (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    (edgePrefixPMF φ src n).toMeasure =
      (Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)).map
        (fun xs ↦ wordValuedEdgePrefixVec φ xs n) := by
  let w₀ : Fin q → X := fun _ ↦ src.nonempty.some
  let f : (Fin (n + 1) → (Fin q → X)) → (Fin n → V × V) :=
    fun w ↦ wordValuedEdgePrefixVec φ (extendWords w₀ w) n
  let res : (ℕ → (Fin q → X)) → (Fin (n + 1) → (Fin q → X)) := fun xs i ↦ xs i.1
  have hcomp : (fun xs : ℕ → (Fin q → X) ↦ wordValuedEdgePrefixVec φ xs n) = f ∘ res := by
    ext1 xs
    exact wordValuedEdgePrefixVec_congr φ n fun i hi ↦ by simp [res, Nat.lt_succ_of_lt hi]
  have hf_meas : Measurable f := Measurable.of_discrete
  have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [edgePrefixPMF_eq_map φ src n w₀, ← PMF.toMeasure_map f _ hf_meas,
    toMeasure_pi_wordPMF_eq_map src n, Measure.map_map hf_meas hres_meas, hcomp]

end FiniteHorizonEdgePMF

section UniqueParsingAndExactMass

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

private lemma length_flatMap_encodeWordSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) : ∀ m : ℕ,
    ((List.range m).flatMap (encodeWordSeq φ xs)).length = cumCodewordLength φ xs m
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      length_flatMap_encodeWordSeq φ xs m, cumCodewordLength_succ, encodeWordSeq_def,
      length_walkEdges]

private lemma drop_wordValuedEdgePrefix_dichotomy (φ : FSCode ch X q) (zs : ℕ → (Fin q → X))
    {k n : ℕ} (hk : cumCodewordLength φ zs k ≤ n) :
    (cumCodewordLength φ zs (k + 1) ≤ n →
        encodeWordSeq φ zs k <+: (wordValuedEdgePrefix φ zs n).drop (cumCodewordLength φ zs k)) ∧
      (n < cumCodewordLength φ zs (k + 1) →
        (wordValuedEdgePrefix φ zs n).drop (cumCodewordLength φ zs k) =
          (encodeWordSeq φ zs k).take (n - cumCodewordLength φ zs k)) := by
  constructor
  · intro hle
    have hpref := take_wordValuedEdgePrefix φ zs hle
    rw [wordValuedEdgePrefix_cumCodewordLength, List.range_succ, List.flatMap_append,
      List.flatMap_singleton] at hpref
    obtain ⟨t, ht⟩ := hpref ▸ List.take_prefix (cumCodewordLength φ zs (k + 1))
      (wordValuedEdgePrefix φ zs n)
    have hdrop := congrArg (List.drop (cumCodewordLength φ zs k)) ht
    rw [List.append_assoc, List.drop_left' (length_flatMap_encodeWordSeq φ zs k)] at hdrop
    exact ⟨t, hdrop⟩
  · intro hlt
    rw [wordValuedEdgePrefix_eq_take φ zs hk hlt,
      List.drop_left' (length_flatMap_encodeWordSeq φ zs k)]

private lemma prefix_or_prefix_of_prefix_same {α : Type*} {a b l : List α}
    (ha : a <+: l) (hb : b <+: l) : a <+: b ∨ b <+: a := by
  obtain ⟨ta, hta⟩ := ha
  obtain ⟨tb, htb⟩ := hb
  rcases le_total a.length b.length with h | h
  · left
    have h1 : a = ((a ++ ta).take b.length).take a.length := by
      rw [List.take_take, Nat.min_eq_left h, List.take_left]
    rw [h1, hta.trans htb.symm, List.take_left]
    exact List.take_prefix a.length b
  · right
    have h1 : b = ((b ++ tb).take a.length).take b.length := by
      rw [List.take_take, Nat.min_eq_left h, List.take_left]
    rw [h1, htb.trans hta.symm, List.take_left]
    exact List.take_prefix b.length a

private lemma eq_of_encodeWordSeq_prefix_drop (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)}
    {k n : ℕ} (hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n)
    (hbefore : ∀ i < k, xs i = ys i) (hle : cumCodewordLength φ xs (k + 1) ≤ n) :
    xs k = ys k := by
  obtain ⟨hs, hc⟩ := seq_cum_congr φ k hbefore
  have hk_xs : cumCodewordLength φ xs k ≤ n :=
    le_trans (Nat.le_add_right _ _) (cumCodewordLength_succ φ xs k ▸ hle)
  have hk_ys : cumCodewordLength φ ys k ≤ n := hc ▸ hk_xs
  have hxs_pref := (drop_wordValuedEdgePrefix_dichotomy φ xs hk_xs).1 hle
  have hys_dich := drop_wordValuedEdgePrefix_dichotomy φ ys hk_ys
  have hdrop_eq : (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs k) =
      (wordValuedEdgePrefix φ ys n).drop (cumCodewordLength φ ys k) := by rw [hpref, hc]
  by_cases hys_le : cumCodewordLength φ ys (k + 1) ≤ n
  · have hys_pref := hys_dich.1 hys_le
    rw [← hdrop_eq] at hys_pref
    rcases prefix_or_prefix_of_prefix_same hxs_pref hys_pref with h1 | h2
    · rw [encodeWordSeq_def, encodeWordSeq_def, hs] at h1
      exact (isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free _)) _ _ h1
    · rw [encodeWordSeq_def, encodeWordSeq_def, hs] at h2
      exact ((isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free _)) _ _ h2).symm
  · have hys_take := hys_dich.2 (Nat.lt_of_not_ge hys_le)
    rw [← hdrop_eq] at hys_take
    have h1 : encodeWordSeq φ xs k <+: encodeWordSeq φ ys k :=
      hxs_pref.trans (hys_take ▸ List.take_prefix _ _)
    rw [encodeWordSeq_def, encodeWordSeq_def, hs] at h1
    exact (isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free _)) _ _ h1

private lemma eq_of_le_blockOfEdgeIndex_of_prefix_eq (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)}
    {n : ℕ} (hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n) :
    ∀ k ≤ blockOfEdgeIndex φ xs n, ∀ i < k, xs i = ys i
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, hk, i, hi => by
    have ih := eq_of_le_blockOfEdgeIndex_of_prefix_eq φ hpref k (Nat.le_of_lt hk)
    have hcum : cumCodewordLength φ xs (k + 1) ≤ n :=
      le_trans ((strictMono_cumCodewordLength φ xs).monotone hk)
        (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
    have hxk := eq_of_encodeWordSeq_prefix_drop φ hpref ih hcum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact ih i hi'
    · exact hxk

/-- **Unique parsing (prefix blocks)**: whenever two input streams produce the same length-`n`
edge prefix, all strictly preceding input blocks `i < blockOfEdgeIndex φ xs n` agree. -/
theorem eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq (φ : FSCode ch X q)
    {xs ys : ℕ → (Fin q → X)} {n : ℕ}
    (hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n) :
    ∀ i < blockOfEdgeIndex φ xs n, xs i = ys i :=
  eq_of_le_blockOfEdgeIndex_of_prefix_eq φ hpref _ le_rfl

/-- **Unique parsing (block index)**: equal length-`n` edge prefixes determine the same stopping
block index `blockOfEdgeIndex φ xs n = blockOfEdgeIndex φ ys n`. -/
theorem blockOfEdgeIndex_eq_of_wordValuedEdgePrefix_eq (φ : FSCode ch X q)
    {xs ys : ℕ → (Fin q → X)} {n : ℕ}
    (hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n) :
    blockOfEdgeIndex φ xs n = blockOfEdgeIndex φ ys n := by
  set m := blockOfEdgeIndex φ xs n
  have hbefore := eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq φ hpref
  obtain ⟨hs, hc⟩ := seq_cum_congr φ m hbefore
  have hle_ys : cumCodewordLength φ ys m ≤ n :=
    hc ▸ cumCodewordLength_blockOfEdgeIndex_le φ xs n
  have hlt_ys : n < cumCodewordLength φ ys (m + 1) := by
    by_contra hnot
    have hle_ys1 : cumCodewordLength φ ys (m + 1) ≤ n := Nat.le_of_not_gt hnot
    have hys_pref := (drop_wordValuedEdgePrefix_dichotomy φ ys hle_ys).1 hle_ys1
    have hxs_take := (drop_wordValuedEdgePrefix_dichotomy φ xs
      (cumCodewordLength_blockOfEdgeIndex_le φ xs n)).2
      (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n)
    have hdrop_eq : (wordValuedEdgePrefix φ ys n).drop (cumCodewordLength φ ys m) =
        (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs m) := by rw [hpref, hc]
    rw [hdrop_eq, hxs_take] at hys_pref
    have h1 : encodeWordSeq φ ys m <+: encodeWordSeq φ xs m :=
      hys_pref.trans (List.take_prefix _ _)
    rw [encodeWordSeq_def, encodeWordSeq_def, hs] at h1
    have hym := ((isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free _)) _ _ h1).symm
    have hc1 := (seq_cum_congr φ (m + 1) fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;> [exact hbefore i hi'; exact hym]).2
    have hlt_xs := lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n
    change n < cumCodewordLength φ xs (m + 1) at hlt_xs
    omega
  exact ((blockOfEdgeIndex_eq_iff φ ys n m).mpr ⟨hle_ys, hlt_ys⟩).symm

/-- **Unique parsing (remainder prefix)**: when two streams produce the same length-`n` edge
prefix, the trailing partial edge block is a prefix of the `m`-th codeword of `ys`. -/
theorem drop_cumCodewordLength_isPrefix_of_wordValuedEdgePrefix_eq (φ : FSCode ch X q)
    {xs ys : ℕ → (Fin q → X)} {n : ℕ}
    (hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n) :
    (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs (blockOfEdgeIndex φ xs n)) <+:
      walkEdges ch (φ.codewalk (encodeStateSeq φ ys (blockOfEdgeIndex φ xs n))
        (ys (blockOfEdgeIndex φ xs n))) := by
  set m := blockOfEdgeIndex φ xs n
  have hm_ys : blockOfEdgeIndex φ ys n = m :=
    (blockOfEdgeIndex_eq_of_wordValuedEdgePrefix_eq φ hpref).symm
  have hc := (seq_cum_congr φ m (eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq φ hpref)).2
  rw [hpref, hc]
  have htake := (drop_wordValuedEdgePrefix_dichotomy φ ys
    (hm_ys ▸ cumCodewordLength_blockOfEdgeIndex_le φ ys n)).2
    (hm_ys ▸ lt_cumCodewordLength_blockOfEdgeIndex_succ φ ys n)
  rw [htake, ← encodeWordSeq_def]
  exact List.take_prefix _ _

/-- Exact characterization of `Fin (n + 1)`-word tuples producing the same length-`n` edge prefix
as `xs`. -/
lemma wordValuedEdgePrefixVec_extendWords_eq_iff (φ : FSCode ch X q) (w₀ : Fin q → X)
    (xs : ℕ → (Fin q → X)) (n : ℕ) (w : Fin (n + 1) → (Fin q → X)) :
    wordValuedEdgePrefixVec φ (extendWords w₀ w) n = wordValuedEdgePrefixVec φ xs n ↔
      (∀ i : Fin (blockOfEdgeIndex φ xs n),
          w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le
            ((le_cumCodewordLength φ xs _).trans
              (cumCodewordLength_blockOfEdgeIndex_le φ xs n)))⟩ = xs i.1) ∧
        (wordValuedEdgePrefix φ xs n).drop
            (cumCodewordLength φ xs (blockOfEdgeIndex φ xs n)) <+:
          walkEdges ch (φ.codewalk (encodeStateSeq φ xs (blockOfEdgeIndex φ xs n))
            (w ⟨blockOfEdgeIndex φ xs n, Nat.lt_succ_of_le
              ((le_cumCodewordLength φ xs _).trans
                (cumCodewordLength_blockOfEdgeIndex_le φ xs n))⟩)) := by
  set m := blockOfEdgeIndex φ xs n
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  let ys := extendWords w₀ w
  have hw_m : ys m = w ⟨m, Nat.lt_succ_of_le hm_le⟩ :=
    extendWords_of_lt w₀ w (Nat.lt_succ_of_le hm_le)
  constructor
  · intro heq
    have hpref : wordValuedEdgePrefix φ xs n = wordValuedEdgePrefix φ ys n := by
      have h1 := congrArg List.ofFn heq
      simpa only [list_ofFn_wordValuedEdgePrefixVec] using h1.symm
    have hbefore := eq_of_lt_blockOfEdgeIndex_of_wordValuedEdgePrefix_eq φ hpref
    have hdrop := drop_cumCodewordLength_isPrefix_of_wordValuedEdgePrefix_eq φ hpref
    have hs := (seq_cum_congr φ m hbefore).1
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := (hbefore i.1 i.isLt).symm
      simpa [ys, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hm_le)] using this
    · have hdrop' : (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs m) <+:
          walkEdges ch (φ.codewalk (encodeStateSeq φ ys m) (ys m)) := hdrop
      rw [← hs, hw_m] at hdrop'
      exact hdrop'
  · rintro ⟨hbefore_w, hdrop⟩
    have hbefore : ∀ i < m, ys i = xs i := fun i hi ↦ by
      simpa [ys, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hi hm_le)] using hbefore_w ⟨i, hi⟩
    obtain ⟨hs, hc⟩ := seq_cum_congr φ m hbefore
    have hcum_m_ys : cumCodewordLength φ ys m ≤ n :=
      hc ▸ cumCodewordLength_blockOfEdgeIndex_le φ xs n
    have htake_xs := (drop_wordValuedEdgePrefix_dichotomy φ xs
      (cumCodewordLength_blockOfEdgeIndex_le φ xs n)).2
      (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n)
    set rem := (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs m)
    have hrem_len : rem.length = n - cumCodewordLength φ xs m := by
      rw [List.length_drop, length_wordValuedEdgePrefix]
    have hlt_len_xs : n - cumCodewordLength φ xs m < (encodeWordSeq φ xs m).length := by
      rw [encodeWordSeq_def, length_walkEdges]
      have hlt := lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n
      change n < cumCodewordLength φ xs (m + 1) at hlt
      rw [cumCodewordLength_succ] at hlt
      omega
    have hdrop_cy : rem <+: encodeWordSeq φ ys m := by
      have hdrop' : rem <+: walkEdges ch
          (φ.codewalk (encodeStateSeq φ xs m) (w ⟨m, Nat.lt_succ_of_le hm_le⟩)) := hdrop
      rw [encodeWordSeq_def, hs, hw_m]
      exact hdrop'
    have hlt_len_ys : n - cumCodewordLength φ xs m < (encodeWordSeq φ ys m).length := by
      have hle_cy : n - cumCodewordLength φ xs m ≤ (encodeWordSeq φ ys m).length :=
        hrem_len ▸ hdrop_cy.length_le
      rcases lt_or_eq_of_le hle_cy with hlt | heq_len
      · exact hlt
      · exfalso
        have heq_cy : rem = encodeWordSeq φ ys m :=
          hdrop_cy.eq_of_length (by rw [hrem_len, heq_len])
        have htake_xs' : rem = (encodeWordSeq φ xs m).take (n - cumCodewordLength φ xs m) :=
          htake_xs
        have hpref_cy : encodeWordSeq φ ys m <+: encodeWordSeq φ xs m := by
          rw [← heq_cy, htake_xs']
          exact List.take_prefix _ _
        rw [encodeWordSeq_def, encodeWordSeq_def, hs] at hpref_cy
        have hym := (isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free _)) _ _ hpref_cy
        have hlen_eq : (encodeWordSeq φ ys m).length = (encodeWordSeq φ xs m).length := by
          rw [encodeWordSeq_def, encodeWordSeq_def, hs, hym]
        omega
    have hlt_ys : n < cumCodewordLength φ ys (m + 1) := by
      rw [cumCodewordLength_succ, ← length_walkEdges ch, ← encodeWordSeq_def]
      omega
    have hflat : (List.range m).flatMap (encodeWordSeq φ ys) =
        (List.range m).flatMap (encodeWordSeq φ xs) :=
      flatMap_range_congr _ _ m fun i hi ↦ by
        rw [encodeWordSeq_def, encodeWordSeq_def]
        exact walkEdges_codewalk_congr φ
          (seq_cum_congr φ i fun j hj ↦ hbefore j (lt_trans hj hi)).1 (hbefore i hi)
    have htake_cy : (encodeWordSeq φ ys m).take (n - cumCodewordLength φ ys m) = rem := by
      obtain ⟨t, ht⟩ := hdrop_cy
      rw [hc, ← hrem_len, ← ht, List.take_left]
    have htake_xs' : rem = (encodeWordSeq φ xs m).take (n - cumCodewordLength φ xs m) :=
      htake_xs
    have hlist_eq : wordValuedEdgePrefix φ ys n = wordValuedEdgePrefix φ xs n := by
      rw [wordValuedEdgePrefix_eq_take φ ys hcum_m_ys hlt_ys,
        wordValuedEdgePrefix_eq_take φ xs (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
          (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n), hflat, htake_cy, htake_xs']
    exact List.ofFn_injective (by simpa only [list_ofFn_wordValuedEdgePrefixVec] using hlist_eq)

private lemma prod_fin_split (n m : ℕ) (hm : m ≤ n) (h : Fin (n + 1) → ℝ) :
    ∏ i : Fin (n + 1), h i =
      (∏ i : Fin m, h ⟨i.1, by omega⟩) * h ⟨m, by omega⟩ *
        (∏ i : Fin (n - m), h ⟨m + 1 + i.1, by omega⟩) := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then h ⟨k, hk⟩ else 1
  have h1 : ∏ i : Fin (n + 1), h i = ∏ k ∈ Finset.range (n + 1), g k := by
    rw [show (∏ i : Fin (n + 1), h i) = ∏ i : Fin (n + 1), g i.1 from
        Finset.prod_congr rfl fun i _ ↦ by simp only [g, dite_eq_left i.isLt],
      Fin.prod_univ_eq_prod_range]
  have h2 : ∏ i : Fin m, h ⟨i.1, by omega⟩ = ∏ k ∈ Finset.range m, g k := by
    rw [show (∏ i : Fin m, h ⟨i.1, by omega⟩) = ∏ i : Fin m, g i.1 from
        Finset.prod_congr rfl fun i _ ↦ by
          simp only [g, dite_eq_left (by omega : i.1 < n + 1)],
      Fin.prod_univ_eq_prod_range]
  have h3 : ∏ i : Fin (n - m), h ⟨m + 1 + i.1, by omega⟩ =
      ∏ k ∈ Finset.range (n - m), g (m + 1 + k) := by
    rw [show (∏ i : Fin (n - m), h ⟨m + 1 + i.1, by omega⟩) =
        ∏ i : Fin (n - m), g (m + 1 + i.1) from
        Finset.prod_congr rfl fun i _ ↦ by
          simp only [g, dite_eq_left (by omega : m + 1 + i.1 < n + 1)],
      Fin.prod_univ_eq_prod_range (fun k ↦ g (m + 1 + k))]
  have hadd : n + 1 = m + 1 + (n - m) := by omega
  rw [h1, h2, h3]
  conv_lhs => rw [hadd, Finset.prod_range_add, Finset.prod_range_succ]
  simp only [g, dite_eq_left (by omega : m < n + 1)]

/-- **Exact finite-horizon probability formula** for `edgePrefixPMF` at any realized prefix
`wordValuedEdgePrefixVec φ xs n`. -/
theorem toReal_edgePrefixPMF_wordValuedEdgePrefixVec [Fintype X] [DecidableEq V]
    (φ : FSCode ch X q) (src : IIDSource X) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal =
      (∏ i : Fin (blockOfEdgeIndex φ xs n), (wordPMF src q (xs i.1)).toReal) *
        ∑ w : Fin q → X,
          if (wordValuedEdgePrefix φ xs n).drop
              (cumCodewordLength φ xs (blockOfEdgeIndex φ xs n)) <+:
            walkEdges ch (φ.codewalk (encodeStateSeq φ xs (blockOfEdgeIndex φ xs n)) w)
          then (wordPMF src q w).toReal else 0 := by
  classical
  set m := blockOfEdgeIndex φ xs n
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  let rem := (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs m)
  let vₘ := encodeStateSeq φ xs m
  let p : Fin (n + 1) → (Fin q → X) → Prop := fun i w ↦
    if i.1 < m then w = xs i.1
    else if i.1 = m then rem <+: walkEdges ch (φ.codewalk vₘ w)
    else True
  have hp_iff : ∀ w : Fin (n + 1) → (Fin q → X),
      (∀ i : Fin (n + 1), p i (w i)) ↔
        wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n =
          wordValuedEdgePrefixVec φ xs n := fun w ↦ by
    rw [wordValuedEdgePrefixVec_extendWords_eq_iff]
    refine ⟨fun hall ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · have hi := hall ⟨i.1, by omega⟩
      dsimp only [p] at hi
      rwa [ite_eq_left i.isLt] at hi
    · have hm := hall ⟨m, by omega⟩
      dsimp only [p] at hm
      rw [ite_eq_right (lt_irrefl m), ite_eq_left rfl] at hm
      exact hm
    · dsimp only [p]
      by_cases hlt : i.1 < m
      · rw [ite_eq_left hlt]
        exact h1 ⟨i.1, hlt⟩
      · rw [ite_eq_right hlt]
        by_cases heq : i.1 = m
        · rw [ite_eq_left heq]
          have hi_eq : (⟨m, by omega⟩ : Fin (n + 1)) = i := Fin.ext heq.symm
          rwa [← hi_eq]
        · rw [ite_eq_right heq]
          trivial
  have hsum_real : (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal =
      ∑ w : Fin (n + 1) → (Fin q → X),
        ∏ i : Fin (n + 1), if p i (w i) then (wordPMF src q (w i)).toReal else 0 := by
    rw [edgePrefixPMF_apply, ENNReal.toReal_sum fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.prod_ne_top (fun _ _ ↦ (wordPMF src q).apply_ne_top _);
        exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : ∀ i : Fin (n + 1), p i (w i)
    · simp only [(hp_iff w).mp hw |>.symm, ↓reduceIte, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [hw i]
    · have hne : wordValuedEdgePrefixVec φ xs n ≠
          wordValuedEdgePrefixVec φ (extendWords (fun _ ↦ src.nonempty.some) w) n :=
        fun h ↦ hw ((hp_iff w).mpr h.symm)
      simp only [hne, ↓reduceIte, ENNReal.toReal_zero]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hw
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hsum_real, ← Fintype.prod_sum (fun i (w : Fin q → X) ↦
    if p i w then (wordPMF src q w).toReal else 0), prod_fin_split n m hm_le]
  have h1 : (∏ i : Fin m, ∑ w : Fin q → X, if p ⟨i.1, by omega⟩ w then
      (wordPMF src q w).toReal else 0) =
      ∏ i : Fin m, (wordPMF src q (xs i.1)).toReal :=
    Finset.prod_congr rfl fun i _ ↦ by simp [p, i.isLt]
  have h2 : (∑ w : Fin q → X, if p ⟨m, by omega⟩ w then (wordPMF src q w).toReal else 0) =
      ∑ w : Fin q → X, if rem <+: walkEdges ch (φ.codewalk vₘ w) then
        (wordPMF src q w).toReal else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by simp [p]
  have h3 : (∏ i : Fin (n - m), ∑ w : Fin q → X, if p ⟨m + 1 + i.1, by omega⟩ w then
      (wordPMF src q w).toReal else 0) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hne1 : ¬ (m + 1 + i.1 < m) := by omega
      have hne2 : m + 1 + i.1 ≠ m := by omega
      simp only [p, ite_eq_right hne1, ite_eq_right hne2, ↓reduceIte, PMF.sum_toReal_eq_one]
  rw [h1, h2, h3, mul_one]

end UniqueParsingAndExactMass

section WordValuedEntropyRateLemma3

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Minimum probability $\min_{w \in \mathcal{X}^q} P(w)$ of a length-`q` source word under
`wordPMF src q`. -/
def minWordProb (src : IIDSource X) (q : ℕ) : ℝ :=
  @Finset.inf' ℝ (Fin q → X) _ Finset.univ
    (@Finset.univ_nonempty _ _ ⟨fun _ ↦ src.nonempty.some⟩)
    (fun u ↦ (wordPMF src q u).toReal)

lemma minWordProb_def (src : IIDSource X) (q : ℕ) :
    minWordProb src q = @Finset.inf' ℝ (Fin q → X) _ Finset.univ
      (@Finset.univ_nonempty _ _ ⟨fun _ ↦ src.nonempty.some⟩)
      (fun u ↦ (wordPMF src q u).toReal) := by
  simp only [minWordProb]

lemma minWordProb_pos (src : IIDSource X) (q : ℕ) : 0 < minWordProb src q := by
  let _ : Nonempty (Fin q → X) := ⟨fun _ ↦ src.nonempty.some⟩
  rw [minWordProb_def]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : Fin q → X ↦ (wordPMF src q u).toReal)
  rw [hu]
  exact wordPMF_toReal_pos src q u

lemma minWordProb_le (src : IIDSource X) (q : ℕ) (u : Fin q → X) :
    minWordProb src q ≤ (wordPMF src q u).toReal := by
  rw [minWordProb_def]
  exact Finset.inf'_le _ (Finset.mem_univ u)

private lemma sum_fin_ite_le {n m : ℕ} (hm : m ≤ n) (g : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), if i.1 ≤ m then g i else 0) = ∑ i : Fin (m + 1), g ⟨i.1, by omega⟩ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma pmfEntropyBase_two_eq_sum {α : Type*} [Fintype α] (p : PMF α) :
    InformationTheory.pmfEntropyBase 2 p =
      ∑ a : α, (p a).toReal * (-Real.logb 2 (p a).toReal) := by
  rw [InformationTheory.pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb, Nat.cast_ofNat]
  ring

/-- **Stopping-time factorization identity** for `-log₂ P(w_i)` up to `blockOfEdgeIndex`:
`𝔼[∑ i ≤ m_n, -log₂ P(w_i)] = (𝔼[m_n] + 1) * H₂(X^q)`. -/
theorem stoppingTime_sum_negLogb_eq (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    ∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (∑ i : Fin (n + 1),
            if i.1 ≤ blockOfEdgeIndex φ
                (extendWords (fun _ ↦ src.nonempty.some) w) n
            then -Real.logb 2 (wordPMF src q (w i)).toReal else 0) =
      ((∑ w : Fin (n + 1) → (Fin q → X),
          (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
            (blockOfEdgeIndex φ
              (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) + 1) *
        InformationTheory.pmfEntropyBase 2 (wordPMF src q) := by
  classical
  let w₀ : Fin q → X := fun _ ↦ src.nonempty.some
  let μ : PMF (Fin (n + 1) → (Fin q → X)) := PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)
  let mBlk : (Fin (n + 1) → (Fin q → X)) → ℕ :=
    fun w ↦ blockOfEdgeIndex φ (extendWords w₀ w) n
  let ℓ : (Fin q → X) → ℝ := fun u ↦ -Real.logb 2 (wordPMF src q u).toReal
  have hm_iff : ∀ (w : Fin (n + 1) → (Fin q → X)) (i : Fin (n + 1)),
      i.1 ≤ mBlk w ↔ cumCodewordLength φ (extendWords w₀ w) i.1 ≤ n := fun w i ↦ by
    refine ⟨fun hi ↦ le_trans ((strictMono_cumCodewordLength φ _).monotone hi)
        (cumCodewordLength_blockOfEdgeIndex_le φ _ n), fun hle ↦ ?_⟩
    exact Nat.lt_succ_iff.mp ((strictMono_cumCodewordLength φ _).lt_iff_lt.mp
      (lt_of_le_of_lt hle (lt_cumCodewordLength_blockOfEdgeIndex_succ φ _ n)))
  have hfactor : ∀ (i : Fin (n + 1)) (f : (Fin q → X) → ℝ),
      (∑ w : Fin (n + 1) → (Fin q → X),
        (μ w).toReal * (if i.1 ≤ mBlk w then f (w i) else 0)) =
        (∑ w : Fin (n + 1) → (Fin q → X),
          (μ w).toReal * (if i.1 ≤ mBlk w then (1 : ℝ) else 0)) *
          (∑ u : Fin q → X, (wordPMF src q u).toReal * f u) := by
    intro i f
    let eqv : (Fin q → X) × (∀ j : {j : Fin (n + 1) // j ≠ i}, Fin q → X) ≃
        (Fin (n + 1) → (Fin q → X)) :=
      { toFun := fun x j ↦ if h : j = i then x.1 else x.2 ⟨j, h⟩
        invFun := fun w ↦ (w i, fun j ↦ w j.1)
        left_inv := fun ⟨u, g⟩ ↦ Prod.ext (dite_eq_left rfl)
          (funext fun j ↦ dite_eq_right j.2)
        right_inv := fun w ↦ funext fun j ↦ by
          dsimp only
          by_cases h : j = i <;> [rw [dite_eq_left h, h]; rw [dite_eq_right h]] }
    let esub : ↥(Finset.univ.erase i) ≃ {j : Fin (n + 1) // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hμ_eqv : ∀ u g, (μ (eqv (u, g))).toReal =
        (wordPMF src q u).toReal *
          ∏ j : {j : Fin (n + 1) // j ≠ i}, (wordPMF src q (g j)).toReal := fun u g ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (wordPMF src q (eqv (u, g) j)).toReal) (Finset.mem_univ i)]
      have hi_eq : eqv (u, g) i = u := dite_eq_left rfl
      rw [hi_eq]; congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
      exact Finset.prod_congr rfl fun j _ ↦ by
        change (wordPMF src q (if h : j.1 = i then u else g ⟨j.1, h⟩)).toReal = _
        rw [dite_eq_right j.2]
    have hm_indep : ∀ u g,
        (i.1 ≤ mBlk (eqv (u, g))) ↔ (cumCodewordLength φ (extendWords w₀ (eqv (w₀, g))) i.1 ≤ n) :=
      fun u g ↦ by
        rw [hm_iff]
        have hcon := (seq_cum_congr (xs := extendWords w₀ (eqv (u, g)))
          (ys := extendWords w₀ (eqv (w₀, g))) φ i.1 fun k hk ↦ by
          have hk' : k < n + 1 := Nat.lt_trans hk i.isLt
          have hne : (⟨k, hk'⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
            have hval := congrArg Fin.val h
            dsimp only at hval
            omega
          rw [extendWords_of_lt _ _ hk', extendWords_of_lt _ _ hk']
          change (if h : (⟨k, hk'⟩ : Fin (n + 1)) = i then u else g ⟨⟨k, hk'⟩, h⟩) =
            if h : (⟨k, hk'⟩ : Fin (n + 1)) = i then w₀ else g ⟨⟨k, hk'⟩, h⟩
          rw [dite_eq_right hne, dite_eq_right hne]).2
        rw [hcon]
    have hsplit_sum : ∀ h : (Fin q → X) → ℝ,
        (∑ w : Fin (n + 1) → (Fin q → X),
          (μ w).toReal * (if i.1 ≤ mBlk w then h (w i) else 0)) =
          (∑ g : ∀ j : {j : Fin (n + 1) // j ≠ i}, Fin q → X,
            (∏ j, (wordPMF src q (g j)).toReal) *
              if cumCodewordLength φ (extendWords w₀ (eqv (w₀, g))) i.1 ≤ n then 1 else 0) *
            (∑ u : Fin q → X, (wordPMF src q u).toReal * h u) := fun h ↦ by
      rw [← eqv.sum_comp, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hi_eq : eqv (u, g) i = u := dite_eq_left rfl
      rw [hμ_eqv u g, hi_eq]
      by_cases hc : cumCodewordLength φ (extendWords w₀ (eqv (w₀, g))) i.1 ≤ n
      · have hc' : i.1 ≤ mBlk (eqv (u, g)) := (hm_indep u g).mpr hc
        rw [ite_eq_left hc, ite_eq_left hc']; ring
      · have hc' : ¬ i.1 ≤ mBlk (eqv (u, g)) := fun h ↦ hc ((hm_indep u g).mp h)
        rw [ite_eq_right hc, ite_eq_right hc', mul_zero, mul_zero, zero_mul]
    rw [hsplit_sum f, hsplit_sum (fun _ ↦ 1)]
    have h1 : (∑ u : Fin q → X, (wordPMF src q u).toReal * (1 : ℝ)) = 1 := by
      rw [Finset.sum_congr rfl fun u _ ↦ mul_one _, PMF.sum_toReal_eq_one]
    rw [h1, mul_one]
  calc ∑ w, (μ w).toReal * (∑ i : Fin (n + 1), if i.1 ≤ mBlk w then ℓ (w i) else 0)
      = ∑ i : Fin (n + 1), ∑ w, (μ w).toReal * (if i.1 ≤ mBlk w then ℓ (w i) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ i : Fin (n + 1),
          (∑ w, (μ w).toReal * (if i.1 ≤ mBlk w then (1 : ℝ) else 0)) *
            (∑ u : Fin q → X, (wordPMF src q u).toReal * ℓ u) :=
          Finset.sum_congr rfl fun i _ ↦ hfactor i ℓ
    _ = (∑ w, (μ w).toReal * ∑ i : Fin (n + 1), if i.1 ≤ mBlk w then (1 : ℝ) else 0) *
          InformationTheory.pmfEntropyBase 2 (wordPMF src q) := by
          rw [← Finset.sum_mul, ← pmfEntropyBase_two_eq_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.mul_sum]
    _ = ((∑ w, (μ w).toReal * (mBlk w : ℝ)) + 1) *
          InformationTheory.pmfEntropyBase 2 (wordPMF src q) := by
          congr 1
          have hcard : ∀ w : Fin (n + 1) → (Fin q → X),
              (∑ i : Fin (n + 1), if i.1 ≤ mBlk w then (1 : ℝ) else 0) = (mBlk w : ℝ) + 1 :=
            fun w ↦ by
              have hm_le : mBlk w ≤ n := (le_cumCodewordLength φ _ _).trans
                (cumCodewordLength_blockOfEdgeIndex_le φ _ n)
              rw [sum_fin_ite_le hm_le (fun _ ↦ (1 : ℝ)), Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_succ]
          simp_rw [hcard, mul_add, mul_one, Finset.sum_add_distrib]
          rw [PMF.sum_toReal_eq_one]

private lemma pmfEntropyBase_edgePrefixPMF_eq_sum (φ : FSCode ch X q) (src : IIDSource X)
    (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) =
      ∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (-Real.logb 2 (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ
            (extendWords (fun _ ↦ src.nonempty.some) w) n)).toReal) := by
  classical
  let w₀ : Fin q → X := fun _ ↦ src.nonempty.some
  let f : (Fin (n + 1) → (Fin q → X)) → (Fin n → V × V) :=
    fun w ↦ wordValuedEdgePrefixVec φ (extendWords w₀ w) n
  let μ : PMF (Fin (n + 1) → (Fin q → X)) := PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q)
  rw [pmfEntropyBase_two_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun w _ ↦ Finset.mem_univ (f w))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfib : (∑ w ∈ Finset.univ.filter (fun w ↦ f w = v), (μ w).toReal *
        (-Real.logb 2 (edgePrefixPMF φ src n (f w)).toReal)) =
      (∑ w ∈ Finset.univ.filter (fun w ↦ f w = v), (μ w).toReal) *
        (-Real.logb 2 (edgePrefixPMF φ src n v).toReal) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  rw [hfib]
  congr 1
  rw [edgePrefixPMF_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top], Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : f w = v
  · dsimp only [f, w₀, μ] at hw ⊢
    rw [ite_eq_left hw, ite_eq_left hw.symm]
  · dsimp only [f, w₀] at hw ⊢
    rw [ite_eq_right hw, ite_eq_right (Ne.symm hw), ENNReal.toReal_zero]

private lemma prod_wordPMF_le_edgePrefixPMF (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ)
    (w : Fin (n + 1) → (Fin q → X)) :
    let xs := extendWords (fun _ ↦ src.nonempty.some) w
    let m := blockOfEdgeIndex φ xs n
    ∏ i : Fin (m + 1), (wordPMF src q (w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ
        ((le_cumCodewordLength φ xs m).trans
          (cumCodewordLength_blockOfEdgeIndex_le φ xs n)))⟩)).toReal ≤
      (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal := by
  classical
  intro xs m
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  rw [toReal_edgePrefixPMF_wordValuedEdgePrefixVec, Fin.prod_univ_castSucc]
  refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)) ?_
      ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  · simp [xs, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hm_le)]
  · have hrem_pref : (wordValuedEdgePrefix φ xs n).drop (cumCodewordLength φ xs m) <+:
        walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) (xs m)) := by
      have htake := (drop_wordValuedEdgePrefix_dichotomy φ xs
        (cumCodewordLength_blockOfEdgeIndex_le φ xs n)).2
        (lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n)
      rw [htake, ← encodeWordSeq_def]
      exact List.take_prefix _ _
    refine Finset.single_le_sum (f := fun u ↦ if (wordValuedEdgePrefix φ xs n).drop
        (cumCodewordLength φ xs m) <+: walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) u)
      then (wordPMF src q u).toReal else 0)
      (fun u _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Finset.mem_univ (xs m)) |>.trans_eq' ?_
    simp [hrem_pref, xs, Nat.lt_succ_of_le hm_le]

/-- Non-asymptotic upper bound in Lemma 3:
`H₂(Q_n) ≤ (𝔼[m_n] + 1) * H₂(X^q)`. -/
theorem pmfEntropyBase_edgePrefixPMF_le (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) ≤
      ((∑ w : Fin (n + 1) → (Fin q → X),
          (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
            (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) + 1) *
        InformationTheory.pmfEntropyBase 2 (wordPMF src q) := by
  classical
  rw [← stoppingTime_sum_negLogb_eq φ src n, pmfEntropyBase_edgePrefixPMF_eq_sum φ src n]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let xs := extendWords (fun _ ↦ src.nonempty.some) w
  let m := blockOfEdgeIndex φ xs n
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  rw [sum_fin_ite_le hm_le]
  have hmass_ge := prod_wordPMF_le_edgePrefixPMF φ src n w
  have hprod_pos : 0 < ∏ i : Fin (m + 1), (wordPMF src q (w ⟨i.1, by omega⟩)).toReal :=
    Finset.prod_pos fun i _ ↦ wordPMF_toReal_pos src q _
  have hlog_le : Real.logb 2 (∏ i : Fin (m + 1), (wordPMF src q (w ⟨i.1, by omega⟩)).toReal) ≤
      Real.logb 2 (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hprod_pos hmass_ge)
      (Real.log_pos (by norm_num)).le
  have hlog_prod :
      -Real.logb 2 (∏ i : Fin (m + 1), (wordPMF src q (w ⟨i.1, by omega⟩)).toReal) =
        ∑ i : Fin (m + 1), -Real.logb 2 (wordPMF src q (w ⟨i.1, by omega⟩)).toReal := by
    rw [Real.logb_prod Finset.univ _ fun i _ ↦ (wordPMF_toReal_pos src q _).ne',
      ← Finset.sum_neg_distrib]
  linarith

/-- Non-asymptotic lower bound in Lemma 3:
`(𝔼[m_n] + 1) * H₂(X^q) - (-log₂ p_min) ≤ H₂(Q_n)`. -/
theorem pmfEntropyBase_edgePrefixPMF_ge (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    ((∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) + 1) *
        InformationTheory.pmfEntropyBase 2 (wordPMF src q) -
      (-Real.logb 2 (minWordProb src q)) ≤
      InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) := by
  classical
  let C : ℝ := -Real.logb 2 (minWordProb src q)
  have hC_bound : ∀ u : Fin q → X, -Real.logb 2 (wordPMF src q u).toReal ≤ C := fun u ↦ by
    rw [show C = -Real.logb 2 (minWordProb src q) from rfl, neg_le_neg_iff, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (minWordProb_pos src q) (minWordProb_le src q u))
      (Real.log_pos (by norm_num)).le
  rw [← stoppingTime_sum_negLogb_eq φ src n, pmfEntropyBase_edgePrefixPMF_eq_sum φ src n]
  have hC_eq : C = ∑ w : Fin (n + 1) → (Fin q → X),
      (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal * C := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [show -Real.logb 2 (minWordProb src q) = C from rfl, hC_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let xs := extendWords (fun _ ↦ src.nonempty.some) w
  let m := blockOfEdgeIndex φ xs n
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  rw [sum_fin_ite_le hm_le, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have htail : -Real.logb 2 (wordPMF src q (w ⟨m, by omega⟩)).toReal ≤ C := hC_bound _
  have hmass_le : (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal ≤
      ∏ i : Fin m, (wordPMF src q (w ⟨i.1, by omega⟩)).toReal := by
    rw [toReal_edgePrefixPMF_wordValuedEdgePrefixVec]
    have hprod_eq : (∏ i : Fin m, (wordPMF src q (xs i.1)).toReal) =
        ∏ i : Fin m, (wordPMF src q (w ⟨i.1, by omega⟩)).toReal :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [xs, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hm_le)]
    rw [hprod_eq]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_
    refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq (PMF.sum_toReal_eq_one (wordPMF src q))
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hmass_pos : 0 < (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal :=
    lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ wordPMF_toReal_pos src q _)
      (prod_wordPMF_le_edgePrefixPMF φ src n w)
  have hlog_le :
      ∑ i : Fin m, -Real.logb 2 (wordPMF src q (w ⟨i.1, by omega⟩)).toReal ≤
        -Real.logb 2 (edgePrefixPMF φ src n (wordValuedEdgePrefixVec φ xs n)).toReal := by
    rw [Finset.sum_neg_distrib,
      ← Real.logb_prod Finset.univ _ fun _ _ ↦ (wordPMF_toReal_pos src q _).ne',
      neg_le_neg_iff, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hmass_pos hmass_le)
      (Real.log_pos (by norm_num)).le
  linarith

omit [Fintype X] in
private lemma blockOfEdgeIndex_congr (φ : FSCode ch X q) {xs ys : ℕ → (Fin q → X)} (n : ℕ)
    (h : ∀ i < n + 1, xs i = ys i) :
    blockOfEdgeIndex φ xs n = blockOfEdgeIndex φ ys n := by
  let m := blockOfEdgeIndex φ xs n
  have hm_le : m ≤ n := (le_cumCodewordLength φ xs m).trans
    (cumCodewordLength_blockOfEdgeIndex_le φ xs n)
  have hc1 := (seq_cum_congr φ m fun i hi ↦ h i (by omega)).2
  have hc2 := (seq_cum_congr φ (m + 1) fun i hi ↦ h i (by omega)).2
  exact ((blockOfEdgeIndex_eq_iff φ ys n m).mpr
    ⟨hc1 ▸ cumCodewordLength_blockOfEdgeIndex_le φ xs n,
     hc2 ▸ lt_cumCodewordLength_blockOfEdgeIndex_succ φ xs n⟩).symm

private lemma measurable_blockOfEdgeIndex [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    Measurable (fun xs : ℕ → (Fin q → X) ↦ (blockOfEdgeIndex φ xs n : ℝ)) := by
  let w₀ : Fin q → X := fun _ ↦ src.nonempty.some
  have hcomp : (fun xs : ℕ → (Fin q → X) ↦ (blockOfEdgeIndex φ xs n : ℝ)) =
      (fun w : Fin (n + 1) → (Fin q → X) ↦
        (blockOfEdgeIndex φ (extendWords w₀ w) n : ℝ)) ∘ (fun xs i ↦ xs i.1) := by
    ext1 xs
    exact congrArg Nat.cast (blockOfEdgeIndex_congr φ n fun i hi ↦ by simp [hi])
  rw [hcomp]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma integral_blockOfEdgeIndex_eq_sum [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) (n : ℕ) :
    ∫ xs : ℕ → (Fin q → X), (blockOfEdgeIndex φ xs n : ℝ)
        ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure) =
      ∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ) := by
  let w₀ : Fin q → X := fun _ ↦ src.nonempty.some
  let res : (ℕ → (Fin q → X)) → (Fin (n + 1) → (Fin q → X)) := fun xs i ↦ xs i.1
  let f : (Fin (n + 1) → (Fin q → X)) → ℝ := fun w ↦ (blockOfEdgeIndex φ (extendWords w₀ w) n : ℝ)
  have hcomp : (fun xs : ℕ → (Fin q → X) ↦ (blockOfEdgeIndex φ xs n : ℝ)) = f ∘ res := by
    ext1 xs
    exact congrArg Nat.cast (blockOfEdgeIndex_congr φ n fun i hi ↦ by simp [res, hi])
  have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hf_meas : AEStronglyMeasurable f
      ((Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)).map res) :=
    (Measurable.of_discrete (f := f)).stronglyMeasurable.aestronglyMeasurable
  rw [hcomp]
  change ∫ xs : ℕ → (Fin q → X), f (res xs)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure) = _
  rw [← MeasureTheory.integral_map hres_meas.aemeasurable hf_meas,
    ← toMeasure_pi_wordPMF_eq_map src n, PMF.integral_eq_sum]
  simp only [smul_eq_mul, f, w₀]

private lemma tendsto_expected_blockOfEdgeIndex_div (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    Tendsto (fun n : ℕ ↦ (∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) / (n : ℝ))
      atTop (𝓝 (expectedCodewordLength φ src hVG)⁻¹) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((measurable_blockOfEdgeIndex φ src n).div_const (n : ℝ)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun xs ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      by_cases hn : n = 0
      · simp [hn]
      · exact (div_le_one (by positivity)).mpr (by
          exact_mod_cast (le_cumCodewordLength φ xs _).trans
            (cumCodewordLength_blockOfEdgeIndex_le φ xs n)))
    (ae_tendsto_blockOfEdgeIndex_div φ src hVG)
  rw [integral_const, probReal_univ, one_smul] at hdom
  exact hdom.congr fun n ↦ by
    rw [integral_div, integral_blockOfEdgeIndex_eq_sum φ src n]

/-- **Lemma 3 (finite-state word-valued entropy rate, expected-length form)**
(`state::lemma::entropyrate`, `paper.tex:626`):
$\lim_{n \to \infty} \frac{1}{n} H_2(E_1^n) = \frac{q H_2(\mathbf{X})}{\mathbb{E}[L]}$. -/
theorem tendsto_codewordEntropyRate_div_expectedCodewordLength (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    Tendsto (fun n : ℕ ↦ InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) / (n : ℝ))
      atTop (𝓝 ((q : ℝ) * InformationTheory.pmfEntropyBase 2 src.pmf /
        expectedCodewordLength φ src hVG)) := by
  let Hxq := InformationTheory.pmfEntropyBase 2 (wordPMF src q)
  have hHxq_eq : (q : ℝ) * InformationTheory.pmfEntropyBase 2 src.pmf /
      expectedCodewordLength φ src hVG = (expectedCodewordLength φ src hVG)⁻¹ * Hxq := by
    rw [← pmfEntropyBase_wordPMF src q, div_eq_inv_mul]
  rw [hHxq_eq]
  let C : ℝ := -Real.logb 2 (minWordProb src q)
  have hE := tendsto_expected_blockOfEdgeIndex_div φ src hVG
  have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hC_n : Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hinv_n
  have hlo : Tendsto (fun n : ℕ ↦
      ((∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) / (n : ℝ) +
        (n : ℝ)⁻¹) * Hxq - C * (n : ℝ)⁻¹)
      atTop (𝓝 ((expectedCodewordLength φ src hVG)⁻¹ * Hxq)) := by
    simpa using ((hE.add hinv_n).mul (tendsto_const_nhds (x := Hxq))).sub hC_n
  have hhi : Tendsto (fun n : ℕ ↦
      ((∑ w : Fin (n + 1) → (Fin q → X),
        (PMF.pi (fun _ : Fin (n + 1) ↦ wordPMF src q) w).toReal *
          (blockOfEdgeIndex φ (extendWords (fun _ ↦ src.nonempty.some) w) n : ℝ)) / (n : ℝ) +
        (n : ℝ)⁻¹) * Hxq)
      atTop (𝓝 ((expectedCodewordLength φ src hVG)⁻¹ * Hxq)) := by
    simpa using (hE.add hinv_n).mul (tendsto_const_nhds (x := Hxq))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv := div_le_div_of_nonneg_right (pmfEntropyBase_edgePrefixPMF_ge φ src n) hn_pos.le
    refine le_trans (le_of_eq ?_) hdiv
    dsimp only [Hxq, C]
    field_simp [hn_pos.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv := div_le_div_of_nonneg_right (pmfEntropyBase_edgePrefixPMF_le φ src n) hn_pos.le
    refine hdiv.trans (le_of_eq ?_)
    dsimp only [Hxq]
    field_simp [hn_pos.ne']

/-- **Lemma 3 (finite-state word-valued entropy rate)** (`state::lemma::entropyrate`,
`paper.tex:626`): when `1 ≤ q`,
$\lim_{n \to \infty} \frac{1}{n} H_2(E_1^n) = \frac{H_2(\mathbf{X})}{f}$. -/
theorem tendsto_codewordEntropyRate (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ ↦ InformationTheory.pmfEntropyBase 2 (edgePrefixPMF φ src n) / (n : ℝ))
      atTop (𝓝 (InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG)) := by
  have hL_ne := (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)).ne'
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have heq : InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG =
      (q : ℝ) * InformationTheory.pmfEntropyBase 2 src.pmf / expectedCodewordLength φ src hVG := by
    rw [expansionFactor_def]
    field_simp [hL_ne, hq_ne]
  rw [heq]
  exact tendsto_codewordEntropyRate_div_expectedCodewordLength φ src hVG

end WordValuedEntropyRateLemma3

end Papers.arxiv_2205_03731

end
