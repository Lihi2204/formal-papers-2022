module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Khmelnitsky, Serge Haddad, Lina Ye,
   Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy, "Analyzing
   Robustness of Angluin's L* Algorithm in Presence of Noise", arXiv:2209.10315,
   https://arxiv.org/abs/2209.10315, DOI: https://doi.org/10.4204/EPTCS.370.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2209_10315.Defs

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.OrderClosed

/-!
# Almost-Sure Non-Recursive Enumerability (Lemma 1 and Theorem 1)

Formalization of Lemma 1 (`lemma:nonre`, `main.tex:864–879`) and Theorem 1 (`theorem:un`,
`main.tex:884–893`) of Khmelnitsky et al. (`arXiv:2209.10315`, Section 5):

- `countable_rePred_languages`: the family of recursively enumerable languages (`REPred (· ∈ L)`)
  over any primcodable alphabet is countable.
- `maxWindowProb`: the quantity `ρ_n = max_{W ⊆ W_n} Pr(R ∩ W_n = W)` for `W_n = {w_i | i < n}`.
- `lemma_nonre_countable` and `lemma_nonre` (Lemma 1): if `ρ_n → 0`, then almost surely `R ∉ F`
  for every countable family of languages `F`, and in particular `R` is not recursively enumerable.
- `theorem_un_countable` and `theorem_un` (Theorem 1): for any language `L` over a nonempty
  alphabet and `0 < p < 1`, almost surely the noisy-output language `L^{→ p}` is not recursively
  enumerable.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_10315

section CountableRE

/-- The family of recursively enumerable languages (`REPred (· ∈ L)`) over any primcodable
alphabet is countable. -/
theorem countable_rePred_languages {α : Type*} [Primcodable α] :
    Set.Countable {L : Language α | REPred (· ∈ L)} := by
  let decodeLang : Nat.Partrec.Code → Language α :=
    fun c ↦ {w | (c.eval (Encodable.encode w)).Dom}
  refine (Set.countable_range decodeLang).mono ?_
  intro L hL
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hL
  refine ⟨c, ?_⟩
  ext w
  exact (hc w).symm

end CountableRE

section LemmaOne

variable {α : Type*}

/-- The finite prefix window `W_n = {w_i | i < n}` of a sequence of words `w : ℕ → List α`
(Section 5, Lemma 1). -/
noncomputable def wordWindow (w : ℕ → List α) (n : ℕ) : Finset (List α) :=
  let _ := Classical.decEq α
  (Finset.range n).image w

/-- Membership characterization for `wordWindow`. -/
theorem mem_wordWindow {w : ℕ → List α} {n : ℕ} {u : List α} :
    u ∈ wordWindow w n ↔ ∃ i < n, w i = u := by
  classical
  unfold wordWindow
  simp

/-- Cardinality of `wordWindow` for an injective sequence of words. -/
theorem card_wordWindow_of_injective {w : ℕ → List α} (hw : Function.Injective w) (n : ℕ) :
    (wordWindow w n).card = n := by
  classical
  unfold wordWindow
  rw [Finset.card_image_of_injective _ hw, Finset.card_range]

/-- Maximum probability `ρ_n = max_{W ⊆ W_n} Pr(R ∩ W_n = W)` over all subsets of the prefix
window `W_n = {w_i | i < n}` (Section 5, Lemma 1). -/
noncomputable def maxWindowProb (R : RandomLanguage α) (w : ℕ → List α) (n : ℕ) : ℝ :=
  (wordWindow w n).powerset.sup' (Finset.powerset_nonempty (wordWindow w n))
    (fun W ↦ R.measure.real
      {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))})

/-- `maxWindowProb` is nonnegative. -/
theorem maxWindowProb_nonneg (R : RandomLanguage α) (w : ℕ → List α) (n : ℕ) :
    0 ≤ maxWindowProb R w n := by
  unfold maxWindowProb
  exact le_trans measureReal_nonneg
    (Finset.le_sup' (f := fun W : Finset (List α) ↦ R.measure.real
      {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))})
      (Finset.empty_mem_powerset (wordWindow w n)))

/-- Every window realization probability is bounded above by `maxWindowProb`. -/
theorem measureReal_inter_wordWindow_le_maxWindowProb (R : RandomLanguage α) (w : ℕ → List α)
    (n : ℕ) {W : Finset (List α)} (hW : W ⊆ wordWindow w n) :
    R.measure.real
        {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))} ≤
      maxWindowProb R w n := by
  unfold maxWindowProb
  exact Finset.le_sup' (f := fun W' : Finset (List α) ↦ R.measure.real
    {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W' : Set (List α))})
    (Finset.mem_powerset.mpr hW)

/-- Upper bound on `maxWindowProb` from a uniform upper bound on all subsets `W ⊆ W_n`. -/
theorem maxWindowProb_le_of_forall (R : RandomLanguage α) (w : ℕ → List α) (n : ℕ) {B : ℝ}
    (hB : ∀ W ⊆ wordWindow w n,
      R.measure.real
        {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))} ≤ B) :
    maxWindowProb R w n ≤ B := by
  unfold maxWindowProb
  rw [Finset.sup'_le_iff]
  intro W hW
  exact hB W (Finset.mem_powerset.mp hW)

/-- Exponential upper bound on `maxWindowProb` when every word in `W_n` has both inclusion and
exclusion probability at most `c`. -/
theorem maxWindowProb_le_pow (R : RandomLanguage α) (w : ℕ → List α) (n : ℕ) {c : ℝ}
    (hc : ∀ u ∈ wordWindow w n, R.prob u ≤ c ∧ 1 - R.prob u ≤ c) :
    maxWindowProb R w n ≤ c ^ (wordWindow w n).card :=
  maxWindowProb_le_of_forall R w n fun W hW ↦
    R.measureReal_inter_finset_le_pow (wordWindow w n) W hW hc

/-- Single-language probability vanishes under the hypothesis of Lemma 1 (`main.tex:864–879`). -/
theorem lemma_nonre_single (R : RandomLanguage α) (w : ℕ → List α)
    (hlim : Tendsto (maxWindowProb R w) atTop (𝓝 0)) (L : Language α) :
    R.measure {ω | toLanguage ω = L} = 0 := by
  classical
  have hle : ∀ n : ℕ, R.measure.real {ω | toLanguage ω = L} ≤ maxWindowProb R w n := by
    intro n
    let W : Finset (List α) := (wordWindow w n).filter (· ∈ L)
    have hWsub : W ⊆ wordWindow w n := Finset.filter_subset _ _
    have hsub : {ω : List α → Bool | toLanguage ω = L} ⊆
        {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))} := by
      intro ω hω
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, W, Finset.mem_filter]
      rw [hω]
      exact and_comm
    calc
      R.measure.real {ω | toLanguage ω = L}
        ≤ R.measure.real
            {ω | {u | u ∈ toLanguage ω} ∩ (wordWindow w n : Set (List α)) = (W : Set (List α))} :=
          measureReal_mono hsub
      _ ≤ maxWindowProb R w n :=
          measureReal_inter_wordWindow_le_maxWindowProb R w n hWsub
  have hreal_le : R.measure.real {ω | toLanguage ω = L} ≤ 0 :=
    ge_of_tendsto' hlim hle
  have hreal_eq : R.measure.real {ω | toLanguage ω = L} = 0 :=
    le_antisymm hreal_le measureReal_nonneg
  exact (measureReal_eq_zero_iff (μ := R.measure)).mp hreal_eq

/-- **Lemma 1, countable-family form** (`lemma:nonre`, `main.tex:864–879`): if
`lim_{n → ∞} ρ_n = 0`, then for every countable family of languages `F`, almost surely `R ∉ F`. -/
theorem lemma_nonre_countable (R : RandomLanguage α) (w : ℕ → List α)
    (hlim : Tendsto (maxWindowProb R w) atTop (𝓝 0))
    (F : Set (Language α)) (hF : F.Countable) :
    ∀ᵐ ω ∂R.measure, toLanguage ω ∉ F := by
  rw [ae_iff]
  have heq : {ω : List α → Bool | ¬ toLanguage ω ∉ F} =
      ⋃ L ∈ F, {ω : List α → Bool | toLanguage ω = L} := by
    ext ω
    simp
  rw [heq]
  exact (measure_biUnion_null_iff hF).mpr fun L _ ↦ lemma_nonre_single R w hlim L

/-- **Lemma 1, recursive-enumerability corollary** (`lemma:nonre`, `main.tex:864–879`):
if `lim_{n → ∞} ρ_n = 0`, then almost surely `R` is not a recursively enumerable language. -/
theorem lemma_nonre [Primcodable α] (R : RandomLanguage α) (w : ℕ → List α)
    (hlim : Tendsto (maxWindowProb R w) atTop (𝓝 0)) :
    ∀ᵐ ω ∂R.measure, ¬ REPred (· ∈ toLanguage ω) :=
  lemma_nonre_countable R w hlim {L : Language α | REPred (· ∈ L)} countable_rePred_languages

end LemmaOne

section TheoremOne

variable {α : Type*}

/-- **Theorem 1, countable-family form** (`theorem:un`, `main.tex:884–893`): for any language `L`
over a nonempty alphabet and any `0 < p < 1`, almost surely `L^{→ p}` does not belong to any
countable family `F` of languages. -/
theorem theorem_un_countable [Nonempty α] (L : Language α) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : Set (Language α)) (hF : F.Countable) :
    ∀ᵐ ω ∂(noisyOutput L hp0.le hp1.le).measure, toLanguage ω ∉ F := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let w : ℕ → List α := fun n ↦ List.replicate n a
  have hw_inj : Function.Injective w := by
    intro m n hmn
    simpa [w] using congrArg List.length hmn
  let c : ℝ := max p (1 - p)
  have hc0 : 0 ≤ c := le_trans hp0.le (le_max_left _ _)
  have hc1 : c < 1 := max_lt hp1 (by linarith)
  have hbound : ∀ n : ℕ, maxWindowProb (noisyOutput L hp0.le hp1.le) w n ≤ c ^ n := by
    intro n
    have hle := maxWindowProb_le_pow (noisyOutput L hp0.le hp1.le) w n (c := c) (by
      intro u _
      by_cases hu : u ∈ L
      · rw [noisyOutput_prob_of_mem hp0.le hp1.le hu]
        exact ⟨le_max_right _ _, by rw [sub_sub_cancel]; exact le_max_left _ _⟩
      · rw [noisyOutput_prob_of_notMem hp0.le hp1.le hu]
        exact ⟨le_max_left _ _, le_max_right _ _⟩)
    rwa [card_wordWindow_of_injective hw_inj n] at hle
  have hlim : Tendsto (maxWindowProb (noisyOutput L hp0.le hp1.le) w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
      (maxWindowProb_nonneg (noisyOutput L hp0.le hp1.le) w) hbound
  exact lemma_nonre_countable (noisyOutput L hp0.le hp1.le) w hlim F hF

/-- **Theorem 1** (`theorem:un`, `main.tex:884–893`): let `L` be a language over a nonempty
alphabet and `0 < p < 1`. Then almost surely `L^{→ p}` is not a recursively enumerable language. -/
theorem theorem_un [Nonempty α] [Primcodable α] (L : Language α) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂(noisyOutput L hp0.le hp1.le).measure, ¬ REPred (· ∈ toLanguage ω) :=
  theorem_un_countable L hp0 hp1 {L' : Language α | REPred (· ∈ L')} countable_rePred_languages

end TheoremOne

end Papers.arxiv_2209_10315
