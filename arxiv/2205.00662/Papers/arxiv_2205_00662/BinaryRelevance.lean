module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Sébastien
   Destercke, "Skeptical binary inferences in multi-label problems with sets of probabilities",
   arXiv:2205.00662 (v1), https://arxiv.org/abs/2205.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00662.HammingGeneral
public import Papers.arxiv_2205_00662.ZeroOneLoss
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Data.Fin.VecNotation

/-!
# Binary Relevance Credal Sets, Partial Vector Characterization, and Loss Equivalence

This module formalizes the coordinate-agreement characterization of partial binary vectors,
independent binary-relevance product distributions and interval credal sets $\mathcal{P}_{BR}$,
and exact E-admissibility, maximality, and convex-hull characterizations under Hamming loss and
subset zero-one loss from `arXiv:2205.00662v1` under standard Lean axioms. Minimax/minimin rules,
two-label counterexamples, and the decision-rule hierarchy are formalized in
`Papers.«arxiv-2205.00662».BinaryRelevanceCriteria`.

## Main declarations

- `Papers.«arxiv-2205.00662».IsCoordAgreementClosed`,
  `Papers.«arxiv-2205.00662».empty_not_mem_partialVectorSets_and_coordClosed`,
  `Papers.«arxiv-2205.00662».mem_partialVectorSets_iff_of_nonempty`,
  `Papers.«arxiv-2205.00662».mem_partialVectorSets_iff`: coordinate-agreement closure, empty-set
  counterexample, and repaired characterization of `partialVectorSets`.
- `Papers.«arxiv-2205.00662».brDist`, `Papers.«arxiv-2205.00662».brCredal`,
  `Papers.«arxiv-2205.00662».eAdmissible_hammingLoss_brCredal_mem_partialVectorSets`,
  `Papers.«arxiv-2205.00662».eAdmissible_hammingLoss_brCredal_eq_maximality`,
  `Papers.«arxiv-2205.00662».eAdmissible_hammingLoss_convexHull_brCredal_eq`: binary-relevance
  distributions, interval credal sets, partial-vector membership, and E-admissibility/maximality
  coincidence under Hamming loss.
- `Papers.«arxiv-2205.00662».optimalPredictions_zeroOneLoss_brDist_eq_hammingLoss`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_convexHull_brCredal_eq`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_convexHull_brCredal_mem_partialVectorSets`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_convexHull_brCredal_eq_maximality_of_Ioo`:
  subset zero-one loss under binary relevance, interior repair, and convex-hull invariance.

## Source correspondence

- `appendix_proofs.tex`, `\label{lem:partialbincond}` (lines 208–225): `IsCoordAgreementClosed`,
  `empty_not_mem_partialVectorSets_and_coordClosed`, `mem_partialVectorSets_iff_of_nonempty`,
  `mem_partialVectorSets_iff`.
- `ML_BR_optimal.tex`, `\label{sec:Binary_rev}` (lines 498–524; `appendix_proofs.tex`, lines
  227–251): `brDist`, `brCredal`, `eAdmissible_hammingLoss_brCredal_mem_partialVectorSets`,
  `eAdmissible_hammingLoss_brCredal_eq_maximality`,
  `eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets`,
  `eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo`,
  `eAdmissible_zeroOneLoss_convexHull_brCredal_eq`,
  `eAdmissible_zeroOneLoss_convexHull_brCredal_mem_partialVectorSets`,
  `eAdmissible_zeroOneLoss_convexHull_brCredal_eq_maximality_of_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Coordinate-agreement characterization of partial vectors -/

section PartialVectorCharacterization

/-- Coordinate-agreement closure of $Y \subseteq \{0, 1\}^\iota$: for any $\bm{y}, \bm{y}' \in Y$,
every $\bm{y}''$ agreeing with $\bm{y}'$ on `eqIndices y y'` also belongs to $Y$. -/
def IsCoordAgreementClosed {ι : Type*} [Fintype ι] (Y : Set (ι → Bool)) : Prop :=
  ∀ y ∈ Y, ∀ y' ∈ Y, ∀ y'' : ι → Bool, (∀ i ∈ eqIndices y y', y'' i = y' i) → y'' ∈ Y

lemma isCoordAgreementClosed_def {ι : Type*} [Fintype ι] (Y : Set (ι → Bool)) :
    IsCoordAgreementClosed Y =
      (∀ y ∈ Y, ∀ y' ∈ Y, ∀ y'' : ι → Bool, (∀ i ∈ eqIndices y y', y'' i = y' i) → y'' ∈ Y) := rfl

@[simp, grind =]
lemma isCoordAgreementClosed_iff {ι : Type*} [Fintype ι] {Y : Set (ι → Bool)} :
    IsCoordAgreementClosed Y ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, ∀ y'' : ι → Bool, (∀ i ∈ eqIndices y y', y'' i = y' i) → y'' ∈ Y :=
  Iff.rfl

/-- The empty subset of $\{0, 1\}^2$ is not induced by any partial vector in `partialVectorSets`,
yet satisfies `IsCoordAgreementClosed` vacuously. -/
theorem empty_not_mem_partialVectorSets_and_coordClosed :
    (∅ : Set (Fin 2 → Bool)) ∉ partialVectorSets (Fin 2) ∧
      IsCoordAgreementClosed (∅ : Set (Fin 2 → Bool)) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun _ hy ↦ False.elim hy⟩
  obtain ⟨x, hx⟩ := c.verts_nonempty
  rw [hc] at hx
  exact hx

/-- A nonempty subset $Y \subseteq \{0, 1\}^\iota$ belongs to `partialVectorSets ι` if and only if
it is closed under coordinate agreement. -/
theorem mem_partialVectorSets_iff_of_nonempty {ι : Type*} [Fintype ι] {Y : Set (ι → Bool)}
    (hne : Y.Nonempty) :
    Y ∈ partialVectorSets ι ↔ IsCoordAgreementClosed Y := by
  refine ⟨?_, fun hclosed ↦ ?_⟩
  · rintro ⟨c, rfl⟩ y hy y' hy' y'' hagree i b hci
    exact (hagree i (mem_eqIndices_iff.mpr ((hy i b hci).trans (hy' i b hci).symm))).trans
      (hy' i b hci)
  · classical
    obtain ⟨y₀, hy₀⟩ := hne
    let c : Subcube ι := ⟨fun i ↦ if ∀ y ∈ Y, y i = y₀ i then some (y₀ i) else none⟩
    refine ⟨c, Subset.antisymm (fun z hz ↦ ?_) (fun y hy i b hci ↦ ?_)⟩
    · have hex : ∀ S : Finset ι, ∃ y ∈ Y, ∀ i ∈ S, y i = z i := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => exact ⟨y₀, hy₀, by simp⟩
        | insert i S hiS ih =>
          obtain ⟨y, hy, hyS⟩ := ih
          by_cases hyi : y i = z i
          · exact ⟨y, hy, fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hyi) (hyS j)⟩
          · have hnotall : ¬ ∀ y' ∈ Y, y' i = y₀ i := fun hall ↦ by
              have hci : c i = some (y₀ i) := by
                change (if ∀ y' ∈ Y, y' i = y₀ i then some (y₀ i) else none) = some (y₀ i)
                exact ite_eq_left_iff.mpr fun h ↦ (h hall).elim
              exact hyi ((hall y hy).trans (hz i (y₀ i) hci).symm)
            push Not at hnotall
            obtain ⟨y₁, hy₁, hy₁i⟩ := hnotall
            have hw : ∃ w ∈ Y, w i = z i := by
              by_cases h0z : y₀ i = z i
              · exact ⟨y₀, hy₀, h0z⟩
              · refine ⟨y₁, hy₁, ?_⟩
                cases h0 : y₀ i <;> cases h1 : y₁ i <;> cases hzi : z i <;> simp_all
            obtain ⟨w, hwY, hwi⟩ := hw
            let y'' : ι → Bool := Function.update y i (z i)
            have hy''Y : y'' ∈ Y := hclosed y hy w hwY y'' fun j hj ↦ by
              have hywj : y j = w j := mem_eqIndices_iff.mp hj
              simp [y'', show j ≠ i from fun h ↦ hyi ((h ▸ hywj).trans hwi), hywj]
            refine ⟨y'', hy''Y, fun j hj ↦ ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · simp [y'']
            · simp [y'', show j ≠ i from fun h ↦ hiS (h ▸ hjS), hyS j hjS]
      obtain ⟨y, hyY, hyall⟩ := hex Finset.univ
      exact (funext fun i ↦ hyall i (Finset.mem_univ i)) ▸ hyY
    · change (if ∀ y' ∈ Y, y' i = y₀ i then some (y₀ i) else none) = some b at hci
      split_ifs at hci with hall; cases hci; exact hall y hy

/-- Complete characterization of `partialVectorSets ι`: $Y \subseteq \{0, 1\}^\iota$ is induced by
a partial vector if and only if $Y$ is nonempty and closed under coordinate agreement. -/
theorem mem_partialVectorSets_iff {ι : Type*} [Fintype ι] {Y : Set (ι → Bool)} :
    Y ∈ partialVectorSets ι ↔ Y.Nonempty ∧ IsCoordAgreementClosed Y :=
  ⟨fun ⟨c, h⟩ ↦ ⟨h ▸ c.verts_nonempty,
    (mem_partialVectorSets_iff_of_nonempty (h ▸ c.verts_nonempty)).mp ⟨c, h⟩⟩,
    fun ⟨hne, hcl⟩ ↦ (mem_partialVectorSets_iff_of_nonempty hne).mpr hcl⟩

end PartialVectorCharacterization

/-! ### Binary relevance product distributions and interval credal sets -/

section BinaryRelevanceModel

/-- Independent binary-relevance product distribution on $\{0, 1\}^\iota$ with positive-label
marginal vector `p : ι → ℝ`, defined via `ProbabilityTheory.prodTypeDist`. -/
def brDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : (ι → Bool) → ℝ :=
  prodTypeDist (fun i (b : Bool) ↦ if b then p i else 1 - p i)

lemma brDist_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    brDist p = prodTypeDist (fun i (b : Bool) ↦ if b then p i else 1 - p i) := rfl

@[simp, grind =]
lemma brDist_apply {ι : Type*} [Fintype ι] (p : ι → ℝ) (y : ι → Bool) :
    brDist p y = ∏ i : ι, if y i then p i else 1 - p i := rfl

/-- Decomposition of `brDist p y` into products over positive and negative coordinates. -/
theorem brDist_eq_prod_filter {ι : Type*} [Fintype ι] (p : ι → ℝ) (y : ι → Bool) :
    brDist p y =
      (∏ i ∈ Finset.univ.filter (fun i ↦ y i = true), p i) *
        (∏ i ∈ Finset.univ.filter (fun i ↦ y i = false), (1 - p i)) := by
  rw [brDist_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ y i = true)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
    have hyf : y i = false := by simpa using (Finset.mem_filter.mp hi).2
    simp [hyf]

/-- Whenever $p_i \in [0, 1]$ for all $i$, `brDist p` is a probability distribution. -/
theorem isProbDist_brDist {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    IsProbDist (brDist p) := by
  rw [brDist_def]
  refine isProbDist_prodTypeDist fun i ↦ isProbDist_iff.mpr ⟨fun b ↦ ?_, by simp⟩
  cases b <;> [exact sub_nonneg.mpr (hp i).2; exact (hp i).1]

/-- Coordinate marginal of `brDist p` at `(i, b)` equals $p_i$ if `b` and $1 - p_i$ otherwise. -/
theorem marginalProb_brDist {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (i : ι)
    (b : Bool) :
    marginalProb (brDist p) i b = if b then p i else 1 - p i := by
  rw [marginalProb_def, brDist_def, sum_typeProfile_eq_sum_otherTypes i, Finset.sum_eq_single b]
  · simp only [extendProfile_self, ↓reduceIte]
    simp_rw [prodTypeDist_extendProfile, ← Finset.mul_sum, otherTypeDist_apply]
    have hsum : (∑ θo : OtherTypes (fun _ ↦ Bool) i,
        ∏ j : {j : ι // j ≠ i}, (if θo j then p j.1 else 1 - p j.1)) = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (x : Bool) ↦
        if x then p j.1 else 1 - p j.1)]
      exact Finset.prod_eq_one fun j _ ↦ by simp
    rw [hsum, mul_one]
  · exact fun c _ hc ↦ Finset.sum_eq_zero fun θo _ ↦ by simp [hc]
  · simp

/-- Positive-label coordinate marginal $P(Y_i = 1) = p_i$ of `brDist p`. -/
@[simp]
theorem marginalProb_brDist_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (i : ι) :
    marginalProb (brDist p) i true = p i := by simp [marginalProb_brDist]

/-- Negative-label coordinate marginal $P(Y_i = 0) = 1 - p_i$ of `brDist p`. -/
@[simp]
theorem marginalProb_brDist_false {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (i : ι) :
    marginalProb (brDist p) i false = 1 - p i := by simp [marginalProb_brDist]

/-- Binary-relevance credal set $\mathcal{P}_{BR}$ of product distributions `brDist p` with
$p_i \in [\underline{p}_i, \overline{p}_i]$ for every label $i$. -/
def brCredal {ι : Type*} [Fintype ι] (pLow pHigh : ι → ℝ) : Set ((ι → Bool) → ℝ) :=
  brDist '' {p : ι → ℝ | ∀ i, p i ∈ Icc (pLow i) (pHigh i)}

lemma brCredal_def {ι : Type*} [Fintype ι] (pLow pHigh : ι → ℝ) :
    brCredal pLow pHigh = brDist '' {p : ι → ℝ | ∀ i, p i ∈ Icc (pLow i) (pHigh i)} := rfl

@[simp, grind =]
lemma mem_brCredal_iff {ι : Type*} [Fintype ι] {pLow pHigh : ι → ℝ} {P : (ι → Bool) → ℝ} :
    P ∈ brCredal pLow pHigh ↔ ∃ p, (∀ i, p i ∈ Icc (pLow i) (pHigh i)) ∧ brDist p = P :=
  Iff.rfl

/-- When $\underline{p}_i \le \overline{p}_i$ for all $i$, `brCredal pLow pHigh` is nonempty. -/
theorem brCredal_nonempty {ι : Type*} [Fintype ι] {pLow pHigh : ι → ℝ}
    (hle : ∀ i, pLow i ≤ pHigh i) :
    (brCredal pLow pHigh).Nonempty :=
  ⟨brDist pLow, pLow, fun i ↦ ⟨le_rfl, hle i⟩, rfl⟩

/-- Every element of `brCredal pLow pHigh` is a probability distribution when
$0 \le \underline{p}_i$ and $\overline{p}_i \le 1$ for all $i$. -/
theorem isProbDist_of_mem_brCredal {ι : Type*} [Fintype ι] [DecidableEq ι] {pLow pHigh : ι → ℝ}
    (h0 : ∀ i, 0 ≤ pLow i) (h1 : ∀ i, pHigh i ≤ 1) :
    ∀ P ∈ brCredal pLow pHigh, IsProbDist P := by
  rintro _ ⟨p, hp, rfl⟩
  exact isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp i).1, (hp i).2.trans (h1 i)⟩

private lemma csInf_eq_of_mem_lb {s : Set ℝ} {a : ℝ} (ha : a ∈ s) (hlb : ∀ x ∈ s, a ≤ x) :
    sInf s = a :=
  le_antisymm (csInf_le ⟨a, hlb⟩ ha) (le_csInf ⟨a, ha⟩ hlb)

private lemma csSup_eq_of_mem_ub {s : Set ℝ} {a : ℝ} (ha : a ∈ s) (hub : ∀ x ∈ s, x ≤ a) :
    sSup s = a :=
  le_antisymm (csSup_le ⟨a, ha⟩ hub) (le_csSup ⟨a, hub⟩ ha)

/-- Exact lower positive marginal $\underline{P}(Y_i = 1) = \underline{p}_i$ on `brCredal`. -/
theorem lowerMarginalProb_brCredal_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pLow pHigh : ι → ℝ} (hle : ∀ j, pLow j ≤ pHigh j) (i : ι) :
    lowerMarginalProb (brCredal pLow pHigh) i true = pLow i :=
  csInf_eq_of_mem_lb ⟨brDist pLow, ⟨pLow, fun j ↦ ⟨le_rfl, hle j⟩, rfl⟩,
    marginalProb_brDist_true pLow i⟩ <| by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; simpa using (hp i).1

/-- Exact upper positive marginal $\overline{P}(Y_i = 1) = \overline{p}_i$ on `brCredal`. -/
theorem upperMarginalProb_brCredal_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pLow pHigh : ι → ℝ} (hle : ∀ j, pLow j ≤ pHigh j) (i : ι) :
    upperMarginalProb (brCredal pLow pHigh) i true = pHigh i :=
  csSup_eq_of_mem_ub ⟨brDist pHigh, ⟨pHigh, fun j ↦ ⟨hle j, le_rfl⟩, rfl⟩,
    marginalProb_brDist_true pHigh i⟩ <| by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; simpa using (hp i).2

/-- Exact lower negative marginal $\underline{P}(Y_i = 0) = 1 - \overline{p}_i$ on `brCredal`. -/
theorem lowerMarginalProb_brCredal_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pLow pHigh : ι → ℝ} (hle : ∀ j, pLow j ≤ pHigh j) (i : ι) :
    lowerMarginalProb (brCredal pLow pHigh) i false = 1 - pHigh i :=
  csInf_eq_of_mem_lb ⟨brDist pHigh, ⟨pHigh, fun j ↦ ⟨hle j, le_rfl⟩, rfl⟩,
    marginalProb_brDist_false pHigh i⟩ <| by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; simp only [marginalProb_brDist_false]; linarith [(hp i).2]

/-- Exact upper negative marginal $\overline{P}(Y_i = 0) = 1 - \underline{p}_i$ on `brCredal`. -/
theorem upperMarginalProb_brCredal_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pLow pHigh : ι → ℝ} (hle : ∀ j, pLow j ≤ pHigh j) (i : ι) :
    upperMarginalProb (brCredal pLow pHigh) i false = 1 - pLow i :=
  csSup_eq_of_mem_ub ⟨brDist pLow, ⟨pLow, fun j ↦ ⟨le_rfl, hle j⟩, rfl⟩,
    marginalProb_brDist_false pLow i⟩ <| by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; simp only [marginalProb_brDist_false]; linarith [(hp i).1]

end BinaryRelevanceModel

/-! ### Skeptical Hamming-loss inference over binary relevance credal sets -/

section BinaryRelevanceHamming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pLow pHigh : ι → ℝ}

/-- Coordinatewise characterization of E-admissibility under Hamming loss over `brCredal`: `y` is
E-admissible iff $\underline{p}_i \le 1 / 2$ when $y_i = 0$ and $1 / 2 \le \overline{p}_i$ when
$y_i = 1$. -/
theorem mem_eAdmissible_hammingLoss_brCredal_iff
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) {y : ι → Bool} :
    y ∈ eAdmissible hammingLoss (brCredal pLow pHigh) ↔
      (∀ i, y i = false → pLow i ≤ 1 / 2) ∧ (∀ i, y i = true → 1 / 2 ≤ pHigh i) := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hopt⟩
    have hP := isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp i).1, (hp i).2.trans (h1 i)⟩
    rw [mem_optimalPredictions_hammingLoss_iff hP] at hopt
    refine ⟨fun i hyf ↦ ?_, fun i hyt ↦ ?_⟩
    · have hi := hopt i; rw [hyf, marginalProb_brDist_false] at hi; linarith [(hp i).1]
    · have hi := hopt i; rw [hyt, marginalProb_brDist_true] at hi; exact hi.trans (hp i).2
  · rintro ⟨hf, ht⟩
    let p : ι → ℝ := fun i ↦ if y i then pHigh i else pLow i
    have hp_box : ∀ i, p i ∈ Icc (pLow i) (pHigh i) := fun i ↦ by
      cases hyi : y i <;> simp [p, hyi, hle i]
    have hP := isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp_box i).1, (hp_box i).2.trans (h1 i)⟩
    refine ⟨brDist p, ⟨p, hp_box, rfl⟩,
      (mem_optimalPredictions_hammingLoss_iff hP).mpr fun i ↦ ?_⟩
    cases hyi : y i
    · simp only [marginalProb_brDist_false, p, hyi, Bool.false_eq_true, ↓reduceIte]
      linarith [hf i hyi]
    · simp only [marginalProb_brDist_true, p, hyi, ↓reduceIte]
      exact ht i hyi

/-- Over `brCredal pLow pHigh`, the E-admissible set for Hamming loss coincides with the vertex
set of `marginalOuterApprox (brCredal pLow pHigh)`. -/
theorem eAdmissible_hammingLoss_brCredal_eq_verts_marginalOuterApprox
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible hammingLoss (brCredal pLow pHigh) =
      (marginalOuterApprox (brCredal pLow pHigh)).verts := by
  ext y
  rw [mem_eAdmissible_hammingLoss_brCredal_iff h0 hle h1,
    mem_verts_marginalOuterApprox_iff (brCredal_nonempty hle) (isProbDist_of_mem_brCredal h0 h1)]
  simp only [lowerMarginalProb_brCredal_true hle, upperMarginalProb_brCredal_true hle]

/-- Coordinate-splicing closure of `eAdmissible hammingLoss (brCredal pLow pHigh)` via
`fun i ↦ if y'' i = y₁ i then p₁ i else p₂ i`. -/
theorem isCoordAgreementClosed_eAdmissible_hammingLoss_brCredal
    (h0 : ∀ i, 0 ≤ pLow i) (h1 : ∀ i, pHigh i ≤ 1) :
    IsCoordAgreementClosed (eAdmissible hammingLoss (brCredal pLow pHigh)) := by
  rintro y₁ ⟨_, ⟨p₁, hp₁, rfl⟩, hopt₁⟩ y₂ ⟨_, ⟨p₂, hp₂, rfl⟩, hopt₂⟩ y'' hagree
  have hP₁ := isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp₁ i).1, (hp₁ i).2.trans (h1 i)⟩
  have hP₂ := isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp₂ i).1, (hp₂ i).2.trans (h1 i)⟩
  rw [mem_optimalPredictions_hammingLoss_iff hP₁] at hopt₁
  rw [mem_optimalPredictions_hammingLoss_iff hP₂] at hopt₂
  let p'' : ι → ℝ := fun i ↦ if y'' i = y₁ i then p₁ i else p₂ i
  have hp'' : ∀ i, p'' i ∈ Icc (pLow i) (pHigh i) := fun i ↦ by
    dsimp only [p'']; split_ifs <;> [exact hp₁ i; exact hp₂ i]
  have hP'' := isProbDist_brDist fun i ↦ ⟨(h0 i).trans (hp'' i).1, (hp'' i).2.trans (h1 i)⟩
  refine ⟨brDist p'', ⟨p'', hp'', rfl⟩,
    (mem_optimalPredictions_hammingLoss_iff hP'').mpr fun i ↦ ?_⟩
  by_cases h1i : y'' i = y₁ i
  · simpa [marginalProb_brDist, p'', h1i] using hopt₁ i
  · have hne12 : y₁ i ≠ y₂ i := fun heq ↦
      h1i ((hagree i (mem_eqIndices_iff.mpr heq)).trans heq.symm)
    have h2i : y'' i = y₂ i := by
      cases h0' : y'' i <;> cases h1' : y₁ i <;> cases h2' : y₂ i <;> simp_all
    simpa [marginalProb_brDist, p'', h2i, hne12.symm] using hopt₂ i

/-- Over `brCredal pLow pHigh`, the E-admissible prediction set under Hamming loss belongs to
`partialVectorSets ι`. -/
theorem eAdmissible_hammingLoss_brCredal_mem_partialVectorSets
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible hammingLoss (brCredal pLow pHigh) ∈ partialVectorSets ι := by
  obtain ⟨P, hP⟩ := brCredal_nonempty hle
  have hne : (eAdmissible hammingLoss (brCredal pLow pHigh)).Nonempty :=
    ⟨preciseHammingPred P, P, hP,
      preciseHammingPred_mem_optimalPredictions (isProbDist_of_mem_brCredal h0 h1 P hP)⟩
  exact (mem_partialVectorSets_iff_of_nonempty hne).mpr
    (isCoordAgreementClosed_eAdmissible_hammingLoss_brCredal h0 h1)

/-- Over `brCredal pLow pHigh`, E-admissibility and maximality coincide under Hamming loss. -/
theorem eAdmissible_hammingLoss_brCredal_eq_maximality
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible hammingLoss (brCredal pLow pHigh) =
      maximality hammingLoss (brCredal pLow pHigh) := by
  have hprob := isProbDist_of_mem_brCredal h0 h1
  refine Subset.antisymm (eAdmissible_subset_maximality hammingLoss hprob) ?_
  rw [eAdmissible_hammingLoss_brCredal_eq_verts_marginalOuterApprox h0 hle h1]
  exact maximality_hammingLoss_subset_marginalOuterApprox (brCredal_nonempty hle) hprob

/-- Passing to `convexHull ℝ (brCredal pLow pHigh)` leaves E-admissibility under Hamming loss
unchanged. -/
theorem eAdmissible_hammingLoss_convexHull_brCredal_eq
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible hammingLoss (convexHull ℝ (brCredal pLow pHigh)) =
      eAdmissible hammingLoss (brCredal pLow pHigh) := by
  have hne := brCredal_nonempty hle
  have hprob := isProbDist_of_mem_brCredal h0 h1
  have hprob_hull : ∀ P ∈ convexHull ℝ (brCredal pLow pHigh), IsProbDist P := by
    refine fun P hP ↦ convexHull_min (show brCredal pLow pHigh ⊆ {Q | IsProbDist Q} from hprob)
      (fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_) hP
    rw [Set.mem_ofPred_eq, isProbDist_iff] at *
    refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hP₁.1 y)) (mul_nonneg hb (hP₂.1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP₁.2, hP₂.2, mul_one, hab]
  refine Subset.antisymm ?_ (eAdmissible_mono hammingLoss (subset_convexHull ℝ _))
  calc
    eAdmissible hammingLoss (convexHull ℝ (brCredal pLow pHigh))
      ⊆ maximality hammingLoss (convexHull ℝ (brCredal pLow pHigh)) :=
        eAdmissible_subset_maximality hammingLoss hprob_hull
    _ = maximality hammingLoss (brCredal pLow pHigh) :=
        (decisionCriteria_convexHull hammingLoss hne hprob).1
    _ = eAdmissible hammingLoss (brCredal pLow pHigh) :=
        (eAdmissible_hammingLoss_brCredal_eq_maximality h0 hle h1).symm

end BinaryRelevanceHamming

/-! ### Subset zero-one loss under binary relevance and interior repair -/

section BinaryRelevanceZeroOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pLow pHigh : ι → ℝ}

/-- Under any precise binary-relevance distribution `brDist p` with $p_i \in [0, 1]$, optimal
predictions for subset zero-one loss coincide with optimal predictions for Hamming loss. -/
theorem optimalPredictions_zeroOneLoss_brDist_eq_hammingLoss
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    optimalPredictions zeroOneLoss (brDist p) = optimalPredictions hammingLoss (brDist p) := by
  let F : ι → Bool → ℝ := fun i b ↦ if b then p i else 1 - p i
  have hF_nonneg : ∀ i b, 0 ≤ F i b := fun i b ↦ by
    cases b <;> [exact sub_nonneg.mpr (hp i).2; exact (hp i).1]
  have hP : IsProbDist (brDist p) := isProbDist_brDist hp
  ext y; rw [mem_optimalPredictions_zeroOneLoss_iff hP, mem_optimalPredictions_hammingLoss_iff hP]
  refine ⟨fun hmode i ↦ ?_, fun hham y' ↦ ?_⟩
  · obtain ⟨yStar, hyStar⟩ := hP.exists_pos
    have hypos : 0 < brDist p y := lt_of_lt_of_le hyStar (hmode yStar)
    have hfac_y : brDist p y = F i (y i) * otherTypeDist F i (restrictOther i y) := by
      rw [brDist_def]; exact prodTypeDist_eq_mul_otherTypeDist F i y
    have hother_pos : 0 < otherTypeDist F i (restrictOther i y) := by
      rcases eq_or_lt_of_le (otherTypeDist_nonneg hF_nonneg i (restrictOther i y)) with hz | hpos
      · exfalso; rw [hfac_y, ← hz, mul_zero] at hypos; exact lt_irrefl 0 hypos
      · exact hpos
    have hm := hmode (extendProfile i (!y i) (restrictOther i y))
    rw [brDist_def, prodTypeDist_extendProfile F i (!y i) (restrictOther i y), ← brDist_def,
      hfac_y] at hm
    have hle : F i (!y i) ≤ F i (y i) := le_of_mul_le_mul_right hm hother_pos
    have hsum : F i (!y i) + F i (y i) = 1 := by cases y i <;> simp [F]
    linarith [marginalProb_brDist p i (y i)]
  · simp only [brDist_apply]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hF_nonneg i (y' i)) fun i _ ↦ ?_
    change F i (y' i) ≤ F i (y i)
    by_cases heq : y' i = y i
    · rw [heq]
    · have hnot : y' i = !y i := by cases h1' : y' i <;> cases h2' : y i <;> simp_all
      have hi := hham i; rw [marginalProb_brDist] at hi
      have hsum : F i (!y i) + F i (y i) = 1 := by cases y i <;> simp [F]
      rw [hnot]; change (1 / 2 : ℝ) ≤ F i (y i) at hi; linarith

/-- Over `brCredal pLow pHigh` with $0 \le \underline{p}_i$ and $\overline{p}_i \le 1$,
E-admissibility under subset zero-one loss equals E-admissibility under Hamming loss. -/
theorem eAdmissible_zeroOneLoss_brCredal_eq_hammingLoss
    (h0 : ∀ i, 0 ≤ pLow i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible zeroOneLoss (brCredal pLow pHigh) =
      eAdmissible hammingLoss (brCredal pLow pHigh) := by
  ext y; simp only [mem_eAdmissible_iff, mem_brCredal_iff]
  refine exists_congr fun P ↦ and_congr_right fun ⟨p, hp, hPp⟩ ↦ ?_
  subst hPp; rw [optimalPredictions_zeroOneLoss_brDist_eq_hammingLoss
    (fun i ↦ ⟨(h0 i).trans (hp i).1, (hp i).2.trans (h1 i)⟩)]

/-- Over `brCredal pLow pHigh`, the E-admissible prediction set under subset zero-one loss belongs
to `partialVectorSets ι`. -/
theorem eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible zeroOneLoss (brCredal pLow pHigh) ∈ partialVectorSets ι := by
  rw [eAdmissible_zeroOneLoss_brCredal_eq_hammingLoss h0 h1]
  exact eAdmissible_hammingLoss_brCredal_mem_partialVectorSets h0 hle h1

/-- When $0 < \underline{p}_i \le \overline{p}_i < 1$ for every label $i$, E-admissibility and
maximality coincide under subset zero-one loss over `brCredal pLow pHigh`. -/
theorem eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo
    (h0 : ∀ i, 0 < pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i < 1) :
    eAdmissible zeroOneLoss (brCredal pLow pHigh) =
      maximality zeroOneLoss (brCredal pLow pHigh) := by
  have h0' : ∀ i, 0 ≤ pLow i := fun i ↦ (h0 i).le
  have h1' : ∀ i, pHigh i ≤ 1 := fun i ↦ (h1 i).le
  have hne := brCredal_nonempty hle
  have hprob := isProbDist_of_mem_brCredal h0' h1'
  refine Subset.antisymm (eAdmissible_subset_maximality zeroOneLoss hprob) fun y hy ↦ ?_
  rw [eAdmissible_zeroOneLoss_brCredal_eq_hammingLoss h0' h1',
    mem_eAdmissible_hammingLoss_brCredal_iff h0' hle h1']
  have hdom_of_gap : ∀ i : ι, 0 < (if y i then 1 - 2 * pHigh i else 2 * pLow i - 1) → False := by
    intro i hδ
    set δ : ℝ := if y i then 1 - 2 * pHigh i else 2 * pLow i - 1
    let y' : ι → Bool := extendProfile i (!y i) (restrictOther i y)
    let m : ℝ := ∏ j : {j : ι // j ≠ i}, min (pLow j.1) (1 - pHigh j.1)
    have hm_pos : 0 < m := Finset.prod_pos fun j _ ↦ lt_min (h0 j.1) (sub_pos.mpr (h1 j.1))
    apply hy; refine ⟨y', credalDominates_iff.mpr (lt_of_lt_of_le (mul_pos hδ hm_pos) ?_)⟩
    rw [lowerExp_def]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; dsimp only; rw [expectedLoss_zeroOneLoss_sub (hprob P hP)]
    rcases hP with ⟨p, hp, rfl⟩
    let F : ι → Bool → ℝ := fun j b ↦ if b then p j else 1 - p j
    have hdiff : brDist p y' - brDist p y =
        (F i (!y i) - F i (y i)) * otherTypeDist F i (restrictOther i y) := by
      rw [brDist_def, prodTypeDist_extendProfile F i (!y i) (restrictOther i y),
        prodTypeDist_eq_mul_otherTypeDist F i y, ← sub_mul]
    rw [hdiff]
    have hδ_le : δ ≤ F i (!y i) - F i (y i) := by
      cases hyi : y i
      · simp only [δ, F, hyi, Bool.false_eq_true, ↓reduceIte, Bool.not_false]; linarith [(hp i).1]
      · simp only [δ, F, hyi, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; linarith [(hp i).2]
    have hm_le : m ≤ otherTypeDist F i (restrictOther i y) := by
      rw [otherTypeDist_apply]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ le_min (h0' j.1) (sub_nonneg.mpr (h1' j.1))) fun j _ ↦ ?_
      cases hyj : y j.1
      · simp only [F, hyj, restrictOther_apply, Bool.false_eq_true, ↓reduceIte]
        exact (min_le_right _ _).trans (by linarith [(hp j.1).2])
      · simp only [F, hyj, restrictOther_apply, ↓reduceIte]
        exact (min_le_left _ _).trans (hp j.1).1
    exact mul_le_mul hδ_le hm_le hm_pos.le (hδ.le.trans hδ_le)
  exact ⟨fun i hyf ↦ by by_contra hgt; exact hdom_of_gap i (by simp [hyf]; linarith),
    fun i hyt ↦ by by_contra hlt; exact hdom_of_gap i (by simp [hyt]; linarith)⟩

/-- Passing to `convexHull ℝ (brCredal pLow pHigh)` leaves E-admissibility under subset zero-one
loss unchanged. -/
theorem eAdmissible_zeroOneLoss_convexHull_brCredal_eq
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible zeroOneLoss (convexHull ℝ (brCredal pLow pHigh)) =
      eAdmissible zeroOneLoss (brCredal pLow pHigh) := by
  have hprob := isProbDist_of_mem_brCredal h0 h1
  have hprob_hull : ∀ Q ∈ convexHull ℝ (brCredal pLow pHigh), IsProbDist Q := by
    refine fun Q hQ ↦ convexHull_min (show brCredal pLow pHigh ⊆ {R | IsProbDist R} from hprob)
      (fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_) hQ
    rw [Set.mem_ofPred_eq, isProbDist_iff] at *
    refine ⟨fun z ↦ add_nonneg (mul_nonneg ha (hP₁.1 z)) (mul_nonneg hb (hP₂.1 z)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP₁.2, hP₂.2, mul_one, hab]
  refine Subset.antisymm ?_ (eAdmissible_mono zeroOneLoss (subset_convexHull ℝ _))
  rintro y ⟨P, hP_mem, hopt⟩
  have hP := hprob_hull P hP_mem
  rw [mem_optimalPredictions_zeroOneLoss_iff hP] at hopt
  obtain ⟨y₀, hy₀⟩ := hP.exists_pos
  have hy_pos : 0 < P y := lt_of_lt_of_le hy₀ (hopt y₀)
  have hratio : ∀ (y' : ι → Bool) (c : ℝ), c < 1 →
      (∀ p : ι → ℝ, (∀ j, p j ∈ Icc (pLow j) (pHigh j)) →
        brDist p y ≤ c * brDist p y') → False := by
    intro y' c hc hbr
    let S : Set ((ι → Bool) → ℝ) := {Q | Q y ≤ c * Q y'}
    have hsub : brCredal pLow pHigh ⊆ S := by
      rintro _ ⟨p, hp, rfl⟩
      exact hbr p hp
    have hconv : Convex ℝ S := by
      intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
      change a * Q₁ y + b * Q₂ y ≤ c * (a * Q₁ y' + b * Q₂ y')
      nlinarith [show Q₁ y ≤ c * Q₁ y' from hQ₁, show Q₂ y ≤ c * Q₂ y' from hQ₂]
    have hPS : P y ≤ c * P y' := convexHull_min hsub hconv hP_mem
    have hy'pos : 0 < P y' := by
      by_contra hle0
      push Not at hle0
      have hy'0 : P y' = 0 := le_antisymm hle0 (hP.nonneg y')
      rw [hy'0, mul_zero] at hPS
      linarith
    have hlt : c * P y' < P y' := by nlinarith
    linarith [hopt y']
  rw [eAdmissible_zeroOneLoss_brCredal_eq_hammingLoss h0 h1,
    mem_eAdmissible_hammingLoss_brCredal_iff h0 hle h1]
  refine ⟨fun i hyf ↦ ?_, fun i hyt ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    refine hratio (Function.update y i true) ((1 - pLow i) / pLow i)
      ((div_lt_one (by linarith)).mpr (by linarith)) fun p hp ↦ ?_
    let F : ι → Bool → ℝ := fun j b ↦ if b then p j else 1 - p j
    have hF_nonneg : ∀ j b, 0 ≤ F j b := fun j b ↦ by
      cases b <;> [exact sub_nonneg.mpr ((hp j).2.trans (h1 j)); exact (h0 j).trans (hp j).1]
    have hrest : restrictOther i (Function.update y i true) = restrictOther i y := by
      ext ⟨j, hj⟩
      simp [restrictOther_apply, hj]
    rw [brDist_def, prodTypeDist_eq_mul_otherTypeDist F i y,
      prodTypeDist_eq_mul_otherTypeDist F i (Function.update y i true), hrest]
    simp only [F, hyf, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (otherTypeDist_nonneg hF_nonneg i (restrictOther i y))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith [(hp i).1]
  · by_contra hlt
    push Not at hlt
    refine hratio (Function.update y i false) (pHigh i / (1 - pHigh i))
      ((div_lt_one (by linarith)).mpr (by linarith)) fun p hp ↦ ?_
    let F : ι → Bool → ℝ := fun j b ↦ if b then p j else 1 - p j
    have hF_nonneg : ∀ j b, 0 ≤ F j b := fun j b ↦ by
      cases b <;> [exact sub_nonneg.mpr ((hp j).2.trans (h1 j)); exact (h0 j).trans (hp j).1]
    have hrest : restrictOther i (Function.update y i false) = restrictOther i y := by
      ext ⟨j, hj⟩
      simp [restrictOther_apply, hj]
    rw [brDist_def, prodTypeDist_eq_mul_otherTypeDist F i y,
      prodTypeDist_eq_mul_otherTypeDist F i (Function.update y i false), hrest]
    simp only [F, hyt, ↓reduceIte, Function.update_self, Bool.false_eq_true]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (otherTypeDist_nonneg hF_nonneg i (restrictOther i y))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith [(hp i).2]

/-- Over `convexHull ℝ (brCredal pLow pHigh)`, the E-admissible prediction set under subset
zero-one loss belongs to `partialVectorSets ι`. -/
theorem eAdmissible_zeroOneLoss_convexHull_brCredal_mem_partialVectorSets
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    eAdmissible zeroOneLoss (convexHull ℝ (brCredal pLow pHigh)) ∈ partialVectorSets ι := by
  rw [eAdmissible_zeroOneLoss_convexHull_brCredal_eq h0 hle h1]
  exact eAdmissible_zeroOneLoss_brCredal_mem_partialVectorSets h0 hle h1

/-- When $0 < \underline{p}_i \le \overline{p}_i < 1$ for every label $i$, E-admissibility and
maximality coincide under subset zero-one loss over `convexHull ℝ (brCredal pLow pHigh)`. -/
theorem eAdmissible_zeroOneLoss_convexHull_brCredal_eq_maximality_of_Ioo
    (h0 : ∀ i, 0 < pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i < 1) :
    eAdmissible zeroOneLoss (convexHull ℝ (brCredal pLow pHigh)) =
      maximality zeroOneLoss (convexHull ℝ (brCredal pLow pHigh)) := by
  have h0' : ∀ i, 0 ≤ pLow i := fun i ↦ (h0 i).le
  have h1' : ∀ i, pHigh i ≤ 1 := fun i ↦ (h1 i).le
  rw [eAdmissible_zeroOneLoss_convexHull_brCredal_eq h0' hle h1',
    (decisionCriteria_convexHull zeroOneLoss (brCredal_nonempty hle)
      (isProbDist_of_mem_brCredal h0' h1')).1,
    eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo h0 hle h1]

end BinaryRelevanceZeroOne

end Papers.arxiv_2205_00662
