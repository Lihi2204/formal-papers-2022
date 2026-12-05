module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2202_03872.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PoissonBinomial
import CslibFrontier.Probability.StochasticDomination.SequentialSupport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Parallel Deletion Loop and Probabilistic Analysis (Algorithm 2 Lines 11–28, Claim 2)

Formalizes the randomized while loop of Algorithm 2 (`Delete`, Lines 11–28, `main.tex:305-322`)
and the probabilistic analysis of Lemma 3.2 Claim 2 (`main.tex:400-489`), reusing
`CslibFrontier.Probability.Product`, `StochasticDomination.SequentialSupport`, `PoissonBinomial`,
and `Chernoff`.

## Main definitions

* `Papers.arxiv_2202_03872.evalDrop`, `sampleDrop`, `sampleAllDrops`: independent per-element
  fair coin flip and uniform `(k - 1)`-subset selection (`main.tex:306-313`, `eq0114-5`).
* `Papers.arxiv_2202_03872.pruneStep`, `deleteRoundPMF`, `deleteLoopPMF`, `deleteRounds`:
  parallel redundant-set deletion (`main.tex:314-322`) and `⌊4 τ³ 2^τ log₂ n⌋ + 1` rounds.

## Main results

* `Papers.arxiv_2202_03872.sampleDrop_head_eq_uniform_powersetCard`: exact equivalence between
  dropping one uniform element and sampling an `(|A| - 1)`-subset uniformly (`main.tex:309`).
* `Papers.arxiv_2202_03872.deleteRound_decrease_prob_ge`: single-round frequency-reduction
  probability `Pr(A(e)) ≥ 1 / (2^τ τ)` (`eq1221`, `main.tex:404`).
* `Papers.arxiv_2202_03872.deleteLoop_markov_block_le_half`: Markov-block bound
  `Pr(still > τ after 2 τ³ 2^τ rounds) ≤ 1/2` (`eq1205-1`, `main.tex:477`).
* `Papers.arxiv_2202_03872.deleteLoop_tail_le_inv_sq` and `deleteLoop_tail_le_half_inv_sq`:
  high-probability tail bounds `≤ 1 / n²` (and `≤ 1 / (2 n²)` for `n ≥ 2`) after `deleteRounds τ n`
  rounds (`main.tex:482`).
-/

public section

namespace Papers.arxiv_2202_03872

open scoped BigOperators ENNReal

section DropSampling

variable {α : Type*} [DecidableEq α]

/-- Converts a drop choice `d : Option A` into the retained subcollection `Q(e) ⊆ A`
(`none` keeps all of `A`; `some ⟨S, _⟩` deletes `S` from `A`). -/
def evalDrop (A : Finset (Finset α)) : Option A → Finset (Finset α)
  | none => A
  | some S => A.erase S.1

@[simp]
theorem evalDrop_none (A : Finset (Finset α)) : evalDrop A none = A := by
  unfold evalDrop
  rfl

@[simp]
theorem evalDrop_some (A : Finset (Finset α)) (S : A) : evalDrop A (some S) = A.erase S.1 := by
  unfold evalDrop
  rfl

/-- `evalDrop A d` is always a subset of `A`. -/
theorem evalDrop_subset (A : Finset (Finset α)) (d : Option A) : evalDrop A d ⊆ A := by
  cases d with
  | none => exact Finset.Subset.rfl
  | some S => exact Finset.erase_subset S.1 A

/-- Single-element coin flip + uniform drop distribution (Algorithm 2 Lines 13–18,
`main.tex:307-312`): with probability `1/2` keeps `A` (`none`), and with probability `1/2` drops
one uniformly chosen set from `A` (when `A` is nonempty). -/
noncomputable def sampleDrop {α : Type*} (A : Finset (Finset α)) : PMF (Option A) :=
  if hA : A.Nonempty then
    have : Nonempty A := hA.to_subtype
    (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun head =>
      if head then (Cslib.Probability.PMF.uniformOfFintype A).map some else PMF.pure none
  else
    PMF.pure none

/-- Equivalence with Line 15 of Algorithm 2 (`main.tex:309`): erasing one uniformly random element
from a nonempty `A` has the exact uniform distribution on `A.powersetCard (A.card - 1)`. -/
theorem sampleDrop_head_eq_uniform_powersetCard {A : Finset (Finset α)} (hA : A.Nonempty) :
    have : Nonempty A := hA.to_subtype
    (Cslib.Probability.PMF.uniformOfFintype A).map (fun S : A => A.erase S.1) =
      Cslib.Probability.PMF.uniformOfFinset (A.powersetCard (A.card - 1))
        (by
          obtain ⟨S, hS⟩ := hA
          exact ⟨A.erase S, Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset S A, Finset.card_erase_of_mem hS⟩⟩) := by
  have : Nonempty A := hA.to_subtype
  ext B
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  have hcardPow : (A.powersetCard (A.card - 1)).card = A.card := by
    rw [Finset.card_powersetCard]
    have hpos : 1 ≤ A.card := Finset.one_le_card.mpr hA
    have heq : A.card - (A.card - 1) = 1 := by omega
    rw [← Nat.choose_symm (Nat.sub_le A.card 1), heq, Nat.choose_one_right]
  by_cases hB : B ∈ A.powersetCard (A.card - 1)
  · simp only [hB, ↓reduceIte, hcardPow]
    obtain ⟨hBA, hBcard⟩ := Finset.mem_powersetCard.mp hB
    have hsdiffCard : (A \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hBA]
      have hpos : 1 ≤ A.card := Finset.one_le_card.mpr hA
      omega
    obtain ⟨S₀, hS₀eq⟩ := Finset.card_eq_one.mp hsdiffCard
    have hS₀A : S₀ ∈ A := by
      have : S₀ ∈ A \ B := hS₀eq.symm ▸ Finset.mem_singleton_self S₀
      exact (Finset.mem_sdiff.mp this).1
    have hBeq : B = A.erase S₀ := by
      ext T
      simp only [Finset.mem_erase]
      constructor
      · intro hTB
        refine ⟨?_, hBA hTB⟩
        intro hEq
        have hmem : S₀ ∈ A \ B := hS₀eq.symm ▸ Finset.mem_singleton_self S₀
        exact (Finset.mem_sdiff.mp hmem).2 (hEq ▸ hTB)
      · rintro ⟨hTne, hTA⟩
        by_contra hTnotB
        have : T ∈ A \ B := Finset.mem_sdiff.mpr ⟨hTA, hTnotB⟩
        rw [hS₀eq, Finset.mem_singleton] at this
        exact hTne this
    have huniq : ∀ S : A, B = A.erase S.1 ↔ S = ⟨S₀, hS₀A⟩ := by
      intro S
      constructor
      · intro hEq
        apply Subtype.ext
        by_contra hne
        have hS0B : S₀ ∈ B := by
          rw [hEq]
          exact Finset.mem_erase.mpr ⟨Ne.symm hne, hS₀A⟩
        have hS0not : S₀ ∉ B := by
          rw [hBeq]
          exact Finset.notMem_erase S₀ A
        exact hS0not hS0B
      · rintro rfl
        exact hBeq
    rw [tsum_eq_single (⟨S₀, hS₀A⟩ : A)]
    · simp [hBeq, Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro S hSne
      have hne : B ≠ A.erase S.1 := fun h => hSne ((huniq S).mp h)
      simp [hne]
  · simp only [hB, ↓reduceIte]
    refine (tsum_congr fun S => ?_).trans tsum_zero
    have hne : B ≠ A.erase S.1 := by
      intro hEq
      apply hB
      rw [hEq, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset S.1 A, Finset.card_erase_of_mem S.2⟩
    simp [hne]

/-- Exact probability mass of `none` (keep all sets) under `sampleDrop A` (`eq1230-1`). -/
theorem sampleDrop_apply_none {α : Type*} (A : Finset (Finset α)) :
    (2 : ℝ≥0∞)⁻¹ ≤ sampleDrop A none := by
  unfold sampleDrop
  split_ifs with hA
  · rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · simp

/-- Exact probability mass of `some S` (drop `S`) under `sampleDrop A` (`eq1231-1`). -/
theorem sampleDrop_apply_some {α : Type*} {A : Finset (Finset α)} (S : A) :
    sampleDrop A (some S) = ((2 : ℝ≥0∞) * (A.card : ℝ≥0∞))⁻¹ := by
  have hA : A.Nonempty := ⟨S.1, S.2⟩
  unfold sampleDrop
  simp only [hA, ↓reduceDIte]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, PMF.map_apply, Option.some.injEq, PMF.pure_apply, reduceCtorEq, mul_zero,
    add_zero]
  rw [tsum_eq_single S (fun T hT => by simp [Ne.symm hT])]
  simp only [↓reduceIte, Fintype.card_coe]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

/-- Joint independent drop distribution across all `e ∈ I` (`eq0114-5`, `main.tex:284, 306-313`). -/
noncomputable def sampleAllDrops (I : Finset α) (B : Finset (Finset α)) :
    PMF (∀ e : I, Option (neighborhood B e.1)) :=
  Cslib.Probability.PMF.pi fun e : I => sampleDrop (neighborhood B e.1)

/-- Product-event rectangle identity for `Cslib.Probability.PMF.pi` over finite coordinate types. -/
theorem pi_toOuterMeasure_box_eq_prod {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Finite (β i)] (p : ∀ i, PMF (β i)) (E : ∀ i, Set (β i)) :
    (Cslib.Probability.PMF.pi p).toOuterMeasure {f | ∀ i, f i ∈ E i} =
      ∏ i, (p i).toOuterMeasure (E i) := by
  classical
  let : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  have h1 : (Cslib.Probability.PMF.pi p).toOuterMeasure {f | ∀ i, f i ∈ E i} =
      ∑ f : ∀ i, β i, ∏ i, if f i ∈ E i then p i (f i) else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∀ i, f i ∈ E i
    · have hmem : f ∈ {g : ∀ i, β i | ∀ i, g i ∈ E i} := hf
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [hf i]
    · have hnot : f ∉ {g : ∀ i, β i | ∀ i, g i ∈ E i} := hf
      rw [Set.indicator_of_notMem hnot, mul_zero]
      push Not at hf
      obtain ⟨i₀, hi₀⟩ := hf
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [h1, show (∑ f : ∀ i, β i, ∏ i, if f i ∈ E i then p i (f i) else 0) =
      ∏ i, ∑ a : β i, if a ∈ E i then p i a else 0 from
    (Fintype.prod_sum fun i a => if a ∈ E i then p i a else 0).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ E i <;> simp [ha]

/-- Parallel redundant-set deletion step (Algorithm 2 Lines 20–26, `main.tex:314-320`). -/
def pruneStep (Z_up : Finset α) (B Q_union : Finset (Finset α)) : Finset (Finset α) :=
  let R' := (B \ Q_union).filter fun S => S ∩ Z_up ⊆ coverUnion Q_union
  B \ R'

/-- `pruneStep` only removes sets from `B`. -/
theorem pruneStep_subset (Z_up : Finset α) (B Q_union : Finset (Finset α)) :
    pruneStep Z_up B Q_union ⊆ B :=
  Finset.sdiff_subset

/-- Every set in `Q_union ∩ B` survives `pruneStep`. -/
theorem subset_pruneStep_of_subset (Z_up : Finset α) {B Q_union : Finset (Finset α)}
    (hQB : Q_union ⊆ B) : Q_union ⊆ pruneStep Z_up B Q_union := by
  intro S hSQ
  unfold pruneStep
  rw [Finset.mem_sdiff]
  refine ⟨hQB hSQ, ?_⟩
  intro hR
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2 hSQ

/-- Parallel deletion preserves coverage of every subset `Z_cov ⊆ Z_up` covered by `B`
(`main.tex:358-360`). -/
theorem pruneStep_preserves_cover {Z_up Z_cov : Finset α} {B Q_union : Finset (Finset α)}
    (hQB : Q_union ⊆ B) (hZsub : Z_cov ⊆ Z_up) (hcov : Z_cov ⊆ coverUnion B) :
    Z_cov ⊆ coverUnion (pruneStep Z_up B Q_union) := by
  intro u hu
  obtain ⟨S, hSB, huS⟩ := mem_coverUnion_iff.mp (hcov hu)
  by_cases hSdel : S ∈ (B \ Q_union).filter fun T => T ∩ Z_up ⊆ coverUnion Q_union
  · have hScov : S ∩ Z_up ⊆ coverUnion Q_union := (Finset.mem_filter.mp hSdel).2
    have huQ : u ∈ coverUnion Q_union := hScov (Finset.mem_inter.mpr ⟨huS, hZsub hu⟩)
    exact coverUnion_mono (subset_pruneStep_of_subset Z_up hQB) huQ
  · exact mem_coverUnion_iff.mpr ⟨S, Finset.mem_sdiff.mpr ⟨hSB, hSdel⟩, huS⟩

/-- Retained set union `⋃_{e ∈ I} Q(e)` determined by drop vector `d`. -/
def dropUnion (I : Finset α) (B : Finset (Finset α))
    (d : ∀ e : I, Option (neighborhood B e.1)) : Finset (Finset α) :=
  Finset.univ.biUnion fun e : I => evalDrop (neighborhood B e.1) (d e)

/-- `dropUnion I B d` is always a subset of `B`. -/
theorem dropUnion_subset (I : Finset α) (B : Finset (Finset α))
    (d : ∀ e : I, Option (neighborhood B e.1)) :
    dropUnion I B d ⊆ B := by
  intro S hS
  obtain ⟨e, _, hSe⟩ := Finset.mem_biUnion.mp hS
  exact neighborhood_subset B e.1 (evalDrop_subset _ _ hSe)

/-- One randomized deletion round (Algorithm 2 Lines 12–26, `main.tex:306-320`). -/
noncomputable def deleteRoundPMF (I Z_up : Finset α) (B : Finset (Finset α)) :
    PMF (Finset (Finset α)) :=
  (sampleAllDrops I B).map fun d => pruneStep Z_up B (dropUnion I B d)

/-- Iterating `r` randomized deletion rounds (Algorithm 2 Lines 11–28, `main.tex:305-322`). -/
noncomputable def deleteLoopPMF (I Z_up : Finset α) :
    ℕ → Finset (Finset α) → PMF (Finset (Finset α))
  | 0, B => PMF.pure B
  | r + 1, B => (deleteLoopPMF I Z_up r B).bind (deleteRoundPMF I Z_up)

/-- Number of while-loop rounds per epoch in Algorithm 2 (`main.tex:305`: `while i ≤ 4 τ³ 2^τ log n`
starting at `i = 0`, where `log = log₂` as in `main.tex:482`). -/
noncomputable def deleteRounds (τ n : ℕ) : ℕ :=
  Nat.floor (4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n) + 1

/-- Lower bound `4 τ³ 2^τ log₂ n ≤ deleteRounds τ n`. -/
theorem le_deleteRounds (τ n : ℕ) :
    4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n ≤ (deleteRounds τ n : ℝ) := by
  unfold deleteRounds
  push_cast
  exact (Nat.lt_floor_add_one _).le

/-- Upper bound `deleteRounds τ n ≤ 4 τ³ 2^τ log₂ n + 1` for `n ≥ 1`. -/
theorem deleteRounds_le (τ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (deleteRounds τ n : ℝ) ≤ 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n + 1 := by
  unfold deleteRounds
  push_cast
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  linarith [Nat.floor_le (by positivity : 0 ≤ 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n)]

/-- Every outcome in the support of `deleteRoundPMF` is a subset of `B`. -/
theorem deleteRoundPMF_support_subset {I Z_up : Finset α} {B B' : Finset (Finset α)}
    (hB' : B' ∈ (deleteRoundPMF I Z_up B).support) : B' ⊆ B := by
  unfold deleteRoundPMF at hB'
  rw [PMF.mem_support_map_iff] at hB'
  obtain ⟨d, _, rfl⟩ := hB'
  exact pruneStep_subset Z_up B (dropUnion I B d)

/-- Every outcome in the support of `deleteRoundPMF` preserves coverage of `Z_cov ⊆ Z_up`. -/
theorem deleteRoundPMF_support_preserves_cover {I Z_up Z_cov : Finset α}
    {B B' : Finset (Finset α)} (hZsub : Z_cov ⊆ Z_up) (hcov : Z_cov ⊆ coverUnion B)
    (hB' : B' ∈ (deleteRoundPMF I Z_up B).support) : Z_cov ⊆ coverUnion B' := by
  unfold deleteRoundPMF at hB'
  rw [PMF.mem_support_map_iff] at hB'
  obtain ⟨d, _, rfl⟩ := hB'
  exact pruneStep_preserves_cover (dropUnion_subset I B d) hZsub hcov

/-- Every outcome in the support of `deleteLoopPMF` is a subset of `B`. -/
theorem deleteLoopPMF_support_subset {I Z_up : Finset α} {r : ℕ} {B B' : Finset (Finset α)}
    (hB' : B' ∈ (deleteLoopPMF I Z_up r B).support) : B' ⊆ B := by
  induction r generalizing B' with
  | zero =>
    unfold deleteLoopPMF at hB'
    rw [PMF.mem_support_pure_iff] at hB'
    subst hB'
    exact Finset.Subset.rfl
  | succ r ih =>
    unfold deleteLoopPMF at hB'
    rw [PMF.mem_support_bind_iff] at hB'
    obtain ⟨B₁, hB₁, hB'₁⟩ := hB'
    exact (deleteRoundPMF_support_subset hB'₁).trans (ih hB₁)

/-- Every outcome in the support of `deleteLoopPMF` preserves coverage of `Z_cov ⊆ Z_up`. -/
theorem deleteLoopPMF_support_preserves_cover {I Z_up Z_cov : Finset α} {r : ℕ}
    {B B' : Finset (Finset α)} (hZsub : Z_cov ⊆ Z_up) (hcov : Z_cov ⊆ coverUnion B)
    (hB' : B' ∈ (deleteLoopPMF I Z_up r B).support) : Z_cov ⊆ coverUnion B' := by
  induction r generalizing B' with
  | zero =>
    unfold deleteLoopPMF at hB'
    rw [PMF.mem_support_pure_iff] at hB'
    subst hB'
    exact hcov
  | succ r ih =>
    unfold deleteLoopPMF at hB'
    rw [PMF.mem_support_bind_iff] at hB'
    obtain ⟨B₁, hB₁, hB'₁⟩ := hB'
    exact deleteRoundPMF_support_preserves_cover hZsub (ih hB₁) hB'₁

end DropSampling

section Claim2Probability

variable {α : Type*} [DecidableEq α]

/-- **Equation (`eq1223-3`, `main.tex:389-392`)**: for any `τ`-SNC element `e` in `Z_up` and any
independent set `I ⊆ Z_up` in `neighborGraph B` (with `B ⊆ S_all`), any subset `E' ⊆ I` of
neighbors of `e` in `B` has cardinality at most `τ`. -/
theorem card_indep_neighbors_le_tau {S_all B : Finset (Finset α)} {τ : ℕ} {Z_up I E' : Finset α}
    {e : α} (hBS : B ⊆ S_all) (hIZ : I ⊆ Z_up) (hIndep : (neighborGraph B).IsIndepSet (I : Set α))
    (heSNC : IsTauSNCElement S_all τ Z_up e)
    (hE'I : E' ⊆ I) (hE'nbr : ∀ e' ∈ E', AreNeighbors B e e') :
    E'.card ≤ τ := by
  classical
  have hpick : ∀ x : E', ∃ S ∈ B, e ∈ S ∧ x.1 ∈ S := fun x =>
    areNeighbors_iff.mp (hE'nbr x.1 x.2)
  choose f hf using hpick
  let B' : Finset (Finset α) := Finset.univ.image f
  have hB'sub : B' ⊆ B := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact (hf x).1
  obtain ⟨B'', hB''⟩ := isTauCollapsible_iff.mp (heSNC.collapsible_of_subset (hB'sub.trans hBS))
  obtain ⟨hB''sub, hB''card, hB''cov⟩ := isBaseGroupSet_iff.mp hB''
  have hE'cov : ∀ x ∈ E', ∃ S ∈ B'', x ∈ S := by
    intro x hx
    apply mem_coverUnion_iff.mp
    apply hB''cov
    rw [mem_restrictedNeighborhood_iff]
    refine ⟨hIZ (hE'I hx), f ⟨x, hx⟩,
      Finset.mem_image_of_mem f (Finset.mem_univ _), (hf ⟨x, hx⟩).2.1, (hf ⟨x, hx⟩).2.2⟩
  choose g hg using fun x : E' => hE'cov x.1 x.2
  have hginj : Function.Injective g := by
    intro x₁ x₂ hEq
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
    have hSB : g x₁ ∈ B := hB'sub (neighborhood_subset B' e (hB''sub (hg x₁).1))
    have hx₁ : x₁.1 ∈ g x₁ := (hg x₁).2
    have hx₂ : x₂.1 ∈ g x₁ := hEq ▸ (hg x₂).2
    exact hIndep (hE'I x₁.2) (hE'I x₂.2) hne'
      (neighborGraph_adj_iff.mpr ⟨hne', g x₁, hSB, hx₁, hx₂⟩)
  calc E'.card = (Finset.univ : Finset E').card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
    _ ≤ B''.card := Finset.card_le_card (by
        intro S hS
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        exact (hg x).1)
    _ ≤ τ := hB''card

/-- **One-round reduction probability (`eq1221`, `main.tex:402-438`)**: whenever
`|N_B(e)| > τ` for a `τ`-SNC element `e` in `Z_up`, one randomized deletion round decreases
`|N_B(e)|` by at least `1` with probability at least `1 / (2^τ * τ)`. -/
theorem deleteRound_decrease_prob_ge {S_all B : Finset (Finset α)} {τ : ℕ} {Z_up I : Finset α}
    {e : α} (hBS : B ⊆ S_all) (hIZ : I ⊆ Z_up)
    (hIndep : (neighborGraph B).IsIndepSet (I : Set α))
    (hBcovI : ∀ S ∈ B, ∃ e' ∈ I, e' ∈ S)
    (hIcard : ∀ e' ∈ I, (neighborhood B e').card ≤ τ)
    (heSNC : IsTauSNCElement S_all τ Z_up e)
    (hgt : τ < (neighborhood B e).card) :
    (1 : ℝ) / ((2 : ℝ) ^ τ * (τ : ℝ)) ≤
      ((deleteRoundPMF I Z_up B).toOuterMeasure
        {B' | (neighborhood B' e).card < (neighborhood B e).card}).toReal := by
  classical
  have hτpos : 1 ≤ τ := by
    by_contra h0
    have hτ0 : τ = 0 := by omega
    subst hτ0
    obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (neighborhood B e).card)
    obtain ⟨e', he'I, he'S⟩ := hBcovI S (neighborhood_subset B e hS)
    have h1 : 1 ≤ (neighborhood B e').card :=
      Finset.one_le_card.mpr ⟨S, mem_neighborhood_iff.mpr ⟨neighborhood_subset B e hS, he'S⟩⟩
    have hle := hIcard e' he'I
    omega
  -- Pick a base group set `Btilde` for `e` restricted to `(Z_up, N_B(e))`
  obtain ⟨Btilde, hBt⟩ := isTauCollapsible_iff.mp (heSNC.collapsible_of_subset hBS)
  obtain ⟨hBtsub, hBtcard, hBtcov⟩ := isBaseGroupSet_iff.mp hBt
  -- Since `|N_B(e)| > τ ≥ |Btilde|`, pick `S' ∈ N_B(e) \ Btilde`
  have hsdiffNe : (neighborhood B e \ Btilde).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBtsub]
    omega
  obtain ⟨S', hS'sdiff⟩ := hsdiffNe
  obtain ⟨hS'Ne, hS'notBt⟩ := Finset.mem_sdiff.mp hS'sdiff
  have hS'B : S' ∈ B := neighborhood_subset B e hS'Ne
  have heS' : e ∈ S' := (mem_neighborhood_iff.mp hS'Ne).2
  -- Find the unique `e'' ∈ I` with `S' ∈ N_B(e'')`
  obtain ⟨e'', he''I, he''S'⟩ := hBcovI S' hS'B
  have hS'Ne'' : S' ∈ neighborhood B e'' := mem_neighborhood_iff.mpr ⟨hS'B, he''S'⟩
  -- Let `I'` be the set of `e' ∈ I` whose neighborhood intersects `Btilde`
  let I' : Finset α := I.filter fun e' => (Btilde ∩ neighborhood B e').Nonempty
  let I'rem : Finset α := I'.erase e''
  -- Every `e' ∈ insert e'' I'rem` belongs to `I` and is a neighbor of `e` in `B`
  have hsubI : insert e'' I'rem ⊆ I := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'rem
    · exact he''I
    · exact (Finset.mem_filter.mp (Finset.erase_subset e'' I' he'rem)).1
  have hsubNbr : ∀ e' ∈ insert e'' I'rem, AreNeighbors B e e' := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'rem
    · exact areNeighbors_iff.mpr ⟨S', hS'B, heS', he''S'⟩
    · have he'I' := Finset.erase_subset e'' I' he'rem
      obtain ⟨_, ⟨T, hT⟩⟩ := Finset.mem_filter.mp he'I'
      obtain ⟨hTBt, hTNe'⟩ := Finset.mem_inter.mp hT
      have hTNe := hBtsub hTBt
      exact areNeighbors_iff.mpr ⟨T, neighborhood_subset B e hTNe,
        (mem_neighborhood_iff.mp hTNe).2, (mem_neighborhood_iff.mp hTNe').2⟩
  have hI'remCard : I'rem.card ≤ τ - 1 := by
    have hnot : e'' ∉ I'rem := Finset.notMem_erase e'' I'
    have h1 : I'rem.card + 1 = (insert e'' I'rem).card := (Finset.card_insert_of_notMem hnot).symm
    have h2 : (insert e'' I'rem).card ≤ τ :=
      card_indep_neighbors_le_tau hBS hIZ hIndep heSNC hsubI hsubNbr
    omega
  -- Define coordinate-wise good event `E` on `∀ x : I, Option (neighborhood B x.1)`
  let E : ∀ x : I, Set (Option (neighborhood B x.1)) := fun x =>
    if hEq : x.1 = e'' then
      {d | d = some ⟨S', hEq ▸ hS'Ne''⟩}
    else if x.1 ∈ I'rem then
      {d | d = none}
    else
      Set.univ
  -- Show every drop vector `d` with `∀ x, d x ∈ E x` deletes `S'` in `pruneStep`
  have hgood : ∀ d : ∀ x : I, Option (neighborhood B x.1),
      (∀ x : I, d x ∈ E x) →
      (neighborhood (pruneStep Z_up B (dropUnion I B d)) e).card < (neighborhood B e).card := by
    intro d hd
    have hBtSubQ : Btilde ⊆ dropUnion I B d := by
      intro T hTBt
      have hTB : T ∈ B := neighborhood_subset B e (hBtsub hTBt)
      obtain ⟨x₀, hx₀I, hx₀T⟩ := hBcovI T hTB
      have hTNx₀ : T ∈ neighborhood B x₀ := mem_neighborhood_iff.mpr ⟨hTB, hx₀T⟩
      have hx₀I' : x₀ ∈ I' := Finset.mem_filter.mpr ⟨hx₀I, ⟨T, Finset.mem_inter.mpr ⟨hTBt, hTNx₀⟩⟩⟩
      refine Finset.mem_biUnion.mpr ⟨⟨x₀, hx₀I⟩, Finset.mem_univ _, ?_⟩
      have hdx₀ := hd ⟨x₀, hx₀I⟩
      by_cases hEq : x₀ = e''
      · dsimp only [E] at hdx₀
        simp only [hEq, ↓reduceDIte, Set.mem_ofPred_eq] at hdx₀
        rw [hdx₀, evalDrop_some, Finset.mem_erase]
        refine ⟨fun hTS' => hS'notBt (by rw [← show T = S' from hTS']; exact hTBt), hTNx₀⟩
      · have hx₀rem : x₀ ∈ I'rem := Finset.mem_erase.mpr ⟨hEq, hx₀I'⟩
        dsimp only [E] at hdx₀
        simp only [hEq, ↓reduceDIte, hx₀rem, ↓reduceIte, Set.mem_ofPred_eq] at hdx₀
        rw [hdx₀, evalDrop_none]
        exact hTNx₀
    have hS'notQ : S' ∉ dropUnion I B d := by
      intro hmem
      obtain ⟨x, _, hS'x⟩ := Finset.mem_biUnion.mp hmem
      by_cases hEq : x.1 = e''
      · have hdx := hd x
        dsimp only [E] at hdx
        simp only [hEq, ↓reduceDIte, Set.mem_ofPred_eq] at hdx
        rw [hdx, evalDrop_some] at hS'x
        exact (Finset.mem_erase.mp hS'x).1 rfl
      · have hS'Nx : S' ∈ neighborhood B x.1 := evalDrop_subset _ _ hS'x
        have hdisj := disjoint_neighborhood_of_isIndepSet hIndep x.2 he''I hEq
        exact Finset.disjoint_left.mp hdisj hS'Nx hS'Ne''
    have hS'covQ : S' ∩ Z_up ⊆ coverUnion (dropUnion I B d) := by
      intro u hu
      have huRN : u ∈ restrictedNeighborhood e Z_up B :=
        mem_restrictedNeighborhood_iff.mpr
          ⟨(Finset.mem_inter.mp hu).2, S', hS'B, heS', (Finset.mem_inter.mp hu).1⟩
      exact coverUnion_mono hBtSubQ (hBtcov huRN)
    have hS'notPrune : S' ∉ pruneStep Z_up B (dropUnion I B d) := by
      unfold pruneStep
      rw [Finset.mem_sdiff]
      intro ⟨_, hnotDel⟩
      exact hnotDel (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS'B, hS'notQ⟩, hS'covQ⟩)
    refine Finset.card_lt_card ⟨neighborhood_mono (pruneStep_subset Z_up B _) e, ?_⟩
    intro hsub
    exact hS'notPrune (neighborhood_subset _ e (hsub hS'Ne))
  -- Lower bound the product probability in `ℝ≥0∞`
  have hprod : (∏ x : I, (sampleDrop (neighborhood B x.1)).toOuterMeasure (E x)) ≤
      (deleteRoundPMF I Z_up B).toOuterMeasure
        {B' | (neighborhood B' e).card < (neighborhood B e).card} := by
    rw [← pi_toOuterMeasure_box_eq_prod]
    unfold deleteRoundPMF sampleAllDrops
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ fun d hd => hgood d hd
  have hcoord : ∀ x : I,
      (if x.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
       else if x.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹
       else 1) ≤ (sampleDrop (neighborhood B x.1)).toOuterMeasure (E x) := by
    intro x
    by_cases hEq : x.1 = e''
    · simp only [hEq, ↓reduceIte]
      have hEx : E x = {some ⟨S', hEq ▸ hS'Ne''⟩} := by
        dsimp only [E]
        simp only [hEq, ↓reduceDIte]
        rfl
      rw [hEx, PMF.toOuterMeasure_apply_singleton, sampleDrop_apply_some]
      refine ENNReal.inv_le_inv.mpr ?_
      gcongr
      exact_mod_cast hIcard x.1 x.2
    · simp only [hEq, ↓reduceIte]
      by_cases hrem : x.1 ∈ I'rem
      · simp only [hrem, ↓reduceIte]
        have hEx : E x = {none} := by
          dsimp only [E]
          simp only [hEq, ↓reduceDIte, hrem, ↓reduceIte]
          rfl
        rw [hEx, PMF.toOuterMeasure_apply_singleton]
        exact sampleDrop_apply_none _
      · simp only [hrem, ↓reduceIte]
        have hEx : E x = Set.univ := by
          dsimp only [E]
          simp only [hEq, ↓reduceDIte, hrem, ↓reduceIte]
        have huniv := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
          (sampleDrop (neighborhood B x.1)) Set.univ
        have hempty : (sampleDrop (neighborhood B x.1)).toOuterMeasure ∅ = 0 := by
          rw [PMF.toOuterMeasure_apply]
          simp
        rw [Set.compl_univ, hempty, add_zero] at huniv
        rw [hEx, huniv]
  have hlhs_eval : (∏ x : I,
      if x.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
      else if x.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹
      else 1) =
      ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ I'rem.card := by
    let e''Sub : I := ⟨e'', he''I⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e''Sub)]
    have hfirst : (if e''Sub.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
        else if e''Sub.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹ else 1) =
        ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ := by simp [e''Sub]
    rw [hfirst]
    congr 1
    have hrest : (∏ x ∈ Finset.univ.erase e''Sub,
        if x.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
        else if x.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹ else 1) =
        ∏ x ∈ (Finset.univ.erase e''Sub).filter (fun x : I => x.1 ∈ I'rem), (2 : ℝ≥0∞)⁻¹ := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e''Sub)
        (fun x : I => x.1 ∈ I'rem)]
      have h1 : ∀ x ∈ (Finset.univ.erase e''Sub).filter (fun x : I => x.1 ∈ I'rem),
          (if x.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
           else if x.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹ else 1) = (2 : ℝ≥0∞)⁻¹ := by
        intro x hx
        obtain ⟨hxEr, hxRem⟩ := Finset.mem_filter.mp hx
        have hne : x.1 ≠ e'' := fun h => (Finset.mem_erase.mp hxEr).1 (Subtype.ext h)
        simp [hne, hxRem]
      have h2 : ∀ x ∈ (Finset.univ.erase e''Sub).filter (fun x : I => x.1 ∉ I'rem),
          (if x.1 = e'' then ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹
           else if x.1 ∈ I'rem then (2 : ℝ≥0∞)⁻¹ else 1) = 1 := by
        intro x hx
        obtain ⟨hxEr, hxNot⟩ := Finset.mem_filter.mp hx
        have hne : x.1 ≠ e'' := fun h => (Finset.mem_erase.mp hxEr).1 (Subtype.ext h)
        simp [hne, hxNot]
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_const_one, mul_one]
    rw [hrest, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ?_)
    have hyI : y ∈ I := (Finset.mem_filter.mp (Finset.erase_subset e'' I' hy)).1
    have hyNe : y ≠ e'' := (Finset.mem_erase.mp hy).1
    exact ⟨⟨y, hyI⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h => hyNe (congrArg Subtype.val h), Finset.mem_univ _⟩, hy⟩, rfl⟩
  have hpow : ((2 : ℝ≥0∞) ^ τ * (τ : ℝ≥0∞))⁻¹ ≤
      ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ I'rem.card := by
    have hpow_le : ((2 : ℝ≥0∞)⁻¹) ^ (τ - 1) ≤ ((2 : ℝ≥0∞)⁻¹) ^ I'rem.card := by
      have h2le : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hI'remCard
      rw [hk, pow_add]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h2le)
    have hstep : ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (τ - 1) ≤
        ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ I'rem.card := by
      gcongr
    have hsplit : ((2 : ℝ≥0∞) ^ τ * (τ : ℝ≥0∞))⁻¹ =
        ((2 : ℝ≥0∞) * (τ : ℝ≥0∞))⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (τ - 1) := by
      have h1 : (2 : ℝ≥0∞) ^ τ * (τ : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (τ - 1) * ((2 : ℝ≥0∞) * (τ : ℝ≥0∞)) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hτpos]
      rw [h1, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top (by norm_num))), ENNReal.inv_pow, mul_comm]
    exact hsplit.le.trans hstep
  have henn : ((2 : ℝ≥0∞) ^ τ * (τ : ℝ≥0∞))⁻¹ ≤
      (deleteRoundPMF I Z_up B).toOuterMeasure
        {B' | (neighborhood B' e).card < (neighborhood B e).card} :=
    hpow.trans (hlhs_eval ▸ (Finset.prod_le_prod fun x _ => hcoord x).trans hprod)
  have hreal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
  refine le_trans (le_of_eq ?_) hreal
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, one_div]

/-- **Equation (`eq1205-1`, `main.tex:471-478`)**: Markov-block bound — after `M = 2 τ³ 2^τ`
rounds starting from `B` with `|N_B(e)| ≤ τ²`, the probability that `|N_{B'}(e)| > τ` is at
most `1 / 2`. -/
theorem deleteLoop_markov_block_le_half {S_all B₀ : Finset (Finset α)} {τ : ℕ} {Z_up I : Finset α}
    {e : α} (hBS : B₀ ⊆ S_all) (hIZ : I ⊆ Z_up)
    (hIndep : (neighborGraph B₀).IsIndepSet (I : Set α))
    (hBcovI : ∀ S ∈ B₀, ∃ e' ∈ I, e' ∈ S)
    (hIcard : ∀ e' ∈ I, (neighborhood B₀ e').card ≤ τ)
    (heSNC : IsTauSNCElement S_all τ Z_up e)
    (hstart : (neighborhood B₀ e).card ≤ τ ^ 2) :
    ((deleteLoopPMF I Z_up (2 * τ ^ 3 * 2 ^ τ) B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤ 1 / 2 := by
  by_cases hτ : τ ≤ 1
  · have hzero : (deleteLoopPMF I Z_up (2 * τ ^ 3 * 2 ^ τ) B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card} = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine (tsum_congr fun B' => ?_).trans tsum_zero
      by_cases hsupp : B' ∈ (deleteLoopPMF I Z_up (2 * τ ^ 3 * 2 ^ τ) B₀).support
      · have hsub := deleteLoopPMF_support_subset hsupp
        have hle : (neighborhood B' e).card ≤ τ := by
          have h1 := (Finset.card_le_card (neighborhood_mono hsub e)).trans hstart
          have h2 : τ ^ 2 ≤ τ := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl <;> norm_num
          exact h1.trans h2
        have hnot : B' ∉ {B' | τ < (neighborhood B' e).card} := not_lt.mpr hle
        simp [hnot]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hzero, ENNReal.toReal_zero]
    norm_num
  · push Not at hτ
    -- Define excess `D(B) = |N_B(e)| - τ` and telescope `E[D_0] - E[D_M] ≥ M * p * Pr(D_M > 0)`
    set p : ℝ := 1 / ((2 : ℝ) ^ τ * (τ : ℝ))
    have hpPos : 0 < p := by positivity
    let D : Finset (Finset α) → ℝ := fun B => (((neighborhood B e).card - τ : ℕ) : ℝ)
    -- Finite support over `B₀.powerset`
    let expD : ℕ → ℝ := fun t =>
      ∑ B ∈ B₀.powerset, ((deleteLoopPMF I Z_up t B₀) B).toReal * D B
    have hD_nonneg : ∀ B, 0 ≤ D B := fun _ => Nat.cast_nonneg _
    have hD_init : expD 0 ≤ (τ ^ 2 - τ : ℝ) := by
      dsimp only [expD]
      rw [Finset.sum_eq_single B₀]
      · simp only [deleteLoopPMF, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, D]
        have hle : (neighborhood B₀ e).card - τ ≤ τ ^ 2 - τ := Nat.sub_le_sub_right hstart τ
        have hτle : τ ≤ τ ^ 2 := by nlinarith
        have hcast : ((τ ^ 2 - τ : ℕ) : ℝ) = (τ : ℝ) ^ 2 - (τ : ℝ) := by
          rw [Nat.cast_sub hτle, Nat.cast_pow]
        exact (Nat.cast_le.mpr hle).trans hcast.le
      · intro B _ hne
        simp [deleteLoopPMF, PMF.pure_apply, hne]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot
    have hD_step : ∀ t : ℕ,
        p * ((deleteLoopPMF I Z_up t B₀).toOuterMeasure
          {B' | τ < (neighborhood B' e).card}).toReal ≤ expD t - expD (t + 1) := by
      intro t
      set μ := deleteLoopPMF I Z_up t B₀
      have hsuppSub : ∀ B, B ∈ μ.support → B ∈ B₀.powerset := fun B hB =>
        Finset.mem_powerset.mpr (deleteLoopPMF_support_subset hB)
      have hexpSucc : expD (t + 1) =
          ∑ B ∈ B₀.powerset, (μ B).toReal *
            ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B' := by
        dsimp only [expD]
        have hbind : ∀ B' ∈ B₀.powerset,
            ((deleteLoopPMF I Z_up (t + 1) B₀) B').toReal =
              ∑ B ∈ B₀.powerset, (μ B).toReal * ((deleteRoundPMF I Z_up B) B').toReal := by
          intro B' _
          change ((μ.bind (deleteRoundPMF I Z_up)) B').toReal = _
          rw [PMF.bind_apply, tsum_eq_sum (s := B₀.powerset) fun B hB => by
            have h0 : μ B = 0 := by
              by_contra hne
              exact hB (hsuppSub B (by rwa [PMF.mem_support_iff]))
            simp [h0]]
          rw [ENNReal.toReal_sum fun B _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)]
          refine Finset.sum_congr rfl fun B _ => ENNReal.toReal_mul
        calc ∑ B' ∈ B₀.powerset, ((deleteLoopPMF I Z_up (t + 1) B₀) B').toReal * D B'
            = ∑ B' ∈ B₀.powerset,
                (∑ B ∈ B₀.powerset, (μ B).toReal * ((deleteRoundPMF I Z_up B) B').toReal) * D B' :=
              Finset.sum_congr rfl fun B' hB' => by rw [hbind B' hB']
          _ = ∑ B' ∈ B₀.powerset, ∑ B ∈ B₀.powerset,
                (μ B).toReal * (((deleteRoundPMF I Z_up B) B').toReal * D B') := by
              refine Finset.sum_congr rfl fun B' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun B _ => by ring
          _ = ∑ B ∈ B₀.powerset, (μ B).toReal *
                ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum ..).symm
      have hprob_eq : (μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal =
          ∑ B ∈ B₀.powerset, if τ < (neighborhood B e).card then (μ B).toReal else 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          tsum_eq_sum (s := B₀.powerset) fun B hB => by
            have h0 : μ B = 0 := by
              by_contra hne
              exact hB (hsuppSub B (by rwa [PMF.mem_support_iff]))
            simp [h0]]
        rw [ENNReal.toReal_sum fun B _ => by
          by_cases h : B ∈ {B' | τ < (neighborhood B' e).card}
          · simp [h, PMF.apply_ne_top]
          · simp [h]]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases h : τ < (neighborhood B e).card
        · simp [h]
        · simp [h]
      rw [hexpSucc, ← Finset.sum_sub_distrib, hprob_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun B hB => ?_
      have hμ0 : 0 ≤ (μ B).toReal := ENNReal.toReal_nonneg
      by_cases hsupp : B ∈ μ.support
      · have hBB₀ : B ⊆ B₀ := deleteLoopPMF_support_subset hsupp
        have hsum1 : ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal = 1 := by
          have htot := (deleteRoundPMF I Z_up B).tsum_coe
          rw [tsum_eq_sum (s := B₀.powerset) fun B' hB' => by
            by_contra hne
            exact hB' (Finset.mem_powerset.mpr
              ((deleteRoundPMF_support_subset (by rwa [PMF.mem_support_iff])).trans hBB₀))] at htot
          have hreal := congrArg ENNReal.toReal htot
          rw [ENNReal.toReal_sum fun B' _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at hreal
          exact hreal
        have hdiff : (μ B).toReal * D B -
            (μ B).toReal * ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B' =
            (μ B).toReal *
              ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * (D B - D B') := by
          have h1 : D B = ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B := by
            rw [← Finset.sum_mul, hsum1, one_mul]
          calc (μ B).toReal * D B -
                (μ B).toReal * ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B'
              = (μ B).toReal *
                  (∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B -
                   ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * D B') := by
                conv_lhs => rw [h1]
                ring
            _ = (μ B).toReal *
                  ∑ B' ∈ B₀.powerset, ((deleteRoundPMF I Z_up B) B').toReal * (D B - D B') := by
                rw [← Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun B' _ => by ring
        rw [hdiff]
        by_cases hgt : τ < (neighborhood B e).card
        · simp only [hgt, ↓reduceIte]
          rw [mul_comm p (μ B).toReal]
          refine mul_le_mul_of_nonneg_left ?_ hμ0
          have hdec := deleteRound_decrease_prob_ge (hBB₀.trans hBS) hIZ
            (isIndepSet_neighborGraph_anti hBB₀ hIndep)
            (fun S hS => hBcovI S (hBB₀ hS))
            (fun e' he' => (Finset.card_le_card (neighborhood_mono hBB₀ e')).trans (hIcard e' he'))
            heSNC hgt
          refine hdec.trans ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            tsum_eq_sum (s := B₀.powerset) fun B' hB' => by
              have h0 : deleteRoundPMF I Z_up B B' = 0 := by
                by_contra hne
                exact hB' (Finset.mem_powerset.mpr
                  ((deleteRoundPMF_support_subset
                    (by rwa [PMF.mem_support_iff])).trans hBB₀))
              simp [h0]]
          rw [ENNReal.toReal_sum fun B' _ => by
            by_cases h : B' ∈ {B' | (neighborhood B' e).card < (neighborhood B e).card}
            · simp [h, PMF.apply_ne_top]
            · simp [h]]
          refine Finset.sum_le_sum fun B' _ => ?_
          by_cases hsupp' : B' ∈ (deleteRoundPMF I Z_up B).support
          · have hB'B := deleteRoundPMF_support_subset hsupp'
            have hcardLe : (neighborhood B' e).card ≤ (neighborhood B e).card :=
              Finset.card_le_card (neighborhood_mono hB'B e)
            have hDnonneg : 0 ≤ D B - D B' := by
              dsimp only [D]
              have hle : (neighborhood B' e).card - τ ≤ (neighborhood B e).card - τ :=
                Nat.sub_le_sub_right hcardLe τ
              linarith [show (((neighborhood B' e).card - τ : ℕ) : ℝ) ≤
                (((neighborhood B e).card - τ : ℕ) : ℝ) by exact_mod_cast hle]
            by_cases hlt : (neighborhood B' e).card < (neighborhood B e).card
            · have hm : B' ∈ {B' | (neighborhood B' e).card < (neighborhood B e).card} := hlt
              rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
              have hDge1 : 1 ≤ D B - D B' := by
                dsimp only [D]
                have h1 : (neighborhood B' e).card - τ + 1 ≤ (neighborhood B e).card - τ := by
                  omega
                have h1r : (((neighborhood B' e).card - τ : ℕ) : ℝ) + 1 ≤
                    (((neighborhood B e).card - τ : ℕ) : ℝ) := by exact_mod_cast h1
                linarith
              nlinarith [ENNReal.toReal_nonneg (a := deleteRoundPMF I Z_up B B')]
            · have hm : B' ∉ {B' | (neighborhood B' e).card < (neighborhood B e).card} := hlt
              rw [Set.indicator_of_notMem hm, mul_zero, ENNReal.toReal_zero]
              exact mul_nonneg ENNReal.toReal_nonneg hDnonneg
          · rw [PMF.mem_support_iff, not_not] at hsupp'
            simp [hsupp']
        · simp only [hgt, ↓reduceIte, mul_zero]
          refine mul_nonneg hμ0 (Finset.sum_nonneg fun B' _ => ?_)
          by_cases hsupp' : B' ∈ (deleteRoundPMF I Z_up B).support
          · have hB'B := deleteRoundPMF_support_subset hsupp'
            have hcardLe : (neighborhood B' e).card ≤ (neighborhood B e).card :=
              Finset.card_le_card (neighborhood_mono hB'B e)
            refine mul_nonneg ENNReal.toReal_nonneg ?_
            dsimp only [D]
            have hle : (neighborhood B' e).card - τ ≤ (neighborhood B e).card - τ :=
              Nat.sub_le_sub_right hcardLe τ
            linarith [show (((neighborhood B' e).card - τ : ℕ) : ℝ) ≤
              (((neighborhood B e).card - τ : ℕ) : ℝ) by exact_mod_cast hle]
          · rw [PMF.mem_support_iff, not_not] at hsupp'
            simp [hsupp']
      · rw [PMF.mem_support_iff, not_not] at hsupp
        have hμ0' : deleteLoopPMF I Z_up t B₀ B = 0 := hsupp
        simp [hsupp, hμ0']
    -- Monotonicity of failure probability in `t`: `Pr(D_M > 0) ≤ Pr(D_t > 0)` for `t ≤ M`
    have hprob_anti : ∀ t : ℕ,
        ((deleteLoopPMF I Z_up (t + 1) B₀).toOuterMeasure
          {B' | τ < (neighborhood B' e).card}).toReal ≤
        ((deleteLoopPMF I Z_up t B₀).toOuterMeasure
          {B' | τ < (neighborhood B' e).card}).toReal := by
      intro t
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      change ((deleteLoopPMF I Z_up t B₀).bind (deleteRoundPMF I Z_up)).toOuterMeasure _ ≤ _
      have hstep0 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        (deleteLoopPMF I Z_up t B₀) (deleteRoundPMF I Z_up)
        {B | (neighborhood B e).card ≤ τ}
        {B' | τ < (neighborhood B' e).card}
        (error := 0)
        (fun B _ hBle => by
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine ((tsum_congr fun B' => ?_).trans tsum_zero).le
          by_cases hsupp : B' ∈ (deleteRoundPMF I Z_up B).support
          · have hsub := deleteRoundPMF_support_subset hsupp
            have hle : (neighborhood B' e).card ≤ τ :=
              (Finset.card_le_card (neighborhood_mono hsub e)).trans hBle
            have hnot : B' ∉ {B' | τ < (neighborhood B' e).card} := not_lt.mpr hle
            simp [hnot]
          · rw [PMF.mem_support_iff, not_not] at hsupp
            simp [hsupp])
      have hcompl : {B : Finset (Finset α) | (neighborhood B e).card ≤ τ}ᶜ =
          {B' | τ < (neighborhood B' e).card} := by
        ext B
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      simpa [hcompl] using hstep0
    have hprob_le : ∀ {t M : ℕ}, t ≤ M →
        ((deleteLoopPMF I Z_up M B₀).toOuterMeasure
          {B' | τ < (neighborhood B' e).card}).toReal ≤
        ((deleteLoopPMF I Z_up t B₀).toOuterMeasure
          {B' | τ < (neighborhood B' e).card}).toReal := by
      intro t M hle
      induction hle with
      | refl => exact le_rfl
      | step _ ih => exact (hprob_anti _).trans ih
    set M := 2 * τ ^ 3 * 2 ^ τ
    have htele : (M : ℝ) * p * ((deleteLoopPMF I Z_up M B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤ expD 0 - expD M := by
      have hsum : ∑ t ∈ Finset.range M,
          p * ((deleteLoopPMF I Z_up M B₀).toOuterMeasure
            {B' | τ < (neighborhood B' e).card}).toReal ≤
          ∑ t ∈ Finset.range M, (expD t - expD (t + 1)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hlt : t ≤ M := (Finset.mem_range.mp ht).le
        exact (mul_le_mul_of_nonneg_left (hprob_le hlt) hpPos.le).trans (hD_step t)
      have hrhs : ∑ t ∈ Finset.range M, (expD t - expD (t + 1)) = expD 0 - expD M := by
        clear hsum
        induction M with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrhs] at hsum
      linarith
    have hexpM_nonneg : 0 ≤ expD M :=
      Finset.sum_nonneg fun B _ => mul_nonneg ENNReal.toReal_nonneg (hD_nonneg B)
    have hMp : (M : ℝ) * p = 2 * (τ : ℝ) ^ 2 := by
      dsimp only [M, p]
      have hτne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2ne : (2 : ℝ) ^ τ ≠ 0 := by positivity
      push_cast
      field_simp
    have hfinal : 2 * (τ : ℝ) ^ 2 * ((deleteLoopPMF I Z_up M B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤ (τ : ℝ) ^ 2 := by
      have hτnonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
      rw [hMp] at htele
      linarith [htele, hD_init, hexpM_nonneg]
    have hτ2pos : (0 : ℝ) < (τ : ℝ) ^ 2 := by positivity
    nlinarith

/-- Lower-tail binomial Chernoff bound via `CslibFrontier.Probability.Chernoff` and
`CslibFrontier.Probability.PoissonBinomial`. -/
private theorem binomial_real_Iio_le_exp (R r : ℕ) (p : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hr : (r : ℝ) ≤ (1 - δ) * ((R : ℝ) * (p : ℝ))) :
    (ProbabilityTheory.binomial R p).real (Set.Iio r) ≤
      Real.exp (-(δ ^ 2 * ((R : ℝ) * (p : ℝ)) / 2)) := by
  rw [← Cslib.Probability.PMF.toMeasure_poissonBinomial_replicate R p,
    MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Iio,
    Cslib.Probability.PMF.poissonBinomial_eq_map_pi,
    PMF.toOuterMeasure_map_apply]
  let qs : Fin (List.replicate R p).length → PMF Bool :=
    fun i => Cslib.Probability.PMF.coin (List.replicate R p)[i]
  let score : Fin (List.replicate R p).length → Bool → ℝ :=
    fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (qs i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : (R : ℝ) * (p : ℝ) ≤ ∑ i, ∑ b : Bool, (qs i b).toReal * score i b := by
    have hterm : ∀ i : Fin (List.replicate R p).length,
        ∑ b : Bool, (qs i b).toReal * score i b = (p : ℝ) := by
      intro i
      rw [Fintype.sum_bool]
      simp only [qs, score, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      rw [Cslib.Probability.PMF.coin_apply]
      simp [ENNReal.toReal_ofReal p.2.1]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_replicate,
      nsmul_eq_mul, le_refl]
  have hcher := Cslib.Probability.PMF.pi_sum_le_one_sub_mul qs score hscore hmean hδ
  refine le_trans ?_ hcher
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ ?_)
  intro f hf
  simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq] at hf ⊢
  have hcast : ∑ i : Fin (List.replicate R p).length, score i (f i) =
      ((∑ i : Fin (List.replicate R p).length, if f i then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases f i <;> simp [score]
  rw [hcast]
  have hlt : ((∑ i : Fin (List.replicate R p).length, if f i then (1 : ℕ) else 0 : ℕ) : ℝ) <
      (r : ℝ) := by exact_mod_cast hf
  linarith

/-- Bridge from `deleteLoopPMF I Z_up R B₀` to `Cslib.Probability.PMF.seqProcess` for
stochastic domination. -/
private noncomputable def deleteSeqStep (I Z_up : Finset α) (B₀ : Finset (Finset α)) :
    ∀ t : ℕ, (Fin t → Finset (Finset α)) → PMF (Finset (Finset α))
  | 0, _ => deleteRoundPMF I Z_up B₀
  | t + 1, h => deleteRoundPMF I Z_up (h (Fin.last t))

private theorem seqProcess_deleteSeqStep_last (I Z_up : Finset α) (B₀ : Finset (Finset α)) :
    ∀ r : ℕ,
      (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (r + 1)).map
        (fun h => h (Fin.last r)) = deleteLoopPMF I Z_up (r + 1) B₀ := by
  intro r
  induction r with
  | zero =>
    change ((PMF.pure Fin.elim0).bind fun h =>
        (deleteSeqStep I Z_up B₀ 0 h).map
          (Fin.snoc (α := fun _ => Finset (Finset α)) h)).map
        (fun h => h (Fin.last 0)) = _
    simp only [PMF.pure_bind, PMF.map_comp, deleteSeqStep, deleteLoopPMF]
    have hfun : ((fun h : Fin 1 → Finset (Finset α) => h (Fin.last 0)) ∘
        Fin.snoc (α := fun _ => Finset (Finset α)) Fin.elim0) = id := by
      funext x
      exact Fin.snoc_last (α := fun _ => Finset (Finset α)) x Fin.elim0
    rw [hfun, PMF.map_id]
  | succ r ih =>
    have hstep : Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (r + 2) =
        (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (r + 1)).bind fun h =>
          (deleteSeqStep I Z_up B₀ (r + 1) h).map
            (Fin.snoc (α := fun _ => Finset (Finset α)) h) := rfl
    rw [hstep, PMF.map_bind]
    have hinner : (fun h : Fin (r + 1) → Finset (Finset α) =>
        ((deleteSeqStep I Z_up B₀ (r + 1) h).map
          (Fin.snoc (α := fun _ => Finset (Finset α)) h)).map
        (fun h' => h' (Fin.last (r + 1)))) =
        fun h => deleteRoundPMF I Z_up (h (Fin.last r)) := by
      funext h
      rw [PMF.map_comp]
      have hfun : ((fun h' : Fin (r + 2) → Finset (Finset α) => h' (Fin.last (r + 1))) ∘
          Fin.snoc (α := fun _ => Finset (Finset α)) h) = id := by
        funext x
        exact Fin.snoc_last (α := fun _ => Finset (Finset α)) x h
      rw [hfun, PMF.map_id, deleteSeqStep]
    rw [hinner]
    change (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (r + 1)).bind
        (fun h => deleteRoundPMF I Z_up (h (Fin.last r))) =
        (deleteLoopPMF I Z_up (r + 1) B₀).bind (deleteRoundPMF I Z_up)
    rw [← ih, PMF.bind_map]
    rfl

private theorem seqProcess_deleteSeqStep_support {I Z_up : Finset α} {B₀ : Finset (Finset α)} :
    ∀ {r : ℕ} {h : Fin r → Finset (Finset α)},
      h ∈ (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) r).support →
      (∀ i : Fin r, h i ⊆ B₀) ∧
      ∀ (i : ℕ) (hi : i + 1 < r), h ⟨i + 1, hi⟩ ⊆ h ⟨i, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro h _
    exact ⟨fun i => Fin.elim0 i, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro h hh
    change h ∈ ((Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) r).bind fun hprev =>
      (deleteSeqStep I Z_up B₀ r hprev).map
        (Fin.snoc (α := fun _ => Finset (Finset α)) hprev)).support at hh
    rw [PMF.mem_support_bind_iff] at hh
    obtain ⟨hprev, hhprev, hmap⟩ := hh
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨Bnew, hBnew, rfl⟩ := hmap
    obtain ⟨hprevSub, hprevAnti⟩ := ih hhprev
    have hnewSub : Bnew ⊆ B₀ := by
      cases r with
      | zero => exact deleteRoundPMF_support_subset hBnew
      | succ r' => exact (deleteRoundPMF_support_subset hBnew).trans (hprevSub (Fin.last r'))
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hnewSub
      · simpa using hprevSub j
    · by_cases hlt : i + 1 < r
      · have h1 : Fin.snoc (α := fun _ => Finset (Finset α)) hprev Bnew ⟨i + 1, hi⟩ =
            hprev ⟨i + 1, hlt⟩ :=
          Fin.snoc_castSucc (α := fun _ => Finset (Finset α)) Bnew hprev ⟨i + 1, hlt⟩
        have h2 : Fin.snoc (α := fun _ => Finset (Finset α)) hprev Bnew ⟨i, by omega⟩ =
            hprev ⟨i, by omega⟩ :=
          Fin.snoc_castSucc (α := fun _ => Finset (Finset α)) Bnew hprev ⟨i, by omega⟩
        rw [h1, h2]
        exact hprevAnti i hlt
      · have heq : i + 1 = r := by omega
        cases r with
        | zero => omega
        | succ r' =>
          have hiEq : r' = i := by omega
          subst hiEq
          have h1 : Fin.snoc (α := fun _ => Finset (Finset α)) hprev Bnew ⟨r' + 1, hi⟩ = Bnew :=
            Fin.snoc_last (α := fun _ => Finset (Finset α)) Bnew hprev
          have h2 : Fin.snoc (α := fun _ => Finset (Finset α)) hprev Bnew ⟨r', by omega⟩ =
              hprev (Fin.last r') :=
            Fin.snoc_castSucc (α := fun _ => Finset (Finset α)) Bnew hprev (Fin.last r')
          rw [h1, h2]
          exact deleteRoundPMF_support_subset hBnew

/-- **High-probability tail bound (`main.tex:482`)**: after `R ≥ 4 τ³ 2^τ log₂ n` rounds (`n ≥ 2`),
the probability that `|N_{B'}(e)| > τ` is at most `1 / (2 * n²)` (and hence at most `1 / n²`). -/
theorem deleteLoop_tail_le_half_inv_sq {S_all B₀ : Finset (Finset α)} {τ n R : ℕ}
    {Z_up I : Finset α} {e : α} (hBS : B₀ ⊆ S_all) (hIZ : I ⊆ Z_up)
    (hIndep : (neighborGraph B₀).IsIndepSet (I : Set α))
    (hBcovI : ∀ S ∈ B₀, ∃ e' ∈ I, e' ∈ S)
    (hIcard : ∀ e' ∈ I, (neighborhood B₀ e').card ≤ τ)
    (heSNC : IsTauSNCElement S_all τ Z_up e)
    (hstart : (neighborhood B₀ e).card ≤ τ ^ 2)
    (hn : 2 ≤ n)
    (hR : 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n ≤ (R : ℝ)) :
    ((deleteLoopPMF I Z_up R B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤ 1 / (2 * (n : ℝ) ^ 2) := by
  classical
  by_cases hτ : τ ≤ 1
  · have hzero : (deleteLoopPMF I Z_up R B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card} = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine (tsum_congr fun B' => ?_).trans tsum_zero
      by_cases hsupp : B' ∈ (deleteLoopPMF I Z_up R B₀).support
      · have hsub := deleteLoopPMF_support_subset hsupp
        have hle : (neighborhood B' e).card ≤ τ := by
          have h1 := (Finset.card_le_card (neighborhood_mono hsub e)).trans hstart
          have h2 : τ ^ 2 ≤ τ := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ with rfl | rfl <;> norm_num
          exact h1.trans h2
        have hnot : B' ∉ {B' | τ < (neighborhood B' e).card} := not_lt.mpr hle
        simp [hnot]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hzero, ENNReal.toReal_zero]
    positivity
  · push Not at hτ
    have hlog2Ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
      exact_mod_cast hn
    have hRpos : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by
        have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (by omega : 1 ≤ τ)
        have hτ3 : (1 : ℝ) ≤ (τ : ℝ) ^ 3 := one_le_pow₀ hτ1
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ τ := one_le_pow₀ (by norm_num)
        have hprod : (1 : ℝ) ≤ 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n := by
          calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
            _ ≤ 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n := by
              gcongr
              norm_num
        linarith
      exact_mod_cast h1
    obtain ⟨R', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
    let pVal : ℝ := 1 / ((2 : ℝ) ^ τ * (τ : ℝ))
    have hpMem : pVal ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp only [pVal]
      rw [div_le_one (by positivity)]
      have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ τ := one_le_pow₀ (by norm_num)
      nlinarith
    let p : Set.Icc (0 : ℝ) 1 := ⟨pVal, hpMem⟩
    -- Adaptive progress event: either already `≤ τ` or strict drop from current state
    let curState : ∀ t : ℕ, (Fin t → Finset (Finset α)) → Finset (Finset α)
      | 0, _ => B₀
      | t + 1, h => h (Fin.last t)
    let E : ∀ t : ℕ, (Fin t → Finset (Finset α)) → Set (Finset (Finset α)) := fun t h =>
      {B' | (neighborhood B' e).card ≤ τ ∨
        (neighborhood B' e).card < (neighborhood (curState t h) e).card}
    -- Verify conditional progress probability `≥ p` on support
    have hpCond : ∀ t, t < R' + 1 → ∀ h : Fin t → Finset (Finset α),
        h ∈ (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) t).support →
        Cslib.Probability.PMF.seqCount E t h < τ ^ 2 - τ →
        (p : ℝ) ≤ ((deleteSeqStep I Z_up B₀ t h).toOuterMeasure (E t h)).toReal := by
      intro t _ h hh _
      have hcurSub : curState t h ⊆ B₀ := by
        cases t with
        | zero => exact Finset.Subset.rfl
        | succ t' => exact (seqProcess_deleteSeqStep_support hh).1 (Fin.last t')
      have hstepEq : deleteSeqStep I Z_up B₀ t h = deleteRoundPMF I Z_up (curState t h) := by
        cases t <;> rfl
      rw [hstepEq]
      by_cases hgt : τ < (neighborhood (curState t h) e).card
      · have hdec := deleteRound_decrease_prob_ge (hcurSub.trans hBS) hIZ
          (isIndepSet_neighborGraph_anti hcurSub hIndep)
          (fun S hS => hBcovI S (hcurSub hS))
          (fun e' he' => (Finset.card_le_card (neighborhood_mono hcurSub e')).trans
            (hIcard e' he'))
          heSNC hgt
        refine hdec.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ ?_))
        intro B' hlt
        exact Or.inr hlt
      · push Not at hgt
        have hfull : (deleteRoundPMF I Z_up (curState t h)).toOuterMeasure (E t h) = 1 := by
          have hcompl : (deleteRoundPMF I Z_up (curState t h)).toOuterMeasure (E t h)ᶜ = 0 := by
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine (tsum_congr fun B' => ?_).trans tsum_zero
            by_cases hsupp' : B' ∈ (deleteRoundPMF I Z_up (curState t h)).support
            · have hle : (neighborhood B' e).card ≤ τ :=
                (Finset.card_le_card (neighborhood_mono
                  (deleteRoundPMF_support_subset hsupp') e)).trans hgt
              have hmem : B' ∈ E t h := Or.inl hle
              simp [hmem]
            · rw [PMF.mem_support_iff, not_not] at hsupp'
              simp [hsupp']
          have hadd := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
            (deleteRoundPMF I Z_up (curState t h)) (E t h)
          rw [hcompl, add_zero] at hadd
          exact hadd
        rw [hfull, ENNReal.toReal_one]
        exact p.2.2
    -- Show `|N_{h(last)}(e)| > τ` on support forces `seqCount E (R' + 1) h < τ² - τ`
    have hdom_event : ∀ h : Fin (R' + 1) → Finset (Finset α),
        h ∈ (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (R' + 1)).support →
        τ < (neighborhood (h (Fin.last R')) e).card →
        Cslib.Probability.PMF.seqCount E (R' + 1) h < τ ^ 2 - τ := by
      intro h hh hgtEnd
      obtain ⟨hsubAll, hanti⟩ := seqProcess_deleteSeqStep_support hh
      have hcardDrop : ∀ k : ℕ, (hk : k ≤ R' + 1) →
          (neighborhood (curState k (fun i : Fin k => h ⟨i.1, by omega⟩)) e).card +
            Cslib.Probability.PMF.seqCount E k (fun i : Fin k => h ⟨i.1, by omega⟩) ≤
            (neighborhood B₀ e).card := by
        intro k hk
        induction k with
        | zero => simp [curState]
        | succ k ih =>
          have hprev := ih (by omega)
          let pref : Fin (k + 1) → Finset (Finset α) := fun i => h ⟨i.1, by omega⟩
          have hsnoc : pref = Fin.snoc (α := fun _ => Finset (Finset α))
              (fun i : Fin k => h ⟨i.1, by omega⟩) (h ⟨k, hk⟩) := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [pref]
            · simp [pref]
          have hsc : Cslib.Probability.PMF.seqCount E (k + 1) pref =
              Cslib.Probability.PMF.seqCount E k (fun i : Fin k => h ⟨i.1, by omega⟩) +
                if h ⟨k, hk⟩ ∈ E k (fun i : Fin k => h ⟨i.1, by omega⟩) then 1 else 0 := by
            rw [hsnoc, Cslib.Probability.PMF.seqCount_snoc]
            by_cases hmem : h ⟨k, hk⟩ ∈ E k (fun i : Fin k => h ⟨i.1, by omega⟩) <;> simp [hmem]
          have hcurSub : h ⟨k, hk⟩ ⊆ curState k (fun i : Fin k => h ⟨i.1, by omega⟩) := by
            cases k with
            | zero => exact hsubAll ⟨0, hk⟩
            | succ k' => exact hanti k' hk
          have hcurCardLe : (neighborhood (h ⟨k, hk⟩) e).card ≤
              (neighborhood (curState k (fun i : Fin k => h ⟨i.1, by omega⟩)) e).card :=
            Finset.card_le_card (neighborhood_mono hcurSub e)
          have hcurGtTau : τ < (neighborhood (h ⟨k, hk⟩) e).card := by
            have hleEnd : h (Fin.last R') ⊆ h ⟨k, hk⟩ := by
              have hstepAnti : ∀ d : ℕ, (hd : k + d < R' + 1) →
                  h ⟨k + d, hd⟩ ⊆ h ⟨k, hk⟩ := by
                intro d
                induction d with
                | zero => intro _; exact Finset.Subset.rfl
                | succ d ihd =>
                  intro hd
                  exact (hanti (k + d) hd).trans (ihd (by omega))
              have hidxEq : (Fin.last R' : Fin (R' + 1)) = ⟨k + (R' - k), by omega⟩ := by
                ext
                dsimp only [Fin.val_last]
                omega
              rw [hidxEq]
              exact hstepAnti (R' - k) (by omega)
            exact lt_of_lt_of_le hgtEnd (Finset.card_le_card (neighborhood_mono hleEnd e))
          change (neighborhood (h ⟨k, hk⟩) e).card +
            Cslib.Probability.PMF.seqCount E (k + 1) pref ≤ _
          rw [hsc]
          split_ifs with hhit
          · rcases hhit with hleTau | hltPrev
            · omega
            · omega
          · omega
      have hfull := hcardDrop (R' + 1) le_rfl
      have hfunEq : (fun i : Fin (R' + 1) => h ⟨i.1, i.2⟩) = h := by
        funext i
        rfl
      rw [hfunEq] at hfull
      change (neighborhood (h (Fin.last R')) e).card +
        Cslib.Probability.PMF.seqCount E (R' + 1) h ≤ (neighborhood B₀ e).card at hfull
      omega
    -- Apply adaptive stochastic domination (`seqCount_active_toReal_Iio_le_of_support`)
    have hdom := Cslib.Probability.PMF.seqCount_active_toReal_Iio_le_of_support
      (deleteSeqStep I Z_up B₀) E (R' + 1) (τ ^ 2 - τ) p hpCond
    have hbridge : ((deleteLoopPMF I Z_up (R' + 1) B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤
        (((Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (R' + 1)).map
          (Cslib.Probability.PMF.seqCount E (R' + 1))).toOuterMeasure
            (Set.Iio (τ ^ 2 - τ))).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      rw [← seqProcess_deleteSeqStep_last I Z_up B₀ R',
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun h => ?_
      by_cases hh :
          h ∈ (Cslib.Probability.PMF.seqProcess (deleteSeqStep I Z_up B₀) (R' + 1)).support
      · by_cases hgt : τ < (neighborhood (h (Fin.last R')) e).card
        · have hm2 : Cslib.Probability.PMF.seqCount E (R' + 1) h < τ ^ 2 - τ :=
            hdom_event h hh hgt
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, hgt,
            hm2, ↓reduceIte, Pi.one_apply, mul_one, le_rfl]
        · simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hgt, ↓reduceIte,
            mul_zero, zero_le]
      · rw [PMF.mem_support_iff, not_not] at hh
        simp [hh]
    -- Apply lower-tail Chernoff bound with `δ = 3 / 4`
    have hμ : 4 * (τ : ℝ) ^ 2 * Real.logb 2 n ≤ ((R' + 1 : ℕ) : ℝ) * (p : ℝ) := by
      change _ ≤ ((R' + 1 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ τ * (τ : ℝ)))
      have hpos : (0 : ℝ) < (2 : ℝ) ^ τ * (τ : ℝ) := by positivity
      rw [mul_one_div, le_div_iff₀ hpos]
      have hmul : 4 * (τ : ℝ) ^ 2 * Real.logb 2 n * ((2 : ℝ) ^ τ * (τ : ℝ)) =
          4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n := by ring
      rw [hmul]
      exact hR
    have hrLe : ((τ ^ 2 - τ : ℕ) : ℝ) ≤
        (1 - (3 / 4 : ℝ)) * (((R' + 1 : ℕ) : ℝ) * (p : ℝ)) := by
      have hsub : ((τ ^ 2 - τ : ℕ) : ℝ) ≤ (τ : ℝ) ^ 2 := by
        exact_mod_cast Nat.sub_le (τ ^ 2) τ
      have h4 : 4 * (τ : ℝ) ^ 2 ≤ ((R' + 1 : ℕ) : ℝ) * (p : ℝ) := by
        have hτ2nn : (0 : ℝ) ≤ 4 * (τ : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    have hcher := binomial_real_Iio_le_exp (R' + 1) (τ ^ 2 - τ) p (δ := 3 / 4) (by norm_num) hrLe
    refine (hbridge.trans (hdom.trans hcher)).trans ?_
    -- Show `exp(-(9/32) * μ) ≤ exp(-3 * log n) = 1 / n³ ≤ 1 / (2 n²)`
    have hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2Lt1 : Real.log 2 < 1 := by
      have h := Real.log_two_lt_d9
      linarith
    have hlognPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogLe : Real.log (n : ℝ) ≤ Real.logb 2 n := by
      rw [Real.logb, le_div_iff₀ hlog2Pos]
      nlinarith
    have hτ2ge4 : (4 : ℝ) ≤ (τ : ℝ) ^ 2 := by
      have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      nlinarith
    have hexpArg : -(3 / 4 : ℝ) ^ 2 * (((R' + 1 : ℕ) : ℝ) * (p : ℝ)) / 2 ≤
        -3 * Real.log (n : ℝ) := by
      have h1 : 4 * (τ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ ((R' + 1 : ℕ) : ℝ) * (p : ℝ) := by
        nlinarith [hμ, hlogLe]
      nlinarith
    have hexpStep : Real.exp (-((3 / 4 : ℝ) ^ 2 * (((R' + 1 : ℕ) : ℝ) * (p : ℝ)) / 2)) ≤
        Real.exp (-3 * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith [hexpArg]
    refine hexpStep.trans ?_
    have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpowEq : Real.exp (-3 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 3 := by
      rw [neg_mul, Real.exp_neg, show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ)
        by norm_num, ← Real.log_pow, Real.exp_log (by positivity), one_div]
    rw [hpowEq]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith [sq_nonneg (n : ℝ)]

/-- Convenience corollary matching `main.tex:482`: after `deleteRounds τ n` rounds (`n ≥ 1`),
`Pr(|N_{B'}(e)| > τ) ≤ 1 / n²` (and `≤ 1 / (2 n²)` for `n ≥ 2`). -/
theorem deleteLoop_tail_le_inv_sq {S_all B₀ : Finset (Finset α)} {τ n : ℕ}
    {Z_up I : Finset α} {e : α} (hBS : B₀ ⊆ S_all) (hIZ : I ⊆ Z_up)
    (hIndep : (neighborGraph B₀).IsIndepSet (I : Set α))
    (hBcovI : ∀ S ∈ B₀, ∃ e' ∈ I, e' ∈ S)
    (hIcard : ∀ e' ∈ I, (neighborhood B₀ e').card ≤ τ)
    (heSNC : IsTauSNCElement S_all τ Z_up e)
    (hstart : (neighborhood B₀ e).card ≤ τ ^ 2)
    (hn : 1 ≤ n)
    (hsingle : n = 1 → (neighborhood B₀ e).card ≤ τ) :
    ((deleteLoopPMF I Z_up (deleteRounds τ n) B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card}).toReal ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn1 : n = 1
  · have hle0 := hsingle hn1
    have hzero : (deleteLoopPMF I Z_up (deleteRounds τ n) B₀).toOuterMeasure
        {B' | τ < (neighborhood B' e).card} = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine (tsum_congr fun B' => ?_).trans tsum_zero
      by_cases hsupp : B' ∈ (deleteLoopPMF I Z_up (deleteRounds τ n) B₀).support
      · have hle : (neighborhood B' e).card ≤ τ :=
          (Finset.card_le_card
            (neighborhood_mono (deleteLoopPMF_support_subset hsupp) e)).trans hle0
        have hnot : B' ∉ {B' | τ < (neighborhood B' e).card} := not_lt.mpr hle
        simp [hnot]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hzero, ENNReal.toReal_zero]
    positivity
  · have hn2 : 2 ≤ n := by omega
    have hR : 4 * (τ : ℝ) ^ 3 * (2 : ℝ) ^ τ * Real.logb 2 n ≤ (deleteRounds τ n : ℝ) := by
      unfold deleteRounds
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hhalf := deleteLoop_tail_le_half_inv_sq hBS hIZ hIndep hBcovI hIcard heSNC hstart hn2 hR
    refine hhalf.trans ?_
    have hnPos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_left zero_le_one hnPos (by linarith)

end Claim2Probability

end Papers.arxiv_2202_03872
