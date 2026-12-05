module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_10968.Defs

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Partition Lemma for Cooperative List Colorings and Star Forest Upper Bound

Formalization of the probabilistic partition lemma and its direct star forest upper bound from
Peter Bradshaw, *Cooperative colorings of forests* (`arXiv:2204.10968`, *The Electronic Journal of
Combinatorics*, 2023, `CC.tex`, Section 3).

The Lovász Local Lemma (`\label{lem:LLL}`, Lemma 3.1) is imported directly from
`PaperLib.Probability.Combinatorics.LovaszLocalLemma`
(`ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma`).

## Main declarations

- **Bounded bipartitions**: `Papers.«arxiv-2204.10968».HasBoundedBipartition`,
  `Papers.«arxiv-2204.10968».hasBoundedBipartition_def`,
  `Papers.«arxiv-2204.10968».hasBoundedBipartition_iff`,
  `Papers.«arxiv-2204.10968».HasBoundedBipartition.mono_t`,
  `Papers.«arxiv-2204.10968».hasBoundedBipartition_starForestClass`.
- **Finite-step LLL partition bound**:
  `Papers.«arxiv-2204.10968».coopListColoringNum_le_of_hasBoundedBipartition_lll`.
- **Asymptotic partition lemma (Lemma 3.2)**:
  `Papers.«arxiv-2204.10968».coopListColoringNum_partition_lemma`.
- **Star forest upper bounds**:
  `Papers.«arxiv-2204.10968».coopListColoringNum_starForestClass_upper_bound`,
  `Papers.«arxiv-2204.10968».coopColoringNum_starForestClass_upper_bound`.

## Source correspondence

- `CC.tex` Section 3 (lines 150–228):
  - Lemma 3.1 (`\label{lem:LLL}`): `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos` and
    `ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma` in
    `PaperLib.Probability.Combinatorics.LovaszLocalLemma`.
  - Lemma 3.2 (`\label{lem:partition}`):
    `Papers.«arxiv-2204.10968».coopListColoringNum_partition_lemma`.
  - Direct star forest corollary (lines 184 & 226):
    `Papers.«arxiv-2204.10968».coopListColoringNum_starForestClass_upper_bound` and
    `Papers.«arxiv-2204.10968».coopColoringNum_starForestClass_upper_bound`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

namespace Papers.arxiv_2204_10968

/-! ### 1. Bounded Bipartitions of Graph Classes -/

section BoundedBipartition

/-- Every finite graph `G ∈ ℋ` of maximum degree at most `d` admits a vertex bipartition `(A, Aᶜ)`
such that `G[A] ∈ 𝒜`, `G[Aᶜ] ∈ ℬ`, and every vertex in `A` has at most `t` neighbors in `Aᶜ`. -/
def HasBoundedBipartition (ℋ 𝒜 ℬ : GraphClass) (d t : ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), ℋ G → HasMaxDegreeLe G d →
    ∃ A : Set V, 𝒜 (G.induce A) ∧ ℬ (G.induce Aᶜ) ∧
      ∀ v ∈ A, (G.neighborSet v ∩ Aᶜ).ncard ≤ t

lemma hasBoundedBipartition_def (ℋ 𝒜 ℬ : GraphClass) (d t : ℕ) :
    HasBoundedBipartition ℋ 𝒜 ℬ d t =
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), ℋ G → HasMaxDegreeLe G d →
        ∃ A : Set V, 𝒜 (G.induce A) ∧ ℬ (G.induce Aᶜ) ∧
          ∀ v ∈ A, (G.neighborSet v ∩ Aᶜ).ncard ≤ t) := rfl

@[simp, grind =] lemma hasBoundedBipartition_iff (ℋ 𝒜 ℬ : GraphClass) (d t : ℕ) :
    HasBoundedBipartition ℋ 𝒜 ℬ d t ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), ℋ G → HasMaxDegreeLe G d →
        ∃ A : Set V, 𝒜 (G.induce A) ∧ ℬ (G.induce Aᶜ) ∧
          ∀ v ∈ A, (G.neighborSet v ∩ Aᶜ).ncard ≤ t := Iff.rfl

lemma HasBoundedBipartition.mono_t {ℋ 𝒜 ℬ : GraphClass} {d t₁ t₂ : ℕ}
    (h : HasBoundedBipartition ℋ 𝒜 ℬ d t₁) (hle : t₁ ≤ t₂) :
    HasBoundedBipartition ℋ 𝒜 ℬ d t₂ := fun _ _ G hG hdeg ↦
  let ⟨A, hA, hB, hnb⟩ := h G hG hdeg
  ⟨A, hA, hB, fun v hv ↦ (hnb v hv).trans hle⟩

/-- Every star forest partitions into two edgeless sets (leaves and centers) with each leaf
adjacent to at most `1` center. -/
theorem hasBoundedBipartition_starForestClass (d : ℕ) :
    HasBoundedBipartition starForestClass edgelessClass edgelessClass d 1 := by
  intro V _ G hG _
  obtain ⟨A, hA, hB, hnb⟩ :=
    IsStarForest.exists_edgeless_partition ((starForestClass_apply G).mp hG)
  exact ⟨A, (edgelessClass_apply _).mpr hA, (edgelessClass_apply _).mpr hB, hnb⟩

end BoundedBipartition

/-! ### 2. Uniform Subset Sampling Helpers -/

section UniformSubsetHelpers

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (B S : Finset α) (k : ℕ) (hSB : S ⊆ B) (hSk : S.card ≤ k) :
    ((B.powersetCard k).filter fun s ↦ S ⊆ s).card = (B.card - S.card).choose (k - S.card) := by
  have hbij : ((B.powersetCard k).filter fun s ↦ S ⊆ s).card =
      ((B \ S).powersetCard (k - S.card)).card := by
    refine Finset.card_bij (fun s _ ↦ s \ S) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hs.1.1 Finset.Subset.rfl, by
        rw [Finset.card_sdiff_of_subset hs.2, hs.1.2]⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      rw [Finset.mem_filter] at hs₁ hs₂
      have h1 : s₁ \ S ∪ S = s₁ := Finset.sdiff_union_of_subset hs₁.2
      have h2 : s₂ \ S ∪ S = s₂ := Finset.sdiff_union_of_subset hs₂.2
      rw [← h1, ← h2, hEq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hdisj : Disjoint t S := Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
      refine ⟨t ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (ht.1.trans Finset.sdiff_subset) hSB, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, ht.2, Nat.sub_add_cancel hSk]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSB]

private lemma choose_sub_div_choose_le_pow {b k r : ℕ} (hkb : k ≤ b) (hrk : r ≤ k) :
    (((b - r).choose (k - r) : ℕ) : ℝ) / ((b.choose k : ℕ) : ℝ) ≤ ((k : ℝ) / (b : ℝ)) ^ r := by
  induction r with
  | zero =>
    have hpos : (0 : ℝ) < (b.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkb)
    simp [div_self hpos.ne']
  | succ r ih =>
    have hrk' : r ≤ k := Nat.le_of_succ_le hrk
    have hkr_pos : 0 < k - r := Nat.sub_pos_of_lt hrk
    have hbr_pos : 0 < b - r := Nat.sub_pos_of_lt (lt_of_lt_of_le hrk hkb)
    have hb_pos : (0 : ℝ) < b :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_succ r) (hrk.trans hkb))
    have hbr_cast_pos : (0 : ℝ) < ((b - r : ℕ) : ℝ) := Nat.cast_pos.mpr hbr_pos
    have hstep_nat : (b - r) * (b - (r + 1)).choose (k - (r + 1)) =
        (b - r).choose (k - r) * (k - r) := by
      have h1 : b - (r + 1) + 1 = b - r := by omega
      have h2 : k - (r + 1) + 1 = k - r := by omega
      simpa [h1, h2] using Nat.add_one_mul_choose_eq (b - (r + 1)) (k - (r + 1))
    have hstep : (((b - (r + 1)).choose (k - (r + 1)) : ℕ) : ℝ) =
        (((b - r).choose (k - r) : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) / ((b - r : ℕ) : ℝ)) := by
      have hcast : ((b - r : ℕ) : ℝ) * (((b - (r + 1)).choose (k - (r + 1)) : ℕ) : ℝ) =
          (((b - r).choose (k - r) : ℕ) : ℝ) * ((k - r : ℕ) : ℝ) := by exact_mod_cast hstep_nat
      rw [mul_div_assoc', eq_div_iff hbr_cast_pos.ne']
      linarith only [hcast]
    have hfrac : ((k - r : ℕ) : ℝ) / ((b - r : ℕ) : ℝ) ≤ (k : ℝ) / (b : ℝ) := by
      rw [div_le_div_iff₀ hbr_cast_pos hb_pos]
      have hkr_sub : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk'
      have hbr_sub : ((b - r : ℕ) : ℝ) = (b : ℝ) - (r : ℝ) := Nat.cast_sub (hrk'.trans hkb)
      rw [hkr_sub, hbr_sub]
      have hkb' : (k : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hkb
      nlinarith
    have hch_nonneg : (0 : ℝ) ≤ (((b - r).choose (k - r) : ℕ) : ℝ) / ((b.choose k : ℕ) : ℝ) := by
      positivity
    calc (((b - (r + 1)).choose (k - (r + 1)) : ℕ) : ℝ) / ((b.choose k : ℕ) : ℝ)
        = ((((b - r).choose (k - r) : ℕ) : ℝ) / ((b.choose k : ℕ) : ℝ)) *
            (((k - r : ℕ) : ℝ) / ((b - r : ℕ) : ℝ)) := by rw [hstep]; ring
      _ ≤ ((k : ℝ) / (b : ℝ)) ^ r * ((k : ℝ) / (b : ℝ)) :=
          mul_le_mul (ih hrk') hfrac (by positivity) (by positivity)
      _ = ((k : ℝ) / (b : ℝ)) ^ (r + 1) := by rw [pow_succ]

private lemma uniformOn_powersetCard_subset_le {α : Type*}
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {B S : Finset α} {k : ℕ} (hkb : k ≤ B.card) (hSB : S ⊆ B) :
    (uniformOn (Set.univ : Set {s : Finset α // s ∈ B.powersetCard k})).real {s | S ⊆ s.1} ≤
      ((k : ℝ) / (B.card : ℝ)) ^ S.card := by
  classical
  let E : Finset {s : Finset α // s ∈ B.powersetCard k} :=
    Finset.univ.filter fun s ↦ S ⊆ s.1
  have hE_coe : (E : Set {s : Finset α // s ∈ B.powersetCard k}) = {s | S ⊆ s.1} := by
    ext s; simp [E]
  rw [← hE_coe, Finset.uniformOn_univ_real_finset]
  have hcard_univ : Fintype.card {s : Finset α // s ∈ B.powersetCard k} = B.card.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  have hcard_E : E.card = ((B.powersetCard k).filter fun s ↦ S ⊆ s).card := by
    refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs ⊢; exact ⟨s.2, hs.2⟩
    · intro s₁ _ s₂ _ h; exact Subtype.ext h
    · intro s hs; rw [Finset.mem_filter] at hs
      exact ⟨⟨s, hs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
  rw [hcard_univ, hcard_E]
  by_cases hSk : S.card ≤ k
  · rw [card_powersetCard_filter_subset B S k hSB hSk]
    exact choose_sub_div_choose_le_pow hkb hSk
  · have hempty : ((B.powersetCard k).filter fun s ↦ S ⊆ s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs hsub
      have hcard := (Finset.mem_powersetCard.mp hs).2
      exact hSk (hcard ▸ Finset.card_le_card hsub)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end UniformSubsetHelpers

/-! ### 3. Finite-Step Probabilistic / LLL Partition Theorem -/

section FiniteLLLPartition

/-- **Finite-step probabilistic partition bound**: if every `G ∈ ℋ` of maximum degree at most `d`
bipartitions into `𝒜` and `ℬ` with at most `t` cross-neighbors from `𝒜` to `ℬ`, and `(ℓ, ε)`
satisfies the symmetric Lovász Local Lemma criterion with threshold
`m = ⌈(1 - ε) * (ℓ - ℓ_𝒜(d))⌉₊`, then `ℓ_ℋ(d) ≤ ℓ`. -/
theorem coopListColoringNum_le_of_hasBoundedBipartition_lll {ℋ 𝒜 ℬ : GraphClass}
    (h𝒜 : IsGraphClass 𝒜) (hℬ : IsGraphClass ℬ) {d t ℓ : ℕ} {ε : ℝ}
    (hpart : HasBoundedBipartition ℋ 𝒜 ℬ d t)
    (hℓA : coopListColoringNum 𝒜 d ≤ ℓ)
    (hℓB : (coopListColoringNum ℬ d : ℝ) ≤ ε * ((ℓ - coopListColoringNum 𝒜 d : ℕ) : ℝ))
    (hlll : Real.exp 1 *
      ((2 : ℝ) ^ ℓ *
        (((coopListColoringNum ℬ d * t : ℕ) : ℝ) /
          (ε * ((ℓ - coopListColoringNum 𝒜 d : ℕ) : ℝ))) ^
          ⌈(1 - ε) * ((ℓ - coopListColoringNum 𝒜 d : ℕ) : ℝ)⌉₊) *
      (((ℓ ^ 2 * t * d : ℕ) : ℝ) + 1) ≤ 1) :
    coopListColoringNum ℋ d ≤ ℓ := by
  classical
  set ℓA := coopListColoringNum 𝒜 d
  set ℓB := coopListColoringNum ℬ d
  set m : ℕ := ⌈(1 - ε) * ((ℓ - ℓA : ℕ) : ℝ)⌉₊
  have hℓB_pos : (0 : ℝ) < (ℓB : ℝ) := Nat.cast_pos.mpr (one_le_coopListColoringNum ℬ d)
  have hεdiff_pos : 0 < ε * ((ℓ - ℓA : ℕ) : ℝ) := lt_of_lt_of_le hℓB_pos hℓB
  refine coopListColoringNum_le_of_bound fun V _ ι _ S G hG hdeg hcov ↦ ?_
  -- Step 1: Partition each graph `G i` into `Ai i` (in `𝒜`) and `(Ai i)ᶜ` (in `ℬ`).
  let Ai : ∀ i : ι, Set (S i) := fun i ↦ (hpart (G i) (hG i) (hdeg i)).choose
  have hAi_spec : ∀ i : ι, 𝒜 ((G i).induce (Ai i)) ∧ ℬ ((G i).induce (Ai i)ᶜ) ∧
      ∀ x ∈ Ai i, ((G i).neighborSet x ∩ (Ai i)ᶜ).ncard ≤ t :=
    fun i ↦ (hpart (G i) (hG i) (hdeg i)).choose_spec
  -- Step 2: Trim each vertex's index list to exact size `ℓ`, and split into `L_A` and `L_B`.
  let L : V → Finset ι := fun v ↦ by
    have hcard : ℓ ≤ (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
      have hnc : ({i : ι | v ∈ S i}).ncard = (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      exact hnc ▸ hcov v
    exact (Finset.exists_subset_card_eq hcard).choose
  have hL_sub : ∀ v : V, ∀ i ∈ L v, v ∈ S i := fun v i hi ↦ by
    have hcard : ℓ ≤ (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
      have hnc : ({i : ι | v ∈ S i}).ncard = (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      exact hnc ▸ hcov v
    exact (Finset.mem_filter.mp ((Finset.exists_subset_card_eq hcard).choose_spec.1 hi)).2
  have hL_card : ∀ v : V, (L v).card = ℓ := fun v ↦ by
    have hcard : ℓ ≤ (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
      have hnc : ({i : ι | v ∈ S i}).ncard = (Finset.univ.filter fun i : ι ↦ v ∈ S i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      exact hnc ▸ hcov v
    exact (Finset.exists_subset_card_eq hcard).choose_spec.2
  let LA : V → Finset ι := fun v ↦ (L v).filter fun i ↦ ∃ h : v ∈ S i, ⟨v, h⟩ ∈ Ai i
  let LB : V → Finset ι := fun v ↦ (L v).filter fun i ↦ ∃ h : v ∈ S i, ⟨v, h⟩ ∈ (Ai i)ᶜ
  have hLA_add_LB : ∀ v : V, (LA v).card + (LB v).card = ℓ := fun v ↦ by
    have hdisj : Disjoint (LA v) (LB v) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rcases (Finset.mem_filter.mp h1).2 with ⟨h1', ha⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, hb⟩
      exact hb ha
    have hunion : LA v ∪ LB v = L v := by
      ext i; simp only [LA, LB, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
      have hS := hL_sub v i hi
      by_cases ha : (⟨v, hS⟩ : S i) ∈ Ai i
      · exact Or.inl ⟨hi, hS, ha⟩
      · exact Or.inr ⟨hi, hS, ha⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hL_card v]
  -- Step 3: Split vertices into `U` (`|LB u| > ε (ℓ - ℓA)`) and `Vrem` (`|LB v| ≤ ε (ℓ - ℓA)`).
  let isU : V → Prop := fun v ↦ ε * ((ℓ - ℓA : ℕ) : ℝ) < ((LB v).card : ℝ)
  let U : Type := {u : V // isU u}
  let Vrem : Type := {v : V // ¬ isU v}
  have hℓB_le_LB : ∀ u : U, ℓB ≤ (LB u.1).card := fun u ↦ by
    exact_mod_cast (hℓB.trans_lt u.2).le
  -- Step 4: Construct the product probability space of uniform `ℓB`-subsets `C_u ⊆ LB u`.
  let _ : MeasurableSpace (Finset ι) := ⊤
  have _ : MeasurableSingletonClass (Finset ι) := ⟨fun _ ↦ trivial⟩
  let Ωu : U → Type := fun u ↦ {s : Finset ι // s ∈ (LB u.1).powersetCard ℓB}
  have hΩu_ne : ∀ u : U, Nonempty (Ωu u) := fun u ↦ by
    obtain ⟨s, hs⟩ := Finset.powersetCard_nonempty.mpr (hℓB_le_LB u)
    exact ⟨⟨s, hs⟩⟩
  let μ : ∀ u : U, Measure (Ωu u) := fun u ↦ uniformOn (Set.univ : Set (Ωu u))
  have _ : ∀ u : U, IsProbabilityMeasure (μ u) := fun u ↦
    let _ := hΩu_ne u
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let P : Measure (∀ u : U, Ωu u) := Measure.pi μ
  -- Step 5: Define neighbor sets `U_nb v i ⊆ U`, supports `supp v`, and bad events `Y v`.
  let Unb : Vrem → ι → Finset U := fun v i ↦
    Finset.univ.filter fun u : U ↦
      i ∈ LB u.1 ∧ ∃ (hv : v.1 ∈ S i) (hu : u.1 ∈ S i), (G i).Adj ⟨v.1, hv⟩ ⟨u.1, hu⟩
  have hUnb_card : ∀ (v : Vrem) (i : ι), i ∈ LA v.1 → (Unb v i).card ≤ t := by
    intro v i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hvS, hvA⟩
    let f : {u : U // u ∈ Unb v i} → S i := fun u ↦
      ⟨u.1.1, hL_sub u.1.1 i (Finset.mem_filter.mp (Finset.mem_filter.mp u.2).2.1).1⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : S i → V) h))
    have hf_range : Set.range f ⊆ (G i).neighborSet ⟨v.1, hvS⟩ ∩ (Ai i)ᶜ := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨huB, _, _, hadj⟩ := (Finset.mem_filter.mp hu).2
      rcases (Finset.mem_filter.mp huB).2 with ⟨_, huAi⟩
      exact ⟨hadj, huAi⟩
    have hcard_eq : (Unb v i).card = (Set.range f).ncard := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcard_eq]
    exact (Set.ncard_le_ncard hf_range (Set.toFinite _)).trans ((hAi_spec i).2.2 _ hvA)
  let supp : Vrem → Finset U := fun v ↦ (LA v.1).biUnion (Unb v)
  let avail : Vrem → (∀ u : U, Ωu u) → Finset ι := fun v ω ↦
    (LA v.1).filter fun i ↦ ∀ u ∈ Unb v i, i ∉ (ω u).1
  let Y : Vrem → Set (∀ u : U, Ωu u) := fun v ↦ {ω | (avail v ω).card < ℓA}
  -- Step 6: Verify block-sigma measurability and dependency digraph degree `≤ ℓ ^ 2 * t * d`.
  let Ξ : ∀ u : U, (∀ u : U, Ωu u) → Ωu u := fun u ω ↦ ω u
  have hY_supp : ∀ v : Vrem,
      MeasurableSet[TauCeti.Probability.blockSigma Ξ (supp v : Set U)] (Y v) := by
    intro v
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    let Yloc : Set (∀ u : supp v, Ωu u) :=
      {y | ((LA v.1).filter fun i ↦ ∀ u : supp v, u.1 ∈ Unb v i → i ∉ (y u).1).card < ℓA}
    have hpre : Y v = (fun ω ↦ (supp v).restrict fun u ↦ Ξ u ω) ⁻¹' Yloc := by
      ext ω
      simp only [Y, Yloc, avail, Ξ, Set.mem_preimage, Set.mem_ofPred_eq]
      have hfilt : ((LA v.1).filter fun i ↦ ∀ u ∈ Unb v i, i ∉ (ω u).1) =
          (LA v.1).filter fun i ↦ ∀ u : supp v, u.1 ∈ Unb v i → i ∉ (ω u.1).1 := by
        ext i; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hi
        refine ⟨fun h u hu ↦ h u.1 hu, fun h u hu ↦
          h ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩⟩ hu⟩
      rw [hfilt]; rfl
    rw [hpre]
    exact ⟨Yloc, (Set.toFinite Yloc).measurableSet, rfl⟩
  let D : Digraph Vrem := ⟨fun v w ↦ ¬ Disjoint (supp v) (supp w)⟩
  have hD : IsEventDependencyDigraph D Y P :=
    isEventDependencyDigraph_of_blockSigma (Ξ := Ξ) (fun u ↦ measurable_pi_apply u)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
      (fun v ↦ (supp v : Set U)) hY_supp (fun _ _ _ hnd ↦ Finset.disjoint_coe.not.mp hnd)
  have hD_deg : ∀ v : Vrem, (D.outNeighborFinsetIn Finset.univ v).card ≤ ℓ ^ 2 * t * d := by
    intro v
    let Nstep : U → ι → Finset Vrem := fun u i ↦
      Finset.univ.filter fun w : Vrem ↦
        ∃ (hw : w.1 ∈ S i) (hu : u.1 ∈ S i), (G i).Adj ⟨w.1, hw⟩ ⟨u.1, hu⟩
    have hsub : D.outNeighborFinsetIn Finset.univ v ⊆
        (supp v).biUnion fun u ↦ (LB u.1).biUnion fun i ↦ Nstep u i := by
      intro w hw
      have hnd : ¬ Disjoint (supp v) (supp w) := (Digraph.mem_outNeighborFinsetIn.mp hw).2.2
      obtain ⟨u, huv, huw⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨i, hiA, hui⟩ := Finset.mem_biUnion.mp huw
      obtain ⟨hiB, hwS, huS, hadj⟩ := (Finset.mem_filter.mp hui).2
      exact Finset.mem_biUnion.mpr ⟨u, huv, Finset.mem_biUnion.mpr ⟨i, hiB,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, huS, hadj⟩⟩⟩
    have hNstep_le : ∀ u i, (Nstep u i).card ≤ d := fun u i ↦ by
      by_cases hu : u.1 ∈ S i
      · let f : {w : Vrem // w ∈ Nstep u i} → S i := fun w ↦
          ⟨w.1.1, (Finset.mem_filter.mp w.2).2.choose⟩
        have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : S i → V) h))
        have hf_range : Set.range f ⊆ (G i).neighborSet ⟨u.1, hu⟩ := by
          rintro _ ⟨⟨w, hw⟩, rfl⟩
          obtain ⟨hwS, _, hadj⟩ := (Finset.mem_filter.mp hw).2
          exact hadj.symm
        have hcard_eq : ((Nstep u i).card : ℕ∞) = (Set.range f).encard := by
          rw [← Set.image_univ, hf_inj.encard_image, Set.encard_univ,
            ENat.card_eq_coe_fintype_card, Fintype.card_coe]
        exact_mod_cast hcard_eq.le.trans ((Set.encard_le_encard hf_range).trans (hdeg i ⟨u.1, hu⟩))
      · have hempty : Nstep u i = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro w _ ⟨_, hu', _⟩; exact hu hu'
        rw [hempty, Finset.card_empty]; exact Nat.zero_le d
    have hsupp_le : (supp v).card ≤ ℓ * t := calc
      (supp v).card ≤ ∑ i ∈ LA v.1, (Unb v i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ LA v.1, t := Finset.sum_le_sum fun i hi ↦ hUnb_card v i hi
      _ = (LA v.1).card * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ℓ * t := Nat.mul_le_mul_right t (by have := hLA_add_LB v.1; omega)
    calc (D.outNeighborFinsetIn Finset.univ v).card
        ≤ ((supp v).biUnion fun u ↦ (LB u.1).biUnion fun i ↦ Nstep u i).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ supp v, ((LB u.1).biUnion fun i ↦ Nstep u i).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ supp v, ∑ i ∈ LB u.1, (Nstep u i).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ u ∈ supp v, ∑ _i ∈ LB u.1, d :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun i _ ↦ hNstep_le u i
      _ = ∑ u ∈ supp v, (LB u.1).card * d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _u ∈ supp v, ℓ * d :=
          Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right d (by have := hLA_add_LB u.1; omega)
      _ = (supp v).card * (ℓ * d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (ℓ * t) * (ℓ * d) := Nat.mul_le_mul_right (ℓ * d) hsupp_le
      _ = ℓ ^ 2 * t * d := by ring
  -- Step 7: Bound each bad event probability `P.real (Y v) ≤ 2^ℓ * (ℓB * t / (ε * (ℓ - ℓA)))^m`.
  have hY_prob : ∀ v : Vrem,
      P.real (Y v) ≤ (2 : ℝ) ^ ℓ *
        (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
    intro v
    have hLB_le : ((LB v.1).card : ℝ) ≤ ε * ((ℓ - ℓA : ℕ) : ℝ) := not_lt.mp v.2
    -- Any ω ∈ Y v has at least `m` unavailable colors in `LA v.1`.
    have hY_sub : Y v ⊆ ⋃ K ∈ (LA v.1).powersetCard m,
        {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1} := by
      intro ω hω
      let bad : Finset ι := (LA v.1).filter fun i ↦ ∃ u ∈ Unb v i, i ∈ (ω u).1
      have hbad_add : (avail v ω).card + bad.card = (LA v.1).card := by
        have hdisj : Disjoint (avail v ω) bad := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          obtain ⟨u, hu, hiu⟩ := (Finset.mem_filter.mp h2).2
          exact (Finset.mem_filter.mp h1).2 u hu hiu
        have hunion : avail v ω ∪ bad = LA v.1 := by
          ext i; simp only [avail, bad, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
          by_cases hex : ∃ u ∈ Unb v i, i ∈ (ω u).1
          · exact Or.inr ⟨hi, hex⟩
          · push Not at hex; exact Or.inl ⟨hi, hex⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hm_le_bad : m ≤ bad.card := by
        refine Nat.ceil_le.mpr ?_
        have h1 : ((LA v.1).card : ℝ) + ((LB v.1).card : ℝ) = (ℓ : ℝ) := by
          exact_mod_cast hLA_add_LB v.1
        have h2 : ((avail v ω).card : ℝ) + (bad.card : ℝ) = ((LA v.1).card : ℝ) := by
          exact_mod_cast hbad_add
        have h3 : ((avail v ω).card : ℝ) < (ℓA : ℝ) := Nat.cast_lt.mpr hω
        have h4 : ((ℓ - ℓA : ℕ) : ℝ) = (ℓ : ℝ) - (ℓA : ℝ) := Nat.cast_sub hℓA
        nlinarith
      obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hm_le_bad
      refine Set.mem_iUnion₂.mpr ⟨K, Finset.mem_powersetCard.mpr
        ⟨hK_sub.trans (Finset.filter_subset _ _), hK_card⟩, ?_⟩
      intro i hiK
      exact (Finset.mem_filter.mp (hK_sub hiK)).2
    -- Bound the probability for a fixed `m`-subset `K ⊆ LA v.1`.
    have hK_bound : ∀ K ∈ (LA v.1).powersetCard m,
        P.real {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1} ≤
          (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
      intro K hK
      obtain ⟨hK_sub, hK_card⟩ := Finset.mem_powersetCard.mp hK
      let F : Finset (∀ i : K, U) := Fintype.piFinset fun i : K ↦ Unb v i.1
      have hsub_F : {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1} ⊆
          ⋃ f ∈ F, {ω : ∀ u : U, Ωu u | ∀ i : K, i.1 ∈ (ω (f i)).1} := by
        intro ω hω
        let f : ∀ i : K, U := fun i ↦ (hω i.1 i.2).choose
        have hf_mem : f ∈ F := Fintype.mem_piFinset.mpr fun i ↦ (hω i.1 i.2).choose_spec.1
        exact Set.mem_iUnion₂.mpr ⟨f, hf_mem, fun i ↦ (hω i.1 i.2).choose_spec.2⟩
      have hf_prob : ∀ f ∈ F,
          P.real {ω : ∀ u : U, Ωu u | ∀ i : K, i.1 ∈ (ω (f i)).1} ≤
            ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
        intro f hf
        let Su : U → Finset ι := fun u ↦ (Finset.univ.filter fun i : K ↦ f i = u).image Subtype.val
        have hSu_sub : ∀ u : U, Su u ⊆ LB u.1 := by
          intro u x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hfi : f i = u := (Finset.mem_filter.mp hi).2
          have hmem : u ∈ Unb v i.1 := hfi ▸ Fintype.mem_piFinset.mp hf i
          exact (Finset.mem_filter.mp hmem).2.1
        have hset_eq : {ω : ∀ u : U, Ωu u | ∀ i : K, i.1 ∈ (ω (f i)).1} =
            Set.univ.pi fun u : U ↦ {s : Ωu u | Su u ⊆ s.1} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Su, Finset.subset_iff,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h u _ ⟨i, hfi, hi_eq⟩ ↦ hi_eq ▸ hfi ▸ h i,
            fun h i ↦ h (f i) ⟨i, rfl, rfl⟩⟩
        have hsum_Su : ∑ u : U, (Su u).card = m := by
          have hcard_img : ∀ u : U,
              (Su u).card = (Finset.univ.filter fun i : K ↦ f i = u).card := fun u ↦
            Finset.card_image_of_injective _ Subtype.val_injective
          simp_rw [hcard_img]
          have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          rw [← hfib, Finset.card_univ, Fintype.card_coe, hK_card]
        rw [hset_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
        simp_rw [← measureReal_def]
        calc ∏ u : U, (μ u).real {s : Ωu u | Su u ⊆ s.1}
            ≤ ∏ u : U, ((ℓB : ℝ) / ((LB u.1).card : ℝ)) ^ (Su u).card :=
              Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun u _ ↦
                uniformOn_powersetCard_subset_le (hℓB_le_LB u) (hSu_sub u)
          _ ≤ ∏ u : U, ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ (Su u).card := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦ ?_
              exact pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left hℓB_pos.le hεdiff_pos u.2.le) _
          _ = ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ (∑ u : U, (Su u).card) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by rw [hsum_Su]
      have hF_card : F.card ≤ t ^ m := by
        rw [Fintype.card_piFinset]
        calc ∏ i : K, (Unb v i.1).card
            ≤ ∏ _i : K, t := Finset.prod_le_prod fun i _ ↦ hUnb_card v i.1 (hK_sub i.2)
          _ = t ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hK_card]
      calc P.real {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1}
          ≤ P.real (⋃ f ∈ F, {ω : ∀ u : U, Ωu u | ∀ i : K, i.1 ∈ (ω (f i)).1}) :=
            measureReal_mono hsub_F (measure_ne_top P _)
        _ ≤ ∑ f ∈ F, P.real {ω : ∀ u : U, Ωu u | ∀ i : K, i.1 ∈ (ω (f i)).1} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _f ∈ F, ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m :=
            Finset.sum_le_sum hf_prob
        _ = (F.card : ℝ) * ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t ^ m : ℕ) : ℝ) * ((ℓB : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF_card) (by positivity)
        _ = (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
            rw [Nat.cast_pow, Nat.cast_mul, ← mul_pow]; congr 1; ring
    have hpow_card : ((LA v.1).powersetCard m).card ≤ 2 ^ ℓ := by
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by omega) (by have := hLA_add_LB v.1; omega))
    calc P.real (Y v)
        ≤ P.real (⋃ K ∈ (LA v.1).powersetCard m,
            {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1}) :=
          measureReal_mono hY_sub (measure_ne_top P _)
      _ ≤ ∑ K ∈ (LA v.1).powersetCard m,
            P.real {ω : ∀ u : U, Ωu u | ∀ i ∈ K, ∃ u ∈ Unb v i, i ∈ (ω u).1} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _K ∈ (LA v.1).powersetCard m,
            (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m :=
          Finset.sum_le_sum hK_bound
      _ = (((LA v.1).powersetCard m).card : ℝ) *
            (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ ℓ : ℕ) : ℝ) *
            (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpow_card) (by positivity)
      _ = (2 : ℝ) ^ ℓ * (((ℓB * t : ℕ) : ℝ) / (ε * ((ℓ - ℓA : ℕ) : ℝ))) ^ m := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
  -- Step 8: Apply the symmetric Lovász Local Lemma to obtain `ω` avoiding all bad events `Y v`.
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hD (J := Finset.univ)
    (fun v _ ↦ hY_prob v) (fun v _ ↦ hD_deg v) hlll
  -- Step 9: Color `U` using `ℬ` on the chosen lists `(ω u).1`, and `Vrem` using `𝒜` on `avail v ω`.
  let SU : ι → Set U := fun i ↦ {u : U | i ∈ (ω u).1}
  have hSU_B : ∀ i (u : SU i), ∃ h : u.1.1 ∈ S i, ⟨u.1.1, h⟩ ∈ (Ai i)ᶜ := fun i u ↦
    (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (ω u.1).2).1 u.2)).2
  let HU : ∀ i, SimpleGraph (SU i) := fun i ↦
    ((G i).induce (Ai i)ᶜ).comap fun u : SU i ↦
      ⟨⟨u.1.1, (hSU_B i u).choose⟩, (hSU_B i u).choose_spec⟩
  have hHU_list : HasCooperativeListColoring SU HU :=
    hasCooperativeListColoring_of_embedding_le_coopListColoringNum hℬ (d := d)
      (fun i ↦ ⟨↥(Ai i)ᶜ, inferInstance, (G i).induce (Ai i)ᶜ, (hAi_spec i).2.1,
        HasMaxDegreeLe.induce (hdeg i) _,
        ⟨⟨⟨fun u ↦ ⟨⟨u.1.1, (hSU_B i u).choose⟩, (hSU_B i u).choose_spec⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : ↥(Ai i)ᶜ ↦ x.1.1) h))⟩,
          Iff.rfl⟩⟩⟩)
      fun u ↦ by
        have hEq : {i : ι | u ∈ SU i} = ((ω u).1 : Set ι) := by ext i; rfl
        rw [hEq, Set.ncard_coe_finset, (Finset.mem_powersetCard.mp (ω u).2).2]
  let Srem : ι → Set Vrem := fun i ↦ {v : Vrem | i ∈ avail v ω}
  have hSrem_A : ∀ i (v : Srem i), ∃ h : v.1.1 ∈ S i, ⟨v.1.1, h⟩ ∈ Ai i := fun i v ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).2
  let Hrem : ∀ i, SimpleGraph (Srem i) := fun i ↦
    ((G i).induce (Ai i)).comap fun v : Srem i ↦
      ⟨⟨v.1.1, (hSrem_A i v).choose⟩, (hSrem_A i v).choose_spec⟩
  have hHrem_list : HasCooperativeListColoring Srem Hrem :=
    hasCooperativeListColoring_of_embedding_le_coopListColoringNum h𝒜 (d := d)
      (fun i ↦ ⟨↥(Ai i), inferInstance, (G i).induce (Ai i), (hAi_spec i).1,
        HasMaxDegreeLe.induce (hdeg i) _,
        ⟨⟨⟨fun v ↦ ⟨⟨v.1.1, (hSrem_A i v).choose⟩, (hSrem_A i v).choose_spec⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : ↥(Ai i) ↦ x.1.1) h))⟩,
          Iff.rfl⟩⟩⟩)
      fun v ↦ by
        have hEq : {i : ι | v ∈ Srem i} = (avail v ω : Set ι) := by ext i; rfl
        rw [hEq, Set.ncard_coe_finset]
        exact not_lt.mp (hω v (Finset.mem_univ v))
  -- Step 10: Combine the two colorings into a cooperative list coloring of `(S, G)`.
  rw [hasCooperativeListColoring_iff_exists_coloring] at hHU_list hHrem_list ⊢
  obtain ⟨cU, hcU_mem, hcU_adj⟩ := hHU_list
  obtain ⟨crem, hcrem_mem, hcrem_adj⟩ := hHrem_list
  refine ⟨fun v ↦ if hv : isU v then cU ⟨v, hv⟩ else crem ⟨v, hv⟩, fun v ↦ ?_,
    fun i u v huv ⟨hu, hv⟩ ↦ ?_⟩
  · by_cases h : isU v
    · simp only [h, ↓reduceDIte]
      exact (hSU_B (cU ⟨v, h⟩) ⟨⟨v, h⟩, hcU_mem ⟨v, h⟩⟩).choose
    · simp only [h, ↓reduceDIte]
      exact (hSrem_A (crem ⟨v, h⟩) ⟨⟨v, h⟩, hcrem_mem ⟨v, h⟩⟩).choose
  · by_cases huU : isU u.1 <;> by_cases hvU : isU v.1
    · simp only [huU, hvU, ↓reduceDIte] at hu hv
      have huM : ⟨u.1, huU⟩ ∈ SU i := by simpa [hu] using hcU_mem ⟨u.1, huU⟩
      have hvM : ⟨v.1, hvU⟩ ∈ SU i := by simpa [hv] using hcU_mem ⟨v.1, hvU⟩
      exact hcU_adj i ⟨⟨u.1, huU⟩, huM⟩ ⟨⟨v.1, hvU⟩, hvM⟩ huv ⟨hu, hv⟩
    · simp only [huU, hvU, ↓reduceDIte] at hu hv
      have huM : i ∈ (ω ⟨u.1, huU⟩).1 := by simpa [SU, hu] using hcU_mem ⟨u.1, huU⟩
      have hvM : i ∈ avail ⟨v.1, hvU⟩ ω := by simpa [Srem, hv] using hcrem_mem ⟨v.1, hvU⟩
      have huB : i ∈ LB u.1 := (Finset.mem_powersetCard.mp (ω ⟨u.1, huU⟩).2).1 huM
      have huNb : ⟨u.1, huU⟩ ∈ Unb ⟨v.1, hvU⟩ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, v.2, u.2, huv.symm⟩
      exact (Finset.mem_filter.mp hvM).2 ⟨u.1, huU⟩ huNb huM
    · simp only [huU, hvU, ↓reduceDIte] at hu hv
      have huM : i ∈ avail ⟨u.1, huU⟩ ω := by simpa [Srem, hu] using hcrem_mem ⟨u.1, huU⟩
      have hvM : i ∈ (ω ⟨v.1, hvU⟩).1 := by simpa [SU, hv] using hcU_mem ⟨v.1, hvU⟩
      have hvB : i ∈ LB v.1 := (Finset.mem_powersetCard.mp (ω ⟨v.1, hvU⟩).2).1 hvM
      have hvNb : ⟨v.1, hvU⟩ ∈ Unb ⟨u.1, huU⟩ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, u.2, v.2, huv⟩
      exact (Finset.mem_filter.mp huM).2 ⟨v.1, hvU⟩ hvNb hvM
    · simp only [huU, hvU, ↓reduceDIte] at hu hv
      have huM : ⟨u.1, huU⟩ ∈ Srem i := by simpa [hu] using hcrem_mem ⟨u.1, huU⟩
      have hvM : ⟨v.1, hvU⟩ ∈ Srem i := by simpa [hv] using hcrem_mem ⟨v.1, hvU⟩
      exact hcrem_adj i ⟨⟨u.1, huU⟩, huM⟩ ⟨⟨v.1, hvU⟩, hvM⟩ huv ⟨hu, hv⟩

end FiniteLLLPartition

/-! ### 4. Asymptotic Partition Lemma (Lemma 3.2) and Star Forest Upper Bound -/

section AsymptoticPartition

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma tendsto_div_log_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (lt_trans zero_lt_one hx)
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ tendsto_log_div_self_atTop hpos)
  exact hinv.congr fun x ↦ inv_div (Real.log x) x

/-- **Partition Lemma (Bradshaw, Lemma 3.2)**: if every `G ∈ ℋ` of maximum degree at most `d`
bipartitions into `G[A] ∈ 𝒜` and `G[Aᶜ] ∈ ℬ` with each vertex in `A` having at most `t d ≥ 1`
neighbors in `Aᶜ`, and if `ℓ_𝒜(d) = o(log d)` and `ℓ_ℬ(d) * t(d) = o(log d)`, then
$$\ell_{\mathcal H}(d) \le (1 + o(1)) \frac{\log d}{\log \log d - \log(\ell_{\mathcal B}(d) t(d))}
  + \ell_{\mathcal A}(d).$$ -/
theorem coopListColoringNum_partition_lemma {ℋ 𝒜 ℬ : GraphClass}
    (h𝒜 : IsGraphClass 𝒜) (hℬ : IsGraphClass ℬ) (t : ℕ → ℕ)
    (ht : ∀ᶠ d : ℕ in atTop, 1 ≤ t d)
    (hpart : ∀ᶠ d : ℕ in atTop, HasBoundedBipartition ℋ 𝒜 ℬ d (t d))
    (hA : Tendsto (fun d : ℕ ↦ (coopListColoringNum 𝒜 d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0))
    (hBt : Tendsto (fun d : ℕ ↦ ((coopListColoringNum ℬ d * t d : ℕ) : ℝ) /
      Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum ℋ d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) /
          (Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * t d : ℕ) : ℝ))) +
          (coopListColoringNum 𝒜 d : ℝ) := by
  intro γ hγ
  let γ' : ℝ := γ / 2
  have hγ' : 0 < γ' := half_pos hγ
  let ε : ℝ := min (1 / 2) (γ' / (4 * (1 + γ')))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let δ : ℝ := (1 - ε) * (1 + γ') - 1
  have hδ : 0 < δ := by
    have h1 : ε ≤ γ' / (4 * (1 + γ')) := min_le_right _ _
    have h2 : ε * (1 + γ') ≤ γ' / 4 := by
      have hpos : 0 < 1 + γ' := by linarith
      calc ε * (1 + γ') ≤ (γ' / (4 * (1 + γ'))) * (1 + γ') :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = γ' / 4 := by field_simp
    dsimp only [δ]; linarith
  let ℓA : ℕ → ℕ := coopListColoringNum 𝒜
  let ℓB : ℕ → ℕ := coopListColoringNum ℬ
  let bt : ℕ → ℕ := fun d ↦ ℓB d * t d
  let R : ℕ → ℝ := fun d ↦ Real.log (d : ℝ) / (bt d : ℝ)
  let L : ℕ → ℝ := fun d ↦ (1 + γ') * (Real.log (d : ℝ) / Real.log (R d))
  let ℓ : ℕ → ℕ := fun d ↦ ⌈L d⌉₊ + ℓA d
  let m : ℕ → ℕ := fun d ↦ ⌈(1 - ε) * ((ℓ d - ℓA d : ℕ) : ℝ)⌉₊
  have hlogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbt_ge1 : ∀ᶠ d : ℕ in atTop, 1 ≤ bt d := by
    filter_upwards [ht] with d htd
    exact Nat.mul_le_mul (one_le_coopListColoringNum ℬ d) htd
  have hR_atTop : Tendsto R atTop atTop := by
    have hpos : ∀ᶠ d : ℕ in atTop, 0 < ((bt d : ℕ) : ℝ) / Real.log (d : ℝ) := by
      filter_upwards [hbt_ge1, hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hbt hlog
      exact div_pos (Nat.cast_pos.mpr hbt) hlog
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hBt hpos)
    exact hinv.congr fun d ↦ inv_div ((bt d : ℕ) : ℝ) (Real.log (d : ℝ))
  have hlogR_atTop : Tendsto (fun d ↦ Real.log (R d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR_atTop
  have hR_div_logR : Tendsto (fun d ↦ R d / Real.log (R d)) atTop atTop :=
    tendsto_div_log_atTop.comp hR_atTop
  have hL_atTop : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hR_div_logR.const_mul_atTop (by linarith : 0 < 1 + γ'))
    filter_upwards [hbt_ge1, hR_atTop.eventually (eventually_gt_atTop 1)] with d hbt hR1
    have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbt
    have hbt1 : (1 : ℝ) ≤ (bt d : ℝ) := Nat.one_le_cast.mpr hbt
    have hlogR : 0 < Real.log (R d) := Real.log_pos hR1
    have hEq : L d = (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by
      dsimp only [L, R]; field_simp [hbt_pos.ne', hlogR.ne']
    rw [hEq]
    have hnonneg : 0 ≤ (1 + γ') * (R d / Real.log (R d)) := by positivity
    calc (1 + γ') * (R d / Real.log (R d))
        = 1 * ((1 + γ') * (R d / Real.log (R d))) := (one_mul _).symm
      _ ≤ (bt d : ℝ) * ((1 + γ') * (R d / Real.log (R d))) :=
          mul_le_mul_of_nonneg_right hbt1 hnonneg
      _ = (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by ring
  have hL_div_logd : Tendsto (fun d ↦ L d / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d ↦ (1 + γ') / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogR_atTop
    refine h0.congr' ?_
    filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
    dsimp only [L]; field_simp [hlogd.ne']
  have hℓ_div_logd : Tendsto (fun d ↦ (ℓ d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogd_atTop
    have hupper : Tendsto (fun d ↦ (L d + 1 + (ℓA d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun d ↦ L d / Real.log (d : ℝ) + 1 / Real.log (d : ℝ) +
          (ℓA d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 (0 + 0 + 0)) := (hL_div_logd.add h1).add hA
      simpa [add_div] using hsum
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
      exact div_nonneg (Nat.cast_nonneg _) hlogd.le
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0),
        hL_atTop.eventually (eventually_ge_atTop 0)] with d hlogd hL0
      refine div_le_div_of_nonneg_right ?_ hlogd.le
      have hceil : (⌈L d⌉₊ : ℝ) ≤ L d + 1 := (Nat.ceil_lt_add_one hL0).le
      have hcast : (ℓ d : ℝ) = (⌈L d⌉₊ : ℝ) + (ℓA d : ℝ) := by simp [ℓ]
      linarith
  have hloglogR_div : Tendsto (fun d ↦ (Real.log (Real.log (R d)) - Real.log (ε * (1 + γ'))) /
      Real.log (R d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d ↦ Real.log (Real.log (R d)) / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_log_div_self_atTop.comp hlogR_atTop
    have h2 : Tendsto (fun d ↦ Real.log (ε * (1 + γ')) / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogR_atTop
    simpa [sub_div] using h1.sub h2
  have hterm4_div : Tendsto (fun d : ℕ ↦ (Real.log 2 + 3 * Real.log (Real.log (d : ℝ))) /
      Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ Real.log 2 / Real.log (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogd_atTop
    have h2 : Tendsto (fun d : ℕ ↦ 3 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)))
        atTop (𝓝 (3 * 0)) :=
      (tendsto_log_div_self_atTop.comp hlogd_atTop).const_mul 3
    simpa [add_div, mul_div_assoc] using h1.add h2
  -- Combine all eventual conditions for large `d`.
  have hev_t1 : ∀ᶠ d : ℕ in atTop, 1 ≤ (δ / 8) * Real.log (d : ℝ) := by
    filter_upwards [hlogd_atTop.eventually (eventually_ge_atTop (8 / δ))] with d hd
    have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ δ / 8)
    rwa [show δ / 8 * (8 / δ) = 1 by field_simp [hδ.ne']] at h1
  have hev_t2 : ∀ᶠ d : ℕ in atTop, (ℓ d : ℝ) * Real.log 2 ≤ (δ / 8) * Real.log (d : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hℓ_div_logd.eventually
        (eventually_le_nhds (by positivity : 0 < δ / (8 * Real.log 2))),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    have h1 := (div_le_iff₀ hlogd).mp hdiv
    have h2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
    calc (ℓ d : ℝ) * Real.log 2 ≤ δ / (8 * Real.log 2) * Real.log (d : ℝ) * Real.log 2 := h2
      _ = δ / 8 * Real.log (d : ℝ) := by field_simp [hlog2_pos.ne']
  have hev_t3 : ∀ᶠ d : ℕ in atTop,
      Real.log (Real.log (R d)) - Real.log (ε * (1 + γ')) ≤
        (δ / (2 * (1 + δ))) * Real.log (R d) := by
    filter_upwards [hloglogR_div.eventually
        (eventually_le_nhds (by positivity : 0 < δ / (2 * (1 + δ)))),
      hlogR_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogR
    exact (div_le_iff₀ hlogR).mp hdiv
  have hev_t4 : ∀ᶠ d : ℕ in atTop,
      Real.log 2 + 3 * Real.log (Real.log (d : ℝ)) ≤ (δ / 8) * Real.log (d : ℝ) := by
    filter_upwards [hterm4_div.eventually (eventually_le_nhds (by positivity : 0 < δ / 8)),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    exact (div_le_iff₀ hlogd).mp hdiv
  have hev_ℓ_le_logd : ∀ᶠ d : ℕ in atTop, (ℓ d : ℝ) ≤ Real.log (d : ℝ) := by
    filter_upwards [hℓ_div_logd.eventually (eventually_le_nhds zero_lt_one),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    simpa using (div_le_iff₀ hlogd).mp hdiv
  have hev_bt_le_logd : ∀ᶠ d : ℕ in atTop, ((bt d : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
    filter_upwards [hBt.eventually (eventually_le_nhds zero_lt_one),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    simpa [bt] using (div_le_iff₀ hlogd).mp hdiv
  have hev_εL : ∀ᶠ d : ℕ in atTop, ((bt d : ℕ) : ℝ) ≤ ε * L d := by
    filter_upwards [hR_div_logR.eventually (eventually_ge_atTop (1 / (ε * (1 + γ')))),
      hbt_ge1, hlogR_atTop.eventually (eventually_gt_atTop 0)] with d hR hbt hlogR
    have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbt
    have hEq : ε * L d = ε * (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by
      dsimp only [L, R]; field_simp [hbt_pos.ne', hlogR.ne']
    rw [hEq]
    have hmul : 1 ≤ ε * (1 + γ') * (R d / Real.log (R d)) := by
      have h1 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ ε * (1 + γ'))
      rwa [show ε * (1 + γ') * (1 / (ε * (1 + γ'))) = 1 by
        field_simp [hε0.ne', (show (0 : ℝ) < 1 + γ' by linarith).ne']] at h1
    nlinarith
  have hev_L_upper : ∀ᶠ d : ℕ in atTop, 1 ≤ (γ' / (1 + γ')) * L d := by
    filter_upwards [hL_atTop.eventually (eventually_ge_atTop ((1 + γ') / γ'))] with d hL
    have h1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ γ' / (1 + γ'))
    rwa [show γ' / (1 + γ') * ((1 + γ') / γ') = 1 by
      field_simp [hγ'.ne', (show (0 : ℝ) < 1 + γ' by linarith).ne']] at h1
  filter_upwards [ht, hpart, hbt_ge1, eventually_ge_atTop 2,
    hlogd_atTop.eventually (eventually_gt_atTop 1),
    hR_atTop.eventually (eventually_gt_atTop 1),
    hlogR_atTop.eventually (eventually_gt_atTop 1),
    hL_atTop.eventually (eventually_gt_atTop 0),
    hev_t1, hev_t2, hev_t3, hev_t4, hev_ℓ_le_logd, hev_bt_le_logd, hev_εL, hev_L_upper] with
    d htd hpartd hbtd hd2 hlogd1 hR1 hlogR1 hLpos ht1 ht2 ht3 ht4 hℓ_logd hbt_logd hεL hL_up
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
  have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbtd
  have hR_pos : 0 < R d := lt_trans zero_lt_one hR1
  have hlogR_pos : 0 < Real.log (R d) := lt_trans zero_lt_one hlogR1
  have hlogR_eq : Real.log (Real.log (d : ℝ)) - Real.log ((bt d : ℕ) : ℝ) = Real.log (R d) :=
    (Real.log_div hlogd_pos.ne' hbt_pos.ne').symm
  have hdiff_eq : ℓ d - ℓA d = ⌈L d⌉₊ := Nat.add_sub_cancel _ _
  have hL_le_diff : L d ≤ ((ℓ d - ℓA d : ℕ) : ℝ) := by
    rw [hdiff_eq]; exact Nat.le_ceil _
  have hdiff_pos : (0 : ℝ) < ((ℓ d - ℓA d : ℕ) : ℝ) := lt_of_lt_of_le hLpos hL_le_diff
  have hℓB_le_bt : (ℓB d : ℝ) ≤ (bt d : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (ℓB d) htd
  have hℓB_cond : (ℓB d : ℝ) ≤ ε * ((ℓ d - ℓA d : ℕ) : ℝ) :=
    hℓB_le_bt.trans (hεL.trans (mul_le_mul_of_nonneg_left hL_le_diff hε0.le))
  -- Verify the LLL criterion by taking `Real.log`.
  have hlll_d : Real.exp 1 *
      ((2 : ℝ) ^ (ℓ d) *
        (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))) ^ (m d)) *
      ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1) ≤ 1 := by
    set X : ℝ := Real.exp 1 *
      ((2 : ℝ) ^ (ℓ d) * (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))) ^ (m d)) *
      ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1)
    have hX_pos : 0 < X := by positivity
    rw [← Real.exp_log hX_pos, Real.exp_le_one_iff]
    have hlogX : Real.log X = 1 + (ℓ d : ℝ) * Real.log 2 +
        (m d : ℝ) * Real.log (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))) +
        Real.log ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1) := by
      dsimp only [X]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_pow]
      ring
    -- Bound term 3 (the negative dominant term).
    have hratio_le : ((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ)) ≤
        Real.log (R d) / (ε * (1 + γ') * R d) := by
      calc ((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))
          ≤ ((bt d : ℕ) : ℝ) / (ε * L d) :=
            div_le_div_of_nonneg_left hbt_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left hL_le_diff hε0.le)
        _ = Real.log (R d) / (ε * (1 + γ') * R d) := by
            dsimp only [L, R]
            field_simp [hbt_pos.ne', hlogR_pos.ne', hlogd_pos.ne', hε0.ne',
              (show (0 : ℝ) < 1 + γ' by linarith).ne']
    have hlog_ratio : Real.log (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))) ≤
        -(1 - δ / (2 * (1 + δ))) * Real.log (R d) := by
      calc Real.log (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ)))
          ≤ Real.log (Real.log (R d) / (ε * (1 + γ') * R d)) :=
            Real.log_le_log (by positivity) hratio_le
        _ = Real.log (Real.log (R d)) - Real.log (ε * (1 + γ')) - Real.log (R d) := by
            rw [Real.log_div hlogR_pos.ne' (by positivity),
              Real.log_mul (by positivity) hR_pos.ne']
            ring
        _ ≤ (δ / (2 * (1 + δ))) * Real.log (R d) - Real.log (R d) := by linarith
        _ = -(1 - δ / (2 * (1 + δ))) * Real.log (R d) := by ring
    have hm_ge : (1 + δ) * (Real.log (d : ℝ) / Real.log (R d)) ≤ (m d : ℝ) := by
      have h1 : (1 - ε) * L d ≤ (m d : ℝ) :=
        (mul_le_mul_of_nonneg_left hL_le_diff (sub_nonneg.mpr hε1)).trans (Nat.le_ceil _)
      have h2 : (1 - ε) * L d = (1 + δ) * (Real.log (d : ℝ) / Real.log (R d)) := by
        dsimp only [L, δ]; ring
      linarith
    have hcoeff_neg : -(1 - δ / (2 * (1 + δ))) * Real.log (R d) ≤ 0 := by
      have h1 : δ / (2 * (1 + δ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      nlinarith
    have hterm3 : (m d : ℝ) * Real.log (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ))) ≤
        -(1 + δ / 2) * Real.log (d : ℝ) := by
      calc (m d : ℝ) * Real.log (((bt d : ℕ) : ℝ) / (ε * ((ℓ d - ℓA d : ℕ) : ℝ)))
          ≤ (m d : ℝ) * (-(1 - δ / (2 * (1 + δ))) * Real.log (R d)) :=
            mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg _)
        _ ≤ ((1 + δ) * (Real.log (d : ℝ) / Real.log (R d))) *
              (-(1 - δ / (2 * (1 + δ))) * Real.log (R d)) :=
            mul_le_mul_of_nonpos_right hm_ge hcoeff_neg
        _ = -(1 + δ / 2) * Real.log (d : ℝ) := by
            field_simp [hlogR_pos.ne', (show (0 : ℝ) < 1 + δ by linarith).ne']; ring
    -- Bound term 4 (the dependency degree log).
    have hterm4 : Real.log ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1) ≤
        (1 + δ / 8) * Real.log (d : ℝ) := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ d : ℝ) := by
        have h1 : 1 ≤ ℓ d := le_trans (one_le_coopListColoringNum 𝒜 d) (Nat.le_add_left _ _)
        exact Nat.one_le_cast.mpr h1
      have ht1' : (1 : ℝ) ≤ (t d : ℝ) := Nat.one_le_cast.mpr htd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega)
      have ht_le_bt : (t d : ℝ) ≤ (bt d : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (t d) (one_le_coopListColoringNum ℬ d)
      have ht_logd : (t d : ℝ) ≤ Real.log (d : ℝ) := ht_le_bt.trans hbt_logd
      have hdeg_le : (((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1 ≤
          2 * (Real.log (d : ℝ)) ^ 3 * (d : ℝ) := by
        have hprod1 : (1 : ℝ) ≤ (ℓ d : ℝ) ^ 2 * (t d : ℝ) * (d : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ1) ht1') hd1
        have hcast : (((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) =
            (ℓ d : ℝ) ^ 2 * (t d : ℝ) * (d : ℝ) := by push_cast; ring
        rw [hcast]
        have hcube : (ℓ d : ℝ) ^ 2 * (t d : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := by
          have hsq : (ℓ d : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_logd 2
          calc (ℓ d : ℝ) ^ 2 * (t d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) :=
                mul_le_mul hsq ht_logd (Nat.cast_nonneg _) (by positivity)
            _ = (Real.log (d : ℝ)) ^ 3 := by ring
        have hmuld : (ℓ d : ℝ) ^ 2 * (t d : ℝ) * (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg _)
        linarith only [hprod1, hmuld]
      calc Real.log ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1)
          ≤ Real.log (2 * (Real.log (d : ℝ)) ^ 3 * (d : ℝ)) :=
            Real.log_le_log (by positivity) hdeg_le
        _ = Real.log 2 + 3 * Real.log (Real.log (d : ℝ)) + Real.log (d : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num
        _ ≤ (1 + δ / 8) * Real.log (d : ℝ) := by linarith only [ht4]
    rw [hlogX]
    linarith only [ht1, ht2, hterm3, hterm4, hδ, hlogd_pos]
  have hbound : coopListColoringNum ℋ d ≤ ℓ d :=
    coopListColoringNum_le_of_hasBoundedBipartition_lll h𝒜 hℬ hpartd
      (Nat.le_add_left _ _) hℓB_cond hlll_d
  have hℓ_le_target : (ℓ d : ℝ) ≤
      (1 + γ) * (Real.log (d : ℝ) / Real.log (R d)) + (ℓA d : ℝ) := by
    have hceil : (⌈L d⌉₊ : ℝ) ≤ L d + 1 := (Nat.ceil_lt_add_one hLpos.le).le
    have hcast : (ℓ d : ℝ) = (⌈L d⌉₊ : ℝ) + (ℓA d : ℝ) := by simp [ℓ]
    have h1 : L d + 1 ≤ (1 + γ' / (1 + γ')) * L d := by linarith only [hL_up]
    have h2 : (1 + γ' / (1 + γ')) * L d = (1 + γ) * (Real.log (d : ℝ) / Real.log (R d)) := by
      dsimp only [L, γ']
      field_simp [(show (0 : ℝ) < 1 + γ / 2 by linarith only [hγ]).ne']
      ring
    linarith only [hceil, hcast, h1, h2]
  rw [hlogR_eq]
  exact (Nat.cast_le.mpr hbound).trans hℓ_le_target

/-- **Star forest cooperative list coloring upper bound** (Bradshaw, Section 3):
$$\ell_{\mathcal S}(d) \le (1 + o(1)) \frac{\log d}{\log \log d}.$$ -/
theorem coopListColoringNum_starForestClass_upper_bound :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum starForestClass d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  have hlogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun d : ℕ ↦ (coopListColoringNum edgelessClass d : ℝ) / Real.log (d : ℝ))
      atTop (𝓝 0) := by
    simp_rw [coopListColoringNum_edgelessClass, Nat.cast_one]
    exact tendsto_const_nhds.div_atTop hlogd_atTop
  have hBt : Tendsto (fun d : ℕ ↦ ((coopListColoringNum edgelessClass d * 1 : ℕ) : ℝ) /
      Real.log (d : ℝ)) atTop (𝓝 0) := by
    simpa [mul_one] using hA
  have hpart_bound := coopListColoringNum_partition_lemma isGraphClass_edgelessClass
    isGraphClass_edgelessClass (fun _ ↦ 1) (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall hasBoundedBipartition_starForestClass) hA hBt (γ / 2) (half_pos hγ)
  have hdiv_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
      atTop atTop := tendsto_div_log_atTop.comp hlogd_atTop
  filter_upwards [hpart_bound, hdiv_atTop.eventually (eventually_ge_atTop (2 / γ))] with d hd hdiv
  simp only [coopListColoringNum_edgelessClass, mul_one, Nat.cast_one, Real.log_one, sub_zero] at hd
  have h1 : 1 ≤ (γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ γ / 2)
    rwa [show γ / 2 * (2 / γ) = 1 by field_simp [hγ.ne']] at hmul
  linarith

/-- **Star forest cooperative coloring upper bound**:
$$m_{\mathcal S}(d) \le (1 + o(1)) \frac{\log d}{\log \log d}.$$ -/
theorem coopColoringNum_starForestClass_upper_bound :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopColoringNum starForestClass d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  filter_upwards [coopListColoringNum_starForestClass_upper_bound γ hγ] with d hd
  exact (Nat.cast_le.mpr
    (coopColoringNum_le_coopListColoringNum isGraphClass_starForestClass d)).trans hd

end AsymptoticPartition

end Papers.arxiv_2204_10968
