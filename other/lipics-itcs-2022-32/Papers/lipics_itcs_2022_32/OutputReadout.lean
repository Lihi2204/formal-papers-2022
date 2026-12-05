module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_32.Jukna
public import Papers.lipics_itcs_2022_32.UniversalEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Output Preimages, Covering Families, and Transducer Circuit Pipeline

This module formalizes Section 3.4 (Definitions 23 and 25, Lemmas 24 and 26) and the modular
Steps 1–4 circuit construction used in Theorem 27 of Bund, Lenzen, and Medina
("Small Hazard-Free Transducers", LIPIcs ITCS 2022, DOI: 10.4230/LIPIcs.ITCS.2022.32):

- **Definition 23 & Lemma 24**: Output preimages `outputPreimage` and direct readout of the
  encoded state vector when `|A_{σ,j}| ≤ 2^k`.
- **Definition 25 & Lemma 26**: Covering families `preimageCover` of size-`2^k` subsets of
  `A_{σ,j}` and hazard-free output computation for arbitrary transducers.
- **Steps 1–4 Circuit Pipeline**: Constant-vector gadgets, Steps 1–3 shared state-vector
  pipeline (`statesCircuit`), Step 4 output-deduplicated readout circuits (`step4SingleCircuit`
  and `step4SingleCircuitSmall`), the dedicated `n = 1` circuit (`transducerCircuitOne`), and
  the assembled `n ≥ 2` circuit (`assembleTransducer`).
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-! ### Superposition and Kleene `Finset.sup` Helpers -/

/-- Superposition over a constant function on a nonempty finset returns that constant value. -/
theorem superposeFamily_const {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (v : KleeneVal) :
    superposeFamily I (fun _ ↦ v) = v := by
  cases v with
  | true =>
    rw [superposeFamily_eq_true_iff hI]
    intro _ _
    rfl
  | false =>
    rw [superposeFamily_eq_false_iff hI]
    intro _ _
    rfl
  | unknown =>
    rw [superposeFamily_eq_unknown_iff hI]
    obtain ⟨i, hi⟩ := hI
    exact ⟨⟨i, hi, by decide⟩, ⟨i, hi, by decide⟩⟩

/-- Superposition over a Cartesian product `I ×ˢ J` factors with `J` on the outside and `I` on
the inside. -/
theorem superposeFamily_product_swap {ι₁ ι₂ : Type*} {I : Finset ι₁} {J : Finset ι₂}
    (hI : I.Nonempty) (hJ : J.Nonempty) (f : ι₁ → ι₂ → KleeneVal) :
    superposeFamily (I ×ˢ J) (fun p ↦ f p.1 p.2) =
      superposeFamily J (fun j ↦ superposeFamily I (fun i ↦ f i j)) := by
  have hIJ : (I ×ˢ J).Nonempty := hI.product hJ
  have htrue :
      superposeFamily (I ×ˢ J) (fun p ↦ f p.1 p.2) = .true ↔
      superposeFamily J (fun j ↦ superposeFamily I (fun i ↦ f i j)) = .true := by
    rw [superposeFamily_eq_true_iff hIJ, superposeFamily_eq_true_iff hJ]
    simp only [superposeFamily_eq_true_iff hI, Finset.mem_product, Prod.forall]
    exact ⟨fun h j hj i hi ↦ h i j ⟨hi, hj⟩, fun h i j ⟨hi, hj⟩ ↦ h j hj i hi⟩
  have hfalse :
      superposeFamily (I ×ˢ J) (fun p ↦ f p.1 p.2) = .false ↔
      superposeFamily J (fun j ↦ superposeFamily I (fun i ↦ f i j)) = .false := by
    rw [superposeFamily_eq_false_iff hIJ, superposeFamily_eq_false_iff hJ]
    simp only [superposeFamily_eq_false_iff hI, Finset.mem_product, Prod.forall]
    exact ⟨fun h j hj i hi ↦ h i j ⟨hi, hj⟩, fun h i j ⟨hi, hj⟩ ↦ h j hj i hi⟩
  cases hL : superposeFamily (I ×ˢ J) (fun p ↦ f p.1 p.2) <;>
    cases hR : superposeFamily J (fun j ↦ superposeFamily I (fun i ↦ f i j))
  · rfl
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · rfl
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mpr hR) (by rw [hL]; decide)
  · exact absurd (hfalse.mpr hR) (by rw [hL]; decide)
  · rfl

/-- `Finset.sup` in Kleene logic equals `.true` iff some element evaluates to `.true`. -/
theorem finset_sup_kleene_eq_true_iff {ι : Type*} (I : Finset ι) (f : ι → KleeneVal) :
    I.sup f = .true ↔ ∃ i ∈ I, f i = .true := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    decide
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    have hsup : ∀ u v : KleeneVal, u ⊔ v = .true ↔ u = .true ∨ v = .true := by
      intro u v
      cases u <;> cases v <;> decide
    rw [hsup, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- `Finset.sup` in Kleene logic equals `.false` iff every element evaluates to `.false`. -/
theorem finset_sup_kleene_eq_false_iff {ι : Type*} (I : Finset ι) (f : ι → KleeneVal) :
    I.sup f = .false ↔ ∀ i ∈ I, f i = .false := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    have hsup : ∀ u v : KleeneVal, u ⊔ v = .false ↔ u = .false ∧ v = .false := by
      intro u v
      cases u <;> cases v <;> decide
    rw [hsup, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-! ### Definition 23, Lemma 24, Definition 25, and Lemma 26 -/

/-- Preimage of `true` for a single-bit state/symbol output function `g : S → B^ℓ → B` at symbol
`σ`: `A_{g, σ} = {s ∈ S | g s σ = true}`. -/
def bitPreimage {S : Type*} [Fintype S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (σ : Cslib.BitString ℓ) : Finset S :=
  Finset.univ.filter fun s ↦ g s σ = true

/-- Membership characterization for `bitPreimage`. -/
@[simp]
theorem mem_bitPreimage_iff {S : Type*} [Fintype S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (σ : Cslib.BitString ℓ) (s : S) :
    s ∈ bitPreimage g σ ↔ g s σ = true := by
  simp [bitPreimage]

/-- **Definition 23 (Output Preimage `A_{σ, j}`)**: Set of states `s ∈ S` for which the `j`-th
output bit of `T.out s σ` is `1`. -/
def outputPreimage {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (σ : Cslib.BitString ℓ) (j : Fin m) : Finset S :=
  bitPreimage (fun s τ ↦ T.out s τ j) σ

/-- Membership characterization for `outputPreimage`. -/
@[simp]
theorem mem_outputPreimage_iff {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (σ : Cslib.BitString ℓ) (j : Fin m) (s : S) :
    s ∈ outputPreimage T σ j ↔ T.out s σ j = true := by
  simp [outputPreimage]

/-- Single-bit form of Lemma 24: when `|bitPreimage g σ| ≤ 2^k` for every `σ ∈ B^ℓ`, the output
superposition equals reading the `A_{g, σ}`-coordinate of the superposed state vector and
superposing over `σ ∈ In'`. -/
theorem lemma_24_bit {S : Type*} [Fintype S] [DecidableEq S] {k ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool)
    {S' : Finset S} {In' : Finset (Cslib.BitString ℓ)}
    (hS' : S'.Nonempty) (hIn' : In'.Nonempty)
    (hsmall : ∀ σ, (bitPreimage g σ).card ≤ 2 ^ k) :
    superposeFamily (S' ×ˢ In') (fun p ↦ Value.ofBool (g p.1 p.2)) =
      superposeFamily In' (fun σ ↦
        superposeFamily S' (fun s ↦
          Value.ofBool (stateVec (2 ^ k) s ⟨bitPreimage g σ, hsmall σ⟩ ()))) := by
  refine (superposeFamily_product_swap hS' hIn' (fun s σ ↦ Value.ofBool (g s σ))).trans ?_
  refine superposeFamily_congr fun σ _ ↦ superposeFamily_congr fun s _ ↦ ?_
  congr 1
  cases hg : g s σ
  · exact ((stateVec_eq_false_iff (2 ^ k) s ⟨bitPreimage g σ, hsmall σ⟩).mpr
      (by simp [mem_bitPreimage_iff, hg])).symm
  · exact ((stateVec_eq_true_iff (2 ^ k) s ⟨bitPreimage g σ, hsmall σ⟩).mpr
      ((mem_bitPreimage_iff g σ s).mpr hg)).symm

/-- **Lemma 24 (Small-Preimage Output Readout)**: For a transducer `T`, if `|A_{σ, j}| ≤ 2^k` for
all `σ ∈ B^ℓ`, then for nonempty `S' ⊆ S` and `In' ⊆ B^ℓ`,
`*_{(s, σ) ∈ S' × In'} T.out(s, σ)_j = *_{σ ∈ In'} (*_{s ∈ S'} (e^(s))_{A_{σ, j}})`. -/
theorem lemma_24 {S : Type*} [Fintype S] [DecidableEq S] {k ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (j : Fin m)
    {S' : Finset S} {In' : Finset (Cslib.BitString ℓ)}
    (hS' : S'.Nonempty) (hIn' : In'.Nonempty)
    (hsmall : ∀ σ, (outputPreimage T σ j).card ≤ 2 ^ k) :
    superposeFamily (S' ×ˢ In') (fun p ↦ Value.ofBool (T.out p.1 p.2 j)) =
      superposeFamily In' (fun σ ↦
        superposeFamily S' (fun s ↦
          Value.ofBool (stateVec (2 ^ k) s ⟨outputPreimage T σ j, hsmall σ⟩ ()))) :=
  lemma_24_bit (fun s σ ↦ T.out s σ j) hS' hIn' hsmall

/-- Covering family `C_{g, k, σ} ⊆ P_{2^k}(S)` of subsets of `bitPreimage g σ`: equal to
`{bitPreimage g σ}` if `|bitPreimage g σ| ≤ 2^k`, and to all `2^k`-element subsets of
`bitPreimage g σ` otherwise. -/
def bitPreimageCover {S : Type*} [Fintype S] [DecidableEq S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (k : ℕ) (σ : Cslib.BitString ℓ) :
    Finset (BoundedPowerset S (2 ^ k)) :=
  if h : (bitPreimage g σ).card ≤ 2 ^ k then
    {⟨bitPreimage g σ, h⟩}
  else
    Finset.univ.filter fun B : BoundedPowerset S (2 ^ k) ↦
      B.val ⊆ bitPreimage g σ ∧ B.val.card = 2 ^ k

/-- **Definition 25 (Covering Family `C_{σ, j}`)**: For a transducer `T`, `k : ℕ`, symbol `σ`, and
output bit `j`, the covering family `C_{σ, j} ⊆ P_{2^k}(S)` of `outputPreimage T σ j`. -/
def preimageCover {S : Type*} [Fintype S] [DecidableEq S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (k : ℕ) (σ : Cslib.BitString ℓ) (j : Fin m) :
    Finset (BoundedPowerset S (2 ^ k)) :=
  bitPreimageCover (fun s τ ↦ T.out s τ j) k σ

/-- Every `B ∈ bitPreimageCover g k σ` is a subset of `bitPreimage g σ`. -/
theorem bitPreimageCover_subset {S : Type*} [Fintype S] [DecidableEq S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (k : ℕ) (σ : Cslib.BitString ℓ)
    {B : BoundedPowerset S (2 ^ k)} (hB : B ∈ bitPreimageCover g k σ) :
    B.val ⊆ bitPreimage g σ := by
  unfold bitPreimageCover at hB
  split_ifs at hB with h
  · rw [Finset.mem_singleton] at hB
    rw [hB]
  · rw [Finset.mem_filter] at hB
    exact hB.2.1

/-- Any subset `U ⊆ bitPreimage g σ` of cardinality at most `2^k` is contained in some
`B ∈ bitPreimageCover g k σ`. -/
theorem exists_mem_bitPreimageCover_of_subset {S : Type*} [Fintype S] [DecidableEq S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (k : ℕ) (σ : Cslib.BitString ℓ)
    {U : Finset S} (hU_sub : U ⊆ bitPreimage g σ) (hU_card : U.card ≤ 2 ^ k) :
    ∃ B ∈ bitPreimageCover g k σ, U ⊆ B.val := by
  unfold bitPreimageCover
  split_ifs with h
  · exact ⟨⟨bitPreimage g σ, h⟩, Finset.mem_singleton_self _, hU_sub⟩
  · have hlt : 2 ^ k < (bitPreimage g σ).card := Nat.lt_of_not_ge h
    have hdiff_card : 2 ^ k - U.card ≤ (bitPreimage g σ \ U).card := by
      rw [Finset.card_sdiff_of_subset hU_sub]
      omega
    obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdiff_card
    have hdisj : Disjoint U D :=
      Finset.disjoint_of_subset_right hD_sub disjoint_sdiff_self_right
    have hUD_card : (U ∪ D).card = 2 ^ k := by
      rw [Finset.card_union_of_disjoint hdisj, hD_card]
      omega
    have hUD_sub : U ∪ D ⊆ bitPreimage g σ :=
      Finset.union_subset hU_sub (hD_sub.trans Finset.sdiff_subset)
    refine ⟨⟨U ∪ D, le_of_eq hUD_card⟩, ?_, Finset.subset_union_left⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hUD_sub, hUD_card⟩

/-- `bitPreimageCover g k σ` is always nonempty. -/
theorem bitPreimageCover_nonempty {S : Type*} [Fintype S] [DecidableEq S] {ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (k : ℕ) (σ : Cslib.BitString ℓ) :
    (bitPreimageCover g k σ).Nonempty := by
  obtain ⟨B, hB, _⟩ := exists_mem_bitPreimageCover_of_subset g k σ (Finset.empty_subset _)
    (Nat.zero_le _)
  exact ⟨B, hB⟩

/-- Pointwise core of Lemma 26: for fixed `σ` and nonempty `S'` with `|S'| ≤ 2^k`, taking the
Kleene OR over `B ∈ bitPreimageCover g k σ` of `(*_{s ∈ S'} (e^(s))_B)` equals
`*_{s ∈ S'} g(s, σ)`. -/
theorem lemma_26_pointwise {S : Type*} [Fintype S] [DecidableEq S] {k ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool) (σ : Cslib.BitString ℓ)
    {S' : Finset S} (hS' : S'.Nonempty) (hS'_card : S'.card ≤ 2 ^ k) :
    (bitPreimageCover g k σ).sup
      (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))) =
    superposeFamily S' (fun s ↦ Value.ofBool (g s σ)) := by
  have htrue :
      (bitPreimageCover g k σ).sup
        (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))) = .true ↔
      superposeFamily S' (fun s ↦ Value.ofBool (g s σ)) = .true := by
    rw [finset_sup_kleene_eq_true_iff, superposeFamily_eq_true_iff hS']
    simp only [superposeFamily_eq_true_iff hS', ofBool_eq_true_iff, stateVec_eq_true_iff]
    constructor
    · rintro ⟨B, hB, hall⟩ s hs
      exact (mem_bitPreimage_iff g σ s).mp (bitPreimageCover_subset g k σ hB (hall s hs))
    · intro hall
      have hsub : S' ⊆ bitPreimage g σ := fun s hs ↦ (mem_bitPreimage_iff g σ s).mpr (hall s hs)
      obtain ⟨B, hB, hSB⟩ := exists_mem_bitPreimageCover_of_subset g k σ hsub hS'_card
      exact ⟨B, hB, fun s hs ↦ hSB hs⟩
  have hfalse :
      (bitPreimageCover g k σ).sup
        (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))) = .false ↔
      superposeFamily S' (fun s ↦ Value.ofBool (g s σ)) = .false := by
    rw [finset_sup_kleene_eq_false_iff, superposeFamily_eq_false_iff hS']
    simp only [superposeFamily_eq_false_iff hS', ofBool_eq_false_iff, stateVec_eq_false_iff]
    constructor
    · intro hall s hs
      cases hg : g s σ with
      | false => rfl
      | true =>
        exfalso
        have hsub : ({s} : Finset S) ⊆ bitPreimage g σ := by
          simpa [mem_bitPreimage_iff] using hg
        have h1 : ({s} : Finset S).card ≤ 2 ^ k := by simpa using Nat.one_le_two_pow (n := k)
        obtain ⟨B, hB, hmem⟩ := exists_mem_bitPreimageCover_of_subset g k σ hsub h1
        exact hall B hB s hs (hmem (Finset.mem_singleton_self s))
    · intro hall B hB s hs hsB
      have htrue_s : g s σ = true :=
        (mem_bitPreimage_iff g σ s).mp (bitPreimageCover_subset g k σ hB hsB)
      rw [hall s hs] at htrue_s
      exact Bool.false_ne_true htrue_s
  cases hL : (bitPreimageCover g k σ).sup
      (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ()))) <;>
    cases hR : superposeFamily S' (fun s ↦ Value.ofBool (g s σ))
  · rfl
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · rfl
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mpr hR) (by rw [hL]; decide)
  · exact absurd (hfalse.mpr hR) (by rw [hL]; decide)
  · rfl

/-- Single-bit form of Lemma 26. -/
theorem lemma_26_bit {S : Type*} [Fintype S] [DecidableEq S] {k ℓ : ℕ}
    (g : S → Cslib.BitString ℓ → Bool)
    {S' : Finset S} {In' : Finset (Cslib.BitString ℓ)}
    (hS' : S'.Nonempty) (hIn' : In'.Nonempty) (hS'_card : S'.card ≤ 2 ^ k) :
    superposeFamily (S' ×ˢ In') (fun p ↦ Value.ofBool (g p.1 p.2)) =
      superposeFamily In' (fun σ ↦
        (bitPreimageCover g k σ).sup
          (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ())))) := by
  refine (superposeFamily_product_swap hS' hIn' (fun s σ ↦ Value.ofBool (g s σ))).trans ?_
  exact superposeFamily_congr fun σ _ ↦ (lemma_26_pointwise g σ hS' hS'_card).symm

/-- **Lemma 26 (General Output Readout via Covering Families)**: For any transducer `T`, nonempty
`S' ⊆ S` with `|S'| ≤ 2^k`, and nonempty `In' ⊆ B^ℓ`,
`*_{(s, σ) ∈ S' × In'} T.out(s, σ)_j = *_{σ ∈ In'} (⋁_{B ∈ C_{σ, j}} *_{s ∈ S'} (e^(s))_B)`. -/
theorem lemma_26 {S : Type*} [Fintype S] [DecidableEq S] {k ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (j : Fin m)
    {S' : Finset S} {In' : Finset (Cslib.BitString ℓ)}
    (hS' : S'.Nonempty) (hIn' : In'.Nonempty) (hS'_card : S'.card ≤ 2 ^ k) :
    superposeFamily (S' ×ˢ In') (fun p ↦ Value.ofBool (T.out p.1 p.2 j)) =
      superposeFamily In' (fun σ ↦
        (preimageCover T k σ j).sup
          (fun B ↦ superposeFamily S' (fun s ↦ Value.ofBool (stateVec (2 ^ k) s B ())))) :=
  lemma_26_bit (fun s σ ↦ T.out s σ j) hS' hIn' hS'_card

/-! ### Circuit Building Blocks for Steps 1–4 -/

/-- A 2-gate constant generator outputting `(false, true)` regardless of its `n` inputs. -/
def constTwoCircuit (n : ℕ) : Circuit Boolean.signature n 2 :=
  Circuit.pi fun i : Fin 2 ↦
    Circuit.oneGate (σ := Boolean.signature) (.const (i.val == 1)) Fin.elim0

/-- Constant-vector circuit outputting `ofBoolVec v` using only `2` gates and depth `≤ 1`. -/
def constVecCircuit (n : ℕ) {p : ℕ} (v : Cslib.BitString p) :
    Circuit Boolean.signature n p :=
  (Circuit.wiring Boolean.signature fun j : Fin p ↦
    if v j then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩).comp (constTwoCircuit n)

/-- `constVecCircuit` uses exactly `2` gates. -/
theorem size_constVecCircuit (n : ℕ) {p : ℕ} (v : Cslib.BitString p) :
    (constVecCircuit n v).size = 2 := by
  simp only [constVecCircuit, constTwoCircuit, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_pi, Circuit.size_oneGate, Fin.sum_univ_two]

/-- `constVecCircuit` has depth at most `1`. -/
theorem depth_constVecCircuit_le (n : ℕ) {p : ℕ} (v : Cslib.BitString p) :
    (constVecCircuit n v).depth ≤ 1 := by
  unfold constVecCircuit constTwoCircuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, Nat.zero_add]
  refine Circuit.depth_pi_le _ fun i ↦ ?_
  rw [Circuit.depth_oneGate]

/-- Kleene evaluation of `constVecCircuit n v` outputs `ofBoolVec v`. -/
theorem eval_constVecCircuit_kleene (n : ℕ) {p : ℕ} (v : Cslib.BitString p)
    (x : TernaryString n) :
    (constVecCircuit n v).eval kleeneInterpretation x = ofBoolVec v := by
  funext j
  simp only [constVecCircuit, constTwoCircuit, Circuit.eval_comp, Circuit.eval_wiring,
    Function.comp_apply, Circuit.eval_pi, Circuit.eval_oneGate, kleeneInterpretation_const,
    ofBoolVec_apply]
  cases hv : v j <;> decide

/-- Constant-right-vector matrix-vector multiplication circuit computing `M ·_u c` for a fixed
Boolean vector `c : B^κ`. -/
def matVecConstCircuit {κ : ℕ} (c : Cslib.BitString κ) :
    Circuit Boolean.signature (κ * κ) κ :=
  (castCircuit rfl (Nat.mul_one κ) (matMulCircuit κ κ 1)).comp
    ((Circuit.wiring Boolean.signature id).append
      (constVecCircuit (κ * κ) fun p : Fin (κ * 1) ↦ c (finProdFinEquiv.symm p).1))

/-- Gate count of `matVecConstCircuit`. -/
theorem size_matVecConstCircuit {κ : ℕ} (hκ : 1 ≤ κ) (c : Cslib.BitString κ) :
    (matVecConstCircuit c).size = (2 * κ - 1) * κ + 2 := by
  simp only [matVecConstCircuit, Circuit.size_comp, size_castCircuit, size_matMulCircuit hκ,
    Circuit.size_append, Circuit.size_wiring, size_constVecCircuit, mul_one, zero_add]
  omega

/-- Depth bound of `matVecConstCircuit`. -/
theorem depth_matVecConstCircuit_le {κ : ℕ} (hκ : 1 ≤ κ) (c : Cslib.BitString κ) :
    (matVecConstCircuit c).depth ≤ Nat.clog 2 κ + 2 := by
  unfold matVecConstCircuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hd1 : (castCircuit rfl (Nat.mul_one κ) (matMulCircuit κ κ 1)).depth ≤ Nat.clog 2 κ + 1 :=
    (depth_castCircuit_le rfl (Nat.mul_one κ) _).trans (depth_matMulCircuit_le hκ)
  have hd2 : ((Circuit.wiring Boolean.signature id).append
      (constVecCircuit (κ * κ) fun p : Fin (κ * 1) ↦ c (finProdFinEquiv.symm p).1)).depth ≤ 1 := by
    refine (Circuit.depth_append_le _ _).trans ?_
    rw [Circuit.depth_wiring]
    exact max_le (Nat.zero_le 1) (depth_constVecCircuit_le _ _)
  omega

/-- Kleene evaluation of `matVecConstCircuit`. -/
theorem eval_matVecConstCircuit_kleene {κ : ℕ} (c : Cslib.BitString κ)
    (M : Matrix (Fin κ) (Fin κ) KleeneVal) (i : Fin κ) :
    (matVecConstCircuit c).eval kleeneInterpretation (packMatrix M) i =
      kleeneMatMul M (Matrix.of fun r (_ : Fin 1) ↦ Value.ofBool (c r)) i 0 := by
  unfold matVecConstCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring, eval_constVecCircuit_kleene]
  let V : Matrix (Fin κ) (Fin 1) KleeneVal := Matrix.of fun r (_ : Fin 1) ↦ Value.ofBool (c r)
  have hvec : ofBoolVec (fun p : Fin (κ * 1) ↦ c (finProdFinEquiv.symm p).1) = packMatrix V := by
    funext p
    simp only [ofBoolVec_apply, packMatrix_apply, V, Matrix.of_apply]
  rw [hvec, Function.comp_id, eval_castCircuit]
  have hcomp : Fin.append (packMatrix M) (packMatrix V) ∘ Fin.cast rfl =
      Fin.append (packMatrix M) (packMatrix V) := by
    funext t
    rfl
  rw [hcomp]
  have hev := congrFun (eval_matMulCircuit_kleene M V) (Fin.cast (Nat.mul_one κ).symm i)
  rw [hev, packMatrix_apply]
  have hpair : finProdFinEquiv.symm (Fin.cast (Nat.mul_one κ).symm i) = (i, (0 : Fin 1)) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hpair]

/-- Step 4 OR-tree gadget computing `C.sup (fun B ↦ v (e B))` over a subset `C ⊆ α`. -/
noncomputable def orCoverCircuit {α : Type*} {κ : ℕ}
    (e : α ≃ Fin κ) (C : Finset α) : Circuit Boolean.signature κ 1 :=
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  (orTreeCircuit C.card).comp (Circuit.wiring Boolean.signature fun i ↦ e (eC i).val)

/-- Gate count bound of `orCoverCircuit`. -/
theorem size_orCoverCircuit_le {α : Type*} {κ : ℕ}
    (e : α ≃ Fin κ) {C : Finset α} (hC : C.Nonempty) :
    (orCoverCircuit e C).size ≤ κ := by
  have hpos : 1 ≤ C.card := Finset.one_le_card.mpr hC
  have hle : C.card ≤ κ := by
    calc C.card = (C.map e.toEmbedding).card := (Finset.card_map e.toEmbedding).symm
      _ ≤ Fintype.card (Fin κ) := Finset.card_le_univ _
      _ = κ := Fintype.card_fin κ
  simp only [orCoverCircuit, Circuit.size_comp, size_orTreeCircuit hpos, Circuit.size_wiring]
  omega

/-- Depth bound of `orCoverCircuit`. -/
theorem depth_orCoverCircuit_le {α : Type*} {κ : ℕ}
    (e : α ≃ Fin κ) {C : Finset α} (hC : C.Nonempty) :
    (orCoverCircuit e C).depth ≤ Nat.clog 2 κ := by
  have hpos : 1 ≤ C.card := Finset.one_le_card.mpr hC
  have hle : C.card ≤ κ := by
    calc C.card = (C.map e.toEmbedding).card := (Finset.card_map e.toEmbedding).symm
      _ ≤ Fintype.card (Fin κ) := Finset.card_le_univ _
      _ = κ := Fintype.card_fin κ
  unfold orCoverCircuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, add_zero]
  exact (depth_orTreeCircuit_le hpos).trans (Nat.clog_mono_right 2 hle)

/-- Kleene evaluation of `orCoverCircuit`. -/
theorem eval_orCoverCircuit_kleene {α : Type*} {κ : ℕ}
    (e : α ≃ Fin κ) (C : Finset α) (v : TernaryString κ) :
    (orCoverCircuit e C).eval kleeneInterpretation v 0 = C.sup (fun B ↦ v (e B)) := by
  unfold orCoverCircuit
  rw [Circuit.eval_comp, Circuit.eval_wiring, eval_orTreeCircuit_kleene]
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    exact Finset.le_sup (f := fun B ↦ v (e B)) (eC i).property
  · refine Finset.sup_le fun B hB ↦ ?_
    have hmem : eC (eC.symm ⟨B, hB⟩) = ⟨B, hB⟩ := eC.apply_symm_apply ⟨B, hB⟩
    have hval : (eC (eC.symm ⟨B, hB⟩)).val = B := congrArg Subtype.val hmem
    calc v (e B) = v (e (eC (eC.symm ⟨B, hB⟩)).val) := by rw [hval]
      _ ≤ Finset.univ.sup (fun i ↦ v (e (eC i).val)) :=
          Finset.le_sup (f := fun i ↦ v (e (eC i).val)) (Finset.mem_univ _)

/-- Step 4 single-bit circuit (general case): takes `(v, σ) ∈ T^(κ + ℓ)` and computes
`*_{τ ∈ res σ} (⋁_{B ∈ C_{g, k, τ}} v (e B))`. -/
noncomputable def step4BitCircuit {S : Type*} [Fintype S] [DecidableEq S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool) :
    Circuit Boolean.signature (κ + ℓ) 1 :=
  let orLayer : Circuit Boolean.signature κ (2 ^ ℓ) :=
    Circuit.pi fun idx : Fin (2 ^ ℓ) ↦ orCoverCircuit e (bitPreimageCover g k (encodeBin idx))
  (mux1BitCircuit ℓ).comp (orLayer.parallel (Circuit.wiring Boolean.signature id))

/-- Gate count bound of `step4BitCircuit`. -/
theorem size_step4BitCircuit_le {S : Type*} [Fintype S] [DecidableEq S] {k ℓ κ : ℕ}
    (hκ : 1 ≤ κ) (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool) :
    (step4BitCircuit e g).size ≤ 7 * 2 ^ ℓ * κ := by
  simp only [step4BitCircuit, Circuit.size_comp, size_mux1BitCircuit, Circuit.size_parallel,
    Circuit.size_pi, Circuit.size_wiring]
  have hor : ∑ idx : Fin (2 ^ ℓ), (orCoverCircuit e (bitPreimageCover g k (encodeBin idx))).size ≤
      2 ^ ℓ * κ := by
    calc ∑ idx : Fin (2 ^ ℓ), (orCoverCircuit e (bitPreimageCover g k (encodeBin idx))).size
        ≤ ∑ _idx : Fin (2 ^ ℓ), κ :=
          Finset.sum_le_sum fun idx _ ↦ size_orCoverCircuit_le e (bitPreimageCover_nonempty g k _)
      _ = 2 ^ ℓ * κ := by simp [Finset.sum_const, smul_eq_mul]
  have h1 : 6 * (2 ^ ℓ - 1) ≤ 6 * 2 ^ ℓ * κ := by
    calc 6 * (2 ^ ℓ - 1) ≤ 6 * 2 ^ ℓ := Nat.mul_le_mul_left 6 (Nat.sub_le _ 1)
      _ ≤ 6 * 2 ^ ℓ * κ := Nat.le_mul_of_pos_right _ hκ
  have h7 : 6 * 2 ^ ℓ * κ + 2 ^ ℓ * κ = 7 * 2 ^ ℓ * κ := by ring
  omega

/-- Depth bound of `step4BitCircuit`. -/
theorem depth_step4BitCircuit_le {S : Type*} [Fintype S] [DecidableEq S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool) :
    (step4BitCircuit e g).depth ≤ 3 * ℓ + Nat.clog 2 κ := by
  unfold step4BitCircuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hd1 := depth_mux1BitCircuit_le ℓ
  have hd2 : ((Circuit.pi fun idx : Fin (2 ^ ℓ) ↦
      orCoverCircuit e (bitPreimageCover g k (encodeBin idx))).parallel
      (Circuit.wiring Boolean.signature (id : Fin ℓ → Fin ℓ))).depth ≤ Nat.clog 2 κ := by
    refine (depth_parallel_le _ _).trans ?_
    rw [Circuit.depth_wiring]
    exact max_le (Circuit.depth_pi_le _ fun idx ↦
      depth_orCoverCircuit_le e (bitPreimageCover_nonempty g k _)) (Nat.zero_le _)
  omega

/-- Kleene evaluation of `step4BitCircuit`. -/
theorem eval_step4BitCircuit_kleene {S : Type*} [Fintype S] [DecidableEq S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool)
    (v : TernaryString κ) (σ : TernaryString ℓ) :
    (step4BitCircuit e g).eval kleeneInterpretation (Fin.append v σ) 0 =
      superposeFamily (res σ) (fun τ ↦ (bitPreimageCover g k τ).sup (fun B ↦ v (e B))) := by
  unfold step4BitCircuit
  rw [Circuit.eval_comp, Circuit.eval_parallel, Circuit.eval_wiring]
  have hleft : Fin.append v σ ∘ Fin.castAdd ℓ = v := by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  have hright : (Fin.append v σ ∘ Fin.natAdd κ) ∘ id = σ := by
    funext i; simp only [Function.comp_apply, id_eq, Fin.append_right]
  rw [hleft, hright, eval_mux1BitCircuit_kleene]
  refine superposeFamily_congr fun τ _ ↦ ?_
  simp only [Circuit.eval_pi, eval_orCoverCircuit_kleene, encodeBin_decodeBin]

/-- Step 4 single-bit circuit (small-preimage case): when `|bitPreimage g τ| ≤ 2^k` for all `τ`,
wires directly into `mux1BitCircuit ℓ` with zero OR-trees. -/
noncomputable def step4BitCircuitSmall {S : Type*} [Fintype S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool)
    (hsmall : ∀ τ, (bitPreimage g τ).card ≤ 2 ^ k) :
    Circuit Boolean.signature (κ + ℓ) 1 :=
  let wireLayer : Circuit Boolean.signature κ (2 ^ ℓ) :=
    Circuit.wiring Boolean.signature fun idx : Fin (2 ^ ℓ) ↦
      e ⟨bitPreimage g (encodeBin idx), hsmall (encodeBin idx)⟩
  (mux1BitCircuit ℓ).comp (wireLayer.parallel (Circuit.wiring Boolean.signature id))

/-- Gate count bound of `step4BitCircuitSmall`. -/
theorem size_step4BitCircuitSmall_le {S : Type*} [Fintype S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool)
    (hsmall : ∀ τ, (bitPreimage g τ).card ≤ 2 ^ k) :
    (step4BitCircuitSmall e g hsmall).size ≤ 6 * 2 ^ ℓ := by
  simp only [step4BitCircuitSmall, Circuit.size_comp, size_mux1BitCircuit, Circuit.size_parallel,
    Circuit.size_wiring, zero_add]
  exact Nat.mul_le_mul_left 6 (Nat.sub_le _ 1)

/-- Depth bound of `step4BitCircuitSmall`. -/
theorem depth_step4BitCircuitSmall_le {S : Type*} [Fintype S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool)
    (hsmall : ∀ τ, (bitPreimage g τ).card ≤ 2 ^ k) :
    (step4BitCircuitSmall e g hsmall).depth ≤ 3 * ℓ := by
  unfold step4BitCircuitSmall
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hd2 : ((Circuit.wiring Boolean.signature fun idx : Fin (2 ^ ℓ) ↦
      e ⟨bitPreimage g (encodeBin idx), hsmall (encodeBin idx)⟩).parallel
      (Circuit.wiring Boolean.signature (id : Fin ℓ → Fin ℓ))).depth ≤ 0 := by
    refine (depth_parallel_le _ _).trans ?_
    simp [Circuit.depth_wiring]
  have hd1 := depth_mux1BitCircuit_le ℓ
  omega

/-- Kleene evaluation of `step4BitCircuitSmall`. -/
theorem eval_step4BitCircuitSmall_kleene {S : Type*} [Fintype S] {k ℓ κ : ℕ}
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (g : S → Cslib.BitString ℓ → Bool)
    (hsmall : ∀ τ, (bitPreimage g τ).card ≤ 2 ^ k)
    (v : TernaryString κ) (σ : TernaryString ℓ) :
    (step4BitCircuitSmall e g hsmall).eval kleeneInterpretation (Fin.append v σ) 0 =
      superposeFamily (res σ) (fun τ ↦ v (e ⟨bitPreimage g τ, hsmall τ⟩)) := by
  unfold step4BitCircuitSmall
  rw [Circuit.eval_comp, Circuit.eval_parallel, Circuit.eval_wiring, Circuit.eval_wiring]
  have hleft : Fin.append v σ ∘ Fin.castAdd ℓ = v := by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  have hright : (Fin.append v σ ∘ Fin.natAdd κ) ∘ id = σ := by
    funext i; simp only [Function.comp_apply, id_eq, Fin.append_right]
  rw [hleft, hright, eval_mux1BitCircuit_kleene]
  refine superposeFamily_congr fun τ _ ↦ ?_
  simp only [Function.comp_apply, encodeBin_decodeBin]

/-- Canonical index set of distinct single-bit output functions of `T`: keeps each `j : Fin m`
that is the minimum index computing its Boolean function `S → {0,1}^ℓ → {0,1}`. -/
def canonicalOutIdx {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦
    ∀ i : Fin m, (∀ s σ, T.out s σ i = T.out s σ j) → j.val ≤ i.val

/-- The canonical representative in `canonicalOutIdx T` computing the same output bit as `j`. -/
def outBitRep {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (j : Fin m) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ ∀ s σ, T.out s σ i = T.out s σ j).min'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun _ _ ↦ rfl⟩⟩

/-- `outBitRep T j` agrees with `j` on all states and input blocks. -/
theorem outBitRep_out {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (j : Fin m)
    (s : S) (σ : Cslib.BitString ℓ) :
    T.out s σ (outBitRep T j) = T.out s σ j := by
  have hmem : outBitRep T j ∈
      Finset.univ.filter fun i : Fin m ↦ ∀ s' σ', T.out s' σ' i = T.out s' σ' j :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 s σ

/-- `outBitRep T j` belongs to `canonicalOutIdx T`. -/
theorem outBitRep_mem {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (j : Fin m) :
    outBitRep T j ∈ canonicalOutIdx T := by
  rw [canonicalOutIdx, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
  have himem : i ∈ Finset.univ.filter fun k : Fin m ↦ ∀ s σ, T.out s σ k = T.out s σ j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun s σ ↦ (hi s σ).trans (outBitRep_out T j s σ)⟩
  exact Finset.min'_le _ i himem

/-- Cardinality of `canonicalOutIdx T` is bounded by `min m (2 ^ (|S| * 2^ℓ))`. -/
theorem card_canonicalOutIdx_le {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    (canonicalOutIdx T).card ≤ min m (2 ^ (Fintype.card S * 2 ^ ℓ)) := by
  classical
  refine le_min ?_ ?_
  · exact (Finset.card_le_univ _).trans (by simp)
  · have hinj : Function.Injective (fun j : canonicalOutIdx T ↦ fun s σ ↦ T.out s σ j.val) := by
      intro a b hab
      have ha := (Finset.mem_filter.mp a.property).2 b.val fun s σ ↦
        (congrFun (congrFun hab s) σ).symm
      have hb := (Finset.mem_filter.mp b.property).2 a.val fun s σ ↦
        congrFun (congrFun hab s) σ
      exact Subtype.ext (Fin.ext (le_antisymm ha hb))
    calc (canonicalOutIdx T).card
        = Fintype.card (canonicalOutIdx T) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (S → Cslib.BitString ℓ → Bool) := Fintype.card_le_of_injective _ hinj
      _ = (Fintype.card (Cslib.BitString ℓ → Bool)) ^ Fintype.card S := Fintype.card_fun
      _ = (2 ^ (2 ^ ℓ)) ^ Fintype.card S := by
          simp [Cslib.BitString, Fintype.card_bool]
      _ = 2 ^ (Fintype.card S * 2 ^ ℓ) := by rw [← pow_mul, mul_comm]

/-! ### Dedicated `n = 1` Transducer Circuit -/

/-- Dedicated hazard-free circuit for `n = 1`: evaluates each distinct output bit at fixed initial
state `T.s₀` via a 2-gate constant vector and `mux1BitCircuit ℓ`, then wires to all `m` outputs. -/
noncomputable def transducerCircuitOne {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    Circuit Boolean.signature (1 * ℓ) (1 * m) :=
  let eOut : canonicalOutIdx T ≃ Fin (canonicalOutIdx T).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (canonicalOutIdx T))
  let bitCirc (j : Fin m) : Circuit Boolean.signature ℓ 1 :=
    (mux1BitCircuit ℓ).comp
      ((constVecCircuit ℓ fun idx : Fin (2 ^ ℓ) ↦ T.out T.s₀ (encodeBin idx) j).append
        (Circuit.wiring Boolean.signature id))
  let core : Circuit Boolean.signature ℓ (canonicalOutIdx T).card :=
    Circuit.pi fun idx : Fin (canonicalOutIdx T).card ↦ bitCirc (eOut.symm idx).val
  let outWire : Circuit Boolean.signature (canonicalOutIdx T).card m :=
    Circuit.wiring Boolean.signature fun j : Fin m ↦
      eOut ⟨outBitRep T j, outBitRep_mem T j⟩
  castCircuit (one_mul ℓ).symm (one_mul m).symm (outWire.comp core)

/-- Correctness, gate count, and depth bounds for `transducerCircuitOne`. -/
theorem transducerCircuitOne_spec {S : Type*} [Fintype S] {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) :
    IsHazardFree (transducerCircuitOne T) (T.transcriptionBits 1) ∧
      (transducerCircuitOne T).size ≤ 8 * 2 ^ ℓ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) ∧
      (transducerCircuitOne T).depth ≤ 3 * ℓ + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHazardFree_iff]
    intro x
    funext p
    set j := (finProdFinEquiv.symm p).2
    have hp : p = finProdFinEquiv ((0 : Fin 1), j) :=
      (finProdFinEquiv.apply_symm_apply p).symm.trans
        (congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim _ _) rfl))
    rw [hp]
    have hcast_out : Fin.cast (one_mul m) (finProdFinEquiv ((0 : Fin 1), j)) = j := by
      apply Fin.ext
      simp [finProdFinEquiv]
    have hcast_in : x ∘ Fin.cast (one_mul ℓ).symm = unpackBlocks x 0 := by
      funext b
      simp only [Function.comp_apply, unpackBlocks_apply]
      exact congrArg x (Fin.ext (by simp [finProdFinEquiv]))
    have hev : (transducerCircuitOne T).eval kleeneInterpretation x
        (finProdFinEquiv ((0 : Fin 1), j)) =
        superposeFamily (res (unpackBlocks x 0)) (fun τ ↦ Value.ofBool (T.out T.s₀ τ j)) := by
      simp only [transducerCircuitOne, eval_castCircuit, Circuit.eval_comp, Circuit.eval_wiring,
        Function.comp_apply, hcast_out, Circuit.eval_pi, Equiv.symm_apply_apply,
        Circuit.eval_append, eval_constVecCircuit_kleene, Function.comp_id,
        eval_mux1BitCircuit_kleene, hcast_in]
      refine superposeFamily_congr fun τ _ ↦ ?_
      simp only [ofBoolVec_apply, encodeBin_decodeBin, outBitRep_out]
    rw [hev, hazardFreeExt_apply]
    apply superposeFamily_eq_of_image_eq (res_nonempty (unpackBlocks x 0)) (res_nonempty x)
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨y₀, hy₀⟩ := res_nonempty x
      obtain ⟨z, hz, hzi, _⟩ := res_block_independent x 0 hy₀ hτ
      refine ⟨z, hz, ?_⟩
      simp only [MealyMachine.transcriptionBits_apply, Fin.val_zero, MealyMachine.stateAt_zero, hzi]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨unpackBlocks y 0, ?_, ?_⟩
      · rw [mem_res_iff_infoLE]
        intro b
        simp only [unpackBlocks_apply]
        exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (0, b))
      · simp only [MealyMachine.transcriptionBits_apply, Fin.val_zero, MealyMachine.stateAt_zero]
  · have hcard := card_canonicalOutIdx_le T
    have hsz : (transducerCircuitOne T).size =
        (canonicalOutIdx T).card * (6 * (2 ^ ℓ - 1) + 2) := by
      simp only [transducerCircuitOne, size_castCircuit, Circuit.size_comp, Circuit.size_wiring,
        Circuit.size_pi, size_mux1BitCircuit, Circuit.size_append, size_constVecCircuit,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hsz]
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have h2 : 6 * (2 ^ ℓ - 1) + 2 ≤ 8 * 2 ^ ℓ := by omega
    calc (canonicalOutIdx T).card * (6 * (2 ^ ℓ - 1) + 2)
        ≤ min m (2 ^ (Fintype.card S * 2 ^ ℓ)) * (8 * 2 ^ ℓ) := Nat.mul_le_mul hcard h2
      _ = 8 * 2 ^ ℓ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) := by ring
  · unfold transducerCircuitOne
    refine (depth_castCircuit_le _ _ _).trans ?_
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.zero_add]
    refine Circuit.depth_pi_le _ fun idx ↦ ?_
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine Nat.add_le_add (depth_mux1BitCircuit_le ℓ) ?_
    refine (Circuit.depth_append_le _ _).trans ?_
    rw [Circuit.depth_wiring]
    exact max_le (depth_constVecCircuit_le _ _) (Nat.zero_le 1)

/-! ### Steps 1–3 Shared Pipeline (`statesCircuit`) -/

/-- Shared Steps 1–3 pipeline: given `n` input blocks of `ℓ` bits, computes the `n` encoded
state vectors entering steps `0, ..., n - 1` (with `e^(s₀)` at step `0` and
`(M_{x_{r-1}} ·_u ... ·_u M_{x_0}) ·_u e^(s₀)` at step `r ≥ 1`). -/
noncomputable def statesCircuit {S : Type*} [DecidableEq S] {k ℓ m κ : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (n : ℕ) :
    Circuit Boolean.signature (n * ℓ) (n * κ) :=
  let mBits : Cslib.BitString ℓ → Cslib.BitString (κ * κ) :=
    fun σ ↦ packMatrix (Matrix.reindex e e (universalMatrix (2 ^ k) (fun s ↦ T.trans s σ)))
  let e0Bits : Cslib.BitString κ := fun i ↦ stateVec (2 ^ k) T.s₀ (e.symm i) ()
  let step1 : Circuit Boolean.signature (n * ℓ) (n * (κ * κ)) :=
    piBlocks fun r : Fin n ↦
      (juknaMultiCircuit ℓ (κ * κ) mBits).comp
        (Circuit.wiring Boolean.signature fun b : Fin ℓ ↦ finProdFinEquiv (r, b))
  let step2 : Circuit Boolean.signature (n * (κ * κ)) (n * (κ * κ)) :=
    prefixMatMulCircuit κ n
  let step3 : Circuit Boolean.signature (n * (κ * κ)) (n * κ) :=
    piBlocks fun r : Fin n ↦
      match r with
      | ⟨0, _⟩ => constVecCircuit (n * (κ * κ)) e0Bits
      | ⟨i + 1, hi⟩ =>
        (matVecConstCircuit e0Bits).comp
          (Circuit.wiring Boolean.signature fun p : Fin (κ * κ) ↦
            finProdFinEquiv (⟨i, Nat.lt_of_succ_lt hi⟩, p))
  step3.comp (step2.comp step1)

/-- Kleene evaluation invariant of Steps 1–3 (`statesCircuit`) for `unknownCount x ≤ k`. -/
theorem statesCircuit_eval {S : Type*} [DecidableEq S] {k ℓ m κ n : ℕ}
    (hℓ : 1 ≤ ℓ) (hκ : 1 ≤ κ)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (x : TernaryString (n * ℓ)) (hx : unknownCount x ≤ k)
    (r : Fin n) (B : BoundedPowerset S (2 ^ k)) :
    unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r (e B) =
      superposeFamily (res x)
        (fun y ↦ Value.ofBool
          (stateVec (2 ^ k) (T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt)) B ())) := by
  have _ : Finite S := Finite.of_injective
    (fun s : S ↦ e ⟨{s}, by simp [Nat.one_le_two_pow]⟩)
    (fun s₁ s₂ h ↦ Finset.singleton_injective
      (congrArg Subtype.val (e.injective h)))
  cases nonempty_fintype S
  let mBits : Cslib.BitString ℓ → Cslib.BitString (κ * κ) :=
    fun σ ↦ packMatrix (Matrix.reindex e e (universalMatrix (2 ^ k) (fun s ↦ T.trans s σ)))
  let e0Bits : Cslib.BitString κ := fun i ↦ stateVec (2 ^ k) T.s₀ (e.symm i) ()
  let Mgen : Fin n → Matrix (BoundedPowerset S (2 ^ k)) (BoundedPowerset S (2 ^ k)) KleeneVal :=
    fun j ↦ superposeMatGen (res (unpackBlocks x j))
      (fun σ ↦ universalMatrix (2 ^ k) (fun s ↦ T.trans s σ))
  let Mfin : Fin n → Matrix (Fin κ) (Fin κ) KleeneVal :=
    fun j ↦ Matrix.reindex e e (Mgen j)
  let step1 : Circuit Boolean.signature (n * ℓ) (n * (κ * κ)) :=
    piBlocks fun j : Fin n ↦
      (juknaMultiCircuit ℓ (κ * κ) mBits).comp
        (Circuit.wiring Boolean.signature fun b : Fin ℓ ↦ finProdFinEquiv (j, b))
  have hstep1 : step1.eval kleeneInterpretation x =
      packBlocks (fun j ↦ packMatrix (Mfin j)) := by
    funext p
    set j := (finProdFinEquiv.symm p).1
    set q := (finProdFinEquiv.symm p).2
    have hp : p = finProdFinEquiv (j, q) := by
      rw [← finProdFinEquiv.apply_symm_apply p]
    rw [hp]
    simp only [step1, eval_piBlocks, Circuit.eval_comp, Circuit.eval_wiring, packBlocks_apply,
      Equiv.symm_apply_apply]
    have hwire : x ∘ (fun b : Fin ℓ ↦ finProdFinEquiv (j, b)) = unpackBlocks x j := by
      funext b
      simp only [Function.comp_apply, unpackBlocks_apply]
    rw [hwire]
    have hhf := (isHazardFree_iff _ _).mp (juknaMultiCircuit_spec hℓ mBits).1 (unpackBlocks x j)
    rw [congrFun hhf q, hazardFreeExt_apply]
    simp only [mBits, packMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Mfin, Mgen,
      superposeMatGen_apply]
  have hstep2 : ∀ i : Fin n,
      unpackBlocks ((prefixMatMulCircuit κ n).eval kleeneInterpretation
        (step1.eval kleeneInterpretation x)) i =
      packMatrix (Matrix.reindex e e (prefixMatProdGen Mgen i)) := by
    intro i
    rw [hstep1]
    have hcor := (corollary_22 (n := n) hκ).1 Mfin i
    rw [← prefixMatProdGen_reindex e Mgen i] at hcor
    rw [← hcor, packMatrix_unpackMatrix]
  unfold statesCircuit
  rw [unpackBlocks_apply, Circuit.eval_comp, Circuit.eval_comp]
  change (piBlocks _).eval kleeneInterpretation
    ((prefixMatMulCircuit κ n).eval kleeneInterpretation (step1.eval kleeneInterpretation x))
    (finProdFinEquiv (r, e B)) = _
  rw [eval_piBlocks]
  rcases r with ⟨r, hr⟩
  cases r with
  | zero =>
    dsimp only
    rw [eval_constVecCircuit_kleene]
    simp only [ofBoolVec_apply, Equiv.symm_apply_apply, MealyMachine.stateAt_zero]
    symm
    exact superposeFamily_const (res_nonempty x) _
  | succ i =>
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_wiring]
    have hblk : ((prefixMatMulCircuit κ n).eval kleeneInterpretation
        (step1.eval kleeneInterpretation x)) ∘
        (fun p : Fin (κ * κ) ↦ finProdFinEquiv (⟨i, Nat.lt_of_succ_lt hr⟩, p)) =
        packMatrix (Matrix.reindex e e
          (prefixMatProdGen Mgen ⟨i, Nat.lt_of_succ_lt hr⟩)) := by
      funext p
      have := congrFun (hstep2 ⟨i, Nat.lt_of_succ_lt hr⟩) p
      simpa only [Function.comp_apply, unpackBlocks_apply] using this
    rw [hblk, eval_matVecConstCircuit_kleene]
    let eUnit : Unit ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun t ↦ Subsingleton.elim _ _ }
    have hvec_eq : (Matrix.of fun row (_ : Fin 1) ↦ Value.ofBool (e0Bits row)) =
        Matrix.reindex e eUnit ((stateVec (2 ^ k) T.s₀).map Value.ofBool) := by
      ext row col
      simp only [Matrix.of_apply, e0Bits, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply]
    rw [hvec_eq, ← kleeneMatMulGen_reindex e e eUnit]
    have hinv := prefixMatProdGen_mul_stateVec T x hx ⟨i, Nat.lt_of_succ_lt hr⟩
    have hinv_entry := congrFun (congrFun hinv B) ()
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    simpa only [superposeMatGen_apply] using hinv_entry

/-- Size and depth bounds for `statesCircuit`. -/
theorem statesCircuit_size_depth {S : Type*} [DecidableEq S] {k ℓ m κ n : ℕ}
    (hℓ : 1 ≤ ℓ) (hκ : 2 ≤ κ)
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) :
    ((statesCircuit T e n).size : ℝ) ≤
      (48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 + 6 * (κ : ℝ) ^ 3) * (n : ℝ) ∧
    (statesCircuit T e n).depth ≤
      (Nat.clog 2 κ + 2) + 2 * Nat.clog 2 n * (Nat.clog 2 κ + 1) + (3 * ℓ + 1) := by
  have hκ1 : 1 ≤ κ := by omega
  let mBits : Cslib.BitString ℓ → Cslib.BitString (κ * κ) :=
    fun σ ↦ packMatrix (Matrix.reindex e e (universalMatrix (2 ^ k) (fun s ↦ T.trans s σ)))
  let e0Bits : Cslib.BitString κ := fun i ↦ stateVec (2 ^ k) T.s₀ (e.symm i) ()
  let step1 : Circuit Boolean.signature (n * ℓ) (n * (κ * κ)) :=
    piBlocks fun r : Fin n ↦
      (juknaMultiCircuit ℓ (κ * κ) mBits).comp
        (Circuit.wiring Boolean.signature fun b : Fin ℓ ↦ finProdFinEquiv (r, b))
  let step2 : Circuit Boolean.signature (n * (κ * κ)) (n * (κ * κ)) :=
    prefixMatMulCircuit κ n
  let step3 : Circuit Boolean.signature (n * (κ * κ)) (n * κ) :=
    piBlocks fun r : Fin n ↦
      match r with
      | ⟨0, _⟩ => constVecCircuit (n * (κ * κ)) e0Bits
      | ⟨i + 1, hi⟩ =>
        (matVecConstCircuit e0Bits).comp
          (Circuit.wiring Boolean.signature fun p : Fin (κ * κ) ↦
            finProdFinEquiv (⟨i, Nat.lt_of_succ_lt hi⟩, p))
  have hs1_nat : step1.size * ℓ ≤ 48 * 2 ^ ℓ * (κ * κ) * n := by
    have hsz : step1.size = n * (juknaMultiCircuit ℓ (κ * κ) mBits).size := by
      simp only [step1, size_piBlocks, Circuit.size_comp, Circuit.size_wiring, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsz]
    calc n * (juknaMultiCircuit ℓ (κ * κ) mBits).size * ℓ
        = (juknaMultiCircuit ℓ (κ * κ) mBits).size * ℓ * n := by ring
      _ ≤ 48 * 2 ^ ℓ * (κ * κ) * n :=
          Nat.mul_le_mul_right n (juknaMultiCircuit_spec hℓ mBits).2.1
  have hs1 : (step1.size : ℝ) ≤ 48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 * (n : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [show 48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2 * (n : ℝ) =
        (48 * (2 ^ ℓ : ℝ) * ((κ : ℝ) * (κ : ℝ)) * (n : ℝ)) / (ℓ : ℝ) by ring]
    rw [le_div_iff₀ hℓ_pos]
    exact_mod_cast hs1_nat
  have hs2_nat : step2.size ≤ 4 * κ ^ 3 * n := by
    have hcor := (corollary_22 (n := n) hκ1).2.1
    calc step2.size ≤ 2 * (n - 1) * ((2 * κ - 1) * κ * κ) := hcor
      _ ≤ 2 * n * ((2 * κ) * κ * κ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le n 1))
            (Nat.mul_le_mul_right κ (Nat.mul_le_mul_right κ (Nat.sub_le _ 1)))
      _ = 4 * κ ^ 3 * n := by ring
  have hs3_nat : step3.size ≤ 2 * κ ^ 3 * n := by
    have hblock : ∀ r : Fin n,
        (match r with
          | ⟨0, _⟩ => constVecCircuit (n * (κ * κ)) e0Bits
          | ⟨i + 1, hi⟩ =>
            (matVecConstCircuit e0Bits).comp
              (Circuit.wiring Boolean.signature fun p : Fin (κ * κ) ↦
                finProdFinEquiv (⟨i, Nat.lt_of_succ_lt hi⟩, p))).size ≤ 2 * κ ^ 3 := by
      rintro ⟨r, hr⟩
      cases r with
      | zero =>
        rw [size_constVecCircuit]
        have : 8 ≤ κ ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ κ ^ 3 := Nat.pow_le_pow_left hκ 3
        omega
      | succ i =>
        simp only [Circuit.size_comp, size_matVecConstCircuit hκ1, Circuit.size_wiring, zero_add]
        have h1 : (2 * κ - 1) * κ ≤ 2 * κ * κ := Nat.mul_le_mul_right κ (Nat.sub_le (2 * κ) 1)
        have hsq : 4 ≤ κ * κ := Nat.mul_le_mul hκ hκ
        have h2 : 2 * (κ * κ) + 2 ≤ 2 * κ ^ 3 := by
          have hcube : 2 * (κ * κ) * 2 ≤ 2 * (κ * κ) * κ := Nat.mul_le_mul_left _ hκ
          have hpow : 2 * (κ * κ) * κ = 2 * κ ^ 3 := by ring
          omega
        have hassoc : 2 * κ * κ = 2 * (κ * κ) := by ring
        omega
    calc step3.size
        = ∑ r : Fin n, _ := size_piBlocks _
      _ ≤ ∑ _r : Fin n, (2 * κ ^ 3) := Finset.sum_le_sum fun r _ ↦ hblock r
      _ = 2 * κ ^ 3 * n := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  constructor
  · have htot : (statesCircuit T e n).size = step1.size + step2.size + step3.size := by
      change (step3.comp (step2.comp step1)).size = step1.size + step2.size + step3.size
      simp only [Circuit.size_comp]
    rw [htot]
    push_cast
    have hs2 : (step2.size : ℝ) ≤ 4 * (κ : ℝ) ^ 3 * (n : ℝ) := by exact_mod_cast hs2_nat
    have hs3 : (step3.size : ℝ) ≤ 2 * (κ : ℝ) ^ 3 * (n : ℝ) := by exact_mod_cast hs3_nat
    set B : ℝ := 48 * (2 ^ ℓ : ℝ) / (ℓ : ℝ) * (κ : ℝ) ^ 2
    linarith
  · have hd1 : step1.depth ≤ 3 * ℓ + 1 := by
      refine depth_piBlocks_le _ fun r ↦ ?_
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [Circuit.depth_wiring, add_zero]
      exact (juknaMultiCircuit_spec hℓ mBits).2.2
    have hd2 : step2.depth ≤ 2 * Nat.clog 2 n * (Nat.clog 2 κ + 1) :=
      (corollary_22 (n := n) hκ1).2.2
    have hd3 : step3.depth ≤ Nat.clog 2 κ + 2 := by
      refine depth_piBlocks_le _ fun r ↦ ?_
      rcases r with ⟨r, hr⟩
      cases r with
      | zero =>
        exact (depth_constVecCircuit_le _ _).trans (by omega)
      | succ i =>
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_wiring, add_zero]
        exact depth_matVecConstCircuit_le hκ1 e0Bits
    have hcomp : (statesCircuit T e n).depth ≤ step3.depth + (step2.depth + step1.depth) := by
      change (step3.comp (step2.comp step1)).depth ≤ _
      refine (Circuit.depth_comp_le _ _).trans ?_
      exact Nat.add_le_add_left (Circuit.depth_comp_le _ _) _
    omega

/-! ### Step 4 Single-Block Circuits and Full Assembly -/

/-- Step 4 single-block circuit (general case) with output deduplication across the `m` bits. -/
noncomputable def step4SingleCircuit {S : Type*} [Fintype S] [DecidableEq S] {k ℓ m κ : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) :
    Circuit Boolean.signature (κ + ℓ) m :=
  let eOut : canonicalOutIdx T ≃ Fin (canonicalOutIdx T).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (canonicalOutIdx T))
  let core : Circuit Boolean.signature (κ + ℓ) (canonicalOutIdx T).card :=
    Circuit.pi fun idx : Fin (canonicalOutIdx T).card ↦
      step4BitCircuit e (fun s σ ↦ T.out s σ (eOut.symm idx).val)
  let outWire : Circuit Boolean.signature (canonicalOutIdx T).card m :=
    Circuit.wiring Boolean.signature fun j : Fin m ↦
      eOut ⟨outBitRep T j, outBitRep_mem T j⟩
  outWire.comp core

/-- Step 4 single-block circuit (small-preimage case) with output deduplication. -/
noncomputable def step4SingleCircuitSmall {S : Type*} [Fintype S]
    {k ℓ m κ : ℕ} (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (hsmall : ∀ σ j, (outputPreimage T σ j).card ≤ 2 ^ k) :
    Circuit Boolean.signature (κ + ℓ) m :=
  let eOut : canonicalOutIdx T ≃ Fin (canonicalOutIdx T).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (canonicalOutIdx T))
  let core : Circuit Boolean.signature (κ + ℓ) (canonicalOutIdx T).card :=
    Circuit.pi fun idx : Fin (canonicalOutIdx T).card ↦
      step4BitCircuitSmall e (fun s σ ↦ T.out s σ (eOut.symm idx).val)
        (fun τ ↦ hsmall τ (eOut.symm idx).val)
  let outWire : Circuit Boolean.signature (canonicalOutIdx T).card m :=
    Circuit.wiring Boolean.signature fun j : Fin m ↦
      eOut ⟨outBitRep T j, outBitRep_mem T j⟩
  outWire.comp core

/-- Size, depth, and Kleene evaluation of `step4SingleCircuit`. -/
theorem step4SingleCircuit_spec {S : Type*} [Fintype S] [DecidableEq S] {k ℓ m κ : ℕ}
    (hκ : 1 ≤ κ) (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) :
    (∀ v σ j, (step4SingleCircuit T e).eval kleeneInterpretation (Fin.append v σ) j =
      superposeFamily (res σ)
        (fun τ ↦ (preimageCover T k τ j).sup (fun B ↦ v (e B)))) ∧
    (step4SingleCircuit T e).size ≤
      7 * 2 ^ ℓ * κ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) ∧
    (step4SingleCircuit T e).depth ≤ 3 * ℓ + Nat.clog 2 κ := by
  refine ⟨?_, ?_, ?_⟩
  · intro v σ j
    have hfun : (fun s τ ↦ T.out s τ (outBitRep T j)) = (fun s τ ↦ T.out s τ j) :=
      funext fun s ↦ funext fun τ ↦ outBitRep_out T j s τ
    simp only [step4SingleCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Circuit.eval_pi, Equiv.symm_apply_apply, eval_step4BitCircuit_kleene, hfun, preimageCover]
  · have hcard := card_canonicalOutIdx_le T
    have hpi : (step4SingleCircuit T e).size ≤ (canonicalOutIdx T).card * (7 * 2 ^ ℓ * κ) := by
      simp only [step4SingleCircuit, Circuit.size_comp, Circuit.size_wiring, Circuit.size_pi,
        add_zero]
      calc ∑ idx : Fin (canonicalOutIdx T).card, _
          ≤ ∑ _idx : Fin (canonicalOutIdx T).card, (7 * 2 ^ ℓ * κ) :=
            Finset.sum_le_sum fun idx _ ↦ size_step4BitCircuit_le hκ e _
        _ = (canonicalOutIdx T).card * (7 * 2 ^ ℓ * κ) := by simp [Finset.sum_const, smul_eq_mul]
    calc (step4SingleCircuit T e).size ≤ (canonicalOutIdx T).card * (7 * 2 ^ ℓ * κ) := hpi
      _ ≤ min m (2 ^ (Fintype.card S * 2 ^ ℓ)) * (7 * 2 ^ ℓ * κ) := Nat.mul_le_mul_right _ hcard
      _ = 7 * 2 ^ ℓ * κ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) := by ring
  · unfold step4SingleCircuit
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.zero_add]
    exact Circuit.depth_pi_le _ fun idx ↦ depth_step4BitCircuit_le e _

/-- Size, depth, and Kleene evaluation of `step4SingleCircuitSmall`. -/
theorem step4SingleCircuitSmall_spec {S : Type*} [Fintype S] {k ℓ m κ : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (hsmall : ∀ σ j, (outputPreimage T σ j).card ≤ 2 ^ k) :
    (∀ v σ j, (step4SingleCircuitSmall T e hsmall).eval kleeneInterpretation (Fin.append v σ) j =
      superposeFamily (res σ) (fun τ ↦ v (e ⟨outputPreimage T τ j, hsmall τ j⟩))) ∧
    (step4SingleCircuitSmall T e hsmall).size ≤
      6 * 2 ^ ℓ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) ∧
    (step4SingleCircuitSmall T e hsmall).depth ≤ 3 * ℓ := by
  refine ⟨?_, ?_, ?_⟩
  · intro v σ j
    simp only [step4SingleCircuitSmall, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, Circuit.eval_pi, Equiv.symm_apply_apply,
      eval_step4BitCircuitSmall_kleene]
    refine superposeFamily_congr fun τ _ ↦ congrArg (fun B ↦ v (e B)) (Subtype.ext ?_)
    simp only [bitPreimage, outputPreimage, outBitRep_out]
  · have hcard := card_canonicalOutIdx_le T
    have hpi : (step4SingleCircuitSmall T e hsmall).size ≤
        (canonicalOutIdx T).card * (6 * 2 ^ ℓ) := by
      simp only [step4SingleCircuitSmall, Circuit.size_comp, Circuit.size_wiring, Circuit.size_pi,
        add_zero]
      calc ∑ idx : Fin (canonicalOutIdx T).card, _
          ≤ ∑ _idx : Fin (canonicalOutIdx T).card, (6 * 2 ^ ℓ) :=
            Finset.sum_le_sum fun idx _ ↦ size_step4BitCircuitSmall_le e _ _
        _ = (canonicalOutIdx T).card * (6 * 2 ^ ℓ) := by simp [Finset.sum_const, smul_eq_mul]
    calc (step4SingleCircuitSmall T e hsmall).size ≤ (canonicalOutIdx T).card * (6 * 2 ^ ℓ) := hpi
      _ ≤ min m (2 ^ (Fintype.card S * 2 ^ ℓ)) * (6 * 2 ^ ℓ) := Nat.mul_le_mul_right _ hcard
      _ = 6 * 2 ^ ℓ * min m (2 ^ (Fintype.card S * 2 ^ ℓ)) := by ring
  · unfold step4SingleCircuitSmall
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.zero_add]
    exact Circuit.depth_pi_le _ fun idx ↦ depth_step4BitCircuitSmall_le e _ _

/-- Combines `statesCircuit` (Steps 1–3) with any single-block Step 4 circuit `s4`. -/
noncomputable def assembleTransducer {S : Type*} [DecidableEq S] {k ℓ m κ : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ) (n : ℕ)
    (s4 : Circuit Boolean.signature (κ + ℓ) m) :
    Circuit Boolean.signature (n * ℓ) (n * m) :=
  let step4All : Circuit Boolean.signature (n * κ + n * ℓ) (n * m) :=
    piBlocks fun r : Fin n ↦
      s4.comp (Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun i : Fin κ ↦ Fin.castAdd (n * ℓ) (finProdFinEquiv (r, i)))
          (fun b : Fin ℓ ↦ Fin.natAdd (n * κ) (finProdFinEquiv (r, b)))))
  step4All.comp ((statesCircuit T e n).append (Circuit.wiring Boolean.signature id))

/-- Gate count of `assembleTransducer`. -/
theorem size_assembleTransducer {S : Type*} [DecidableEq S] {k ℓ m κ n : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (s4 : Circuit Boolean.signature (κ + ℓ) m) :
    (assembleTransducer T e n s4).size = n * s4.size + (statesCircuit T e n).size := by
  simp only [assembleTransducer, Circuit.size_comp, size_piBlocks, Circuit.size_wiring,
    Circuit.size_append, add_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- Depth bound of `assembleTransducer`. -/
theorem depth_assembleTransducer_le {S : Type*} [DecidableEq S] {k ℓ m κ n : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (s4 : Circuit Boolean.signature (κ + ℓ) m) :
    (assembleTransducer T e n s4).depth ≤ s4.depth + (statesCircuit T e n).depth := by
  unfold assembleTransducer
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hd1 : (piBlocks fun r : Fin n ↦
      s4.comp (Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun i : Fin κ ↦ Fin.castAdd (n * ℓ) (finProdFinEquiv (r, i)))
          (fun b : Fin ℓ ↦ Fin.natAdd (n * κ) (finProdFinEquiv (r, b)))))).depth ≤ s4.depth := by
    refine depth_piBlocks_le _ fun r ↦ ?_
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, add_zero]
  have hd2 : ((statesCircuit T e n).append (Circuit.wiring Boolean.signature id)).depth ≤
      (statesCircuit T e n).depth := by
    refine (Circuit.depth_append_le _ _).trans ?_
    rw [Circuit.depth_wiring]
    exact max_le le_rfl (Nat.zero_le _)
  omega

/-- Kleene evaluation of `assembleTransducer` at block `r` and bit `j`. -/
theorem assembleTransducer_eval {S : Type*} [DecidableEq S] {k ℓ m κ n : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (e : BoundedPowerset S (2 ^ k) ≃ Fin κ)
    (s4 : Circuit Boolean.signature (κ + ℓ) m)
    (x : TernaryString (n * ℓ)) (r : Fin n) (j : Fin m) :
    (assembleTransducer T e n s4).eval kleeneInterpretation x (finProdFinEquiv (r, j)) =
      s4.eval kleeneInterpretation
        (Fin.append
          (unpackBlocks ((statesCircuit T e n).eval kleeneInterpretation x) r)
          (unpackBlocks x r)) j := by
  unfold assembleTransducer
  rw [Circuit.eval_comp, eval_piBlocks, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_append, Circuit.eval_wiring, Function.comp_id]
  congr 1
  funext t
  refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) t
  · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, unpackBlocks_apply]
  · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, unpackBlocks_apply]

/-- Key bridge from `S'_r ×ˢ res (unpackBlocks x r)` back to `res x` for Step 4. -/
theorem superpose_state_symbol_eq_transcription {S : Type*} [DecidableEq S]
    {ℓ m n : ℕ} (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (x : TernaryString (n * ℓ)) (r : Fin n) (j : Fin m) :
    let S' : Finset S :=
      (res x).image (fun y ↦ T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt))
    superposeFamily (S' ×ˢ res (unpackBlocks x r)) (fun p ↦ Value.ofBool (T.out p.1 p.2 j)) =
      hazardFreeExt (T.transcriptionBits n) x (finProdFinEquiv (r, j)) := by
  intro S'
  rw [hazardFreeExt_apply]
  apply superposeFamily_eq_of_image_eq
    (((res_nonempty x).image _).product (res_nonempty (unpackBlocks x r))) (res_nonempty x)
  ext v
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, σ, ⟨⟨y, hy, rfl⟩, hσ⟩, rfl⟩
    obtain ⟨z, hz, hzr, hzi⟩ := res_block_independent x r hy hσ
    refine ⟨z, hz, ?_⟩
    have hst : T.stateAt (unpackBlocks z) r.val (Nat.le_of_lt r.isLt) =
        T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt) :=
      T.stateAt_congr _ fun i hi ↦ hzi i (by
        intro heq
        have := congrArg Fin.val heq
        omega)
    simp only [MealyMachine.transcriptionBits_apply, hzr, hst]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨T.stateAt (unpackBlocks y) r.val (Nat.le_of_lt r.isLt), unpackBlocks y r,
      ⟨⟨y, hy, rfl⟩, ?_⟩, ?_⟩
    · rw [mem_res_iff_infoLE]
      intro b
      simp only [unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (r, b))
    · simp only [MealyMachine.transcriptionBits_apply]

end Papers.lipics_itcs_2022_32
