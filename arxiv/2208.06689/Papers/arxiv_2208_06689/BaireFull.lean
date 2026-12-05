module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
import Mathlib.Basic.Denumerable
import Mathlib.Data.List.Chain
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Polish

/-!
# Forward Direction of Bernshteyn's Theorem (`BAIRE → Full`)

This module proves the forward direction of Bernshteyn's theorem (`prop:bairetofull`): every LCL
problem `P` on `Δ`-regular trees (`Δ ≥ 2`) in the descriptive class `BAIRE` is full.

The proof constructs the free part `Y` of the Bernoulli shift `2^{Γ̃}` of `Γ̃ = (ℤ/2ℤ)^{*Δ} ⋊ S_Δ`,
takes a clopen lexicographic `S_Δ`-transversal `T ⊆ Y`, endows `T` with its acyclic Borel truly
`Δ`-regular Schreier graph, and applies the Baire property of Borel sets on `Y` to extract a
nonempty `L`-full subset `V' ⊆ P.V`. All results use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Section 1: The Free Product `(ℤ/2ℤ)^{*Δ}` and Semidirect Product `Γ ⋊ S_Δ` -/

private abbrev RedWord (Δ : ℕ) := {w : List (Fin Δ) // w.IsChain (· ≠ ·)}

private def consRed {Δ : ℕ} (i : Fin Δ) (w : RedWord Δ) : RedWord Δ :=
  match w with
  | ⟨[], _⟩ => ⟨[i], List.isChain_singleton i⟩
  | ⟨j :: t, h⟩ =>
    if hij : i = j then ⟨t, h.tail⟩
    else ⟨i :: j :: t, List.isChain_cons_cons.mpr ⟨hij, h⟩⟩

private lemma consRed_involutive {Δ : ℕ} (i : Fin Δ) (w : RedWord Δ) :
    consRed i (consRed i w) = w := by
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => simp [consRed]
  | cons j t =>
    by_cases hij : i = j
    · subst hij
      have h1 : consRed i ⟨i :: t, hw⟩ = ⟨t, hw.tail⟩ := by simp [consRed]
      rw [h1]
      cases t with
      | nil => rfl
      | cons k t' =>
        have hik : i ≠ k := (List.isChain_cons_cons.mp hw).1
        simp [consRed, hik]
    · have h1 : consRed i ⟨j :: t, hw⟩ = ⟨i :: j :: t, List.isChain_cons_cons.mpr ⟨hij, hw⟩⟩ := by
        simp [consRed, hij]
      rw [h1]
      simp [consRed]

private def reduceWord {Δ : ℕ} (l : List (Fin Δ)) : RedWord Δ :=
  l.foldr consRed ⟨[], List.isChain_nil⟩

private lemma reduceWord_of_red {Δ : ℕ} (w : RedWord Δ) : reduceWord w.1 = w := by
  rcases w with ⟨w, hw⟩
  induction w with
  | nil => rfl
  | cons i t ih =>
    have hih := ih hw.tail
    change consRed i (reduceWord t) = ⟨i :: t, hw⟩
    rw [hih]
    cases t with
    | nil => rfl
    | cons j t' =>
      have hij : i ≠ j := (List.isChain_cons_cons.mp hw).1
      simp [consRed, hij]

private lemma foldr_consRed_consRed {Δ : ℕ} (i : Fin Δ) (r w : RedWord Δ) :
    (consRed i r).1.foldr consRed w = consRed i (r.1.foldr consRed w) := by
  rcases r with ⟨r, hr⟩
  cases r with
  | nil => rfl
  | cons j t =>
    by_cases hij : i = j
    · subst hij
      have h1 : consRed i ⟨i :: t, hr⟩ = ⟨t, hr.tail⟩ := by simp [consRed]
      rw [h1]
      change t.foldr consRed w = consRed i (consRed i (t.foldr consRed w))
      exact (consRed_involutive i _).symm
    · have h1 : consRed i ⟨j :: t, hr⟩ = ⟨i :: j :: t, List.isChain_cons_cons.mpr ⟨hij, hr⟩⟩ := by
        simp [consRed, hij]
      rw [h1]; rfl

private lemma foldr_consRed_reduceWord {Δ : ℕ} (l : List (Fin Δ)) (w : RedWord Δ) :
    (reduceWord l).1.foldr consRed w = l.foldr consRed w := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    change (consRed i (reduceWord t)).1.foldr consRed w = consRed i (t.foldr consRed w)
    rw [foldr_consRed_consRed, ih]

private lemma isChain_ne_reverse {α : Type*} {l : List α} (h : l.IsChain (· ≠ ·)) :
    l.reverse.IsChain (· ≠ ·) := by
  rw [List.isChain_reverse]; exact h.imp fun _ _ hne ↦ hne.symm

private lemma foldr_consRed_reverse_cancel {Δ : ℕ} (l : List (Fin Δ)) (w : RedWord Δ) :
    l.reverse.foldr consRed (l.foldr consRed w) = w := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      consRed_involutive]
    exact ih

private local instance instGroupRedWord (Δ : ℕ) : Group (RedWord Δ) where
  one := ⟨[], List.isChain_nil⟩
  mul w₁ w₂ := w₁.1.foldr consRed w₂
  inv w := ⟨w.1.reverse, isChain_ne_reverse w.2⟩
  mul_assoc w₁ w₂ w₃ := by
    change (w₁.1.foldr consRed w₂).1.foldr consRed w₃ =
      w₁.1.foldr consRed (w₂.1.foldr consRed w₃)
    have h12 : w₁.1.foldr consRed w₂ = reduceWord (w₁.1 ++ w₂.1) := by
      rw [reduceWord, List.foldr_append]
      change w₁.1.foldr consRed w₂ = w₁.1.foldr consRed (reduceWord w₂.1)
      rw [reduceWord_of_red]
    rw [h12, foldr_consRed_reduceWord, List.foldr_append]
  one_mul _ := rfl
  mul_one w := reduceWord_of_red w
  inv_mul_cancel w := by
    change w.1.reverse.foldr consRed w = ⟨[], List.isChain_nil⟩
    have := foldr_consRed_reverse_cancel w.1 ⟨[], List.isChain_nil⟩
    rwa [← reduceWord, reduceWord_of_red] at this

private def genWord {Δ : ℕ} (i : Fin Δ) : RedWord Δ := ⟨[i], List.isChain_singleton i⟩

private lemma genWord_mul_self {Δ : ℕ} (i : Fin Δ) : genWord i * genWord i = 1 := by
  apply Subtype.ext
  exact show (consRed i (genWord i)).1 = [] by simp [consRed, genWord]

private lemma length_consRed_le {Δ : ℕ} (i : Fin Δ) (w : RedWord Δ) :
    (consRed i w).1.length ≤ w.1.length + 1 := by
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => simp [consRed]
  | cons j t =>
    simp only [consRed]
    split_ifs
    · simp; omega
    · simp

private lemma length_mul_le {Δ : ℕ} (w₁ w₂ : RedWord Δ) :
    (w₁ * w₂).1.length ≤ w₁.1.length + w₂.1.length := by
  change (w₁.1.foldr consRed w₂).1.length ≤ w₁.1.length + w₂.1.length
  induction w₁.1 with
  | nil => simp
  | cons i t ih =>
    simp only [List.foldr_cons, List.length_cons]
    exact (length_consRed_le i _).trans (by omega)

private lemma length_inv {Δ : ℕ} (w : RedWord Δ) : (w⁻¹).1.length = w.1.length :=
  List.length_reverse

private def permAct {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) (w : RedWord Δ) : RedWord Δ :=
  ⟨w.1.map σ, by rw [List.isChain_map]; exact w.2.imp fun _ _ hne h ↦ hne (σ.injective h)⟩

private lemma permAct_one {Δ : ℕ} (w : RedWord Δ) : permAct 1 w = w :=
  Subtype.ext (by simp [permAct])

private lemma permAct_mul_perm {Δ : ℕ} (σ τ : Equiv.Perm (Fin Δ)) (w : RedWord Δ) :
    permAct (σ * τ) w = permAct σ (permAct τ w) :=
  Subtype.ext (by simp [permAct, List.map_map])

private lemma permAct_one_word {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) : permAct σ (1 : RedWord Δ) = 1 :=
  Subtype.ext rfl

private lemma permAct_consRed {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) (i : Fin Δ) (w : RedWord Δ) :
    permAct σ (consRed i w) = consRed (σ i) (permAct σ w) := by
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => apply Subtype.ext; simp [permAct, consRed]
  | cons j t =>
    apply Subtype.ext
    simp only [permAct, consRed, List.map_cons]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      simp [hij, hne]

private lemma permAct_mul {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) (w₁ w₂ : RedWord Δ) :
    permAct σ (w₁ * w₂) = permAct σ w₁ * permAct σ w₂ := by
  change permAct σ (w₁.1.foldr consRed w₂) = (w₁.1.map σ).foldr consRed (permAct σ w₂)
  induction w₁.1 with
  | nil => rfl
  | cons i t ih => simp only [List.foldr_cons, List.map_cons, permAct_consRed, ih]

private lemma permAct_genWord {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) (i : Fin Δ) :
    permAct σ (genWord i) = genWord (σ i) := Subtype.ext rfl

private lemma length_permAct {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) (w : RedWord Δ) :
    (permAct σ w).1.length = w.1.length := by simp [permAct]

/-- The semidirect product `Γ̃ = (ℤ/2ℤ)^{*Δ} ⋊ S_Δ`. -/
private structure Semidirect (Δ : ℕ) where
  word : RedWord Δ
  perm : Equiv.Perm (Fin Δ)
  deriving DecidableEq

private lemma Semidirect.ext_iff' {Δ : ℕ} {a b : Semidirect Δ} :
    a = b ↔ a.word = b.word ∧ a.perm = b.perm := by cases a; cases b; simp

private local instance instGroupSemidirect (Δ : ℕ) : Group (Semidirect Δ) where
  one := ⟨1, 1⟩
  mul a b := ⟨a.word * permAct a.perm b.word, a.perm * b.perm⟩
  inv a := ⟨permAct a.perm⁻¹ a.word⁻¹, a.perm⁻¹⟩
  mul_assoc a b c := by
    rw [Semidirect.ext_iff']
    exact ⟨show a.word * permAct a.perm b.word * permAct (a.perm * b.perm) c.word =
        a.word * permAct a.perm (b.word * permAct b.perm c.word) by
      rw [permAct_mul, permAct_mul_perm, mul_assoc], mul_assoc _ _ _⟩
  one_mul a := by
    rw [Semidirect.ext_iff']
    exact ⟨show (1 : RedWord Δ) * permAct 1 a.word = a.word by rw [permAct_one, one_mul],
      one_mul _⟩
  mul_one a := by
    rw [Semidirect.ext_iff']
    exact ⟨show a.word * permAct a.perm 1 = a.word by rw [permAct_one_word, mul_one], mul_one _⟩
  inv_mul_cancel a := by
    rw [Semidirect.ext_iff']
    exact ⟨show permAct a.perm⁻¹ a.word⁻¹ * permAct a.perm⁻¹ a.word = 1 by
      rw [← permAct_mul, inv_mul_cancel, permAct_one_word], inv_mul_cancel _⟩

private lemma sd_one_word {Δ : ℕ} : (1 : Semidirect Δ).word = 1 := rfl
private lemma sd_one_perm {Δ : ℕ} : (1 : Semidirect Δ).perm = 1 := rfl
private lemma sd_mul_word {Δ : ℕ} (a b : Semidirect Δ) :
    (a * b).word = a.word * permAct a.perm b.word := rfl
private lemma sd_mul_perm {Δ : ℕ} (a b : Semidirect Δ) :
    (a * b).perm = a.perm * b.perm := rfl

private def wordLen {Δ : ℕ} (g : Semidirect Δ) : ℕ := g.word.1.length

private lemma wordLen_mul_le {Δ : ℕ} (a b : Semidirect Δ) :
    wordLen (a * b) ≤ wordLen a + wordLen b :=
  (length_mul_le _ _).trans (by simp [wordLen, length_permAct])

private lemma wordLen_inv {Δ : ℕ} (a : Semidirect Δ) : wordLen a⁻¹ = wordLen a :=
  (length_permAct _ _).trans (length_inv _)

private def genSD {Δ : ℕ} (i : Fin Δ) : Semidirect Δ := ⟨genWord i, 1⟩
private def permSD {Δ : ℕ} (σ : Equiv.Perm (Fin Δ)) : Semidirect Δ := ⟨1, σ⟩

private lemma genSD_mul_self {Δ : ℕ} (i : Fin Δ) : genSD i * genSD i = 1 := by
  rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm, sd_one_word, sd_one_perm]
  exact ⟨by simp [genSD, permAct_one, genWord_mul_self], one_mul 1⟩

private lemma genSD_mul_permSD {Δ : ℕ} (i : Fin Δ) (σ : Equiv.Perm (Fin Δ)) :
    genSD i * permSD σ = permSD σ * genSD (σ⁻¹ i) := by
  rw [Semidirect.ext_iff', sd_mul_word, sd_mul_word, sd_mul_perm, sd_mul_perm]
  exact ⟨by simp [genSD, permSD, permAct_one_word, permAct_genWord], by simp [genSD, permSD]⟩

private lemma permSD_mul_permSD {Δ : ℕ} (σ τ : Equiv.Perm (Fin Δ)) :
    permSD σ * permSD τ = permSD (σ * τ) := by
  rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm]
  exact ⟨by simp [permSD, permAct_one_word], rfl⟩

private lemma countable_semidirect (Δ : ℕ) : Countable (Semidirect Δ) :=
  Function.Injective.countable (f := fun g : Semidirect Δ ↦ (g.word.1, g.perm)) fun _ _ h ↦
    Semidirect.ext_iff'.mpr ⟨Subtype.ext (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

private def altGen {Δ : ℕ} (hΔ : 2 ≤ Δ) (r : ℕ) : Fin Δ :=
  if r % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma altGen_ne_succ {Δ : ℕ} (hΔ : 2 ≤ Δ) (r : ℕ) :
    altGen hΔ r ≠ altGen hΔ (r + 1) := by
  simp only [altGen]
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1]

private def altList {Δ : ℕ} (hΔ : 2 ≤ Δ) : ℕ → List (Fin Δ)
  | 0 => []
  | n + 1 => altGen hΔ n :: altList hΔ n

private lemma altList_length {Δ : ℕ} (hΔ : 2 ≤ Δ) (n : ℕ) : (altList hΔ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altList, ih]

private lemma altList_isChain {Δ : ℕ} (hΔ : 2 ≤ Δ) (n : ℕ) :
    (altList hΔ n).IsChain (· ≠ ·) := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    cases n with
    | zero => exact List.isChain_singleton _
    | succ k => exact List.isChain_cons_cons.mpr ⟨(altGen_ne_succ hΔ k).symm, ih⟩

private def altSD {Δ : ℕ} (hΔ : 2 ≤ Δ) (n : ℕ) : Semidirect Δ :=
  ⟨⟨altList hΔ n, altList_isChain hΔ n⟩, 1⟩

private lemma altSD_succ {Δ : ℕ} (hΔ : 2 ≤ Δ) (n : ℕ) :
    altSD hΔ (n + 1) = genSD (altGen hΔ n) * altSD hΔ n := by
  rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm]
  refine ⟨?_, (mul_one 1).symm⟩
  apply Subtype.ext
  change altGen hΔ n :: altList hΔ n = (consRed (altGen hΔ n) (permAct 1 _)).1
  rw [permAct_one]
  cases n with
  | zero => rfl
  | succ k =>
    have hne : altGen hΔ (k + 1) ≠ altGen hΔ k := (altGen_ne_succ hΔ k).symm
    simp [altSD, altList, consRed, hne]

private lemma wordLen_altSD {Δ : ℕ} (hΔ : 2 ≤ Δ) (n : ℕ) : wordLen (altSD hΔ n) = n :=
  altList_length hΔ n

private lemma infinite_semidirect {Δ : ℕ} (hΔ : 2 ≤ Δ) : Infinite (Semidirect Δ) :=
  Infinite.of_injective (altSD hΔ) fun m n h ↦ by
    have := congrArg wordLen h; rwa [wordLen_altSD, wordLen_altSD] at this

/-! ### Section 2: Free Bernoulli Shift `Y = Free(Bool^{Γ̃})` -/

private abbrev ShiftSpace (Δ : ℕ) := Semidirect Δ → Bool

private def shiftAct {Δ : ℕ} (g : Semidirect Δ) (y : ShiftSpace Δ) : ShiftSpace Δ :=
  fun k ↦ y (g⁻¹ * k)

private lemma shiftAct_one {Δ : ℕ} (y : ShiftSpace Δ) : shiftAct 1 y = y := by
  ext k; simp [shiftAct]

private lemma shiftAct_mul {Δ : ℕ} (g h : Semidirect Δ) (y : ShiftSpace Δ) :
    shiftAct (g * h) y = shiftAct g (shiftAct h y) := by
  ext k; simp [shiftAct, mul_assoc]

private lemma continuous_shiftAct {Δ : ℕ} (g : Semidirect Δ) :
    Continuous (shiftAct (Δ := Δ) g) :=
  continuous_pi fun k ↦ continuous_apply (g⁻¹ * k)

private def freeSet (Δ : ℕ) : Set (ShiftSpace Δ) :=
  {y | ∀ g : Semidirect Δ, g ≠ 1 → shiftAct g y ≠ y}

private lemma isOpen_ne_shiftAct {Δ : ℕ} (g : Semidirect Δ) :
    IsOpen {y : ShiftSpace Δ | shiftAct g y ≠ y} :=
  (isClosed_eq (continuous_shiftAct g) continuous_id).isOpen_compl

private lemma dense_ne_shiftAct {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : Semidirect Δ} (hg : g ≠ 1) :
    Dense {y : ShiftSpace Δ | shiftAct g y ≠ y} := by
  classical
  have _ : Infinite (Semidirect Δ) := infinite_semidirect hΔ
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hy⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨F, V, hV, hFU⟩ := hU y hy
  obtain ⟨k₀, hk₀⟩ := Infinite.exists_notMem_finset (F ∪ F.image (g * ·))
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hk₀
  let z : ShiftSpace Δ := fun k ↦ if k = k₀ then !y (g⁻¹ * k₀) else y k
  have hzU : z ∈ U := hFU fun k hk ↦ by
    have hkne : k ≠ k₀ := fun h ↦ hk₀.1 (h ▸ hk)
    simpa [z, hkne] using (hV k hk).2
  have hgne : g⁻¹ * k₀ ≠ k₀ := fun h ↦
    hg (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul k₀).symm)))
  have hz_ne : shiftAct g z ≠ z := fun h ↦ by
    have hk := congrFun h k₀
    simp only [shiftAct, z, hgne, ↓reduceIte] at hk
    cases hval : y (g⁻¹ * k₀) <;> simp [hval] at hk
  exact ⟨z, hzU, hz_ne⟩

private lemma polishSpace_shiftSpace (Δ : ℕ) : PolishSpace (ShiftSpace Δ) := by
  have _ : Countable (Semidirect Δ) := countable_semidirect Δ
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace (ShiftSpace Δ) := inferInstance
  have _ : SecondCountableTopology (ShiftSpace Δ) := inferInstance
  exact ⟨⟩

private lemma isGδ_freeSet (Δ : ℕ) : IsGδ (freeSet Δ) := by
  have _ : Countable (Semidirect Δ) := countable_semidirect Δ
  have heq : freeSet Δ = ⋂ g : {g : Semidirect Δ // g ≠ 1},
      {y : ShiftSpace Δ | shiftAct g.1 y ≠ y} := by ext y; simp [freeSet]
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun g ↦ isOpen_ne_shiftAct g.1

private lemma dense_freeSet {Δ : ℕ} (hΔ : 2 ≤ Δ) : Dense (freeSet Δ) := by
  have _ : Countable (Semidirect Δ) := countable_semidirect Δ
  have _ : PolishSpace (ShiftSpace Δ) := polishSpace_shiftSpace Δ
  have heq : freeSet Δ = ⋂ g : {g : Semidirect Δ // g ≠ 1},
      {y : ShiftSpace Δ | shiftAct g.1 y ≠ y} := by ext y; simp [freeSet]
  rw [heq]
  exact dense_iInter_of_isOpen (fun g ↦ isOpen_ne_shiftAct g.1)
    (fun g ↦ dense_ne_shiftAct hΔ g.2)

private abbrev FreeShift (Δ : ℕ) := ↥(freeSet Δ)

private lemma polishSpace_freeShift (Δ : ℕ) : PolishSpace (FreeShift Δ) := by
  have _ : PolishSpace (ShiftSpace Δ) := polishSpace_shiftSpace Δ
  exact (isGδ_freeSet Δ).polishSpace

private lemma nonempty_freeShift {Δ : ℕ} (hΔ : 2 ≤ Δ) : Nonempty (FreeShift Δ) :=
  (dense_freeSet hΔ).nonempty.to_subtype

private def freeAct {Δ : ℕ} (g : Semidirect Δ) (y : FreeShift Δ) : FreeShift Δ :=
  ⟨shiftAct g y.1, fun h hh heq ↦ by
    have hconj : g⁻¹ * h * g ≠ 1 := fun h1 ↦ hh <| by
      calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by simp
    exact y.2 (g⁻¹ * h * g) hconj (by
      rw [shiftAct_mul, shiftAct_mul, heq, ← shiftAct_mul, inv_mul_cancel, shiftAct_one])⟩

private lemma freeAct_one {Δ : ℕ} (y : FreeShift Δ) : freeAct 1 y = y :=
  Subtype.ext (shiftAct_one y.1)

private lemma freeAct_mul {Δ : ℕ} (g h : Semidirect Δ) (y : FreeShift Δ) :
    freeAct (g * h) y = freeAct g (freeAct h y) :=
  Subtype.ext (shiftAct_mul g h y.1)

private lemma freeAct_injective_group {Δ : ℕ} (y : FreeShift Δ) {g h : Semidirect Δ}
    (heq : freeAct g y = freeAct h y) : g = h := by
  by_contra hne
  have hne1 : h⁻¹ * g ≠ 1 := fun h1 ↦ hne (eq_of_inv_mul_eq_one h1).symm
  exact y.2 (h⁻¹ * g) hne1 (by
    rw [shiftAct_mul, show shiftAct g y.1 = shiftAct h y.1 from congrArg Subtype.val heq,
      ← shiftAct_mul, inv_mul_cancel, shiftAct_one])

private lemma continuous_freeAct {Δ : ℕ} (g : Semidirect Δ) :
    Continuous (freeAct (Δ := Δ) g) :=
  ((continuous_shiftAct g).comp continuous_subtype_val).subtype_mk _

private def freeHomeo {Δ : ℕ} (g : Semidirect Δ) : FreeShift Δ ≃ₜ FreeShift Δ where
  toFun := freeAct g
  invFun := freeAct g⁻¹
  left_inv y := by rw [← freeAct_mul, inv_mul_cancel, freeAct_one]
  right_inv y := by rw [← freeAct_mul, mul_inv_cancel, freeAct_one]
  continuous_toFun := continuous_freeAct g
  continuous_invFun := continuous_freeAct g⁻¹

private lemma isMeagre_freeAct_preimage {Δ : ℕ} (g : Semidirect Δ) {S : Set (FreeShift Δ)}
    (hS : IsMeagre S) : IsMeagre (freeAct g ⁻¹' S) :=
  hS.preimage_of_isOpenMap (freeHomeo g).continuous (freeHomeo g).isOpenMap

private def cylSet {Δ : ℕ} (F : Finset (Semidirect Δ)) (φ : ShiftSpace Δ) : Set (ShiftSpace Δ) :=
  {y | ∀ k ∈ F, y k = φ k}

private lemma isOpen_cylSet {Δ : ℕ} (F : Finset (Semidirect Δ)) (φ : ShiftSpace Δ) :
    IsOpen (cylSet F φ) := by
  have heq : cylSet F φ = ⋂ k ∈ F, (fun y : ShiftSpace Δ ↦ y k) ⁻¹' {φ k} := by
    ext y; simp [cylSet]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete ({φ k} : Set Bool)).preimage
    (continuous_apply k)

private def cylFree {Δ : ℕ} (F : Finset (Semidirect Δ)) (φ : ShiftSpace Δ) : Set (FreeShift Δ) :=
  Subtype.val ⁻¹' cylSet F φ

private lemma isOpen_cylFree {Δ : ℕ} (F : Finset (Semidirect Δ)) (φ : ShiftSpace Δ) :
    IsOpen (cylFree F φ) :=
  (isOpen_cylSet F φ).preimage continuous_subtype_val

private lemma cylFree_inter_freeAct_nonempty {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {F₁ F₂ : Finset (Semidirect Δ)} {φ₁ φ₂ : ShiftSpace Δ} {γ : Semidirect Δ} {R : ℕ}
    (hF₁ : ∀ k ∈ F₁, wordLen k ≤ R) (hF₂ : ∀ k ∈ F₂, wordLen k ≤ R)
    (hγ : 2 * R < wordLen γ) :
    (cylFree F₁ φ₁ ∩ (freeAct γ ⁻¹' cylFree F₂ φ₂)).Nonempty := by
  classical
  have hdisj : ∀ k ∈ F₁, γ * k ∉ F₂ := fun k hk hmem ↦ by
    have h1 : wordLen γ ≤ wordLen (γ * k) + wordLen k := by
      calc wordLen γ = wordLen ((γ * k) * k⁻¹) := by simp
        _ ≤ wordLen (γ * k) + wordLen k⁻¹ := wordLen_mul_le _ _
        _ = wordLen (γ * k) + wordLen k := by rw [wordLen_inv]
    have := hF₁ k hk; have := hF₂ (γ * k) hmem; omega
  let y₀ : ShiftSpace Δ := fun k ↦
    if k ∈ F₁ then φ₁ k else if γ * k ∈ F₂ then φ₂ (γ * k) else false
  let W : Set (ShiftSpace Δ) := cylSet F₁ φ₁ ∩ (shiftAct γ ⁻¹' cylSet F₂ φ₂)
  have hW_open : IsOpen W :=
    (isOpen_cylSet F₁ φ₁).inter ((isOpen_cylSet F₂ φ₂).preimage (continuous_shiftAct γ))
  have hy₀ : y₀ ∈ W := ⟨fun k hk ↦ by simp [y₀, hk], fun k hk ↦ by
    have hnot : γ⁻¹ * k ∉ F₁ := fun hmem ↦ hdisj (γ⁻¹ * k) hmem (by simpa using hk)
    simp [shiftAct, y₀, hnot, hk]⟩
  obtain ⟨y, hyW, hyfree⟩ := (dense_freeSet hΔ).inter_open_nonempty W hW_open ⟨y₀, hy₀⟩
  exact ⟨⟨y, hyfree⟩, hyW⟩

/-! ### Section 3: Clopen Lexicographic `S_Δ`-Transversal `T ⊆ Y` -/

private noncomputable def enumSD {Δ : ℕ} (hΔ : 2 ≤ Δ) : ℕ ≃ Semidirect Δ := by
  classical
  have _ : Countable (Semidirect Δ) := countable_semidirect Δ
  have _ : Infinite (Semidirect Δ) := infinite_semidirect hΔ
  let _ : Encodable (Semidirect Δ) := Encodable.ofCountable (Semidirect Δ)
  exact (Denumerable.ofEncodableOfInfinite (Semidirect Δ)).eqv.symm

private def lexLT {Δ : ℕ} (hΔ : 2 ≤ Δ) (y₁ y₂ : ShiftSpace Δ) : Prop :=
  ∃ n : ℕ, (∀ m < n, y₁ (enumSD hΔ m) = y₂ (enumSD hΔ m)) ∧
    y₁ (enumSD hΔ n) = false ∧ y₂ (enumSD hΔ n) = true

private lemma lexLT_irrefl {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : ShiftSpace Δ) : ¬ lexLT hΔ y y :=
  fun ⟨_, _, hf, ht⟩ ↦ Bool.false_ne_true (hf.symm.trans ht)

private lemma lexLT_trans {Δ : ℕ} (hΔ : 2 ≤ Δ) {y₁ y₂ y₃ : ShiftSpace Δ}
    (h₁ : lexLT hΔ y₁ y₂) (h₂ : lexLT hΔ y₂ y₃) : lexLT hΔ y₁ y₃ := by
  obtain ⟨n₁, heq₁, hf₁, ht₁⟩ := h₁
  obtain ⟨n₂, heq₂, hf₂, ht₂⟩ := h₂
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact ⟨n₁, fun m hm ↦ (heq₁ m hm).trans (heq₂ m (hm.trans hlt)),
      hf₁, (heq₂ n₁ hlt).symm.trans ht₁⟩
  · exact False.elim (Bool.false_ne_true (hf₂.symm.trans ht₁))
  · exact ⟨n₂, fun m hm ↦ (heq₁ m (hm.trans hgt)).trans (heq₂ m hm),
      (heq₁ n₂ hgt).trans hf₂, ht₂⟩

private lemma lexLT_trichotomous {Δ : ℕ} (hΔ : 2 ≤ Δ) {y₁ y₂ : ShiftSpace Δ} (hne : y₁ ≠ y₂) :
    lexLT hΔ y₁ y₂ ∨ lexLT hΔ y₂ y₁ := by
  classical
  have hex : ∃ n : ℕ, y₁ (enumSD hΔ n) ≠ y₂ (enumSD hΔ n) := by
    by_contra hall; push Not at hall
    exact hne (funext fun k ↦ by simpa using hall ((enumSD hΔ).symm k))
  let n := Nat.find hex
  have hspec : y₁ (enumSD hΔ n) ≠ y₂ (enumSD hΔ n) := Nat.find_spec hex
  have hmin : ∀ m < n, y₁ (enumSD hΔ m) = y₂ (enumSD hΔ m) := fun m hm ↦ by
    by_contra hmne; exact Nat.find_min hex hm hmne
  cases h1 : y₁ (enumSD hΔ n) <;> cases h2 : y₂ (enumSD hΔ n)
  · exact False.elim (hspec (h1.trans h2.symm))
  · exact Or.inl ⟨n, hmin, h1, h2⟩
  · exact Or.inr ⟨n, fun m hm ↦ (hmin m hm).symm, h2, h1⟩
  · exact False.elim (hspec (h1.trans h2.symm))

private lemma isOpen_lexLT_comp {Δ : ℕ} (hΔ : 2 ≤ Δ) {X : Type*} [TopologicalSpace X]
    {f g : X → ShiftSpace Δ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x : X | lexLT hΔ (f x) (g x)} := by
  have heq : {x : X | lexLT hΔ (f x) (g x)} =
      ⋃ n : ℕ, (⋂ m ∈ Finset.range n,
          (fun x ↦ (f x (enumSD hΔ m), g x (enumSD hΔ m))) ⁻¹' diagonal Bool) ∩
        ((fun x ↦ f x (enumSD hΔ n)) ⁻¹' {false}) ∩
        ((fun x ↦ g x (enumSD hΔ n)) ⁻¹' {true}) := by
    ext x; simp [lexLT, and_assoc, diagonal]
  rw [heq]
  refine isOpen_iUnion fun n ↦ ((isOpen_biInter_finset fun m _ ↦ ?_).inter ?_).inter ?_
  · exact (isOpen_discrete (diagonal Bool)).preimage
      (((continuous_apply _).comp hf).prodMk ((continuous_apply _).comp hg))
  · exact (isOpen_discrete ({false} : Set Bool)).preimage ((continuous_apply _).comp hf)
  · exact (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply _).comp hg)

private def transversalSet {Δ : ℕ} (hΔ : 2 ≤ Δ) : Set (FreeShift Δ) :=
  {y | ∀ σ : Equiv.Perm (Fin Δ), σ ≠ 1 → lexLT hΔ y.1 (freeAct (permSD σ) y).1}

private lemma isClopen_transversalSet {Δ : ℕ} (hΔ : 2 ≤ Δ) : IsClopen (transversalSet hΔ) := by
  have hsub : ∀ σ : Equiv.Perm (Fin Δ), σ ≠ 1 →
      IsClopen {y : FreeShift Δ | lexLT hΔ y.1 (freeAct (permSD σ) y).1} := by
    intro σ hσ
    have hopen := isOpen_lexLT_comp hΔ continuous_subtype_val
      (continuous_subtype_val.comp (continuous_freeAct (permSD σ)))
    have hcompl_eq : {y : FreeShift Δ | lexLT hΔ y.1 (freeAct (permSD σ) y).1}ᶜ =
        {y : FreeShift Δ | lexLT hΔ (freeAct (permSD σ) y).1 y.1} := by
      ext y
      simp only [mem_compl_iff, mem_ofPred_eq]
      have hne : y.1 ≠ (freeAct (permSD σ) y).1 := fun heq ↦
        hσ (congrArg Semidirect.perm
          (freeAct_injective_group y ((Subtype.ext heq.symm).trans (freeAct_one y).symm)))
      exact ⟨fun hnot ↦ (lexLT_trichotomous hΔ hne).resolve_left hnot,
        fun h2 h1 ↦ lexLT_irrefl hΔ y.1 (lexLT_trans hΔ h1 h2)⟩
    have hclosed : IsClosed {y : FreeShift Δ | lexLT hΔ y.1 (freeAct (permSD σ) y).1} := by
      rw [← isOpen_compl_iff, hcompl_eq]
      exact isOpen_lexLT_comp hΔ (continuous_subtype_val.comp (continuous_freeAct (permSD σ)))
        continuous_subtype_val
    exact ⟨hclosed, hopen⟩
  have heq : transversalSet hΔ = ⋂ σ : {σ : Equiv.Perm (Fin Δ) // σ ≠ 1},
      {y : FreeShift Δ | lexLT hΔ y.1 (freeAct (permSD σ.1) y).1} := by
    ext y; simp [transversalSet]
  rw [heq]
  exact ⟨isClosed_iInter fun σ ↦ (hsub σ.1 σ.2).isClosed,
    isOpen_iInter_of_finite fun σ ↦ (hsub σ.1 σ.2).isOpen⟩

private abbrev Transversal {Δ : ℕ} (hΔ : 2 ≤ Δ) := ↥(transversalSet hΔ)

private lemma polishSpace_transversal {Δ : ℕ} (hΔ : 2 ≤ Δ) : PolishSpace (Transversal hΔ) := by
  have _ : PolishSpace (FreeShift Δ) := polishSpace_freeShift Δ
  exact (isClopen_transversalSet hΔ).isClosed.polishSpace

private lemma existsUnique_perm_mem_transversal {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : FreeShift Δ) :
    ∃! σ : Equiv.Perm (Fin Δ), freeAct (permSD σ) y ∈ transversalSet hΔ := by
  classical
  have hex : ∀ (s : Finset (Equiv.Perm (Fin Δ))), s.Nonempty →
      ∃ σ₀ ∈ s, ∀ τ ∈ s, τ ≠ σ₀ →
        lexLT hΔ (freeAct (permSD σ₀) y).1 (freeAct (permSD τ) y).1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨σ₀, hσ₀s, hmin⟩ := ih hs
        have hne_val : (freeAct (permSD a) y).1 ≠ (freeAct (permSD σ₀) y).1 := fun heq ↦ by
          have hpeq : a = σ₀ :=
            congrArg Semidirect.perm (freeAct_injective_group y (Subtype.ext heq))
          exact ha (hpeq ▸ hσ₀s)
        rcases lexLT_trichotomous hΔ hne_val with hlt | hgt
        · refine ⟨a, Finset.mem_insert_self a s, fun τ hτ hτne ↦ ?_⟩
          have hτs : τ ∈ s := (Finset.mem_insert.mp hτ).resolve_left hτne
          by_cases hτσ : τ = σ₀
          · exact hτσ ▸ hlt
          · exact lexLT_trans hΔ hlt (hmin τ hτs hτσ)
        · refine ⟨σ₀, Finset.mem_insert_of_mem hσ₀s, fun τ hτ hτne ↦ ?_⟩
          rcases Finset.mem_insert.mp hτ with rfl | hτs
          · exact hgt
          · exact hmin τ hτs hτne
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        exact ⟨a, Finset.mem_singleton_self a, fun τ hτ hτne ↦
          False.elim (hτne (Finset.mem_singleton.mp hτ))⟩
  obtain ⟨σ₀, _, hmin⟩ := hex Finset.univ Finset.univ_nonempty
  refine ⟨σ₀, ?_, ?_⟩
  · intro τ hτ
    have hne : τ * σ₀ ≠ σ₀ := fun h ↦ hτ (mul_right_cancel (h.trans (one_mul σ₀).symm))
    have hlt := hmin (τ * σ₀) (Finset.mem_univ _) hne
    rwa [← permSD_mul_permSD, freeAct_mul] at hlt
  · intro σ₁ hσ₁
    by_contra hne
    have h1 := hσ₁ (σ₀ * σ₁⁻¹) (fun h ↦ hne (eq_of_mul_inv_eq_one h).symm)
    rw [← freeAct_mul, permSD_mul_permSD, inv_mul_cancel_right] at h1
    exact lexLT_irrefl hΔ _ (lexLT_trans hΔ h1 (hmin σ₁ (Finset.mem_univ _) hne))

private noncomputable def projT {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : FreeShift Δ) : Transversal hΔ :=
  ⟨freeAct (permSD (existsUnique_perm_mem_transversal hΔ y).choose) y,
    (existsUnique_perm_mem_transversal hΔ y).choose_spec.1⟩

private lemma projT_eq_of_perm {Δ : ℕ} (hΔ : 2 ≤ Δ) {y : FreeShift Δ}
    {σ : Equiv.Perm (Fin Δ)} (hmem : freeAct (permSD σ) y ∈ transversalSet hΔ) :
    projT hΔ y = ⟨freeAct (permSD σ) y, hmem⟩ :=
  Subtype.ext (by
    have huniq := (existsUnique_perm_mem_transversal hΔ y).choose_spec.2 σ hmem
    simp only [projT, huniq])

private lemma projT_val_eq_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : FreeShift Δ) (t : Transversal hΔ) :
    projT hΔ y = t ↔ ∃ σ : Equiv.Perm (Fin Δ), freeAct (permSD σ) y = t.1 :=
  ⟨fun h ↦ ⟨(existsUnique_perm_mem_transversal hΔ y).choose, congrArg Subtype.val h⟩,
   fun ⟨σ, hσ⟩ ↦ by rw [projT_eq_of_perm hΔ (hσ ▸ t.2)]; exact Subtype.ext hσ⟩

private lemma projT_permSD {Δ : ℕ} (hΔ : 2 ≤ Δ) (σ : Equiv.Perm (Fin Δ)) (y : FreeShift Δ) :
    projT hΔ (freeAct (permSD σ) y) = projT hΔ y := by
  rw [projT_val_eq_iff]
  obtain ⟨τ, hτ⟩ := (projT_val_eq_iff hΔ y (projT hΔ y)).mp rfl
  exact ⟨τ * σ⁻¹, by rw [← freeAct_mul, permSD_mul_permSD, inv_mul_cancel_right, hτ]⟩

private lemma projT_coe {Δ : ℕ} (hΔ : 2 ≤ Δ) (t : Transversal hΔ) : projT hΔ t.1 = t :=
  (projT_val_eq_iff hΔ t.1 t).mpr ⟨1, freeAct_one t.1⟩

private lemma continuous_projT {Δ : ℕ} (hΔ : 2 ≤ Δ) : Continuous (projT hΔ) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro y
  let σ := (existsUnique_perm_mem_transversal hΔ y).choose
  have hU_open : IsOpen (freeAct (permSD σ) ⁻¹' transversalSet hΔ) :=
    (isClopen_transversalSet hΔ).isOpen.preimage (continuous_freeAct (permSD σ))
  have hEq : (fun z ↦ (projT hΔ z).1) =ᶠ[nhds y] freeAct (permSD σ) := by
    filter_upwards [hU_open.mem_nhds
      (existsUnique_perm_mem_transversal hΔ y).choose_spec.1] with z hz
    exact congrArg Subtype.val (projT_eq_of_perm hΔ hz)
  exact ((continuous_freeAct (permSD σ)).continuousAt).congr hEq.symm

private lemma isOpenMap_projT {Δ : ℕ} (hΔ : 2 ≤ Δ) : IsOpenMap (projT hΔ) := by
  intro U hU
  have heq : projT hΔ '' U =
      Subtype.val ⁻¹' (⋃ σ : Equiv.Perm (Fin Δ), freeAct (permSD σ) '' U) := by
    ext t; simp only [mem_image, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨y, hyU, hyt⟩ ↦ let ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ y t).mp hyt; ⟨σ, y, hyU, hσ⟩,
      fun ⟨σ, y, hyU, hσ⟩ ↦ ⟨y, hyU, (projT_val_eq_iff hΔ y t).mpr ⟨σ, hσ⟩⟩⟩
  rw [heq]
  exact (isOpen_iUnion fun σ ↦ (freeHomeo (permSD σ)).isOpenMap U hU).preimage
    continuous_subtype_val

/-! ### Section 4: The Acyclic Borel Truly `Δ`-Regular Schreier Graph on `T` -/

private noncomputable def shiftGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) : SimpleGraph (Transversal hΔ) where
  Adj x₁ x₂ := ∃ i : Fin Δ, projT hΔ (freeAct (genSD i) x₁.1) = x₂
  symm := ⟨fun x₁ x₂ ⟨i, hi⟩ ↦ by
    subst hi
    obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ (freeAct (genSD i) x₁.1) _).mp rfl
    refine ⟨σ i, (projT_val_eq_iff hΔ _ x₁).mpr ⟨σ⁻¹, ?_⟩⟩
    have hinv : σ⁻¹ (σ i) = i := by simp
    have hgrp : permSD σ⁻¹ * genSD (σ i) * permSD σ * genSD i = 1 := by
      calc permSD σ⁻¹ * genSD (σ i) * permSD σ * genSD i
          = permSD σ⁻¹ * (genSD (σ i) * permSD σ) * genSD i := by group
        _ = permSD σ⁻¹ * (permSD σ * genSD (σ⁻¹ (σ i))) * genSD i := by rw [genSD_mul_permSD]
        _ = (permSD σ⁻¹ * permSD σ) * (genSD i * genSD i) := by rw [hinv]; group
        _ = 1 := by rw [permSD_mul_permSD, inv_mul_cancel, genSD_mul_self, mul_one]; rfl
    rw [← hσ, ← freeAct_mul, ← freeAct_mul, ← freeAct_mul, hgrp]
    exact freeAct_one x₁.1⟩
  loopless := ⟨fun x ⟨i, hi⟩ ↦ by
    obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ _ x).mp hi
    rw [← freeAct_mul] at hσ
    have h1 := freeAct_injective_group x.1 (hσ.trans (freeAct_one x.1).symm)
    have hlen0 : wordLen (permSD σ * genSD i) = 0 := by rw [h1]; rfl
    have hlen1 : wordLen (permSD σ * genSD i) = 1 := by
      change (1 * permAct σ (genWord i)).1.length = 1; rw [one_mul, permAct_genWord]; rfl
    omega⟩

private lemma shiftGraph_adj_projT {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : FreeShift Δ) (i : Fin Δ) :
    (shiftGraph hΔ).Adj (projT hΔ y) (projT hΔ (freeAct (genSD i) y)) := by
  obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ y (projT hΔ y)).mp rfl
  refine ⟨σ i, ?_⟩
  have hinv : σ⁻¹ (σ i) = i := by simp
  rw [← hσ, ← freeAct_mul, genSD_mul_permSD, hinv, freeAct_mul, projT_permSD]

private lemma shiftGraph_step_injective {Δ : ℕ} (hΔ : 2 ≤ Δ) (y : FreeShift Δ) :
    Function.Injective (fun i : Fin Δ ↦ projT hΔ (freeAct (genSD i) y)) := by
  intro i j h
  obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ (freeAct (genSD i) y) _).mp h
  obtain ⟨τ, hτ⟩ := (projT_val_eq_iff hΔ (freeAct (genSD j) y) _).mp rfl
  rw [← hτ, ← freeAct_mul, ← freeAct_mul] at hσ
  have heq := freeAct_injective_group y hσ
  have hperm : σ = τ := by
    have := congrArg Semidirect.perm heq
    simpa [sd_mul_perm, permSD, genSD] using this
  subst hperm
  have hword : permAct σ (genWord i) = permAct σ (genWord j) := by
    have := congrArg Semidirect.word heq
    simpa [sd_mul_word, permSD, genSD, one_mul] using this
  rw [permAct_genWord, permAct_genWord] at hword
  exact σ.injective (List.cons.inj (congrArg Subtype.val hword)).1

private lemma isTrulyRegular_shiftGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    RegGraph.IsTrulyRegularSimpleGraph Δ (shiftGraph hΔ) := by
  rw [RegGraph.isTrulyRegularSimpleGraph_iff]
  intro x
  have hset : (shiftGraph hΔ).neighborSet x =
      Set.range (fun i : Fin Δ ↦ projT hΔ (freeAct (genSD i) x.1)) := by
    ext z; simp [SimpleGraph.mem_neighborSet, shiftGraph]
  rw [hset]
  exact ⟨Set.finite_range _, by
    rw [Set.ncard_range_of_injective (shiftGraph_step_injective hΔ x.1), Nat.card_fin]⟩

private lemma shiftGraph_adj_exists_step {Δ : ℕ} (hΔ : 2 ≤ Δ) {y : FreeShift Δ}
    {v : Transversal hΔ} (hadj : (shiftGraph hΔ).Adj (projT hΔ y) v) :
    ∃ i : Fin Δ, projT hΔ (freeAct (genSD i) y) = v := by
  obtain ⟨j, rfl⟩ := hadj
  obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ y (projT hΔ y)).mp rfl
  exact ⟨σ⁻¹ j, by rw [← hσ, ← freeAct_mul, genSD_mul_permSD, freeAct_mul, projT_permSD]⟩

private lemma foldl_genSD_eq {Δ : ℕ} (l : List (Fin Δ)) (hl : l.IsChain (· ≠ ·))
    (y : FreeShift Δ) :
    l.foldl (fun z i ↦ freeAct (genSD i) z) y =
      freeAct ⟨⟨l.reverse, isChain_ne_reverse hl⟩, 1⟩ y := by
  induction l generalizing y with
  | nil => exact (freeAct_one y).symm
  | cons i t ih =>
    simp only [List.foldl_cons]
    rw [ih hl.tail (freeAct (genSD i) y), ← freeAct_mul]
    congr 1
    rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm]
    refine ⟨Subtype.ext ?_, (mul_one 1).symm⟩
    change (t.reverse.foldr consRed (permAct 1 (genWord i))).1 = (i :: t).reverse
    rw [permAct_one, List.reverse_cons]
    have hrev : (t.reverse ++ [i]).IsChain (· ≠ ·) := by
      rw [← List.reverse_cons]; exact isChain_ne_reverse hl
    have hred : t.reverse.foldr consRed (genWord i) = reduceWord (t.reverse ++ [i]) := by
      rw [reduceWord, List.foldr_append]; rfl
    rw [hred]
    exact congrArg Subtype.val (reduceWord_of_red ⟨t.reverse ++ [i], hrev⟩)

private lemma walk_lift {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ {u w : Transversal hΔ} (p : (shiftGraph hΔ).Walk u w) (y : FreeShift Δ),
      projT hΔ y = u → p.edges.Nodup →
      ∃ l : List (Fin Δ), l.IsChain (· ≠ ·) ∧ l.length = p.length ∧
        projT hΔ (l.foldl (fun z i ↦ freeAct (genSD i) z) y) = w ∧
        (∀ {v} (h : (shiftGraph hΔ).Adj u v) (p' : (shiftGraph hΔ).Walk v w),
          p = .cons h p' → ∃ i t, l = i :: t ∧ projT hΔ (freeAct (genSD i) y) = v)
  | u, _, .nil, y, hy, _ =>
    ⟨[], List.isChain_nil, rfl, hy, fun _ _ h ↦ by cases h⟩
  | u, w, .cons (v := v) hadj p', y, hy, hnodup => by
    obtain ⟨i, hi⟩ := shiftGraph_adj_exists_step hΔ (hy.symm ▸ hadj)
    obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨l', hl'c, hl'len, hl'end, hl'head⟩ :=
      walk_lift hΔ p' (freeAct (genSD i) y) hi hnodup'
    have hchain : (i :: l').IsChain (· ≠ ·) := by
      cases p' with
      | nil =>
        have : l' = [] := List.eq_nil_of_length_eq_zero hl'len
        subst this; exact List.isChain_singleton i
      | @cons _ v' _ hadj₂ p'' =>
        obtain ⟨i', t', rfl, hi'⟩ := hl'head hadj₂ p'' rfl
        refine List.isChain_cons_cons.mpr ⟨fun heq ↦ ?_, hl'c⟩
        subst heq
        rw [← freeAct_mul, genSD_mul_self, freeAct_one, hy] at hi'
        exact hnotmem (by
          simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.mem_cons]
          exact Or.inl (by simp [SimpleGraph.Dart.edge, hi', Sym2.eq_swap]))
    exact ⟨i :: l', hchain, by simp [hl'len], hl'end,
      fun _ _ heq ↦ by cases heq; exact ⟨i, l', rfl, hi⟩⟩

private lemma isAcyclic_shiftGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) : (shiftGraph hΔ).IsAcyclic := by
  intro x c hc
  obtain ⟨l, hlc, hllen, hlend, _⟩ := walk_lift hΔ c x.1 (projT_coe hΔ x) hc.edges_nodup
  rw [foldl_genSD_eq l hlc x.1] at hlend
  obtain ⟨σ, hσ⟩ := (projT_val_eq_iff hΔ _ x).mp hlend
  rw [← freeAct_mul] at hσ
  have h1 := freeAct_injective_group x.1 (hσ.trans (freeAct_one x.1).symm)
  have hlen0 : wordLen (permSD σ * ⟨⟨l.reverse, isChain_ne_reverse hlc⟩, 1⟩) = 0 := by
    rw [h1]; rfl
  have hlenl : wordLen (permSD σ * ⟨⟨l.reverse, isChain_ne_reverse hlc⟩, 1⟩) = l.length := by
    change (1 * permAct σ ⟨l.reverse, isChain_ne_reverse hlc⟩).1.length = l.length
    rw [one_mul, length_permAct, List.length_reverse]
  have hpos := hc.three_le_length
  omega

private lemma isBorelGraph_shiftGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    @SimpleGraph.IsBorelGraph _ (borel (Transversal hΔ)) (shiftGraph hΔ) := by
  let _ : MeasurableSpace (Transversal hΔ) := borel (Transversal hΔ)
  have _ : BorelSpace (Transversal hΔ) := ⟨rfl⟩
  have _ : PolishSpace (Transversal hΔ) := polishSpace_transversal hΔ
  rw [SimpleGraph.isBorelGraph_iff]
  have hclosed : IsClosed {p : Transversal hΔ × Transversal hΔ | (shiftGraph hΔ).Adj p.1 p.2} := by
    have heq : {p : Transversal hΔ × Transversal hΔ | (shiftGraph hΔ).Adj p.1 p.2} =
        ⋃ i : Fin Δ, {p : Transversal hΔ × Transversal hΔ |
          projT hΔ (freeAct (genSD i) p.1.1) = p.2} := by ext p; simp [shiftGraph]
    rw [heq]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq
      ((continuous_projT hΔ).comp
        ((continuous_freeAct (genSD i)).comp (continuous_subtype_val.comp continuous_fst)))
      continuous_snd
  exact hclosed.measurableSet

/-! ### Section 5: Proof of `BAIRE → Full` (`prop:bairetofull`) -/

private lemma semidirect_invariant_preimage_projT {Δ : ℕ} (hΔ : 2 ≤ Δ) {M : Set (Transversal hΔ)}
    (hM_inv : (shiftGraph hΔ).IsInvariantSet M) (g : Semidirect Δ) (y : FreeShift Δ) :
    freeAct g y ∈ projT hΔ ⁻¹' M ↔ y ∈ projT hΔ ⁻¹' M := by
  rcases g with ⟨⟨l, hl⟩, σ⟩
  have hfact : (⟨⟨l, hl⟩, σ⟩ : Semidirect Δ) = ⟨⟨l, hl⟩, 1⟩ * permSD σ := by
    rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm]
    exact ⟨by simp [permSD, permAct_one_word], by simp [permSD]⟩
  rw [hfact, freeAct_mul]
  have hperm : ∀ z : FreeShift Δ, freeAct (permSD σ) z ∈ projT hΔ ⁻¹' M ↔ z ∈ projT hΔ ⁻¹' M :=
    fun z ↦ by simp [mem_preimage, projT_permSD]
  suffices hword : ∀ (l' : List (Fin Δ)) (hl' : l'.IsChain (· ≠ ·)) (z : FreeShift Δ),
      freeAct ⟨⟨l', hl'⟩, 1⟩ z ∈ projT hΔ ⁻¹' M ↔ z ∈ projT hΔ ⁻¹' M from
    (hword l hl (freeAct (permSD σ) y)).trans (hperm y)
  intro l'
  induction l' with
  | nil => intro _ z; rw [show (⟨⟨[], _⟩, 1⟩ : Semidirect Δ) = 1 from rfl, freeAct_one]
  | cons i t ih =>
    intro hl' z
    have hsplit : (⟨⟨i :: t, hl'⟩, 1⟩ : Semidirect Δ) = genSD i * ⟨⟨t, hl'.tail⟩, 1⟩ := by
      rw [Semidirect.ext_iff', sd_mul_word, sd_mul_perm]
      refine ⟨Subtype.ext ?_, (mul_one 1).symm⟩
      change i :: t = (consRed i (permAct 1 ⟨t, hl'.tail⟩)).1
      rw [permAct_one]
      cases t with
      | nil => rfl
      | cons j t' =>
        have hij : i ≠ j := (List.isChain_cons_cons.mp hl').1
        simp [consRed, hij]
    rw [hsplit, freeAct_mul]
    exact (hM_inv (shiftGraph_adj_projT hΔ _ i)).symm.trans (ih hl'.tail z)

private def swapZeroOne {Δ : ℕ} (hΔ : 2 ≤ Δ) (u v : Fin Δ) : Equiv.Perm (Fin Δ) :=
  let σ₁ : Equiv.Perm (Fin Δ) := Equiv.swap ⟨0, by omega⟩ u
  (Equiv.swap ⟨1, by omega⟩ (σ₁.symm v)).trans σ₁

private lemma swapZeroOne_zero {Δ : ℕ} (hΔ : 2 ≤ Δ) {u v : Fin Δ} (huv : u ≠ v) :
    swapZeroOne hΔ u v ⟨0, by omega⟩ = u := by
  simp only [swapZeroOne, Equiv.trans_apply]
  have h01 : (⟨0, by omega⟩ : Fin Δ) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h0v : (⟨0, by omega⟩ : Fin Δ) ≠ (Equiv.swap ⟨0, by omega⟩ u).symm v := fun h ↦ by
    have hv := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin Δ) u) h
    simp only [Equiv.swap_apply_left, Equiv.apply_symm_apply] at hv
    exact huv hv
  rw [Equiv.swap_apply_of_ne_of_ne h01 h0v, Equiv.swap_apply_left]

private lemma swapZeroOne_one {Δ : ℕ} (hΔ : 2 ≤ Δ) (u v : Fin Δ) :
    swapZeroOne hΔ u v ⟨1, by omega⟩ = v := by
  simp only [swapZeroOne, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- Forward direction of Bernshteyn's theorem (`prop:bairetofull`): if an LCL `P` on `Δ`-regular
trees (`Δ ≥ 2`) belongs to `BAIRE`, then `P` is full. -/
theorem isFull_of_inBAIRE {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ]
    {P : LCL Δ Λ} (hB : InBAIRE P) : IsFull hΔ P := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  let _ : MeasurableSpace (Transversal hΔ) := borel (Transversal hΔ)
  have _ : BorelSpace (Transversal hΔ) := ⟨rfl⟩
  let _ : MeasurableSpace (FreeShift Δ) := borel (FreeShift Δ)
  have _ : BorelSpace (FreeShift Δ) := ⟨rfl⟩
  have _ : Countable (Semidirect Δ) := countable_semidirect Δ
  have _ : PolishSpace (FreeShift Δ) := polishSpace_freeShift Δ
  have _ : PolishSpace (Transversal hΔ) := polishSpace_transversal hΔ
  have _ : Nonempty (FreeShift Δ) := nonempty_freeShift hΔ
  obtain ⟨M, hM_meas, hM_meag, hM_inv, hregM, c, hc_borel, hc_col⟩ :=
    (inBAIRE_iff P).mp hB (Transversal hΔ) (shiftGraph hΔ)
      (isAcyclic_shiftGraph hΔ) (isTrulyRegular_shiftGraph hΔ) (isBorelGraph_shiftGraph hΔ)
  let Y' : Set (FreeShift Δ) := (projT hΔ ⁻¹' M)ᶜ
  have hM_pre_meag : IsMeagre (projT hΔ ⁻¹' M) :=
    hM_meag.preimage_of_isOpenMap (continuous_projT hΔ) (isOpenMap_projT hΔ)
  have hY'_meas : MeasurableSet Y' :=
    (hM_meas.preimage (continuous_projT hΔ).measurable).compl
  have hY'_inv : ∀ (g : Semidirect Δ) {y : FreeShift Δ}, y ∈ Y' → freeAct g y ∈ Y' := fun g y hy ↦
    by simpa [Y', mem_compl_iff, semidirect_invariant_preimage_projT hΔ hM_inv g y] using hy
  let cTilde : (y : FreeShift Δ) → y ∈ Y' → Fin Δ → Λ := fun y hy i ↦
    c ⟨(⟨projT hΔ y, hy⟩, ⟨projT hΔ (freeAct (genSD i) y), hY'_inv (genSD i) hy⟩),
      shiftGraph_adj_projT hΔ y i⟩
  let vMultiset : (y : FreeShift Δ) → y ∈ Y' → Multiset Λ := fun y hy ↦
    (Finset.univ : Finset (Fin Δ)).val.map (cTilde y hy)
  have hcTilde_perm : ∀ (σ : Equiv.Perm (Fin Δ)) (y : FreeShift Δ) (hy : y ∈ Y') (i : Fin Δ),
      cTilde (freeAct (permSD σ) y) (hY'_inv (permSD σ) hy) i = cTilde y hy (σ⁻¹ i) := by
    intro σ y hy i
    have h2 : projT hΔ (freeAct (genSD i) (freeAct (permSD σ) y)) =
        projT hΔ (freeAct (genSD (σ⁻¹ i)) y) := by
      rw [← freeAct_mul, genSD_mul_permSD, freeAct_mul, projT_permSD]
    exact congrArg c (Subtype.ext (Prod.ext (Subtype.ext (projT_permSD hΔ σ y)) (Subtype.ext h2)))
  have hcTilde_edge : ∀ (y : FreeShift Δ) (hy : y ∈ Y') (i : Fin Δ),
      ({cTilde y hy i, cTilde (freeAct (genSD i) y) (hY'_inv (genSD i) hy) i} : Multiset Λ) ∈
        P.E := by
    intro y hy i
    have hback : projT hΔ (freeAct (genSD i) (freeAct (genSD i) y)) = projT hΔ y := by
      rw [← freeAct_mul, genSD_mul_self, freeAct_one]
    have hE := ((LCL.isSimpleGraphColoring_iff P _ hregM c).mp hc_col).2
      ⟨projT hΔ y, hy⟩ ⟨projT hΔ (freeAct (genSD i) y), hY'_inv (genSD i) hy⟩
      (shiftGraph_adj_projT hΔ y i)
    have hsymm : cTilde (freeAct (genSD i) y) (hY'_inv (genSD i) hy) i =
        c ⟨(⟨projT hΔ (freeAct (genSD i) y), hY'_inv (genSD i) hy⟩, ⟨projT hΔ y, hy⟩),
          (shiftGraph_adj_projT hΔ y i).symm⟩ :=
      congrArg c (Subtype.ext (Prod.ext rfl (Subtype.ext hback)))
    rwa [hsymm]
  have hvMultiset_mem_V : ∀ (y : FreeShift Δ) (hy : y ∈ Y'), vMultiset y hy ∈ P.V := by
    intro y hy
    have heq := LCL.sgVertexColors_eq_map_of_bij ((shiftGraph hΔ).induce Mᶜ) hregM c
      ⟨projT hΔ y, hy⟩
      (fun i : Fin Δ ↦ (⟨projT hΔ (freeAct (genSD i) y), hY'_inv (genSD i) hy⟩ : ↥Mᶜ))
      (fun i ↦ shiftGraph_adj_projT hΔ y i)
      (fun i j h ↦ shiftGraph_step_injective hΔ y (congrArg Subtype.val h))
      (Fintype.card_fin Δ)
    change (Finset.univ : Finset (Fin Δ)).val.map (cTilde y hy) ∈ P.V
    rw [← heq]
    exact ((LCL.isSimpleGraphColoring_iff P _ hregM c).mp hc_col).1 ⟨projT hΔ y, hy⟩
  have hfiber_meas : ∀ (i : Fin Δ) (σ : Λ),
      MeasurableSet {y : FreeShift Δ | ∃ hy : y ∈ Y', cTilde y hy i = σ} := by
    intro i σ
    let ψ : ↥Y' → ↥Mᶜ × ↥Mᶜ := fun z ↦
      (⟨projT hΔ z.1, z.2⟩, ⟨projT hΔ (freeAct (genSD i) z.1), hY'_inv (genSD i) z.2⟩)
    have hψ_meas : Measurable ψ := Measurable.prodMk
      ((continuous_projT hΔ).measurable.comp measurable_subtype_coe).subtype_mk
      (((continuous_projT hΔ).comp
        (continuous_freeAct (genSD i))).measurable.comp measurable_subtype_coe).subtype_mk
    have hpre : MeasurableSet (ψ ⁻¹' {p : ↥Mᶜ × ↥Mᶜ |
        ∃ h : ((shiftGraph hΔ).induce Mᶜ).Adj p.1 p.2, c ⟨p, h⟩ = σ}) :=
      ((isBorelColoring_iff _ c).mp hc_borel σ).preimage hψ_meas
    have himg : Subtype.val '' (ψ ⁻¹' {p : ↥Mᶜ × ↥Mᶜ |
        ∃ h : ((shiftGraph hΔ).induce Mᶜ).Adj p.1 p.2, c ⟨p, h⟩ = σ}) =
        {y : FreeShift Δ | ∃ hy : y ∈ Y', cTilde y hy i = σ} := by
      ext y
      simp only [mem_image, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨⟨z, hz⟩, ⟨_, hc_eq⟩, hzy⟩ ↦ by subst hzy; exact ⟨hz, hc_eq⟩,
        fun ⟨hy, hc_eq⟩ ↦ ⟨⟨y, hy⟩, ⟨shiftGraph_adj_projT hΔ y i, hc_eq⟩, rfl⟩⟩
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe hY'_meas).measurableSet_image' hpre
  have hpred_meas : ∀ (Q : (Fin Δ → Λ) → Prop),
      MeasurableSet {y : FreeShift Δ | ∃ hy : y ∈ Y', Q (cTilde y hy)} := by
    intro Q
    have heq : {y : FreeShift Δ | ∃ hy : y ∈ Y', Q (cTilde y hy)} =
        ⋃ (f : Fin Δ → Λ) (_ : Q f), ⋂ i : Fin Δ,
          {y : FreeShift Δ | ∃ hy : y ∈ Y', cTilde y hy i = f i} := by
      ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact ⟨fun ⟨hy, hQ⟩ ↦ ⟨cTilde y hy, hQ, fun i ↦ ⟨hy, rfl⟩⟩,
        fun ⟨f, hQf, hf⟩ ↦ let ⟨hy, _⟩ := hf ⟨0, by omega⟩
          ⟨hy, by rwa [show cTilde y hy = f from funext fun i ↦ (hf i).2]⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun f ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun i ↦ hfiber_meas i (f i)
  let V' : Set (Multiset Λ) :=
    {v ∈ P.V | ¬ IsMeagre {y : FreeShift Δ | ∃ hy : y ∈ Y', vMultiset y hy = v}}
  have hPV_fin : P.V.Finite := by
    refine (Set.finite_range (fun f : Fin Δ → Λ ↦
      (Finset.univ : Finset (Fin Δ)).val.map f)).subset fun m hm ↦ ?_
    let l := m.toList
    have hlen : l.length = Δ := by rw [Multiset.length_toList, P.V_card m hm]
    refine ⟨fun i : Fin Δ ↦ l.get (i.cast hlen.symm), ?_⟩
    have hmap : ((List.finRange Δ).map (fun i : Fin Δ ↦ l.get (i.cast hlen.symm))) = l := by
      apply List.ext_get (by simp [hlen])
      intro n h1 h2; simp
    calc (Finset.univ : Finset (Fin Δ)).val.map (fun i : Fin Δ ↦ l.get (i.cast hlen.symm))
        = ↑((List.finRange Δ).map (fun i : Fin Δ ↦ l.get (i.cast hlen.symm))) := rfl
      _ = ↑l := by rw [hmap]
      _ = m := Multiset.coe_toList m
  have hV'_sub : V' ⊆ P.V := fun _ hv ↦ hv.1
  have hV'_fin : V'.Finite := hPV_fin.subset hV'_sub
  have hV'_nonempty : V'.Nonempty := by
    have hY'_not_meag : ¬ IsMeagre Y' := not_isMeagre_of_mem_residual hM_pre_meag
    have hcov : Y' ⊆ ⋃ v ∈ P.V, {y : FreeShift Δ | ∃ hy : y ∈ Y', vMultiset y hy = v} :=
      fun y hy ↦ mem_biUnion (hvMultiset_mem_V y hy) ⟨hy, rfl⟩
    obtain ⟨v, hvP, hvm⟩ :=
      exists_of_not_isMeagre_biUnion hPV_fin.countable fun h ↦ hY'_not_meag (h.mono hcov)
    exact ⟨v, hvP, hvm⟩
  let badV : Set (FreeShift Δ) :=
    ⋃ v ∈ P.V \ V', {y : FreeShift Δ | ∃ hy : y ∈ Y', vMultiset y hy = v}
  have hbadV_meag : IsMeagre badV :=
    isMeagre_biUnion hPV_fin.sdiff.countable fun v hv ↦ by
      by_contra hnm; exact hv.2 ⟨hv.1, hnm⟩
  let M_Y : Set (FreeShift Δ) := (projT hΔ ⁻¹' M) ∪ ⋃ g : Semidirect Δ, freeAct g ⁻¹' badV
  have hMY_meag : IsMeagre M_Y :=
    hM_pre_meag.union (isMeagre_iUnion fun g ↦ isMeagre_freeAct_preimage g hbadV_meag)
  have hMY_inv : ∀ (g : Semidirect Δ) {y : FreeShift Δ}, y ∉ M_Y → freeAct g y ∉ M_Y := by
    intro g y hy hmem; apply hy
    rcases hmem with h1 | h2
    · exact Or.inl ((semidirect_invariant_preimage_projT hΔ hM_inv g y).mp h1)
    · rcases mem_iUnion.mp h2 with ⟨h, hh⟩
      exact Or.inr (mem_iUnion.mpr ⟨h * g, by simpa [mem_preimage, freeAct_mul] using hh⟩)
  let A_set : Multiset Λ → Λ → Fin Δ → Set (FreeShift Δ) := fun a α i ↦
    {y : FreeShift Δ | ∃ hy : y ∈ Y', vMultiset y hy = a ∧ cTilde y hy i = α}
  have hA_not_meag : ∀ (a : Multiset Λ), a ∈ V' → ∀ (α : Λ), α ∈ a → ∀ (i : Fin Δ),
      ¬ IsMeagre (A_set a α i) := by
    intro a ha α hα i
    have hcov : {y : FreeShift Δ | ∃ hy : y ∈ Y', vMultiset y hy = a} ⊆
        ⋃ j : Fin Δ, A_set a α j := by
      intro y ⟨hy, hva⟩
      have hmem : α ∈ vMultiset y hy := hva.symm ▸ hα
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
      exact mem_iUnion.mpr ⟨j, hy, hva, hj⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin Δ, ¬ IsMeagre (A_set a α j₀) := by
      by_contra hall; push Not at hall
      exact ha.2 ((isMeagre_iUnion hall).mono hcov)
    intro hmeag; apply hj₀
    let τ : Equiv.Perm (Fin Δ) := Equiv.swap j₀ i
    have hsub : A_set a α j₀ ⊆ freeAct (permSD τ) ⁻¹' A_set a α i := by
      intro y ⟨hy, hva, hcj⟩
      refine ⟨hY'_inv (permSD τ) hy, ?_, ?_⟩
      · have hmap : vMultiset (freeAct (permSD τ) y) (hY'_inv (permSD τ) hy) =
            (Finset.univ : Finset (Fin Δ)).val.map (cTilde y hy ∘ (⇑(τ⁻¹))) :=
          Multiset.map_congr rfl fun k _ ↦ hcTilde_perm τ y hy k
        have hperm_univ : (Finset.univ : Finset (Fin Δ)).val.map (⇑(τ⁻¹)) = Finset.univ.val :=
          congrArg Finset.val (Finset.map_univ_equiv τ⁻¹)
        rw [hmap, ← Multiset.map_map, hperm_univ]
        exact hva
      · rw [hcTilde_perm τ y hy i]; simpa [τ] using hcj
    exact (isMeagre_freeAct_preimage (permSD τ) hmeag).mono hsub
  have hex_cyl : ∀ (a : Multiset Λ), a ∈ V' → ∀ (α : Λ), α ∈ a → ∀ (i : Fin Δ),
      ∃ (F : Finset (Semidirect Δ)) (φ : ShiftSpace Δ), IsMeagre (cylFree F φ \ A_set a α i) := by
    intro a ha α hα i
    have hmeas : MeasurableSet (A_set a α i) :=
      hpred_meas (fun f ↦ (Finset.univ : Finset (Fin Δ)).val.map f = a ∧ f i = α)
    obtain ⟨u, hu_open, hu_eq⟩ := hmeas.residualEq_isOpen
    have hres : IsMeagre {y : FreeShift Δ | y ∈ A_set a α i ↔ y ∈ u}ᶜ := by
      rw [IsMeagre, compl_compl]
      exact Filter.eventuallyEqSet_iff.mp hu_eq
    have hu_ne : u.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
      exact hA_not_meag a ha α hα i
        (hres.mono (by intro y hyA hEq; exact hEq.mp hyA))
    obtain ⟨y₀, hy₀u⟩ := hu_ne
    obtain ⟨W, hW_open, hWu⟩ := isOpen_induced_iff.mp hu_open
    have hy₀W : y₀.1 ∈ W := by rwa [← mem_preimage, hWu]
    rw [isOpen_pi_iff] at hW_open
    obtain ⟨F, V, hV, hFW⟩ := hW_open y₀.1 hy₀W
    have hcyl_sub : cylFree F y₀.1 ⊆ u := fun y hy ↦ by
      rw [← hWu]; exact hFW fun k hk ↦ by rw [hy k hk]; exact (hV k hk).2
    have hu_diff_meag : IsMeagre (u \ A_set a α i) :=
      hres.mono (by intro y ⟨hyu, hyA⟩ hEq; exact hyA (hEq.mpr hyu))
    exact ⟨F, y₀.1, hu_diff_meag.mono (sdiff_subset_sdiff_left hcyl_sub)⟩
  let Triples : Set (Multiset Λ × Λ × Fin Δ) := {t | t.1 ∈ V' ∧ t.2.1 ∈ t.1}
  have hTriples_fin : Triples.Finite :=
    (hV'_fin.prod (Set.finite_univ.prod Set.finite_univ)).subset fun _ ht ↦ ⟨ht.1, trivial, trivial⟩
  let F_of : Multiset Λ × Λ × Fin Δ → Finset (Semidirect Δ) := fun t ↦
    if h : t.1 ∈ V' ∧ t.2.1 ∈ t.1 then (hex_cyl t.1 h.1 t.2.1 h.2 t.2.2).choose else ∅
  let φ_of : Multiset Λ × Λ × Fin Δ → ShiftSpace Δ := fun t ↦
    if h : t.1 ∈ V' ∧ t.2.1 ∈ t.1 then (hex_cyl t.1 h.1 t.2.1 h.2 t.2.2).choose_spec.choose
    else fun _ ↦ false
  have hcyl_meag : ∀ (t : Multiset Λ × Λ × Fin Δ) (ht : t ∈ Triples),
      IsMeagre (cylFree (F_of t) (φ_of t) \ A_set t.1 t.2.1 t.2.2) := by
    intro t ht
    have ht' : t.1 ∈ V' ∧ t.2.1 ∈ t.1 := ht
    simp only [F_of, φ_of, dite_eq_left ht']
    exact (hex_cyl t.1 ht.1 t.2.1 ht.2 t.2.2).choose_spec.choose_spec
  let R : ℕ := hTriples_fin.toFinset.sup fun t ↦ (F_of t).sup wordLen
  have hF_bound : ∀ t ∈ Triples, ∀ k ∈ F_of t, wordLen k ≤ R := fun t ht k hk ↦
    (Finset.le_sup (f := wordLen) hk).trans
      (Finset.le_sup (f := fun t ↦ (F_of t).sup wordLen) (hTriples_fin.mem_toFinset.mpr ht))
  let L : ℕ := max 1 (2 * R + 2)
  refine (isFull_iff hΔ P).mpr ⟨L, V', hV'_nonempty, (isLFullSet_iff hΔ P L V').mpr
    ⟨le_max_left _ _, hV'_sub, ?_⟩⟩
  intro m hm c₀ hc₀_start hc₀_end
  have hm1 : 1 ≤ m := (le_max_left 1 (2 * R + 2)).trans hm
  have hmR : 2 * R < m := lt_of_lt_of_le (by omega) ((le_max_right 1 (2 * R + 2)).trans hm)
  let a : Multiset Λ := LCL.vertexColors (regPath hΔ m) c₀ 0
  let b : Multiset Λ := LCL.vertexColors (regPath hΔ m) c₀ (Fin.last m)
  let α : Λ := c₀ ⟨(0, regPathPortEdge 0 ⟨1, by omega⟩), regPath_inc_port hΔ m 0 ⟨1, by omega⟩⟩
  let β : Λ := c₀ ⟨(Fin.last m, regPathPortEdge (Fin.last m) ⟨0, by omega⟩),
    regPath_inc_port hΔ m (Fin.last m) ⟨0, by omega⟩⟩
  have hα : α ∈ a := (LCL.mem_vertexColors (regPath hΔ m) c₀ 0).mpr
    ⟨regPathPortEdge 0 ⟨1, by omega⟩, regPath_inc_port hΔ m 0 ⟨1, by omega⟩, rfl⟩
  have hβ : β ∈ b := (LCL.mem_vertexColors (regPath hΔ m) c₀ (Fin.last m)).mpr
    ⟨regPathPortEdge (Fin.last m) ⟨0, by omega⟩,
      regPath_inc_port hΔ m (Fin.last m) ⟨0, by omega⟩, rfl⟩
  let t₁ : Multiset Λ × Λ × Fin Δ := (a, α, altGen hΔ 0)
  let t₂ : Multiset Λ × Λ × Fin Δ := (b, β, altGen hΔ (m - 1))
  have ht₁ : t₁ ∈ Triples := ⟨hc₀_start, hα⟩
  have ht₂ : t₂ ∈ Triples := ⟨hc₀_end, hβ⟩
  let γ : Semidirect Δ := altSD hΔ m
  let W_Y : Set (FreeShift Δ) := cylFree (F_of t₁) (φ_of t₁) ∩
    (freeAct γ ⁻¹' cylFree (F_of t₂) (φ_of t₂))
  have hW_open : IsOpen W_Y :=
    (isOpen_cylFree _ _).inter ((isOpen_cylFree _ _).preimage (continuous_freeAct γ))
  have hW_ne : W_Y.Nonempty := cylFree_inter_freeAct_nonempty hΔ
    (hF_bound t₁ ht₁) (hF_bound t₂ ht₂) (by rwa [wordLen_altSD])
  let Bad : Set (FreeShift Δ) := M_Y ∪ (cylFree (F_of t₁) (φ_of t₁) \ A_set t₁.1 t₁.2.1 t₁.2.2) ∪
    (freeAct γ ⁻¹' (cylFree (F_of t₂) (φ_of t₂) \ A_set t₂.1 t₂.2.1 t₂.2.2))
  have hBad_meag : IsMeagre Bad :=
    (hMY_meag.union (hcyl_meag t₁ ht₁)).union (isMeagre_freeAct_preimage γ (hcyl_meag t₂ ht₂))
  have hW_diff_ne : (W_Y \ Bad).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact not_isMeagre_of_isOpen hW_open hW_ne (hBad_meag.mono hemp)
  obtain ⟨y₀, ⟨hy₀_1, hy₀_2⟩, hy₀_notBad⟩ := hW_diff_ne
  have hy₀_notMY : y₀ ∉ M_Y := fun h ↦ hy₀_notBad (Or.inl (Or.inl h))
  have hy₀_A₁ : y₀ ∈ A_set t₁.1 t₁.2.1 t₁.2.2 := by
    by_contra hnot; exact hy₀_notBad (Or.inl (Or.inr ⟨hy₀_1, hnot⟩))
  have hym_A₂ : freeAct γ y₀ ∈ A_set t₂.1 t₂.2.1 t₂.2.2 := by
    by_contra hnot; exact hy₀_notBad (Or.inr ⟨hy₀_2, hnot⟩)
  let y_seq : ℕ → FreeShift Δ := fun k ↦ freeAct (altSD hΔ k) y₀
  have hy_notMY : ∀ k : ℕ, y_seq k ∉ M_Y := fun k ↦ hMY_inv (altSD hΔ k) hy₀_notMY
  have hy_in_Y' : ∀ k : ℕ, y_seq k ∈ Y' := fun k hM ↦ hy_notMY k (Or.inl hM)
  have hy_in_V' : ∀ k : ℕ, vMultiset (y_seq k) (hy_in_Y' k) ∈ V' := fun k ↦ by
    have hvP := hvMultiset_mem_V (y_seq k) (hy_in_Y' k)
    by_contra hnotV'; apply hy_notMY k
    refine Or.inr (mem_iUnion.mpr ⟨1, ?_⟩)
    rw [mem_preimage, freeAct_one]
    exact mem_biUnion ⟨hvP, hnotV'⟩ ⟨hy_in_Y' k, rfl⟩
  have hy_0_col : cTilde (y_seq 0) (hy_in_Y' 0) (altGen hΔ 0) = α := by
    have h0 : y_seq 0 = y₀ := freeAct_one y₀
    obtain ⟨_, _, hcα⟩ := hy₀_A₁; convert hcα using 2
  have hy_m_col : cTilde (y_seq m) (hy_in_Y' m) (altGen hΔ (m - 1)) = β := by
    obtain ⟨_, _, hcβ⟩ := hym_A₂; exact hcβ
  let portPerm : Fin (m + 1) → Equiv.Perm (Fin Δ) := fun k ↦
    swapZeroOne hΔ (altGen hΔ (k.val - 1)) (altGen hΔ k.val)
  let cPath : (regPath hΔ m).HalfEdge → Λ := fun h ↦
    if h.1.1 = 0 ∨ h.1.1 = Fin.last m then c₀ h
    else cTilde (y_seq h.1.1.val) (hy_in_Y' h.1.1.val)
      (portPerm h.1.1 ((regPath_inc hΔ m h.1.1 h.1.2).mp h.2).choose)
  have hcPath_port : ∀ (k : Fin (m + 1)) (_ : k ≠ 0) (_ : k ≠ Fin.last m) (p : Fin Δ),
      cPath ⟨(k, regPathPortEdge k p), regPath_inc_port hΔ m k p⟩ =
        cTilde (y_seq k.val) (hy_in_Y' k.val) (portPerm k p) := by
    intro k hk0 hkm p
    have hnot : ¬ (k = 0 ∨ k = Fin.last m) := not_or.mpr ⟨hk0, hkm⟩
    simp only [cPath, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    rw [regPathPortEdge_injective k
      ((regPath_inc hΔ m k (regPathPortEdge k p)).mp (regPath_inc_port hΔ m k p)).choose_spec]
  have hcPath_end : ∀ h : (regPath hΔ m).HalfEdge,
      h.1.1 = 0 ∨ h.1.1 = Fin.last m → cPath h = c₀ h := fun h hh ↦ by simp [cPath, hh]
  have hcPath_V' : ∀ z : Fin (m + 1), LCL.vertexColors (regPath hΔ m) cPath z ∈ V' := by
    intro z
    by_cases hz : z = 0 ∨ z = Fin.last m
    · rw [LCL.vertexColors_congr _ fun e he ↦ hcPath_end ⟨(z, e), he⟩ hz]
      rcases hz with rfl | rfl; exacts [hc₀_start, hc₀_end]
    · push Not at hz
      have hmap : LCL.vertexColors (regPath hΔ m) cPath z =
          (Finset.univ : Finset (Fin Δ)).val.map
            (cTilde (y_seq z.val) (hy_in_Y' z.val) ∘ (⇑(portPerm z))) := by
        rw [vertexColors_regPath hΔ m cPath z]
        exact Multiset.map_congr rfl fun p _ ↦ hcPath_port z hz.1 hz.2 p
      have hperm_univ :
          (Finset.univ : Finset (Fin Δ)).val.map (⇑(portPerm z)) = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv (portPerm z))
      rw [hmap, ← Multiset.map_map, hperm_univ]
      exact hy_in_V' z.val
  refine ⟨cPath, hcPath_end, (LCL.isColoring_iff P (regPath hΔ m) cPath).mpr
    ⟨fun z ↦ hV'_sub (hcPath_V' z), ?_⟩, hcPath_V'⟩
  intro e x y hx hy hxy
  cases e with
  | inr p =>
    exact False.elim (hxy (((regPath_inc_inr hΔ m x p).mp hx).trans
      ((regPath_inc_inr hΔ m y p).mp hy).symm))
  | inl r =>
    have hleft_col : ∀ (hr : (regPath hΔ m).inc r.castSucc (Sum.inl r)),
        cPath ⟨(r.castSucc, Sum.inl r), hr⟩ =
          cTilde (y_seq r.val) (hy_in_Y' r.val) (altGen hΔ r.val) := by
      intro hr
      have hport : regPathPortEdge (Δ := Δ) r.castSucc ⟨1, by omega⟩ = Sum.inl r := by
        simp [regPathPortEdge_def, r.isLt]
      rw [show (⟨(r.castSucc, Sum.inl r), hr⟩ : (regPath hΔ m).HalfEdge) =
          ⟨(r.castSucc, regPathPortEdge r.castSucc ⟨1, by omega⟩),
            regPath_inc_port hΔ m r.castSucc ⟨1, by omega⟩⟩ from
        Subtype.ext (Prod.ext rfl hport.symm)]
      by_cases hr0 : r.castSucc = 0
      · have hrval : r.val = 0 := congrArg Fin.val hr0
        rw [hcPath_end _ (Or.inl hr0)]
        rw [show (⟨(r.castSucc, regPathPortEdge r.castSucc ⟨1, by omega⟩),
              regPath_inc_port hΔ m r.castSucc ⟨1, by omega⟩⟩ : (regPath hΔ m).HalfEdge) =
            ⟨(0, regPathPortEdge 0 ⟨1, by omega⟩),
              regPath_inc_port hΔ m 0 ⟨1, by omega⟩⟩ from
          Subtype.ext (Prod.ext hr0 (by rw [hr0]))]
        rw [hrval, hy_0_col]
      · have hrm : r.castSucc ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [hcPath_port r.castSucc hr0 hrm ⟨1, by omega⟩]
        simp only [portPerm, Fin.val_castSucc, swapZeroOne_one]
    have hright_col : ∀ (hr : (regPath hΔ m).inc r.succ (Sum.inl r)),
        cPath ⟨(r.succ, Sum.inl r), hr⟩ =
          cTilde (y_seq (r.val + 1)) (hy_in_Y' (r.val + 1)) (altGen hΔ r.val) := by
      intro hr
      have hport : regPathPortEdge (Δ := Δ) r.succ ⟨0, by omega⟩ = Sum.inl r := by
        simp [regPathPortEdge_def]
      rw [show (⟨(r.succ, Sum.inl r), hr⟩ : (regPath hΔ m).HalfEdge) =
          ⟨(r.succ, regPathPortEdge r.succ ⟨0, by omega⟩),
            regPath_inc_port hΔ m r.succ ⟨0, by omega⟩⟩ from
        Subtype.ext (Prod.ext rfl hport.symm)]
      by_cases hrm : r.succ = Fin.last m
      · have hrval : r.val + 1 = m := congrArg Fin.val hrm
        rw [hcPath_end _ (Or.inr hrm)]
        rw [show (⟨(r.succ, regPathPortEdge r.succ ⟨0, by omega⟩),
              regPath_inc_port hΔ m r.succ ⟨0, by omega⟩⟩ : (regPath hΔ m).HalfEdge) =
            ⟨(Fin.last m, regPathPortEdge (Fin.last m) ⟨0, by omega⟩),
              regPath_inc_port hΔ m (Fin.last m) ⟨0, by omega⟩⟩ from
          Subtype.ext (Prod.ext hrm (by rw [hrm]))]
        rw [hrval, show r.val = m - 1 by omega, hy_m_col]
      · rw [hcPath_port r.succ (Fin.succ_ne_zero r) hrm ⟨0, by omega⟩]
        simp only [portPerm, Fin.val_succ, Nat.add_sub_cancel]
        rw [swapZeroOne_zero hΔ (altGen_ne_succ hΔ r.val)]
    have hedge : ({cTilde (y_seq r.val) (hy_in_Y' r.val) (altGen hΔ r.val),
        cTilde (y_seq (r.val + 1)) (hy_in_Y' (r.val + 1)) (altGen hΔ r.val)} : Multiset Λ) ∈
          P.E := by
      have hstep : y_seq (r.val + 1) = freeAct (genSD (altGen hΔ r.val)) (y_seq r.val) := by
        simp only [y_seq, altSD_succ, freeAct_mul]
      have hval : cTilde (y_seq (r.val + 1)) (hy_in_Y' (r.val + 1)) (altGen hΔ r.val) =
          cTilde (freeAct (genSD (altGen hΔ r.val)) (y_seq r.val))
            (hY'_inv (genSD (altGen hΔ r.val)) (hy_in_Y' r.val)) (altGen hΔ r.val) := by
        generalize hy_in_Y' (r.val + 1) = h1
        revert h1
        rw [hstep]
        intro _
        rfl
      rw [hval]
      exact hcTilde_edge (y_seq r.val) (hy_in_Y' r.val) (altGen hΔ r.val)
    rcases (regPath_inc_inl hΔ m x r).mp hx with rfl | rfl <;>
      rcases (regPath_inc_inl hΔ m y r).mp hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · rw [hleft_col hx, hright_col hy]; exact hedge
    · rw [hright_col hx, hleft_col hy, Multiset.pair_comm]; exact hedge
    · exact False.elim (hxy rfl)

end Papers.arxiv_2208_06689
