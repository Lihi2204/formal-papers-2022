module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2208_06858.Defs
public import Papers.arxiv_2208_06858.KneserAndPartition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blockers and Strict Monotonicity of `pDict`

Formalization of Section 3 (`main.tex:646–705`) and Theorem `\ref{thm:main}` (`main.tex:240–242`)
from Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858`), all under standard Lean axioms:

1. **Blockers (`main.tex:652–666`)**:
   `IsBlocker`, `IsDictBlocker`, finite-`n` `lemma_blockers_fin`, and asymptotic `lemma_blockers`.
2. **Tower Blocker Construction (`main.tex:672–704`)**:
   `blockerSize`, `blockerMeasure`, and `exists_dictBlockers` (incorporating the explicit
   `n ≥ n₀(d)` threshold needed for nonemptiness of all `2 * k(d)` partition parts).
3. **Strict Decay (`main.tex:240–242, 252, 681–686`)**:
   `corollary_pDict_succ_le`, `pDict_two_le_three_eighths`, and `theorem_main`.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset Filter

section Blockers

/-- A subset `A ⊆ (Fin t → B)` is a blocker for `(B, 𝒲)` if it intersects every winning set
in `winningSetFamily B 𝒲 t` (`main.tex:652–654`). -/
def IsBlocker (B : Type*) [Fintype B] [DecidableEq B] (𝒲 : Finset (Finset B)) (t : ℕ)
    (A : Finset (Fin t → B)) : Prop :=
  ∀ W ∈ winningSetFamily B 𝒲 t, ¬ Disjoint A W

/-- Definitional expansion of `IsBlocker`. -/
theorem isBlocker_def (B : Type*) [Fintype B] [DecidableEq B] (𝒲 : Finset (Finset B)) (t : ℕ)
    (A : Finset (Fin t → B)) :
    IsBlocker B 𝒲 t A ↔ ∀ W ∈ winningSetFamily B 𝒲 t, ¬ Disjoint A W :=
  Iff.rfl

/-- Characterization of `IsBlocker` via nonempty intersections. -/
theorem isBlocker_iff_inter_nonempty {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} {A : Finset (Fin t → B)} :
    IsBlocker B 𝒲 t A ↔ ∀ W ∈ winningSetFamily B 𝒲 t, (A ∩ W).Nonempty := by
  rw [isBlocker_def]
  exact forall₂_congr fun _ _ ↦ Finset.not_disjoint_iff_nonempty_inter

/-- A blocker for the `t`-player hats game on `{0, 1}^n` (`dictFamily n`). -/
def IsDictBlocker (t n : ℕ) (A : Finset (Fin t → Fin n → Bool)) : Prop :=
  IsBlocker (Fin n → Bool) (dictFamily n) t A

/-- Definitional expansion of `IsDictBlocker`. -/
theorem isDictBlocker_def (t n : ℕ) (A : Finset (Fin t → Fin n → Bool)) :
    IsDictBlocker t n A ↔ IsBlocker (Fin n → Bool) (dictFamily n) t A :=
  Iff.rfl

/-- Characterization of `IsDictBlocker` as `IsBlocker` for `dictFamily n`. -/
@[simp]
theorem isDictBlocker_iff {t n : ℕ} {A : Finset (Fin t → Fin n → Bool)} :
    IsDictBlocker t n A ↔ IsBlocker (Fin n → Bool) (dictFamily n) t A :=
  Iff.rfl

private theorem unifProb_sdiff_dictSet {n : ℕ} (i : Fin n) :
    unifProb (Finset.univ.filter fun x : Fin n → Bool ↦ x i = false) = (2 : ℝ)⁻¹ := by
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool ↦ x i = false) =
      Finset.univ \ dictSet n i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_dictSet_iff]
    cases x i <;> simp
  have hdict : unifProb (dictSet n i) = 1 / 2 := by
    rw [unifProb_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcast : (2 : ℝ) * ((dictSet n i).card : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast two_mul_card_dictSet i
    have hpow : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    rw [div_eq_iff hpow.ne']
    linarith
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by positivity
  rw [hfilt, unifProb_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Nat.cast_sub (Finset.card_le_univ _), sub_div, div_self hpos.ne', ← unifProb_def, hdict]
  norm_num

private theorem isLowerSet_coord_false {n : ℕ} (i : Fin n) :
    IsLowerSet ((Finset.univ.filter fun x : Fin n → Bool ↦ x i = false : Finset _) :
      Set (Fin n → Bool)) := by
  intro a b hle hb
  rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hi := hle i
  rw [hb.2] at hi
  cases hb' : b i
  · rfl
  · exact (Bool.false_lt_true.not_ge (hb' ▸ hi)).elim

private theorem isLowerSet_inter_coord_false {t n : ℕ} (coord : (Fin t → Fin n → Bool) → Fin n)
    (T : Finset (Fin t → Fin n → Bool)) :
    IsLowerSet ((Finset.univ.filter fun x₂ : Fin n → Bool ↦
      ∀ x₁ ∈ T, x₂ (coord x₁) = false : Finset _) : Set (Fin n → Bool)) := by
  intro a b hle hb
  rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
  refine ⟨Finset.mem_univ _, fun x₁ hx₁ ↦ ?_⟩
  have hi := hle (coord x₁)
  rw [hb.2 x₁ hx₁] at hi
  cases hb' : b (coord x₁)
  · rfl
  · exact (Bool.false_lt_true.not_ge (hb' ▸ hi)).elim

private theorem pow_half_le_unifProb_inter_coord_false {t n : ℕ}
    (coord : (Fin t → Fin n → Bool) → Fin n) (T : Finset (Fin t → Fin n → Bool)) :
    (2 : ℝ)⁻¹ ^ T.card ≤
      unifProb (Finset.univ.filter fun x₂ : Fin n → Bool ↦ ∀ x₁ ∈ T, x₂ (coord x₁) = false) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    let La : Finset (Fin n → Bool) := Finset.univ.filter fun x₂ ↦ x₂ (coord a) = false
    let LT : Finset (Fin n → Bool) := Finset.univ.filter fun x₂ ↦ ∀ x₁ ∈ T, x₂ (coord x₁) = false
    have hinter : (Finset.univ.filter fun x₂ : Fin n → Bool ↦
        ∀ x₁ ∈ insert a T, x₂ (coord x₁) = false) = La ∩ LT := by
      ext x₂
      simp [La, LT, Finset.mem_insert]
    rw [hinter]
    have hfkg := fkg_cube_lowerSet (isLowerSet_coord_false (coord a))
      (isLowerSet_inter_coord_false coord T)
    rw [unifProb_sdiff_dictSet (coord a)] at hfkg
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans hfkg

/-- **Lemma `\ref{blockers}` (finite-`n` form, `main.tex:656–666`)**:
pairwise disjoint `k`-element blockers covering measure `β` in `({0, 1}^n)^t` decrease the
maximal success probability from `t` to `t + 1` players by at least `2⁻¹ ^ k * β / k`. -/
theorem lemma_blockers_fin {t n r k : ℕ} {β : ℝ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (A : Fin r → Finset (Fin t → Fin n → Bool))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (hblock : ∀ j, IsDictBlocker t n (A j))
    (hcard : ∀ j, (A j).card = k)
    (hβ : unifProb (Finset.univ.biUnion A) = β) :
    pDictFin (t + 1) n ≤ pDictFin t n - (2 : ℝ)⁻¹ ^ k * β / k := by
  classical
  rw [lemma_p_succ_dict ht hn]
  have hpart_ne : {x : ℝ | ∃ V : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} →
      Finset (Fin t → Fin n → Bool),
      (∀ x₁ : Fin t → Fin n → Bool, ∃! W, x₁ ∈ V W) ∧
      x = (∑ x₂ : Fin n → Bool, sSup {r' : ℝ |
        ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (dictFamily n) t,
          r' = unifProb (W₁ ∩
            (Finset.univ.filter fun W : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} ↦
              x₂ ∈ W.1).biUnion V)}) /
        (Fintype.card (Fin n → Bool) : ℝ)}.Nonempty := by
    obtain ⟨W₀, hW₀⟩ := dictFamily_nonempty hn
    let V₀ : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} →
        Finset (Fin t → Fin n → Bool) := fun W ↦ if W = ⟨W₀, hW₀⟩ then Finset.univ else ∅
    exact ⟨_, V₀, fun _ ↦ ⟨⟨W₀, hW₀⟩, by simp [V₀], fun W hW ↦ by
      by_contra hne; simp [V₀, hne] at hW⟩, rfl⟩
  refine csSup_le hpart_ne ?_
  rintro _ ⟨V, hV, rfl⟩
  let S (x₂ : Fin n → Bool) : Finset (Fin t → Fin n → Bool) :=
    (Finset.univ.filter fun W : {W : Finset (Fin n → Bool) // W ∈ dictFamily n} ↦
      x₂ ∈ W.1).biUnion V
  let J (x₂ : Fin n → Bool) : Finset (Fin r) := Finset.univ.filter fun j ↦ Disjoint (A j) (S x₂)
  let N : ℕ := Fintype.card (Fin t → Fin n → Bool)
  let M : ℕ := Fintype.card (Fin n → Bool)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hw_ne : (winningSetFamily (Fin n → Bool) (dictFamily n) t).Nonempty :=
    winningSetFamily_nonempty (dictFamily_nonempty hn) t
  have hinner_le : ∀ (x₂ : Fin n → Bool),
      sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (dictFamily n) t,
        r' = unifProb (W₁ ∩ S x₂)} ≤ pDictFin t n - ((J x₂).card : ℝ) / (N : ℝ) := by
    intro x₂
    obtain ⟨W₀, hW₀⟩ := hw_ne
    refine csSup_le ⟨unifProb (W₀ ∩ S x₂), W₀, hW₀, rfl⟩ ?_
    rintro _ ⟨W₁, hW₁, rfl⟩
    have hmiss_card : (J x₂).card ≤ (W₁ \ S x₂).card := by
      have hpd : ((J x₂ : Set (Fin r))).PairwiseDisjoint fun j ↦ A j ∩ (W₁ \ S x₂) :=
        fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun y hyi hyj ↦
          Finset.disjoint_left.mp (hdisj hij) (Finset.mem_inter.mp hyi).1
            (Finset.mem_inter.mp hyj).1
      have hsub_sdiff : (J x₂).biUnion (fun j ↦ A j ∩ (W₁ \ S x₂)) ⊆ W₁ \ S x₂ :=
        Finset.biUnion_subset.mpr fun j _ ↦ Finset.inter_subset_right
      have hone_le : ∀ j ∈ J x₂, 1 ≤ (A j ∩ (W₁ \ S x₂)).card := fun j hj ↦ by
        obtain ⟨y, hy⟩ := isBlocker_iff_inter_nonempty.mp (hblock j) W₁ hW₁
        rw [Finset.mem_inter] at hy
        refine Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_sdiff.mpr ⟨hy.2, ?_⟩⟩⟩
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hj).2 hy.1
      calc
        (J x₂).card = ∑ _j ∈ J x₂, 1 := by simp
        _ ≤ ∑ j ∈ J x₂, (A j ∩ (W₁ \ S x₂)).card := Finset.sum_le_sum hone_le
        _ = ((J x₂).biUnion fun j ↦ A j ∩ (W₁ \ S x₂)).card := (Finset.card_biUnion hpd).symm
        _ ≤ (W₁ \ S x₂).card := Finset.card_le_card hsub_sdiff
    have hpart_card : (W₁ ∩ S x₂).card + (W₁ \ S x₂).card = W₁.card :=
      Finset.card_inter_add_card_sdiff W₁ (S x₂)
    have hcard_le : ((W₁ ∩ S x₂).card : ℝ) ≤ (W₁.card : ℝ) - ((J x₂).card : ℝ) := by
      have hnat : (W₁ ∩ S x₂).card + (J x₂).card ≤ W₁.card := by omega
      have hR : ((W₁ ∩ S x₂).card : ℝ) + ((J x₂).card : ℝ) ≤ (W₁.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hunif_W₁ : unifProb W₁ ≤ pDictFin t n := by
      rw [pDictFin_def]; exact unifProb_le_gameProb hW₁
    calc
      unifProb (W₁ ∩ S x₂) = ((W₁ ∩ S x₂).card : ℝ) / (N : ℝ) := unifProb_def _
      _ ≤ ((W₁.card : ℝ) - ((J x₂).card : ℝ)) / (N : ℝ) := by gcongr
      _ = unifProb W₁ - ((J x₂).card : ℝ) / (N : ℝ) := by rw [sub_div, ← unifProb_def]
      _ ≤ pDictFin t n - ((J x₂).card : ℝ) / (N : ℝ) := by linarith
  have hsum_sSup : (∑ x₂ : Fin n → Bool, sSup {r' : ℝ |
      ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (dictFamily n) t,
        r' = unifProb (W₁ ∩ S x₂)}) / (M : ℝ) ≤
      pDictFin t n - (∑ x₂ : Fin n → Bool, ((J x₂).card : ℝ)) / ((M : ℝ) * (N : ℝ)) := by
    have hsum1 : ∑ x₂ : Fin n → Bool, sSup {r' : ℝ |
        ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (dictFamily n) t,
          r' = unifProb (W₁ ∩ S x₂)} ≤
        ∑ x₂ : Fin n → Bool, (pDictFin t n - ((J x₂).card : ℝ) / (N : ℝ)) :=
      Finset.sum_le_sum fun x₂ _ ↦ hinner_le x₂
    have hsum2 : (∑ x₂ : Fin n → Bool, (pDictFin t n - ((J x₂).card : ℝ) / (N : ℝ))) / (M : ℝ) =
        pDictFin t n - (∑ x₂ : Fin n → Bool, ((J x₂).card : ℝ)) / ((M : ℝ) * (N : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div, sub_div, mul_div_cancel_left₀ _ hMpos.ne', div_div, mul_comm (N : ℝ)]
    exact (div_le_div_of_nonneg_right hsum1 hMpos.le).trans_eq hsum2
  let Wof : (Fin t → Fin n → Bool) → {W : Finset (Fin n → Bool) // W ∈ dictFamily n} :=
    fun x₁ ↦ (hV x₁).choose
  have hWof_mem : ∀ x₁, x₁ ∈ V (Wof x₁) := fun x₁ ↦ (hV x₁).choose_spec.1
  have hWof_uniq : ∀ x₁ W, x₁ ∈ V W → W = Wof x₁ := fun x₁ W hW ↦ (hV x₁).choose_spec.2 W hW
  let coord : (Fin t → Fin n → Bool) → Fin n := fun x₁ ↦
    (mem_dictFamily_iff.mp (Wof x₁).2).choose
  have hcoord : ∀ x₁, dictSet n (coord x₁) = (Wof x₁).1 := fun x₁ ↦
    (mem_dictFamily_iff.mp (Wof x₁).2).choose_spec
  have hS_iff : ∀ x₂ x₁, x₁ ∈ S x₂ ↔ x₂ (coord x₁) = true := fun x₂ x₁ ↦ by
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨W, hx₂, hx₁⟩
      have hEq := hWof_uniq x₁ W hx₁
      rw [hEq, ← hcoord x₁, mem_dictSet_iff] at hx₂
      exact hx₂
    · intro hx₂
      refine ⟨Wof x₁, ?_, hWof_mem x₁⟩
      rw [← hcoord x₁, mem_dictSet_iff]
      exact hx₂
  have hmiss_prob : ∀ j : Fin r,
      (2 : ℝ)⁻¹ ^ k ≤ unifProb (Finset.univ.filter fun x₂ : Fin n → Bool ↦ Disjoint (A j) (S x₂)) :=
    fun j ↦ by
      have hfilt : (Finset.univ.filter fun x₂ : Fin n → Bool ↦ Disjoint (A j) (S x₂)) =
          Finset.univ.filter fun x₂ : Fin n → Bool ↦ ∀ x₁ ∈ A j, x₂ (coord x₁) = false := by
        ext x₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, hS_iff,
          Bool.not_eq_true]
      rw [hfilt, ← hcard j]
      exact pow_half_le_unifProb_inter_coord_false coord (A j)
  have hdouble : (∑ x₂ : Fin n → Bool, ((J x₂).card : ℝ)) / ((M : ℝ) * (N : ℝ)) =
      (∑ j : Fin r, unifProb (Finset.univ.filter fun x₂ ↦ Disjoint (A j) (S x₂))) / (N : ℝ) := by
    have hnat : ∑ x₂ : Fin n → Bool, (J x₂).card =
        ∑ j : Fin r, (Finset.univ.filter fun x₂ : Fin n → Bool ↦ Disjoint (A j) (S x₂)).card := by
      simp_rw [J, Finset.card_filter]
      exact Finset.sum_comm
    have hR : ∑ x₂ : Fin n → Bool, ((J x₂).card : ℝ) =
        ∑ j : Fin r, ((Finset.univ.filter fun x₂ : Fin n → Bool ↦
          Disjoint (A j) (S x₂)).card : ℝ) := by
      exact_mod_cast hnat
    rw [hR, ← div_div, Finset.sum_div]
    simp_rw [unifProb_def]
    rfl
  have hr_eq : (r : ℝ) * (k : ℝ) / (N : ℝ) = β := by
    have hucard : (Finset.univ.biUnion A).card = r * k := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]
      simp [hcard]
    rw [← hβ, unifProb_def, hucard, Nat.cast_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlower : (2 : ℝ)⁻¹ ^ k * β / (k : ℝ) ≤
      (∑ x₂ : Fin n → Bool, ((J x₂).card : ℝ)) / ((M : ℝ) * (N : ℝ)) := by
    rw [hdouble]
    have hsum_ge : (r : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
        ∑ j : Fin r, unifProb (Finset.univ.filter fun x₂ ↦ Disjoint (A j) (S x₂)) := by
      calc
        (r : ℝ) * (2 : ℝ)⁻¹ ^ k = ∑ _j : Fin r, (2 : ℝ)⁻¹ ^ k := by simp
        _ ≤ ∑ j : Fin r, unifProb (Finset.univ.filter fun x₂ ↦ Disjoint (A j) (S x₂)) :=
          Finset.sum_le_sum fun j _ ↦ hmiss_prob j
    calc
      (2 : ℝ)⁻¹ ^ k * β / (k : ℝ)
          = (2 : ℝ)⁻¹ ^ k * ((r : ℝ) * (k : ℝ) / (N : ℝ)) / (k : ℝ) := by rw [hr_eq]
      _ = ((r : ℝ) * (2 : ℝ)⁻¹ ^ k) / (N : ℝ) := by
          field_simp [hkpos.ne', hNpos.ne']
      _ ≤ (∑ j : Fin r, unifProb (Finset.univ.filter fun x₂ ↦ Disjoint (A j) (S x₂))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_ge hNpos.le
  exact hsum_sSup.trans (by linarith)

/-- **Lemma `\ref{blockers}` (asymptotic form, `main.tex:656–666`)**:
if for all sufficiently large `n` there exist pairwise disjoint `k`-element `dictFamily n`-blockers
covering measure at least `β`, then `pDict (t + 1) ≤ pDict t - 2⁻¹ ^ k * β / k`. -/
theorem lemma_blockers {t k : ℕ} {β : ℝ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (r : ℕ) (A : Fin r → Finset (Fin t → Fin n → Bool)),
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ j, IsDictBlocker t n (A j) ∧ (A j).card = k) ∧
      β ≤ unifProb (Finset.univ.biUnion A)) :
    pDict (t + 1) ≤ pDict t - (2 : ℝ)⁻¹ ^ k * β / k := by
  obtain ⟨n₀, hn₀⟩ := h
  have hbound : ∀ n ≥ max n₀ 1,
      pDictFin (t + 1) n ≤ pDictFin t n - (2 : ℝ)⁻¹ ^ k * β / k := by
    intro n hn
    obtain ⟨r, A, hdisj, hblk, hβ⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
    have hfin := lemma_blockers_fin ht (le_trans (le_max_right _ _) hn) hk A hdisj
      (fun j ↦ (hblk j).1) (fun j ↦ (hblk j).2) rfl
    have hsub : (2 : ℝ)⁻¹ ^ k * β / (k : ℝ) ≤
        (2 : ℝ)⁻¹ ^ k * unifProb (Finset.univ.biUnion A) / (k : ℝ) := by
      gcongr
    linarith
  have hle_ev : ∀ᶠ n in Filter.atTop,
      pDictFin (t + 1) n ≤ pDictFin t n - (2 : ℝ)⁻¹ ^ k * β / k :=
    eventually_atTop.mpr ⟨max n₀ 1, hbound⟩
  exact le_of_tendsto_of_tendsto (tendsto_pDictFin (t + 1))
    ((tendsto_pDictFin t).sub_const _) hle_ev

end Blockers

section BlockerTower

/-- Blocker size sequence `k(d)` (`main.tex:673`): `k(1) = 2` and
`k(d + 1) = k(d) * Nat.choose (2 * k(d)) (k(d))` for `d ≥ 1`. -/
def blockerSize : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | d + 2 =>
    let k := blockerSize (d + 1)
    k * Nat.choose (2 * k) k

/-- Definitional expansion of `blockerSize`. -/
theorem blockerSize_def (d : ℕ) :
    blockerSize d = match d with
      | 0 => 1
      | 1 => 2
      | d' + 2 =>
        blockerSize (d' + 1) * Nat.choose (2 * blockerSize (d' + 1)) (blockerSize (d' + 1)) := by
  cases d with
  | zero => rfl
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' => rfl

/-- Value of `blockerSize 0`. -/
@[simp]
theorem blockerSize_zero : blockerSize 0 = 1 := by rfl

/-- Value of `blockerSize 1`. -/
@[simp]
theorem blockerSize_one : blockerSize 1 = 2 := by rfl

/-- Recurrence for `blockerSize` when `1 ≤ d`. -/
theorem blockerSize_succ {d : ℕ} (hd : 1 ≤ d) :
    blockerSize (d + 1) = blockerSize d * Nat.choose (2 * blockerSize d) (blockerSize d) := by
  rcases d with _ | d'
  · omega
  · rfl

/-- `blockerSize d` is strictly positive for all `d`. -/
theorem blockerSize_pos (d : ℕ) : 0 < blockerSize d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d'
    · simp
    · rw [blockerSize_succ (Nat.succ_pos d')]
      exact Nat.mul_pos ih (Nat.choose_pos (by omega))

/-- Blocker union-measure lower bound `β(d)` (`main.tex:673`): `β(1) = 1` and
`β(d + 1) = β(d) / (2 * Nat.choose (2 * k(d)) (k(d)))` for `d ≥ 1`. -/
noncomputable def blockerMeasure : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | d + 2 =>
    blockerMeasure (d + 1) / (2 * (Nat.choose (2 * blockerSize (d + 1)) (blockerSize (d + 1)) : ℝ))

/-- Definitional expansion of `blockerMeasure`. -/
theorem blockerMeasure_def (d : ℕ) :
    blockerMeasure d = match d with
      | 0 => 1
      | 1 => 1
      | d' + 2 =>
        blockerMeasure (d' + 1) /
          (2 * (Nat.choose (2 * blockerSize (d' + 1)) (blockerSize (d' + 1)) : ℝ)) := by
  cases d with
  | zero => rfl
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' => rfl

/-- Value of `blockerMeasure 0`. -/
@[simp]
theorem blockerMeasure_zero : blockerMeasure 0 = 1 := by rfl

/-- Value of `blockerMeasure 1`. -/
@[simp]
theorem blockerMeasure_one : blockerMeasure 1 = 1 := by rfl

/-- Recurrence for `blockerMeasure` when `1 ≤ d`. -/
theorem blockerMeasure_succ {d : ℕ} (hd : 1 ≤ d) :
    blockerMeasure (d + 1) =
      blockerMeasure d / (2 * (Nat.choose (2 * blockerSize d) (blockerSize d) : ℝ)) := by
  rcases d with _ | d'
  · omega
  · rfl

/-- `blockerMeasure d` is strictly positive for all `d`. -/
theorem blockerMeasure_pos (d : ℕ) : 0 < blockerMeasure d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d'
    · simp
    · rw [blockerMeasure_succ (Nat.succ_pos d')]
      have hch : 0 < Nat.choose (2 * blockerSize (d' + 1)) (blockerSize (d' + 1)) :=
        Nat.choose_pos (by omega)
      positivity

private theorem exists_dictBlockers_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : ℕ) (A : Fin r → Finset (Fin 1 → Fin n → Bool)),
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ j, IsDictBlocker 1 n (A j) ∧ (A j).card = blockerSize 1) ∧
      blockerMeasure 1 ≤ unifProb (Finset.univ.biUnion A) := by
  classical
  let HalfCube := {v : Fin 1 → Fin n → Bool // v 0 ⟨0, hn⟩ = true}
  let r := Fintype.card HalfCube
  let e : Fin r ≃ HalfCube := (Fintype.equivFin HalfCube).symm
  let flip : (Fin 1 → Fin n → Bool) → (Fin 1 → Fin n → Bool) := fun v _ i ↦ !(v 0 i)
  have hflip_invol : ∀ v, flip (flip v) = v := fun v ↦ by
    funext j i; rw [Fin.eq_zero j]; simp [flip]
  have hflip_bit : ∀ v, (flip v) 0 ⟨0, hn⟩ = !(v 0 ⟨0, hn⟩) := fun _ ↦ rfl
  let A : Fin r → Finset (Fin 1 → Fin n → Bool) := fun j ↦ {(e j).1, flip (e j).1}
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j₁ j₂ hj
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hene : (e j₁).1 ≠ (e j₂).1 := fun heq ↦ hj (e.injective (Subtype.ext heq))
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx2 | hx2
    · exact hene hx2
    · have hb := congrFun (congrFun hx2 0) ⟨0, hn⟩
      rw [(e j₁).2, hflip_bit, (e j₂).2] at hb
      simp at hb
    · have hb := congrFun (congrFun hx2 0) ⟨0, hn⟩
      rw [hflip_bit, (e j₁).2, (e j₂).2] at hb
      simp at hb
    · exact hene (by simpa [hflip_invol] using congrArg flip hx2)
  have hblk : ∀ j, IsDictBlocker 1 n (A j) ∧ (A j).card = blockerSize 1 := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [isDictBlocker_iff, isBlocker_iff_inter_nonempty]
      intro W hW
      obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW
      let g₀ : {p : Fin 1 // p ≠ 0} → Fin n → Bool := fun p ↦ (p.2 (Fin.eq_zero p.1)).elim
      obtain ⟨i, hi⟩ := mem_dictFamily_iff.mp (f 0 g₀).2
      have hmem_win : ∀ x : Fin 1 → Fin n → Bool, x ∈ f.winningSet ↔ x 0 i = true := by
        intro x
        rw [DirectStrategy.mem_winningSet_iff]
        constructor
        · intro hx
          have h0 := hx 0
          have harg : (fun p : {p : Fin 1 // p ≠ 0} ↦ x p.1) = g₀ := by
            funext p; exact (p.2 (Fin.eq_zero p.1)).elim
          rw [harg, ← hi, mem_dictSet_iff] at h0
          exact h0
        · intro hxi p
          rw [Fin.eq_zero p]
          have harg : (fun q : {q : Fin 1 // q ≠ 0} ↦ x q.1) = g₀ := by
            funext q; exact (q.2 (Fin.eq_zero q.1)).elim
          rw [harg, ← hi, mem_dictSet_iff]
          exact hxi
      cases hbit : (e j).1 0 i
      · refine ⟨flip (e j).1, Finset.mem_inter.mpr ⟨by simp [A], (hmem_win _).mpr ?_⟩⟩
        simp [flip, hbit]
      · exact ⟨(e j).1, Finset.mem_inter.mpr ⟨by simp [A], (hmem_win _).mpr hbit⟩⟩
    · have hne : (e j).1 ≠ flip (e j).1 := fun heq ↦ by
        have hb := congrFun (congrFun heq 0) ⟨0, hn⟩
        rw [(e j).2, hflip_bit, (e j).2] at hb
        simp at hb
      rw [blockerSize_one]
      exact Finset.card_pair hne
  have hunion : Finset.univ.biUnion A = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    rw [Finset.mem_biUnion]
    cases hx : x 0 ⟨0, hn⟩
    · refine ⟨e.symm ⟨flip x, by simp [flip, hx]⟩, Finset.mem_univ _, ?_⟩
      simp [A, hflip_invol]
    · exact ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [A]⟩
  refine ⟨r, A, hdisj, hblk, ?_⟩
  rw [hunion, unifProb_univ, blockerMeasure_one]

private def yVec {k n : ℕ} (f : Fin n → Fin (2 * k)) (I : Finset (Fin (2 * k))) :
    Fin n → Bool :=
  fun u ↦ decide (f u ∈ I)

private def ySet {k n : ℕ} (f : Fin n → Fin (2 * k)) : Finset (Fin n → Bool) :=
  ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).image (yVec f)

private theorem yVec_injOn_of_surjective {k n : ℕ} {f : Fin n → Fin (2 * k)}
    (hf : Function.Surjective f) :
    Set.InjOn (yVec f) ((Finset.univ : Finset (Fin (2 * k))).powersetCard k :
      Set (Finset (Fin (2 * k)))) := by
  intro I₁ _ I₂ _ hEq
  ext a
  obtain ⟨u, rfl⟩ := hf a
  have hu := congrFun hEq u
  simpa [yVec] using hu

private theorem card_ySet_of_surjective {k n : ℕ} {f : Fin n → Fin (2 * k)}
    (hf : Function.Surjective f) : (ySet f).card = Nat.choose (2 * k) k := by
  rw [ySet, Finset.card_image_of_injOn (yVec_injOn_of_surjective hf), Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private theorem card_filter_yVec_eq {k n : ℕ} {I : Finset (Fin (2 * k))}
    (hI : I.card = k) (v : Fin n → Bool) :
    (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I = v).card = k ^ n := by
  have hfilt : (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I = v) =
      Fintype.piFinset fun u : Fin n ↦ if v u then I else Finset.univ \ I := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      yVec]
    refine forall_congr' fun u ↦ ?_
    cases v u <;> simp
  rw [hfilt, Fintype.card_piFinset]
  have hcard_each : ∀ u : Fin n, (if v u then I else Finset.univ \ I).card = k := fun u ↦ by
    cases v u
    · simp [Finset.card_sdiff_of_subset (Finset.subset_univ I), hI]
      omega
    · simp [hI]
  simp [hcard_each]

private theorem unifProb_filter_yVec_mem {k n : ℕ} (hk : 1 ≤ k) {I : Finset (Fin (2 * k))}
    (hI : I.card = k) (C : Finset (Fin n → Bool)) :
    unifProb (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I ∈ C) = unifProb C := by
  have hsum : (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I ∈ C).card =
      ∑ v ∈ C, (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I = v).card := by
    exact (Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin n → Fin (2 * k))) C (fun f ↦ yVec f I)).symm
  have hcard : (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ yVec f I ∈ C).card =
      C.card * k ^ n := by
    rw [hsum]
    simp [card_filter_yVec_eq hI]
  have hkpos : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  rw [unifProb_def, unifProb_def, hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [mul_pow, mul_div_mul_right _ _ hkpos.ne']

private theorem unifProb_nonSurjective_le {k n : ℕ} (hk : 1 ≤ k) :
    unifProb (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ ¬ Function.Surjective f) ≤
      (2 * k : ℝ) * (((2 * k - 1 : ℕ) : ℝ) / (2 * k : ℝ)) ^ n := by
  let nonSurj := Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ ¬ Function.Surjective f
  let miss (a : Fin (2 * k)) :=
    Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦ ∀ u : Fin n, f u ≠ a
  have hsub : nonSurj ⊆ Finset.univ.biUnion miss := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2
    rw [Function.Surjective] at hnot
    push Not at hnot
    obtain ⟨a, ha⟩ := hnot
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hmiss_card : ∀ a : Fin (2 * k), (miss a).card = (2 * k - 1) ^ n := fun a ↦ by
    have hfilt : miss a = Fintype.piFinset fun _ : Fin n ↦
        (Finset.univ : Finset (Fin (2 * k))).erase a := by
      ext f
      simp [miss, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  have hcard_le : nonSurj.card ≤ (2 * k) * (2 * k - 1) ^ n := by
    calc
      nonSurj.card ≤ (Finset.univ.biUnion miss).card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin (2 * k), (miss a).card := Finset.card_biUnion_le
      _ = (2 * k) * (2 * k - 1) ^ n := by simp [hmiss_card]
  have hden : (Fintype.card (Fin n → Fin (2 * k)) : ℝ) = (2 * k : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [unifProb_def, hden]
  calc
    (nonSurj.card : ℝ) / (2 * k : ℝ) ^ n
        ≤ (((2 * k) * (2 * k - 1) ^ n : ℕ) : ℝ) / (2 * k : ℝ) ^ n := by gcongr
    _ = (2 * k : ℝ) * (((2 * k - 1 : ℕ) : ℝ) / (2 * k : ℝ)) ^ n := by
          push_cast; rw [mul_div_assoc, div_pow]

private theorem exists_disjoint_ySet_collection {k n : ℕ} (hk : 1 ≤ k)
    (hn_ns : unifProb (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦
      ¬ Function.Surjective f) < 1 / 4) :
    ∃ (s : ℕ) (f : Fin s → Fin n → Fin (2 * k)),
      (∀ j, Function.Surjective (f j)) ∧
      Pairwise (Function.onFun Disjoint fun j ↦ ySet (f j)) ∧
      1 / (2 * (Nat.choose (2 * k) k : ℝ)) ≤
        unifProb (Finset.univ.biUnion fun j ↦ ySet (f j)) := by
  classical
  let ℓ : ℕ := Nat.choose (2 * k) k
  have hℓpos : 1 ≤ ℓ := Nat.choose_pos (by omega)
  have hstep : ∀ (m : ℕ) (s : ℕ) (f : Fin s → Fin n → Fin (2 * k)),
      (∀ j, Function.Surjective (f j)) →
      Pairwise (Function.onFun Disjoint fun j ↦ ySet (f j)) →
      Fintype.card (Fin n → Bool) - (Finset.univ.biUnion fun j ↦ ySet (f j)).card ≤ m →
      ∃ (s' : ℕ) (g : Fin s' → Fin n → Fin (2 * k)),
        (∀ j, Function.Surjective (g j)) ∧
        Pairwise (Function.onFun Disjoint fun j ↦ ySet (g j)) ∧
        1 / (2 * (ℓ : ℝ)) ≤ unifProb (Finset.univ.biUnion fun j ↦ ySet (g j)) := by
    intro m
    induction m with
    | zero =>
      intro s f hf hdisj hm
      set C := Finset.univ.biUnion fun j ↦ ySet (f j)
      have hCuniv : C.card = Fintype.card (Fin n → Bool) := by
        have hle := Finset.card_le_univ C
        omega
      have hCprob : unifProb C = 1 := by
        rw [unifProb_def, hCuniv, div_self (by positivity)]
      refine ⟨s, f, hf, hdisj, ?_⟩
      change 1 / (2 * (ℓ : ℝ)) ≤ unifProb C
      rw [hCprob]
      have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓpos
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    | succ m ih =>
      intro s f hf hdisj hm
      set C := Finset.univ.biUnion fun j ↦ ySet (f j)
      by_cases hdone : 1 / (2 * (ℓ : ℝ)) ≤ unifProb C
      · exact ⟨s, f, hf, hdisj, hdone⟩
      · rw [not_le] at hdone
        let Idx := (Finset.univ : Finset (Fin (2 * k))).powersetCard k
        let nonSurj := Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦
          ¬ Function.Surjective f₀
        let hit := Idx.biUnion fun I ↦
          Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦ yVec f₀ I ∈ C
        let bad := nonSurj ∪ hit
        have hbad_prob : unifProb bad < 1 := by
          have hcard_bad : bad.card ≤ nonSurj.card +
              ∑ I ∈ Idx, (Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦
                yVec f₀ I ∈ C).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
          have hprob_le : unifProb bad ≤ unifProb nonSurj +
              ∑ I ∈ Idx, unifProb (Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦
                yVec f₀ I ∈ C) := by
            simp only [unifProb_def, ← Finset.sum_div, ← add_div]
            gcongr
            exact_mod_cast hcard_bad
          have hsum_hit : ∑ I ∈ Idx, unifProb (Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦
              yVec f₀ I ∈ C) = (ℓ : ℝ) * unifProb C := by
            have hterm : ∀ I ∈ Idx, unifProb (Finset.univ.filter fun f₀ : Fin n → Fin (2 * k) ↦
                yVec f₀ I ∈ C) = unifProb C := fun I hI ↦
              unifProb_filter_yVec_mem hk (Finset.mem_powersetCard.mp hI).2 C
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hIdx_card : Idx.card = ℓ := by
              simp [Idx, ℓ, Finset.card_powersetCard]
            exact_mod_cast hIdx_card
          rw [hsum_hit] at hprob_le
          have hℓR : (0 : ℝ) < (ℓ : ℝ) := by positivity
          have hprod : (ℓ : ℝ) * unifProb C < 1 / 2 := by
            calc
              (ℓ : ℝ) * unifProb C < (ℓ : ℝ) * (1 / (2 * (ℓ : ℝ))) :=
                mul_lt_mul_of_pos_left hdone hℓR
              _ = 1 / 2 := by field_simp [hℓR.ne']
          linarith
        have hne_dom : Nonempty (Fin n → Fin (2 * k)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
        have hbad_ne : bad ≠ Finset.univ := fun heq ↦ by
          have h1 : unifProb bad = 1 := by rw [heq, unifProb_univ]
          linarith
        have hgood_ne : (Finset.univ \ bad).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro heq
          apply hbad_ne
          rw [Finset.sdiff_eq_empty_iff_subset] at heq
          exact Finset.eq_univ_iff_forall.mpr fun x ↦ heq (Finset.mem_univ x)
        obtain ⟨f₀, hf₀⟩ := hgood_ne
        have hf₀_not : f₀ ∉ bad := (Finset.mem_sdiff.mp hf₀).2
        have hf₀_surj : Function.Surjective f₀ := by
          by_contra hns
          exact hf₀_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩))
        have hf₀_disj : Disjoint (ySet f₀) C := by
          rw [Finset.disjoint_left]
          intro y hy hyC
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hy
          exact hf₀_not (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩⟩))
        let f' : Fin (s + 1) → Fin n → Fin (2 * k) := Fin.snoc f f₀
        have hf' : ∀ j, Function.Surjective (f' j) := fun j ↦ by
          induction j using Fin.lastCases with
          | last => simpa [f'] using hf₀_surj
          | cast i => simpa [f'] using hf i
        have hdisj' : Pairwise (Function.onFun Disjoint fun j ↦ ySet (f' j)) := by
          intro j₁ j₂ hij
          induction j₁ using Fin.lastCases with
          | last =>
            induction j₂ using Fin.lastCases with
            | last => exact absurd rfl hij
            | cast i₂ =>
              simp only [Function.onFun, f', Fin.snoc_last, Fin.snoc_castSucc]
              exact Finset.disjoint_of_subset_right
                (Finset.subset_biUnion_of_mem (fun j ↦ ySet (f j)) (Finset.mem_univ i₂))
                hf₀_disj
          | cast i₁ =>
            induction j₂ using Fin.lastCases with
            | last =>
              simp only [Function.onFun, f', Fin.snoc_last, Fin.snoc_castSucc]
              exact (Finset.disjoint_of_subset_right
                (Finset.subset_biUnion_of_mem (fun j ↦ ySet (f j)) (Finset.mem_univ i₁))
                hf₀_disj).symm
            | cast i₂ =>
              simp only [Function.onFun, f', Fin.snoc_castSucc]
              exact hdisj (fun heq ↦ hij (congrArg Fin.castSucc heq))
        have hunion' : (Finset.univ.biUnion fun j ↦ ySet (f' j)) = C ∪ ySet f₀ := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, C]
          constructor
          · rintro ⟨j, hj⟩
            induction j using Fin.lastCases with
            | last => exact Or.inr (by simpa [f'] using hj)
            | cast i => exact Or.inl ⟨i, by simpa [f'] using hj⟩
          · rintro (⟨i, hi⟩ | hy)
            · exact ⟨i.castSucc, by simpa [f'] using hi⟩
            · exact ⟨Fin.last s, by simpa [f'] using hy⟩
        have hcard_lt : C.card < (Finset.univ.biUnion fun j ↦ ySet (f' j)).card := by
          rw [hunion', Finset.card_union_of_disjoint hf₀_disj.symm,
            card_ySet_of_surjective hf₀_surj]
          change C.card < C.card + ℓ
          omega
        have hm' : Fintype.card (Fin n → Bool) -
            (Finset.univ.biUnion fun j ↦ ySet (f' j)).card ≤ m := by
          have hhm : Fintype.card (Fin n → Bool) - C.card ≤ m + 1 := hm
          have hle_univ : (Finset.univ.biUnion fun j ↦ ySet (f' j)).card ≤
              Fintype.card (Fin n → Bool) := Finset.card_le_univ _
          omega
        exact ih (s + 1) f' hf' hdisj' hm'
  exact hstep (Fintype.card (Fin n → Bool)) 0 Fin.elim0
    (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (Nat.sub_le _ _)

private theorem isDictBlocker_snoc_prod {d n : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin d → Fin n → Bool)} (hB : IsDictBlocker d n B)
    (hBcard : B.card = blockerSize d) {f : Fin n → Fin (2 * blockerSize d)} :
    IsDictBlocker (d + 1) n
      ((B ×ˢ ySet f).map ⟨fun p ↦ Fin.snoc p.1 p.2, fun p₁ p₂ h ↦ by
        have h1 : p₁.1 = p₂.1 := by simpa using congrArg Fin.init h
        have h2 : p₁.2 = p₂.2 := by simpa using congrArg (fun z ↦ z (Fin.last d)) h
        exact Prod.ext h1 h2⟩) := by
  classical
  rcases d with _ | d'
  · omega
  rw [isDictBlocker_iff, isBlocker_iff_inter_nonempty]
  intro W hW
  obtain ⟨s, rfl⟩ := mem_winningSetFamily_succ_iff.mp hW
  let k := blockerSize (d' + 1)
  have hdict : ∀ x₁ : Fin (d' + 1) → Fin n → Bool, ∃ c : Fin n, dictSet n c = (s.2 x₁).1 :=
    fun x₁ ↦ mem_dictFamily_iff.mp (s.2 x₁).2
  let c : (Fin (d' + 1) → Fin n → Bool) → Fin n := fun x₁ ↦ (hdict x₁).choose
  have hc : ∀ x₁, dictSet n (c x₁) = (s.2 x₁).1 := fun x₁ ↦ (hdict x₁).choose_spec
  let S₀ : Finset (Fin (2 * k)) := B.image fun x₁ ↦ f (c x₁)
  have hS₀_card : S₀.card ≤ k := (Finset.card_image_le).trans hBcard.le
  have hk_le : k ≤ Fintype.card (Fin (2 * k)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨I, hS₀I, hIcard⟩ := Finset.exists_superset_card_eq hS₀_card hk_le
  let x₂ : Fin n → Bool := yVec f I
  have hx₂_mem : x₂ ∈ ySet f :=
    Finset.mem_image.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, rfl⟩
  have hx₂_win : ∀ x₁ ∈ B, x₂ ∈ (s.2 x₁).1 := fun x₁ hx₁ ↦ by
    rw [← hc x₁, mem_dictSet_iff]
    have hmemI : f (c x₁) ∈ I := hS₀I (Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩)
    simp [x₂, yVec, hmemI]
  have hs₁_win :
      (s.1 x₂).winningSet ∈ winningSetFamily (Fin n → Bool) (dictFamily n) (d' + 1) :=
    mem_winningSetFamily_succ_iff.mpr ⟨s.1 x₂, rfl⟩
  obtain ⟨x₁, hx₁⟩ := isBlocker_iff_inter_nonempty.mp hB _ hs₁_win
  rw [Finset.mem_inter] at hx₁
  refine ⟨Fin.snoc x₁ x₂, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_map.mpr ⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁.1, hx₂_mem⟩, rfl⟩
  · rw [IndStrategy.mem_winningSet_succ_iff, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hx₁.2, hx₂_win x₁ hx₁.1⟩

/-- **Blocker Construction Lemma (`main.tex:672–704`, repaired with `n ≥ n₀(d)`)**:
for every `d ≥ 1`, there exists `n₀ ≥ 1` such that for every `n ≥ n₀`, there exists a family
of pairwise disjoint `dictFamily n`-blockers on `Fin d → Fin n → Bool`, each of cardinality
`blockerSize d`, whose union has uniform probability at least `blockerMeasure d`. -/
theorem exists_dictBlockers (d : ℕ) (hd : 1 ≤ d) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∃ (r : ℕ) (A : Fin r → Finset (Fin d → Fin n → Bool)),
        Pairwise (Function.onFun Disjoint A) ∧
        (∀ j, IsDictBlocker d n (A j) ∧ (A j).card = blockerSize d) ∧
        blockerMeasure d ≤ unifProb (Finset.univ.biUnion A) := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨1, le_refl 1, fun n hn ↦ exists_dictBlockers_one n hn⟩
  | @succ d hd ih =>
    obtain ⟨n₀_prev, _, hn₀_prev⟩ := ih
    let k := blockerSize d
    have hk : 1 ≤ k := blockerSize_pos d
    let q : ℝ := ((2 * k - 1 : ℕ) : ℝ) / (2 * k : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      rw [div_lt_one (by positivity)]
      have hlt : 2 * k - 1 < 2 * k := by omega
      exact_mod_cast hlt
    have htend : Tendsto (fun n ↦ (2 * k : ℝ) * q ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * k : ℝ)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    refine ⟨max n₀_prev (max n₁ 1), le_trans (le_max_right _ _) (le_max_right _ _), fun n hn ↦ ?_⟩
    obtain ⟨r₀, B, hBdisj, hBblk, hBprob⟩ := hn₀_prev n (le_trans (le_max_left _ _) hn)
    have hns : unifProb (Finset.univ.filter fun f : Fin n → Fin (2 * k) ↦
        ¬ Function.Surjective f) < 1 / 4 :=
      (unifProb_nonSurjective_le hk).trans_lt (hn₁ n (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) hn)))
    obtain ⟨s, f, hf_surj, hf_disj, hf_prob⟩ := exists_disjoint_ySet_collection hk hns
    let snocEmb : (Fin d → Fin n → Bool) × (Fin n → Bool) ↪ (Fin (d + 1) → Fin n → Bool) :=
      ⟨fun p ↦ Fin.snoc p.1 p.2, fun p₁ p₂ h ↦ by
        have h1 : p₁.1 = p₂.1 := by simpa using congrArg Fin.init h
        have h2 : p₁.2 = p₂.2 := by simpa using congrArg (fun z ↦ z (Fin.last d)) h
        exact Prod.ext h1 h2⟩
    let e : Fin (r₀ * s) ≃ Fin r₀ × Fin s := finProdFinEquiv.symm
    let A : Fin (r₀ * s) → Finset (Fin (d + 1) → Fin n → Bool) :=
      fun idx ↦ ((B (e idx).1 ×ˢ ySet (f (e idx).2)).map snocEmb)
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro idx₁ idx₂ hne
      have hpne : e idx₁ ≠ e idx₂ := fun heq ↦ hne (e.injective heq)
      rw [Function.onFun]
      dsimp only [A]
      rw [Finset.disjoint_map]
      rw [Finset.disjoint_product]
      by_cases h1 : (e idx₁).1 = (e idx₂).1
      · refine Or.inr (hf_disj fun h2 ↦ hpne (Prod.ext h1 h2))
      · exact Or.inl (hBdisj h1)
    have hblk : ∀ idx, IsDictBlocker (d + 1) n (A idx) ∧ (A idx).card = blockerSize (d + 1) := by
      intro idx
      refine ⟨isDictBlocker_snoc_prod hd (hBblk (e idx).1).1 (hBblk (e idx).1).2, ?_⟩
      dsimp only [A]
      rw [Finset.card_map, Finset.card_product, (hBblk (e idx).1).2,
        card_ySet_of_surjective (hf_surj (e idx).2), blockerSize_succ hd]
    let Bunion := Finset.univ.biUnion B
    let Yunion := Finset.univ.biUnion fun j ↦ ySet (f j)
    have hunion_eq : Finset.univ.biUnion A = (Bunion ×ˢ Yunion).map snocEmb := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, A, Bunion, Yunion]
      constructor
      · rintro ⟨idx, p, hp, rfl⟩
        exact ⟨p, ⟨⟨(e idx).1, hp.1⟩, ⟨(e idx).2, hp.2⟩⟩, rfl⟩
      · rintro ⟨p, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩
        exact ⟨e.symm (i, j), p, ⟨by simpa using hi, by simpa using hj⟩, rfl⟩
    have hunif_prod : unifProb (Finset.univ.biUnion A) = unifProb Bunion * unifProb Yunion := by
      rw [hunion_eq, unifProb_def, unifProb_def, unifProb_def, Finset.card_map,
        Finset.card_product, Nat.cast_mul, div_mul_div_comm]
      congr 1
      have hcard_dom : Fintype.card (Fin (d + 1) → Fin n → Bool) =
          Fintype.card (Fin d → Fin n → Bool) * Fintype.card (Fin n → Bool) := by
        simp [pow_succ]
      rw [hcard_dom, Nat.cast_mul]
    have hmeas : blockerMeasure (d + 1) ≤ unifProb (Finset.univ.biUnion A) := by
      rw [blockerMeasure_succ hd, hunif_prod, div_eq_mul_one_div]
      exact mul_le_mul hBprob hf_prob (by positivity) (unifProb_nonneg Bunion)
    exact ⟨r₀ * s, A, hdisj, hblk, hmeas⟩

end BlockerTower

section MainTheorem

/-- **Corollary (`main.tex:681–686`)**: explicit quantitative drop in `pDict` from `d` to `d + 1`
players for all `d ≥ 1`. -/
theorem corollary_pDict_succ_le (d : ℕ) (hd : 1 ≤ d) :
    pDict (d + 1) ≤ pDict d - (2 : ℝ)⁻¹ ^ blockerSize d * blockerMeasure d / blockerSize d := by
  obtain ⟨n₀, _, hn₀⟩ := exists_dictBlockers d hd
  exact lemma_blockers hd (blockerSize_pos d) ⟨n₀, hn₀⟩

/-- Folklore two-player dictator bound (`main.tex:252`): `pDict 2 ≤ 3 / 8`. -/
theorem pDict_two_le_three_eighths : pDict 2 ≤ 3 / 8 := by
  have h := corollary_pDict_succ_le 1 (le_refl 1)
  rw [pDict_one, blockerSize_one, blockerMeasure_one] at h
  linarith

/-- **Theorem `\ref{thm:main}` (`main.tex:240–242`)**: `pDict (t + 1) < pDict t` for all `t ≥ 1`. -/
theorem theorem_main (t : ℕ) (ht : 1 ≤ t) : pDict (t + 1) < pDict t := by
  have hdrop := corollary_pDict_succ_le t ht
  have hpos : 0 < (2 : ℝ)⁻¹ ^ blockerSize t * blockerMeasure t / blockerSize t := by
    have hk : 0 < blockerSize t := blockerSize_pos t
    have hβ : 0 < blockerMeasure t := blockerMeasure_pos t
    positivity
  linarith

end MainTheorem

end Papers.arxiv_2208_06858
