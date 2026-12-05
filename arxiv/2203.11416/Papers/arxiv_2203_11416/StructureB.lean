module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.FibonacciPerms

/-!
# Structural Characterization of Av(B₁) and Av(B₂) (`arXiv:2203.11416`)

Structural characterizations and canonical block-decomposition equivalences for the
almost-Fibonacci permutation classes `Av_n(B₁) = Av_n(231, 312, 1432)` and
`Av_n(B₂) = Av_n(312, 321, 1342)`, proved under standard Lean axioms.

## Main declarations

- **Monotonicity characterizations**: `strictAnti_perm_iff_eq_revPerm`.
- **Glued block constructors**: `glueB1Block`, `glueB2Block`, value formulas
  (`val_glueB1Block_*`, `val_glueB2Block_*`), minimum-position and injectivity lemmas
  (`glueB1Block_apply_min`, `symm_zero_glueB1Block`, `glueB1Block_inj`, and `B₂` analogs),
  inversion-count identities (`invCount_glueB1Block`, `invCount_glueB2Block`), pattern-avoidance
  equivalences (`glueB1Block_mem_avB1_iff`, `glueB2Block_mem_avB2_iff`), and Fibonacci threshold
  lemmas (`glueB1Block_mem_avFib_iff`, `glueB2Block_mem_avFib_iff`).
- **Structural characterizations**: `mem_avB1_iff_structure`,
  `mem_avB1_iff_decreasing_directSum`, `mem_avB2_iff_structure`.
- **Canonical equivalences**: `avB1MinPosEquiv`, `avB2MinPosEquiv`, `avB1DecompEquiv`, and
  `avB2DecompEquiv` with their `@[simp]` inverse evaluation lemmas.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Theorem 2.5 (`\Av(B_1)` structure): `mem_avB1_iff_structure` and `glueB1Block_mem_avB1_iff`.
- Remark on `α ⊕ σ` (`main.tex`, following Theorem 2.5): `mem_avB1_iff_decreasing_directSum`.
- Theorem 2.6 (`\Av(B_2)` structure): `mem_avB2_iff_structure` and `glueB2Block_mem_avB2_iff`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm Finset

/-! ### 1. Antitone and monotone permutation characterizations -/

/-- A permutation in `Perm (Fin m)` is strictly antitone iff it equals `Fin.revPerm`. -/
theorem strictAnti_perm_iff_eq_revPerm {m : ℕ} (π : Perm (Fin m)) :
    StrictAnti π ↔ π = Fin.revPerm := by
  refine ⟨fun h ↦ Equiv.ext fun i ↦ Fin.ext ?_, fun h i j hij ↦ Fin.lt_def.mpr ?_⟩
  · have hlt := card_le_card_of_injOn (s := Iio i) (t := Ioi (π i)) π
      (fun _ hx ↦ mem_Ioi.mpr (h (mem_Iio.mp hx))) π.injective.injOn
    have hgt := card_le_card_of_injOn (s := Ioi i) (t := Iio (π i)) π
      (fun _ hx ↦ mem_Iio.mpr (h (mem_Ioi.mp hx))) π.injective.injOn
    simp only [Fin.card_Iio, Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev] at hlt hgt ⊢
    have := i.isLt; have := (π i).isLt; omega
  · subst h; simp only [Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega

private lemma strictMono_perm_eq_one {m : ℕ} {π : Perm (Fin m)} (h : StrictMono π) : π = 1 := by
  have hanti : StrictAnti (Fin.revPerm.trans π) :=
    fun i j hij ↦ h (((strictAnti_perm_iff_eq_revPerm _).mpr rfl) hij)
  have heq := (strictAnti_perm_iff_eq_revPerm _).mp hanti
  ext i; have h1 := DFunLike.congr_fun heq (Fin.revPerm i)
  simpa [Fin.revPerm_apply, Fin.rev_rev] using congrArg Fin.val h1

private lemma permSkewSum_revPerm_one (m : ℕ) :
    permSkewSum (Fin.revPerm : Perm (Fin m)) (1 : Perm (Fin 1)) =
      (Fin.revPerm : Perm (Fin (m + 1))) := by
  ext x; by_cases hx : x.val < m
  · rw [val_permSkewSum_lt _ _ hx]
    simp only [Fin.revPerm_apply, Fin.val_rev]; have := x.isLt; omega
  · rw [val_permSkewSum_ge _ _ (Nat.not_lt.mp hx)]
    simp only [Perm.coe_one, id_eq, Fin.revPerm_apply, Fin.val_rev]; have := x.isLt; omega

/-! ### 2. Glued block constructors and avoidance characterizations -/

private def glueBlock {n m t : ℕ} (h : m + 1 + t = n) (π : Perm (Fin m)) (σ : Perm (Fin t)) :
    Perm (Fin n) := castPerm h (permDirectSum (permSkewSum π (1 : Perm (Fin 1))) σ)

private lemma val_glueBlock_lt {n m t : ℕ} (h : m + 1 + t = n) (π : Perm (Fin m))
    (σ : Perm (Fin t)) {x : Fin n} (hx : x.val < m) :
    (glueBlock h π σ x).val = (π ⟨x.val, hx⟩).val + 1 := by
  rw [glueBlock, val_castPerm, val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; omega),
    val_permSkewSum_lt _ _ (by simp only [Fin.val_cast]; exact hx)]; rfl

private lemma val_glueBlock_eq {n m t : ℕ} (h : m + 1 + t = n) (π : Perm (Fin m))
    (σ : Perm (Fin t)) {x : Fin n} (hx : x.val = m) : (glueBlock h π σ x).val = 0 := by
  rw [glueBlock, val_castPerm, val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; omega),
    val_permSkewSum_ge _ _ (by simp only [Fin.val_cast]; omega)]
  simp only [Perm.coe_one, id_eq, Fin.val_cast]; omega

private lemma val_glueBlock_ge {n m t : ℕ} (h : m + 1 + t = n) (π : Perm (Fin m))
    (σ : Perm (Fin t)) {x : Fin n} (hx : m + 1 ≤ x.val) :
    (glueBlock h π σ x).val = m + 1 + (σ ⟨x.val - (m + 1), by omega⟩).val := by
  rw [glueBlock, val_castPerm, val_permDirectSum_ge _ _ (by simp only [Fin.val_cast]; exact hx)]
  rfl

private lemma symm_zero_glueBlock {n m t : ℕ} (h : m + 1 + t = n) (π : Perm (Fin m))
    (σ : Perm (Fin t)) [NeZero n] : ((glueBlock h π σ).symm 0).val = m := by
  have hz : (glueBlock h π σ) ((glueBlock h π σ).symm 0) = glueBlock h π σ ⟨m, by omega⟩ := by
    rw [(glueBlock h π σ).apply_symm_apply]; exact Fin.ext (val_glueBlock_eq h π σ rfl).symm
  exact congrArg Fin.val ((glueBlock h π σ).injective hz)

private lemma glueBlock_inj {n m₁ m₂ t₁ t₂ : ℕ} {h₁ : m₁ + 1 + t₁ = n} {h₂ : m₂ + 1 + t₂ = n}
    {π₁ : Perm (Fin m₁)} {π₂ : Perm (Fin m₂)} {σ₁ : Perm (Fin t₁)} {σ₂ : Perm (Fin t₂)}
    (heq : glueBlock h₁ π₁ σ₁ = glueBlock h₂ π₂ σ₂) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht σ₁ = σ₂ := by
  have hval := congrArg (fun f : Perm (Fin n) ↦ (f ⟨m₁, by omega⟩).val) heq
  rw [val_glueBlock_eq h₁ π₁ σ₁ rfl] at hval
  have hm : m₁ = m₂ := by
    by_cases hlt : m₁ < m₂
    · rw [val_glueBlock_lt h₂ π₂ σ₂ (by dsimp only; exact hlt)] at hval; dsimp only at hval; omega
    · by_cases heqm : m₁ = m₂
      · exact heqm
      · rw [val_glueBlock_ge h₂ π₂ σ₂ (by dsimp only; omega)] at hval; omega
  have ht : t₁ = t₂ := by omega
  refine ⟨hm, ht, ?_⟩; subst hm; subst ht
  rw [glueBlock, glueBlock, castPerm_eq_iff, permDirectSum_eq_iff] at heq
  rw [castPerm_rfl]; exact heq.2

private lemma glueBlock_eq_of_eq {n m₁ m₂ t₁ t₂ : ℕ} {h₁ : m₁ + 1 + t₁ = n}
    {h₂ : m₂ + 1 + t₂ = n} (π : ∀ m, Perm (Fin m)) {σ₁ : Perm (Fin t₁)} {σ₂ : Perm (Fin t₂)}
    (hm : m₁ = m₂) (ht : t₁ = t₂) (hσ : castPerm ht σ₁ = σ₂) :
    glueBlock h₁ (π m₁) σ₁ = glueBlock h₂ (π m₂) σ₂ := by
  subst hm; subst ht; rw [castPerm_rfl] at hσ; subst hσ; rfl

/-- Canonical block structure `(revPerm_m ⊖ 1) ⊕ σ` for permutations in `Av_n(B₁)`. -/
def glueB1Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) : Perm (Fin n) :=
  glueBlock h Fin.revPerm σ

/-- Canonical block structure `(id_m ⊖ 1) ⊕ σ` for permutations in `Av_n(B₂)`. -/
def glueB2Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) : Perm (Fin n) :=
  glueBlock h 1 σ

/-- Definitional unfolding of `glueB1Block`. -/
theorem glueB1Block_def {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    glueB1Block h σ = castPerm h
      (permDirectSum (permSkewSum (Fin.revPerm : Perm (Fin m)) (1 : Perm (Fin 1))) σ) := by rfl

/-- Definitional unfolding of `glueB2Block`. -/
theorem glueB2Block_def {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    glueB2Block h σ =
      castPerm h (permDirectSum (permSkewSum (1 : Perm (Fin m)) (1 : Perm (Fin 1))) σ) := by rfl

theorem val_glueB1Block_lt {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : x.val < m) : (glueB1Block h σ x).val = m - x.val := by
  rw [glueB1Block, val_glueBlock_lt h Fin.revPerm σ hx]; simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

theorem val_glueB1Block_eq {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : x.val = m) : (glueB1Block h σ x).val = 0 := val_glueBlock_eq h Fin.revPerm σ hx

theorem val_glueB1Block_ge {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : m + 1 ≤ x.val) :
    (glueB1Block h σ x).val = m + 1 + (σ ⟨x.val - (m + 1), by omega⟩).val :=
  val_glueBlock_ge h Fin.revPerm σ hx

theorem glueB1Block_apply_min {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    (glueB1Block h σ ⟨m, by omega⟩).val = 0 := val_glueB1Block_eq h σ rfl

@[simp] theorem symm_zero_glueB1Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t))
    [NeZero n] : ((glueB1Block h σ).symm 0).val = m := symm_zero_glueBlock h Fin.revPerm σ

theorem val_glueB2Block_lt {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : x.val < m) : (glueB2Block h σ x).val = x.val + 1 := val_glueBlock_lt h 1 σ hx

theorem val_glueB2Block_eq {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : x.val = m) : (glueB2Block h σ x).val = 0 := val_glueBlock_eq h 1 σ hx

theorem val_glueB2Block_ge {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) {x : Fin n}
    (hx : m + 1 ≤ x.val) :
    (glueB2Block h σ x).val = m + 1 + (σ ⟨x.val - (m + 1), by omega⟩).val :=
  val_glueBlock_ge h 1 σ hx

theorem glueB2Block_apply_min {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    (glueB2Block h σ ⟨m, by omega⟩).val = 0 := val_glueB2Block_eq h σ rfl

@[simp] theorem symm_zero_glueB2Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t))
    [NeZero n] : ((glueB2Block h σ).symm 0).val = m := symm_zero_glueBlock h 1 σ

theorem glueB1Block_inj {n m₁ m₂ t₁ t₂ : ℕ} {h₁ : m₁ + 1 + t₁ = n} {h₂ : m₂ + 1 + t₂ = n}
    {σ₁ : Perm (Fin t₁)} {σ₂ : Perm (Fin t₂)} (heq : glueB1Block h₁ σ₁ = glueB1Block h₂ σ₂) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht σ₁ = σ₂ := glueBlock_inj heq

theorem glueB2Block_inj {n m₁ m₂ t₁ t₂ : ℕ} {h₁ : m₁ + 1 + t₁ = n} {h₂ : m₂ + 1 + t₂ = n}
    {σ₁ : Perm (Fin t₁)} {σ₂ : Perm (Fin t₂)} (heq : glueB2Block h₁ σ₁ = glueB2Block h₂ σ₂) :
    m₁ = m₂ ∧ ∃ ht : t₁ = t₂, castPerm ht σ₁ = σ₂ := glueBlock_inj heq

@[simp] theorem invCount_glueB1Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    invCount (glueB1Block h σ) = (m + 1).choose 2 + invCount σ := by
  rw [glueB1Block_def, invCount_castPerm, invCount_permDirectSum, invCount_permSkewSum_one_right,
    invCount_revPerm, Nat.choose_succ_succ', Nat.choose_one_right, add_comm (m.choose 2) m]

@[simp] theorem invCount_glueB2Block {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    invCount (glueB2Block h σ) = m + invCount σ := by
  rw [glueB2Block_def, invCount_castPerm, invCount_permDirectSum, invCount_permSkewSum_one_right,
    invCount_one, zero_add]

private lemma glueBlock_avoids4_extract3 {n m t : ℕ} (h : m + 1 + t = n) {π : Perm (Fin m)}
    {σ : Perm (Fin t)} {P4 : ℕ → ℕ → ℕ → ℕ → Prop} {P3 : ℕ → ℕ → ℕ → Prop}
    (h1 : ∀ {b c d : ℕ}, P3 b c d → P4 0 (m + 1 + b) (m + 1 + c) (m + 1 + d))
    (h4 : ∀ i j k l : Fin n, i < j → j < k → k < l →
      ¬ P4 (glueBlock h π σ i).val (glueBlock h π σ j).val
          (glueBlock h π σ k).val (glueBlock h π σ l).val)
    {i j k : Fin t} (hij : i < j) (hjk : j < k) (hp : P3 (σ i).val (σ j).val (σ k).val) :
    False := by
  refine h4 ⟨m, by omega⟩ ⟨m + 1 + i.val, by omega⟩ ⟨m + 1 + j.val, by omega⟩
    ⟨m + 1 + k.val, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
    (Fin.lt_def.mpr (by dsimp only; have : j.val < k.val := hjk; omega)) ?_
  have hge (x : Fin t) : (glueBlock h π σ ⟨m + 1 + x.val, by omega⟩).val = m + 1 + (σ x).val := by
    rw [val_glueBlock_ge h π σ (by dsimp only; omega)]; congr 2; ext; simp
  rw [val_glueBlock_eq h π σ rfl, hge i, hge j, hge k]; exact h1 hp

private lemma glueBlock_avoids4_tail {n m t : ℕ} (h : m + 1 + t = n) {π : Perm (Fin m)}
    {σ : Perm (Fin t)} {P4 : ℕ → ℕ → ℕ → ℕ → Prop} {P3 : ℕ → ℕ → ℕ → Prop}
    (h1 : ∀ {a b c d : ℕ}, P4 a b c d → m + 1 ≤ b → m + 1 ≤ c → m + 1 ≤ d →
      P3 (b - (m + 1)) (c - (m + 1)) (d - (m + 1)))
    (h3 : ∀ i j k : Fin t, i < j → j < k → ¬ P3 (σ i).val (σ j).val (σ k).val)
    {j k l : Fin n} (hjk : j < k) (hkl : k < l) (hj : m + 1 ≤ j.val) {i : Fin n}
    (hp : P4 (glueBlock h π σ i).val (glueBlock h π σ j).val
        (glueBlock h π σ k).val (glueBlock h π σ l).val) : False := by
  have hk := hj.trans (le_of_lt hjk); have hl := hk.trans (le_of_lt hkl)
  have hb := val_glueBlock_ge h π σ hj; have hc := val_glueBlock_ge h π σ hk
  have hd := val_glueBlock_ge h π σ hl
  have hP := h1 hp (by omega) (by omega) (by omega)
  simp only [hb, hc, hd, Nat.add_sub_cancel_left] at hP
  exact h3 ⟨j.val - (m + 1), by omega⟩ ⟨k.val - (m + 1), by omega⟩ ⟨l.val - (m + 1), by omega⟩
    (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega)) hP

/-- `glueB1Block h σ` lies in `Av_n(B₁)` if and only if `σ` is Fibonacci. -/
theorem glueB1Block_mem_avB1_iff {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    glueB1Block h σ ∈ avB1 n ↔ σ ∈ avFib t := by
  constructor
  · intro hω; rcases mem_avB1_iff.mp hω with ⟨h231, h312, h1432⟩
    rw [glueB1Block_def, avoidsPattern_castPerm_iff] at h231 h312
    rw [avoidsPattern_perm231_permDirectSum_iff] at h231
    rw [avoidsPattern_perm312_permDirectSum_iff] at h312
    refine mem_avFib_iff.mpr ⟨h231.2, h312.2, (avoidsPattern_perm321_iff σ).mpr fun i j k hij hjk
      ⟨hkj, hji⟩ ↦ glueBlock_avoids4_extract3 h (P4 := fun a b c d ↦ a < d ∧ d < c ∧ c < b)
        (P3 := fun a b c ↦ c < b ∧ b < a) (fun ⟨_, _⟩ ↦ ⟨by omega, by omega, by omega⟩)
        (fun a b c d hab hbc hcd ⟨had, hdc, hcb⟩ ↦ (avoidsPattern_perm1432_iff _).mp h1432 a b c d
          hab hbc hcd ⟨Fin.lt_def.mpr had, Fin.lt_def.mpr hdc, Fin.lt_def.mpr hcb⟩) hij hjk
        ⟨hkj, hji⟩⟩
  · intro hσ; rcases mem_avFib_iff.mp hσ with ⟨h231, h312, h321⟩
    rw [mem_avB1_iff]; refine ⟨?_, ?_, (avoidsPattern_perm1432_iff _).mpr ?_⟩
    · rw [glueB1Block_def, avoidsPattern_castPerm_iff, avoidsPattern_perm231_permDirectSum_iff,
        permSkewSum_revPerm_one]
      exact ⟨(avoidsPattern_perm231_iff _).mpr fun _ _ _ hij _ ⟨_, h⟩ ↦
        lt_asymm (((strictAnti_perm_iff_eq_revPerm _).mpr rfl) hij) h, h231⟩
    · rw [glueB1Block_def, avoidsPattern_castPerm_iff, avoidsPattern_perm312_permDirectSum_iff,
        permSkewSum_revPerm_one]
      exact ⟨(avoidsPattern_perm312_iff _).mpr fun _ _ _ _ hjr ⟨h, _⟩ ↦
        lt_asymm (((strictAnti_perm_iff_eq_revPerm _).mpr rfl) hjr) h, h312⟩
    · intro i j k l hij hjk hkl ⟨hil, hlk, hkj⟩
      by_cases hj : j.val < m + 1
      · have hi' := val_glueB1Block_lt h σ (lt_of_lt_of_le hij (Nat.le_of_lt_succ hj))
        have hji : (glueB1Block h σ j).val < (glueB1Block h σ i).val := by
          by_cases hj0 : j.val = m
          · rw [val_glueB1Block_eq h σ hj0, hi']; omega
          · rw [val_glueB1Block_lt h σ (by omega), hi']; have : i.val < j.val := hij; omega
        rw [Fin.lt_def] at hil hlk hkj; omega
      · exact glueBlock_avoids4_tail h (P4 := fun a b c d ↦ a < d ∧ d < c ∧ c < b)
          (P3 := fun a b c ↦ c < b ∧ b < a) (fun ⟨_, _, _⟩ _ _ _ ↦ ⟨by omega, by omega⟩)
          (fun a b c hab hbc ⟨hcb, hba⟩ ↦ (avoidsPattern_perm321_iff σ).mp h321 a b c hab hbc
            ⟨Fin.lt_def.mpr hcb, Fin.lt_def.mpr hba⟩) hjk hkl (Nat.not_lt.mp hj) ⟨hil, hlk, hkj⟩

/-- `glueB2Block h σ` lies in `Av_n(B₂)` if and only if `σ` is Fibonacci. -/
theorem glueB2Block_mem_avB2_iff {n m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)) :
    glueB2Block h σ ∈ avB2 n ↔ σ ∈ avFib t := by
  constructor
  · intro hω; rcases mem_avB2_iff.mp hω with ⟨h312, h321, h1342⟩
    rw [glueB2Block_def, avoidsPattern_castPerm_iff] at h312 h321
    rw [avoidsPattern_perm312_permDirectSum_iff] at h312
    rw [avoidsPattern_perm321_permDirectSum_iff] at h321
    refine mem_avFib_iff.mpr ⟨(avoidsPattern_perm231_iff σ).mpr fun i j k hij hjk ⟨hki, hij'⟩ ↦
      glueBlock_avoids4_extract3 h (P4 := fun a b c d ↦ a < d ∧ d < b ∧ b < c)
        (P3 := fun a b c ↦ c < a ∧ a < b) (fun ⟨_, _⟩ ↦ ⟨by omega, by omega, by omega⟩)
        (fun a b c d hab hbc hcd ⟨had, hdb, hbc'⟩ ↦ (avoidsPattern_perm1342_iff _).mp h1342 a b c d
          hab hbc hcd ⟨Fin.lt_def.mpr had, Fin.lt_def.mpr hdb, Fin.lt_def.mpr hbc'⟩) hij hjk
        ⟨hki, hij'⟩, h312.2, h321.2⟩
  · intro hσ; rcases mem_avFib_iff.mp hσ with ⟨h231, h312, h321⟩
    rw [mem_avB2_iff]; refine ⟨?_, ?_, (avoidsPattern_perm1342_iff _).mpr ?_⟩
    · rw [glueB2Block_def, avoidsPattern_castPerm_iff, avoidsPattern_perm312_permDirectSum_iff]
      refine ⟨(avoidsPattern_perm312_iff _).mpr fun i j r hij hjr ⟨hjr', hri'⟩ ↦ ?_, h312⟩
      by_cases hr : r.val < m
      · rw [Fin.lt_def, val_permSkewSum_lt _ _ hr,
          val_permSkewSum_lt _ _ (lt_trans hij (lt_trans hjr hr))] at hri'
        simp only [Perm.coe_one, id_eq] at hri'; have : i.val < r.val := hij.trans hjr; omega
      · rw [Fin.lt_def, val_permSkewSum_ge _ _ (Nat.not_lt.mp hr)] at hjr'
        simp only [Perm.coe_one, id_eq] at hjr'; have := r.isLt; omega
    · rw [glueB2Block_def, avoidsPattern_castPerm_iff, avoidsPattern_perm321_permDirectSum_iff]
      refine ⟨(avoidsPattern_perm321_iff _).mpr fun i j r hij hjr ⟨_, hji'⟩ ↦ ?_, h321⟩
      have hj : j.val < m := by have := r.isLt; have : j.val < r.val := hjr; omega
      rw [Fin.lt_def, val_permSkewSum_lt _ _ hj, val_permSkewSum_lt _ _ (lt_trans hij hj)] at hji'
      simp only [Perm.coe_one, id_eq] at hji'; have : i.val < j.val := hij; omega
    · intro i j k l hij hjk hkl ⟨hil, hlj, hjk'⟩
      by_cases hj : j.val < m + 1
      · have hl : l.val < m + 1 := by
          by_contra hge
          have hlj' : (glueB2Block h σ l).val < (glueB2Block h σ j).val := hlj
          rw [val_glueB2Block_ge h σ (Nat.not_lt.mp hge)] at hlj'
          by_cases hjm : j.val = m
          · rw [val_glueB2Block_eq h σ hjm] at hlj'; omega
          · rw [val_glueB2Block_lt h σ (by omega)] at hlj'; omega
        by_cases hlm : l.val = m
        · rw [Fin.lt_def, val_glueB2Block_eq h σ hlm] at hil; omega
        · have hjlt : j.val < m := by have : j.val < l.val := hjk.trans hkl; omega
          rw [Fin.lt_def, val_glueB2Block_lt h σ hjlt, val_glueB2Block_lt h σ (by omega)] at hlj
          have hjl : j.val < l.val := hjk.trans hkl; omega
      · exact glueBlock_avoids4_tail h (P4 := fun a b c d ↦ a < d ∧ d < b ∧ b < c)
          (P3 := fun a b c ↦ c < a ∧ a < b) (fun ⟨_, _, _⟩ _ _ _ ↦ ⟨by omega, by omega⟩)
          (fun a b c hab hbc ⟨hca, hab'⟩ ↦ (avoidsPattern_perm231_iff σ).mp h231 a b c hab hbc
            ⟨Fin.lt_def.mpr hca, Fin.lt_def.mpr hab'⟩) hjk hkl (Nat.not_lt.mp hj) ⟨hil, hlj, hjk'⟩

/-- For `σ ∈ Av_t(231, 312, 321)`, `glueB1Block h σ` is Fibonacci iff `m ≤ 1`. -/
theorem glueB1Block_mem_avFib_iff {n m t : ℕ} (h : m + 1 + t = n) {σ : Perm (Fin t)}
    (hσ : σ ∈ avFib t) : glueB1Block h σ ∈ avFib n ↔ m ≤ 1 := by
  rw [glueB1Block_def, castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff, permSkewSum_revPerm_one]
  refine ⟨fun ⟨hrev, _⟩ ↦ by_contra fun hm ↦ ?_, fun hm ↦ ⟨?_, hσ⟩⟩
  · have hm2 : 2 ≤ m := Nat.not_le.mp hm
    exact (avoidsPattern_perm321_iff _).mp (mem_avFib_iff.mp hrev).2.2
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      (Fin.lt_def.mpr (by dsimp only; omega))
      ⟨((strictAnti_perm_iff_eq_revPerm _).mpr rfl) (Fin.lt_def.mpr (by dsimp only; omega)),
       ((strictAnti_perm_iff_eq_revPerm _).mpr rfl) (Fin.lt_def.mpr (by dsimp only; omega))⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rw [Subsingleton.elim (Fin.revPerm : Perm (Fin 1)) 1]; exact one_mem_avFib 1
    · exact revPerm_fin_two_mem_avFib

/-- For `σ ∈ Av_t(231, 312, 321)`, `glueB2Block h σ` is Fibonacci iff `m ≤ 1`. -/
theorem glueB2Block_mem_avFib_iff {n m t : ℕ} (h : m + 1 + t = n) {σ : Perm (Fin t)}
    (hσ : σ ∈ avFib t) : glueB2Block h σ ∈ avFib n ↔ m ≤ 1 := by
  rw [glueB2Block_def, castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff]
  refine ⟨fun ⟨hβ, _⟩ ↦ by_contra fun hm ↦ ?_, fun hm ↦ ⟨?_, hσ⟩⟩
  · have hm2 : 2 ≤ m := Nat.not_le.mp hm
    refine (avoidsPattern_perm231_iff _).mp (mem_avFib_iff.mp hβ).1
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega)) ⟨?_, ?_⟩
    · rw [Fin.lt_def, val_permSkewSum_ge _ _ (by dsimp only; omega),
        val_permSkewSum_lt _ _ (by dsimp only; omega)]; simp only [Perm.coe_one, id_eq]; omega
    · rw [Fin.lt_def, val_permSkewSum_lt _ _ (by dsimp only; omega),
        val_permSkewSum_lt _ _ (by dsimp only; omega)]; simp only [Perm.coe_one, id_eq]; omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · have h1 : permSkewSum (1 : Perm (Fin 0)) (1 : Perm (Fin 1)) = 1 := by
        ext x; have := (permSkewSum (1 : Perm (Fin 0)) 1 x).isLt
        have := ((1 : Perm (Fin 1)) x).isLt; omega
      rw [h1]; exact one_mem_avFib 1
    · have heq : permSkewSum (1 : Perm (Fin 1)) (1 : Perm (Fin 1)) =
          (Fin.revPerm : Perm (Fin 2)) := by
        ext x; fin_cases x
        · rw [val_permSkewSum_lt _ _ (by dsimp only; omega)]; rfl
        · rw [val_permSkewSum_ge _ _ (by dsimp only; omega)]; rfl
      rw [heq]; exact revPerm_fin_two_mem_avFib

/-! ### 3. Structural characterizations of `Av(B₁)` and `Av(B₂)` -/

private lemma avoids312_exists_skew_direct {n : ℕ} (hn : 1 ≤ n) {ω : Perm (Fin n)}
    (h312 : ω.AvoidsPattern perm312) :
    ∃ (π : Perm (Fin (ω.symm ⟨0, hn⟩).val)) (σ : Perm (Fin (n - 1 - (ω.symm ⟨0, hn⟩).val))),
      let m := (ω.symm ⟨0, hn⟩).val
      have h : m + 1 + (n - 1 - m) = n := by have := (ω.symm ⟨0, hn⟩).isLt; omega
      (∀ i : Fin m, (π i).val + 1 = (ω ⟨i.val, by have := i.isLt; omega⟩).val) ∧
      ω = castPerm h (permDirectSum (permSkewSum π (1 : Perm (Fin 1))) σ) := by
  let p := ω.symm ⟨0, hn⟩; let m := p.val; let t := n - 1 - m
  have h : m + 1 + t = n := by have := p.isLt; omega
  have hp0 : ω p = ⟨0, hn⟩ := ω.apply_symm_apply _
  have hlt : ∀ x y : Fin n, x.val ≤ m → m + 1 ≤ y.val → ω x < ω y := by
    intro x y hx hy; have hpy : p < y := Fin.lt_def.mpr hy
    have h0y : ω p < ω y := by
      rw [hp0, Fin.lt_def]; exact Nat.pos_of_ne_zero fun hv ↦
        Fin.ne_of_lt hpy (ω.injective (hp0.trans (Fin.ext hv.symm)))
    by_cases hxp : x = p; · rwa [hxp]
    · by_contra hge; have hxp' : x < p := lt_of_le_of_ne (Fin.le_def.mpr hx) hxp
      exact (avoidsPattern_perm312_iff ω).mp h312 x p y hxp' hpy ⟨h0y, lt_of_le_of_ne
        (Nat.not_lt.mp hge) (fun e ↦ Fin.ne_of_lt (hxp'.trans hpy) (ω.injective e).symm)⟩
  have hL : ∀ i : Fin (m + 1), (castPerm h.symm ω (Fin.castAdd t i)).val < m + 1 := fun i ↦ by
    rw [val_castPerm]
    have hic := card_le_card_of_injOn (s := univ) (t := Ioi (ω ((Fin.castAdd t i).cast h)))
      (fun k : Fin t ↦ ω ⟨m + 1 + k.val, by omega⟩) (fun k _ ↦ mem_Ioi.mpr (hlt _ _
        (by simp only [Fin.val_cast, Fin.val_castAdd]; omega) (by dsimp only; omega)))
      (fun _ _ _ _ hab ↦ Fin.ext
        (by have := congrArg Fin.val (ω.injective hab); dsimp only at this; omega))
    simp only [card_univ, Fintype.card_fin, Fin.card_Ioi] at hic; omega
  have hR : ∀ j : Fin t, m + 1 ≤ (castPerm h.symm ω (Fin.natAdd (m + 1) j)).val := fun j ↦ by
    rw [val_castPerm]
    have hjc := card_le_card_of_injOn (s := univ) (t := Iio (ω ((Fin.natAdd (m + 1) j).cast h)))
      (fun k : Fin (m + 1) ↦ ω ⟨k.val, by omega⟩) (fun k _ ↦ mem_Iio.mpr (hlt _ _
        (by dsimp only; omega) (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)))
      (fun _ _ _ _ hab ↦ Fin.ext
        (by have := congrArg Fin.val (ω.injective hab); dsimp only at this; omega))
    simpa only [card_univ, Fintype.card_fin, Fin.card_Iio] using hjc
  let α := splitPermLeft (m + 1) t (castPerm h.symm ω) hL hR
  let σ := splitPermRight (m + 1) t (castPerm h.symm ω) hL hR
  have h0 : α ⟨m, Nat.lt_succ_self m⟩ = 0 := Fin.ext <| by
    rw [val_splitPermLeft, val_castPerm]
    have hp : (Fin.castAdd t (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).cast h = p := Fin.ext rfl
    rw [hp, hp0]; rfl
  have hpos : ∀ i : Fin m, 1 ≤ (α (Fin.castAdd 1 i)).val := fun i ↦ Nat.pos_of_ne_zero fun hv ↦ by
    have := congrArg Fin.val (α.injective (Fin.ext hv |>.trans h0.symm))
    simp only [Fin.val_castAdd] at this; omega
  have hsymm : ∀ y : Fin m, (α.symm ⟨y.val + 1, by omega⟩).val < m := fun y ↦ by
    have hne : (α.symm ⟨y.val + 1, by omega⟩).val ≠ m := fun hv ↦ by
      have hval := congrArg (fun z ↦ (α z).val)
        (Fin.ext hv : α.symm ⟨y.val + 1, by omega⟩ = ⟨m, Nat.lt_succ_self m⟩)
      rw [α.apply_symm_apply, h0] at hval; change y.val + 1 = 0 at hval; omega
    have := (α.symm ⟨y.val + 1, by omega⟩).isLt; omega
  let π : Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(α (Fin.castAdd 1 i)).val - 1, by
        have := hpos i; have := (α (Fin.castAdd 1 i)).isLt; omega⟩
      invFun := fun y ↦ ⟨(α.symm ⟨y.val + 1, by omega⟩).val, hsymm y⟩
      left_inv := fun i ↦ Fin.ext <| by
        have h1 : (⟨(α (Fin.castAdd 1 i)).val - 1 + 1, by
            have := hpos i; have := (α (Fin.castAdd 1 i)).isLt; omega⟩ : Fin (m + 1)) =
            α (Fin.castAdd 1 i) := Fin.ext (by dsimp only; exact Nat.sub_add_cancel (hpos i))
        dsimp only; rw [h1, α.symm_apply_apply]; rfl
      right_inv := fun y ↦ Fin.ext <| by
        have h1 : Fin.castAdd 1 (⟨(α.symm ⟨y.val + 1, by omega⟩).val, hsymm y⟩ : Fin m) =
            α.symm ⟨y.val + 1, by omega⟩ := Fin.ext rfl
        dsimp only; rw [h1, α.apply_symm_apply]; dsimp only; omega }
  have hskew : permSkewSum π (1 : Perm (Fin 1)) = α := by
    ext x; by_cases hx : x.val < m
    · rw [val_permSkewSum_lt _ _ hx]
      change (α (Fin.castAdd 1 ⟨x.val, hx⟩)).val - 1 + 1 = (α x).val
      rw [Nat.sub_add_cancel (hpos ⟨x.val, hx⟩)]; rfl
    · rw [val_permSkewSum_ge _ _ (Nat.not_lt.mp hx)]
      have hxm : x = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.not_lt.mp hx))
      conv_rhs => rw [hxm, h0]
      simp only [Perm.coe_one, id_eq, Fin.val_zero]; omega
  refine ⟨π, σ, fun i ↦ ?_, ?_⟩
  · change (α (Fin.castAdd 1 i)).val - 1 + 1 = _
    rw [Nat.sub_add_cancel (hpos i), val_splitPermLeft, val_castPerm]; rfl
  · rw [hskew, permDirectSum_splitPerm, castPerm_castPerm, castPerm_rfl]

private lemma mem_av_iff_structure_core {n : ℕ} (hn : 1 ≤ n) (A : Finset (Perm (Fin n)))
    (P : ∀ m, Perm (Fin m) → Prop) (canon : ∀ m, Perm (Fin m))
    (hcanon : ∀ m (π : Perm (Fin m)), P m π → π = canon m)
    (hmem : ∀ {m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)),
      glueBlock h (canon m) σ ∈ A ↔ σ ∈ avFib t)
    (h312 : ∀ {ω : Perm (Fin n)}, ω ∈ A → ω.AvoidsPattern perm312)
    (hP : ∀ {ω : Perm (Fin n)}, ω ∈ A → ∀ (π : Perm (Fin (ω.symm ⟨0, hn⟩).val)),
      (∀ i : Fin (ω.symm ⟨0, hn⟩).val,
        (π i).val + 1 = (ω ⟨i.val, by have := i.isLt; omega⟩).val) → P _ π)
    (ω : Perm (Fin n)) :
    ω ∈ A ↔ ∃ (m t : ℕ) (h : m + 1 + t = n) (π : Perm (Fin m)) (σ : Perm (Fin t)),
      P m π ∧ σ ∈ avFib t ∧ ω = castPerm h (permDirectSum (permSkewSum π 1) σ) := by
  constructor
  · intro hω; rcases avoids312_exists_skew_direct hn (h312 hω) with ⟨π, σ, hπval, hωeq⟩
    have hm : P _ π := hP hω π hπval; let p := ω.symm ⟨0, hn⟩
    have hωg : ω = glueBlock (by have := p.isLt; omega : p.val + 1 + (n - 1 - p.val) = n)
        (canon p.val) σ := by
      conv_lhs => rw [hωeq]
      rw [hcanon _ π hm]; rfl
    exact ⟨p.val, n - 1 - p.val, by have := p.isLt; omega, π, σ, hm,
      (hmem _ σ).mp (hωg ▸ hω), hωeq⟩
  · rintro ⟨m, t, h, π, σ, hm, hσ, rfl⟩; rw [hcanon m π hm]; exact (hmem h σ).mpr hσ

/-- Characterization of `Av_n(B₁)` for `1 ≤ n`: every permutation has the form
`(π ⊖ 1) ⊕ σ` with `π` strictly decreasing and `σ` Fibonacci. -/
theorem mem_avB1_iff_structure {n : ℕ} (hn : 1 ≤ n) (ω : Perm (Fin n)) :
    ω ∈ avB1 n ↔
      ∃ (m t : ℕ) (h : m + 1 + t = n) (π : Perm (Fin m)) (σ : Perm (Fin t)),
        StrictAnti π ∧ σ ∈ avFib t ∧
          ω = castPerm h (permDirectSum (permSkewSum π (1 : Perm (Fin 1))) σ) :=
  mem_av_iff_structure_core hn (avB1 n) (fun _ π ↦ StrictAnti π) (fun _ ↦ Fin.revPerm)
    (fun _ π h ↦ (strictAnti_perm_iff_eq_revPerm π).mp h) glueB1Block_mem_avB1_iff
    (fun h ↦ (mem_avB1_iff.mp h).2.1) (fun {ω'} hω π hπval i j hij ↦ by
      by_contra hge
      have hne : (π i).val ≠ (π j).val := fun e ↦ Fin.ne_of_lt hij (π.injective (Fin.ext e))
      have hij' : ω' ⟨i.val, by have := i.isLt; omega⟩ <
          ω' ⟨j.val, by have := j.isLt; omega⟩ := by
        rw [Fin.lt_def, ← hπval i, ← hπval j]; have := Nat.not_lt.mp hge; omega
      have h0i : ω' (ω'.symm ⟨0, hn⟩) < ω' ⟨i.val, by have := i.isLt; omega⟩ := by
        rw [ω'.apply_symm_apply, Fin.lt_def, ← hπval i]; change 0 < (π i).val + 1; omega
      exact (avoidsPattern_perm231_iff ω').mp (mem_avB1_iff.mp hω).1
        ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ (ω'.symm ⟨0, hn⟩)
        (Fin.lt_def.mpr hij) (Fin.lt_def.mpr j.isLt) ⟨h0i, hij'⟩) ω

/-- Direct-sum characterization of `Av_n(B₁)` valid for all `n : ℕ`: `ω ∈ Av_n(B₁)` iff
`ω = α ⊕ σ` with `α` strictly decreasing and `σ` Fibonacci. -/
theorem mem_avB1_iff_decreasing_directSum {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ avB1 n ↔
      ∃ (a t : ℕ) (h : a + t = n) (α : Perm (Fin a)) (σ : Perm (Fin t)),
        StrictAnti α ∧ σ ∈ avFib t ∧ ω = castPerm h (permDirectSum α σ) := by
  constructor
  · intro hω; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, rfl, 1, 1, fun i _ _ ↦ Fin.elim0 i, one_mem_avFib 0, Subsingleton.elim _ _⟩
    · rcases (mem_avB1_iff_structure hn ω).mp hω with ⟨m, t, h, π, σ, hπ, hσ, rfl⟩
      rw [(strictAnti_perm_iff_eq_revPerm π).mp hπ, permSkewSum_revPerm_one]
      exact ⟨m + 1, t, h, Fin.revPerm, σ, (strictAnti_perm_iff_eq_revPerm _).mpr rfl, hσ, rfl⟩
  · rintro ⟨a, t, h, α, σ, hα, hσ, rfl⟩; rcases Nat.eq_zero_or_pos a with rfl | ha
    · have ht : t = n := by omega
      have heq : castPerm h (permDirectSum α σ) = castPerm ht σ := by
        subst ht; ext i; rw [val_castPerm, val_castPerm, val_permDirectSum_ge _ _ (Nat.zero_le _)]
        simp only [zero_add, Fin.val_cast, Nat.sub_zero]; rfl
      rw [heq, castPerm_mem_avB1_iff]; exact avFib_subset_avB1 t hσ
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [(strictAnti_perm_iff_eq_revPerm α).mp hα, ← permSkewSum_revPerm_one, ← glueB1Block_def]
      exact (glueB1Block_mem_avB1_iff h σ).mpr hσ

/-- Characterization of `Av_n(B₂)` for `1 ≤ n`: every permutation has the form
`(π ⊖ 1) ⊕ σ` with `π` strictly increasing and `σ` Fibonacci. -/
theorem mem_avB2_iff_structure {n : ℕ} (hn : 1 ≤ n) (ω : Perm (Fin n)) :
    ω ∈ avB2 n ↔
      ∃ (m t : ℕ) (h : m + 1 + t = n) (π : Perm (Fin m)) (σ : Perm (Fin t)),
        StrictMono π ∧ σ ∈ avFib t ∧
          ω = castPerm h (permDirectSum (permSkewSum π (1 : Perm (Fin 1))) σ) :=
  mem_av_iff_structure_core hn (avB2 n) (fun _ π ↦ StrictMono π) (fun _ ↦ 1)
    (fun _ _ h ↦ strictMono_perm_eq_one h) glueB2Block_mem_avB2_iff
    (fun h ↦ (mem_avB2_iff.mp h).1) (fun {ω'} hω π hπval i j hij ↦ by
      by_contra hge
      have hne : (π j).val ≠ (π i).val := fun e ↦ Fin.ne_of_lt hij (π.injective (Fin.ext e.symm))
      have hji : ω' ⟨j.val, by have := j.isLt; omega⟩ <
          ω' ⟨i.val, by have := i.isLt; omega⟩ := by
        rw [Fin.lt_def, ← hπval i, ← hπval j]; have := Nat.not_lt.mp hge; omega
      have h0j : ω' (ω'.symm ⟨0, hn⟩) < ω' ⟨j.val, by have := j.isLt; omega⟩ := by
        rw [ω'.apply_symm_apply, Fin.lt_def, ← hπval j]; change 0 < (π j).val + 1; omega
      exact (avoidsPattern_perm321_iff ω').mp (mem_avB2_iff.mp hω).2.1
        ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ (ω'.symm ⟨0, hn⟩)
        (Fin.lt_def.mpr hij) (Fin.lt_def.mpr j.isLt) ⟨h0j, hji⟩) ω

/-! ### 4. Canonical minimum-position and decomposition equivalences -/

private noncomputable def mkMinPosEquiv {n : ℕ} (A : Finset (Perm (Fin n))) (π : ∀ m, Perm (Fin m))
    (hmem : ∀ {m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)),
      glueBlock h (π m) σ ∈ A ↔ σ ∈ avFib t)
    (hstruct : ∀ {ω : Perm (Fin n)}, ω ∈ A →
      ∃ (m t : ℕ) (h : m + 1 + t = n) (σ : Perm (Fin t)), σ ∈ avFib t ∧ ω = glueBlock h (π m) σ) :
    A ≃ Σ m : Fin n, avFib (n - 1 - m.val) :=
  (Equiv.ofBijective (fun p : Σ m : Fin n, avFib (n - 1 - m.val) ↦
      (⟨glueBlock (by have := p.1.isLt; omega : p.1.val + 1 + (n - 1 - p.1.val) = n)
        (π p.1.val) p.2.1, (hmem _ _).mpr p.2.2⟩ : A)) <| by
    refine ⟨fun ⟨⟨m₁, _⟩, ⟨σ₁, _⟩⟩ ⟨⟨m₂, _⟩, ⟨σ₂, _⟩⟩ heq ↦ ?_, fun ⟨ω, hω⟩ ↦ ?_⟩
    · rcases glueBlock_inj (congrArg (Subtype.val : A → Perm (Fin n)) heq) with ⟨hm, ht, hσ⟩
      dsimp only at hm ht hσ; subst hm; rw [castPerm_rfl] at hσ; subst hσ; rfl
    · rcases hstruct hω with ⟨m, t, h, σ, hσ, rfl⟩; have ht : t = n - 1 - m := by omega
      exact ⟨⟨⟨m, by omega⟩, ⟨castPerm ht σ, (castPerm_mem_avFib_iff _ _).mpr hσ⟩⟩,
        Subtype.ext (glueBlock_eq_of_eq π rfl ht.symm
          (by rw [castPerm_castPerm, castPerm_rfl]))⟩).symm

/-- Minimum-position equivalence `Av_n(B₁) ≃ Σ m : Fin n, Av_{n - 1 - m}(Fib)` for `1 ≤ n`. -/
noncomputable def avB1MinPosEquiv {n : ℕ} (hn : 1 ≤ n) :
    avB1 n ≃ Σ m : Fin n, avFib (n - 1 - m.val) :=
  mkMinPosEquiv (avB1 n) (fun _ ↦ Fin.revPerm) glueB1Block_mem_avB1_iff fun {ω} hω ↦ by
    rcases (mem_avB1_iff_structure hn ω).mp hω with ⟨m, t, h, π, σ, hπ, hσ, rfl⟩
    exact ⟨m, t, h, σ, hσ, by rw [(strictAnti_perm_iff_eq_revPerm π).mp hπ]; rfl⟩

@[simp] theorem avB1MinPosEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : Σ m : Fin n, avFib (n - 1 - m.val)) :
    ((avB1MinPosEquiv hn).symm p : Perm (Fin n)) =
      glueB1Block (by have := p.1.isLt; omega : p.1.val + 1 + (n - 1 - p.1.val) = n) p.2.1 :=
  by rfl

/-- Minimum-position equivalence `Av_n(B₂) ≃ Σ m : Fin n, Av_{n - 1 - m}(Fib)` for `1 ≤ n`. -/
noncomputable def avB2MinPosEquiv {n : ℕ} (hn : 1 ≤ n) :
    avB2 n ≃ Σ m : Fin n, avFib (n - 1 - m.val) :=
  mkMinPosEquiv (avB2 n) (fun _ ↦ 1) glueB2Block_mem_avB2_iff fun {ω} hω ↦ by
    rcases (mem_avB2_iff_structure hn ω).mp hω with ⟨m, t, h, π, σ, hπ, hσ, rfl⟩
    exact ⟨m, t, h, σ, hσ, by rw [strictMono_perm_eq_one hπ]; rfl⟩

@[simp] theorem avB2MinPosEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : Σ m : Fin n, avFib (n - 1 - m.val)) :
    ((avB2MinPosEquiv hn).symm p : Perm (Fin n)) =
      glueB2Block (by have := p.1.isLt; omega : p.1.val + 1 + (n - 1 - p.1.val) = n) p.2.1 :=
  by rfl

private noncomputable def mkDecompEquiv (n : ℕ) (A : Finset (Perm (Fin n))) (π : ∀ m, Perm (Fin m))
    (hsub : avFib n ⊆ A) (hzero : n = 0 → ∀ ω ∈ A, ω ∈ avFib n)
    (hmem : ∀ {m t : ℕ} (h : m + 1 + t = n) (σ : Perm (Fin t)),
      glueBlock h (π m) σ ∈ A ↔ σ ∈ avFib t)
    (hfib : ∀ {m t : ℕ} (h : m + 1 + t = n) {σ : Perm (Fin t)},
      σ ∈ avFib t → (glueBlock h (π m) σ ∈ avFib n ↔ m ≤ 1))
    (hstruct : 1 ≤ n → ∀ {ω : Perm (Fin n)}, ω ∈ A →
      ∃ (m t : ℕ) (h : m + 1 + t = n) (σ : Perm (Fin t)), σ ∈ avFib t ∧ ω = glueBlock h (π m) σ) :
    A ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :=
  (Equiv.ofBijective (Sum.elim (fun τ : avFib n ↦ (⟨τ.1, hsub τ.2⟩ : A))
      (fun p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1 ↦
        (⟨glueBlock (by have := p.1.2; omega : (n - 1 - p.1.1) + 1 + p.1.1 = n)
          (π (n - 1 - p.1.1)) p.2.1, (hmem _ _).mpr p.2.2⟩ : A))) <| by
    refine ⟨?_, ?_⟩
    · rintro (τ₁ | ⟨⟨t₁, ht₁⟩, ⟨σ₁, hσ₁⟩⟩) (τ₂ | ⟨⟨t₂, ht₂⟩, ⟨σ₂, hσ₂⟩⟩) heq
      · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : A → Perm (Fin n)) heq))
      · have hv : τ₁.1 = glueBlock (by omega : (n - 1 - t₂) + 1 + t₂ = n) (π (n - 1 - t₂)) σ₂ :=
          congrArg (Subtype.val : A → Perm (Fin n)) heq
        exact absurd (hv ▸ τ₁.2) (by rw [hfib _ hσ₂]; omega)
      · have hv : τ₂.1 = glueBlock (by omega : (n - 1 - t₁) + 1 + t₁ = n) (π (n - 1 - t₁)) σ₁ :=
          (congrArg (Subtype.val : A → Perm (Fin n)) heq).symm
        exact absurd (hv ▸ τ₂.2) (by rw [hfib _ hσ₁]; omega)
      · rcases glueBlock_inj (congrArg (Subtype.val : A → Perm (Fin n)) heq) with ⟨hm, ht, hσ⟩
        dsimp only at hm ht hσ; have ht' : t₁ = t₂ := by omega
        subst ht'; rw [castPerm_rfl] at hσ; subst hσ; rfl
    · rintro ⟨ω, hω⟩; by_cases hωf : ω ∈ avFib n; · exact ⟨Sum.inl ⟨ω, hωf⟩, rfl⟩
      · have hn : 1 ≤ n := by by_contra h0; exact hωf (hzero (by omega) ω hω)
        rcases hstruct hn hω with ⟨m, t, h, σ, hσ, rfl⟩; have hm2 : ¬ m ≤ 1 := by rwa [← hfib h hσ]
        exact ⟨Sum.inr ⟨⟨t, by omega⟩, ⟨σ, hσ⟩⟩,
          Subtype.ext (glueBlock_eq_of_eq π (by omega : n - 1 - t = m) rfl (castPerm_rfl _))⟩).symm

/-- Decomposition of `Av_n(B₁)` into Fibonacci permutations and non-Fibonacci glued blocks. -/
noncomputable def avB1DecompEquiv (n : ℕ) :
    avB1 n ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :=
  mkDecompEquiv n (avB1 n) (fun _ ↦ Fin.revPerm) (avFib_subset_avB1 n)
    (fun hn0 ω hω ↦ by
      subst hn0; simp only [avB1_zero, avFib_zero, mem_singleton] at hω ⊢; exact hω)
    glueB1Block_mem_avB1_iff glueB1Block_mem_avFib_iff fun hn {ω} hω ↦ by
      rcases (mem_avB1_iff_structure hn ω).mp hω with ⟨m, t, h, π, σ, hπ, hσ, rfl⟩
      exact ⟨m, t, h, σ, hσ, by rw [(strictAnti_perm_iff_eq_revPerm π).mp hπ]; rfl⟩

@[simp] theorem avB1DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    ((avB1DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = τ.1 := by rfl

@[simp] theorem avB1DecompEquiv_symm_inr (n : ℕ) (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    ((avB1DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) =
      glueB1Block (by have := p.1.2; omega : (n - 1 - p.1.1) + 1 + p.1.1 = n) p.2.1 := by rfl

/-- Decomposition of `Av_n(B₂)` into Fibonacci permutations and non-Fibonacci glued blocks. -/
noncomputable def avB2DecompEquiv (n : ℕ) :
    avB2 n ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :=
  mkDecompEquiv n (avB2 n) (fun _ ↦ 1) (avFib_subset_avB2 n)
    (fun hn0 ω hω ↦ by
      subst hn0; simp only [avB2_zero, avFib_zero, mem_singleton] at hω ⊢; exact hω)
    glueB2Block_mem_avB2_iff glueB2Block_mem_avFib_iff fun hn {ω} hω ↦ by
      rcases (mem_avB2_iff_structure hn ω).mp hω with ⟨m, t, h, π, σ, hπ, hσ, rfl⟩
      exact ⟨m, t, h, σ, hσ, by rw [strictMono_perm_eq_one hπ]; rfl⟩

@[simp] theorem avB2DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    ((avB2DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = τ.1 := by rfl

@[simp] theorem avB2DecompEquiv_symm_inr (n : ℕ) (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    ((avB2DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) =
      glueB2Block (by have := p.1.2; omega : (n - 1 - p.1.1) + 1 + p.1.1 = n) p.2.1 := by rfl

end Papers.arxiv_2203_11416
