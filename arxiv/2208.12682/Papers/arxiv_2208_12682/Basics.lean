module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2208_12682.Defs

import Mathlib.Tactic.Push

/-!
# Basic Combinatorial Lemmas for Multidimensional 0-1 Matrix Saturation

Foundational lemmas (under standard Lean axioms) built on `Papers.arxiv_2208_12682.Defs`:

* Coordinatewise slack bounds and injectivity for `GridEmb.applyPoint`.
* Matrix weight monotonicity, zero-weight and nonzeroness characterizations, and single-entry flips.
* Pattern containment, avoidance, `IntroducesNewCopy`, `PotentiallyMatches`, saturation,
  semisaturation, and greedy saturation extension (`exists_isSaturating_le_weight_of_avoids`).
* Diagonal concatenation (`diagConcat`) identities, nonzeroness, and identity matrix recursion.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

namespace GridEmb

section Basic

variable {d : ℕ} {l n : Fin d → ℕ}

/-- Pointwise evaluation of a coordinate grid embedding is injective. -/
theorem applyPoint_injective (φ : GridEmb l n) : Function.Injective φ.applyPoint := by
  intro y₁ y₂ h
  funext i
  exact (φ i).injective (congrFun h i)

private lemma orderEmb_val_le {a b : ℕ} (f : Fin a ↪o Fin b) :
    ∀ {k : ℕ} (hk : k < a), k ≤ (f ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := orderEmb_val_le f (Nat.lt_of_succ_lt hk)
    have hlt : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
      f.strictMono (Nat.lt_succ_self k)
    omega

private lemma orderEmb_add_le {a b : ℕ} (f : Fin a ↪o Fin b) :
    ∀ (m : ℕ) {k : ℕ} (hk : k + m + 1 = a),
      (f ⟨k, by omega⟩).val + (m + 1) ≤ b
  | 0, k, hk => by
    have hlt := (f ⟨k, by omega⟩).isLt
    omega
  | m + 1, k, hk => by
    have ih := orderEmb_add_le f m (k := k + 1) (by omega)
    have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, by omega⟩).val :=
      f.strictMono (Nat.lt_succ_self k)
    omega

/-- Along every axis `i`, a strictly increasing coordinate embedding `φ` cannot decrease the
coordinate index: `(y i : ℕ) ≤ (φ.applyPoint y i : ℕ)`. -/
theorem val_le_applyPoint (φ : GridEmb l n) (y : ∀ i : Fin d, Fin (l i)) (i : Fin d) :
    (y i : ℕ) ≤ (φ.applyPoint y i : ℕ) := by
  rw [applyPoint_apply]
  exact orderEmb_val_le (φ i) (y i).isLt

/-- Along every axis `i`, the image coordinate `φ.applyPoint y i` leaves room for the remaining
`l i - y i` coordinates above `y i`: `(φ.applyPoint y i : ℕ) + (l i - (y i : ℕ)) ≤ n i`. -/
theorem applyPoint_add_sub_le (φ : GridEmb l n) (y : ∀ i : Fin d, Fin (l i)) (i : Fin d) :
    (φ.applyPoint y i : ℕ) + (l i - (y i : ℕ)) ≤ n i := by
  have hy : (y i : ℕ) < l i := (y i).isLt
  have hbound := orderEmb_add_le (φ i) (l i - 1 - (y i : ℕ)) (k := (y i : ℕ)) (by omega)
  have hfin : (⟨(y i : ℕ), by omega⟩ : Fin (l i)) = y i := rfl
  rw [hfin] at hbound
  rw [applyPoint_apply]
  omega

end Basic

end GridEmb

namespace ZeroOneMatrix

section Basic

variable {d : ℕ} {n : Fin d → ℕ}

@[simp, grind =]
theorem weight_zeroMatrix (n : Fin d → ℕ) : weight (zeroMatrix n) = 0 := by
  simp [weight_def]

@[simp, grind =]
theorem weight_onesMatrix (n : Fin d → ℕ) : weight (onesMatrix n) = ∏ i, n i := by
  simp [weight_def]

/-- The weight of an `n₁ × ⋯ × n_d` 0-1 matrix is at most `∏ i, n i`. -/
theorem weight_le_prod (M : ZeroOneMatrix n) : weight M ≤ ∏ i, n i := by
  calc
    weight M ≤ #(Finset.univ : Finset (∀ i : Fin d, Fin (n i))) := by
      rw [weight_def]
      exact Finset.card_filter_le _ _
    _ = ∏ i, n i := by simp

/-- Entrywise dominance of `1`-entries implies monotonicity of matrix weight. -/
theorem weight_mono {M N : ZeroOneMatrix n} (h : ∀ x, M x = true → N x = true) :
    weight M ≤ weight N := by
  rw [weight_def, weight_def]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

/-- A 0-1 matrix `M` has weight `0` if and only if every entry of `M` is `false`
(equivalently, `M = zeroMatrix n`). -/
theorem weight_eq_zero_iff {M : ZeroOneMatrix n} :
    weight M = 0 ↔ M = zeroMatrix n := by
  rw [weight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext x
    have hx := h (Finset.mem_univ x)
    cases hMx : M x
    · rfl
    · exact absurd hMx hx
  · rintro rfl _ _
    simp

/-- A 0-1 matrix is nonzero if and only if its weight is strictly positive. -/
theorem isNonzero_iff_weight_pos {M : ZeroOneMatrix n} :
    IsNonzero M ↔ 0 < weight M := by
  rw [weight_def, Finset.card_pos, Finset.Nonempty]
  simp

/-- The all-zero 0-1 matrix is not nonzero. -/
theorem not_isNonzero_zeroMatrix (n : Fin d → ℕ) : ¬ IsNonzero (zeroMatrix n) := by
  simp

/-- For `0 < m`, the `d`-dimensional `m × ⋯ × m` identity matrix is nonzero. -/
theorem isNonzero_identityMatrix {d m : ℕ} (hm : 0 < m) : IsNonzero (identityMatrix d m) :=
  ⟨fun _ ↦ ⟨0, hm⟩, by simp⟩

/-- Away from the flipped coordinate `z`, `flipEntry M z` agrees with `M`. -/
theorem flipEntry_of_ne (M : ZeroOneMatrix n) {x z : ∀ i : Fin d, Fin (n i)} (h : x ≠ z) :
    flipEntry M z x = M x := by
  simp [flipEntry_def, h]

/-- An entry `x` of `flipEntry M z` is `true` if and only if `x = z` or `M x = true`. -/
theorem flipEntry_eq_true_iff {M : ZeroOneMatrix n} {z x : ∀ i : Fin d, Fin (n i)} :
    flipEntry M z x = true ↔ x = z ∨ M x = true := by
  by_cases h : x = z
  · subst h
    simp
  · simp [flipEntry_of_ne M h, h]

/-- Flipping a `0`-entry `z` (`M z = false`) to `1` increases the weight of `M` by exactly `1`. -/
theorem weight_flipEntry_of_eq_false {M : ZeroOneMatrix n} {z : ∀ i : Fin d, Fin (n i)}
    (hz : M z = false) :
    weight (flipEntry M z) = weight M + 1 := by
  have hset :
      (Finset.univ.filter fun x ↦ flipEntry M z x = true) =
        insert z (Finset.univ.filter fun x ↦ M x = true) := by
    ext x
    simp [flipEntry_eq_true_iff]
  have hz_notMem : z ∉ Finset.univ.filter fun x ↦ M x = true := by
    simp [hz]
  rw [weight_def, hset, Finset.card_insert_of_notMem hz_notMem, ← weight_def]

end Basic

section Containment

variable {d : ℕ} {l n : Fin d → ℕ}

/-- If `n i < l i` along some coordinate axis `i`, no `n₁ × ⋯ × n_d` matrix can contain any
`l₁ × ⋯ × l_d` pattern `P`. -/
theorem not_contains_of_lt {M : ZeroOneMatrix n} {P : ZeroOneMatrix l} (h : ∃ i, n i < l i) :
    ¬ Contains M P := by
  rw [contains_iff]
  rintro ⟨φ, -⟩
  obtain ⟨i, hi⟩ := h
  have hle : l i ≤ n i := by
    simpa using Fintype.card_le_of_injective (φ i) (φ i).injective
  omega

/-- The all-zero matrix `zeroMatrix n` avoids every nonzero pattern `P`. -/
theorem avoids_zeroMatrix_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    Avoids (zeroMatrix n) P := by
  obtain ⟨y, hy⟩ := hP
  rw [avoids_iff, contains_iff]
  rintro ⟨φ, hφ⟩
  have hfalse : zeroMatrix n (φ.applyPoint y) = true := isCopy_iff.mp hφ y hy
  simp at hfalse

/-- Whenever `l i ≤ n i` for every axis `i`, every `n₁ × ⋯ × n_d` 0-1 matrix `M` contains the
all-zero pattern `zeroMatrix l`. -/
theorem contains_zeroMatrix_of_le {M : ZeroOneMatrix n} (h : ∀ i, l i ≤ n i) :
    Contains M (zeroMatrix l) :=
  ⟨fun i ↦ Fin.castLEOrderEmb (h i), isCopy_iff.mpr fun y hy ↦ by simp at hy⟩

/-- When `M z = false`, flipping `z` introduces a new copy of `P` at `φ` if and only if some
`1`-entry `o` of `P` maps to `z` under `φ` while every other `1`-entry of `P` already maps to a
`1`-entry of `M`. -/
theorem introducesNewCopy_iff_of_eq_false {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    {z : ∀ i : Fin d, Fin (n i)} {φ : GridEmb l n} (hz : M z = false) :
    IntroducesNewCopy M P z φ ↔
      ∃ o, P o = true ∧ φ.applyPoint o = z ∧
        ∀ y, P y = true → y ≠ o → M (φ.applyPoint y) = true := by
  rw [introducesNewCopy_def, isCopy_iff, isCopy_iff]
  constructor
  · rintro ⟨hflip, hnot⟩
    push Not at hnot
    obtain ⟨o, hoP, hoM⟩ := hnot
    have ho_flip := (flipEntry_eq_true_iff.mp (hflip o hoP)).resolve_right hoM
    refine ⟨o, hoP, ho_flip, fun y hyP hyne ↦ ?_⟩
    have hne : φ.applyPoint y ≠ z := by
      rw [← ho_flip]
      exact fun heq ↦ hyne (φ.applyPoint_injective heq)
    exact (flipEntry_eq_true_iff.mp (hflip y hyP)).resolve_left hne
  · rintro ⟨o, hoP, ho_eq, hrest⟩
    refine ⟨fun y hyP ↦ ?_, fun hM ↦ ?_⟩
    · by_cases hy : y = o
      · subst hy
        simp [ho_eq]
      · exact flipEntry_eq_true_iff.mpr (Or.inr (hrest y hyP hy))
    · have hMz : M z = true := ho_eq ▸ hM o hoP
      rw [hz] at hMz
      exact Bool.false_ne_true hMz

/-- Characterization of `PotentiallyMatches M P z o` directly in terms of the unflipped matrix `M`:
`z` is a `0`-entry of `M`, `o` is a `1`-entry of `P`, and some grid embedding `φ` sends `o` to `z`
and every other `1`-entry of `P` to a `1`-entry of `M`. -/
theorem potentiallyMatches_iff {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    {z : ∀ i : Fin d, Fin (n i)} {o : ∀ i : Fin d, Fin (l i)} :
    PotentiallyMatches M P z o ↔
      M z = false ∧ P o = true ∧
        ∃ φ : GridEmb l n, φ.applyPoint o = z ∧
          ∀ y, P y = true → y ≠ o → M (φ.applyPoint y) = true := by
  rw [potentiallyMatches_def]
  constructor
  · rintro ⟨hz, ho, φ, hφo, hnew⟩
    obtain ⟨o', _, hφo', hrest⟩ := (introducesNewCopy_iff_of_eq_false hz).mp hnew
    have hoo' : o' = o := φ.applyPoint_injective (hφo'.trans hφo.symm)
    subst hoo'
    exact ⟨hz, ho, φ, hφo, hrest⟩
  · rintro ⟨hz, ho, φ, hφo, hrest⟩
    exact ⟨hz, ho, φ, hφo, (introducesNewCopy_iff_of_eq_false hz).mpr ⟨o, ho, hφo, hrest⟩⟩

/-- For a `0`-entry `z` of `M`, flipping `z` introduces a new copy of `P` if and only if `z`
potentially matches some `1`-entry `o` of `P`. -/
theorem exists_introducesNewCopy_iff_exists_potentiallyMatches {M : ZeroOneMatrix n}
    {P : ZeroOneMatrix l} {z : ∀ i : Fin d, Fin (n i)} (hz : M z = false) :
    (∃ φ : GridEmb l n, IntroducesNewCopy M P z φ) ↔ ∃ o, PotentiallyMatches M P z o := by
  constructor
  · rintro ⟨φ, hnew⟩
    obtain ⟨o, hoP, hφo, _⟩ := (introducesNewCopy_iff_of_eq_false hz).mp hnew
    exact ⟨o, (potentiallyMatches_def M P z o).mpr ⟨hz, hoP, φ, hφo, hnew⟩⟩
  · rintro ⟨o, hpm⟩
    obtain ⟨-, -, φ, -, hnew⟩ := (potentiallyMatches_def M P z o).mp hpm
    exact ⟨φ, hnew⟩

/-- When `M` avoids `P` and `M z = false`, `flipEntry M z` contains `P` if and only if `z`
potentially matches some `1`-entry `o` of `P`. -/
theorem contains_flipEntry_iff_exists_potentiallyMatches {M : ZeroOneMatrix n}
    {P : ZeroOneMatrix l} {z : ∀ i : Fin d, Fin (n i)} (hav : Avoids M P) (hz : M z = false) :
    Contains (flipEntry M z) P ↔ ∃ o, PotentiallyMatches M P z o := by
  rw [← exists_introducesNewCopy_iff_exists_potentiallyMatches hz, contains_iff]
  exact exists_congr fun φ ↦
    ⟨fun h ↦ (introducesNewCopy_def _ _ _ _).mpr ⟨h, fun hM ↦ hav ⟨φ, hM⟩⟩,
      fun h ↦ ((introducesNewCopy_def _ _ _ _).mp h).1⟩

/-- Every `0`-entry of a matrix saturating for `P` potentially matches at least one `1`-entry of
`P`. -/
theorem IsSaturating.exists_potentiallyMatches {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : IsSaturating M P) {z : ∀ i : Fin d, Fin (n i)} (hz : M z = false) :
    ∃ o, PotentiallyMatches M P z o := by
  rw [isSaturating_def] at hM
  exact (contains_flipEntry_iff_exists_potentiallyMatches hM.1 hz).mp (hM.2 z hz)

/-- Every `0`-entry of a matrix semisaturating for `P` potentially matches at least one `1`-entry
of `P`. -/
theorem IsSemisaturating.exists_potentiallyMatches {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : IsSemisaturating M P) {z : ∀ i : Fin d, Fin (n i)} (hz : M z = false) :
    ∃ o, PotentiallyMatches M P z o := by
  rw [isSemisaturating_def] at hM
  exact (exists_introducesNewCopy_iff_exists_potentiallyMatches hz).mp (hM z hz)

/-- Every matrix saturating for `P` is also semisaturating for `P`. -/
theorem IsSaturating.isSemisaturating {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (h : IsSaturating M P) : IsSemisaturating M P := by
  rw [isSaturating_def] at h
  rw [isSemisaturating_def]
  intro z hz
  obtain ⟨φ, hφ⟩ := contains_iff.mp (h.2 z hz)
  exact ⟨φ, (introducesNewCopy_def _ _ _ _).mpr ⟨hφ, fun hM ↦ h.1 (contains_iff.mpr ⟨φ, hM⟩)⟩⟩

/-- The all-ones matrix `onesMatrix n` is vacuously semisaturating for every pattern `P`. -/
theorem isSemisaturating_onesMatrix {P : ZeroOneMatrix l} :
    IsSemisaturating (onesMatrix n) P := by
  rw [isSemisaturating_def]
  intro z hz
  simp at hz

/-- When `n i < l i` along some axis `i`, `onesMatrix n` is saturating for `P`. -/
theorem isSaturating_onesMatrix_of_lt {P : ZeroOneMatrix l} (h : ∃ i, n i < l i) :
    IsSaturating (onesMatrix n) P :=
  (isSaturating_def _ _).mpr
    ⟨avoids_iff.mpr (not_contains_of_lt h), fun z hz ↦ by simp at hz⟩

/-- When `n i < l i` along some axis `i`, a matrix `M` is saturating for `P` if and only if
`M = onesMatrix n`. -/
theorem isSaturating_iff_eq_onesMatrix_of_lt {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (h : ∃ i, n i < l i) :
    IsSaturating M P ↔ M = onesMatrix n := by
  constructor
  · intro hsat
    rw [isSaturating_def] at hsat
    funext z
    cases hMz : M z
    · exact False.elim (not_contains_of_lt h (hsat.2 z hMz))
    · simp
  · rintro rfl
    exact isSaturating_onesMatrix_of_lt h

private lemma exists_isSaturating_aux {P : ZeroOneMatrix l} :
    ∀ (k : ℕ) {M : ZeroOneMatrix n},
      (∏ i, n i) - weight M = k → Avoids M P →
        ∃ N : ZeroOneMatrix n,
          IsSaturating N P ∧ (∀ x, M x = true → N x = true) ∧ weight M ≤ weight N
  | 0, M, hk, hM => by
    refine ⟨M, (isSaturating_def _ _).mpr ⟨hM, fun z hz ↦ ?_⟩, fun _ hx ↦ hx, le_rfl⟩
    have hw := weight_flipEntry_of_eq_false hz
    have hle := weight_le_prod (flipEntry M z)
    omega
  | k + 1, M, hk, hM => by
    by_cases hsat : ∀ z, M z = false → Contains (flipEntry M z) P
    · exact ⟨M, (isSaturating_def _ _).mpr ⟨hM, hsat⟩, fun _ hx ↦ hx, le_rfl⟩
    · push Not at hsat
      obtain ⟨z, hz, hnot⟩ := hsat
      have hw := weight_flipEntry_of_eq_false hz
      have hle := weight_le_prod (flipEntry M z)
      obtain ⟨N, hNsat, hMN, hwN⟩ :=
        exists_isSaturating_aux k (M := flipEntry M z) (by omega) (avoids_iff.mpr hnot)
      refine ⟨N, hNsat, fun x hx ↦ hMN x (flipEntry_eq_true_iff.mpr (Or.inr hx)), ?_⟩
      omega

/-- Greedy saturation extension: every `n₁ × ⋯ × n_d` 0-1 matrix `M` avoiding `P` can be extended
by flipping `0`-entries to `1`-entries into a matrix `N` saturating for `P` with
`weight M ≤ weight N`. -/
theorem exists_isSaturating_le_weight_of_avoids {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : Avoids M P) :
    ∃ N : ZeroOneMatrix n,
      IsSaturating N P ∧ (∀ x, M x = true → N x = true) ∧ weight M ≤ weight N :=
  exists_isSaturating_aux ((∏ i, n i) - weight M) rfl hM

/-- For every nonzero pattern `P` and every grid shape `n`, there exists at least one
`n₁ × ⋯ × n_d` 0-1 matrix saturating for `P`. -/
theorem exists_isSaturating_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    ∃ M : ZeroOneMatrix n, IsSaturating M P := by
  obtain ⟨N, hN, -, -⟩ :=
    exists_isSaturating_le_weight_of_avoids (n := n) (avoids_zeroMatrix_of_isNonzero hP)
  exact ⟨N, hN⟩

end Containment

section DiagConcat

variable {d : ℕ} {l k : Fin d → ℕ}

/-- For `0 < d`, evaluating `diagConcat A B` on the upper-right block `∀ i, l i ≤ (x i : ℕ)`
recovers the shifted entry of `B`. -/
theorem diagConcat_apply_right (A : ZeroOneMatrix l) (B : ZeroOneMatrix k) (hd : 0 < d)
    {x : ∀ i : Fin d, Fin (l i + k i)} (h : ∀ i, l i ≤ (x i : ℕ)) :
    diagConcat A B x =
      B fun i ↦ ⟨(x i : ℕ) - l i, Nat.sub_lt_left_of_lt_add (h i) (x i).isLt⟩ := by
  have hnot₁ : ¬ ∀ i, (x i : ℕ) < l i := fun h₁ ↦
    Nat.not_lt.mpr (h ⟨0, hd⟩) (h₁ ⟨0, hd⟩)
  rw [diagConcat_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnot₁), dite_eq_left_of_eq_true (eq_true h)]

/-- Outside the two diagonal blocks, `diagConcat A B` evaluates to `false`. -/
theorem diagConcat_apply_eq_false (A : ZeroOneMatrix l) (B : ZeroOneMatrix k)
    {x : ∀ i : Fin d, Fin (l i + k i)} (h₁ : ¬ ∀ i, (x i : ℕ) < l i)
    (h₂ : ¬ ∀ i, l i ≤ (x i : ℕ)) :
    diagConcat A B x = false := by
  rw [diagConcat_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)]

/-- For `0 < d`, an entry `x` of `diagConcat A B` is `true` if and only if `x` comes from a
`1`-entry of `A` in the lower-left block or a shifted `1`-entry of `B` in the upper-right block. -/
theorem diagConcat_eq_true_iff {A : ZeroOneMatrix l} {B : ZeroOneMatrix k} (hd : 0 < d)
    {x : ∀ i : Fin d, Fin (l i + k i)} :
    diagConcat A B x = true ↔
      (∃ y : ∀ i, Fin (l i), (∀ i, (x i : ℕ) = y i) ∧ A y = true) ∨
        (∃ y : ∀ i, Fin (k i), (∀ i, (x i : ℕ) = l i + y i) ∧ B y = true) := by
  constructor
  · intro hx
    by_cases h₁ : ∀ i, (x i : ℕ) < l i
    · rw [diagConcat_apply_left A B h₁] at hx
      exact Or.inl ⟨fun i ↦ ⟨x i, h₁ i⟩, fun _ ↦ rfl, hx⟩
    · by_cases h₂ : ∀ i, l i ≤ (x i : ℕ)
      · rw [diagConcat_apply_right A B hd h₂] at hx
        refine Or.inr ⟨fun i ↦ ⟨(x i : ℕ) - l i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩,
          fun i ↦ ?_, hx⟩
        have := h₂ i
        simp only
        omega
      · rw [diagConcat_apply_eq_false A B h₁ h₂] at hx
        exact absurd hx Bool.false_ne_true
  · rintro (⟨y, hxy, hy⟩ | ⟨y, hxy, hy⟩)
    · have h₁ : ∀ i, (x i : ℕ) < l i := fun i ↦ by rw [hxy i]; exact (y i).isLt
      rw [diagConcat_apply_left A B h₁]
      convert hy using 2
      funext i
      exact Fin.ext (hxy i)
    · have h₂ : ∀ i, l i ≤ (x i : ℕ) := fun i ↦ by rw [hxy i]; exact Nat.le_add_right _ _
      rw [diagConcat_apply_right A B hd h₂]
      convert hy using 2
      funext i
      apply Fin.ext
      have := hxy i
      simp only
      omega

/-- Diagonal concatenation with a nonzero left block `A` is nonzero. -/
theorem isNonzero_diagConcat_left {A : ZeroOneMatrix l} {B : ZeroOneMatrix k} (hA : IsNonzero A) :
    IsNonzero (diagConcat A B) := by
  obtain ⟨y, hy⟩ := hA
  refine isNonzero_iff.mpr ⟨fun i ↦ Fin.castAdd (k i) (y i), ?_⟩
  have h₁ : ∀ i, ((Fin.castAdd (k i) (y i) : Fin (l i + k i)) : ℕ) < l i := fun i ↦ (y i).isLt
  rw [diagConcat_apply_left A B h₁]
  exact hy

/-- For `0 < d`, diagonal concatenation with a nonzero right block `B` is nonzero. -/
theorem isNonzero_diagConcat_right {A : ZeroOneMatrix l} {B : ZeroOneMatrix k} (hd : 0 < d)
    (hB : IsNonzero B) :
    IsNonzero (diagConcat A B) := by
  obtain ⟨y, hy⟩ := hB
  refine isNonzero_iff.mpr ⟨fun i ↦ Fin.natAdd (l i) (y i), ?_⟩
  have h₂ : ∀ i, l i ≤ ((Fin.natAdd (l i) (y i) : Fin (l i + k i)) : ℕ) := fun i ↦ by
    simp
  rw [diagConcat_apply_right A B hd h₂]
  convert hy using 2
  funext i
  ext
  simp

/-- For `0 < d`, diagonally concatenating the `d`-dimensional `m × ⋯ × m` identity matrix with the
`1 × ⋯ × 1` identity matrix produces the `(m + 1) × ⋯ × (m + 1)` identity matrix. -/
theorem diagConcat_identityMatrix_one {d : ℕ} (hd : 0 < d) (m : ℕ) :
    diagConcat (identityMatrix d m) (identityMatrix d 1) = identityMatrix d (m + 1) := by
  funext x
  rw [Bool.eq_iff_iff, diagConcat_eq_true_iff hd, identityMatrix_apply_eq_true]
  constructor
  · rintro (⟨y, hxy, hy⟩ | ⟨y, hxy, -⟩)
    · rw [identityMatrix_apply_eq_true] at hy
      intro i j
      apply Fin.ext
      rw [hxy i, hxy j, hy i j]
    · intro i j
      apply Fin.ext
      have hi : (y i : ℕ) = 0 := Nat.lt_one_iff.mp (y i).isLt
      have hj : (y j : ℕ) = 0 := Nat.lt_one_iff.mp (y j).isLt
      rw [hxy i, hxy j, hi, hj]
  · intro hx
    let c : ℕ := (x ⟨0, hd⟩ : ℕ)
    have hxc : ∀ i, (x i : ℕ) = c := fun i ↦ congrArg Fin.val (hx i ⟨0, hd⟩)
    by_cases hlt : c < m
    · exact Or.inl ⟨fun _ ↦ ⟨c, hlt⟩, hxc, by simp⟩
    · have hcm : c = m := by
        have hlt' : c < m + 1 := (x ⟨0, hd⟩).isLt
        omega
      refine Or.inr ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun i ↦ ?_, by simp⟩
      rw [hxc i, hcm, Nat.add_zero]

end DiagConcat

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
