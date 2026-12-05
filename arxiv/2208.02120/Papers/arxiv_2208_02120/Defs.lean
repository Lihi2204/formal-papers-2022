module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.GroupTheory.Braid.PureBraidCombing
public import Mathlib.Data.Finset.Interval
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.Group

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v1, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Core Definitions for Pure Braid Group Presentations via Longest Elements

This module introduces the 1-based generators `s_i`, ascending/descending sweeps, word-reversal
antiautomorphism `g ↦ \bar{g}`, connected-subgraph longest elements `ℓ_{i,j}` and their squares
`ℓ_{i,j}^2`, classical Artin pure braid generators `A_{i,j} = σ_{i,j}^2`, and connected
subgraphs of the `A_n` Dynkin diagram with interval distance and box compatibility, following
Sections 2–3 of Caroline Namanya, *Pure braid group presentations via longest elements*
(`arXiv:2208.02120v1`).
-/

namespace Papers.arxiv_2208_02120

open TauCeti TauCeti.BraidGroup

section SubBraidEmbedding

public section

/-- Embed `BraidGroup (m + 1)` into `BraidGroup (n + 1)` by shifting the `m` generators up by `a`
(`a + m ≤ n`). -/
def subBraidEmb (n a m : ℕ) (ham : a + m ≤ n) :
    BraidGroup (m + 1) →* BraidGroup (n + 1) :=
  TauCeti.BraidGroup.lift (n := m + 1)
    (fun k : Fin m ↦ sigma ⟨a + k.1, by omega⟩)
    (fun {i j} h ↦ sigma_mul_sigma_comm (by dsimp at h ⊢; omega))
    (fun {i j} h ↦ sigma_braid (by dsimp at h ⊢; omega))

theorem subBraidEmb_def (n a m : ℕ) (ham : a + m ≤ n) :
    subBraidEmb n a m ham =
      TauCeti.BraidGroup.lift (n := m + 1)
        (fun k : Fin m ↦ sigma ⟨a + k.1, by omega⟩)
        (fun {i j} h ↦ sigma_mul_sigma_comm (by dsimp at h ⊢; omega))
        (fun {i j} h ↦ sigma_braid (by dsimp at h ⊢; omega)) :=
  (rfl)

@[simp]
theorem subBraidEmb_sigma {n a m : ℕ} (ham : a + m ≤ n) (k : Fin m) :
    subBraidEmb n a m ham (sigma (n := m + 1) k) = sigma ⟨a + k.1, by omega⟩ := by
  rw [subBraidEmb_def, lift_sigma]

theorem subBraidEmb_sigmaNat {n a m : ℕ} (ham : a + m ≤ n) (k : ℕ) :
    subBraidEmb n a m ham (sigmaNat (m + 1) k) =
      if k < m then sigmaNat (n + 1) (a + k) else 1 := by
  by_cases hk : k < m
  · have hk1 : k < (m + 1) - 1 := by omega
    have hk2 : a + k < (n + 1) - 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), sigmaNat_eq_sigma hk1, sigmaNat_eq_sigma hk2]
    exact subBraidEmb_sigma ham ⟨k, hk1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), sigmaNat_of_le (by omega), map_one]

theorem subBraidEmb_descSweep {n a m : ℕ} (ham : a + m ≤ n) {k : ℕ} (hk : k ≤ m) :
    subBraidEmb n a m ham (descSweep (m + 1) 0 k) = descSweep (n + 1) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descSweep_succ, descSweep_succ, zero_add, map_mul, ih (by omega),
      subBraidEmb_sigmaNat ham k, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

private lemma val_transposition_emb_apply {n a m : ℕ} (ham : a + m ≤ n) (k : Fin m)
    (x : Fin (n + 1)) :
    (transposition (n := n + 1) ⟨a + k.1, by omega⟩ x : ℕ) =
      if hx : a ≤ x.1 ∧ x.1 ≤ a + m then
        a + (transposition (n := m + 1) k ⟨x.1 - a, by omega⟩ : ℕ)
      else x.1 := by
  rw [val_transposition_apply]
  have hk := k.isLt
  by_cases hx : a ≤ x.1 ∧ x.1 ≤ a + m
  · rw [dite_eq_left_of_eq_true (eq_true hx), val_transposition_apply]
    split_ifs with h1 h2 h3 h4 <;> dsimp at * <;> omega
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    split_ifs with h1 h2 <;> dsimp at * <;> omega

private lemma val_permHom_subBraidEmb_apply {n a m : ℕ} (ham : a + m ≤ n)
    (b : BraidGroup (m + 1)) (x : Fin (n + 1)) :
    (permHom (n + 1) (subBraidEmb n a m ham b) x : ℕ) =
      if hx : a ≤ x.1 ∧ x.1 ≤ a + m then
        a + (permHom (m + 1) b ⟨x.1 - a, by omega⟩ : ℕ)
      else x.1 := by
  revert x
  induction b using sigma_induction_on with
  | sigma k =>
    intro x
    rw [subBraidEmb_sigma, permHom_sigma, permHom_sigma]
    exact val_transposition_emb_apply ham k x
  | one =>
    intro x
    simp only [map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | mul b₁ b₂ ih₁ ih₂ =>
    intro x
    simp only [map_mul, Equiv.Perm.mul_apply]
    have h2 := ih₂ x
    by_cases hx : a ≤ x.1 ∧ x.1 ≤ a + m
    · rw [dite_eq_left_of_eq_true (eq_true hx)] at h2 ⊢
      have h1 := ih₁ (permHom (n + 1) (subBraidEmb n a m ham b₂) x)
      have hx' : a ≤ (permHom (n + 1) (subBraidEmb n a m ham b₂) x : ℕ) ∧
          (permHom (n + 1) (subBraidEmb n a m ham b₂) x : ℕ) ≤ a + m := by
        rw [h2]; omega
      rw [dite_eq_left_of_eq_true (eq_true hx')] at h1
      rw [h1]
      have hsub : (⟨(permHom (n + 1) (subBraidEmb n a m ham b₂) x : ℕ) - a, by omega⟩ :
          Fin (m + 1)) = permHom (m + 1) b₂ ⟨x.1 - a, by omega⟩ := by
        apply Fin.ext; dsimp; rw [h2]; omega
      rw [hsub]
    · rw [dite_eq_right_of_eq_false (eq_false hx)] at h2 ⊢
      have h1 := ih₁ (permHom (n + 1) (subBraidEmb n a m ham b₂) x)
      have hx' : ¬ (a ≤ (permHom (n + 1) (subBraidEmb n a m ham b₂) x : ℕ) ∧
          (permHom (n + 1) (subBraidEmb n a m ham b₂) x : ℕ) ≤ a + m) := by
        rw [h2]; exact hx
      rw [dite_eq_right_of_eq_false (eq_false hx')] at h1
      rw [h1, h2]
  | inv b ih =>
    intro x
    have inv_self : permHom (n + 1) (subBraidEmb n a m ham b)
        (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
        map_one, Equiv.Perm.one_apply]
    have hback := ih (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x)
    rw [inv_self] at hback
    by_cases hx : a ≤ x.1 ∧ x.1 ≤ a + m
    · have hpre : a ≤ (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) ∧
          (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) ≤ a + m := by
        by_contra hc
        rw [dite_eq_right_of_eq_false (eq_false hc)] at hback
        exact hc (hback ▸ hx)
      rw [dite_eq_left_of_eq_true (eq_true hpre)] at hback
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      have heq1 : permHom (m + 1) b ⟨(permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) - a,
          by omega⟩ = ⟨x.1 - a, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have heq2 : permHom (m + 1) b⁻¹ ⟨x.1 - a, by omega⟩ =
          ⟨(permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) - a, by omega⟩ := by
        apply (permHom (m + 1) b).injective
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
          heq1]
      have hval := congrArg Fin.val heq2
      dsimp at hval
      omega
    · have hpre : ¬ (a ≤ (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) ∧
          (permHom (n + 1) (subBraidEmb n a m ham b⁻¹) x : ℕ) ≤ a + m) := by
        intro hc
        rw [dite_eq_left_of_eq_true (eq_true hc)] at hback
        exact hx (by omega)
      rw [dite_eq_right_of_eq_false (eq_false hpre)] at hback
      rw [dite_eq_right_of_eq_false (eq_false hx), hback]

theorem subBraidEmb_mem_pureSubgroup {n a m : ℕ} (ham : a + m ≤ n)
    {b : BraidGroup (m + 1)} (hb : b ∈ pureSubgroup (m + 1)) :
    subBraidEmb n a m ham b ∈ pureSubgroup (n + 1) := by
  rw [mem_pureSubgroup] at hb ⊢
  ext x
  rw [val_permHom_subBraidEmb_apply, hb]
  simp only [Equiv.Perm.one_apply]
  split_ifs <;> omega

end

end SubBraidEmbedding

section OneBasedGenerators

public section

/-- The `k`-th 1-based Artin generator `s_k` in `BraidGroup (n + 1)` (`1 ≤ k ≤ n`), returning `1`
outside `[1, n]`. -/
def genS (n k : ℕ) : BraidGroup (n + 1) :=
  if hk : 1 ≤ k ∧ k ≤ n then sigma ⟨k - 1, by omega⟩ else 1

theorem genS_def (n k : ℕ) :
    genS n k = if hk : 1 ≤ k ∧ k ≤ n then sigma ⟨k - 1, by omega⟩ else 1 :=
  (rfl)

@[simp]
theorem genS_eq_sigma {n k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ n) :
    genS n k = sigma ⟨k - 1, by omega⟩ := by
  rw [genS_def, dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]

@[simp]
theorem genS_zero (n : ℕ) : genS n 0 = 1 := by
  rw [genS_def, dite_eq_right_of_eq_false (eq_false (by omega))]

@[simp]
theorem genS_of_gt {n k : ℕ} (hk : n < k) : genS n k = 1 := by
  rw [genS_def, dite_eq_right_of_eq_false (eq_false (by omega))]

theorem genS_eq_sigmaNat {n k : ℕ} (hk : 1 ≤ k) :
    genS n k = sigmaNat (n + 1) (k - 1) := by
  by_cases hkn : k ≤ n
  · rw [genS_eq_sigma hk hkn, sigmaNat_eq_sigma (by omega)]
  · rw [genS_of_gt (by omega), sigmaNat_of_le (by omega)]

theorem genS_comm {n i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    genS n i * genS n j = genS n j * genS n i := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · by_cases hj : 1 ≤ j ∧ j ≤ n
    · rw [genS_eq_sigma hi.1 hi.2, genS_eq_sigma hj.1 hj.2]
      exact sigma_mul_sigma_comm (by dsimp; omega)
    · have : genS n j = 1 := by rw [genS_def, dite_eq_right_of_eq_false (eq_false hj)]
      rw [this, mul_one, one_mul]
  · have : genS n i = 1 := by rw [genS_def, dite_eq_right_of_eq_false (eq_false hi)]
    rw [this, mul_one, one_mul]

theorem genS_braid {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) :
    genS n i * genS n (i + 1) * genS n i = genS n (i + 1) * genS n i * genS n (i + 1) := by
  rw [genS_eq_sigma h1 (by omega), genS_eq_sigma (by omega) h2]
  exact sigma_braid (Or.inl (by dsimp; omega))

theorem subBraidEmb_genS {n a m k : ℕ} (ham : a + m ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    subBraidEmb n a m ham (genS m k) = genS n (a + k) := by
  rw [genS_eq_sigma hk1 hk2, subBraidEmb_sigma, genS_eq_sigma (by omega) (by omega)]
  congr 1; ext; dsimp; omega

/-- Ascending product `s_i * s_{i+1} * ⋯ * s_j` in `BraidGroup (n + 1)`, returning `1` when
`j < i` or `i = 0`. -/
def ascProd (n i j : ℕ) : BraidGroup (n + 1) :=
  if 1 ≤ i ∧ i ≤ j then ascSweep (n + 1) (i - 1) (j + 1 - i) else 1

theorem ascProd_def (n i j : ℕ) :
    ascProd n i j =
      if 1 ≤ i ∧ i ≤ j then ascSweep (n + 1) (i - 1) (j + 1 - i) else 1 :=
  (rfl)

@[simp]
theorem ascProd_of_lt {n i j : ℕ} (h : j < i) : ascProd n i j = 1 := by
  rw [ascProd_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

@[simp]
theorem ascProd_zero_left (n j : ℕ) : ascProd n 0 j = 1 := by
  rw [ascProd_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem ascProd_eq_ascSweep {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ascProd n i j = ascSweep (n + 1) (i - 1) (j + 1 - i) := by
  rw [ascProd_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hij⟩)]

@[simp]
theorem ascProd_self {n i : ℕ} (hi : 1 ≤ i) : ascProd n i i = genS n i := by
  rw [ascProd_eq_ascSweep hi le_rfl, show i + 1 - i = 1 by omega, ascSweep_one,
    ← genS_eq_sigmaNat hi]

theorem ascProd_succ_right {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) :
    ascProd n i (j + 1) = ascProd n i j * genS n (j + 1) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [ascProd_of_lt (Nat.lt_succ_self _), one_mul, ascProd_self hi]
  · rw [ascProd_eq_ascSweep hi hij, show j + 1 + 1 - i = (j + 1 - i) + 1 by omega,
      ascSweep_succ, ← ascProd_eq_ascSweep hi (by omega),
      show i - 1 + (j + 1 - i) = (j + 1) - 1 by omega, ← genS_eq_sigmaNat (by omega)]

theorem ascProd_succ_left {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ascProd n i j = genS n i * ascProd n (i + 1) j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [ascProd_self hi, ascProd_of_lt (Nat.lt_succ_self _), mul_one]
  · rw [ascProd_eq_ascSweep hi hij, show j + 1 - i = 1 + (j + 1 - (i + 1)) by omega,
      ascSweep_add, ascSweep_one, ← genS_eq_sigmaNat hi,
      show i - 1 + 1 = (i + 1) - 1 by omega, ← ascProd_eq_ascSweep (by omega) hlt]

theorem genS_comm_ascProd {n k i j : ℕ} (hk : k + 2 ≤ i ∨ j + 2 ≤ k) :
    genS n k * ascProd n i j = ascProd n i j * genS n k := by
  by_cases hij : 1 ≤ i ∧ i ≤ j
  · rcases hij with ⟨hi, hij⟩
    obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
    induction d generalizing i j with
    | zero =>
      have : i = j := by omega
      subst this
      rw [ascProd_self hi]
      exact genS_comm hk
    | succ d ih =>
      have hlt : i < j := by omega
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, ascProd_succ_right hi (by omega), ← mul_assoc,
        ih (i := i) (j := j - 1) (by omega) hi (by omega) (by omega),
        mul_assoc, genS_comm (by omega), ← mul_assoc]
  · rw [ascProd_def, ite_eq_right_of_eq_false _ _ (eq_false hij), mul_one, one_mul]

/-- Descending product `s_j * s_{j-1} * ⋯ * s_i` in `BraidGroup (n + 1)`, returning `1` when
`j < i` or `i = 0`. -/
def descProd (n j i : ℕ) : BraidGroup (n + 1) :=
  if 1 ≤ i ∧ i ≤ j then descSweep (n + 1) (i - 1) (j + 1 - i) else 1

theorem descProd_def (n j i : ℕ) :
    descProd n j i =
      if 1 ≤ i ∧ i ≤ j then descSweep (n + 1) (i - 1) (j + 1 - i) else 1 :=
  (rfl)

@[simp]
theorem descProd_of_lt {n j i : ℕ} (h : j < i) : descProd n j i = 1 := by
  rw [descProd_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

@[simp]
theorem descProd_zero_right (n j : ℕ) : descProd n j 0 = 1 := by
  rw [descProd_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem descProd_eq_descSweep {n j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    descProd n j i = descSweep (n + 1) (i - 1) (j + 1 - i) := by
  rw [descProd_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hij⟩)]

@[simp]
theorem descProd_self {n i : ℕ} (hi : 1 ≤ i) : descProd n i i = genS n i := by
  rw [descProd_eq_descSweep hi le_rfl, show i + 1 - i = 1 by omega, descSweep_one,
    ← genS_eq_sigmaNat hi]

theorem descProd_succ_left {n j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) :
    descProd n (j + 1) i = genS n (j + 1) * descProd n j i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [descProd_of_lt (Nat.lt_succ_self _), mul_one, descProd_self hi]
  · rw [descProd_eq_descSweep hi hij, show j + 1 + 1 - i = (j + 1 - i) + 1 by omega,
      descSweep_succ, ← descProd_eq_descSweep hi (by omega),
      show i - 1 + (j + 1 - i) = (j + 1) - 1 by omega, ← genS_eq_sigmaNat (by omega)]

theorem descProd_succ_right {n j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    descProd n j i = descProd n j (i + 1) * genS n i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [descProd_self hi, descProd_of_lt (Nat.lt_succ_self _), one_mul]
  · rw [descProd_eq_descSweep hi hij, show j + 1 - i = 1 + (j + 1 - (i + 1)) by omega,
      descSweep_add, descSweep_one, ← genS_eq_sigmaNat hi,
      show i - 1 + 1 = (i + 1) - 1 by omega, ← descProd_eq_descSweep (by omega) hlt]

theorem genS_comm_descProd {n k j i : ℕ} (hk : k + 2 ≤ i ∨ j + 2 ≤ k) :
    genS n k * descProd n j i = descProd n j i * genS n k := by
  by_cases hij : 1 ≤ i ∧ i ≤ j
  · rcases hij with ⟨hi, hij⟩
    obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
    induction d generalizing i j with
    | zero =>
      have : i = j := by omega
      subst this
      rw [descProd_self hi]
      exact genS_comm hk
    | succ d ih =>
      have hlt : i < j := by omega
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, descProd_succ_left hi (by omega), ← mul_assoc, genS_comm (by omega), mul_assoc,
        ih (i := i) (j := j - 1) (by omega) hi (by omega) (by omega), ← mul_assoc]
  · rw [descProd_def, ite_eq_right_of_eq_false _ _ (eq_false hij), mul_one, one_mul]

theorem ascProd_split {n i k j : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkj : k ≤ j) :
    ascProd n i j = ascProd n i k * ascProd n (k + 1) j := by
  obtain ⟨d, hd⟩ : ∃ d, j - k = d := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    have : k = j := by omega
    subst this
    rw [ascProd_of_lt (Nat.lt_succ_self _), mul_one]
  | succ d ih =>
    have hlt : k < j := by omega
    have hjm : j = (j - 1) + 1 := by omega
    rw [hjm, ascProd_succ_right hi (by omega), ascProd_succ_right (by omega) (by omega),
      ← mul_assoc, ih (j := j - 1) (by omega) (by omega)]

theorem descProd_split {n i k j : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkj : k ≤ j) :
    descProd n j i = descProd n j (k + 1) * descProd n k i := by
  obtain ⟨d, hd⟩ : ∃ d, j - k = d := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    have : k = j := by omega
    subst this
    rw [descProd_of_lt (Nat.lt_succ_self _), one_mul]
  | succ d ih =>
    have hlt : k < j := by omega
    have hjm : j = (j - 1) + 1 := by omega
    rw [hjm, descProd_succ_left hi (by omega), descProd_succ_left (by omega) (by omega),
      mul_assoc, ih (j := j - 1) (by omega) (by omega)]

end

end OneBasedGenerators

section WordReversal

public section

/-- The word-reversal antiautomorphism `g ↦ \bar{g}` on `BraidGroup (n + 1)` packaged as a
`MonoidHom` into `(BraidGroup (n + 1))ᵐᵒᵖ`. -/
def braidRevHom (n : ℕ) : BraidGroup (n + 1) →* (BraidGroup (n + 1))ᵐᵒᵖ :=
  TauCeti.BraidGroup.lift (n := n + 1)
    (fun i : Fin n ↦ MulOpposite.op (sigma (n := n + 1) i))
    (fun {i j} h ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, sigma_mul_sigma_comm h])
    (fun {i j} h ↦ by
      simp only [← MulOpposite.op_mul]
      congr 1
      rw [← mul_assoc, ← mul_assoc]
      exact sigma_braid h)

theorem braidRevHom_def (n : ℕ) :
    braidRevHom n =
      TauCeti.BraidGroup.lift (n := n + 1)
        (fun i : Fin n ↦ MulOpposite.op (sigma (n := n + 1) i))
        (fun {i j} h ↦ by
          rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, sigma_mul_sigma_comm h])
        (fun {i j} h ↦ by
          simp only [← MulOpposite.op_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc]
          exact sigma_braid h) :=
  (rfl)

/-- The word-reversal antiautomorphism `g ↦ \bar{g}` on `BraidGroup (n + 1)`. -/
def braidRev (n : ℕ) (b : BraidGroup (n + 1)) : BraidGroup (n + 1) :=
  (braidRevHom n b).unop

theorem braidRev_def (n : ℕ) (b : BraidGroup (n + 1)) :
    braidRev n b = (braidRevHom n b).unop :=
  (rfl)

@[simp]
theorem braidRev_one (n : ℕ) : braidRev n 1 = 1 := by
  simp [braidRev_def]

@[simp]
theorem braidRev_mul (n : ℕ) (a b : BraidGroup (n + 1)) :
    braidRev n (a * b) = braidRev n b * braidRev n a := by
  simp [braidRev_def]

@[simp]
theorem braidRev_inv (n : ℕ) (a : BraidGroup (n + 1)) :
    braidRev n a⁻¹ = (braidRev n a)⁻¹ := by
  simp [braidRev_def]

@[simp]
theorem braidRev_pow (n : ℕ) (a : BraidGroup (n + 1)) (k : ℕ) :
    braidRev n (a ^ k) = braidRev n a ^ k := by
  simp [braidRev_def]

@[simp]
theorem braidRev_sigma {n : ℕ} (i : Fin n) :
    braidRev n (sigma (n := n + 1) i) = sigma (n := n + 1) i := by
  rw [braidRev_def, braidRevHom_def, lift_sigma, MulOpposite.unop_op]

@[simp]
theorem braidRev_genS (n k : ℕ) : braidRev n (genS n k) = genS n k := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · rw [genS_eq_sigma h.1 h.2, braidRev_sigma]
  · rw [genS_def, dite_eq_right_of_eq_false (eq_false h), braidRev_one]

@[simp]
theorem braidRev_involutive (n : ℕ) (b : BraidGroup (n + 1)) :
    braidRev n (braidRev n b) = b := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [braidRev_sigma, braidRev_sigma]
  | one => simp
  | mul a b ha hb => simp [ha, hb]
  | inv a ha => simp [ha]

@[simp]
theorem braidRev_ascProd (n i j : ℕ) :
    braidRev n (ascProd n i j) = descProd n j i := by
  by_cases hij : 1 ≤ i ∧ i ≤ j
  · rcases hij with ⟨hi, hij⟩
    obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have : i = j := by omega
      subst this
      simp [hi]
    | succ d ih =>
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, ascProd_succ_right hi (by omega), braidRev_mul, braidRev_genS,
        ih (j := j - 1) (by omega) (by omega), descProd_succ_left hi (by omega)]
  · rw [ascProd_def, descProd_def, ite_eq_right_of_eq_false _ _ (eq_false hij),
      ite_eq_right_of_eq_false _ _ (eq_false hij), braidRev_one]

@[simp]
theorem braidRev_descProd (n j i : ℕ) :
    braidRev n (descProd n j i) = ascProd n i j := by
  rw [← braidRev_ascProd, braidRev_involutive]

end

end WordReversal

section LongestSubgraphElements

public section

/-- Auxiliary recursive half-twist on `len` generators starting at 0-based `a`. -/
def intervalHalfTwist (n a : ℕ) : ℕ → BraidGroup (n + 1)
  | 0 => 1
  | len + 1 => intervalHalfTwist n a len * descSweep (n + 1) a (len + 1)

theorem intervalHalfTwist_zero (n a : ℕ) : intervalHalfTwist n a 0 = 1 := (rfl)

theorem intervalHalfTwist_succ (n a len : ℕ) :
    intervalHalfTwist n a (len + 1) =
      intervalHalfTwist n a len * descSweep (n + 1) a (len + 1) :=
  (rfl)

private lemma subBraidEmb_partialHalfTwist_succ {n a m : ℕ} (ham : a + m ≤ n) (len : ℕ)
    (hlen : len ≤ m) :
    subBraidEmb n a m ham (partialHalfTwist (m + 1) (len + 1)) =
      intervalHalfTwist n a len := by
  induction len with
  | zero => simp [intervalHalfTwist_zero]
  | succ len ih =>
    rw [partialHalfTwist_succ, map_mul, ih (by omega), intervalHalfTwist_succ,
      subBraidEmb_descSweep ham hlen]

/-- The lift `ℓ_{i,j}` of the longest element of the parabolic subgroup `[i, j] ⊆ A_n` into
`BraidGroup (n + 1)`, returning `1` when `j < i` or outside `[1, n]`. -/
def subHalfTwist (n i j : ℕ) : BraidGroup (n + 1) :=
  if 1 ≤ i ∧ i ≤ j ∧ j ≤ n then intervalHalfTwist n (i - 1) (j + 1 - i) else 1

theorem subHalfTwist_def (n i j : ℕ) :
    subHalfTwist n i j =
      if 1 ≤ i ∧ i ≤ j ∧ j ≤ n then intervalHalfTwist n (i - 1) (j + 1 - i) else 1 :=
  (rfl)

@[simp]
theorem subHalfTwist_of_lt {n i j : ℕ} (h : j < i) : subHalfTwist n i j = 1 := by
  rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

@[simp]
theorem subHalfTwist_zero_left (n j : ℕ) : subHalfTwist n 0 j = 1 := by
  rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

@[simp]
theorem subHalfTwist_of_gt {n i j : ℕ} (h : n < j) : subHalfTwist n i j = 1 := by
  rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

@[simp]
theorem subHalfTwist_self {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    subHalfTwist n i i = genS n i := by
  rw [subHalfTwist_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, le_rfl, h2⟩),
    show i + 1 - i = 1 by omega, intervalHalfTwist_succ, intervalHalfTwist_zero, one_mul,
    descSweep_one, ← genS_eq_sigmaNat h1]

theorem subHalfTwist_succ_right {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j + 1 ≤ n) :
    subHalfTwist n i (j + 1) = subHalfTwist n i j * descProd n (j + 1) i := by
  rw [subHalfTwist_def, subHalfTwist_def,
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, by omega, h3⟩),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, by omega⟩),
    show j + 1 + 1 - i = (j + 1 - i) + 1 by omega,
    intervalHalfTwist_succ, descProd_eq_descSweep h1 (by omega),
    show j + 1 + 1 - i = (j + 1 - i) + 1 by omega]

theorem subHalfTwist_eq_subBraidEmb_halfTwist {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ n) :
    subHalfTwist n i j =
      subBraidEmb n (i - 1) (j + 1 - i) (by omega) (halfTwist (j + 1 - i + 1)) := by
  rw [halfTwist_def, subBraidEmb_partialHalfTwist_succ (by omega) (j + 1 - i) le_rfl,
    subHalfTwist_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3⟩)]

/-- The squared longest element `ℓ_{i,j}^2 ∈ PB_{A_n} ≤ BraidGroup (n + 1)` over `[i, j]`. -/
def subFullTwist (n i j : ℕ) : BraidGroup (n + 1) :=
  subHalfTwist n i j ^ 2

theorem subFullTwist_def (n i j : ℕ) :
    subFullTwist n i j = subHalfTwist n i j ^ 2 :=
  (rfl)

@[simp]
theorem subFullTwist_of_lt {n i j : ℕ} (h : j < i) : subFullTwist n i j = 1 := by
  simp [subFullTwist_def, h]

@[simp]
theorem subFullTwist_zero_left (n j : ℕ) : subFullTwist n 0 j = 1 := by
  simp [subFullTwist_def]

@[simp]
theorem subFullTwist_of_gt {n i j : ℕ} (h : n < j) : subFullTwist n i j = 1 := by
  simp [subFullTwist_def, h]

@[simp]
theorem subFullTwist_self {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    subFullTwist n i i = genS n i ^ 2 := by
  rw [subFullTwist_def, subHalfTwist_self h1 h2]

theorem subFullTwist_eq_subBraidEmb_fullTwist {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ n) :
    subFullTwist n i j =
      subBraidEmb n (i - 1) (j + 1 - i) (by omega) (fullTwist (j + 1 - i + 1)) := by
  rw [subFullTwist_def, fullTwist_def, map_pow, subHalfTwist_eq_subBraidEmb_halfTwist h1 h2 h3]

theorem subFullTwist_mem_pureSubgroup (n i j : ℕ) :
    subFullTwist n i j ∈ pureSubgroup (n + 1) := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · rw [subFullTwist_eq_subBraidEmb_fullTwist h.1 h.2.1 h.2.2]
    exact subBraidEmb_mem_pureSubgroup _ (fullTwist_mem_pureSubgroup _)
  · have : subHalfTwist n i j = 1 := by
      rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [subFullTwist_def, this, one_pow]
    exact one_mem _

theorem subHalfTwist_mul_genS {n i j k : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (h3 : k ≤ j)
    (h4 : j ≤ n) :
    subHalfTwist n i j * genS n k = genS n (i + j - k) * subHalfTwist n i j := by
  have ham : (i - 1) + (j + 1 - i) ≤ n := by omega
  have hk0 : k - i < j + 1 - i := by omega
  have hrev : (⟨k - i, hk0⟩ : Fin (j + 1 - i)).rev = ⟨j - k, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have heq := congrArg (subBraidEmb n (i - 1) (j + 1 - i) ham)
    (halfTwist_mul_sigma (j + 1 - i + 1) ⟨k - i, hk0⟩)
  simp only [map_mul, subBraidEmb_sigma, hrev] at heq
  rw [← subHalfTwist_eq_subBraidEmb_halfTwist h1 (by omega) h4] at heq
  have hg1 : genS n k = sigma ⟨(i - 1) + (k - i), by omega⟩ := by
    rw [genS_eq_sigma (by omega) (by omega)]
    congr 1; ext; dsimp; omega
  have hg2 : genS n (i + j - k) = sigma ⟨(i - 1) + (j - k), by omega⟩ := by
    rw [genS_eq_sigma (by omega) (by omega)]
    congr 1; ext; dsimp; omega
  rw [← hg1, ← hg2] at heq
  exact heq

theorem genS_mul_subHalfTwist {n i j k : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (h3 : k ≤ j)
    (h4 : j ≤ n) :
    genS n k * subHalfTwist n i j = subHalfTwist n i j * genS n (i + j - k) := by
  simpa [show i + j - (i + j - k) = k by omega] using
    (subHalfTwist_mul_genS h1 (k := i + j - k) (by omega) (by omega) h4).symm

theorem commute_genS_subFullTwist {n i j k : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (h3 : k ≤ j)
    (h4 : j ≤ n) :
    Commute (genS n k) (subFullTwist n i j) := by
  have ham : (i - 1) + (j + 1 - i) ≤ n := by omega
  have hcomm := commute_fullTwist (j + 1 - i + 1) (sigma ⟨k - i, by omega⟩)
  have heq := congrArg (subBraidEmb n (i - 1) (j + 1 - i) ham) hcomm.symm.eq
  simp only [map_mul, subBraidEmb_sigma] at heq
  rw [← subFullTwist_eq_subBraidEmb_fullTwist h1 (by omega) h4] at heq
  have hg : genS n k = sigma ⟨(i - 1) + (k - i), by omega⟩ := by
    rw [genS_eq_sigma (by omega) (by omega)]
    congr 1; ext; dsimp; omega
  rw [← hg] at heq
  exact heq

theorem genS_comm_subHalfTwist {n k i j : ℕ} (hk : k + 2 ≤ i ∨ j + 2 ≤ k) :
    genS n k * subHalfTwist n i j = subHalfTwist n i j * genS n k := by
  by_cases h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · rcases h with ⟨h1, h2, h3⟩
    obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have : i = j := by omega
      subst this
      rw [subHalfTwist_self h1 h3]
      exact genS_comm hk
    | succ d ih =>
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, subHalfTwist_succ_right h1 (by omega) (by omega), ← mul_assoc,
        ih (by omega) (by omega) (by omega) (by omega), mul_assoc,
        genS_comm_descProd (by omega), ← mul_assoc]
  · rw [subHalfTwist_def, ite_eq_right_of_eq_false _ _ (eq_false h), mul_one, one_mul]

theorem genS_comm_subFullTwist_of_far {n k i j : ℕ} (hk : k + 2 ≤ i ∨ j + 2 ≤ k) :
    Commute (genS n k) (subFullTwist n i j) :=
  Commute.pow_right (genS_comm_subHalfTwist hk) 2

end

end LongestSubgraphElements

section ClassicalGenerators

public section

/-- The 1-based crossing braid `σ_{i,j} = σ_{j,i}` from Section 2.1 (`1 ≤ min i j < max i j ≤
n + 1`), returning `1` outside valid pairs. -/
def artinSigma (n i j : ℕ) : BraidGroup (n + 1) :=
  let a := min i j
  let b := max i j
  if 1 ≤ a ∧ a < b ∧ b ≤ n + 1 then
    descProd n (b - 1) (a + 1) * genS n a * (descProd n (b - 1) (a + 1))⁻¹
  else 1

theorem artinSigma_def (n i j : ℕ) :
    artinSigma n i j =
      if 1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1 then
        descProd n (max i j - 1) (min i j + 1) * genS n (min i j) *
          (descProd n (max i j - 1) (min i j + 1))⁻¹
      else 1 :=
  (rfl)

theorem artinSigma_comm (n i j : ℕ) : artinSigma n i j = artinSigma n j i := by
  simp only [artinSigma_def, min_comm, max_comm]

theorem artinSigma_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    artinSigma n i j =
      descProd n (j - 1) (i + 1) * genS n i * (descProd n (j - 1) (i + 1))⁻¹ := by
  rw [artinSigma_def, Nat.min_eq_left h2.le, Nat.max_eq_right h2.le,
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3⟩)]

/-- The classical Artin pure braid generator `A_{i,j} = A_{j,i} = σ_{i,j}^2` in
`BraidGroup (n + 1)`. -/
def artinPureGen (n i j : ℕ) : BraidGroup (n + 1) :=
  artinSigma n i j ^ 2

theorem artinPureGen_def (n i j : ℕ) : artinPureGen n i j = artinSigma n i j ^ 2 := (rfl)

theorem artinPureGen_comm (n i j : ℕ) : artinPureGen n i j = artinPureGen n j i := by
  rw [artinPureGen_def, artinSigma_comm, ← artinPureGen_def]

theorem artinPureGen_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    artinPureGen n i j =
      descProd n (j - 1) (i + 1) * genS n i ^ 2 * (descProd n (j - 1) (i + 1))⁻¹ := by
  rw [artinPureGen_def, artinSigma_eq h1 h2 h3, conj_pow]

@[simp]
theorem artinPureGen_succ {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n + 1) :
    artinPureGen n i (i + 1) = genS n i ^ 2 := by
  rw [artinPureGen_eq h1 (Nat.lt_succ_self i) h2,
    show i + 1 - 1 = i by omega, descProd_of_lt (Nat.lt_succ_self i), one_mul, inv_one, mul_one]

theorem artinPureGen_mem_pureSubgroup (n i j : ℕ) :
    artinPureGen n i j ∈ pureSubgroup (n + 1) := by
  rw [artinPureGen_def, artinSigma_def]
  split_ifs with h
  · rw [conj_pow]
    refine (inferInstance : (pureSubgroup (n + 1)).Normal).conj_mem _ ?_ _
    rw [genS_eq_sigma h.1 (by omega)]
    exact sigma_sq_mem_pureSubgroup _
  · rw [one_pow]; exact one_mem _

end

end ClassicalGenerators

section ConnectedSubgraphs

@[expose] public section

/-- A connected subgraph `[lo, hi]` of the `A_n` Dynkin graph with vertices `{1, ..., n}`. -/
@[ext]
structure ConnSubgraph (n : ℕ) where
  /-- Leftmost vertex of the connected interval (`1 ≤ lo`). -/
  lo : ℕ
  /-- Rightmost vertex of the connected interval (`lo ≤ hi ≤ n`). -/
  hi : ℕ
  one_le_lo : 1 ≤ lo
  lo_le_hi : lo ≤ hi
  hi_le_n : hi ≤ n
  deriving DecidableEq

end

public section

/-- Equivalence between `ConnSubgraph n` and valid pairs in `Fin (n + 1) × Fin (n + 1)` for
`Fintype` enumeration. -/
def connSubgraphEquiv (n : ℕ) :
    ConnSubgraph n ≃ { p : Fin (n + 1) × Fin (n + 1) // 1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 } where
  toFun A :=
    ⟨(⟨A.lo, Nat.lt_succ_of_le (A.lo_le_hi.trans A.hi_le_n)⟩,
      ⟨A.hi, Nat.lt_succ_of_le A.hi_le_n⟩), A.one_le_lo, A.lo_le_hi⟩
  invFun p :=
    { lo := p.1.1.1
      hi := p.1.2.1
      one_le_lo := p.2.1
      lo_le_hi := p.2.2
      hi_le_n := Nat.le_of_lt_succ p.1.2.2 }
  left_inv A := by cases A; rfl
  right_inv p := by rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h1, h2⟩; rfl

instance (n : ℕ) : Fintype (ConnSubgraph n) :=
  Fintype.ofEquiv _ (connSubgraphEquiv n).symm

/-- Vertex set of a connected subgraph `A` as `Finset.Icc A.lo A.hi`. -/
def ConnSubgraph.vertices {n : ℕ} (A : ConnSubgraph n) : Finset ℕ :=
  Finset.Icc A.lo A.hi

theorem ConnSubgraph.vertices_def {n : ℕ} (A : ConnSubgraph n) :
    A.vertices = Finset.Icc A.lo A.hi :=
  (rfl)

/-- Inclusion of connected subgraphs (`A ⊆ B` as vertex intervals). -/
def ConnSubgraph.Sub {n : ℕ} (A B : ConnSubgraph n) : Prop :=
  B.lo ≤ A.lo ∧ A.hi ≤ B.hi

theorem ConnSubgraph.sub_def {n : ℕ} (A B : ConnSubgraph n) :
    A.Sub B ↔ B.lo ≤ A.lo ∧ A.hi ≤ B.hi :=
  Iff.rfl

instance {n : ℕ} (A B : ConnSubgraph n) : Decidable (A.Sub B) :=
  inferInstanceAs (Decidable (B.lo ≤ A.lo ∧ A.hi ≤ B.hi))

theorem ConnSubgraph.sub_iff_vertices_subset {n : ℕ} {A B : ConnSubgraph n} :
    A.Sub B ↔ A.vertices ⊆ B.vertices := by
  rw [ConnSubgraph.sub_def, ConnSubgraph.vertices_def, ConnSubgraph.vertices_def,
    Finset.Icc_subset_Icc_iff A.lo_le_hi]

/-- Distance `d(A, B)` between connected subgraphs of `A_n`: `0` when `A ∩ B ≠ ∅`, otherwise the
number of edges between them. -/
def intervalDist {n : ℕ} (A B : ConnSubgraph n) : ℕ :=
  if max A.lo B.lo ≤ min A.hi B.hi then 0 else max A.lo B.lo - min A.hi B.hi

theorem intervalDist_def {n : ℕ} (A B : ConnSubgraph n) :
    intervalDist A B =
      if max A.lo B.lo ≤ min A.hi B.hi then 0 else max A.lo B.lo - min A.hi B.hi :=
  (rfl)

theorem intervalDist_comm {n : ℕ} (A B : ConnSubgraph n) :
    intervalDist A B = intervalDist B A := by
  simp only [intervalDist_def, max_comm, min_comm]

theorem intervalDist_eq_zero_iff {n : ℕ} {A B : ConnSubgraph n} :
    intervalDist A B = 0 ↔ ¬ Disjoint A.vertices B.vertices := by
  rw [intervalDist_def, ConnSubgraph.vertices_def, ConnSubgraph.vertices_def,
    Finset.disjoint_left]
  constructor
  · intro h hd
    split_ifs at h with hle
    · refine hd (a := max A.lo B.lo) ?_ ?_
      · rw [Finset.mem_Icc]
        exact ⟨le_max_left _ _, hle.trans (min_le_left _ _)⟩
      · rw [Finset.mem_Icc]
        exact ⟨le_max_right _ _, hle.trans (min_le_right _ _)⟩
    · omega
  · intro h
    push Not at h
    rcases h with ⟨x, hxA, hxB⟩
    rw [Finset.mem_Icc] at hxA hxB
    have hle : max A.lo B.lo ≤ min A.hi B.hi := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]

theorem two_le_intervalDist_iff {n : ℕ} {A B : ConnSubgraph n} :
    2 ≤ intervalDist A B ↔ A.hi + 2 ≤ B.lo ∨ B.hi + 2 ≤ A.lo := by
  rw [intervalDist_def]
  have hA := A.lo_le_hi
  have hB := B.lo_le_hi
  by_cases h : max A.lo B.lo ≤ min A.hi B.hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have h1 : A.lo ≤ A.hi := hA
    have h2 : B.lo ≤ B.hi := hB
    simp only [max_le_iff, le_min_iff] at h
    constructor <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    rcases le_total A.lo B.lo with h1 | h1 <;> rcases le_total A.hi B.hi with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2] at h ⊢; constructor <;> omega
    · rw [max_eq_right h1, min_eq_right h2] at h ⊢; constructor <;> omega
    · rw [max_eq_left h1, min_eq_left h2] at h ⊢; constructor <;> omega
    · rw [max_eq_left h1, min_eq_right h2] at h ⊢; constructor <;> omega

theorem intervalDist_eq_two_iff {n : ℕ} {A C : ConnSubgraph n} :
    intervalDist A C = 2 ↔ C.lo = A.hi + 2 ∨ A.lo = C.hi + 2 := by
  rw [intervalDist_def]
  have hA := A.lo_le_hi
  have hC := C.lo_le_hi
  by_cases h : max A.lo C.lo ≤ min A.hi C.hi
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [max_le_iff, le_min_iff] at h
    constructor
    · intro h0; omega
    · rintro (heq | heq) <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    rcases le_total A.lo C.lo with h1 | h1 <;> rcases le_total A.hi C.hi with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2] at h ⊢
      constructor <;> intro h' <;> omega
    · rw [max_eq_right h1, min_eq_right h2] at h ⊢
      omega
    · rw [max_eq_left h1, min_eq_left h2] at h ⊢
      omega
    · rw [max_eq_left h1, min_eq_right h2] at h ⊢
      constructor <;> intro h' <;> omega

/-- A connected subgraph `B` is compatible with `(A, C)` (`d(A, C) = 2`) when `B` lies strictly
between the outer endpoints of `A` and `C` and contains the unique vertex separating `A` from `C`
(Notation 3.5 / Section 1.1). -/
def ConnSubgraph.Compatible {n : ℕ} (A B C : ConnSubgraph n) : Prop :=
  (C.lo = A.hi + 2 ∧ A.lo < B.lo ∧ B.lo ≤ A.hi + 1 ∧ A.hi + 1 ≤ B.hi ∧ B.hi < C.hi) ∨
  (A.lo = C.hi + 2 ∧ C.lo < B.lo ∧ B.lo ≤ C.hi + 1 ∧ C.hi + 1 ≤ B.hi ∧ B.hi < A.hi)

theorem ConnSubgraph.compatible_def {n : ℕ} (A B C : ConnSubgraph n) :
    ConnSubgraph.Compatible A B C ↔
      (C.lo = A.hi + 2 ∧ A.lo < B.lo ∧ B.lo ≤ A.hi + 1 ∧ A.hi + 1 ≤ B.hi ∧ B.hi < C.hi) ∨
      (A.lo = C.hi + 2 ∧ C.lo < B.lo ∧ B.lo ≤ C.hi + 1 ∧ C.hi + 1 ≤ B.hi ∧ B.hi < A.hi) :=
  Iff.rfl

theorem ConnSubgraph.compatible_symm {n : ℕ} {A B C : ConnSubgraph n}
    (h : ConnSubgraph.Compatible A B C) : ConnSubgraph.Compatible C B A := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- The connected subgraph hull `[min A.lo B.lo, max A.hi B.hi]` of `A` and `B`, which equals
the graph union `A ∪ B` whenever `A` and `B` overlap or are adjacent. -/
def ConnSubgraph.span {n : ℕ} (A B : ConnSubgraph n) : ConnSubgraph n where
  lo := min A.lo B.lo
  hi := max A.hi B.hi
  one_le_lo := le_min A.one_le_lo B.one_le_lo
  lo_le_hi := (min_le_left _ _).trans (A.lo_le_hi.trans (le_max_left _ _))
  hi_le_n := max_le A.hi_le_n B.hi_le_n

@[simp]
theorem ConnSubgraph.span_lo {n : ℕ} (A B : ConnSubgraph n) :
    (A.span B).lo = min A.lo B.lo := (rfl)

@[simp]
theorem ConnSubgraph.span_hi {n : ℕ} (A B : ConnSubgraph n) :
    (A.span B).hi = max A.hi B.hi := (rfl)

theorem ConnSubgraph.span_comm {n : ℕ} (A B : ConnSubgraph n) :
    A.span B = B.span A := by
  ext <;> simp [min_comm, max_comm]

theorem ConnSubgraph.span_vertices_eq_union {n : ℕ} {A B : ConnSubgraph n}
    (h : max A.lo B.lo ≤ min A.hi B.hi + 1) :
    (A.span B).vertices = A.vertices ∪ B.vertices := by
  ext x
  simp only [ConnSubgraph.vertices_def, ConnSubgraph.span_lo, ConnSubgraph.span_hi,
    Finset.mem_union, Finset.mem_Icc]
  have hA := A.lo_le_hi
  have hB := B.lo_le_hi
  omega

/-- The squared longest element `ℓ_A^2 ∈ pureSubgroup (n + 1)` associated to a connected
subgraph `A : ConnSubgraph n`. -/
def ConnSubgraph.fullTwist {n : ℕ} (A : ConnSubgraph n) : BraidGroup (n + 1) :=
  subFullTwist n A.lo A.hi

theorem ConnSubgraph.fullTwist_def {n : ℕ} (A : ConnSubgraph n) :
    A.fullTwist = subFullTwist n A.lo A.hi :=
  (rfl)

theorem ConnSubgraph.fullTwist_mem_pureSubgroup {n : ℕ} (A : ConnSubgraph n) :
    A.fullTwist ∈ pureSubgroup (n + 1) :=
  subFullTwist_mem_pureSubgroup n A.lo A.hi

end

end ConnectedSubgraphs

end Papers.arxiv_2208_02120
