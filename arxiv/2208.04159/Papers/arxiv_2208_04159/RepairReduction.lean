module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v2), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.Construction

/-!
# Repair Reduction Systems for $(n, k)$-MSR Array Codes

This module formalizes the single-node repair reduction equations of `arXiv:2208.04159v2`,
reducing the parity-check equations of a failed node in group `0` (`\eqref{eq:repair0}`,
`\eqref{eq:repair1}`, `\eqref{eq:repair2}`) to a unified hybrid parity-check system
`Papers.arxiv_2208_04159.hybridCode` of subpacketization `2 ^ w` combining `3 * w` tail MSR
nodes with `4` scalar-diagonal nodes, together with the concrete `(9, 5)` repair systems
`\eqref{eq:pceq0}` and `\eqref{eq:pceq8}`.

## Main declarations

* **Tail parameter slice and LSB block reduction**:
  `Papers.arxiv_2208_04159.tailLam`,
  `Papers.arxiv_2208_04159.tailLam_injective`,
  `Papers.arxiv_2208_04159.msrGamma_tailLam`,
  `Papers.arxiv_2208_04159.msrLsbSplitEquiv_symm_false`,
  `Papers.arxiv_2208_04159.msrLsbSplitEquiv_symm_true`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_three_mul_add_three`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_zero_lsb`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_one_lsb`,
  `Papers.arxiv_2208_04159.msrBlockVec_succ_two_lsb`.
* **Hybrid repair parameters and helper projections (`\eqref{eq:repair0}`, `\eqref{eq:repair1}`,
  `\eqref{eq:repair2}`)**:
  `Papers.arxiv_2208_04159.repairZeroMu`,
  `Papers.arxiv_2208_04159.repairZeroCoeff`,
  `Papers.arxiv_2208_04159.repairOneMu`,
  `Papers.arxiv_2208_04159.repairOneCoeff`,
  `Papers.arxiv_2208_04159.repairTwoMu`,
  `Papers.arxiv_2208_04159.repairTwoCoeff`,
  `Papers.arxiv_2208_04159.helperEvenProj`,
  `Papers.arxiv_2208_04159.helperOddProj`,
  `Papers.arxiv_2208_04159.helperSumProj`.
* **Repair reduction maps, hybrid membership, and node recovery**:
  `Papers.arxiv_2208_04159.repairZeroMap`,
  `Papers.arxiv_2208_04159.repairZeroHelperNode`,
  `Papers.arxiv_2208_04159.mem_hybridCode_repairZeroMap`,
  `Papers.arxiv_2208_04159.recoverZeroFromHybrid`,
  `Papers.arxiv_2208_04159.repairOneMap`,
  `Papers.arxiv_2208_04159.repairOneHelperNode`,
  `Papers.arxiv_2208_04159.mem_hybridCode_repairOneMap`,
  `Papers.arxiv_2208_04159.recoverOneFromHybrid`,
  `Papers.arxiv_2208_04159.repairTwoMap`,
  `Papers.arxiv_2208_04159.repairTwoHelperNode`,
  `Papers.arxiv_2208_04159.mem_hybridCode_repairTwoMap`,
  `Papers.arxiv_2208_04159.recoverTwoFromHybrid`.
* **Concrete `(9, 5)` repair systems (`\eqref{eq:pceq0}`, `\eqref{eq:pceq8}`)**:
  `Papers.arxiv_2208_04159.mem_hybridCode_repairZeroMap_example`,
  `Papers.arxiv_2208_04159.headLam`,
  `Papers.arxiv_2208_04159.repairEightMu`,
  `Papers.arxiv_2208_04159.repairEightCoeff`,
  `Papers.arxiv_2208_04159.repairEightMap`,
  `Papers.arxiv_2208_04159.repairEightHelperNode`,
  `Papers.arxiv_2208_04159.mem_hybridCode_repairEightMap`,
  `Papers.arxiv_2208_04159.recoverEightFromHybrid`.

## Source correspondence

* `main.tex` (`arXiv:2208.04159v2`):
  - `Section \ref{example}` (`\eqref{eq:pceq0}`):
    `Papers.arxiv_2208_04159.mem_hybridCode_repairZeroMap_example`.
  - `Section \ref{example}` (`\eqref{eq:pceq8}`):
    `Papers.arxiv_2208_04159.headLam`,
    `Papers.arxiv_2208_04159.repairEightMu`,
    `Papers.arxiv_2208_04159.repairEightCoeff`,
    `Papers.arxiv_2208_04159.repairEightMap`,
    `Papers.arxiv_2208_04159.mem_hybridCode_repairEightMap`,
    `Papers.arxiv_2208_04159.recoverEightFromHybrid`.
  - `Section \ref{repair}` (`\eqref{eq:repair0}`):
    `Papers.arxiv_2208_04159.tailLam`,
    `Papers.arxiv_2208_04159.repairZeroMu`,
    `Papers.arxiv_2208_04159.repairZeroCoeff`,
    `Papers.arxiv_2208_04159.repairZeroMap`,
    `Papers.arxiv_2208_04159.mem_hybridCode_repairZeroMap`,
    `Papers.arxiv_2208_04159.recoverZeroFromHybrid`.
  - `Section \ref{repair}` (`\eqref{eq:repair1}`):
    `Papers.arxiv_2208_04159.repairOneMu`,
    `Papers.arxiv_2208_04159.repairOneCoeff`,
    `Papers.arxiv_2208_04159.repairOneMap`,
    `Papers.arxiv_2208_04159.mem_hybridCode_repairOneMap`,
    `Papers.arxiv_2208_04159.recoverOneFromHybrid`.
  - `Section \ref{repair}` (`\eqref{eq:repair2}`):
    `Papers.arxiv_2208_04159.repairTwoMu`,
    `Papers.arxiv_2208_04159.repairTwoCoeff`,
    `Papers.arxiv_2208_04159.repairTwoMap`,
    `Papers.arxiv_2208_04159.mem_hybridCode_repairTwoMap`,
    `Papers.arxiv_2208_04159.recoverTwoFromHybrid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

/-! ### Tail parameter slice and LSB block reduction -/

section LsbBlockReduction

/-- Tail slice of parameters `lam : Fin (6 * (w + 1)) → F` dropping the first group. -/
def tailLam {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) : Fin (6 * w) → F :=
  fun j ↦ lam ⟨6 + j.1, by omega⟩

/-- Unfolding identity for `tailLam`. -/
theorem tailLam_def {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) :
    tailLam lam = fun j ↦ lam ⟨6 + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem tailLam_apply {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (j : Fin (6 * w)) :
    tailLam lam j = lam ⟨6 + j.1, by omega⟩ := rfl

/-- Taking the tail parameter slice preserves injectivity of `lam`. -/
theorem tailLam_injective {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) : Function.Injective (tailLam lam) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val (hlam h); dsimp at this; omega)

/-- Auxiliary parameters `msrGamma` of `tailLam lam` match those of `lam` shifted by one group. -/
theorem msrGamma_tailLam {F : Type*} [Field F] {w : ℕ} (lam : Fin (6 * (w + 1)) → F)
    (i : Fin w) (b : Bool) :
    msrGamma (tailLam lam) i b = msrGamma lam i.succ b := by
  rw [msrGamma_def, msrGamma_def]
  simp only [tailLam_apply, Fin.val_succ]
  have h1 : ∀ c : ℕ, 6 + (6 * i.1 + c) = 6 * (i.1 + 1) + c := fun _ ↦ by omega
  have h0 : (⟨6 + 6 * i.1, by omega⟩ : Fin (6 * (w + 1))) = ⟨6 * (i.1 + 1), by omega⟩ :=
    Fin.ext (by simp; omega)
  have hb : (⟨6 + (6 * i.1 + 1 + b.toNat), by cases b <;> simp <;> omega⟩ :
      Fin (6 * (w + 1))) =
      ⟨6 * (i.1 + 1) + 1 + b.toNat, by cases b <;> simp <;> omega⟩ :=
    Fin.ext (by simp; omega)
  simp_rw [h0, hb, h1]

/-- Even index value under `(msrLsbSplitEquiv w).symm`. -/
theorem msrLsbSplitEquiv_symm_false (w : ℕ) (a : Fin (2 ^ w)) :
    ((msrLsbSplitEquiv w).symm (a, false)).1 = 2 * a.1 := by simp

/-- Odd index value under `(msrLsbSplitEquiv w).symm`. -/
theorem msrLsbSplitEquiv_symm_true (w : ℕ) (a : Fin (2 ^ w)) :
    ((msrLsbSplitEquiv w).symm (a, true)).1 = 2 * a.1 + 1 := by simp

private lemma msrBitAt_lsbSplit_zero (w : ℕ) (a : Fin (2 ^ w)) (x : Bool) :
    msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (a, x)) 0 = x := by
  rw [msrLsbSplitEquiv_symm_eq, msrBitAt_msrInsertBitAt_self]

private lemma msrBitAt_lsbSplit_succ (w : ℕ) (a : Fin (2 ^ w)) (x : Bool) (j : Fin w) :
    msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (a, x)) j.succ = msrBitAt w a j := by
  rw [msrLsbSplitEquiv_symm_eq, ← Fin.succAbove_zero, msrBitAt_msrInsertBitAt_succAbove]

private lemma msrLsbSplit_partner_succ_iff {w : ℕ} (i : Fin w) (x y : Bool) (a b : Fin (2 ^ w)) :
    (∀ k ≠ i.succ, msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (a, x)) k =
        msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (b, y)) k) ↔
      x = y ∧ ∀ j ≠ i, msrBitAt w a j = msrBitAt w b j := by
  constructor
  · intro h; refine ⟨?_, fun j hj ↦ ?_⟩
    · have h0 := h 0 (Fin.succ_ne_zero i).symm
      rwa [msrBitAt_lsbSplit_zero, msrBitAt_lsbSplit_zero] at h0
    · have hs := h j.succ (fun heq ↦ hj (Fin.succ_injective _ heq))
      rwa [msrBitAt_lsbSplit_succ, msrBitAt_lsbSplit_succ] at hs
  · rintro ⟨rfl, h⟩ k hk; cases k using Fin.cases with
    | zero => rw [msrBitAt_lsbSplit_zero, msrBitAt_lsbSplit_zero]
    | succ j =>
      rw [msrBitAt_lsbSplit_succ, msrBitAt_lsbSplit_succ]
      exact h j (fun heq ↦ hk (congrArg Fin.succ heq))

private lemma msrLsbSplit_partner_zero_iff {w : ℕ} (x y : Bool) (a b : Fin (2 ^ w)) :
    (∀ k ≠ (0 : Fin (w + 1)), msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (a, x)) k =
        msrBitAt (w + 1) ((msrLsbSplitEquiv w).symm (b, y)) k) ↔ a = b := by
  constructor
  · intro h; apply msrBitAt_ext; intro j
    have hs := h j.succ (Fin.succ_ne_zero j)
    rwa [msrBitAt_lsbSplit_succ, msrBitAt_lsbSplit_succ] at hs
  · rintro rfl k hk; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.succAbove_zero, msrBitAt_lsbSplit_succ, msrBitAt_lsbSplit_succ]

/-- Block-vector LSB reduction on tail nodes `3 + p`: in the `msrLsbSplitEquiv w` basis,
`msrBlockVec (w + 1) r lam ⟨3 + p.1, _⟩` is block-diagonal in the LSB `x, y : Bool` with
diagonal blocks `msrBlockVec w r (tailLam lam) p`. -/
theorem msrBlockVec_succ_three_mul_add_three {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * (w + 1)) → F) (p : Fin (3 * w)) (x y : Bool) (a b : Fin (2 ^ w)) :
    msrBlockVec (w + 1) r lam ⟨3 + p.1, by omega⟩ ((msrLsbSplitEquiv w).symm (a, x))
        ((msrLsbSplitEquiv w).symm (b, y)) =
      if x = y then msrBlockVec w r (tailLam lam) p a b else 0 := by
  obtain ⟨i, m, hm, rfl⟩ : ∃ (i : Fin w) (m : ℕ) (hm : m < 3),
      p = ⟨3 * i.1 + m, by have := i.2; omega⟩ :=
    ⟨⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩, p.1 % 3, Nat.mod_lt _ (by decide),
      Fin.ext (by dsimp; omega)⟩
  have h3p : (⟨3 + (3 * i.1 + m), by omega⟩ : Fin (3 * (w + 1))) =
      ⟨3 * i.succ.1 + m, by have := i.2; omega⟩ := Fin.ext (by simp; omega)
  have heq : ((msrLsbSplitEquiv w).symm (a, x) = (msrLsbSplitEquiv w).symm (b, y)) ↔
      (a = b ∧ x = y) := by
    rw [(msrLsbSplitEquiv w).symm.injective.eq_iff, Prod.ext_iff]
  have ha := msrBitAt_lsbSplit_succ w a x i
  have hb := msrBitAt_lsbSplit_succ w b y i
  have hother := msrLsbSplit_partner_succ_iff i x y a b
  have hshift : ∀ c : ℕ, 6 + 6 * i.1 + c = 6 + (6 * i.1 + c) := fun _ ↦ by omega
  have hshift0 : 6 * (i.1 + 1) = 6 + 6 * i.1 := by omega
  rw [h3p]; rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [add_zero]; rw [msrBlockVec_three_mul, msrBlockVec_three_mul]
    simp_rw [heq, ha, hb, hother]; by_cases hxy : x = y
    · subst hxy; simp [tailLam_apply, hshift0, hshift]
    · simp [hxy]
  · rw [msrBlockVec_three_mul_add_one, msrBlockVec_three_mul_add_one]
    simp_rw [heq, ha, hb, hother]; by_cases hxy : x = y
    · subst hxy; simp [tailLam_apply, hshift0, add_assoc]
    · simp [hxy]
  · rw [msrBlockVec_three_mul_add_two, msrBlockVec_three_mul_add_two]
    simp_rw [heq, ha]; by_cases hxy : x = y
    · subst hxy; simp [tailLam_apply, hshift0, add_assoc]
    · simp [hxy]

/-- Explicit LSB evaluation of `msrBlockVec (w + 1) r lam` at node `0`. -/
theorem msrBlockVec_succ_zero_lsb {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * (w + 1)) → F) (x y : Bool) (a b : Fin (2 ^ w)) :
    msrBlockVec (w + 1) r lam 0 ((msrLsbSplitEquiv w).symm (a, x))
        ((msrLsbSplitEquiv w).symm (b, y)) =
      if a = b then match x, y with
        | false, false => vandermondeCol r (lam 0)
        | false, true => vandermondeCol r (lam 0) - vandermondeCol r (lam 1)
        | true, false => 0
        | true, true => vandermondeCol r (lam 1)
      else 0 := by
  have h0 : (0 : Fin (3 * (w + 1))) = ⟨3 * (0 : Fin (w + 1)).1, by omega⟩ := Fin.ext rfl
  have heq : ((msrLsbSplitEquiv w).symm (a, x) = (msrLsbSplitEquiv w).symm (b, y)) ↔
      (a = b ∧ x = y) := by
    rw [(msrLsbSplitEquiv w).symm.injective.eq_iff, Prod.ext_iff]
  rw [h0, msrBlockVec_three_mul]
  simp_rw [heq, msrBitAt_lsbSplit_zero, msrLsbSplit_partner_zero_iff]
  cases x <;> cases y <;> by_cases hab : a = b <;> simp [hab]

/-- Explicit LSB evaluation of `msrBlockVec (w + 1) r lam` at node `1`. -/
theorem msrBlockVec_succ_one_lsb {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * (w + 1)) → F) (x y : Bool) (a b : Fin (2 ^ w)) :
    msrBlockVec (w + 1) r lam 1 ((msrLsbSplitEquiv w).symm (a, x))
        ((msrLsbSplitEquiv w).symm (b, y)) =
      if a = b then match x, y with
        | false, false => vandermondeCol r (lam 2)
        | false, true => 0
        | true, false => vandermondeCol r (lam 3) - vandermondeCol r (lam 2)
        | true, true => vandermondeCol r (lam 3)
      else 0 := by
  have h1 : (1 : Fin (3 * (w + 1))) = ⟨3 * (0 : Fin (w + 1)).1 + 1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))])
  have heq : ((msrLsbSplitEquiv w).symm (a, x) = (msrLsbSplitEquiv w).symm (b, y)) ↔
      (a = b ∧ x = y) := by
    rw [(msrLsbSplitEquiv w).symm.injective.eq_iff, Prod.ext_iff]
  have hf2 : (⟨2, by omega⟩ : Fin (6 * (w + 1))) = 2 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 6 * (w + 1))])
  have hf3 : (⟨3, by omega⟩ : Fin (6 * (w + 1))) = 3 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < 6 * (w + 1))])
  rw [h1, msrBlockVec_three_mul_add_one]
  simp_rw [heq, msrBitAt_lsbSplit_zero, msrLsbSplit_partner_zero_iff]
  cases x <;> cases y <;> by_cases hab : a = b <;> simp [hab, hf2, hf3]

/-- Explicit LSB evaluation of `msrBlockVec (w + 1) r lam` at node `2`. -/
theorem msrBlockVec_succ_two_lsb {F : Type*} [CommRing F] (w r : ℕ)
    (lam : Fin (6 * (w + 1)) → F) (x y : Bool) (a b : Fin (2 ^ w)) :
    msrBlockVec (w + 1) r lam 2 ((msrLsbSplitEquiv w).symm (a, x))
        ((msrLsbSplitEquiv w).symm (b, y)) =
      if a = b ∧ x = y then vandermondeCol r (if x then lam 5 else lam 4) else 0 := by
  have h2 : (2 : Fin (3 * (w + 1))) = ⟨3 * (0 : Fin (w + 1)).1 + 2, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))])
  have heq : ((msrLsbSplitEquiv w).symm (a, x) = (msrLsbSplitEquiv w).symm (b, y)) ↔
      (a = b ∧ x = y) := by
    rw [(msrLsbSplitEquiv w).symm.injective.eq_iff, Prod.ext_iff]
  have hf4 : (⟨4, by omega⟩ : Fin (6 * (w + 1))) = 4 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 4 < 6 * (w + 1))])
  have hf5 : (⟨5, by omega⟩ : Fin (6 * (w + 1))) = 5 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 5 < 6 * (w + 1))])
  rw [h2, msrBlockVec_three_mul_add_two]
  simp_rw [heq, msrBitAt_lsbSplit_zero]
  cases x <;> cases y <;> by_cases hab : a = b <;> simp [hab, hf4, hf5]

end LsbBlockReduction

/-! ### Repair reduction parameters and helper projections -/

section RepairParamsAndHelpers

private lemma fin4_idx_lam_injective {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) {f : Fin 4 → F} {idx : Fin 4 → Fin 6}
    (hidx : Function.Injective idx) (hf : ∀ t, f t = lam ⟨(idx t).1, by omega⟩) :
    Function.Injective f := fun t₁ t₂ h ↦ by
  rw [hf t₁, hf t₂] at h
  exact hidx (Fin.ext (by have := congrArg Fin.val (hlam h); dsimp at this; exact this))

private lemma fin4_idx_lam_disjoint_tail {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) {f : Fin 4 → F} {idx : Fin 4 → Fin 6}
    (hf : ∀ t, f t = lam ⟨(idx t).1, by omega⟩) :
    Disjoint (Set.range f) (Set.range (tailLam lam)) := by
  rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨j, hj⟩
  rw [hf t, tailLam_apply] at hj
  have hv := congrArg Fin.val (hlam hj.symm); have ht := (idx t).2; dsimp at hv; omega

/-- Hybrid diagonal evaluation points `![lam 0, lam 1, lam 2, lam 4]` for repairing node `0`. -/
def repairZeroMu {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) : Fin 4 → F :=
  ![lam 0, lam 1, lam 2, lam 4]

/-- Unfolding identity for `repairZeroMu`. -/
theorem repairZeroMu_def {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) :
    repairZeroMu lam = ![lam 0, lam 1, lam 2, lam 4] := rfl

@[simp, grind =]
theorem repairZeroMu_apply {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairZeroMu lam t = ![lam 0, lam 1, lam 2, lam 4] t := rfl

private lemma repairZeroMu_eq_idx {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairZeroMu lam t = lam ⟨((![0, 1, 2, 4] : Fin 4 → Fin 6) t).1, by omega⟩ := by
  fin_cases t <;>
    exact congrArg lam (Fin.ext (by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; rfl))

/-- Injectivity of `repairZeroMu lam` when `lam` is injective. -/
theorem repairZeroMu_injective {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) : Function.Injective (repairZeroMu lam) :=
  fin4_idx_lam_injective hlam (by decide) (repairZeroMu_eq_idx lam)

/-- `Set.range (repairZeroMu lam)` is disjoint from `Set.range (tailLam lam)` when `lam` is
injective. -/
theorem disjoint_range_repairZeroMu_tailLam {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) :
    Disjoint (Set.range (repairZeroMu lam)) (Set.range (tailLam lam)) :=
  fin4_idx_lam_disjoint_tail hlam (repairZeroMu_eq_idx lam)

/-- Scalar multipliers `![1, -1, 1, 1]` for repairing node `0`. -/
def repairZeroCoeff {F : Type*} [Ring F] : Fin 4 → F := ![1, -1, 1, 1]

/-- Unfolding identity for `repairZeroCoeff`. -/
theorem repairZeroCoeff_def {F : Type*} [Ring F] :
    (repairZeroCoeff : Fin 4 → F) = ![1, -1, 1, 1] := rfl

@[simp, grind =]
theorem repairZeroCoeff_apply {F : Type*} [Ring F] (t : Fin 4) :
    (repairZeroCoeff : Fin 4 → F) t = (![1, -1, 1, 1] : Fin 4 → F) t := rfl

/-- All entries of `repairZeroCoeff` are nonzero in any nontrivial ring. -/
theorem repairZeroCoeff_ne_zero {F : Type*} [Ring F] [Nontrivial F] (t : Fin 4) :
    (repairZeroCoeff : Fin 4 → F) t ≠ 0 := by fin_cases t <;> simp

/-- Hybrid diagonal evaluation points `![lam 1, lam 2, lam 3, lam 5]` for repairing node `1`. -/
def repairOneMu {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) : Fin 4 → F :=
  ![lam 1, lam 2, lam 3, lam 5]

/-- Unfolding identity for `repairOneMu`. -/
theorem repairOneMu_def {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) :
    repairOneMu lam = ![lam 1, lam 2, lam 3, lam 5] := rfl

@[simp, grind =]
theorem repairOneMu_apply {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairOneMu lam t = ![lam 1, lam 2, lam 3, lam 5] t := rfl

private lemma repairOneMu_eq_idx {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairOneMu lam t = lam ⟨((![1, 2, 3, 5] : Fin 4 → Fin 6) t).1, by omega⟩ := by
  fin_cases t <;>
    exact congrArg lam (Fin.ext (by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; rfl))

/-- Injectivity of `repairOneMu lam` when `lam` is injective. -/
theorem repairOneMu_injective {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) : Function.Injective (repairOneMu lam) :=
  fin4_idx_lam_injective hlam (by decide) (repairOneMu_eq_idx lam)

/-- `Set.range (repairOneMu lam)` is disjoint from `Set.range (tailLam lam)` when `lam` is
injective. -/
theorem disjoint_range_repairOneMu_tailLam {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) :
    Disjoint (Set.range (repairOneMu lam)) (Set.range (tailLam lam)) :=
  fin4_idx_lam_disjoint_tail hlam (repairOneMu_eq_idx lam)

/-- Scalar multipliers `![1, -1, 1, 1]` for repairing node `1`. -/
def repairOneCoeff {F : Type*} [Ring F] : Fin 4 → F := ![1, -1, 1, 1]

/-- Unfolding identity for `repairOneCoeff`. -/
theorem repairOneCoeff_def {F : Type*} [Ring F] :
    (repairOneCoeff : Fin 4 → F) = ![1, -1, 1, 1] := rfl

@[simp, grind =]
theorem repairOneCoeff_apply {F : Type*} [Ring F] (t : Fin 4) :
    (repairOneCoeff : Fin 4 → F) t = (![1, -1, 1, 1] : Fin 4 → F) t := rfl

/-- All entries of `repairOneCoeff` are nonzero in any nontrivial ring. -/
theorem repairOneCoeff_ne_zero {F : Type*} [Ring F] [Nontrivial F] (t : Fin 4) :
    (repairOneCoeff : Fin 4 → F) t ≠ 0 := by fin_cases t <;> simp

/-- Hybrid diagonal evaluation points `![lam 0, lam 3, lam 4, lam 5]` for repairing node `2`. -/
def repairTwoMu {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) : Fin 4 → F :=
  ![lam 0, lam 3, lam 4, lam 5]

/-- Unfolding identity for `repairTwoMu`. -/
theorem repairTwoMu_def {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) :
    repairTwoMu lam = ![lam 0, lam 3, lam 4, lam 5] := rfl

@[simp, grind =]
theorem repairTwoMu_apply {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairTwoMu lam t = ![lam 0, lam 3, lam 4, lam 5] t := rfl

private lemma repairTwoMu_eq_idx {F : Type*} {w : ℕ} (lam : Fin (6 * (w + 1)) → F) (t : Fin 4) :
    repairTwoMu lam t = lam ⟨((![0, 3, 4, 5] : Fin 4 → Fin 6) t).1, by omega⟩ := by
  fin_cases t <;>
    exact congrArg lam (Fin.ext (by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; rfl))

/-- Injectivity of `repairTwoMu lam` when `lam` is injective. -/
theorem repairTwoMu_injective {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) : Function.Injective (repairTwoMu lam) :=
  fin4_idx_lam_injective hlam (by decide) (repairTwoMu_eq_idx lam)

/-- `Set.range (repairTwoMu lam)` is disjoint from `Set.range (tailLam lam)` when `lam` is
injective. -/
theorem disjoint_range_repairTwoMu_tailLam {F : Type*} {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam) :
    Disjoint (Set.range (repairTwoMu lam)) (Set.range (tailLam lam)) :=
  fin4_idx_lam_disjoint_tail hlam (repairTwoMu_eq_idx lam)

/-- Scalar multipliers `![1, 1, 1, 1]` for repairing node `2`. -/
def repairTwoCoeff {F : Type*} [Semiring F] : Fin 4 → F := ![1, 1, 1, 1]

/-- Unfolding identity for `repairTwoCoeff`. -/
theorem repairTwoCoeff_def {F : Type*} [Semiring F] :
    (repairTwoCoeff : Fin 4 → F) = ![1, 1, 1, 1] := rfl

@[simp, grind =]
theorem repairTwoCoeff_apply {F : Type*} [Semiring F] (t : Fin 4) :
    (repairTwoCoeff : Fin 4 → F) t = (![1, 1, 1, 1] : Fin 4 → F) t := rfl

/-- All entries of `repairTwoCoeff` are nonzero in any nontrivial semiring. -/
theorem repairTwoCoeff_ne_zero {F : Type*} [Semiring F] [Nontrivial F] (t : Fin 4) :
    (repairTwoCoeff : Fin 4 → F) t ≠ 0 := by fin_cases t <;> simp

/-- Linear helper projection extracting even-indexed coordinates `a ↦ v (2a)`. -/
def helperEvenProj {F : Type*} [Semiring F] (w : ℕ) :
    (Fin (2 ^ (w + 1)) → F) →ₗ[F] (Fin (2 ^ w) → F) where
  toFun v a := v ((msrLsbSplitEquiv w).symm (a, false))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `helperEvenProj`. -/
theorem helperEvenProj_def {F : Type*} [Semiring F] (w : ℕ) :
    helperEvenProj (F := F) w =
      { toFun := fun v a ↦ v ((msrLsbSplitEquiv w).symm (a, false))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem helperEvenProj_apply {F : Type*} [Semiring F] (w : ℕ) (v : Fin (2 ^ (w + 1)) → F)
    (a : Fin (2 ^ w)) :
    helperEvenProj w v a = v ((msrLsbSplitEquiv w).symm (a, false)) := rfl

/-- Linear helper projection extracting odd-indexed coordinates `a ↦ v (2a + 1)`. -/
def helperOddProj {F : Type*} [Semiring F] (w : ℕ) :
    (Fin (2 ^ (w + 1)) → F) →ₗ[F] (Fin (2 ^ w) → F) where
  toFun v a := v ((msrLsbSplitEquiv w).symm (a, true))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `helperOddProj`. -/
theorem helperOddProj_def {F : Type*} [Semiring F] (w : ℕ) :
    helperOddProj (F := F) w =
      { toFun := fun v a ↦ v ((msrLsbSplitEquiv w).symm (a, true))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem helperOddProj_apply {F : Type*} [Semiring F] (w : ℕ) (v : Fin (2 ^ (w + 1)) → F)
    (a : Fin (2 ^ w)) :
    helperOddProj w v a = v ((msrLsbSplitEquiv w).symm (a, true)) := rfl

/-- Linear helper projection summing even/odd pairs `a ↦ v (2a) + v (2a + 1)`. -/
def helperSumProj {F : Type*} [Semiring F] (w : ℕ) :
    (Fin (2 ^ (w + 1)) → F) →ₗ[F] (Fin (2 ^ w) → F) where
  toFun v a :=
    v ((msrLsbSplitEquiv w).symm (a, false)) + v ((msrLsbSplitEquiv w).symm (a, true))
  map_add' _ _ := by ext a; simp [add_add_add_comm]
  map_smul' _ _ := by ext a; simp [mul_add]

/-- Unfolding identity for `helperSumProj`. -/
theorem helperSumProj_def {F : Type*} [Semiring F] (w : ℕ) :
    helperSumProj (F := F) w =
      { toFun := fun v a ↦
          v ((msrLsbSplitEquiv w).symm (a, false)) + v ((msrLsbSplitEquiv w).symm (a, true))
        map_add' := (helperSumProj (F := F) w).map_add'
        map_smul' := (helperSumProj (F := F) w).map_smul' } := rfl

@[simp, grind =]
theorem helperSumProj_apply {F : Type*} [Semiring F] (w : ℕ) (v : Fin (2 ^ (w + 1)) → F)
    (a : Fin (2 ^ w)) :
    helperSumProj w v a =
      v ((msrLsbSplitEquiv w).symm (a, false)) + v ((msrLsbSplitEquiv w).symm (a, true)) := rfl

end RepairParamsAndHelpers

/-! ### Repair reduction maps, hybrid code membership, and node recovery -/

section RepairReductions

private lemma sum_fin_three_mul_succ {M : Type*} [AddCommMonoid M] (w : ℕ)
    (f : Fin (3 * (w + 1)) → M) :
    (∑ p : Fin (3 * (w + 1)), f p) =
      f 0 + f 1 + f 2 + ∑ q : Fin (3 * w), f ⟨3 + q.1, by omega⟩ := by
  let e : Fin (3 + 3 * w) ≃ Fin (3 * (w + 1)) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add, Fin.sum_univ_three]
  have h0 : e (Fin.castAdd (3 * w) 0) = 0 := Fin.ext rfl
  have h1 : e (Fin.castAdd (3 * w) 1) = 1 :=
    Fin.ext (by dsimp [e]; simp [Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))])
  have h2 : e (Fin.castAdd (3 * w) 2) = 2 :=
    Fin.ext (by dsimp [e]; simp [Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))])
  have hq : ∀ q : Fin (3 * w), e (Fin.natAdd 3 q) = ⟨3 + q.1, by omega⟩ := fun _ ↦ Fin.ext rfl
  simp_rw [h0, h1, h2, hq]

private lemma sum_lsbSplit {M : Type*} [AddCommMonoid M] (w : ℕ)
    (g : Fin (2 ^ (w + 1)) → M) :
    (∑ b' : Fin (2 ^ (w + 1)), g b') =
      (∑ b : Fin (2 ^ w), g ((msrLsbSplitEquiv w).symm (b, false))) +
        (∑ b : Fin (2 ^ w), g ((msrLsbSplitEquiv w).symm (b, true))) := by
  rw [← (msrLsbSplitEquiv w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, add_comm]

private lemma msrCode_succ_lsb_row {F : Type*} [Field F] {w r : ℕ}
    {lam : Fin (6 * (w + 1)) → F} {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (hc : c ∈ msrCode (w + 1) r lam) (a : Fin (2 ^ w)) (x : Bool) :
    (∑ q : Fin (3 * w), ∑ b : Fin (2 ^ w),
        c ⟨3 + q.1, by omega⟩ ((msrLsbSplitEquiv w).symm (b, x)) •
          msrBlockVec w r (tailLam lam) q a b) +
      (∑ b : Fin (2 ^ w),
        c 0 ((msrLsbSplitEquiv w).symm (b, false)) •
          msrBlockVec (w + 1) r lam 0 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, false))) +
      (∑ b : Fin (2 ^ w),
        c 0 ((msrLsbSplitEquiv w).symm (b, true)) •
          msrBlockVec (w + 1) r lam 0 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, true))) +
      (∑ b : Fin (2 ^ w),
        c 1 ((msrLsbSplitEquiv w).symm (b, false)) •
          msrBlockVec (w + 1) r lam 1 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, false))) +
      (∑ b : Fin (2 ^ w),
        c 1 ((msrLsbSplitEquiv w).symm (b, true)) •
          msrBlockVec (w + 1) r lam 1 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, true))) +
      (∑ b : Fin (2 ^ w),
        c 2 ((msrLsbSplitEquiv w).symm (b, false)) •
          msrBlockVec (w + 1) r lam 2 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, false))) +
      (∑ b : Fin (2 ^ w),
        c 2 ((msrLsbSplitEquiv w).symm (b, true)) •
          msrBlockVec (w + 1) r lam 2 ((msrLsbSplitEquiv w).symm (a, x))
            ((msrLsbSplitEquiv w).symm (b, true))) = 0 := by
  have hrow := (mem_msrCode_iff.mp hc) ((msrLsbSplitEquiv w).symm (a, x))
  rw [sum_fin_three_mul_succ] at hrow; simp_rw [sum_lsbSplit] at hrow
  have htail :
      (∑ q : Fin (3 * w),
        ((∑ b : Fin (2 ^ w),
            c ⟨3 + q.1, by omega⟩ ((msrLsbSplitEquiv w).symm (b, false)) •
              msrBlockVec (w + 1) r lam ⟨3 + q.1, by omega⟩
                ((msrLsbSplitEquiv w).symm (a, x)) ((msrLsbSplitEquiv w).symm (b, false))) +
          ∑ b : Fin (2 ^ w),
            c ⟨3 + q.1, by omega⟩ ((msrLsbSplitEquiv w).symm (b, true)) •
              msrBlockVec (w + 1) r lam ⟨3 + q.1, by omega⟩
                ((msrLsbSplitEquiv w).symm (a, x)) ((msrLsbSplitEquiv w).symm (b, true)))) =
      ∑ q : Fin (3 * w), ∑ b : Fin (2 ^ w),
        c ⟨3 + q.1, by omega⟩ ((msrLsbSplitEquiv w).symm (b, x)) •
          msrBlockVec w r (tailLam lam) q a b := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [msrBlockVec_succ_three_mul_add_three]; cases x <;> simp
  rw [htail] at hrow; rw [← hrow]; abel

private lemma sum_eq_single_ite {M : Type*} [AddCommMonoid M] (w : ℕ) (a : Fin (2 ^ w))
    (f : Fin (2 ^ w) → M) :
    (∑ b : Fin (2 ^ w), if a = b then f b else 0) = f a := by
  rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [eq_comm]

private lemma lsb_ext_eq {F : Type*} {w : ℕ} {u v : Fin (2 ^ (w + 1)) → F}
    (he : ∀ a : Fin (2 ^ w),
      u ((msrLsbSplitEquiv w).symm (a, false)) = v ((msrLsbSplitEquiv w).symm (a, false)))
    (ho : ∀ a : Fin (2 ^ w),
      u ((msrLsbSplitEquiv w).symm (a, true)) = v ((msrLsbSplitEquiv w).symm (a, true))) :
    u = v := by
  ext x; rw [← (msrLsbSplitEquiv w).symm_apply_apply x]
  cases hb : (msrLsbSplitEquiv w x).2
  · have hp : msrLsbSplitEquiv w x = ((msrLsbSplitEquiv w x).1, false) := Prod.ext rfl hb
    rw [hp]; exact he _
  · have hp : msrLsbSplitEquiv w x = ((msrLsbSplitEquiv w x).1, true) := Prod.ext rfl hb
    rw [hp]; exact ho _

private lemma helperNode_injOn_aux {w : ℕ} (k : Fin (3 * (w + 1)))
    (f : Fin (3 * (w + 1)) → Fin (3 * w) ⊕ Fin 4) (tag : Fin 3 → Fin 4)
    (htag : Function.Injective tag)
    (hge : ∀ q, (h : 3 ≤ q.1) → f q = Sum.inl ⟨q.1 - 3, by omega⟩)
    (hlt : ∀ q (hq : q.1 < 3), f q = Sum.inr (tag ⟨q.1, hq⟩)) :
    Set.InjOn f {q | q ≠ k} :=
  Function.Injective.injOn fun q₁ q₂ h ↦ by
    by_cases h1 : 3 ≤ q₁.1 <;> by_cases h2 : 3 ≤ q₂.1
    · rw [hge q₁ h1, hge q₂ h2] at h
      exact Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega)
    · rw [hge q₁ h1, hlt q₂ (by omega)] at h; cases h
    · rw [hlt q₁ (by omega), hge q₂ h2] at h; cases h
    · rw [hlt q₁ (by omega), hlt q₂ (by omega)] at h
      exact Fin.ext (congrArg (Fin.val (n := 3)) (htag (Sum.inr.inj h)))

/-- Linear reduction map for repairing node `0` in group `0`. -/
def repairZeroMap {F : Type*} [Semiring F] {w : ℕ} :
    (Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) →ₗ[F]
      (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) where
  toFun c q := match q with
    | Sum.inl p => helperEvenProj w (c ⟨3 + p.1, by omega⟩)
    | Sum.inr t => match t.1 with
        | 0 => helperSumProj w (c 0)
        | 1 => helperOddProj w (c 0)
        | 2 => helperEvenProj w (c 1)
        | _ => helperEvenProj w (c 2)
  map_add' _ _ := by
    ext q a; rcases q with p | t
    · simp
    · fin_cases t <;> simp [add_add_add_comm]
  map_smul' _ _ := by
    ext q a; rcases q with p | t
    · simp
    · fin_cases t <;> simp [mul_add]

/-- Unfolding identity for `repairZeroMap`. -/
theorem repairZeroMap_def {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairZeroMap c = fun q ↦ match q with
      | Sum.inl p => helperEvenProj w (c ⟨3 + p.1, by omega⟩)
      | Sum.inr t => match t.1 with
          | 0 => helperSumProj w (c 0)
          | 1 => helperOddProj w (c 0)
          | 2 => helperEvenProj w (c 1)
          | _ => helperEvenProj w (c 2) := rfl

@[simp, grind =]
theorem repairZeroMap_inl {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) (p : Fin (3 * w)) :
    repairZeroMap c (Sum.inl p) = helperEvenProj w (c ⟨3 + p.1, by omega⟩) := rfl

@[simp, grind =]
theorem repairZeroMap_inr_zero {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairZeroMap c (Sum.inr 0) = helperSumProj w (c 0) := rfl

@[simp, grind =]
theorem repairZeroMap_inr_one {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairZeroMap c (Sum.inr 1) = helperOddProj w (c 0) := rfl

@[simp, grind =]
theorem repairZeroMap_inr_two {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairZeroMap c (Sum.inr 2) = helperEvenProj w (c 1) := rfl

@[simp, grind =]
theorem repairZeroMap_inr_three {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairZeroMap c (Sum.inr 3) = helperEvenProj w (c 2) := rfl

/-- Surviving-node index map embedding `{q | q ≠ 0}` into `Fin (3 * w) ⊕ Fin 4` for node `0`. -/
def repairZeroHelperNode (w : ℕ) (q : Fin (3 * (w + 1))) : Fin (3 * w) ⊕ Fin 4 :=
  if q.1 = 1 then Sum.inr 2 else if q.1 = 2 then Sum.inr 3
  else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 0

/-- Unfolding identity for `repairZeroHelperNode`. -/
theorem repairZeroHelperNode_def (w : ℕ) (q : Fin (3 * (w + 1))) :
    repairZeroHelperNode w q = if q.1 = 1 then Sum.inr 2 else if q.1 = 2 then Sum.inr 3
      else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 0 := rfl

/-- `repairZeroHelperNode w` is injective on surviving nodes `{q | q ≠ 0}`. -/
theorem repairZeroHelperNode_injOn (w : ℕ) :
    Set.InjOn (repairZeroHelperNode w) {q | q ≠ 0} :=
  helperNode_injOn_aux 0 (repairZeroHelperNode w) ![0, 2, 3] (by decide)
    (fun q h ↦ by dsimp [repairZeroHelperNode]; split_ifs <;> first | omega | rfl)
    fun q hq ↦ by
      rcases (by omega : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2) with h | h | h <;>
        simp [repairZeroHelperNode, h]

/-- Every surviving node `q ≠ 0` agrees under `repairZeroMap c` with `helperEvenProj w (c q)`. -/
theorem repairZeroMap_repairZeroHelperNode {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F))
    {q : Fin (3 * (w + 1))} (hq : q ≠ 0) :
    repairZeroMap c (repairZeroHelperNode w q) = helperEvenProj w (c q) := by
  have hne : q.1 ≠ 0 := fun h0 ↦ hq (Fin.ext h0)
  dsimp [repairZeroHelperNode]; split_ifs with h1 h2 h3
  · have hq1 : q = 1 := Fin.ext (by simp [h1, Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))])
    rw [hq1]; simp
  · have hq2 : q = 2 := Fin.ext (by simp [h2, Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))])
    rw [hq2]; simp
  · have hqq : (⟨3 + (q.1 - 3), by omega⟩ : Fin (3 * (w + 1))) = q := Fin.ext (by dsimp; omega)
    rw [repairZeroMap_inl, hqq]
  · omega

/-- Hybrid code membership for node `0` repair: if `c ∈ msrCode (w + 1) r lam`, then
`repairZeroMap c ∈ hybridCode w r 4 (tailLam lam) (repairZeroMu lam) repairZeroCoeff`. -/
theorem mem_hybridCode_repairZeroMap {F : Type*} [Field F] {w r : ℕ}
    {lam : Fin (6 * (w + 1)) → F} {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (hc : c ∈ msrCode (w + 1) r lam) :
    repairZeroMap c ∈ hybridCode w r 4 (tailLam lam) (repairZeroMu lam) repairZeroCoeff := by
  rw [mem_hybridCode_iff]; intro a
  have hrow := msrCode_succ_lsb_row hc a false
  simp only [msrBlockVec_succ_zero_lsb, msrBlockVec_succ_one_lsb, msrBlockVec_succ_two_lsb,
    Bool.false_eq_true, and_true, and_false, ite_false,
    smul_ite, smul_zero, sum_eq_single_ite, Finset.sum_const_zero, add_zero] at hrow
  simp only [Fin.sum_univ_four, Fin.isValue, repairZeroMap_inl, helperEvenProj_apply,
    repairZeroMap_inr_zero, repairZeroMap_inr_one, repairZeroMap_inr_two, repairZeroMap_inr_three,
    repairZeroCoeff_apply, repairZeroMu_apply, helperSumProj_apply, helperOddProj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hrow]; ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Linear recovery map reconstructing `c 0` from the `Sum.inr 0` and `Sum.inr 1` components. -/
def recoverZeroFromHybrid {F : Type*} [Ring F] {w : ℕ} :
    (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) →ₗ[F] (Fin (2 ^ (w + 1)) → F) where
  toFun y x := let s := msrLsbSplitEquiv w x
    if s.2 then y (Sum.inr 1) s.1 else y (Sum.inr 0) s.1 - y (Sum.inr 1) s.1
  map_add' _ _ := by ext x; dsimp; split_ifs <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> simp [mul_sub]

/-- Unfolding identity for `recoverZeroFromHybrid`. -/
theorem recoverZeroFromHybrid_def {F : Type*} [Ring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) :
    recoverZeroFromHybrid y = fun x ↦ let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 1) s.1 else y (Sum.inr 0) s.1 - y (Sum.inr 1) s.1 := rfl

@[simp, grind =]
theorem recoverZeroFromHybrid_apply {F : Type*} [Ring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) (x : Fin (2 ^ (w + 1))) :
    recoverZeroFromHybrid y x = let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 1) s.1 else y (Sum.inr 0) s.1 - y (Sum.inr 1) s.1 := rfl

/-- Exact recovery of `c 0` from any hybrid vector matching `repairZeroMap c` on `inr 0, 1`. -/
theorem recoverZeroFromHybrid_eq_of_inr {F : Type*} [Ring F] {w : ℕ}
    {y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)}
    {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (h0 : y (Sum.inr 0) = repairZeroMap c (Sum.inr 0))
    (h1 : y (Sum.inr 1) = repairZeroMap c (Sum.inr 1)) :
    recoverZeroFromHybrid y = c 0 :=
  lsb_ext_eq (fun a ↦ by simp [h0, h1]) (fun a ↦ by simp [h1])

/-- `recoverZeroFromHybrid` is a left inverse to `repairZeroMap` at node `0`. -/
theorem recoverZeroFromHybrid_repairZeroMap {F : Type*} [Ring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    recoverZeroFromHybrid (repairZeroMap c) = c 0 :=
  recoverZeroFromHybrid_eq_of_inr rfl rfl

/-- Linear reduction map for repairing node `1` in group `0`. -/
def repairOneMap {F : Type*} [Semiring F] {w : ℕ} :
    (Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) →ₗ[F]
      (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) where
  toFun c q := match q with
    | Sum.inl p => helperOddProj w (c ⟨3 + p.1, by omega⟩)
    | Sum.inr t => match t.1 with
        | 0 => helperOddProj w (c 0)
        | 1 => helperEvenProj w (c 1)
        | 2 => helperSumProj w (c 1)
        | _ => helperOddProj w (c 2)
  map_add' _ _ := by
    ext q a; rcases q with p | t
    · simp
    · fin_cases t <;> simp [add_add_add_comm]
  map_smul' _ _ := by
    ext q a; rcases q with p | t
    · simp
    · fin_cases t <;> simp [mul_add]

/-- Unfolding identity for `repairOneMap`. -/
theorem repairOneMap_def {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairOneMap c = fun q ↦ match q with
      | Sum.inl p => helperOddProj w (c ⟨3 + p.1, by omega⟩)
      | Sum.inr t => match t.1 with
          | 0 => helperOddProj w (c 0)
          | 1 => helperEvenProj w (c 1)
          | 2 => helperSumProj w (c 1)
          | _ => helperOddProj w (c 2) := rfl

@[simp, grind =]
theorem repairOneMap_inl {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) (p : Fin (3 * w)) :
    repairOneMap c (Sum.inl p) = helperOddProj w (c ⟨3 + p.1, by omega⟩) := rfl

@[simp, grind =]
theorem repairOneMap_inr_zero {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairOneMap c (Sum.inr 0) = helperOddProj w (c 0) := rfl

@[simp, grind =]
theorem repairOneMap_inr_one {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairOneMap c (Sum.inr 1) = helperEvenProj w (c 1) := rfl

@[simp, grind =]
theorem repairOneMap_inr_two {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairOneMap c (Sum.inr 2) = helperSumProj w (c 1) := rfl

@[simp, grind =]
theorem repairOneMap_inr_three {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairOneMap c (Sum.inr 3) = helperOddProj w (c 2) := rfl

/-- Surviving-node index map embedding `{q | q ≠ 1}` into `Fin (3 * w) ⊕ Fin 4` for node `1`. -/
def repairOneHelperNode (w : ℕ) (q : Fin (3 * (w + 1))) : Fin (3 * w) ⊕ Fin 4 :=
  if q.1 = 0 then Sum.inr 0 else if q.1 = 2 then Sum.inr 3
  else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 1

/-- Unfolding identity for `repairOneHelperNode`. -/
theorem repairOneHelperNode_def (w : ℕ) (q : Fin (3 * (w + 1))) :
    repairOneHelperNode w q = if q.1 = 0 then Sum.inr 0 else if q.1 = 2 then Sum.inr 3
      else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 1 := rfl

/-- `repairOneHelperNode w` is injective on surviving nodes `{q | q ≠ 1}`. -/
theorem repairOneHelperNode_injOn (w : ℕ) :
    Set.InjOn (repairOneHelperNode w) {q | q ≠ 1} :=
  helperNode_injOn_aux 1 (repairOneHelperNode w) ![0, 1, 3] (by decide)
    (fun q h ↦ by dsimp [repairOneHelperNode]; split_ifs <;> first | omega | rfl)
    fun q hq ↦ by
      rcases (by omega : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2) with h | h | h <;>
        simp [repairOneHelperNode, h]

/-- Every surviving node `q ≠ 1` agrees under `repairOneMap c` with `helperOddProj w (c q)`. -/
theorem repairOneMap_repairOneHelperNode {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F))
    {q : Fin (3 * (w + 1))} (hq : q ≠ 1) :
    repairOneMap c (repairOneHelperNode w q) = helperOddProj w (c q) := by
  have hne : q.1 ≠ 1 := fun h1 ↦
    hq (Fin.ext (by simp [h1, Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))]))
  dsimp [repairOneHelperNode]; split_ifs with h0 h2 h3
  · have hq0 : q = 0 := Fin.ext h0; rw [hq0]; simp
  · have hq2 : q = 2 := Fin.ext (by simp [h2, Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))])
    rw [hq2]; simp
  · have hqq : (⟨3 + (q.1 - 3), by omega⟩ : Fin (3 * (w + 1))) = q := Fin.ext (by dsimp; omega)
    rw [repairOneMap_inl, hqq]
  · omega

/-- Hybrid code membership for node `1` repair: if `c ∈ msrCode (w + 1) r lam`, then
`repairOneMap c ∈ hybridCode w r 4 (tailLam lam) (repairOneMu lam) repairOneCoeff`. -/
theorem mem_hybridCode_repairOneMap {F : Type*} [Field F] {w r : ℕ}
    {lam : Fin (6 * (w + 1)) → F} {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (hc : c ∈ msrCode (w + 1) r lam) :
    repairOneMap c ∈ hybridCode w r 4 (tailLam lam) (repairOneMu lam) repairOneCoeff := by
  rw [mem_hybridCode_iff]; intro a
  have hrow := msrCode_succ_lsb_row hc a true
  simp only [msrBlockVec_succ_zero_lsb, msrBlockVec_succ_one_lsb, msrBlockVec_succ_two_lsb,
    Bool.true_eq_false, and_true, and_false, ite_false, ite_true,
    smul_ite, smul_zero, sum_eq_single_ite, Finset.sum_const_zero, add_zero] at hrow
  simp only [Fin.sum_univ_four, Fin.isValue, repairOneMap_inl, helperOddProj_apply,
    repairOneMap_inr_zero, repairOneMap_inr_one, repairOneMap_inr_two, repairOneMap_inr_three,
    repairOneCoeff_apply, repairOneMu_apply, helperEvenProj_apply, helperSumProj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hrow]; ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Linear recovery map reconstructing `c 1` from the `Sum.inr 1` and `Sum.inr 2` components. -/
def recoverOneFromHybrid {F : Type*} [Ring F] {w : ℕ} :
    (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) →ₗ[F] (Fin (2 ^ (w + 1)) → F) where
  toFun y x := let s := msrLsbSplitEquiv w x
    if s.2 then y (Sum.inr 2) s.1 - y (Sum.inr 1) s.1 else y (Sum.inr 1) s.1
  map_add' _ _ := by ext x; dsimp; split_ifs <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> simp [mul_sub]

/-- Unfolding identity for `recoverOneFromHybrid`. -/
theorem recoverOneFromHybrid_def {F : Type*} [Ring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) :
    recoverOneFromHybrid y = fun x ↦ let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 2) s.1 - y (Sum.inr 1) s.1 else y (Sum.inr 1) s.1 := rfl

@[simp, grind =]
theorem recoverOneFromHybrid_apply {F : Type*} [Ring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) (x : Fin (2 ^ (w + 1))) :
    recoverOneFromHybrid y x = let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 2) s.1 - y (Sum.inr 1) s.1 else y (Sum.inr 1) s.1 := rfl

/-- Exact recovery of `c 1` from any hybrid vector matching `repairOneMap c` on `inr 1, 2`. -/
theorem recoverOneFromHybrid_eq_of_inr {F : Type*} [Ring F] {w : ℕ}
    {y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)}
    {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (h1 : y (Sum.inr 1) = repairOneMap c (Sum.inr 1))
    (h2 : y (Sum.inr 2) = repairOneMap c (Sum.inr 2)) :
    recoverOneFromHybrid y = c 1 :=
  lsb_ext_eq (fun a ↦ by simp [h1]) (fun a ↦ by simp [h1, h2])

/-- `recoverOneFromHybrid` is a left inverse to `repairOneMap` at node `1`. -/
theorem recoverOneFromHybrid_repairOneMap {F : Type*} [Ring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    recoverOneFromHybrid (repairOneMap c) = c 1 :=
  recoverOneFromHybrid_eq_of_inr rfl rfl

/-- Linear reduction map for repairing node `2` in group `0`. -/
def repairTwoMap {F : Type*} [Semiring F] {w : ℕ} :
    (Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) →ₗ[F]
      (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) where
  toFun c q := match q with
    | Sum.inl p => helperSumProj w (c ⟨3 + p.1, by omega⟩)
    | Sum.inr t => match t.1 with
        | 0 => helperSumProj w (c 0)
        | 1 => helperSumProj w (c 1)
        | 2 => helperEvenProj w (c 2)
        | _ => helperOddProj w (c 2)
  map_add' _ _ := by
    ext q a; rcases q with p | t
    · simp [add_add_add_comm]
    · fin_cases t <;> simp [add_add_add_comm]
  map_smul' _ _ := by
    ext q a; rcases q with p | t
    · simp [mul_add]
    · fin_cases t <;> simp [mul_add]

/-- Unfolding identity for `repairTwoMap`. -/
theorem repairTwoMap_def {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairTwoMap c = fun q ↦ match q with
      | Sum.inl p => helperSumProj w (c ⟨3 + p.1, by omega⟩)
      | Sum.inr t => match t.1 with
          | 0 => helperSumProj w (c 0)
          | 1 => helperSumProj w (c 1)
          | 2 => helperEvenProj w (c 2)
          | _ => helperOddProj w (c 2) := rfl

@[simp, grind =]
theorem repairTwoMap_inl {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) (p : Fin (3 * w)) :
    repairTwoMap c (Sum.inl p) = helperSumProj w (c ⟨3 + p.1, by omega⟩) := rfl

@[simp, grind =]
theorem repairTwoMap_inr_zero {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairTwoMap c (Sum.inr 0) = helperSumProj w (c 0) := rfl

@[simp, grind =]
theorem repairTwoMap_inr_one {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairTwoMap c (Sum.inr 1) = helperSumProj w (c 1) := rfl

@[simp, grind =]
theorem repairTwoMap_inr_two {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairTwoMap c (Sum.inr 2) = helperEvenProj w (c 2) := rfl

@[simp, grind =]
theorem repairTwoMap_inr_three {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    repairTwoMap c (Sum.inr 3) = helperOddProj w (c 2) := rfl

/-- Surviving-node index map embedding `{q | q ≠ 2}` into `Fin (3 * w) ⊕ Fin 4` for node `2`. -/
def repairTwoHelperNode (w : ℕ) (q : Fin (3 * (w + 1))) : Fin (3 * w) ⊕ Fin 4 :=
  if q.1 = 0 then Sum.inr 0 else if q.1 = 1 then Sum.inr 1
  else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 2

/-- Unfolding identity for `repairTwoHelperNode`. -/
theorem repairTwoHelperNode_def (w : ℕ) (q : Fin (3 * (w + 1))) :
    repairTwoHelperNode w q = if q.1 = 0 then Sum.inr 0 else if q.1 = 1 then Sum.inr 1
      else if h : 3 ≤ q.1 then Sum.inl ⟨q.1 - 3, by omega⟩ else Sum.inr 2 := rfl

/-- `repairTwoHelperNode w` is injective on surviving nodes `{q | q ≠ 2}`. -/
theorem repairTwoHelperNode_injOn (w : ℕ) :
    Set.InjOn (repairTwoHelperNode w) {q | q ≠ 2} :=
  helperNode_injOn_aux 2 (repairTwoHelperNode w) ![0, 1, 2] (by decide)
    (fun q h ↦ by dsimp [repairTwoHelperNode]; split_ifs <;> first | omega | rfl)
    fun q hq ↦ by
      rcases (by omega : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2) with h | h | h <;>
        simp [repairTwoHelperNode, h]

/-- Every surviving node `q ≠ 2` agrees under `repairTwoMap c` with `helperSumProj w (c q)`. -/
theorem repairTwoMap_repairTwoHelperNode {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F))
    {q : Fin (3 * (w + 1))} (hq : q ≠ 2) :
    repairTwoMap c (repairTwoHelperNode w q) = helperSumProj w (c q) := by
  have hne : q.1 ≠ 2 := fun h2 ↦
    hq (Fin.ext (by simp [h2, Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))]))
  dsimp [repairTwoHelperNode]; split_ifs with h0 h1 h3
  · have hq0 : q = 0 := Fin.ext h0; rw [hq0]; simp
  · have hq1 : q = 1 := Fin.ext (by simp [h1, Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))])
    rw [hq1]; simp
  · have hqq : (⟨3 + (q.1 - 3), by omega⟩ : Fin (3 * (w + 1))) = q := Fin.ext (by dsimp; omega)
    rw [repairTwoMap_inl, hqq]
  · omega

/-- Hybrid code membership for node `2` repair: if `c ∈ msrCode (w + 1) r lam`, then
`repairTwoMap c ∈ hybridCode w r 4 (tailLam lam) (repairTwoMu lam) repairTwoCoeff`. -/
theorem mem_hybridCode_repairTwoMap {F : Type*} [Field F] {w r : ℕ}
    {lam : Fin (6 * (w + 1)) → F} {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (hc : c ∈ msrCode (w + 1) r lam) :
    repairTwoMap c ∈ hybridCode w r 4 (tailLam lam) (repairTwoMu lam) repairTwoCoeff := by
  rw [mem_hybridCode_iff]; intro a
  have hsum := congrArg₂ HAdd.hAdd (msrCode_succ_lsb_row hc a false)
    (msrCode_succ_lsb_row hc a true)
  rw [add_zero] at hsum
  simp only [msrBlockVec_succ_zero_lsb, msrBlockVec_succ_one_lsb, msrBlockVec_succ_two_lsb,
    Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ite_false, ite_true,
    smul_ite, smul_zero, sum_eq_single_ite, Finset.sum_const_zero, add_zero] at hsum
  simp only [Fin.sum_univ_four, Fin.isValue, repairTwoMap_inl, helperSumProj_apply,
    repairTwoMap_inr_zero, repairTwoMap_inr_one, repairTwoMap_inr_two, repairTwoMap_inr_three,
    repairTwoCoeff_apply, repairTwoMu_apply, helperEvenProj_apply, helperOddProj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hsum]; ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib]; ring

/-- Linear recovery map reconstructing `c 2` from the `Sum.inr 2` and `Sum.inr 3` components. -/
def recoverTwoFromHybrid {F : Type*} [Semiring F] {w : ℕ} :
    (Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) →ₗ[F] (Fin (2 ^ (w + 1)) → F) where
  toFun y x := let s := msrLsbSplitEquiv w x
    if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1
  map_add' _ _ := by ext x; dsimp; split_ifs <;> rfl
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> rfl

/-- Unfolding identity for `recoverTwoFromHybrid`. -/
theorem recoverTwoFromHybrid_def {F : Type*} [Semiring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) :
    recoverTwoFromHybrid y = fun x ↦ let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1 := rfl

@[simp, grind =]
theorem recoverTwoFromHybrid_apply {F : Type*} [Semiring F] {w : ℕ}
    (y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)) (x : Fin (2 ^ (w + 1))) :
    recoverTwoFromHybrid y x = let s := msrLsbSplitEquiv w x
      if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1 := rfl

/-- Exact recovery of `c 2` from any hybrid vector matching `repairTwoMap c` on `inr 2, 3`. -/
theorem recoverTwoFromHybrid_eq_of_inr {F : Type*} [Semiring F] {w : ℕ}
    {y : Fin (3 * w) ⊕ Fin 4 → (Fin (2 ^ w) → F)}
    {c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)}
    (h2 : y (Sum.inr 2) = repairTwoMap c (Sum.inr 2))
    (h3 : y (Sum.inr 3) = repairTwoMap c (Sum.inr 3)) :
    recoverTwoFromHybrid y = c 2 :=
  lsb_ext_eq (fun a ↦ by simp [h2]) (fun a ↦ by simp [h3])

/-- `recoverTwoFromHybrid` is a left inverse to `repairTwoMap` at node `2`. -/
theorem recoverTwoFromHybrid_repairTwoMap {F : Type*} [Semiring F] {w : ℕ}
    (c : Fin (3 * (w + 1)) → (Fin (2 ^ (w + 1)) → F)) :
    recoverTwoFromHybrid (repairTwoMap c) = c 2 :=
  recoverTwoFromHybrid_eq_of_inr rfl rfl

end RepairReductions

/-! ### Concrete `(9, 5)` repair systems (`\eqref{eq:pceq0}` and `\eqref{eq:pceq8}`) -/

section ConcreteRepairExample

/-- Concrete `(9, 5)` node-`0` reduction (`w = 2, r = 4`): `repairZeroMap` maps codewords of
`msrCode 3 4 lam` into `hybridCode 2 4 4 (tailLam lam) (repairZeroMu lam) repairZeroCoeff`. -/
theorem mem_hybridCode_repairZeroMap_example {F : Type*} [Field F] {lam : Fin 18 → F}
    {c : Fin 9 → (Fin 8 → F)} (hc : c ∈ msrCode 3 4 lam) :
    repairZeroMap c ∈
      hybridCode 2 4 4 (tailLam lam) (repairZeroMu (w := 2) lam) repairZeroCoeff :=
  mem_hybridCode_repairZeroMap hc

/-- Head parameter slice of `lam : Fin 18 → F` keeping the first `12` parameters (`2` groups). -/
def headLam {F : Type*} (lam : Fin 18 → F) : Fin 12 → F :=
  fun j ↦ lam ⟨j.1, by omega⟩

/-- Unfolding identity for `headLam`. -/
theorem headLam_def {F : Type*} (lam : Fin 18 → F) :
    headLam lam = fun j ↦ lam ⟨j.1, by omega⟩ := rfl

@[simp, grind =]
theorem headLam_apply {F : Type*} (lam : Fin 18 → F) (j : Fin 12) :
    headLam lam j = lam ⟨j.1, by omega⟩ := rfl

/-- Taking the head parameter slice preserves injectivity of `lam`. -/
theorem headLam_injective {F : Type*} {lam : Fin 18 → F} (hlam : Function.Injective lam) :
    Function.Injective (headLam lam) := fun _ _ h ↦
  Fin.ext (congrArg (Fin.val (n := 18)) (hlam h))

/-- Hybrid diagonal evaluation points `![lam 12, lam 15, lam 16, lam 17]` for node `8`. -/
def repairEightMu {F : Type*} (lam : Fin 18 → F) : Fin 4 → F :=
  ![lam 12, lam 15, lam 16, lam 17]

/-- Unfolding identity for `repairEightMu`. -/
theorem repairEightMu_def {F : Type*} (lam : Fin 18 → F) :
    repairEightMu lam = ![lam 12, lam 15, lam 16, lam 17] := rfl

@[simp, grind =]
theorem repairEightMu_apply {F : Type*} (lam : Fin 18 → F) (t : Fin 4) :
    repairEightMu lam t = ![lam 12, lam 15, lam 16, lam 17] t := rfl

/-- Injectivity of `repairEightMu lam` when `lam` is injective. -/
theorem repairEightMu_injective {F : Type*} {lam : Fin 18 → F} (hlam : Function.Injective lam) :
    Function.Injective (repairEightMu lam) := fun t₁ t₂ h ↦ by
  let idx : Fin 4 → Fin 18 := ![12, 15, 16, 17]
  have hf : ∀ t, repairEightMu lam t = lam (idx t) := fun t ↦ by fin_cases t <;> rfl
  rw [hf t₁, hf t₂] at h
  exact (by decide : Function.Injective idx) (hlam h)

/-- `Set.range (repairEightMu lam)` is disjoint from `Set.range (headLam lam)` when `lam` is
injective. -/
theorem disjoint_range_repairEightMu_headLam {F : Type*} {lam : Fin 18 → F}
    (hlam : Function.Injective lam) :
    Disjoint (Set.range (repairEightMu lam)) (Set.range (headLam lam)) := by
  let idx : Fin 4 → Fin 18 := ![12, 15, 16, 17]
  have hf : ∀ t, repairEightMu lam t = lam (idx t) := fun t ↦ by fin_cases t <;> rfl
  rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨j, hj⟩
  rw [hf t, headLam_apply] at hj
  have hv := congrArg Fin.val (hlam hj.symm)
  have hge : 12 ≤ (idx t).1 := by fin_cases t <;> decide
  dsimp at hv; omega

/-- Scalar multipliers `![1, 1, 1, 1]` for repairing node `8` in the `(9, 5)` example. -/
def repairEightCoeff {F : Type*} [Semiring F] : Fin 4 → F := ![1, 1, 1, 1]

/-- Unfolding identity for `repairEightCoeff`. -/
theorem repairEightCoeff_def {F : Type*} [Semiring F] :
    (repairEightCoeff : Fin 4 → F) = ![1, 1, 1, 1] := rfl

@[simp, grind =]
theorem repairEightCoeff_apply {F : Type*} [Semiring F] (t : Fin 4) :
    (repairEightCoeff : Fin 4 → F) t = (![1, 1, 1, 1] : Fin 4 → F) t := rfl

/-- All entries of `repairEightCoeff` are nonzero in any nontrivial semiring. -/
theorem repairEightCoeff_ne_zero {F : Type*} [Semiring F] [Nontrivial F] (t : Fin 4) :
    (repairEightCoeff : Fin 4 → F) t ≠ 0 := by fin_cases t <;> simp

/-- Linear reduction map for repairing node `8` in the `(9, 5)` construction, pairing
`(a, a + 4)` via `msrMsbSplitEquiv 2`. -/
def repairEightMap {F : Type*} [Semiring F] :
    (Fin 9 → (Fin 8 → F)) →ₗ[F] (Fin 6 ⊕ Fin 4 → (Fin 4 → F)) where
  toFun c q a := match q with
    | Sum.inl p => c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, false)) +
        c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, true))
    | Sum.inr t => match t.1 with
        | 0 => c 6 ((msrMsbSplitEquiv 2).symm (a, false)) +
            c 6 ((msrMsbSplitEquiv 2).symm (a, true))
        | 1 => c 7 ((msrMsbSplitEquiv 2).symm (a, false)) +
            c 7 ((msrMsbSplitEquiv 2).symm (a, true))
        | 2 => c 8 ((msrMsbSplitEquiv 2).symm (a, false))
        | _ => c 8 ((msrMsbSplitEquiv 2).symm (a, true))
  map_add' _ _ := by
    ext q a; rcases q with p | t
    · simp [add_add_add_comm]
    · fin_cases t <;> simp [add_add_add_comm]
  map_smul' _ _ := by
    ext q a; rcases q with p | t
    · simp [mul_add]
    · fin_cases t <;> simp [mul_add]

/-- Unfolding identity for `repairEightMap`. -/
theorem repairEightMap_def {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) :
    repairEightMap c = fun q a ↦ match q with
      | Sum.inl p => c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, false)) +
          c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, true))
      | Sum.inr t => match t.1 with
          | 0 => c 6 ((msrMsbSplitEquiv 2).symm (a, false)) +
              c 6 ((msrMsbSplitEquiv 2).symm (a, true))
          | 1 => c 7 ((msrMsbSplitEquiv 2).symm (a, false)) +
              c 7 ((msrMsbSplitEquiv 2).symm (a, true))
          | 2 => c 8 ((msrMsbSplitEquiv 2).symm (a, false))
          | _ => c 8 ((msrMsbSplitEquiv 2).symm (a, true)) := rfl

@[simp, grind =]
theorem repairEightMap_inl {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) (p : Fin 6)
    (a : Fin 4) :
    repairEightMap c (Sum.inl p) a =
      c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, false)) +
        c ⟨p.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (a, true)) := rfl

@[simp, grind =]
theorem repairEightMap_inr_zero {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) (a : Fin 4) :
    repairEightMap c (Sum.inr 0) a =
      c 6 ((msrMsbSplitEquiv 2).symm (a, false)) +
        c 6 ((msrMsbSplitEquiv 2).symm (a, true)) := rfl

@[simp, grind =]
theorem repairEightMap_inr_one {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) (a : Fin 4) :
    repairEightMap c (Sum.inr 1) a =
      c 7 ((msrMsbSplitEquiv 2).symm (a, false)) +
        c 7 ((msrMsbSplitEquiv 2).symm (a, true)) := rfl

@[simp, grind =]
theorem repairEightMap_inr_two {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) (a : Fin 4) :
    repairEightMap c (Sum.inr 2) a = c 8 ((msrMsbSplitEquiv 2).symm (a, false)) := rfl

@[simp, grind =]
theorem repairEightMap_inr_three {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) (a : Fin 4) :
    repairEightMap c (Sum.inr 3) a = c 8 ((msrMsbSplitEquiv 2).symm (a, true)) := rfl

/-- Surviving-node index map embedding `{q | q ≠ 8}` into `Fin 6 ⊕ Fin 4` for node `8`. -/
def repairEightHelperNode (q : Fin 9) : Fin 6 ⊕ Fin 4 :=
  if h : q.1 < 6 then Sum.inl ⟨q.1, h⟩
  else if q.1 = 6 then Sum.inr 0 else if q.1 = 7 then Sum.inr 1 else Sum.inr 2

/-- Unfolding identity for `repairEightHelperNode`. -/
theorem repairEightHelperNode_def (q : Fin 9) :
    repairEightHelperNode q = if h : q.1 < 6 then Sum.inl ⟨q.1, h⟩
      else if q.1 = 6 then Sum.inr 0 else if q.1 = 7 then Sum.inr 1 else Sum.inr 2 := rfl

/-- `repairEightHelperNode` is injective on surviving nodes `{q | q ≠ 8}`. -/
theorem repairEightHelperNode_injOn :
    Set.InjOn repairEightHelperNode {q | q ≠ 8} := by
  intro q₁ hq₁ q₂ hq₂ h; fin_cases q₁ <;> fin_cases q₂ <;> simp_all [repairEightHelperNode]

/-- Every surviving node `q ≠ 8` agrees under `repairEightMap c` with the `(a, a + 4)` pair sum. -/
theorem repairEightMap_repairEightHelperNode {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F))
    {q : Fin 9} (hq : q ≠ 8) (a : Fin 4) :
    repairEightMap c (repairEightHelperNode q) a =
      c q ((msrMsbSplitEquiv 2).symm (a, false)) + c q ((msrMsbSplitEquiv 2).symm (a, true)) := by
  fin_cases q <;> simp_all [repairEightHelperNode]

private lemma sum_fin_nine_split {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ p : Fin 9, f p) = (∑ q : Fin 6, f ⟨q.1, by omega⟩) + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; abel

private lemma sum_msbSplit_two {M : Type*} [AddCommMonoid M] (g : Fin 8 → M) :
    (∑ b' : Fin 8, g b') =
      (∑ b : Fin 4, g ((msrMsbSplitEquiv 2).symm (b, false))) +
        (∑ b : Fin 4, g ((msrMsbSplitEquiv 2).symm (b, true))) := by
  change (∑ b' : Fin (2 ^ (2 + 1)), g b') = _
  rw [← (msrMsbSplitEquiv 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, add_comm]; rfl

private lemma msrCode_example_msb_row {F : Type*} [Field F] {lam : Fin 18 → F}
    {c : Fin 9 → (Fin 8 → F)} (hc : c ∈ msrCode 3 4 lam) (a : Fin 4) (x : Bool) :
    (∑ q : Fin 6, ∑ b : Fin 4,
        c ⟨q.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (b, x)) •
          msrBlockVec 2 4 (headLam lam) q a b) +
      (∑ b : Fin 4, c 6 ((msrMsbSplitEquiv 2).symm (b, false)) •
        msrBlockVec 3 4 lam 6 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, false))) +
      (∑ b : Fin 4, c 6 ((msrMsbSplitEquiv 2).symm (b, true)) •
        msrBlockVec 3 4 lam 6 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, true))) +
      (∑ b : Fin 4, c 7 ((msrMsbSplitEquiv 2).symm (b, false)) •
        msrBlockVec 3 4 lam 7 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, false))) +
      (∑ b : Fin 4, c 7 ((msrMsbSplitEquiv 2).symm (b, true)) •
        msrBlockVec 3 4 lam 7 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, true))) +
      (∑ b : Fin 4, c 8 ((msrMsbSplitEquiv 2).symm (b, false)) •
        msrBlockVec 3 4 lam 8 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, false))) +
      (∑ b : Fin 4, c 8 ((msrMsbSplitEquiv 2).symm (b, true)) •
        msrBlockVec 3 4 lam 8 ((msrMsbSplitEquiv 2).symm (a, x))
          ((msrMsbSplitEquiv 2).symm (b, true))) = 0 := by
  have hrow := (mem_msrCode_iff.mp hc) ((msrMsbSplitEquiv 2).symm (a, x))
  change (∑ p : Fin 9, ∑ b' : Fin 8,
    c p b' • msrBlockVec 3 4 lam p ((msrMsbSplitEquiv 2).symm (a, x)) b') = 0 at hrow
  rw [sum_fin_nine_split] at hrow; simp_rw [sum_msbSplit_two] at hrow
  have hhl : (fun j : Fin 12 ↦ lam ⟨j.1, by omega⟩) = headLam lam := rfl
  have hhead :
      (∑ q : Fin 6,
        ((∑ b : Fin 4,
            c ⟨q.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (b, false)) •
              msrBlockVec 3 4 lam ⟨q.1, by omega⟩
                ((msrMsbSplitEquiv 2).symm (a, x)) ((msrMsbSplitEquiv 2).symm (b, false))) +
          ∑ b : Fin 4,
            c ⟨q.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (b, true)) •
              msrBlockVec 3 4 lam ⟨q.1, by omega⟩
                ((msrMsbSplitEquiv 2).symm (a, x)) ((msrMsbSplitEquiv 2).symm (b, true)))) =
      ∑ q : Fin 6, ∑ b : Fin 4,
        c ⟨q.1, by omega⟩ ((msrMsbSplitEquiv 2).symm (b, x)) •
          msrBlockVec 2 4 (headLam lam) q a b := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [msrBlockVec_succ_msrMsbSplitEquiv, hhl]; cases x <;> simp
  rw [hhead] at hrow; rw [← hrow]; abel

private lemma msrBlockVec_example_678_msb {F : Type*} [CommRing F] (lam : Fin 18 → F)
    (x y : Bool) (a b : Fin 4) :
    (msrBlockVec 3 4 lam 6 ((msrMsbSplitEquiv 2).symm (a, x))
        ((msrMsbSplitEquiv 2).symm (b, y)) =
      if a = b then match x, y with
        | false, false => vandermondeCol 4 (lam 12)
        | false, true => vandermondeCol 4 (lam 12) - vandermondeCol 4 (lam 13)
        | true, false => 0
        | true, true => vandermondeCol 4 (lam 13)
      else 0) ∧
    (msrBlockVec 3 4 lam 7 ((msrMsbSplitEquiv 2).symm (a, x))
        ((msrMsbSplitEquiv 2).symm (b, y)) =
      if a = b then match x, y with
        | false, false => vandermondeCol 4 (lam 14)
        | false, true => 0
        | true, false => vandermondeCol 4 (lam 15) - vandermondeCol 4 (lam 14)
        | true, true => vandermondeCol 4 (lam 15)
      else 0) ∧
    (msrBlockVec 3 4 lam 8 ((msrMsbSplitEquiv 2).symm (a, x))
        ((msrMsbSplitEquiv 2).symm (b, y)) =
      if a = b ∧ x = y then vandermondeCol 4 (if x then lam 17 else lam 16) else 0) := by
  have heq : ∀ z₁ z₂ (u₁ u₂ : Bool),
      ((msrMsbSplitEquiv 2).symm (z₁, u₁) = (msrMsbSplitEquiv 2).symm (z₂, u₂)) ↔
        (z₁ = z₂ ∧ u₁ = u₂) := fun z₁ z₂ u₁ u₂ ↦ by
    rw [(msrMsbSplitEquiv 2).symm.injective.eq_iff, Prod.ext_iff]
  have hv : ∀ (z : Fin 4) (u : Bool),
      ((msrMsbSplitEquiv 2).symm (z, u) : Fin 8).1 = z.1 + u.toNat * 4 := fun z u ↦ by
    simpa using msrMsbSplitEquiv_symm_apply 2 (z, u)
  have ha := a.2; have hb := b.2
  have hb4 : b.1 / 4 = 0 := Nat.div_eq_of_lt hb
  have hnot1 : b.1 ≠ a.1 + 4 := by omega
  have hnot2 : b.1 + 4 ≠ a.1 := by omega
  have hba : a ≠ b → b.1 ≠ a.1 := fun h h' ↦ h (Fin.ext h'.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [msrBlockVec_example_6]; simp_rw [heq, hv]
    cases x <;> cases y <;> by_cases hab : a = b <;> simp [hab, hb4, hnot1, hba]
  · rw [msrBlockVec_example_7]; simp_rw [heq, hv]
    cases x <;> cases y <;> by_cases hab : a = b <;>
      simp [hab, hb4, hnot2, hba, Nat.not_le_of_gt ha]
  · rw [msrBlockVec_example_8]; simp_rw [heq, hv]
    cases x <;> cases y <;> by_cases hab : a = b <;> simp [hab, hb4]

/-- Concrete `(9, 5)` node-`8` reduction: `repairEightMap` maps every codeword of
`msrCode 3 4 lam` into
`hybridCode 2 4 4 (headLam lam) (repairEightMu lam) repairEightCoeff`. -/
theorem mem_hybridCode_repairEightMap {F : Type*} [Field F] {lam : Fin 18 → F}
    {c : Fin 9 → (Fin 8 → F)} (hc : c ∈ msrCode 3 4 lam) :
    repairEightMap c ∈ hybridCode 2 4 4 (headLam lam) (repairEightMu lam) repairEightCoeff := by
  rw [mem_hybridCode_iff]; intro a'
  let a : Fin 4 := a'
  change (∑ q : Fin 6, ∑ b : Fin 4,
      repairEightMap c (Sum.inl q) b • msrBlockVec 2 4 (headLam lam) q a b) +
    ∑ t : Fin 4, (repairEightCoeff t * repairEightMap c (Sum.inr t) a) •
      vandermondeCol 4 (repairEightMu lam t) = 0
  have hsum := congrArg₂ HAdd.hAdd (msrCode_example_msb_row hc a false)
    (msrCode_example_msb_row hc a true)
  rw [add_zero] at hsum
  simp_rw [fun x y b ↦ (msrBlockVec_example_678_msb lam x y a b).1,
    fun x y b ↦ (msrBlockVec_example_678_msb lam x y a b).2.1,
    fun x y b ↦ (msrBlockVec_example_678_msb lam x y a b).2.2] at hsum
  simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hsum
  conv_lhs => rhs; rw [Fin.sum_univ_four]
  simp only [Fin.isValue, repairEightMap_inl,
    repairEightMap_inr_zero, repairEightMap_inr_one, repairEightMap_inr_two,
    repairEightMap_inr_three, repairEightCoeff_apply, repairEightMu_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hsum]; ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]; ring

/-- Linear recovery map reconstructing node `c 8` from `Sum.inr 2` and `Sum.inr 3`. -/
def recoverEightFromHybrid {F : Type*} [Semiring F] :
    (Fin 6 ⊕ Fin 4 → (Fin 4 → F)) →ₗ[F] (Fin 8 → F) where
  toFun y x := let s := msrMsbSplitEquiv 2 x; if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1
  map_add' _ _ := by ext x; dsimp; split_ifs <;> rfl
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> rfl

/-- Unfolding identity for `recoverEightFromHybrid`. -/
theorem recoverEightFromHybrid_def {F : Type*} [Semiring F] (y : Fin 6 ⊕ Fin 4 → (Fin 4 → F)) :
    recoverEightFromHybrid y = fun x ↦ let s := msrMsbSplitEquiv 2 x
      if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1 := rfl

@[simp, grind =]
theorem recoverEightFromHybrid_apply {F : Type*} [Semiring F] (y : Fin 6 ⊕ Fin 4 → (Fin 4 → F))
    (x : Fin 8) :
    recoverEightFromHybrid y x = let s := msrMsbSplitEquiv 2 x
      if s.2 then y (Sum.inr 3) s.1 else y (Sum.inr 2) s.1 := rfl

/-- Exact recovery of `c 8` from any hybrid vector matching `repairEightMap c` on `inr 2, 3`. -/
theorem recoverEightFromHybrid_eq_of_inr {F : Type*} [Semiring F]
    {y : Fin 6 ⊕ Fin 4 → (Fin 4 → F)} {c : Fin 9 → (Fin 8 → F)}
    (h2 : y (Sum.inr 2) = repairEightMap c (Sum.inr 2))
    (h3 : y (Sum.inr 3) = repairEightMap c (Sum.inr 3)) :
    recoverEightFromHybrid y = c 8 := by
  ext x; rw [← (msrMsbSplitEquiv 2).symm_apply_apply x, recoverEightFromHybrid_apply]
  dsimp; cases hb : (msrMsbSplitEquiv 2 x).2
  · have hp : msrMsbSplitEquiv 2 x = ((msrMsbSplitEquiv 2 x).1, false) := Prod.ext rfl hb
    rw [hp]; simp [h2]
  · have hp : msrMsbSplitEquiv 2 x = ((msrMsbSplitEquiv 2 x).1, true) := Prod.ext rfl hb
    rw [hp]; simp [h3]

/-- `recoverEightFromHybrid` is a left inverse to `repairEightMap` at node `8`. -/
theorem recoverEightFromHybrid_repairEightMap {F : Type*} [Semiring F] (c : Fin 9 → (Fin 8 → F)) :
    recoverEightFromHybrid (repairEightMap c) = c 8 :=
  recoverEightFromHybrid_eq_of_inr rfl rfl

end ConcreteRepairExample

end Papers.arxiv_2208_04159
