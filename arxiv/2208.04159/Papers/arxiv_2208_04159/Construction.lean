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

public import Papers.arxiv_2208_04159.ConstructionBase

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Group-Exchange Permutations, Concrete Example, and Shortening for MSR Array Codes

This module establishes group-exchange permutation equivalence for the explicit $(n, k)$-MSR
linear array code construction with subpacketization $\ell = 2^{n/3}$ (`arXiv:2208.04159v2`),
along with the concrete $(9, 5)$ example matrices and non-divisible shortening wrapper.

## Main declarations

* **Group-exchange permutation equivalence (`Appendix \ref{permutation}`)**:
  `Papers.arxiv_2208_04159.msrNodePerm`,
  `Papers.arxiv_2208_04159.msrPermuteLam`,
  `Papers.arxiv_2208_04159.msrGamma_msrPermuteLam`,
  `Papers.arxiv_2208_04159.msrPermuteLam_injective`,
  `Papers.arxiv_2208_04159.msrBlockVec_permute`,
  `Papers.arxiv_2208_04159.msrCode_permute`,
  `Papers.arxiv_2208_04159.msrCode_swap`,
  `Papers.arxiv_2208_04159.hybridCode_permute`,
  `Papers.arxiv_2208_04159.msrCanonicalSet`,
  `Papers.arxiv_2208_04159.exists_groupPerm_swap_canonical`,
  `Papers.arxiv_2208_04159.exists_groupPerm_swap_first`.
* **Concrete $(9, 5)$ example (`Section \ref{example}`) and non-divisible shortening**:
  `Papers.arxiv_2208_04159.msrBlockVec_example_0` through
  `Papers.arxiv_2208_04159.msrBlockVec_example_8`,
  `Papers.arxiv_2208_04159.msrShortenedCode`.

## Source correspondence

* `main.tex`:
  - Line 42 (non-divisible shortening): `Papers.arxiv_2208_04159.msrShortenedCode`.
  - `Section \ref{example}` (lines 158–257):
    `Papers.arxiv_2208_04159.msrBlockVec_example_0`..`8`.
  - `\eqref{eq:Gi}`: `Papers.arxiv_2208_04159.msrCanonicalSet`.
  - `Appendix \ref{permutation}`: `Papers.arxiv_2208_04159.msrNodePerm`,
    `Papers.arxiv_2208_04159.msrPermuteLam`,
    `Papers.arxiv_2208_04159.msrBlockVec_permute`,
    `Papers.arxiv_2208_04159.msrCode_permute`,
    `Papers.arxiv_2208_04159.hybridCode_permute`,
    `Papers.arxiv_2208_04159.exists_groupPerm_swap_canonical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix
open TauCeti

/-! ### Group-exchange permutation equivalence (`Appendix \ref{permutation}`) -/

section GroupPermutation

private lemma fin_div_add_mod_eq {w d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin w)) (i : Fin w)
    {r : ℕ} (hr : r < d) :
    (⟨(d * (σ i).1 + r) / d, Nat.div_lt_of_lt_mul (by
      have := (σ i).2; nlinarith)⟩ : Fin w) = σ i :=
  Fin.ext (by rw [Fin.val_mk, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero])

/-- Node permutation `Fin (3 * w) ≃ Fin (3 * w)` induced by a group permutation
`σ : Equiv.Perm (Fin w)`, sending node `3 * i + m` to `3 * (σ i) + m`. -/
def msrNodePerm {w : ℕ} (σ : Equiv.Perm (Fin w)) : Fin (3 * w) ≃ Fin (3 * w) where
  toFun p := ⟨3 * (σ ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩).1 + p.1 % 3, by omega⟩
  invFun p := ⟨3 * (σ.symm ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩).1 + p.1 % 3, by omega⟩
  left_inv p := by
    apply Fin.ext; dsimp only
    rw [fin_div_add_mod_eq (by decide) σ _ (Nat.mod_lt p.1 (by decide)),
      Equiv.symm_apply_apply, Nat.mul_add_mod, Nat.mod_mod]
    dsimp only; omega
  right_inv p := by
    apply Fin.ext; dsimp only
    rw [fin_div_add_mod_eq (by decide) σ.symm _ (Nat.mod_lt p.1 (by decide)),
      Equiv.apply_symm_apply, Nat.mul_add_mod, Nat.mod_mod]
    dsimp only; omega

/-- Unfolding identity for `msrNodePerm`. -/
theorem msrNodePerm_def {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    msrNodePerm σ =
      { toFun := fun p ↦ ⟨3 * (σ ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩).1 + p.1 % 3, by omega⟩
        invFun := (msrNodePerm σ).invFun
        left_inv := (msrNodePerm σ).left_inv
        right_inv := (msrNodePerm σ).right_inv } := rfl

@[simp, grind =]
theorem msrNodePerm_apply {w : ℕ} (σ : Equiv.Perm (Fin w)) (p : Fin (3 * w)) :
    (msrNodePerm σ p).1 = 3 * (σ ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩).1 + p.1 % 3 := rfl

@[simp] theorem msrNodePerm_symm {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    (msrNodePerm σ).symm = msrNodePerm σ.symm := rfl

@[simp] theorem msrNodePerm_refl (w : ℕ) :
    msrNodePerm (Equiv.refl (Fin w)) = Equiv.refl (Fin (3 * w)) := by
  ext p; simp only [msrNodePerm_apply, Equiv.refl_apply]; omega

/-- Composition of group-induced node permutations reverses `Equiv.trans` order. -/
theorem msrNodePerm_trans {w : ℕ} (σ τ : Equiv.Perm (Fin w)) :
    (msrNodePerm σ).trans (msrNodePerm τ) = msrNodePerm (τ * σ) := by
  ext p; simp only [Equiv.trans_apply, msrNodePerm_apply, Equiv.Perm.mul_apply]
  rw [fin_div_add_mod_eq (by decide) σ _ (Nat.mod_lt p.1 (by decide)), Nat.mul_add_mod, Nat.mod_mod]

/-- Dividing `msrNodePerm σ p` by `3` applies `σ` to the group index of `p`. -/
theorem msrNodePerm_div_three {w : ℕ} (σ : Equiv.Perm (Fin w)) (p : Fin (3 * w)) :
    (msrNodePerm σ p).1 / 3 = (σ ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩).1 := by
  rw [msrNodePerm_apply]; omega

/-- Remainder modulo `3` is preserved by `msrNodePerm`. -/
theorem msrNodePerm_mod_three {w : ℕ} (σ : Equiv.Perm (Fin w)) (p : Fin (3 * w)) :
    (msrNodePerm σ p).1 % 3 = p.1 % 3 := by
  rw [msrNodePerm_apply]; omega

/-- Evaluation of `msrNodePerm σ` on node `3 * i + m` (`m < 3`). -/
theorem msrNodePerm_three_mul_add {w : ℕ} (σ : Equiv.Perm (Fin w)) (i : Fin w) {m : ℕ}
    (hm : m < 3) :
    msrNodePerm σ ⟨3 * i.1 + m, by omega⟩ = ⟨3 * (σ i).1 + m, by omega⟩ := by
  apply Fin.ext; rw [msrNodePerm_apply]
  have hfin : (⟨(3 * i.1 + m) / 3, Nat.div_lt_of_lt_mul (by have := i.2; omega)⟩ : Fin w) = i :=
    Fin.ext (by simp; omega)
  rw [hfin]; simp; omega

/-- Action of `msrNodePerm (Equiv.swap i j)` on nodes in group `i`. -/
theorem msrNodePerm_swap_left {w : ℕ} (i j : Fin w) {m : ℕ} (hm : m < 3) :
    msrNodePerm (Equiv.swap i j) ⟨3 * i.1 + m, by omega⟩ = ⟨3 * j.1 + m, by omega⟩ := by
  rw [msrNodePerm_three_mul_add _ _ hm]; apply Fin.ext; simp [Equiv.swap_apply_left]

/-- Action of `msrNodePerm (Equiv.swap i j)` on nodes in group `j`. -/
theorem msrNodePerm_swap_right {w : ℕ} (i j : Fin w) {m : ℕ} (hm : m < 3) :
    msrNodePerm (Equiv.swap i j) ⟨3 * j.1 + m, by omega⟩ = ⟨3 * i.1 + m, by omega⟩ := by
  rw [msrNodePerm_three_mul_add _ _ hm]; apply Fin.ext; simp [Equiv.swap_apply_right]

/-- Action of `msrNodePerm (Equiv.swap i j)` on nodes in groups `s ≠ i, j`. -/
theorem msrNodePerm_swap_of_ne {w : ℕ} {i j s : Fin w} (hsi : s ≠ i) (hsj : s ≠ j) {m : ℕ}
    (hm : m < 3) :
    msrNodePerm (Equiv.swap i j) ⟨3 * s.1 + m, by omega⟩ = ⟨3 * s.1 + m, by omega⟩ := by
  rw [msrNodePerm_three_mul_add _ _ hm]; apply Fin.ext; simp [Equiv.swap_apply_of_ne_of_ne hsi hsj]

private def msrLamPerm {w : ℕ} (σ : Equiv.Perm (Fin w)) : Fin (6 * w) ≃ Fin (6 * w) where
  toFun g := ⟨6 * (σ ⟨g.1 / 6, Nat.div_lt_of_lt_mul g.2⟩).1 + g.1 % 6, by omega⟩
  invFun g := ⟨6 * (σ.symm ⟨g.1 / 6, Nat.div_lt_of_lt_mul g.2⟩).1 + g.1 % 6, by omega⟩
  left_inv g := by
    apply Fin.ext; dsimp only
    rw [fin_div_add_mod_eq (by decide) σ _ (Nat.mod_lt g.1 (by decide)),
      Equiv.symm_apply_apply, Nat.mul_add_mod, Nat.mod_mod]
    dsimp only; omega
  right_inv g := by
    apply Fin.ext; dsimp only
    rw [fin_div_add_mod_eq (by decide) σ.symm _ (Nat.mod_lt g.1 (by decide)),
      Equiv.apply_symm_apply, Nat.mul_add_mod, Nat.mod_mod]
    dsimp only; omega

/-- Permuting the group blocks of `lam : Fin (6 * w) → F` according to `σ : Equiv.Perm (Fin w)`:
index `6 * i + m` receives `lam (6 * σ i + m)`. -/
def msrPermuteLam {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) :
    Fin (6 * w) → F :=
  fun g ↦ lam ⟨6 * (σ ⟨g.1 / 6, Nat.div_lt_of_lt_mul g.2⟩).1 + g.1 % 6, by omega⟩

/-- Unfolding identity for `msrPermuteLam`. -/
theorem msrPermuteLam_def {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) :
    msrPermuteLam σ lam =
      fun g ↦ lam ⟨6 * (σ ⟨g.1 / 6, Nat.div_lt_of_lt_mul g.2⟩).1 + g.1 % 6, by omega⟩ := rfl

@[simp, grind =]
theorem msrPermuteLam_apply {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F)
    (g : Fin (6 * w)) :
    msrPermuteLam σ lam g =
      lam ⟨6 * (σ ⟨g.1 / 6, Nat.div_lt_of_lt_mul g.2⟩).1 + g.1 % 6, by omega⟩ := rfl

/-- Evaluation of `msrPermuteLam σ lam` at `6 * i + m` (`m < 6`). -/
theorem msrPermuteLam_six_mul_add {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) (i : Fin w) {m : ℕ} (hm : m < 6) :
    msrPermuteLam σ lam ⟨6 * i.1 + m, by omega⟩ = lam ⟨6 * (σ i).1 + m, by omega⟩ := by
  rw [msrPermuteLam_apply]; congr 1; apply Fin.ext
  have hfin : (⟨(6 * i.1 + m) / 6, Nat.div_lt_of_lt_mul (by have := i.2; omega)⟩ : Fin w) = i :=
    Fin.ext (by simp; omega)
  simp only [hfin]; omega

@[simp] theorem msrPermuteLam_refl {F : Type*} {w : ℕ} (lam : Fin (6 * w) → F) :
    msrPermuteLam (Equiv.refl (Fin w)) lam = lam := by
  ext g; rw [msrPermuteLam_apply]; congr 1; apply Fin.ext; simp only [Equiv.refl_apply]; omega

@[simp] theorem msrPermuteLam_msrPermuteLam {F : Type*} {w : ℕ} (σ τ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) :
    msrPermuteLam σ (msrPermuteLam τ lam) = msrPermuteLam (τ * σ) lam := by
  ext g; simp only [msrPermuteLam_apply]; congr 1; apply Fin.ext; dsimp only
  rw [fin_div_add_mod_eq (by decide) σ _ (Nat.mod_lt g.1 (by decide))]
  simp only [Equiv.Perm.mul_apply]; omega

/-- `msrPermuteLam σ.symm` cancels `msrPermuteLam σ` on the left. -/
theorem msrPermuteLam_symm_self {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) :
    msrPermuteLam σ.symm (msrPermuteLam σ lam) = lam := by
  rw [msrPermuteLam_msrPermuteLam, ← Equiv.Perm.inv_def, mul_inv_cancel, Equiv.Perm.one_def,
    msrPermuteLam_refl]

/-- `msrPermuteLam σ` cancels `msrPermuteLam σ.symm` on the left. -/
theorem msrPermuteLam_self_symm {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) :
    msrPermuteLam σ (msrPermuteLam σ.symm lam) = lam := by
  rw [msrPermuteLam_msrPermuteLam, ← Equiv.Perm.inv_def, inv_mul_cancel, Equiv.Perm.one_def,
    msrPermuteLam_refl]

/-- `msrPermuteLam (Equiv.swap i j)` is an involution. -/
theorem msrPermuteLam_swap_self {F : Type*} {w : ℕ} (i j : Fin w) (lam : Fin (6 * w) → F) :
    msrPermuteLam (Equiv.swap i j) (msrPermuteLam (Equiv.swap i j) lam) = lam := by
  rw [msrPermuteLam_msrPermuteLam, Equiv.swap_mul_self, Equiv.Perm.one_def, msrPermuteLam_refl]

/-- Action of `msrPermuteLam (Equiv.swap i j)` on group `i`. -/
theorem msrPermuteLam_swap_left {F : Type*} {w : ℕ} (i j : Fin w) (lam : Fin (6 * w) → F)
    {m : ℕ} (hm : m < 6) :
    msrPermuteLam (Equiv.swap i j) lam ⟨6 * i.1 + m, by omega⟩ = lam ⟨6 * j.1 + m, by omega⟩ := by
  rw [msrPermuteLam_six_mul_add _ _ _ hm]; congr 1; apply Fin.ext; simp [Equiv.swap_apply_left]

/-- Action of `msrPermuteLam (Equiv.swap i j)` on group `j`. -/
theorem msrPermuteLam_swap_right {F : Type*} {w : ℕ} (i j : Fin w) (lam : Fin (6 * w) → F)
    {m : ℕ} (hm : m < 6) :
    msrPermuteLam (Equiv.swap i j) lam ⟨6 * j.1 + m, by omega⟩ = lam ⟨6 * i.1 + m, by omega⟩ := by
  rw [msrPermuteLam_six_mul_add _ _ _ hm]; congr 1; apply Fin.ext; simp [Equiv.swap_apply_right]

/-- Action of `msrPermuteLam (Equiv.swap i j)` on groups `s ≠ i, j`. -/
theorem msrPermuteLam_swap_of_ne {F : Type*} {w : ℕ} {i j s : Fin w} (hsi : s ≠ i)
    (hsj : s ≠ j) (lam : Fin (6 * w) → F) {m : ℕ} (hm : m < 6) :
    msrPermuteLam (Equiv.swap i j) lam ⟨6 * s.1 + m, by omega⟩ = lam ⟨6 * s.1 + m, by omega⟩ := by
  rw [msrPermuteLam_six_mul_add _ _ _ hm]
  congr 1; apply Fin.ext; simp [Equiv.swap_apply_of_ne_of_ne hsi hsj]

/-- `msrPermuteLam σ lam` is injective if and only if `lam` is injective. -/
theorem msrPermuteLam_injective_iff {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) :
    Function.Injective (msrPermuteLam σ lam) ↔ Function.Injective lam :=
  @Equiv.injective_comp _ _ _ (msrLamPerm σ) lam

/-- Permuting `lam` by a group permutation preserves injectivity. -/
theorem msrPermuteLam_injective {F : Type*} {w : ℕ} (σ : Equiv.Perm (Fin w))
    {lam : Fin (6 * w) → F} (hlam : Function.Injective lam) :
    Function.Injective (msrPermuteLam σ lam) :=
  (msrPermuteLam_injective_iff σ lam).mpr hlam

/-- Group permutation transports `msrGamma` covariantly along `σ`. -/
theorem msrGamma_msrPermuteLam {F : Type*} [Field F] {w : ℕ} (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) (i : Fin w) (b : Bool) :
    msrGamma (msrPermuteLam σ lam) i b = msrGamma lam (σ i) b := by
  rw [msrGamma_def, msrGamma_def]
  have hb1 : msrPermuteLam σ lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ =
      lam ⟨6 * (σ i).1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ := by
    have h1 : 1 + b.toNat < 6 := by cases b <;> decide
    simpa [Nat.add_assoc] using msrPermuteLam_six_mul_add σ lam i h1
  have h0 := msrPermuteLam_six_mul_add σ lam i (m := 0) (by decide)
  have h3 := msrPermuteLam_six_mul_add σ lam i (m := 3) (by decide)
  have h4 := msrPermuteLam_six_mul_add σ lam i (m := 4) (by decide)
  have h5 := msrPermuteLam_six_mul_add σ lam i (m := 5) (by decide)
  simp only [add_zero] at h0; rw [hb1, h0, h3, h4, h5]

private lemma msrBlockVec_permute_aux {F : Type*} [CommRing F] {w : ℕ} (r : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) (i : Fin w) {m : ℕ} (hm : m < 3)
    (a b : Fin (2 ^ w)) :
    msrBlockVec w r (msrPermuteLam σ lam) ⟨3 * i.1 + m, by have := i.2; omega⟩ a b =
      msrBlockVec w r lam ⟨3 * (σ i).1 + m, by have := (σ i).2; omega⟩
        (msrBitPermEquiv σ.symm a) (msrBitPermEquiv σ.symm b) := by
  have hab : (a = b) ↔ (msrBitPermEquiv σ.symm a = msrBitPermEquiv σ.symm b) :=
    ((msrBitPermEquiv σ.symm).injective.eq_iff).symm
  have hai : msrBitAt w a i = msrBitAt w (msrBitPermEquiv σ.symm a) (σ i) := by simp
  have hbi : msrBitAt w b i = msrBitAt w (msrBitPermEquiv σ.symm b) (σ i) := by simp
  have hother : (∀ k ≠ i, msrBitAt w a k = msrBitAt w b k) ↔
      (∀ j ≠ σ i, msrBitAt w (msrBitPermEquiv σ.symm a) j =
        msrBitAt w (msrBitPermEquiv σ.symm b) j) := by
    constructor
    · intro h j hj
      exact by simpa using h (σ.symm j) fun heq ↦ hj (by rw [← heq, Equiv.apply_symm_apply])
    · intro h k hk; simpa using h (σ k) (σ.injective.ne hk)
  have hlam : ∀ {t : ℕ} (ht : t < 6),
      msrPermuteLam σ lam ⟨6 * i.1 + t, by omega⟩ = lam ⟨6 * (σ i).1 + t, by omega⟩ :=
    fun ht ↦ msrPermuteLam_six_mul_add σ lam i ht
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [add_zero]; rw [msrBlockVec_three_mul, msrBlockVec_three_mul]
    have hl0 : msrPermuteLam σ lam ⟨6 * i.1, by omega⟩ = lam ⟨6 * (σ i).1, by omega⟩ := by
      simpa only [add_zero] using hlam (t := 0) (by decide)
    have hl1 := hlam (t := 1) (by decide)
    have hlb := hlam (Nat.lt_trans (msrBitAt w a i).toNat_lt (by decide))
    simp_rw [hl0, hl1, hlb, hab, hai, hbi, hother]
  · rw [msrBlockVec_three_mul_add_one, msrBlockVec_three_mul_add_one]
    have hl2 := hlam (t := 2) (by decide); have hl3 := hlam (t := 3) (by decide)
    have hlb := hlam (t := 2 + (msrBitAt w a i).toNat)
      (by have := (msrBitAt w a i).toNat_lt; omega)
    simp only [← Nat.add_assoc] at hlb
    simp_rw [hl2, hl3, hlb, hab, hai, hbi, hother]
  · rw [msrBlockVec_three_mul_add_two, msrBlockVec_three_mul_add_two]
    have hlb := hlam (t := 4 + (msrBitAt w a i).toNat)
      (by have := (msrBitAt w a i).toNat_lt; omega)
    simp only [← Nat.add_assoc] at hlb
    simp_rw [hlb, hab, hai]

/-- Group-exchange invariance of `msrBlockVec`: permuting `lam` by `σ` acts on `msrBlockVec` by
relabelling nodes via `msrNodePerm σ` and subpacket bits via `msrBitPermEquiv σ.symm`. -/
theorem msrBlockVec_permute {F : Type*} [CommRing F] {w : ℕ} (r : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) (p : Fin (3 * w)) (a b : Fin (2 ^ w)) :
    msrBlockVec w r (msrPermuteLam σ lam) p a b =
      msrBlockVec w r lam (msrNodePerm σ p) (msrBitPermEquiv σ.symm a)
        (msrBitPermEquiv σ.symm b) := by
  obtain ⟨i, m, hm, rfl⟩ : ∃ (i : Fin w) (m : ℕ) (hm : m < 3),
      p = ⟨3 * i.1 + m, by have := i.2; omega⟩ :=
    ⟨⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩, p.1 % 3, Nat.mod_lt _ (by decide),
      Fin.ext (by dsimp; omega)⟩
  rw [msrNodePerm_three_mul_add σ i hm]
  exact msrBlockVec_permute_aux r σ lam i hm a b

/-- Group-exchange equivalence for `msrCode`. -/
theorem msrCode_permute {F : Type*} [Field F] {w : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) :
    msrCode w r (msrPermuteLam σ lam) =
      (msrCode w r lam).map
        (arrayEquiv F (msrNodePerm σ) (msrBitPermEquiv σ.symm)).toLinearMap := by
  let eν := msrNodePerm σ; let eα := msrBitPermEquiv σ.symm
  let eρ : Fin (2 ^ w) × Fin r ≃ Fin (2 ^ w) × Fin r := eα.prodCongr (Equiv.refl (Fin r))
  have hmat : msrParityMatrix w r (msrPermuteLam σ lam) =
      ((msrParityMatrix w r lam).submatrix id (eν.prodCongr eα)).submatrix eρ id := by
    ext ⟨a, k⟩ ⟨p, b⟩
    simp only [msrParityMatrix_apply, Matrix.submatrix_apply, id_eq, Equiv.prodCongr_apply,
      Prod.map_apply]
    exact congrFun (msrBlockVec_permute r σ lam p a b) k
  rw [msrCode_def, msrCode_def, hmat, arrayCheckedBy_submatrix_row_equiv,
    arrayCheckedBy_submatrix_prodCongr]

/-- Swap equivalence for `msrCode` under a single group swap `P_{i ↔ j}`. -/
theorem msrCode_swap {F : Type*} [Field F] {w : ℕ} (r : ℕ) (i j : Fin w)
    (lam : Fin (6 * w) → F) :
    msrCode w r (msrPermuteLam (Equiv.swap i j) lam) =
      (msrCode w r lam).map
        (arrayEquiv F (msrNodePerm (Equiv.swap i j))
          (msrBitPermEquiv (Equiv.swap i j))).toLinearMap := by
  simpa [Equiv.symm_swap] using msrCode_permute r (Equiv.swap i j) lam

/-- Group-exchange equivalence for `hybridCode`. -/
theorem hybridCode_permute {F : Type*} [Field F] {w : ℕ} (h s : ℕ) (σ : Equiv.Perm (Fin w))
    (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) :
    hybridCode w h s (msrPermuteLam σ lam) μ coeff =
      (hybridCode w h s lam μ coeff).map
        (arrayEquiv F ((msrNodePerm σ).sumCongr (Equiv.refl (Fin s)))
          (msrBitPermEquiv σ.symm)).toLinearMap := by
  let eν := (msrNodePerm σ).sumCongr (Equiv.refl (Fin s)); let eα := msrBitPermEquiv σ.symm
  let eρ : Fin (2 ^ w) × Fin h ≃ Fin (2 ^ w) × Fin h := eα.prodCongr (Equiv.refl (Fin h))
  have hmat : hybridParityMatrix w h s (msrPermuteLam σ lam) μ coeff =
      ((hybridParityMatrix w h s lam μ coeff).submatrix id (eν.prodCongr eα)).submatrix
        eρ id := by
    ext ⟨a, k⟩ ⟨q, b⟩
    cases q with
    | inl p =>
      simp only [hybridParityMatrix_apply_inl, Matrix.submatrix_apply, id_eq,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply, eν, eα, eρ]
      exact congrFun (msrBlockVec_permute h σ lam p a b) k
    | inr t =>
      simp only [hybridParityMatrix_apply_inr, Matrix.submatrix_apply, id_eq,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.refl_apply, eν, eα, eρ]
      simp
  rw [hybridCode_def, hybridCode_def, hmat, arrayCheckedBy_submatrix_row_equiv,
    arrayCheckedBy_submatrix_prodCongr]

/-- `IsMDSArrayCode` is preserved under group permutations of `lam`. -/
theorem isMDSArrayCode_msrCode_permute_iff {F : Type*} [Field F] {w : ℕ} (r k : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) :
    IsMDSArrayCode (msrCode w r (msrPermuteLam σ lam)) k ↔ IsMDSArrayCode (msrCode w r lam) k :=
  by rw [msrCode_permute, isMDSArrayCode_map_arrayEquiv]

/-- `IsMSRCode` is preserved under group permutations of `lam`. -/
theorem isMSRCode_msrCode_permute_iff {F : Type*} [Field F] {w : ℕ} (r k d : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) :
    IsMSRCode (msrCode w r (msrPermuteLam σ lam)) k d ↔ IsMSRCode (msrCode w r lam) k d :=
  by rw [msrCode_permute, isMSRCode_map_arrayEquiv]

/-- `IsMDSArrayCode` is preserved under group permutations on `hybridCode`. -/
theorem isMDSArrayCode_hybridCode_permute_iff {F : Type*} [Field F] {w : ℕ} (h s k : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) :
    IsMDSArrayCode (hybridCode w h s (msrPermuteLam σ lam) μ coeff) k ↔
      IsMDSArrayCode (hybridCode w h s lam μ coeff) k :=
  by rw [hybridCode_permute, isMDSArrayCode_map_arrayEquiv]

/-- `IsMSRCode` is preserved under group permutations on `hybridCode`. -/
theorem isMSRCode_hybridCode_permute_iff {F : Type*} [Field F] {w : ℕ} (h s k d : ℕ)
    (σ : Equiv.Perm (Fin w)) (lam : Fin (6 * w) → F) (μ coeff : Fin s → F) :
    IsMSRCode (hybridCode w h s (msrPermuteLam σ lam) μ coeff) k d ↔
      IsMSRCode (hybridCode w h s lam μ coeff) k d :=
  by rw [hybridCode_permute, isMSRCode_map_arrayEquiv]

/-- Canonical erasure pattern `\mathcal{F}(\vec{z})` of type `z : Fin 7 → ℕ` on `Fin (3 * w)`. -/
def msrCanonicalSet {w : ℕ} (z : Fin 7 → ℕ) : Set (Fin (3 * w)) :=
  { p |
    let j := p.1 / 3; let m := p.1 % 3
    (j < z 0) ∨ (z 0 ≤ j ∧ j < z 0 + z 1 ∧ (m = 0 ∨ m = 1)) ∨
    (z 0 + z 1 ≤ j ∧ j < z 0 + z 1 + z 2 ∧ (m = 0 ∨ m = 2)) ∨
    (z 0 + z 1 + z 2 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 ∧ (m = 1 ∨ m = 2)) ∨
    (z 0 + z 1 + z 2 + z 3 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 ∧ m = 0) ∨
    (z 0 + z 1 + z 2 + z 3 + z 4 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ∧ m = 1) ∨
    (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ≤ j ∧
      j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ∧ m = 2) }

/-- Unfolding identity for `msrCanonicalSet`. -/
theorem msrCanonicalSet_def {w : ℕ} (z : Fin 7 → ℕ) :
    msrCanonicalSet (w := w) z =
      { p |
        let j := p.1 / 3; let m := p.1 % 3
        (j < z 0) ∨ (z 0 ≤ j ∧ j < z 0 + z 1 ∧ (m = 0 ∨ m = 1)) ∨
        (z 0 + z 1 ≤ j ∧ j < z 0 + z 1 + z 2 ∧ (m = 0 ∨ m = 2)) ∨
        (z 0 + z 1 + z 2 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 ∧ (m = 1 ∨ m = 2)) ∨
        (z 0 + z 1 + z 2 + z 3 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 ∧ m = 0) ∨
        (z 0 + z 1 + z 2 + z 3 + z 4 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ∧ m = 1) ∨
        (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ≤ j ∧
          j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ∧ m = 2) } := rfl

@[simp, grind =]
theorem mem_msrCanonicalSet_iff {w : ℕ} (z : Fin 7 → ℕ) (p : Fin (3 * w)) :
    p ∈ msrCanonicalSet z ↔
      let j := p.1 / 3; let m := p.1 % 3
      (j < z 0) ∨ (z 0 ≤ j ∧ j < z 0 + z 1 ∧ (m = 0 ∨ m = 1)) ∨
      (z 0 + z 1 ≤ j ∧ j < z 0 + z 1 + z 2 ∧ (m = 0 ∨ m = 2)) ∨
      (z 0 + z 1 + z 2 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 ∧ (m = 1 ∨ m = 2)) ∨
      (z 0 + z 1 + z 2 + z 3 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 ∧ m = 0) ∨
      (z 0 + z 1 + z 2 + z 3 + z 4 ≤ j ∧ j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ∧ m = 1) ∨
      (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ≤ j ∧
        j < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ∧ m = 2) := Iff.rfl

private lemma card_filter_fin_Ico {w a b : ℕ} (hb : b ≤ w) :
    (Finset.univ.filter fun j : Fin w ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  classical
  have hbij : (Finset.univ.filter fun j : Fin w ↦ a ≤ j.1 ∧ j.1 < b).card =
      (Finset.Ico a b).card :=
    Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_filter_three_Ico {w a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (hb₁ : b₁ ≤ a₂) (hb₂ : b₂ ≤ a₃) (hb₃ : b₃ ≤ w) :
    (Finset.univ.filter fun j : Fin w ↦
      (a₁ ≤ j.1 ∧ j.1 < b₁) ∨ (a₂ ≤ j.1 ∧ j.1 < b₂) ∨ (a₃ ≤ j.1 ∧ j.1 < b₃)).card =
      (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) := by
  classical
  rw [Finset.filter_or, Finset.filter_or, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · rw [card_filter_fin_Ico (by omega), card_filter_fin_Ico (by omega),
      card_filter_fin_Ico hb₃, add_assoc]
  · exact Finset.disjoint_filter.mpr fun j _ ⟨_, hj1⟩ ⟨hj2, _⟩ ↦ by omega
  · exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr fun j _ ⟨_, hj1⟩ ⟨hj2, _⟩ ↦ by omega,
       Finset.disjoint_filter.mpr fun j _ ⟨_, hj1⟩ ⟨hj2, _⟩ ↦ by omega⟩

/-- Cardinality of the canonical erasure pattern `msrCanonicalSet z` when `∑ t, z t ≤ w`. -/
theorem ncard_msrCanonicalSet {w : ℕ} {z : Fin 7 → ℕ}
    (hz : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ≤ w) :
    (msrCanonicalSet (w := w) z).ncard =
      3 * z 0 + 2 * z 1 + 2 * z 2 + 2 * z 3 + z 4 + z 5 + z 6 := by
  classical
  let e : Fin w × Fin 3 ≃ Fin (3 * w) :=
    { toFun := fun (j, m) ↦ ⟨3 * j.1 + m.1, by omega⟩
      invFun := fun p ↦ (⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩, ⟨p.1 % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun (j, m) ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
      right_inv := fun p ↦ Fin.ext (by dsimp; omega) }
  let S : Finset (Fin w × Fin 3) := Finset.univ.filter fun jm ↦ e jm ∈ msrCanonicalSet z
  have hcard : (msrCanonicalSet (w := w) z).ncard = S.card := by
    have himg : (S.image e : Set (Fin (3 * w))) = msrCanonicalSet z := by
      ext p; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨jm, hjm, hje⟩ ↦ hje ▸ hjm,
        fun hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ e.injective]
  have hS_split : S.card =
      (Finset.univ.filter fun j : Fin w ↦ e (j, 0) ∈ msrCanonicalSet z).card +
      (Finset.univ.filter fun j : Fin w ↦ e (j, 1) ∈ msrCanonicalSet z).card +
      (Finset.univ.filter fun j : Fin w ↦ e (j, 2) ∈ msrCanonicalSet z).card := by
    have heq : S =
        (Finset.univ.filter (fun j : Fin w ↦ e (j, 0) ∈ msrCanonicalSet z)).image (·, 0) ∪
        ((Finset.univ.filter (fun j : Fin w ↦ e (j, 1) ∈ msrCanonicalSet z)).image (·, 1) ∪
         (Finset.univ.filter (fun j : Fin w ↦ e (j, 2) ∈ msrCanonicalSet z)).image (·, 2)) := by
      ext ⟨j, m⟩; fin_cases m <;> simp [S]
    rw [heq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1),
        add_assoc]
    · simp [Finset.disjoint_left]
    · simp [Finset.disjoint_left]
  have h0 : (Finset.univ.filter fun j : Fin w ↦ e (j, 0) ∈ msrCanonicalSet z).card =
      z 0 + z 1 + z 2 + z 4 := by
    have hm : ∀ j : Fin w, e (j, 0) ∈ msrCanonicalSet z ↔ (0 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2) ∨
        (z 0 + z 1 + z 2 + z 3 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3 + z 4) := by
      intro j; simp [e, mem_msrCanonicalSet_iff]; omega
    simp_rw [hm, Finset.filter_or]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega),
      card_filter_fin_Ico (by omega), card_filter_fin_Ico (by omega)]
    omega
  have h1 : (Finset.univ.filter fun j : Fin w ↦ e (j, 1) ∈ msrCanonicalSet z).card =
      z 0 + z 1 + z 3 + z 5 := by
    have hm : ∀ j : Fin w, e (j, 1) ∈ msrCanonicalSet z ↔ (0 ≤ j.1 ∧ j.1 < z 0 + z 1) ∨
        (z 0 + z 1 + z 2 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3) ∨
        (z 0 + z 1 + z 2 + z 3 + z 4 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3 + z 4 + z 5) := by
      intro j; simp [e, mem_msrCanonicalSet_iff]; omega
    simp_rw [hm]
    rw [card_filter_three_Ico (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have h2 : (Finset.univ.filter fun j : Fin w ↦ e (j, 2) ∈ msrCanonicalSet z).card =
      z 0 + z 2 + z 3 + z 6 := by
    have hm : ∀ j : Fin w, e (j, 2) ∈ msrCanonicalSet z ↔ (0 ≤ j.1 ∧ j.1 < z 0) ∨
        (z 0 + z 1 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3) ∨
        (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ≤ j.1 ∧
          j.1 < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6) := by
      intro j; simp [e, mem_msrCanonicalSet_iff]; omega
    simp_rw [hm]
    rw [card_filter_three_Ico (by omega) (by omega) (by omega) (by omega) hz]
    omega
  rw [hcard, hS_split, h0, h1, h2]; omega

private lemma monotone_fibers_lt_iff {w : ℕ} {g : Fin w → Fin 8} (hg : Monotone g)
    (u : Fin 8) (i : Fin w) :
    g i < u ↔ i.1 < (Finset.univ.filter fun j : Fin w ↦ g j < u).card := by
  set S := Finset.univ.filter fun j : Fin w ↦ g j < u
  constructor
  · intro hi
    have hcard := Finset.card_le_card (s := Finset.Iic i) (t := S) fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_lt (hg (Finset.mem_Iic.mp hk)) hi⟩
    rwa [Fin.card_Iic] at hcard
  · intro hi; by_contra hnot; have hge : u ≤ g i := not_lt.mp hnot
    have hcard := Finset.card_le_card (s := S) (t := Finset.Iio i) fun k hk ↦ by
      rw [Finset.mem_Iio]; by_contra hki
      exact absurd (lt_of_le_of_lt (le_trans hge (hg (not_lt.mp hki)))
        (Finset.mem_filter.mp hk).2) (lt_irrefl _)
    rw [Fin.card_Iio] at hcard; omega

private lemma monotone_fibers_eq_iff {w : ℕ} {g : Fin w → Fin 8} (hg : Monotone g)
    (t : Fin 7) (i : Fin w) :
    g i = t.castSucc ↔
      (∑ u ∈ Finset.Iio t.castSucc, (Finset.univ.filter fun j : Fin w ↦ g j = u).card) ≤ i.1 ∧
      i.1 < (∑ u ∈ Finset.Iio t.succ, (Finset.univ.filter fun j : Fin w ↦ g j = u).card) := by
  have heq : (g i = t.castSucc) ↔ ¬ (g i < t.castSucc) ∧ g i < t.succ := by
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have hfilter : ∀ v : Fin 8, (Finset.univ.filter fun j : Fin w ↦ g j < v).card =
      ∑ u : Fin 8, if u < v then (Finset.univ.filter fun j : Fin w ↦ g j = u).card else 0 := by
    intro v
    have hpart := Finset.card_eq_sum_card_fiberwise (f := g)
      (s := Finset.univ.filter fun j : Fin w ↦ g j < v) (t := Finset.univ.filter (· < v))
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    rw [hpart, ← Finset.sum_filter]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hu).2, h⟩⟩
  have hIio : ∀ v : Fin 8, (∑ u ∈ Finset.Iio v, (Finset.univ.filter fun j : Fin w ↦ g j = u).card) =
      ∑ u : Fin 8, if u < v then (Finset.univ.filter fun j : Fin w ↦ g j = u).card else 0 := by
    intro v; rw [← Finset.sum_filter]; congr 1; ext u; simp
  rw [heq, monotone_fibers_lt_iff hg t.castSucc i, monotone_fibers_lt_iff hg t.succ i,
    hfilter t.castSucc, hfilter t.succ, hIio t.castSucc, hIio t.succ, not_lt]

/-- Any erasure set `Fset : Set (Fin (3 * w))` can be transported by a group permutation
`σ : Equiv.Perm (Fin w)` to the canonical erasure pattern `msrCanonicalSet z` of the same
type and cardinality. -/
theorem exists_groupPerm_swap_canonical {w : ℕ} (Fset : Set (Fin (3 * w))) :
    ∃ (σ : Equiv.Perm (Fin w)) (z : Fin 7 → ℕ),
      z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ≤ w ∧
      3 * z 0 + 2 * z 1 + 2 * z 2 + 2 * z 3 + z 4 + z 5 + z 6 = Fset.ncard ∧
      (msrNodePerm σ) ⁻¹' Fset = msrCanonicalSet z := by
  classical
  let tag : Fin w → Fin 8 := fun i ↦
    if (⟨3 * i.1, by omega⟩ : Fin (3 * w)) ∈ Fset then
      if (⟨3 * i.1 + 1, by omega⟩ : Fin (3 * w)) ∈ Fset then
        if (⟨3 * i.1 + 2, by omega⟩ : Fin (3 * w)) ∈ Fset then 0 else 1
      else if (⟨3 * i.1 + 2, by omega⟩ : Fin (3 * w)) ∈ Fset then 2 else 4
    else
      if (⟨3 * i.1 + 1, by omega⟩ : Fin (3 * w)) ∈ Fset then
        if (⟨3 * i.1 + 2, by omega⟩ : Fin (3 * w)) ∈ Fset then 3 else 5
      else if (⟨3 * i.1 + 2, by omega⟩ : Fin (3 * w)) ∈ Fset then 6 else 7
  let σ := Tuple.sort tag; let g := tag ∘ σ
  have hg : Monotone g := Tuple.monotone_sort tag
  let cnt : Fin 8 → ℕ := fun t ↦ (Finset.univ.filter fun i : Fin w ↦ g i = t).card
  let z : Fin 7 → ℕ := fun t ↦ cnt t.castSucc
  have hz_le : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 ≤ w := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := Finset.univ) fun i _ ↦ Finset.mem_univ (g i)
    have h8 : cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 + cnt 5 + cnt 6 + cnt 7 = w := by
      simpa [cnt, Fin.sum_univ_eight] using hpart.symm
    have hzz : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 =
        cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 + cnt 5 + cnt 6 := by simp [z]
    omega
  have heq_set : (msrNodePerm σ) ⁻¹' Fset = msrCanonicalSet z := by
    ext p; rw [Set.mem_preimage, mem_msrCanonicalSet_iff]
    let j : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩; let m : ℕ := p.1 % 3
    have hm_lt : m < 3 := Nat.mod_lt p.1 (by decide)
    have hperm_p : msrNodePerm σ p = ⟨3 * (σ j).1 + m, by omega⟩ := by
      apply Fin.ext; rw [msrNodePerm_apply]
    have hsum_Iio : ∀ v : Fin 8, (∑ u ∈ Finset.Iio v, cnt u) =
        ∑ u : Fin 8, if u < v then cnt u else 0 := fun v ↦ by
      rw [← Finset.sum_filter]; congr 1; ext u; simp
    have hg0 : g j = 0 ↔ j.1 < z 0 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt] using monotone_fibers_eq_iff hg 0 j
    have hg1 : g j = 1 ↔ z 0 ≤ j.1 ∧ j.1 < z 0 + z 1 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt] using monotone_fibers_eq_iff hg 1 j
    have hg2 : g j = 2 ↔ z 0 + z 1 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt, add_assoc] using monotone_fibers_eq_iff hg 2 j
    have hg3 : g j = 3 ↔ z 0 + z 1 + z 2 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt, add_assoc] using monotone_fibers_eq_iff hg 3 j
    have hg4 : g j = 4 ↔ z 0 + z 1 + z 2 + z 3 ≤ j.1 ∧ j.1 < z 0 + z 1 + z 2 + z 3 + z 4 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt, add_assoc] using monotone_fibers_eq_iff hg 4 j
    have hg5 : g j = 5 ↔ z 0 + z 1 + z 2 + z 3 + z 4 ≤ j.1 ∧
        j.1 < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt, add_assoc] using monotone_fibers_eq_iff hg 5 j
    have hg6 : g j = 6 ↔ z 0 + z 1 + z 2 + z 3 + z 4 + z 5 ≤ j.1 ∧
        j.1 < z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 := by
      simpa [hsum_Iio, Fin.sum_univ_eight, z, cnt, add_assoc] using monotone_fibers_eq_iff hg 6 j
    have htag0 : (⟨3 * (σ j).1, by omega⟩ : Fin (3 * w)) ∈ Fset ↔
        g j = 0 ∨ g j = 1 ∨ g j = 2 ∨ g j = 4 := by dsimp [g, tag]; split_ifs <;> simp [*]
    have htag1 : (⟨3 * (σ j).1 + 1, by omega⟩ : Fin (3 * w)) ∈ Fset ↔
        g j = 0 ∨ g j = 1 ∨ g j = 3 ∨ g j = 5 := by dsimp [g, tag]; split_ifs <;> simp [*]
    have htag2 : (⟨3 * (σ j).1 + 2, by omega⟩ : Fin (3 * w)) ∈ Fset ↔
        g j = 0 ∨ g j = 2 ∨ g j = 3 ∨ g j = 6 := by dsimp [g, tag]; split_ifs <;> simp [*]
    rw [hperm_p]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with hm | hm | hm
    · change (⟨3 * (σ j).1 + m, _⟩ : Fin (3 * w)) ∈ Fset ↔ _
      rw [show (⟨3 * (σ j).1 + m, by omega⟩ : Fin (3 * w)) = ⟨3 * (σ j).1, by omega⟩ from
        Fin.ext (by simp [hm]), htag0, hg0, hg1, hg2, hg4]; simp [j, show p.1 % 3 = 0 from hm]
    · change (⟨3 * (σ j).1 + m, _⟩ : Fin (3 * w)) ∈ Fset ↔ _
      rw [show (⟨3 * (σ j).1 + m, by omega⟩ : Fin (3 * w)) = ⟨3 * (σ j).1 + 1, by omega⟩ from
        Fin.ext (by simp [hm]), htag1, hg0, hg1, hg3, hg5]; simp [j, show p.1 % 3 = 1 from hm]
    · change (⟨3 * (σ j).1 + m, _⟩ : Fin (3 * w)) ∈ Fset ↔ _
      rw [show (⟨3 * (σ j).1 + m, by omega⟩ : Fin (3 * w)) = ⟨3 * (σ j).1 + 2, by omega⟩ from
        Fin.ext (by simp [hm]), htag2, hg0, hg2, hg3, hg6]; simp [j, show p.1 % 3 = 2 from hm]
  have hncard : 3 * z 0 + 2 * z 1 + 2 * z 2 + 2 * z 3 + z 4 + z 5 + z 6 = Fset.ncard := by
    rw [← ncard_msrCanonicalSet hz_le, ← heq_set, ← Equiv.image_symm_eq_preimage,
      Set.ncard_image_of_injective _ (msrNodePerm σ).symm.injective]
  exact ⟨σ, z, hz_le, hncard, heq_set⟩

/-- Any node `p : Fin (3 * w)` can be moved to group `0` by swapping group `p.1 / 3` with
group `0`. -/
theorem exists_groupPerm_swap_first {w : ℕ} (p : Fin (3 * w)) :
    ∃ σ : Equiv.Perm (Fin w),
      (msrNodePerm σ).symm p = ⟨p.1 % 3, by have := p.2; omega⟩ := by
  have hw : 0 < w := by have := p.2; omega
  let i : Fin w := ⟨p.1 / 3, Nat.div_lt_of_lt_mul p.2⟩
  refine ⟨Equiv.swap i ⟨0, hw⟩, ?_⟩
  rw [msrNodePerm_symm, Equiv.symm_swap]
  have hp_eq : p = ⟨3 * i.1 + p.1 % 3, by omega⟩ := Fin.ext (by dsimp [i]; omega)
  rw [hp_eq, msrNodePerm_swap_left i ⟨0, hw⟩ (Nat.mod_lt p.1 (by decide))]; simp

end GroupPermutation

/-! ### Concrete `(9, 5)` example (`Section \ref{example}`) and non-divisible shortening -/

section ConcreteExampleAndShortening

private lemma msrBitAt_three_zero (a : Fin 8) : msrBitAt 3 a 0 = decide (a.1 % 2 = 1) := by
  fin_cases a <;> decide
private lemma msrBitAt_three_one (a : Fin 8) : msrBitAt 3 a 1 = decide ((a.1 / 2) % 2 = 1) := by
  fin_cases a <;> decide
private lemma msrBitAt_three_two (a : Fin 8) : msrBitAt 3 a 2 = decide (4 ≤ a.1) := by
  fin_cases a <;> decide
private lemma bool_toNat_decide (P : Prop) [Decidable P] :
    (decide P).toNat = if P then 1 else 0 := by split_ifs <;> simp [*]

/-- Explicit block matrix `A_0` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_0 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 0 a b = if a = b then vandermondeCol 4 (lam ⟨a.1 % 2, by omega⟩)
      else if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then
        vandermondeCol 4 (lam 0) - vandermondeCol 4 (lam 1)
      else 0 := by
  rw [show (0 : Fin 9) = ⟨3 * (0 : Fin 3).1, by omega⟩ from rfl, msrBlockVec_three_mul]
  simp_rw [msrBitAt_partner_false_true_iff_val_eq]
  simp only [msrBitAt_three_zero, Fin.val_zero, pow_zero, decide_eq_false_iff_not,
    bool_toNat_decide]
  by_cases hab : a = b
  · simp [hab, show (if b.1 % 2 = 1 then 1 else 0) = b.1 % 2 by split_ifs <;> omega]
  · simp [hab, show a.1 % 2 ≠ 1 ↔ a.1 % 2 = 0 by omega]

/-- Explicit block matrix `A_1` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_1 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 1 a b = if a = b then vandermondeCol 4 (lam ⟨2 + a.1 % 2, by omega⟩)
      else if a.1 % 2 = 1 ∧ b.1 + 1 = a.1 then
        vandermondeCol 4 (lam 3) - vandermondeCol 4 (lam 2)
      else 0 := by
  rw [show (1 : Fin 9) = ⟨3 * (0 : Fin 3).1 + 1, by omega⟩ from rfl, msrBlockVec_three_mul_add_one]
  simp_rw [msrBitAt_partner_true_false_iff_val_eq]
  simp only [msrBitAt_three_zero, Fin.val_zero, pow_zero, decide_eq_true_eq, bool_toNat_decide]
  by_cases hab : a = b
  · simp [hab, show 2 + (if b.1 % 2 = 1 then 1 else 0) = 2 + b.1 % 2 by split_ifs <;> omega]
  · simp [hab]

/-- Explicit block matrix `A_2` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_2 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 2 a b =
      if a = b then vandermondeCol 4 (lam ⟨4 + a.1 % 2, by omega⟩) else 0 := by
  rw [show (2 : Fin 9) = ⟨3 * (0 : Fin 3).1 + 2, by omega⟩ from rfl, msrBlockVec_three_mul_add_two]
  simp [msrBitAt_three_zero, bool_toNat_decide,
    show 4 + (if a.1 % 2 = 1 then 1 else 0) = 4 + a.1 % 2 by split_ifs <;> omega]

/-- Explicit block matrix `A_3` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_3 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 3 a b =
      if a = b then vandermondeCol 4 (lam ⟨6 + (a.1 / 2) % 2, by omega⟩)
      else if (a.1 / 2) % 2 = 0 ∧ b.1 = a.1 + 2 then
        vandermondeCol 4 (lam 6) - vandermondeCol 4 (lam 7)
      else 0 := by
  rw [show (3 : Fin 9) = ⟨3 * (1 : Fin 3).1, by omega⟩ from rfl, msrBlockVec_three_mul]
  simp_rw [msrBitAt_partner_false_true_iff_val_eq]
  simp only [msrBitAt_three_one, Fin.val_one, pow_one, decide_eq_false_iff_not, bool_toNat_decide]
  by_cases hab : a = b
  · simp [hab, show 6 + (if (b.1 / 2) % 2 = 1 then 1 else 0) = 6 + (b.1 / 2) % 2 by
      split_ifs <;> omega]
  · simp [hab, show (a.1 / 2) % 2 ≠ 1 ↔ (a.1 / 2) % 2 = 0 by omega]

/-- Explicit block matrix `A_4` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_4 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 4 a b =
      if a = b then vandermondeCol 4 (lam ⟨8 + (a.1 / 2) % 2, by omega⟩)
      else if (a.1 / 2) % 2 = 1 ∧ b.1 + 2 = a.1 then
        vandermondeCol 4 (lam 9) - vandermondeCol 4 (lam 8)
      else 0 := by
  rw [show (4 : Fin 9) = ⟨3 * (1 : Fin 3).1 + 1, by omega⟩ from rfl, msrBlockVec_three_mul_add_one]
  simp_rw [msrBitAt_partner_true_false_iff_val_eq]
  simp only [msrBitAt_three_one, Fin.val_one, pow_one, decide_eq_true_eq, bool_toNat_decide]
  by_cases hab : a = b <;>
    simp [hab, show 8 + (if (b.1 / 2) % 2 = 1 then 1 else 0) = 8 + (b.1 / 2) % 2 by
      split_ifs <;> omega]

/-- Explicit block matrix `A_5` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_5 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 5 a b =
      if a = b then vandermondeCol 4 (lam ⟨10 + (a.1 / 2) % 2, by omega⟩) else 0 := by
  rw [show (5 : Fin 9) = ⟨3 * (1 : Fin 3).1 + 2, by omega⟩ from rfl, msrBlockVec_three_mul_add_two]
  simp [msrBitAt_three_one, bool_toNat_decide,
    show 10 + (if (a.1 / 2) % 2 = 1 then 1 else 0) = 10 + (a.1 / 2) % 2 by split_ifs <;> omega]

/-- Explicit block matrix `A_6` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_6 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 6 a b = if a = b then vandermondeCol 4 (lam ⟨12 + a.1 / 4, by omega⟩)
      else if a.1 < 4 ∧ b.1 = a.1 + 4 then
        vandermondeCol 4 (lam 12) - vandermondeCol 4 (lam 13)
      else 0 := by
  rw [show (6 : Fin 9) = ⟨3 * (2 : Fin 3).1, by omega⟩ from rfl, msrBlockVec_three_mul]
  simp_rw [msrBitAt_partner_false_true_iff_val_eq]
  simp only [msrBitAt_three_two, Fin.val_two, Nat.reducePow, decide_eq_false_iff_not, not_le,
    bool_toNat_decide]
  by_cases hab : a = b <;>
    simp [hab, show 12 + (if 4 ≤ b.1 then 1 else 0) = 12 + b.1 / 4 by split_ifs <;> omega]

/-- Explicit block matrix `A_7` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_7 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 7 a b = if a = b then vandermondeCol 4 (lam ⟨14 + a.1 / 4, by omega⟩)
      else if 4 ≤ a.1 ∧ b.1 + 4 = a.1 then
        vandermondeCol 4 (lam 15) - vandermondeCol 4 (lam 14)
      else 0 := by
  rw [show (7 : Fin 9) = ⟨3 * (2 : Fin 3).1 + 1, by omega⟩ from rfl, msrBlockVec_three_mul_add_one]
  simp_rw [msrBitAt_partner_true_false_iff_val_eq]
  simp only [msrBitAt_three_two, Fin.val_two, Nat.reducePow, decide_eq_true_eq, bool_toNat_decide]
  by_cases hab : a = b <;>
    simp [hab, show 14 + (if 4 ≤ b.1 then 1 else 0) = 14 + b.1 / 4 by split_ifs <;> omega]

/-- Explicit block matrix `A_8` of the `(9, 5)` MSR code (`w = 3, r = 4, ℓ = 8`). -/
theorem msrBlockVec_example_8 {F : Type*} [CommRing F] (lam : Fin 18 → F) (a b : Fin 8) :
    msrBlockVec 3 4 lam 8 a b =
      if a = b then vandermondeCol 4 (lam ⟨16 + a.1 / 4, by omega⟩) else 0 := by
  rw [show (8 : Fin 9) = ⟨3 * (2 : Fin 3).1 + 2, by omega⟩ from rfl, msrBlockVec_three_mul_add_two]
  simp [msrBitAt_three_two, bool_toNat_decide,
    show 16 + (if 4 ≤ a.1 then 1 else 0) = 16 + a.1 / 4 by split_ifs <;> omega]

/-- Length-`n` MSR array code for arbitrary `n` obtained by shortening `msrCode ((n + 2) / 3) r lam`
to `{j : Fin (3 * ((n + 2) / 3)) | j.1 < n}` and reindexing to `Fin n`. -/
noncomputable def msrShortenedCode {F : Type*} [Field F] (n r : ℕ)
    (lam : Fin (6 * ((n + 2) / 3)) → F) :
    LinearArrayCode F (Fin n) (Fin (2 ^ ((n + 2) / 3))) :=
  arrayReindex
    (arrayShorten (msrCode ((n + 2) / 3) r lam) {j : Fin (3 * ((n + 2) / 3)) | j.1 < n})
    { toFun := fun p ↦ ⟨⟨p.1, by omega⟩, p.2⟩, invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Unfolding identity for `msrShortenedCode`. -/
theorem msrShortenedCode_def {F : Type*} [Field F] (n r : ℕ)
    (lam : Fin (6 * ((n + 2) / 3)) → F) :
    msrShortenedCode n r lam =
      arrayReindex
        (arrayShorten (msrCode ((n + 2) / 3) r lam) {j : Fin (3 * ((n + 2) / 3)) | j.1 < n})
        { toFun := fun p ↦ ⟨⟨p.1, by omega⟩, p.2⟩, invFun := fun j ↦ ⟨j.1.1, j.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem mem_msrShortenedCode_iff {F : Type*} [Field F] {n r : ℕ}
    {lam : Fin (6 * ((n + 2) / 3)) → F}
    {c : Fin n → (Fin (2 ^ ((n + 2) / 3)) → F)} :
    c ∈ msrShortenedCode n r lam ↔
      ∀ a : Fin (2 ^ ((n + 2) / 3)),
        ∑ p : Fin n, ∑ b : Fin (2 ^ ((n + 2) / 3)),
          c p b • msrBlockVec ((n + 2) / 3) r lam ⟨p.1, by omega⟩ a b = 0 := by
  let S : Set (Fin (3 * ((n + 2) / 3))) := {j | j.1 < n}
  let e : Fin n ≃ S :=
    { toFun := fun p ↦ ⟨⟨p.1, by omega⟩, p.2⟩, invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [msrShortenedCode_def, mem_arrayReindex]
  have hsum_eq : ∀ (c₀ : Fin (3 * ((n + 2) / 3)) → (Fin (2 ^ ((n + 2) / 3)) → F)),
      (∀ j ∉ S, c₀ j = 0) → (∀ p : Fin n, c₀ ⟨p.1, by omega⟩ = c p) →
      ∀ a : Fin (2 ^ ((n + 2) / 3)),
      (∑ j : Fin (3 * ((n + 2) / 3)), ∑ b : Fin (2 ^ ((n + 2) / 3)),
          c₀ j b • msrBlockVec ((n + 2) / 3) r lam j a b) =
        ∑ p : Fin n, ∑ b : Fin (2 ^ ((n + 2) / 3)),
          c p b • msrBlockVec ((n + 2) / 3) r lam ⟨p.1, by omega⟩ a b := by
    intro c₀ h0 hc a
    let T := Finset.univ.filter fun j : Fin (3 * ((n + 2) / 3)) ↦ j.1 < n
    have hT : (∑ j : Fin (3 * ((n + 2) / 3)), ∑ b : Fin (2 ^ ((n + 2) / 3)),
          c₀ j b • msrBlockVec ((n + 2) / 3) r lam j a b) =
        ∑ j ∈ T, ∑ b : Fin (2 ^ ((n + 2) / 3)),
          c₀ j b • msrBlockVec ((n + 2) / 3) r lam j a b := by
      refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_).symm
      simp [h0 j fun hmem ↦ hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)]
    rw [hT]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
      (fun p _ ↦ ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      fun j hj ↦ ?_
    have hjlt : j.1 < n := (Finset.mem_filter.mp hj).2
    simp [show c₀ j = c ⟨j.1, hjlt⟩ by simpa using hc ⟨j.1, hjlt⟩]
  constructor
  · rintro ⟨y, hy, hye⟩ a; rw [mem_arrayShorten] at hy; obtain ⟨c₀, hc₀, h0, hcy⟩ := hy
    rw [← hsum_eq c₀ h0 (fun p ↦ (hcy (e p)).trans (hye p)) a]; exact (mem_msrCode_iff.mp hc₀) a
  · intro hc
    let c₀ : Fin (3 * ((n + 2) / 3)) → (Fin (2 ^ ((n + 2) / 3)) → F) := fun j ↦
      if hj : j.1 < n then c ⟨j.1, hj⟩ else 0
    have h0 : ∀ j ∉ S, c₀ j = 0 := fun j hj ↦ by simp [c₀, show ¬ (j.1 < n) from hj]
    have hce : ∀ p : Fin n, c₀ ⟨p.1, by omega⟩ = c p := fun p ↦ by simp [c₀, p.2]
    refine ⟨fun j ↦ c₀ j.1, mem_arrayShorten.mpr ⟨c₀, mem_msrCode_iff.mpr fun a ↦ ?_,
      h0, fun _ ↦ rfl⟩, fun p ↦ hce p⟩
    rw [hsum_eq c₀ h0 hce a]; exact hc a

/-- Number of shortened dummy nodes `{j : Fin (3 * ((n + 2) / 3)) | j.1 < n}ᶜ`. -/
theorem ncard_compl_lt_ceil_three (n : ℕ) :
    ({j : Fin (3 * ((n + 2) / 3)) | j.1 < n}ᶜ : Set (Fin (3 * ((n + 2) / 3)))).ncard =
      3 * ((n + 2) / 3) - n := by
  classical
  set S : Set (Fin (3 * ((n + 2) / 3))) := {j | j.1 < n}
  have hS : S.ncard = n := by
    let F := Finset.univ.filter fun j : Fin (3 * ((n + 2) / 3)) ↦ j.1 < n
    rw [show S = (F : Set (Fin (3 * ((n + 2) / 3)))) by ext j; simp [F, S], Set.ncard_coe_finset]
    exact (Finset.card_bij (s := F) (t := (Finset.univ : Finset (Fin n)))
      (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
      fun p _ ↦ ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩).trans
      (Finset.card_fin n)
  have hsum := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hS] at hsum
  have hn_le : n ≤ 3 * ((n + 2) / 3) := by omega
  omega

end ConcreteExampleAndShortening

end Papers.arxiv_2208_04159
