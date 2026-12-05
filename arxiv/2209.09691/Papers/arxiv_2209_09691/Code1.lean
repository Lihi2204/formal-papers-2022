module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction and MDS Property of the First Piggybacking Code

This module formalizes Section II of Shi, Jiang, Huang, Bai, and Hou
(`arXiv:2209.09691v1`), constructing the first piggybacking array code `\mathcal{C}_1(n, k, m, L)`
with flexible sub-packetization `m ≤ n - k` over an arbitrary field `F` from any `(n, k)` MDS
linear base code `C₀ : LinearCode F (Fin n)`:

* **Protect Symbols (`psTable1`, `protectSym1`)**: for each part `b : Fin L` of the balanced
  node partition `\Phi_1, \dots, \Phi_L`, the first `m - (b.1 + 1)` symbols of each row in
  `\Phi_{b+1}` are indexed both in 2D table form `psTable1` and via the `1`-based integer-indexed
  lookup `protectSym1` (which evaluates to `0` on non-positive indices).
* **Piggyback functions (`piggyback1`, `piggyback1Count`, `piggyback1ActiveCount`,
  `piggyback1TermCount`)**: defines `g(\alpha + 1, \beta + 1)` for `\alpha : Fin (n - k - 1)`
  and `\beta : Fin L`, proves `F`-linearity, proves the triangular vanishing property
  `piggyback1_eq_zero_of_lt`, and establishes the exact active-term count identity
  `piggyback1TermCount_eq`.
* **Encoder and MDS array property (`code1Encode`, `code1`, `finrank_code1`,
  `isMDSArrayCode_code1`)**: adds `g(\alpha + 1, \beta + 1)` to parity cell
  `(k + 1 + \alpha.1, m - 1 - \beta.1)`, proves that `code1` has `F`-dimension `k * m`, and
  proves by strong column induction that `code1` is an `(n, k)` MDS array code in Lean with
  standard axioms.
* **Concrete example and parity-row collision lemmas (`example1_piggyback_formulas`,
  `example1_rs_isMDSArrayCode`, `lemma1_part1`, `lemma1_part2_repaired`,
  `lemma1_part2_counterexample`)**: verifies all eight piggyback formulas of Example 1 for
  `\mathcal{C}_1(11, 6, 4, 2)` and formalizes Lemma 2 on parity symbols in piggyback functions.

## Main declarations

* `Papers.arxiv_2209_09691.psTable1`, `Papers.arxiv_2209_09691.protectSym1`:
  table-indexed and `1`-based integer-indexed Protect Symbols.
* `Papers.arxiv_2209_09691.piggyback1Count`, `Papers.arxiv_2209_09691.piggyback1ActiveCount`,
  `Papers.arxiv_2209_09691.piggyback1TermCount`, `Papers.arxiv_2209_09691.piggyback1`:
  piggyback functions and term counts for `\mathcal{C}_1(n, k, m, L)`.
* `Papers.arxiv_2209_09691.piggyback1TermCount_eq`,
  `Papers.arxiv_2209_09691.piggyback1_eq_zero_of_lt`:
  exact total term count identity and strict column-prefix vanishing.
* `Papers.arxiv_2209_09691.code1Encode`, `Papers.arxiv_2209_09691.code1`,
  `Papers.arxiv_2209_09691.finrank_code1`, `Papers.arxiv_2209_09691.isMDSArrayCode_code1`:
  linear array encoder, code subspace, dimension formula, and `(n, k)` MDS array code theorem.
* `Papers.arxiv_2209_09691.example1_piggyback_formulas`,
  `Papers.arxiv_2209_09691.example1_rs_isMDSArrayCode`:
  exact verification of the eight piggyback formulas for `(n, k, m, L) = (11, 6, 4, 2)` and
  concrete Reed–Solomon instantiation over `ZMod 11`.
* `Papers.arxiv_2209_09691.lemma1_part1`, `Papers.arxiv_2209_09691.lemma1_part2_repaired`,
  `Papers.arxiv_2209_09691.lemma1_part2_counterexample`:
  parity-symbol non-collision properties and boundary-case analysis for `(m, L) = (n - k, 1)`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section II (, lines 196–258): Protect Symbols `t_{i, (\ell-1)(m-i)+j}`,
    piggyback functions `g(\alpha, \beta)` in Equations `(1)` and `(2)`, and code
    `\mathcal{C}_1(n, k, m, L)`.
  * Example 1 (, lines 276–289): explicit piggyback formulas for
    `\mathcal{C}_1(11, 6, 4, 2)`.
  * Lemma 2 (, lines 304–338): parity-symbol row uniqueness and non-self-row
    properties.

## Formalization Notes

* Section II, Lemma 2(ii) (, lines 311–312 and 332–338): the paper states
  without excluding `(m, L) = (r, 1)` (where `r = n - k`) that no parity symbol used in computing
  `g(\alpha, \beta)` lies in the same row as the piggyback function itself. When `m = r` and
  `L = 1` (permitted by the standing assumptions `2 ≤ m ≤ r` and `1 ≤ L < m` for `r ≥ 4`), we
  have `m - L = r - 1`, so `y = r - 1 \in \{1, \dots, m - L\}` and `x = \alpha + 1 \in
  \{1, \dots, r\}` satisfy `x + y - (r - 1) = \alpha + 1`; hence
  `f_{\alpha+1}(\boldsymbol{a}_{r-1})` appears in `g(\alpha, 1)`, which is added to parity row
  `\alpha + 1`. Adding `m < n - k ∨ 2 ≤ L` repairs the statement (`lemma1_part2_repaired`), and
  `lemma1_part2_counterexample` exhibits the concrete `(n, k, m, L) = (8, 4, 4, 1)` witness.
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Protect Symbols -/

section ProtectSymbols

variable {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ} {C₀ : LinearCode F (Fin n)}

/-- Every index in part `b : Fin L` has global row index `phiOffset n L b.1 + ℓ.1 < n`. -/
theorem phiOffset_add_lt_self (n : ℕ) {L : ℕ} (b : Fin L) (ℓ : Fin (phiSize n L b)) :
    phiOffset n L b.1 + ℓ.1 < n := by
  have hL1 : 1 ≤ L := by have := b.2; omega
  have hsucc := phiOffset_succ n L b
  have hle := phiOffset_le_self n hL1 (by omega : b.1 + 1 ≤ L)
  have hℓ : ℓ.1 < phiSize n L b := ℓ.2
  omega

/-- Table-indexed Protect Symbol `t_{b+1, ℓ(m - (b+1)) + j + 1}` (`0`-indexed `b : Fin L`,
`ℓ : Fin (phiSize n L b)`, `j : Fin (m - (b.1 + 1))`) in the unpiggybacked `(n, k)` MDS array:
the `(phiOffset n L b.1 + ℓ.1)`-th entry of the `j`-th base MDS codeword. -/
noncomputable def psTable1 (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F))
    (b : Fin L) (ℓ : Fin (phiSize n L b)) (j : Fin (m - (b.1 + 1))) : F :=
  encodeMDS hMDS hdim (a (⟨j.1, by omega⟩ : Fin m))
    ⟨phiOffset n L b.1 + ℓ.1, phiOffset_add_lt_self n b ℓ⟩

/-- Defining equation for `psTable1`. -/
theorem psTable1_def (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    psTable1 (m := m) (L := L) hMDS hdim = fun a b ℓ j ↦
      encodeMDS hMDS hdim (a (⟨j.1, by omega⟩ : Fin m))
        ⟨phiOffset n L b.1 + ℓ.1, phiOffset_add_lt_self n b ℓ⟩ := rfl

/-- Pointwise evaluation of `psTable1`. -/
@[simp, grind =]
theorem psTable1_apply (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) :
    psTable1 hMDS hdim a b ℓ j =
      encodeMDS hMDS hdim (a (⟨j.1, by omega⟩ : Fin m))
        ⟨phiOffset n L b.1 + ℓ.1, phiOffset_add_lt_self n b ℓ⟩ := rfl

/-- Additivity of `psTable1` in the message array `a`. -/
theorem psTable1_add (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a₁ a₂ : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) :
    psTable1 hMDS hdim (a₁ + a₂) b ℓ j =
      psTable1 hMDS hdim a₁ b ℓ j + psTable1 hMDS hdim a₂ b ℓ j := by
  simp only [psTable1_apply, Pi.add_apply, map_add]

/-- Scalar homogeneity of `psTable1` in the message array `a`. -/
theorem psTable1_smul (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (c : F) (a : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) :
    psTable1 hMDS hdim (c • a) b ℓ j = c * psTable1 hMDS hdim a b ℓ j := by
  simp only [psTable1_apply, Pi.smul_apply, map_smul, smul_eq_mul]

/-- Vanishing of `psTable1` at the zero message array. -/
theorem psTable1_zero (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (b : Fin L) (ℓ : Fin (phiSize n L b)) (j : Fin (m - (b.1 + 1))) :
    psTable1 hMDS hdim 0 b ℓ j = 0 := by
  simp only [psTable1_apply, Pi.zero_apply, map_zero]

/-- On data rows (`phiOffset n L b.1 + ℓ.1 < k`), `psTable1` equals the raw data symbol. -/
theorem psTable1_eq_data (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) (hk : phiOffset n L b.1 + ℓ.1 < k) :
    psTable1 hMDS hdim a b ℓ j =
      a (⟨j.1, by omega⟩ : Fin m) ⟨phiOffset n L b.1 + ℓ.1, hk⟩ := by
  rw [psTable1_apply, encodeMDS_data]

/-- When `n - k ≤ n / L` and `b.1 < L - 1`, every entry of `psTable1` lies in a data row and
equals the corresponding raw data symbol. -/
theorem psTable1_eq_data_of_lt_last (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hnL : n - k ≤ n / L) (a : Fin m → (Fin k → F))
    {b : Fin L} (hb : b.1 < L - 1) (ℓ : Fin (phiSize n L b)) (j : Fin (m - (b.1 + 1))) :
    psTable1 hMDS hdim a b ℓ j =
      a (⟨j.1, by omega⟩ : Fin m)
        ⟨phiOffset n L b.1 + ℓ.1, by
          have hL1 : 1 ≤ L := by have := b.2; omega
          have hk : k ≤ n := by
            simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
          have hℓ : ℓ.1 < phiSize n L b := ℓ.2
          let t : Fin n := ⟨phiOffset n L b.1 + ℓ.1, phiOffset_add_lt_self n b ℓ⟩
          have ht : t ∈ phiSet n L b := by
            rw [mem_phiSet_iff, phiOffset_succ]
            exact ⟨Nat.le_add_right _ _, by dsimp [t]; omega⟩
          have hlt : t.1 < n - (n - k) := lt_of_mem_phiSet_of_lt_last hL1 hnL hb ht
          dsimp [t] at hlt
          omega⟩ := by
  rw [psTable1_eq_data]

/-- On parity rows (`k ≤ phiOffset n L b.1 + ℓ.1`) in the final part `b.1 = L - 1`, `psTable1`
equals the corresponding base MDS parity symbol. -/
theorem psTable1_eq_parity (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) (hb : b.1 = L - 1) (hk : k ≤ phiOffset n L b.1 + ℓ.1) :
    psTable1 hMDS hdim a b ℓ j =
      paritySym hMDS hdim
        ⟨phiOffset n L (L - 1) + ℓ.1 - k, by
          have hlt := phiOffset_add_lt_self n b ℓ
          rw [hb] at hlt hk
          omega⟩
        (a (⟨j.1, by omega⟩ : Fin m)) := by
  rw [psTable1_apply, encodeMDS_parity hMDS hdim (a (⟨j.1, by omega⟩ : Fin m)) _ hk]
  exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a (⟨j.1, by omega⟩ : Fin m)))
    (Fin.ext (by dsimp; rw [hb]))

/-- `1`-based integer-indexed Protect Symbol `t_{b+1, idx}`: returns `psTable1` for
`1 ≤ idx ≤ phiSize n L b * (m - (b.1 + 1))` and `0` otherwise (in particular for `idx ≤ 0`). -/
noncomputable def protectSym1 (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (idx : ℤ) : F :=
  if h : 1 ≤ idx ∧ idx ≤ (phiSize n L b * (m - (b.1 + 1)) : ℕ) then
    have hw : 0 < m - (b.1 + 1) := by
      by_contra h0
      have hw0 : m - (b.1 + 1) = 0 := by omega
      rw [hw0, mul_zero] at h
      omega
    have hpos : (idx - 1).toNat < phiSize n L b * (m - (b.1 + 1)) := by omega
    psTable1 hMDS hdim a b
      ⟨(idx - 1).toNat / (m - (b.1 + 1)),
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hpos)⟩
      ⟨(idx - 1).toNat % (m - (b.1 + 1)), Nat.mod_lt _ hw⟩
  else 0

/-- Defining equation for `protectSym1`. -/
theorem protectSym1_def (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (idx : ℤ) :
    protectSym1 hMDS hdim a b idx =
      if h : 1 ≤ idx ∧ idx ≤ (phiSize n L b * (m - (b.1 + 1)) : ℕ) then
        have hw : 0 < m - (b.1 + 1) := by
          by_contra h0
          have hw0 : m - (b.1 + 1) = 0 := by omega
          rw [hw0, mul_zero] at h
          omega
        have hpos : (idx - 1).toNat < phiSize n L b * (m - (b.1 + 1)) := by omega
        psTable1 hMDS hdim a b
          ⟨(idx - 1).toNat / (m - (b.1 + 1)),
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hpos)⟩
          ⟨(idx - 1).toNat % (m - (b.1 + 1)), Nat.mod_lt _ hw⟩
      else 0 := rfl

/-- `protectSym1` vanishes on non-positive indices `idx ≤ 0`. -/
@[simp]
theorem protectSym1_of_nonpos (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) {idx : ℤ} (hidx : idx ≤ 0) :
    protectSym1 hMDS hdim a b idx = 0 := by
  rw [protectSym1_def]
  split_ifs with h
  · omega
  · rfl

/-- Evaluating `protectSym1` at the `1`-based linear index `ℓ * (m - (b + 1)) + j + 1` recovers
`psTable1 hMDS hdim a b ℓ j`. -/
theorem protectSym1_table (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (b : Fin L) (ℓ : Fin (phiSize n L b))
    (j : Fin (m - (b.1 + 1))) :
    protectSym1 hMDS hdim a b ((ℓ.1 * (m - (b.1 + 1)) + j.1 + 1 : ℕ) : ℤ) =
      psTable1 hMDS hdim a b ℓ j := by
  have hj : j.1 < m - (b.1 + 1) := j.2
  have hℓ : ℓ.1 < phiSize n L b := ℓ.2
  have hw : 0 < m - (b.1 + 1) := by omega
  have hbound : ℓ.1 * (m - (b.1 + 1)) + j.1 + 1 ≤ phiSize n L b * (m - (b.1 + 1)) := by
    calc
      ℓ.1 * (m - (b.1 + 1)) + j.1 + 1 ≤ ℓ.1 * (m - (b.1 + 1)) + (m - (b.1 + 1)) := by omega
      _ = (ℓ.1 + 1) * (m - (b.1 + 1)) := by ring
      _ ≤ phiSize n L b * (m - (b.1 + 1)) := Nat.mul_le_mul_right _ hℓ
  have hcond : 1 ≤ ((ℓ.1 * (m - (b.1 + 1)) + j.1 + 1 : ℕ) : ℤ) ∧
      ((ℓ.1 * (m - (b.1 + 1)) + j.1 + 1 : ℕ) : ℤ) ≤
        (phiSize n L b * (m - (b.1 + 1)) : ℕ) :=
    ⟨by omega, Nat.cast_le.mpr hbound⟩
  rw [protectSym1_def]
  split_ifs
  have hpos : (((ℓ.1 : ℤ) * ((m - (b.1 + 1) : ℕ) : ℤ) + (j.1 : ℤ) + 1) - 1).toNat =
      ℓ.1 * (m - (b.1 + 1)) + j.1 := by omega
  exact congrArg₂ (psTable1 hMDS hdim a b)
    (Fin.ext (by dsimp; rw [hpos, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]))
    (Fin.ext (by dsimp; rw [hpos, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]))

/-- Additivity of `protectSym1` in the message array `a`. -/
theorem protectSym1_add (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a₁ a₂ : Fin m → (Fin k → F)) (b : Fin L) (idx : ℤ) :
    protectSym1 hMDS hdim (a₁ + a₂) b idx =
      protectSym1 hMDS hdim a₁ b idx + protectSym1 hMDS hdim a₂ b idx := by
  simp only [protectSym1_def]
  split_ifs with h
  · exact psTable1_add hMDS hdim a₁ a₂ b _ _
  · exact (add_zero 0).symm

/-- Scalar homogeneity of `protectSym1` in the message array `a`. -/
theorem protectSym1_smul (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (c : F) (a : Fin m → (Fin k → F)) (b : Fin L) (idx : ℤ) :
    protectSym1 hMDS hdim (c • a) b idx = c * protectSym1 hMDS hdim a b idx := by
  simp only [protectSym1_def]
  split_ifs with h
  · exact psTable1_smul hMDS hdim c a b _ _
  · exact (mul_zero c).symm

/-- Vanishing of `protectSym1` at the zero message array. -/
theorem protectSym1_zero (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (b : Fin L) (idx : ℤ) :
    protectSym1 hMDS hdim (0 : Fin m → (Fin k → F)) b idx = 0 := by
  simp only [protectSym1_def]
  split_ifs with h
  · exact psTable1_zero hMDS hdim b _ _
  · rfl

end ProtectSymbols

/-! ### Piggyback functions and term counts -/

section Piggyback1

/-- Number of Protect Symbol sum iterations `s_{α+1, β+1}` in the piggyback function
`g(α + 1, β + 1)` (`0`-indexed `α : Fin (n - k - 1)`, `β : Fin L`). -/
def piggyback1Count (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) : ℕ :=
  if β.1 < L - 1 then
    (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1) + 1
  else
    let hL : L - 1 < L := by have := β.2; omega
    let num : ℤ :=
      ((phiSize n L ⟨L - 1, hL⟩ : ℤ) - (n - k : ℤ)) * ((m - L : ℕ) : ℤ) -
        ((α.1 + 1 : ℕ) : ℤ) + ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ)
    (1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)).toNat

/-- Defining equation for `piggyback1Count`. -/
theorem piggyback1Count_def (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1Count n k m L α β =
      if β.1 < L - 1 then
        (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1) + 1
      else
        let hL : L - 1 < L := by have := β.2; omega
        let num : ℤ :=
          ((phiSize n L ⟨L - 1, hL⟩ : ℤ) - (n - k : ℤ)) * ((m - L : ℕ) : ℤ) -
            ((α.1 + 1 : ℕ) : ℤ) + ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ)
        (1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)).toNat := rfl

/-- Number of active (positive-index) Protect Symbol terms in the first sum of
`g(α + 1, β + 1)`. -/
def piggyback1ActiveCount (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) : ℕ :=
  if β.1 < L - 1 then
    piggyback1Count n k m L α β
  else
    (Finset.univ.filter fun ℓ : Fin (piggyback1Count n k m L α β) ↦
      (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
        ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ)).card

/-- Defining equation for `piggyback1ActiveCount`. -/
theorem piggyback1ActiveCount_def (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1ActiveCount n k m L α β =
      if β.1 < L - 1 then
        piggyback1Count n k m L α β
      else
        (Finset.univ.filter fun ℓ : Fin (piggyback1Count n k m L α β) ↦
          (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
            ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ)).card := rfl

/-- Total number of active symbol terms (Protect Symbols and parity symbols) appearing in
`g(α + 1, β + 1)`. -/
def piggyback1TermCount (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) : ℕ :=
  if β.1 < L - 1 then
    piggyback1ActiveCount n k m L α β
  else
    piggyback1ActiveCount n k m L α β +
      (Finset.univ.filter fun p : Fin (n - k) × Fin (m - L) ↦
        p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k)).card

/-- Defining equation for `piggyback1TermCount`. -/
theorem piggyback1TermCount_def (n k m L : ℕ) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1TermCount n k m L α β =
      if β.1 < L - 1 then
        piggyback1ActiveCount n k m L α β
      else
        piggyback1ActiveCount n k m L α β +
          (Finset.univ.filter fun p : Fin (n - k) × Fin (m - L) ↦
            p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k)).card := rfl

private lemma parityPairCard_eq {r w : ℕ} (hr : 4 ≤ r) (hw : w ≤ r - 1) (α : Fin (r - 1)) :
    (Finset.univ.filter fun p : Fin r × Fin w ↦
      p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + r).card =
      w + if α.1 < w then 1 else 0 := by
  have hα : α.1 < r - 1 := α.2
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hfiber : ∀ y : Fin w,
      (∑ x : Fin r, if x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + r then 1 else 0) =
        1 + if y.1 = α.1 then 1 else 0 := by
    intro y
    have hy : y.1 < w := y.2
    rw [← Finset.card_filter]
    rcases lt_trichotomy y.1 α.1 with hlt | heq | hgt
    · have hne : y.1 ≠ α.1 := Nat.ne_of_lt hlt
      have hite : (if y.1 = α.1 then 1 else 0) = 0 := by
        split_ifs
        · contradiction
        · rfl
      rw [hite, add_zero]
      have hset : (Finset.univ.filter fun x : Fin r ↦
          x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + r) = {⟨α.1 - y.1, by omega⟩} := by
        ext x
        have hx : x.1 < r := x.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hite : (if y.1 = α.1 then 1 else 0) = 1 := by
        split_ifs
        rfl
      rw [hite]
      have hset : (Finset.univ.filter fun x : Fin r ↦
          x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + r) =
          {⟨0, by omega⟩, ⟨r - 1, by omega⟩} := by
        ext x
        have hx : x.1 < r := x.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hpair : (⟨0, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
        intro hne
        have hv := congrArg Fin.val hne
        dsimp at hv
        omega
      rw [hset, Finset.card_pair hpair]
    · have hne : y.1 ≠ α.1 := Nat.ne_of_gt hgt
      have hite : (if y.1 = α.1 then 1 else 0) = 0 := by
        split_ifs
        · contradiction
        · rfl
      rw [hite, add_zero]
      have hset : (Finset.univ.filter fun x : Fin r ↦
          x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + r) =
          {⟨α.1 + r - 1 - y.1, by omega⟩} := by
        ext x
        have hx : x.1 < r := x.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  simp_rw [hfiber, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
    ← Finset.card_filter]
  congr 1
  split_ifs with hαw
  · have hset : (Finset.univ.filter fun y : Fin w ↦ y.1 = α.1) = {⟨α.1, hαw⟩} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hset, Finset.card_singleton]
  · have hset : (Finset.univ.filter fun y : Fin w ↦ y.1 = α.1) = ∅ := by
      ext y
      have hy : y.1 < w := y.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hset, Finset.card_empty]

private lemma int_ediv_natCast (a b : ℕ) (hb : 0 < b) :
    Int.ediv (a : ℤ) (b : ℤ) = ((a / b : ℕ) : ℤ) := by
  have hbZ : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod_lt : ((a % b : ℕ) : ℤ) < (b : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt a hb)
  have hmod_nn : (0 : ℤ) ≤ ((a % b : ℕ) : ℤ) := Nat.cast_nonneg _
  have hdiv_eq : (a : ℤ) = ((a % b : ℕ) : ℤ) + ((a / b : ℕ) : ℤ) * (b : ℤ) := by
    have h := (Nat.mod_add_div a b).symm
    have hcast : (a : ℤ) = ((a % b + b * (a / b) : ℕ) : ℤ) := congrArg Nat.cast h
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    rw [mul_comm (b : ℤ)] at hcast
    exact hcast
  rw [hdiv_eq]
  change (((a % b : ℕ) : ℤ) + ((a / b : ℕ) : ℤ) * (b : ℤ)) / (b : ℤ) = ((a / b : ℕ) : ℤ)
  rw [Int.add_mul_ediv_right _ _ hbZ, Int.ediv_eq_zero_of_lt hmod_nn hmod_lt, zero_add]

private lemma piggyback1Count_last_eq {n k m L : ℕ}
    (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) (hb : ¬ (β.1 < L - 1)) :
    piggyback1Count n k m L α β =
      ((phiSize n L ⟨L - 1, by have := β.2; omega⟩ - (n - k)) * (m - L) +
        (n - k - 1 - (α.1 + 1)) + ((m - L) * (n - k)) % (n - k - 1)) / (n - k - 1) := by
  have hL1 : 1 ≤ L := by have := β.2; omega
  have hα : α.1 + 1 ≤ n - k - 1 := α.2
  set M := phiSize n L ⟨L - 1, by omega⟩
  have hM : n - k ≤ M := by
    dsimp [M]
    rw [phiSize_last n hL1]
    exact hnL
  let num : ℤ :=
    ((M : ℤ) - (n - k : ℤ)) * ((m - L : ℕ) : ℤ) -
      ((α.1 + 1 : ℕ) : ℤ) + ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ)
  let numNat : ℕ :=
    (M - (n - k)) * (m - L) + (n - k - 1 - (α.1 + 1)) + ((m - L) * (n - k)) % (n - k - 1)
  have hnum : num + ((n - k - 1 : ℕ) : ℤ) = (numNat : ℤ) := by
    dsimp [num, numNat]
    have hsubM : ((M - (n - k) : ℕ) : ℤ) = (M : ℤ) - ((n - k : ℕ) : ℤ) := Nat.cast_sub hM
    have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
    have hsubA : ((n - k - 1 - (α.1 + 1) : ℕ) : ℤ) =
        ((n - k - 1 : ℕ) : ℤ) - ((α.1 + 1 : ℕ) : ℤ) := Nat.cast_sub hα
    rw [hsubM, hsubA, hnk]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hdZ : ((n - k - 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hediv : 1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ) = ((numNat / (n - k - 1) : ℕ) : ℤ) := by
    calc
      1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)
          = Int.ediv num ((n - k - 1 : ℕ) : ℤ) + 1 := add_comm _ _
      _ = Int.ediv (num + 1 * ((n - k - 1 : ℕ) : ℤ)) ((n - k - 1 : ℕ) : ℤ) :=
          (Int.add_mul_ediv_right num 1 hdZ).symm
      _ = Int.ediv (num + ((n - k - 1 : ℕ) : ℤ)) ((n - k - 1 : ℕ) : ℤ) := by rw [one_mul]
      _ = Int.ediv (numNat : ℤ) ((n - k - 1 : ℕ) : ℤ) := by rw [hnum]
      _ = ((numNat / (n - k - 1) : ℕ) : ℤ) := int_ediv_natCast numNat (n - k - 1) (by omega)
  rw [piggyback1Count_def]
  split_ifs
  change (1 + Int.ediv num ((n - k - 1 : ℕ) : ℤ)).toNat = numNat / (n - k - 1)
  rw [hediv, Int.toNat_natCast]

private lemma filter_active_card_eq {S d c a : ℕ} (hc : c < d) :
    (Finset.univ.filter fun ℓ : Fin S ↦
      (1 : ℤ) ≤ ((ℓ.1 * d + (a + 1) : ℕ) : ℤ) - (c : ℤ)).card =
      if c ≤ a then S else S - 1 := by
  split_ifs with hca
  · have hset : (Finset.univ.filter fun ℓ : Fin S ↦
        (1 : ℤ) ≤ ((ℓ.1 * d + (a + 1) : ℕ) : ℤ) - (c : ℤ)) = Finset.univ := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hset, Finset.card_univ, Fintype.card_fin]
  · cases S with
    | zero =>
      simp
    | succ S' =>
      have hset : (Finset.univ.filter fun ℓ : Fin (S' + 1) ↦
          (1 : ℤ) ≤ ((ℓ.1 * d + (a + 1) : ℕ) : ℤ) - (c : ℤ)) =
          Finset.univ.erase ⟨0, Nat.zero_lt_succ S'⟩ := by
        ext ℓ
        have hℓ : ℓ.1 < S' + 1 := ℓ.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff]
        constructor
        · intro h
          have hnat : c + 1 ≤ ℓ.1 * d + (a + 1) := by omega
          by_contra h0
          simp only [and_true, not_not] at h0
          rw [h0, zero_mul, zero_add] at hnat
          omega
        · intro h
          have hv : 1 ≤ ℓ.1 := by omega
          have hmul : d ≤ ℓ.1 * d := by simpa using Nat.mul_le_mul_right d hv
          have hnat : c + 1 ≤ ℓ.1 * d + (a + 1) := by omega
          omega
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Exact closed-form count of active symbol terms `n_{α+1, β+1}` in `g(α + 1, β + 1)` across
both non-final (`β.1 < L - 1`) and final (`β.1 = L - 1`) subsets. -/
theorem piggyback1TermCount_eq {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1TermCount n k m L α β =
      (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / (n - k - 1) + 1 := by
  by_cases hlt : β.1 < L - 1
  · rw [piggyback1TermCount_def, piggyback1ActiveCount_def, piggyback1Count_def]
    split_ifs
    rfl
  · have hβ_eq : β = ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ := by
      ext
      dsimp
      have := β.2
      omega
    rw [piggyback1TermCount_def, piggyback1ActiveCount_def]
    split_ifs
    let d := n - k - 1
    let w := m - L
    let c := (w * (n - k)) % d
    let M := phiSize n L ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
    have hd : 0 < d := by omega
    have hw_pos : 1 ≤ w := by omega
    have hw_le : w ≤ d := by omega
    have hM : n - k ≤ M := by
      dsimp [M]
      rw [phiSize_last n hL1]
      exact hnL
    have hS : piggyback1Count n k m L α β =
        ((M - (n - k)) * w + (d - (α.1 + 1)) + c) / d :=
      piggyback1Count_last_eq hnL α β hlt
    have hact : (Finset.univ.filter fun ℓ : Fin (piggyback1Count n k m L α β) ↦
        (1 : ℤ) ≤ ((ℓ.1 * d + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ)).card =
        if c ≤ α.1 then piggyback1Count n k m L α β else piggyback1Count n k m L α β - 1 :=
      filter_active_card_eq (Nat.mod_lt _ hd)
    have hpar : (Finset.univ.filter fun p : Fin (n - k) × Fin w ↦
        p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k)).card =
        w + if α.1 < w then 1 else 0 :=
      parityPairCard_eq hr hw_le α
    have hc_mod : c = w % d := by
      have hwr : w * (n - k) = w + w * d := by
        have hr_eq : n - k = d + 1 := by omega
        rw [hr_eq]
        ring
      dsimp [c]
      rw [hwr, Nat.add_mul_mod_self_right]
    have hβ_size : phiSize n L β = M := by
      rw [hβ_eq]
    have hm_sub : m - (β.1 + 1) = w := by
      have : β.1 + 1 = L := by omega
      dsimp [w]
      omega
    change (Finset.univ.filter fun ℓ : Fin (piggyback1Count n k m L α β) ↦
        (1 : ℤ) ≤ ((ℓ.1 * d + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ)).card +
      (Finset.univ.filter fun p : Fin (n - k) × Fin w ↦
        p.1.1 + p.2.1 = α.1 ∨ p.1.1 + p.2.1 + 1 = α.1 + (n - k)).card =
      (phiSize n L β * (m - (β.1 + 1)) - (α.1 + 1)) / d + 1
    rw [hact, hpar, hβ_size, hm_sub]
    have h_ident : ((M - (n - k)) * w + (d - (α.1 + 1)) + w + w * d) / d =
        (M * w - (α.1 + 1)) / d + 1 := by
      have hα_le : α.1 + 1 ≤ d := α.2
      have hMw : d ≤ M * w := by
        have h1 : 1 * (n - k) ≤ w * M := Nat.mul_le_mul hw_pos hM
        rw [one_mul, mul_comm] at h1
        omega
      have hnum_eq : (M - (n - k)) * w + (d - (α.1 + 1)) + w + w * d =
          (M * w - (α.1 + 1)) + 1 * d := by
        have hr_eq : n - k = d + 1 := by omega
        have hsub1 : (M - (n - k)) * w = M * w - (n - k) * w := Nat.sub_mul M (n - k) w
        have hnrw : (n - k) * w = w + w * d := by
          rw [hr_eq]
          ring
        have hle_Mw : (n - k) * w ≤ M * w := Nat.mul_le_mul_right w hM
        omega
      rw [hnum_eq, Nat.add_mul_div_right _ _ hd]
    by_cases hwd : w = d
    · have hc0 : c = 0 := by
        rw [hc_mod, hwd, Nat.mod_self]
      have hca : c ≤ α.1 := by omega
      have hαw : α.1 < w := by
        have := α.2
        omega
      split_ifs
      rw [hS, hc0, add_zero]
      have h_add : ((M - (n - k)) * w + (d - (α.1 + 1))) / d + (w + 1) =
          ((M - (n - k)) * w + (d - (α.1 + 1)) + (w + 1) * d) / d := by
        rw [Nat.add_mul_div_right _ _ hd]
      rw [h_add]
      have heq_w : (w + 1) * d = w + w * d := by
        rw [hwd]
        ring
      rw [heq_w, ← add_assoc]
      exact h_ident
    · have hcw : c = w := by
        rw [hc_mod, Nat.mod_eq_of_lt (by omega : w < d)]
      by_cases hαw : α.1 < w
      · have hnot : ¬ (c ≤ α.1) := by omega
        have hS_pos : 1 ≤ piggyback1Count n k m L α β := by
          rw [hS, hcw]
          have hge : d ≤ (M - (n - k)) * w + (d - (α.1 + 1)) + w := by
            have := α.2
            omega
          exact (Nat.div_self hd).symm.trans_le (Nat.div_le_div_right hge)
        split_ifs
        have hcancel : piggyback1Count n k m L α β - 1 + (w + 1) =
            piggyback1Count n k m L α β + w := by omega
        rw [hcancel, hS, hcw, ← Nat.add_mul_div_right _ _ hd]
        exact h_ident
      · have hca : c ≤ α.1 := by omega
        split_ifs
        rw [add_zero, hS, hcw, ← Nat.add_mul_div_right _ _ hd]
        exact h_ident

/-- Piggyback function `g(α + 1, β + 1)` (`0`-indexed `α : Fin (n - k - 1)`, `β : Fin L`)
for the first piggybacking code `\mathcal{C}_1(n, k, m, L)`. -/
noncomputable def piggyback1 {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L) : F :=
  if β.1 < L - 1 then
    ∑ ℓ : Fin (piggyback1Count n k m L α β),
      protectSym1 hMDS hdim a β ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ)
  else
    (∑ ℓ : Fin (piggyback1Count n k m L α β),
      protectSym1 hMDS hdim a β
        (((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
          ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ))) +
    ∑ x : Fin (n - k), ∑ y : Fin (m - L),
      if x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (n - k) then
        paritySym hMDS hdim x (a (⟨y.1, by omega⟩ : Fin m))
      else 0

/-- Defining equation for `piggyback1`. -/
theorem piggyback1_def {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1 hMDS hdim a α β =
      if β.1 < L - 1 then
        ∑ ℓ : Fin (piggyback1Count n k m L α β),
          protectSym1 hMDS hdim a β ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ)
      else
        (∑ ℓ : Fin (piggyback1Count n k m L α β),
          protectSym1 hMDS hdim a β
            (((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
              ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ))) +
        ∑ x : Fin (n - k), ∑ y : Fin (m - L),
          if x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (n - k) then
            paritySym hMDS hdim x (a (⟨y.1, by omega⟩ : Fin m))
          else 0 := rfl

/-- Evaluation of `piggyback1` on non-final parts `β.1 < L - 1`. -/
theorem piggyback1_of_lt_last {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) {β : Fin L} (hb : β.1 < L - 1) :
    piggyback1 hMDS hdim a α β =
      ∑ ℓ : Fin (piggyback1Count n k m L α β),
        protectSym1 hMDS hdim a β ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) := by
  rw [piggyback1_def]
  split_ifs
  rfl

/-- Evaluation of `piggyback1` on the final part `β.1 = L - 1`. -/
theorem piggyback1_last {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) {β : Fin L} (hb : β.1 = L - 1) :
    piggyback1 hMDS hdim a α β =
      (∑ ℓ : Fin (piggyback1Count n k m L α β),
        protectSym1 hMDS hdim a β
          (((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
            ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ))) +
      ∑ x : Fin (n - k), ∑ y : Fin (m - L),
        if x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (n - k) then
          paritySym hMDS hdim x (a (⟨y.1, by omega⟩ : Fin m))
        else 0 := by
  rw [piggyback1_def]
  split_ifs
  · omega
  · rfl

/-- Additivity of `piggyback1` in the message array `a`. -/
theorem piggyback1_add {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a₁ a₂ : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1 hMDS hdim (a₁ + a₂) α β =
      piggyback1 hMDS hdim a₁ α β + piggyback1 hMDS hdim a₂ α β := by
  simp only [piggyback1_def]
  split_ifs with h
  · simp_rw [protectSym1_add, Finset.sum_add_distrib]
  · simp_rw [protectSym1_add, Pi.add_apply, map_add]
    rw [add_add_add_comm]
    congr 1
    · rw [Finset.sum_add_distrib]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring

/-- Scalar homogeneity of `piggyback1` in the message array `a`. -/
theorem piggyback1_smul {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (c : F) (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1 hMDS hdim (c • a) α β = c * piggyback1 hMDS hdim a α β := by
  simp only [piggyback1_def]
  split_ifs with h
  · simp_rw [protectSym1_smul, Finset.mul_sum]
  · simp_rw [protectSym1_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring

/-- Vanishing of `piggyback1` at the zero message array. -/
theorem piggyback1_zero {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (α : Fin (n - k - 1)) (β : Fin L) :
    piggyback1 hMDS hdim (0 : Fin m → (Fin k → F)) α β = 0 := by
  simp only [piggyback1_def]
  split_ifs with h
  · simp_rw [protectSym1_zero, Finset.sum_const_zero]
  · simp_rw [protectSym1_zero, Pi.zero_apply, map_zero, ite_self, Finset.sum_const_zero, add_zero]

/-- Triangular dependency property: `piggyback1 hMDS hdim a α β` depends only on columns
`y : Fin m` with `y.1 < m - (β.1 + 1)`, so it vanishes whenever all such columns vanish. -/
theorem piggyback1_eq_zero_of_lt {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (α : Fin (n - k - 1)) (β : Fin L)
    (ha : ∀ y : Fin m, y.1 < m - (β.1 + 1) → a y = 0) :
    piggyback1 hMDS hdim a α β = 0 := by
  have hps : ∀ idx : ℤ, protectSym1 hMDS hdim a β idx = 0 := by
    intro idx
    rw [protectSym1_def]
    split_ifs with h
    · have hw : 0 < m - (β.1 + 1) := by
        by_contra h0
        have hw0 : m - (β.1 + 1) = 0 := by omega
        rw [hw0, mul_zero] at h
        omega
      have hmod : (idx - 1).toNat % (m - (β.1 + 1)) < m - (β.1 + 1) := Nat.mod_lt _ hw
      rw [psTable1_apply, ha _ hmod, map_zero]
      rfl
    · rfl
  rw [piggyback1_def]
  split_ifs with hlt
  · simp_rw [hps, Finset.sum_const_zero]
  · have hβ_eq : β.1 = L - 1 := by
      have := β.2
      omega
    have hm_eq : m - L = m - (β.1 + 1) := by
      rw [hβ_eq]
      have hL1 : 1 ≤ L := by have := β.2; omega
      omega
    have hpar : ∀ (x : Fin (n - k)) (y : Fin (m - L)),
        (if x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (n - k) then
          paritySym hMDS hdim x (a (⟨y.1, by omega⟩ : Fin m))
        else 0) = 0 := by
      intro x y
      have hy : y.1 < m - L := y.2
      split_ifs with hc
      · rw [ha _ (by dsimp; omega), map_zero]
      · rfl
    simp_rw [hps, hpar, Finset.sum_const_zero, add_zero]

end Piggyback1

/-! ### Linear array encoder and MDS array code theorem -/

section Code1MDS

variable {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {C₀ : LinearCode F (Fin n)}

/-- `F`-linear array encoder `(Fin m → (Fin k → F)) →ₗ[F] (Fin n → (Fin m → F))` for the first
piggybacking code `\mathcal{C}_1(n, k, m, L)`, adding `piggyback1 hMDS hdim a ⟨t.1 - (k + 1), _⟩
⟨m - 1 - y.1, _⟩` at parity cells `(t, y)` with `k + 1 ≤ t.1` and `m - L ≤ y.1`. -/
noncomputable def code1Encode (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k) :
    (Fin m → (Fin k → F)) →ₗ[F] (Fin n → (Fin m → F)) where
  toFun a t y :=
    encodeMDS hMDS hdim (a y) t +
      if h : k + 1 ≤ t.1 ∧ m - L ≤ y.1 then
        piggyback1 hMDS hdim a (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
          (⟨m - 1 - y.1, by omega⟩ : Fin L)
      else 0
  map_add' a₁ a₂ := by
    ext t y
    dsimp
    rw [map_add, Pi.add_apply]
    split_ifs with h
    · rw [piggyback1_add]
      ring
    · ring
  map_smul' c a := by
    ext t y
    dsimp
    change encodeMDS hMDS hdim (c • a y) t +
        (if h : k + 1 ≤ t.1 ∧ m - L ≤ y.1 then
          piggyback1 hMDS hdim (c • a) (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
            (⟨m - 1 - y.1, by omega⟩ : Fin L)
        else 0) =
      c * (encodeMDS hMDS hdim (a y) t +
        if h : k + 1 ≤ t.1 ∧ m - L ≤ y.1 then
          piggyback1 hMDS hdim a (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
            (⟨m - 1 - y.1, by omega⟩ : Fin L)
        else 0)
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [piggyback1_smul]
      ring
    · ring

/-- Defining equation for `code1Encode`. -/
theorem code1Encode_def (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (t : Fin n) (y : Fin m) :
    code1Encode m L hMDS hdim a t y =
      encodeMDS hMDS hdim (a y) t +
        if h : k + 1 ≤ t.1 ∧ m - L ≤ y.1 then
          piggyback1 hMDS hdim a (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
            (⟨m - 1 - y.1, by omega⟩ : Fin L)
        else 0 := rfl

/-- On data rows (`t.1 < k`), `code1Encode` outputs the systematic data symbol `a y ⟨t.1, ht⟩`. -/
@[simp]
theorem code1Encode_data (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (t : Fin n) (ht : t.1 < k) (y : Fin m) :
    code1Encode m L hMDS hdim a t y = a y ⟨t.1, ht⟩ := by
  rw [code1Encode_def]
  split_ifs with h
  · omega
  · rw [add_zero, encodeMDS_data hMDS hdim (a y) t ht]

/-- On the first parity row (`t.1 = k`), `code1Encode` outputs the unpiggybacked first parity
symbol `paritySym hMDS hdim ⟨0, _⟩ (a y)`. -/
@[simp]
theorem code1Encode_first_parity (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k)
    (a : Fin m → (Fin k → F)) (t : Fin n) (ht : t.1 = k) (y : Fin m) :
    code1Encode m L hMDS hdim a t y =
      paritySym hMDS hdim ⟨0, by have := t.2; omega⟩ (a y) := by
  rw [code1Encode_def]
  split_ifs with h
  · omega
  · rw [add_zero, encodeMDS_parity hMDS hdim (a y) t (by omega)]
    exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a y)) (Fin.ext (by dsimp; omega))

/-- On unpiggybacked parity cells (`k ≤ t.1` and `y.1 < m - L`), `code1Encode` outputs the raw
base MDS parity symbol `paritySym hMDS hdim ⟨t.1 - k, _⟩ (a y)`. -/
@[simp]
theorem code1Encode_parity_unpiggybacked (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k) (a : Fin m → (Fin k → F))
    (t : Fin n) (ht : k ≤ t.1) (y : Fin m) (hy : y.1 < m - L) :
    code1Encode m L hMDS hdim a t y = paritySym hMDS hdim ⟨t.1 - k, by omega⟩ (a y) := by
  rw [code1Encode_def]
  split_ifs with h
  · omega
  · rw [add_zero, encodeMDS_parity hMDS hdim (a y) t ht]

/-- On piggybacked parity cells (`k + 1 ≤ t.1` and `m - L ≤ y.1`), `code1Encode` adds
`piggyback1 hMDS hdim a ⟨t.1 - (k + 1), _⟩ ⟨m - 1 - y.1, _⟩` to the base MDS parity symbol. -/
@[simp]
theorem code1Encode_parity_piggybacked (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k) (a : Fin m → (Fin k → F))
    (t : Fin n) (ht : k + 1 ≤ t.1) (y : Fin m) (hy : m - L ≤ y.1) :
    code1Encode m L hMDS hdim a t y =
      paritySym hMDS hdim ⟨t.1 - k, by omega⟩ (a y) +
        piggyback1 hMDS hdim a (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
          (⟨m - 1 - y.1, by omega⟩ : Fin L) := by
  rw [code1Encode_def]
  split_ifs with h
  · rw [encodeMDS_parity hMDS hdim (a y) t (by omega)]
  · exact absurd ⟨ht, hy⟩ h

/-- Injectivity of `code1Encode`. -/
theorem injective_code1Encode (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k) :
    Function.Injective (code1Encode m L hMDS hdim) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  ext y j
  have hcell : code1Encode m L hMDS hdim a ⟨j.1, j.2.trans_le hk⟩ y = 0 :=
    congrFun (congrFun ha ⟨j.1, j.2.trans_le hk⟩) y
  rw [code1Encode_data m L hMDS hdim a ⟨j.1, j.2.trans_le hk⟩ j.2 y] at hcell
  exact hcell

/-- The first piggybacking code `\mathcal{C}_1(n, k, m, L)` as an `F`-linear array code in
`Fin n → (Fin m → F)`. -/
noncomputable def code1 (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    TauCeti.LinearArrayCode F (Fin n) (Fin m) :=
  LinearMap.range (code1Encode m L hMDS hdim)

/-- Defining equation for `code1`. -/
theorem code1_def (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    code1 m L hMDS hdim = LinearMap.range (code1Encode m L hMDS hdim) := rfl

/-- Membership characterization for `code1`. -/
@[simp, grind =]
theorem mem_code1_iff (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    {c : Fin n → (Fin m → F)} :
    c ∈ code1 m L hMDS hdim ↔ ∃ a : Fin m → (Fin k → F), code1Encode m L hMDS hdim a = c :=
  Iff.rfl

/-- Exact `F`-dimension `Module.finrank F (code1 m L hMDS hdim) = k * m`. -/
theorem finrank_code1 (m L : ℕ) (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    Module.finrank F (code1 m L hMDS hdim) = k * m := by
  rw [code1_def, LinearMap.finrank_range_of_inj (injective_code1Encode m L hMDS hdim),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm]

/-- `code1 m L hMDS hdim` is an `(n, k)` MDS array code: any `k` out of `n` rows recover all
`k * m` data symbols. -/
theorem isMDSArrayCode_code1 (m L : ℕ) (hMDS : TauCeti.IsMDS C₀)
    (hdim : Module.finrank F C₀ = k) :
    TauCeti.IsMDSArrayCode (code1 m L hMDS hdim) k := by
  rw [TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero]
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  refine ⟨by simpa using hk, ?_, ?_⟩
  · rw [finrank_code1 m L hMDS hdim, Fintype.card_fin]
  · intro Fset hF c hc hc0
    rw [mem_code1_iff] at hc
    obtain ⟨a, rfl⟩ := hc
    have hScard : Fsetᶜ.ncard = k := by
      have hsum := Set.ncard_add_ncard_compl Fset
      rw [Fintype.card_fin] at hF
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hF] at hsum
      omega
    have ha_zero : ∀ idx : ℕ, ∀ y : Fin m, y.1 = idx → a y = 0 := by
      intro idx
      induction idx using Nat.strongRecOn with
      | ind idx ih =>
        intro y hy
        have hy_lt : y.1 < m := y.2
        have hcol : ∀ t : Fin n,
            code1Encode m L hMDS hdim a t y = encodeMDS hMDS hdim (a y) t := by
          intro t
          rw [code1Encode_def]
          split_ifs with hcell
          · have hpb : piggyback1 hMDS hdim a
                (⟨t.1 - (k + 1), by omega⟩ : Fin (n - k - 1))
                (⟨m - 1 - y.1, by omega⟩ : Fin L) = 0 := by
              apply piggyback1_eq_zero_of_lt
              intro y' hy'
              change y'.1 < m - (m - 1 - y.1 + 1) at hy'
              exact ih y'.1 (by omega) y' rfl
            rw [hpb, add_zero]
          · exact add_zero _
        have hS_zero : (fun i : ↥(Fsetᶜ) ↦ encodeMDS hMDS hdim (a y) i.1) =
            (0 : ↥(Fsetᶜ) → F) := by
          ext i
          rw [← hcol i.1]
          exact congrFun (hc0 i.1 i.2) y
        have hrec := mdsRecoverLinear_apply hMDS hdim hScard (a y)
        rw [hS_zero, map_zero] at hrec
        exact hrec.symm
    have ha0 : a = 0 := by
      ext y j
      exact congrFun (ha_zero y.1 y rfl) j
    rw [ha0, map_zero]

end Code1MDS

/-! ### Example 1 and parity-symbol non-collision lemmas -/

section ExamplesAndLemma1

private lemma sum_fin5_fin2_ite {F : Type*} [AddCommMonoid F] (f : Fin 5 → Fin 2 → F)
    (P : Fin 5 → Fin 2 → Prop) [DecidableRel P] :
    (∑ x : Fin 5, ∑ y : Fin 2, if P x y then f x y else 0) =
      (if P 0 0 then f 0 0 else 0) + (if P 0 1 then f 0 1 else 0) +
      ((if P 1 0 then f 1 0 else 0) + (if P 1 1 then f 1 1 else 0)) +
      ((if P 2 0 then f 2 0 else 0) + (if P 2 1 then f 2 1 else 0)) +
      ((if P 3 0 then f 3 0 else 0) + (if P 3 1 then f 3 1 else 0)) +
      ((if P 4 0 then f 4 0 else 0) + (if P 4 1 then f 4 1 else 0)) := by
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_two, Fin.isValue]

/-- Exact verification of all eight piggyback formulas for `(n, k, m, L) = (11, 6, 4, 2)`
(`0`-indexed `α : Fin 4`, `β : Fin 2`). -/
theorem example1_piggyback_formulas {F : Type*} [Field F] [DecidableEq F]
    {C₀ : LinearCode F (Fin 11)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = 6)
    (a : Fin 4 → (Fin 6 → F)) :
    piggyback1 (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨0, by decide⟩ =
      a 0 0 + a 1 1 + a 2 2 + a 0 4 + a 1 5 ∧
    piggyback1 (L := 2) hMDS hdim a ⟨1, by decide⟩ ⟨0, by decide⟩ =
      a 1 0 + a 2 1 + a 0 3 + a 1 4 + a 2 5 ∧
    piggyback1 (L := 2) hMDS hdim a ⟨2, by decide⟩ ⟨0, by decide⟩ =
      a 2 0 + a 0 2 + a 1 3 + a 2 4 ∧
    piggyback1 (L := 2) hMDS hdim a ⟨3, by decide⟩ ⟨0, by decide⟩ =
      a 0 1 + a 1 2 + a 2 3 + a 0 5 ∧
    piggyback1 (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨1, by decide⟩ =
      paritySym hMDS hdim (⟨0, by decide⟩ : Fin (11 - 6)) (a 0) +
        paritySym hMDS hdim (⟨3, by decide⟩ : Fin (11 - 6)) (a 1) +
        paritySym hMDS hdim (⟨4, by decide⟩ : Fin (11 - 6)) (a 0) ∧
    piggyback1 (L := 2) hMDS hdim a ⟨1, by decide⟩ ⟨1, by decide⟩ =
      paritySym hMDS hdim (⟨0, by decide⟩ : Fin (11 - 6)) (a 1) +
        paritySym hMDS hdim (⟨1, by decide⟩ : Fin (11 - 6)) (a 0) +
        paritySym hMDS hdim (⟨4, by decide⟩ : Fin (11 - 6)) (a 1) ∧
    piggyback1 (L := 2) hMDS hdim a ⟨2, by decide⟩ ⟨1, by decide⟩ =
      paritySym hMDS hdim (⟨1, by decide⟩ : Fin (11 - 6)) (a 1) +
        paritySym hMDS hdim (⟨2, by decide⟩ : Fin (11 - 6)) (a 0) ∧
    piggyback1 (L := 2) hMDS hdim a ⟨3, by decide⟩ ⟨1, by decide⟩ =
      paritySym hMDS hdim (⟨2, by decide⟩ : Fin (11 - 6)) (a 1) +
        paritySym hMDS hdim (⟨3, by decide⟩ : Fin (11 - 6)) (a 0) := by
  have hc00 : piggyback1Count 11 6 4 2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 := by decide
  have hc10 : piggyback1Count 11 6 4 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = 5 := by decide
  have hc20 : piggyback1Count 11 6 4 2 ⟨2, by decide⟩ ⟨0, by decide⟩ = 4 := by decide
  have hc30 : piggyback1Count 11 6 4 2 ⟨3, by decide⟩ ⟨0, by decide⟩ = 4 := by decide
  have hc01 : piggyback1Count 11 6 4 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
  have hc11 : piggyback1Count 11 6 4 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
  have hc21 : piggyback1Count 11 6 4 2 ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by decide
  have hc31 : piggyback1Count 11 6 4 2 ⟨3, by decide⟩ ⟨1, by decide⟩ = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [piggyback1_of_lt_last hMDS hdim a _ (by decide), hc00, Fin.sum_univ_five]
    norm_num
    have h1 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have h5 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    have h9 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩
    have h13 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩
    have h17 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨1, by decide⟩
    dsimp at h1 h5 h9 h13 h17
    rw [h1, h5, h9, h13, h17]
    repeat rw [encodeMDS_data hMDS hdim _ _ (by decide)]
    rfl
  · rw [piggyback1_of_lt_last hMDS hdim a _ (by decide), hc10, Fin.sum_univ_five]
    norm_num
    have h2 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    have h6 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    have h10 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩
    have h14 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩
    have h18 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩
    dsimp at h2 h6 h10 h14 h18
    rw [h2, h6, h10, h14, h18]
    repeat rw [encodeMDS_data hMDS hdim _ _ (by decide)]
    rfl
  · rw [piggyback1_of_lt_last hMDS hdim a _ (by decide), hc20, Fin.sum_univ_four]
    norm_num
    have h3 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
    have h7 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
    have h11 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
    have h15 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩
    dsimp at h3 h7 h11 h15
    rw [h3, h7, h11, h15]
    repeat rw [encodeMDS_data hMDS hdim _ _ (by decide)]
    rfl
  · rw [piggyback1_of_lt_last hMDS hdim a _ (by decide), hc30, Fin.sum_univ_four]
    norm_num
    have h4 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    have h8 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    have h12 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
    have h16 := protectSym1_table (L := 2) hMDS hdim a ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨0, by decide⟩
    dsimp at h4 h8 h12 h16
    rw [h4, h8, h12, h16]
    repeat rw [encodeMDS_data hMDS hdim _ _ (by decide)]
    rfl
  · rw [piggyback1_last hMDS hdim a _ rfl, hc01, Fin.sum_univ_one]
    rw [protectSym1_of_nonpos hMDS hdim a _ (by decide), zero_add]
    simp only [Nat.reduceSubDiff]
    rw [sum_fin5_fin2_ite]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  · rw [piggyback1_last hMDS hdim a _ rfl, hc11, Fin.sum_univ_one]
    rw [protectSym1_of_nonpos hMDS hdim a _ (by decide), zero_add]
    simp only [Nat.reduceSubDiff]
    rw [sum_fin5_fin2_ite]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  · rw [piggyback1_last hMDS hdim a _ rfl, hc21]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.reduceSubDiff]
    rw [sum_fin5_fin2_ite]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  · rw [piggyback1_last hMDS hdim a _ rfl, hc31]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.reduceSubDiff]
    rw [sum_fin5_fin2_ite]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num

/-- Concrete non-vacuity instantiation of `\mathcal{C}_1(11, 6, 4, 2)` over `ZMod 11` using the
`(11, 6)` Reed–Solomon base code `rsBaseCode 11 11 6`. -/
theorem example1_rs_isMDSArrayCode :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    TauCeti.IsMDSArrayCode
      (code1 4 2
        (isMDS_rsBaseCode (p := 11) (n := 11) (k := 6) (by decide) (by decide) (by decide))
        (finrank_rsBaseCode (p := 11) (n := 11) (k := 6) (by decide) (by decide))) 6 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact isMDSArrayCode_code1 4 2 _ _

/-- Parity-symbol row uniqueness: for fixed `α : Fin (n - k - 1)` and parity row `x : Fin (n - k)`,
at most one column `y : Fin (m - L)` satisfies the parity-sum inclusion condition. -/
theorem lemma1_part1 {n k m L : ℕ} (hmr : m ≤ n - k) (hL1 : 1 ≤ L)
    (α : Fin (n - k - 1)) (x : Fin (n - k)) {y₁ y₂ : Fin (m - L)}
    (h1 : x.1 + y₁.1 = α.1 ∨ x.1 + y₁.1 + 1 = α.1 + (n - k))
    (h2 : x.1 + y₂.1 = α.1 ∨ x.1 + y₂.1 + 1 = α.1 + (n - k)) :
    y₁ = y₂ := by
  ext
  have hy₁ : y₁.1 < m - L := y₁.2
  have hy₂ : y₂.1 < m - L := y₂.2
  omega

/-- Repaired parity-symbol non-self-row property: excluding the boundary case `(m, L) = (n - k, 1)`
via `hmL : m < n - k ∨ 2 ≤ L`, no parity symbol used in computing `g(α + 1, L)` lies in parity
row `α + 1` where `g(α + 1, L)` is added. -/
theorem lemma1_part2_repaired {n k m L : ℕ}
    (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hmL : m < n - k ∨ 2 ≤ L)
    (α : Fin (n - k - 1)) (x : Fin (n - k)) (y : Fin (m - L))
    (h : x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (n - k)) :
    x.1 ≠ α.1 + 1 := by
  have hy : y.1 < m - L := y.2
  omega

/-- Concrete boundary counterexample at `(n, k, m, L) = (8, 4, 4, 1)` showing that when
`m = n - k` and `L = 1`, the parity symbol at `(x, y) = (1, 2)` (`0`-indexed) satisfies both
the parity-sum inclusion condition for `α = 0` and `x = α + 1`. -/
theorem lemma1_part2_counterexample :
    ∃ (α : Fin (8 - 4 - 1)) (x : Fin (8 - 4)) (y : Fin (4 - 1)),
      (x.1 + y.1 = α.1 ∨ x.1 + y.1 + 1 = α.1 + (8 - 4)) ∧ x.1 = α.1 + 1 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, Or.inr rfl, rfl⟩

end ExamplesAndLemma1

end Papers.arxiv_2209_09691
