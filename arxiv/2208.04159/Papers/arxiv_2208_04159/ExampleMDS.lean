module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.MDS

import Papers.arxiv_2208_04159.CaseOne

/-!
# Concrete `(9, 5)` Example MDS Theorems for MSR Array Codes

This module proves the concrete `(9, 5)` MDS recovery and MDS property theorems for the explicit
$(n, k)$-MSR array code construction (`Section \ref{subsect:MDS}`, lines 260–495 of `main.tex`,
`arXiv:2208.04159v1`).

## Main declarations

* `Papers.arxiv_2208_04159.msrCode_example_recover_0135`
* `Papers.arxiv_2208_04159.msrCode_example_recover_0125`
* `Papers.arxiv_2208_04159.isMDSArrayCode_msrCode_example`

## Source correspondence

`main.tex`:
* `Section \ref{subsect:MDS}` (lines 260–495):
  `Papers.arxiv_2208_04159.msrCode_example_recover_0135`,
  `Papers.arxiv_2208_04159.msrCode_example_recover_0125`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_msrCode_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix
open TauCeti

/-! ### Concrete `(9, 5)` example MDS theorems (`Section \ref{subsect:MDS}`) -/

section ConcreteExampleMDS

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ p : Fin 9, f p) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]; abel

private lemma vandermondeCol_four_eq_zero {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam) {idx : Fin 4 → Fin 18} (hidx : Function.Injective idx)
    {c₀ c₁ c₂ c₃ : F}
    (hsum : c₀ • vandermondeCol 4 (lam (idx 0)) + c₁ • vandermondeCol 4 (lam (idx 1)) +
      c₂ • vandermondeCol 4 (lam (idx 2)) + c₃ • vandermondeCol 4 (lam (idx 3)) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hli := linearIndependent_vandermondeCol (le_rfl : 4 ≤ 4) (hlam.comp hidx)
  have hlin : (∑ j : Fin 4, ![c₀, c₁, c₂, c₃] j • vandermondeCol 4 (lam (idx j))) = 0 := by
    rw [Fin.sum_univ_four]; simpa [add_assoc] using hsum
  have hc := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂, c₃] hlin
  exact ⟨hc 0, hc 1, hc 2, hc 3⟩

private lemma vandermondeCol_three_eq_zero {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam) {idx : Fin 3 → Fin 18} (hidx : Function.Injective idx)
    {c₀ c₁ c₂ : F}
    (hsum : c₀ • vandermondeCol 4 (lam (idx 0)) + c₁ • vandermondeCol 4 (lam (idx 1)) +
      c₂ • vandermondeCol 4 (lam (idx 2)) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hli := linearIndependent_vandermondeCol (by decide : 3 ≤ 4) (hlam.comp hidx)
  have hlin : (∑ j : Fin 3, ![c₀, c₁, c₂] j • vandermondeCol 4 (lam (idx j))) = 0 := by
    rw [Fin.sum_univ_three]; simpa [add_assoc] using hsum
  have hc := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂] hlin
  exact ⟨hc 0, hc 1, hc 2⟩

private lemma example_sum_0 {F : Type*} [CommRing F] (lam : Fin 18 → F) (v : Fin 8 → F)
    (q : Fin 4) :
    let e : Fin 8 := ⟨2 * q.1, by omega⟩; let o : Fin 8 := ⟨2 * q.1 + 1, by omega⟩
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 0 e b) = v e • vandermondeCol 4 (lam 0) +
        v o • (vandermondeCol 4 (lam 0) - vandermondeCol 4 (lam 1)) ∧
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 0 o b) = v o • vandermondeCol 4 (lam 1) := by
  fin_cases q <;> constructor <;> simp [Fin.sum_univ_eight, msrBlockVec_example_0]

private lemma example_sum_1 {F : Type*} [CommRing F] (lam : Fin 18 → F) (v : Fin 8 → F)
    (q : Fin 4) :
    let e : Fin 8 := ⟨2 * q.1, by omega⟩; let o : Fin 8 := ⟨2 * q.1 + 1, by omega⟩
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 1 e b) = v e • vandermondeCol 4 (lam 2) ∧
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 1 o b) = v e • (vandermondeCol 4 (lam 3) -
      vandermondeCol 4 (lam 2)) + v o • vandermondeCol 4 (lam 3) := by
  fin_cases q <;> constructor <;> simp [Fin.sum_univ_eight, msrBlockVec_example_1]

private lemma example_sum_2 {F : Type*} [CommRing F] (lam : Fin 18 → F) (v : Fin 8 → F)
    (q : Fin 4) :
    let e : Fin 8 := ⟨2 * q.1, by omega⟩; let o : Fin 8 := ⟨2 * q.1 + 1, by omega⟩
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 2 e b) = v e • vandermondeCol 4 (lam 4) ∧
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 2 o b) = v o • vandermondeCol 4 (lam 5) := by
  fin_cases q <;> constructor <;> simp [msrBlockVec_example_2]

private lemma example_sum_3 {F : Type*} [CommRing F] (lam : Fin 18 → F) (v : Fin 8 → F)
    (q : Fin 2) :
    let a0 : Fin 8 := ⟨4 * q.1, by omega⟩; let a1 : Fin 8 := ⟨4 * q.1 + 1, by omega⟩
    let a2 : Fin 8 := ⟨4 * q.1 + 2, by omega⟩; let a3 : Fin 8 := ⟨4 * q.1 + 3, by omega⟩
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 3 a2 b) = v a2 • vandermondeCol 4 (lam 7) ∧
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 3 a3 b) = v a3 • vandermondeCol 4 (lam 7) ∧
    (v a2 = 0 → (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 3 a0 b) = v a0 • vandermondeCol 4 (lam 6)) ∧
    (v a3 = 0 → (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 3 a1 b) =
      v a1 • vandermondeCol 4 (lam 6)) := by
  fin_cases q
  · refine ⟨by simp [msrBlockVec_example_3], by simp [msrBlockVec_example_3],
      fun h ↦ by have h' : v 2 = 0 := h; simp [msrBlockVec_example_3, Fin.sum_univ_eight, h'],
      fun h ↦ by have h' : v 3 = 0 := h; simp [msrBlockVec_example_3, Fin.sum_univ_eight, h']⟩
  · refine ⟨by simp [msrBlockVec_example_3], by simp [msrBlockVec_example_3],
      fun h ↦ by have h' : v 6 = 0 := h; simp [msrBlockVec_example_3, Fin.sum_univ_eight, h'],
      fun h ↦ by have h' : v 7 = 0 := h; simp [msrBlockVec_example_3, Fin.sum_univ_eight, h']⟩

private lemma example_sum_5 {F : Type*} [CommRing F] (lam : Fin 18 → F) (v : Fin 8 → F)
    (q : Fin 4) :
    let e : Fin 8 := ⟨2 * q.1, by omega⟩; let o : Fin 8 := ⟨2 * q.1 + 1, by omega⟩
    let idx5 : Fin 18 := if q.1 % 2 = 0 then 10 else 11
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 5 e b) = v e • vandermondeCol 4 (lam idx5) ∧
    (∑ b : Fin 8, v b • msrBlockVec 3 4 lam 5 o b) = v o • vandermondeCol 4 (lam idx5) := by
  fin_cases q <;> constructor <;> simp [msrBlockVec_example_5]

private lemma example_0135_pair_eq_zero {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam) {idx3 idx5 : Fin 18}
    (hinjA : Function.Injective ![0, 3, idx3, idx5])
    (hinjB : Function.Injective ![1, 2, idx3, idx5])
    {x0e x0o x1e x1o x3e x3o x5e x5o : F}
    (he : x0e • vandermondeCol 4 (lam 0) +
      x0o • (vandermondeCol 4 (lam 0) - vandermondeCol 4 (lam 1)) +
      x1e • vandermondeCol 4 (lam 2) +
      x3e • vandermondeCol 4 (lam idx3) + x5e • vandermondeCol 4 (lam idx5) = 0)
    (ho : x0o • vandermondeCol 4 (lam 1) +
      x1e • (vandermondeCol 4 (lam 3) - vandermondeCol 4 (lam 2)) +
      x1o • vandermondeCol 4 (lam 3) +
      x3o • vandermondeCol 4 (lam idx3) + x5o • vandermondeCol 4 (lam idx5) = 0) :
    x0e = 0 ∧ x0o = 0 ∧ x1e = 0 ∧ x1o = 0 ∧ x3e = 0 ∧ x3o = 0 ∧ x5e = 0 ∧ x5o = 0 := by
  have hadd : (x0e + x0o) • vandermondeCol 4 (lam 0) + (x1e + x1o) • vandermondeCol 4 (lam 3) +
      (x3e + x3o) • vandermondeCol 4 (lam idx3) +
      (x5e + x5o) • vandermondeCol 4 (lam idx5) = 0 := by
    have heo := congrArg₂ HAdd.hAdd he ho; rw [add_zero] at heo; rw [← heo]; ext k; simp; ring
  obtain ⟨hs0, hs1, hs3, hs5⟩ := vandermondeCol_four_eq_zero hlam hinjA hadd
  have hx0e : x0e = -x0o := eq_neg_of_add_eq_zero_left hs0
  have hx1o : x1o = -x1e := eq_neg_of_add_eq_zero_right hs1
  have he' : (-x0o) • vandermondeCol 4 (lam 1) + x1e • vandermondeCol 4 (lam 2) +
      x3e • vandermondeCol 4 (lam idx3) + x5e • vandermondeCol 4 (lam idx5) = 0 := by
    rw [← he, hx0e]; ext k; simp; ring
  obtain ⟨hx0o_neg, hx1e, hx3e, hx5e⟩ := vandermondeCol_four_eq_zero hlam hinjB he'
  have hx0o : x0o = 0 := neg_eq_zero.mp hx0o_neg
  rw [hx0o, neg_zero] at hx0e; rw [hx1e, neg_zero] at hx1o
  rw [hx3e, zero_add] at hs3; rw [hx5e, zero_add] at hs5
  exact ⟨hx0e, hx0o, hx1e, hx1o, hx3e, hs3, hx5e, hs5⟩

/-- Concrete `(9, 5)` erasure recovery for pattern `{0, 1, 3, 5}`: any codeword of
`msrCode 3 4 lam` supported on `{0, 1, 3, 5}` is identically zero when `lam` is injective. -/
theorem msrCode_example_recover_0135 {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam) {c : Fin 9 → (Fin 8 → F)}
    (hc : c ∈ msrCode 3 4 lam) (hc0 : ∀ i ∉ ({0, 1, 3, 5} : Set (Fin 9)), c i = 0) :
    c = 0 := by
  have hrow : ∀ a : Fin 8, (∑ b : Fin 8, c 0 b • msrBlockVec 3 4 lam 0 a b) +
      (∑ b : Fin 8, c 1 b • msrBlockVec 3 4 lam 1 a b) +
      (∑ b : Fin 8, c 3 b • msrBlockVec 3 4 lam 3 a b) +
      (∑ b : Fin 8, c 5 b • msrBlockVec 3 4 lam 5 a b) = 0 := fun a ↦ by
    have ha := (mem_msrCode_iff.mp hc) a; rw [sum_fin_nine] at ha
    simpa [hc0 2 (by decide), hc0 4 (by decide), hc0 6 (by decide), hc0 7 (by decide),
      hc0 8 (by decide), add_assoc] using ha
  have hhalf : ∀ (q : Fin 2) (m : Fin 4), c 0 ⟨4 * q.1 + m.1, by omega⟩ = 0 ∧
      c 1 ⟨4 * q.1 + m.1, by omega⟩ = 0 ∧ c 3 ⟨4 * q.1 + m.1, by omega⟩ = 0 ∧
      c 5 ⟨4 * q.1 + m.1, by omega⟩ = 0 := by
    intro q
    let a0 : Fin 8 := ⟨4 * q.1, by omega⟩; let a1 : Fin 8 := ⟨4 * q.1 + 1, by omega⟩
    let a2 : Fin 8 := ⟨4 * q.1 + 2, by omega⟩; let a3 : Fin 8 := ⟨4 * q.1 + 3, by omega⟩
    let q0 : Fin 4 := ⟨2 * q.1, by omega⟩; let q1 : Fin 4 := ⟨2 * q.1 + 1, by omega⟩
    have hr2 := hrow a2; have hr3 := hrow a3
    have s01 := example_sum_0 lam (c 0) q1; have s11 := example_sum_1 lam (c 1) q1
    have s31 := example_sum_3 lam (c 3) q; have s51 := example_sum_5 lam (c 5) q1
    rw [show (⟨2 * q1.1, by omega⟩ : Fin 8) = a2 from Fin.ext (by dsimp [q1, a2]; omega),
      show (⟨2 * q1.1 + 1, by omega⟩ : Fin 8) = a3 from Fin.ext (by dsimp [q1, a3]; omega)]
      at s01 s11 s51
    rw [show (if q1.1 % 2 = 0 then (10 : Fin 18) else 11) = 11 by dsimp [q1]; simp] at s51
    rw [s01.1, s11.1, s31.1, s51.1] at hr2
    rw [s01.2, s11.2, s31.2.1, s51.2, ← add_assoc (c 0 a3 • _)] at hr3
    obtain ⟨c0_2, c0_3, c1_2, c1_3, c3_2, c3_3, c5_2, c5_3⟩ :=
      example_0135_pair_eq_zero hlam (by decide) (by decide) hr2 hr3
    have hr0 := hrow a0; have hr1 := hrow a1
    have s00 := example_sum_0 lam (c 0) q0; have s10 := example_sum_1 lam (c 1) q0
    have s50 := example_sum_5 lam (c 5) q0
    rw [show (⟨2 * q0.1, by omega⟩ : Fin 8) = a0 from Fin.ext (by dsimp [q0, a0]; omega),
      show (⟨2 * q0.1 + 1, by omega⟩ : Fin 8) = a1 from Fin.ext (by dsimp [q0, a1]; omega)]
      at s00 s10 s50
    rw [show (if q0.1 % 2 = 0 then (10 : Fin 18) else 11) = 10 by dsimp [q0]; simp] at s50
    rw [s00.1, s10.1, s31.2.2.1 c3_2, s50.1] at hr0
    rw [s00.2, s10.2, s31.2.2.2 c3_3, s50.2, ← add_assoc (c 0 a1 • _)] at hr1
    obtain ⟨c0_0, c0_1, c1_0, c1_1, c3_0, c3_1, c5_0, c5_1⟩ :=
      example_0135_pair_eq_zero hlam (by decide) (by decide) hr0 hr1
    intro m; fin_cases m <;> [exact ⟨c0_0, c1_0, c3_0, c5_0⟩; exact ⟨c0_1, c1_1, c3_1, c5_1⟩;
      exact ⟨c0_2, c1_2, c3_2, c5_2⟩; exact ⟨c0_3, c1_3, c3_3, c5_3⟩]
  ext p a; have hqa := hhalf ⟨a.1 / 4, by omega⟩ ⟨a.1 % 4, by omega⟩
  rw [show (⟨4 * (a.1 / 4) + a.1 % 4, by omega⟩ : Fin 8) = a from Fin.ext (by dsimp; omega)] at hqa
  fin_cases p <;> [exact hqa.1; exact hqa.2.1; exact congrFun (hc0 2 (by decide)) a;
    exact hqa.2.2.1; exact congrFun (hc0 4 (by decide)) a; exact hqa.2.2.2;
    exact congrFun (hc0 6 (by decide)) a; exact congrFun (hc0 7 (by decide)) a;
    exact congrFun (hc0 8 (by decide)) a]

private lemma poly_dot_five {F : Type*} [CommSemiring F] (p : Polynomial F)
    (hp : 1 + p.natDegree ≤ 4) (a₀ a₁ a₂ a₃ a₄ x₀ x₁ x₂ x₃ x₄ : F) :
    (∑ m : Fin 4, p.coeff m.1 * (a₀ • vandermondeCol 4 x₀ + a₁ • vandermondeCol 4 x₁ +
      a₂ • vandermondeCol 4 x₂ + a₃ • vandermondeCol 4 x₃ + a₄ • vandermondeCol 4 x₄) m) =
      p.eval x₀ * a₀ + p.eval x₁ * a₁ + p.eval x₂ * a₂ + p.eval x₃ * a₃ + p.eval x₄ * a₄ := by
  have hev : ∀ x, (∑ m : Fin 4, p.coeff m.1 * vandermondeCol 4 x m) = p.eval x := fun x ↦ by
    simpa using poly_mul_vandermondeCol p hp x (0 : Fin 1)
  have hterm : ∀ m : Fin 4, p.coeff m.1 * (a₀ • vandermondeCol 4 x₀ + a₁ • vandermondeCol 4 x₁ +
      a₂ • vandermondeCol 4 x₂ + a₃ • vandermondeCol 4 x₃ + a₄ • vandermondeCol 4 x₄) m =
      (p.coeff m.1 * vandermondeCol 4 x₀ m) * a₀ + (p.coeff m.1 * vandermondeCol 4 x₁ m) * a₁ +
      (p.coeff m.1 * vandermondeCol 4 x₂ m) * a₂ + (p.coeff m.1 * vandermondeCol 4 x₃ m) * a₃ +
      (p.coeff m.1 * vandermondeCol 4 x₄ m) * a₄ := fun m ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hev]

/-- Concrete `(9, 5)` erasure recovery for pattern `{0, 1, 2, 5}`: any codeword of
`msrCode 3 4 lam` supported on `{0, 1, 2, 5}` is identically zero under `hlam` and `hγ`. -/
theorem msrCode_example_recover_0125 {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : msrGamma (m := 3) lam 0 false ≠ msrGamma (m := 3) lam 0 true)
    {c : Fin 9 → (Fin 8 → F)} (hc : c ∈ msrCode 3 4 lam)
    (hc0 : ∀ i ∉ ({0, 1, 2, 5} : Set (Fin 9)), c i = 0) :
    c = 0 := by
  have hrow : ∀ a : Fin 8, (∑ b : Fin 8, c 0 b • msrBlockVec 3 4 lam 0 a b) +
      (∑ b : Fin 8, c 1 b • msrBlockVec 3 4 lam 1 a b) +
      (∑ b : Fin 8, c 2 b • msrBlockVec 3 4 lam 2 a b) +
      (∑ b : Fin 8, c 5 b • msrBlockVec 3 4 lam 5 a b) = 0 := fun a ↦ by
    have ha := (mem_msrCode_iff.mp hc) a; rw [sum_fin_nine] at ha
    simpa [hc0 3 (by decide), hc0 4 (by decide), hc0 6 (by decide), hc0 7 (by decide),
      hc0 8 (by decide), add_assoc] using ha
  have hpair : ∀ q : Fin 4,
      let e : Fin 8 := ⟨2 * q.1, by omega⟩; let o : Fin 8 := ⟨2 * q.1 + 1, by omega⟩
      c 0 e = 0 ∧ c 0 o = 0 ∧ c 1 e = 0 ∧ c 1 o = 0 ∧
      c 2 e = 0 ∧ c 2 o = 0 ∧ c 5 e = 0 ∧ c 5 o = 0 := by
    intro q e o
    let idx5 : Fin 18 := if q.1 % 2 = 0 then 10 else 11
    have hidx5_ge : 10 ≤ idx5.1 := by dsimp [idx5]; split_ifs <;> decide
    have hre := hrow e; have hro := hrow o
    have s0 := example_sum_0 lam (c 0) q; have s1 := example_sum_1 lam (c 1) q
    have s2 := example_sum_2 lam (c 2) q; have s5 := example_sum_5 lam (c 5) q
    rw [s0.1, s1.1, s2.1, s5.1] at hre; rw [s0.2, s1.2, s2.2, s5.2] at hro
    let y00 := c 0 e + c 0 o; let y11 := c 1 e + c 1 o
    have hre' : y00 • vandermondeCol 4 (lam 0) + (-c 0 o) • vandermondeCol 4 (lam 1) +
        c 1 e • vandermondeCol 4 (lam 2) + c 2 e • vandermondeCol 4 (lam 4) +
        c 5 e • vandermondeCol 4 (lam idx5) = 0 := by rw [← hre]; ext k; simp [y00]; ring
    have hro' : c 0 o • vandermondeCol 4 (lam 1) + (-c 1 e) • vandermondeCol 4 (lam 2) +
        y11 • vandermondeCol 4 (lam 3) + c 2 o • vandermondeCol 4 (lam 5) +
        c 5 o • vandermondeCol 4 (lam idx5) = 0 := by rw [← hro]; ext k; simp [y11]; ring
    let f0 : Polynomial F := (Polynomial.X - Polynomial.C (lam 0)) *
      (Polynomial.X - Polynomial.C (lam 4)) * (Polynomial.X - Polynomial.C (lam idx5))
    let f1 : Polynomial F := (Polynomial.X - Polynomial.C (lam 3)) *
      (Polynomial.X - Polynomial.C (lam 5)) * (Polynomial.X - Polynomial.C (lam idx5))
    have hdeg3 : ∀ a b d : F, 1 + ((Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C d)).natDegree ≤ 4 :=
      fun a b d ↦ by
        have := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b)) (q := Polynomial.X - Polynomial.C d)
        have := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C a)
          (q := Polynomial.X - Polynomial.C b)
        have := Polynomial.natDegree_X_sub_C_le a; have := Polynomial.natDegree_X_sub_C_le b
        have := Polynomial.natDegree_X_sub_C_le d; omega
    have hdot0 : -f0.eval (lam 1) * c 0 o + f0.eval (lam 2) * c 1 e = 0 := by
      have hs := congrArg (fun v : Fin 4 → F ↦ ∑ m : Fin 4, f0.coeff m.1 * v m) hre'
      rw [poly_dot_five f0 (hdeg3 _ _ _)] at hs; simp only [Pi.zero_apply, mul_zero,
        Finset.sum_const_zero] at hs
      rw [show f0.eval (lam 0) = 0 by simp [f0], show f0.eval (lam 4) = 0 by simp [f0],
        show f0.eval (lam idx5) = 0 by simp [f0]] at hs; rw [← hs]; ring
    have hdot1 : f1.eval (lam 1) * c 0 o - f1.eval (lam 2) * c 1 e = 0 := by
      have hs := congrArg (fun v : Fin 4 → F ↦ ∑ m : Fin 4, f1.coeff m.1 * v m) hro'
      rw [poly_dot_five f1 (hdeg3 _ _ _)] at hs; simp only [Pi.zero_apply, mul_zero,
        Finset.sum_const_zero] at hs
      rw [show f1.eval (lam 3) = 0 by simp [f1], show f1.eval (lam 5) = 0 by simp [f1],
        show f1.eval (lam idx5) = 0 by simp [f1]] at hs; rw [← hs]; ring
    have hdet_ne : f0.eval (lam 1) * f1.eval (lam 2) - f0.eval (lam 2) * f1.eval (lam 1) ≠ 0 := by
      have hcross := (msrGamma_ne_iff_cross hlam 0).mp hγ
      simp only [Fin.val_zero, mul_zero, zero_add] at hcross
      rw [show f0.eval (lam 1) * f1.eval (lam 2) - f0.eval (lam 2) * f1.eval (lam 1) =
          -((lam 1 - lam idx5) * (lam 2 - lam idx5)) *
          ((lam 1 - lam 3) * (lam 1 - lam 5) * ((lam 2 - lam 0) * (lam 2 - lam 4)) -
           (lam 2 - lam 3) * (lam 2 - lam 5) * ((lam 1 - lam 0) * (lam 1 - lam 4))) by
        simp [f0, f1]; ring]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (hlam.ne
        (Fin.ne_of_val_ne (by omega)))) (sub_ne_zero.mpr (hlam.ne (Fin.ne_of_val_ne (by omega))))))
        (sub_ne_zero.mpr hcross)
    have hc0o : c 0 o = 0 := (mul_eq_zero.mp (by
      calc (f0.eval (lam 1) * f1.eval (lam 2) - f0.eval (lam 2) * f1.eval (lam 1)) * c 0 o
          = -f1.eval (lam 2) * (-f0.eval (lam 1) * c 0 o + f0.eval (lam 2) * c 1 e) -
            f0.eval (lam 2) * (f1.eval (lam 1) * c 0 o - f1.eval (lam 2) * c 1 e) := by ring
        _ = 0 := by rw [hdot0, hdot1]; ring)).resolve_left hdet_ne
    have hf0_2_ne : f0.eval (lam 2) ≠ 0 := by
      simp only [f0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hlam.ne (by decide))) (sub_ne_zero.mpr
        (hlam.ne (by decide)))) (sub_ne_zero.mpr (hlam.ne (Fin.ne_of_val_ne (by omega))))
    have hc1e : c 1 e = 0 := by
      rw [hc0o, mul_zero, zero_add] at hdot0; exact (mul_eq_zero.mp hdot0).resolve_left hf0_2_ne
    have hre'' : y00 • vandermondeCol 4 (lam 0) + c 2 e • vandermondeCol 4 (lam 4) +
        c 5 e • vandermondeCol 4 (lam idx5) = 0 := by rw [← hre', hc0o, hc1e]; ext k; simp
    have hro'' : y11 • vandermondeCol 4 (lam 3) + c 2 o • vandermondeCol 4 (lam 5) +
        c 5 o • vandermondeCol 4 (lam idx5) = 0 := by rw [← hro', hc0o, hc1e]; ext k; simp
    have hinjA : Function.Injective ![0, 4, idx5] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
    have hinjB : Function.Injective ![3, 5, idx5] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
    obtain ⟨hy00, hc2e, hc5e⟩ := vandermondeCol_three_eq_zero hlam hinjA hre''
    obtain ⟨hy11, hc2o, hc5o⟩ := vandermondeCol_three_eq_zero hlam hinjB hro''
    exact ⟨by simpa [y00, hc0o] using hy00, hc0o, hc1e, by simpa [y11, hc1e] using hy11,
      hc2e, hc2o, hc5e, hc5o⟩
  ext p a; have hq := hpair ⟨a.1 / 2, by omega⟩
  rcases (by omega : a.1 % 2 = 0 ∨ a.1 % 2 = 1) with hm | hm
  · rw [show (⟨2 * (a.1 / 2), by omega⟩ : Fin 8) = a from Fin.ext (by dsimp; omega)] at hq
    fin_cases p <;> [exact hq.1; exact hq.2.2.1; exact hq.2.2.2.2.1;
      exact congrFun (hc0 3 (by decide)) a; exact congrFun (hc0 4 (by decide)) a;
      exact hq.2.2.2.2.2.2.1; exact congrFun (hc0 6 (by decide)) a;
      exact congrFun (hc0 7 (by decide)) a; exact congrFun (hc0 8 (by decide)) a]
  · rw [show (⟨2 * (a.1 / 2) + 1, by omega⟩ : Fin 8) = a from Fin.ext (by dsimp; omega)] at hq
    fin_cases p <;> [exact hq.2.1; exact hq.2.2.2.1; exact hq.2.2.2.2.2.1;
      exact congrFun (hc0 3 (by decide)) a; exact congrFun (hc0 4 (by decide)) a;
      exact hq.2.2.2.2.2.2.2; exact congrFun (hc0 6 (by decide)) a;
      exact congrFun (hc0 7 (by decide)) a; exact congrFun (hc0 8 (by decide)) a]

/-- Concrete `(9, 5)` MDS property: `msrCode 3 4 lam` is a `(9, 5)` MDS array code whenever
`lam : Fin 18 → F` is injective and `msrGamma lam i false ≠ msrGamma lam i true` for all
`i : Fin 3`. -/
theorem isMDSArrayCode_msrCode_example {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (msrCode 3 4 lam) 5 :=
  isMDSArrayCode_msrCode (by decide) hlam hγ

end ConcreteExampleMDS

end Papers.arxiv_2208_04159
