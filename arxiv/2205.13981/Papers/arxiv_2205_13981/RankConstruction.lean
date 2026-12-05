module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.RankBounds

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exact Rank Realization and Construction (Theorem 7)

Constructive rank realization from Section 3 of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):
1. Strict index types `P2Strict`, `P3Strict`, `MColIdx`, block equivalence `mColIdxEquivFin`, and
   matrices `matAbar`–`matEbar`, `matM` over $\mathbb{Z}_9$.
2. Carry-monomial evaluation `evalCarryMono`, exact rank `standardCode_zero_codeRank_eq`, and
   full column-rank `linearIndependent_evalCarryMono_matM`.
3. Arbitrary-subset rank realization `standardCode_subset_matM_codeRank_eq`, Theorem 7
   (`exists_codeRank_eq_iff`), and Example $(\alpha, \beta; 2, 4; 1)$.

## Main declarations

* `Papers.arxiv_2205_13981.P2Strict`, `Papers.arxiv_2205_13981.P3Strict`,
  `Papers.arxiv_2205_13981.MColIdx`, `Papers.arxiv_2205_13981.card_p2Strict_eq`,
  `Papers.arxiv_2205_13981.card_p3Strict_eq`, `Papers.arxiv_2205_13981.mColIdxEquivFin`.
* `Papers.arxiv_2205_13981.matAbar`–`Papers.arxiv_2205_13981.matEbar`,
  `Papers.arxiv_2205_13981.matM`, `Papers.arxiv_2205_13981.evalCarryMono`.
* `Papers.arxiv_2205_13981.standardCode_zero_codeRank_eq`,
  `Papers.arxiv_2205_13981.linearIndependent_evalCarryMono_matM`,
  `Papers.arxiv_2205_13981.finrank_span_eval_of_linearIndependent`,
  `Papers.arxiv_2205_13981.standardCode_subset_matM_codeRank_eq`,
  `Papers.arxiv_2205_13981.exists_codeRank_eq_iff`.
* `Papers.arxiv_2205_13981.example_241_rank_iff`, `Papers.arxiv_2205_13981.exampleS_2_4_1`,
  `Papers.arxiv_2205_13981.example_beta10_codeType_and_rank`.

## Source correspondence & errata

* `main.tex` (`arXiv:2205.13981v1`): Theorem 7 (`\label{th:7}`,
  lines 423–539), Example `(α, β; 2, 4; 1)` (lines 541–575), Remark (lines 577–580).
* Source discrepancies: None for the declarations in this file.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

/-! ### 1. Strict index types and column index of $M$ -/

/-- Strictly increasing pairs `(k, l)` in `Fin δ` (`k < l`), indexing columns of
$\bar{B}, \bar{C}, \bar{D}$. -/
abbrev P2Strict (δ : ℕ) : Type := {kl : Fin δ × Fin δ // kl.1 < kl.2}

/-- Strictly increasing triples `(x, y, z)` in `Fin δ` (`x < y ∧ y < z`), indexing columns of
$\bar{E}$. -/
abbrev P3Strict (δ : ℕ) : Type :=
  {xyz : Fin δ × Fin δ × Fin δ // xyz.1 < xyz.2.1 ∧ xyz.2.1 < xyz.2.2}

/-- Disjoint union column index type for $M = (\bar{A} \mid \bar{B} \mid \bar{C} \mid \bar{D}
\mid \bar{E})$. -/
abbrev MColIdx (δ : ℕ) : Type := Fin δ ⊕ P2Strict δ ⊕ P2Strict δ ⊕ P2Strict δ ⊕ P3Strict δ

private abbrev colA {δ : ℕ} (j : Fin δ) : MColIdx δ := Sum.inl j
private abbrev colB {δ : ℕ} (kl : P2Strict δ) : MColIdx δ := Sum.inr (Sum.inl kl)
private abbrev colC {δ : ℕ} (kl : P2Strict δ) : MColIdx δ := Sum.inr (Sum.inr (Sum.inl kl))
private abbrev colD {δ : ℕ} (kl : P2Strict δ) : MColIdx δ :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl kl)))
private abbrev colE {δ : ℕ} (xyz : P3Strict δ) : MColIdx δ :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz)))

private def p2StrictSuccEquiv (δ : ℕ) : P2Strict (δ + 1) ≃ Fin δ ⊕ P2Strict δ where
  toFun := fun ⟨⟨k, l⟩, hkl⟩ ↦
    if hl : l = Fin.last δ then Sum.inl ⟨k.1, by subst hl; exact hkl⟩
    else Sum.inr ⟨⟨⟨k.1, Nat.lt_trans hkl (Fin.val_lt_last hl)⟩,
      ⟨l.1, Fin.val_lt_last hl⟩⟩, hkl⟩
  invFun := Sum.elim (fun k ↦ ⟨⟨k.castSucc, Fin.last δ⟩, Fin.castSucc_lt_last k⟩)
    fun ⟨⟨k', l'⟩, hkl'⟩ ↦ ⟨⟨k'.castSucc, l'.castSucc⟩, hkl'⟩
  left_inv := fun ⟨⟨k, l⟩, hkl⟩ ↦ by
    by_cases hl : l = Fin.last δ <;> [subst hl; skip] <;> simp_all
  right_inv
    | Sum.inl _ => by simp
    | Sum.inr ⟨⟨_, l'⟩, _⟩ => by simp [Fin.ne_of_lt (Fin.castSucc_lt_last l')]

private def p3StrictSuccEquiv (δ : ℕ) : P3Strict (δ + 1) ≃ P2Strict δ ⊕ P3Strict δ where
  toFun := fun ⟨⟨x, y, z⟩, hxy, hyz⟩ ↦
    if hz : z = Fin.last δ then
      Sum.inl ⟨⟨⟨x.1, by subst hz; exact hxy.trans hyz⟩, ⟨y.1, by subst hz; exact hyz⟩⟩, hxy⟩
    else Sum.inr ⟨⟨⟨x.1, Nat.lt_trans (Fin.lt_def.mp (hxy.trans hyz)) (Fin.val_lt_last hz)⟩,
      ⟨y.1, Nat.lt_trans hyz (Fin.val_lt_last hz)⟩, ⟨z.1, Fin.val_lt_last hz⟩⟩, hxy, hyz⟩
  invFun := Sum.elim
    (fun ⟨⟨x', y'⟩, h⟩ ↦ ⟨⟨x'.castSucc, y'.castSucc, Fin.last δ⟩, h, Fin.castSucc_lt_last y'⟩)
    (fun ⟨⟨x', y', z'⟩, hxy', hyz'⟩ ↦ ⟨⟨x'.castSucc, y'.castSucc, z'.castSucc⟩, hxy', hyz'⟩)
  left_inv := fun ⟨⟨x, y, z⟩, hxy, hyz⟩ ↦ by
    by_cases hz : z = Fin.last δ <;> [subst hz; skip] <;> simp_all
  right_inv
    | Sum.inl ⟨⟨_, _⟩, _⟩ => by simp
    | Sum.inr ⟨⟨_, _, z'⟩, _, _⟩ => by simp [Fin.ne_of_lt (Fin.castSucc_lt_last z')]

private def p2StrictEquivFin : ∀ δ : ℕ, P2Strict δ ≃ Fin (Nat.choose δ 2)
  | 0 => ⟨fun ⟨⟨k, _⟩, _⟩ ↦ k.elim0, Fin.elim0, fun ⟨⟨k, _⟩, _⟩ ↦ k.elim0, fun k ↦ k.elim0⟩
  | δ + 1 =>
    ((p2StrictSuccEquiv δ).trans (Equiv.sumCongr (Equiv.refl _) (p2StrictEquivFin δ))).trans
      (finSumFinEquiv.trans (finCongr (by
        rw [Nat.choose_succ_succ δ 1, Nat.choose_one_right, Nat.add_comm])))

private def p3StrictEquivFin : ∀ δ : ℕ, P3Strict δ ≃ Fin (Nat.choose δ 3)
  | 0 => ⟨fun ⟨⟨x, _⟩, _⟩ ↦ x.elim0, Fin.elim0, fun ⟨⟨x, _⟩, _⟩ ↦ x.elim0, fun x ↦ x.elim0⟩
  | δ + 1 =>
    ((p3StrictSuccEquiv δ).trans (Equiv.sumCongr (p2StrictEquivFin δ) (p3StrictEquivFin δ))).trans
      (finSumFinEquiv.trans (finCongr (Nat.choose_succ_succ δ 2).symm))

/-- Cardinality of strictly increasing pairs `P2Strict δ` equals $\binom{\delta}{2}$. -/
theorem card_p2Strict_eq (δ : ℕ) : Fintype.card (P2Strict δ) = Nat.choose δ 2 := by
  rw [Fintype.card_congr (p2StrictEquivFin δ), Fintype.card_fin]

/-- Cardinality of strictly increasing triples `P3Strict δ` equals $\binom{\delta}{3}$. -/
theorem card_p3Strict_eq (δ : ℕ) : Fintype.card (P3Strict δ) = Nat.choose δ 3 := by
  rw [Fintype.card_congr (p3StrictEquivFin δ), Fintype.card_fin]

/-- Equivalence `MColIdx δ ≃ Fin (δ + 3 * choose δ 2 + choose δ 3)` preserving the block order
$\bar{A}, \bar{B}, \bar{C}, \bar{D}, \bar{E}$. -/
def mColIdxEquivFin (δ : ℕ) :
    MColIdx δ ≃ Fin (δ + 3 * Nat.choose δ 2 + Nat.choose δ 3) :=
  let e2 := p2StrictEquivFin δ; let e3 := p3StrictEquivFin δ
  let eSum := Equiv.sumCongr (Equiv.refl (Fin δ))
    (Equiv.sumCongr e2 (Equiv.sumCongr e2 (Equiv.sumCongr e2 e3)))
  let eFin := (Equiv.refl _ |>.sumCongr ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
    finSumFinEquiv |>.trans finSumFinEquiv) |>.trans finSumFinEquiv)).trans finSumFinEquiv
  (eSum.trans eFin).trans (finCongr (by omega))

theorem card_mColIdx_eq (δ : ℕ) :
    Fintype.card (MColIdx δ) = δ + 3 * Nat.choose δ 2 + Nat.choose δ 3 := by
  rw [Fintype.card_congr (mColIdxEquivFin δ), Fintype.card_fin]

/-! ### 2. The five matrices $\bar{A}, \bar{B}, \bar{C}, \bar{D}, \bar{E}$ and $M$ -/

/-- $\bar{A}_{\delta \times \delta} = 2 I_\delta$ over $\mathbb{Z}_9$. -/
def matAbar (δ : ℕ) : Matrix (Fin δ) (Fin δ) (ZMod 9) := fun k j ↦ if k = j then 2 else 0
theorem matAbar_def (δ : ℕ) : matAbar δ = fun k j ↦ if k = j then 2 else 0 := (rfl)
@[simp] theorem matAbar_apply (δ : ℕ) (k j : Fin δ) :
    matAbar δ k j = if k = j then 2 else 0 := (rfl)

/-- $\bar{B}$ ($\delta \times \binom{\delta}{2}$) over $\mathbb{Z}_9$, column $(k, l)$ is
$\mathbf{h}_k + \mathbf{h}_l$. -/
def matBbar (δ : ℕ) : Matrix (Fin δ) (P2Strict δ) (ZMod 9) :=
  fun k kl ↦ (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 1 else 0)
theorem matBbar_def (δ : ℕ) :
    matBbar δ = fun k kl ↦ (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 1 else 0) := (rfl)
@[simp] theorem matBbar_apply (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matBbar δ k kl = (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 1 else 0) := (rfl)

/-- $\bar{C} = 2\bar{B}$ ($\delta \times \binom{\delta}{2}$) over $\mathbb{Z}_9$. -/
def matCbar (δ : ℕ) : Matrix (Fin δ) (P2Strict δ) (ZMod 9) := fun k kl ↦ 2 * matBbar δ k kl
theorem matCbar_def (δ : ℕ) : matCbar δ = fun k kl ↦ 2 * matBbar δ k kl := (rfl)
@[simp] theorem matCbar_apply (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matCbar δ k kl = 2 * matBbar δ k kl := (rfl)

/-- $\bar{D}$ ($\delta \times \binom{\delta}{2}$) over $\mathbb{Z}_9$, column $(k, l)$ is
$\mathbf{h}_k + 2\mathbf{h}_l$. -/
def matDbar (δ : ℕ) : Matrix (Fin δ) (P2Strict δ) (ZMod 9) :=
  fun k kl ↦ (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 2 else 0)
theorem matDbar_def (δ : ℕ) :
    matDbar δ = fun k kl ↦ (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 2 else 0) := (rfl)
@[simp] theorem matDbar_apply (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matDbar δ k kl = (if k = kl.1.1 then 1 else 0) + (if k = kl.1.2 then 2 else 0) := (rfl)

/-- $\bar{E}$ ($\delta \times \binom{\delta}{3}$), column $(x, y, z)$ is
$\mathbf{h}_x + \mathbf{h}_y + \mathbf{h}_z$. -/
def matEbar (δ : ℕ) : Matrix (Fin δ) (P3Strict δ) (ZMod 9) := fun k xyz ↦
  (if k = xyz.1.1 then 1 else 0) + (if k = xyz.1.2.1 then 1 else 0) +
    (if k = xyz.1.2.2 then 1 else 0)
theorem matEbar_def (δ : ℕ) :
    matEbar δ = fun k xyz ↦ (if k = xyz.1.1 then 1 else 0) + (if k = xyz.1.2.1 then 1 else 0) +
      (if k = xyz.1.2.2 then 1 else 0) := (rfl)
@[simp] theorem matEbar_apply (δ : ℕ) (k : Fin δ) (xyz : P3Strict δ) :
    matEbar δ k xyz = (if k = xyz.1.1 then 1 else 0) + (if k = xyz.1.2.1 then 1 else 0) +
      (if k = xyz.1.2.2 then 1 else 0) := (rfl)

/-- Assembled matrix $M = (\bar{A} \mid \bar{B} \mid \bar{C} \mid \bar{D} \mid \bar{E})$ over
$\mathbb{Z}_9$. -/
def matM (δ : ℕ) : Matrix (Fin δ) (MColIdx δ) (ZMod 9) := fun k col ↦
  Sum.elim (matAbar δ k) (Sum.elim (matBbar δ k)
    (Sum.elim (matCbar δ k) (Sum.elim (matDbar δ k) (matEbar δ k)))) col
theorem matM_def (δ : ℕ) :
    matM δ = fun k col ↦ Sum.elim (matAbar δ k) (Sum.elim (matBbar δ k)
      (Sum.elim (matCbar δ k) (Sum.elim (matDbar δ k) (matEbar δ k)))) col := (rfl)
@[simp] theorem matM_apply_inl (δ : ℕ) (k j : Fin δ) :
    matM δ k (Sum.inl j) = matAbar δ k j := (rfl)
@[simp] theorem matM_apply_inr_inl (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matM δ k (Sum.inr (Sum.inl kl)) = matBbar δ k kl := (rfl)
@[simp] theorem matM_apply_inr_inr_inl (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matM δ k (Sum.inr (Sum.inr (Sum.inl kl))) = matCbar δ k kl := (rfl)
@[simp] theorem matM_apply_inr_inr_inr_inl (δ : ℕ) (k : Fin δ) (kl : P2Strict δ) :
    matM δ k (Sum.inr (Sum.inr (Sum.inr (Sum.inl kl)))) = matDbar δ k kl := (rfl)
@[simp] theorem matM_apply_inr_inr_inr_inr (δ : ℕ) (k : Fin δ) (xyz : P3Strict δ) :
    matM δ k (Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz)))) = matEbar δ k xyz := (rfl)

/-! ### 3. Carry monomial evaluation and rank formula for zero-ancillary standard codes -/

/-- Carry-monomial evaluation $\mathrm{evalCarryMono}$ over $\mathbb{Z}_3$:
$y_j^2 - y_j$, $y_k y_l$, $y_k^2 y_l$, $y_k y_l^2$, and $y_x y_y y_z$. -/
def evalCarryMono {δ : ℕ} (mono : MColIdx δ) (y : Fin δ → ZMod 3) : ZMod 3 :=
  match mono with
  | Sum.inl j => y j ^ 2 - y j
  | Sum.inr (Sum.inl kl) => y kl.1.1 * y kl.1.2
  | Sum.inr (Sum.inr (Sum.inl kl)) => y kl.1.1 ^ 2 * y kl.1.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl kl))) => y kl.1.1 * y kl.1.2 ^ 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz))) => y xyz.1.1 * y xyz.1.2.1 * y xyz.1.2.2

theorem evalCarryMono_def {δ : ℕ} (mono : MColIdx δ) (y : Fin δ → ZMod 3) :
    evalCarryMono mono y = match mono with
      | Sum.inl j => y j ^ 2 - y j
      | Sum.inr (Sum.inl kl) => y kl.1.1 * y kl.1.2
      | Sum.inr (Sum.inr (Sum.inl kl)) => y kl.1.1 ^ 2 * y kl.1.2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl kl))) => y kl.1.1 * y kl.1.2 ^ 2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz))) => y xyz.1.1 * y xyz.1.2.1 * y xyz.1.2.2 :=
  (rfl)
@[simp] theorem evalCarryMono_inl {δ : ℕ} (j : Fin δ) (y : Fin δ → ZMod 3) :
    evalCarryMono (Sum.inl j) y = y j ^ 2 - y j := (rfl)
@[simp] theorem evalCarryMono_inr_inl {δ : ℕ} (kl : P2Strict δ) (y : Fin δ → ZMod 3) :
    evalCarryMono (Sum.inr (Sum.inl kl)) y = y kl.1.1 * y kl.1.2 := (rfl)
@[simp] theorem evalCarryMono_inr_inr_inl {δ : ℕ} (kl : P2Strict δ) (y : Fin δ → ZMod 3) :
    evalCarryMono (Sum.inr (Sum.inr (Sum.inl kl))) y = y kl.1.1 ^ 2 * y kl.1.2 := (rfl)
@[simp] theorem evalCarryMono_inr_inr_inr_inl {δ : ℕ} (kl : P2Strict δ) (y : Fin δ → ZMod 3) :
    evalCarryMono (Sum.inr (Sum.inr (Sum.inr (Sum.inl kl)))) y = y kl.1.1 * y kl.1.2 ^ 2 := (rfl)
@[simp] theorem evalCarryMono_inr_inr_inr_inr {δ : ℕ} (xyz : P3Strict δ) (y : Fin δ → ZMod 3) :
    evalCarryMono (Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz)))) y =
      y xyz.1.1 * y xyz.1.2.1 * y xyz.1.2.2 := (rfl)

private lemma grayMap_three_mul (c : ZMod 9) :
    grayMap 3 ((3 : ZMod 9) * c) =
      Function.const (Fin 3) (ZMod.castHom (by decide) (ZMod 3) c) := by
  ext m; rw [grayMap_apply]; fin_cases c <;> fin_cases m <;> decide

private lemma grayMap_three_one (m : Fin 3) : grayMap 3 1 m = (m.1 : ZMod 3) := by
  rw [grayMap_apply]; fin_cases m <;> decide

private lemma zmod9_three_mul_cube (a : ZMod 9) :
    (3 : ZMod 9) * (a * (a * a)) = (3 : ZMod 9) * a := by
  fin_cases a <;> decide

private lemma three_nsmul_v_eq_zero_fst {α β : ℕ} (w : ZpZp2Word 3 α β) : (3 • w).1 = 0 := by
  ext i; change 3 • w.1 i = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma three_nsmul_word_cube_eq {α β γ δ κ : ℕ}
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod 9)) (x : Fin δ) :
    let v := standardGenV (p := 3) hκα hκγ hβ 0 S 0
    3 • wordMul (v x) (wordMul (v x) (v x)) = 3 • v x := by
  intro v; ext c <;> rw [three_nsmul_wordMul]
  · rw [three_nsmul_v_eq_zero_fst]
  · change (3 : ZMod (3 ^ 2)) * ((v x).2 c * (wordMul (v x) (v x)).2 c) = 3 • (v x).2 c
    rw [wordMul_snd, Pi.mul_apply, nsmul_eq_mul, Nat.cast_ofNat]; exact zmod9_three_mul_cube _

private lemma cast_wordMul_snd {α β : ℕ} (w₁ w₂ : ZpZp2Word 3 α β) (y : Fin β) :
    ZMod.castHom (by decide) (ZMod 3) ((wordMul w₁ w₂).2 y) =
      ZMod.castHom (by decide) (ZMod 3) (w₁.2 y) *
        ZMod.castHom (by decide) (ZMod 3) (w₂.2 y) := by rw [wordMul_snd, Pi.mul_apply, map_mul]

private lemma extGrayMap_three_nsmul_apply_inl {α β : ℕ} (w : ZpZp2Word 3 α β) (x : Fin α) :
    extGrayMap 3 α β (3 • w) (Sum.inl x) = 0 := by
  rw [extGrayMap_apply_inl, three_nsmul_v_eq_zero_fst, Pi.zero_apply]

private lemma extGrayMap_three_nsmul_apply_inr {α β : ℕ} (w : ZpZp2Word 3 α β)
    (y : Fin β) (m : Fin 3) :
    extGrayMap 3 α β (3 • w) (Sum.inr (y, m)) = ZMod.castHom (by decide) (ZMod 3) (w.2 y) := by
  rw [extGrayMap_apply_inr]; change grayMap 3 (3 • w.2 y) m = _
  rw [nsmul_eq_mul, Nat.cast_ofNat, grayMap_three_mul, Function.const_apply]

/-- Exact rank formula for any standard-form code `standardCode hκα hκγ hβ 0 0 0 0 S 0` over
$\mathbb{Z}_3\mathbb{Z}_9$. -/
theorem standardCode_zero_codeRank_eq {α β γ δ κ : ℕ}
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod 9)) :
    codeRank (zpZp2LinearCode (standardCode (p := 3) hκα hκγ hβ 0 0 0 0 S 0)) =
      γ + 2 * δ + Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
        (fun mono : MColIdx δ ↦ fun y₁ : Fin (β - (γ - κ) - δ) ↦
          evalCarryMono mono (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (S j y₁))))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C := standardCode (p := 3) hκα hκγ hβ 0 0 0 0 S 0
  let u := standardGenU (p := 3) hκα hκγ hβ 0 0 0
  let v := standardGenV (p := 3) hκα hκγ hβ 0 S 0
  have hb := standardCode_isGeneratorBasis (p := 3) hκα hκγ hβ 0 0 0 0 S 0
  let s : ℕ := β - (γ - κ) - δ
  let yMod3 : Fin s → Fin δ → ZMod 3 := fun y₁ j ↦ ZMod.castHom (by decide) (ZMod 3) (S j y₁)
  let U₁ := fun i₁ ↦ extGrayMap 3 α β (u (splitRowEquiv hκγ (Sum.inl i₁)))
  let U₂ := fun i₂ ↦ extGrayMap 3 α β (u (splitRowEquiv hκγ (Sum.inr i₂)))
  let V : Fin δ → ZpZp2Image 3 α β := fun j ↦ extGrayMap 3 α β (v j)
  let W : Fin δ → ZpZp2Image 3 α β := fun j ↦ extGrayMap 3 α β (3 • v j)
  let base : Fin κ ⊕ Fin (γ - κ) ⊕ Fin δ ⊕ Fin δ → ZpZp2Image 3 α β :=
    Sum.elim U₁ (Sum.elim U₂ (Sum.elim V W))
  let Z : MColIdx δ → ZpZp2Image 3 α β := fun mono ↦ match mono with
    | Sum.inl j => extGrayMap 3 α β (3 • wordMul (v j) (v j)) - W j
    | Sum.inr (Sum.inl kl) => extGrayMap 3 α β (3 • wordMul (v kl.1.1) (v kl.1.2))
    | Sum.inr (Sum.inr (Sum.inl kl)) =>
      extGrayMap 3 α β (3 • wordMul (v kl.1.1) (wordMul (v kl.1.1) (v kl.1.2)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl kl))) =>
      extGrayMap 3 α β (3 • wordMul (v kl.1.1) (wordMul (v kl.1.2) (v kl.1.2)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz))) =>
      extGrayMap 3 α β (3 • wordMul (v xyz.1.1) (wordMul (v xyz.1.2.1) (v xyz.1.2.2)))
  let B := Submodule.span (ZMod 3) (Set.range base)
  let E := Submodule.span (ZMod 3) (Set.range Z)
  have hV3 : ∀ (j y₃ : Fin δ) (m : Fin 3),
      V j (Sum.inr (splitYEquiv hκγ hβ (Sum.inr y₃), m)) =
        if j = y₃ then (m.1 : ZMod 3) else 0 := fun j y₃ m ↦ by
    dsimp only [V, v]; rw [extGrayMap_apply_inr, standardGenV_y_inr]
    split_ifs <;> [exact grayMap_three_one m; simp]
  have hW3 : ∀ (j y₃ : Fin δ) (m : Fin 3),
      W j (Sum.inr (splitYEquiv hκγ hβ (Sum.inr y₃), m)) = if j = y₃ then 1 else 0 :=
    fun j y₃ m ↦ by
      dsimp only [W, v]; rw [extGrayMap_three_nsmul_apply_inr, standardGenV_y_inr]
      split_ifs <;> simp
  have hbase_zero : ∀ g : Fin κ ⊕ Fin (γ - κ) ⊕ Fin δ ⊕ Fin δ → ZMod 3,
      (∀ x₁, Fintype.linearCombination (ZMod 3) base g
        (Sum.inl (splitXEquiv hκα (Sum.inl x₁))) = 0) →
      (∀ y₂, Fintype.linearCombination (ZMod 3) base g
        (Sum.inr (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂)), 0)) = 0) →
      (∀ y₃, Fintype.linearCombination (ZMod 3) base g
        (Sum.inr (splitYEquiv hκγ hβ (Sum.inr y₃), 0)) = 0) →
      (∀ y₃, Fintype.linearCombination (ZMod 3) base g
        (Sum.inr (splitYEquiv hκγ hβ (Sum.inr y₃), 1)) = 0) → ∀ i, g i = 0 := by
    intro g h1 h2 h3 h4
    have hz_eq : Fintype.linearCombination (ZMod 3) base g =
        (∑ i₁, g (Sum.inl i₁) • U₁ i₁) + (∑ i₂, g (Sum.inr (Sum.inl i₂)) • U₂ i₂) +
        (∑ j, g (Sum.inr (Sum.inr (Sum.inl j))) • V j) +
        (∑ j, g (Sum.inr (Sum.inr (Sum.inr j))) • W j) := by
      rw [Fintype.linearCombination_apply]
      simp only [Fintype.sum_sum_type, base, Sum.elim_inl, Sum.elim_inr]; abel
    have hW0x : ∀ j x₁, W j (Sum.inl (splitXEquiv hκα (Sum.inl x₁))) = 0 := fun j x₁ ↦ by
      dsimp only [W]; exact extGrayMap_three_nsmul_apply_inl _ _
    have hW0y2 : ∀ j y₂, W j (Sum.inr (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂)), 0)) = 0 :=
      fun j y₂ ↦ by dsimp only [W]; rw [extGrayMap_three_nsmul_apply_inr]; simp [v]
    have e1 : ∀ x₁, g (Sum.inl x₁) = 0 := fun x₁ ↦ by
      have h := h1 x₁; rw [hz_eq] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U₁, U₂, V, u, v,
        extGrayMap_apply_inl, standardGenU_inl_x_inl, standardGenU_inr_x, standardGenV_x_inl,
        Pi.zero_apply, hW0x, mul_zero, sum_const_zero, add_zero] at h
      rw [Finset.sum_eq_single x₁ (fun i _ hi ↦ by simp [hi]) (by simp)] at h; simpa using h
    have e2 : ∀ y₂, g (Sum.inr (Sum.inl y₂)) = 0 := fun y₂ ↦ by
      have h := h2 y₂; rw [hz_eq] at h
      have hU2 : ∀ i₂, U₂ i₂ (Sum.inr (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂)), 0)) =
          if i₂ = y₂ then 1 else 0 := fun i₂ ↦ by
        dsimp only [U₂, u]; rw [extGrayMap_apply_inr, standardGenU_inr_y_inl_inr]
        split_ifs <;> [rw [grayMap_primePowMulHom, Function.const_apply]; simp]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U₁, V, u, v,
        extGrayMap_apply_inr, standardGenU_inl_y_inl_inr, standardGenV_y_inl_inr, grayMap_zero,
        Pi.zero_apply, hU2, hW0y2, mul_zero, sum_const_zero, zero_add, add_zero] at h
      rw [Finset.sum_eq_single y₂ (fun i _ hi ↦ by simp [hi]) (by simp)] at h; simpa using h
    have e3 : ∀ y₃, g (Sum.inr (Sum.inr (Sum.inr y₃))) = 0 := fun y₃ ↦ by
      have h := h3 y₃; rw [hz_eq] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U₁, U₂, u,
        extGrayMap_apply_inr, standardGenU_inl_y_inr, standardGenU_inr_y_inr, grayMap_zero,
        Pi.zero_apply, hV3, hW3, Fin.val_zero, Nat.cast_zero, mul_ite, mul_zero,
        sum_const_zero, zero_add] at h
      rw [Finset.sum_eq_single y₃ (fun j _ hj ↦ by simp [hj]) (by simp)] at h; simpa using h
    have e4 : ∀ y₃, g (Sum.inr (Sum.inr (Sum.inl y₃))) = 0 := fun y₃ ↦ by
      have h := h4 y₃; rw [hz_eq] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U₁, U₂, u,
        extGrayMap_apply_inr, standardGenU_inl_y_inr, standardGenU_inr_y_inr, grayMap_zero,
        Pi.zero_apply, hV3, hW3, Fin.val_one, Nat.cast_one, mul_zero,
        sum_const_zero, zero_add] at h
      rw [Finset.sum_eq_single y₃ (fun j _ hj ↦ by simp [hj]) (by simp),
        Finset.sum_eq_single y₃ (fun j _ hj ↦ by simp [hj]) (by simp)] at h
      simpa [e3 y₃] using h
    rintro (i₁ | i₂ | j | j) <;> [exact e1 i₁; exact e2 i₂; exact e4 j; exact e3 j]
  have hbase_li : LinearIndependent (ZMod 3) base := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hz : Fintype.linearCombination (ZMod 3) base g = 0 := by
      rwa [Fintype.linearCombination_apply]
    exact hbase_zero g (fun _ ↦ by simp [hz]) (fun _ ↦ by simp [hz])
      (fun _ ↦ by simp [hz]) (fun _ ↦ by simp [hz])
  have hB_finrank : Module.finrank (ZMod 3) B = γ + 2 * δ := by
    rw [show B = Submodule.span (ZMod 3) (Set.range base) from rfl, finrank_span_eq_card hbase_li]
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let constY1 : (Fin s → ZMod 3) →ₗ[ZMod 3] ZpZp2Image 3 α β :=
    { toFun := fun f coord ↦ match coord with
        | Sum.inl _ => 0
        | Sum.inr (y, _) => match (splitYEquiv hκγ hβ).symm y with
          | Sum.inl (Sum.inl y₁) => f y₁ | _ => 0
      map_add' := fun _ _ ↦ funext fun c ↦ by
        rcases c with _ | ⟨y, _⟩; · rfl
        rcases h : (splitYEquiv hκγ hβ).symm y with ⟨_ | _⟩ | _ <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun c ↦ by
        rcases c with _ | ⟨y, _⟩; · rfl
        rcases h : (splitYEquiv hκγ hβ).symm y with ⟨_ | _⟩ | _ <;> simp [h] }
  have hconstY1_inj : Function.Injective constY1 := fun _ _ hf ↦ funext fun y₁ ↦ by
    simpa [constY1] using congrFun hf (Sum.inr (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁)), 0))
  have hZ_eq : ∀ mono : MColIdx δ,
      Z mono = constY1 (fun y₁ ↦ evalCarryMono mono (yMod3 y₁)) := fun mono ↦ by
    ext coord; rcases coord with x | ⟨y, m⟩
    · rcases mono with j | kl | kl | kl | xyz <;>
        simp only [Z, W, Pi.sub_apply, extGrayMap_three_nsmul_apply_inl, sub_zero, constY1,
          LinearMap.coe_mk, AddHom.coe_mk]
    · obtain ⟨⟨y₁ | y₂⟩ | y₃, rfl⟩ := (splitYEquiv hκγ hβ).surjective y
      · simp only [constY1, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        rcases mono with j | kl | kl | kl | xyz <;>
          simp only [Z, W, Pi.sub_apply, extGrayMap_three_nsmul_apply_inr, cast_wordMul_snd,
            v, standardGenV_y_inl_inl, yMod3, evalCarryMono_inl, evalCarryMono_inr_inl,
            evalCarryMono_inr_inr_inl, evalCarryMono_inr_inr_inr_inl,
            evalCarryMono_inr_inr_inr_inr] <;> ring
      · simp only [constY1, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        rcases mono with j | kl | kl | kl | xyz <;>
          simp only [Z, W, Pi.sub_apply, extGrayMap_three_nsmul_apply_inr, cast_wordMul_snd, v,
            standardGenV_y_inl_inr, Matrix.zero_apply, ZMod.val_zero, Nat.cast_zero, map_zero,
            mul_zero, sub_zero]
      · simp only [constY1, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        rcases mono with j | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ |
            ⟨⟨x', y', z'⟩, hxy', _⟩
        · simp only [Z, W, Pi.sub_apply, extGrayMap_three_nsmul_apply_inr, cast_wordMul_snd,
            v, standardGenV_y_inr]; split_ifs <;> simp
        all_goals
          simp only [Z, extGrayMap_three_nsmul_apply_inr, cast_wordMul_snd, v, standardGenV_y_inr]
        · by_cases h1 : k = y₃ <;> [(subst h1; simp [(ne_of_lt hkl).symm]); simp [h1]]
        · by_cases h1 : k = y₃ <;> [(subst h1; simp [(ne_of_lt hkl).symm]); simp [h1]]
        · by_cases h1 : k = y₃ <;> [(subst h1; simp [(ne_of_lt hkl).symm]); simp [h1]]
        · by_cases h1 : x' = y₃ <;> [(subst h1; simp [(ne_of_lt hxy').symm]); simp [h1]]
  have hE_finrank : Module.finrank (ZMod 3) E = Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3) (Set.range
        (fun mono : MColIdx δ ↦ fun y₁ : Fin s ↦ evalCarryMono mono (yMod3 y₁)))) := by
    have hmap : E = Submodule.map constY1 (Submodule.span (ZMod 3) (Set.range
        (fun mono : MColIdx δ ↦ fun y₁ : Fin s ↦ evalCarryMono mono (yMod3 y₁)))) := by
      dsimp only [E]; rw [Submodule.map_span, ← Set.range_comp]; congr 2; exact funext hZ_eq
    rw [hmap, ← (Submodule.equivMapOfInjective constY1 hconstY1_inj _).finrank_eq]
  have hE_range : E ≤ LinearMap.range constY1 := Submodule.span_le.mpr (by
    rintro _ ⟨mono, rfl⟩; exact ⟨_, (hZ_eq mono).symm⟩)
  have hdisj : Disjoint B E := by
    rw [disjoint_iff, eq_bot_iff]; rintro z ⟨hzB, hzE⟩
    rw [show B = Submodule.span (ZMod 3) (Set.range base) from rfl,
      ← Fintype.range_linearCombination (R := ZMod 3) base, SetLike.mem_coe,
      LinearMap.mem_range] at hzB
    obtain ⟨g, rfl⟩ := hzB; obtain ⟨f, hf⟩ := hE_range hzE
    have hg0 : g = 0 := funext (hbase_zero g (fun _ ↦ by rw [← hf]; rfl)
      (fun _ ↦ by rw [← hf]; simp [constY1]) (fun _ ↦ by rw [← hf]; simp [constY1])
      (fun _ ↦ by rw [← hf]; simp [constY1]))
    simp [hg0]
  have hcodeSpan_eq : codeSpan (zpZp2LinearCode C) = B ⊔ E := by
    rw [codeSpan_zpZp2LinearCode_eq_span_three hb]
    have hW_mem : ∀ j : Fin δ, W j ∈ B := fun j ↦
      Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr j)), rfl⟩
    have hZ_mem : ∀ mono : MColIdx δ, Z mono ∈ E := fun mono ↦ Submodule.subset_span ⟨mono, rfl⟩
    have hv_mem : ∀ j : Fin δ, v j ∈ C := fun j ↦ by
      rw [← SetLike.mem_coe, ← ((isGeneratorBasis_def C u v).mp hb).2.2.1]
      refine ⟨(0, Pi.single j 1), ?_⟩
      simp only [evalGen_def, Pi.zero_apply, ZMod.val_zero, zero_smul, sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
        Pi.single_eq_same, show (1 : ZMod (3 ^ 2)).val = 1 from rfl, one_smul]
    have hW_span : ∀ j : Fin δ, W j ∈ Submodule.span (ZMod 3) _ := fun j ↦ by
      rw [← codeSpan_zpZp2LinearCode_eq_span_three hb, codeSpan_def]
      exact Submodule.subset_span
        (mem_zpZp2LinearCode_iff.mpr ⟨3 • v j, C.nsmul_mem (hv_mem j) 3, rfl⟩)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, l, hlk, rfl⟩) | ⟨x, y, z', hxy, hyz, rfl⟩)
      · obtain ⟨i₁ | i₂, rfl⟩ := (splitRowEquiv hκγ).surjective i
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inl i₁, rfl⟩)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inr (Sum.inl i₂), rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩)
      · rcases eq_or_lt_of_le hlk with rfl | hlt
        · rw [show extGrayMap 3 α β (3 • wordMul (v l) (v l)) = W l + Z (colA l) from by
            dsimp only [Z]; abel]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (hW_mem l))
            (Submodule.mem_sup_right (hZ_mem (colA l)))
        · rw [wordMul_comm]; exact Submodule.mem_sup_right (hZ_mem (colB ⟨(l, k), hlt⟩))
      · rcases eq_or_lt_of_le hxy with rfl | hxy' <;> rcases eq_or_lt_of_le hyz with rfl | hyz'
        · rw [three_nsmul_word_cube_eq hκα hκγ hβ S x]; exact Submodule.mem_sup_left (hW_mem x)
        · exact Submodule.mem_sup_right (hZ_mem (colC ⟨(x, z'), hyz'⟩))
        · exact Submodule.mem_sup_right (hZ_mem (colD ⟨(x, y), hxy'⟩))
        · exact Submodule.mem_sup_right (hZ_mem (colE ⟨(x, y, z'), hxy', hyz'⟩))
    · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro w ⟨i₁ | i₂ | j | j, rfl⟩
        · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))
        · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))
        · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
        · exact hW_span j
      · rintro w ⟨mono, rfl⟩
        rcases mono with j | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ |
            ⟨⟨x, y, z'⟩, hxy, hyz⟩
        · exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨j, j, le_rfl, rfl⟩)))
            (hW_span j)
        · dsimp only [Z]; rw [wordMul_comm]
          exact Submodule.subset_span (Or.inl (Or.inr ⟨l, k, hkl.le, rfl⟩))
        · exact Submodule.subset_span (Or.inr ⟨k, k, l, le_rfl, hkl.le, rfl⟩)
        · exact Submodule.subset_span (Or.inr ⟨k, l, l, hkl.le, le_rfl, rfl⟩)
        · exact Submodule.subset_span (Or.inr ⟨x, y, z', hxy.le, hyz.le, rfl⟩)
  rw [codeRank_def, hcodeSpan_eq]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B E
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum; rw [hsum, hB_finrank, hE_finrank]

/-! ### 4. Full rank of carry-monomial evaluations on $M$ -/

private def p2Col {δ : ℕ} (kl : P2Strict δ) : Fin 3 → MColIdx δ
  | 0 => colB kl | 1 => colC kl | 2 => colD kl

private def evalM {δ : ℕ} (mono col : MColIdx δ) : ZMod 3 :=
  evalCarryMono mono (fun r ↦ ZMod.castHom (by decide) (ZMod 3) (matM δ r col))

private lemma matM_cast_zero_p2 {δ : ℕ} (r : Fin δ) (kl : P2Strict δ)
    (h1 : r ≠ kl.1.1) (h2 : r ≠ kl.1.2) :
    ZMod.castHom (by decide) (ZMod 3) (matM δ r (colB kl)) = 0 ∧
    ZMod.castHom (by decide) (ZMod 3) (matM δ r (colC kl)) = 0 ∧
    ZMod.castHom (by decide) (ZMod 3) (matM δ r (colD kl)) = 0 := by simp [h1, h2]

private lemma prod3_zero_pair {δ : ℕ} (xyz : P3Strict δ) (a b : Fin δ) (v : Fin δ → ZMod 3)
    (hv : ∀ r, r ≠ a → r ≠ b → v r = 0) : v xyz.1.1 * v xyz.1.2.1 * v xyz.1.2.2 = 0 := by
  have h1 := xyz.2.1; have h2 := xyz.2.2
  have hsub : (xyz.1.1 ≠ a ∧ xyz.1.1 ≠ b) ∨ (xyz.1.2.1 ≠ a ∧ xyz.1.2.1 ≠ b) ∨
      (xyz.1.2.2 ≠ a ∧ xyz.1.2.2 ≠ b) := by omega
  rcases hsub with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> simp [hv _ p q]

private lemma evalM_triple_of_a {δ : ℕ} (xyz : P3Strict δ) (j : Fin δ) :
    evalM (colE xyz) (colA j) = 0 :=
  prod3_zero_pair xyz j j
    (fun r ↦ ZMod.castHom (by decide) (ZMod 3) (matM δ r (colA j)))
    fun r hr _ ↦ by simp [hr]

private lemma evalM_triple_of_p2 {δ : ℕ} (xyz : P3Strict δ) (kl : P2Strict δ) :
    evalM (colE xyz) (colB kl) = 0 ∧ evalM (colE xyz) (colC kl) = 0 ∧
      evalM (colE xyz) (colD kl) = 0 :=
  ⟨prod3_zero_pair xyz kl.1.1 kl.1.2 _ (fun r h1 h2 ↦ (matM_cast_zero_p2 r kl h1 h2).1),
   prod3_zero_pair xyz kl.1.1 kl.1.2 _ (fun r h1 h2 ↦ (matM_cast_zero_p2 r kl h1 h2).2.1),
   prod3_zero_pair xyz kl.1.1 kl.1.2 _ (fun r h1 h2 ↦ (matM_cast_zero_p2 r kl h1 h2).2.2)⟩

private lemma evalM_triple_of_triple {δ : ℕ} (xyz xyz' : P3Strict δ) :
    evalM (colE xyz) (colE xyz') = if xyz = xyz' then 1 else 0 := by
  simp only [evalM, evalCarryMono_inr_inr_inr_inr, matM_apply_inr_inr_inr_inr, matEbar_apply]
  by_cases heq : xyz = xyz'
  · subst heq; have h12 := ne_of_lt xyz.2.1; have h13 := ne_of_lt (xyz.2.1.trans xyz.2.2)
    have h23 := ne_of_lt xyz.2.2; simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  · have hnot : ¬ ((xyz.1.1 = xyz'.1.1 ∨ xyz.1.1 = xyz'.1.2.1 ∨ xyz.1.1 = xyz'.1.2.2) ∧
        (xyz.1.2.1 = xyz'.1.1 ∨ xyz.1.2.1 = xyz'.1.2.1 ∨ xyz.1.2.1 = xyz'.1.2.2) ∧
        (xyz.1.2.2 = xyz'.1.1 ∨ xyz.1.2.2 = xyz'.1.2.1 ∨ xyz.1.2.2 = xyz'.1.2.2)) := by
      intro ⟨h1, h2, h3⟩; apply heq; apply Subtype.ext
      have := xyz.2.1; have := xyz.2.2; have := xyz'.2.1; have := xyz'.2.2; ext <;> omega
    simp only [heq, ↓reduceIte]
    by_cases hx : xyz.1.1 = xyz'.1.1 ∨ xyz.1.1 = xyz'.1.2.1 ∨ xyz.1.1 = xyz'.1.2.2
    · by_cases hy : xyz.1.2.1 = xyz'.1.1 ∨ xyz.1.2.1 = xyz'.1.2.1 ∨ xyz.1.2.1 = xyz'.1.2.2
      · have hz : ¬ (xyz.1.2.2 = xyz'.1.1 ∨ xyz.1.2.2 = xyz'.1.2.1 ∨
            xyz.1.2.2 = xyz'.1.2.2) := fun h ↦ hnot ⟨hx, hy, h⟩
        push Not at hz; simp [hz.1, hz.2.1, hz.2.2]
      · push Not at hy; simp [hy.1, hy.2.1, hy.2.2]
    · push Not at hx; simp [hx.1, hx.2.1, hx.2.2]

private lemma p2_monos_zero_of_or {δ : ℕ} (kl : P2Strict δ) (v : Fin δ → ZMod 3)
    (hv : v kl.1.1 = 0 ∨ v kl.1.2 = 0) (i : Fin 3) : evalCarryMono (p2Col kl i) v = 0 := by
  fin_cases i <;> rcases hv with h | h <;> simp [p2Col, h]

private lemma evalM_p2_of_ne {δ : ℕ} {kl kl' : P2Strict δ} (h : kl' ≠ kl) (i : Fin 3) :
    evalM (p2Col kl i) (colB kl') = 0 ∧ evalM (p2Col kl i) (colC kl') = 0 ∧
      evalM (p2Col kl i) (colD kl') = 0 := by
  have hdisj : (kl.1.1 ≠ kl'.1.1 ∧ kl.1.1 ≠ kl'.1.2) ∨
      (kl.1.2 ≠ kl'.1.1 ∧ kl.1.2 ≠ kl'.1.2) := by
    by_contra hnot; push Not at hnot; apply h; apply Subtype.ext
    have := kl.2; have := kl'.2; ext <;> omega
  rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz := matM_cast_zero_p2 kl.1.1 kl' h1 h2
    exact ⟨p2_monos_zero_of_or kl _ (Or.inl hz.1) i, p2_monos_zero_of_or kl _ (Or.inl hz.2.1) i,
      p2_monos_zero_of_or kl _ (Or.inl hz.2.2) i⟩
  · have hz := matM_cast_zero_p2 kl.1.2 kl' h1 h2
    exact ⟨p2_monos_zero_of_or kl _ (Or.inr hz.1) i, p2_monos_zero_of_or kl _ (Or.inr hz.2.1) i,
      p2_monos_zero_of_or kl _ (Or.inr hz.2.2) i⟩

private lemma evalM_p2_diag {δ : ℕ} (kl : P2Strict δ) :
    evalM (colB kl) (colB kl) = 1 ∧ evalM (colB kl) (colC kl) = 1 ∧ evalM (colB kl) (colD kl) = 2 ∧
    evalM (colC kl) (colB kl) = 1 ∧ evalM (colC kl) (colC kl) = 2 ∧ evalM (colC kl) (colD kl) = 2 ∧
    evalM (colD kl) (colB kl) = 1 ∧ evalM (colD kl) (colC kl) = 2 ∧
      evalM (colD kl) (colD kl) = 1 := by
  have hne : kl.1.1 ≠ kl.1.2 := ne_of_lt kl.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [evalM, matM_apply_inr_inl, matM_apply_inr_inr_inl, matM_apply_inr_inr_inr_inl,
      matBbar_apply, matCbar_apply, matDbar_apply, ZMod.castHom_apply, evalCarryMono_inr_inl,
      evalCarryMono_inr_inr_inl, evalCarryMono_inr_inr_inr_inl, hne, hne.symm, ↓reduceIte,
      Nat.reduceDvd, ZMod.cast_add, ZMod.cast_mul, ZMod.cast_one, ZMod.cast_zero, add_zero,
      zero_add, mul_one, one_mul, one_pow] <;> decide

private lemma zmod3_3x3_system (b c d : ZMod 3)
    (hb : b + c + 2 * d = 0) (hc : b + 2 * c + 2 * d = 0) (hd : b + 2 * c + d = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 := by revert b c d hb hc hd; decide

/-- The carry-monomial evaluation vectors of the columns of $M$ are linearly independent over
$\mathbb{Z}_3$. -/
theorem linearIndependent_evalCarryMono_matM (δ : ℕ) :
    LinearIndependent (ZMod 3)
      (fun col : MColIdx δ ↦ fun mono : MColIdx δ ↦
        evalCarryMono mono (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (matM δ j col))) := by
  rw [Fintype.linearIndependent_iff]; intro lam hsum
  change (∑ col, lam col • fun mono ↦ evalM mono col) = 0 at hsum
  have hrow : ∀ m : MColIdx δ, (∑ j, lam (colA j) * evalM m (colA j)) +
      ((∑ kl, lam (colB kl) * evalM m (colB kl)) + ((∑ kl, lam (colC kl) * evalM m (colC kl)) +
      ((∑ kl, lam (colD kl) * evalM m (colD kl)) +
      (∑ xyz, lam (colE xyz) * evalM m (colE xyz))))) = 0 := fun m ↦ by
    have h0 := congrFun hsum m; rw [Finset.sum_apply, Pi.zero_apply] at h0
    simp only [Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul] at h0; exact h0
  have hE : ∀ xyz, lam (colE xyz) = 0 := fun xyz ↦ by
    have h0 := hrow (colE xyz)
    have hp2 := fun kl ↦ evalM_triple_of_p2 xyz kl
    simp_rw [evalM_triple_of_a, fun kl ↦ (hp2 kl).1, fun kl ↦ (hp2 kl).2.1,
      fun kl ↦ (hp2 kl).2.2, mul_zero, sum_const_zero, zero_add, evalM_triple_of_triple] at h0
    rw [Finset.sum_eq_single xyz (fun z _ hz ↦ by simp [hz.symm]) (by simp)] at h0
    simpa using h0
  have hBCD : ∀ kl, lam (colB kl) = 0 ∧ lam (colC kl) = 0 ∧ lam (colD kl) = 0 := fun kl ↦ by
    have hne : kl.1.1 ≠ kl.1.2 := ne_of_lt kl.2
    have hA0 : ∀ i j, evalM (p2Col kl i) (colA j) = 0 := fun i j ↦ p2_monos_zero_of_or kl _ (by
      by_cases hk : kl.1.1 = j
      · right; simp [hk ▸ hne.symm]
      · left; simp [hk]) i
    have hsys : ∀ i : Fin 3, lam (colB kl) * evalM (p2Col kl i) (colB kl) +
        lam (colC kl) * evalM (p2Col kl i) (colC kl) +
        lam (colD kl) * evalM (p2Col kl i) (colD kl) = 0 := fun i ↦ by
      have h0 := hrow (p2Col kl i)
      simp_rw [hA0 i, hE, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero] at h0
      rw [Finset.sum_eq_single kl (fun _ _ h' ↦ by rw [(evalM_p2_of_ne h' i).1, mul_zero])
            (by simp),
        Finset.sum_eq_single kl (fun _ _ h' ↦ by rw [(evalM_p2_of_ne h' i).2.1, mul_zero])
          (by simp),
        Finset.sum_eq_single kl (fun _ _ h' ↦ by rw [(evalM_p2_of_ne h' i).2.2, mul_zero])
          (by simp),
        ← add_assoc] at h0
      exact h0
    have eqB := hsys 0; have eqC := hsys 1; have eqD := hsys 2
    obtain ⟨hBB, hBC, hBD, hCB, hCC, hCD, hDB, hDC, hDD⟩ := evalM_p2_diag kl
    simp only [p2Col] at eqB eqC eqD
    rw [hBB, hBC, hBD, mul_one, mul_one, mul_comm _ (2 : ZMod 3)] at eqB
    rw [hCB, hCC, hCD, mul_one, mul_comm _ (2 : ZMod 3), mul_comm _ (2 : ZMod 3)] at eqC
    rw [hDB, hDC, hDD, mul_one, mul_one, mul_comm _ (2 : ZMod 3)] at eqD
    exact zmod3_3x3_system _ _ _ eqB eqC eqD
  have hA : ∀ j, lam (colA j) = 0 := fun j ↦ by
    have h0 := hrow (colA j)
    simp_rw [fun kl ↦ (hBCD kl).1, fun kl ↦ (hBCD kl).2.1, fun kl ↦ (hBCD kl).2.2, hE,
      zero_mul, sum_const_zero, add_zero] at h0
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [evalM, hne.symm]) (by simp)] at h0
    have hdiag : evalM (colA j) (colA j) = 2 := by
      simp only [evalM, matM_apply_inl, matAbar_apply, ZMod.castHom_apply, evalCarryMono_inl,
        ↓reduceIte]
      decide
    rw [hdiag] at h0; exact (mul_eq_zero.mp h0).resolve_right (by decide)
  rintro (j | kl | kl | kl | xyz) <;>
    [exact hA j; exact (hBCD kl).1; exact (hBCD kl).2.1; exact (hBCD kl).2.2; exact hE xyz]

/-- Any submatrix formed from `rbar` linearly independent columns of `P` has row-span dimension
`rbar`. -/
theorem finrank_span_eval_of_linearIndependent {K ι κ : Type*} [Field K] [Finite ι]
    {rbar : ℕ} (P : ι → κ → K) (hP : LinearIndependent K (fun j i ↦ P i j))
    (f : Fin rbar ↪ κ) :
    Module.finrank K (Submodule.span K (Set.range (fun i t ↦ P i (f t)))) = rbar := by
  let _ := Fintype.ofFinite ι
  let A : Matrix (Fin rbar) ι K := fun t i ↦ P i (f t)
  have hrank : A.rank = rbar := by
    simpa [Fintype.card_fin] using LinearIndependent.rank_matrix (hP.comp f f.injective)
  rw [Matrix.rank_eq_finrank_span_cols] at hrank; exact hrank

/-! ### 5. Remark, Theorem 7, and Example `(α, β; 2, 4; 1)` -/

/-- **Remark**: choosing any `rbar` distinct columns of $M$ via `f : Fin rbar ↪ MColIdx δ` and
zero-padding the remaining `β - (γ - κ) - δ - rbar` columns yields a standard-form code of type
$(\alpha, \beta; \gamma, \delta; \kappa)$ and rank $\gamma + 2\delta + \overline{r}$. -/
theorem standardCode_subset_matM_codeRank_eq {α β γ δ κ rbar : ℕ}
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ) (hrbar : rbar ≤ β - (γ - κ) - δ)
    (f : Fin rbar ↪ MColIdx δ) :
    codeRank (zpZp2LinearCode (standardCode (p := 3) hκα hκγ hβ 0 0 0 0
      (fun j (y₁ : Fin (β - (γ - κ) - δ)) ↦
        if h : y₁.1 < rbar then matM δ j (f ⟨y₁.1, h⟩) else 0) 0)) =
      γ + 2 * δ + rbar := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s : ℕ := β - (γ - κ) - δ
  let S_r : Matrix (Fin δ) (Fin s) (ZMod 9) := fun j y₁ ↦
    if h : y₁.1 < rbar then matM δ j (f ⟨y₁.1, h⟩) else 0
  rw [standardCode_zero_codeRank_eq hκα hκγ hβ S_r]; congr 1
  let padZero : (Fin rbar → ZMod 3) →ₗ[ZMod 3] (Fin s → ZMod 3) :=
    { toFun := fun g y₁ ↦ if h : y₁.1 < rbar then g ⟨y₁.1, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun y₁ ↦ by by_cases h : y₁.1 < rbar <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun y₁ ↦ by by_cases h : y₁.1 < rbar <;> simp [h] }
  have hpad_inj : Function.Injective padZero := fun _ _ hg ↦ funext fun t ↦ by
    simpa [padZero, t.2] using congrFun hg ⟨t.1, lt_of_lt_of_le t.2 hrbar⟩
  have heval_zero : ∀ mono : MColIdx δ, evalCarryMono mono 0 = 0 := by
    rintro (j | kl | kl | kl | xyz) <;> simp
  have hrange_eq : (fun mono : MColIdx δ ↦ fun y₁ : Fin s ↦
        evalCarryMono mono (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (S_r j y₁))) =
      padZero ∘ fun mono t ↦
        evalCarryMono mono (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (matM δ j (f t))) := by
    ext mono y₁; dsimp only [Function.comp_apply, padZero, LinearMap.coe_mk, AddHom.coe_mk, S_r]
    split_ifs with hy
    · rfl
    · rw [← heval_zero mono]; congr 1
  rw [hrange_eq, Set.range_comp, ← Submodule.map_span,
    ← (Submodule.equivMapOfInjective padZero hpad_inj _).finrank_eq]
  exact finrank_span_eval_of_linearIndependent
    (fun mono col ↦ evalCarryMono mono (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (matM δ j col)))
    (linearIndependent_evalCarryMono_matM δ) f

/-- **Theorem 7**: under parameter condition `(1)`, there exists a
$\mathbb{Z}_3\mathbb{Z}_9$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$
whose Gray image has rank $r$ if and only if
$\gamma + 2\delta \le r \le \min\bigl(\beta + \delta + \kappa,\;
\gamma + \delta + \binom{\delta+1}{2} + \binom{\delta+2}{3}\bigr)$. -/
theorem exists_codeRank_eq_iff {α β γ δ κ r : ℕ}
    (hcond : SatisfiesTypeCond α β γ δ κ) :
    (∃ C : ZpZp2AdditiveCode 3 α β, IsType C γ δ κ ∧ codeRank (zpZp2LinearCode C) = r) ↔
      γ + 2 * δ ≤ r ∧
        r ≤ min (β + δ + κ) (γ + δ + Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · rintro ⟨C, hC, rfl⟩; exact hC.codeRank_bounds
  · rintro ⟨hge, hle⟩
    rw [satisfiesTypeCond_iff] at hcond; obtain ⟨_, _, hβ, hmin⟩ := hcond
    have hκα : κ ≤ α := le_trans hmin (min_le_left α γ)
    have hκγ : κ ≤ γ := le_trans hmin (min_le_right α γ)
    rw [le_min_iff, rank_upper_binomial_eq γ δ] at hle
    let rbar := r - (γ + 2 * δ)
    have hrbar_s : rbar ≤ β - (γ - κ) - δ := by omega
    have hrbar_m : rbar ≤ δ + 3 * Nat.choose δ 2 + Nat.choose δ 3 := by omega
    let f : Fin rbar ↪ MColIdx δ :=
      (Fin.castLEEmb hrbar_m).trans (mColIdxEquivFin δ).symm.toEmbedding
    let S_r : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod 9) := fun j y₁ ↦
      if h : y₁.1 < rbar then matM δ j (f ⟨y₁.1, h⟩) else 0
    refine ⟨standardCode (p := 3) hκα hκγ hβ 0 0 0 0 S_r 0,
      standardCode_isType (p := 3) hκα hκγ hβ 0 0 0 0 S_r 0, ?_⟩
    rw [standardCode_subset_matM_codeRank_eq hκα hκγ hβ hrbar_s f]; omega

/-! ### 6. Example of type `(α, β; 2, 4; 1)` -/

/-- The six column pairs `(k, l)` of $\bar{B}, \bar{C}, \bar{D}$ for $\delta = 4$ in the
Example order. -/
def exampleP2Cols : Fin 6 → P2Strict 4
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 3), by decide⟩ | 4 => ⟨(1, 2), by decide⟩ | 5 => ⟨(2, 3), by decide⟩

/-- The four column triples `(x, y, z)` of $\bar{E}$ for $\delta = 4$ in the Example order. -/
def exampleP3Cols : Fin 4 → P3Strict 4
  | 0 => ⟨(0, 1, 2), by decide, by decide⟩ | 1 => ⟨(0, 1, 3), by decide, by decide⟩
  | 2 => ⟨(0, 2, 3), by decide, by decide⟩ | 3 => ⟨(1, 2, 3), by decide, by decide⟩

theorem example_matAbar_4 :
    matAbar 4 = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (2 : ZMod 9)
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem example_matBbar_4 : (fun k i ↦ matBbar 4 k (exampleP2Cols i)) =
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 3 | 1, 4
      | 2, 1 | 2, 4 | 2, 5 | 3, 2 | 3, 3 | 3, 5 => (1 : ZMod 9)
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem example_matCbar_4 : (fun k i ↦ matCbar 4 k (exampleP2Cols i)) =
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 3 | 1, 4
      | 2, 1 | 2, 4 | 2, 5 | 3, 2 | 3, 3 | 3, 5 => (2 : ZMod 9)
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem example_matDbar_4 : (fun k i ↦ matDbar 4 k (exampleP2Cols i)) =
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 0, 1 | 0, 2 | 1, 3 | 1, 4 | 2, 5 => (1 : ZMod 9)
      | 1, 0 | 2, 1 | 2, 4 | 3, 2 | 3, 3 | 3, 5 => 2
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem example_matEbar_4 : (fun k i ↦ matEbar 4 k (exampleP3Cols i)) =
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 3
      | 2, 0 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 => (1 : ZMod 9)
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Example rank spectrum for type $(\alpha, \beta; 2, 4; 1)$: $r \in \{10, \dots,
\min(\beta + 5, 36)\}$. -/
theorem example_241_rank_iff {α β r : ℕ} (hα : 1 ≤ α) (hβ : 5 ≤ β) :
    (∃ C : ZpZp2AdditiveCode 3 α β, IsType C 2 4 1 ∧ codeRank (zpZp2LinearCode C) = r) ↔
      10 ≤ r ∧ r ≤ min (β + 5) 36 := by
  have hcond : SatisfiesTypeCond α β 2 4 1 := by rw [satisfiesTypeCond_iff]; omega
  have h36 : 2 + 4 + Nat.choose (4 + 1) 2 + Nat.choose (4 + 2) 3 = 36 := by decide
  rw [exists_codeRank_eq_iff hcond, h36]

private def exampleColFun : Fin 5 → MColIdx 4
  | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
  | 3 => Sum.inl 3 | 4 => Sum.inr (Sum.inl (exampleP2Cols 0))

private def exampleColEmb (rbar : Fin 6) : Fin rbar.1 ↪ MColIdx 4 where
  toFun t := exampleColFun ⟨t.1, lt_of_lt_of_le t.2 (Nat.lt_succ_iff.mp rbar.2)⟩
  inj' a b h := by
    have hinj : Function.Injective exampleColFun := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [exampleColFun]
    simpa [Fin.ext_iff] using hinj h

/-- Explicit generator block $S_{10 + \overline{r}}$ ($\overline{r} \in \{0, \dots, 5\}$) for
$\beta = 10$ in the Example of type $(\alpha, 10; 2, 4; 1)$. -/
def exampleS_2_4_1 (rbar : Fin 6) : Matrix (Fin 4) (Fin 5) (ZMod 9) :=
  fun j y₁ ↦ if h : y₁.1 < rbar.1 then matM 4 j (exampleColEmb rbar ⟨y₁.1, h⟩) else 0

theorem exampleS_2_4_1_zero : exampleS_2_4_1 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem exampleS_2_4_1_five :
    exampleS_2_4_1 5 = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (2 : ZMod 9)
      | 0, 4 | 1, 4 => 1
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Verification of the six explicit codes $S_{10}, \dots, S_{15}$ for $\beta = 10$ in the
Example of type $(\alpha, 10; 2, 4; 1)$. -/
theorem example_beta10_codeType_and_rank {α : ℕ} (hα : 1 ≤ α) (rbar : Fin 6) :
    let C := standardCode (p := 3) (α := α) (β := 10) (γ := 2) (δ := 4) (κ := 1)
      hα (by decide) (by decide) 0 0 0 0 (exampleS_2_4_1 rbar) 0
    IsType C 2 4 1 ∧ codeRank (zpZp2LinearCode C) = 10 + rbar.1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨standardCode_isType (p := 3) (α := α) (β := 10) (γ := 2) (δ := 4) (κ := 1)
    hα (by decide) (by decide) 0 0 0 0 (exampleS_2_4_1 rbar) 0, ?_⟩
  exact standardCode_subset_matM_codeRank_eq (α := α) (β := 10) (γ := 2) (δ := 4) (κ := 1)
    hα (by decide) (by decide) (Nat.lt_succ_iff.mp rbar.2) (exampleColEmb rbar)

end Papers.arxiv_2205_13981
