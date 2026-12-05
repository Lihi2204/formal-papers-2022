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

public import Papers.arxiv_2205_13981.CodeType

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Data.ZMod.MulCastHom

/-!
# Standard Generator Matrices $\mathcal{G}_S$ and Parameter Condition `(1)`

This module constructs the canonical standard-form $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code
$\mathcal{C}'$ from Section 2 of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):

1. **Block decompositions**: `splitXEquiv`, `splitYEquiv`, and `splitRowEquiv`.
2. **Standard generator matrix $\mathcal{G}_S$**: `standardGenU`, `standardGenV`, and
   `standardCode` from block matrices $(T', T_2, T_1, S', S, R)$, with coordinate `@[simp]` API,
   generator-basis verification `standardCode_isGeneratorBasis`, and type verification
   `standardCode_isType`.
3. **Parameter condition `(1)`**: `exists_code_of_isType_iff`.

## Main declarations

* `Papers.arxiv_2205_13981.splitXEquiv`, `Papers.arxiv_2205_13981.splitYEquiv`,
  `Papers.arxiv_2205_13981.splitRowEquiv`.
* `Papers.arxiv_2205_13981.standardGenU`, `Papers.arxiv_2205_13981.standardGenV`,
  `Papers.arxiv_2205_13981.standardCode`,
  `Papers.arxiv_2205_13981.standardGenU_nsmul_eq_zero`,
  `Papers.arxiv_2205_13981.mem_standardCode_iff_exists_evalGen`,
  `Papers.arxiv_2205_13981.standardCode_isGeneratorBasis`,
  `Papers.arxiv_2205_13981.standardCode_isType`.
* `Papers.arxiv_2205_13981.exists_code_of_isType_iff`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Standard form matrix $\mathcal{G}_S$ (lines 223–228): `standardGenU`, `standardGenV`,
    `standardCode`, `standardCode_isGeneratorBasis`, `standardCode_isType`.
  * Condition `(1)` (`\label{eq:1}`, lines 234–240): `exists_code_of_isType_iff`.

## Formalization Notes

None for the declarations in this file.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

private lemma zpZp2Word_nsmul_fst' {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (i : Fin α) :
    (n • w).1 i = (n : ZMod p) * w.1 i := by
  change n • w.1 i = _
  rw [nsmul_eq_mul]

private lemma zpZp2Word_nsmul_snd'' {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (j : Fin β) :
    (n • w).2 j = (n : ZMod (p ^ 2)) * w.2 j := by
  change n • w.2 j = _
  rw [nsmul_eq_mul]

/-- Split `Fin α` into `Fin κ ⊕ Fin (α - κ)` when `κ ≤ α`. -/
def splitXEquiv {α κ : ℕ} (hκα : κ ≤ α) : Fin κ ⊕ Fin (α - κ) ≃ Fin α :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hκα))

/-- Split `Fin β` into `(Fin (β - (γ - κ) - δ) ⊕ Fin (γ - κ)) ⊕ Fin δ`. -/
def splitYEquiv {β γ δ κ : ℕ} (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ) :
    (Fin (β - (γ - κ) - δ) ⊕ Fin (γ - κ)) ⊕ Fin δ ≃ Fin β :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin δ))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Split row indices `Fin γ` into `Fin κ ⊕ Fin (γ - κ)` when `κ ≤ γ`. -/
def splitRowEquiv {γ κ : ℕ} (hκγ : κ ≤ γ) : Fin κ ⊕ Fin (γ - κ) ≃ Fin γ :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hκγ))

/-- The $\gamma$ order-$p$ rows of the standard generator matrix $\mathcal{G}_S$. -/
def standardGenU {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p)) :
    Fin γ → ZpZp2Word p α β :=
  fun r ↦
    match (splitRowEquiv hκγ).symm r with
    | Sum.inl i₁ =>
      (fun x ↦ match (splitXEquiv hκα).symm x with
        | Sum.inl x₁ => if i₁ = x₁ then 1 else 0
        | Sum.inr x₂ => T' i₁ x₂,
       fun y ↦ match (splitYEquiv hκγ hβ).symm y with
        | Sum.inl (Sum.inl y₁) => ZMod.primePowMulHom p 2 (by decide) (T₂ i₁ y₁)
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr _ => 0)
    | Sum.inr i₂ =>
      (0,
       fun y ↦ match (splitYEquiv hκγ hβ).symm y with
        | Sum.inl (Sum.inl y₁) => ZMod.primePowMulHom p 2 (by decide) (T₁ i₂ y₁)
        | Sum.inl (Sum.inr y₂) =>
          if i₂ = y₂ then ZMod.primePowMulHom p 2 (by decide) 1 else 0
        | Sum.inr _ => 0)

/-- The $\delta$ order-$p^2$ rows of the standard generator matrix $\mathcal{G}_S$. -/
def standardGenV {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) :
    Fin δ → ZpZp2Word p α β :=
  fun k ↦
    (fun x ↦ match (splitXEquiv hκα).symm x with
      | Sum.inl _ => 0
      | Sum.inr x₂ => S' k x₂,
     fun y ↦ match (splitYEquiv hκγ hβ).symm y with
      | Sum.inl (Sum.inl y₁) => S k y₁
      | Sum.inl (Sum.inr y₂) => ((R k y₂).val : ZMod (p ^ 2))
      | Sum.inr y₃ => if k = y₃ then 1 else 0)

/-- The $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code generated by the standard generator matrix
$\mathcal{G}_S$. -/
def standardCode {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) :
    ZpZp2AdditiveCode p α β :=
  AddSubgroup.closure
    (Set.range (standardGenU hκα hκγ hβ T' T₂ T₁) ∪ Set.range (standardGenV hκα hκγ hβ S' S R))

@[simp]
theorem standardGenU_inl_x_inl {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p)) (i₁ x₁ : Fin κ) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inl i₁))).1
        (splitXEquiv hκα (Sum.inl x₁)) = if i₁ = x₁ then 1 else 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inl_x_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₁ : Fin κ) (x₂ : Fin (α - κ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inl i₁))).1
        (splitXEquiv hκα (Sum.inr x₂)) = T' i₁ x₂ := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inl_y_inl_inl {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₁ : Fin κ) (y₁ : Fin (β - (γ - κ) - δ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inl i₁))).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) =
      ZMod.primePowMulHom p 2 (by decide) (T₂ i₁ y₁) := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inl_y_inl_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₁ : Fin κ) (y₂ : Fin (γ - κ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inl i₁))).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) = 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inl_y_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₁ : Fin κ) (y₃ : Fin δ) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inl i₁))).2
        (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inr_x {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p)) (i₂ : Fin (γ - κ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inr i₂))).1 = 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inr_y_inl_inl {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₂ : Fin (γ - κ)) (y₁ : Fin (β - (γ - κ) - δ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inr i₂))).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) =
      ZMod.primePowMulHom p 2 (by decide) (T₁ i₂ y₁) := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inr_y_inl_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p)) (i₂ y₂ : Fin (γ - κ)) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inr i₂))).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) =
      if i₂ = y₂ then ZMod.primePowMulHom p 2 (by decide) 1 else 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenU_inr_y_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (i₂ : Fin (γ - κ)) (y₃ : Fin δ) :
    (standardGenU hκα hκγ hβ T' T₂ T₁ (splitRowEquiv hκγ (Sum.inr i₂))).2
        (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by
  simp [standardGenU]

@[simp]
theorem standardGenV_x_inl {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (k : Fin δ) (x₁ : Fin κ) :
    (standardGenV hκα hκγ hβ S' S R k).1 (splitXEquiv hκα (Sum.inl x₁)) = 0 := by
  simp [standardGenV]

@[simp]
theorem standardGenV_x_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (k : Fin δ) (x₂ : Fin (α - κ)) :
    (standardGenV hκα hκγ hβ S' S R k).1 (splitXEquiv hκα (Sum.inr x₂)) = S' k x₂ := by
  simp [standardGenV]

@[simp]
theorem standardGenV_y_inl_inl {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (k : Fin δ) (y₁ : Fin (β - (γ - κ) - δ)) :
    (standardGenV hκα hκγ hβ S' S R k).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) = S k y₁ := by
  simp [standardGenV]

@[simp]
theorem standardGenV_y_inl_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ)
    (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (k : Fin δ) (y₂ : Fin (γ - κ)) :
    (standardGenV hκα hκγ hβ S' S R k).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) =
      ((R k y₂).val : ZMod (p ^ 2)) := by
  simp [standardGenV]

@[simp]
theorem standardGenV_y_inr {p α β γ δ κ : ℕ} (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (k y₃ : Fin δ) :
    (standardGenV hκα hκγ hβ S' S R k).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) =
      if k = y₃ then 1 else 0 := by
  simp [standardGenV]

private lemma primePowMulHom_two_nsmul_eq_zero {p : ℕ} (a : ZMod p) :
    p • ZMod.primePowMulHom p 2 (by decide) a = 0 := by
  rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, ← mul_assoc,
    mul_comm (p : ZMod (p ^ 2)) (a.cast : ZMod (p ^ 2)), mul_assoc, ← Nat.cast_mul, ← sq,
    ZMod.natCast_self, mul_zero]

/-- Every row `standardGenU ... r` is annihilated by `p`. -/
theorem standardGenU_nsmul_eq_zero {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p)) (r : Fin γ) :
    p • standardGenU hκα hκγ hβ T' T₂ T₁ r = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  ext c
  · rw [zpZp2Word_nsmul_fst', ZMod.natCast_self, zero_mul, Prod.fst_zero, Pi.zero_apply]
  · change p • (standardGenU hκα hκγ hβ T' T₂ T₁ r).2 c = 0
    obtain ⟨i₁ | i₂, rfl⟩ := (splitRowEquiv hκγ).surjective r
    · obtain ⟨⟨y₁ | y₂⟩ | y₃, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
      · rw [standardGenU_inl_y_inl_inl]
        exact primePowMulHom_two_nsmul_eq_zero _
      · rw [standardGenU_inl_y_inl_inr, smul_zero]
      · rw [standardGenU_inl_y_inr, smul_zero]
    · obtain ⟨⟨y₁ | y₂⟩ | y₃, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
      · rw [standardGenU_inr_y_inl_inl]
        exact primePowMulHom_two_nsmul_eq_zero _
      · rw [standardGenU_inr_y_inl_inr]
        split_ifs
        · exact primePowMulHom_two_nsmul_eq_zero _
        · rw [smul_zero]
      · rw [standardGenU_inr_y_inr, smul_zero]

/-- Membership in `standardCode` equals the image of `evalGen standardGenU standardGenV`. -/
theorem mem_standardCode_iff_exists_evalGen {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) (w : ZpZp2Word p α β) :
    w ∈ standardCode hκα hκγ hβ T' T₂ T₁ S' S R ↔
      ∃ c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)),
        evalGen (standardGenU hκα hκγ hβ T' T₂ T₁) (standardGenV hκα hκγ hβ S' S R) c = w := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let u := standardGenU hκα hκγ hβ T' T₂ T₁
  let v := standardGenV hκα hκγ hβ S' S R
  have hu : ∀ i, p • u i = 0 := standardGenU_nsmul_eq_zero hκα hκγ hβ T' T₂ T₁
  have hv : ∀ j, p ^ 2 • v j = 0 := fun j ↦ pow_sq_nsmul_zpZp2Word (v j)
  constructor
  · intro hw
    rw [standardCode] at hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨(Pi.single i 1, 0), ?_⟩
        simp only [evalGen_def, Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
      · refine ⟨(0, Pi.single j 1), ?_⟩
        simp only [evalGen_def, Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero,
          zero_add]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
        simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2]
    | zero => exact ⟨0, by simp [evalGen_def]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c₁, rfl⟩ := hx
      obtain ⟨c₂, rfl⟩ := hy
      exact ⟨c₁ + c₂, evalGen_add_of_order hu hv c₁ c₂⟩
    | neg x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      refine ⟨-c, ?_⟩
      have hsum : evalGen u v (-c) + evalGen u v c = 0 := by
        rw [← evalGen_add_of_order hu hv, neg_add_cancel]
        simp [evalGen_def]
      exact eq_neg_of_add_eq_zero_left hsum
  · rintro ⟨c, rfl⟩
    rw [evalGen_def]
    exact add_mem
      (sum_mem fun i _ ↦ nsmul_mem (AddSubgroup.subset_closure
        (Set.mem_union_left _ (Set.mem_range_self i))) _)
      (sum_mem fun j _ ↦ nsmul_mem (AddSubgroup.subset_closure
        (Set.mem_union_right _ (Set.mem_range_self j))) _)

/-- The standard generator rows `(standardGenU, standardGenV)` form a generator basis of
`standardCode`. -/
theorem standardCode_isGeneratorBasis {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) :
    IsGeneratorBasis (standardCode hκα hκγ hβ T' T₂ T₁ S' S R)
      (standardGenU hκα hκγ hβ T' T₂ T₁) (standardGenV hκα hκγ hβ S' S R) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let u := standardGenU hκα hκγ hβ T' T₂ T₁
  let v := standardGenV hκα hκγ hβ S' S R
  have hu : ∀ i, p • u i = 0 := standardGenU_nsmul_eq_zero hκα hκγ hβ T' T₂ T₁
  have hv : ∀ j, p ^ 2 • v j = 0 := fun j ↦ pow_sq_nsmul_zpZp2Word (v j)
  have hinj : Function.Injective (evalGen u v) := by
    intro c₁ c₂ h
    have heq0 : evalGen u v (c₁ - c₂) = 0 := by
      rw [evalGen_sub_of_order hu hv c₁ c₂, sub_eq_zero.mpr h]
    set a := c₁.1 - c₂.1
    set b := c₁.2 - c₂.2
    have hb0 : b = 0 := by
      ext y₃
      have h0 := congrFun (congrArg Prod.snd heq0) (splitYEquiv hκγ hβ (Sum.inr y₃))
      rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply, Prod.snd_zero, Pi.zero_apply] at h0
      have hu0 : ∀ r : Fin γ, (u r).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := fun r ↦ by
        obtain ⟨i | i, rfl⟩ := (splitRowEquiv hκγ).surjective r
        · exact standardGenU_inl_y_inr hκα hκγ hβ T' T₂ T₁ i y₃
        · exact standardGenU_inr_y_inr hκα hκγ hβ T' T₂ T₁ i y₃
      have hsum_u0 :
          ∑ r : Fin γ, ((a r).val • u r).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [zpZp2Word_nsmul_snd'', hu0 r, mul_zero]
      have hsum_v :
          ∑ k : Fin δ, ((b k).val • v k).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = b y₃ := by
        simp_rw [zpZp2Word_nsmul_snd'', v, standardGenV_y_inr]
        rw [Finset.sum_eq_single y₃ (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      change (∑ r : Fin γ, ((a r).val • u r).2 (splitYEquiv hκγ hβ (Sum.inr y₃))) +
          ∑ k : Fin δ, ((b k).val • v k).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 at h0
      rw [hsum_u0, zero_add, hsum_v] at h0
      exact h0
    have ha1 : ∀ i₁ : Fin κ, a (splitRowEquiv hκγ (Sum.inl i₁)) = 0 := by
      intro i₁
      have h0 := congrFun (congrArg Prod.fst heq0) (splitXEquiv hκα (Sum.inl i₁))
      rw [evalGen_def, Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at h0
      change (∑ r : Fin γ, ((a r).val • u r).1 (splitXEquiv hκα (Sum.inl i₁))) +
          ∑ k : Fin δ, ((b k).val • v k).1 (splitXEquiv hκα (Sum.inl i₁)) = 0 at h0
      have hsum_v0 :
          ∑ k : Fin δ, ((b k).val • v k).1 (splitXEquiv hκα (Sum.inl i₁)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [v]
          rw [zpZp2Word_nsmul_fst', standardGenV_x_inl, mul_zero]
      rw [hsum_v0, add_zero, ← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type] at h0
      have hsum_inr0 :
          ∑ i₂ : Fin (γ - κ),
              ((a (splitRowEquiv hκγ (Sum.inr i₂))).val • u (splitRowEquiv hκγ (Sum.inr i₂))).1
                (splitXEquiv hκα (Sum.inl i₁)) = 0 :=
        Finset.sum_eq_zero fun i₂ _ ↦ by
          dsimp only [u]
          rw [zpZp2Word_nsmul_fst', standardGenU_inr_x, Pi.zero_apply, mul_zero]
      rw [hsum_inr0, add_zero] at h0
      dsimp only [u] at h0
      simp_rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inl] at h0
      rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
      simpa using h0
    have ha2 : ∀ i₂ : Fin (γ - κ), a (splitRowEquiv hκγ (Sum.inr i₂)) = 0 := by
      intro i₂
      have h0 := congrFun (congrArg Prod.snd heq0) (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂)))
      rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply, Prod.snd_zero, Pi.zero_apply] at h0
      change (∑ r : Fin γ, ((a r).val • u r).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂)))) +
          ∑ k : Fin δ, ((b k).val • v k).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) = 0 at h0
      have hsum_v0 :
          ∑ k : Fin δ, ((b k).val • v k).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hb0, Pi.zero_apply, ZMod.val_zero, zero_smul]; rfl
      rw [hsum_v0, add_zero, ← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type] at h0
      have hsum_inl0 :
          ∑ i₁ : Fin κ,
              ((a (splitRowEquiv hκγ (Sum.inl i₁))).val • u (splitRowEquiv hκγ (Sum.inl i₁))).2
                (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) = 0 :=
        Finset.sum_eq_zero fun i₁ _ ↦ by
          dsimp only [u]
          rw [zpZp2Word_nsmul_snd'', standardGenU_inl_y_inl_inr, mul_zero]
      rw [hsum_inl0, zero_add] at h0
      dsimp only [u] at h0
      simp_rw [zpZp2Word_nsmul_snd'', standardGenU_inr_y_inl_inr] at h0
      rw [Finset.sum_eq_single i₂ (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
      simp only [ite_true, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one,
        ZMod.cast_eq_val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one,
        one_mul] at h0
      have hmul :
          ZMod.primePowMulHom p 2 (by decide) (a (splitRowEquiv hκγ (Sum.inr i₂))) = 0 := by
        rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val]
        exact h0
      exact ZMod.primePowMulHom_injective (by decide) hp.ne_zero (hmul.trans (map_zero _).symm)
    have ha0 : a = 0 := by
      ext r
      obtain ⟨i₁ | i₂, rfl⟩ := (splitRowEquiv hκγ).surjective r
      · exact ha1 i₁
      · exact ha2 i₂
    exact Prod.ext (sub_eq_zero.mp ha0) (sub_eq_zero.mp hb0)
  rw [isGeneratorBasis_def]
  refine ⟨?_, ?_, ?_, hinj⟩
  · intro r
    apply (addOrderOf_eq_iff hp.pos).mpr
    refine ⟨standardGenU_nsmul_eq_zero hκα hκγ hβ T' T₂ T₁ r, fun m hm hm0 h0 ↦ ?_⟩
    obtain ⟨i₁ | i₂, rfl⟩ := (splitRowEquiv hκγ).surjective r
    · have h1 := congrFun (congrArg Prod.fst h0) (splitXEquiv hκα (Sum.inl i₁))
      rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inl] at h1
      simp only [ite_true, mul_one, Prod.fst_zero, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h1
      exact absurd (Nat.le_of_dvd hm0 h1) (not_le_of_gt hm)
    · have h1 := congrFun (congrArg Prod.snd h0) (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂)))
      rw [zpZp2Word_nsmul_snd'', standardGenU_inr_y_inl_inr] at h1
      simp only [ite_true, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one,
        Prod.snd_zero, Pi.zero_apply] at h1
      have h1' : ((m * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [ZMod.cast_eq_val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt,
          Nat.cast_one, one_mul] at h1
        simpa [Nat.cast_mul] using h1
      rw [ZMod.natCast_eq_zero_iff, sq] at h1'
      have hdvd : p ∣ m := (Nat.mul_dvd_mul_iff_right hp.pos).mp h1'
      exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hm)
  · intro k
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    apply (addOrderOf_eq_iff hp2pos).mpr
    refine ⟨pow_sq_nsmul_zpZp2Word _, fun m hm hm0 h0 ↦ ?_⟩
    have h1 := congrFun (congrArg Prod.snd h0) (splitYEquiv hκγ hβ (Sum.inr k))
    rw [zpZp2Word_nsmul_snd'', standardGenV_y_inr] at h1
    simp only [ite_true, mul_one, Prod.snd_zero, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd hm0 h1) (not_le_of_gt hm)
  · ext w
    simp only [Set.mem_range, SetLike.mem_coe, mem_standardCode_iff_exists_evalGen]

/-- Any `standardCode` has type $(\alpha, \beta; \gamma, \delta; \kappa)$. -/
theorem standardCode_isType {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) :
    IsType (standardCode hκα hκγ hβ T' T₂ T₁ S' S R) γ δ κ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let u := standardGenU hκα hκγ hβ T' T₂ T₁
  let v := standardGenV hκα hκγ hβ S' S R
  have hb := standardCode_isGeneratorBasis hκα hκγ hβ T' T₂ T₁ S' S R
  rw [isType_iff]
  refine ⟨⟨hb.addEquiv⟩, ?_⟩
  let L : (Fin κ → ZMod p) →ₗ[ZMod p] (Fin α → ZMod p) :=
    { toFun := fun a x ↦ match (splitXEquiv hκα).symm x with
        | Sum.inl i₁ => a i₁
        | Sum.inr x₂ => ∑ i₁ : Fin κ, a i₁ * T' i₁ x₂
      map_add' := fun a₁ a₂ ↦ funext fun x ↦ by
        rw [Pi.add_apply]
        rcases (splitXEquiv hκα).symm x with i₁ | x₂ <;>
          simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ funext fun x ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rcases (splitXEquiv hκα).symm x with i₁ | x₂ <;>
          simp [mul_assoc, Finset.mul_sum] }
  have hL_inj : Function.Injective L := fun a₁ a₂ h ↦ funext fun i₁ ↦ by
    have hi := congrFun h (splitXEquiv hκα (Sum.inl i₁))
    simpa [L] using hi
  have hrange : pTorsionProjX (standardCode hκα hκγ hβ T' T₂ T₁ S' S R) = LinearMap.range L := by
    ext x
    rw [mem_pTorsionProjX_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      rw [mem_pTorsionSubgroup_iff, mem_standardCode_iff_exists_evalGen] at hy
      obtain ⟨⟨c₁, c₂⟩, hc⟩ := hy.1
      have hpc2 : ∀ k : Fin δ, p • (c₂ k).val • (1 : ZMod (p ^ 2)) = 0 := fun k ↦ by
        have h1 := congrFun (congrArg Prod.snd hy.2) (splitYEquiv hκγ hβ (Sum.inr k))
        rw [zpZp2Word_nsmul_snd'', Prod.snd_zero, Pi.zero_apply] at h1
        dsimp only at h1
        have h2 :
            (evalGen u v (c₁, c₂)).2 (splitYEquiv hκγ hβ (Sum.inr k)) =
              y (splitYEquiv hκγ hβ (Sum.inr k)) := congrFun (congrArg Prod.snd hc) _
        rw [← h2, evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply,
          Finset.sum_apply, Finset.sum_apply] at h1
        have hu0 :
            ∑ r : Fin γ, ((c₁ r).val • u r).2 (splitYEquiv hκγ hβ (Sum.inr k)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            rw [zpZp2Word_nsmul_snd'']
            obtain ⟨i | i, rfl⟩ := (splitRowEquiv hκγ).surjective r
            · rw [standardGenU_inl_y_inr, mul_zero]
            · rw [standardGenU_inr_y_inr, mul_zero]
        have hvsum :
            ∑ j : Fin δ, ((c₂ j).val • v j).2 (splitYEquiv hκγ hβ (Sum.inr k)) =
              ((c₂ k).val : ZMod (p ^ 2)) := by
          dsimp only [v]
          simp_rw [zpZp2Word_nsmul_snd'', standardGenV_y_inr]
          rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        rw [hu0, zero_add, hvsum] at h1
        simpa [nsmul_eq_mul] using h1
      have hpdvd : ∀ k : Fin δ, p ∣ (c₂ k).val := fun k ↦ by
        have hk := hpc2 k
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hk
        have hk' : p * p ∣ p * (c₂ k).val := by
          rw [← sq]
          exact hk
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hk'
      refine ⟨fun i₁ ↦ c₁ (splitRowEquiv hκγ (Sum.inl i₁)), funext fun col ↦ ?_⟩
      have hcol : x col = (evalGen u v (c₁, c₂)).1 col :=
        (congrFun (congrArg Prod.fst hc) col).symm
      rw [hcol, evalGen_def, Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply,
        Finset.sum_apply, Finset.sum_apply]
      have hv0 : ∑ j : Fin δ, ((c₂ j).val • v j).1 col = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          obtain ⟨q, hq⟩ := hpdvd j
          rw [zpZp2Word_nsmul_fst', hq, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      rw [hv0, add_zero, ← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
      have hinr0 :
          ∑ i₂ : Fin (γ - κ),
              ((c₁ (splitRowEquiv hκγ (Sum.inr i₂))).val •
                u (splitRowEquiv hκγ (Sum.inr i₂))).1 col = 0 :=
        Finset.sum_eq_zero fun i₂ _ ↦ by
          dsimp only [u]
          rw [zpZp2Word_nsmul_fst', standardGenU_inr_x, Pi.zero_apply, mul_zero]
      rw [hinr0, add_zero]
      obtain ⟨i₁ | x₂, rfl⟩ := (splitXEquiv hκα).surjective col
      · simp only [Equiv.symm_apply_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [u]
        simp_rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inl]
        rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · simp only [Equiv.symm_apply_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [u]
        simp_rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inr]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [ZMod.natCast_zmod_val]
    · rintro ⟨a, rfl⟩
      let w : ZpZp2Word p α β :=
        ∑ i₁ : Fin κ, (a i₁).val • u (splitRowEquiv hκγ (Sum.inl i₁))
      have hw_mem : w ∈ standardCode hκα hκγ hβ T' T₂ T₁ S' S R :=
        sum_mem fun i₁ _ ↦ nsmul_mem (AddSubgroup.subset_closure
          (Set.mem_union_left _ (Set.mem_range_self _))) _
      have hw_kill : p • w = 0 := by
        simp only [w, smul_sum]
        refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
        rw [smul_comm, standardGenU_nsmul_eq_zero, smul_zero]
      have hx_eq : L a = w.1 := by
        ext col
        simp only [w, Prod.fst_sum, Finset.sum_apply]
        obtain ⟨x₁ | x₂, rfl⟩ := (splitXEquiv hκα).surjective col
        · simp only [Equiv.symm_apply_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
          dsimp only [u]
          simp_rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inl]
          rw [Finset.sum_eq_single x₁ (fun k _ hk ↦ by simp [hk])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        · simp only [Equiv.symm_apply_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
          dsimp only [u]
          simp_rw [zpZp2Word_nsmul_fst', standardGenU_inl_x_inr]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [ZMod.natCast_zmod_val]
      refine ⟨w.2, mem_pTorsionSubgroup_iff.mpr ?_⟩
      rw [hx_eq]
      exact ⟨hw_mem, hw_kill⟩
  rw [hrange, LinearMap.finrank_range_of_inj hL_inj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Condition `(1)`: for $\alpha + \beta > 0$ and $\delta + \gamma > 0$, there
exists a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type $(\alpha, \beta; \gamma, \delta;
\kappa)$ if and only if `SatisfiesTypeCond α β γ δ κ`. -/
theorem exists_code_of_isType_iff {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hαβ : 0 < α + β) (hγδ : 0 < δ + γ) :
    (∃ C : ZpZp2AdditiveCode p α β, IsType C γ δ κ) ↔ SatisfiesTypeCond α β γ δ κ := by
  rw [satisfiesTypeCond_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hκα, hκγ, hβ⟩ := hC.bounds
    exact ⟨hαβ, hγδ, hβ, le_min hκα hκγ⟩
  · rintro ⟨_, _, hβ, hmin⟩
    have hκα : κ ≤ α := le_trans hmin (min_le_left α γ)
    have hκγ : κ ≤ γ := le_trans hmin (min_le_right α γ)
    exact ⟨standardCode hκα hκγ hβ 0 0 0 0 0 0, standardCode_isType hκα hκγ hβ 0 0 0 0 0 0⟩

end Papers.arxiv_2205_13981
