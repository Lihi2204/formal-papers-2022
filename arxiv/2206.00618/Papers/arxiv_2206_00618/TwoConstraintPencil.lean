module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.GeneralQCQP

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2206_00618.Brickman
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Two-Constraint QCQP Optimality via Definite Homogenized Pencils

Formalization of Polyak's homogeneous joint-range convexity lemma and the Jeyakumar–Lee–Li `m = 2`
global optimality characterization from Section 6 of Bednarczuk and Bruccola
(`arXiv:2206.00618v1`):

1. **Polyak's Homogeneous Joint-Range Convexity Lemma**:
   - `convex_cone_homogQuadTriple_of_posDef`: for three symmetric matrices `H₀, H₁, H₂` with
     `3 ≤ Fintype.card N` admitting a positive-definite pencil `(γ₁ • H₁ + γ₂ • H₂).PosDef`, the
     homogeneous joint range `{fun o ↦ z ⬝ᵥ H o *ᵥ z | z : N → ℝ}` is convex (deduced from
     Brickman's spherical joint-range convexity theorem `convex_sphere_quadFormPair`).
2. **Jeyakumar–Lee–Li Two-Constraint Optimality Theorem (`\label{jeyam2}`, Theorem 13)**:
   - `QCQP.exists_isFritzJohn_of_posDef_homogPencil`,
     `QCQP.exists_isKKT_of_posDef_homogPencil`, and
     `QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`: for a general 2-constraint QCQP
     with `2 ≤ Fintype.card n` (covering `n ≥ 3`) and a positive-definite homogenized pencil
     `(γ₁ • H₁ + γ₂ • H₂).PosDef`, Fritz-John conditions are necessary for global optimality, and
     under Slater's condition KKT conditions are necessary and sufficient for global optimality.
   - Non-degenerate active-KKT witness (`exists_jeyakumar_m2_witness`) and counterexample
     demonstrating that `γ = 0` cannot be excluded from necessary KKT multipliers at interior
     global minimizers (`exists_jeyakumar_m2_zero_kkt_multiplier`).

## Main declarations

- `Papers.arxiv_2206_00618.convex_cone_homogQuadTriple_of_posDef`.
- `Papers.arxiv_2206_00618.QCQP.exists_isFritzJohn_of_posDef_homogPencil`,
  `Papers.arxiv_2206_00618.QCQP.exists_isKKT_of_posDef_homogPencil`,
  `Papers.arxiv_2206_00618.QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`.
- `Papers.arxiv_2206_00618.exists_jeyakumar_m2_witness`,
  `Papers.arxiv_2206_00618.exists_jeyakumar_m2_zero_kkt_multiplier`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Section 6:
- `\label{jeyam2}` (Theorem 13; Jeyakumar–Lee–Li 2009, Theorem 4.4):
  `QCQP.exists_isFritzJohn_of_posDef_homogPencil`,
  `QCQP.exists_isKKT_of_posDef_homogPencil`,
  `QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`.

## Formalization notes

Same KKT multiplier `γ ≥ 0` note as in Theorem 7 applies to Theorem 13; see
`GeneralQCQP.lean`, `Papers/arxiv_2206_00618/README.md` (`## Formalization Notes`), and
`exists_jeyakumar_m2_zero_kkt_multiplier`.
-/

public section

namespace Papers.arxiv_2206_00618

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder Pointwise

/-! ### Polyak's Homogeneous Joint-Range Convexity Lemma -/

section Polyak

private lemma dotProduct_self_pos_of_ne_zero {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  by_contra! hle
  exact hv (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg v)))

private lemma normalize_dot_self {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  have hpos := dotProduct_self_pos_of_ne_zero hv
  have hsq : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [hne]
  linarith

private lemma convex_cone_triple_of_linear_comb {N : Type*} [Fintype N] [DecidableEq N]
    (A : Option (Fin 2) → Matrix N N ℝ)
    (hA : ∀ o, (A o).IsSymm) (hcone_conv : ∀ (M₁ M₂ : Matrix N N ℝ), M₁.IsSymm → M₂.IsSymm →
      Convex ℝ (Set.range fun u : N → ℝ ↦ (u ⬝ᵥ u, u ⬝ᵥ M₁ *ᵥ u, u ⬝ᵥ M₂ *ᵥ u)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (k₁ k₂ : Fin 2) (hk_ne : k₁ ≠ k₂)
    (hcomb : c₁ • A (some k₁) + c₂ • A (some k₂) = 1) :
    Convex ℝ (Set.range fun u : N → ℝ ↦ fun o : Option (Fin 2) ↦ u ⬝ᵥ A o *ᵥ u) := by
  let T : ℝ × ℝ × ℝ →ₗ[ℝ] (Option (Fin 2) → ℝ) :=
    { toFun := fun q o ↦ match o with
        | none => q.2.1
        | some k => if k = k₁ then c₁⁻¹ * (q.1 - c₂ * q.2.2) else q.2.2
      map_add' := fun x y ↦ by ext (_ | k) <;> [simp; (dsimp; split_ifs <;> ring)]
      map_smul' := fun r x ↦ by ext (_ | k) <;> [simp; (dsimp; split_ifs <;> ring)] }
  have hAk₁ : A (some k₁) = c₁⁻¹ • (1 - c₂ • A (some k₂)) := by
    rw [← eq_sub_of_add_eq hcomb, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have hcoord : ∀ (u : N → ℝ) (o : Option (Fin 2)),
      T (u ⬝ᵥ u, u ⬝ᵥ A none *ᵥ u, u ⬝ᵥ A (some k₂) *ᵥ u) o = u ⬝ᵥ A o *ᵥ u := fun u o ↦ by
    cases o with
    | none => rfl
    | some k =>
      dsimp [T]
      by_cases hk : k = k₁
      · rw [hk, ite_eq_left rfl, hAk₁]
        simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul,
          dotProduct_sub, smul_eq_mul]
      · have hk2 : k = k₂ := by
          fin_cases k <;> fin_cases k₁ <;> fin_cases k₂ <;>
            first | exact absurd rfl hk | exact absurd rfl hk_ne | rfl
        rw [hk2, ite_eq_right hk_ne.symm]
  have himg : Set.range (fun u : N → ℝ ↦ fun o : Option (Fin 2) ↦ u ⬝ᵥ A o *ᵥ u) =
      T '' Set.range (fun u : N → ℝ ↦ (u ⬝ᵥ u, u ⬝ᵥ A none *ᵥ u, u ⬝ᵥ A (some k₂) *ᵥ u)) := by
    ext y
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨u, rfl⟩, hu ▸ funext fun o ↦ hcoord u o⟩,
      fun ⟨_, ⟨u, rfl⟩, hy⟩ ↦ ⟨u, hy ▸ funext fun o ↦ (hcoord u o).symm⟩⟩
  rw [himg]
  exact (hcone_conv (A none) (A (some k₂)) (hA none) (hA (some k₂))).linear_image T

/-- **Polyak's Homogeneous Joint-Range Convexity Lemma**: for three symmetric matrices
`H o : Matrix N N ℝ` (`o : Option (Fin 2)`) with `3 ≤ Fintype.card N`, if there exist real
coefficients `γ₁, γ₂` such that `γ₁ • H (some 0) + γ₂ • H (some 1)` is positive definite, then
the homogeneous joint range `{fun o ↦ z ⬝ᵥ H o *ᵥ z | z : N → ℝ}` is convex. -/
theorem convex_cone_homogQuadTriple_of_posDef {N : Type*} [Fintype N]
    (hcard : 3 ≤ Fintype.card N) (H : Option (Fin 2) → Matrix N N ℝ)
    (hH : ∀ o, (H o).IsSymm) {γ₁ γ₂ : ℝ}
    (hpd : (γ₁ • H (some 0) + γ₂ • H (some 1)).PosDef) :
    Convex ℝ (Set.range fun z : N → ℝ ↦ fun o : Option (Fin 2) ↦ z ⬝ᵥ H o *ᵥ z) := by
  classical
  obtain ⟨C, hC⟩ := hpd.exists_generalLinearGroup_mul_transpose_eq
  let Cm : Matrix N N ℝ := (C : Matrix N N ℝ)
  have hCm_det : IsUnit Cm.det := isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero C)
  have hCt_det : IsUnit Cmᵀ.det := by simpa [Matrix.det_transpose] using hCm_det
  let A : Option (Fin 2) → Matrix N N ℝ := fun o ↦ Cm⁻¹ * H o * (Cmᵀ)⁻¹
  have hA_symm : ∀ o, (A o).IsSymm := fun o ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, (hH o).eq, ← Matrix.mul_assoc]
  have hcomb : γ₁ • A (some 0) + γ₂ • A (some 1) = 1 := by
    have hmul : γ₁ • A (some 0) + γ₂ • A (some 1) =
        Cm⁻¹ * (γ₁ • H (some 0) + γ₂ • H (some 1)) * (Cmᵀ)⁻¹ := by
      dsimp [A]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul, ← hC]
    calc Cm⁻¹ * (Cm * Cmᵀ) * (Cmᵀ)⁻¹
        = (Cm⁻¹ * Cm) * (Cmᵀ * (Cmᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hCm_det, Matrix.mul_nonsing_inv _ hCt_det,
                    Matrix.one_mul]
  have hne_nz : γ₁ ≠ 0 ∨ γ₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero] at hcomb
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card N)
    simpa using congr_fun (congr_fun hcomb.symm i₀) i₀
  have hrange_eq :
      Set.range (fun z : N → ℝ ↦ fun o : Option (Fin 2) ↦ z ⬝ᵥ H o *ᵥ z) =
        Set.range (fun u : N → ℝ ↦ fun o : Option (Fin 2) ↦ u ⬝ᵥ A o *ᵥ u) := by
    have hident : ∀ (u : N → ℝ) (o : Option (Fin 2)),
        ((Cmᵀ)⁻¹ *ᵥ u) ⬝ᵥ H o *ᵥ ((Cmᵀ)⁻¹ *ᵥ u) = u ⬝ᵥ A o *ᵥ u := fun u o ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_nonsing_inv,
        Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    ext y
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨Cmᵀ *ᵥ z, hz ▸ funext fun o ↦ ?_⟩,
      fun ⟨u, hu⟩ ↦ ⟨(Cmᵀ)⁻¹ *ᵥ u, hu ▸ funext fun o ↦ hident u o⟩⟩
    change (Cmᵀ *ᵥ z) ⬝ᵥ A o *ᵥ (Cmᵀ *ᵥ z) = z ⬝ᵥ H o *ᵥ z
    rw [← hident, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCt_det, Matrix.one_mulVec]
  rw [hrange_eq]
  have hcone_conv : ∀ (M₁ M₂ : Matrix N N ℝ), M₁.IsSymm → M₂.IsSymm →
      Convex ℝ (Set.range fun u : N → ℝ ↦ (u ⬝ᵥ u, u ⬝ᵥ M₁ *ᵥ u, u ⬝ᵥ M₂ *ᵥ u)) := by
    intro M₁ M₂ hM₁ hM₂
    let S₂ : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | ∃ w : N → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ M₁ *ᵥ w = p.1 ∧ w ⬝ᵥ M₂ *ᵥ w = p.2}
    have hS₂_conv : Convex ℝ S₂ := convex_sphere_quadFormPair hM₁ hM₂ hcard
    have hscale_eq : Set.range (fun u : N → ℝ ↦ (u ⬝ᵥ u, u ⬝ᵥ M₁ *ᵥ u, u ⬝ᵥ M₂ *ᵥ u)) =
        {q : ℝ × ℝ × ℝ | q = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ p ∈ S₂, q = r • (1, p)} := by
      ext ⟨q₀, q₁, q₂⟩
      constructor
      · rintro ⟨u, hu⟩
        have h0 : q₀ = u ⬝ᵥ u := (congrArg Prod.fst hu).symm
        have h1 : q₁ = u ⬝ᵥ M₁ *ᵥ u := (congrArg (fun x ↦ x.2.1) hu).symm
        have h2 : q₂ = u ⬝ᵥ M₂ *ᵥ u := (congrArg (fun x ↦ x.2.2) hu).symm
        by_cases hu0 : u = 0
        · left; simp [h0, h1, h2, hu0]
        · right
          have hr_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu0
          let w : N → ℝ := (Real.sqrt (u ⬝ᵥ u))⁻¹ • u
          have hsq_inv :
              (Real.sqrt (u ⬝ᵥ u))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹ = (u ⬝ᵥ u)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hr_pos.le]
          have hscale_q : ∀ M : Matrix N N ℝ, (u ⬝ᵥ u) * (w ⬝ᵥ M *ᵥ w) = u ⬝ᵥ M *ᵥ u :=
            fun M ↦ by
              calc (u ⬝ᵥ u) * (w ⬝ᵥ M *ᵥ w)
                  = (u ⬝ᵥ u) * ((Real.sqrt (u ⬝ᵥ u))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹) *
                      (u ⬝ᵥ M *ᵥ u) := by
                    simp only [w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
                    ring
                _ = u ⬝ᵥ M *ᵥ u := by
                    rw [hsq_inv, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul]
          refine ⟨u ⬝ᵥ u, hr_pos, (w ⬝ᵥ M₁ *ᵥ w, w ⬝ᵥ M₂ *ᵥ w),
            ⟨w, normalize_dot_self hu0, rfl, rfl⟩, ?_⟩
          ext <;> simp [h0, h1, h2, hscale_q M₁, hscale_q M₂]
      · rintro (hq0 | ⟨r, hr, p, ⟨w, hw_n, hw₁, hw₂⟩, hqr⟩)
        · exact ⟨0, by rw [hq0]; simp⟩
        · refine ⟨Real.sqrt r • w, ?_⟩
          have hs_n : (Real.sqrt r • w) ⬝ᵥ (Real.sqrt r • w) = r := by
            simp [smul_dotProduct, dotProduct_smul, hw_n, Real.mul_self_sqrt hr.le]
          have hs_q : ∀ M : Matrix N N ℝ,
              (Real.sqrt r • w) ⬝ᵥ M *ᵥ (Real.sqrt r • w) = r * (w ⬝ᵥ M *ᵥ w) := fun M ↦ by
            simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [← mul_assoc, Real.mul_self_sqrt hr.le]
          rw [hqr]
          ext <;> simp [hs_n, hs_q M₁, hs_q M₂, hw₁, hw₂]
    rw [hscale_eq]
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rwa [show b = 1 by linarith, zero_smul, zero_add, one_smul]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rwa [show a = 1 by linarith, zero_smul, add_zero, one_smul]
    rcases hx with rfl | ⟨rx, hrx, px, hpx, rfl⟩
    · rcases hy with rfl | ⟨ry, hry, py, hpy, rfl⟩
      · left; simp
      · right; exact ⟨b * ry, mul_pos hb_pos hry, py, hpy, by simp [smul_smul]⟩
    · rcases hy with rfl | ⟨ry, hry, py, hpy, rfl⟩
      · right; exact ⟨a * rx, mul_pos ha_pos hrx, px, hpx, by simp [smul_smul]⟩
      · right
        let r : ℝ := a * rx + b * ry
        have hr_pos : 0 < r := add_pos (mul_pos ha_pos hrx) (mul_pos hb_pos hry)
        let α := (a * rx) / r
        let β := (b * ry) / r
        have hp_mem : α • px + β • py ∈ S₂ :=
          hS₂_conv hpx hpy (div_nonneg (mul_pos ha_pos hrx).le hr_pos.le)
            (div_nonneg (mul_pos hb_pos hry).le hr_pos.le)
            (by dsimp [α, β, r]; field_simp [ne_of_gt hr_pos])
        refine ⟨r, hr_pos, α • px + β • py, hp_mem, ?_⟩
        ext <;> simp [α, β, r] <;> field_simp [ne_of_gt hr_pos]
  rcases hne_nz with hγ₁ | hγ₂
  · exact convex_cone_triple_of_linear_comb A hA_symm hcone_conv hγ₁ 0 1 (by decide) hcomb
  · exact convex_cone_triple_of_linear_comb A hA_symm hcone_conv hγ₂ 1 0 (by decide)
      (by rw [add_comm]; exact hcomb)

end Polyak

/-! ### Jeyakumar–Lee–Li Two-Constraint Optimality via Definite Pencils -/

section JeyakumarM2

variable {n : Type*} [Fintype n]

private lemma exists_lagrangian_nonneg_of_posDef_homogPencil (P : QCQP n (Fin 2))
    (hdim : 2 ≤ Fintype.card n) {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar)
    {γ₁ γ₂ : ℝ} (hpd : (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) :
    ∃ μ : Option (Fin 2) → ℝ,
      (∀ o, 0 ≤ μ o) ∧ μ ≠ 0 ∧
        ∀ x : n → ℝ, 0 ≤ ∑ o : Option (Fin 2), μ o * (P.augmentedFuncs xStar o).eval x := by
  classical
  let H : Option (Fin 2) → Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := fun o ↦
    (P.augmentedFuncs xStar o).homogMatrix
  have hcard : 3 ≤ Fintype.card (n ⊕ Unit) := by rw [Fintype.card_sum, Fintype.card_unit]; omega
  let K : Set (Option (Fin 2) → ℝ) :=
    Set.range fun z : n ⊕ Unit → ℝ ↦ fun o ↦ z ⬝ᵥ H o *ᵥ z
  have hK_conv : Convex ℝ K :=
    convex_cone_homogQuadTriple_of_posDef hcard H
      (fun o ↦ (P.augmentedFuncs xStar o).isSymm_homogMatrix) hpd
  let U : Set (Option (Fin 2) → ℝ) := -posOrthantInt (Option (Fin 2))
  have hU_open : IsOpen U := (isOpen_posOrthantInt (Option (Fin 2))).neg
  have hU_conv : Convex ℝ U := (convex_posOrthantInt (Option (Fin 2))).neg
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z, rfl⟩
    have hy_neg : ∀ o : Option (Fin 2), z ⬝ᵥ H o *ᵥ z < 0 := fun o ↦ by
      have hpos : (0 : ℝ) < -(z ⬝ᵥ H o *ᵥ z) := Set.mem_neg.mp hy o; linarith
    let x : n → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz_eq : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
    by_cases ht : t = 0
    · have hx_quad : ∀ o : Option (Fin 2), x ⬝ᵥ (P.augmentedFuncs xStar o).quad *ᵥ x < 0 :=
        fun o ↦ by
          have hlt := hy_neg o
          rw [hz_eq, show H o = Matrix.homogQuadMatrix (P.augmentedFuncs xStar o).quad
            (P.augmentedFuncs xStar o).lin (P.augmentedFuncs xStar o).const from
              (P.augmentedFuncs xStar o).homogMatrix_def,
            Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec, ht] at hlt
          simpa using hlt
      have hev : ∀ o : Option (Fin 2), ∃ S : ℝ, ∀ s : ℝ, S ≤ s →
          (P.augmentedFuncs xStar o).eval (s • x) < 0 := fun o ↦ by
        let q := x ⬝ᵥ (P.augmentedFuncs xStar o).quad *ᵥ x
        let b := (P.augmentedFuncs xStar o).lin ⬝ᵥ x
        let c := (P.augmentedFuncs xStar o).const
        have hq : q < 0 := hx_quad o
        refine ⟨max 1 ((2 * |b| + |c| + 1) / (-q)), fun s hs ↦ ?_⟩
        have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
        have hprod : 2 * |b| + |c| + 1 ≤ (-q) * s := by
          linarith [(div_le_iff₀ (neg_pos.mpr hq)).mp (le_trans (le_max_right _ _) hs)]
        have heval_s : (P.augmentedFuncs xStar o).eval (s • x) = q * s ^ 2 + 2 * b * s + c := by
          rw [QuadFunc.eval_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          dsimp [q, b, c]; ring
        rw [heval_s]
        have hb_le : 2 * b * s ≤ 2 * |b| * s := by nlinarith [le_abs_self b, hs1]
        have hc_le : c ≤ |c| * s := by nlinarith [le_abs_self c, hs1, abs_nonneg c]
        nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ s)]
      obtain ⟨S₀, hS₀⟩ := hev none; obtain ⟨S₁, hS₁⟩ := hev (some 0); obtain ⟨S₂, hS₂⟩ :=
        hev (some 1)
      let s := max S₀ (max S₁ S₂)
      have hfeas : P.IsFeasible (s • x) := fun k ↦ by
        fin_cases k
        · exact le_of_lt (hS₁ s (le_trans (le_max_left _ _) (le_max_right _ _)))
        · exact le_of_lt (hS₂ s (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h0 : P.obj.eval (s • x) - P.obj.eval xStar < 0 := by
        have hlt := hS₀ s (le_max_left _ _)
        rwa [QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hlt
      linarith [hmin.2 (s • x) hfeas]
    · let x' : n → ℝ := t⁻¹ • x
      have hx'_lt : ∀ o : Option (Fin 2), (P.augmentedFuncs xStar o).eval x' < 0 := fun o ↦ by
        have hlt := hy_neg o
        rw [hz_eq, show H o = Matrix.homogQuadMatrix (P.augmentedFuncs xStar o).quad
          (P.augmentedFuncs xStar o).lin (P.augmentedFuncs xStar o).const from
            (P.augmentedFuncs xStar o).homogMatrix_def,
          Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul _ _ _ x ht] at hlt
        exact ((mul_neg_iff.mp hlt).resolve_right fun h ↦
          (not_lt.mpr (sq_pos_of_ne_zero ht).le) h.1).2
      have hfeas : P.IsFeasible x' := fun k ↦ le_of_lt (hx'_lt (some k))
      have h0 : P.obj.eval x' - P.obj.eval xStar < 0 := by
        have hlt := hx'_lt none
        rwa [QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hlt
      linarith [hmin.2 x' hfeas]
  obtain ⟨f, c, hf_U, hf_K⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  let μ : Option (Fin 2) → ℝ := fun o ↦ f (Pi.single o 1)
  have hf_eq : ∀ y : Option (Fin 2) → ℝ, f y = ∑ o : Option (Fin 2), μ o * y o := fun y ↦ by
    conv_lhs => rw [show y = ∑ o : Option (Fin 2), y o • Pi.single o (1 : ℝ) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, μ]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hf0 : f = 0 := by ext y; simpa [h0] using hf_eq y
    obtain ⟨y₁, hy₁⟩ := (posOrthantInt_nonempty (Option (Fin 2))).neg
    have hlt : (0 : ℝ) < c := by simpa [hf0] using hf_U y₁ hy₁
    have hc0 : c ≤ 0 := by simpa [hf0] using hf_K 0 ⟨0, by ext o; simp⟩
    linarith
  have hμ_nn : ∀ o : Option (Fin 2), 0 ≤ μ o := fun o ↦ by
    by_contra! hneg
    have hneg_pos : 0 < -μ o := neg_pos.mpr hneg
    let t : ℝ := (|c| + ∑ j : Option (Fin 2), |μ j| + 1) / (-μ o) + 1
    let u : Option (Fin 2) → ℝ := Function.update (fun _ ↦ 1) o t
    have hu : -u ∈ U := by
      simp only [U, Set.mem_neg, neg_neg, mem_posOrthantInt_iff]
      intro j
      by_cases hj : j = o
      · subst hj; simpa [u] using (by positivity : 0 < t)
      · simp [u, hj]
    have hlt : f (-u) < c := hf_U (-u) hu
    rw [hf_eq (-u)] at hlt
    have hsum : ∑ j : Option (Fin 2), μ j * (-u) j =
        -(μ o * t) - ∑ j ∈ Finset.univ.erase o, μ j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ μ j * (-u) j) (Finset.mem_univ o),
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · change μ o * (-(u o)) = _; simp [u]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          change μ j * (-(u j)) = -μ j; simp [u, Finset.ne_of_mem_erase hj]
    have hdiv := mul_div_cancel₀ (|c| + ∑ j : Option (Fin 2), |μ j| + 1) (ne_of_gt hneg_pos)
    have hgt : -(μ o * t) = |c| + ∑ j : Option (Fin 2), |μ j| + 1 + (-μ o) := by
      dsimp [t]; linarith
    have hbound : ∑ j ∈ Finset.univ.erase o, μ j ≤ ∑ j : Option (Fin 2), |μ j| :=
      (Finset.sum_le_sum fun j _ ↦ le_abs_self _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)
    linarith [le_abs_self c]
  refine ⟨μ, hμ_nn, hμ_ne, fun x ↦ ?_⟩
  let z : n ⊕ Unit → ℝ := x ⊕ᵥ fun _ : Unit ↦ 1
  let y : Option (Fin 2) → ℝ := fun o ↦ z ⬝ᵥ H o *ᵥ z
  have hf_y_nn : 0 ≤ f y := by
    by_contra! hneg
    have hpos : 0 < -f y := neg_pos.mpr hneg
    let s : ℝ := Real.sqrt ((|c| + 1) / (-f y))
    have hsK : (s ^ 2) • y ∈ K := ⟨s • z, funext fun o ↦ by
      simp only [y, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul]; ring⟩
    have hge := hf_K _ hsK
    rw [map_smul, smul_eq_mul, Real.sq_sqrt (by positivity)] at hge
    have hmul : ((|c| + 1) / (-f y)) * f y = -(|c| + 1) := by
      calc ((|c| + 1) / (-f y)) * f y = -(((|c| + 1) / (-f y)) * (-f y)) := by ring
        _ = -(|c| + 1) := by rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
    linarith [neg_abs_le c]
  have hz_eval : ∀ o : Option (Fin 2), y o = (P.augmentedFuncs xStar o).eval x := fun o ↦ by
    dsimp [y]
    rw [show H o = Matrix.homogQuadMatrix (P.augmentedFuncs xStar o).quad
      (P.augmentedFuncs xStar o).lin (P.augmentedFuncs xStar o).const from
        (P.augmentedFuncs xStar o).homogMatrix_def]
    exact Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec _ _ _ x
  rw [hf_eq] at hf_y_nn
  simpa only [hz_eval] using hf_y_nn

private lemma complementary_slackness_of_sum_nonneg {ι : Type*} [Fintype ι]
    {γ val : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hval : ∀ k, val k ≤ 0)
    (hsum : 0 ≤ ∑ k : ι, γ k * val k) : ∀ k : ι, γ k * val k = 0 := by
  have hnonpos : ∀ k : ι, γ k * val k ≤ 0 := fun k ↦ mul_nonpos_of_nonneg_of_nonpos (hγ k) (hval k)
  intro k
  by_contra hne
  have hsum_neg : 0 < ∑ j : ι, -(γ j * val j) :=
    Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (hnonpos j))
      ⟨k, Finset.mem_univ _, neg_pos.mpr (lt_of_le_of_ne (hnonpos k) hne)⟩
  rw [Finset.sum_neg_distrib] at hsum_neg
  linarith

private lemma lagrangian_grad_eq {m : Type*} [Fintype m]
    (P : QCQP n m) (γ : m → ℝ) (x : n → ℝ) :
    (P.lagrangian γ).grad x = P.obj.grad x + ∑ k : m, γ k • (P.con k).grad x := by
  ext i
  simp only [QuadFunc.grad_apply, QCQP.lagrangian_quad, QCQP.lagrangian_lin, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hsum : ∑ k : m, γ k * (2 * ((P.con k).quad *ᵥ x + (P.con k).lin)) i =
      2 * (∑ k : m, γ k * ((P.con k).quad *ᵥ x) i) +
        2 * (∑ k : m, γ k * (P.con k).lin i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply] at hsum ⊢
  rw [hsum]; ring

/-- **Necessity of Fritz-John conditions for two-constraint QCQP with a definite homogenized
pencil**: for `P : QCQP n (Fin 2)` with `2 ≤ Fintype.card n` (in particular
`n ≥ 3`), if `∃ γ₁ γ₂ : ℝ, (γ₁ • H₁ + γ₂ • H₂).PosDef` and `xStar` is a global minimizer of `P`,
then Fritz-John conditions hold at `xStar`. -/
theorem QCQP.exists_isFritzJohn_of_posDef_homogPencil (P : QCQP n (Fin 2))
    (hdim : 2 ≤ Fintype.card n) {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar)
    {γ₁ γ₂ : ℝ} (hpd : (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) :
    ∃ (γ₀ : ℝ) (γ : Fin 2 → ℝ), P.IsFritzJohn xStar γ₀ γ := by
  obtain ⟨μ, hμ_nn, hμ_ne, hμ_sum⟩ :=
    exists_lagrangian_nonneg_of_posDef_homogPencil P hdim hmin hpd
  let γ₀ : ℝ := μ none
  let γ : Fin 2 → ℝ := fun k ↦ μ (some k)
  have hγ₀_nn : 0 ≤ γ₀ := hμ_nn none
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ hμ_nn (some k)
  have hnz : γ₀ ≠ 0 ∨ γ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hμ_ne (funext fun | none => hboth.1 | some k => congr_fun hboth.2 k)
  have hsum_split : ∀ x : n → ℝ,
      0 ≤ γ₀ * (P.obj.eval x - P.obj.eval xStar) + ∑ k : Fin 2, γ k * (P.con k).eval x := fun x ↦ by
    have hx := hμ_sum x
    rw [Fintype.sum_option, QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hx
    simpa [γ₀, γ] using hx
  have hcomp : ∀ k : Fin 2, γ k * (P.con k).eval xStar = 0 :=
    complementary_slackness_of_sum_nonneg hγ_nn hmin.1 (by simpa using hsum_split xStar)
  let P' : QCQP n (Fin 2) := { obj := P.obj.smul γ₀, con := P.con }
  have hL_min : IsMinOn (P'.lagrangian γ).eval Set.univ xStar := fun x _ ↦ by
    change (P'.lagrangian γ).eval xStar ≤ (P'.lagrangian γ).eval x
    simp only [QCQP.lagrangian_eval, P', QuadFunc.smul_eval,
      Finset.sum_eq_zero fun k _ ↦ hcomp k, add_zero]
    linarith [hsum_split x]
  obtain ⟨hgrad_L, hpsd_L⟩ := (P'.lagrangian γ).grad_eq_zero_and_posSemidef_of_isMinOn_univ hL_min
  have hgrad_eq : (P'.lagrangian γ).grad xStar =
      γ₀ • P.obj.grad xStar + ∑ k : Fin 2, γ k • (P.con k).grad xStar := by
    rw [lagrangian_grad_eq, QuadFunc.smul_grad]
  exact ⟨γ₀, γ, hγ₀_nn, hγ_nn, hnz, hgrad_eq ▸ hgrad_L, hcomp, hpsd_L⟩

/-- **Necessity of KKT conditions for two-constraint QCQP with a definite homogenized pencil**
under Slater strict feasibility. -/
theorem QCQP.exists_isKKT_of_posDef_homogPencil (P : QCQP n (Fin 2))
    (hdim : 2 ≤ Fintype.card n) (hSlater : P.HasSlater) {xStar : n → ℝ}
    (hmin : P.IsGlobalMin xStar)
    {γ₁ γ₂ : ℝ} (hpd : (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) :
    ∃ γ : Fin 2 → ℝ, P.IsKKT xStar γ := by
  obtain ⟨μ, hμ_nn, hμ_ne, hμ_sum⟩ :=
    exists_lagrangian_nonneg_of_posDef_homogPencil P hdim hmin hpd
  have hμ0_pos : 0 < μ none := by
    rcases eq_or_lt_of_le (hμ_nn none) with h0 | hpos
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hSlater
      have hne_some : (fun k : Fin 2 ↦ μ (some k)) ≠ 0 := fun hzero ↦
        hμ_ne (funext fun | none => h0.symm | some k => congr_fun hzero k)
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 2, 0 < μ (some k₀) := by
        by_contra! hle
        exact hne_some (funext fun k ↦ le_antisymm (hle k) (hμ_nn (some k)))
      have hpos_neg : 0 < ∑ k : Fin 2, -(μ (some k) * (P.con k).eval x₀) :=
        Finset.sum_pos'
          (fun k _ ↦ neg_nonneg.mpr
            (mul_nonpos_of_nonneg_of_nonpos (hμ_nn (some k)) (le_of_lt (hx₀ k))))
          ⟨k₀, Finset.mem_univ _, neg_pos.mpr (mul_neg_of_pos_of_neg hk₀ (hx₀ k₀))⟩
      rw [Finset.sum_neg_distrib] at hpos_neg
      have hx₀_sum := hμ_sum x₀
      rw [Fintype.sum_option, QCQP.augmentedFuncs_none, ← h0, zero_mul, zero_add] at hx₀_sum
      simp only [QCQP.augmentedFuncs_some] at hx₀_sum
      linarith
    · exact hpos
  let γ : Fin 2 → ℝ := fun k ↦ μ (some k) / μ none
  have hγ_nn : ∀ k : Fin 2, 0 ≤ γ k := fun k ↦ div_nonneg (hμ_nn (some k)) (le_of_lt hμ0_pos)
  have hsum_norm : ∀ x : n → ℝ,
      0 ≤ (P.obj.eval x - P.obj.eval xStar) + ∑ k : Fin 2, γ k * (P.con k).eval x := fun x ↦ by
    have hx := hμ_sum x
    rw [Fintype.sum_option, QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hx
    have hdiv := div_nonneg hx (le_of_lt hμ0_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hμ0_pos), Finset.sum_div] at hdiv
    simpa [γ, mul_div_right_comm] using hdiv
  have hcomp : ∀ k : Fin 2, γ k * (P.con k).eval xStar = 0 :=
    complementary_slackness_of_sum_nonneg hγ_nn hmin.1 (by simpa using hsum_norm xStar)
  have hL_min : IsMinOn (P.lagrangian γ).eval Set.univ xStar := fun x _ ↦ by
    change (P.lagrangian γ).eval xStar ≤ (P.lagrangian γ).eval x
    rw [QCQP.lagrangian_eval, QCQP.lagrangian_eval, Finset.sum_eq_zero fun k _ ↦ hcomp k, add_zero]
    linarith [hsum_norm x]
  obtain ⟨hgrad_L, hpsd_L⟩ := (P.lagrangian γ).grad_eq_zero_and_posSemidef_of_isMinOn_univ hL_min
  exact ⟨γ, hγ_nn, (lagrangian_grad_eq P γ xStar) ▸ hgrad_L, hcomp, hpsd_L⟩

/-- **Necessary and sufficient KKT characterization for two-constraint QCQP with a definite
homogenized pencil** under Slater strict feasibility. -/
theorem QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil (P : QCQP n (Fin 2))
    (hdim : 2 ≤ Fintype.card n) (hSlater : P.HasSlater) {xStar : n → ℝ}
    (hfeas : P.IsFeasible xStar)
    {γ₁ γ₂ : ℝ} (hpd : (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) :
    P.IsGlobalMin xStar ↔ ∃ γ : Fin 2 → ℝ, P.IsKKT xStar γ :=
  ⟨fun hmin ↦ P.exists_isKKT_of_posDef_homogPencil hdim hSlater hmin hpd,
    fun ⟨_, hkkt⟩ ↦ P.isGlobalMin_of_isKKT hfeas hkkt⟩

/-- **Unconditional non-degenerate witness for the two-constraint definite-pencil theorem** on
`Fin 3` (`n = 3, m = 2`): the objective and both constraints have non-diagonal symmetric quadratic
matrices (with the second constraint strictly concave), `xStar ≠ 0`, Slater's condition holds,
there exist `γ₁, γ₂ ∈ ℝ` such that `(γ₁ • H₁ + γ₂ • H₂).PosDef`, `xStar` is a global minimizer,
and there exists a nonzero KKT multiplier `γ ≠ 0` at `xStar`. -/
theorem exists_jeyakumar_m2_witness :
    ∃ (P : QCQP (Fin 3) (Fin 2)) (xStar : Fin 3 → ℝ),
      (∀ d : Fin 3 → ℝ, P.obj.quad ≠ Matrix.diagonal d) ∧
      (∀ d : Fin 3 → ℝ, (P.con 0).quad ≠ Matrix.diagonal d) ∧
      (∀ d : Fin 3 → ℝ, (P.con 1).quad ≠ Matrix.diagonal d) ∧
      xStar ≠ 0 ∧
      P.HasSlater ∧
      (∃ γ₁ γ₂ : ℝ, (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) ∧
      P.IsGlobalMin xStar ∧
      (∃ γ : Fin 2 → ℝ, γ ≠ 0 ∧ P.IsKKT xStar γ) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 0, 1], ![0, 2, 0], ![1, 0, 2]]
  let Q₁ : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]
  let Q₂ : Matrix (Fin 3) (Fin 3) ℝ := -M
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ₁_symm : Q₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let P : QCQP (Fin 3) (Fin 2) :=
    { obj := { quad := M, isSymm := hM_symm, lin := ![-4, -1, -1], const := 0 }
      con := ![
        { quad := Q₁, isSymm := hQ₁_symm, lin := 0, const := -2 },
        { quad := Q₂, isSymm := hM_symm.neg, lin := 0, const := -1 }
      ] }
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  let γ : Fin 2 → ℝ := ![1, 0]
  have hquad_M : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ M *ᵥ x = (x 0 + x 2) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num [M]; ring
  have hquad_Q₁ : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ Q₁ *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num [Q₁]; ring
  have hobj_ndiag : ∀ d : Fin 3 → ℝ, P.obj.quad ≠ Matrix.diagonal d := fun d h ↦ by
    simpa [P, M] using congr_fun (congr_fun h 0) 2
  have hcon0_ndiag : ∀ d : Fin 3 → ℝ, (P.con 0).quad ≠ Matrix.diagonal d := fun d h ↦ by
    simpa [P, Q₁] using congr_fun (congr_fun h 0) 1
  have hcon1_ndiag : ∀ d : Fin 3 → ℝ, (P.con 1).quad ≠ Matrix.diagonal d := fun d h ↦ by
    have h02 := congr_fun (congr_fun h 0) 2
    rw [show (P.con 1).quad 0 2 = -1 from rfl, Matrix.diagonal_apply_ne _ (by decide)] at h02
    norm_num at h02
  have hx_ne : xStar ≠ 0 := fun h ↦ by simpa [xStar] using congr_fun h 0
  have hslater : P.HasSlater := ⟨0, fun k ↦ by fin_cases k <;> simp [P, QuadFunc.eval_apply]⟩
  have hpencil : ∃ γ₁ γ₂ : ℝ,
      (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef := by
    refine ⟨1, -3, ?_⟩
    let H : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ :=
      (1 : ℝ) • (P.con 0).homogMatrix + (-3 : ℝ) • (P.con 1).homogMatrix
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
      (((P.con 0).isSymm_homogMatrix.smul 1).add ((P.con 1).isSymm_homogMatrix.smul (-3))))
      fun z hz ↦ ?_
    let x : Fin 3 → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz_eq : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
    have h0 : z ⬝ᵥ (P.con 0).homogMatrix *ᵥ z = x ⬝ᵥ Q₁ *ᵥ x + (-2) * t ^ 2 := by
      rw [hz_eq, (P.con 0).homogMatrix_def,
        Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]; simp [P]
    have h1 : z ⬝ᵥ (P.con 1).homogMatrix *ᵥ z = -(x ⬝ᵥ M *ᵥ x) + (-1) * t ^ 2 := by
      rw [hz_eq, (P.con 1).homogMatrix_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
      simp [P, Q₂, Matrix.neg_mulVec, dotProduct_neg]
    have hquad : star z ⬝ᵥ H *ᵥ z = x ⬝ᵥ Q₁ *ᵥ x + 3 * (x ⬝ᵥ M *ᵥ x) + t ^ 2 := by
      simp only [H, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, h0, h1]
      ring
    rw [hquad, hquad_Q₁ x, hquad_M x]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ t ≠ 0 := by
      by_contra! hall
      apply hz; ext (i | ⟨⟩)
      · fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2.1]
      · exact hall.2.2.2
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + t ^ 2 := by
      rcases hne with h | h | h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
          sq_nonneg t]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hxM : xStar ⬝ᵥ M *ᵥ xStar = 2 := by rw [hquad_M]; norm_num [xStar]
  have hxQ₁ : xStar ⬝ᵥ Q₁ *ᵥ xStar = 2 := by rw [hquad_Q₁]; norm_num [xStar]
  have hcon0_val : (P.con 0).eval xStar = 0 := by
    rw [QuadFunc.eval_apply]; simp only [P, Matrix.cons_val_zero, zero_dotProduct, mul_zero,
      add_zero]
    rw [hxQ₁]; norm_num
  have hfeas : P.IsFeasible xStar := fun k ↦ by
    fin_cases k <;> dsimp
    · exact le_of_eq hcon0_val
    · rw [QuadFunc.eval_apply]; simp [P, Q₂, Matrix.neg_mulVec, dotProduct_neg, hxM]; norm_num
  have hkkt : P.IsKKT xStar γ := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [γ], ?_, ?_, ?_⟩
    · have hMx : M *ᵥ xStar = ![2, 0, 1] := by
        ext i; fin_cases i <;> dsimp <;>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num [M, xStar]
      have hQx : Q₁ *ᵥ xStar = ![2, 1, 0] := by
        ext i; fin_cases i <;> dsimp <;>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num [Q₁, xStar]
      rw [Fin.sum_univ_two]
      change 2 • (M *ᵥ xStar + ![-4, -1, -1]) +
          ((1 : ℝ) • (2 • (Q₁ *ᵥ xStar + 0)) + (0 : ℝ) • (2 • (Q₂ *ᵥ xStar + 0))) = 0
      rw [hMx, hQx, zero_smul, add_zero, one_smul, add_zero]
      ext i; fin_cases i <;> [(simp; norm_num); simp; simp]
    · intro k; fin_cases k <;> dsimp <;> [(rw [hcon0_val]; simp [γ]); simp [γ]]
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr (by
        rw [Fin.sum_univ_two]; exact hM_symm.add ((hQ₁_symm.smul _).add (hM_symm.neg.smul _))))
        fun x ↦ ?_
      have hquad : star x ⬝ᵥ (P.obj.quad + ∑ k : Fin 2, γ k • (P.con k).quad) *ᵥ x =
          x ⬝ᵥ M *ᵥ x + x ⬝ᵥ Q₁ *ᵥ x := by
        rw [Fin.sum_univ_two]
        change x ⬝ᵥ (M + ((1 : ℝ) • Q₁ + (0 : ℝ) • Q₂)) *ᵥ x = _
        simp [Matrix.add_mulVec, dotProduct_add]
      rw [hquad, hquad_M x, hquad_Q₁ x]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 0),
        sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨P, xStar, hobj_ndiag, hcon0_ndiag, hcon1_ndiag, hx_ne, hslater, hpencil,
    P.isGlobalMin_of_isKKT hfeas hkkt, ⟨γ, fun h ↦ by simpa [γ] using congr_fun h 0, hkkt⟩⟩

/-- **Counterexample to requiring `γ ≠ 0` in Theorem 13**:
for the 3-variable, 2-constraint scalar QCQP minimizing `J(x) = ‖x‖²` subject to
`f₁(x) = ‖x‖² - 1 ≤ 0` and `f₂(x) = ‖x‖² - 2 ≤ 0`, Slater's condition holds at `x₀ = 0`,
Assumption 2 holds (`γ = (1, 1)`), Theorem 13's definite homogenized pencil condition holds
(`3 • H₁ + (-2) • H₂ = 1 > 0`), `x* = 0` is the unique global minimizer, `γ = 0` is the unique KKT
multiplier, and no nonzero nonnegative KKT multiplier exists. -/
theorem exists_jeyakumar_m2_zero_kkt_multiplier :
    ∃ (P : QCQP (Fin 3) (Fin 2)) (xStar : Fin 3 → ℝ),
      P.IsScalar ∧
      P.HasSlater ∧
      (∃ γ : Fin 2 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧
        (P.obj.quad + ∑ k, γ k • (P.con k).quad).PosSemidef) ∧
      (∃ γ₁ γ₂ : ℝ, (γ₁ • (P.con 0).homogMatrix + γ₂ • (P.con 1).homogMatrix).PosDef) ∧
      P.IsGlobalMin xStar ∧
      P.IsKKT xStar 0 ∧
      (∀ γ : Fin 2 → ℝ, P.IsKKT xStar γ → γ = 0) ∧
      ¬ ∃ γ : Fin 2 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧ P.IsKKT xStar γ := by
  let P : QCQP (Fin 3) (Fin 2) :=
    { obj := { quad := 1, isSymm := Matrix.isSymm_one, lin := 0, const := 0 }
      con := ![
        { quad := 1, isSymm := Matrix.isSymm_one, lin := 0, const := -1 },
        { quad := 1, isSymm := Matrix.isSymm_one, lin := 0, const := -2 }
      ] }
  have huniq : ∀ γ : Fin 2 → ℝ, P.IsKKT 0 γ → γ = 0 := fun γ hkkt ↦ by
    ext k
    have hc := hkkt.2.2.1 k
    fin_cases k <;> dsimp at hc ⊢ <;> simp [P, QuadFunc.eval_apply] at hc <;> linarith
  refine ⟨P, 0, ⟨⟨1, by simp [P]⟩, fun k ↦ ⟨1, by fin_cases k <;> simp [P]⟩⟩,
    ⟨0, fun k ↦ by fin_cases k <;> simp [P, QuadFunc.eval_apply]⟩, ?_, ?_, ?_, ?_, huniq, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h ↦ by simpa using congr_fun h 0, ?_⟩
    have hsum : P.obj.quad + ∑ k : Fin 2, (1 : ℝ) • (P.con k).quad =
        (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [Fin.sum_univ_two]
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsum]; exact Matrix.PosSemidef.one.smul (by norm_num)
  · refine ⟨3, -2, ?_⟩
    have hpencil : (3 : ℝ) • (P.con 0).homogMatrix + (-2 : ℝ) • (P.con 1).homogMatrix =
        (1 : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ) := by
      rw [(P.con 0).homogMatrix_def, (P.con 1).homogMatrix_def]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.homogQuadMatrix_inl_inl, smul_eq_mul, Matrix.one_apply]
        by_cases hij : i = j <;> [(subst hij; simp; norm_num); simp [hij]]
      · simp [P]
      · simp [P]
      · simp [P]; norm_num
    rw [hpencil]; exact Matrix.PosDef.one
  · refine ⟨fun k ↦ by fin_cases k <;> simp [P, QuadFunc.eval_apply], fun x _ ↦ ?_⟩
    simpa [P, QuadFunc.eval_apply] using dotProduct_self_star_nonneg x
  · refine ⟨fun _ ↦ le_rfl, by simp [P], fun k ↦ by fin_cases k <;> simp, ?_⟩
    simpa [P] using (Matrix.PosSemidef.one (R := ℝ) (n := Fin 3))
  · rintro ⟨γ, _, hne, hkkt⟩; exact hne (huniq γ hkkt)

end JeyakumarM2

end

end Papers.arxiv_2206_00618
