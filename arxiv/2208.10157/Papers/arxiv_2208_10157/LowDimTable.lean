module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Papers.arxiv_2208_10157.SixDimModels

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Verification of Table 1 Invariants ($\dim \le 6$, $\dim L^2 \ge 2$)

This module verifies every row (all 33 nilpotent Lie algebras of dimension at most $6$ with
$\dim L^2 \ge 2$) of **Table 1** (`\label{ta1}`, `main.tex`, lines 161--201) of A. Shamsaki and
P. Niroomand (`arXiv:2208.10157v1`), computing the exact invariant triple
$(\dim_K(L / Z(L)),\; d(L / Z(L)),\; \dim_K L^2)$ over an arbitrary field $K$ (and over fields of
characteristic $2$ for the eight characteristic-$2$ families $L^{(2)}_{6,1}, \dots, L^{(2)}_{6,8}$):

1. **Invariant predicate and stem/direct-product reduction (`Table1Row`, `table1Row_prod_abelian`,
   `table1Row_of_isStem`)**:
   Reduces decomposable algebras $T \oplus A(k)$ to their stem core $T$, and reduces every
   $n$-dimensional stem nilpotent Lie algebra $L$ with $\dim_K Z(L) = z$ and $\dim_K L^2 = m$ to
   $(n - z,\; n - m,\; m)$.
2. **Upper-triangular derived and center dimension templates**:
   Computes $\dim_K L^2$, $\dim_K Z(L)$, and `IsStem K L` uniformly across the `UpperSixAlg`
   presentations from `Papers.arxiv_2208_10157.SixDimModels`.
3. **Complete Table 1 theorems**:
   Proves `table1_row1` through `table1_row15` (covering every algebra and family listed in
   Table 1).

## Main declarations

* `Papers.arxiv_2208_10157.L6_10` .. `Papers.arxiv_2208_10157.L6_28`,
  `Papers.arxiv_2208_10157.L6_1_char2` .. `Papers.arxiv_2208_10157.L6_8_char2`.
* `Papers.arxiv_2208_10157.l6_3Char2Literal_not_isJacobi`,
  `Papers.arxiv_2208_10157.l6_3Char2Literal_jacobi_x1_x2_x3_ne_zero`.
* `Papers.arxiv_2208_10157.Table1Row`,
  `Papers.arxiv_2208_10157.table1Row_iff`,
  `Papers.arxiv_2208_10157.table1Row_prod_abelian`,
  `Papers.arxiv_2208_10157.table1Row_of_isStem`.
* `Papers.arxiv_2208_10157.table1_row1` .. `Papers.arxiv_2208_10157.table1_row15` (including
  characteristic-$2$ rows `table1_row8_char2`, `table1_row10_char2`, `table1_row11_char2`,
  `table1_row13_char2`).

## Source correspondence

* `main.tex` (`arXiv:2208.10157v1`), lines 104--146 and Table 1
  (`\label{ta1}`, lines 161--201).

## Formalization Notes

* In `main.tex`, lines 135--136, the transcribed presentation of $L^{(2)}_{6,3}(\varepsilon)$ omits
  the brackets $[x_1, x_5] = x_6$ and $[x_3, x_4] = x_6$ from Cicalò--de Graaf--Schneider
  (`\cite{G}`), causing the Jacobiator on $(x_1, x_2, x_3)$ to equal $x_6 \neq 0$
  (`l6_3Char2Literal_jacobi_x1_x2_x3_ne_zero`). Restoring those two brackets in `L6_3_char2`
  recovers a genuine nilpotent Lie algebra matching Table 1 (`table1_row10_char2`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra PaperLib.LieAlgebra

/-! ### 1. Table 1 Invariant Predicate and Stem / Abelian-Factor Reductions -/

/-- **Table 1 invariant predicate** (`\label{ta1}`, `main.tex`, lines 161--201): records the exact
triple $(\dim_K(L / Z(L)),\; d(L / Z(L)),\; \dim_K L^2) = (q, d, m)$. -/
def Table1Row (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (q d m : ℕ) : Prop :=
  Module.finrank K (L ⧸ center K L) = q ∧
    minGen K (L ⧸ center K L) = d ∧
    Module.finrank K (derivedSeries K L 1) = m

/-- Unfolding characterization of `Table1Row`. -/
theorem table1Row_iff (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (q d m : ℕ) :
    Table1Row K L q d m ↔
      Module.finrank K (L ⧸ center K L) = q ∧
        minGen K (L ⧸ center K L) = d ∧
        Module.finrank K (derivedSeries K L 1) = m := by
  rfl

/-- Adding an abelian direct factor preserves the Table 1 invariant triple `(q, d, m)`. -/
theorem table1Row_prod_abelian {K T A : Type*} [Field K]
    [LieRing T] [LieAlgebra K T] [LieRing A] [LieAlgebra K A] [IsLieAbelian A]
    {q d m : ℕ} (h : Table1Row K T q d m) :
    Table1Row K (T × A) q d m := by
  rw [table1Row_iff] at h ⊢
  exact ⟨(quotientCenterProdAbelianEquiv K T A).toLinearEquiv.finrank_eq.trans h.1,
    (minGen_congr (quotientCenterProdAbelianEquiv K T A)).trans h.2.1,
    (finrank_derived_prod_abelian K T A).trans h.2.2⟩

/-- General Table 1 computation for an `n`-dimensional stem nilpotent Lie algebra `L`: once
`finrank K (center K L) = z` and `finrank K (derivedSeries K L 1) = m`, one automatically has
`finrank K (L ⧸ center K L) = n - z` and `minGen K (L ⧸ center K L) = n - m`. -/
theorem table1Row_of_isStem {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] [IsStem K L]
    {n z m : ℕ} (hn : Module.finrank K L = n)
    (hz : Module.finrank K (center K L) = z)
    (hm : Module.finrank K (derivedSeries K L 1) = m) :
    Table1Row K L (n - z) (n - m) m := by
  rw [table1Row_iff]
  have hrn := Submodule.finrank_quotient_add_finrank (center K L).toSubmodule
  have hq_eq : Module.finrank K (L ⧸ (center K L).toSubmodule) =
      Module.finrank K (L ⧸ center K L) := rfl
  have hz_eq : Module.finrank K ↥(center K L).toSubmodule = Module.finrank K (center K L) := rfl
  have hinf : derivedSeries K L 1 ⊓ center K L = center K L :=
    inf_eq_right.mpr IsStem.center_le_derived
  have hsum := finrank_quotient_center_add_inf_eq (K := K) (L := L)
  rw [hinf, hz, hm] at hsum
  have hm_le : m ≤ n := by
    have hle := Submodule.finrank_le (derivedSeries K L 1).toSubmodule
    have hd_eq : Module.finrank K ↥(derivedSeries K L 1).toSubmodule =
        Module.finrank K (derivedSeries K L 1) := rfl
    omega
  refine ⟨by omega, by omega, hm⟩

private lemma lie_mem_derived_alg {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (a b : L) :
    ⁅a, b⁆ ∈ derivedSeries K L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)

private lemma derived_mem_ind_alg {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (P : L → Prop) {u : L} (hu : u ∈ derivedSeries K L 1)
    (hmem : ∀ a b : L, P ⁅a, b⁆) (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) (x : L), P x → P (r • x)) : P u := by
  have hu' : u ∈ (LieModule.lowerCentralSeries K L L 1).toSubmodule := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hu
    exact hu
  clear hu
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
  induction hu' using Submodule.span_induction with
  | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; exact hmem a b
  | zero => exact hzero
  | add _ _ _ _ ha hb => exact hadd _ _ ha hb
  | smul r _ _ ha => exact hsmul r _ ha

/-! ### 2. Derived and Center Dimension Templates for `UpperSixAlg` -/

namespace UpperSixAlg

section FieldHelpers

variable {K : Type*} [Field K] {S : UpperSixSpec K} [S.IsJacobi]

private lemma derived_coords_zero {u : UpperSixAlg S}
    (hu : u ∈ derivedSeries K (UpperSixAlg S) 1) : u.x1 = 0 ∧ u.x2 = 0 :=
  derived_mem_ind_alg (fun v ↦ v.x1 = 0 ∧ v.x2 = 0) hu (fun _ _ ↦ by simp) (by simp)
    (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha])

private theorem derived_eq_span_3456
    (h3 : e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h4 : e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    (∀ u : UpperSixAlg S, u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0) ∧
      Module.finrank K (derivedSeries K (UpperSixAlg S) 1) = 4 := by
  have hiff : ∀ u : UpperSixAlg S, u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
    intro u
    refine ⟨derived_coords_zero, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    have heq : u = u.x3 • e3 S + u.x4 • e4 S + u.x5 • e5 S + u.x6 • e6 S := by
      ext <;> simp [e3_def, e4_def, e5_def, e6_def, hx1, hx2]
    rw [heq]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h3) (Submodule.smul_mem _ _ h4))
      (Submodule.smul_mem _ _ h5)) (Submodule.smul_mem _ _ h6)
  refine ⟨hiff, ?_⟩
  let e : derivedSeries K (UpperSixAlg S) 1 ≃ₗ[K] (K × K) × (K × K) :=
    { toFun := fun u ↦ ((u.1.x3, u.1.x4), (u.1.x5, u.1.x6))
      invFun := fun p ↦ ⟨⟨0, 0, p.1.1, p.1.2, p.2.1, p.2.2⟩, (hiff _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hx1, hx2⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext hx1.symm hx2.symm rfl rfl rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

private theorem derived_eq_span_346
    (hc5 : S.c12_5 = 0 ∧ S.c13_5 = 0 ∧ S.c14_5 = 0 ∧ S.c23_5 = 0 ∧ S.c24_5 = 0 ∧ S.c34_5 = 0)
    (h3 : e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h4 : e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    (∀ u : UpperSixAlg S,
        u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x5 = 0) ∧
      Module.finrank K (derivedSeries K (UpperSixAlg S) 1) = 3 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x5 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x5 = 0) hu
        (fun _ _ ↦ by simp [hc5.1, hc5.2.1, hc5.2.2.1, hc5.2.2.2.1, hc5.2.2.2.2.1, hc5.2.2.2.2.2])
        (by simp) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨hx1, hx2, hx5⟩
    have heq : u = u.x3 • e3 S + u.x4 • e4 S + u.x6 • e6 S := by
      ext <;> simp [e3_def, e4_def, e6_def, hx1, hx2, hx5]
    rw [heq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h3) (Submodule.smul_mem _ _ h4))
      (Submodule.smul_mem _ _ h6)
  refine ⟨hiff, ?_⟩
  let e : derivedSeries K (UpperSixAlg S) 1 ≃ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x3, (u.1.x4, u.1.x6))
      invFun := fun p ↦ ⟨⟨0, 0, p.1, p.2.1, 0, p.2.2⟩, (hiff _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hx1, hx2, hx5⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext hx1.symm hx2.symm rfl rfl hx5.symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

private theorem derived_eq_span_356
    (hc4 : S.c12_4 = 0 ∧ S.c13_4 = 0)
    (h3 : e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    (∀ u : UpperSixAlg S,
        u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x4 = 0) ∧
      Module.finrank K (derivedSeries K (UpperSixAlg S) 1) = 3 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x4 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x4 = 0) hu
        (fun _ _ ↦ by simp [hc4.1, hc4.2]) (by simp)
        (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨hx1, hx2, hx4⟩
    have heq : u = u.x3 • e3 S + u.x5 • e5 S + u.x6 • e6 S := by
      ext <;> simp [e3_def, e5_def, e6_def, hx1, hx2, hx4]
    rw [heq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h3) (Submodule.smul_mem _ _ h5))
      (Submodule.smul_mem _ _ h6)
  refine ⟨hiff, ?_⟩
  let e : derivedSeries K (UpperSixAlg S) 1 ≃ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x3, (u.1.x5, u.1.x6))
      invFun := fun p ↦ ⟨⟨0, 0, p.1, 0, p.2.1, p.2.2⟩, (hiff _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hx1, hx2, hx4⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext hx1.symm hx2.symm rfl hx4.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

private theorem derived_eq_span_456
    (hc3 : S.c12_3 = 0)
    (h4 : e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    (∀ u : UpperSixAlg S,
        u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0) ∧
      Module.finrank K (derivedSeries K (UpperSixAlg S) 1) = 3 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0) hu
        (fun _ _ ↦ by simp [hc3]) (by simp)
        (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨hx1, hx2, hx3⟩
    have heq : u = u.x4 • e4 S + u.x5 • e5 S + u.x6 • e6 S := by
      ext <;> simp [e4_def, e5_def, e6_def, hx1, hx2, hx3]
    rw [heq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h4) (Submodule.smul_mem _ _ h5))
      (Submodule.smul_mem _ _ h6)
  refine ⟨hiff, ?_⟩
  let e : derivedSeries K (UpperSixAlg S) 1 ≃ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x4, (u.1.x5, u.1.x6))
      invFun := fun p ↦ ⟨⟨0, 0, 0, p.1, p.2.1, p.2.2⟩, (hiff _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hx1, hx2, hx3⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext hx1.symm hx2.symm hx3.symm rfl rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

private theorem derived_eq_span_56
    (hc34 : S.c12_3 = 0 ∧ S.c12_4 = 0 ∧ S.c13_4 = 0)
    (h5 : e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    (∀ u : UpperSixAlg S,
        u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0) ∧
      Module.finrank K (derivedSeries K (UpperSixAlg S) 1) = 2 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ derivedSeries K (UpperSixAlg S) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0 ∧ v.x4 = 0) hu
        (fun _ _ ↦ by simp [hc34.1, hc34.2.1, hc34.2.2]) (by simp)
        (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨hx1, hx2, hx3, hx4⟩
    have heq : u = u.x5 • e5 S + u.x6 • e6 S := by
      ext <;> simp [e5_def, e6_def, hx1, hx2, hx3, hx4]
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ h5) (Submodule.smul_mem _ _ h6)
  refine ⟨hiff, ?_⟩
  let e : derivedSeries K (UpperSixAlg S) 1 ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x5, u.1.x6)
      invFun := fun p ↦ ⟨⟨0, 0, 0, 0, p.1, p.2⟩, (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hx1, hx2, hx3, hx4⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext hx1.symm hx2.symm hx3.symm hx4.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private theorem center_eq_span_6
    (honly : ∀ u ∈ center K (UpperSixAlg S),
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0)
    (he6D : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    IsStem K (UpperSixAlg S) ∧ Module.finrank K (center K (UpperSixAlg S)) = 1 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ center K (UpperSixAlg S) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0 := by
    intro u
    refine ⟨honly u, fun ⟨h1, h2, h3, h4, h5⟩ v ↦ ?_⟩
    ext <;> simp [h1, h2, h3, h4, h5]
  have hstem : IsStem K (UpperSixAlg S) := ⟨fun u hu ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hiff u).mp hu
    have heq : u = u.x6 • e6 S := by ext <;> simp [e6_def, h1, h2, h3, h4, h5]
    rw [heq]
    exact Submodule.smul_mem _ _ he6D⟩
  let e : center K (UpperSixAlg S) ≃ₗ[K] K :=
    { toFun := fun u ↦ u.1.x6
      invFun := fun c ↦ ⟨⟨0, 0, 0, 0, 0, c⟩, (hiff _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext h1.symm h2.symm h3.symm h4.symm h5.symm rfl)
      right_inv := fun _ ↦ rfl }
  exact ⟨hstem, e.finrank_eq.trans (Module.finrank_self K)⟩

private theorem center_eq_span_56
    (hc5 : S.c15_6 = 0 ∧ S.c25_6 = 0 ∧ S.c35_6 = 0 ∧ S.c45_6 = 0)
    (honly : ∀ u ∈ center K (UpperSixAlg S), u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0)
    (he5D : e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (he6D : e6 S ∈ derivedSeries K (UpperSixAlg S) 1) :
    IsStem K (UpperSixAlg S) ∧ Module.finrank K (center K (UpperSixAlg S)) = 2 := by
  have hiff : ∀ u : UpperSixAlg S,
      u ∈ center K (UpperSixAlg S) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
    intro u
    refine ⟨honly u, fun ⟨h1, h2, h3, h4⟩ v ↦ ?_⟩
    ext <;> simp [h1, h2, h3, h4, hc5.1, hc5.2.1, hc5.2.2.1, hc5.2.2.2]
  have hstem : IsStem K (UpperSixAlg S) := ⟨fun u hu ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := (hiff u).mp hu
    have heq : u = u.x5 • e5 S + u.x6 • e6 S := by ext <;> simp [e5_def, e6_def, h1, h2, h3, h4]
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ he5D) (Submodule.smul_mem _ _ he6D)⟩
  let e : center K (UpperSixAlg S) ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x5, u.1.x6)
      invFun := fun p ↦ ⟨⟨0, 0, 0, 0, p.1, p.2⟩, (hiff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := (hiff u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext h1.symm h2.symm h3.symm h4.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  exact ⟨hstem, e.finrank_eq.trans (by simp only [Module.finrank_prod, Module.finrank_self])⟩

end FieldHelpers

end UpperSixAlg

/-! ### 3. Indecomposable 6-Dimensional Algebras `L_{6,10}`--`L_{6,28}` and Char-2 Families -/

section Specs

variable (R : Type*) [CommRing R]

/-- Structure constants for $L_{6,10}$ (`main.tex`, line 104). -/
@[expose] def l6_10Spec : UpperSixSpec R := { c12_3 := 1, c13_6 := 1, c45_6 := 1 }
/-- Structure constants for $L_{6,11}$ (`main.tex`, line 105). -/
@[expose] def l6_11Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_6 := 1, c23_6 := 1, c25_6 := 1 }
/-- Structure constants for $L_{6,12}$ (`main.tex`, line 106). -/
@[expose] def l6_12Spec : UpperSixSpec R := { c12_3 := 1, c13_4 := 1, c14_6 := 1, c25_6 := 1 }
/-- Structure constants for $L_{6,13}$ (`main.tex`, line 107). -/
@[expose] def l6_13Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_5 := 1, c24_5 := 1, c15_6 := 1, c34_6 := 1 }
/-- Structure constants for $L_{6,14}$ (`main.tex`, lines 108--109). -/
@[expose] def l6_14Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c23_5 := 1, c25_6 := 1, c34_6 := -1 }
/-- Structure constants for $L_{6,15}$ (`main.tex`, lines 110--112). -/
@[expose] def l6_15Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c23_5 := 1, c15_6 := 1, c24_6 := 1 }
/-- Structure constants for $L_{6,16}$ (`main.tex`, line 113). -/
@[expose] def l6_16Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c25_6 := 1, c34_6 := -1 }
/-- Structure constants for $L_{6,17}$ (`main.tex`, line 114). -/
@[expose] def l6_17Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c15_6 := 1, c23_6 := 1 }
/-- Structure constants for $L_{6,18}$ (`main.tex`, line 115). -/
@[expose] def l6_18Spec : UpperSixSpec R := { c12_3 := 1, c13_4 := 1, c14_5 := 1, c15_6 := 1 }
/-- Structure constants for $L_{6,19}(\varepsilon)$ (`main.tex`, lines 116--117). -/
@[expose] def l6_19Spec (ε : R) : UpperSixSpec R :=
  { c12_4 := 1, c13_5 := 1, c15_6 := 1, c24_6 := 1, c35_6 := ε }
/-- Structure constants for $L_{6,20}$ (`main.tex`, line 118). -/
@[expose] def l6_20Spec : UpperSixSpec R := { c12_4 := 1, c13_5 := 1, c15_6 := 1, c24_6 := 1 }
/-- Structure constants for $L_{6,21}(\varepsilon)$ (`main.tex`, lines 119--120). -/
@[expose] def l6_21Spec (ε : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c23_5 := 1, c14_6 := 1, c25_6 := ε }
/-- Structure constants for $L_{6,22}(\varepsilon)$ (`main.tex`, lines 121--122). -/
@[expose] def l6_22Spec (ε : R) : UpperSixSpec R :=
  { c12_5 := 1, c13_6 := 1, c24_6 := ε, c34_5 := 1 }
/-- Structure constants for $L_{6,23}$ (`main.tex`, line 123). -/
@[expose] def l6_23Spec : UpperSixSpec R := { c12_3 := 1, c13_5 := 1, c14_6 := 1, c24_5 := 1 }
/-- Structure constants for $L_{6,24}(\varepsilon)$ (`main.tex`, lines 124--125). -/
@[expose] def l6_24Spec (ε : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_5 := 1, c14_6 := ε, c23_6 := 1, c24_5 := 1 }
/-- Structure constants for $L_{6,25}$ (`main.tex`, line 126). -/
@[expose] def l6_25Spec : UpperSixSpec R := { c12_3 := 1, c13_5 := 1, c14_6 := 1 }
/-- Structure constants for $L_{6,26}$ (`main.tex`, line 127). -/
@[expose] def l6_26Spec : UpperSixSpec R := { c12_4 := 1, c13_5 := 1, c23_6 := 1 }
/-- Structure constants for $L_{6,27}$ (`main.tex`, line 128). -/
@[expose] def l6_27Spec : UpperSixSpec R := { c12_3 := 1, c13_5 := 1, c24_6 := 1 }
/-- Structure constants for $L_{6,28}$ (`main.tex`, line 129). -/
@[expose] def l6_28Spec : UpperSixSpec R := { c12_3 := 1, c13_4 := 1, c14_5 := 1, c23_6 := 1 }

/-- Structure constants for $L^{(2)}_{6,1}$ (`main.tex`, line 130). -/
@[expose] def l6_1Char2Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_5 := 1, c15_6 := 1, c24_5 := 1, c24_6 := 1, c34_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,2}$ (`main.tex`, lines 132--133). -/
@[expose] def l6_2Char2Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c15_6 := 1, c23_5 := 1, c23_6 := 1, c24_6 := 1 }
/-- Literal structure constants for $L^{(2)}_{6,3}(\varepsilon)$ as printed in `main.tex`, lines
135--136 (omitting $[x_1, x_5] = x_6$ and $[x_3, x_4] = x_6$). -/
@[expose] def l6_3Char2LiteralSpec (ε : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c23_5 := 1, c23_6 := ε, c24_6 := 1, c25_6 := 1 }
/-- Cicalò--de Graaf--Schneider structure constants for $L^{(2)}_{6,3}(\varepsilon)$ (`\cite{G}`,
restoring $[x_1, x_5] = x_6$ and $[x_3, x_4] = x_6$ to `main.tex`, lines 135--136). -/
@[expose] def l6_3Char2Spec (ε : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c15_6 := 1, c23_5 := 1, c23_6 := ε,
    c24_6 := 1, c25_6 := 1, c34_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,4}(\varepsilon)$ (`main.tex`, lines 138--139). -/
@[expose] def l6_4Char2Spec (ε : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c14_5 := 1, c23_6 := ε, c25_6 := 1, c34_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,5}$ (`main.tex`, line 141). -/
@[expose] def l6_5Char2Spec : UpperSixSpec R :=
  { c12_4 := 1, c13_5 := 1, c25_6 := 1, c34_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,6}$ (`main.tex`, line 142). -/
@[expose] def l6_6Char2Spec : UpperSixSpec R :=
  { c12_3 := 1, c13_4 := 1, c15_6 := 1, c23_5 := 1, c24_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,7}(\eta)$ (`main.tex`, lines 143--144). -/
@[expose] def l6_7Char2Spec (η : R) : UpperSixSpec R :=
  { c12_5 := 1, c13_6 := 1, c24_6 := η, c34_5 := 1, c34_6 := 1 }
/-- Structure constants for $L^{(2)}_{6,8}(\eta)$ (`main.tex`, lines 145--146). -/
@[expose] def l6_8Char2Spec (η : R) : UpperSixSpec R :=
  { c12_3 := 1, c13_5 := 1, c14_6 := η, c23_6 := 1, c24_5 := 1, c24_6 := 1 }

end Specs

section JacobiInstances

variable {R : Type*} [CommRing R]

instance instJacobi_10 : (l6_10Spec R).IsJacobi := by constructor <;> simp [l6_10Spec]
instance instJacobi_11 : (l6_11Spec R).IsJacobi := by constructor <;> simp [l6_11Spec]
instance instJacobi_12 : (l6_12Spec R).IsJacobi := by constructor <;> simp [l6_12Spec]
instance instJacobi_13 : (l6_13Spec R).IsJacobi := by constructor <;> simp [l6_13Spec]
instance instJacobi_14 : (l6_14Spec R).IsJacobi := by constructor <;> simp [l6_14Spec]
instance instJacobi_15 : (l6_15Spec R).IsJacobi := by constructor <;> simp [l6_15Spec]
instance instJacobi_16 : (l6_16Spec R).IsJacobi := by constructor <;> simp [l6_16Spec]
instance instJacobi_17 : (l6_17Spec R).IsJacobi := by constructor <;> simp [l6_17Spec]
instance instJacobi_18 : (l6_18Spec R).IsJacobi := by constructor <;> simp [l6_18Spec]
instance instJacobi_19 (ε : R) : (l6_19Spec R ε).IsJacobi := by constructor <;> simp [l6_19Spec]
instance instJacobi_20 : (l6_20Spec R).IsJacobi := by constructor <;> simp [l6_20Spec]
instance instJacobi_21 (ε : R) : (l6_21Spec R ε).IsJacobi := by constructor <;> simp [l6_21Spec]
instance instJacobi_22 (ε : R) : (l6_22Spec R ε).IsJacobi := by constructor <;> simp [l6_22Spec]
instance instJacobi_23 : (l6_23Spec R).IsJacobi := by constructor <;> simp [l6_23Spec]
instance instJacobi_24 (ε : R) : (l6_24Spec R ε).IsJacobi := by constructor <;> simp [l6_24Spec]
instance instJacobi_25 : (l6_25Spec R).IsJacobi := by constructor <;> simp [l6_25Spec]
instance instJacobi_26 : (l6_26Spec R).IsJacobi := by constructor <;> simp [l6_26Spec]
instance instJacobi_27 : (l6_27Spec R).IsJacobi := by constructor <;> simp [l6_27Spec]
instance instJacobi_28 : (l6_28Spec R).IsJacobi := by constructor <;> simp [l6_28Spec]

variable {K : Type*} [Field K] [CharP K 2]

instance instJacobi_char2_1 : (l6_1Char2Spec K).IsJacobi := by
  constructor <;> simp [l6_1Char2Spec]
instance instJacobi_char2_2 : (l6_2Char2Spec K).IsJacobi := by
  constructor <;> simp [l6_2Char2Spec]
instance instJacobi_char2_3 (ε : K) : (l6_3Char2Spec K ε).IsJacobi := by
  constructor <;> simp [l6_3Char2Spec, CharTwo.neg_eq, CharTwo.add_self_eq_zero]
instance instJacobi_char2_4 (ε : K) : (l6_4Char2Spec K ε).IsJacobi := by
  constructor <;> simp [l6_4Char2Spec, CharTwo.neg_eq, CharTwo.add_self_eq_zero]
instance instJacobi_char2_5 : (l6_5Char2Spec K).IsJacobi := by
  constructor <;> simp [l6_5Char2Spec]
instance instJacobi_char2_6 : (l6_6Char2Spec K).IsJacobi := by
  constructor <;> simp [l6_6Char2Spec]
instance instJacobi_char2_7 (η : K) : (l6_7Char2Spec K η).IsJacobi := by
  constructor <;> simp [l6_7Char2Spec]
instance instJacobi_char2_8 (η : K) : (l6_8Char2Spec K η).IsJacobi := by
  constructor <;> simp [l6_8Char2Spec]

end JacobiInstances

/-- $L_{6,10}$ (`main.tex`, line 104). -/
abbrev L6_10 (R : Type*) [CommRing R] := UpperSixAlg (l6_10Spec R)
/-- $L_{6,11}$ (`main.tex`, line 105). -/
abbrev L6_11 (R : Type*) [CommRing R] := UpperSixAlg (l6_11Spec R)
/-- $L_{6,12}$ (`main.tex`, line 106). -/
abbrev L6_12 (R : Type*) [CommRing R] := UpperSixAlg (l6_12Spec R)
/-- $L_{6,13}$ (`main.tex`, line 107). -/
abbrev L6_13 (R : Type*) [CommRing R] := UpperSixAlg (l6_13Spec R)
/-- $L_{6,14}$ (`main.tex`, lines 108--109). -/
abbrev L6_14 (R : Type*) [CommRing R] := UpperSixAlg (l6_14Spec R)
/-- $L_{6,15}$ (`main.tex`, lines 110--112). -/
abbrev L6_15 (R : Type*) [CommRing R] := UpperSixAlg (l6_15Spec R)
/-- $L_{6,16}$ (`main.tex`, line 113). -/
abbrev L6_16 (R : Type*) [CommRing R] := UpperSixAlg (l6_16Spec R)
/-- $L_{6,17}$ (`main.tex`, line 114). -/
abbrev L6_17 (R : Type*) [CommRing R] := UpperSixAlg (l6_17Spec R)
/-- $L_{6,18}$ (`main.tex`, line 115). -/
abbrev L6_18 (R : Type*) [CommRing R] := UpperSixAlg (l6_18Spec R)
/-- $L_{6,19}(\varepsilon)$ (`main.tex`, lines 116--117). -/
abbrev L6_19 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_19Spec R ε)
/-- $L_{6,20}$ (`main.tex`, line 118). -/
abbrev L6_20 (R : Type*) [CommRing R] := UpperSixAlg (l6_20Spec R)
/-- $L_{6,21}(\varepsilon)$ (`main.tex`, lines 119--120). -/
abbrev L6_21 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_21Spec R ε)
/-- $L_{6,22}(\varepsilon)$ (`main.tex`, lines 121--122). -/
abbrev L6_22 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_22Spec R ε)
/-- $L_{6,23}$ (`main.tex`, line 123). -/
abbrev L6_23 (R : Type*) [CommRing R] := UpperSixAlg (l6_23Spec R)
/-- $L_{6,24}(\varepsilon)$ (`main.tex`, lines 124--125). -/
abbrev L6_24 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_24Spec R ε)
/-- $L_{6,25}$ (`main.tex`, line 126). -/
abbrev L6_25 (R : Type*) [CommRing R] := UpperSixAlg (l6_25Spec R)
/-- $L_{6,26}$ (`main.tex`, line 127). -/
abbrev L6_26 (R : Type*) [CommRing R] := UpperSixAlg (l6_26Spec R)
/-- $L_{6,27}$ (`main.tex`, line 128). -/
abbrev L6_27 (R : Type*) [CommRing R] := UpperSixAlg (l6_27Spec R)
/-- $L_{6,28}$ (`main.tex`, line 129). -/
abbrev L6_28 (R : Type*) [CommRing R] := UpperSixAlg (l6_28Spec R)

/-- $L^{(2)}_{6,1}$ (`main.tex`, line 130; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_1_char2 (R : Type*) [CommRing R] := UpperSixAlg (l6_1Char2Spec R)
/-- $L^{(2)}_{6,2}$ (`main.tex`, lines 132--133; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_2_char2 (R : Type*) [CommRing R] := UpperSixAlg (l6_2Char2Spec R)
/-- Repaired $L^{(2)}_{6,3}(\varepsilon)$ (`main.tex`, lines 135--136, with $[x_1, x_5] = x_6$ and
$[x_3, x_4] = x_6$ restored from `\cite{G}`; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_3_char2 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_3Char2Spec R ε)
/-- $L^{(2)}_{6,4}(\varepsilon)$ (`main.tex`, lines 138--139; Lie algebra over `[Field K] [CharP K
2]`). -/
abbrev L6_4_char2 (R : Type*) [CommRing R] (ε : R) := UpperSixAlg (l6_4Char2Spec R ε)
/-- $L^{(2)}_{6,5}$ (`main.tex`, line 141; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_5_char2 (R : Type*) [CommRing R] := UpperSixAlg (l6_5Char2Spec R)
/-- $L^{(2)}_{6,6}$ (`main.tex`, line 142; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_6_char2 (R : Type*) [CommRing R] := UpperSixAlg (l6_6Char2Spec R)
/-- $L^{(2)}_{6,7}(\eta)$ (`main.tex`, lines 143--144; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_7_char2 (R : Type*) [CommRing R] (η : R) := UpperSixAlg (l6_7Char2Spec R η)
/-- $L^{(2)}_{6,8}(\eta)$ (`main.tex`, lines 145--146; Lie algebra over `[Field K] [CharP K 2]`). -/
abbrev L6_8_char2 (R : Type*) [CommRing R] (η : R) := UpperSixAlg (l6_8Char2Spec R η)

/-- **Formal discrepancy witness for the literal $L^{(2)}_{6,3}(\varepsilon)$ transcription**
(`main.tex`, lines 135--136): over any nontrivial commutative ring `R` (including every field of
characteristic `2`), `l6_3Char2LiteralSpec R ε` violates `UpperSixSpec.IsJacobi`. -/
theorem l6_3Char2Literal_not_isJacobi {R : Type*} [CommRing R] [Nontrivial R] (ε : R) :
    ¬ (l6_3Char2LiteralSpec R ε).IsJacobi := by
  intro hJ
  have h := hJ.x6_123
  simp [l6_3Char2LiteralSpec] at h

/-- **Explicit Jacobiator failure on $(x_1, x_2, x_3)$ for the literal $L^{(2)}_{6,3}(\varepsilon)$
bracket** (`main.tex`, lines 135--136): over any field `K` (including `[CharP K 2]`),
`⁅e1, ⁅e2, e3⁆⁆ - (⁅⁅e1, e2⁆, e3⁆ + ⁅e2, ⁅e1, e3⁆⁆) ≠ 0` in `UpperSixAlg (l6_3Char2LiteralSpec K
ε)`. -/
theorem l6_3Char2Literal_jacobi_x1_x2_x3_ne_zero (K : Type*) [Field K] (ε : K) :
    let S := l6_3Char2LiteralSpec K ε
    ⁅UpperSixAlg.e1 S, ⁅UpperSixAlg.e2 S, UpperSixAlg.e3 S⁆⁆ -
      (⁅⁅UpperSixAlg.e1 S, UpperSixAlg.e2 S⁆, UpperSixAlg.e3 S⁆ +
        ⁅UpperSixAlg.e2 S, ⁅UpperSixAlg.e1 S, UpperSixAlg.e3 S⁆⁆) ≠ 0 := by
  intro S h0
  have h6 : (⁅UpperSixAlg.e1 S, ⁅UpperSixAlg.e2 S, UpperSixAlg.e3 S⁆⁆ -
      (⁅⁅UpperSixAlg.e1 S, UpperSixAlg.e2 S⁆, UpperSixAlg.e3 S⁆ +
        ⁅UpperSixAlg.e2 S, ⁅UpperSixAlg.e1 S, UpperSixAlg.e3 S⁆⁆)).x6 =
      (0 : UpperSixAlg S).x6 := congrArg (fun v ↦ v.x6) h0
  rw [UpperSixAlg.sub_x6, UpperSixAlg.add_x6, UpperSixAlg.zero_x6,
    UpperSixAlg.lie_x6, UpperSixAlg.lie_x6, UpperSixAlg.lie_x6] at h6
  simp only [UpperSixAlg.lie_x2, UpperSixAlg.lie_x3, UpperSixAlg.lie_x4,
    UpperSixAlg.lie_x5] at h6
  simp [S, l6_3Char2LiteralSpec, UpperSixAlg.e1_def, UpperSixAlg.e2_def, UpperSixAlg.e3_def] at h6

/-! ### 4. Verification of All Rows of Table 1 (`\label{ta1}`, `main.tex`, lines 169--198) -/

/-- **Table 1, Row 1** (`main.tex`, line 169): $L_{4,3}, L_{5,3}, L_{6,3}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (3, 2, 2)$. -/
theorem table1_row1 (K : Type*) [Field K] :
    Table1Row K (L43 K) 3 2 2 ∧
      Table1Row K (L53 K) 3 2 2 ∧
      Table1Row K (L6_3 K) 3 2 2 := by
  have h43 : Table1Row K (L43 K) 3 2 2 :=
    ⟨L43.finrank_quotient_center_eq K, L43.minGen_quotient_center_eq K, L43.finrank_derived_eq K⟩
  have h53 : Table1Row K (L53 K) 3 2 2 := table1Row_prod_abelian h43
  exact ⟨h43, h53, table1Row_prod_abelian h53⟩

/-- **Table 1, Row 2** (`main.tex`, line 171): $L_{5,5}, L_{6,5}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 3, 2)$. -/
theorem table1_row2 (K : Type*) [Field K] :
    Table1Row K (L55 K) 4 3 2 ∧ Table1Row K (L6_5 K) 4 3 2 := by
  have h55 : Table1Row K (L55 K) 4 3 2 :=
    ⟨L55.finrank_quotient_center_eq K, L55.minGen_quotient_center_eq K, L55.finrank_derived_eq K⟩
  exact ⟨h55, table1Row_prod_abelian h55⟩

/-- **Table 1, Row 3** (`main.tex`, line 173): $L_{5,6}, L_{5,7}, L_{6,6}, L_{6,7}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 2, 3)$. -/
theorem table1_row3 (K : Type*) [Field K] :
    Table1Row K (L56 K) 4 2 3 ∧ Table1Row K (L57 K) 4 2 3 ∧
      Table1Row K (L6_6 K) 4 2 3 ∧ Table1Row K (L6_7 K) 4 2 3 := by
  have h56 : Table1Row K (L56 K) 4 2 3 :=
    ⟨L56.finrank_quotient_center_eq K, L56.minGen_quotient_center_eq K, L56.finrank_derived_eq K⟩
  have h57 : Table1Row K (L57 K) 4 2 3 :=
    ⟨L57.finrank_quotient_center_eq K, L57.minGen_quotient_center_eq K, L57.finrank_derived_eq K⟩
  exact ⟨h56, h57, table1Row_prod_abelian h56, table1Row_prod_abelian h57⟩

/-- **Table 1, Row 4** (`main.tex`, line 175): $L_{5,8}, L_{6,8}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (3, 3, 2)$. -/
theorem table1_row4 (K : Type*) [Field K] :
    Table1Row K (L58 K) 3 3 2 ∧ Table1Row K (L6_8 K) 3 3 2 := by
  have hD : ∀ u : L58 K, u ∈ derivedSeries K (L58 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v : L58 K ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x3 = 0) hu
        (fun _ _ ↦ by simp) (by simp)
        (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨h1, h2, h3⟩
    have heq : u = u.x4 • ⁅(⟨1, 0, 0, 0, 0⟩ : L58 K), ⟨0, 1, 0, 0, 0⟩⁆ +
        u.x5 • ⁅(⟨1, 0, 0, 0, 0⟩ : L58 K), ⟨0, 0, 1, 0, 0⟩⁆ := by
      ext <;> simp [h1, h2, h3]
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ (lie_mem_derived_alg _ _))
      (Submodule.smul_mem _ _ (lie_mem_derived_alg _ _))
  have hZ : ∀ u : L58 K, u ∈ center K (L58 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u
    refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ v ↦ by ext <;> simp [h1, h2, h3]⟩
    · simpa using congrArg L58.x4 (hu ⟨0, 1, 0, 0, 0⟩)
    · simpa using congrArg L58.x4 (hu ⟨1, 0, 0, 0, 0⟩)
    · simpa using congrArg L58.x5 (hu ⟨1, 0, 0, 0, 0⟩)
  have hStem : IsStem K (L58 K) := ⟨fun u hu ↦ (hD u).mpr ((hZ u).mp hu)⟩
  let eD : derivedSeries K (L58 K) 1 ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x4, u.1.x5)
      invFun := fun p ↦ ⟨⟨0, 0, 0, p.1, p.2⟩, (hD _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3⟩ := (hD u.1).mp u.2
        exact Subtype.ext (L58.ext h1.symm h2.symm h3.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  let eZ : center K (L58 K) ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x4, u.1.x5)
      invFun := fun p ↦ ⟨⟨0, 0, 0, p.1, p.2⟩, (hZ _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3⟩ := (hZ u.1).mp u.2
        exact Subtype.ext (L58.ext h1.symm h2.symm h3.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  have hfr : Module.finrank K (L58 K) = 5 := by
    rw [(L58.toProdLinearEquiv K).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_self]
  have hfrD : Module.finrank K (derivedSeries K (L58 K) 1) = 2 := by
    rw [eD.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfrZ : Module.finrank K (center K (L58 K)) = 2 := by
    rw [eZ.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h58 := @table1Row_of_isStem K (L58 K) _ _ _ _ _ hStem 5 2 2 hfr hfrZ hfrD
  exact ⟨h58, table1Row_prod_abelian h58⟩

/-- **Table 1, Row 5** (`main.tex`, line 177): $L_{5,9}, L_{6,9}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (3, 2, 3)$. -/
theorem table1_row5 (K : Type*) [Field K] :
    Table1Row K (L59 K) 3 2 3 ∧ Table1Row K (L6_9 K) 3 2 3 := by
  have hD : ∀ u : L59 K, u ∈ derivedSeries K (L59 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
    intro u
    refine ⟨fun hu ↦ derived_mem_ind_alg (fun v : L59 K ↦ v.x1 = 0 ∧ v.x2 = 0) hu
        (fun _ _ ↦ by simp) (by simp)
        (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨h1, h2⟩
    have heq : u = u.x3 • ⁅(⟨1, 0, 0, 0, 0⟩ : L59 K), ⟨0, 1, 0, 0, 0⟩⁆ +
        u.x4 • ⁅(⟨1, 0, 0, 0, 0⟩ : L59 K), ⟨0, 0, 1, 0, 0⟩⁆ +
        u.x5 • ⁅(⟨0, 1, 0, 0, 0⟩ : L59 K), ⟨0, 0, 1, 0, 0⟩⁆ := by
      ext <;> simp [h1, h2]
    rw [heq]
    exact add_mem
      (add_mem (Submodule.smul_mem _ _ (lie_mem_derived_alg _ _))
        (Submodule.smul_mem _ _ (lie_mem_derived_alg _ _)))
      (Submodule.smul_mem _ _ (lie_mem_derived_alg _ _))
  have hZ : ∀ u : L59 K, u ∈ center K (L59 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u
    refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ v ↦ by ext <;> simp [h1, h2, h3]⟩
    · simpa using congrArg L59.x3 (hu ⟨0, 1, 0, 0, 0⟩)
    · simpa using congrArg L59.x3 (hu ⟨1, 0, 0, 0, 0⟩)
    · simpa using congrArg L59.x4 (hu ⟨1, 0, 0, 0, 0⟩)
  have hStem : IsStem K (L59 K) := ⟨fun u hu ↦ by
    obtain ⟨h1, h2, -⟩ := (hZ u).mp hu
    exact (hD u).mpr ⟨h1, h2⟩⟩
  let eD : derivedSeries K (L59 K) 1 ≃ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x3, (u.1.x4, u.1.x5))
      invFun := fun p ↦ ⟨⟨0, 0, p.1, p.2.1, p.2.2⟩, (hD _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2⟩ := (hD u.1).mp u.2
        exact Subtype.ext (L59.ext h1.symm h2.symm rfl rfl rfl)
      right_inv := fun _ ↦ rfl }
  let eZ : center K (L59 K) ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x4, u.1.x5)
      invFun := fun p ↦ ⟨⟨0, 0, 0, p.1, p.2⟩, (hZ _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3⟩ := (hZ u.1).mp u.2
        exact Subtype.ext (L59.ext h1.symm h2.symm h3.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  have hfr : Module.finrank K (L59 K) = 5 := by
    rw [(L59.toProdLinearEquiv K).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_self]
  have hfrD : Module.finrank K (derivedSeries K (L59 K) 1) = 3 := by
    rw [eD.finrank_eq]; simp only [Module.finrank_prod, Module.finrank_self]
  have hfrZ : Module.finrank K (center K (L59 K)) = 2 := by
    rw [eZ.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h59 := @table1Row_of_isStem K (L59 K) _ _ _ _ _ hStem 5 2 3 hfr hfrZ hfrD
  exact ⟨h59, table1Row_prod_abelian h59⟩

section Table1Helpers

variable {K : Type*} [Field K] {S : UpperSixSpec K} [S.IsJacobi]

private lemma center_x3 {u : UpperSixAlg S} (hu : u ∈ center K (UpperSixAlg S))
    (v : UpperSixAlg S) : S.c12_3 * (v.x1 * u.x2 - u.x1 * v.x2) = 0 := by
  simpa using congrArg UpperSixAlg.x3 (hu v)

private lemma center_x4 {u : UpperSixAlg S} (hu : u ∈ center K (UpperSixAlg S))
    (v : UpperSixAlg S) :
    S.c12_4 * (v.x1 * u.x2 - u.x1 * v.x2) +
      S.c13_4 * (v.x1 * u.x3 - u.x1 * v.x3) = 0 := by
  simpa using congrArg UpperSixAlg.x4 (hu v)

private lemma center_x5 {u : UpperSixAlg S} (hu : u ∈ center K (UpperSixAlg S))
    (v : UpperSixAlg S) :
    S.c12_5 * (v.x1 * u.x2 - u.x1 * v.x2) +
      S.c13_5 * (v.x1 * u.x3 - u.x1 * v.x3) + S.c14_5 * (v.x1 * u.x4 - u.x1 * v.x4) +
      S.c23_5 * (v.x2 * u.x3 - u.x2 * v.x3) + S.c24_5 * (v.x2 * u.x4 - u.x2 * v.x4) +
      S.c34_5 * (v.x3 * u.x4 - u.x3 * v.x4) = 0 := by
  simpa using congrArg UpperSixAlg.x5 (hu v)

private lemma center_x6 {u : UpperSixAlg S} (hu : u ∈ center K (UpperSixAlg S))
    (v : UpperSixAlg S) :
    S.c13_6 * (v.x1 * u.x3 - u.x1 * v.x3) +
      S.c14_6 * (v.x1 * u.x4 - u.x1 * v.x4) + S.c15_6 * (v.x1 * u.x5 - u.x1 * v.x5) +
      S.c23_6 * (v.x2 * u.x3 - u.x2 * v.x3) + S.c24_6 * (v.x2 * u.x4 - u.x2 * v.x4) +
      S.c25_6 * (v.x2 * u.x5 - u.x2 * v.x5) + S.c34_6 * (v.x3 * u.x4 - u.x3 * v.x4) +
      S.c35_6 * (v.x3 * u.x5 - u.x3 * v.x5) + S.c45_6 * (v.x4 * u.x5 - u.x4 * v.x5) = 0 := by
  simpa using congrArg UpperSixAlg.x6 (hu v)

private lemma e3_mem_of_c12 (h1 : S.c12_3 = 1) (h2 : S.c12_4 = 0) (h3 : S.c12_5 = 0) :
    UpperSixAlg.e3 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e2 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e2 S⁆ = UpperSixAlg.e3 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e2_def, UpperSixAlg.e3_def, h1, h2, h3]
  rwa [heq] at h

private lemma e4_mem_of_c13 (h1 : S.c13_4 = 1) (h2 : S.c13_5 = 0) (h3 : S.c13_6 = 0) :
    UpperSixAlg.e4 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e3 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e3 S⁆ = UpperSixAlg.e4 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e3_def, UpperSixAlg.e4_def, h1, h2, h3]
  rwa [heq] at h

private lemma e4_mem_of_c12 (h1 : S.c12_3 = 0) (h2 : S.c12_4 = 1) (h3 : S.c12_5 = 0) :
    UpperSixAlg.e4 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e2 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e2 S⁆ = UpperSixAlg.e4 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e2_def, UpperSixAlg.e4_def, h1, h2, h3]
  rwa [heq] at h

private lemma e5_mem_of_c14 (h1 : S.c14_5 = 1) (h2 : S.c14_6 = 0) :
    UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e4 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e4 S⁆ = UpperSixAlg.e5 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e4_def, UpperSixAlg.e5_def, h1, h2]
  rwa [heq] at h

private lemma e5_mem_of_c13 (h1 : S.c13_4 = 0) (h2 : S.c13_5 = 1) (h3 : S.c13_6 = 0) :
    UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e3 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e3 S⁆ = UpperSixAlg.e5 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e3_def, UpperSixAlg.e5_def, h1, h2, h3]
  rwa [heq] at h

private lemma e5_mem_of_c23 (h1 : S.c23_5 = 1) (h2 : S.c23_6 = 0) :
    UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e2 S) (UpperSixAlg.e3 S)
  have heq : ⁅UpperSixAlg.e2 S, UpperSixAlg.e3 S⁆ = UpperSixAlg.e5 S := by
    ext <;> simp [UpperSixAlg.e2_def, UpperSixAlg.e3_def, UpperSixAlg.e5_def, h1, h2]
  rwa [heq] at h

private lemma e5_mem_of_c12 (h1 : S.c12_3 = 0) (h2 : S.c12_4 = 0) (h3 : S.c12_5 = 1) :
    UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e2 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e2 S⁆ = UpperSixAlg.e5 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e2_def, UpperSixAlg.e5_def, h1, h2, h3]
  rwa [heq] at h

private lemma e6_mem_of_c15 (h1 : S.c15_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e5 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e5 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e5_def, UpperSixAlg.e6_def, h1]
  rwa [heq] at h

private lemma e6_mem_of_c25 (h1 : S.c25_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e2 S) (UpperSixAlg.e5 S)
  have heq : ⁅UpperSixAlg.e2 S, UpperSixAlg.e5 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e2_def, UpperSixAlg.e5_def, UpperSixAlg.e6_def, h1]
  rwa [heq] at h

private lemma e6_mem_of_c14 (h1 : S.c14_5 = 0) (h2 : S.c14_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e4 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e4 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e4_def, UpperSixAlg.e6_def, h1, h2]
  rwa [heq] at h

private lemma e6_mem_of_c13 (h1 : S.c13_4 = 0) (h2 : S.c13_5 = 0) (h3 : S.c13_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e1 S) (UpperSixAlg.e3 S)
  have heq : ⁅UpperSixAlg.e1 S, UpperSixAlg.e3 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e1_def, UpperSixAlg.e3_def, UpperSixAlg.e6_def, h1, h2, h3]
  rwa [heq] at h

private lemma e6_mem_of_c23 (h1 : S.c23_5 = 0) (h2 : S.c23_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e2 S) (UpperSixAlg.e3 S)
  have heq : ⁅UpperSixAlg.e2 S, UpperSixAlg.e3 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e2_def, UpperSixAlg.e3_def, UpperSixAlg.e6_def, h1, h2]
  rwa [heq] at h

private lemma e6_mem_of_c24 (h1 : S.c24_5 = 0) (h2 : S.c24_6 = 1) :
    UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1 := by
  have h := lie_mem_derived_alg (K := K) (UpperSixAlg.e2 S) (UpperSixAlg.e4 S)
  have heq : ⁅UpperSixAlg.e2 S, UpperSixAlg.e4 S⁆ = UpperSixAlg.e6 S := by
    ext <;> simp [UpperSixAlg.e2_def, UpperSixAlg.e4_def, UpperSixAlg.e6_def, h1, h2]
  rwa [heq] at h

private lemma table1_z1_m3_346 (hc5 : S.c12_5 = 0 ∧ S.c13_5 = 0 ∧ S.c14_5 = 0 ∧
      S.c23_5 = 0 ∧ S.c24_5 = 0 ∧ S.c34_5 = 0)
    (h3 : UpperSixAlg.e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h4 : UpperSixAlg.e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S),
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0) :
    Table1Row K (UpperSixAlg S) 5 3 3 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_6 hz h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 1 3 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_346 hc5 h3 h4 h6).2

private lemma table1_z1_m3_356 (hc4 : S.c12_4 = 0 ∧ S.c13_4 = 0)
    (h3 : UpperSixAlg.e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S),
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0) :
    Table1Row K (UpperSixAlg S) 5 3 3 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_6 hz h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 1 3 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_356 hc4 h3 h5 h6).2

private lemma table1_z1_m3_456 (hc3 : S.c12_3 = 0)
    (h4 : UpperSixAlg.e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S),
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0) :
    Table1Row K (UpperSixAlg S) 5 3 3 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_6 hz h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 1 3 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_456 hc3 h4 h5 h6).2

private lemma table1_z1_m4
    (h3 : UpperSixAlg.e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h4 : UpperSixAlg.e4 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S),
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0) :
    Table1Row K (UpperSixAlg S) 5 2 4 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_6 hz h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 1 4 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_3456 h3 h4 h5 h6).2

private lemma table1_z2_m2 (hc34 : S.c12_3 = 0 ∧ S.c12_4 = 0 ∧ S.c13_4 = 0)
    (hc5 : S.c15_6 = 0 ∧ S.c25_6 = 0 ∧ S.c35_6 = 0 ∧ S.c45_6 = 0)
    (h5 : UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S), u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0) :
    Table1Row K (UpperSixAlg S) 4 4 2 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_56 hc5 hz h5 h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 2 2 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_56 hc34 h5 h6).2

private lemma table1_z2_m3_356 (hc4 : S.c12_4 = 0 ∧ S.c13_4 = 0)
    (hc5 : S.c15_6 = 0 ∧ S.c25_6 = 0 ∧ S.c35_6 = 0 ∧ S.c45_6 = 0)
    (h3 : UpperSixAlg.e3 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h5 : UpperSixAlg.e5 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (h6 : UpperSixAlg.e6 S ∈ derivedSeries K (UpperSixAlg S) 1)
    (hz : ∀ u ∈ center K (UpperSixAlg S), u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0) :
    Table1Row K (UpperSixAlg S) 4 3 3 := by
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_56 hc5 hz h5 h6
  exact @table1Row_of_isStem K (UpperSixAlg S) _ _ _ _ _ hStem 6 2 3 (UpperSixAlg.finrank_eq S)
    hfrZ (UpperSixAlg.derived_eq_span_356 hc4 h3 h5 h6).2

private lemma z1_of_chain14 (hc12 : S.c12_3 = 1) (hc13 : S.c13_4 = 1) (hc14 : S.c14_5 = 1)
    {u : UpperSixAlg S} (hu : u ∈ center K (UpperSixAlg S))
    (hx5 : u.x5 = 0) :
    u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0 := by
  have hx1 : u.x1 = 0 := by simpa [UpperSixAlg.e2_def, hc12] using center_x3 hu (UpperSixAlg.e2 S)
  have hx2 : u.x2 = 0 := by simpa [UpperSixAlg.e1_def, hc12] using center_x3 hu (UpperSixAlg.e1 S)
  have hx3 : u.x3 = 0 := by
    simpa [UpperSixAlg.e1_def, hc13, hx2] using center_x4 hu (UpperSixAlg.e1 S)
  have hx4 : u.x4 = 0 := by
    simpa [UpperSixAlg.e1_def, hc14, hx2, hx3] using center_x5 hu (UpperSixAlg.e1 S)
  exact ⟨hx1, hx2, hx3, hx4, hx5⟩

end Table1Helpers

/-- **Table 1, Row 6** (`main.tex`, line 179): $L_{6,10}$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (5, 4, 2)$. -/
theorem table1_row6 (K : Type*) [Field K] : Table1Row K (L6_10 K) 5 4 2 := by
  let S := l6_10Spec K
  have he3 : UpperSixAlg.e3 S ∈ derivedSeries K (L6_10 K) 1 :=
    e3_mem_of_c12 (K := K) (S := S) rfl rfl rfl
  have he6 : UpperSixAlg.e6 S ∈ derivedSeries K (L6_10 K) 1 :=
    e6_mem_of_c13 (K := K) (S := S) rfl rfl rfl
  have hD : ∀ u : L6_10 K,
      u ∈ derivedSeries K (L6_10 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x4 = 0 ∧ u.x5 = 0 := by
    intro u
    refine ⟨fun hu ↦
        derived_mem_ind_alg (fun v : L6_10 K ↦ v.x1 = 0 ∧ v.x2 = 0 ∧ v.x4 = 0 ∧ v.x5 = 0) hu
          (fun _ _ ↦ by
            simp only [UpperSixAlg.lie_x1, UpperSixAlg.lie_x2, UpperSixAlg.lie_x4,
              UpperSixAlg.lie_x5]
            simp [l6_10Spec])
          (by simp)
          (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]), ?_⟩
    rintro ⟨h1, h2, h4, h5⟩
    have heq : u = u.x3 • UpperSixAlg.e3 S + u.x6 • UpperSixAlg.e6 S := by
      ext <;> simp [UpperSixAlg.e3_def, UpperSixAlg.e6_def, h1, h2, h4, h5]
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ he3) (Submodule.smul_mem _ _ he6)
  let eD : derivedSeries K (L6_10 K) 1 ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x3, u.1.x6)
      invFun := fun p ↦ ⟨⟨0, 0, p.1, 0, 0, p.2⟩, (hD _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h4, h5⟩ := (hD u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext h1.symm h2.symm rfl h4.symm h5.symm rfl)
      right_inv := fun _ ↦ rfl }
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_6 (S := S) (fun u hu ↦
    ⟨by simpa [S, l6_10Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 S),
     by simpa [S, l6_10Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 S),
     by simpa [S, l6_10Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 S),
     by simpa [S, l6_10Spec, UpperSixAlg.e5_def] using center_x6 hu (UpperSixAlg.e5 S),
     by simpa [S, l6_10Spec, UpperSixAlg.e4_def] using center_x6 hu (UpperSixAlg.e4 S)⟩) he6
  exact @table1Row_of_isStem K (L6_10 K) _ _ _ _ _ hStem 6 1 2 (UpperSixAlg.finrank_eq S) hfrZ
    (eD.finrank_eq.trans (by simp only [Module.finrank_prod, Module.finrank_self]))

/-- **Table 1, Row 7** (`main.tex`, line 181): $L_{6,11}, L_{6,12}, L_{6,13},
L_{6,19}(\varepsilon)$ (including every $\varepsilon \neq 0$), and $L_{6,20}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (5, 3, 3)$. -/
theorem table1_row7 (K : Type*) [Field K] (ε : K) :
    Table1Row K (L6_11 K) 5 3 3 ∧ Table1Row K (L6_12 K) 5 3 3 ∧
      Table1Row K (L6_13 K) 5 3 3 ∧ Table1Row K (L6_19 K ε) 5 3 3 ∧
      Table1Row K (L6_20 K) 5 3 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine table1_z1_m3_346 (by simp [l6_11Spec]) (e3_mem_of_c12 rfl rfl rfl)
      (e4_mem_of_c13 rfl rfl rfl) (e6_mem_of_c14 rfl rfl) fun u hu ↦ ?_
    have hx3 : u.x3 = 0 := by
      simpa [l6_11Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _)
    exact ⟨by simpa [l6_11Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_11Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _), hx3,
      by simpa [l6_11Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _),
      by simpa [l6_11Spec, UpperSixAlg.e2_def, hx3] using center_x6 hu (UpperSixAlg.e2 _)⟩
  · refine table1_z1_m3_346 (by simp [l6_12Spec]) (e3_mem_of_c12 rfl rfl rfl)
      (e4_mem_of_c13 rfl rfl rfl) (e6_mem_of_c14 rfl rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_12Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_12Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_12Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_12Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _),
      by simpa [l6_12Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)⟩
  · refine table1_z1_m3_356 (by simp [l6_13Spec]) (e3_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_13Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_13Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_13Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_13Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _),
      by simpa [l6_13Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩
  · refine table1_z1_m3_456 rfl (e4_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_19Spec, UpperSixAlg.e2_def] using center_x4 hu (UpperSixAlg.e2 _),
      by simpa [l6_19Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_19Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_19Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _),
      by simpa [l6_19Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩
  · refine table1_z1_m3_456 rfl (e4_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_20Spec, UpperSixAlg.e2_def] using center_x4 hu (UpperSixAlg.e2 _),
      by simpa [l6_20Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_20Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_20Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _),
      by simpa [l6_20Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩

/-- **Table 1, Row 8** (`main.tex`, line 183): characteristic-$2$ algebras $L^{(2)}_{6,1}$ and
$L^{(2)}_{6,5}$ have $(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (5, 3, 3)$. -/
theorem table1_row8_char2 (K : Type*) [Field K] :
    Table1Row K (L6_1_char2 K) 5 3 3 ∧ Table1Row K (L6_5_char2 K) 5 3 3 := by
  refine ⟨?_, ?_⟩
  · refine table1_z1_m3_356 (by simp [l6_1Char2Spec]) (e3_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_1Char2Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_1Char2Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_1Char2Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_1Char2Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _),
      by simpa [l6_1Char2Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩
  · refine table1_z1_m3_456 rfl (e4_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c25 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_5Char2Spec, UpperSixAlg.e2_def] using center_x4 hu (UpperSixAlg.e2 _),
      by simpa [l6_5Char2Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_5Char2Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_5Char2Spec, UpperSixAlg.e3_def] using center_x6 hu (UpperSixAlg.e3 _),
      by simpa [l6_5Char2Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)⟩

/-- **Table 1, Row 9** (`main.tex`, line 185): $L_{6,14}, L_{6,15}, L_{6,16}, L_{6,17}, L_{6,18}$,
and $L_{6,21}(\varepsilon)$ ($\varepsilon \neq 0$) have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (5, 2, 4)$. -/
theorem table1_row9 (K : Type*) [Field K] {ε : K} (hε : ε ≠ 0) :
    Table1Row K (L6_14 K) 5 2 4 ∧ Table1Row K (L6_15 K) 5 2 4 ∧
      Table1Row K (L6_16 K) 5 2 4 ∧ Table1Row K (L6_17 K) 5 2 4 ∧
      Table1Row K (L6_18 K) 5 2 4 ∧ Table1Row K (L6_21 K ε) 5 2 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c25 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_14Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_15Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c25 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_16Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_17Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_18Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c23 rfl rfl) (e6_mem_of_c14 rfl rfl) fun u hu ↦ ?_
    have hx5 : ε * u.x5 = 0 := by
      simpa [l6_21Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)
    exact ⟨by simpa [l6_21Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_21Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_21Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_21Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _),
      (mul_eq_zero.mp hx5).resolve_left hε⟩

/-- **Table 1, Row 10** (`main.tex`, line 187): characteristic-$2$ algebras $L^{(2)}_{6,2}$,
$L^{(2)}_{6,3}(\varepsilon)$ (repaired), $L^{(2)}_{6,4}(\varepsilon)$, and $L^{(2)}_{6,6}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (5, 2, 4)$. -/
theorem table1_row10_char2 (K : Type*) [Field K] [CharP K 2] (ε : K) :
    Table1Row K (L6_2_char2 K) 5 2 4 ∧ Table1Row K (L6_3_char2 K ε) 5 2 4 ∧
      Table1Row K (L6_4_char2 K ε) 5 2 4 ∧ Table1Row K (L6_6_char2 K) 5 2 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_2Char2Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    simpa [l6_3Char2Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c14 rfl rfl) (e6_mem_of_c25 rfl) fun u hu ↦ z1_of_chain14 rfl rfl rfl hu ?_
    have hx3 : u.x3 = 0 := by
      simpa [l6_4Char2Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _)
    simpa [l6_4Char2Spec, UpperSixAlg.e2_def, hx3] using center_x6 hu (UpperSixAlg.e2 _)
  · refine table1_z1_m4 (e3_mem_of_c12 rfl rfl rfl) (e4_mem_of_c13 rfl rfl rfl)
      (e5_mem_of_c23 rfl rfl) (e6_mem_of_c15 rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_6Char2Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_6Char2Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_6Char2Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 _),
      by simpa [l6_6Char2Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _),
      by simpa [l6_6Char2Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩

/-- **Table 1, Row 11** (`main.tex`, line 189): $L_{6,22}(\varepsilon)$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 4, 2)$. -/
theorem table1_row11 (K : Type*) [Field K] (ε : K) :
    Table1Row K (L6_22 K ε) 4 4 2 := by
  refine table1_z2_m2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e5_mem_of_c12 rfl rfl rfl)
    (e6_mem_of_c13 rfl rfl rfl) fun u hu ↦ ?_
  exact ⟨by simpa [l6_22Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _),
    by simpa [l6_22Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
    by simpa [l6_22Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _),
    by simpa [l6_22Spec, UpperSixAlg.e3_def] using center_x5 hu (UpperSixAlg.e3 _)⟩

/-- **Table 1, Row 11 (char 2)** (`main.tex`, line 189): $L^{(2)}_{6,7}(\eta)$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 4, 2)$. -/
theorem table1_row11_char2 (K : Type*) [Field K] (η : K) :
    Table1Row K (L6_7_char2 K η) 4 4 2 := by
  refine table1_z2_m2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e5_mem_of_c12 rfl rfl rfl)
    (e6_mem_of_c13 rfl rfl rfl) fun u hu ↦ ?_
  exact ⟨by simpa [l6_7Char2Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _),
    by simpa [l6_7Char2Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
    by simpa [l6_7Char2Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _),
    by simpa [l6_7Char2Spec, UpperSixAlg.e3_def] using center_x5 hu (UpperSixAlg.e3 _)⟩

/-- **Table 1, Row 12** (`main.tex`, line 191): $L_{6,23}, L_{6,24}(\varepsilon), L_{6,25}$ have
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 3, 3)$. -/
theorem table1_row12 (K : Type*) [Field K] (ε : K) :
    Table1Row K (L6_23 K) 4 3 3 ∧ Table1Row K (L6_24 K ε) 4 3 3 ∧ Table1Row K (L6_25 K) 4 3 3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine table1_z2_m3_356 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e3_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c14 rfl rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_23Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_23Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_23Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_23Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩
  · refine table1_z2_m3_356 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e3_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c23 rfl rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_24Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_24Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_24Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_24Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _)⟩
  · refine table1_z2_m3_356 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e3_mem_of_c12 rfl rfl rfl)
      (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c14 rfl rfl) fun u hu ↦ ?_
    exact ⟨by simpa [l6_25Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
      by simpa [l6_25Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
      by simpa [l6_25Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
      by simpa [l6_25Spec, UpperSixAlg.e1_def] using center_x6 hu (UpperSixAlg.e1 _)⟩

/-- **Table 1, Row 13** (`main.tex`, line 193): $L_{6,27}$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 3, 3)$. -/
theorem table1_row13 (K : Type*) [Field K] : Table1Row K (L6_27 K) 4 3 3 := by
  refine table1_z2_m3_356 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e3_mem_of_c12 rfl rfl rfl)
    (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c24 rfl rfl) fun u hu ↦ ?_
  exact ⟨by simpa [l6_27Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
    by simpa [l6_27Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
    by simpa [l6_27Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
    by simpa [l6_27Spec, UpperSixAlg.e2_def] using center_x6 hu (UpperSixAlg.e2 _)⟩

/-- **Table 1, Row 13 (char 2)** (`main.tex`, line 193): $L^{(2)}_{6,8}(\eta)$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 3, 3)$. -/
theorem table1_row13_char2 (K : Type*) [Field K] (η : K) :
    Table1Row K (L6_8_char2 K η) 4 3 3 := by
  refine table1_z2_m3_356 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (e3_mem_of_c12 rfl rfl rfl)
    (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c23 rfl rfl) fun u hu ↦ ?_
  exact ⟨by simpa [l6_8Char2Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 _),
    by simpa [l6_8Char2Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 _),
    by simpa [l6_8Char2Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 _),
    by simpa [l6_8Char2Spec, UpperSixAlg.e2_def] using center_x5 hu (UpperSixAlg.e2 _)⟩

/-- **Table 1, Row 14** (`main.tex`, line 195): $L_{6,26}$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (3, 3, 3)$. -/
theorem table1_row14 (K : Type*) [Field K] : Table1Row K (L6_26 K) 3 3 3 := by
  let S := l6_26Spec K
  obtain ⟨hD, hfrD⟩ := UpperSixAlg.derived_eq_span_456 (S := S) rfl (e4_mem_of_c12 rfl rfl rfl)
    (e5_mem_of_c13 rfl rfl rfl) (e6_mem_of_c23 rfl rfl)
  have hZ : ∀ u : L6_26 K, u ∈ center K (L6_26 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u
    refine ⟨fun hu ↦ ?_, fun ⟨h1, h2, h3⟩ v ↦ by
      ext <;>
        simp only [UpperSixAlg.lie_x1, UpperSixAlg.lie_x2, UpperSixAlg.lie_x3, UpperSixAlg.lie_x4,
          UpperSixAlg.lie_x5, UpperSixAlg.lie_x6, UpperSixAlg.zero_x1, UpperSixAlg.zero_x2,
          UpperSixAlg.zero_x3, UpperSixAlg.zero_x4, UpperSixAlg.zero_x5, UpperSixAlg.zero_x6] <;>
        simp [l6_26Spec, h1, h2, h3]⟩
    exact ⟨by simpa [S, l6_26Spec, UpperSixAlg.e2_def] using center_x4 hu (UpperSixAlg.e2 S),
      by simpa [S, l6_26Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 S),
      by simpa [S, l6_26Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 S)⟩
  have hStem : IsStem K (L6_26 K) := ⟨fun u hu ↦ (hD u).mpr ((hZ u).mp hu)⟩
  let eZ : center K (L6_26 K) ≃ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x4, (u.1.x5, u.1.x6))
      invFun := fun p ↦ ⟨⟨0, 0, 0, p.1, p.2.1, p.2.2⟩, (hZ _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3⟩ := (hZ u.1).mp u.2
        exact Subtype.ext (UpperSixAlg.ext h1.symm h2.symm h3.symm rfl rfl rfl)
      right_inv := fun _ ↦ rfl }
  have hfrZ : Module.finrank K (center K (L6_26 K)) = 3 := by
    rw [eZ.finrank_eq]; simp only [Module.finrank_prod, Module.finrank_self]
  exact @table1Row_of_isStem K (L6_26 K) _ _ _ _ _ hStem 6 3 3 (UpperSixAlg.finrank_eq S) hfrZ hfrD

/-- **Table 1, Row 15** (`main.tex`, line 197): $L_{6,28}$ has
$(\dim(L/Z(L)), d(L/Z(L)), \dim L^2) = (4, 2, 4)$. -/
theorem table1_row15 (K : Type*) [Field K] : Table1Row K (L6_28 K) 4 2 4 := by
  let S := l6_28Spec K
  have he3 := e3_mem_of_c12 (K := K) (S := S) rfl rfl rfl
  have he4 := e4_mem_of_c13 (K := K) (S := S) rfl rfl rfl
  have he5 := e5_mem_of_c14 (K := K) (S := S) rfl rfl
  have he6 := e6_mem_of_c23 (K := K) (S := S) rfl rfl
  have hfrD := (UpperSixAlg.derived_eq_span_3456 he3 he4 he5 he6).2
  obtain ⟨hStem, hfrZ⟩ := UpperSixAlg.center_eq_span_56 ⟨rfl, rfl, rfl, rfl⟩ (fun u hu ↦ by
    exact ⟨by simpa [S, l6_28Spec, UpperSixAlg.e2_def] using center_x3 hu (UpperSixAlg.e2 S),
      by simpa [S, l6_28Spec, UpperSixAlg.e1_def] using center_x3 hu (UpperSixAlg.e1 S),
      by simpa [S, l6_28Spec, UpperSixAlg.e1_def] using center_x4 hu (UpperSixAlg.e1 S),
      by simpa [S, l6_28Spec, UpperSixAlg.e1_def] using center_x5 hu (UpperSixAlg.e1 S)⟩) he5 he6
  exact @table1Row_of_isStem K (L6_28 K) _ _ _ _ _ hStem 6 2 4 (UpperSixAlg.finrank_eq S) hfrZ hfrD

end Papers.arxiv_2208_10157
