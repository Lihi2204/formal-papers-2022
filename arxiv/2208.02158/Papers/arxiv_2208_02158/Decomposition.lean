module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.RealForm

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Root-Space, Iwasawa, Levi, and Bruhat Decompositions for `Sp(2, ℂ)`

This module establishes the structural decompositions and topological properties of the Borel
and parabolic subgroups `B ≤ Q ≤ Sp(2, ℂ)` and their homogeneous flag spaces from Nobutaka
Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`,
Section 1 and Example 1), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».cartanH`, `Papers.«arxiv-2208.02158».negRootSubalgebra`,
  `Papers.«arxiv-2208.02158».bAlg_eq_cartanH_sup_negRoots`: root-space decomposition
  $\mathfrak{b} = \mathfrak{h} \oplus \bigoplus_{\alpha < 0} \mathfrak{g}^\alpha$ (Helgason
  pp. 189–190).
- `Papers.«arxiv-2208.02158».bParam`, `Papers.«arxiv-2208.02158».bHomeomorph`,
  `Papers.«arxiv-2208.02158».pathConnectedSpace_B`: global parameterization and connectedness of
  the Borel subgroup `B`.
- `Papers.«arxiv-2208.02158».sl2QHom`, `Papers.«arxiv-2208.02158».Q_eq_sl2Q_mul_B`,
  `Papers.«arxiv-2208.02158».pathConnectedSpace_Q`: parabolic decomposition `Q = SL(2, ℂ)_Q · B`
  and connectedness of `Q`.
- `Papers.«arxiv-2208.02158».exists_sp2_mul_B`,
  `Papers.«arxiv-2208.02158».compactSpace_quotientB`,
  `Papers.«arxiv-2208.02158».compactSpace_quotientQ`: Iwasawa-type decomposition
  `Sp(2, ℂ) = Sp(2) · B` and compactness of `Sp(2, ℂ) / B` and `Sp(2, ℂ) / Q`.
- `Papers.«arxiv-2208.02158».exists_su2_mul_upper2`,
  `Papers.«arxiv-2208.02158».exists_K_mul_kCHom_range_inf_B`: decomposition of
  `SL(2, ℂ) × SL(2, ℂ)` into `K · (K_ℂ ∩ B)`.
- `Papers.«arxiv-2208.02158».bigCellB`, `Papers.«arxiv-2208.02158».bigCellQ`,
  `Papers.«arxiv-2208.02158».existsUnique_bigCellB_mul_B`,
  `Papers.«arxiv-2208.02158».existsUnique_bigCellQ_mul_Q`: Bruhat big-cell rational coordinates
  for `B` and `Q`.
-/

public section

namespace Papers.arxiv_2208_02158

open Matrix

/-! ### 1. Borel root-space identification `bAlg = h ⊕ ⨁_{α < 0} g^α` -/

/-- The diagonal Cartan subalgebra $\mathfrak{h} \subset \mathfrak{sp}(2, \mathbb{C})$ consisting
of matrices $\mathrm{diag}(z_1, z_2, -z_1, -z_2)$. -/
def cartanH : LieSubalgebra ℂ sp2C where
  carrier := {X | ∀ i j, i ≠ j → (X : Mat4) i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  smul_mem' c _ hx i j hij := by simp [hx i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    change (X.1 * Y.1 - Y.1 * X.1) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hzero (A B : Mat4) (hA : ∀ a b, a ≠ b → A a b = 0)
        (hB : ∀ a b, a ≠ b → B a b = 0) : ∑ k, A i k * B k j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hik : i = k
        · subst hik; rw [hB i j hij, mul_zero]
        · rw [hA i k hik, zero_mul]
    rw [hzero X.1 Y.1 hX hY, hzero Y.1 X.1 hY hX, sub_zero]

@[simp]
theorem mem_cartanH_iff {X : sp2C} :
    X ∈ cartanH ↔ ∀ i j, i ≠ j → (X : Mat4) i j = 0 :=
  Iff.rfl

/-- Explicit diagonal form $\mathrm{diag}(z_1, z_2, -z_1, -z_2)$ of elements in `cartanH`. -/
theorem mem_cartanH_iff_diag {X : sp2C} :
    X ∈ cartanH ↔ ∃ z₁ z₂ : ℂ,
      (X : Mat4) = Matrix.diagonal (Sum.elim ![z₁, z₂] ![-z₁, -z₂]) := by
  constructor
  · intro hX
    obtain ⟨_, _, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    refine ⟨X.1 (.inl 0) (.inl 0), X.1 (.inl 1) (.inl 1), ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases i with a | a <;> fin_cases a <;> simp [hd 0 0, hd 1 1]
    · rw [hX i j hij, Matrix.diagonal_apply_ne _ hij]
  · rintro ⟨z₁, z₂, hEq⟩ i j hij
    rw [hEq, Matrix.diagonal_apply_ne _ hij]

/-- Negative root vector $W_1 = E_{2,1} - E_{3,4}$ for root $-(\varepsilon_1 - \varepsilon_2)$. -/
def negRootW₁ : sp2C :=
  ⟨single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1,
    single_inl_inl_sub_single_inr_inr_mem_sp 1 0⟩

/-- Negative root vector $W_2 = E_{3,1}$ for root $-2\varepsilon_1$. -/
def negRootW₂ : sp2C :=
  ⟨single (.inr 0) (.inl 0) 1, single_inr_inl_mem_sp 0⟩

/-- Negative root vector $W_3 = E_{3,2} + E_{4,1}$ for root $-(\varepsilon_1 + \varepsilon_2)$. -/
def negRootW₃ : sp2C :=
  ⟨single (.inr 0) (.inl 1) 1 + single (.inr 1) (.inl 0) 1, by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp⟩

/-- Negative root vector $W_4 = E_{4,2}$ for root $-2\varepsilon_2$. -/
def negRootW₄ : sp2C :=
  ⟨single (.inr 1) (.inl 1) 1, single_inr_inl_mem_sp 1⟩

@[simp]
theorem coe_negRootW₁ :
    (negRootW₁ : Mat4) = single (.inl 1) (.inl 0) 1 - single (.inr 0) (.inr 1) 1 := by
  rw [negRootW₁]

@[simp]
theorem coe_negRootW₂ : (negRootW₂ : Mat4) = single (.inr 0) (.inl 0) 1 := by rw [negRootW₂]

@[simp]
theorem coe_negRootW₃ :
    (negRootW₃ : Mat4) = single (.inr 0) (.inl 1) 1 + single (.inr 1) (.inl 0) 1 := by
  rw [negRootW₃]

@[simp]
theorem coe_negRootW₄ : (negRootW₄ : Mat4) = single (.inr 1) (.inl 1) 1 := by rw [negRootW₄]

/-- Root bracket formula $\lbrack H, W_1 \rbrack = -(\varepsilon_1(H) - \varepsilon_2(H)) W_1$ for
$H \in \mathfrak{h}$. -/
theorem lie_cartanH_negRootW₁ {H : sp2C} (hH : H ∈ cartanH) :
    ⁅H, negRootW₁⁆ =
      (-((H : Mat4) (.inl 0) (.inl 0) - (H : Mat4) (.inl 1) (.inl 1))) • negRootW₁ := by
  obtain ⟨z₁, z₂, hEq⟩ := mem_cartanH_iff_diag.mp hH
  ext i j
  have hz₁ : (H : Mat4) (.inl 0) (.inl 0) = z₁ := by simp [hEq]
  have hz₂ : (H : Mat4) (.inl 1) (.inl 1) = z₂ := by simp [hEq]
  rw [hz₁, hz₂]
  change (H.1 * negRootW₁.1 - negRootW₁.1 * H.1) i j = ((-(z₁ - z₂)) • negRootW₁.1) i j
  rw [hEq, coe_negRootW₁]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Root bracket formula $\lbrack H, W_2 \rbrack = -2\varepsilon_1(H) W_2$ for
$H \in \mathfrak{h}$. -/
theorem lie_cartanH_negRootW₂ {H : sp2C} (hH : H ∈ cartanH) :
    ⁅H, negRootW₂⁆ = (-(2 * (H : Mat4) (.inl 0) (.inl 0))) • negRootW₂ := by
  obtain ⟨z₁, z₂, hEq⟩ := mem_cartanH_iff_diag.mp hH
  ext i j
  have hz₁ : (H : Mat4) (.inl 0) (.inl 0) = z₁ := by simp [hEq]
  rw [hz₁]
  change (H.1 * negRootW₂.1 - negRootW₂.1 * H.1) i j = ((-(2 * z₁)) • negRootW₂.1) i j
  rw [hEq, coe_negRootW₂]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; ring

/-- Root bracket formula $\lbrack H, W_3 \rbrack = -(\varepsilon_1(H) + \varepsilon_2(H)) W_3$ for
$H \in \mathfrak{h}$. -/
theorem lie_cartanH_negRootW₃ {H : sp2C} (hH : H ∈ cartanH) :
    ⁅H, negRootW₃⁆ =
      (-((H : Mat4) (.inl 0) (.inl 0) + (H : Mat4) (.inl 1) (.inl 1))) • negRootW₃ := by
  obtain ⟨z₁, z₂, hEq⟩ := mem_cartanH_iff_diag.mp hH
  ext i j
  have hz₁ : (H : Mat4) (.inl 0) (.inl 0) = z₁ := by simp [hEq]
  have hz₂ : (H : Mat4) (.inl 1) (.inl 1) = z₂ := by simp [hEq]
  rw [hz₁, hz₂]
  change (H.1 * negRootW₃.1 - negRootW₃.1 * H.1) i j = ((-(z₁ + z₂)) • negRootW₃.1) i j
  rw [hEq, coe_negRootW₃]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

/-- Root bracket formula $\lbrack H, W_4 \rbrack = -2\varepsilon_2(H) W_4$ for
$H \in \mathfrak{h}$. -/
theorem lie_cartanH_negRootW₄ {H : sp2C} (hH : H ∈ cartanH) :
    ⁅H, negRootW₄⁆ = (-(2 * (H : Mat4) (.inl 1) (.inl 1))) • negRootW₄ := by
  obtain ⟨z₁, z₂, hEq⟩ := mem_cartanH_iff_diag.mp hH
  ext i j
  have hz₂ : (H : Mat4) (.inl 1) (.inl 1) = z₂ := by simp [hEq]
  rw [hz₂]
  change (H.1 * negRootW₄.1 - negRootW₄.1 * H.1) i j = ((-(2 * z₂)) • negRootW₄.1) i j
  rw [hEq, coe_negRootW₄]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; ring

/-- The nilpotent Lie subalgebra $\bigoplus_{\alpha < 0} \mathfrak{g}^\alpha \subset
\mathfrak{sp}(2, \mathbb{C})$ spanned by the four negative root vectors. -/
def negRootSubalgebra : LieSubalgebra ℂ sp2C where
  carrier := {X | X ∈ bAlg ∧ (X : Mat4) (.inl 0) (.inl 0) = 0 ∧
    (X : Mat4) (.inl 1) (.inl 1) = 0}
  zero_mem' := ⟨bAlg.zero_mem, rfl, rfl⟩
  add_mem' hx hy := ⟨bAlg.add_mem hx.1 hy.1, by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  smul_mem' c _ hx := ⟨bAlg.smul_mem c hx.1, by simp [hx.2.1], by simp [hx.2.2]⟩
  lie_mem' {X Y} hX hY := by
    obtain ⟨w₁, w₂, w₃, w₄, z₁, z₂, hXeq⟩ := mem_bAlg_iff_params.mp hX.1
    obtain ⟨u₁, u₂, u₃, u₄, v₁, v₂, hYeq⟩ := mem_bAlg_iff_params.mp hY.1
    refine ⟨bAlg.lie_mem hX.1 hY.1, ?_, ?_⟩
    · change (X.1 * Y.1 - Y.1 * X.1) (.inl 0) (.inl 0) = 0
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hXeq, hYeq]; ring
    · change (X.1 * Y.1 - Y.1 * X.1) (.inl 1) (.inl 1) = 0
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hXeq, hYeq]; ring

@[simp]
theorem mem_negRootSubalgebra_iff {X : sp2C} :
    X ∈ negRootSubalgebra ↔ X ∈ bAlg ∧ (X : Mat4) (.inl 0) (.inl 0) = 0 ∧
      (X : Mat4) (.inl 1) (.inl 1) = 0 :=
  Iff.rfl

/-- Explicit 4-root-vector span characterization of `negRootSubalgebra`. -/
theorem negRootSubalgebra_toSubmodule_eq_span :
    (negRootSubalgebra : Submodule ℂ sp2C) =
      Submodule.span ℂ {negRootW₁, negRootW₂, negRootW₃, negRootW₄} := by
  apply le_antisymm
  · intro X hX
    rw [LieSubalgebra.mem_toSubmodule, mem_negRootSubalgebra_iff] at hX
    obtain ⟨z₁, z₂, w₁, w₂, w₃, w₄, hEq⟩ := mem_bAlg_iff_params.mp hX.1
    have hz₁ : z₁ = 0 := by simpa [hEq] using hX.2.1
    have hz₂ : z₂ = 0 := by simpa [hEq] using hX.2.2
    have hXspan : X = w₁ • negRootW₁ + w₂ • negRootW₂ + w₃ • negRootW₃ + w₄ • negRootW₄ := by
      ext i j
      change X.1 i j = (w₁ • negRootW₁.1 + w₂ • negRootW₂.1 + w₃ • negRootW₃.1 +
        w₄ • negRootW₄.1) i j
      rw [hEq, hz₁, hz₂, coe_negRootW₁, coe_negRootW₂, coe_negRootW₃, coe_negRootW₄]
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp
    rw [hXspan]
    have h1 : negRootW₁ ∈ Submodule.span ℂ {negRootW₁, negRootW₂, negRootW₃, negRootW₄} :=
      Submodule.subset_span (by simp)
    have h2 : negRootW₂ ∈ Submodule.span ℂ {negRootW₁, negRootW₂, negRootW₃, negRootW₄} :=
      Submodule.subset_span (by simp)
    have h3 : negRootW₃ ∈ Submodule.span ℂ {negRootW₁, negRootW₂, negRootW₃, negRootW₄} :=
      Submodule.subset_span (by simp)
    have h4 : negRootW₄ ∈ Submodule.span ℂ {negRootW₁, negRootW₂, negRootW₃, negRootW₄} :=
      Submodule.subset_span (by simp)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4)
  · rw [Submodule.span_le]
    rintro X (rfl | rfl | rfl | rfl) <;>
      simp [LieSubalgebra.mem_toSubmodule, mem_negRootSubalgebra_iff, mem_bAlg_iff]

/-- `cartanH` and `negRootSubalgebra` have trivial intersection as `ℂ`-submodules. -/
theorem disjoint_cartanH_negRootSubalgebra :
    Disjoint (cartanH : Submodule ℂ sp2C) (negRootSubalgebra : Submodule ℂ sp2C) := by
  rw [Submodule.disjoint_def]
  intro X hH hN
  rw [LieSubalgebra.mem_toSubmodule, mem_cartanH_iff_diag] at hH
  rw [LieSubalgebra.mem_toSubmodule, mem_negRootSubalgebra_iff] at hN
  obtain ⟨z₁, z₂, hEq⟩ := hH
  have hz₁ : z₁ = 0 := by simpa [hEq] using hN.2.1
  have hz₂ : z₂ = 0 := by simpa [hEq] using hN.2.2
  ext i j
  change X.1 i j = 0
  rw [hEq, hz₁, hz₂]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp

/-- Borel root-space identification $\mathfrak{b} = \mathfrak{h} \oplus
\bigoplus_{\alpha < 0} \mathfrak{g}^\alpha$ (Helgason pp. 189–190). -/
theorem bAlg_eq_cartanH_sup_negRoots : bAlg = cartanH ⊔ negRootSubalgebra := by
  apply le_antisymm
  · intro X hX
    let H : sp2C :=
      ⟨Matrix.diagonal (Sum.elim ![X.1 (.inl 0) (.inl 0), X.1 (.inl 1) (.inl 1)]
          ![-X.1 (.inl 0) (.inl 0), -X.1 (.inl 1) (.inl 1)]), by
        rw [Matrix.mem_symplecticLieAlgebra_iff]
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
          fin_cases i <;> fin_cases j <;> simp⟩
    have hH_mem : H ∈ cartanH := mem_cartanH_iff_diag.mpr ⟨_, _, rfl⟩
    have hHb : H ∈ bAlg := by
      rw [mem_bAlg_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H]
    have hW_mem : X - H ∈ negRootSubalgebra := by
      rw [mem_negRootSubalgebra_iff]
      refine ⟨bAlg.sub_mem hX hHb, ?_, ?_⟩ <;> simp [H]
    have h1 : H ∈ cartanH ⊔ negRootSubalgebra := (le_sup_left : cartanH ≤ _) hH_mem
    have h2 : X - H ∈ cartanH ⊔ negRootSubalgebra := (le_sup_right : negRootSubalgebra ≤ _) hW_mem
    simpa using (cartanH ⊔ negRootSubalgebra).add_mem h1 h2
  · refine sup_le ?_ (fun _ h ↦ h.1)
    intro H hH
    rw [mem_bAlg_iff]
    exact ⟨hH _ _ (by simp), hH _ _ (by simp), hH _ _ (by simp), hH _ _ (by simp)⟩

/-! ### 2. Borel subgroup `B` parameterization and connectedness -/

private lemma bParam_blocks_AD (a₁ a₂ : ℂˣ) (u : ℂ) :
    (!![(a₁ : ℂ), 0; u, (a₂ : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
      !![(a₁ : ℂ)⁻¹, -(a₁ : ℂ)⁻¹ * u * (a₂ : ℂ)⁻¹; 0, (a₂ : ℂ)⁻¹] = 1 := by
  have ha₁ : (a₁ : ℂ) ≠ 0 := a₁.ne_zero
  have ha₂ : (a₂ : ℂ) ≠ 0 := a₂.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
  field_simp [ha₁, ha₂]; ring

/-- Global 6-parameter block matrix constructor for elements of the Borel subgroup `B`. -/
noncomputable def bParam (a₁ a₂ : ℂˣ) (u s₁ s₂ s₃ : ℂ) : Sp2C :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(a₁ : ℂ), 0; u, (a₂ : ℂ)]
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(a₁ : ℂ)⁻¹, -(a₁ : ℂ)⁻¹ * u * (a₂ : ℂ)⁻¹; 0, (a₂ : ℂ)⁻¹]
  let S_mat : Matrix (Fin 2) (Fin 2) ℂ := !![s₁, s₂; s₂, s₃]
  ⟨Matrix.fromBlocks A 0 (S_mat * A) D, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    have hS : S_matᵀ = S_mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_mat]
    refine ⟨?_, by simp, ?_⟩
    · rw [Matrix.transpose_mul, hS, Matrix.mul_assoc]
    · simp only [mul_zero, sub_zero]
      exact bParam_blocks_AD a₁ a₂ u⟩

@[simp]
theorem coe_bParam (a₁ a₂ : ℂˣ) (u s₁ s₂ s₃ : ℂ) :
    (bParam a₁ a₂ u s₁ s₂ s₃ : Mat4) =
      Matrix.fromBlocks !![(a₁ : ℂ), 0; u, (a₂ : ℂ)] 0
        (!![s₁, s₂; s₂, s₃] * !![(a₁ : ℂ), 0; u, (a₂ : ℂ)])
        !![(a₁ : ℂ)⁻¹, -(a₁ : ℂ)⁻¹ * u * (a₂ : ℂ)⁻¹; 0, (a₂ : ℂ)⁻¹] := by
  rw [bParam]

/-- Every `bParam a₁ a₂ u s₁ s₂ s₃` belongs to the Borel subgroup `B`. -/
theorem bParam_mem_B (a₁ a₂ : ℂˣ) (u s₁ s₂ s₃ : ℂ) :
    bParam a₁ a₂ u s₁ s₂ s₃ ∈ B := by
  rw [mem_B_iff_blocks, coe_bParam]
  exact ⟨by simp, by simp⟩

private lemma b_diag_units {b : Sp2C} (hb : b ∈ B) :
    (b : Mat4) (.inl 0) (.inl 0) * (b : Mat4) (.inr 0) (.inr 0) = 1 ∧
    (b : Mat4) (.inl 1) (.inl 1) * (b : Mat4) (.inr 1) (.inr 1) = 1 ∧
    (b : Mat4) (.inl 0) (.inl 1) = 0 ∧
    (b : Mat4) (.inr 0) (.inr 1) =
      -(b : Mat4) (.inr 0) (.inr 0) * (b : Mat4) (.inl 1) (.inl 0) *
        (b : Mat4) (.inr 1) (.inr 1) ∧
    (b : Mat4).toBlocks₁₁ * (b : Mat4).toBlocks₂₂ᵀ = 1 := by
  obtain ⟨hB₁₂, h32⟩ := mem_B_iff_blocks.mp hb
  set A := (b : Mat4).toBlocks₁₁
  set C := (b : Mat4).toBlocks₂₁
  set D := (b : Mat4).toBlocks₂₂
  have hblocks : Matrix.fromBlocks A 0 C D ∈ Sp2C := by
    have hEq : Matrix.fromBlocks A 0 C D = (b : Mat4) := by
      simpa [A, C, D, hB₁₂] using (b : Mat4).fromBlocks_toBlocks
    exact hEq ▸ b.2
  have hAD : Aᵀ * D = 1 := by
    simpa using (SymplecticGroup.fromBlocks_mem_iff.mp hblocks).2.2
  have hDA : D * Aᵀ = 1 := mul_eq_one_comm.mp hAD
  have hDtA : Dᵀ * A = 1 := by
    rw [← Matrix.transpose_one, ← hAD, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hADt : A * Dᵀ = 1 := mul_eq_one_comm.mp hDtA
  have hD10 : D 1 0 = 0 := h32
  have h11 : D 1 1 * A 1 1 = 1 := by
    have h := congrFun (congrFun hDA 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hD10] using h
  have hA11D11 : A 1 1 * D 1 1 = 1 := mul_comm (D 1 1) (A 1 1) ▸ h11
  have hA01 : A 0 1 = 0 := by
    have h := congrFun (congrFun hDA 1) 0
    have h' : D 1 1 * A 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hD10] using h
    calc A 0 1 = (A 1 1 * D 1 1) * A 0 1 := by rw [hA11D11, one_mul]
      _ = A 1 1 * (D 1 1 * A 0 1) := by ring
      _ = 0 := by rw [h', mul_zero]
  have h00 : D 0 0 * A 0 0 = 1 := by
    have h := congrFun (congrFun hDA 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hA01] using h
  have hA00D00 : A 0 0 * D 0 0 = 1 := mul_comm (D 0 0) (A 0 0) ▸ h00
  have hD01 : D 0 1 = -D 0 0 * A 1 0 * D 1 1 := by
    have h := congrFun (congrFun hAD 0) 1
    have h' : A 0 0 * D 0 1 + A 1 0 * D 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    calc D 0 1 = (D 0 0 * A 0 0) * D 0 1 := by rw [h00, one_mul]
      _ = D 0 0 * (A 0 0 * D 0 1 + A 1 0 * D 1 1) - D 0 0 * A 1 0 * D 1 1 := by ring
      _ = -D 0 0 * A 1 0 * D 1 1 := by rw [h']; ring
  exact ⟨hA00D00, hA11D11, hA01, hD01, hADt⟩

/-- Coordinate extraction map `↥B → (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ)` inverse to `bParam`. -/
def bCoords (b : ↥B) : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) :=
  let h := b_diag_units b.2
  let M : Mat4 := (b.1 : Sp2C)
  let a₁ : ℂˣ := ⟨M (.inl 0) (.inl 0), M (.inr 0) (.inr 0), h.1, mul_comm (M _ _) _ ▸ h.1⟩
  let a₂ : ℂˣ := ⟨M (.inl 1) (.inl 1), M (.inr 1) (.inr 1), h.2.1, mul_comm (M _ _) _ ▸ h.2.1⟩
  let S_mat := M.toBlocks₂₁ * M.toBlocks₂₂ᵀ
  ((a₁, a₂), (M (.inl 1) (.inl 0), S_mat 0 0, S_mat 0 1, S_mat 1 1))

private lemma bParam_bCoords (b : ↥B) :
    bParam (bCoords b).1.1 (bCoords b).1.2 (bCoords b).2.1
      (bCoords b).2.2.1 (bCoords b).2.2.2.1 (bCoords b).2.2.2.2 = b.1 := by
  obtain ⟨hB₁₂, h32⟩ := mem_B_iff_blocks.mp b.2
  obtain ⟨h00, h11, hA01, hD01, hADt⟩ := b_diag_units b.2
  let M : Mat4 := (b.1 : Sp2C)
  have hSymm : (M.toBlocks₂₁ * M.toBlocks₂₂ᵀ).IsSymm :=
    (SymplecticGroup.symm_and_toBlocks₂₂_of_mem_symplecticGroup b.1.2 hADt).1
  have hS10 : (M.toBlocks₂₁ * M.toBlocks₂₂ᵀ) 1 0 = (M.toBlocks₂₁ * M.toBlocks₂₂ᵀ) 0 1 := by
    have h := congrFun (congrFun hSymm.eq 0) 1
    simpa using h
  have ha₁_inv : (((bCoords b).1.1 : ℂ))⁻¹ = (b.1 : Mat4) (.inr 0) (.inr 0) :=
    inv_eq_of_mul_eq_one_right h00
  have ha₂_inv : (((bCoords b).1.2 : ℂ))⁻¹ = (b.1 : Mat4) (.inr 1) (.inr 1) :=
    inv_eq_of_mul_eq_one_right h11
  have hA_eq : !![((bCoords b).1.1 : ℂ), 0; (bCoords b).2.1, ((bCoords b).1.2 : ℂ)] =
      M.toBlocks₁₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bCoords, M, Matrix.toBlocks₁₁, hA01]
  have hD_eq : !![((bCoords b).1.1 : ℂ)⁻¹,
        -((bCoords b).1.1 : ℂ)⁻¹ * (bCoords b).2.1 * ((bCoords b).1.2 : ℂ)⁻¹;
      0, ((bCoords b).1.2 : ℂ)⁻¹] = M.toBlocks₂₂ := by
    rw [ha₁_inv, ha₂_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [bCoords, M, Matrix.toBlocks₂₂, h32, hD01]
  have hS_eq : !![(bCoords b).2.2.1, (bCoords b).2.2.2.1;
      (bCoords b).2.2.2.1, (bCoords b).2.2.2.2] = M.toBlocks₂₁ * M.toBlocks₂₂ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bCoords, M, hS10]
  have hDtA : M.toBlocks₂₂ᵀ * M.toBlocks₁₁ = 1 := mul_eq_one_comm.mp hADt
  ext1
  rw [coe_bParam, hA_eq, hD_eq, hS_eq, Matrix.mul_assoc, hDtA, Matrix.mul_one, ← hB₁₂]
  exact M.fromBlocks_toBlocks

/-- Parametric characterization of `B`: `g ∈ B` iff `g` is in the image of `bParam`. -/
theorem mem_B_iff_exists_bParam {g : Sp2C} :
    g ∈ B ↔ ∃ (a₁ a₂ : ℂˣ) (u s₁ s₂ s₃ : ℂ), g = bParam a₁ a₂ u s₁ s₂ s₃ := by
  constructor
  · intro hg
    let p := bCoords ⟨g, hg⟩
    exact ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, (bParam_bCoords ⟨g, hg⟩).symm⟩
  · rintro ⟨a₁, a₂, u, s₁, s₂, s₃, rfl⟩
    exact bParam_mem_B a₁ a₂ u s₁ s₂ s₃

/-- Continuity of the global Borel parameterization `bParam`. -/
theorem continuous_bParam :
    Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦
      bParam p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦
    (bParam p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 : Mat4))
  have ha₁ : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ (p.1.1 : ℂ)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_fst)
  have ha₂ : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ (p.1.2 : ℂ)) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_fst)
  have ha₁i : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ (p.1.1 : ℂ)⁻¹) :=
    ha₁.inv₀ fun p ↦ p.1.1.ne_zero
  have ha₂i : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ (p.1.2 : ℂ)⁻¹) :=
    ha₂.inv₀ fun p ↦ p.1.2.ne_zero
  have hu : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hs₁ : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hs₂ : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ p.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hs₃ : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦ p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hA : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦
      (!![(p.1.1 : ℂ), 0; p.2.1, (p.1.2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    exacts [ha₁, continuous_const, hu, ha₂]
  have hS : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦
      (!![p.2.2.1, p.2.2.2.1; p.2.2.2.1, p.2.2.2.2] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    exacts [hs₁, hs₂, hs₂, hs₃]
  have hD : Continuous (fun p : (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) ↦
      (!![(p.1.1 : ℂ)⁻¹, -(p.1.1 : ℂ)⁻¹ * p.2.1 * (p.1.2 : ℂ)⁻¹;
        0, (p.1.2 : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    exacts [ha₁i, (ha₁i.neg.mul hu).mul ha₂i, continuous_const, ha₂i]
  simp_rw [coe_bParam]
  refine continuous_matrix fun i j ↦ ?_
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact (continuous_apply b).comp ((continuous_apply a).comp hA)
  · exact continuous_const
  · exact (continuous_apply b).comp ((continuous_apply a).comp (hS.mul hA))
  · exact (continuous_apply b).comp ((continuous_apply a).comp hD)

/-- Global homeomorphism `↥B ≃ₜ (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ)`. -/
noncomputable def bHomeomorph : ↥B ≃ₜ (ℂˣ × ℂˣ) × (ℂ × ℂ × ℂ × ℂ) where
  toFun := bCoords
  invFun p := ⟨bParam p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
    bParam_mem_B p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2⟩
  left_inv b := Subtype.ext (bParam_bCoords b)
  right_inv := by
    rintro ⟨⟨a₁, a₂⟩, ⟨u, s₁, s₂, s₃⟩⟩
    let b : ↥B := ⟨bParam a₁ a₂ u s₁ s₂ s₃, bParam_mem_B a₁ a₂ u s₁ s₂ s₃⟩
    have hADt : ((b.1 : Sp2C) : Mat4).toBlocks₁₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ = 1 :=
      (b_diag_units b.2).2.2.2.2
    have hS : ((b.1 : Sp2C) : Mat4).toBlocks₂₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ =
        !![s₁, s₂; s₂, s₃] := by
      have hC : ((b.1 : Sp2C) : Mat4).toBlocks₂₁ =
          !![s₁, s₂; s₂, s₃] * ((b.1 : Sp2C) : Mat4).toBlocks₁₁ := by
        simp [b, coe_bParam]
      rw [hC, Matrix.mul_assoc, hADt, Matrix.mul_one]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply Units.ext; simp [bCoords, coe_bParam]
    · apply Units.ext; simp [bCoords, coe_bParam]
    · simp [bCoords, coe_bParam]
    · change (((b.1 : Sp2C) : Mat4).toBlocks₂₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ) 0 0 = s₁
      rw [hS]; simp
    · change (((b.1 : Sp2C) : Mat4).toBlocks₂₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ) 0 1 = s₂
      rw [hS]; simp
    · change (((b.1 : Sp2C) : Mat4).toBlocks₂₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ) 1 1 = s₃
      rw [hS]; simp
  continuous_toFun := by
    have hM : Continuous (fun b : ↥B ↦ ((b.1 : Sp2C) : Mat4)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hentry (i j : Fin 2 ⊕ Fin 2) : Continuous (fun b : ↥B ↦ ((b.1 : Sp2C) : Mat4) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hM)
    have ha₁ : Continuous (fun b : ↥B ↦ (bCoords b).1.1) :=
      Units.isEmbedding_val₀.continuous_iff.mpr (hentry (.inl 0) (.inl 0))
    have ha₂ : Continuous (fun b : ↥B ↦ (bCoords b).1.2) :=
      Units.isEmbedding_val₀.continuous_iff.mpr (hentry (.inl 1) (.inl 1))
    have hS (i j : Fin 2) :
        Continuous (fun b : ↥B ↦
          (((b.1 : Sp2C) : Mat4).toBlocks₂₁ * ((b.1 : Sp2C) : Mat4).toBlocks₂₂ᵀ) i j) := by
      simp_rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply]
      exact ((hentry _ _).mul (hentry _ _)).add ((hentry _ _).mul (hentry _ _))
    exact (ha₁.prodMk ha₂).prodMk
      ((hentry (.inl 1) (.inl 0)).prodMk ((hS 0 0).prodMk ((hS 0 1).prodMk (hS 1 1))))
  continuous_invFun := continuous_induced_rng.mpr continuous_bParam

private lemma pathConnectedSpace_units_complex : PathConnectedSpace ℂˣ := by
  let f : ℂ → ℂˣ := fun z ↦ Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
  have hf_cont : Continuous f :=
    Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp
  have hf_surj : Function.Surjective f := fun u ↦
    ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩
  exact hf_surj.pathConnectedSpace hf_cont

scoped instance pathConnectedSpace_B : PathConnectedSpace ↥B := by
  have := pathConnectedSpace_units_complex
  exact bHomeomorph.symm.pathConnectedSpace

scoped instance connectedSpace_B : ConnectedSpace ↥B :=
  inferInstance

/-! ### 3. Parabolic subgroup `Q = SL(2, ℂ)_Q · B` and connectedness -/

/-- Embedding `SL(2, ℂ) →* Sp(2, ℂ)` acting on the `(e₂, e₄)` symplectic plane and fixing
`(e₁, e₃)`. -/
noncomputable def sl2QHom : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Sp2C where
  toFun M := ⟨blockDiagSymp 1 M.1, blockDiagSymp_mem_symplecticGroup_iff.mpr ⟨by simp, M.2⟩⟩
  map_one' := by ext1; simp
  map_mul' _ _ := by ext1; simp [blockDiagSymp_mul]

@[simp]
theorem coe_sl2QHom_apply (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (sl2QHom M : Mat4) = blockDiagSymp 1 M.1 := by
  rw [sl2QHom]; rfl

theorem continuous_sl2QHom : Continuous sl2QHom := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (sl2QHom M : Mat4))
  simp_rw [coe_sl2QHom_apply]
  exact continuous_blockDiagSymp.comp (continuous_const.prodMk continuous_subtype_val)

/-- Every `sl2QHom M` belongs to the parabolic subgroup `Q`. -/
theorem sl2QHom_mem_Q (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2QHom M ∈ Q := by
  rw [mem_Q_iff_entries, coe_sl2QHom_apply]
  exact ⟨by simp [blockDiagSymp_apply], by simp [blockDiagSymp_apply],
    by simp [blockDiagSymp_apply]⟩

/-- Every element of `Q` automatically has zero `(1, 4)` entry `(.inl 0) (.inr 1) = 0` by
symplectic orthogonality to `V₁`. -/
theorem apply_inl_zero_inr_one_eq_zero_of_mem_Q {q : Sp2C} (hq : q ∈ Q) :
    (q : Mat4) (.inl 0) (.inr 1) = 0 := by
  obtain ⟨h02, h12, h32⟩ := mem_Q_iff_entries.mp hq
  have ha_ne : (q : Mat4) (.inr 0) (.inr 0) ≠ 0 := by
    intro ha0
    have hmul := congrFun (congrFun (show ((q⁻¹ : Sp2C) : Mat4) * (q : Mat4) = 1 from by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl) (.inr 0)) (.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h02, h12, ha0, h32,
      mul_zero, add_zero, Matrix.one_apply_eq] at hmul
    exact zero_ne_one hmul
  have hsymp := congrFun (congrFun (SymplecticGroup.mem_iff'.mp q.2) (.inr 0)) (.inr 1)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
    zero_ne_one, one_ne_zero, h02, h12, h32] at hsymp
  have hprod : (q : Mat4) (.inr 0) (.inr 0) * (q : Mat4) (.inl 0) (.inr 1) = 0 := by
    linear_combination hsymp
  exact (mul_eq_zero.mp hprod).resolve_left ha_ne

/-- Parabolic decomposition `Q = SL(2, ℂ)_Q · B`. -/
theorem Q_eq_sl2Q_mul_B :
    ∀ q ∈ Q, ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∃ b ∈ B, q = sl2QHom M * b := by
  intro q hq
  obtain ⟨h02, h12, h32⟩ := mem_Q_iff_entries.mp hq
  have h03 := apply_inl_zero_inr_one_eq_zero_of_mem_Q hq
  let u := (q : Mat4) (.inl 1) (.inr 1)
  let v := (q : Mat4) (.inr 1) (.inr 1)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    have hu0 : (q : Mat4) (.inl 1) (.inr 1) = 0 := h.1
    have hv0 : (q : Mat4) (.inr 1) (.inr 1) = 0 := h.2
    have hsymp := congrFun (congrFun (SymplecticGroup.mem_iff.mp q.2) (.inl 1)) (.inr 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, h12, h32, hu0, hv0, mul_zero, add_zero] at hsymp
    norm_num at hsymp
  let r : ℂ := star u * u + star v * v
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hre := congrArg Complex.re hr0
    simp only [r, Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.zero_re] at hre
    rcases huv_ne with hu | hv
    · apply hu
      rw [Complex.ext_iff]; simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨by nlinarith, by nlinarith⟩
    · apply hv
      rw [Complex.ext_iff]; simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨by nlinarith, by nlinarith⟩
  let M : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![(star v) / r, u; -(star u) / r, v], by
      rw [Matrix.det_fin_two_of]
      have : (star v / r) * v - u * (-star u / r) = (star u * u + star v * v) / r := by ring
      rw [this]
      exact div_self hr_ne⟩
  let b : Sp2C := (sl2QHom M)⁻¹ * q
  have hbQ : b ∈ Q := Q.mul_mem (Q.inv_mem (sl2QHom_mem_Q M)) hq
  obtain ⟨hb02, hb12, hb32⟩ := mem_Q_iff_entries.mp hbQ
  have hb03 := apply_inl_zero_inr_one_eq_zero_of_mem_Q hbQ
  have hb13 : (b : Mat4) (.inl 1) (.inr 1) = 0 := by
    let Minv : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![v, -u; star u / r, star v / r], by
        rw [Matrix.det_fin_two_of]
        calc v * (star v / r) - (-u) * (star u / r)
            = (star u * u + star v * v) / r := by ring
          _ = r / r := rfl
          _ = 1 := div_self hr_ne⟩
    have hMinv : M⁻¹ = Minv := by
      apply inv_eq_of_mul_eq_one_left
      ext i j
      change (Minv.1 * M.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;>
        simp only [Minv, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
          ↓reduceIte, zero_ne_one, one_ne_zero]
      · calc v * (star v / r) + -u * (-star u / r) = r / r := by simp [r]; ring
          _ = 1 := div_self hr_ne
      · ring
      · ring
      · calc star u / r * u + star v / r * v = r / r := by simp [r]; ring
          _ = 1 := div_self hr_ne
    have hbinv : ((sl2QHom M)⁻¹ : Sp2C) = sl2QHom Minv := by rw [← map_inv, hMinv]
    change (((sl2QHom M)⁻¹ : Sp2C) * q : Sp2C).1 (.inl 1) (.inr 1) = 0
    rw [hbinv, Submonoid.coe_mul, coe_sl2QHom_apply]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, blockDiagSymp_apply, Minv, u, v]
    ring
  have hbB : b ∈ B := by
    rw [mem_B_iff_blocks]
    refine ⟨?_, hb32⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂, hb02, hb03, hb12, hb13]
  exact ⟨M, b, hbB, by simp [b]⟩

private lemma joined_one_transvection {i j : Fin 2} (hij : i ≠ j) (x : ℂ) :
    Joined (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (Matrix.SpecialLinearGroup.transvection hij x) := by
  refine ⟨{
    toFun := fun t ↦ Matrix.SpecialLinearGroup.transvection hij ((t : ℝ) * x)
    continuous_toFun := by
      refine continuous_induced_rng.mpr (continuous_matrix fun a b ↦ ?_)
      change Continuous (fun t : unitInterval ↦
        (Matrix.SpecialLinearGroup.transvection hij ((t : ℝ) * x) :
          Matrix (Fin 2) (Fin 2) ℂ) a b)
      simp_rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      by_cases hab : i = a ∧ j = b
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      · simp_rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h)), add_zero]
        exact continuous_const
    source' := by ext1; simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
    target' := by ext1; simp }⟩

private lemma joined_one_mul_sl2 {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : Joined 1 g₁) (h₂ : Joined 1 g₂) : Joined 1 (g₁ * g₂) := by
  obtain ⟨p₁⟩ := h₁; obtain ⟨p₂⟩ := h₂
  have hmul : Continuous (fun p : Matrix.SpecialLinearGroup (Fin 2) ℂ ×
      Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ p.1 * p.2) :=
    continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  exact ⟨{
    toFun := fun t ↦ p₁ t * p₂ t
    continuous_toFun := hmul.comp (p₁.continuous.prodMk p₂.continuous)
    source' := by simp
    target' := by simp }⟩

/-- `SL(2, ℂ)` is path-connected via factorization into elementary transvections. -/
theorem pathConnectedSpace_sl2C : PathConnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcase : ∀ N : Matrix.SpecialLinearGroup (Fin 2) ℂ, N.1 1 0 ≠ 0 → Joined 1 N := by
    intro N hc
    have hdet : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact N.2
    have hEq : N = Matrix.SpecialLinearGroup.transvection h01 ((N.1 0 0 - 1) / N.1 1 0) *
        Matrix.SpecialLinearGroup.transvection h10 (N.1 1 0) *
        Matrix.SpecialLinearGroup.transvection h01 ((N.1 1 1 - 1) / N.1 1 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
          Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hc]; ring
      · field_simp [hc]; linear_combination -hdet
      · field_simp [hc]; ring
    rw [hEq]
    exact joined_one_mul_sl2
      (joined_one_mul_sl2 (joined_one_transvection h01 _) (joined_one_transvection h10 _))
      (joined_one_transvection h01 _)
  have hjoined : ∀ M : Matrix.SpecialLinearGroup (Fin 2) ℂ, Joined 1 M := by
    intro M
    by_cases hc : M.1 1 0 ≠ 0
    · exact hcase M hc
    · push Not at hc
      have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact M.2
      have ha : M.1 0 0 ≠ 0 := fun ha0 ↦ by rw [ha0, hc] at hdet; norm_num at hdet
      let N := Matrix.SpecialLinearGroup.transvection h10 1 * M
      have hNc : N.1 1 0 ≠ 0 := by
        simpa [N, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
          Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
      have hM_eq : M = Matrix.SpecialLinearGroup.transvection h10 (-1) * N := by
        simp [N, ← mul_assoc, ← Matrix.SpecialLinearGroup.transvection_add]
      rw [hM_eq]
      exact joined_one_mul_sl2 (joined_one_transvection h10 (-1)) (hcase N hNc)
  exact { nonempty := ⟨1⟩, joined := fun x y ↦ (hjoined x).symm.trans (hjoined y) }

scoped instance pathConnectedSpace_Q : PathConnectedSpace ↥Q := by
  have := pathConnectedSpace_sl2C
  let f : Matrix.SpecialLinearGroup (Fin 2) ℂ × ↥B → ↥Q :=
    fun p ↦ ⟨sl2QHom p.1 * p.2.1, Q.mul_mem (sl2QHom_mem_Q p.1) (B_le_Q p.2.2)⟩
  have hf_cont : Continuous f :=
    continuous_induced_rng.mpr
      ((continuous_sl2QHom.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨M, b, hb, rfl⟩ := Q_eq_sl2Q_mul_B q hq
    exact ⟨(M, ⟨b, hb⟩), rfl⟩
  exact hf_surj.pathConnectedSpace hf_cont

scoped instance connectedSpace_Q : ConnectedSpace ↥Q :=
  inferInstance

/-! ### 4. Iwasawa decomposition `Sp(2, ℂ) = Sp(2) · B` and compactness of `G_ℂ / B`, `G_ℂ / Q` -/

private def hInner (x y : Fin 2 ⊕ Fin 2 → ℂ) : ℂ := star x ⬝ᵥ y

private def sPair (x y : Fin 2 ⊕ Fin 2 → ℂ) : ℂ := x ⬝ᵥ (J (Fin 2) ℂ *ᵥ y)

private def jConj (x : Fin 2 ⊕ Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ := -(J (Fin 2) ℂ *ᵥ star x)

private lemma exists_unit_smul {v : Fin 2 ⊕ Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ hInner (c • v) (c • v) = 1 := by
  have hex : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let s : ℝ := ∑ i : Fin 2 ⊕ Fin 2, Complex.normSq (v i)
  have hs_pos : 0 < s :=
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  refine ⟨(r : ℂ)⁻¹, inv_ne_zero hr_ne, ?_⟩
  have hvv : hInner v v = (s : ℂ) := by
    simp only [hInner, dotProduct, s, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hsq : (r : ℂ) * (r : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hs_pos.le]
  calc hInner ((r : ℂ)⁻¹ • v) ((r : ℂ)⁻¹ • v)
      = star (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * hInner v v) := by
        simp [hInner, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    _ = (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ))) := by
        rw [hvv, ← hsq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    _ = 1 := by field_simp [hr_ne]

private lemma sPair_self (x : Fin 2 ⊕ Fin 2 → ℂ) : sPair x x = 0 := by
  simp only [sPair, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  ring

private lemma sPair_symm (x y : Fin 2 ⊕ Fin 2 → ℂ) : sPair y x = -sPair x y := by
  simp only [sPair, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  ring

private lemma hInner_jConj_jConj (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    hInner (jConj x) (jConj y) = hInner y x := by
  simp only [hInner, jConj, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.neg_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    star_neg, star_add, star_mul', star_zero, star_one, star_star]
  ring

private lemma hInner_jConj_left (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    hInner (jConj x) y = sPair x y := by
  simp only [hInner, jConj, sPair, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.neg_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    star_neg, star_add, star_mul', star_zero, star_one, star_star]
  ring

private lemma hInner_jConj_right (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    hInner x (jConj y) = star (sPair y x) := by
  have h := congrArg star (hInner_jConj_left y x)
  simpa [hInner, dotProduct, star_sum, star_mul', mul_comm] using h

private lemma sPair_jConj_left (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    sPair (jConj x) y = -hInner x y := by
  simp only [hInner, jConj, sPair, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.neg_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma sPair_jConj_right (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    sPair x (jConj y) = hInner y x := by
  rw [sPair_symm, sPair_jConj_left, neg_neg]

private lemma sPair_jConj_jConj (x y : Fin 2 ⊕ Fin 2 → ℂ) :
    sPair (jConj x) (jConj y) = star (sPair x y) := by
  simp only [jConj, sPair, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.neg_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    star_add, star_mul', star_neg, star_zero, star_one]
  ring

/-- Iwasawa-type decomposition `Sp(2, ℂ) = Sp(2) · B`. -/
theorem exists_sp2_mul_B (g : Sp2C) : ∃ u ∈ Sp2, ∃ b ∈ B, g = u * b := by
  have hginv : ((g⁻¹ : Sp2C) : Mat4) * (g : Mat4) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  let v₃ : Fin 2 ⊕ Fin 2 → ℂ := (g : Mat4) *ᵥ stdBasis (.inr 0)
  let v₄ : Fin 2 ⊕ Fin 2 → ℂ := (g : Mat4) *ᵥ stdBasis (.inr 1)
  have hv₃_inv : ((g⁻¹ : Sp2C) : Mat4) *ᵥ v₃ = stdBasis (.inr 0) := by
    simp [v₃, Matrix.mulVec_mulVec, hginv]
  have hv₄_inv : ((g⁻¹ : Sp2C) : Mat4) *ᵥ v₄ = stdBasis (.inr 1) := by
    simp [v₄, Matrix.mulVec_mulVec, hginv]
  have hv₃_ne : v₃ ≠ 0 := fun h0 ↦ by
    have h := congrFun hv₃_inv (.inr 0); simp [h0] at h
  obtain ⟨c₃, hc₃, hu₃_unit⟩ := exists_unit_smul hv₃_ne
  let u₃ := c₃ • v₃
  let α := hInner u₃ v₄
  let w₄ := v₄ - α • u₃
  have hw₄_ne : w₄ ≠ 0 := fun h0 ↦ by
    have hv₄_eq : v₄ = (α * c₃) • v₃ := by rw [sub_eq_zero] at h0; rw [h0, smul_smul]
    have h := congrFun hv₄_inv (.inr 1)
    rw [hv₄_eq, Matrix.mulVec_smul, hv₃_inv] at h; simp at h
  have hu₃w₄ : hInner u₃ w₄ = 0 := by
    simp only [w₄, α, hInner, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [show star u₃ ⬝ᵥ u₃ = hInner u₃ u₃ from rfl, hu₃_unit, mul_one, sub_self]
  obtain ⟨c₄, hc₄, hu₄_unit⟩ := exists_unit_smul hw₄_ne
  let u₄ := c₄ • w₄
  have hu₃u₄ : hInner u₃ u₄ = 0 := by
    simp only [u₄, hInner, dotProduct_smul, smul_eq_mul]
    rw [show star u₃ ⬝ᵥ w₄ = hInner u₃ w₄ from rfl, hu₃w₄, mul_zero]
  have hu₄u₃ : hInner u₄ u₃ = 0 := by
    have h := congrArg star hu₃u₄
    simpa [hInner, dotProduct, star_sum, star_mul', mul_comm] using h
  have hv₃v₄_symp : sPair v₃ v₄ = 0 := by
    have h := congrFun (congrFun (SymplecticGroup.mem_iff'.mp g.2) (.inr 0)) (.inr 1)
    have hv₃_eq : v₃ = fun b ↦ (g : Mat4) b (.inr 0) := by
      ext b; simp [v₃, Matrix.mulVec, dotProduct]
    have hv₄_eq : v₄ = fun a ↦ (g : Mat4) a (.inr 1) := by
      ext a; simp [v₄, Matrix.mulVec, dotProduct]
    have hL : (((g : Mat4)ᵀ * J (Fin 2) ℂ * (g : Mat4)) (.inr 0) (.inr 1)) = sPair v₃ v₄ := by
      rw [hv₃_eq, hv₄_eq]
      simp only [sPair, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [← hL, h]; simp [Matrix.J]
  have hu₃u₄_symp : sPair u₃ u₄ = 0 := by
    have h1 : sPair u₃ u₄ = c₄ * (c₃ * (sPair v₃ v₄ - α * sPair v₃ u₃)) := by
      simp only [u₃, u₄, w₄, sPair, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hv₃u₃ : sPair v₃ u₃ = 0 := by
      simp only [u₃, sPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [show v₃ ⬝ᵥ (J (Fin 2) ℂ *ᵥ v₃) = sPair v₃ v₃ from rfl, sPair_self, mul_zero]
    rw [h1, hv₃v₄_symp, hv₃u₃, mul_zero, sub_zero, mul_zero, mul_zero]
  have hu₄u₃_symp : sPair u₄ u₃ = 0 := by rw [sPair_symm, hu₃u₄_symp, neg_zero]
  let u₁ := jConj u₃
  let u₂ := jConj u₄
  let col : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 → ℂ) := Sum.elim ![u₁, u₂] ![u₃, u₄]
  let U : Mat4 := Matrix.of fun i j ↦ col j i
  have hU_unit : Uᴴ * U = 1 := by
    ext j k
    have hjk : (Uᴴ * U) j k = hInner (col j) (col k) := by
      simp [U, hInner, Matrix.mul_apply, dotProduct]
    rw [hjk]
    rcases j with a | a <;> rcases k with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [col, u₁, u₂, u₃, u₄, Fin.mk_one, Fin.zero_eta, hInner_jConj_left, hInner_jConj_right,
        sPair_jConj_right, sPair_self, hu₃_unit, hu₄_unit, hu₃u₄, hu₄u₃, hu₃u₄_symp, hu₄u₃_symp]
  have hU_symp : U ∈ Sp2C := by
    rw [SymplecticGroup.mem_iff']
    ext j k
    have hjk : (Uᵀ * J (Fin 2) ℂ * U) j k = sPair (col j) (col k) := by
      simp only [U, sPair, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hjk]
    rcases j with a | a <;> rcases k with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [col, u₁, u₂, u₃, u₄, Fin.mk_one, Fin.zero_eta, Matrix.J, sPair_jConj_left,
        sPair_jConj_right, hInner_jConj_right, sPair_self, hu₃_unit, hu₄_unit, hu₃u₄, hu₄u₃,
        hu₃u₄_symp, hu₄u₃_symp]
  let u : Sp2C := ⟨U, hU_symp⟩
  have hu_mem : u ∈ Sp2 := by
    rw [mem_Sp2_iff, Matrix.mem_unitaryGroup_iff']
    simpa [u, Matrix.star_eq_conjTranspose] using hU_unit
  have huinv_mul : ((u⁻¹ : Sp2C) : Mat4) * U = 1 := by
    change ((u⁻¹ : Sp2C) : Mat4) * (u : Mat4) = 1
    rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  have hU_col (j : Fin 2 ⊕ Fin 2) : U *ᵥ stdBasis j = col j := by
    ext i; simp [U, Matrix.mulVec, dotProduct]
  have hv₃_U : v₃ = U *ᵥ (c₃⁻¹ • stdBasis (.inr 0)) := by
    rw [Matrix.mulVec_smul, hU_col (.inr 0)]
    simp [col, u₃, smul_smul, inv_mul_cancel₀ hc₃]
  have hv₄_U : v₄ = U *ᵥ (α • stdBasis (.inr 0) + c₄⁻¹ • stdBasis (.inr 1)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hU_col (.inr 0),
      hU_col (.inr 1)]
    simp only [col, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, u₄, w₄]
    have hc₄_cancel : c₄⁻¹ • c₄ • (v₄ - α • u₃) = v₄ - α • u₃ := by
      rw [smul_smul, inv_mul_cancel₀ hc₄, one_smul]
    rw [hc₄_cancel, add_sub_cancel]
  let b : Sp2C := u⁻¹ * g
  have hb_mem : b ∈ B := by
    rw [mem_B_iff_invariant]
    have hbe₃ : (b : Mat4) *ᵥ stdBasis (.inr 0) = c₃⁻¹ • stdBasis (.inr 0) := by
      change (((u⁻¹ : Sp2C) : Mat4) * (g : Mat4)) *ᵥ stdBasis (.inr 0) = _
      rw [← Matrix.mulVec_mulVec]
      change ((u⁻¹ : Sp2C) : Mat4) *ᵥ v₃ = _
      rw [hv₃_U, Matrix.mulVec_mulVec, huinv_mul, Matrix.one_mulVec]
    have hbe₄ : (b : Mat4) *ᵥ stdBasis (.inr 1) =
        α • stdBasis (.inr 0) + c₄⁻¹ • stdBasis (.inr 1) := by
      change (((u⁻¹ : Sp2C) : Mat4) * (g : Mat4)) *ᵥ stdBasis (.inr 1) = _
      rw [← Matrix.mulVec_mulVec]
      change ((u⁻¹ : Sp2C) : Mat4) *ᵥ v₄ = _
      rw [hv₄_U, Matrix.mulVec_mulVec, huinv_mul, Matrix.one_mulVec]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_V₁_iff] at hx ⊢
      have hx_eq : x = x (.inr 0) • stdBasis (.inr 0) := by
        ext i; rcases i with a | a <;> fin_cases a <;> simp [hx.1, hx.2.1, hx.2.2]
      rw [hx_eq, Matrix.mulVec_smul, hbe₃, smul_smul]
      exact ⟨by simp, by simp, by simp⟩
    · rw [mem_V₂_iff] at hx ⊢
      have hx_eq : x = x (.inr 0) • stdBasis (.inr 0) + x (.inr 1) • stdBasis (.inr 1) := by
        ext i; rcases i with a | a <;> fin_cases a <;> simp [hx.1, hx.2]
      rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hbe₃, hbe₄]
      exact ⟨by simp, by simp⟩
  exact ⟨u, hu_mem, b, hb_mem, by simp [b]⟩

/-- The quotient map `Sp(2) → Sp(2, ℂ) / B` is surjective. -/
theorem surjective_sp2_to_quotientB :
    Function.Surjective (fun u : ↥Sp2 ↦ (u.1 : Sp2C ⧸ B)) := by
  intro x
  refine Quotient.inductionOn' x fun g ↦ ?_
  obtain ⟨u, hu, b, hb, rfl⟩ := exists_sp2_mul_B g
  exact ⟨⟨u, hu⟩, QuotientGroup.eq.mpr (by simpa using hb)⟩

scoped instance compactSpace_Sp2 : CompactSpace ↥Sp2 :=
  isCompact_iff_compactSpace.mp isCompact_Sp2

scoped instance compactSpace_quotientB : CompactSpace (Sp2C ⧸ B) :=
  Function.Surjective.compactSpace (QuotientGroup.continuous_mk.comp continuous_subtype_val)
    surjective_sp2_to_quotientB

scoped instance compactSpace_quotientQ : CompactSpace (Sp2C ⧸ Q) := by
  have hsurj : Function.Surjective (fun u : ↥Sp2 ↦ (u.1 : Sp2C ⧸ Q)) := by
    intro x
    refine Quotient.inductionOn' x fun g ↦ ?_
    obtain ⟨u, hu, b, hb, rfl⟩ := exists_sp2_mul_B g
    exact ⟨⟨u, hu⟩, QuotientGroup.eq.mpr (by simpa using B_le_Q hb)⟩
  exact Function.Surjective.compactSpace (QuotientGroup.continuous_mk.comp continuous_subtype_val)
    hsurj

/-! ### 5. Decomposition `K_ℂ = K · (K_ℂ ∩ B)` -/

/-- Every `M ∈ SL(2, ℂ)` factors as `U * b` with `U ∈ SU(2)` and `b ∈ SL(2, ℂ)` lower-triangular
(`b 0 1 = 0`). -/
theorem exists_su2_mul_upper2 (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ b : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        b.1 0 1 = 0 ∧ M.1 = U.1 * b.1 := by
  let x := M.1 0 1
  let y := M.1 1 1
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact M.2
    rw [show M.1 0 1 = x from rfl, show M.1 1 1 = y from rfl, h.1, h.2] at hdet
    norm_num at hdet
  let s : ℝ := Complex.normSq x + Complex.normSq y
  have hs_pos : 0 < s := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hx) (Complex.normSq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg x) (Complex.normSq_pos.mpr hy)
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let u₀ : ℂ := x / (r : ℂ)
  let u₁ : ℂ := y / (r : ℂ)
  have hunorm : (starRingEnd ℂ) u₀ * u₀ + (starRingEnd ℂ) u₁ * u₁ = 1 := by
    have hxx : (starRingEnd ℂ) x * x = (Complex.normSq x : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    have hyy : (starRingEnd ℂ) y * y = (Complex.normSq y : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    have hsq : (r : ℂ) * (r : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hs_pos.le]
    simp only [u₀, u₁, map_div₀, Complex.conj_ofReal]
    calc ((starRingEnd ℂ) x / ↑r) * (x / ↑r) + ((starRingEnd ℂ) y / ↑r) * (y / ↑r)
        = ((starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y) / ((r : ℂ) * (r : ℂ)) := by ring
      _ = (s : ℂ) / (s : ℂ) := by rw [hxx, hyy, hsq]; simp [s]
      _ = 1 := div_self (by rw [← hsq]; exact mul_ne_zero hr_ne hr_ne)
  let U_mat : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(starRingEnd ℂ) u₁, u₀; -(starRingEnd ℂ) u₀, u₁]
  have hU_det : U_mat.det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination hunorm
  have hU_unit' : U_matᴴ * U_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hunorm
    · ring
    · ring
    · linear_combination hunorm
  have hU_mul_conj : U_mat * U_matᴴ = 1 := mul_eq_one_comm.mp hU_unit'
  have hU_su2 : U_mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    exact ⟨by simpa [Matrix.star_eq_conjTranspose] using hU_unit', hU_det⟩
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨U_mat, hU_su2⟩
  let b : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨U_matᴴ * M.1, by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hU_det, M.2, star_one, mul_one]⟩
  have hb01 : b.1 0 1 = 0 := by
    simp [b, U_mat, Matrix.mul_apply, Fin.sum_univ_two, x, y, u₀, u₁]; ring
  have hM_eq : M.1 = U.1 * b.1 := by
    change M.1 = U_mat * (U_matᴴ * M.1); rw [← Matrix.mul_assoc, hU_mul_conj, Matrix.one_mul]
  exact ⟨U, b, hb01, hM_eq⟩

/-- Iwasawa-type decomposition `kCHom.range = K · (kCHom.range ∩ B)` on `K_ℂ`. -/
theorem exists_K_mul_kCHom_range_inf_B (k : Sp2C) (hk : k ∈ kCHom.range) :
    ∃ u ∈ K, ∃ b ∈ kCHom.range ⊓ B, k = u * b := by
  obtain ⟨⟨M₁, M₂⟩, rfl⟩ := hk
  obtain ⟨U₁, b₁, hb₁, hM₁⟩ := exists_su2_mul_upper2 M₁
  obtain ⟨U₂, b₂, hb₂, hM₂⟩ := exists_su2_mul_upper2 M₂
  let u : Sp2C := kHom (U₁, U₂)
  let b : Sp2C := kCHom (b₁, b₂)
  have huK : u ∈ K := by rw [K_eq_kHom_range]; exact ⟨(U₁, U₂), rfl⟩
  have hbKC : b ∈ kCHom.range := ⟨(b₁, b₂), rfl⟩
  have hbB : b ∈ B := by
    rw [mem_B_iff_blocks, show (b : Mat4) = blockDiagSymp b₁.1 b₂.1 from coe_kCHom_apply (b₁, b₂)]
    refine ⟨?_, by simp [blockDiagSymp_apply]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₂, blockDiagSymp_apply, hb₁, hb₂]
  have hmul : kCHom (M₁, M₂) = u * b := by
    ext1
    rw [Submonoid.coe_mul, coe_kCHom_apply, show (u : Mat4) = blockDiagSymp U₁.1 U₂.1 from
      coe_kHom_apply (U₁, U₂), show (b : Mat4) = blockDiagSymp b₁.1 b₂.1 from
      coe_kCHom_apply (b₁, b₂), blockDiagSymp_mul, ← hM₁, ← hM₂]
  exact ⟨u, huK, b, ⟨hbKC, hbB⟩, hmul⟩

/-! ### 6. Bruhat big-cell decompositions `N_B · B` and `N_Q · Q` -/

private def nQUpper (s₁ s₂ : ℂ) : Sp2C :=
  ⟨Matrix.fromBlocks 1 !![s₁, s₂; s₂, 0] 0 1,
    SymplecticGroup.fromBlocks_upper_mem (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

private def nQDiag (c : ℂ) : Sp2C :=
  ⟨Matrix.fromBlocks !![1, c; 0, 1] 0 0 !![1, 0; -c, 1],
    SymplecticGroup.fromBlocks_diagonal_mem
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- The 3-parameter opposite unipotent subgroup element `nQ c s₁ s₂ ∈ Sp(2, ℂ)` for `G_ℂ / Q`. -/
def nQ (c s₁ s₂ : ℂ) : Sp2C := nQUpper s₁ s₂ * nQDiag c

@[simp]
theorem coe_nQ (c s₁ s₂ : ℂ) :
    (nQ c s₁ s₂ : Mat4) =
      Matrix.fromBlocks 1 !![s₁, s₂; s₂, 0] 0 1 *
        Matrix.fromBlocks !![1, c; 0, 1] 0 0 !![1, 0; -c, 1] := by
  rw [nQ, Submonoid.coe_mul, nQUpper, nQDiag]

/-- The 1-parameter unipotent element `eQ s₃ ∈ Q` complementing `nQ` inside `nB`. -/
def eQ (s₃ : ℂ) : Sp2C :=
  ⟨Matrix.fromBlocks 1 !![0, 0; 0, s₃] 0 1,
    SymplecticGroup.fromBlocks_upper_mem (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

@[simp]
theorem coe_eQ (s₃ : ℂ) : (eQ s₃ : Mat4) = Matrix.fromBlocks 1 !![0, 0; 0, s₃] 0 1 := by
  rw [eQ]

/-- The 4-parameter opposite unipotent subgroup element `nB c s₁ s₂ s₃ ∈ Sp(2, ℂ)` for `G_ℂ / B`. -/
def nB (c s₁ s₂ s₃ : ℂ) : Sp2C := nQ c s₁ s₂ * eQ s₃

@[simp]
theorem coe_nB (c s₁ s₂ s₃ : ℂ) :
    (nB c s₁ s₂ s₃ : Mat4) = (nQ c s₁ s₂ : Mat4) * (eQ s₃ : Mat4) := by
  rw [nB, Submonoid.coe_mul]

/-- Every `eQ s₃` belongs to the parabolic subgroup `Q`. -/
theorem eQ_mem_Q (s₃ : ℂ) : eQ s₃ ∈ Q := by
  rw [mem_Q_iff_entries, coe_eQ]; exact ⟨by simp, by simp, by simp⟩

private lemma eQ_inv (s₃ : ℂ) : (eQ s₃)⁻¹ = eQ (-s₃) := by
  apply inv_eq_of_mul_eq_one_left; ext i j
  change ((eQ (-s₃) : Mat4) * (eQ s₃ : Mat4)) i j = (1 : Mat4) i j
  rw [coe_eQ, coe_eQ, Matrix.fromBlocks_multiply]
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp

private lemma nQ_inv (c s₁ s₂ : ℂ) : (nQ c s₁ s₂)⁻¹ = nQDiag (-c) * nQUpper (-s₁) (-s₂) := by
  apply inv_eq_of_mul_eq_one_left
  have hU : nQUpper (-s₁) (-s₂) * nQUpper s₁ s₂ = 1 := by
    ext i j; change ((nQUpper (-s₁) (-s₂) : Mat4) * (nQUpper s₁ s₂ : Mat4)) i j = (1 : Mat4) i j
    simp only [nQUpper, Matrix.fromBlocks_multiply]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp
  have hD : nQDiag (-c) * nQDiag c = 1 := by
    ext i j; change ((nQDiag (-c) : Mat4) * (nQDiag c : Mat4)) i j = (1 : Mat4) i j
    simp only [nQDiag, Matrix.fromBlocks_multiply]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp
  calc nQDiag (-c) * nQUpper (-s₁) (-s₂) * nQ c s₁ s₂
      = nQDiag (-c) * (nQUpper (-s₁) (-s₂) * nQUpper s₁ s₂) * nQDiag c := by simp [nQ, mul_assoc]
    _ = 1 := by rw [hU, mul_one, hD]

/-- `nQ` is injective on `ℂ × ℂ × ℂ`. -/
theorem nQ_injective : Function.Injective (fun p : ℂ × ℂ × ℂ ↦ nQ p.1 p.2.1 p.2.2) := by
  rintro ⟨c, s₁, s₂⟩ ⟨c', s₁', s₂'⟩ h
  have hM := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_nQ, Matrix.fromBlocks_multiply] at hM
  have hc : c = c' := by simpa using congrFun (congrFun hM (.inl 0)) (.inl 1)
  have hs₂ : s₂ = s₂' := by simpa using congrFun (congrFun hM (.inl 1)) (.inr 0)
  have hs₁ : s₁ = s₁' := by
    have h02 := congrFun (congrFun hM (.inl 0)) (.inr 0)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul, add_zero] at h02
    rw [hc, hs₂] at h02; linear_combination h02
  exact Prod.ext hc (Prod.ext hs₁ hs₂)

/-- `nB` is injective on `ℂ × ℂ × ℂ × ℂ`. -/
theorem nB_injective :
    Function.Injective (fun p : ℂ × ℂ × ℂ × ℂ ↦ nB p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨c, s₁, s₂, s₃⟩ ⟨c', s₁', s₂', s₃'⟩ h
  have hM := congrArg (fun g : Sp2C ↦ (g : Mat4)) h
  simp only [coe_nB, coe_nQ, coe_eQ, Matrix.fromBlocks_multiply] at hM
  have hc : c = c' := by simpa using congrFun (congrFun hM (.inl 0)) (.inl 1)
  have hs₂ : s₂ = s₂' := by simpa using congrFun (congrFun hM (.inl 1)) (.inr 0)
  have hs₃ : s₃ = s₃' := by simpa using congrFun (congrFun hM (.inl 1)) (.inr 1)
  have hs₁ : s₁ = s₁' := by
    have h02 := congrFun (congrFun hM (.inl 0)) (.inr 0)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
      one_ne_zero, Matrix.one_mul, add_zero, mul_zero, zero_add] at h02
    rw [hc, hs₂] at h02; linear_combination h02
  exact Prod.ext hc (Prod.ext hs₁ (Prod.ext hs₂ hs₃))

/-- The Bruhat big cell `{g ∈ Sp(2, ℂ) | g₃₃ ≠ 0 ∧ det(g.toBlocks₂₂) ≠ 0}` for `B`. -/
def bigCellB : Set Sp2C :=
  {g | (g : Mat4) (.inr 0) (.inr 0) ≠ 0 ∧ (g : Mat4).toBlocks₂₂.det ≠ 0}

@[simp]
theorem mem_bigCellB_iff {g : Sp2C} :
    g ∈ bigCellB ↔ (g : Mat4) (.inr 0) (.inr 0) ≠ 0 ∧ (g : Mat4).toBlocks₂₂.det ≠ 0 := by
  rw [bigCellB]; rfl

/-- The Bruhat big cell `{g ∈ Sp(2, ℂ) | g₃₃ ≠ 0}` for `Q`. -/
def bigCellQ : Set Sp2C :=
  {g | (g : Mat4) (.inr 0) (.inr 0) ≠ 0}

@[simp]
theorem mem_bigCellQ_iff {g : Sp2C} :
    g ∈ bigCellQ ↔ (g : Mat4) (.inr 0) (.inr 0) ≠ 0 := by
  rw [bigCellQ]; rfl

private lemma continuous_sp2C_entry (i j : Fin 2 ⊕ Fin 2) :
    Continuous (fun g : Sp2C ↦ (g : Mat4) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem isOpen_bigCellQ : IsOpen bigCellQ :=
  isOpen_ne_fun (continuous_sp2C_entry (.inr 0) (.inr 0)) continuous_const

theorem isOpen_bigCellB : IsOpen bigCellB := by
  have hdet : Continuous (fun g : Sp2C ↦ (g : Mat4).toBlocks₂₂.det) := by
    simp_rw [Matrix.det_fin_two, Matrix.toBlocks₂₂, Matrix.of_apply]
    exact ((continuous_sp2C_entry _ _).mul (continuous_sp2C_entry _ _)).sub
      ((continuous_sp2C_entry _ _).mul (continuous_sp2C_entry _ _))
  exact isOpen_bigCellQ.inter (isOpen_ne_fun hdet continuous_const)

private lemma nQ_inv_mul_mem_Q_iff (c s₁ s₂ : ℂ) (g : Sp2C) :
    (nQ c s₁ s₂)⁻¹ * g ∈ Q ↔
      (g : Mat4) (.inl 0) (.inr 0) - s₁ * (g : Mat4) (.inr 0) (.inr 0) -
        s₂ * (g : Mat4) (.inr 1) (.inr 0) -
        c * ((g : Mat4) (.inl 1) (.inr 0) - s₂ * (g : Mat4) (.inr 0) (.inr 0)) = 0 ∧
      (g : Mat4) (.inl 1) (.inr 0) - s₂ * (g : Mat4) (.inr 0) (.inr 0) = 0 ∧
      c * (g : Mat4) (.inr 0) (.inr 0) + (g : Mat4) (.inr 1) (.inr 0) = 0 := by
  rw [mem_Q_iff_entries, nQ_inv, Submonoid.coe_mul, Submonoid.coe_mul]
  have hprod : ((nQDiag (-c) : Mat4) * (nQUpper (-s₁) (-s₂) : Mat4)) =
      Matrix.fromBlocks !![1, -c; 0, 1]
        (!![1, -c; 0, 1] * !![-s₁, -s₂; -s₂, 0]) 0 !![1, 0; c, 1] := by
    simp [nQDiag, nQUpper, Matrix.fromBlocks_multiply]
  rw [hprod]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Explicit rational Bruhat coordinate map `bigCellQ → ℂ × ℂ × ℂ`. -/
noncomputable def bigCellQCoords (g : bigCellQ) : ℂ × ℂ × ℂ :=
  let M : Mat4 := (g.1 : Sp2C)
  let v₃ := M (.inr 0) (.inr 0)
  let c := -M (.inr 1) (.inr 0) / v₃
  let s₂ := M (.inl 1) (.inr 0) / v₃
  let s₁ := (M (.inl 0) (.inr 0) - s₂ * M (.inr 1) (.inr 0)) / v₃
  (c, s₁, s₂)

theorem continuous_bigCellQCoords : Continuous bigCellQCoords := by
  have hentry (i j : Fin 2 ⊕ Fin 2) : Continuous (fun g : bigCellQ ↦ ((g.1 : Sp2C) : Mat4) i j) :=
    (continuous_sp2C_entry i j).comp continuous_subtype_val
  have hv₃_ne : ∀ g : bigCellQ, ((g.1 : Sp2C) : Mat4) (.inr 0) (.inr 0) ≠ 0 := fun g ↦ g.2
  have hc : Continuous (fun g : bigCellQ ↦ (bigCellQCoords g).1) :=
    (hentry (.inr 1) (.inr 0)).neg.div (hentry (.inr 0) (.inr 0)) hv₃_ne
  have hs₂ : Continuous (fun g : bigCellQ ↦ (bigCellQCoords g).2.2) :=
    (hentry (.inl 1) (.inr 0)).div (hentry (.inr 0) (.inr 0)) hv₃_ne
  have hs₁ : Continuous (fun g : bigCellQ ↦ (bigCellQCoords g).2.1) :=
    ((hentry (.inl 0) (.inr 0)).sub (hs₂.mul (hentry (.inr 1) (.inr 0)))).div
      (hentry (.inr 0) (.inr 0)) hv₃_ne
  exact hc.prodMk (hs₁.prodMk hs₂)

private lemma bigCellQ_proj_mem_Q (g : bigCellQ) :
    (nQ (bigCellQCoords g).1 (bigCellQCoords g).2.1 (bigCellQCoords g).2.2)⁻¹ * g.1 ∈ Q := by
  rw [nQ_inv_mul_mem_Q_iff]
  have hv₃ : ((g.1 : Sp2C) : Mat4) (.inr 0) (.inr 0) ≠ 0 := g.2
  simp only [bigCellQCoords]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hv₃]; ring)

/-- Explicit continuous `Q`-factor projection `bigCellQ → ↥Q` in the Bruhat decomposition. -/
noncomputable def bigCellQProjQ (g : bigCellQ) : ↥Q :=
  ⟨(nQ (bigCellQCoords g).1 (bigCellQCoords g).2.1 (bigCellQCoords g).2.2)⁻¹ * g.1,
    bigCellQ_proj_mem_Q g⟩

private lemma continuous_sp2C_inv : Continuous (Inv.inv : Sp2C → Sp2C) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  change Continuous (fun g : Sp2C ↦ ((g⁻¹ : Sp2C) : Mat4) i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [SymplecticGroup.coe_inv, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero, neg_zero, add_zero, zero_add,
      one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  all_goals first | exact continuous_sp2C_entry _ _ | exact (continuous_sp2C_entry _ _).neg

private lemma continuous_nQ : Continuous (fun p : ℂ × ℂ × ℂ ↦ nQ p.1 p.2.1 p.2.2) := by
  refine continuous_induced_rng.mpr ?_
  have hc : Continuous (fun p : ℂ × ℂ × ℂ ↦ p.1) := continuous_fst
  have hs₁ : Continuous (fun p : ℂ × ℂ × ℂ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hs₂ : Continuous (fun p : ℂ × ℂ × ℂ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hU : Continuous (fun p : ℂ × ℂ × ℂ ↦ (nQUpper p.2.1 p.2.2 : Mat4)) := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp only [nQUpper, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Matrix.zero_apply, Matrix.of_apply, ↓reduceIte, Fin.mk_one, Fin.zero_eta, one_ne_zero]
    exacts [continuous_const, continuous_const, continuous_const, continuous_const, hs₁, hs₂,
      hs₂, continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, continuous_const, continuous_const, continuous_const, continuous_const]
  have hD : Continuous (fun p : ℂ × ℂ × ℂ ↦ (nQDiag p.1 : Mat4)) := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp only [nQDiag, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply]
    exacts [continuous_const, hc, continuous_const, continuous_const, continuous_const,
      continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, continuous_const, continuous_const, continuous_const, hc.neg,
      continuous_const]
  change Continuous (fun p : ℂ × ℂ × ℂ ↦ (nQUpper p.2.1 p.2.2 : Mat4) * (nQDiag p.1 : Mat4))
  exact hU.mul hD

theorem continuous_bigCellQProjQ : Continuous bigCellQProjQ :=
  continuous_induced_rng.mpr
    ((continuous_sp2C_inv.comp (continuous_nQ.comp continuous_bigCellQCoords)).mul
      continuous_subtype_val)

/-- Unique rational Bruhat decomposition `g = nQ c s₁ s₂ * q` on `bigCellQ`. -/
theorem existsUnique_bigCellQ_mul_Q {g : Sp2C} (hg : g ∈ bigCellQ) :
    ∃! p : (ℂ × ℂ × ℂ) × ↥Q, g = nQ p.1.1 p.1.2.1 p.1.2.2 * p.2.1 := by
  let gQ : bigCellQ := ⟨g, hg⟩
  refine ⟨(bigCellQCoords gQ, bigCellQProjQ gQ), (mul_inv_cancel_left _ _).symm, ?_⟩
  rintro ⟨⟨c, s₁, s₂⟩, q⟩ hEq
  have hq_eq : (nQ c s₁ s₂)⁻¹ * g = q.1 := by rw [hEq, inv_mul_cancel_left]
  have hmem : (nQ c s₁ s₂)⁻¹ * g ∈ Q := hq_eq ▸ q.2
  obtain ⟨h1, h2, h3⟩ := (nQ_inv_mul_mem_Q_iff c s₁ s₂ g).mp hmem
  have hv₃ : ((gQ.1 : Sp2C) : Mat4) (.inr 0) (.inr 0) ≠ 0 := hg
  have hc : c = (bigCellQCoords gQ).1 := by
    simp only [bigCellQCoords]; field_simp [hv₃]; linear_combination h3
  have hs₂ : s₂ = (bigCellQCoords gQ).2.2 := by
    simp only [bigCellQCoords]; field_simp [hv₃]; linear_combination -h2
  have hs₁ : s₁ = (bigCellQCoords gQ).2.1 := by
    have h1' : (g : Mat4) (.inl 0) (.inr 0) - s₁ * (g : Mat4) (.inr 0) (.inr 0) -
        s₂ * (g : Mat4) (.inr 1) (.inr 0) = 0 := by
      rw [h2, mul_zero, sub_zero] at h1; exact h1
    have hsub : (g : Mat4) (.inl 0) (.inr 0) -
        (bigCellQCoords gQ).2.2 * (g : Mat4) (.inr 1) (.inr 0) =
        s₁ * (g : Mat4) (.inr 0) (.inr 0) := by
      rw [← hs₂]; linear_combination h1'
    change s₁ = ((g : Mat4) (.inl 0) (.inr 0) -
      (bigCellQCoords gQ).2.2 * (g : Mat4) (.inr 1) (.inr 0)) / (g : Mat4) (.inr 0) (.inr 0)
    rw [hsub, mul_div_cancel_right₀ _ hv₃]
  have hcoords : (c, s₁, s₂) = bigCellQCoords gQ := Prod.ext hc (Prod.ext hs₁ hs₂)
  refine Prod.ext hcoords (Subtype.ext ?_)
  have hproj : (bigCellQProjQ gQ).1 =
      (nQ (bigCellQCoords gQ).1 (bigCellQCoords gQ).2.1 (bigCellQCoords gQ).2.2)⁻¹ * g := rfl
  rw [hproj, ← hcoords, hq_eq]

private lemma bigCellB_projQ_inr_one_ne_zero (g : bigCellB) :
    (((bigCellQProjQ ⟨g.1, g.2.1⟩).1 : Sp2C) : Mat4) (.inr 1) (.inr 1) ≠ 0 := by
  let gQ : bigCellQ := ⟨g.1, g.2.1⟩
  let qc := bigCellQCoords gQ
  let q := bigCellQProjQ gQ
  have hblocks₂₂ : ((q.1 : Sp2C) : Mat4).toBlocks₂₂ =
      !![1, 0; qc.1, 1] * ((g.1 : Sp2C) : Mat4).toBlocks₂₂ := by
    change (((nQ qc.1 qc.2.1 qc.2.2)⁻¹ * g.1 : Sp2C) : Mat4).toBlocks₂₂ = _
    rw [nQ_inv, Submonoid.coe_mul, Submonoid.coe_mul]
    have hprod : ((nQDiag (-qc.1) : Mat4) * (nQUpper (-qc.2.1) (-qc.2.2) : Mat4)) =
        Matrix.fromBlocks !![1, -qc.1; 0, 1]
          (!![1, -qc.1; 0, 1] * !![-qc.2.1, -qc.2.2; -qc.2.2, 0]) 0 !![1, 0; qc.1, 1] := by
      simp [nQDiag, nQUpper, Matrix.fromBlocks_multiply]
    rw [hprod]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hdet_eq : ((q.1 : Sp2C) : Mat4).toBlocks₂₂.det = ((g.1 : Sp2C) : Mat4).toBlocks₂₂.det := by
    rw [hblocks₂₂, Matrix.det_mul, Matrix.det_fin_two_of]
    simp
  have h32 : ((q.1 : Sp2C) : Mat4) (.inr 1) (.inr 0) = 0 := (mem_Q_iff_entries.mp q.2).2.2
  have hdet_q : ((q.1 : Sp2C) : Mat4).toBlocks₂₂.det =
      ((q.1 : Sp2C) : Mat4) (.inr 0) (.inr 0) * ((q.1 : Sp2C) : Mat4) (.inr 1) (.inr 1) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.toBlocks₂₂, h32]
  have hne : ((q.1 : Sp2C) : Mat4) (.inr 0) (.inr 0) *
      ((q.1 : Sp2C) : Mat4) (.inr 1) (.inr 1) ≠ 0 := by
    rw [← hdet_q, hdet_eq]
    exact g.2.2
  exact right_ne_zero_of_mul hne

/-- Explicit rational Bruhat coordinate map `bigCellB → ℂ × ℂ × ℂ × ℂ`. -/
noncomputable def bigCellBCoords (g : bigCellB) : ℂ × ℂ × ℂ × ℂ :=
  let gQ : bigCellQ := ⟨g.1, g.2.1⟩
  let qc := bigCellQCoords gQ
  let q := bigCellQProjQ gQ
  let s₃ := ((q.1 : Sp2C) : Mat4) (.inl 1) (.inr 1) / ((q.1 : Sp2C) : Mat4) (.inr 1) (.inr 1)
  (qc.1, qc.2.1, qc.2.2, s₃)

theorem continuous_bigCellBCoords : Continuous bigCellBCoords := by
  let incl : bigCellB → bigCellQ := fun g ↦ ⟨g.1, g.2.1⟩
  have hincl : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hqc : Continuous (fun g : bigCellB ↦ bigCellQCoords (incl g)) :=
    continuous_bigCellQCoords.comp hincl
  have hqM : Continuous (fun g : bigCellB ↦ (((bigCellQProjQ (incl g)).1 : Sp2C) : Mat4)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_bigCellQProjQ.comp hincl))
  have hq_entry (i j : Fin 2 ⊕ Fin 2) :
      Continuous (fun g : bigCellB ↦ (((bigCellQProjQ (incl g)).1 : Sp2C) : Mat4) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hqM)
  have hs₃ : Continuous (fun g : bigCellB ↦ (bigCellBCoords g).2.2.2) :=
    (hq_entry (.inl 1) (.inr 1)).div (hq_entry (.inr 1) (.inr 1)) bigCellB_projQ_inr_one_ne_zero
  exact (continuous_fst.comp hqc).prodMk
    ((continuous_fst.comp (continuous_snd.comp hqc)).prodMk
      ((continuous_snd.comp (continuous_snd.comp hqc)).prodMk hs₃))

private lemma eQ_inv_mul_mem_B_iff {q : Sp2C} (hq : q ∈ Q) (s₃ : ℂ) :
    (eQ s₃)⁻¹ * q ∈ B ↔ (q : Mat4) (.inl 1) (.inr 1) - s₃ * (q : Mat4) (.inr 1) (.inr 1) = 0 := by
  have hbQ : (eQ s₃)⁻¹ * q ∈ Q := Q.mul_mem (Q.inv_mem (eQ_mem_Q s₃)) hq
  obtain ⟨hb02, hb12, hb32⟩ := mem_Q_iff_entries.mp hbQ
  have hb03 := apply_inl_zero_inr_one_eq_zero_of_mem_Q hbQ
  have h13 : (((eQ s₃)⁻¹ * q : Sp2C) : Mat4) (.inl 1) (.inr 1) =
      (q : Mat4) (.inl 1) (.inr 1) - s₃ * (q : Mat4) (.inr 1) (.inr 1) := by
    rw [eQ_inv, Submonoid.coe_mul, coe_eQ]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
    ring
  rw [mem_B_iff_blocks]
  constructor
  · rintro ⟨hB₁₂, _⟩
    rw [← h13]
    exact congrFun (congrFun hB₁₂ 1) 1
  · intro h0
    refine ⟨?_, hb32⟩
    rw [Submonoid.coe_mul] at hb02 hb03 hb12 h13
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₁₂, Fin.zero_eta, Fin.mk_one, hb02, hb03, hb12, h13.trans h0]

/-- Explicit continuous `B`-factor projection `bigCellB → ↥B` in the Bruhat decomposition. -/
noncomputable def bigCellBProjB (g : bigCellB) : ↥B :=
  let q := bigCellQProjQ ⟨g.1, g.2.1⟩
  ⟨(eQ (bigCellBCoords g).2.2.2)⁻¹ * q.1, by
    rw [eQ_inv_mul_mem_B_iff q.2]
    have hne := bigCellB_projQ_inr_one_ne_zero g
    simp only [bigCellBCoords, q]
    field_simp [hne]; ring⟩

private lemma continuous_eQ : Continuous eQ := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  change Continuous (fun s₃ : ℂ ↦ (eQ s₃ : Mat4) i j)
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [coe_eQ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.of_apply, ↓reduceIte]
  exacts [continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const, continuous_id, continuous_const, continuous_const,
    continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const]

theorem continuous_bigCellBProjB : Continuous bigCellBProjB := by
  refine continuous_induced_rng.mpr ?_
  let incl : bigCellB → bigCellQ := fun g ↦ ⟨g.1, g.2.1⟩
  have hincl : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hs₃ : Continuous (fun g : bigCellB ↦ (bigCellBCoords g).2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_bigCellBCoords))
  exact (continuous_sp2C_inv.comp (continuous_eQ.comp hs₃)).mul
    (continuous_subtype_val.comp (continuous_bigCellQProjQ.comp hincl))

/-- Unique rational Bruhat decomposition `g = nB c s₁ s₂ s₃ * b` on `bigCellB`. -/
theorem existsUnique_bigCellB_mul_B {g : Sp2C} (hg : g ∈ bigCellB) :
    ∃! p : (ℂ × ℂ × ℂ × ℂ) × ↥B, g = nB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 * p.2.1 := by
  let gB : bigCellB := ⟨g, hg⟩
  let gQ : bigCellQ := ⟨g, hg.1⟩
  refine ⟨(bigCellBCoords gB, bigCellBProjB gB), ?_, ?_⟩
  · have h1 : g = nQ (bigCellQCoords gQ).1 (bigCellQCoords gQ).2.1 (bigCellQCoords gQ).2.2 *
        (bigCellQProjQ gQ).1 := (mul_inv_cancel_left _ _).symm
    have h2 : (bigCellQProjQ gQ).1 =
        eQ (bigCellBCoords gB).2.2.2 * (bigCellBProjB gB).1 := (mul_inv_cancel_left _ _).symm
    change g = nQ (bigCellQCoords gQ).1 (bigCellQCoords gQ).2.1 (bigCellQCoords gQ).2.2 *
      eQ (bigCellBCoords gB).2.2.2 * (bigCellBProjB gB).1
    rw [mul_assoc, ← h2, ← h1]
  · rintro ⟨⟨c, s₁, s₂, s₃⟩, b⟩ hEq
    have hq_mem : eQ s₃ * b.1 ∈ Q := Q.mul_mem (eQ_mem_Q s₃) (B_le_Q b.2)
    have hEqQ : g = nQ c s₁ s₂ * (eQ s₃ * b.1) := by rw [nB, mul_assoc] at hEq; exact hEq
    let pQ₁ : (ℂ × ℂ × ℂ) × ↥Q := ((c, s₁, s₂), ⟨eQ s₃ * b.1, hq_mem⟩)
    let pQ₂ : (ℂ × ℂ × ℂ) × ↥Q := (bigCellQCoords gQ, bigCellQProjQ gQ)
    have huniqQ : pQ₁ = pQ₂ :=
      (existsUnique_bigCellQ_mul_Q hg.1).unique (y₁ := pQ₁) (y₂ := pQ₂) hEqQ
        (mul_inv_cancel_left _ _).symm
    have hqc := Prod.mk.inj (congrArg Prod.fst huniqQ)
    have hqc₂ := Prod.mk.inj hqc.2
    have hq_eq : eQ s₃ * b.1 = (bigCellQProjQ gQ).1 :=
      congrArg (fun p : (ℂ × ℂ × ℂ) × ↥Q ↦ p.2.1) huniqQ
    have hb_eq : b.1 = (eQ s₃)⁻¹ * (bigCellQProjQ gQ).1 := by rw [← hq_eq, inv_mul_cancel_left]
    have hb_iff := (eQ_inv_mul_mem_B_iff (bigCellQProjQ gQ).2 s₃).mp (hb_eq ▸ b.2)
    have hne := bigCellB_projQ_inr_one_ne_zero gB
    have hs₃ : s₃ = (bigCellBCoords gB).2.2.2 := by
      simp only [bigCellBCoords]; field_simp [hne]; linear_combination -hb_iff
    have hcoords : (c, s₁, s₂, s₃) = bigCellBCoords gB :=
      Prod.ext hqc.1 (Prod.ext hqc₂.1 (Prod.ext hqc₂.2 hs₃))
    refine Prod.ext hcoords (Subtype.ext ?_)
    have hbproj : (bigCellBProjB gB).1 =
        (eQ (bigCellBCoords gB).2.2.2)⁻¹ * (bigCellQProjQ gQ).1 := rfl
    rw [hbproj, ← hs₃, hb_eq]

end Papers.arxiv_2208_02158
