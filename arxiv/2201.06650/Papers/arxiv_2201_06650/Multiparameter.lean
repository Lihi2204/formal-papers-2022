module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650v4,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06650.PersistenceDiagrams
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Order.Interval.Finset.Basic

/-!
# Multiparameter Persistence Diagrams: Rank Functions and the Fibered Barcode

Formalization of Section 8 of Gülen and McCleary, *Galois Connections in Persistent Homology*
(`arXiv:2201.06650v4`), under standard Lean axioms:

- **Rank functions (`main.tex:1335–1354`)**: `rankFun` on $\hat P$,
  `rankFun_add_kernelFun_eq_finrank`, `rankFun_diag_eq_finrank`, `kernelFun_eq_rankFun_diag_sub`,
  `rankFun_eq_kerTop_sub_ker` ($M(\top) = 0$), and `rankFun_eq_kerTop_add_rankTop_sub_ker`.
- **Tables 1 & 2 (`main.tex:1355–1422`)**: `table1_exampleY_rankFun`, `table2_exampleY_diagrams`
  (with `table2_exampleY_birthDeath_of_finrank_five` + `finrank_freeBiprod_const_a_eq_five` for
  diagonal $\partial m_\varphi$ since `exampleYFreePresentation` is unexposed).
- **Proposition 8.3 (`main.tex:1378–1396`)**: `intervalDiagTopGC`,
  `erratum_prop8_3_rank_formula_counterexample`, `prop8_3_rank_diagram_formula`,
  `prop8_3_rank_diagram_formula_mu`, `prop8_3_general_rank_diagram_formula`.
- **Proposition 8.4 (`main.tex:1462–1484`)**: `rayOrderHom`, `rayENNRealOrderHom`,
  `leftProjRay`, `leftProjRayENNReal`, `fiberSlice`, `prop8_4_fibered_barcode`,
  `prop8_4_fibered_barcode_ennreal`, `erratum_prop8_4_counterexamples`.

## Main declarations

- `Papers.arxiv_2201_06650.rankFun`, `Papers.arxiv_2201_06650.rankFun_add_kernelFun_eq_finrank`,
  `Papers.arxiv_2201_06650.rankFun_eq_kerTop_sub_ker`,
  `Papers.arxiv_2201_06650.rankFun_eq_kerTop_add_rankTop_sub_ker`
- `Papers.arxiv_2201_06650.table1_exampleY_rankFun`,
  `Papers.arxiv_2201_06650.table2_exampleY_diagrams`
- `Papers.arxiv_2201_06650.intervalDiagTopGC`,
  `Papers.arxiv_2201_06650.erratum_prop8_3_rank_formula_counterexample`,
  `Papers.arxiv_2201_06650.prop8_3_rank_diagram_formula`,
  `Papers.arxiv_2201_06650.prop8_3_rank_diagram_formula_mu`,
  `Papers.arxiv_2201_06650.prop8_3_general_rank_diagram_formula`
- `Papers.arxiv_2201_06650.ray_galoisConnection`,
  `Papers.arxiv_2201_06650.rayENNReal_galoisConnection`, `Papers.arxiv_2201_06650.fiberSlice`,
  `Papers.arxiv_2201_06650.prop8_4_fibered_barcode`,
  `Papers.arxiv_2201_06650.prop8_4_fibered_barcode_ennreal`,
  `Papers.arxiv_2201_06650.erratum_prop8_4_counterexamples`

## Source correspondence

- `main.tex` (`arXiv:2201.06650v4`): Section 8.1 (`1335–1422`), Section 8.2 (`1462–1484`,
  `fibered-barcode.pdf`).

## Formalization Notes

- Proposition 8.3 (`main.tex:1350, 1378–1396`) requires $M(\top) = 0$; on `Unit` with
  $M(\top) = K$, $\partial \ker_M = 0 \neq 1 = \partial \mathrm{rk}_M$
  (`erratum_prop8_3_rank_formula_counterexample`), while the unrestricted boundary identity is
  given by `prop8_3_general_rank_diagram_formula`.
- Proposition 8.4 (`main.tex:1467`, `fibered-barcode.pdf`): $\max \{a \mid \iota(a) \le x\}$ is a
  right adjoint, can be empty for positive intercept, and horizontal rays admit no left adjoint
  (`erratum_prop8_4_counterexamples`); positive slopes yield $\pi \dashv \iota$ via `leftProjRay`.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u v w

/-! ### 1. Rank Functions and Rank-Nullity Identities -/

section RankFunction

variable {K : Type u} [Field K] {P : Type v} [PartialOrder P]

/-- The rank function $\mathrm{rk}_M(a, b) = \dim(\mathrm{im}(M(a \le b)))$ on $\hat P$. -/
noncomputable def rankFun (M : P ⥤ FGModuleCat.{u} K) (I : (NonemptyInterval P)ᵒᵈ) : ℤ :=
  (Module.finrank K
    (LinearMap.range (M.map (homOfLE (OrderDual.ofDual I).fst_le_snd)).hom.hom) : ℤ)

theorem rankFun_def (M : P ⥤ FGModuleCat.{u} K) (I : (NonemptyInterval P)ᵒᵈ) :
    rankFun M I = (Module.finrank K
      (LinearMap.range (M.map (homOfLE (OrderDual.ofDual I).fst_le_snd)).hom.hom) : ℤ) := by
  unfold rankFun; rfl

/-- The rank function is everywhere nonnegative. -/
theorem rankFun_nonneg (M : P ⥤ FGModuleCat.{u} K) (I : (NonemptyInterval P)ᵒᵈ) :
    0 ≤ rankFun M I := by rw [rankFun_def]; exact Int.natCast_nonneg _

private theorem finrank_range_map_congr {M : P ⥤ FGModuleCat.{u} K} {a₁ a₂ b₁ b₂ : P}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Module.finrank K (LinearMap.range (M.map (homOfLE h₁)).hom.hom) =
      Module.finrank K (LinearMap.range (M.map (homOfLE h₂)).hom.hom) := by
  subst ha; subst hb; rw [Subsingleton.elim (homOfLE h₁) (homOfLE h₂)]

/-- Evaluation of `rankFun M` transported via `ProdInterval.equivDualNonemptyInterval`. -/
theorem rankFun_equivDualNonemptyInterval (M : P ⥤ FGModuleCat.{u} K) (I : ProdInterval P) :
    rankFun M (ProdInterval.equivDualNonemptyInterval I) =
      (Module.finrank K (LinearMap.range (M.map (homOfLE I.fst_le_snd)).hom.hom) : ℤ) := by
  rw [rankFun_def]; congr 1
  exact finrank_range_map_congr (ProdInterval.equivDualNonemptyInterval_fst I)
    (ProdInterval.equivDualNonemptyInterval_snd I) _ _

/-- Rank-nullity identity: $\mathrm{rk}_M(a, b) + \ker_M(a, b) = \dim M(a)$ for $a \le b$. -/
theorem rankFun_add_kernelFun_eq_finrank (M : P ⥤ FGModuleCat.{u} K) {a b : P} (h : a ≤ b) :
    rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, b, h⟩) + kernelFun M ⟨a, b, h⟩ =
      (Module.finrank K (M.obj a) : ℤ) := by
  rw [rankFun_equivDualNonemptyInterval, kernelFun_def]
  have hk := congrArg (Nat.cast (R := ℤ))
    (LinearMap.finrank_range_add_finrank_ker (M.map (homOfLE h)).hom.hom)
  push_cast at hk; exact hk

/-- Interval-indexed form of `rankFun_add_kernelFun_eq_finrank`. -/
theorem rankFun_add_kernelFun_eq_finrank_interval (M : P ⥤ FGModuleCat.{u} K)
    (I : ProdInterval P) :
    rankFun M (ProdInterval.equivDualNonemptyInterval I) + kernelFun M I =
      (Module.finrank K (M.obj I.fst) : ℤ) := by
  rcases I with ⟨a, b, h⟩; exact rankFun_add_kernelFun_eq_finrank M h

/-- On the diagonal, $\mathrm{rk}_M(a, a) = \dim M(a)$. -/
@[simp] theorem rankFun_diag_eq_finrank (M : P ⥤ FGModuleCat.{u} K) (a : P) :
    rankFun M (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag a)) =
      (Module.finrank K (M.obj a) : ℤ) := by
  have h := rankFun_add_kernelFun_eq_finrank_interval M (ProdInterval.diag a)
  rw [kernelFun_diag, add_zero, ProdInterval.diag_fst] at h; exact h

/-- Expressing `kernelFun` via `rankFun`:
$\ker_M(a, b) = \mathrm{rk}_M(a, a) - \mathrm{rk}_M(a, b)$. -/
theorem kernelFun_eq_rankFun_diag_sub (M : P ⥤ FGModuleCat.{u} K) {a b : P} (h : a ≤ b) :
    kernelFun M ⟨a, b, h⟩ =
      rankFun M (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag a)) -
        rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, b, h⟩) := by
  have h1 := rankFun_add_kernelFun_eq_finrank M h
  have h2 := rankFun_diag_eq_finrank M a; linarith

/-- When $P$ has a top element $\top$ and $M(\top) = 0$, $\mathrm{rk}_M(a, \top) = 0$. -/
theorem rankFun_top_eq_zero_of_subsingleton [OrderTop P] (M : P ⥤ FGModuleCat.{u} K)
    (hTop : Subsingleton (M.obj ⊤)) (a : P) :
    rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, ⊤, le_top⟩) = 0 := by
  rw [rankFun_equivDualNonemptyInterval]
  have _ : Subsingleton (LinearMap.range (M.map (homOfLE (le_top : a ≤ ⊤))).hom.hom) :=
    ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  rw [Module.finrank_zero_of_subsingleton]; rfl

/-- Unrestricted top-endpoint identity:
$\mathrm{rk}_M(a, b) = \ker_M(a, \top) + \mathrm{rk}_M(a, \top) - \ker_M(a, b)$. -/
theorem rankFun_eq_kerTop_add_rankTop_sub_ker [OrderTop P] (M : P ⥤ FGModuleCat.{u} K)
    {a b : P} (h : a ≤ b) :
    rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, b, h⟩) =
      kernelFun M ⟨a, ⊤, le_top⟩ +
        rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, ⊤, le_top⟩) -
        kernelFun M ⟨a, b, h⟩ := by
  have h1 := rankFun_add_kernelFun_eq_finrank M h
  have h2 := rankFun_add_kernelFun_eq_finrank M (le_top : a ≤ ⊤); linarith

/-- Under $M(\top) = 0$, $\mathrm{rk}_M(a, b) = \ker_M(a, \top) - \ker_M(a, b)$. -/
theorem rankFun_eq_kerTop_sub_ker [OrderTop P] (M : P ⥤ FGModuleCat.{u} K)
    (hTop : Subsingleton (M.obj ⊤)) {a b : P} (h : a ≤ b) :
    rankFun M (ProdInterval.equivDualNonemptyInterval ⟨a, b, h⟩) =
      kernelFun M ⟨a, ⊤, le_top⟩ - kernelFun M ⟨a, b, h⟩ := by
  rw [rankFun_eq_kerTop_add_rankTop_sub_ker M h, rankFun_top_eq_zero_of_subsingleton M hTop a,
    add_zero]

end RankFunction

/-! ### 2. Concrete Computations on `DiamondYPoset` -/

section DiamondYTables

theorem diamondY_ab : (.a : DiamondYPoset) ≤ .b := by rw [diamondY_le_iff]; trivial
theorem diamondY_ac : (.a : DiamondYPoset) ≤ .c := by rw [diamondY_le_iff]; trivial
theorem diamondY_ad : (.a : DiamondYPoset) ≤ .d := by rw [diamondY_le_iff]; trivial
theorem diamondY_bc : (.b : DiamondYPoset) ≤ .c := by rw [diamondY_le_iff]; trivial
theorem diamondY_bd : (.b : DiamondYPoset) ≤ .d := by rw [diamondY_le_iff]; trivial

private def expectedYRank : DiamondYPoset → DiamondYPoset → ℤ
  | .a, .a => 4 | .a, .b => 3 | .a, .c => 1 | .a, .d => 0
  | .b, .b => 3 | .b, .c => 1 | .b, .d => 0 | .c, .c => 1 | .d, .d => 0 | _, _ => 0

private def expectedYKer : DiamondYPoset → DiamondYPoset → ℤ
  | .a, .a => 0 | .a, .b => 1 | .a, .c => 3 | .a, .d => 4
  | .b, .b => 0 | .b, .c => 2 | .b, .d => 3 | .c, .c => 0 | .d, .d => 0 | _, _ => 0

private def expectedYBD : DiamondYPoset → DiamondYPoset → ℤ
  | .a, .a => 1 | .a, .b => 2 | .a, .c => 4 | .a, .d => 5
  | .b, .b => 2 | .b, .c => 4 | .b, .d => 5 | .c, .c => 4 | .d, .d => 5 | _, _ => 0

private theorem exampleY_finrank_obj (K : Type u) [Field K] (x : DiamondYPoset) :
    (Module.finrank K ((exampleYModule K).obj x) : ℤ) = (exampleYDim x : ℤ) := by
  rw [LinearEquiv.finrank_eq (exampleYModuleObjEquiv K x), Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

private theorem exampleY_rankFun_surj {K : Type u} [Field K] {x y : DiamondYPoset} (h : x ≤ y)
    (hsurj : Function.Surjective (((exampleYModule K).map (homOfLE h)).hom.hom)) :
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨x, y, h⟩) =
      (exampleYDim y : ℤ) := by
  rw [rankFun_equivDualNonemptyInterval, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    exampleY_finrank_obj]

private theorem exampleY_surj_ab (K : Type u) [Field K] :
    Function.Surjective (((exampleYModule K).map (homOfLE diamondY_ab)).hom.hom) := by
  intro w
  let vF : Fin (exampleYDim .a) → K := fun i ↦
    if hi : i.1 < exampleYDim .b then exampleYModuleObjEquiv K .b w ⟨i.1, hi⟩ else 0
  refine ⟨(exampleYModuleObjEquiv K .a).symm vF, ?_⟩
  apply (exampleYModuleObjEquiv K .b).injective; funext i
  rw [exampleYModule_map_ab K diamondY_ab, LinearEquiv.apply_symm_apply]
  have hi : i.1 < exampleYDim .b := i.2
  dsimp only [vF]; rw [dite_eq_left_of_eq_true (eq_true hi)]

private theorem exampleY_surj_ac (K : Type u) [Field K] :
    Function.Surjective (((exampleYModule K).map (homOfLE diamondY_ac)).hom.hom) := by
  intro w
  refine ⟨(exampleYModuleObjEquiv K .a).symm
    (fun _ ↦ exampleYModuleObjEquiv K .c w ⟨0, by rw [exampleYDim_c]; decide⟩), ?_⟩
  apply (exampleYModuleObjEquiv K .c).injective; funext i
  rw [exampleYModule_map_ac K diamondY_ac, LinearEquiv.apply_symm_apply]
  rw [show i = ⟨0, by rw [exampleYDim_c]; decide⟩ from
    Fin.ext (Nat.lt_one_iff.mp (exampleYDim_c ▸ i.2))]

private theorem exampleY_surj_bc (K : Type u) [Field K] :
    Function.Surjective (((exampleYModule K).map (homOfLE diamondY_bc)).hom.hom) := by
  intro w
  refine ⟨(exampleYModuleObjEquiv K .b).symm
    (fun _ ↦ exampleYModuleObjEquiv K .c w ⟨0, by rw [exampleYDim_c]; decide⟩), ?_⟩
  apply (exampleYModuleObjEquiv K .c).injective; funext i
  rw [exampleYModule_map_bc K diamondY_bc, LinearEquiv.apply_symm_apply]
  rw [show i = ⟨0, by rw [exampleYDim_c]; decide⟩ from
    Fin.ext (Nat.lt_one_iff.mp (exampleYDim_c ▸ i.2))]

private theorem exampleY_rankFun_to_d (K : Type u) [Field K] {x : DiamondYPoset}
    (h : x ≤ .d) :
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨x, .d, h⟩) = 0 := by
  rw [rankFun_equivDualNonemptyInterval]
  have _ : Subsingleton ((exampleYModule K).obj .d : Type u) :=
    exampleYModule_map_subsingleton_d K
  have _ : Subsingleton (LinearMap.range (((exampleYModule K).map (homOfLE h)).hom.hom)) :=
    ⟨fun u v ↦ Subtype.ext (Subsingleton.elim u.1 v.1)⟩
  rw [Module.finrank_zero_of_subsingleton]; rfl

private theorem exampleY_rankFun_diag {K : Type u} [Field K] {x : DiamondYPoset} (h : x ≤ x) :
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨x, x, h⟩) =
      (exampleYDim x : ℤ) := by
  have heq : (⟨x, x, h⟩ : ProdInterval DiamondYPoset) = ProdInterval.diag x :=
    ProdInterval.ext (ProdInterval.diag_fst x).symm (ProdInterval.diag_snd x).symm
  rw [heq, rankFun_diag_eq_finrank, exampleY_finrank_obj]

private theorem exampleY_rankFun_eval (K : Type u) [Field K] (I : ProdInterval DiamondYPoset) :
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval I) =
      expectedYRank I.fst I.snd := by
  rcases I with ⟨x, y, hxy⟩; have hle := hxy; rw [diamondY_le_iff] at hle
  cases x <;> cases y <;> try exact False.elim hle
  · rw [exampleY_rankFun_diag hxy, exampleYDim_a]; rfl
  · exact (exampleY_rankFun_surj hxy (by convert exampleY_surj_ab K)).trans
      (by simp [exampleYDim_b, expectedYRank])
  · exact (exampleY_rankFun_surj hxy (by convert exampleY_surj_ac K)).trans
      (by simp [exampleYDim_c, expectedYRank])
  · exact exampleY_rankFun_to_d K hxy
  · rw [exampleY_rankFun_diag hxy, exampleYDim_b]; rfl
  · exact (exampleY_rankFun_surj hxy (by convert exampleY_surj_bc K)).trans
      (by simp [exampleYDim_c, expectedYRank])
  · exact exampleY_rankFun_to_d K hxy
  · rw [exampleY_rankFun_diag hxy, exampleYDim_c]; rfl
  · rw [exampleY_rankFun_diag hxy, exampleYDim_d]; rfl

private theorem exampleY_kernelFun_eval (K : Type u) [Field K] (I : ProdInterval DiamondYPoset) :
    kernelFun (exampleYModule K) I = expectedYKer I.fst I.snd := by
  rcases I with ⟨x, y, hxy⟩
  have hrk := rankFun_add_kernelFun_eq_finrank (exampleYModule K) hxy
  have hdim := exampleY_finrank_obj K x
  have hr := exampleY_rankFun_eval K ⟨x, y, hxy⟩
  have hle := hxy; rw [diamondY_le_iff] at hle
  cases x <;> cases y <;> try exact False.elim hle
  all_goals
    dsimp only [expectedYRank, expectedYKer] at hr ⊢
    simp only [exampleYDim_a, exampleYDim_b, exampleYDim_c, exampleYDim_d] at hdim; omega

/-- Verification of every row of the rank function table for `exampleYModule` on
`DiamondYPoset`. -/
theorem table1_exampleY_rankFun (K : Type u) [Field K] :
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .a)) = 4 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨.a, .b, diamondY_ab⟩) = 3 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨.a, .c, diamondY_ac⟩) = 1 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨.a, .d, diamondY_ad⟩) = 0 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .b)) = 3 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨.b, .c, diamondY_bc⟩) = 1 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval ⟨.b, .d, diamondY_bd⟩) = 0 ∧
    rankFun (exampleYModule K) (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .c)) = 1 ∧
    rankFun (exampleYModule K)
      (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .d)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exampleY_rankFun_eval, ProdInterval.diag_fst, ProdInterval.diag_snd, expectedYRank]

private theorem zetaSum_single {P : Type*} [Preorder P] (x : P) (c : ℤ) (b : P)
    [Decidable (x ≤ b)] :
    zetaSum (Finsupp.single x c) b = if x ≤ b then c else 0 := by
  classical
  rw [zetaSum_def, Finset.sum_filter]
  have hsum : (∑ a ∈ (Finsupp.single x c).support, if a ≤ b then Finsupp.single x c a else 0) =
      ∑ a ∈ ({x} : Finset P), if a ≤ b then Finsupp.single x c a else 0 :=
    Finset.sum_subset Finsupp.support_single_subset fun a _ ha ↦ by
      have h0 : Finsupp.single x c a = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr ha)
      simp [h0]
  rw [hsum, Finset.sum_singleton]; by_cases hxb : x ≤ b <;> simp [hxb]

private theorem zetaSum_single_of_le {P : Type*} [Preorder P] {x b : P} (c : ℤ) (h : x ≤ b) :
    zetaSum (Finsupp.single x c) b = c := by
  classical
  rw [zetaSum_single]; simp [h]

private noncomputable def exampleYKerDiag : PersistenceDiagram DiamondYPoset :=
  Finsupp.single ⟨.a, .b, diamondY_ab⟩ 1 + Finsupp.single ⟨.a, .c, diamondY_ac⟩ 2 +
    Finsupp.single ⟨.a, .d, diamondY_ad⟩ 3 - Finsupp.single (ProdInterval.diag .b) 1 -
    Finsupp.single (ProdInterval.diag .c) 2 - Finsupp.single (ProdInterval.diag .d) 3

private noncomputable def exampleYBDDiag : PersistenceDiagram DiamondYPoset :=
  Finsupp.single (ProdInterval.diag .a) 1 + Finsupp.single ⟨.a, .b, diamondY_ab⟩ 1 +
    Finsupp.single ⟨.a, .c, diamondY_ac⟩ 2 + Finsupp.single ⟨.a, .d, diamondY_ad⟩ 3

private noncomputable def exampleYRankDiag : (NonemptyInterval DiamondYPoset)ᵒᵈ →₀ ℤ :=
  Finsupp.single (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .a)) 1 +
    Finsupp.single (ProdInterval.equivDualNonemptyInterval ⟨.a, .b, diamondY_ab⟩) 2 +
    Finsupp.single (ProdInterval.equivDualNonemptyInterval ⟨.a, .c, diamondY_ac⟩) 1

private theorem isMoebiusInversion_exampleYKerDiag (K : Type u) [Field K] :
    IsMoebiusInversion (kernelFun (exampleYModule K)) exampleYKerDiag := by
  rw [isMoebiusInversion_iff]; intro I
  rw [exampleY_kernelFun_eval]; dsimp only [exampleYKerDiag]
  simp only [zetaSum_sub, zetaSum_add, zetaSum_single, ProdInterval.le_iff,
    ProdInterval.diag_fst, ProdInterval.diag_snd]
  rcases I with ⟨x, y, hxy⟩; have hle := hxy; rw [diamondY_le_iff] at hle
  cases x <;> cases y <;> try exact False.elim hle
  all_goals simp [diamondY_le_iff, expectedYKer]

private theorem isMoebiusInversion_exampleYRankDiag (K : Type u) [Field K] :
    IsMoebiusInversion (rankFun (exampleYModule K)) exampleYRankDiag := by
  classical
  rw [isMoebiusInversion_iff]; intro J
  obtain ⟨I, rfl⟩ := ProdInterval.equivDualNonemptyInterval.surjective J
  rw [exampleY_rankFun_eval]; dsimp only [exampleYRankDiag]
  simp only [zetaSum_add, zetaSum_single, ProdInterval.dualNonemptyInterval_le_iff,
    ProdInterval.diag_fst, ProdInterval.diag_snd]
  rcases I with ⟨x, y, hxy⟩; have hle := hxy; rw [diamondY_le_iff] at hle
  cases x <;> cases y <;> try exact False.elim hle
  all_goals simp [diamondY_le_iff, expectedYRank]

/-- Exact values of `moebiusInv (kernelFun (exampleYModule K))` across all 9 intervals. -/
theorem table2_exampleY_kernelFun (K : Type u) [Field K] :
    moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .a) = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .b) = -1 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.b, .d, diamondY_bd⟩ = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .c) = -2 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .d) = -3 := by
  rw [moebiusInv_eq_of_isMoebiusInversion (isMoebiusInversion_exampleYKerDiag K)]
  dsimp only [exampleYKerDiag]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ProdInterval.ext_iff]

/-- Exact values of `moebiusInv (rankFun (exampleYModule K))` across all 9 intervals. -/
theorem table2_exampleY_rankFun (K : Type u) [Field K] :
    moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .a)) = 1 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .b, diamondY_ab⟩) = 2 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .c, diamondY_ac⟩) = 1 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .d, diamondY_ad⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .b)) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.b, .c, diamondY_bc⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.b, .d, diamondY_bd⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .c)) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .d)) = 0 := by
  rw [moebiusInv_eq_of_isMoebiusInversion (isMoebiusInversion_exampleYRankDiag K)]
  dsimp only [exampleYRankDiag]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ProdInterval.equivDualNonemptyInterval.apply_eq_iff_eq, ProdInterval.ext_iff]

/-- Every coordinate space of `freeBiprodFunctor K (fun _ : Fin 5 ↦ DiamondYPoset.a)` has
dimension 5. -/
theorem finrank_freeBiprod_const_a_eq_five (K : Type u) [Field K] (p : DiamondYPoset) :
    Module.finrank K ((freeBiprodFunctor K (fun _ : Fin 5 ↦ DiamondYPoset.a)).obj p) = 5 := by
  let gen : Fin 5 → DiamondYPoset := fun _ ↦ .a
  have e : ((freeBiprodFunctor K gen).obj p : Type u) ≃ₗ[K] (ActiveGen gen p → K) :=
    (FGModuleCat.isoToLinearEquiv ((freeModelIsoFreeBiprod K gen).symm.app p)).trans
      (freeModelFunctorObjEquiv K gen p)
  have hap : (.a : DiamondYPoset) ≤ p := by rw [diamondY_le_iff]; cases p <;> trivial
  have eqFin : ActiveGen gen p ≃ Fin 5 := ⟨(·.1), (⟨·, hap⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_congr eqFin,
    Fintype.card_fin]

/-- Exact values of `moebiusInv (birthDeathFun φ)` across all 9 intervals for any free
presentation `φ` of `exampleYModule K` with 5-dimensional free spaces. -/
theorem table2_exampleY_birthDeath_of_finrank_five {K : Type u} [Field K]
    (φ : FreePresentation (exampleYModule K))
    (hdim : ∀ p : DiamondYPoset, Module.finrank K (φ.free.obj p) = 5) :
    moebiusInv (birthDeathFun φ) (ProdInterval.diag .a) = 1 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .b) = 0 ∧
      moebiusInv (birthDeathFun φ) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (birthDeathFun φ) ⟨.b, .d, diamondY_bd⟩ = 0 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .c) = 0 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .d) = 0 := by
  have hmi : IsMoebiusInversion (birthDeathFun φ) exampleYBDDiag := by
    rw [isMoebiusInversion_iff]; intro I; rcases I with ⟨x, y, hxy⟩
    have hbd := kernelFun_eq_birthDeathFun_sub φ ⟨x, y, hxy⟩
    change kernelFun (exampleYModule K) ⟨x, y, hxy⟩ =
      birthDeathFun φ ⟨x, y, hxy⟩ - birthDeathFun φ (ProdInterval.diag x) at hbd
    have hdiag := birthDeathFun_diag_eq_finrank_sub φ x
    have h5 := hdim x; have hM := exampleY_finrank_obj K x
    have hker := exampleY_kernelFun_eval K ⟨x, y, hxy⟩
    have hle := hxy; rw [diamondY_le_iff] at hle
    have hval : birthDeathFun φ ⟨x, y, hxy⟩ = expectedYBD x y := by
      cases x <;> cases y <;> try exact False.elim hle
      all_goals
        dsimp only [expectedYKer, expectedYBD] at hker ⊢
        simp only [exampleYDim_a, exampleYDim_b, exampleYDim_c, exampleYDim_d] at hM; omega
    rw [hval]; dsimp only [exampleYBDDiag]
    simp only [zetaSum_add, zetaSum_single, ProdInterval.le_iff, ProdInterval.diag_fst,
      ProdInterval.diag_snd]
    cases x <;> cases y <;> try exact False.elim hle
    all_goals simp [diamondY_le_iff, expectedYBD]
  rw [moebiusInv_eq_of_isMoebiusInversion hmi]; dsimp only [exampleYBDDiag]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ProdInterval.ext_iff]

/-- Off-diagonal values of `moebiusInv (birthDeathFun (exampleYFreePresentation K))`. -/
theorem table2_exampleY_birthDeath_offDiag (K : Type u) [Field K] :
    moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.b, .d, diamondY_bd⟩ = 0 := by
  let Mod : PersistenceModule.{u, 0} K :=
    ⟨DiamondYPoset, exampleYModule K, isConstructibleFunctor_of_finite _⟩
  have heq := diagEquiv_birthDeath_kernel Mod (exampleYFreePresentation K)
  rw [diagEquiv_iff] at heq; have hker := table2_exampleY_kernelFun K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq ⟨.a, .b, diamondY_ab⟩ (by simp), hker.2.1]
  · rw [heq ⟨.a, .c, diamondY_ac⟩ (by simp), hker.2.2.1]
  · rw [heq ⟨.a, .d, diamondY_ad⟩ (by simp), hker.2.2.2.1]
  · rw [heq ⟨.b, .c, diamondY_bc⟩ (by simp), hker.2.2.2.2.2.1]
  · rw [heq ⟨.b, .d, diamondY_bd⟩ (by simp), hker.2.2.2.2.2.2.1]

/-- Complete verification of the persistence diagrams of `exampleYModule` across the kernel,
birth-death, and rank functions. -/
theorem table2_exampleY_diagrams (K : Type u) [Field K] :
    (moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .a) = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .b) = -1 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) ⟨.b, .d, diamondY_bd⟩ = 0 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .c) = -2 ∧
      moebiusInv (kernelFun (exampleYModule K)) (ProdInterval.diag .d) = -3) ∧
    (moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (birthDeathFun (exampleYFreePresentation K)) ⟨.b, .d, diamondY_bd⟩ = 0) ∧
    (∀ (φ : FreePresentation (exampleYModule K)),
      (∀ p : DiamondYPoset, Module.finrank K (φ.free.obj p) = 5) →
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .a) = 1 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .b, diamondY_ab⟩ = 1 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .c, diamondY_ac⟩ = 2 ∧
      moebiusInv (birthDeathFun φ) ⟨.a, .d, diamondY_ad⟩ = 3 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .b) = 0 ∧
      moebiusInv (birthDeathFun φ) ⟨.b, .c, diamondY_bc⟩ = 0 ∧
      moebiusInv (birthDeathFun φ) ⟨.b, .d, diamondY_bd⟩ = 0 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .c) = 0 ∧
      moebiusInv (birthDeathFun φ) (ProdInterval.diag .d) = 0) ∧
    (moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .a)) = 1 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .b, diamondY_ab⟩) = 2 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .c, diamondY_ac⟩) = 1 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.a, .d, diamondY_ad⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .b)) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.b, .c, diamondY_bc⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval ⟨.b, .d, diamondY_bd⟩) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .c)) = 0 ∧
      moebiusInv (rankFun (exampleYModule K))
        (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag .d)) = 0) :=
  ⟨table2_exampleY_kernelFun K, table2_exampleY_birthDeath_offDiag K,
    fun _ hφ ↦ table2_exampleY_birthDeath_of_finrank_five _ hφ, table2_exampleY_rankFun K⟩

end DiamondYTables

/-! ### 3. Kernel-to-Rank Diagram Formula and Top-Boundary Discrepancy -/

section RankDiagramFormula

/-- Left adjoint $(a, b) \mapsto (a, a)$ on `ProdInterval P`. -/
def diagFstOrderHom (P : Type*) [PartialOrder P] : ProdInterval P →o ProdInterval P where
  toFun I := ProdInterval.diag I.fst
  monotone' _ _ h := by
    simp only [ProdInterval.le_iff, ProdInterval.diag_fst, ProdInterval.diag_snd]; exact ⟨h.1, h.1⟩

@[simp] theorem diagFstOrderHom_apply {P : Type*} [PartialOrder P] (I : ProdInterval P) :
    diagFstOrderHom P I = ProdInterval.diag I.fst := by rfl

/-- Right adjoint $(a, b) \mapsto (a, \top)$ on `ProdInterval P` when $P$ has a top element. -/
def topSndOrderHom (P : Type*) [PartialOrder P] [OrderTop P] :
    ProdInterval P →o ProdInterval P where
  toFun I := ⟨I.fst, ⊤, le_top⟩
  monotone' _ _ h := ⟨h.1, le_rfl⟩

@[simp] theorem topSndOrderHom_apply {P : Type*} [PartialOrder P] [OrderTop P]
    (I : ProdInterval P) :
    topSndOrderHom P I = ⟨I.fst, ⊤, le_top⟩ := by rfl

/-- Galois connection `(a, b) ↦ (a, a) ⊣ (a, b) ↦ (a, ⊤)` on `ProdInterval P`. -/
theorem intervalDiagTopGC (P : Type*) [PartialOrder P] [OrderTop P] :
    GaloisConnection (diagFstOrderHom P) (topSndOrderHom P) := by
  intro I J
  simp only [diagFstOrderHom_apply, topSndOrderHom_apply, ProdInterval.le_iff,
    ProdInterval.diag_fst, ProdInterval.diag_snd]
  exact ⟨fun h ↦ ⟨h.1, le_top⟩, fun h ↦ ⟨h.1, h.1.trans J.fst_le_snd⟩⟩

private theorem moebiusInv_add_of_finite {S : Type*} [PartialOrder S] [Finite S]
    (m₁ m₂ : S → ℤ) : moebiusInv (m₁ + m₂) = moebiusInv m₁ + moebiusInv m₂ :=
  moebiusInv_eq_of_isMoebiusInversion
    ((isMoebiusInversion_moebiusInv_of_finite m₁).add
      (isMoebiusInversion_moebiusInv_of_finite m₂))

private theorem moebiusInv_sub_of_finite {S : Type*} [PartialOrder S] [Finite S]
    (m₁ m₂ : S → ℤ) : moebiusInv (m₁ - m₂) = moebiusInv m₁ - moebiusInv m₂ :=
  moebiusInv_eq_of_isMoebiusInversion
    ((isMoebiusInversion_moebiusInv_of_finite m₁).sub
      (isMoebiusInversion_moebiusInv_of_finite m₂))

private theorem zetaSum_eq_sum_zeta {S : Type*} [Preorder S] [Fintype S] [DecidableLE S]
    (w : S →₀ ℤ) (b : S) : zetaSum w b = ∑ a : S, w a * IncidenceAlgebra.zeta ℤ a b := by
  rw [zetaSum_eq_sum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [IncidenceAlgebra.zeta_apply]; split_ifs <;> simp

/-- **Discrepancy witness for the literal kernel-to-rank formula**: on `P = Unit`, the constant
1-dimensional module `M(⊤) = K` has `ker_M = 0` everywhere while `(∂ rk_M)([(), ()]) = 1 ≠ 0`. -/
theorem erratum_prop8_3_rank_formula_counterexample (K : Type u) [Field K] :
    ∃ (M : Unit ⥤ FGModuleCat.{u} K) (I : (NonemptyInterval Unit)ᵒᵈ),
      moebiusInv (rankFun M) I ≠
        moebiusInv (fun J ↦
          zetaSum (pushforward (diagFstOrderHom Unit) (moebiusInv (kernelFun M)))
            (ProdInterval.equivDualNonemptyInterval.symm J)) I -
        moebiusInv (fun J ↦
          zetaSum (moebiusInv (kernelFun M))
            (ProdInterval.equivDualNonemptyInterval.symm J)) I := by
  let M : Unit ⥤ FGModuleCat.{u} K := (Functor.const Unit).obj (FGModuleCat.of K K)
  let I : (NonemptyInterval Unit)ᵒᵈ :=
    ProdInterval.equivDualNonemptyInterval (ProdInterval.diag ())
  have hker0 : kernelFun M = 0 := funext fun J ↦ by
    rw [Pi.zero_apply, show J = ProdInterval.diag () from by ext, kernelFun_diag]
  have hrk1 : ∀ J : (NonemptyInterval Unit)ᵒᵈ, rankFun M J = 1 := fun J ↦ by
    have _ : Subsingleton (NonemptyInterval Unit)ᵒᵈ := inferInstance
    rw [Subsingleton.elim J I]
    change rankFun M (ProdInterval.equivDualNonemptyInterval (ProdInterval.diag ())) = 1
    rw [rankFun_diag_eq_finrank]; change (Module.finrank K K : ℤ) = 1; simp
  have hmi_rk : IsMoebiusInversion (rankFun M) (Finsupp.single I (1 : ℤ)) :=
    (isMoebiusInversion_iff _ _).mpr fun J ↦ by
      have _ : Subsingleton (NonemptyInterval Unit)ᵒᵈ := inferInstance
      rw [zetaSum_single_of_le (1 : ℤ) (Subsingleton.elim I J).le, hrk1 J]
  refine ⟨M, I, ?_⟩
  rw [moebiusInv_eq_of_isMoebiusInversion hmi_rk, hker0, moebiusInv_zero, pushforward_zero]
  simp only [zetaSum_zero]
  have hz : (fun _ : (NonemptyInterval Unit)ᵒᵈ ↦ (0 : ℤ)) = 0 := rfl
  rw [hz, moebiusInv_zero]; simp

/-- Unrestricted kernel-to-rank persistence diagram formula on a finite poset $P$ with $\top$,
adding the boundary rank term $\mathrm{rk}_M(a, \top)$. -/
theorem prop8_3_general_rank_diagram_formula {K : Type u} [Field K]
    {P : Type v} [PartialOrder P] [Finite P] [OrderTop P] (M : P ⥤ FGModuleCat.{u} K) :
    moebiusInv (rankFun M) =
      moebiusInv (fun I ↦
        zetaSum (pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M)))
          (ProdInterval.equivDualNonemptyInterval.symm I)) +
      moebiusInv (fun I ↦
        rankFun M (ProdInterval.equivDualNonemptyInterval
          ⟨(OrderDual.ofDual I).fst, ⊤, le_top⟩)) -
      moebiusInv (fun I ↦
        zetaSum (moebiusInv (kernelFun M)) (ProdInterval.equivDualNonemptyInterval.symm I)) := by
  let _ : Finite (NonemptyInterval P)ᵒᵈ :=
    Finite.of_equiv (ProdInterval P) ProdInterval.equivDualNonemptyInterval
  have hmi_ker := isMoebiusInversion_moebiusInv_of_finite (kernelFun M)
  have hrgct : moebiusInv (pullback (topSndOrderHom P) (kernelFun M)) =
      pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M)) :=
    congr_fun (moebiusInv_pullback_eq_pushforward (intervalDiagTopGC P)) (kernelFun M)
  have hmi_top : IsMoebiusInversion (pullback (topSndOrderHom P) (kernelFun M))
      (pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M))) := by
    rw [← hrgct]; exact isMoebiusInversion_moebiusInv_of_finite _
  have hfun : rankFun M =
      ((fun I ↦ zetaSum (pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M)))
          (ProdInterval.equivDualNonemptyInterval.symm I)) +
        (fun I ↦ rankFun M (ProdInterval.equivDualNonemptyInterval
          ⟨(OrderDual.ofDual I).fst, ⊤, le_top⟩))) -
        (fun I ↦ zetaSum (moebiusInv (kernelFun M))
          (ProdInterval.equivDualNonemptyInterval.symm I)) := by
    funext I; let J := ProdInterval.equivDualNonemptyInterval.symm I
    have hkerJ : zetaSum (moebiusInv (kernelFun M)) J = kernelFun M J :=
      (isMoebiusInversion_iff _ _).mp hmi_ker J
    have htopJ : zetaSum (pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M))) J =
        kernelFun M ⟨J.fst, ⊤, le_top⟩ := by
      have hz := (isMoebiusInversion_iff _ _).mp hmi_top J
      rwa [pullback_apply, topSndOrderHom_apply] at hz
    have hrf := rankFun_eq_kerTop_add_rankTop_sub_ker M J.fst_le_snd
    rw [ProdInterval.equivDualNonemptyInterval.apply_symm_apply I] at hrf
    change rankFun M I = zetaSum _ J + rankFun M _ - zetaSum _ J
    rw [hkerJ, htopJ, ← ProdInterval.equivDualNonemptyInterval_symm_fst I]; exact hrf
  have h0 := congrArg moebiusInv hfun
  rw [moebiusInv_sub_of_finite, moebiusInv_add_of_finite] at h0; exact h0

/-- Kernel-to-rank persistence diagram formula (`moebiusInv` form) on any finite poset $P$ with
top element $\top$ satisfying $M(\top) = 0$. -/
theorem prop8_3_rank_diagram_formula {K : Type u} [Field K]
    {P : Type v} [PartialOrder P] [Finite P] [OrderTop P]
    (M : P ⥤ FGModuleCat.{u} K) (hTop : Subsingleton (M.obj ⊤)) :
    moebiusInv (rankFun M) =
      moebiusInv (fun I ↦
        zetaSum (pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M)))
          (ProdInterval.equivDualNonemptyInterval.symm I)) -
      moebiusInv (fun I ↦
        zetaSum (moebiusInv (kernelFun M)) (ProdInterval.equivDualNonemptyInterval.symm I)) := by
  have hzero : (fun I : (NonemptyInterval P)ᵒᵈ ↦
      rankFun M (ProdInterval.equivDualNonemptyInterval
        ⟨(OrderDual.ofDual I).fst, ⊤, le_top⟩)) = 0 :=
    funext fun I ↦ rankFun_top_eq_zero_of_subsingleton M hTop (OrderDual.ofDual I).fst
  rw [prop8_3_general_rank_diagram_formula M, hzero, moebiusInv_zero, add_zero]

/-- Explicit `IncidenceAlgebra` matrix form of the kernel-to-rank persistence diagram formula:
$\partial_{\hat P}\mathrm{rk}_M = (f_\sharp \partial_{\bar P}\ker_M)\zeta_{\bar P}\mu_{\hat P} -
(\partial_{\bar P}\ker_M)\zeta_{\bar P}\mu_{\hat P}$ when $M(\top) = 0$. -/
theorem prop8_3_rank_diagram_formula_mu {K : Type u} [Field K]
    {P : Type v} [PartialOrder P] [Finite P] [OrderTop P]
    (M : P ⥤ FGModuleCat.{u} K) (hTop : Subsingleton (M.obj ⊤))
    (I : (NonemptyInterval P)ᵒᵈ) :
    let _ : Finite (NonemptyInterval P)ᵒᵈ :=
      Finite.of_equiv (ProdInterval P) ProdInterval.equivDualNonemptyInterval
    let _ : Fintype (NonemptyInterval P)ᵒᵈ := Fintype.ofFinite _
    let _ : DecidableEq (NonemptyInterval P)ᵒᵈ := Classical.decEq _
    let _ : DecidableLE (NonemptyInterval P)ᵒᵈ := Classical.decRel _
    let _ : DecidableLT (NonemptyInterval P)ᵒᵈ := Classical.decRel _
    let _ : LocallyFiniteOrder (NonemptyInterval P)ᵒᵈ := Fintype.toLocallyFiniteOrder
    let _ : Fintype (ProdInterval P) := Fintype.ofFinite _
    let _ : DecidableLE (ProdInterval P) := Classical.decRel _
    moebiusInv (rankFun M) I =
      (∑ J : (NonemptyInterval P)ᵒᵈ,
        (∑ L : ProdInterval P,
          pushforward (diagFstOrderHom P) (moebiusInv (kernelFun M)) L *
            IncidenceAlgebra.zeta ℤ L (ProdInterval.equivDualNonemptyInterval.symm J)) *
          IncidenceAlgebra.mu ℤ J I) -
      (∑ J : (NonemptyInterval P)ᵒᵈ,
        (∑ L : ProdInterval P,
          moebiusInv (kernelFun M) L *
            IncidenceAlgebra.zeta ℤ L (ProdInterval.equivDualNonemptyInterval.symm J)) *
          IncidenceAlgebra.mu ℤ J I) := by
  classical
  let _ : Finite (NonemptyInterval P)ᵒᵈ :=
    Finite.of_equiv (ProdInterval P) ProdInterval.equivDualNonemptyInterval
  let _ : Fintype (NonemptyInterval P)ᵒᵈ := Fintype.ofFinite _
  let _ : DecidableEq (NonemptyInterval P)ᵒᵈ := Classical.decEq _
  let _ : DecidableLE (NonemptyInterval P)ᵒᵈ := Classical.decRel _
  let _ : DecidableLT (NonemptyInterval P)ᵒᵈ := Classical.decRel _
  let _ : LocallyFiniteOrder (NonemptyInterval P)ᵒᵈ := Fintype.toLocallyFiniteOrder
  let _ : Fintype (ProdInterval P) := Fintype.ofFinite _
  let _ : DecidableLE (ProdInterval P) := Classical.decRel _
  have h := DFunLike.congr_fun (prop8_3_rank_diagram_formula M hTop) I
  rw [Finsupp.sub_apply] at h
  conv_rhs at h => rw [moebiusInv_apply_eq_sum_mu, moebiusInv_apply_eq_sum_mu]
  simp_rw [zetaSum_eq_sum_zeta] at h; exact h

end RankDiagramFormula

/-! ### 4. The Fibered Barcode and Positive-Slope Rays -/

section FiberedBarcode

/-- Constructibility of persistence functors is preserved by pullback along a right adjoint. -/
theorem IsConstructibleFunctor.comp_rightAdj {K : Type u} [Field K]
    {P : Type v} [PartialOrder P] {Q : Type w} [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    {M : P ⥤ FGModuleCat.{u} K} (hM : IsConstructibleFunctor M) :
    IsConstructibleFunctor (gc.monotone_u.functor ⋙ M) := by
  rcases hM.elim with ⟨S, instS, hfin, α, β, gcS, M', ⟨eIso⟩⟩
  let _ : PartialOrder S := instS
  have hfun : (gcS.compose gc).monotone_u.functor =
      gc.monotone_u.functor ⋙ gcS.monotone_u.functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have eComp : (gcS.compose gc).monotone_u.functor ⋙ M' ≅ gc.monotone_u.functor ⋙ M :=
    eqToIso (congrArg (· ⋙ M') hfun) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft gc.monotone_u.functor eIso
  exact (IsSConstructibleFunctor.mk' hfin (f ∘ α) (β ∘ g) (gcS.compose gc) M'
    eComp).isConstructibleFunctor

/-- Pull back a `PersistenceModule` along the right adjoint of any Galois connection. -/
@[expose] noncomputable def PersistenceModule.pullbackOfGC {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    PersistenceModule.{u, v} K where
  Poset := Q; functor := gc.monotone_u.functor ⋙ M.functor
  constructible := M.constructible.comp_rightAdj gc

@[simp] theorem PersistenceModule.pullbackOfGC_poset {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    (M.pullbackOfGC gc).Poset = Q := rfl

@[simp] theorem PersistenceModule.pullbackOfGC_functor {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    (M.pullbackOfGC gc).functor = gc.monotone_u.functor ⋙ M.functor := rfl

/-- Canonical morphism `M ⟶ M.pullbackOfGC gc` in $\mathsf{PMod}$ induced by `gc`. -/
noncomputable def PersistenceModule.homOfGC {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    M ⟶ M.pullbackOfGC gc where
  leftAdj := f; rightAdj := g; gc := gc; iso_exists := ⟨Iso.refl _⟩

@[simp] theorem PersistenceModule.homOfGC_leftAdj {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    (M.homOfGC gc).leftAdj = f := by rfl

@[simp] theorem PersistenceModule.homOfGC_rightAdj {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g) :
    (M.homOfGC gc).rightAdj = g := by rfl

/-- General fibered-barcode pushforward identity for any pullback along a Galois connection
`gc : f ⊣ g`: both the kernel and birth-death diagrams push forward along `ProdInterval.map f`. -/
theorem diagramFunctor_pullbackOfGC {K : Type u} [Field K]
    (M : PersistenceModule.{u, v} K) {Q : Type v} [PartialOrder Q]
    {f : M.Poset → Q} {g : Q → M.Poset} (gc : GaloisConnection f g)
    (φ : FreePresentation M.functor) :
    pushforward (ProdInterval.map ⟨f, gc.monotone_l⟩) (moebiusInv (birthDeathFun φ)) =
        moebiusInv (birthDeathFun (φ.pullback (M.homOfGC gc))) ∧
      pushforward (ProdInterval.map ⟨f, gc.monotone_l⟩) (moebiusInv (kernelFun M.functor)) =
        moebiusInv (kernelFun (M.pullbackOfGC gc).functor) ∧
      diagramFunctor.obj (M.pullbackOfGC gc) =
        DiagramCat.of (pushforward (ProdInterval.map ⟨f, gc.monotone_l⟩)
          (moebiusInv (birthDeathFun φ))) := by
  have hmap_eq : (ProdInterval.map ⟨(M.homOfGC gc).leftAdj, (M.homOfGC gc).gc.monotone_l⟩ :
      ProdInterval M.Poset →o ProdInterval Q) = ProdInterval.map ⟨f, gc.monotone_l⟩ := by
    congr 1
  have hbd : pushforward (ProdInterval.map ⟨f, gc.monotone_l⟩) (moebiusInv (birthDeathFun φ)) =
      moebiusInv (birthDeathFun (φ.pullback (M.homOfGC gc))) := by
    change _ = (moebiusInv (birthDeathFun (φ.pullback (M.homOfGC gc))) : ProdInterval Q →₀ ℤ)
    rw [← hmap_eq]; exact diagramFunctor_map_birthDeath φ (M.homOfGC gc)
  have hker_pull : (kernelFun (M.pullbackOfGC gc).functor : ProdInterval Q → ℤ) =
      pullback (ProdInterval.map ⟨g, gc.monotone_u⟩) (kernelFun M.functor) := by
    funext J; rw [pullback_apply]
    change kernelFun (gc.monotone_u.functor ⋙ M.functor) J = _
    exact kernelFun_comp_monotone ⟨g, gc.monotone_u⟩ M.functor J
  have hker : pushforward (ProdInterval.map ⟨f, gc.monotone_l⟩) (moebiusInv (kernelFun M.functor)) =
      moebiusInv (kernelFun (M.pullbackOfGC gc).functor) := by
    change _ = moebiusInv (kernelFun (M.pullbackOfGC gc).functor : ProdInterval Q → ℤ)
    rw [hker_pull]
    exact (moebiusInv_pullback_constructible (ProdInterval.galoisConnection gc)
      (isConstructibleFun_kernelFun M)).symm
  have hobj := diagramFunctor_obj_eq_of_freePresentation (M.pullbackOfGC gc)
    (φ.pullback (M.homOfGC gc))
  rw [← hbd] at hobj; exact ⟨hbd, hker, hobj⟩

/-- Affine ray $\iota(a) = b + a v$ from $[0, \infty)$ into $[0, \infty)^n$. -/
def rayOrderHom {n : ℕ} (b v : Fin n → ℝ≥0) : ℝ≥0 →o (Fin n → ℝ≥0) where
  toFun a i := b i + v i * a; monotone' _ _ h i := by dsimp only; gcongr

@[simp] theorem rayOrderHom_apply {n : ℕ} (b v : Fin n → ℝ≥0) (a : ℝ≥0) (i : Fin n) :
    rayOrderHom b v a i = b i + v i * a := by unfold rayOrderHom; rfl

/-- Left-adjoint projection $\pi(x) = \sup_i \max(0, (x_i - b_i)/v_i)$ on $[0, \infty)^n$. -/
noncomputable def leftProjRay {n : ℕ} (b v : Fin n → ℝ≥0) (x : Fin n → ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup (fun i ↦ (x i - b i) / v i)

theorem leftProjRay_def {n : ℕ} (b v : Fin n → ℝ≥0) (x : Fin n → ℝ≥0) :
    leftProjRay b v x = Finset.univ.sup (fun i ↦ (x i - b i) / v i) := by unfold leftProjRay; rfl

/-- Galois connection $\pi \dashv \iota$ for every positive-slope ray in $[0, \infty)^n$. -/
theorem ray_galoisConnection {n : ℕ} (b v : Fin n → ℝ≥0) (hv : ∀ i, 0 < v i) :
    GaloisConnection (leftProjRay b v) (rayOrderHom b v) := by
  intro x a; rw [leftProjRay_def, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := (div_le_iff₀ (hv i)).mp (h i (Finset.mem_univ i))
    rw [mul_comm] at hi; exact tsub_le_iff_left.mp hi
  · refine (div_le_iff₀ (hv i)).mpr ?_; rw [mul_comm]; exact tsub_le_iff_left.mpr (h i)

/-- Order-preserving left-adjoint projection `leftProjRay` as an `OrderHom`. -/
noncomputable def leftProjRayOrderHom {n : ℕ} (b v : Fin n → ℝ≥0) (hv : ∀ i, 0 < v i) :
    (Fin n → ℝ≥0) →o ℝ≥0 :=
  ⟨leftProjRay b v, (ray_galoisConnection b v hv).monotone_l⟩

@[simp] theorem leftProjRayOrderHom_apply {n : ℕ} (b v : Fin n → ℝ≥0) (hv : ∀ i, 0 < v i)
    (x : Fin n → ℝ≥0) :
    leftProjRayOrderHom b v hv x = leftProjRay b v x := by unfold leftProjRayOrderHom; rfl

/-- When `[Nonempty (Fin n)]`, `(leftProjRay b v, rayOrderHom b v)` is a Galois insertion. -/
noncomputable def rayGaloisInsertion {n : ℕ} [Nonempty (Fin n)] (b v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i) : GaloisInsertion (leftProjRay b v) (rayOrderHom b v) :=
  (ray_galoisConnection b v hv).toGaloisInsertion fun a ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›; rw [leftProjRay_def]
    refine Finset.le_sup (f := fun i ↦ (rayOrderHom b v a i - b i) / v i) (Finset.mem_univ i₀) |>
      le_trans ?_
    rw [rayOrderHom_apply, add_tsub_cancel_left, mul_comm, mul_div_cancel_right₀ a (hv i₀).ne']

/-- Affine ray $\iota(a) = b + a v$ from $[0, \infty]$ into $[0, \infty]^n$. -/
noncomputable def rayENNRealOrderHom {n : ℕ} (b v : Fin n → ℝ≥0∞) :
    ℝ≥0∞ →o (Fin n → ℝ≥0∞) where
  toFun a i := b i + v i * a; monotone' _ _ h i := by dsimp only; gcongr

@[simp] theorem rayENNRealOrderHom_apply {n : ℕ} (b v : Fin n → ℝ≥0∞) (a : ℝ≥0∞) (i : Fin n) :
    rayENNRealOrderHom b v a i = b i + v i * a := by unfold rayENNRealOrderHom; rfl

/-- Left-adjoint projection from $[0, \infty]^n$ onto $[0, \infty]$ for a positive-slope ray. -/
noncomputable def leftProjRayENNReal {n : ℕ} (b v : Fin n → ℝ≥0∞) (x : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  Finset.univ.sup (fun i ↦ (x i - b i) / v i)

theorem leftProjRayENNReal_def {n : ℕ} (b v : Fin n → ℝ≥0∞) (x : Fin n → ℝ≥0∞) :
    leftProjRayENNReal b v x = Finset.univ.sup (fun i ↦ (x i - b i) / v i) := by
  unfold leftProjRayENNReal; rfl

/-- Galois connection $\pi \dashv \iota$ for every positive finite-slope ray in $[0, \infty]^n$. -/
theorem rayENNReal_galoisConnection {n : ℕ} (b v : Fin n → ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤) :
    GaloisConnection (leftProjRayENNReal b v) (rayENNRealOrderHom b v) := by
  intro x a; rw [leftProjRayENNReal_def, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact tsub_le_iff_left.mp ((ENNReal.div_le_iff' (hv0 i) (hvtop i)).mp (h i (Finset.mem_univ i)))
  · exact (ENNReal.div_le_iff' (hv0 i) (hvtop i)).mpr (tsub_le_iff_left.mpr (h i))

/-- Order-preserving left-adjoint projection `leftProjRayENNReal` as an `OrderHom`. -/
noncomputable def leftProjRayENNRealOrderHom {n : ℕ} (b v : Fin n → ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤) : (Fin n → ℝ≥0∞) →o ℝ≥0∞ :=
  ⟨leftProjRayENNReal b v, (rayENNReal_galoisConnection b v hv0 hvtop).monotone_l⟩

@[simp] theorem leftProjRayENNRealOrderHom_apply {n : ℕ} (b v : Fin n → ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤) (x : Fin n → ℝ≥0∞) :
    leftProjRayENNRealOrderHom b v hv0 hvtop x = leftProjRayENNReal b v x := by
  unfold leftProjRayENNRealOrderHom; rfl

/-- When `[Nonempty (Fin n)]` and $b_i \neq \infty$, `(leftProjRayENNReal, rayENNReal)` is a
Galois insertion. -/
noncomputable def rayENNRealGaloisInsertion {n : ℕ} [Nonempty (Fin n)] (b v : Fin n → ℝ≥0∞)
    (hb : ∀ i, b i ≠ ⊤) (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤) :
    GaloisInsertion (leftProjRayENNReal b v) (rayENNRealOrderHom b v) :=
  (rayENNReal_galoisConnection b v hv0 hvtop).toGaloisInsertion fun a ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›; rw [leftProjRayENNReal_def]
    refine Finset.le_sup (f := fun i ↦ (rayENNRealOrderHom b v a i - b i) / v i)
      (Finset.mem_univ i₀) |> le_trans ?_
    rw [rayENNRealOrderHom_apply, add_comm (b i₀), ENNReal.add_sub_cancel_right (hb i₀),
      mul_comm, ENNReal.mul_div_cancel_right (hv0 i₀) (hvtop i₀)]

/-- Restrict a constructible module on $[0, \infty)^n$ along a positive-slope ray. -/
@[expose] noncomputable def fiberSlice {K : Type u} [Field K] {n : ℕ} (b v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) : PersistenceModule.{u, 0} K :=
  (PersistenceModule.mk (Fin n → ℝ≥0) M hM).pullbackOfGC (ray_galoisConnection b v hv)

/-- Canonical morphism in $\mathsf{PMod}$ from $M$ on $[0, \infty)^n$ to `fiberSlice`. -/
noncomputable def fiberSliceHom {K : Type u} [Field K] {n : ℕ} (b v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) :
    PersistenceModule.mk (Fin n → ℝ≥0) M hM ⟶ fiberSlice b v hv M hM :=
  PersistenceModule.homOfGC _ (ray_galoisConnection b v hv)

/-- Restrict a constructible module on $[0, \infty]^n$ along a positive finite-slope ray. -/
@[expose] noncomputable def fiberSliceENNReal {K : Type u} [Field K] {n : ℕ}
    (b v : Fin n → ℝ≥0∞) (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0∞) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) : PersistenceModule.{u, 0} K :=
  (PersistenceModule.mk (Fin n → ℝ≥0∞) M hM).pullbackOfGC
    (rayENNReal_galoisConnection b v hv0 hvtop)

/-- Canonical morphism in $\mathsf{PMod}$ from $M$ on $[0, \infty]^n$ to `fiberSliceENNReal`. -/
noncomputable def fiberSliceENNRealHom {K : Type u} [Field K] {n : ℕ} (b v : Fin n → ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0∞) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) :
    PersistenceModule.mk (Fin n → ℝ≥0∞) M hM ⟶ fiberSliceENNReal b v hv0 hvtop M hM :=
  PersistenceModule.homOfGC _ (rayENNReal_galoisConnection b v hv0 hvtop)

/-- **Fibered barcode pushforward theorem** on $[0, \infty)^n$: the diagram of the 1-parameter
slice along a positive-slope ray equals the pushforward along `leftProjRay`, and is nonnegative. -/
theorem prop8_4_fibered_barcode {K : Type u} [Field K] {n : ℕ} (b v : Fin n → ℝ≥0)
    (hv : ∀ i, 0 < v i)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) (φ : FreePresentation M) :
    let Slice := fiberSlice b v hv M hM
    let φSlice := φ.pullback (fiberSliceHom b v hv M hM)
    pushforward (ProdInterval.map (leftProjRayOrderHom b v hv)) (moebiusInv (birthDeathFun φ)) =
        moebiusInv (birthDeathFun φSlice) ∧
      DiagEquiv (pushforward (ProdInterval.map (leftProjRayOrderHom b v hv))
          (moebiusInv (birthDeathFun φ))) (moebiusInv (birthDeathFun φSlice)) ∧
      pushforward (ProdInterval.map (leftProjRayOrderHom b v hv)) (moebiusInv (kernelFun M)) =
        moebiusInv (kernelFun Slice.functor) ∧
      diagramFunctor.obj Slice = DiagramCat.of (pushforward
        (ProdInterval.map (leftProjRayOrderHom b v hv)) (moebiusInv (birthDeathFun φ))) ∧
      (∀ I : ProdInterval ℝ≥0, 0 ≤ moebiusInv (birthDeathFun φSlice) I) := by
  have hmain := diagramFunctor_pullbackOfGC
    (PersistenceModule.mk (Fin n → ℝ≥0) M hM) (ray_galoisConnection b v hv) φ
  have hord : leftProjRayOrderHom b v hv =
      ⟨leftProjRay b v, (ray_galoisConnection b v hv).monotone_l⟩ :=
    OrderHom.ext _ _ (funext (leftProjRayOrderHom_apply b v hv))
  dsimp only; rw [hord]
  refine ⟨hmain.1, hmain.1 ▸ DiagEquiv.refl _, hmain.2.1, hmain.2.2, fun I ↦ ?_⟩
  exact positivity_linearOrder (fiberSlice b v hv M hM).constructible
    (φ.pullback (fiberSliceHom b v hv M hM)) I

/-- **Fibered barcode pushforward theorem** on $[0, \infty]^n$: the diagram of the 1-parameter
slice along a positive finite-slope ray equals the pushforward along `leftProjRayENNReal`, and is
nonnegative. -/
theorem prop8_4_fibered_barcode_ennreal {K : Type u} [Field K] {n : ℕ} (b v : Fin n → ℝ≥0∞)
    (hv0 : ∀ i, v i ≠ 0) (hvtop : ∀ i, v i ≠ ⊤)
    (M : @CategoryTheory.Functor (Fin n → ℝ≥0∞) (Preorder.smallCategory _) (FGModuleCat.{u} K) _)
    (hM : IsConstructibleFunctor M) (φ : FreePresentation M) :
    let Slice := fiberSliceENNReal b v hv0 hvtop M hM
    let φSlice := φ.pullback (fiberSliceENNRealHom b v hv0 hvtop M hM)
    pushforward (ProdInterval.map (leftProjRayENNRealOrderHom b v hv0 hvtop))
          (moebiusInv (birthDeathFun φ)) = moebiusInv (birthDeathFun φSlice) ∧
      DiagEquiv (pushforward (ProdInterval.map (leftProjRayENNRealOrderHom b v hv0 hvtop))
          (moebiusInv (birthDeathFun φ))) (moebiusInv (birthDeathFun φSlice)) ∧
      pushforward (ProdInterval.map (leftProjRayENNRealOrderHom b v hv0 hvtop))
          (moebiusInv (kernelFun M)) = moebiusInv (kernelFun Slice.functor) ∧
      diagramFunctor.obj Slice = DiagramCat.of (pushforward
        (ProdInterval.map (leftProjRayENNRealOrderHom b v hv0 hvtop))
        (moebiusInv (birthDeathFun φ))) ∧
      (∀ I : ProdInterval ℝ≥0∞, 0 ≤ moebiusInv (birthDeathFun φSlice) I) := by
  have hmain := diagramFunctor_pullbackOfGC
    (PersistenceModule.mk (Fin n → ℝ≥0∞) M hM) (rayENNReal_galoisConnection b v hv0 hvtop) φ
  have hord : leftProjRayENNRealOrderHom b v hv0 hvtop =
      ⟨leftProjRayENNReal b v, (rayENNReal_galoisConnection b v hv0 hvtop).monotone_l⟩ :=
    OrderHom.ext _ _ (funext (leftProjRayENNRealOrderHom_apply b v hv0 hvtop))
  dsimp only; rw [hord]
  refine ⟨hmain.1, hmain.1 ▸ DiagEquiv.refl _, hmain.2.1, hmain.2.2, fun I ↦ ?_⟩
  exact positivity_linearOrder (fiberSliceENNReal b v hv0 hvtop M hM).constructible
    (φ.pullback (fiberSliceENNRealHom b v hv0 hvtop M hM)) I

/-- **Discrepancy witnesses for the fibered-barcode adjoint description**:
1. For $\iota(a) = (a, a)$ in $[0, \infty)^2$, $\pi_{\max}(x) = \max \{a \mid \iota(a) \le x\}$
   is a right adjoint ($\iota \dashv \pi_{\max}$), not a left adjoint.
2. With positive intercept $b = (0, 1)$, $\{a \ge 0 \mid \iota(a) \le (1, 0)\} = \emptyset$
   and $\iota(1) \le (1, 3)$ whereas `leftProjRay` gives $(1, 3) \le \iota(2)$.
3. A horizontal ray $v = (1, 0)$ admits no left adjoint at all. -/
theorem erratum_prop8_4_counterexamples :
    (let ι : ℝ≥0 → (Fin 2 → ℝ≥0) := fun a ↦ ![a, a]
     let πMax : (Fin 2 → ℝ≥0) → ℝ≥0 := fun x ↦ min (x 0) (x 1)
     (∀ x, IsGreatest {a : ℝ≥0 | ι a ≤ x} (πMax x)) ∧ GaloisConnection ι πMax ∧
       ¬ GaloisConnection πMax ι ∧ (πMax ![1, 2] ≤ (1 : ℝ≥0) ∧ ¬ (![1, 2] ≤ ι 1))) ∧
    (let ι := rayOrderHom ![0, 1] ![1, 1]
     {a : ℝ≥0 | ι a ≤ ![1, 0]} = ∅ ∧ (¬ ∃ m, IsGreatest {a : ℝ≥0 | ι a ≤ ![1, 0]} m) ∧
       (¬ ∃ π : (Fin 2 → ℝ≥0) → ℝ≥0, GaloisConnection ι π) ∧
       (ι 1 ≤ ![1, 3] ∧ ¬ (![1, 3] ≤ ι 1)) ∧
       (![1, 3] ≤ ι (leftProjRay ![0, 1] ![1, 1] ![1, 3]))) ∧
    (∀ b : Fin 2 → ℝ≥0,
      ¬ ∃ π : (Fin 2 → ℝ≥0) → ℝ≥0, GaloisConnection π (rayOrderHom b ![1, 0])) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let ι : ℝ≥0 → (Fin 2 → ℝ≥0) := fun a ↦ ![a, a]
    let πMax : (Fin 2 → ℝ≥0) → ℝ≥0 := fun x ↦ min (x 0) (x 1)
    have hgc : GaloisConnection ι πMax := fun a x ↦ by
      change (∀ i : Fin 2, ι a i ≤ x i) ↔ a ≤ min (x 0) (x 1)
      rw [Fin.forall_fin_two, le_min_iff]; rfl
    have hx : πMax ![1, 2] ≤ (1 : ℝ≥0) := by change min (1 : ℝ≥0) 2 ≤ 1; simp
    have hnot : ¬ (![1, 2] ≤ ι 1) := fun h ↦ by
      have h1 := h 1; change (2 : ℝ≥0) ≤ 1 at h1; norm_num at h1
    refine ⟨fun x ↦ isGreatest_of_galoisConnection hgc x, hgc, ?_, hx, hnot⟩
    exact fun hbad ↦ hnot ((hbad ![1, 2] 1).mp hx)
  · dsimp only; let ι := rayOrderHom ![0, 1] ![1, 1]
    have hempty : {a : ℝ≥0 | ι a ≤ ![1, 0]} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := h 1; change (1 : ℝ≥0) + 1 * a ≤ 0 at h1
      exact (not_le_of_gt (add_pos_of_pos_of_nonneg one_pos zero_le)) h1
    have hnoMax : ¬ ∃ m, IsGreatest {a : ℝ≥0 | ι a ≤ ![1, 0]} m := fun ⟨m, hm, _⟩ ↦ by
      rw [hempty] at hm; exact hm
    have hnoRight : ¬ ∃ π : (Fin 2 → ℝ≥0) → ℝ≥0, GaloisConnection ι π := fun ⟨π, hgc⟩ ↦
      hnoMax ⟨π ![1, 0], isGreatest_of_galoisConnection hgc ![1, 0]⟩
    have hbelow : ι 1 ≤ ![1, 3] := fun i ↦ by fin_cases i <;> norm_num [ι]
    have hnotAbove : ¬ (![1, 3] ≤ ι 1) := fun h ↦ by have h1 := h 1; norm_num [ι] at h1
    have hleftAbove : ![1, 3] ≤ ι (leftProjRay ![0, 1] ![1, 1] ![1, 3]) := by
      have hv : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ≥0) i := fun i ↦ by
        fin_cases i <;> exact one_pos
      exact (ray_galoisConnection ![0, 1] ![1, 1] hv).le_u_l ![1, 3]
    exact ⟨hempty, hnoMax, hnoRight, ⟨hbelow, hnotAbove⟩, hleftAbove⟩
  · intro b ⟨π, hgc⟩
    have hx := hgc.le_u_l ![0, b 1 + 1] 1
    change b 1 + 1 ≤ b 1 + 0 * π ![0, b 1 + 1] at hx
    rw [zero_mul, add_zero] at hx; exact not_le_of_gt (lt_add_of_pos_right (b 1) one_pos) hx

end FiberedBarcode

end Papers.arxiv_2201_06650
