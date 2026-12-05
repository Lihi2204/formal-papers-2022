module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Representability of the Direct Sum of $q$-Matroids", arXiv:2211.11626,
   https://arxiv.org/abs/2211.11626, DOI: https://doi.org/10.1007/s10801-025-01438-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11626.Defs
public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.QMatroid.DirectSum
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Paving $q$-Matroids, Block-Diagonal Representations, and Rank-Support Obstructions

This module formalizes the paving $q$-matroid construction, the $k$-dimensional circuits of a
direct sum of paving $q$-matroids, the block-diagonal representation theorem for direct sums,
and the dual rank-support obstruction theorem of Gluesing-Luerssen and Jany (2025).

## Main declarations

- `Papers.arxiv_2211_11626.ofPavingFamily`, `Papers.arxiv_2211_11626.ofPavingFamily_def`,
  `Papers.arxiv_2211_11626.ofPavingFamily_rk_apply`,
  `Papers.arxiv_2211_11626.ofPavingFamily_rk_of_mem`,
  `Papers.arxiv_2211_11626.ofPavingFamily_rk_of_not_mem`,
  `Papers.arxiv_2211_11626.ofPavingFamily_rank`,
  `Papers.arxiv_2211_11626.ofPavingFamily_isIndep_iff`,
  `Papers.arxiv_2211_11626.ofPavingFamily_isCircuit_iff`,
  `Papers.arxiv_2211_11626.ofPavingFamily_isPaving`: paving $q$-matroids from $k$-subspace
  families (`E-Pav`).
- `Papers.arxiv_2211_11626.directSum_isCircuit_finrank_ge_of_isPaving`,
  `Papers.arxiv_2211_11626.directSum_isCircuit_finrank_eq_iff_of_isPaving`,
  `Papers.arxiv_2211_11626.paving_directSum_isCircuit_finrank_eq_one_counterexample`:
  circuit dimension bound, sharp `k ≠ 1` characterization, and rank-`1` counterexample
  (`P-PavDS`).
- `Papers.arxiv_2211_11626.directSum_isRepresentable_exists_blockDiagMatrix`,
  `Papers.arxiv_2211_11626.directSum_isRepresentable_exists_blockDiagMatrix'`,
  `Papers.arxiv_2211_11626.isRepresentable_components_of_directSum`: block-diagonal matrix
  representations for representable direct sums (`T-DSReprMat`).
- `Papers.arxiv_2211_11626.directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving`,
  `Papers.arxiv_2211_11626.suppCPerp_rank_one_counterexample`: dual rank-support obstruction
  with sharp `2 ≤ k` hypothesis and rank-`1` counterexample (`T-SuppCPerp`).

## Source correspondence

In `main.tex`:
- Example `E-Pav` (L450–461): `ofPavingFamily` and its rank, independence, circuit, and paving API.
- Proposition `P-PavDS` (L467–508): `directSum_isCircuit_finrank_ge_of_isPaving` and
  `directSum_isCircuit_finrank_eq_iff_of_isPaving` (`k ≠ 1`), plus
  `paving_directSum_isCircuit_finrank_eq_one_counterexample`.
- Theorem `T-DSReprMat` (L513–551): `directSum_isRepresentable_exists_blockDiagMatrix`,
  `directSum_isRepresentable_exists_blockDiagMatrix'`, `isRepresentable_components_of_directSum`.
- Theorem `T-SuppCPerp` (L570–606): `directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving` (`2 ≤ k`),
  plus `suppCPerp_rank_one_counterexample`.

## Formalization Notes
- Proposition `P-PavDS` (`main.tex`, L467–508) claims at L500–501
  that `ρ₂(π₂(C)) = 0` forces `π₂(C) = 0` by the paving property of `M₂`. This fails at `k = 1`
  when both summands have loops (e.g. `ofMatrix (ZMod 2) !![0, 1]`): the diagonal line
  `⟨(![1, 0], ![1, 0])⟩` is a `1`-dimensional circuit of `M₁ ⊕ M₂` not of the form `C₁ ⊕ 0` or
  `0 ⊕ C₂` (`paving_directSum_isCircuit_finrank_eq_one_counterexample`). The characterization holds
  sharply for `k ≠ 1` (`directSum_isCircuit_finrank_eq_iff_of_isPaving`).
- Theorem `T-SuppCPerp` (`main.tex`, L570–606) invokes `P-PavDS` at
  `k` and fails for `k = 0` and `k = 1`: with `G₁ = G₂ = !![0, 1]` over `ZMod 2` and
  `v₁ = v₂ = ![1, 0]`, all hypotheses hold for `k = 1 > 0` yet `M₁ ⊕ M₂` equals the
  block-diagonal representation (`suppCPerp_rank_one_counterexample`). The obstruction holds
  sharply for `2 ≤ k` (`directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving`).
-/

public section

namespace Papers.arxiv_2211_11626

open QMatroid Submodule
open scoped Matrix

/-! ### 1. Paving $q$-Matroids from Subspace Families (`E-Pav`) -/

section PavingFamily

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The paving $q$-matroid (`E-Pav`) associated to a collection `S` of `k`-dimensional subspaces
of `E` (`1 ≤ k`) whose pairwise intersections have dimension at most `k - 2`. -/
@[expose] noncomputable def ofPavingFamily {k : ℕ} (hk1 : 1 ≤ k)
    (S : Set (Submodule F E)) (hS_dim : ∀ X ∈ S, Module.finrank F X = k)
    (hS_pair : S.Pairwise (fun X Y ↦ Module.finrank F ↥(X ⊓ Y) + 2 ≤ k)) : QMatroid F E where
  rk V := @ite ℕ (V ∈ S) (Classical.propDecidable _) (k - 1) (min k (Module.finrank F V))
  rk_le_finrank V := by
    by_cases hV : V ∈ S
    · simp [hV, hS_dim V hV]
    · simp [hV]
  rk_mono V W hVW := by
    have hdim := Submodule.finrank_mono hVW
    by_cases hV : V ∈ S <;> by_cases hW : W ∈ S
    · simp [hV, hW]
    · have hVk := hS_dim V hV; simp only [hV, hW, ↓reduceIte]; omega
    · have hWk := hS_dim W hW
      have hlt : Module.finrank F V < k := lt_of_le_of_ne (hWk ▸ hdim) fun hEq ↦
        hV (Submodule.eq_of_le_of_finrank_eq hVW (hEq.trans hWk.symm) ▸ hW)
      simp only [hV, hW, ↓reduceIte]; omega
    · simp only [hV, hW, ↓reduceIte]; exact min_le_min le_rfl hdim
  rk_submodular V W := by
    let r : Submodule F E → ℕ := fun U ↦
      @ite ℕ (U ∈ S) (Classical.propDecidable _) (k - 1) (min k (Module.finrank F U))
    have hle_min : ∀ U : Submodule F E, r U ≤ min k (Module.finrank F U) := fun U ↦ by
      by_cases hU : U ∈ S
      · simp [r, hU, hS_dim U hU]
      · simp [r, hU]
    have hle_fin : ∀ U : Submodule F E, r U ≤ Module.finrank F U := fun U ↦
      (hle_min U).trans (min_le_right _ _)
    have hmem_not : ∀ {A B : Submodule F E}, A ∈ S → B ∉ S →
        r (A ⊔ B) + r (A ⊓ B) ≤ r A + r B := fun {A B} hA hB ↦ by
      have hAk := hS_dim A hA
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
      have hsup := hle_min (A ⊔ B); have hinf := hle_min (A ⊓ B)
      have hrA : r A = k - 1 := by simp [r, hA]
      have hrB : r B = min k (Module.finrank F B) := by simp [r, hB]
      by_cases hBk : k ≤ Module.finrank F B
      · have hinf_dim := (Submodule.finrank_mono (inf_le_left : A ⊓ B ≤ A)).trans_eq hAk
        have hinf_rk : r (A ⊓ B) ≤ k - 1 := by
          by_cases h : A ⊓ B ∈ S
          · simp [r, h]
          · have hne : Module.finrank F ↥(A ⊓ B) ≠ k := fun hEq ↦ by
              have heqA : A ⊓ B = A :=
                Submodule.eq_of_le_of_finrank_eq inf_le_left (hEq.trans hAk.symm)
              exact h (heqA.symm ▸ hA)
            simp only [r, h, ↓reduceIte]; omega
        omega
      · have hinf_dim := Submodule.finrank_mono (inf_le_right : A ⊓ B ≤ B)
        have hinf_not : A ⊓ B ∉ S := fun h ↦ by have := hS_dim _ h; omega
        have hrinf : r (A ⊓ B) = Module.finrank F ↥(A ⊓ B) := by
          simp only [r, hinf_not, ↓reduceIte]; omega
        by_cases hBA : B ≤ A
        · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA, hrA, hrB]
        · have hinf_lt : A ⊓ B < B := lt_of_le_of_ne (inf_le_right : A ⊓ B ≤ B)
            fun (hEq : A ⊓ B = B) ↦ hBA (hEq ▸ (inf_le_left : A ⊓ B ≤ A))
          have hdim_lt := Submodule.finrank_lt_finrank_of_lt hinf_lt
          omega
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
    change r (V ⊔ W) + r (V ⊓ W) ≤ r V + r W
    by_cases hV : V ∈ S <;> by_cases hW : W ∈ S
    · by_cases hEq : V = W
      · subst hEq; simp
      · have hpair := hS_pair hV hW hEq
        have hVk := hS_dim V hV; have hWk := hS_dim W hW
        have hinf_not : V ⊓ W ∉ S := fun h ↦ by have := hS_dim _ h; omega
        have hsup_not : V ⊔ W ∉ S := fun h ↦ by have := hS_dim _ h; omega
        simp only [r, hV, hW, hsup_not, hinf_not, ↓reduceIte]; omega
    · exact hmem_not hV hW
    · rw [sup_comm V W, inf_comm V W, add_comm (r V)]
      exact hmem_not hW hV
    · have hsup_k := (hle_min (V ⊔ W)).trans (min_le_left _ _)
      have hsup_d := hle_fin (V ⊔ W)
      have hinf_k := (hle_min (V ⊓ W)).trans (min_le_left _ _)
      have hinf_d := hle_fin (V ⊓ W)
      have hinf_V := Submodule.finrank_mono (inf_le_left : V ⊓ W ≤ V)
      have hinf_W := Submodule.finrank_mono (inf_le_right : V ⊓ W ≤ W)
      have hrV : r V = min k (Module.finrank F V) := by simp [r, hV]
      have hrW : r W = min k (Module.finrank F W) := by simp [r, hW]
      rw [hrV, hrW]; omega

section PavingAPI

variable {k : ℕ} (hk1 : 1 ≤ k)
  (S : Set (Submodule F E)) (hS_dim : ∀ X ∈ S, Module.finrank F X = k)
  (hS_pair : S.Pairwise (fun X Y ↦ Module.finrank F ↥(X ⊓ Y) + 2 ≤ k))

/-- Unfolded definition of the rank function of `ofPavingFamily`. -/
theorem ofPavingFamily_def (V : Submodule F E) :
    (ofPavingFamily hk1 S hS_dim hS_pair).rk V =
      @ite ℕ (V ∈ S) (Classical.propDecidable _) (k - 1) (min k (Module.finrank F V)) := rfl

/-- Rank evaluation on `ofPavingFamily`. -/
@[simp, grind =] theorem ofPavingFamily_rk_apply (V : Submodule F E) :
    (ofPavingFamily hk1 S hS_dim hS_pair).rk V =
      @ite ℕ (V ∈ S) (Classical.propDecidable _) (k - 1) (min k (Module.finrank F V)) := rfl

/-- Rank of a member of `S` in `ofPavingFamily` equals `k - 1`. -/
theorem ofPavingFamily_rk_of_mem {V : Submodule F E} (hV : V ∈ S) :
    (ofPavingFamily hk1 S hS_dim hS_pair).rk V = k - 1 := by simp [hV]

/-- Rank of a subspace outside `S` in `ofPavingFamily` equals `min k (Module.finrank F V)`. -/
theorem ofPavingFamily_rk_of_not_mem {V : Submodule F E} (hV : V ∉ S) :
    (ofPavingFamily hk1 S hS_dim hS_pair).rk V = min k (Module.finrank F V) := by simp [hV]

/-- Ambient rank of `ofPavingFamily` equals `k` whenever `k < finrank F E`. -/
@[simp] theorem ofPavingFamily_rank (hkn : k < Module.finrank F E) :
    (ofPavingFamily hk1 S hS_dim hS_pair).rank = k := by
  have htop : (⊤ : Submodule F E) ∉ S := fun h ↦ by
    have := hS_dim ⊤ h; rw [finrank_top] at this; omega
  rw [rank_def, ofPavingFamily_rk_of_not_mem hk1 S hS_dim hS_pair htop, finrank_top]; omega

/-- A subspace is independent in `ofPavingFamily` iff its dimension is at most `k` and it does
not belong to `S`. -/
theorem ofPavingFamily_isIndep_iff (I : Submodule F E) :
    (ofPavingFamily hk1 S hS_dim hS_pair).IsIndep I ↔
      Module.finrank F I ≤ k ∧ I ∉ S := by
  rw [isIndep_def]
  by_cases hI : I ∈ S
  · rw [ofPavingFamily_rk_of_mem hk1 S hS_dim hS_pair hI, hS_dim I hI]
    simp only [hI, not_true_eq_false, and_false, iff_false]; omega
  · rw [ofPavingFamily_rk_of_not_mem hk1 S hS_dim hS_pair hI]
    simp only [hI, not_false_eq_true, and_true]; omega

/-- Circuits of `ofPavingFamily` are precisely the subspaces in `S` together with the
`(k + 1)`-dimensional subspaces containing no subspace in `S`. -/
theorem ofPavingFamily_isCircuit_iff (C : Submodule F E) :
    (ofPavingFamily hk1 S hS_dim hS_pair).IsCircuit C ↔
      C ∈ S ∨ (Module.finrank F C = k + 1 ∧ ∀ X ∈ S, ¬ X ≤ C) := by
  rw [isCircuit_def, isDep_def, ofPavingFamily_isIndep_iff]
  constructor
  · rintro ⟨hdep, hmin⟩
    by_cases hCS : C ∈ S
    · exact Or.inl hCS
    · right
      rw [not_and_or, not_not] at hdep
      have hk1C : k + 1 ≤ Module.finrank F C := by
        rcases hdep with hgt | hmem
        · omega
        · exact absurd hmem hCS
      have hdimC : Module.finrank F C = k + 1 := by
        by_contra hne
        have hlt : k + 1 < Module.finrank F C := lt_of_le_of_ne hk1C (Ne.symm hne)
        obtain ⟨D, hDC, hdimD⟩ := Submodule.exists_le_and_finrank_eq C hlt.le
        have hDlt : D < C := lt_of_le_of_ne hDC fun hEq ↦ by subst hEq; omega
        have hDind := (ofPavingFamily_isIndep_iff hk1 S hS_dim hS_pair D).mp (hmin D hDlt)
        omega
      refine ⟨hdimC, fun X hXS hXC ↦ ?_⟩
      have hXdim := hS_dim X hXS
      have hXlt : X < C := lt_of_le_of_ne hXC fun hEq ↦ by subst hEq; omega
      exact ((ofPavingFamily_isIndep_iff hk1 S hS_dim hS_pair X).mp (hmin X hXlt)).2 hXS
  · rintro (hCS | ⟨hdimC, hno⟩)
    · refine ⟨fun h ↦ h.2 hCS, fun D hDC ↦ ?_⟩
      rw [ofPavingFamily_isIndep_iff]
      have hDlt := Submodule.finrank_lt_finrank_of_lt hDC
      have hCk := hS_dim C hCS
      exact ⟨by omega, fun hDS ↦ by have := hS_dim D hDS; omega⟩
    · refine ⟨fun h ↦ by omega, fun D hDC ↦ ?_⟩
      rw [ofPavingFamily_isIndep_iff]
      have hDlt := Submodule.finrank_lt_finrank_of_lt hDC
      exact ⟨by omega, fun hDS ↦ hno D hDS hDC.le⟩

/-- Every $q$-matroid of the form `ofPavingFamily` is paving. -/
theorem ofPavingFamily_isPaving :
    IsPaving (ofPavingFamily hk1 S hS_dim hS_pair) := by
  intro C hC
  have hrk : (ofPavingFamily hk1 S hS_dim hS_pair).rank ≤ k := by
    rw [rank_def, ofPavingFamily_rk_apply]
    by_cases htop : (⊤ : Submodule F E) ∈ S
    · simp [htop]
    · simp [htop]
  rcases (ofPavingFamily_isCircuit_iff hk1 S hS_dim hS_pair C).mp hC with
    hCS | ⟨hdimC, _⟩
  · exact hrk.trans (hS_dim C hCS).ge
  · omega

end PavingAPI

end PavingFamily

/-! ### 2. Circuits of the Direct Sum of Paving $q$-Matroids (`P-PavDS`) -/

section PavingDirectSum

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

private lemma finrank_prod_submodule (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Module.finrank F ↥(V₁.prod V₂) = Module.finrank F V₁ + Module.finrank F V₂ :=
  (V₁.prodEquiv V₂).finrank_eq.trans (Module.finrank_prod (R := F))

omit [FiniteDimensional F E₂] in
private lemma finrank_map_le (f : E₁ →ₗ[F] E₂) (V : Submodule F E₁) :
    Module.finrank F (V.map f) ≤ Module.finrank F V := by
  have hle := LinearMap.finrank_range_add_finrank_ker (f.comp V.subtype)
  have hr : LinearMap.range (f.comp V.subtype) = V.map f := by ext y; simp [Submodule.mem_map]
  rw [hr] at hle; omega

private lemma not_mem_excessSet_of_proj_lt {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {k : ℕ}
    (hPav₁ : IsPaving M₁) (hPav₂ : IsPaving M₂) (hrk₁ : M₁.rank = k) (hrk₂ : M₂.rank = k)
    {C : Submodule F (E₁ × E₂)}
    (h1 : Module.finrank F (C.map (LinearMap.fst F E₁ E₂)) < k)
    (h2 : Module.finrank F (C.map (LinearMap.snd F E₁ E₂)) < k) :
    C ∉ directSumExcessSet M₁ M₂ := by
  intro hexc
  rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply] at hexc
  let C₁ := C.map (LinearMap.fst F E₁ E₂)
  let C₂ := C.map (LinearMap.snd F E₁ E₂)
  have hle_prod : C ≤ C₁.prod C₂ := fun ⟨x₁, x₂⟩ hx ↦
    ⟨⟨(x₁, x₂), hx, rfl⟩, ⟨(x₁, x₂), hx, rfl⟩⟩
  have hdim_le : Module.finrank F C ≤ Module.finrank F C₁ + Module.finrank F C₂ :=
    (Submodule.finrank_mono hle_prod).trans_eq (finrank_prod_submodule C₁ C₂)
  have hI₁ : M₁.IsIndep C₁ := by
    by_contra hdep
    have hge := hrk₁ ▸ (isPaving_iff_forall_isDep M₁).mp hPav₁ C₁ hdep
    dsimp only [C₁] at hge ⊢; omega
  have hI₂ : M₂.IsIndep C₂ := by
    by_contra hdep
    have hge := hrk₂ ▸ (isPaving_iff_forall_isDep M₂).mp hPav₂ C₂ hdep
    dsimp only [C₂] at hge ⊢; omega
  rw [hI₁.rk_eq_finrank, hI₂.rk_eq_finrank] at hexc
  omega

/-- Every circuit of the direct sum of two paving $q$-matroids of rank `k` has dimension at
least `k`. -/
theorem directSum_isCircuit_finrank_ge_of_isPaving
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {k : ℕ}
    (hPav₁ : IsPaving M₁) (hPav₂ : IsPaving M₂) (hrk₁ : M₁.rank = k) (hrk₂ : M₂.rank = k)
    {C : Submodule F (E₁ × E₂)} (hC : (M₁.directSum M₂).IsCircuit C) :
    k ≤ Module.finrank F C := by
  by_contra hlt
  push Not at hlt
  exact not_mem_excessSet_of_proj_lt hPav₁ hPav₂ hrk₁ hrk₂
    ((finrank_map_le _ C).trans_lt hlt) ((finrank_map_le _ C).trans_lt hlt)
    ((directSum_isCircuit_iff_minimal_excessSet M₁ M₂ C).mp hC).prop

private lemma directSum_isCircuit_finrank_eq_of_proj_eq
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {k : ℕ}
    (hPav₁ : IsPaving M₁) (hPav₂ : IsPaving M₂) (hrk₁ : M₁.rank = k) (hrk₂ : M₂.rank = k)
    (hk2 : 2 ≤ k) {C : Submodule F (E₁ × E₂)}
    (hC_exc : C ∈ directSumExcessSet M₁ M₂)
    (hC_dim : Module.finrank F C = k)
    (hdim₁ : Module.finrank F (C.map (LinearMap.fst F E₁ E₂)) = k) :
    ∃ C₁ : Submodule F E₁, M₁.IsCircuit C₁ ∧ Module.finrank F C₁ = k ∧
      C = C₁.map (LinearMap.inl F E₁ E₂) := by
  rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply] at hC_exc
  let C₁ := C.map (LinearMap.fst F E₁ E₂)
  let C₂ := C.map (LinearMap.snd F E₁ E₂)
  have hC₁_dep : M₁.IsDep C₁ := by rw [isDep_iff_rk_lt_finrank]; dsimp only [C₁]; omega
  have hC₁_circ : M₁.IsCircuit C₁ := by
    refine ⟨hC₁_dep, fun D hDC ↦ ?_⟩
    by_contra hdep
    have hge := (isPaving_iff_forall_isDep M₁).mp hPav₁ D hdep
    have hlt := Submodule.finrank_lt_finrank_of_lt hDC
    dsimp only [C₁] at hlt; omega
  have hC₁_rk := isCircuit_rk_add_one_eq_finrank hC₁_circ
  have hC₂_rk : M₂.rk C₂ = 0 := by dsimp only [C₁, C₂] at hC₁_rk ⊢; omega
  have hC₂_bot : C₂ = ⊥ := by
    by_contra hne
    obtain ⟨y, hyC₂, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hL_rk : M₂.rk (F ∙ y) = 0 := Nat.eq_zero_of_le_zero
      (hC₂_rk ▸ M₂.rk_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyC₂)))
    have hL_dim : Module.finrank F (F ∙ y) = 1 := finrank_span_singleton hy0
    have hge := (isPaving_iff_forall_isDep M₂).mp hPav₂ (F ∙ y)
      (by rw [isDep_iff_rk_lt_finrank]; omega)
    omega
  have hle_inl : C ≤ C₁.map (LinearMap.inl F E₁ E₂) := by
    rw [Submodule.map_inl]
    rintro ⟨x₁, x₂⟩ hx
    refine ⟨⟨(x₁, x₂), hx, rfl⟩, ?_⟩
    have hx₂ : x₂ ∈ C₂ := ⟨(x₁, x₂), hx, rfl⟩
    rwa [hC₂_bot, Submodule.mem_bot] at hx₂
  have hdim_inl : Module.finrank F (C₁.map (LinearMap.inl F E₁ E₂)) = k :=
    (Submodule.equivMapOfInjective (LinearMap.inl F E₁ E₂) LinearMap.inl_injective
      C₁).finrank_eq.symm.trans hdim₁
  exact ⟨C₁, hC₁_circ, hdim₁, Submodule.eq_of_le_of_finrank_eq hle_inl (by omega)⟩

/-- For `k ≠ 1`, the `k`-dimensional circuits of the direct sum of two paving $q$-matroids of rank
`k` are precisely the images `C₁.map inl` and `C₂.map inr` of the `k`-dimensional circuits of
`M₁` and `M₂` (note `Submodule.map_inl` / `Submodule.map_inr` identify these with `C₁.prod ⊥` and
`⊥.prod C₂`). Fails at `k = 1` when both summands have loops; see
`paving_directSum_isCircuit_finrank_eq_one_counterexample`. -/
theorem directSum_isCircuit_finrank_eq_iff_of_isPaving
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {k : ℕ}
    (hPav₁ : IsPaving M₁) (hPav₂ : IsPaving M₂) (hrk₁ : M₁.rank = k) (hrk₂ : M₂.rank = k)
    (hk : k ≠ 1) (C : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).IsCircuit C ∧ Module.finrank F C = k ↔
      (∃ C₁, M₁.IsCircuit C₁ ∧ Module.finrank F C₁ = k ∧ C = C₁.map (LinearMap.inl F E₁ E₂)) ∨
        (∃ C₂, M₂.IsCircuit C₂ ∧ Module.finrank F C₂ = k ∧
          C = C₂.map (LinearMap.inr F E₁ E₂)) := by
  constructor
  · rintro ⟨hC, hC_dim⟩
    by_cases hk0 : k = 0
    · subst hk0; exact absurd (finrank_eq_zero.mp hC_dim ▸ hC) (M₁.directSum M₂).not_isCircuit_bot
    · have hk2 : 2 ≤ k := by omega
      have hexc := ((directSum_isCircuit_iff_minimal_excessSet M₁ M₂ C).mp hC).prop
      have hle₁ := (finrank_map_le (LinearMap.fst F E₁ E₂) C).trans_eq hC_dim
      have hle₂ := (finrank_map_le (LinearMap.snd F E₁ E₂) C).trans_eq hC_dim
      by_cases h1 : Module.finrank F (C.map (LinearMap.fst F E₁ E₂)) = k
      · exact Or.inl (directSum_isCircuit_finrank_eq_of_proj_eq hPav₁ hPav₂ hrk₁ hrk₂ hk2
          hexc hC_dim h1)
      · by_cases h2 : Module.finrank F (C.map (LinearMap.snd F E₁ E₂)) = k
        · right
          let swap := LinearEquiv.prodComm F E₁ E₂
          have hCswap_circ : (M₂.directSum M₁).IsCircuit (C.map swap.toLinearMap) :=
            ((M₁.directSumCommEquiv M₂).map_isCircuit_iff C).mpr hC
          have hCswap_dim : Module.finrank F (C.map swap.toLinearMap) = k :=
            (Submodule.equivMapOfInjective swap.toLinearMap swap.injective
              C).finrank_eq.symm.trans hC_dim
          have hswap_exc := ((directSum_isCircuit_iff_minimal_excessSet M₂ M₁
            (C.map swap.toLinearMap)).mp hCswap_circ).prop
          have hmap_fst : (C.map swap.toLinearMap).map (LinearMap.fst F E₂ E₁) =
              C.map (LinearMap.snd F E₁ E₂) := by rw [← Submodule.map_comp]; rfl
          obtain ⟨C₂', hC₂'_circ, hC₂'_dim, hCswap_eq⟩ :=
            directSum_isCircuit_finrank_eq_of_proj_eq hPav₂ hPav₁ hrk₂ hrk₁ hk2
              hswap_exc hCswap_dim (hmap_fst ▸ h2)
          refine ⟨C₂', hC₂'_circ, hC₂'_dim, ?_⟩
          have hback := congrArg (Submodule.map swap.symm.toLinearMap) hCswap_eq
          rw [← Submodule.map_comp, ← Submodule.map_comp] at hback
          have hid : swap.symm.toLinearMap.comp swap.toLinearMap = LinearMap.id := by
            ext x <;> rfl
          have hinr : swap.symm.toLinearMap.comp (LinearMap.inl F E₂ E₁) =
              LinearMap.inr F E₁ E₂ := by ext x <;> rfl
          rwa [hid, Submodule.map_id, hinr] at hback
        · exact absurd hexc (not_mem_excessSet_of_proj_lt hPav₁ hPav₂ hrk₁ hrk₂
            (lt_of_le_of_ne hle₁ h1) (lt_of_le_of_ne hle₂ h2))
  · rintro (⟨C₁, hC₁, hdim₁, rfl⟩ | ⟨C₂, hC₂, hdim₂, rfl⟩)
    · exact ⟨M₁.directSum_isCircuit_map_inl M₂ hC₁,
        (Submodule.equivMapOfInjective _ LinearMap.inl_injective C₁).finrank_eq.symm.trans hdim₁⟩
    · exact ⟨M₁.directSum_isCircuit_map_inr M₂ hC₂,
        (Submodule.equivMapOfInjective _ LinearMap.inr_injective C₂).finrank_eq.symm.trans hdim₂⟩

end PavingDirectSum

/-! ### 3. Block-Diagonal Matrix Representation of Direct Sums (`T-DSReprMat`) -/

section DirectSumRepresentability

private lemma span_appendCols_eq {F : Type*} [Field F] {r n₁ n₂ : ℕ}
    (Y₁ : Matrix (Fin r) (Fin n₁) F) (Y₂ : Matrix (Fin r) (Fin n₂) F) :
    Submodule.span F (Set.range (appendCols Y₁ Y₂)) =
      (Submodule.span F (Set.range fun i : Fin r ↦ (Y₁ i, Y₂ i))).map
        (prodFinFunEquiv F n₁ n₂).toLinearMap := by
  have hpt : (⇑(prodFinFunEquiv F n₁ n₂).toLinearMap ∘ fun i : Fin r ↦ (Y₁ i, Y₂ i)) =
      fun i ↦ appendCols Y₁ Y₂ i := funext fun i ↦ by
    ext j; rcases finSumFinEquiv.surjective j with ⟨a | b, rfl⟩ <;> simp
  rw [LinearMap.map_span, ← Set.range_comp]
  exact congrArg (fun f : Fin r → Fin (n₁ + n₂) → F ↦ Submodule.span F (Set.range f)) hpt.symm

private lemma span_appendZeroCols_eq {F : Type*} [Field F] {r n₁ : ℕ}
    (Y : Matrix (Fin r) (Fin n₁) F) (n₂ : ℕ) :
    Submodule.span F (Set.range (appendZeroCols Y n₂)) =
      ((Submodule.span F (Set.range Y)).map (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F))).map
        (prodFinFunEquiv F n₁ n₂).toLinearMap := by
  have happ : appendZeroCols Y n₂ = appendCols Y (0 : Matrix (Fin r) (Fin n₂) F) := by
    ext i j; rcases finSumFinEquiv.surjective j with ⟨a | b, rfl⟩ <;> simp
  rw [happ, span_appendCols_eq]
  congr 1
  rw [LinearMap.map_span]
  congr 1
  ext p
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Y i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

private lemma span_appendZeroRows_eq {F : Type*} [Field F] {r n₁ n₂ : ℕ}
    (Y : Matrix (Fin r) (Fin n₂) F) :
    Submodule.span F (Set.range (appendCols (0 : Matrix (Fin r) (Fin n₁) F) Y)) =
      ((Submodule.span F (Set.range Y)).map (LinearMap.inr F (Fin n₁ → F) (Fin n₂ → F))).map
        (prodFinFunEquiv F n₁ n₂).toLinearMap := by
  rw [span_appendCols_eq]
  congr 1
  rw [LinearMap.map_span]
  congr 1
  ext p
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Y i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

private lemma span_one_matrix_eq_top {F : Type*} [Field F] (n : ℕ) :
    Submodule.span F (Set.range (1 : Matrix (Fin n) (Fin n) F)) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x = ∑ i : Fin n, x i • (1 : Matrix (Fin n) (Fin n) F) i := by
    ext j; simp [Matrix.one_apply, Finset.sum_ite_eq']
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma rank_fromRows_left_cast {K : Type*} [Field K] {k₁ k₂ n : ℕ}
    (A : Matrix (Fin k₁) (Fin n) K) (B : Matrix (Fin k₂) (Fin n) K) :
    ((Matrix.fromRows A B).reindex finSumFinEquiv (_root_.Equiv.refl (Fin n))).rank =
      (Matrix.fromRows A B).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine congrArg (fun S : Submodule K (Fin n → K) ↦ Module.finrank K S) (le_antisymm
    (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨finSumFinEquiv.symm i, by ext j; simp⟩
  · rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨finSumFinEquiv s, by ext j; simp⟩

private lemma rank_fromRows_zero_bottom {K : Type*} [Field K] {k₁ k₂ n : ℕ}
    (A : Matrix (Fin k₁) (Fin n) K) :
    ((Matrix.fromRows A (0 : Matrix (Fin k₂) (Fin n) K)).reindex finSumFinEquiv
      (_root_.Equiv.refl (Fin n))).rank = A.rank := by
  rw [rank_fromRows_left_cast, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine congrArg (fun S : Submodule K (Fin n → K) ↦ Module.finrank K S) (le_antisymm
    (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · rintro _ ⟨a | b, rfl⟩
    · exact Submodule.subset_span ⟨a, by ext j; simp⟩
    · have hz : (Matrix.fromRows A (0 : Matrix (Fin k₂) (Fin n) K)).row (Sum.inr b) = 0 := by
        ext j; simp
      rw [hz]; exact Submodule.zero_mem _
  · rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨Sum.inl a, by ext j; simp⟩

private lemma isUnit_of_linearIndependent_rows {K : Type*} [Field K] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) K} (hli : LinearIndependent K P.row) : IsUnit P := by
  have ht : IsUnit Pᵀ := Matrix.linearIndependent_col_iff_isUnit.mp hli
  rw [Matrix.isUnit_iff_isUnit_det] at ht ⊢; rwa [Matrix.det_transpose] at ht

private lemma fromBlocks_unitriangular_isUnit {K : Type*} [Field K] {k₁ k₂ : ℕ}
    (C : Matrix (Fin k₁) (Fin k₂) K) :
    IsUnit ((Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) K) (-C) 0
      (1 : Matrix (Fin k₂) (Fin k₂) K)).reindex finSumFinEquiv finSumFinEquiv) := by
  let U := (Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) K) (-C) 0
    (1 : Matrix (Fin k₂) (Fin k₂) K)).reindex finSumFinEquiv finSumFinEquiv
  let Uinv := (Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) K) C 0
    (1 : Matrix (Fin k₂) (Fin k₂) K)).reindex finSumFinEquiv finSumFinEquiv
  have hne₁ : ∀ (a : Fin k₁) (b : Fin k₂), Fin.castAdd k₂ a ≠ Fin.natAdd k₁ b := fun a b h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hne₂ : ∀ (a : Fin k₂) (b : Fin k₁), Fin.natAdd k₁ a ≠ Fin.castAdd k₂ b := fun a b h ↦
    hne₁ b a h.symm
  refine ⟨⟨U, Uinv, ?_, ?_⟩, rfl⟩
  · ext i j
    rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩ <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, hne₁, hne₂]
  · ext i j
    rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩ <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, hne₁, hne₂]

/-- If `(M₁.directSum M₂).mapEquiv (prodFinFunEquiv F n₁ n₂)` is representable over `K`, then
there exist representing matrices `G₁` of size `M₁.rank × n₁` for `M₁` and `G₂` of size
`M₂.rank × n₂` for `M₂` such that `blockDiagMatrix G₁ G₂` represents the pushed-forward direct
sum (`T-DSReprMat`). -/
theorem directSum_isRepresentable_exists_blockDiagMatrix
    {F K : Type*} [Field F] [Field K] [Algebra F K] {n₁ n₂ : ℕ}
    {M₁ : QMatroid F (Fin n₁ → F)} {M₂ : QMatroid F (Fin n₂ → F)}
    (hrep : ((M₁.directSum M₂).mapEquiv (prodFinFunEquiv F n₁ n₂)).IsRepresentable K) :
    ∃ (G₁ : Matrix (Fin M₁.rank) (Fin n₁) K) (G₂ : Matrix (Fin M₂.rank) (Fin n₂) K),
      M₁ = ofMatrix F G₁ ∧ M₂ = ofMatrix F G₂ ∧
      (M₁.directSum M₂).mapEquiv (prodFinFunEquiv F n₁ n₂) =
        ofMatrix F (blockDiagMatrix G₁ G₂) := by
  classical
  let k₁ := M₁.rank; let k₂ := M₂.rank
  let M := (M₁.directSum M₂).mapEquiv (prodFinFunEquiv F n₁ n₂)
  have hMrk : M.rank = k₁ + k₂ := by simp [M, k₁, k₂]
  obtain ⟨r₀, G₀, hMG₀⟩ := (isRepresentable_iff_exists_eq_ofMatrix M).mp hrep
  obtain ⟨G', _, hMG'⟩ := exists_fullRowRank_ofMatrix_eq hMG₀
  let G : Matrix (Fin (k₁ + k₂)) (Fin (n₁ + n₂)) K :=
    G'.reindex (finCongr hMrk) (_root_.Equiv.refl (Fin (n₁ + n₂)))
  have hMG : M = ofMatrix F G := by
    have hre := ofMatrix_reindex (F := F) G' (finCongr hMrk) (_root_.Equiv.refl (Fin (n₁ + n₂)))
    have hrefl : LinearEquiv.funCongrLeft F F (_root_.Equiv.refl (Fin (n₁ + n₂))) =
        LinearEquiv.refl F (Fin (n₁ + n₂) → F) := by ext x i; rfl
    rw [hrefl, comap_refl] at hre
    exact hMG'.trans hre
  let A : Matrix (Fin (k₁ + k₂)) (Fin n₁) K := Matrix.of fun i j ↦ G i (Fin.castAdd n₂ j)
  have hA_eval : ∀ {r : ℕ} (Y : Matrix (Fin r) (Fin n₁) F),
      (A * (Y.map (algebraMap F K))ᵀ).rank = M₁.rk (Submodule.span F (Set.range Y)) := by
    intro r Y
    have hmul : G * ((appendZeroCols Y n₂).map (algebraMap F K))ᵀ =
        A * (Y.map (algebraMap F K))ᵀ := by
      ext i a
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_add,
        appendZeroCols_castAdd, appendZeroCols_natAdd, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, A, Matrix.of_apply]
    rw [← hmul, ← ofMatrix_rk_rowSpace (F := F) G (appendZeroCols Y n₂), ← hMG,
      span_appendZeroCols_eq, mapEquiv_rk_map, directSum_rk_map_inl]
  have hArank : A.rank = k₁ := by
    have h1 := hA_eval (1 : Matrix (Fin n₁) (Fin n₁) F)
    have hmap1 : (1 : Matrix (Fin n₁) (Fin n₁) F).map (algebraMap F K) = 1 := by
      ext i j; simp [Matrix.one_apply, apply_ite (algebraMap F K)]
    rwa [hmap1, Matrix.transpose_one, Matrix.mul_one, span_one_matrix_eq_top] at h1
  let W₂ : Submodule K (Fin (k₁ + k₂) → K) := LinearMap.ker Aᵀ.mulVecLin
  have hdim_range : Module.finrank K (LinearMap.range Aᵀ.mulVecLin) = k₁ := by
    change Aᵀ.rank = k₁; rw [Matrix.rank_transpose, hArank]
  have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [hdim_range, Module.finrank_fin_fun] at hrn
  have hdimW₂ : Module.finrank K W₂ = k₂ := by
    change Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) = k₂; omega
  obtain ⟨W₁, hcompl⟩ := Submodule.exists_isCompl W₂
  have hdim_compl := Submodule.finrank_add_eq_of_isCompl hcompl.symm
  rw [hdimW₂, Module.finrank_fin_fun] at hdim_compl
  have hdimW₁ : Module.finrank K W₁ = k₁ := by omega
  let b₁ : Module.Basis (Fin k₁) K W₁ := (Module.finBasis K W₁).reindex (finCongr hdimW₁)
  let b₂ : Module.Basis (Fin k₂) K W₂ := (Module.finBasis K W₂).reindex (finCongr hdimW₂)
  let P : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) K :=
    Matrix.of fun i ↦ Sum.elim (fun a ↦ (b₁ a : Fin (k₁ + k₂) → K))
      (fun b ↦ (b₂ b : Fin (k₁ + k₂) → K)) (finSumFinEquiv.symm i)
  have hP_li : LinearIndependent K P.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let u : Fin (k₁ + k₂) → K := ∑ a, c (Fin.castAdd k₂ a) • (b₁ a : Fin (k₁ + k₂) → K)
    let v : Fin (k₁ + k₂) → K := ∑ b, c (Fin.natAdd k₁ b) • (b₂ b : Fin (k₁ + k₂) → K)
    have huv : u + v = 0 := by simpa [u, v, P, Fin.sum_univ_add] using hc
    have hu0 : u = 0 := by
      have hmem : u ∈ W₁ ⊓ W₂ := ⟨Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (b₁ a).2,
        eq_neg_of_add_eq_zero_left huv ▸
          Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (b₂ b).2)⟩
      rwa [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hmem
    have hv0 : v = 0 := by rwa [hu0, zero_add] at huv
    rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
    · exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ (Subtype.ext (by simpa [u])) a
    · exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ (Subtype.ext (by simpa [v])) b
  have hP : IsUnit P := isUnit_of_linearIndependent_rows hP_li
  let PG := P * G
  have hPG_eq : ofMatrix F PG = M := by rw [ofMatrix_mul_left_of_isUnit hP G, ← hMG]
  have hPG_zero : ∀ (b : Fin k₂) (j : Fin n₁),
      PG (Fin.natAdd k₁ b) (Fin.castAdd n₂ j) = 0 := fun b j ↦ by
    have hj := congrFun (LinearMap.mem_ker.mp (b₂ b).2) j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
    simpa [PG, P, A, Matrix.mul_apply, mul_comm] using hj
  let G₁ : Matrix (Fin k₁) (Fin n₁) K :=
    Matrix.of fun i j ↦ PG (Fin.castAdd k₂ i) (Fin.castAdd n₂ j)
  let G' : Matrix (Fin k₁) (Fin n₂) K :=
    Matrix.of fun i j ↦ PG (Fin.castAdd k₂ i) (Fin.natAdd n₁ j)
  let G₂ : Matrix (Fin k₂) (Fin n₂) K :=
    Matrix.of fun i j ↦ PG (Fin.natAdd k₁ i) (Fin.natAdd n₁ j)
  have hPG_blocks : PG = (Matrix.fromBlocks G₁ G' 0 G₂).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩ <;>
      simp [G₁, G', G₂, hPG_zero]
  have hM₁ : M₁ = ofMatrix F G₁ := by
    refine ext_rk fun V ↦ ?_
    obtain ⟨Y, _, hY⟩ := exists_matrix_rowSpace_eq V
    have hmul : PG * ((appendZeroCols Y n₂).map (algebraMap F K))ᵀ =
        (Matrix.fromRows (G₁ * (Y.map (algebraMap F K))ᵀ) 0).reindex finSumFinEquiv
          (_root_.Equiv.refl (Fin _)) := by
      ext i a
      rcases finSumFinEquiv.surjective i with ⟨x | x, rfl⟩
      · simp [G₁, Matrix.mul_apply, Fin.sum_univ_add]
      · simp [Matrix.mul_apply, Fin.sum_univ_add, hPG_zero x]
    rw [← hY, ofMatrix_rk_rowSpace]
    calc M₁.rk (Submodule.span F (Set.range Y))
        = (M₁.directSum M₂).rk ((Submodule.span F (Set.range Y)).map
            (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F))) := (M₁.directSum_rk_map_inl M₂ _).symm
      _ = M.rk (((Submodule.span F (Set.range Y)).map
            (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F))).map
            (prodFinFunEquiv F n₁ n₂).toLinearMap) := (mapEquiv_rk_map _ _ _).symm
      _ = (ofMatrix F PG).rk (Submodule.span F (Set.range (appendZeroCols Y n₂))) := by
            rw [hPG_eq, span_appendZeroCols_eq]
      _ = (PG * ((appendZeroCols Y n₂).map (algebraMap F K))ᵀ).rank :=
            ofMatrix_rk_rowSpace PG (appendZeroCols Y n₂)
      _ = (G₁ * (Y.map (algebraMap F K))ᵀ).rank := by rw [hmul, rank_fromRows_zero_bottom]
  have hPG_li : LinearIndependent K PG.row := by
    rw [← Matrix.vecMul_injective_iff, ← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_fin,
      ← ofMatrix_rank (F := F) PG, hPG_eq, hMrk]
  have hG₂_li : LinearIndependent K G₂.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hc_full : ∑ i : Fin (k₁ + k₂),
        (Sum.elim (fun _ ↦ (0 : K)) c (finSumFinEquiv.symm i)) • PG.row i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, zero_smul,
        Finset.sum_const_zero, zero_add, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      ext j
      rcases finSumFinEquiv.surjective j with ⟨a | a, rfl⟩
      · simp [Finset.sum_apply, hPG_zero]
      · simpa [Finset.sum_apply, G₂] using congrFun hc a
    simpa using Fintype.linearIndependent_iff.mp hPG_li _ hc_full (Fin.natAdd k₁ b)
  have hG₂_rk : G₂.rank = k₂ := by rw [hG₂_li.rank_matrix, Fintype.card_fin]
  have hB_rk : (Matrix.fromRows G' G₂).rank = k₂ := by
    let Z₀ := appendCols (0 : Matrix (Fin n₂) (Fin n₁) F) (1 : Matrix (Fin n₂) (Fin n₂) F)
    have hmul : PG * (Z₀.map (algebraMap F K))ᵀ =
        (Matrix.fromRows G' G₂).reindex finSumFinEquiv (_root_.Equiv.refl (Fin n₂)) := by
      ext i a
      rcases finSumFinEquiv.surjective i with ⟨x | x, rfl⟩
      · simp [Z₀, G', Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
      · simp [Z₀, G₂, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
    have hZ₀_span : Submodule.span F (Set.range Z₀) =
        ((⊤ : Submodule F (Fin n₂ → F)).map (LinearMap.inr F (Fin n₁ → F) (Fin n₂ → F))).map
          (prodFinFunEquiv F n₁ n₂).toLinearMap := by
      rw [show Z₀ = appendCols 0 1 from rfl, span_appendZeroRows_eq, span_one_matrix_eq_top]
    rw [← rank_fromRows_left_cast G' G₂, ← hmul, ← ofMatrix_rk_rowSpace (F := F) PG Z₀,
      hPG_eq, hZ₀_span, mapEquiv_rk_map, directSum_rk_map_inr, ← rank_def]
  have hspan_G' : Submodule.span K (Set.range G'.row) ≤ Submodule.span K (Set.range G₂.row) := by
    have hsub : Submodule.span K (Set.range G₂.row) ≤
        Submodule.span K (Set.range (Matrix.fromRows G' G₂).row) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    have hdim_eq : Module.finrank K (Submodule.span K (Set.range G₂.row)) =
        Module.finrank K (Submodule.span K (Set.range (Matrix.fromRows G' G₂).row)) := by
      rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hG₂_rk, hB_rk]
    rw [Submodule.eq_of_le_of_finrank_eq hsub hdim_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hrow : ∀ i : Fin k₁, ∃ c : Fin k₂ → K, G' i = ∑ l : Fin k₂, c l • G₂ l := fun i ↦ by
    have hi : G'.row i ∈ Submodule.span K (Set.range G₂.row) :=
      hspan_G' (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hi
    obtain ⟨c, hc⟩ := hi
    exact ⟨c, hc.symm⟩
  choose C hC using hrow
  have hC_mul : Matrix.of C * G₂ = G' := by
    ext i j
    simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun (hC i) j).symm
  let U := (Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) K) (-Matrix.of C) 0
    (1 : Matrix (Fin k₂) (Fin k₂) K)).reindex finSumFinEquiv finSumFinEquiv
  have hUPG : U * PG = blockDiagMatrix G₁ G₂ := by
    rw [hPG_blocks, blockDiagMatrix_def]
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨a | a, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨b | b, rfl⟩
    · simp [U, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
    · have hentry := congrFun (congrFun hC_mul a) b
      simp only [Matrix.mul_apply, Matrix.of_apply] at hentry
      simp [U, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, hentry]
    · simp [U, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
    · simp [U, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
  have hM_diag : M = ofMatrix F (blockDiagMatrix G₁ G₂) := by
    rw [← hUPG, ofMatrix_mul_left_of_isUnit (fromBlocks_unitriangular_isUnit (Matrix.of C)) PG,
      hPG_eq]
  have hM₂ : M₂ = ofMatrix F G₂ := by
    have hprod_eq : M₁.directSum M₂ =
        ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂)) := by
      have hmaps := hM_diag.trans (ofMatrix_blockDiagMatrix_eq_mapEquiv G₁ G₂)
      have hsymm := congrArg (fun Q : QMatroid F (Fin (n₁ + n₂) → F) ↦
        Q.mapEquiv (prodFinFunEquiv F n₁ n₂).symm) hmaps
      dsimp only [M] at hsymm
      simpa using hsymm
    refine ext_rk fun V₂ ↦ ?_
    have hrk := congrArg (fun Q : QMatroid F ((Fin n₁ → F) × (Fin n₂ → F)) ↦
      Q.rk ((⊥ : Submodule F (Fin n₁ → F)).prod V₂)) hprod_eq
    rwa [directSum_rk_prod, ofLinearMap_prodMap_rk_prod, M₁.rk_bot,
      (ofLinearMap K (matrixToLinearMap F G₁)).rk_bot, zero_add, zero_add] at hrk
  exact ⟨G₁, G₂, hM₁, hM₂, hM_diag⟩

/-- Variant of `directSum_isRepresentable_exists_blockDiagMatrix` taking
`(M₁.directSum M₂).IsRepresentable K` directly. -/
theorem directSum_isRepresentable_exists_blockDiagMatrix'
    {F K : Type*} [Field F] [Field K] [Algebra F K] {n₁ n₂ : ℕ}
    {M₁ : QMatroid F (Fin n₁ → F)} {M₂ : QMatroid F (Fin n₂ → F)}
    (hrep : (M₁.directSum M₂).IsRepresentable K) :
    ∃ (G₁ : Matrix (Fin M₁.rank) (Fin n₁) K) (G₂ : Matrix (Fin M₂.rank) (Fin n₂) K),
      M₁ = ofMatrix F G₁ ∧ M₂ = ofMatrix F G₂ ∧
      (M₁.directSum M₂).mapEquiv (prodFinFunEquiv F n₁ n₂) =
        ofMatrix F (blockDiagMatrix G₁ G₂) :=
  directSum_isRepresentable_exists_blockDiagMatrix
    ((QMatroid.IsEquiv.isRepresentable_iff
      ⟨(M₁.directSum M₂).mapEquivEquiv (prodFinFunEquiv F n₁ n₂)⟩).mp hrep)

/-- If `M₁.directSum M₂` is representable over `K`, then both summands `M₁` and `M₂` are
representable over `K`. -/
theorem isRepresentable_components_of_directSum
    {F K : Type*} [Field F] [Field K] [Algebra F K] {n₁ n₂ : ℕ}
    {M₁ : QMatroid F (Fin n₁ → F)} {M₂ : QMatroid F (Fin n₂ → F)}
    (hrep : (M₁.directSum M₂).IsRepresentable K) :
    M₁.IsRepresentable K ∧ M₂.IsRepresentable K := by
  obtain ⟨G₁, G₂, h₁, h₂, _⟩ := directSum_isRepresentable_exists_blockDiagMatrix' hrep
  exact ⟨h₁ ▸ isRepresentable_ofMatrix G₁, h₂ ▸ isRepresentable_ofMatrix G₂⟩

end DirectSumRepresentability

/-! ### 4. Rank-Support Obstruction to Block-Diagonal Representation (`T-SuppCPerp`) -/

section SupportObstruction

/-- If `M₁ = ofMatrix F G₁` and `M₂ = ofMatrix F G₂` are paving of the same rank `k ≥ 2` and
their dual codes admit rank-weight-`k` codewords `v₁, v₂` with equal column support, then
`M₁ ⊕ M₂` is not represented by `blockDiagMatrix G₁ G₂` (`T-SuppCPerp`, sharp `2 ≤ k` repair).
Fails at `k = 1` when both summands have loops; see `suppCPerp_rank_one_counterexample`. -/
theorem directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving
    {F K : Type*} [Field F] [Field K] [Algebra F K] {k n₁ n₂ : ℕ}
    (hk : 2 ≤ k) (G₁ : Matrix (Fin k) (Fin n₁) K) (G₂ : Matrix (Fin k) (Fin n₂) K)
    (hG₁ : G₁.rank = k) (hG₂ : G₂.rank = k)
    (hPav₁ : IsPaving (ofMatrix F G₁)) (hPav₂ : IsPaving (ofMatrix F G₂))
    {v₁ : Fin n₁ → K} {v₂ : Fin n₂ → K}
    (hv₁ : G₁ *ᵥ v₁ = 0) (hv₂ : G₂ *ᵥ v₂ = 0)
    (hwt₁ : RankMetric.vectorRankWeight F v₁ = k)
    (hwt₂ : RankMetric.vectorRankWeight F v₂ = k)
    (hsupp : RankMetric.colSupport F K v₁ = RankMetric.colSupport F K v₂) :
    ((ofMatrix F G₁).directSum (ofMatrix F G₂)).mapEquiv (prodFinFunEquiv F n₁ n₂) ≠
      ofMatrix F (blockDiagMatrix G₁ G₂) := by
  classical
  let S := RankMetric.colSupport F K v₁
  have _ : FiniteDimensional F S := FiniteDimensional.span_of_finite F (Set.finite_range v₁)
  have hdimS : Module.finrank F S = k := by
    rw [← RankMetric.rankWeight_def, RankMetric.rankWeight_eq_vectorRankWeight, hwt₁]
  let b : Module.Basis (Fin k) F S := (Module.finBasis F S).reindex (finCongr hdimS)
  let α : Fin k → K := fun i ↦ (b i : K)
  have hα_li : LinearIndependent F α := b.linearIndependent.map' S.subtype S.ker_subtype
  have hα_span : Submodule.span F (Set.range α) = S := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact (b i).2
    · have hx_eq : x = ∑ i : Fin k, b.repr ⟨x, hx⟩ i • α i := by
        have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        change ↑(∑ i : Fin k, b.repr ⟨x, hx⟩ i • b i) = x at h
        rw [Submodule.coe_sum] at h; simpa [Submodule.coe_smul, α] using h.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Y₁, hY₁_rk, hY₁_mul⟩ := exists_matrix_of_colSupport_eq hα_li hα_span.symm
  obtain ⟨Y₂, hY₂_rk, hY₂_mul⟩ :=
    exists_matrix_of_colSupport_eq hα_li (hsupp.symm.trans hα_span.symm)
  have hα_ne : α ≠ 0 := fun h0 ↦ hα_li.ne_zero (⟨0, by omega⟩ : Fin k) (congrFun h0 _)
  let Y := appendCols Y₁ Y₂
  have hY_rk : Y.rank = k := by
    have hcard : Y.rank = Fintype.card (Fin k) := by
      rw [Matrix.rank_eq_card_iff_vecMul_injective]
      intro c₁ c₂ hc
      have hY₁_inj : Function.Injective Y₁.vecMul := by
        rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_fin]; exact hY₁_rk
      apply hY₁_inj; ext j
      simpa [Matrix.vecMul, dotProduct, Y] using congrFun hc (Fin.castAdd n₂ j)
    simpa using hcard
  let W : Submodule F (Fin (n₁ + n₂) → F) := Submodule.span F (Set.range Y)
  have hW_dim : Module.finrank F W = k := by
    change Module.finrank F (Submodule.span F (Set.range Y.row)) = k
    rw [← Matrix.rank_eq_finrank_span_row]; exact hY_rk
  have hmul_α : (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap F K))ᵀ) *ᵥ α = 0 := by
    have hYt_α : (Y.map (algebraMap F K))ᵀ *ᵥ α =
        fun j ↦ Sum.elim v₁ v₂ (finSumFinEquiv.symm j) := by
      ext j
      rcases finSumFinEquiv.surjective j with ⟨a | b, rfl⟩
      · simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Y, mul_comm] using congrFun hY₁_mul a
      · simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Y, mul_comm] using congrFun hY₂_mul b
    rw [← Matrix.mulVec_mulVec, hYt_α]
    ext i
    rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
    · have ha := congrFun hv₁ a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, finSumFinEquiv_apply_left,
        blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_natAdd,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
        Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      exact ha
    · have hb := congrFun hv₂ b
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, finSumFinEquiv_apply_right,
        blockDiagMatrix_natAdd_castAdd, blockDiagMatrix_natAdd_natAdd,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
        Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply]
      exact hb
  have hN_rk_lt : (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap F K))ᵀ).rank < k := by
    have hnot : ¬ Function.Injective (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap F K))ᵀ).mulVec :=
      fun hinj ↦ hα_ne (hinj (hmul_α.trans (Matrix.mulVec_zero _).symm))
    have hne : (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap F K))ᵀ).rank ≠ Fintype.card (Fin k) :=
      fun hrk ↦ hnot ((Matrix.rank_eq_card_iff_mulVec_injective _).mp hrk)
    rw [Fintype.card_fin] at hne
    have hle := Matrix.rank_le_card_width (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap F K))ᵀ)
    rw [Fintype.card_fin] at hle
    omega
  let N := ofMatrix F (blockDiagMatrix G₁ G₂)
  have hW_dep : N.IsDep W := by
    rw [isDep_iff_rk_lt_finrank]
    change N.rk W < Module.finrank F W
    rw [ofMatrix_rk_rowSpace, hW_dim]; exact hN_rk_lt
  intro hEq
  obtain ⟨C, hCW, hC_circ⟩ := hW_dep.exists_isCircuit_le
  let e := prodFinFunEquiv F n₁ n₂
  let M₁ := ofMatrix F G₁; let M₂ := ofMatrix F G₂
  let C' := C.map e.symm.toLinearMap
  have hC_map_circ : ((M₁.directSum M₂).mapEquiv e).IsCircuit C := hEq ▸ hC_circ
  have hC'_circ : (M₁.directSum M₂).IsCircuit C' := by
    have hmap : C'.map e.toLinearMap = C := by rw [← Submodule.map_comp]; ext x; simp
    rw [← ((M₁.directSum M₂).mapEquivEquiv e).map_isCircuit_iff C']
    change ((M₁.directSum M₂).mapEquiv e).IsCircuit (C'.map e.toLinearMap)
    rwa [hmap]
  have hrk₁ : M₁.rank = k := by simp [M₁, hG₁]
  have hrk₂ : M₂.rank = k := by simp [M₂, hG₂]
  have hC'_ge := directSum_isCircuit_finrank_ge_of_isPaving hPav₁ hPav₂ hrk₁ hrk₂ hC'_circ
  have hC'_dim_eq_C : Module.finrank F C' = Module.finrank F C :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective C).finrank_eq.symm
  have hC_le_W : Module.finrank F C ≤ k := (Submodule.finrank_mono hCW).trans_eq hW_dim
  have hC'_dim : Module.finrank F C' = k := by omega
  have hCW_eq : C = W := Submodule.eq_of_le_of_finrank_eq hCW (by omega)
  rcases (directSum_isCircuit_finrank_eq_iff_of_isPaving hPav₁ hPav₂ hrk₁ hrk₂
      (by omega : k ≠ 1) C').mp ⟨hC'_circ, hC'_dim⟩ with
      ⟨C₁, _, _, hC'_eq⟩ | ⟨C₂, _, _, hC'_eq⟩
  · have hY₂_zero : Y₂ = 0 := by
      ext i j
      have hiC' : e.symm (Y i) ∈ C' := ⟨Y i, hCW_eq ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      obtain ⟨x₁, _, hx₁⟩ := (hC'_eq ▸ hiC' : e.symm (Y i) ∈ C₁.map (LinearMap.inl F _ _))
      simpa [Y, e] using (congrFun (congrArg Prod.snd hx₁) j).symm
    rw [hY₂_zero, Matrix.rank_zero] at hY₂_rk; omega
  · have hY₁_zero : Y₁ = 0 := by
      ext i j
      have hiC' : e.symm (Y i) ∈ C' := ⟨Y i, hCW_eq ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
      obtain ⟨x₂, _, hx₂⟩ := (hC'_eq ▸ hiC' : e.symm (Y i) ∈ C₂.map (LinearMap.inr F _ _))
      simpa [Y, e] using (congrFun (congrArg Prod.fst hx₂) j).symm
    rw [hY₁_zero, Matrix.rank_zero] at hY₁_rk; omega

end SupportObstruction

/-! ### 5. Rank-1 Counterexamples for `P-PavDS` and `T-SuppCPerp` -/

section RankOneCounterexamples

private noncomputable def loopMatrix (K : Type*) [Field K] : Matrix (Fin 1) (Fin 2) K :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

private lemma loopMatrix_rank (K : Type*) [Field K] : (loopMatrix K).rank = 1 := by
  have hli : LinearIndependent K (loopMatrix K).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i; simpa [loopMatrix] using congrFun hc 1
  rw [hli.rank_matrix, Fintype.card_fin]

private lemma loopMatrix_isPaving {F K : Type*} [Field F] [Field K] [Algebra F K] :
    IsPaving (ofMatrix F (loopMatrix K)) := fun C hC ↦ by
  rw [ofMatrix_rank, loopMatrix_rank]
  have hbot : C ≠ ⊥ := fun h ↦ (ofMatrix F (loopMatrix K)).not_isCircuit_bot (h ▸ hC)
  have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  rw [finrank_bot] at hlt
  exact hlt

private lemma loopMatrix_rk_eq_finrank_map {F K : Type*} [Field F] [Field K] [Algebra F K]
    (V : Submodule F (Fin 2 → F)) :
    (ofMatrix F (loopMatrix K)).rk V = Module.finrank F (V.map (LinearMap.proj 1)) := by
  by_cases hbot : V.map (LinearMap.proj 1) = ⊥
  · have hspan : Submodule.span K (matrixToLinearMap F (loopMatrix K) '' (V : Set (Fin 2 → F))) =
        ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      rintro _ ⟨x, hxV, rfl⟩
      have hx1 : x 1 ∈ V.map (LinearMap.proj 1) := ⟨x, hxV, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx1
      ext i; fin_cases i
      simp [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, loopMatrix, hx1]
    rw [ofMatrix_rk_apply, hspan, hbot, finrank_bot, finrank_bot]
  · obtain ⟨c, ⟨x, hxV, rfl⟩, hx1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hy0 : matrixToLinearMap F (loopMatrix K) x ≠ 0 := by
      intro hy
      have hy0' := congrFun hy 0
      simp only [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        loopMatrix, Matrix.of_apply, zero_ne_one, ↓reduceIte, zero_mul, zero_add, one_mul,
        Pi.zero_apply, map_eq_zero] at hy0'
      exact hx1 hy0'
    have hge : 1 ≤ (ofMatrix F (loopMatrix K)).rk V := by
      rw [ofMatrix_rk_apply]
      have hle' : K ∙ matrixToLinearMap F (loopMatrix K) x ≤
          Submodule.span K (matrixToLinearMap F (loopMatrix K) '' (V : Set (Fin 2 → F))) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨x, hxV, rfl⟩))
      have hdim := Submodule.finrank_mono hle'
      rwa [finrank_span_singleton hy0] at hdim
    have hle : (ofMatrix F (loopMatrix K)).rk V ≤ 1 := by
      simpa [ofMatrix_rank, loopMatrix_rank] using (ofMatrix F (loopMatrix K)).rk_le_rank V
    have htop : V.map (LinearMap.proj 1) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hpos : 0 < Module.finrank F (V.map (LinearMap.proj 1)) := by
        have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
        rwa [finrank_bot] at hlt
      have hleF := Submodule.finrank_le (V.map (LinearMap.proj 1))
      rw [Module.finrank_self] at hleF ⊢; omega
    rw [le_antisymm hle hge, htop, finrank_top, Module.finrank_self]

private lemma finrank_range_add_ker_inter {F E E' : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [AddCommGroup E'] [Module F E'] (ψ : E →ₗ[F] E') (S : Submodule F E) :
    Module.finrank F (S.map ψ) + Module.finrank F ↥(S ⊓ LinearMap.ker ψ) = Module.finrank F S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (ψ.comp S.subtype)
  have hrng : LinearMap.range (ψ.comp S.subtype) = S.map ψ := by ext y; simp [Submodule.mem_map]
  have hmap : (LinearMap.ker (ψ.comp S.subtype)).map S.subtype = S ⊓ LinearMap.ker ψ := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨_, hq⟩, hqk, hqp⟩ ↦ hqp ▸ ⟨hq, hqk⟩, fun ⟨hS, hk⟩ ↦ ⟨⟨p, hS⟩, hk, rfl⟩⟩
  have hker := (Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq.trans
    (congrArg (fun T : Submodule F E ↦ Module.finrank F T) hmap)
  rwa [hrng, hker] at hrn

/-- Counterexample refuting the `k = 1` case of `P-PavDS` (`main.tex` L467–476): two rank-`1`
paving $q$-matroids over `ZMod 2` whose direct sum has a `1`-dimensional diagonal circuit not of
the form `C₁.map inl` or `C₂.map inr`. -/
theorem paving_directSum_isCircuit_finrank_eq_one_counterexample :
    ∃ (M₁ M₂ : QMatroid (ZMod 2) (Fin 2 → ZMod 2))
      (C : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))),
      IsPaving M₁ ∧ IsPaving M₂ ∧ M₁.rank = 1 ∧ M₂.rank = 1 ∧
      (M₁.directSum M₂).IsCircuit C ∧ Module.finrank (ZMod 2) C = 1 ∧
      ¬ ((∃ C₁, M₁.IsCircuit C₁ ∧ Module.finrank (ZMod 2) C₁ = 1 ∧
            C = C₁.map (LinearMap.inl (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))) ∨
          (∃ C₂, M₂.IsCircuit C₂ ∧ Module.finrank (ZMod 2) C₂ = 1 ∧
            C = C₂.map (LinearMap.inr (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2)))) := by
  let M₀ : QMatroid (ZMod 2) (Fin 2 → ZMod 2) := ofMatrix (ZMod 2) (loopMatrix (ZMod 2))
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let C : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := (ZMod 2) ∙ (e₀, e₀)
  have he₀ : e₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e₀] at h0
  have hCdim : Module.finrank (ZMod 2) C = 1 :=
    finrank_span_singleton fun h ↦ he₀ (congrArg Prod.fst h)
  have hCfst : (C.map (LinearMap.fst (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))).map
      (LinearMap.proj 1) = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    rintro p hp; rcases Submodule.mem_span_singleton.mp hp with ⟨a, rfl⟩; simp [e₀]
  have hCsnd : (C.map (LinearMap.snd (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))).map
      (LinearMap.proj 1) = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    rintro p hp; rcases Submodule.mem_span_singleton.mp hp with ⟨a, rfl⟩; simp [e₀]
  have hCexc : C ∈ directSumExcessSet M₀ M₀ := by
    rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply,
      loopMatrix_rk_eq_finrank_map, loopMatrix_rk_eq_finrank_map, hCfst, hCsnd, finrank_bot, hCdim]
    omega
  have hCcirc : (M₀.directSum M₀).IsCircuit C := by
    rw [directSum_isCircuit_iff_minimal_excessSet]
    refine ⟨hCexc, fun D hD hDC ↦ ?_⟩
    have hDdim := Submodule.finrank_mono hDC
    by_cases hD0 : Module.finrank (ZMod 2) D = 0
    · exfalso; have hDbot := finrank_eq_zero.mp hD0
      rw [hDbot, mem_directSumExcessSet_iff, (M₀.liftFst _).rk_bot, (liftSnd _ M₀).rk_bot,
        finrank_bot] at hD
      omega
    · exact (Submodule.eq_of_le_of_finrank_eq hDC (by omega)).ge
  refine ⟨M₀, M₀, C, loopMatrix_isPaving, loopMatrix_isPaving,
    by rw [ofMatrix_rank, loopMatrix_rank], by rw [ofMatrix_rank, loopMatrix_rank],
    hCcirc, hCdim, ?_⟩
  rintro (⟨C₁, _, _, hEq⟩ | ⟨C₂, _, _, hEq⟩)
  · have hmem : (e₀, e₀) ∈ C₁.map (LinearMap.inl (ZMod 2) _ _) :=
      hEq ▸ Submodule.mem_span_singleton_self _
    obtain ⟨_, _, hx⟩ := Submodule.mem_map.mp hmem
    exact he₀ (congrArg Prod.snd hx).symm
  · have hmem : (e₀, e₀) ∈ C₂.map (LinearMap.inr (ZMod 2) _ _) :=
      hEq ▸ Submodule.mem_span_singleton_self _
    obtain ⟨_, _, hx⟩ := Submodule.mem_map.mp hmem
    exact he₀ (congrArg Prod.fst hx).symm

/-- Counterexample refuting the `k = 1` (`0 < k`) case of `T-SuppCPerp` (`main.tex` L570–579):
for `k = 1` over `ZMod 2`, `G₁ = G₂ = !![0, 1]` and `v₁ = v₂ = ![1, 0]` satisfy every hypothesis
of `T-SuppCPerp` (including `0 < k`), yet the direct sum equals
`ofMatrix (ZMod 2) (blockDiagMatrix G₁ G₂)`. -/
theorem suppCPerp_rank_one_counterexample :
    ∃ (G₁ G₂ : Matrix (Fin 1) (Fin 2) (ZMod 2)) (v₁ v₂ : Fin 2 → ZMod 2),
      G₁.rank = 1 ∧ G₂.rank = 1 ∧
      IsPaving (ofMatrix (ZMod 2) G₁) ∧ IsPaving (ofMatrix (ZMod 2) G₂) ∧
      G₁ *ᵥ v₁ = 0 ∧ G₂ *ᵥ v₂ = 0 ∧
      RankMetric.vectorRankWeight (ZMod 2) v₁ = 1 ∧
      RankMetric.vectorRankWeight (ZMod 2) v₂ = 1 ∧
      RankMetric.colSupport (ZMod 2) (ZMod 2) v₁ = RankMetric.colSupport (ZMod 2) (ZMod 2) v₂ ∧
      ((ofMatrix (ZMod 2) G₁).directSum (ofMatrix (ZMod 2) G₂)).mapEquiv
        (prodFinFunEquiv (ZMod 2) 2 2) = ofMatrix (ZMod 2) (blockDiagMatrix G₁ G₂) := by
  let G₀ := loopMatrix (ZMod 2)
  let v₀ : Fin 2 → ZMod 2 := ![1, 0]
  have hv₀_mul : G₀ *ᵥ v₀ = 0 := by
    ext i; fin_cases i; simp [G₀, v₀, loopMatrix, Matrix.mulVec, dotProduct]
  have hv₀_wt : RankMetric.vectorRankWeight (ZMod 2) v₀ = 1 := by
    rw [← RankMetric.rankWeight_eq_vectorRankWeight, RankMetric.rankWeight_def,
      RankMetric.colSupport_def]
    have hspan : Submodule.span (ZMod 2) (Set.range v₀) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [show x = x • v₀ 0 by simp [v₀]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    rw [hspan, finrank_top, Module.finrank_self]
  let M₀ := ofMatrix (ZMod 2) G₀
  let ψ : ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    (LinearMap.proj 1).prodMap (LinearMap.proj 1)
  have hprod_rk : ∀ V : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)),
      (ofLinearMap (ZMod 2) ((matrixToLinearMap (ZMod 2) G₀).prodMap
        (matrixToLinearMap (ZMod 2) G₀))).rk V = Module.finrank (ZMod 2) (V.map ψ) := fun V ↦ by
    let f : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :=
      { toFun := fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Prod.ext (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.snd h) 0)
    have hcomp : ((matrixToLinearMap (ZMod 2) G₀).prodMap (matrixToLinearMap (ZMod 2) G₀)) =
        f.comp ψ := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      apply Prod.ext <;> · ext i; fin_cases i; simp [f, ψ, matrixToLinearMap_apply,
        Matrix.mulVec, dotProduct, G₀, loopMatrix]
    have hspan : Submodule.span (ZMod 2) (ψ '' (V : Set _)) = V.map ψ := by
      ext y; simp [Submodule.mem_map]
    rw [ofLinearMap_rk_apply, hcomp, LinearMap.coe_comp, Set.image_comp, ← LinearMap.map_span,
      hspan]
    exact (Submodule.equivMapOfInjective f hf_inj (V.map ψ)).finrank_eq.symm
  have hds_eq : M₀.directSum M₀ =
      ofLinearMap (ZMod 2) ((matrixToLinearMap (ZMod 2) G₀).prodMap
        (matrixToLinearMap (ZMod 2) G₀)) := by
    refine ext_rk fun V ↦ ?_
    rw [hprod_rk V]
    refine le_antisymm ?_ ?_
    · rw [directSum_def]
      have hle := (M₀.liftFst _).union_rk_le (liftSnd _ M₀)
        (inf_le_left : V ⊓ LinearMap.ker ψ ≤ V)
      have hfst0 : (M₀.liftFst _).rk (V ⊓ LinearMap.ker ψ) = 0 := by
        rw [liftFst_rk_apply, loopMatrix_rk_eq_finrank_map,
          eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr (Submodule.map_le_iff_le_comap.mpr
            fun p hp ↦ by simpa [ψ] using congrArg Prod.fst (LinearMap.mem_ker.mp hp.2))),
          finrank_bot]
      have hsnd0 : (liftSnd _ M₀).rk (V ⊓ LinearMap.ker ψ) = 0 := by
        rw [liftSnd_rk_apply, loopMatrix_rk_eq_finrank_map,
          eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr (Submodule.map_le_iff_le_comap.mpr
            fun p hp ↦ by simpa [ψ] using congrArg Prod.snd (LinearMap.mem_ker.mp hp.2))),
          finrank_bot]
      have hrnV := finrank_range_add_ker_inter ψ V
      rw [hfst0, hsnd0, zero_add, zero_add] at hle; omega
    · obtain ⟨X, hXV, hXeq⟩ := (M₀.liftFst _).exists_le_union_rk_eq (liftSnd _ M₀) V
      rw [← directSum_def] at hXeq
      rw [hXeq, liftFst_rk_apply, liftSnd_rk_apply, loopMatrix_rk_eq_finrank_map,
        loopMatrix_rk_eq_finrank_map]
      have hX_le_prod : X.map ψ ≤
          ((X.map (LinearMap.fst _ _ _)).map (LinearMap.proj 1)).prod
            ((X.map (LinearMap.snd _ _ _)).map (LinearMap.proj 1)) := by
        rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
        exact ⟨⟨x, ⟨(x, y), hxy, rfl⟩, rfl⟩, ⟨y, ⟨(x, y), hxy, rfl⟩, rfl⟩⟩
      have hX_dim_le := (Submodule.finrank_mono hX_le_prod).trans_eq (finrank_prod_submodule _ _)
      have hker_mono := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker ψ) hXV)
      have hrnX := finrank_range_add_ker_inter ψ X
      have hrnV := finrank_range_add_ker_inter ψ V
      omega
  refine ⟨G₀, G₀, v₀, v₀, loopMatrix_rank (ZMod 2), loopMatrix_rank (ZMod 2),
    loopMatrix_isPaving, loopMatrix_isPaving, hv₀_mul, hv₀_mul, hv₀_wt, hv₀_wt, rfl, ?_⟩
  rw [ofMatrix_blockDiagMatrix_eq_mapEquiv G₀ G₀]
  exact congrArg (fun Q ↦ Q.mapEquiv (prodFinFunEquiv (ZMod 2) 2 2)) hds_eq

end RankOneCounterexamples

end Papers.arxiv_2211_11626
