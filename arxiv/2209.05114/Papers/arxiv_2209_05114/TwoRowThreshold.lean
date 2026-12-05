module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05114.PrimePowDensity
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Two-Row Threshold Asymptotics for Ferrers Rank Spaces

Threshold asymptotic density of optimal `m`-dimensional `[full 2 m, 2]` Ferrers rank-metric spaces
for every `2 ≤ m` from Gruica and Ravagnani's paper on the rook theory of the Etzion–Silberstein
conjecture, proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2209.05114».etzionSilbersteinBound_full_two_row`,
  `Papers.«arxiv-2209.05114».rowGraphMap`, `Papers.«arxiv-2209.05114».graphSubspace`.
- `Papers.«arxiv-2209.05114».isFerrersRankSpace_graphSubspace_iff`,
  `Papers.«arxiv-2209.05114».ferrersRankSpaceCount_full_two_row_eq`.
- `Papers.«arxiv-2209.05114».hasEigenvalueFinset`, `Papers.«arxiv-2209.05114».indepLineTuples`,
  `Papers.«arxiv-2209.05114».ferrersRankSpaceCount_full_two_row_inclusion_exclusion`,
  `Papers.«arxiv-2209.05114».card_inf_hasEigenvalueFinset_eq_zero_of_lt`,
  `Papers.«arxiv-2209.05114».card_indepLineTuples_mul_pow`.
- `Papers.«arxiv-2209.05114».tendsto_ferrersRankDensityAt_full_two_row`,
  `Papers.«arxiv-2209.05114».alternatingFactorialSum`,
  `Papers.«arxiv-2209.05114».alternatingFactorialSum_pos`,
  `Papers.«arxiv-2209.05114».alternatingFactorialSum_lt_one`,
  `Papers.«arxiv-2209.05114».neither_sparse_nor_dense_full_two_row`.

## Source correspondence
Corresponds to `main.tex`, Section 3 (`\label{sec:3}`, L1220–1223).
-/

public section
open Filter Topology
open scoped Matrix
namespace Papers.arxiv_2209_05114
open Combinatorics RankMetric

/-- Scoped `Fintype` instance on linear maps between finite modules. -/
noncomputable scoped instance instFintypeLinearMap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Finite M] [Finite N] :
    Fintype (M →ₗ[R] N) :=
  @Fintype.ofFinite _ (Finite.of_injective DFunLike.coe DFunLike.coe_injective)
/-- Scoped `DecidableEq` instance on linear maps from a `Fintype` into a `DecidableEq` codomain. -/
scoped instance instDecidableEqLinearMap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype M] [DecidableEq N] :
    DecidableEq (M →ₗ[R] N) := Function.Injective.decidableEq DFunLike.coe_injective
/-! ### Etzion–Silberstein bound and eigenvalue-free endomorphism bijection -/
/-- For every `2 ≤ m`, the Etzion–Silberstein bound of `FerrersBoard.full 2 m` at `d = 2` is `m`. -/
theorem etzionSilbersteinBound_full_two_row {m : ℕ} (hm : 2 ≤ m) :
    (FerrersBoard.full 2 m).etzionSilbersteinBound 2 = m := by
  rw [FerrersBoard.etzionSilbersteinBound_full (by decide) (by omega),
    Nat.max_eq_right hm, Nat.min_eq_left hm]; omega
/-- Linear embedding sending `v : Fin m → F` to the `2 × m` matrix with rows `v` and `T v`. -/
def rowGraphMap {F : Type*} [Field F] {m : ℕ} (T : Module.End F (Fin m → F)) :
    (Fin m → F) →ₗ[F] Matrix (Fin 2) (Fin m) F :=
  { toFun v := Matrix.of ![v, T v], map_add' _ _ := by ext i j; fin_cases i <;> simp
    map_smul' _ _ := by ext i j; fin_cases i <;> simp }
/-- Evaluation of `rowGraphMap` at `v`. -/
@[simp] theorem rowGraphMap_apply {F : Type*} [Field F] {m : ℕ} (T : Module.End F (Fin m → F))
    (v : Fin m → F) : rowGraphMap T v = Matrix.of ![v, T v] := by rfl
/-- The `m`-dimensional graph subspace `{Matrix.of ![v, T v] | v : Fin m → F}` of `T`. -/
def graphSubspace {F : Type*} [Field F] {m : ℕ} (T : Module.End F (Fin m → F)) :
    Submodule F (Matrix (Fin 2) (Fin m) F) := LinearMap.range (rowGraphMap T)
/-- Definitional unfolding of `graphSubspace`. -/
theorem graphSubspace_def {F : Type*} [Field F] {m : ℕ} (T : Module.End F (Fin m → F)) :
    graphSubspace T = LinearMap.range (rowGraphMap T) := by rfl
private lemma rowGraphMap_injective {F : Type*} [Field F] {m : ℕ}
    (T : Module.End F (Fin m → F)) : Function.Injective (rowGraphMap T) := fun _ _ h ↦
  funext fun j ↦ congr_fun (congr_fun h 0) j
/-- For every endomorphism `T : Module.End F (Fin m → F)`, `graphSubspace T` has dimension `m`. -/
@[simp] theorem finrank_graphSubspace {F : Type*} [Field F] {m : ℕ} (T : Module.End F (Fin m → F)) :
    Module.finrank F (graphSubspace T) = m := by
  rw [graphSubspace_def, LinearMap.finrank_range_of_inj (rowGraphMap_injective T),
    Module.finrank_fin_fun]
private lemma rank_of_two_rows {F : Type*} [Field F] {m : ℕ} (v w : Fin m → F) :
    (Matrix.of ![v, w]).rank = Module.finrank F (Submodule.span F {v, w}) := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
    show Set.range (Matrix.of ![v, w])ᵀ.col = {v, w} by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, show (Matrix.of ![v, w])ᵀ.col 0 = v from
        funext fun _ ↦ rfl, show (Matrix.of ![v, w])ᵀ.col 1 = w from funext fun _ ↦ rfl,
        Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
private lemma rank_of_two_rows_zero_left_le_one {F : Type*} [Field F] {m : ℕ} (w : Fin m → F) :
    (Matrix.of ![0, w]).rank ≤ 1 := by
  rw [rank_of_two_rows]
  have hle : Submodule.span F ({0, w} : Set (Fin m → F)) ≤ F ∙ w := Submodule.span_le.mpr fun x hx ↦
    (Set.mem_insert_iff.mp hx).elim (fun h0 ↦ h0 ▸ Submodule.zero_mem _) fun h ↦
      Submodule.subset_span h
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Submodule.span_zero_singleton] at hle; exact (Submodule.finrank_mono hle).trans (by simp)
  · exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hw)
private lemma two_le_rank_of_two_rows_iff {F : Type*} [Field F] {m : ℕ} {v w : Fin m → F}
    (hv : v ≠ 0) : 2 ≤ (Matrix.of ![v, w]).rank ↔ ∀ c : F, w ≠ c • v := by
  rw [rank_of_two_rows]; refine ⟨fun hge c hc ↦ ?_, fun hne ↦ ?_⟩
  · have hsub : Submodule.span F ({v, w} : Set (Fin m → F)) ≤ F ∙ v :=
      Submodule.span_le.mpr fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with hxv | hxw
        · rw [hxv]; exact Submodule.mem_span_singleton_self v
        · rw [Set.mem_singleton_iff.mp hxw, hc]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    have hle := (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hv); omega
  · let f : Fin 2 → (Fin m → F) := ![v, w]
    have hli : LinearIndependent F f := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hgw : g 1 • w = (-g 0) • v := by simpa [neg_smul] using eq_neg_of_add_eq_zero_right hg
        exact hne (-(g 1)⁻¹ * g 0)
          (by simpa [inv_smul_smul₀ h1, smul_smul, neg_mul] using congrArg ((g 1)⁻¹ • ·) hgw)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg; exact (smul_eq_zero.mp hg).resolve_right hv
      fin_cases i <;> assumption
    rw [show ({v, w} : Set (Fin m → F)) = Set.range f by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      finrank_span_eq_card hli, Fintype.card_fin]
/-- `graphSubspace T` is a `[full 2 m, 2]`-space iff `T` has no eigenvalue in `F`. -/
theorem isFerrersRankSpace_graphSubspace_iff {F : Type*} [Field F] {m : ℕ}
    (T : Module.End F (Fin m → F)) : IsFerrersRankSpace F (FerrersBoard.full 2 m) 2
      (graphSubspace T) ↔ ∀ c : F, ∀ v : Fin m → F, v ≠ 0 → T v ≠ c • v := by
  rw [isFerrersRankSpace_iff]
  have hsup : graphSubspace T ≤ (FerrersBoard.full 2 m).supportedMatrices F :=
    fun _ _ _ _ hm ↦ False.elim (hm (FerrersBoard.mem_full 2 m _))
  refine ⟨fun h c v hv ↦ (two_le_rank_of_two_rows_iff hv).mp (h.2 _ ⟨v, rfl⟩
    fun h0 ↦ hv (funext fun j ↦ congr_fun (congr_fun h0 0) j)) c,
    fun h ↦ ⟨hsup, fun M hM hne ↦ ?_⟩⟩
  obtain ⟨v, rfl⟩ := hM; have hv : v ≠ 0 := fun hv0 ↦ hne (by rw [hv0, map_zero])
  rw [rowGraphMap_apply]; exact (two_le_rank_of_two_rows_iff hv).mpr fun c ↦ h c v hv
private lemma graphSubspace_injective {F : Type*} [Field F] {m : ℕ} :
    Function.Injective (graphSubspace (F := F) (m := m)) := fun T₁ T₂ h ↦
  LinearMap.ext fun v ↦ funext fun j ↦ by
    have hmem : rowGraphMap T₁ v ∈ graphSubspace T₂ := h ▸ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hmem; have huv : u = v := funext fun r ↦ congr_fun (congr_fun hu 0) r
    subst huv; exact (congr_fun (congr_fun hu 1) j).symm
private lemma exists_graphSubspace_of_good {F : Type*} [Field F] {m : ℕ}
    {U : Submodule F (Matrix (Fin 2) (Fin m) F)}
    (hU : IsFerrersRankSpace F (FerrersBoard.full 2 m) 2 U) (hdim : Module.finrank F U = m) :
    ∃ T : Module.End F (Fin m → F), graphSubspace T = U := by
  let row0 : U →ₗ[F] (Fin m → F) := { toFun M := M.1 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let row1 : U →ₗ[F] (Fin m → F) := { toFun M := M.1 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective row0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro M hker; by_contra hMne
    have h2 := (isFerrersRankSpace_iff.mp hU).2 M.1 M.2 (fun h0 ↦ hMne (Subtype.ext h0))
    have hMeq : M.1 = Matrix.of ![0, M.1 1] := by
      ext i j; fin_cases i <;> [exact congr_fun hker j; rfl]
    have hle : M.1.rank ≤ 1 := hMeq ▸ rank_of_two_rows_zero_left_le_one (M.1 1); omega
  let e : U ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective row0 ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).mp hinj⟩
  let T : Module.End F (Fin m → F) := row1.comp e.symm.toLinearMap
  refine ⟨T, Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_graphSubspace T).trans hdim.symm)⟩
  rintro _ ⟨v, rfl⟩
  have heq : rowGraphMap T v = (e.symm v).1 := by
    ext i j; fin_cases i <;> [exact (congr_fun (e.apply_symm_apply v) j).symm; rfl]
  exact heq ▸ (e.symm v).2
/-- Over any field `F`, the count of `m`-dimensional `[full 2 m, 2]`-spaces equals the `Nat.card` of
eigenvalue-free linear endomorphisms of `Fin m → F`. -/
theorem ferrersRankSpaceCount_full_two_row_eq (F : Type*) [Field F] (m : ℕ) :
    ferrersRankSpaceCount F (FerrersBoard.full 2 m) m 2 =
      Nat.card {T : Module.End F (Fin m → F) // ∀ c : F, ∀ v : Fin m → F, v ≠ 0 → T v ≠ c • v} := by
  rw [ferrersRankSpaceCount_def]; refine (Nat.card_congr (Equiv.ofBijective
    (fun T : {T : Module.End F (Fin m → F) // ∀ c : F, ∀ v : Fin m → F, v ≠ 0 → T v ≠ c • v} ↦
      ⟨graphSubspace T.1, (isFerrersRankSpace_graphSubspace_iff T.1).mpr T.2,
        finrank_graphSubspace T.1⟩)
    ⟨fun _ _ h ↦ Subtype.ext (graphSubspace_injective (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨U, hU, hdim⟩; obtain ⟨T, rfl⟩ := exists_graphSubspace_of_good hU hdim
  exact ⟨⟨T, (isFerrersRankSpace_graphSubspace_iff T).mp hU⟩, rfl⟩
/-! ### Inclusion-exclusion and eigenspace truncation -/
/-- The finset of linear endomorphisms of `Fin m → F` admitting `c` as an eigenvalue. -/
noncomputable def hasEigenvalueFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (c : F) : Finset (Module.End F (Fin m → F)) :=
  Finset.univ.filter fun T ↦ ∃ v : Fin m → F, v ≠ 0 ∧ T v = c • v
/-- Definitional unfolding of `hasEigenvalueFinset`. -/
theorem hasEigenvalueFinset_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (c : F) :
    hasEigenvalueFinset F m c =
      Finset.univ.filter fun T ↦ ∃ v : Fin m → F, v ≠ 0 ∧ T v = c • v := by rfl
/-- Membership characterization for `hasEigenvalueFinset`. -/
@[simp] theorem mem_hasEigenvalueFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {c : F} {T : Module.End F (Fin m → F)} :
    T ∈ hasEigenvalueFinset F m c ↔ ∃ v : Fin m → F, v ≠ 0 ∧ T v = c • v := by
  simp [hasEigenvalueFinset_def]
/-- Inclusion-exclusion expansion of `ferrersRankSpaceCount F (full 2 m) m 2` over `t ⊆ F`. -/
theorem ferrersRankSpaceCount_full_two_row_inclusion_exclusion (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) : (ferrersRankSpaceCount F (FerrersBoard.full 2 m) m 2 : ℤ) =
      ∑ t ∈ (Finset.univ : Finset F).powerset,
        (-1 : ℤ) ^ t.card * ((t.inf (hasEigenvalueFinset F m)).card : ℤ) := by
  have hcard : ferrersRankSpaceCount F (FerrersBoard.full 2 m) m 2 =
      ((Finset.univ : Finset F).inf fun c ↦ (hasEigenvalueFinset F m c)ᶜ).card := by classical
    rw [ferrersRankSpaceCount_full_two_row_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_congr_decidable]; congr 1; ext T; simp [Finset.mem_inf]
  rw [hcard, Finset.inclusion_exclusion_card_inf_compl]
/-- Whenever `m < t.card`, no endomorphism of `Fin m → F` admits every `c ∈ t` as an eigenvalue. -/
theorem card_inf_hasEigenvalueFinset_eq_zero_of_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {t : Finset F} (ht : m < t.card) : (t.inf (hasEigenvalueFinset F m)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro T hT
  choose v hv using fun c : t ↦ mem_hasEigenvalueFinset.mp (Finset.mem_inf.mp hT c.1 c.2)
  have heig : ∀ c : t, T.HasEigenvector c.1 (v c) := fun c ↦
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv c).2, (hv c).1⟩
  have hle := (T.eigenvectors_linearIndependent' Subtype.val Subtype.val_injective v
    heig).fintype_card_le_finrank; rw [Fintype.card_coe, Module.finrank_fin_fun] at hle; omega
/-- Truncated inclusion-exclusion formula summing over subset sizes `j ∈ Finset.range (m + 1)`. -/
theorem ferrersRankSpaceCount_full_two_row_sum_range (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) : (ferrersRankSpaceCount F (FerrersBoard.full 2 m) m 2 : ℤ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j *
        ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset F),
          ((t.inf (hasEigenvalueFinset F m)).card : ℤ) := by
  rw [ferrersRankSpaceCount_full_two_row_inclusion_exclusion, Finset.sum_powerset]
  have hrew : ∀ j ∈ Finset.range ((Finset.univ : Finset F).card + 1),
      (∑ t ∈ Finset.powersetCard j (Finset.univ : Finset F),
        (-1 : ℤ) ^ t.card * ((t.inf (hasEigenvalueFinset F m)).card : ℤ)) =
      (-1 : ℤ) ^ j * ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset F),
        ((t.inf (hasEigenvalueFinset F m)).card : ℤ) := fun j _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
  rw [Finset.sum_congr rfl hrew, Finset.card_univ]
  rcases le_or_gt (Fintype.card F) m with hle | hgt
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    have hlt : (Finset.univ : Finset F).card < j := by rw [Finset.card_univ]; simp_all
    simp [Finset.powersetCard_eq_empty.mpr hlt]
  · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
    have hlt : m < j := by rw [Finset.mem_range] at hj; omega
    have hzero : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset F),
        ((t.inf (hasEigenvalueFinset F m)).card : ℤ) = 0 := fun t ht ↦ by
      exact_mod_cast card_inf_hasEigenvalueFinset_eq_zero_of_lt
        ((Finset.mem_powersetCard.mp ht).2 ▸ hlt)
    simp [Finset.sum_eq_zero hzero]
/-! ### Independent line tuples and endomorphism extension bounds -/
private abbrev LineSub (F : Type*) [Field F] (m : ℕ) :=
  {W : Submodule F (Fin m → F) // Module.finrank F W = 1}
private lemma card_lineSub (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (LineSub F m) = qBinom (Fintype.card F) m 1 := by
  rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq 1, Nat.card_eq_fintype_card,
    Module.finrank_fin_fun]
/-- The finset of `j`-tuples of `1`-dimensional subspaces of `Fin m → F` with `j`-D join. -/
noncomputable def indepLineTuples (F : Type*) [Field F] [Fintype F] (m j : ℕ) :
    Finset (Fin j → {W : Submodule F (Fin m → F) // Module.finrank F W = 1}) :=
  @Finset.filter _ (fun L : Fin j → {W : Submodule F (Fin m → F) // Module.finrank F W = 1} ↦
    Module.finrank F ↥(⨆ i : Fin j, (L i).1) = j) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `indepLineTuples`. -/
theorem indepLineTuples_def (F : Type*) [Field F] [Fintype F] (m j : ℕ) :
    indepLineTuples F m j = @Finset.filter _
      (fun L : Fin j → {W : Submodule F (Fin m → F) // Module.finrank F W = 1} ↦
        Module.finrank F ↥(⨆ i : Fin j, (L i).1) = j) (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `indepLineTuples`. -/
@[simp] theorem mem_indepLineTuples {F : Type*} [Field F] [Fintype F] {m j : ℕ}
    {L : Fin j → {W : Submodule F (Fin m → F) // Module.finrank F W = 1}} :
    L ∈ indepLineTuples F m j ↔ Module.finrank F ↥(⨆ i : Fin j, (L i).1) = j := by
  rw [indepLineTuples_def, @Finset.mem_filter]; simp
private lemma iSup_fin_castSucc {α : Type*} [CompleteLattice α] {j : ℕ} (f : Fin (j + 1) → α) :
    (⨆ i : Fin (j + 1), f i) = (⨆ i : Fin j, f i.castSucc) ⊔ f (Fin.last j) :=
  le_antisymm (iSup_le (Fin.lastCases le_sup_right fun i ↦
    le_sup_of_le_left (le_iSup (fun k : Fin j ↦ f k.castSucc) i)))
    (sup_le (iSup_le fun i ↦ le_iSup f i.castSucc) (le_iSup f (Fin.last j)))
private lemma finrank_iSup_lines_le {F : Type*} [Field F] {m : ℕ} :
    ∀ {j : ℕ} (L : Fin j → LineSub F m), Module.finrank F ↥(⨆ i : Fin j, (L i).1) ≤ j
  | 0, _ => by simp
  | j + 1, L => by
    rw [iSup_fin_castSucc]; have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ i : Fin j, (L i.castSucc).1) (L (Fin.last j)).1
    have h2 := finrank_iSup_lines_le fun i ↦ L i.castSucc; have h3 := (L (Fin.last j)).2; omega
private lemma snoc_mem_indepLineTuples_iff {F : Type*} [Field F] [Fintype F] {m j : ℕ}
    {L₀ : Fin j → LineSub F m} {W : LineSub F m} :
    Fin.snoc (α := fun _ ↦ LineSub F m) L₀ W ∈ indepLineTuples F m (j + 1) ↔
      L₀ ∈ indepLineTuples F m j ∧ ¬ (W.1 ≤ ⨆ i : Fin j, (L₀ i).1) := by
  rw [mem_indepLineTuples, mem_indepLineTuples]
  let αf : Fin (j + 1) → Type _ := fun _ ↦ LineSub F m
  let S₀ : Submodule F (Fin m → F) := ⨆ i : Fin j, (L₀ i).1
  have hiSup : (⨆ i : Fin (j + 1), (Fin.snoc (α := αf) L₀ W i).1) = S₀ ⊔ W.1 := by
    rw [iSup_fin_castSucc, Fin.snoc_last (α := αf)]
    exact congrArg (· ⊔ W.1) (iSup_congr fun i ↦ by rw [Fin.snoc_castSucc (α := αf)])
  rw [hiSup]; change Module.finrank F ↥(S₀ ⊔ W.1) = j + 1 ↔ Module.finrank F S₀ = j ∧ ¬ (W.1 ≤ S₀)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ W.1
  have hS₀_le : Module.finrank F S₀ ≤ j := finrank_iSup_lines_le L₀; have hW1 := W.2
  have hinf_le := (Submodule.finrank_mono (inf_le_right : S₀ ⊓ W.1 ≤ W.1)).trans_eq hW1
  refine ⟨fun hsup ↦ ⟨by omega, fun hle ↦ ?_⟩, fun ⟨hS₀_eq, hnot_le⟩ ↦ ?_⟩
  · rw [inf_eq_right.mpr hle, hW1] at hgrass; omega
  · have hinf0 : Module.finrank F ↥(S₀ ⊓ W.1) = 0 :=
      (Nat.le_one_iff_eq_zero_or_eq_one.mp hinf_le).resolve_right fun h1 ↦ hnot_le <|
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hW1.symm)) ▸ inf_le_left
    omega
/-- Exact product formula `#(indepLineTuples F m j) * (q - 1) ^ j = ∏ r < j, (q ^ m - q ^ r)`
for `j ≤ m` over a finite field `F` of cardinality `q = Fintype.card F`. -/
theorem card_indepLineTuples_mul_pow (F : Type*) [Field F] [Fintype F] {m j : ℕ} (hj : j ≤ m) :
    (indepLineTuples F m j).card * (Fintype.card F - 1) ^ j =
      ∏ r ∈ Finset.range j, (Fintype.card F ^ m - Fintype.card F ^ r) := by classical
  induction j with
  | zero =>
    have huniv : indepLineTuples F m 0 = Finset.univ := by
      ext L; simp only [mem_indepLineTuples, Finset.mem_univ, iff_true]; simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
  | succ j ih =>
    have hj_le : j ≤ m := Nat.le_of_succ_le hj; let αf : Fin (j + 1) → Type _ := fun _ ↦ LineSub F m
    have hstep : (indepLineTuples F m (j + 1)).card = (indepLineTuples F m j).card *
        (qBinom (Fintype.card F) m 1 - qBinom (Fintype.card F) j 1) := by
      have hbij : (indepLineTuples F m (j + 1)).card = ((indepLineTuples F m j).sigma fun L₀ ↦
          Finset.univ.filter fun W : LineSub F m ↦ ¬ (W.1 ≤ ⨆ i, (L₀ i).1)).card := by
        refine Finset.card_bij (fun L _ ↦ ⟨Fin.init L, L (Fin.last j)⟩) (fun L hL ↦ ?_)
          (fun L₁ _ L₂ _ h ↦ ?_) fun ⟨L₀, W⟩ hmem ↦ ?_
        · have hsnoc : Fin.snoc (α := αf) (Fin.init L) (L (Fin.last j)) = L := Fin.snoc_init_self L
          rw [← hsnoc] at hL; rcases snoc_mem_indepLineTuples_iff.mp hL with ⟨h1, h2⟩
          exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        · rcases Sigma.mk.inj_iff.mp h with ⟨hinit, hlast⟩
          rw [← Fin.snoc_init_self L₁, ← Fin.snoc_init_self L₂, hinit, eq_of_heq hlast]
        · rcases Finset.mem_sigma.mp hmem with ⟨hL₀, hW⟩
          exact ⟨Fin.snoc (α := αf) L₀ W, snoc_mem_indepLineTuples_iff.mpr
            ⟨hL₀, (Finset.mem_filter.mp hW).2⟩,
            Sigma.ext (Fin.init_snoc (α := αf) W L₀) (heq_of_eq (Fin.snoc_last (α := αf) W L₀))⟩
      rw [hbij, Finset.card_sigma]
      have hfib : ∀ L₀ ∈ indepLineTuples F m j,
          (Finset.univ.filter fun W : LineSub F m ↦ ¬ (W.1 ≤ ⨆ i, (L₀ i).1)).card =
            qBinom (Fintype.card F) m 1 - qBinom (Fintype.card F) j 1 := fun L₀ hL₀ ↦ by
        set S₀ : Submodule F (Fin m → F) := ⨆ i, (L₀ i).1
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (LineSub F m))) (fun W : LineSub F m ↦ W.1 ≤ S₀)
        rw [Finset.card_univ, card_lineSub F m] at hpart
        have hle_card : (Finset.univ.filter fun W : LineSub F m ↦ W.1 ≤ S₀).card =
            qBinom (Fintype.card F) j 1 := by
          have hcardS₀ : qBinom (Fintype.card F) j 1 =
              Nat.card {W : Submodule F (Fin m → F) // W ≤ S₀ ∧ Module.finrank F W = 1} := by
            rw [Submodule.natCard_le_and_finrank_eq S₀ 1, Nat.card_eq_fintype_card,
              mem_indepLineTuples.mp hL₀]
          rw [hcardS₀, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
          exact Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        omega
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    let q := Fintype.card F; have hq1 : 1 ≤ q := Fintype.card_pos
    have hmul_sub : (qBinom q m 1 - qBinom q j 1) * (q - 1) = q ^ m - q ^ j := by
      rw [Nat.sub_mul, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
      have := Nat.one_le_pow j q hq1; have := Nat.pow_le_pow_right hq1 hj_le; omega
    calc (indepLineTuples F m (j + 1)).card * (q - 1) ^ (j + 1)
        = ((indepLineTuples F m j).card * (q - 1) ^ j) *
            ((qBinom q m 1 - qBinom q j 1) * (q - 1)) := by rw [hstep, pow_succ]; ring
      _ = (∏ r ∈ Finset.range j, (q ^ m - q ^ r)) * (q ^ m - q ^ j) := by rw [ih hj_le, hmul_sub]
      _ = ∏ r ∈ Finset.range (j + 1), (q ^ m - q ^ r) := (Finset.prod_range_succ _ j).symm
private def subspaceRes {F : Type*} [Field F] {m : ℕ} (S : Submodule F (Fin m → F)) :
    Module.End F (Fin m → F) →ₗ[F] (S →ₗ[F] (Fin m → F)) :=
  { toFun T := T.comp S.subtype, map_add' _ _ := rfl, map_smul' _ _ := rfl }
private lemma subspaceRes_surjective {F : Type*} [Field F] {m : ℕ}
    (S : Submodule F (Fin m → F)) : Function.Surjective (subspaceRes S) := fun f ↦ by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S; refine ⟨f.comp (S.projectionOnto C hC), ?_⟩
  ext x j; simp [subspaceRes, Submodule.projectionOnto_apply_left hC x]
private lemma card_fiber_subspaceRes {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (S : Submodule F (Fin m → F)) (f : S →ₗ[F] (Fin m → F)) [DecidablePred (subspaceRes S · = f)] :
    (Finset.univ.filter fun T : Module.End F (Fin m → F) ↦ subspaceRes S T = f).card =
      Fintype.card F ^ (m * (m - Module.finrank F S)) := by classical
  obtain ⟨T₀, hT₀⟩ := subspaceRes_surjective S f
  have hrn := LinearMap.finrank_range_add_finrank_ker (subspaceRes S)
  rw [LinearMap.range_eq_top.mpr (subspaceRes_surjective S), finrank_top, Module.finrank_linearMap,
    Module.finrank_linearMap, Module.finrank_fin_fun] at hrn
  have hS_le := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun (R := F) (n := m))
  have hker_dim : Module.finrank F (LinearMap.ker (subspaceRes S)) =
      m * (m - Module.finrank F S) := by
    rw [Nat.mul_sub]; have := mul_comm (Module.finrank F S) m; omega
  have hbij : (Finset.univ.filter fun T : Module.End F (Fin m → F) ↦ subspaceRes S T = f).card =
      (Finset.univ : Finset (LinearMap.ker (subspaceRes S))).card :=
    (Finset.card_bij (fun z _ ↦ T₀ + z.1)
      (fun z _ ↦ by simp [map_add, hT₀, LinearMap.mem_ker.mp z.2])
      (fun _ _ _ _ h ↦ Subtype.ext (add_left_cancel h)) fun T hT ↦
        ⟨⟨T - T₀, by rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hT).2, hT₀, sub_self]⟩,
          Finset.mem_univ _, add_sub_cancel T₀ T⟩).symm
  rw [hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := F), hker_dim]
private noncomputable def lineBasisVec {F : Type*} [Field F] {m : ℕ} (W : LineSub F m) :
    Fin m → F := (Module.finBasis F W.1 ⟨0, by rw [W.2]; omega⟩).1
private lemma lineBasisVec_mem {F : Type*} [Field F] {m : ℕ} (W : LineSub F m) :
    lineBasisVec W ∈ W.1 := (Module.finBasis F W.1 ⟨0, by rw [W.2]; omega⟩).2
private lemma lineBasisVec_ne_zero {F : Type*} [Field F] {m : ℕ} (W : LineSub F m) :
    lineBasisVec W ≠ 0 := fun h0 ↦
  (Module.finBasis F W.1).ne_zero ⟨0, by rw [W.2]; omega⟩ (Subtype.ext h0)
private lemma span_lineBasisVec_eq {F : Type*} [Field F] {m : ℕ} (W : LineSub F m) :
    (F ∙ lineBasisVec W) = W.1 := Submodule.eq_of_le_of_finrank_eq
  (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (lineBasisVec_mem W)))
  ((finrank_span_singleton (lineBasisVec_ne_zero W)).trans W.2.symm)
private lemma linearIndependent_lineBasisVec {F : Type*} [Field F] [Fintype F] {m j : ℕ}
    {L : Fin j → LineSub F m} (hL : L ∈ indepLineTuples F m j) :
    LinearIndependent F (fun i ↦ lineBasisVec (L i)) := by
  have hspan : Submodule.span F (Set.range fun i ↦ lineBasisVec (L i)) = ⨆ i, (L i).1 := by
    rw [Submodule.span_range_eq_iSup]; exact iSup_congr fun i ↦ span_lineBasisVec_eq (L i)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change j = Module.finrank F ↥(Submodule.span F (Set.range fun i ↦ lineBasisVec (L i)))
  rw [hspan, mem_indepLineTuples.mp hL]
private noncomputable def extFinset {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    (e : Fin j ≃ t) (L : Fin j → LineSub F m) : Finset (Module.End F (Fin m → F)) :=
  @Finset.filter _ (fun T : Module.End F (Fin m → F) ↦
    ∀ i : Fin j, ∀ x ∈ (L i).1, T x = (e i).1 • x) (Classical.decPred _) Finset.univ
@[simp] private lemma mem_extFinset {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    {e : Fin j ≃ t} {L : Fin j → LineSub F m} {T : Module.End F (Fin m → F)} :
    T ∈ extFinset e L ↔ ∀ i : Fin j, ∀ x ∈ (L i).1, T x = (e i).1 • x := by
  rw [extFinset, @Finset.mem_filter]; simp
private lemma card_extFinset {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    (e : Fin j ≃ t) {L : Fin j → LineSub F m} (hL : L ∈ indepLineTuples F m j) :
    (extFinset e L).card = Fintype.card F ^ (m * (m - j)) := by classical
  have hli := linearIndependent_lineBasisVec hL
  set b : Fin j → (Fin m → F) := fun i ↦ lineBasisVec (L i)
  have hspan : Submodule.span F (Set.range b) = ⨆ i, (L i).1 := by
    rw [Submodule.span_range_eq_iSup]; exact iSup_congr fun i ↦ span_lineBasisVec_eq (L i)
  let B := Module.Basis.span hli
  let f₀ : Submodule.span F (Set.range b) →ₗ[F] (Fin m → F) := B.constr F fun i ↦ (e i).1 • b i
  have heq : extFinset e L = Finset.univ.filter
      (fun T ↦ subspaceRes (Submodule.span F (Set.range b)) T = f₀) := by
    ext T; simp only [mem_extFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hT ↦ B.ext fun i ↦ ?_, fun hTf i x hx ↦ ?_⟩
    · rw [Module.Basis.constr_basis B F _ i, Module.Basis.span_apply hli i]
      exact hT i (b i) (lineBasisVec_mem (L i))
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((span_lineBasisVec_eq (L i)) ▸ hx)
      have hBi := congr_fun (congrArg DFunLike.coe hTf) (B i)
      rw [Module.Basis.constr_basis B F _ i, Module.Basis.span_apply hli i] at hBi
      change T (b i) = (e i).1 • b i at hBi; rw [map_smul, hBi, smul_comm]
  rw [heq, card_fiber_subspaceRes, hspan, mem_indepLineTuples.mp hL]
private noncomputable def badExt {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    (e : Fin j ≃ t) (L : Fin j → LineSub F m) (i₀ : Fin j) (W' : LineSub F m) :
    Finset (Module.End F (Fin m → F)) := @Finset.filter _
  (fun T : Module.End F (Fin m → F) ↦ ∀ x ∈ W'.1, T x = (e i₀).1 • x)
  (Classical.decPred _) (extFinset e L)
@[simp] private lemma mem_badExt {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    {e : Fin j ≃ t} {L : Fin j → LineSub F m} {i₀ : Fin j} {W' : LineSub F m}
    {T : Module.End F (Fin m → F)} :
    T ∈ badExt e L i₀ W' ↔ T ∈ extFinset e L ∧ ∀ x ∈ W'.1, T x = (e i₀).1 • x := by
  rw [badExt, @Finset.mem_filter]
private lemma card_badExt_le {F : Type*} [Field F] [Fintype F] {m j : ℕ} {t : Finset F}
    (e : Fin j ≃ t) {L : Fin j → LineSub F m} (hL : L ∈ indepLineTuples F m j) (i₀ : Fin j)
    {W' : LineSub F m} (hW' : W' ≠ L i₀) :
    (badExt e L i₀ W').card ≤ if j < m then Fintype.card F ^ (m * (m - j - 1)) else 0 := by
  classical
  rcases (badExt e L i₀ W').eq_empty_or_nonempty with hemp | ⟨T₀, hT₀⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  rcases mem_badExt.mp hT₀ with ⟨hT₀_ext, hT₀_W'⟩
  have hT₀_L := mem_extFinset.mp hT₀_ext; have hli := linearIndependent_lineBasisVec hL
  set b : Fin j → (Fin m → F) := fun i ↦ lineBasisVec (L i)
  let S : Submodule F (Fin m → F) := ⨆ i, (L i).1; let w := lineBasisVec W'
  have hw_not_S : w ∉ S := fun hwS ↦ by
    have hspan : Submodule.span F (Set.range b) = S := by
      rw [Submodule.span_range_eq_iSup]; exact iSup_congr fun i ↦ span_lineBasisVec_eq (L i)
    obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hspan.symm ▸ hwS)
    have hsumL : T₀ (∑ i, c i • b i) = ∑ i, (c i * (e i).1) • b i := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, hT₀_L i (b i) (lineBasisVec_mem (L i)), smul_smul]
    have hsumR : (e i₀).1 • (∑ i, c i • b i) = ∑ i, (c i * (e i₀).1) • b i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    have hdiff : ∑ i, (c i * ((e i).1 - (e i₀).1)) • b i = 0 := by
      have hTx : T₀ (∑ i, c i • b i) = (e i₀).1 • (∑ i, c i • b i) :=
        hc_eq.symm ▸ hT₀_W' w (lineBasisVec_mem W')
      have hsub := sub_eq_zero.mpr (hsumL.symm.trans (hTx.trans hsumR))
      rw [← Finset.sum_sub_distrib] at hsub
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [mul_sub, sub_smul]).trans hsub
    have hci : ∀ i ≠ i₀, c i = 0 := fun i hne ↦
      (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff i)).resolve_right
        (sub_ne_zero.mpr fun heq ↦ hne (e.injective (Subtype.ext heq)))
    have hw_mem : w ∈ (L i₀).1 := by
      rw [← hc_eq, Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hci i hne])
        fun habs ↦ False.elim (habs (Finset.mem_univ i₀))]
      exact Submodule.smul_mem _ _ (lineBasisVec_mem (L i₀))
    exact hW' <| Subtype.ext <| Submodule.eq_of_le_of_finrank_eq
      ((span_lineBasisVec_eq W') ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)
      (W'.2.trans (L i₀).2.symm)
  have hinf0 : Module.finrank F ↥(S ⊓ W'.1) = 0 := (Nat.le_one_iff_eq_zero_or_eq_one.mp
    ((Submodule.finrank_mono inf_le_right).trans_eq W'.2)).resolve_right fun h1 ↦
      hw_not_S <| ((Submodule.eq_of_le_of_finrank_eq inf_le_right
        (h1.trans W'.2.symm)) ▸ inf_le_left) (lineBasisVec_mem W')
  have hdim_sup : Module.finrank F ↥(S ⊔ W'.1) = j + 1 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq S W'.1
    rw [mem_indepLineTuples.mp hL, W'.2, hinf0] at hg; omega
  have hj_lt : j < m := by
    have hle := Submodule.finrank_le (S ⊔ W'.1); rw [hdim_sup, Module.finrank_fin_fun] at hle; omega
  simp only [hj_lt, ↓reduceIte]
  have hsub : badExt e L i₀ W' ⊆ Finset.univ.filter
      (fun T ↦ subspaceRes (S ⊔ W'.1) T = subspaceRes (S ⊔ W'.1) T₀) := fun T hT ↦ by
    rcases mem_badExt.mp hT with ⟨hT_ext, hTW'⟩; have hTL := mem_extFinset.mp hT_ext
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle_ker : S ⊔ W'.1 ≤ LinearMap.ker (T - T₀) := sup_le (iSup_le fun i y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hTL i y hy, hT₀_L i y hy, sub_self])
      fun y hy ↦ by rw [LinearMap.mem_ker, LinearMap.sub_apply, hTW' y hy, hT₀_W' y hy, sub_self]
    ext x r; exact congr_fun (sub_eq_zero.mp (LinearMap.mem_ker.mp (hle_ker x.2))) r
  exact (Finset.card_le_card hsub).trans_eq
    (by rw [card_fiber_subspaceRes, hdim_sup, show m - (j + 1) = m - j - 1 by omega])
private lemma card_inf_hasEigenvalueFinset_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m j : ℕ} {t : Finset F} (ht : t.card = j) :
    let q := Fintype.card F; let I := (indepLineTuples F m j).card
    I * q ^ (m * (m - j)) ≤ (t.inf (hasEigenvalueFinset F m)).card +
        I * (if j < m then j * qBinom q m 1 * q ^ (m * (m - j - 1)) else 0) ∧
      (t.inf (hasEigenvalueFinset F m)).card ≤ I * q ^ (m * (m - j)) := by classical
  intro q I; let e : Fin j ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht])).symm
  let pairs := (indepLineTuples F m j).sigma (extFinset e)
  let badPairs := (indepLineTuples F m j).sigma fun L ↦ Finset.univ.biUnion fun i₀ : Fin j ↦
    (Finset.univ.erase (L i₀)).biUnion fun W' ↦ badExt e L i₀ W'
  have hpairs_card : pairs.card = I * q ^ (m * (m - j)) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun L hL ↦ card_extFinset e hL,
      Finset.sum_const, smul_eq_mul]
  have himg_eq : pairs.image Sigma.snd = t.inf (hasEigenvalueFinset F m) := by
    ext T; simp only [Finset.mem_image, Finset.mem_sigma, pairs, mem_extFinset, Finset.mem_inf,
      mem_hasEigenvalueFinset]
    refine ⟨fun ⟨⟨L, _⟩, ⟨_, hTL⟩, rfl⟩ c hc ↦ ?_, fun hT ↦ ?_⟩
    · let i := e.symm ⟨c, hc⟩
      have hei : (e i).1 = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
      exact ⟨lineBasisVec (L i), lineBasisVec_ne_zero (L i),
        (hTL i _ (lineBasisVec_mem (L i))).trans (hei ▸ rfl)⟩
    · choose v hv using fun i : Fin j ↦ hT (e i).1 (e i).2
      have he : ∀ i : Fin j, T.HasEigenvector (e i).1 (v i) := fun i ↦
        Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv i).2, (hv i).1⟩
      have hli := T.eigenvectors_linearIndependent' _ (Subtype.val_injective.comp e.injective) v he
      let L : Fin j → LineSub F m := fun i ↦ ⟨F ∙ v i, finrank_span_singleton (hv i).1⟩
      have hL : L ∈ indepLineTuples F m j := by
        rw [mem_indepLineTuples, (Submodule.span_range_eq_iSup (R := F) (v := v)).symm,
          finrank_span_eq_card hli, Fintype.card_fin]
      refine ⟨⟨L, T⟩, ⟨hL, fun i x hx ↦ ?_⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [map_smul, (hv i).2, smul_comm]
  have hupper : (t.inf (hasEigenvalueFinset F m)).card ≤ I * q ^ (m * (m - j)) := by
    rw [← himg_eq, ← hpairs_card]; exact Finset.card_image_le
  let goodPairs := pairs \ badPairs
  have hinj_good : Set.InjOn Sigma.snd
      (goodPairs : Set ((_ : Fin j → LineSub F m) × Module.End F (Fin m → F))) := by
    rintro ⟨L₁, T₁⟩ h₁ ⟨L₂, T₂⟩ h₂ hT_eq; dsimp only at hT_eq; subst hT_eq
    rcases Finset.mem_sdiff.mp h₁ with ⟨hp₁, hnb₁⟩; rcases Finset.mem_sigma.mp hp₁ with ⟨hL₁, hT_L₁⟩
    have hTL₂ := mem_extFinset.mp (Finset.mem_sigma.mp (Finset.mem_sdiff.mp h₂).1).2
    by_contra hne; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h : L₁ = L₂ ↦ hne (by subst h; rfl))
    exact hnb₁ (Finset.mem_sigma.mpr ⟨hL₁, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨L₂ i₀, Finset.mem_erase.mpr ⟨hi₀.symm, Finset.mem_univ _⟩,
        mem_badExt.mpr ⟨hT_L₁, hTL₂ i₀⟩⟩⟩⟩)
  have hgood_le : goodPairs.card ≤ (t.inf (hasEigenvalueFinset F m)).card := by
    rw [← himg_eq, ← Finset.card_image_of_injOn hinj_good]
    exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
  have hbad_le : badPairs.card ≤
      I * (if j < m then j * qBinom q m 1 * q ^ (m * (m - j - 1)) else 0) := by
    rw [Finset.card_sigma]; refine (Finset.sum_le_sum fun L hL ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    calc _ ≤ ∑ i₀ : Fin j, ((Finset.univ.erase (L i₀)).biUnion fun W' ↦ badExt e L i₀ W').card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i₀ : Fin j, ∑ W' ∈ Finset.univ.erase (L i₀), (badExt e L i₀ W').card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ i₀ : Fin j, ∑ _ ∈ Finset.univ.erase (L i₀),
            (if j < m then q ^ (m * (m - j - 1)) else 0) :=
          Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun W' hW' ↦
            card_badExt_le e hL i₀ (Finset.mem_erase.mp hW').1
      _ ≤ ∑ _ : Fin j, qBinom q m 1 * (if j < m then q ^ (m * (m - j - 1)) else 0) :=
          Finset.sum_le_sum fun i₀ _ ↦ by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _
              ((Finset.card_erase_le).trans_eq (Finset.card_univ.trans (card_lineSub F m)))
      _ = if j < m then j * qBinom q m 1 * q ^ (m * (m - j - 1)) else 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; split_ifs <;> ring
  have hunion : pairs.card ≤ goodPairs.card + badPairs.card :=
    (Finset.card_le_card fun x hx ↦ by by_cases h : x ∈ badPairs <;> simp [goodPairs, hx, h]).trans
      (Finset.card_union_le _ _)
  exact ⟨by rw [← hpairs_card]; omega, hupper⟩
/-! ### Main threshold limit and strict non-sparseness / non-density -/
private lemma tendsto_prod_range_one : ∀ {j : ℕ} (f : ℕ → PrimePow → ℝ),
    (∀ r < j, Tendsto (f r) atTop (nhds 1)) →
    Tendsto (fun q : PrimePow ↦ ∏ r ∈ Finset.range j, f r q) atTop (nhds 1)
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    have hmul : Tendsto (fun q ↦ (∏ r ∈ Finset.range k, f r q) * f k q) atTop (nhds 1) := by
      simpa using (tendsto_prod_range_one f fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)).mul
        (hf k (Nat.lt_succ_self k))
    exact hmul.congr fun q ↦ (Finset.prod_range_succ (fun r ↦ f r q) k).symm
private lemma tendsto_sum_range_eq : ∀ {n : ℕ} (f : ℕ → PrimePow → ℝ) (g : ℕ → ℝ),
    (∀ j < n, Tendsto (f j) atTop (nhds (g j))) →
    Tendsto (fun q ↦ ∑ j ∈ Finset.range n, f j q) atTop (nhds (∑ j ∈ Finset.range n, g j))
  | 0, _, _, _ => by simp
  | k + 1, f, g, hf => by
    rw [Finset.sum_range_succ]
    exact ((tendsto_sum_range_eq f g fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add
      (hf k (Nat.lt_succ_self k))).congr fun q ↦ (Finset.sum_range_succ (fun j ↦ f j q) k).symm
private lemma tendsto_mainTerm_two_row {m j : ℕ} (hj : j ≤ m) :
    Tendsto (fun q : PrimePow ↦ ((q.1).choose j : ℝ) *
      ((indepLineTuples (PrimePowField q) m j).card : ℝ) *
      (q.1 : ℝ) ^ (m * (m - j)) / qBinom (q.1 : ℝ) (2 * m) m)
      atTop (nhds (1 / (j.factorial : ℝ))) := by
  have hinv := tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  have hA := tendsto_prod_range_one (j := j) (fun r q ↦ 1 - (r : ℝ) * (q.1 : ℝ)⁻¹)
    fun r _ ↦ by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (r : ℝ))
  have hB : Tendsto (fun q : PrimePow ↦ (1 - (q.1 : ℝ)⁻¹) ^ j) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow j
  have hC := tendsto_prod_range_one (j := j) (fun r q ↦ 1 - ((q.1 : ℝ)⁻¹) ^ (m - r)) fun r hlt ↦ by
    have hp0 : Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ (m - r)) atTop (nhds 0) := by
      simpa [zero_pow (by omega : m - r ≠ 0)] using hinv.pow (m - r)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp0
  have hD : Tendsto (fun q : PrimePow ↦ qBinom (q.1 : ℝ) (2 * m) m / (q.1 : ℝ) ^ (m * m))
      atTop (nhds 1) := by
    simpa [show m * (2 * m - m) = m * m by congr 1; omega] using
      tendsto_qBinom_div_pow_primePow (a := 2 * m) (b := m) (by omega)
  have hcomb := (((tendsto_const_nhds (x := 1 / (j.factorial : ℝ))).mul
    (hA.div hB one_ne_zero)).mul hC).div hD one_ne_zero
  rw [show (1 / (j.factorial : ℝ) * (1 / 1) * 1 / 1 : ℝ) = 1 / (j.factorial : ℝ) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [tendsto_val_primePow_atTop.eventually (eventually_ge_atTop j)] with q hqj
  dsimp only [Pi.div_apply]; have hx2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast two_le_primePow q
  have hx0 : (0 : ℝ) < (q.1 : ℝ) := by linarith
  have h1x : (1 : ℝ) - (q.1 : ℝ)⁻¹ ≠ 0 := by
    have : (q.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
  have hfac_ne := Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero j)
  have hqB_ne : qBinom (q.1 : ℝ) (2 * m) m ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
  have hchoose : ((q.1).choose j : ℝ) = (1 / (j.factorial : ℝ)) *
      ((q.1 : ℝ) ^ j * ∏ r ∈ Finset.range j, (1 - (r : ℝ) * (q.1 : ℝ)⁻¹)) := by
    have hdesc := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_factorial_mul_choose q.1 j)
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_mul, Nat.cast_prod] at hdesc
    have hfac : ∀ r ∈ Finset.range j, ((q.1 - r : ℕ) : ℝ) =
        (q.1 : ℝ) * (1 - (r : ℝ) * (q.1 : ℝ)⁻¹) := fun r hr ↦ by
      rw [Nat.cast_sub ((Finset.mem_range.mp hr).le.trans hqj)]; field_simp [hx0.ne']
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range] at hdesc
    rw [← mul_div_cancel_left₀ ((q.1).choose j : ℝ) hfac_ne, ← hdesc, one_div, inv_mul_eq_div]
  have hIl : ((indepLineTuples (PrimePowField q) m j).card : ℝ) =
      ((q.1 : ℝ) ^ (j * m) * ∏ r ∈ Finset.range j, (1 - ((q.1 : ℝ)⁻¹) ^ (m - r))) /
        ((q.1 : ℝ) ^ j * (1 - (q.1 : ℝ)⁻¹) ^ j) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (card_indepLineTuples_mul_pow (PrimePowField q) hj)
    rw [card_primePowField, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.one_le_of_lt (two_le_primePow q)), Nat.cast_one, Nat.cast_prod] at hnat
    have hfac : ∀ r ∈ Finset.range j, ((q.1 ^ m - q.1 ^ r : ℕ) : ℝ) =
        (q.1 : ℝ) ^ m * (1 - ((q.1 : ℝ)⁻¹) ^ (m - r)) := fun r hr ↦ by
      have hrm : r ≤ m := (Finset.mem_range.mp hr).le.trans hj
      rw [Nat.cast_sub (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two_le_primePow q)) hrm),
        Nat.cast_pow, Nat.cast_pow, inv_pow, show (q.1 : ℝ) ^ m =
          (q.1 : ℝ) ^ r * (q.1 : ℝ) ^ (m - r) by rw [← pow_add, Nat.add_sub_of_le hrm]]
      field_simp [hx0.ne']
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← pow_mul', show ((q.1 : ℝ) - 1) ^ j = (q.1 : ℝ) ^ j * (1 - (q.1 : ℝ)⁻¹) ^ j by
        rw [← mul_pow]; congr 1; field_simp [hx0.ne']] at hnat
    exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero j hx0.ne') (pow_ne_zero j h1x)) hnat
  have hexp_mm : (q.1 : ℝ) ^ (j * m) * (q.1 : ℝ) ^ (m * (m - j)) = (q.1 : ℝ) ^ (m * m) := by
    rw [← pow_add]; congr 1; rw [mul_comm j m, ← Nat.mul_add, Nat.add_sub_of_le hj]
  rw [hchoose, hIl]; have hxj_ne := pow_ne_zero j hx0.ne'; have h1xj_ne := pow_ne_zero j h1x
  field_simp [hxj_ne, h1xj_ne, hqB_ne, pow_ne_zero (m * m) hx0.ne', hfac_ne]
  rw [mul_assoc _ ((q.1 : ℝ) ^ (j * m)) ((q.1 : ℝ) ^ (m * (m - j))), hexp_mm]
private lemma tendsto_qBinom_one_div_pow {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun q : PrimePow ↦ qBinom (q.1 : ℝ) m 1 / (q.1 : ℝ) ^ m) atTop (nhds 0) := by
  have hinv1 : Tendsto (fun q : PrimePow ↦ (m : ℝ) * (q.1 : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop).const_mul (m : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv1
    (Filter.Eventually.of_forall fun q ↦ div_nonneg (qBinom_nonneg (Nat.cast_nonneg _) _ _)
      (pow_nonneg (Nat.cast_nonneg _) m)) ?_
  filter_upwards with q
  have hx1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.one_le_of_lt (two_le_primePow q)
  have hqB_le : qBinom (q.1 : ℝ) m 1 ≤ (m : ℝ) * (q.1 : ℝ) ^ (m - 1) := by
    rw [qBinom_one_right]; exact (Finset.sum_le_sum (g := fun _ ↦ (q.1 : ℝ) ^ (m - 1)) fun r hr ↦
      pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hr; omega)).trans_eq (by simp)
  refine (div_le_div_of_nonneg_right hqB_le (pow_nonneg (zero_le_one.trans hx1) m)).trans_eq ?_
  rw [show (q.1 : ℝ) ^ m = (q.1 : ℝ) ^ (m - 1) * (q.1 : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hm)]]
  field_simp [(zero_lt_one.trans_le hx1).ne']
private lemma tendsto_errTerm_two_row {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m) :
    Tendsto (fun q : PrimePow ↦ ((q.1).choose j : ℝ) *
      ((indepLineTuples (PrimePowField q) m j).card : ℝ) *
      (if j < m then (j : ℝ) * qBinom (q.1 : ℝ) m 1 * (q.1 : ℝ) ^ (m * (m - j - 1)) else 0) /
      qBinom (q.1 : ℝ) (2 * m) m) atTop (nhds 0) := by
  by_cases hjlt : j < m
  · simp only [hjlt, ↓reduceIte]
    have hrat0 : Tendsto (fun q : PrimePow ↦ (j : ℝ) * (qBinom (q.1 : ℝ) m 1 / (q.1 : ℝ) ^ m))
        atTop (nhds 0) := by simpa using (tendsto_qBinom_one_div_pow hm).const_mul (j : ℝ)
    have hprod := (tendsto_mainTerm_two_row hj).mul hrat0; rw [mul_zero] at hprod
    refine hprod.congr fun q ↦ ?_
    have hx0 : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_le_primePow q))
    have hqB_ne : qBinom (q.1 : ℝ) (2 * m) m ≠ 0 := (qBinom_pos hx0.le (by omega)).ne'
    rw [(congrArg (m * ·) (by omega : m - j = m - j - 1 + 1)).trans
      (by ring : m * (m - j - 1 + 1) = m * (m - j - 1) + m), pow_add]; field_simp [hx0.ne', hqB_ne]
  · simp [hjlt]
private lemma tendsto_powersetCard_sum_two_row {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m) :
    Tendsto (fun q : PrimePow ↦
      (∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (PrimePowField q)),
        (((t.inf (hasEigenvalueFinset (PrimePowField q) m)).card : ℕ) : ℝ)) /
      qBinom (q.1 : ℝ) (2 * m) m) atTop (nhds (1 / (j.factorial : ℝ))) := by
  have hmain := tendsto_mainTerm_two_row hj
  have hlow := hmain.sub (tendsto_errTerm_two_row hm hj); rw [sub_zero] at hlow
  have hqB_pos (q : PrimePow) : 0 < qBinom (q.1 : ℝ) (2 * m) m :=
    qBinom_pos (Nat.cast_nonneg _) (by omega)
  let U (q : PrimePow) : ℝ :=
    ((indepLineTuples (PrimePowField q) m j).card : ℝ) * (q.1 : ℝ) ^ (m * (m - j))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain ?_ ?_
  · filter_upwards with q
    let E : ℝ := ((indepLineTuples (PrimePowField q) m j).card : ℝ) *
      (if j < m then (j : ℝ) * qBinom (q.1 : ℝ) m 1 * (q.1 : ℝ) ^ (m * (m - j - 1)) else 0)
    have hterm : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (PrimePowField q)),
        U q - E ≤ (((t.inf (hasEigenvalueFinset (PrimePowField q) m)).card : ℕ) : ℝ) :=
      fun t ht ↦ by
      have hb := Nat.cast_le (α := ℝ).mpr ((card_inf_hasEigenvalueFinset_bounds
        (F := PrimePowField q) (m := m) (Finset.mem_powersetCard.mp ht).2).1)
      rw [card_primePowField, Nat.cast_add] at hb
      split_ifs at hb <;> push_cast [qBinom_natCast] at hb <;> dsimp only [U, E] <;>
        simp only [↓reduceIte, mul_zero, mul_assoc, *] <;> linarith
    have hsum_ge := (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      card_primePowField, nsmul_eq_mul] : ((q.1).choose j : ℝ) * (U q - E) =
        ∑ _ ∈ Finset.powersetCard j (Finset.univ : Finset (PrimePowField q)), (U q - E)).trans_le
      (Finset.sum_le_sum hterm)
    have hdiv := div_le_div_of_nonneg_right hsum_ge (hqB_pos q).le
    dsimp only [U] at hdiv; rw [mul_sub, sub_div, ← mul_assoc, ← mul_assoc] at hdiv; exact hdiv
  · filter_upwards with q
    have hterm : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (PrimePowField q)),
        (((t.inf (hasEigenvalueFinset (PrimePowField q) m)).card : ℕ) : ℝ) ≤ U q := fun t ht ↦ by
      have hb := Nat.cast_le (α := ℝ).mpr ((card_inf_hasEigenvalueFinset_bounds
        (F := PrimePowField q) (m := m) (Finset.mem_powersetCard.mp ht).2).2)
      rw [card_primePowField] at hb; simpa [U] using hb
    have hsum_le := (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, card_primePowField, nsmul_eq_mul])
    simpa [U, mul_assoc] using div_le_div_of_nonneg_right hsum_le (hqB_pos q).le
/-- For every `2 ≤ m`, as `q → +∞` along prime powers, the density
`ferrersRankDensityAt q (FerrersBoard.full 2 m) m 2` tends to the truncated reciprocal factorial
alternating sum `∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)`. -/
theorem tendsto_ferrersRankDensityAt_full_two_row {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q (FerrersBoard.full 2 m) m 2)
      Filter.atTop (nhds (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ))) := by
  have hsum := tendsto_sum_range_eq (fun j q ↦ (-1 : ℝ) ^ j *
    ((∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (PrimePowField q)),
      (((t.inf (hasEigenvalueFinset (PrimePowField q) m)).card : ℕ) : ℝ)) /
      qBinom (q.1 : ℝ) (2 * m) m)) (fun j ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ)) fun j hj ↦ by
    simpa [div_eq_mul_inv] using
      (tendsto_powersetCard_sum_two_row hm (Nat.lt_succ_iff.mp hj)).const_mul ((-1 : ℝ) ^ j)
  refine hsum.congr fun q ↦ ?_
  have hcount := congrArg (Int.cast (R := ℝ))
    (ferrersRankSpaceCount_full_two_row_sum_range (PrimePowField q) m)
  push_cast at hcount; rw [ferrersRankDensityAt_def, ferrersRankDensity_def, card_primePowField,
    FerrersBoard.card_cells_full, qBinom_natCast, hcount, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
/-- Truncated alternating factorial sum `∑ j ∈ Finset.range (m + 1), (-1) ^ j / j!`. -/
noncomputable def alternatingFactorialSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)
/-- Definitional unfolding of `alternatingFactorialSum`. -/
theorem alternatingFactorialSum_def (m : ℕ) : alternatingFactorialSum m =
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by rfl
private lemma alternatingFactorialSum_add_two (n : ℕ) :
    alternatingFactorialSum (n + 2) = alternatingFactorialSum n +
      (-1 : ℝ) ^ (n + 1) * (1 / ((n + 1).factorial : ℝ) - 1 / ((n + 2).factorial : ℝ)) := by
  rw [alternatingFactorialSum_def, Finset.sum_range_succ, Finset.sum_range_succ,
    ← alternatingFactorialSum_def, pow_succ (-1 : ℝ) (n + 1)]; ring
private lemma sub_inv_factorial_nonneg (n : ℕ) :
    (0 : ℝ) ≤ 1 / ((n + 1).factorial : ℝ) - 1 / ((n + 2).factorial : ℝ) :=
  sub_nonneg.mpr <| one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos _))
    (Nat.cast_le (α := ℝ).mpr (Nat.factorial_le (by omega)))
private lemma alternatingFactorialSum_even_le_half :
    ∀ k : ℕ, 1 ≤ k → alternatingFactorialSum (2 * k) ≤ 1 / 2
  | 0, hk => by omega
  | 1, _ => by norm_num [alternatingFactorialSum_def, Finset.sum_range_succ, Nat.factorial]
  | r + 2, _ => by
    have h2 := alternatingFactorialSum_add_two (2 * (r + 1))
    rw [Odd.neg_one_pow ⟨r + 1, by ring⟩] at h2
    linarith [alternatingFactorialSum_even_le_half (r + 1) (by omega),
      congrArg alternatingFactorialSum (show 2 * (r + 2) = 2 * (r + 1) + 2 by ring),
      sub_inv_factorial_nonneg (2 * (r + 1))]
private lemma one_third_le_alternatingFactorialSum_odd :
    ∀ k : ℕ, 1 ≤ k → 1 / 3 ≤ alternatingFactorialSum (2 * k + 1)
  | 0, hk => by omega
  | 1, _ => by norm_num [alternatingFactorialSum_def, Finset.sum_range_succ, Nat.factorial]
  | r + 2, _ => by
    have h2 := alternatingFactorialSum_add_two (2 * (r + 1) + 1)
    rw [Even.neg_one_pow ⟨r + 2, by ring⟩] at h2
    linarith [one_third_le_alternatingFactorialSum_odd (r + 1) (by omega),
      congrArg alternatingFactorialSum (show 2 * (r + 2) + 1 = (2 * (r + 1) + 1) + 2 by ring),
      sub_inv_factorial_nonneg (2 * (r + 1) + 1)]
private lemma alternatingFactorialSum_odd_eq (k : ℕ) : alternatingFactorialSum (2 * k + 1) =
    alternatingFactorialSum (2 * k) - 1 / ((2 * k + 1).factorial : ℝ) := by
  rw [alternatingFactorialSum_def, Finset.sum_range_succ, ← alternatingFactorialSum_def,
    Odd.neg_one_pow ⟨k, rfl⟩]; ring
/-- For every `2 ≤ m`, `1 / 3 ≤ alternatingFactorialSum m`. -/
theorem one_third_le_alternatingFactorialSum {m : ℕ} (hm : 2 ≤ m) :
    1 / 3 ≤ alternatingFactorialSum m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hpos : (0 : ℝ) ≤ 1 / ((2 * k + 1).factorial : ℝ) := by positivity
    linarith [one_third_le_alternatingFactorialSum_odd k (by omega),
      alternatingFactorialSum_odd_eq k]
  · exact one_third_le_alternatingFactorialSum_odd k (by omega)
/-- For every `2 ≤ m`, `alternatingFactorialSum m ≤ 1 / 2`. -/
theorem alternatingFactorialSum_le_one_half {m : ℕ} (hm : 2 ≤ m) :
    alternatingFactorialSum m ≤ 1 / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact alternatingFactorialSum_even_le_half k (by omega)
  · have hpos : (0 : ℝ) ≤ 1 / ((2 * k + 1).factorial : ℝ) := by positivity
    linarith [alternatingFactorialSum_even_le_half k (by omega), alternatingFactorialSum_odd_eq k]
/-- For every `2 ≤ m`, `0 < alternatingFactorialSum m`. -/
theorem alternatingFactorialSum_pos {m : ℕ} (hm : 2 ≤ m) : 0 < alternatingFactorialSum m :=
  lt_of_lt_of_le (by norm_num) (one_third_le_alternatingFactorialSum hm)
/-- For every `2 ≤ m`, `alternatingFactorialSum m < 1`. -/
theorem alternatingFactorialSum_lt_one {m : ℕ} (hm : 2 ≤ m) : alternatingFactorialSum m < 1 :=
  lt_of_le_of_lt (alternatingFactorialSum_le_one_half hm) (by norm_num)
/-- Optimal `m`-dimensional `[full 2 m, 2]`-spaces are neither sparse (`→ 0`) nor dense (`→ 1`)
along prime powers for any `2 ≤ m`. -/
theorem neither_sparse_nor_dense_full_two_row {m : ℕ} (hm : 2 ≤ m) :
    ¬ Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q (FerrersBoard.full 2 m) m 2)
        atTop (nhds 0) ∧
      ¬ Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q (FerrersBoard.full 2 m) m 2)
        atTop (nhds 1) := by
  have hlim : Tendsto (fun q : PrimePow ↦ ferrersRankDensityAt q (FerrersBoard.full 2 m) m 2)
      atTop (nhds (alternatingFactorialSum m)) := by
    rw [alternatingFactorialSum_def]; exact tendsto_ferrersRankDensityAt_full_two_row hm
  exact ⟨fun h0 ↦ (alternatingFactorialSum_pos hm).ne' (tendsto_nhds_unique hlim h0),
    fun h1 ↦ (alternatingFactorialSum_lt_one hm).ne (tendsto_nhds_unique hlim h1)⟩
end Papers.arxiv_2209_05114
