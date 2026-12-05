module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Majee, Amit Maji, "Wold-type
   decomposition for Un-twisted contractions", arXiv:2207.02115,
   https://arxiv.org/abs/2207.02115, DOI: https://doi.org/10.1016/j.jmaa.2023.127148. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.CanonicalDecomposition
public import Papers.arxiv_2207_02115.TwistedAlgebra
public import Papers.arxiv_2207_02115.TwistedPermanence

/-!
# Wold-Type Decomposition for $\mathcal{U}_n$-Twisted Contractions (`arXiv:2207.02115`, §4)

Formalization of the multivariable canonical / Wold-type decomposition for $\mathcal{U}_n$-twisted
contractions in Section 4 (lines 1126–1287) of Satyabrata Majee and Amit Maji, *Wold-type
decomposition for $\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), proved under
standard Lean axioms:

1. **Recursive multivariable Wold-type subspaces (`twistedWoldSubspace`)**: recursive formula on
   `A : Finset (Fin n)` by defect-kernel intersections when `Fin.last k ∉ A` and closed spans of
   defect ranges when `Fin.last k ∈ A`, closedness and Hilbert-space completeness,
   restricted-subtype kernel recurrence, and closed-form intersection identity
   `twistedWoldSubspace T A = (⨅ i ∈ Aᶜ, (T i).canonicalUnitarySubspace) ⊓
   (⨅ i ∈ A, (T i).canonicalCnuSubspace)` for any $\mathcal{U}_n$-twisted tuple `T`.
2. **Generalized canonical decomposition step**: orthogonal splitting of any closed `T_q`-reducing
   subspace into unitary and completely non-unitary parts, inductive step splitting
   `twistedWoldSubspace (T ∘ Fin.castSucc) B` into `B` and `insert (Fin.last k) B`, and `n = 1` /
   `n = 2` specializations.
3. **Multivariable Wold-type decomposition and uniqueness**: $2^n$ joint `T`-reducing orthogonal
   subspaces with `⨆ A, twistedWoldSubspace T A = ⊤` and `IsHilbertSum`, unitary restrictions on
   `i ∉ A`, completely non-unitary restrictions on `i ∈ A`, and uniqueness of the $2^n$-summand
   decomposition.

## Main declarations

* `Papers.«arxiv-2207.02115».twistedWoldSubspace`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_succ_not_mem`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_succ_not_mem_restrict`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_succ_mem`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_eq_inf_iInf`.
* `Papers.«arxiv-2207.02115».generalized_canonical_decomposition_step`,
  `Papers.«arxiv-2207.02115».generalized_canonical_decomposition_twistedWoldSubspace`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_fin_one_empty`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_fin_one_singleton`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_fin_two`.
* `Papers.«arxiv-2207.02115».twistedWoldSubspace_orthogonalFamily`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_iSup_eq_top`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_isHilbertSum`,
  `Papers.«arxiv-2207.02115».wold_type_multi_contractions`,
  `Papers.«arxiv-2207.02115».wold_type_multi_contractions_unique`.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 1126–1287):
* `\label{Generalized-canonical-decomposition}` (Remark 4.1, lines 1150–1160):
  `generalized_canonical_decomposition_step`,
  `generalized_canonical_decomposition_twistedWoldSubspace`,
  `twistedWoldSubspace_fin_one_empty`, `twistedWoldSubspace_fin_one_singleton`.
* `\label{subspace-equn 2}` and `\label{Main-Unitary-and-cnu-space}` (lines 1178–1187, 1223–1233):
  `twistedWoldSubspace`, `twistedWoldSubspace_succ_not_mem`,
  `twistedWoldSubspace_succ_not_mem_restrict`, `twistedWoldSubspace_succ_mem`,
  `twistedWoldSubspace_eq_inf_iInf`.
* `\label{thm-Multi-contraction}` (Theorem 4.2, lines 1168–1287):
  `twistedWoldSubspace_fin_two`, `twistedWoldSubspace_isReducing`,
  `twistedWoldSubspace_orthogonalFamily`, `twistedWoldSubspace_iSup_eq_top`,
  `twistedWoldSubspace_isHilbertSum`, `twistedWoldSubspace_mem_unitary_restrict`,
  `twistedWoldSubspace_isCompletelyNonUnitary_restrict`,
  `wold_type_multi_contractions`, `wold_type_multi_contractions_unique`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap OperatorDilation
open scoped InnerProduct InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma opNorm_restrict_le_of_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {M : Submodule ℂ H} (hM : ∀ x ∈ M, T x ∈ M) : ‖T.restrict hM‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ T.le_of_opNorm_le hT x.1

omit [CompleteSpace H] in
private lemma mapsTo_of_isReducing {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : M.IsReducing T.toLinearMap) : ∀ x ∈ M, T x ∈ M :=
  fun _ hx ↦ hM.mem_invtSubmodule hx

private lemma mapsTo_adjoint_of_isReducing {T : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hM : M.IsReducing T.toLinearMap) : ∀ x ∈ M, (T†) x ∈ M :=
  fun _ hx ↦ (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2 hx

omit [CompleteSpace H] in
private lemma isClosed_submodule_iInf {ι : Sort*} {M : ι → Submodule ℂ H}
    (hMc : ∀ i, IsClosed (M i : Set H)) :
    IsClosed ((⨅ i, M i : Submodule ℂ H) : Set H) := by
  have heq : ((⨅ i, M i : Submodule ℂ H) : Set H) = ⋂ i, (M i : Set H) := by ext x; simp
  rw [heq]; exact isClosed_iInter hMc

omit [CompleteSpace H] in
private lemma isClosed_submodule_biInf {ι : Type*} {p : ι → Prop} {M : ι → Submodule ℂ H}
    (hMc : ∀ i, IsClosed (M i : Set H)) :
    IsClosed ((⨅ (i : ι) (_ : p i), M i : Submodule ℂ H) : Set H) :=
  isClosed_submodule_iInf fun _ ↦ isClosed_submodule_iInf fun _ ↦ hMc _

private lemma isReducing_inf_of_closed {T : H →L[ℂ] H} {M N : Submodule ℂ H}
    (hMc : IsClosed (M : Set H)) (hNc : IsClosed (N : Set H))
    (hM : M.IsReducing T.toLinearMap) (hN : N.IsReducing T.toLinearMap) :
    (M ⊓ N).IsReducing T.toLinearMap := by
  have : CompleteSpace M := hMc.completeSpace_coe
  have : CompleteSpace N := hNc.completeSpace_coe
  have : CompleteSpace ↥(M ⊓ N) := (hMc.inter hNc).completeSpace_coe
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  exact ⟨fun x hx ↦ ⟨mapsTo_of_isReducing hM x hx.1, mapsTo_of_isReducing hN x hx.2⟩,
    fun x hx ↦ ⟨mapsTo_adjoint_of_isReducing hM x hx.1,
      mapsTo_adjoint_of_isReducing hN x hx.2⟩⟩

private lemma isReducing_iInf_of_closed {ι : Type*} {T : H →L[ℂ] H}
    {M : ι → Submodule ℂ H} (hMc : ∀ i, IsClosed (M i : Set H))
    (hM : ∀ i, (M i).IsReducing T.toLinearMap) :
    (⨅ i, M i).IsReducing T.toLinearMap := by
  have : CompleteSpace ↥(⨅ i, M i) := (isClosed_submodule_iInf hMc).completeSpace_coe
  have : ∀ i, CompleteSpace ↥(M i) := fun i ↦ (hMc i).completeSpace_coe
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨?_, ?_⟩ <;> rw [Module.End.mem_invtSubmodule] <;> intro x hx <;>
    rw [Submodule.mem_comap, Submodule.mem_iInf] <;> intro i
  · exact mapsTo_of_isReducing (hM i) x ((Submodule.mem_iInf M).mp hx i)
  · exact mapsTo_adjoint_of_isReducing (hM i) x ((Submodule.mem_iInf M).mp hx i)

private lemma isReducing_biInf_of_closed {ι : Type*} {p : ι → Prop} {T : H →L[ℂ] H}
    {M : ι → Submodule ℂ H} (hMc : ∀ i, IsClosed (M i : Set H))
    (hM : ∀ i, p i → (M i).IsReducing T.toLinearMap) :
    (⨅ (i : ι) (_ : p i), M i).IsReducing T.toLinearMap := by
  refine isReducing_iInf_of_closed (fun i ↦ isClosed_submodule_iInf fun _ ↦ hMc i) (fun i ↦ ?_)
  by_cases hi : p i
  · simpa [hi] using hM i hi
  · simp [hi, Submodule.isReducing_top]

private lemma mapsTo_canonicalUnitarySubspace_of_commute {A S : H →L[ℂ] H}
    (hc₁ : ∀ m : ℕ, Commute A (((S†) ^ m) ∘L (S ^ m)))
    (hc₂ : ∀ m : ℕ, Commute A ((S ^ m) ∘L ((S†) ^ m))) :
    ∀ x ∈ S.canonicalUnitarySubspace, A x ∈ S.canonicalUnitarySubspace := by
  intro x hx
  rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx ⊢
  intro m
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.mp (hx m)
  rw [LinearMap.mem_ker, coe_coe] at hx₁ hx₂
  have hd₁ : (1 - ((S†) ^ m) ∘L (S ^ m)) ∘L A = A ∘L (1 - ((S†) ^ m) ∘L (S ^ m)) :=
    (Commute.one_right A |>.sub_right (hc₁ m)).symm.eq
  have hd₂ : (1 - (S ^ m) ∘L ((S†) ^ m)) ∘L A = A ∘L (1 - (S ^ m) ∘L ((S†) ^ m)) :=
    (Commute.one_right A |>.sub_right (hc₂ m)).symm.eq
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩ <;> rw [LinearMap.mem_ker, coe_coe]
  · change ((1 - ((S†) ^ m) ∘L (S ^ m)) ∘L A) x = 0; rw [hd₁, comp_apply, hx₁, map_zero]
  · change ((1 - (S ^ m) ∘L ((S†) ^ m)) ∘L A) x = 0; rw [hd₂, comp_apply, hx₂, map_zero]

private lemma isReducing_canonicalUnitarySubspace_of_ne {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) :
    ((T i).canonicalUnitarySubspace).IsReducing (T j).toLinearMap := by
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  exact ⟨mapsTo_canonicalUnitarySubspace_of_commute
      (fun m ↦ hT.commute_adjoint_pow_comp_pow hij.symm m)
      (fun m ↦ hT.commute_pow_comp_adjoint_pow hij.symm m),
    mapsTo_canonicalUnitarySubspace_of_commute
      (fun m ↦ hT.adjoint_commute_adjoint_pow_comp_pow hij.symm m)
      (fun m ↦ hT.adjoint_commute_pow_comp_adjoint_pow hij.symm m)⟩

private lemma isReducing_canonicalCnuSubspace_of_ne {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) :
    ((T i).canonicalCnuSubspace).IsReducing (T j).toLinearMap := by
  rw [canonicalCnuSubspace_def, Submodule.isReducing_orthogonal_iff]
  exact isReducing_canonicalUnitarySubspace_of_ne hT hij

private lemma mem_unitary_restrict_of_le_canonicalUnitarySubspace {T : H →L[ℂ] H}
    {M : Submodule ℂ H} [CompleteSpace M] (hM_red : M.IsReducing T.toLinearMap)
    (hM_inv : ∀ x ∈ M, T x ∈ M) (hM_le : M ≤ T.canonicalUnitarySubspace) :
    T.restrict hM_inv ∈ unitary (M →L[ℂ] M) := by
  have hM_adj : ∀ x ∈ M, (T†) x ∈ M := mapsTo_adjoint_of_isReducing hM_red
  rw [Unitary.mem_iff, star_eq_adjoint, ContinuousLinearMap.adjoint_restrict hM_inv hM_adj]
  constructor <;> (ext x : 1; apply Subtype.ext)
  · have hx := hM_le x.2
    rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx
    have hx1 := (Submodule.mem_inf.mp (hx 1)).1
    rw [LinearMap.mem_ker, coe_coe, pow_one, pow_one, sub_apply, comp_apply] at hx1
    change (x : H) - (T†) (T (x : H)) = 0 at hx1
    simpa [coe_restrict_apply] using (sub_eq_zero.mp hx1).symm
  · have hx := hM_le x.2
    rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx
    have hx2 := (Submodule.mem_inf.mp (hx 1)).2
    rw [LinearMap.mem_ker, coe_coe, pow_one, pow_one, sub_apply, comp_apply] at hx2
    change (x : H) - T ((T†) (x : H)) = 0 at hx2
    simpa [coe_restrict_apply] using (sub_eq_zero.mp hx2).symm

private lemma isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) {M : Submodule ℂ H} [CompleteSpace M]
    (hM_red : M.IsReducing T.toLinearMap) (hM_inv : ∀ x ∈ M, T x ∈ M)
    (hM_le : M ≤ T.canonicalCnuSubspace) :
    (T.restrict hM_inv).IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
    (opNorm_restrict_le_of_le_one hT hM_inv)]
  have hmap := map_canonicalUnitarySubspace_restrict hM_red hM_inv
  have hbot : M ⊓ T.canonicalUnitarySubspace = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hx' : x ∈ (T.canonicalUnitarySubspace)ᗮ ⊓ T.canonicalUnitarySubspace :=
      ⟨by rw [← canonicalCnuSubspace_def]; exact hM_le hx.1, hx.2⟩
    rwa [inf_comm, Submodule.inf_orthogonal_eq_bot] at hx'
  rw [hbot] at hmap
  rw [eq_bot_iff]; intro z hz
  have hz' : M.subtype z ∈ (⊥ : Submodule ℂ H) := hmap ▸ ⟨z, hz, rfl⟩
  rw [Submodule.mem_bot] at hz' ⊢
  exact Submodule.injective_subtype M hz'

/-! ### 1. Recursive Multivariable Wold-Type Subspaces and Closed-Form Intersection -/

/-- Recursive multivariable Wold-type subspace $\mathcal{H}_A \subseteq H$ indexed by
`A : Finset (Fin n)` for an `n`-tuple of bounded operators `T : Fin n → H →L[ℂ] H`. At step
`k + 1`, with `M` denoting the predecessor subspace on `Fin k` and `L = T (Fin.last k)`, elements
outside `A` take the intersection of defect kernels of `L` on `M` (unitary part), while elements
inside `A` take the closed linear span of defect images of `M` under `L` (c.n.u. part). -/
noncomputable def twistedWoldSubspace {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (A : Finset (Fin n)) : Submodule ℂ H :=
  match n with
  | 0 => ⊤
  | k + 1 =>
    let M := twistedWoldSubspace (T ∘ Fin.castSucc)
      (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
    let L := T (Fin.last k)
    if Fin.last k ∈ A then
      (⨆ m : ℕ, M.map (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap ⊔
        M.map (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap).topologicalClosure
    else
      ⨅ m : ℕ,
        (M ⊓ LinearMap.ker (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap) ⊓
          (M ⊓ LinearMap.ker (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap)

/-- For `n = 0`, `twistedWoldSubspace T A` is the full Hilbert space `⊤`. -/
@[simp]
theorem twistedWoldSubspace_zero (T : Fin 0 → H →L[ℂ] H) (A : Finset (Fin 0)) :
    twistedWoldSubspace T A = ⊤ := by rfl

private lemma twistedWoldSubspace_succ {k : ℕ} (T : Fin (k + 1) → H →L[ℂ] H)
    (A : Finset (Fin (k + 1))) :
    twistedWoldSubspace T A =
      let M := twistedWoldSubspace (T ∘ Fin.castSucc)
        (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
      let L := T (Fin.last k)
      if Fin.last k ∈ A then
        (⨆ m : ℕ, M.map (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap ⊔
          M.map (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap).topologicalClosure
      else
        ⨅ m : ℕ,
          (M ⊓ LinearMap.ker (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap) ⊓
            (M ⊓ LinearMap.ker (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap) := rfl

/-- Step recurrence when `Fin.last k ∈ A` (closed span of defect images on the predecessor
subspace). -/
theorem twistedWoldSubspace_succ_mem {k : ℕ} (T : Fin (k + 1) → H →L[ℂ] H)
    {A : Finset (Fin (k + 1))} (hA : Fin.last k ∈ A) :
    twistedWoldSubspace T A =
      let M := twistedWoldSubspace (T ∘ Fin.castSucc)
        (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
      let L := T (Fin.last k)
      (⨆ m : ℕ, M.map (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap ⊔
        M.map (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap).topologicalClosure := by
  rw [twistedWoldSubspace_succ]; dsimp only; split_ifs; rfl

/-- Step recurrence when `Fin.last k ∉ A` (intersection of defect kernels on the predecessor
subspace). -/
theorem twistedWoldSubspace_succ_not_mem {k : ℕ} (T : Fin (k + 1) → H →L[ℂ] H)
    {A : Finset (Fin (k + 1))} (hA : Fin.last k ∉ A) :
    twistedWoldSubspace T A =
      let M := twistedWoldSubspace (T ∘ Fin.castSucc)
        (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
      let L := T (Fin.last k)
      ⨅ m : ℕ,
        (M ⊓ LinearMap.ker (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap) ⊓
          (M ⊓ LinearMap.ker (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap) := by
  rw [twistedWoldSubspace_succ]; dsimp only; split_ifs; rfl

/-- Restricted-subtype kernel form of the recurrence when `Fin.last k ∉ A`, expressing each
summand via `LinearMap.ker ((... ∘L M.subtypeL).toLinearMap)` pushed forward along `M.subtype`. -/
theorem twistedWoldSubspace_succ_not_mem_restrict {k : ℕ} (T : Fin (k + 1) → H →L[ℂ] H)
    {A : Finset (Fin (k + 1))} (hA : Fin.last k ∉ A) :
    let M := twistedWoldSubspace (T ∘ Fin.castSucc)
      (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
    let L := T (Fin.last k)
    twistedWoldSubspace T A =
      ⨅ m : ℕ,
        (LinearMap.ker (((1 - ((L†) ^ m) ∘L (L ^ m)) ∘L M.subtypeL).toLinearMap)).map M.subtype ⊓
          (LinearMap.ker (((1 - (L ^ m) ∘L ((L†) ^ m)) ∘L M.subtypeL).toLinearMap)).map
            M.subtype := by
  intro M L
  rw [twistedWoldSubspace_succ_not_mem T hA]
  refine iInf_congr fun m ↦ ?_
  have hker : ∀ D : H →L[ℂ] H, M ⊓ LinearMap.ker D.toLinearMap =
      (LinearMap.ker ((D ∘L M.subtypeL).toLinearMap)).map M.subtype := fun D ↦ by
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_ker, coe_coe, Submodule.mem_map,
      comp_apply, Submodule.subtypeL_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨hyM, hy⟩ ↦ ⟨⟨y, hyM⟩, hy, rfl⟩,
      by rintro ⟨⟨x, hxM⟩, hx, rfl⟩; exact ⟨hxM, hx⟩⟩
  rw [← hker, ← hker]

/-- Every `twistedWoldSubspace T A` is a closed subspace of `H`. -/
theorem twistedWoldSubspace_isClosed {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (A : Finset (Fin n)) : IsClosed (twistedWoldSubspace T A : Set H) := by
  induction n with
  | zero => rw [twistedWoldSubspace_zero]; exact isClosed_univ
  | succ k ih =>
    rw [twistedWoldSubspace_succ]; dsimp only; split_ifs
    · exact Submodule.isClosed_topologicalClosure _
    · refine isClosed_submodule_iInf fun m ↦ ?_
      have hM : IsClosed ((twistedWoldSubspace (T ∘ Fin.castSucc)
          (A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)) : Set H) := ih _ _
      exact (hM.inter (1 - (((T (Fin.last k))†) ^ m) ∘L (T (Fin.last k) ^ m)).isClosed_ker).inter
        (hM.inter (1 - (T (Fin.last k) ^ m) ∘L (((T (Fin.last k))†) ^ m)).isClosed_ker)

/-- Every `twistedWoldSubspace T A` is complete as a Hilbert subspace of `H`. -/
instance twistedWoldSubspace_instCompleteSpace {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (A : Finset (Fin n)) : CompleteSpace ↥(twistedWoldSubspace T A) :=
  (twistedWoldSubspace_isClosed T A).completeSpace_coe

private lemma iInf_inf_ker_defect_eq {M : Submodule ℂ H} (L : H →L[ℂ] H) :
    (⨅ m : ℕ,
      (M ⊓ LinearMap.ker (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap) ⊓
        (M ⊓ LinearMap.ker (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap)) =
      M ⊓ L.canonicalUnitarySubspace := by
  rw [canonicalUnitarySubspace_def]; ext x
  simp only [Submodule.mem_iInf, Submodule.mem_inf]
  exact ⟨fun hx ↦ ⟨(hx 0).1.1, fun m ↦ ⟨(hx m).1.2, (hx m).2.2⟩⟩,
    fun ⟨hxM, hx⟩ m ↦ ⟨⟨hxM, (hx m).1⟩, ⟨hxM, (hx m).2⟩⟩⟩

/-- Closed-form intersection formula for `twistedWoldSubspace T A` of any $\mathcal{U}_n$-twisted
tuple `T`: `twistedWoldSubspace T A` is the intersection of `(T i).canonicalUnitarySubspace` over
`i ∈ Aᶜ` and `(T i).canonicalCnuSubspace` over `i ∈ A`. -/
theorem twistedWoldSubspace_eq_inf_iInf {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) (A : Finset (Fin n)) :
    twistedWoldSubspace T A =
      (⨅ i ∈ Aᶜ, (T i).canonicalUnitarySubspace) ⊓
        (⨅ i ∈ A, (T i).canonicalCnuSubspace) := by
  induction n with
  | zero => rw [twistedWoldSubspace_zero, eq_comm, eq_top_iff]; intro x _; simp
  | succ k ih =>
    set T' : Fin k → H →L[ℂ] H := T ∘ Fin.castSucc
    set A' : Finset (Fin k) := A.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
    set M : Submodule ℂ H := twistedWoldSubspace T' A'
    set L : H →L[ℂ] H := T (Fin.last k)
    have hM_eq : M = (⨅ i ∈ A'ᶜ, (T' i).canonicalUnitarySubspace) ⊓
        (⨅ i ∈ A', (T' i).canonicalCnuSubspace) := ih (hT.reindex (Fin.castSucc_injective k)) A'
    have hM_red : M.IsReducing L.toLinearMap := by
      rw [hM_eq]
      refine isReducing_inf_of_closed
        (isClosed_submodule_biInf fun i ↦ isClosed_canonicalUnitarySubspace (T' i))
        (isClosed_submodule_biInf fun i ↦ isClosed_canonicalCnuSubspace (T' i))
        (isReducing_biInf_of_closed (fun i ↦ isClosed_canonicalUnitarySubspace (T' i))
          fun i _ ↦ isReducing_canonicalUnitarySubspace_of_ne hT (Fin.castSucc_ne_last i))
        (isReducing_biInf_of_closed (fun i ↦ isClosed_canonicalCnuSubspace (T' i))
          fun i _ ↦ isReducing_canonicalCnuSubspace_of_ne hT (Fin.castSucc_ne_last i))
    have hmem_A' : ∀ i : Fin k, i ∈ A' ↔ Fin.castSucc i ∈ A := fun i ↦ by simp [A']
    by_cases hlast : Fin.last k ∈ A
    · rw [twistedWoldSubspace_succ_mem T hlast]
      change (⨆ m : ℕ, M.map (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap ⊔
          M.map (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap).topologicalClosure = _
      have hM_inv : ∀ x ∈ M, L x ∈ M := mapsTo_of_isReducing hM_red
      rw [← map_canonicalCnuSubspace_restrict_eq_topologicalClosure hM_red hM_inv,
        map_canonicalCnuSubspace_restrict hM_red hM_inv, hM_eq]
      ext x; simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_compl, hmem_A']
      exact ⟨fun ⟨⟨hu, hc⟩, hL⟩ ↦
          ⟨fun j hj ↦ Fin.lastCases (fun h ↦ absurd hlast h) (fun i hi ↦ hu i hi) j hj,
           fun j hj ↦ Fin.lastCases (fun _ ↦ hL) (fun i hi ↦ hc i hi) j hj⟩,
        fun ⟨hu, hc⟩ ↦ ⟨⟨fun i hi ↦ hu (Fin.castSucc i) hi, fun i hi ↦ hc (Fin.castSucc i) hi⟩,
          hc (Fin.last k) hlast⟩⟩
    · rw [twistedWoldSubspace_succ_not_mem T hlast]
      change (⨅ m : ℕ, (M ⊓ LinearMap.ker (1 - ((L†) ^ m) ∘L (L ^ m)).toLinearMap) ⊓
          (M ⊓ LinearMap.ker (1 - (L ^ m) ∘L ((L†) ^ m)).toLinearMap)) = _
      rw [iInf_inf_ker_defect_eq L, hM_eq]
      ext x; simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_compl, hmem_A']
      exact ⟨fun ⟨⟨hu, hc⟩, hL⟩ ↦
          ⟨fun j hj ↦ Fin.lastCases (fun _ ↦ hL) (fun i hi ↦ hu i hi) j hj,
           fun j hj ↦ Fin.lastCases (fun h ↦ absurd h hlast) (fun i hi ↦ hc i hi) j hj⟩,
        fun ⟨hu, hc⟩ ↦ ⟨⟨fun i hi ↦ hu (Fin.castSucc i) hi, fun i hi ↦ hc (Fin.castSucc i) hi⟩,
          hu (Fin.last k) hlast⟩⟩

private lemma isReducing_twistedWoldSubspace_castSucc_last {k : ℕ}
    {T : Fin (k + 1) → H →L[ℂ] H} (hT : IsTwistedTuple T) (B : Finset (Fin k)) :
    (twistedWoldSubspace (T ∘ Fin.castSucc) B).IsReducing (T (Fin.last k)).toLinearMap := by
  rw [twistedWoldSubspace_eq_inf_iInf (hT.reindex (Fin.castSucc_injective k)) B]
  exact isReducing_inf_of_closed
    (isClosed_submodule_biInf fun i ↦ isClosed_canonicalUnitarySubspace _)
    (isClosed_submodule_biInf fun i ↦ isClosed_canonicalCnuSubspace _)
    (isReducing_biInf_of_closed (fun i ↦ isClosed_canonicalUnitarySubspace _)
      fun i _ ↦ isReducing_canonicalUnitarySubspace_of_ne hT (Fin.castSucc_ne_last i))
    (isReducing_biInf_of_closed (fun i ↦ isClosed_canonicalCnuSubspace _)
      fun i _ ↦ isReducing_canonicalCnuSubspace_of_ne hT (Fin.castSucc_ne_last i))

private lemma twistedWoldSubspace_map_castSucc_eq {k : ℕ}
    {T : Fin (k + 1) → H →L[ℂ] H} (B : Finset (Fin k)) :
    twistedWoldSubspace T (B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) =
      twistedWoldSubspace (T ∘ Fin.castSucc) B ⊓ (T (Fin.last k)).canonicalUnitarySubspace := by
  have hnot : Fin.last k ∉ B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
    simp [Fin.castSucc_ne_last]
  have hpre : (B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩).preimage Fin.castSucc
      (Fin.castSucc_injective k).injOn = B := by ext i; simp
  rw [twistedWoldSubspace_succ_not_mem T hnot]; dsimp only; rw [hpre, iInf_inf_ker_defect_eq]

private lemma twistedWoldSubspace_insert_last_map_castSucc_eq {k : ℕ}
    {T : Fin (k + 1) → H →L[ℂ] H} (hT : IsTwistedTuple T) (B : Finset (Fin k)) :
    twistedWoldSubspace T
        (insert (Fin.last k) (B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)) =
      twistedWoldSubspace (T ∘ Fin.castSucc) B ⊓ (T (Fin.last k)).canonicalCnuSubspace := by
  have hpre : (insert (Fin.last k) (B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)).preimage
      Fin.castSucc (Fin.castSucc_injective k).injOn = B := by
    ext i; simp [Fin.castSucc_ne_last]
  have hM_red := isReducing_twistedWoldSubspace_castSucc_last hT B
  have hM_inv := mapsTo_of_isReducing hM_red
  rw [twistedWoldSubspace_succ_mem T (Finset.mem_insert_self _ _)]; dsimp only
  rw [hpre, ← map_canonicalCnuSubspace_restrict_eq_topologicalClosure hM_red hM_inv,
    map_canonicalCnuSubspace_restrict hM_red hM_inv]

/-- For `A = ∅`, `twistedWoldSubspace T ∅` is the joint unitary subspace
`⨅ i, (T i).canonicalUnitarySubspace`. -/
theorem twistedWoldSubspace_empty {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTuple T) :
    twistedWoldSubspace T ∅ = ⨅ i : Fin n, (T i).canonicalUnitarySubspace := by
  rw [twistedWoldSubspace_eq_inf_iInf hT]; ext x; simp

/-- For `A = Finset.univ`, `twistedWoldSubspace T Finset.univ` is the joint c.n.u. subspace
`⨅ i, (T i).canonicalCnuSubspace`. -/
theorem twistedWoldSubspace_univ {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTuple T) :
    twistedWoldSubspace T Finset.univ = ⨅ i : Fin n, (T i).canonicalCnuSubspace := by
  rw [twistedWoldSubspace_eq_inf_iInf hT]; ext x; simp

/-! ### 2. Generalized Canonical Decomposition Step and Low-Dimensional Specializations -/

/-- Orthogonal canonical splitting of any closed `Tq`-reducing subspace `M` for a contraction
`Tq` (`‖Tq‖ ≤ 1`) into its unitary part `M ⊓ Tq.canonicalUnitarySubspace` and its completely
non-unitary part `M ⊓ Tq.canonicalCnuSubspace`. -/
theorem generalized_canonical_decomposition_step {Tq : H →L[ℂ] H} (hTq : ‖Tq‖ ≤ 1)
    {M : Submodule ℂ H} (hMc : IsClosed (M : Set H)) (hM_red : M.IsReducing Tq.toLinearMap) :
    let U := M ⊓ Tq.canonicalUnitarySubspace
    let C := M ⊓ Tq.canonicalCnuSubspace
    let _ : CompleteSpace U :=
      (hMc.inter (isClosed_canonicalUnitarySubspace Tq)).completeSpace_coe
    let _ : CompleteSpace C :=
      (hMc.inter (isClosed_canonicalCnuSubspace Tq)).completeSpace_coe
    U.IsOrtho C ∧ U ⊔ C = M ∧ U.IsReducing Tq.toLinearMap ∧ C.IsReducing Tq.toLinearMap ∧
      (∃ (hu : ∀ x ∈ U, Tq x ∈ U), Tq.restrict hu ∈ unitary (U →L[ℂ] U)) ∧
      (∃ (hc : ∀ x ∈ C, Tq x ∈ C), (Tq.restrict hc).IsCompletelyNonUnitary) := by
  set U := M ⊓ Tq.canonicalUnitarySubspace
  set C := M ⊓ Tq.canonicalCnuSubspace
  have : CompleteSpace M := hMc.completeSpace_coe
  have : CompleteSpace U := (hMc.inter (isClosed_canonicalUnitarySubspace Tq)).completeSpace_coe
  have : CompleteSpace C := (hMc.inter (isClosed_canonicalCnuSubspace Tq)).completeSpace_coe
  have hM_inv : ∀ x ∈ M, Tq x ∈ M := mapsTo_of_isReducing hM_red
  have hortho : U.IsOrtho C := fun u hu c hc ↦ by
    have hc' : c ∈ (Tq.canonicalUnitarySubspace)ᗮ := by
      rw [← canonicalCnuSubspace_def]; exact hc.2
    rw [← inner_conj_symm, hc' u hu.2, map_zero]
  have hsup : U ⊔ C = M := by
    have htop := congrArg (Submodule.map M.subtype)
      (canonicalUnitarySubspace_sup_canonicalCnuSubspace (Tq.restrict hM_inv))
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      map_canonicalUnitarySubspace_restrict hM_red hM_inv,
      map_canonicalCnuSubspace_restrict hM_red hM_inv] at htop
    exact htop
  have hU_red := isReducing_inf_of_closed hMc (isClosed_canonicalUnitarySubspace Tq) hM_red
    (canonicalUnitarySubspace_isReducing hTq)
  have hC_red := isReducing_inf_of_closed hMc (isClosed_canonicalCnuSubspace Tq) hM_red
    (canonicalCnuSubspace_isReducing hTq)
  exact ⟨hortho, hsup, hU_red, hC_red,
    ⟨mapsTo_of_isReducing hU_red,
      mem_unitary_restrict_of_le_canonicalUnitarySubspace hU_red _ inf_le_right⟩,
    ⟨mapsTo_of_isReducing hC_red,
      isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace hTq hC_red _ inf_le_right⟩⟩

/-- For a single operator `T : Fin 1 → H →L[ℂ] H`, `twistedWoldSubspace T ∅` equals
`(T 0).canonicalUnitarySubspace`. -/
@[simp]
theorem twistedWoldSubspace_fin_one_empty (T : Fin 1 → H →L[ℂ] H) :
    twistedWoldSubspace T ∅ = (T 0).canonicalUnitarySubspace := by
  rw [twistedWoldSubspace_empty (isTwistedTuple_fin_one T)]; ext x; simp

/-- For a single operator `T : Fin 1 → H →L[ℂ] H`, `twistedWoldSubspace T {0}` equals
`(T 0).canonicalCnuSubspace`. -/
@[simp]
theorem twistedWoldSubspace_fin_one_singleton (T : Fin 1 → H →L[ℂ] H) :
    twistedWoldSubspace T {0} = (T 0).canonicalCnuSubspace := by
  have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
  rw [huniv, twistedWoldSubspace_univ (isTwistedTuple_fin_one T)]; ext x; simp

/-- Base-case specialization (`n = 2`) of the four subspaces `twistedWoldSubspace T A` for a
doubly twisted tuple `(T 0, T 1)`. -/
theorem twistedWoldSubspace_fin_two {T : Fin 2 → H →L[ℂ] H} (hT : IsTwistedTuple T) :
    twistedWoldSubspace T ∅ =
        (T 0).canonicalUnitarySubspace ⊓ (T 1).canonicalUnitarySubspace ∧
      twistedWoldSubspace T {0} =
        (T 0).canonicalCnuSubspace ⊓ (T 1).canonicalUnitarySubspace ∧
      twistedWoldSubspace T {1} =
        (T 0).canonicalUnitarySubspace ⊓ (T 1).canonicalCnuSubspace ∧
      twistedWoldSubspace T Finset.univ =
        (T 0).canonicalCnuSubspace ⊓ (T 1).canonicalCnuSubspace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twistedWoldSubspace_empty hT]; ext x; simp [Fin.forall_fin_two]
  · rw [twistedWoldSubspace_eq_inf_iInf hT]; ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_compl, Finset.mem_singleton,
      Fin.forall_fin_two]; tauto
  · rw [twistedWoldSubspace_eq_inf_iInf hT]; ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_compl, Finset.mem_singleton,
      Fin.forall_fin_two]; tauto
  · rw [twistedWoldSubspace_univ hT]; ext x; simp [Fin.forall_fin_two]

/-- Inductive canonical splitting of a predecessor subspace
`twistedWoldSubspace (T ∘ Fin.castSucc) B` along `T (Fin.last k)` into `twistedWoldSubspace T B̃`
and `twistedWoldSubspace T (insert (Fin.last k) B̃)`, where `B̃` embeds `B ⊆ Fin k` into
`Fin (k + 1)`. -/
theorem generalized_canonical_decomposition_twistedWoldSubspace {k : ℕ}
    {T : Fin (k + 1) → H →L[ℂ] H} (hT : IsTwistedContraction T) (B : Finset (Fin k)) :
    let B_tilde : Finset (Fin (k + 1)) := B.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    let M := twistedWoldSubspace (T ∘ Fin.castSucc) B
    let U := twistedWoldSubspace T B_tilde
    let C := twistedWoldSubspace T (insert (Fin.last k) B_tilde)
    U.IsOrtho C ∧ U ⊔ C = M ∧
      (∃ (hu : ∀ x ∈ U, T (Fin.last k) x ∈ U),
        (T (Fin.last k)).restrict hu ∈ unitary (U →L[ℂ] U)) ∧
      (∃ (hc : ∀ x ∈ C, T (Fin.last k) x ∈ C),
        ((T (Fin.last k)).restrict hc).IsCompletelyNonUnitary) := by
  dsimp only
  have hU_eq := twistedWoldSubspace_map_castSucc_eq (T := T) B
  have hC_eq := twistedWoldSubspace_insert_last_map_castSucc_eq hT.2 B
  obtain ⟨hortho, hsup, hU_red, hC_red, _, _⟩ :=
    generalized_canonical_decomposition_step (hT.1 (Fin.last k))
      (twistedWoldSubspace_isClosed (T ∘ Fin.castSucc) B)
      (isReducing_twistedWoldSubspace_castSucc_last hT.2 B)
  rw [← hU_eq] at hortho hsup hU_red
  rw [← hC_eq] at hortho hsup hC_red
  exact ⟨hortho, hsup,
    ⟨mapsTo_of_isReducing hU_red,
      mem_unitary_restrict_of_le_canonicalUnitarySubspace hU_red _
        (hU_eq.trans_le inf_le_right)⟩,
    ⟨mapsTo_of_isReducing hC_red,
      isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace (hT.1 (Fin.last k)) hC_red _
        (hC_eq.trans_le inf_le_right)⟩⟩

/-! ### 3. Multivariable Wold-Type Decomposition and Uniqueness for Twisted Contractions -/

/-- The $2^n$ subspaces `twistedWoldSubspace T A` (`A : Finset (Fin n)`) of any
$\mathcal{U}_n$-twisted tuple `T` are pairwise orthogonal. -/
theorem twistedWoldSubspace_orthogonalFamily {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) :
    OrthogonalFamily ℂ (fun A : Finset (Fin n) ↦ ↥(twistedWoldSubspace T A))
      (fun A ↦ (twistedWoldSubspace T A).subtypeₗᵢ) := by
  intro A B hAB x y
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬ (i ∈ A ↔ i ∈ B) := by
    by_contra h
    exact hAB (Finset.ext fun i ↦ Decidable.not_not.mp fun hi ↦ h ⟨i, hi⟩)
  have hx : (x : H) ∈ (⨅ j ∈ Aᶜ, (T j).canonicalUnitarySubspace) ⊓
      (⨅ j ∈ A, (T j).canonicalCnuSubspace) :=
    twistedWoldSubspace_eq_inf_iInf hT A ▸ x.2
  have hy : (y : H) ∈ (⨅ j ∈ Bᶜ, (T j).canonicalUnitarySubspace) ⊓
      (⨅ j ∈ B, (T j).canonicalCnuSubspace) :=
    twistedWoldSubspace_eq_inf_iInf hT B ▸ y.2
  change ⟪(x : H), (y : H)⟫_ℂ = 0
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := fun hB ↦ hi ⟨fun _ ↦ hB, fun _ ↦ hiA⟩
    have hxc : (x : H) ∈ ((T i).canonicalUnitarySubspace)ᗮ := by
      rw [← canonicalCnuSubspace_def]
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 i) hiA
    have hyu : (y : H) ∈ (T i).canonicalUnitarySubspace :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.1 i) (Finset.mem_compl.mpr hiB)
    rw [← inner_conj_symm, hxc y.1 hyu, map_zero]
  · have hiB : i ∈ B := by
      by_contra hB; exact hi ⟨fun hA ↦ absurd hA hiA, fun hB' ↦ absurd hB' hB⟩
    have hxu : (x : H) ∈ (T i).canonicalUnitarySubspace :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.1 i) (Finset.mem_compl.mpr hiA)
    have hyc : (y : H) ∈ ((T i).canonicalUnitarySubspace)ᗮ := by
      rw [← canonicalCnuSubspace_def]
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 i) hiB
    exact hyc x.1 hxu

/-- Algebraic direct-sum completeness `⨆ A : Finset (Fin n), twistedWoldSubspace T A = ⊤` for any
$\mathcal{U}_n$-twisted tuple `T`. -/
theorem twistedWoldSubspace_iSup_eq_top {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) :
    ⨆ A : Finset (Fin n), twistedWoldSubspace T A = ⊤ := by
  induction n with
  | zero =>
    rw [eq_top_iff]
    exact le_trans (by rw [twistedWoldSubspace_zero])
      (le_iSup (fun A : Finset (Fin 0) ↦ twistedWoldSubspace T A) ∅)
  | succ k ih =>
    rw [eq_top_iff, ← ih (hT.reindex (Fin.castSucc_injective k))]
    refine iSup_le fun B ↦ ?_
    have hM_red := isReducing_twistedWoldSubspace_castSucc_last hT B
    have hM_inv := mapsTo_of_isReducing hM_red
    have htop := congrArg (Submodule.map (twistedWoldSubspace (T ∘ Fin.castSucc) B).subtype)
      (canonicalUnitarySubspace_sup_canonicalCnuSubspace ((T (Fin.last k)).restrict hM_inv))
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      map_canonicalUnitarySubspace_restrict hM_red hM_inv,
      map_canonicalCnuSubspace_restrict hM_red hM_inv,
      ← twistedWoldSubspace_map_castSucc_eq (T := T) B,
      ← twistedWoldSubspace_insert_last_map_castSucc_eq hT B] at htop
    rw [← htop]
    exact sup_le (le_iSup (fun A ↦ twistedWoldSubspace T A) _)
      (le_iSup (fun A ↦ twistedWoldSubspace T A) _)

/-- Orthogonal Hilbert-sum decomposition `H = ⨁_{A ⊆ Fin n} twistedWoldSubspace T A` for any
$\mathcal{U}_n$-twisted tuple `T`. -/
theorem twistedWoldSubspace_isHilbertSum {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) :
    IsHilbertSum ℂ (fun A : Finset (Fin n) ↦ ↥(twistedWoldSubspace T A))
      (fun A ↦ (twistedWoldSubspace T A).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal (twistedWoldSubspace T) (twistedWoldSubspace_orthogonalFamily hT)
    (by rw [twistedWoldSubspace_iSup_eq_top hT]; exact Submodule.le_topologicalClosure ⊤)

/-- Joint reduction: for any $\mathcal{U}_n$-twisted contraction `T`, every
`twistedWoldSubspace T A` reduces every operator `T i`. -/
theorem twistedWoldSubspace_isReducing {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (A : Finset (Fin n)) (i : Fin n) :
    (twistedWoldSubspace T A).IsReducing (T i).toLinearMap := by
  rw [twistedWoldSubspace_eq_inf_iInf hT.2]
  refine isReducing_inf_of_closed
    (isClosed_submodule_biInf fun j ↦ isClosed_canonicalUnitarySubspace (T j))
    (isClosed_submodule_biInf fun j ↦ isClosed_canonicalCnuSubspace (T j))
    (isReducing_biInf_of_closed (fun j ↦ isClosed_canonicalUnitarySubspace (T j)) fun j _ ↦ ?_)
    (isReducing_biInf_of_closed (fun j ↦ isClosed_canonicalCnuSubspace (T j)) fun j _ ↦ ?_)
  · by_cases hji : j = i
    · subst hji; exact canonicalUnitarySubspace_isReducing (hT.1 j)
    · exact isReducing_canonicalUnitarySubspace_of_ne hT.2 hji
  · by_cases hji : j = i
    · subst hji; exact canonicalCnuSubspace_isReducing (hT.1 j)
    · exact isReducing_canonicalCnuSubspace_of_ne hT.2 hji

/-- Forward invariance of `twistedWoldSubspace T A` under `T i` for a $\mathcal{U}_n$-twisted
contraction `T`. -/
theorem twistedWoldSubspace_mapsTo {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (A : Finset (Fin n)) (i : Fin n) :
    ∀ x ∈ twistedWoldSubspace T A, T i x ∈ twistedWoldSubspace T A :=
  mapsTo_of_isReducing (twistedWoldSubspace_isReducing hT A i)

/-- Adjoint invariance of `twistedWoldSubspace T A` under `(T i)†` for a $\mathcal{U}_n$-twisted
contraction `T`. -/
theorem twistedWoldSubspace_mapsTo_adjoint {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (A : Finset (Fin n)) (i : Fin n) :
    ∀ x ∈ twistedWoldSubspace T A, ((T i)†) x ∈ twistedWoldSubspace T A :=
  mapsTo_adjoint_of_isReducing (twistedWoldSubspace_isReducing hT A i)

/-- For a $\mathcal{U}_n$-twisted contraction `T` and `i ∉ A`, the restriction of `T i` to
`twistedWoldSubspace T A` is unitary. -/
theorem twistedWoldSubspace_mem_unitary_restrict {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    (T i).restrict (twistedWoldSubspace_mapsTo hT A i) ∈
      unitary (↥(twistedWoldSubspace T A) →L[ℂ] ↥(twistedWoldSubspace T A)) := by
  refine mem_unitary_restrict_of_le_canonicalUnitarySubspace
    (twistedWoldSubspace_isReducing hT A i) (twistedWoldSubspace_mapsTo hT A i) ?_
  rw [twistedWoldSubspace_eq_inf_iInf hT.2]
  exact inf_le_left.trans (biInf_le _ (Finset.mem_compl.mpr hi))

/-- For a $\mathcal{U}_n$-twisted contraction `T` and `i ∈ A`, the restriction of `T i` to
`twistedWoldSubspace T A` is completely non-unitary. -/
theorem twistedWoldSubspace_isCompletelyNonUnitary_restrict {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (A : Finset (Fin n)) {i : Fin n} (hi : i ∈ A) :
    ((T i).restrict (twistedWoldSubspace_mapsTo hT A i)).IsCompletelyNonUnitary := by
  refine isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace (hT.1 i)
    (twistedWoldSubspace_isReducing hT A i) (twistedWoldSubspace_mapsTo hT A i) ?_
  rw [twistedWoldSubspace_eq_inf_iInf hT.2]
  exact inf_le_right.trans (biInf_le _ hi)

/-- **Wold-type decomposition for $\mathcal{U}_n$-twisted contractions.**
For any `n`-tuple `T` of $\mathcal{U}_n$-twisted contractions on a complex Hilbert space `H`, the
family `twistedWoldSubspace T : Finset (Fin n) → Submodule ℂ H` of cardinality `2 ^ n` consists of
joint `T`-reducing closed subspaces forming an internal orthogonal Hilbert sum of `H` (and
algebraic direct sum `⨆ A, twistedWoldSubspace T A = ⊤`) such that the restriction of `T i` to
`twistedWoldSubspace T A` is unitary whenever `i ∉ A` and completely non-unitary whenever
`i ∈ A`. -/
theorem wold_type_multi_contractions {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) :
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
      (∀ (A : Finset (Fin n)) (i : Fin n),
        (twistedWoldSubspace T A).IsReducing (T i).toLinearMap) ∧
      IsHilbertSum ℂ (fun A : Finset (Fin n) ↦ ↥(twistedWoldSubspace T A))
        (fun A ↦ (twistedWoldSubspace T A).subtypeₗᵢ) ∧
      ⨆ A : Finset (Fin n), twistedWoldSubspace T A = ⊤ ∧
      (∀ (A : Finset (Fin n)) (i : Fin n), i ∉ A →
        (T i).restrict (twistedWoldSubspace_mapsTo hT A i) ∈
          unitary (↥(twistedWoldSubspace T A) →L[ℂ] ↥(twistedWoldSubspace T A))) ∧
      (∀ (A : Finset (Fin n)) (i : Fin n), i ∈ A →
        ((T i).restrict (twistedWoldSubspace_mapsTo hT A i)).IsCompletelyNonUnitary) :=
  ⟨by simp,
    twistedWoldSubspace_isReducing hT,
    twistedWoldSubspace_isHilbertSum hT.2,
    twistedWoldSubspace_iSup_eq_top hT.2,
    fun A _ hi ↦ twistedWoldSubspace_mem_unitary_restrict hT A hi,
    fun A _ hi ↦ twistedWoldSubspace_isCompletelyNonUnitary_restrict hT A hi⟩

/-- Uniqueness of the multivariable Wold-type decomposition for $\mathcal{U}_n$-twisted
contractions from dense linear span: any family `M : Finset (Fin n) → Submodule ℂ H` of closed
joint `T`-reducing subspaces with `(⨆ A, M A).topologicalClosure = ⊤` on which `(T i)|_{M A}` is
unitary for `i ∉ A` and completely non-unitary for `i ∈ A` satisfies
`M A = twistedWoldSubspace T A` for every `A`. -/
theorem wold_type_multi_contractions_unique_of_iSup {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T)
    {M : Finset (Fin n) → Submodule ℂ H} [∀ A, CompleteSpace ↥(M A)]
    (hsup : (⨆ A, M A).topologicalClosure = ⊤)
    (hM_inv : ∀ A i, ∀ x ∈ M A, T i x ∈ M A)
    (hM_red : ∀ A i, (M A).IsReducing (T i).toLinearMap)
    (hu : ∀ A i, i ∉ A → (T i).restrict (hM_inv A i) ∈ unitary (↥(M A) →L[ℂ] ↥(M A)))
    (hcnu : ∀ A i, i ∈ A → ((T i).restrict (hM_inv A i)).IsCompletelyNonUnitary) :
    ∀ A, M A = twistedWoldSubspace T A := by
  have hM_le : ∀ B : Finset (Fin n), M B ≤ twistedWoldSubspace T B := fun B ↦ by
    rw [twistedWoldSubspace_eq_inf_iInf hT.2]
    refine le_inf (le_iInf₂ fun i hi ↦ ?_) (le_iInf₂ fun i hi ↦ ?_)
    · have hmap := map_canonicalUnitarySubspace_restrict (hM_red B i) (hM_inv B i)
      rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp (hu B i (Finset.mem_compl.mp hi)),
        Submodule.map_top, Submodule.range_subtype] at hmap
      exact inf_eq_left.mp hmap.symm
    · have hbot := (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
        (opNorm_restrict_le_of_le_one (hT.1 i) (hM_inv B i))).mp (hcnu B i hi)
      have hmap_u := map_canonicalUnitarySubspace_restrict (hM_red B i) (hM_inv B i)
      rw [hbot, Submodule.map_bot] at hmap_u
      have htop := congrArg (Submodule.map (M B).subtype)
        (canonicalUnitarySubspace_sup_canonicalCnuSubspace ((T i).restrict (hM_inv B i)))
      rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
        map_canonicalUnitarySubspace_restrict (hM_red B i) (hM_inv B i),
        map_canonicalCnuSubspace_restrict (hM_red B i) (hM_inv B i),
        ← hmap_u, bot_sup_eq] at htop
      exact inf_eq_left.mp htop
  have hortho_W := twistedWoldSubspace_orthogonalFamily hT.2
  intro A
  refine le_antisymm (hM_le A) fun x hx ↦ ?_
  set y : H := x - (M A).starProjection x
  have hyW : y ∈ twistedWoldSubspace T A :=
    (twistedWoldSubspace T A).sub_mem hx (hM_le A ((M A).starProjection_apply_mem x))
  have hyMA : y ∈ (M A)ᗮ := (M A).sub_starProjection_mem_orthogonal x
  have hy_all : y ∈ ⨅ B : Finset (Fin n), (M B)ᗮ := by
    rw [Submodule.mem_iInf]; intro B
    by_cases hBA : B = A
    · subst hBA; exact hyMA
    · exact fun z hz ↦ hortho_W hBA ⟨z, hM_le B hz⟩ ⟨y, hyW⟩
  have hy_sup : y ∈ ((⨆ B : Finset (Fin n), M B).topologicalClosure)ᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.iSup_induction M (motive := fun z ↦ ⟪z, y⟫_ℂ = 0) hu
      (fun B z hz ↦ ((Submodule.mem_iInf _).mp hy_all B) z hz)
      (by simp) (fun z₁ z₂ hz₁ hz₂ ↦ by rw [inner_add_left, hz₁, hz₂, add_zero])
  rw [hsup, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hy_sup
  rw [sub_eq_zero.mp hy_sup]
  exact (M A).starProjection_apply_mem x

/-- **Uniqueness of the multivariable Wold-type decomposition for $\mathcal{U}_n$-twisted
contractions.** Any internal Hilbert-sum decomposition `H = ⨁_{A ⊆ Fin n} M A` into closed joint
`T`-reducing subspaces on which `(T i)|_{M A}` is unitary for `i ∉ A` and completely non-unitary
for `i ∈ A` coincides summand-by-summand with `twistedWoldSubspace T`. -/
theorem wold_type_multi_contractions_unique {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T)
    {M : Finset (Fin n) → Submodule ℂ H} [∀ A, CompleteSpace ↥(M A)]
    (hsum : IsHilbertSum ℂ (fun A ↦ ↥(M A)) (fun A ↦ (M A).subtypeₗᵢ))
    (hM_inv : ∀ A i, ∀ x ∈ M A, T i x ∈ M A)
    (hM_red : ∀ A i, (M A).IsReducing (T i).toLinearMap)
    (hu : ∀ A i, i ∉ A → (T i).restrict (hM_inv A i) ∈ unitary (↥(M A) →L[ℂ] ↥(M A)))
    (hcnu : ∀ A i, i ∈ A → ((T i).restrict (hM_inv A i)).IsCompletelyNonUnitary) :
    ∀ A, M A = twistedWoldSubspace T A := by
  have hsup : (⨆ A, M A).topologicalClosure = ⊤ := by
    have hrange := LinearMap.range_eq_top.mpr hsum.surjective_isometry
    rw [hsum.OrthogonalFamily.range_linearIsometry] at hrange
    simpa [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using hrange
  exact wold_type_multi_contractions_unique_of_iSup hT hsup hM_inv hM_red hu hcnu

end Papers.arxiv_2207_02115
