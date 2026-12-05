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

public import Papers.arxiv_2207_02115.PairContraction

import PaperLib.Analysis.OperatorDilation.HardyMultidisk
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2207_02115.TwistedPermanence
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Wold-Type Decomposition for Pairs of Doubly Twisted Isometries (`arXiv:2207.02115`, §3)

Formalization of the wandering-kernel and range-intersection derivations (Section 3,
lines 963–1068), the four-fold Wold-type decomposition for pairs of doubly twisted isometries
(Section 3, lines 1076–1103), the doubly commuting Słociński–Popovici comparison remark
(lines 1107–1117), and a concrete non-commuting four-summand Hilbert-space witness of Satyabrata
Majee and Amit Maji, *Wold-type decomposition for $\mathcal{U}_n$-twisted contractions*
(`arXiv:2207.02115`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.02115».pairSubspaceUU_of_isometry`,
  `Papers.«arxiv-2207.02115».pairWanderingInterUCnu`,
  `Papers.«arxiv-2207.02115».orthogonalFamily_pairSubspaceUCnu`,
  `Papers.«arxiv-2207.02115».pairSubspaceUCnu_of_isometry`,
  `Papers.«arxiv-2207.02115».orthogonalFamily_pairSubspaceCnuU`,
  `Papers.«arxiv-2207.02115».pairSubspaceCnuU_of_isometry`.
* `Papers.«arxiv-2207.02115».pair_map_one_sub_proj_ker_adjoint`,
  `Papers.«arxiv-2207.02115».pair_map_one_sub_pow_comp_adjoint_pow_ker_adjoint`,
  `Papers.«arxiv-2207.02115».orthogonalFamily_pairSubspaceCnuCnu`,
  `Papers.«arxiv-2207.02115».pairSubspaceCnuCnu_of_isometry`.
* `Papers.«arxiv-2207.02115».wold_type_pair_isometries`,
  `Papers.«arxiv-2207.02115».wold_type_pair_isometries_unique`,
  `Papers.«arxiv-2207.02115».slocinski_doublyCommuting_pair_isometries`,
  `Papers.«arxiv-2207.02115».slocinski_doublyCommuting_pair_isometries_unique`,
  `Papers.«arxiv-2207.02115».exists_noncommuting_doublyTwistedIsometry_all_four_nontrivial`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 963–1118):
* Explicit isometric subspace derivations (lines 963–1068):
  `pairSubspaceUU_of_isometry`, `pairWanderingInterUCnu`,
  `orthogonalFamily_pairSubspaceUCnu`, `pairSubspaceUCnu_of_isometry`,
  `orthogonalFamily_pairSubspaceCnuU`, `pairSubspaceCnuU_of_isometry`,
  `pair_map_one_sub_proj_ker_adjoint`,
  `pair_map_one_sub_pow_comp_adjoint_pow_ker_adjoint`,
  `orthogonalFamily_pairSubspaceCnuCnu`, `pairSubspaceCnuCnu_of_isometry`.
* `\label{wold-type-pairs-isomteries}` (Theorem 3.9, lines 1076–1103):
  `IsDoublyTwistedIsometry.isUnilateralShift_restrict_pairWoldSubspace_fst`,
  `IsDoublyTwistedIsometry.isUnilateralShift_restrict_pairWoldSubspace_snd`,
  `wold_type_pair_isometries`, `wold_type_pair_isometries_unique`.
* Remark 3.10 (lines 1107–1117):
  `doublyTwistedIsometry_of_isDoublyCommuting_pair`,
  `slocinski_doublyCommuting_pair_isometries`,
  `slocinski_doublyCommuting_pair_isometries_unique`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap HardyMultidisk OperatorDilation
open scoped ENNReal InnerProduct InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isometry_pow {V : H →L[ℂ] H} (hV : Isometry V) (m : ℕ) : Isometry (V ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isometry_id
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def]; exact hV.comp ih

omit [CompleteSpace H] in
private lemma isometry_restrict {V : H →L[ℂ] H} (hV : Isometry V) {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, V x ∈ M) : Isometry (V.restrict hM) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [← Submodule.norm_coe, coe_restrict_apply, hV.norm_map_of_map_zero (map_zero V),
      Submodule.norm_coe]

private lemma adjoint_pow_comp_pow_of_isometry {V : H →L[ℂ] H} (hV : Isometry V) (m : ℕ) :
    ((V†) ^ m) ∘L (V ^ m) = 1 := by
  have h1 : (V ^ m)† ∘L (V ^ m) = 1 :=
    (isometry_iff_adjoint_comp_self (V ^ m)).mp (isometry_pow hV m)
  rwa [← star_eq_adjoint V, ← star_pow, star_eq_adjoint]

private lemma adjoint_pow_apply_pow_eq_zero_of_lt {V : H →L[ℂ] H} (hV : Isometry V)
    {w : H} (hw : w ∈ LinearMap.ker (V†).toLinearMap) {k m : ℕ} (hkm : k < m) :
    ((V†) ^ m) ((V ^ k) w) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkm
  have hpow : (V†) ^ (k + d + 1) = ((V†) ^ d) ∘L ((V†) ∘L ((V†) ^ k)) := by
    rw [show k + d + 1 = d + (1 + k) by omega, pow_add, pow_add, pow_one]
    simp only [ContinuousLinearMap.mul_def]
  have hw0 : (V†) w = 0 := LinearMap.mem_ker.mp hw
  rw [hpow, comp_apply, comp_apply, ← comp_apply (((V†) ^ k)) (V ^ k),
    adjoint_pow_comp_pow_of_isometry hV k, one_apply_eq_self, hw0, map_zero]

omit [CompleteSpace H] in
private lemma map_iInf_of_injective {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {f : E →ₗ[ℂ] F} (hf : Function.Injective f)
    {ι : Type*} [Nonempty ι] (S : ι → Submodule ℂ E) :
    (⨅ i, S i).map f = ⨅ i, (S i).map f := by
  refine le_antisymm (le_iInf fun i ↦ Submodule.map_mono (iInf_le S i)) fun y hy ↦ ?_
  inhabit ι
  obtain ⟨x₀, _, hx₀⟩ :=
    Submodule.mem_map.mp ((Submodule.mem_iInf fun i ↦ (S i).map f).mp hy default)
  refine ⟨x₀, (Submodule.mem_iInf S).mpr fun i ↦ ?_, hx₀⟩
  obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp ((Submodule.mem_iInf fun i ↦ (S i).map f).mp hy i)
  rwa [hf (hx₀.trans hfx.symm)]

omit [CompleteSpace H] in
private lemma coe_pow_restrict {T : H →L[ℂ] H} {M : Submodule ℂ H} (hM : ∀ x ∈ M, T x ∈ M)
    (m : ℕ) (x : M) : (((T.restrict hM) ^ m) x : H) = (T ^ m) (x : H) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      comp_apply, comp_apply, coe_restrict_apply, ih]

omit [CompleteSpace H] in
private lemma map_range_pow_restrict {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) (m : ℕ) :
    (LinearMap.range ((T.restrict hM) ^ m).toLinearMap).map M.subtype =
      M.map (T ^ m).toLinearMap := by
  ext y; simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe, Submodule.coe_subtype]
  exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.1, x.2, (coe_pow_restrict hM m x).symm⟩,
    by rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨⟨u, hu⟩, rfl⟩, coe_pow_restrict hM m ⟨u, hu⟩⟩⟩

omit [CompleteSpace H] in
private lemma map_topologicalClosure_subtype {M : Submodule ℂ H} [CompleteSpace M]
    (S : Submodule ℂ M) :
    (S.topologicalClosure).map M.subtype = (S.map M.subtype).topologicalClosure := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _
    (Submodule.map_mono (Submodule.le_topologicalClosure S))
    (M.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
      (Submodule.isClosed_topologicalClosure S)))
  rw [Submodule.map_le_iff_le_comap]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.map_le_iff_le_comap.mp (Submodule.le_topologicalClosure (S.map M.subtype)))
    ((Submodule.isClosed_topologicalClosure _).preimage M.subtypeL.continuous)

omit [CompleteSpace H] in
private lemma topologicalClosure_map_clm (P : H →L[ℂ] H) (S : Submodule ℂ H) :
    ((S.topologicalClosure).map P.toLinearMap).topologicalClosure =
      (S.map P.toLinearMap).topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_
    (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.le_topologicalClosure S)))
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ closure (S : Set H) := by rwa [← Submodule.topologicalClosure_coe]
  have hmem : P x ∈ closure ((S.map P.toLinearMap : Submodule ℂ H) : Set H) := by
    have himg : P '' (S : Set H) = ((S.map P.toLinearMap : Submodule ℂ H) : Set H) := by
      ext z; simp
    rw [← himg]; exact image_closure_subset_closure_image P.continuous ⟨x, hx', rfl⟩
  change P x ∈ ((S.map P.toLinearMap).topologicalClosure : Set H)
  rwa [Submodule.topologicalClosure_coe]

omit [CompleteSpace H] in
private lemma topologicalClosure_iSup_topologicalClosure {ι : Type*} (F : ι → Submodule ℂ H) :
    (⨆ i, (F i).topologicalClosure).topologicalClosure = (⨆ i, F i).topologicalClosure :=
  le_antisymm
    (Submodule.topologicalClosure_minimal _
      (iSup_le fun i ↦ Submodule.topologicalClosure_mono (le_iSup F i))
      (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (iSup_mono fun i ↦ Submodule.le_topologicalClosure (F i)))

omit [CompleteSpace H] in
private lemma mapsTo_pow {T : H →L[ℂ] H} {M : Submodule ℂ H} (hM : ∀ x ∈ M, T x ∈ M)
    (m : ℕ) : ∀ x ∈ M, (T ^ m) x ∈ M := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx; rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]; exact hM _ (ih x hx)

end Helpers

/-! ### 1. Explicit Isometric Subspace Formulas and Wandering Orthogonality -/

section IsometricSubspaceFormulas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a doubly twisted isometry `(T₁, T₂)`, the joint unitary subspace equals
`⨅ (m₁ : ℕ) (m₂ : ℕ), range ((T₁ ^ m₁) ∘L (T₂ ^ m₂))`. -/
theorem pairSubspaceUU_of_isometry {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    pairSubspaceUU T₁ T₂ =
      ⨅ (m₁ : ℕ) (m₂ : ℕ), LinearMap.range ((T₁ ^ m₁) ∘L (T₂ ^ m₂)).toLinearMap := by
  have hM_inv := hT.2.2.mapsTo_canonicalUnitarySubspace_snd
  have hR₁_iso : Isometry (T₁.restrict hM_inv) := isometry_restrict hT.1 hM_inv
  rw [pairSubspaceUU_comm, pairSubspaceUU_eq_map_canonicalUnitarySubspace_restrict hT.2.2.symm,
    canonicalUnitarySubspace_of_isometry hR₁_iso,
    map_iInf_of_injective (Submodule.subtype_injective _)]
  refine iInf_congr fun m₁ ↦ ?_
  rw [map_range_pow_restrict hM_inv m₁, canonicalUnitarySubspace_of_isometry hT.2.1,
    map_iInf_of_injective (isometry_pow hT.1 m₁).injective]
  refine iInf_congr fun m₂ ↦ ?_
  ext y; simp [LinearMap.mem_range]

/-- For a doubly twisted isometry `(T₁, T₂)`, the wandering intersection
`T₁.canonicalUnitarySubspace ⊓ ker (T₂†)` equals `⨅ m₁ : ℕ, (ker (T₂†)).map (T₁ ^ m₁)`. -/
theorem pairWanderingInterUCnu {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    T₁.canonicalUnitarySubspace ⊓ LinearMap.ker (T₂†).toLinearMap =
      ⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap := by
  let K₂ : Submodule ℂ H := LinearMap.ker (T₂†).toLinearMap
  let _ : CompleteSpace K₂ := (T₂†).isClosed_ker.completeSpace_coe
  have hK₂_red : K₂.IsReducing T₁.toLinearMap := by
    simpa [K₂] using (isTwistedTuple_fin_two_iff.mpr hT.2.2).isReducing_ker_adjoint
      (by decide : (1 : Fin 2) ≠ 0)
  have hK₂_inv : ∀ x ∈ K₂, T₁ x ∈ K₂ := hK₂_red.mem_invtSubmodule
  have hR₁_iso : Isometry (T₁.restrict hK₂_inv) := isometry_restrict hT.1 hK₂_inv
  calc T₁.canonicalUnitarySubspace ⊓ K₂ = K₂ ⊓ T₁.canonicalUnitarySubspace := inf_comm _ _
    _ = (canonicalUnitarySubspace (T₁.restrict hK₂_inv)).map K₂.subtype :=
        (map_canonicalUnitarySubspace_restrict hK₂_red hK₂_inv).symm
    _ = (⨅ m₁ : ℕ, LinearMap.range ((T₁.restrict hK₂_inv) ^ m₁).toLinearMap).map K₂.subtype := by
        rw [canonicalUnitarySubspace_of_isometry hR₁_iso]
    _ = ⨅ m₁ : ℕ, K₂.map (T₁ ^ m₁).toLinearMap := by
        rw [map_iInf_of_injective (Submodule.subtype_injective _)]
        exact iInf_congr fun m₁ ↦ map_range_pow_restrict hK₂_inv m₁

/-- Pairwise orthogonality of the summands `T₂^{m₂} (⨅ m₁, T₁^{m₁} ker (T₂†))` (`m₂ : ℕ`) of
`pairSubspaceUCnu T₁ T₂` for a doubly twisted isometry `(T₁, T₂)`. -/
theorem orthogonalFamily_pairSubspaceUCnu {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedIsometry T₁ T₂) :
    OrthogonalFamily ℂ
      (fun m₂ : ℕ ↦
        ↥((⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap).map
          (T₂ ^ m₂).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) := by
  have hle : (⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap) ≤
      LinearMap.ker (T₂†).toLinearMap := by
    rw [← pairWanderingInterUCnu hT]; exact inf_le_right
  intro m n hmn x y
  exact orthogonalFamily_map_pow_ker_adjoint hT.2.1 hmn
    ⟨x.1, Submodule.map_mono hle x.2⟩ ⟨y.1, Submodule.map_mono hle y.2⟩

/-- Explicit orthogonal-shift decomposition formula for `pairSubspaceUCnu T₁ T₂`:
`H_{us} = (⨆ m₂, (⨅ m₁, (ker T₂†).map (T₁ ^ m₁)).map (T₂ ^ m₂)).topologicalClosure`. -/
theorem pairSubspaceUCnu_of_isometry {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    pairSubspaceUCnu T₁ T₂ =
      (⨆ m₂ : ℕ,
        (⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap).map
          (T₂ ^ m₂).toLinearMap).topologicalClosure := by
  set M₁ := T₁.canonicalUnitarySubspace
  have hM₁_inv := hT.2.2.mapsTo_canonicalUnitarySubspace_fst
  have hM₁_adj := hT.2.2.mapsTo_adjoint_canonicalUnitarySubspace_fst
  set S₂ := T₂.restrict hM₁_inv
  have hS₂_iso : Isometry S₂ := isometry_restrict hT.2.1 hM₁_inv
  have hker_map : (LinearMap.ker (S₂†).toLinearMap).map M₁.subtype =
      M₁ ⊓ LinearMap.ker (T₂†).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_restrict hM₁_inv hM₁_adj]
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe, Submodule.coe_subtype,
      Submodule.mem_inf]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, congrArg Subtype.val hx⟩,
      fun ⟨hyM, hyK⟩ ↦ ⟨⟨y, hyM⟩, Subtype.ext hyK, rfl⟩⟩
  rw [pairSubspaceUCnu_eq_map_canonicalCnuSubspace_restrict hT.2.2,
    canonicalCnuSubspace_of_isometry hS₂_iso, map_topologicalClosure_subtype, Submodule.map_iSup]
  congr 1; refine iSup_congr fun m₂ ↦ ?_
  have hstep : ((LinearMap.ker (S₂†).toLinearMap).map (S₂ ^ m₂).toLinearMap).map M₁.subtype =
      ((LinearMap.ker (S₂†).toLinearMap).map M₁.subtype).map (T₂ ^ m₂).toLinearMap := by
    ext y; simp only [Submodule.mem_map, Submodule.coe_subtype, coe_coe]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨x.1, ⟨x, hx, rfl⟩, (coe_pow_restrict hM₁_inv m₂ x).symm⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
         exact ⟨(S₂ ^ m₂) x, ⟨x, hx, rfl⟩, coe_pow_restrict hM₁_inv m₂ x⟩⟩
  rw [hstep, hker_map, pairWanderingInterUCnu hT]

/-- Pairwise orthogonality of the summands `T₁^{m₁} (⨅ m₂, T₂^{m₂} ker (T₁†))` (`m₁ : ℕ`) of
`pairSubspaceCnuU T₁ T₂` for a doubly twisted isometry `(T₁, T₂)`. -/
theorem orthogonalFamily_pairSubspaceCnuU {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedIsometry T₁ T₂) :
    OrthogonalFamily ℂ
      (fun m₁ : ℕ ↦
        ↥((⨅ m₂ : ℕ, (LinearMap.ker (T₁†).toLinearMap).map (T₂ ^ m₂).toLinearMap).map
          (T₁ ^ m₁).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) :=
  orthogonalFamily_pairSubspaceUCnu hT.symm

/-- Explicit orthogonal-shift decomposition formula for `pairSubspaceCnuU T₁ T₂`:
`H_{su} = (⨆ m₁, (⨅ m₂, (ker T₁†).map (T₂ ^ m₂)).map (T₁ ^ m₁)).topologicalClosure`. -/
theorem pairSubspaceCnuU_of_isometry {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    pairSubspaceCnuU T₁ T₂ =
      (⨆ m₁ : ℕ,
        (⨅ m₂ : ℕ, (LinearMap.ker (T₁†).toLinearMap).map (T₂ ^ m₂).toLinearMap).map
          (T₁ ^ m₁).toLinearMap).topologicalClosure :=
  (pairSubspaceCnuU_eq_swap T₁ T₂).trans (pairSubspaceUCnu_of_isometry hT.symm)

/-- For a doubly twisted isometry `(T₁, T₂)`, the defect projection `1 - T₂ ∘L T₂†` maps
`ker (T₁†)` onto the joint wandering subspace `ker (T₁†) ⊓ ker (T₂†)`. -/
theorem pair_map_one_sub_proj_ker_adjoint {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedIsometry T₁ T₂) :
    (LinearMap.ker (T₁†).toLinearMap).map (1 - T₂ ∘L T₂†).toLinearMap =
      LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap := by
  let K₁ : Submodule ℂ H := LinearMap.ker (T₁†).toLinearMap
  let _ : CompleteSpace K₁ := (T₁†).isClosed_ker.completeSpace_coe
  have hK₁_red : K₁.IsReducing T₂.toLinearMap := by
    simpa [K₁] using (isTwistedTuple_fin_two_iff.mpr hT.2.2).isReducing_ker_adjoint
      (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨hK₁_T₂, hK₁_adj⟩ :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hK₁_red
  have hT₂_iso : T₂† ∘L T₂ = 1 := (isometry_iff_adjoint_comp_self T₂).mp hT.2.1
  refine le_antisymm ?_ fun y ⟨hy₁, hy₂⟩ ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨K₁.sub_mem hx (hK₁_T₂ (hK₁_adj hx)), ?_⟩
    change (T₂†) ((1 - T₂ ∘L T₂†) x) = 0
    rw [sub_apply, one_apply_eq_self, comp_apply, map_sub, ← comp_apply (T₂†) T₂, hT₂_iso,
      one_apply_eq_self, sub_self]
  · have hy₂' : (T₂†) y = 0 := LinearMap.mem_ker.mp hy₂
    refine ⟨y, hy₁, ?_⟩
    change (1 - T₂ ∘L T₂†) y = y
    rw [sub_apply, one_apply_eq_self, comp_apply, hy₂', map_zero, sub_zero]

/-- Finite wandering-sum identity on `ker (T₁†)` for a doubly twisted isometry `(T₁, T₂)`:
`(ker T₁†).map (1 - T₂^{m₂} T₂†^{m₂}) =
  ⨆ k₂ ∈ Finset.range m₂, (ker T₁† ⊓ ker T₂†).map (T₂^{k₂})`. -/
theorem pair_map_one_sub_pow_comp_adjoint_pow_ker_adjoint {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedIsometry T₁ T₂) (m₂ : ℕ) :
    (LinearMap.ker (T₁†).toLinearMap).map (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap =
      ⨆ k₂ ∈ Finset.range m₂,
        (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
          (T₂ ^ k₂).toLinearMap := by
  let K₁ : Submodule ℂ H := LinearMap.ker (T₁†).toLinearMap
  let _ : CompleteSpace K₁ := (T₁†).isClosed_ker.completeSpace_coe
  have hK₁_red : K₁.IsReducing T₂.toLinearMap := by
    simpa [K₁] using (isTwistedTuple_fin_two_iff.mpr hT.2.2).isReducing_ker_adjoint
      (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨hK₁_T₂, hK₁_adj⟩ :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hK₁_red
  refine le_antisymm ?_ (iSup₂_le fun k₂ hk₂ ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) x ∈ _
    rw [isometry_one_sub_pow_comp_adjoint_pow_eq_sum T₂ m₂, sum_apply]
    refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
    have hxk : ((T₂†) ^ k₂) x ∈ K₁ := mapsTo_pow hK₁_adj k₂ x hx
    have hproj : (1 - T₂ ∘L T₂†) (((T₂†) ^ k₂) x) ∈
        LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap := by
      rw [← pair_map_one_sub_proj_ker_adjoint hT]; exact ⟨((T₂†) ^ k₂) x, hxk, rfl⟩
    exact (le_iSup₂ (f := fun j (_ : j ∈ Finset.range m₂) ↦
      (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
        (T₂ ^ j).toLinearMap) k₂ hk₂) ⟨_, hproj, rfl⟩
  · rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
    have hadj := adjoint_pow_apply_pow_eq_zero_of_lt hT.2.1 hw₂ (Finset.mem_range.mp hk₂)
    refine ⟨(T₂ ^ k₂) w, mapsTo_pow hK₁_T₂ k₂ w hw₁, ?_⟩
    simp only [coe_coe, sub_apply, one_apply_eq_self, comp_apply, hadj, map_zero, sub_zero]

/-- Pairwise orthogonality over `ℕ × ℕ` of the joint wandering images
`(T₁^{m₁} ∘L T₂^{m₂}) (ker T₁† ⊓ ker T₂†)` for a doubly twisted isometry `(T₁, T₂)`. -/
theorem orthogonalFamily_pairSubspaceCnuCnu {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedIsometry T₁ T₂) :
    OrthogonalFamily ℂ
      (fun p : ℕ × ℕ ↦
        ↥((LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
          ((T₁ ^ p.1) ∘L (T₂ ^ p.2)).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) := by
  let K₁ : Submodule ℂ H := LinearMap.ker (T₁†).toLinearMap
  have hK₁_T₂ : ∀ x ∈ K₁, T₂ x ∈ K₁ :=
    ((isTwistedTuple_fin_two_iff.mpr hT.2.2).isReducing_ker_adjoint
      (by decide : (0 : Fin 2) ≠ 1)).mem_invtSubmodule
  intro p q hpq x y
  rcases x.2 with ⟨u, ⟨hu₁, hu₂⟩, hux⟩; rcases y.2 with ⟨v, ⟨hv₁, hv₂⟩, hvy⟩
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    change ⟪(x : H), (y : H)⟫_ℂ = 0
    rw [← hux, ← hvy, h1]
    change ⟪(T₁ ^ q.1) ((T₂ ^ p.2) u), (T₁ ^ q.1) ((T₂ ^ q.2) v)⟫_ℂ = 0
    rw [← adjoint_inner_right (T₁ ^ q.1), ← comp_apply,
      (isometry_iff_adjoint_comp_self (T₁ ^ q.1)).mp (isometry_pow hT.1 q.1), one_apply_eq_self]
    exact orthogonalFamily_map_pow_ker_adjoint hT.2.1 h2
      ⟨(T₂ ^ p.2) u, ⟨u, hu₂, rfl⟩⟩ ⟨(T₂ ^ q.2) v, ⟨v, hv₂, rfl⟩⟩
  · exact orthogonalFamily_map_pow_ker_adjoint hT.1 h1
      ⟨x.1, ⟨(T₂ ^ p.2) u, mapsTo_pow hK₁_T₂ p.2 u hu₁, hux⟩⟩
      ⟨y.1, ⟨(T₂ ^ q.2) v, mapsTo_pow hK₁_T₂ q.2 v hv₁, hvy⟩⟩

/-- Explicit bi-shift wandering decomposition formula for `pairSubspaceCnuCnu T₁ T₂`:
`H_{ss} = (⨆ p : ℕ × ℕ,
  (ker T₁† ⊓ ker T₂†).map ((T₁ ^ p.1) ∘L (T₂ ^ p.2))).topologicalClosure`. -/
theorem pairSubspaceCnuCnu_of_isometry {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    pairSubspaceCnuCnu T₁ T₂ =
      (⨆ p : ℕ × ℕ,
        (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
          ((T₁ ^ p.1) ∘L (T₂ ^ p.2)).toLinearMap).topologicalClosure := by
  have hT_tup := isTwistedTuple_fin_two_iff.mpr hT.2.2
  have hcomm : ∀ m₁ m₂ : ℕ,
      (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) ∘L (T₁ ^ m₁) =
        (T₁ ^ m₁) ∘L (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) := fun m₁ m₂ ↦ by
    have hc : Commute T₁ ((T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) := by
      simpa using hT_tup.commute_pow_comp_adjoint_pow (by decide : (0 : Fin 2) ≠ 1) m₂
    exact ((Commute.one_right T₁ |>.sub_right hc).pow_left m₁).symm.eq
  rw [pairSubspaceCnuCnu_eq_topologicalClosure_iSup hT.2.2]
  have hzero : ∀ m₂ : ℕ,
      (T₁.canonicalCnuSubspace).map (1 - ((T₂†) ^ m₂) ∘L (T₂ ^ m₂)).toLinearMap = ⊥ := fun m₂ ↦ by
    rw [adjoint_pow_comp_pow_of_isometry hT.2.1 m₂, sub_self]
    simp
  simp_rw [hzero, bot_sup_eq]
  rw [canonicalCnuSubspace_of_isometry hT.1, ← topologicalClosure_iSup_topologicalClosure]
  simp_rw [topologicalClosure_map_clm]
  rw [topologicalClosure_iSup_topologicalClosure]
  congr 1
  have hmap_S : ∀ m₂ : ℕ,
      (⨆ m₁ : ℕ, (LinearMap.ker (T₁†).toLinearMap).map (T₁ ^ m₁).toLinearMap).map
        (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap =
      ⨆ (m₁ : ℕ), ⨆ k₂ ∈ Finset.range m₂,
        (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
          ((T₁ ^ m₁) ∘L (T₂ ^ k₂)).toLinearMap := fun m₂ ↦ by
    rw [Submodule.map_iSup]
    refine iSup_congr fun m₁ ↦ ?_
    rw [← Submodule.map_comp,
      show (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap.comp (T₁ ^ m₁).toLinearMap =
        ((1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) ∘L (T₁ ^ m₁)).toLinearMap from rfl,
      hcomm m₁ m₂,
      show ((T₁ ^ m₁) ∘L (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂))).toLinearMap =
        (T₁ ^ m₁).toLinearMap.comp (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap from rfl,
      Submodule.map_comp, pair_map_one_sub_pow_comp_adjoint_pow_ker_adjoint hT m₂,
      Submodule.map_iSup]
    refine iSup_congr fun k₂ ↦ ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ ↦ (Submodule.map_comp _ _ _).symm
  simp_rw [hmap_S]
  refine le_antisymm
    (iSup_le fun m₂ ↦ iSup_le fun m₁ ↦ iSup₂_le fun k₂ _ ↦
      le_iSup (fun p : ℕ × ℕ ↦
        (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
          ((T₁ ^ p.1) ∘L (T₂ ^ p.2)).toLinearMap) (m₁, k₂))
    (iSup_le fun ⟨m₁, m₂⟩ ↦
      le_iSup_of_le (m₂ + 1) (le_iSup_of_le m₁
        (le_iSup₂_of_le m₂ (Finset.mem_range.mpr (Nat.lt_succ_self m₂)) le_rfl)))

end IsometricSubspaceFormulas

/-! ### 2. Wold-Type Decomposition for Doubly Twisted Isometries and Doubly Commuting Case -/

section WoldTypePairIsometries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a doubly twisted isometry `(T₁, T₂)`, `T₁` restricted to
`pairWoldSubspace T₁ T₂ (false, b)` is a unilateral shift. -/
theorem IsDoublyTwistedIsometry.isUnilateralShift_restrict_pairWoldSubspace_fst
    {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) (b : Bool) :
    (T₁.restrict
      (hT.isDoublyTwistedContraction.mapsTo_pairWoldSubspace_fst (false, b))).IsWoldShift :=
  isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr
    ⟨isometry_restrict hT.1 _,
      hT.isDoublyTwistedContraction.isCompletelyNonUnitary_restrict_pairWoldSubspace_fst b⟩

/-- For a doubly twisted isometry `(T₁, T₂)`, `T₂` restricted to
`pairWoldSubspace T₁ T₂ (b, false)` is a unilateral shift. -/
theorem IsDoublyTwistedIsometry.isUnilateralShift_restrict_pairWoldSubspace_snd
    {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) (b : Bool) :
    (T₂.restrict
      (hT.isDoublyTwistedContraction.mapsTo_pairWoldSubspace_snd (b, false))).IsWoldShift :=
  isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr
    ⟨isometry_restrict hT.2.1 _,
      hT.isDoublyTwistedContraction.isCompletelyNonUnitary_restrict_pairWoldSubspace_snd b⟩

/-- **Four-fold Wold-type decomposition for pairs of doubly twisted isometries**:
every doubly twisted isometry `(T₁, T₂)` on `H` decomposes `H` into the orthogonal Hilbert direct
sum of four closed joint `(T₁, T₂)`-reducing subspaces `pairWoldSubspace T₁ T₂ p` (`H_{uu}`,
`H_{us}`, `H_{su}`, `H_{ss}`) on which `T₁` and `T₂` act as unitary operators (`true`) or
unilateral shifts (`false`), given by the explicit range-intersection and wandering formulas. -/
theorem wold_type_pair_isometries {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂) :
    let hc := hT.isDoublyTwistedContraction
    (∀ p : Bool × Bool, (pairWoldSubspace T₁ T₂ p).IsReducing T₁.toLinearMap ∧
        (pairWoldSubspace T₁ T₂ p).IsReducing T₂.toLinearMap) ∧
      IsHilbertSum ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
        (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) ∧
      pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ ⊔
        pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = ⊤ ∧
      (∀ b : Bool, T₁.restrict (hc.mapsTo_pairWoldSubspace_fst (true, b)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (true, b)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (true, b))) ∧
        (T₁.restrict (hc.mapsTo_pairWoldSubspace_fst (false, b))).IsWoldShift) ∧
      (∀ b : Bool, T₂.restrict (hc.mapsTo_pairWoldSubspace_snd (b, true)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (b, true)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (b, true))) ∧
        (T₂.restrict (hc.mapsTo_pairWoldSubspace_snd (b, false))).IsWoldShift) ∧
      (pairSubspaceUU T₁ T₂ =
          ⨅ (m₁ : ℕ) (m₂ : ℕ), LinearMap.range ((T₁ ^ m₁) ∘L (T₂ ^ m₂)).toLinearMap ∧
        pairSubspaceUCnu T₁ T₂ = (⨆ m₂ : ℕ,
          (⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap).map
            (T₂ ^ m₂).toLinearMap).topologicalClosure ∧
        pairSubspaceCnuU T₁ T₂ = (⨆ m₁ : ℕ,
          (⨅ m₂ : ℕ, (LinearMap.ker (T₁†).toLinearMap).map (T₂ ^ m₂).toLinearMap).map
            (T₁ ^ m₁).toLinearMap).topologicalClosure ∧
        pairSubspaceCnuCnu T₁ T₂ = (⨆ p : ℕ × ℕ,
          (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
            ((T₁ ^ p.1) ∘L (T₂ ^ p.2)).toLinearMap).topologicalClosure) := by
  have hc := hT.isDoublyTwistedContraction
  exact ⟨fun p ↦ ⟨hc.isReducing_pairWoldSubspace_fst p, hc.isReducing_pairWoldSubspace_snd p⟩,
    pairWoldSubspace_isHilbertSum hT.2.2, pairSubspace_sup_eq_top hT.2.2,
    fun b ↦ ⟨hc.mem_unitary_restrict_pairWoldSubspace_fst b,
      hT.isUnilateralShift_restrict_pairWoldSubspace_fst b⟩,
    fun b ↦ ⟨hc.mem_unitary_restrict_pairWoldSubspace_snd b,
      hT.isUnilateralShift_restrict_pairWoldSubspace_snd b⟩,
    ⟨pairSubspaceUU_of_isometry hT, pairSubspaceUCnu_of_isometry hT,
      pairSubspaceCnuU_of_isometry hT, pairSubspaceCnuCnu_of_isometry hT⟩⟩

/-- **Uniqueness of the four-fold Wold-type decomposition** for doubly twisted isometries
`(T₁, T₂)` among orthogonal families of closed joint-reducing subspaces decomposing `T₁` and
`T₂` into unitary (`true`) and unilateral-shift (`false`) parts. -/
theorem wold_type_pair_isometries_unique {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedIsometry T₁ T₂)
    {M : Bool × Bool → Submodule ℂ H} [∀ p, CompleteSpace ↥(M p)]
    (hortho : OrthogonalFamily ℂ (fun p ↦ ↥(M p)) (fun p ↦ (M p).subtypeₗᵢ))
    (hspan : (⨆ p, M p).topologicalClosure = ⊤)
    (hinv₁ : ∀ p, ∀ x ∈ M p, T₁ x ∈ M p) (hinv₂ : ∀ p, ∀ x ∈ M p, T₂ x ∈ M p)
    (hred₁ : ∀ p, (M p).IsReducing T₁.toLinearMap) (hred₂ : ∀ p, (M p).IsReducing T₂.toLinearMap)
    (hu₁ : ∀ b, T₁.restrict (hinv₁ (true, b)) ∈ unitary (↥(M (true, b)) →L[ℂ] ↥(M (true, b))))
    (hsh₁ : ∀ b, (T₁.restrict (hinv₁ (false, b))).IsWoldShift)
    (hu₂ : ∀ b, T₂.restrict (hinv₂ (b, true)) ∈ unitary (↥(M (b, true)) →L[ℂ] ↥(M (b, true))))
    (hsh₂ : ∀ b, (T₂.restrict (hinv₂ (b, false))).IsWoldShift) :
    ∀ p, M p = pairWoldSubspace T₁ T₂ p :=
  wold_type_pair_contractions_unique hT.isDoublyTwistedContraction hortho hspan hinv₁ hinv₂
    hred₁ hred₂ hu₁
    (fun b ↦ (isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp (hsh₁ b)).2) hu₂
    (fun b ↦ (isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp (hsh₂ b)).2)

/-- Every doubly commuting pair of isometries `(T₁, T₂)` is a doubly twisted isometry. -/
theorem doublyTwistedIsometry_of_isDoublyCommuting_pair {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : Isometry T₁) (hT₂ : Isometry T₂)
    (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂]) : IsDoublyTwistedIsometry T₁ T₂ :=
  isTwistedIsometry_fin_two_iff.mp
    ⟨Fin.forall_fin_two.mpr ⟨hT₁, hT₂⟩, isTwistedTuple_of_isDoublyCommuting hdc⟩

/-- **Słociński's Wold-type decomposition for pairs of doubly commuting isometries**:
specializing `wold_type_pair_isometries` to trivial twist `1` recovers the four-fold unitary/shift
Hilbert direct-sum decomposition with the exact same orthogonal subspace formulas as in the
general doubly twisted isometric case. -/
theorem slocinski_doublyCommuting_pair_isometries {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : Isometry T₁) (hT₂ : Isometry T₂)
    (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂]) :
    let hT := doublyTwistedIsometry_of_isDoublyCommuting_pair hT₁ hT₂ hdc
    let hc := hT.isDoublyTwistedContraction
    (∀ p : Bool × Bool, (pairWoldSubspace T₁ T₂ p).IsReducing T₁.toLinearMap ∧
        (pairWoldSubspace T₁ T₂ p).IsReducing T₂.toLinearMap) ∧
      IsHilbertSum ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
        (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) ∧
      pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ ⊔
        pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = ⊤ ∧
      (∀ b : Bool, T₁.restrict (hc.mapsTo_pairWoldSubspace_fst (true, b)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (true, b)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (true, b))) ∧
        (T₁.restrict (hc.mapsTo_pairWoldSubspace_fst (false, b))).IsWoldShift) ∧
      (∀ b : Bool, T₂.restrict (hc.mapsTo_pairWoldSubspace_snd (b, true)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (b, true)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (b, true))) ∧
        (T₂.restrict (hc.mapsTo_pairWoldSubspace_snd (b, false))).IsWoldShift) ∧
      (pairSubspaceUU T₁ T₂ =
          ⨅ (m₁ : ℕ) (m₂ : ℕ), LinearMap.range ((T₁ ^ m₁) ∘L (T₂ ^ m₂)).toLinearMap ∧
        pairSubspaceUCnu T₁ T₂ = (⨆ m₂ : ℕ,
          (⨅ m₁ : ℕ, (LinearMap.ker (T₂†).toLinearMap).map (T₁ ^ m₁).toLinearMap).map
            (T₂ ^ m₂).toLinearMap).topologicalClosure ∧
        pairSubspaceCnuU T₁ T₂ = (⨆ m₁ : ℕ,
          (⨅ m₂ : ℕ, (LinearMap.ker (T₁†).toLinearMap).map (T₂ ^ m₂).toLinearMap).map
            (T₁ ^ m₁).toLinearMap).topologicalClosure ∧
        pairSubspaceCnuCnu T₁ T₂ = (⨆ p : ℕ × ℕ,
          (LinearMap.ker (T₁†).toLinearMap ⊓ LinearMap.ker (T₂†).toLinearMap).map
            ((T₁ ^ p.1) ∘L (T₂ ^ p.2)).toLinearMap).topologicalClosure) :=
  wold_type_pair_isometries (doublyTwistedIsometry_of_isDoublyCommuting_pair hT₁ hT₂ hdc)

/-- **Uniqueness in Słociński's theorem** for pairs of doubly commuting isometries `(T₁, T₂)`. -/
theorem slocinski_doublyCommuting_pair_isometries_unique {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : Isometry T₁) (hT₂ : Isometry T₂) (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂])
    {M : Bool × Bool → Submodule ℂ H} [∀ p, CompleteSpace ↥(M p)]
    (hortho : OrthogonalFamily ℂ (fun p ↦ ↥(M p)) (fun p ↦ (M p).subtypeₗᵢ))
    (hspan : (⨆ p, M p).topologicalClosure = ⊤)
    (hinv₁ : ∀ p, ∀ x ∈ M p, T₁ x ∈ M p) (hinv₂ : ∀ p, ∀ x ∈ M p, T₂ x ∈ M p)
    (hred₁ : ∀ p, (M p).IsReducing T₁.toLinearMap) (hred₂ : ∀ p, (M p).IsReducing T₂.toLinearMap)
    (hu₁ : ∀ b, T₁.restrict (hinv₁ (true, b)) ∈ unitary (↥(M (true, b)) →L[ℂ] ↥(M (true, b))))
    (hsh₁ : ∀ b, (T₁.restrict (hinv₁ (false, b))).IsWoldShift)
    (hu₂ : ∀ b, T₂.restrict (hinv₂ (b, true)) ∈ unitary (↥(M (b, true)) →L[ℂ] ↥(M (b, true))))
    (hsh₂ : ∀ b, (T₂.restrict (hinv₂ (b, false))).IsWoldShift) :
    ∀ p, M p = pairWoldSubspace T₁ T₂ p :=
  wold_type_pair_isometries_unique
    (doublyTwistedIsometry_of_isDoublyCommuting_pair hT₁ hT₂ hdc)
    hortho hspan hinv₁ hinv₂ hred₁ hred₂ hu₁ hsh₁ hu₂ hsh₂

end WoldTypePairIsometries

/-! ### 3. Concrete Non-Commuting Four-Summand Witness -/

section NonCommutingWitness

private noncomputable abbrev pauliB : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private noncomputable def pauliX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (pauliB 0) (pauliB 1) +
    InnerProductSpace.rankOne ℂ (pauliB 1) (pauliB 0)

private noncomputable def pauliZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (pauliB 0) (pauliB 0) -
    InnerProductSpace.rankOne ℂ (pauliB 1) (pauliB 1)

private lemma pauli_doublyTwistedIsometry_and_noncomm :
    IsDoublyTwistedIsometry pauliX pauliZ ∧ pauliX ∘L pauliX = 1 ∧ pauliZ ∘L pauliZ = 1 ∧
      pauliX ∘L pauliZ ≠ pauliZ ∘L pauliX := by
  have h01 : ⟪pauliB 0, pauliB 1⟫_ℂ = 0 := pauliB.inner_eq_zero (by decide)
  have h10 : ⟪pauliB 1, pauliB 0⟫_ℂ = 0 := pauliB.inner_eq_zero (by decide)
  have h00 : ⟪pauliB 0, pauliB 0⟫_ℂ = 1 := by simp
  have h11 : ⟪pauliB 1, pauliB 1⟫_ℂ = 1 := by simp
  have hdiag : InnerProductSpace.rankOne ℂ (pauliB 0) (pauliB 0) +
      InnerProductSpace.rankOne ℂ (pauliB 1) (pauliB 1) = 1 :=
    ContinuousLinearMap.ext fun x ↦ by
      have hrepr := pauliB.sum_repr' x; rw [Fin.sum_univ_two] at hrepr
      simpa [InnerProductSpace.rankOne_apply] using hrepr
  have hXadj : pauliX† = pauliX := by simp [pauliX, add_comm]
  have hZadj : pauliZ† = pauliZ := by simp [pauliZ]
  have hXX : pauliX ∘L pauliX = 1 := by
    simp only [pauliX, add_comp, comp_add, InnerProductSpace.rankOne_comp_rankOne,
      h01, h10, h00, h11, zero_smul, one_smul, zero_add, add_zero]
    rw [add_comm]; exact hdiag
  have hZZ : pauliZ ∘L pauliZ = 1 := by
    simp only [pauliZ, sub_comp, comp_sub, InnerProductSpace.rankOne_comp_rankOne,
      h01, h10, h00, h11, zero_smul, one_smul, sub_zero, zero_sub, sub_neg_eq_add]
    exact hdiag
  let negOne : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := -1
  have hXZ : pauliX ∘L pauliZ = negOne ∘L pauliZ ∘L pauliX := by
    have hL : pauliX ∘L pauliZ = InnerProductSpace.rankOne ℂ (pauliB 1) (pauliB 0) -
        InnerProductSpace.rankOne ℂ (pauliB 0) (pauliB 1) := by
      simp only [pauliX, pauliZ, add_comp, comp_sub, InnerProductSpace.rankOne_comp_rankOne,
        h01, h10, h00, h11, zero_smul, one_smul]; abel
    have hR : pauliZ ∘L pauliX = InnerProductSpace.rankOne ℂ (pauliB 0) (pauliB 1) -
        InnerProductSpace.rankOne ℂ (pauliB 1) (pauliB 0) := by
      simp only [pauliZ, pauliX, sub_comp, comp_add, InnerProductSpace.rankOne_comp_rankOne,
        h01, h10, h00, h11, zero_smul, one_smul]; abel
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (pauliX ∘L pauliZ) x = -((pauliZ ∘L pauliX) x)
    rw [hL, hR, sub_apply, sub_apply, neg_sub]
  have hneg_u : negOne ∈ unitary _ := by simp [negOne, Unitary.mem_iff]
  have hneg_adj : negOne† = negOne := by
    simp only [negOne, ← star_eq_adjoint, star_neg, star_one]
  have hdt : IsDoublyTwistedWith negOne pauliX pauliZ :=
    ⟨hneg_u, hXZ, by rw [hXadj, hneg_adj]; exact hXZ,
      ContinuousLinearMap.ext fun x ↦ by simp [negOne],
      ContinuousLinearMap.ext fun x ↦ by simp [negOne]⟩
  have hne : pauliX ∘L pauliZ ≠ pauliZ ∘L pauliX := fun heq ↦ by
    have hev := DFunLike.congr_fun heq (pauliB 0)
    have hL0 : (pauliX ∘L pauliZ) (pauliB 0) = pauliB 1 := by
      change pauliX (pauliZ (pauliB 0)) = pauliB 1
      simp only [pauliX, pauliZ, add_apply, sub_apply, InnerProductSpace.rankOne_apply,
        h00, h10, one_smul, zero_smul, sub_zero, zero_add]
    have hR0 : (pauliZ ∘L pauliX) (pauliB 0) = -pauliB 1 := by
      change pauliZ (pauliX (pauliB 0)) = -pauliB 1
      simp only [pauliX, pauliZ, add_apply, sub_apply, InnerProductSpace.rankOne_apply,
        h00, h10, h01, h11, one_smul, zero_smul, zero_add, zero_sub]
    rw [hL0, hR0] at hev
    have hnorm : ‖pauliB 1 + pauliB 1‖ = 0 := by rw [← sub_neg_eq_add, ← hev, sub_self, norm_zero]
    rw [← two_smul ℂ (pauliB 1), norm_smul, pauliB.norm_eq_one 1, mul_one] at hnorm
    norm_num at hnorm
  exact ⟨⟨(isometry_iff_adjoint_comp_self pauliX).mpr (by rw [hXadj]; exact hXX),
      (isometry_iff_adjoint_comp_self pauliZ).mpr (by rw [hZadj]; exact hZZ), _, hdt⟩,
    hXX, hZZ, hne⟩

private lemma ker_adjoint_le_canonicalCnuSubspace_of_isometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : E →L[ℂ] E}
    (hV : Isometry V) : LinearMap.ker (V†).toLinearMap ≤ V.canonicalCnuSubspace := by
  rw [canonicalCnuSubspace_of_isometry hV]
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  refine le_trans ?_
    (le_iSup (fun n : ℕ ↦ (LinearMap.ker (V†).toLinearMap).map (V ^ n).toLinearMap) 0)
  intro x hx; exact Submodule.mem_map.mpr ⟨x, hx, by simp⟩

private lemma withLpProdMap_pow_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (A₁ : E₁ →L[ℂ] E₁) (A₂ : E₂ →L[ℂ] E₂) (m : ℕ) (x₁ : E₁) (x₂ : E₂) :
    ((A₁.withLpProdMap 2 A₂) ^ m) (WithLp.toLp 2 (x₁, x₂)) =
      WithLp.toLp 2 ((A₁ ^ m) x₁, (A₂ ^ m) x₂) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, comp_apply, comp_apply, comp_apply, ih, withLpProdMap_apply]
    rfl

private lemma adjoint_withLpProdMap_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (A₁ : E₁ →L[ℂ] E₁) (A₂ : E₂ →L[ℂ] E₂) :
    (A₁.withLpProdMap 2 A₂)† = (A₁†).withLpProdMap 2 (A₂†) :=
  ((eq_adjoint_iff _ _).mpr fun x y ↦ by simp [WithLp.prod_inner_apply, adjoint_inner_left]).symm

private lemma involution_pow_comp_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : E →L[ℂ] E} (hSS : S ∘L S = 1) (m : ℕ) (x : E) : (S ^ m) ((S ^ m) x) = x := by
  have h1 : (S ^ m) * (S ^ m) = 1 := by
    rw [← (Commute.refl S).mul_pow]; change (S ∘L S) ^ m = 1; rw [hSS, one_pow]
  exact DFunLike.congr_fun h1 x

/-- **Intended-domain non-vacuity witness**: there exist a complex Hilbert space `H` and bounded
operators `T₁ T₂ : H →L[ℂ] H` such that `(T₁, T₂)` is a genuinely non-commuting doubly twisted
isometry (`T₁ ∘L T₂ ≠ T₂ ∘L T₁`, hence also a non-commuting doubly twisted contraction) for which
all four canonical Wold subspaces `pairWoldSubspace T₁ T₂ p` (`p : Bool × Bool`) are
simultaneously nontrivial. -/
theorem exists_noncommuting_doublyTwistedIsometry_all_four_nontrivial :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T₁ T₂ : H →L[ℂ] H), IsDoublyTwistedIsometry T₁ T₂ ∧ T₁ ∘L T₂ ≠ T₂ ∘L T₁ ∧
        ∀ p : Bool × Bool, Nontrivial ↥(pairWoldSubspace T₁ T₂ p) := by
  obtain ⟨hPZ, hXX, hZZ, hPZ_ne⟩ := pauli_doublyTwistedIsometry_and_noncomm
  let I_u : HardySpace Unit ℂ →L[ℂ] HardySpace Unit ℂ := 1
  let S_u := coordShift Unit ℂ ()
  let S₀ := coordShift (Fin 2) ℂ 0; let S₁ := coordShift (Fin 2) ℂ 1
  have hI_adj : I_u† = I_u := by simp only [I_u, ← star_eq_adjoint, star_one]
  have hdt_us : IsDoublyTwistedIsometry I_u S_u :=
    ⟨isometry_id, isometry_coordShift (), 1, isDoublyTwistedWith_one_iff.mpr
      ⟨ContinuousLinearMap.ext fun f ↦ by simp [I_u],
        by rw [hI_adj]; exact ContinuousLinearMap.ext fun f ↦ by simp [I_u]⟩⟩
  have hdt_ss : IsDoublyTwistedIsometry S₀ S₁ :=
    ⟨isometry_coordShift 0, isometry_coordShift 1, 1, isDoublyTwistedWith_one_iff.mpr
      ⟨coordShift_comm 0 1, coordShift_doublyCommuting (by decide : (1 : Fin 2) ≠ 0)⟩⟩
  let A_L := pauliX.withLpProdMap 2 I_u; let B_L := pauliZ.withLpProdMap 2 S_u
  let A_R := S_u.withLpProdMap 2 S₀; let B_R := I_u.withLpProdMap 2 S₁
  let T₁ := A_L.withLpProdMap 2 A_R; let T₂ := B_L.withLpProdMap 2 B_R
  have hT_iso : IsDoublyTwistedIsometry T₁ T₂ :=
    (hPZ.withLpProdMap hdt_us).withLpProdMap (hdt_us.symm.withLpProdMap hdt_ss)
  have hnoncomm : T₁ ∘L T₂ ≠ T₂ ∘L T₁ := fun heq ↦ hPZ_ne <| ContinuousLinearMap.ext fun v ↦ by
    have hev := DFunLike.congr_fun heq
      (WithLp.toLp 2 (WithLp.toLp 2 (v, 0), WithLp.toLp 2 (0, 0)))
    simpa [T₁, T₂, A_L, B_L, A_R, B_R, withLpProdMap_apply] using
      congrArg (fun z ↦ (WithLp.ofLp (WithLp.ofLp z).1).1) hev
  have hadj₁ : T₁† =
      ((pauliX†).withLpProdMap 2 I_u).withLpProdMap 2 ((S_u†).withLpProdMap 2 (S₀†)) := by
    simp only [T₁, A_L, A_R, adjoint_withLpProdMap_eq, hI_adj]
  have hadj₂ : T₂† =
      ((pauliZ†).withLpProdMap 2 (S_u†)).withLpProdMap 2 (I_u.withLpProdMap 2 (S₁†)) := by
    simp only [T₂, B_L, B_R, adjoint_withLpProdMap_eq, hI_adj]
  let c_u := constVec Unit (1 : ℂ); let c_2 := constVec (Fin 2) (1 : ℂ); let e₀ := pauliB 0
  have hSu_c : (S_u†) c_u = 0 := by simp [S_u, c_u, constVec_def, coordShift_adjoint_monomialVec]
  have hS0_c : (S₀†) c_2 = 0 := by simp [S₀, c_2, constVec_def, coordShift_adjoint_monomialVec]
  have hS1_c : (S₁†) c_2 = 0 := by simp [S₁, c_2, constVec_def, coordShift_adjoint_monomialVec]
  have hcu_ne : c_u ≠ 0 := by simp [c_u, constVec_def]
  have hc2_ne : c_2 ≠ 0 := by simp [c_2, constVec_def]
  have he0_ne : e₀ ≠ 0 := pauliB.orthonormal.ne_zero 0
  let W := WithLp 2 (WithLp 2 (EuclideanSpace ℂ (Fin 2) × HardySpace Unit ℂ) ×
    WithLp 2 (HardySpace Unit ℂ × HardySpace (Fin 2) ℂ))
  refine ⟨W, inferInstance, inferInstance, inferInstance, T₁, T₂, hT_iso, hnoncomm, ?_⟩
  rintro ⟨_ | _, _ | _⟩
  · let w : W := WithLp.toLp 2 (WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, c_2))
    refine ⟨⟨w, ?_⟩, 0, fun h ↦ hc2_ne
      (by simpa [w] using congrArg (fun z ↦ (WithLp.ofLp (WithLp.ofLp z.1).2).2) h)⟩
    rw [pairWoldSubspace_false_false, pairSubspaceCnuCnu_def]
    refine ⟨ker_adjoint_le_canonicalCnuSubspace_of_isometry hT_iso.1 ?_,
      ker_adjoint_le_canonicalCnuSubspace_of_isometry hT_iso.2.1 ?_⟩
    · change (T₁†) w = 0; simp [w, hadj₁, I_u, withLpProdMap_apply, hS0_c]
    · change (T₂†) w = 0; simp [w, hadj₂, I_u, withLpProdMap_apply, hS1_c]
  · let w : W := WithLp.toLp 2 (WithLp.toLp 2 (0, 0), WithLp.toLp 2 (c_u, 0))
    refine ⟨⟨w, ?_⟩, 0, fun h ↦ hcu_ne
      (by simpa [w] using congrArg (fun z ↦ (WithLp.ofLp (WithLp.ofLp z.1).2).1) h)⟩
    rw [pairWoldSubspace_false_true, pairSubspaceCnuU_def, Submodule.mem_inf]
    refine ⟨ker_adjoint_le_canonicalCnuSubspace_of_isometry hT_iso.1 ?_, ?_⟩
    · change (T₁†) w = 0; simp [w, hadj₁, I_u, withLpProdMap_apply, hSu_c]
    · rw [canonicalUnitarySubspace_of_isometry hT_iso.2.1, Submodule.mem_iInf]
      intro m; refine ⟨w, ?_⟩; change (T₂ ^ m) w = w
      simp [w, T₂, B_L, B_R, I_u, withLpProdMap_pow_apply]
  · let w : W := WithLp.toLp 2 (WithLp.toLp 2 (0, c_u), WithLp.toLp 2 (0, 0))
    refine ⟨⟨w, ?_⟩, 0, fun h ↦ hcu_ne
      (by simpa [w] using congrArg (fun z ↦ (WithLp.ofLp (WithLp.ofLp z.1).1).2) h)⟩
    rw [pairWoldSubspace_true_false, pairSubspaceUCnu_def, Submodule.mem_inf]
    refine ⟨?_, ker_adjoint_le_canonicalCnuSubspace_of_isometry hT_iso.2.1 ?_⟩
    · rw [canonicalUnitarySubspace_of_isometry hT_iso.1, Submodule.mem_iInf]
      intro m; refine ⟨w, ?_⟩; change (T₁ ^ m) w = w
      simp [w, T₁, A_L, A_R, I_u, withLpProdMap_pow_apply]
    · change (T₂†) w = 0; simp [w, hadj₂, I_u, withLpProdMap_apply, hSu_c]
  · let w : W := WithLp.toLp 2 (WithLp.toLp 2 (e₀, 0), WithLp.toLp 2 (0, 0))
    refine ⟨⟨w, ?_⟩, 0, fun h ↦ he0_ne
      (by simpa [w] using congrArg (fun z ↦ (WithLp.ofLp (WithLp.ofLp z.1).1).1) h)⟩
    rw [pairWoldSubspace_true_true, pairSubspaceUU_def, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [canonicalUnitarySubspace_of_isometry hT_iso.1, Submodule.mem_iInf]; intro m
      refine ⟨(WithLp.toLp 2 (WithLp.toLp 2 ((pauliX ^ m) e₀, 0), WithLp.toLp 2 (0, 0)) : W), ?_⟩
      change (T₁ ^ m) _ = w
      simp [w, T₁, A_L, A_R, I_u, withLpProdMap_pow_apply, involution_pow_comp_pow hXX m e₀]
    · rw [canonicalUnitarySubspace_of_isometry hT_iso.2.1, Submodule.mem_iInf]; intro m
      refine ⟨(WithLp.toLp 2 (WithLp.toLp 2 ((pauliZ ^ m) e₀, 0), WithLp.toLp 2 (0, 0)) : W), ?_⟩
      change (T₂ ^ m) _ = w
      simp [w, T₂, B_L, B_R, I_u, withLpProdMap_pow_apply, involution_pow_comp_pow hZZ m e₀]

end NonCommutingWitness

end Papers.arxiv_2207_02115
