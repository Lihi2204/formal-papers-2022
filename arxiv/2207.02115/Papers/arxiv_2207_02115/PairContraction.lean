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

/-!
# Wold-Type Decomposition for Pairs of Doubly Twisted Contractions (`arXiv:2207.02115`, §§1, 3)

Formalization of Słociński's doubly commuting pair decomposition (Section 1, lines 246–258),
cross-operator canonical-subspace reduction (Section 3, lines 835–861), and the four-fold
Wold-type canonical decomposition for pairs of doubly twisted contractions (Section 3,
lines 866–956) of Satyabrata Majee and Amit Maji, *Wold-type decomposition for
$\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.02115».IsDoublyTwisted.isReducing_canonicalUnitarySubspace_fst`,
  `Papers.«arxiv-2207.02115».IsDoublyTwisted.isReducing_canonicalCnuSubspace_fst`,
  `Papers.«arxiv-2207.02115».doublyTwisted_canonicalDecomposition_reduces_snd`.
* `Papers.«arxiv-2207.02115».pairSubspaceUU`, `Papers.«arxiv-2207.02115».pairSubspaceUCnu`,
  `Papers.«arxiv-2207.02115».pairSubspaceCnuU`, `Papers.«arxiv-2207.02115».pairSubspaceCnuCnu`,
  `Papers.«arxiv-2207.02115».pairWoldSubspace`.
* `Papers.«arxiv-2207.02115».pairSubspaceUU_eq_iInf_ker_restrict`,
  `Papers.«arxiv-2207.02115».pairSubspaceUCnu_eq_topologicalClosure_iSup`,
  `Papers.«arxiv-2207.02115».pairSubspaceCnuU_eq_iInf_ker_restrict`,
  `Papers.«arxiv-2207.02115».pairSubspaceCnuCnu_eq_topologicalClosure_iSup`.
* `Papers.«arxiv-2207.02115».wold_type_pair_contractions`,
  `Papers.«arxiv-2207.02115».wold_type_pair_contractions_unique`,
  `Papers.«arxiv-2207.02115».slocinski_doublyCommuting_pair_contractions`,
  `Papers.«arxiv-2207.02115».slocinski_doublyCommuting_pair_contractions_unique`.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 246–258; Section 3,
lines 835–956):
* Section 1 Słociński theorem (lines 246–258):
  `doublyTwistedContraction_of_isDoublyCommuting_pair`,
  `slocinski_doublyCommuting_pair_contractions`,
  `slocinski_doublyCommuting_pair_contractions_unique`.
* `\label{Reduce-subspace-prop1}` (Lemma 3.7, lines 835–861):
  `IsDoublyTwisted.isReducing_canonicalUnitarySubspace_fst`,
  `IsDoublyTwisted.isReducing_canonicalCnuSubspace_fst`,
  `doublyTwisted_canonicalDecomposition_reduces_snd`.
* `\label{Wold-type-pair-contractions}` (Theorem 3.8, lines 866–956):
  `pairSubspaceUU`, `pairSubspaceUCnu`, `pairSubspaceCnuU`, `pairSubspaceCnuCnu`,
  `pairWoldSubspace`, `pairSubspaceUU_eq_iInf_ker_restrict`,
  `pairSubspaceUCnu_eq_topologicalClosure_iSup`, `pairSubspaceCnuU_eq_iInf_ker_restrict`,
  `pairSubspaceCnuCnu_eq_topologicalClosure_iSup`, `wold_type_pair_contractions`,
  `wold_type_pair_contractions_unique`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap OperatorDilation
open scoped InnerProduct InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma opNorm_restrict_le_of_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, T x ∈ M) : ‖T.restrict hM‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← Submodule.norm_coe, coe_restrict_apply]
    exact (T.le_of_opNorm_le hT (x : H)).trans (by rw [one_mul, Submodule.norm_coe])

private lemma isReducing_inf {A : H →L[ℂ] H} {K L : Submodule ℂ H}
    [CompleteSpace K] [CompleteSpace L] (hK_cl : IsClosed (K : Set H))
    (hL_cl : IsClosed (L : Set H)) (hK : K.IsReducing A.toLinearMap)
    (hL : L.IsReducing A.toLinearMap) : (K ⊓ L).IsReducing A.toLinearMap := by
  let _ : CompleteSpace ↥(K ⊓ L) := (hK_cl.inter hL_cl).completeSpace_coe
  obtain ⟨hK₁, hK₂⟩ := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hK
  obtain ⟨hL₁, hL₂⟩ := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hL
  exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨fun x hx ↦ ⟨hK₁ hx.1, hL₁ hx.2⟩, fun x hx ↦ ⟨hK₂ hx.1, hL₂ hx.2⟩⟩

private lemma mem_unitary_restrict_of_le_canonicalUnitarySubspace {T : H →L[ℂ] H}
    {L : Submodule ℂ H} [CompleteSpace L] (hred : L.IsReducing T.toLinearMap)
    (hL : ∀ x ∈ L, T x ∈ L) (hle : L ≤ T.canonicalUnitarySubspace) :
    T.restrict hL ∈ unitary (L →L[ℂ] L) := by
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top, eq_top_iff]
  have hmap := map_canonicalUnitarySubspace_restrict hred hL
  rw [inf_eq_left.mpr hle] at hmap; intro x _
  have hx : (x : H) ∈ (canonicalUnitarySubspace (T.restrict hL)).map L.subtype := by
    rw [hmap]; exact x.2
  rcases hx with ⟨z, hz, hzx⟩; rwa [← Subtype.ext hzx]

private lemma isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) {L : Submodule ℂ H} [CompleteSpace L] (hred : L.IsReducing T.toLinearMap)
    (hL : ∀ x ∈ L, T x ∈ L) (hle : L ≤ T.canonicalCnuSubspace) :
    (T.restrict hL).IsCompletelyNonUnitary := by
  rw [isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
    (opNorm_restrict_le_of_le_one hT hL)]
  have hmap := map_canonicalUnitarySubspace_restrict hred hL
  have hdisj : L ⊓ T.canonicalUnitarySubspace = ⊥ := by
    rw [eq_bot_iff]; refine (inf_le_inf_right _ hle).trans ?_
    rw [canonicalCnuSubspace_def, inf_comm, Submodule.inf_orthogonal_eq_bot]
  rw [hdisj] at hmap; rw [eq_bot_iff]; intro x hx
  have hx0 : (x : H) ∈ (canonicalUnitarySubspace (T.restrict hL)).map L.subtype := ⟨x, hx, rfl⟩
  rw [hmap, Submodule.mem_bot] at hx0; exact Subtype.ext hx0

private lemma le_canonicalUnitarySubspace_of_mem_unitary_restrict {T : H →L[ℂ] H}
    {L : Submodule ℂ H} [CompleteSpace L] (hred : L.IsReducing T.toLinearMap)
    (hL : ∀ x ∈ L, T x ∈ L) (hu : T.restrict hL ∈ unitary (L →L[ℂ] L)) :
    L ≤ T.canonicalUnitarySubspace := by
  have hmap := map_canonicalUnitarySubspace_restrict hred hL
  rw [mem_unitary_iff_canonicalUnitarySubspace_eq_top.mp hu, Submodule.map_top,
    Submodule.range_subtype] at hmap
  exact inf_eq_left.mp hmap.symm

private lemma le_canonicalCnuSubspace_of_isCompletelyNonUnitary_restrict {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) {L : Submodule ℂ H} [CompleteSpace L] (hred : L.IsReducing T.toLinearMap)
    (hL : ∀ x ∈ L, T x ∈ L) (hcnu : (T.restrict hL).IsCompletelyNonUnitary) :
    L ≤ T.canonicalCnuSubspace := by
  have hbot : canonicalUnitarySubspace (T.restrict hL) = ⊥ :=
    (isCompletelyNonUnitary_iff_canonicalUnitarySubspace_eq_bot
      (opNorm_restrict_le_of_le_one hT hL)).mp hcnu
  have htop : canonicalCnuSubspace (T.restrict hL) = ⊤ := by
    rw [canonicalCnuSubspace_def, Submodule.orthogonal_eq_top_iff]; exact hbot
  have hmap := map_canonicalCnuSubspace_restrict hred hL
  rw [htop, Submodule.map_top, Submodule.range_subtype] at hmap
  exact inf_eq_left.mp hmap.symm

private lemma mapsTo_canonicalUnitarySubspace_of_commute {T S : H →L[ℂ] H}
    (hc1 : ∀ m : ℕ, Commute S (((T†) ^ m) ∘L (T ^ m)))
    (hc2 : ∀ m : ℕ, Commute S ((T ^ m) ∘L ((T†) ^ m))) :
    ∀ x ∈ T.canonicalUnitarySubspace, S x ∈ T.canonicalUnitarySubspace := by
  intro x hx; rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx ⊢; intro m
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp (hx m)
  rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, comp_apply,
    sub_eq_zero] at hx1 hx2
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self]
    have h1 := DFunLike.congr_fun (hc1 m).eq x
    simp only [ContinuousLinearMap.mul_def, comp_apply] at h1 ⊢; rw [← h1, ← hx1, sub_self]
  · rw [LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self]
    have h2 := DFunLike.congr_fun (hc2 m).eq x
    simp only [ContinuousLinearMap.mul_def, comp_apply] at h2 ⊢; rw [← h2, ← hx2, sub_self]

end Helpers

/-! ### 1. Cross-Operator Reduction of Canonical Subspaces -/

section CanonicalReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a doubly twisted pair `(T₁, T₂)`, `T₁.canonicalUnitarySubspace` is `T₂`-invariant. -/
theorem IsDoublyTwisted.mapsTo_canonicalUnitarySubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₁.canonicalUnitarySubspace, T₂ x ∈ T₁.canonicalUnitarySubspace := by
  have hT' := isTwistedTuple_fin_two_iff.mpr hT
  exact mapsTo_canonicalUnitarySubspace_of_commute
    (fun m ↦ by simpa using hT'.commute_adjoint_pow_comp_pow (by decide : (1 : Fin 2) ≠ 0) m)
    (fun m ↦ by simpa using hT'.commute_pow_comp_adjoint_pow (by decide : (1 : Fin 2) ≠ 0) m)

/-- For a doubly twisted pair `(T₁, T₂)`, `T₁.canonicalUnitarySubspace` is `T₂†`-invariant. -/
theorem IsDoublyTwisted.mapsTo_adjoint_canonicalUnitarySubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₁.canonicalUnitarySubspace, (T₂†) x ∈ T₁.canonicalUnitarySubspace := by
  have hT' := isTwistedTuple_fin_two_iff.mpr hT
  exact mapsTo_canonicalUnitarySubspace_of_commute
    (fun m ↦ by
      simpa using hT'.adjoint_commute_adjoint_pow_comp_pow (by decide : (1 : Fin 2) ≠ 0) m)
    (fun m ↦ by
      simpa using hT'.adjoint_commute_pow_comp_adjoint_pow (by decide : (1 : Fin 2) ≠ 0) m)

/-- For any doubly twisted pair `(T₁, T₂)`, `T₁.canonicalUnitarySubspace` reduces `T₂`. -/
theorem IsDoublyTwisted.isReducing_canonicalUnitarySubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) : (T₁.canonicalUnitarySubspace).IsReducing T₂.toLinearMap :=
  ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨hT.mapsTo_canonicalUnitarySubspace_fst, hT.mapsTo_adjoint_canonicalUnitarySubspace_fst⟩

/-- For any doubly twisted pair `(T₁, T₂)`, `T₁.canonicalCnuSubspace` reduces `T₂`. -/
theorem IsDoublyTwisted.isReducing_canonicalCnuSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) : (T₁.canonicalCnuSubspace).IsReducing T₂.toLinearMap := by
  rw [canonicalCnuSubspace_def, Submodule.isReducing_orthogonal_iff]
  exact hT.isReducing_canonicalUnitarySubspace_fst

/-- For a doubly twisted pair `(T₁, T₂)`, `T₁.canonicalCnuSubspace` is `T₂`-invariant. -/
theorem IsDoublyTwisted.mapsTo_canonicalCnuSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₁.canonicalCnuSubspace, T₂ x ∈ T₁.canonicalCnuSubspace :=
  hT.isReducing_canonicalCnuSubspace_fst.mem_invtSubmodule

/-- For a doubly twisted pair `(T₁, T₂)`, `T₁.canonicalCnuSubspace` is `T₂†`-invariant. -/
theorem IsDoublyTwisted.mapsTo_adjoint_canonicalCnuSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₁.canonicalCnuSubspace, (T₂†) x ∈ T₁.canonicalCnuSubspace :=
  (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
    hT.isReducing_canonicalCnuSubspace_fst).2

/-- For a doubly twisted pair `(T₁, T₂)`, `T₂.canonicalUnitarySubspace` is `T₁`-invariant. -/
theorem IsDoublyTwisted.mapsTo_canonicalUnitarySubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₂.canonicalUnitarySubspace, T₁ x ∈ T₂.canonicalUnitarySubspace :=
  hT.symm.mapsTo_canonicalUnitarySubspace_fst

/-- For a doubly twisted pair `(T₁, T₂)`, `T₂.canonicalUnitarySubspace` is `T₁†`-invariant. -/
theorem IsDoublyTwisted.mapsTo_adjoint_canonicalUnitarySubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₂.canonicalUnitarySubspace, (T₁†) x ∈ T₂.canonicalUnitarySubspace :=
  hT.symm.mapsTo_adjoint_canonicalUnitarySubspace_fst

/-- For any doubly twisted pair `(T₁, T₂)`, `T₂.canonicalUnitarySubspace` reduces `T₁`. -/
theorem IsDoublyTwisted.isReducing_canonicalUnitarySubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) : (T₂.canonicalUnitarySubspace).IsReducing T₁.toLinearMap :=
  hT.symm.isReducing_canonicalUnitarySubspace_fst

/-- For any doubly twisted pair `(T₁, T₂)`, `T₂.canonicalCnuSubspace` reduces `T₁`. -/
theorem IsDoublyTwisted.isReducing_canonicalCnuSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) : (T₂.canonicalCnuSubspace).IsReducing T₁.toLinearMap :=
  hT.symm.isReducing_canonicalCnuSubspace_fst

/-- For a doubly twisted pair `(T₁, T₂)`, `T₂.canonicalCnuSubspace` is `T₁`-invariant. -/
theorem IsDoublyTwisted.mapsTo_canonicalCnuSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₂.canonicalCnuSubspace, T₁ x ∈ T₂.canonicalCnuSubspace :=
  hT.symm.mapsTo_canonicalCnuSubspace_fst

/-- For a doubly twisted pair `(T₁, T₂)`, `T₂.canonicalCnuSubspace` is `T₁†`-invariant. -/
theorem IsDoublyTwisted.mapsTo_adjoint_canonicalCnuSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    ∀ x ∈ T₂.canonicalCnuSubspace, (T₁†) x ∈ T₂.canonicalCnuSubspace :=
  hT.symm.mapsTo_adjoint_canonicalCnuSubspace_fst

/-- If `(T₁, T₂)` is a doubly twisted pair and `T₁` is a contraction (`‖T₁‖ ≤ 1`), then the
canonical decomposition `H = T₁.canonicalUnitarySubspace ⊕ T₁.canonicalCnuSubspace` into unitary
and completely non-unitary parts of `T₁` also reduces `T₂`. -/
theorem doublyTwisted_canonicalDecomposition_reduces_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) (hT₁ : ‖T₁‖ ≤ 1) :
    IsHilbertSum ℂ
        (fun b : Bool ↦ ↥(cond b T₁.canonicalUnitarySubspace T₁.canonicalCnuSubspace))
        (fun b ↦ (cond b T₁.canonicalUnitarySubspace T₁.canonicalCnuSubspace).subtypeₗᵢ) ∧
      ((T₁.canonicalUnitarySubspace).IsReducing T₁.toLinearMap ∧
        (T₁.canonicalCnuSubspace).IsReducing T₁.toLinearMap) ∧
      T₁.restrict (mapsTo_canonicalUnitarySubspace hT₁) ∈
        unitary (T₁.canonicalUnitarySubspace →L[ℂ] T₁.canonicalUnitarySubspace) ∧
      (T₁.restrict (mapsTo_canonicalCnuSubspace hT₁)).IsCompletelyNonUnitary ∧
      (T₁.canonicalUnitarySubspace).IsReducing T₂.toLinearMap ∧
      (T₁.canonicalCnuSubspace).IsReducing T₂.toLinearMap :=
  ⟨isHilbertSum_canonicalDecomposition T₁,
    ⟨canonicalUnitarySubspace_isReducing hT₁, canonicalCnuSubspace_isReducing hT₁⟩,
    mem_unitary_restrict_canonicalUnitarySubspace hT₁,
    isCompletelyNonUnitary_restrict_canonicalCnuSubspace hT₁,
    hT.isReducing_canonicalUnitarySubspace_fst, hT.isReducing_canonicalCnuSubspace_fst⟩

end CanonicalReduction

/-! ### 2. Four Canonical Subspaces and Explicit Restricted-Defect Formulas -/

section FourCanonicalSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Joint unitary-unitary canonical subspace `H_{uu} := H_u(T₁) ⊓ H_u(T₂)` of `(T₁, T₂)`. -/
noncomputable def pairSubspaceUU (T₁ T₂ : H →L[ℂ] H) : Submodule ℂ H :=
  T₁.canonicalUnitarySubspace ⊓ T₂.canonicalUnitarySubspace

theorem pairSubspaceUU_def (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceUU T₁ T₂ = T₁.canonicalUnitarySubspace ⊓ T₂.canonicalUnitarySubspace := by rfl

/-- Unitary–c.n.u. canonical subspace `H_{u, ¬u} := H_u(T₁) ⊓ H_{¬u}(T₂)` of `(T₁, T₂)`. -/
noncomputable def pairSubspaceUCnu (T₁ T₂ : H →L[ℂ] H) : Submodule ℂ H :=
  T₁.canonicalUnitarySubspace ⊓ T₂.canonicalCnuSubspace

theorem pairSubspaceUCnu_def (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceUCnu T₁ T₂ = T₁.canonicalUnitarySubspace ⊓ T₂.canonicalCnuSubspace := by rfl

/-- C.n.u.–unitary canonical subspace `H_{¬u, u} := H_{¬u}(T₁) ⊓ H_u(T₂)` of `(T₁, T₂)`. -/
noncomputable def pairSubspaceCnuU (T₁ T₂ : H →L[ℂ] H) : Submodule ℂ H :=
  T₁.canonicalCnuSubspace ⊓ T₂.canonicalUnitarySubspace

theorem pairSubspaceCnuU_def (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceCnuU T₁ T₂ = T₁.canonicalCnuSubspace ⊓ T₂.canonicalUnitarySubspace := by rfl

/-- Joint c.n.u.–c.n.u. canonical subspace `H_{¬u, ¬u} := H_{¬u}(T₁) ⊓ H_{¬u}(T₂)`. -/
noncomputable def pairSubspaceCnuCnu (T₁ T₂ : H →L[ℂ] H) : Submodule ℂ H :=
  T₁.canonicalCnuSubspace ⊓ T₂.canonicalCnuSubspace

theorem pairSubspaceCnuCnu_def (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceCnuCnu T₁ T₂ = T₁.canonicalCnuSubspace ⊓ T₂.canonicalCnuSubspace := by rfl

/-- `Bool × Bool`-indexed family of the four canonical Wold-type subspaces of `(T₁, T₂)`, where
`true` selects the unitary subspace and `false` selects the completely non-unitary subspace. -/
noncomputable def pairWoldSubspace (T₁ T₂ : H →L[ℂ] H) : Bool × Bool → Submodule ℂ H
  | (true, true) => pairSubspaceUU T₁ T₂
  | (true, false) => pairSubspaceUCnu T₁ T₂
  | (false, true) => pairSubspaceCnuU T₁ T₂
  | (false, false) => pairSubspaceCnuCnu T₁ T₂

theorem pairWoldSubspace_def (T₁ T₂ : H →L[ℂ] H) (p : Bool × Bool) :
    pairWoldSubspace T₁ T₂ p =
      match p with
      | (true, true) => pairSubspaceUU T₁ T₂
      | (true, false) => pairSubspaceUCnu T₁ T₂
      | (false, true) => pairSubspaceCnuU T₁ T₂
      | (false, false) => pairSubspaceCnuCnu T₁ T₂ := by rfl

@[simp] theorem pairWoldSubspace_true_true (T₁ T₂ : H →L[ℂ] H) :
    pairWoldSubspace T₁ T₂ (true, true) = pairSubspaceUU T₁ T₂ := by rfl

@[simp] theorem pairWoldSubspace_true_false (T₁ T₂ : H →L[ℂ] H) :
    pairWoldSubspace T₁ T₂ (true, false) = pairSubspaceUCnu T₁ T₂ := by rfl

@[simp] theorem pairWoldSubspace_false_true (T₁ T₂ : H →L[ℂ] H) :
    pairWoldSubspace T₁ T₂ (false, true) = pairSubspaceCnuU T₁ T₂ := by rfl

@[simp] theorem pairWoldSubspace_false_false (T₁ T₂ : H →L[ℂ] H) :
    pairWoldSubspace T₁ T₂ (false, false) = pairSubspaceCnuCnu T₁ T₂ := by rfl

/-- Swap symmetry of `pairSubspaceUU`. -/
theorem pairSubspaceUU_comm (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceUU T₁ T₂ = pairSubspaceUU T₂ T₁ := inf_comm _ _

/-- Swapping `(T₁, T₂)` exchanges `pairSubspaceUCnu` and `pairSubspaceCnuU`. -/
theorem pairSubspaceCnuU_eq_swap (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceCnuU T₁ T₂ = pairSubspaceUCnu T₂ T₁ := inf_comm _ _

/-- Swapping `(T₁, T₂)` exchanges `pairSubspaceUCnu` and `pairSubspaceCnuU`. -/
theorem pairSubspaceUCnu_eq_swap (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceUCnu T₁ T₂ = pairSubspaceCnuU T₂ T₁ := inf_comm _ _

/-- Swap symmetry of `pairSubspaceCnuCnu`. -/
theorem pairSubspaceCnuCnu_comm (T₁ T₂ : H →L[ℂ] H) :
    pairSubspaceCnuCnu T₁ T₂ = pairSubspaceCnuCnu T₂ T₁ := inf_comm _ _

/-- Swapping `(T₁, T₂)` in `pairWoldSubspace` swaps the `Bool × Bool` coordinates. -/
theorem pairWoldSubspace_swap (T₁ T₂ : H →L[ℂ] H) (p : Bool × Bool) :
    pairWoldSubspace T₂ T₁ p = pairWoldSubspace T₁ T₂ p.swap := by
  rcases p with ⟨_ | _, _ | _⟩ <;> exact inf_comm _ _

/-- `pairSubspaceUU T₁ T₂` is a closed subspace of `H`. -/
theorem pairSubspaceUU_isClosed (T₁ T₂ : H →L[ℂ] H) : IsClosed (pairSubspaceUU T₁ T₂ : Set H) :=
  (isClosed_canonicalUnitarySubspace T₁).inter (isClosed_canonicalUnitarySubspace T₂)

/-- `pairSubspaceUCnu T₁ T₂` is a closed subspace of `H`. -/
theorem pairSubspaceUCnu_isClosed (T₁ T₂ : H →L[ℂ] H) :
    IsClosed (pairSubspaceUCnu T₁ T₂ : Set H) :=
  (isClosed_canonicalUnitarySubspace T₁).inter (isClosed_canonicalCnuSubspace T₂)

/-- `pairSubspaceCnuU T₁ T₂` is a closed subspace of `H`. -/
theorem pairSubspaceCnuU_isClosed (T₁ T₂ : H →L[ℂ] H) :
    IsClosed (pairSubspaceCnuU T₁ T₂ : Set H) :=
  (isClosed_canonicalCnuSubspace T₁).inter (isClosed_canonicalUnitarySubspace T₂)

/-- `pairSubspaceCnuCnu T₁ T₂` is a closed subspace of `H`. -/
theorem pairSubspaceCnuCnu_isClosed (T₁ T₂ : H →L[ℂ] H) :
    IsClosed (pairSubspaceCnuCnu T₁ T₂ : Set H) :=
  (isClosed_canonicalCnuSubspace T₁).inter (isClosed_canonicalCnuSubspace T₂)

/-- Each of the four canonical Wold-type subspaces `pairWoldSubspace T₁ T₂ p` is closed. -/
theorem pairWoldSubspace_isClosed (T₁ T₂ : H →L[ℂ] H) (p : Bool × Bool) :
    IsClosed (pairWoldSubspace T₁ T₂ p : Set H) := by
  rcases p with ⟨_ | _, _ | _⟩
  · exact pairSubspaceCnuCnu_isClosed T₁ T₂
  · exact pairSubspaceCnuU_isClosed T₁ T₂
  · exact pairSubspaceUCnu_isClosed T₁ T₂
  · exact pairSubspaceUU_isClosed T₁ T₂

instance pairSubspaceUU_completeSpace (T₁ T₂ : H →L[ℂ] H) :
    CompleteSpace ↥(pairSubspaceUU T₁ T₂) := (pairSubspaceUU_isClosed T₁ T₂).completeSpace_coe

instance pairSubspaceUCnu_completeSpace (T₁ T₂ : H →L[ℂ] H) :
    CompleteSpace ↥(pairSubspaceUCnu T₁ T₂) := (pairSubspaceUCnu_isClosed T₁ T₂).completeSpace_coe

instance pairSubspaceCnuU_completeSpace (T₁ T₂ : H →L[ℂ] H) :
    CompleteSpace ↥(pairSubspaceCnuU T₁ T₂) := (pairSubspaceCnuU_isClosed T₁ T₂).completeSpace_coe

instance pairSubspaceCnuCnu_completeSpace (T₁ T₂ : H →L[ℂ] H) :
    CompleteSpace ↥(pairSubspaceCnuCnu T₁ T₂) :=
  (pairSubspaceCnuCnu_isClosed T₁ T₂).completeSpace_coe

instance pairWoldSubspace_completeSpace (T₁ T₂ : H →L[ℂ] H) (p : Bool × Bool) :
    CompleteSpace ↥(pairWoldSubspace T₁ T₂ p) :=
  (pairWoldSubspace_isClosed T₁ T₂ p).completeSpace_coe

private lemma pairWoldSubspace_le_fst (T₁ T₂ : H →L[ℂ] H) (b₁ b₂ : Bool) :
    pairWoldSubspace T₁ T₂ (b₁, b₂) ≤
      cond b₁ T₁.canonicalUnitarySubspace T₁.canonicalCnuSubspace := by
  cases b₁ <;> cases b₂ <;> exact inf_le_left

private lemma pairWoldSubspace_le_snd (T₁ T₂ : H →L[ℂ] H) (b₁ b₂ : Bool) :
    pairWoldSubspace T₁ T₂ (b₁, b₂) ≤
      cond b₂ T₂.canonicalUnitarySubspace T₂.canonicalCnuSubspace := by
  cases b₁ <;> cases b₂ <;> exact inf_le_right

/-- The four canonical subspaces `pairWoldSubspace T₁ T₂ p` (`p : Bool × Bool`) are pairwise
orthogonal for any pair of bounded operators `(T₁, T₂)`. -/
theorem pairWoldSubspace_orthogonalFamily (T₁ T₂ : H →L[ℂ] H) :
    OrthogonalFamily ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
      (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) := by
  intro p q hpq x y; rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  by_cases h1 : p₁ = q₁
  · subst h1; have h2 : p₂ ≠ q₂ := fun h2 ↦ hpq (Prod.ext rfl h2)
    have hx := pairWoldSubspace_le_snd T₁ T₂ p₁ p₂ x.2
    have hy := pairWoldSubspace_le_snd T₁ T₂ p₁ q₂ y.2
    cases p₂ <;> cases q₂
    · exact absurd rfl h2
    · rw [canonicalCnuSubspace_def] at hx; exact inner_eq_zero_symm.mp (hx y.1 hy)
    · rw [canonicalCnuSubspace_def] at hy; exact hy x.1 hx
    · exact absurd rfl h2
  · have hx := pairWoldSubspace_le_fst T₁ T₂ p₁ p₂ x.2
    have hy := pairWoldSubspace_le_fst T₁ T₂ q₁ q₂ y.2
    cases p₁ <;> cases q₁
    · exact absurd rfl h1
    · rw [canonicalCnuSubspace_def] at hx; exact inner_eq_zero_symm.mp (hx y.1 hy)
    · rw [canonicalCnuSubspace_def] at hy; exact hy x.1 hx
    · exact absurd rfl h1

/-- Embedded unitary subspace of `T₂|_{H_u(T₁)}` equals `pairSubspaceUU T₁ T₂`. -/
theorem pairSubspaceUU_eq_map_canonicalUnitarySubspace_restrict {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUU T₁ T₂ =
      (canonicalUnitarySubspace (T₂.restrict hT.mapsTo_canonicalUnitarySubspace_fst)).map
        (T₁.canonicalUnitarySubspace).subtype :=
  (map_canonicalUnitarySubspace_restrict hT.isReducing_canonicalUnitarySubspace_fst
    hT.mapsTo_canonicalUnitarySubspace_fst).symm

/-- Embedded c.n.u. subspace of `T₂|_{H_u(T₁)}` equals `pairSubspaceUCnu T₁ T₂`. -/
theorem pairSubspaceUCnu_eq_map_canonicalCnuSubspace_restrict {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUCnu T₁ T₂ =
      (canonicalCnuSubspace (T₂.restrict hT.mapsTo_canonicalUnitarySubspace_fst)).map
        (T₁.canonicalUnitarySubspace).subtype :=
  (map_canonicalCnuSubspace_restrict hT.isReducing_canonicalUnitarySubspace_fst
    hT.mapsTo_canonicalUnitarySubspace_fst).symm

/-- Embedded unitary subspace of `T₂|_{H_{¬u}(T₁)}` equals `pairSubspaceCnuU T₁ T₂`. -/
theorem pairSubspaceCnuU_eq_map_canonicalUnitarySubspace_restrict {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceCnuU T₁ T₂ =
      (canonicalUnitarySubspace (T₂.restrict hT.mapsTo_canonicalCnuSubspace_fst)).map
        (T₁.canonicalCnuSubspace).subtype :=
  (map_canonicalUnitarySubspace_restrict hT.isReducing_canonicalCnuSubspace_fst
    hT.mapsTo_canonicalCnuSubspace_fst).symm

/-- Embedded c.n.u. subspace of `T₂|_{H_{¬u}(T₁)}` equals `pairSubspaceCnuCnu T₁ T₂`. -/
theorem pairSubspaceCnuCnu_eq_map_canonicalCnuSubspace_restrict {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceCnuCnu T₁ T₂ =
      (canonicalCnuSubspace (T₂.restrict hT.mapsTo_canonicalCnuSubspace_fst)).map
        (T₁.canonicalCnuSubspace).subtype :=
  (map_canonicalCnuSubspace_restrict hT.isReducing_canonicalCnuSubspace_fst
    hT.mapsTo_canonicalCnuSubspace_fst).symm

/-- Explicit restricted-kernel intersection formula for `pairSubspaceUU T₁ T₂`:
`H_{uu} = ⨅ m₂, ker ((1 - T₂†^{m₂} T₂^{m₂})|_{H_u(T₁)}) ⊓
  ker ((1 - T₂^{m₂} T₂†^{m₂})|_{H_u(T₁)})`. -/
theorem pairSubspaceUU_eq_iInf_ker_restrict {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUU T₁ T₂ = ⨅ m₂ : ℕ,
      (LinearMap.ker ((1 - ((T₂†) ^ m₂) ∘L (T₂ ^ m₂)) ∘L
          (T₁.canonicalUnitarySubspace).subtypeL).toLinearMap).map
        (T₁.canonicalUnitarySubspace).subtype ⊓
      (LinearMap.ker ((1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) ∘L
          (T₁.canonicalUnitarySubspace).subtypeL).toLinearMap).map
        (T₁.canonicalUnitarySubspace).subtype :=
  (pairSubspaceUU_eq_map_canonicalUnitarySubspace_restrict hT).trans
    (map_canonicalUnitarySubspace_restrict_eq_iInf hT.isReducing_canonicalUnitarySubspace_fst
      hT.mapsTo_canonicalUnitarySubspace_fst)

/-- Explicit closed-span defect image formula for `pairSubspaceUCnu T₁ T₂`:
`H_{u, ¬u} = ⨆ m₂, ((1 - T₂†^{m₂} T₂^{m₂}) H_u(T₁) ⊔ (1 - T₂^{m₂} T₂†^{m₂}) H_u(T₁))` (closed). -/
theorem pairSubspaceUCnu_eq_topologicalClosure_iSup {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUCnu T₁ T₂ = (⨆ m₂ : ℕ,
      (T₁.canonicalUnitarySubspace).map (1 - ((T₂†) ^ m₂) ∘L (T₂ ^ m₂)).toLinearMap ⊔
        (T₁.canonicalUnitarySubspace).map
          (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap).topologicalClosure :=
  (pairSubspaceUCnu_eq_map_canonicalCnuSubspace_restrict hT).trans
    (map_canonicalCnuSubspace_restrict_eq_topologicalClosure
      hT.isReducing_canonicalUnitarySubspace_fst hT.mapsTo_canonicalUnitarySubspace_fst)

/-- Explicit restricted-kernel intersection formula for `pairSubspaceCnuU T₁ T₂`:
`H_{¬u, u} = ⨅ m₂, ker ((1 - T₂†^{m₂} T₂^{m₂})|_{H_{¬u}(T₁)}) ⊓
  ker ((1 - T₂^{m₂} T₂†^{m₂})|_{H_{¬u}(T₁)})`. -/
theorem pairSubspaceCnuU_eq_iInf_ker_restrict {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceCnuU T₁ T₂ = ⨅ m₂ : ℕ,
      (LinearMap.ker ((1 - ((T₂†) ^ m₂) ∘L (T₂ ^ m₂)) ∘L
          (T₁.canonicalCnuSubspace).subtypeL).toLinearMap).map
        (T₁.canonicalCnuSubspace).subtype ⊓
      (LinearMap.ker ((1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)) ∘L
          (T₁.canonicalCnuSubspace).subtypeL).toLinearMap).map
        (T₁.canonicalCnuSubspace).subtype :=
  (pairSubspaceCnuU_eq_map_canonicalUnitarySubspace_restrict hT).trans
    (map_canonicalUnitarySubspace_restrict_eq_iInf hT.isReducing_canonicalCnuSubspace_fst
      hT.mapsTo_canonicalCnuSubspace_fst)

/-- Explicit closed-span defect image formula for `pairSubspaceCnuCnu T₁ T₂`:
`H_{¬u, ¬u} = ⨆ m₂, ((1 - T₂†^{m₂} T₂^{m₂}) H_{¬u}(T₁) ⊔ (1 - T₂^{m₂} T₂†^{m₂}) H_{¬u}(T₁))`
(closed). -/
theorem pairSubspaceCnuCnu_eq_topologicalClosure_iSup {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceCnuCnu T₁ T₂ = (⨆ m₂ : ℕ,
      (T₁.canonicalCnuSubspace).map (1 - ((T₂†) ^ m₂) ∘L (T₂ ^ m₂)).toLinearMap ⊔
        (T₁.canonicalCnuSubspace).map
          (1 - (T₂ ^ m₂) ∘L ((T₂†) ^ m₂)).toLinearMap).topologicalClosure :=
  (pairSubspaceCnuCnu_eq_map_canonicalCnuSubspace_restrict hT).trans
    (map_canonicalCnuSubspace_restrict_eq_topologicalClosure
      hT.isReducing_canonicalCnuSubspace_fst hT.mapsTo_canonicalCnuSubspace_fst)

/-- For a doubly twisted pair `(T₁, T₂)`, `H_{uu} ⊔ H_{u, ¬u} = H_u(T₁)`. -/
theorem pairSubspaceUU_sup_pairSubspaceUCnu {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ = T₁.canonicalUnitarySubspace := by
  rw [pairSubspaceUU_eq_map_canonicalUnitarySubspace_restrict hT,
    pairSubspaceUCnu_eq_map_canonicalCnuSubspace_restrict hT, ← Submodule.map_sup,
    canonicalUnitarySubspace_sup_canonicalCnuSubspace, Submodule.map_top, Submodule.range_subtype]

/-- For a doubly twisted pair `(T₁, T₂)`, `H_{¬u, u} ⊔ H_{¬u, ¬u} = H_{¬u}(T₁)`. -/
theorem pairSubspaceCnuU_sup_pairSubspaceCnuCnu {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = T₁.canonicalCnuSubspace := by
  rw [pairSubspaceCnuU_eq_map_canonicalUnitarySubspace_restrict hT,
    pairSubspaceCnuCnu_eq_map_canonicalCnuSubspace_restrict hT, ← Submodule.map_sup,
    canonicalUnitarySubspace_sup_canonicalCnuSubspace, Submodule.map_top, Submodule.range_subtype]

/-- Algebraic direct-sum completeness `H_{uu} ⊔ H_{u, ¬u} ⊔ H_{¬u, u} ⊔ H_{¬u, ¬u} = ⊤`. -/
theorem pairSubspace_sup_eq_top {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ ⊔
      pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = ⊤ := by
  rw [sup_assoc (pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂),
    pairSubspaceUU_sup_pairSubspaceUCnu hT, pairSubspaceCnuU_sup_pairSubspaceCnuCnu hT,
    canonicalUnitarySubspace_sup_canonicalCnuSubspace]

/-- Indexed supremum completeness `⨆ p : Bool × Bool, pairWoldSubspace T₁ T₂ p = ⊤`. -/
theorem pairWoldSubspace_iSup_eq_top {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    (⨆ p : Bool × Bool, pairWoldSubspace T₁ T₂ p) = ⊤ := by
  rw [eq_top_iff, ← pairSubspace_sup_eq_top hT]
  exact sup_le (sup_le (sup_le (le_iSup (pairWoldSubspace T₁ T₂) (true, true))
    (le_iSup (pairWoldSubspace T₁ T₂) (true, false)))
    (le_iSup (pairWoldSubspace T₁ T₂) (false, true)))
    (le_iSup (pairWoldSubspace T₁ T₂) (false, false))

/-- Hilbert direct-sum decomposition `H = ⨁_{p : Bool × Bool} pairWoldSubspace T₁ T₂ p`. -/
theorem pairWoldSubspace_isHilbertSum {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwisted T₁ T₂) :
    IsHilbertSum ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
      (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal (pairWoldSubspace T₁ T₂) (pairWoldSubspace_orthogonalFamily T₁ T₂)
    (by rw [pairWoldSubspace_iSup_eq_top hT]; exact Submodule.le_topologicalClosure ⊤)

end FourCanonicalSubspaces

/-! ### 3. Wold-Type Decomposition for Doubly Twisted Contractions and Słociński's Theorem -/

section WoldTypePairContractions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every canonical subspace `pairWoldSubspace T₁ T₂ p` reduces `T₁` for a doubly twisted
contraction `(T₁, T₂)`. -/
theorem IsDoublyTwistedContraction.isReducing_pairWoldSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (p : Bool × Bool) :
    (pairWoldSubspace T₁ T₂ p).IsReducing T₁.toLinearMap := by
  rcases p with ⟨_ | _, _ | _⟩
  · exact isReducing_inf (isClosed_canonicalCnuSubspace T₁) (isClosed_canonicalCnuSubspace T₂)
      (canonicalCnuSubspace_isReducing hT.1) hT.2.2.isReducing_canonicalCnuSubspace_snd
  · exact isReducing_inf (isClosed_canonicalCnuSubspace T₁) (isClosed_canonicalUnitarySubspace T₂)
      (canonicalCnuSubspace_isReducing hT.1) hT.2.2.isReducing_canonicalUnitarySubspace_snd
  · exact isReducing_inf (isClosed_canonicalUnitarySubspace T₁) (isClosed_canonicalCnuSubspace T₂)
      (canonicalUnitarySubspace_isReducing hT.1) hT.2.2.isReducing_canonicalCnuSubspace_snd
  · exact isReducing_inf (isClosed_canonicalUnitarySubspace T₁)
      (isClosed_canonicalUnitarySubspace T₂)
      (canonicalUnitarySubspace_isReducing hT.1) hT.2.2.isReducing_canonicalUnitarySubspace_snd

/-- Every canonical subspace `pairWoldSubspace T₁ T₂ p` reduces `T₂` for a doubly twisted
contraction `(T₁, T₂)`. -/
theorem IsDoublyTwistedContraction.isReducing_pairWoldSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (p : Bool × Bool) :
    (pairWoldSubspace T₁ T₂ p).IsReducing T₂.toLinearMap := by
  rw [← Prod.swap_swap p, ← pairWoldSubspace_swap]
  exact hT.symm.isReducing_pairWoldSubspace_fst p.swap

/-- Invariance of `pairWoldSubspace T₁ T₂ p` under `T₁` for a doubly twisted contraction. -/
theorem IsDoublyTwistedContraction.mapsTo_pairWoldSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (p : Bool × Bool) :
    ∀ x ∈ pairWoldSubspace T₁ T₂ p, T₁ x ∈ pairWoldSubspace T₁ T₂ p :=
  (hT.isReducing_pairWoldSubspace_fst p).mem_invtSubmodule

/-- Invariance of `pairWoldSubspace T₁ T₂ p` under `T₂` for a doubly twisted contraction. -/
theorem IsDoublyTwistedContraction.mapsTo_pairWoldSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (p : Bool × Bool) :
    ∀ x ∈ pairWoldSubspace T₁ T₂ p, T₂ x ∈ pairWoldSubspace T₁ T₂ p :=
  (hT.isReducing_pairWoldSubspace_snd p).mem_invtSubmodule

/-- `T₁` restricted to `pairWoldSubspace T₁ T₂ (true, b)` is unitary. -/
theorem IsDoublyTwistedContraction.mem_unitary_restrict_pairWoldSubspace_fst {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (b : Bool) :
    T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (true, b)) ∈
      unitary (↥(pairWoldSubspace T₁ T₂ (true, b)) →L[ℂ] ↥(pairWoldSubspace T₁ T₂ (true, b))) :=
  mem_unitary_restrict_of_le_canonicalUnitarySubspace
    (hT.isReducing_pairWoldSubspace_fst (true, b)) (hT.mapsTo_pairWoldSubspace_fst (true, b))
    (pairWoldSubspace_le_fst T₁ T₂ true b)

/-- `T₁` restricted to `pairWoldSubspace T₁ T₂ (false, b)` is completely non-unitary. -/
theorem IsDoublyTwistedContraction.isCompletelyNonUnitary_restrict_pairWoldSubspace_fst
    {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedContraction T₁ T₂) (b : Bool) :
    (T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (false, b))).IsCompletelyNonUnitary :=
  isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace hT.1
    (hT.isReducing_pairWoldSubspace_fst (false, b)) (hT.mapsTo_pairWoldSubspace_fst (false, b))
    (pairWoldSubspace_le_fst T₁ T₂ false b)

/-- `T₂` restricted to `pairWoldSubspace T₁ T₂ (b, true)` is unitary. -/
theorem IsDoublyTwistedContraction.mem_unitary_restrict_pairWoldSubspace_snd {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂) (b : Bool) :
    T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, true)) ∈
      unitary (↥(pairWoldSubspace T₁ T₂ (b, true)) →L[ℂ] ↥(pairWoldSubspace T₁ T₂ (b, true))) :=
  mem_unitary_restrict_of_le_canonicalUnitarySubspace
    (hT.isReducing_pairWoldSubspace_snd (b, true)) (hT.mapsTo_pairWoldSubspace_snd (b, true))
    (pairWoldSubspace_le_snd T₁ T₂ b true)

/-- `T₂` restricted to `pairWoldSubspace T₁ T₂ (b, false)` is completely non-unitary. -/
theorem IsDoublyTwistedContraction.isCompletelyNonUnitary_restrict_pairWoldSubspace_snd
    {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedContraction T₁ T₂) (b : Bool) :
    (T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, false))).IsCompletelyNonUnitary :=
  isCompletelyNonUnitary_restrict_of_le_canonicalCnuSubspace hT.2.1
    (hT.isReducing_pairWoldSubspace_snd (b, false)) (hT.mapsTo_pairWoldSubspace_snd (b, false))
    (pairWoldSubspace_le_snd T₁ T₂ b false)

/-- **Four-fold Wold-type canonical decomposition for pairs of doubly twisted contractions**:
for any doubly twisted contraction `(T₁, T₂)` on `H`, the four closed subspaces
`pairWoldSubspace T₁ T₂ p` (`p : Bool × Bool`, namely `H_{uu}`, `H_{u, ¬u}`, `H_{¬u, u}`, and
`H_{¬u, ¬u}`) jointly reduce `T₁` and `T₂`, form an orthogonal Hilbert direct sum and algebraic
direct sum of `H`, and decompose `T₁` and `T₂` into unitary (`true`) and completely non-unitary
(`false`) parts. -/
theorem wold_type_pair_contractions {T₁ T₂ : H →L[ℂ] H} (hT : IsDoublyTwistedContraction T₁ T₂) :
    (∀ p : Bool × Bool,
        (pairWoldSubspace T₁ T₂ p).IsReducing T₁.toLinearMap ∧
          (pairWoldSubspace T₁ T₂ p).IsReducing T₂.toLinearMap) ∧
      IsHilbertSum ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
        (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) ∧
      pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ ⊔
        pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = ⊤ ∧
      (∀ b : Bool,
        T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (true, b)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (true, b)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (true, b))) ∧
        (T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (false, b))).IsCompletelyNonUnitary) ∧
      (∀ b : Bool,
        T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, true)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (b, true)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (b, true))) ∧
        (T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, false))).IsCompletelyNonUnitary) :=
  ⟨fun p ↦ ⟨hT.isReducing_pairWoldSubspace_fst p, hT.isReducing_pairWoldSubspace_snd p⟩,
    pairWoldSubspace_isHilbertSum hT.2.2, pairSubspace_sup_eq_top hT.2.2,
    fun b ↦ ⟨hT.mem_unitary_restrict_pairWoldSubspace_fst b,
      hT.isCompletelyNonUnitary_restrict_pairWoldSubspace_fst b⟩,
    fun b ↦ ⟨hT.mem_unitary_restrict_pairWoldSubspace_snd b,
      hT.isCompletelyNonUnitary_restrict_pairWoldSubspace_snd b⟩⟩

/-- **Uniqueness of the four-fold Wold-type canonical decomposition** for doubly twisted
contractions `(T₁, T₂)`: any orthogonal family `M : Bool × Bool → Submodule ℂ H` of closed
joint `(T₁, T₂)`-reducing subspaces with dense sum `(⨆ p, M p).topologicalClosure = ⊤` on which
`T₁` is unitary for `p.1 = true` and c.n.u. for `p.1 = false`, and `T₂` is unitary for
`p.2 = true` and c.n.u. for `p.2 = false`, coincides componentwise with
`pairWoldSubspace T₁ T₂`. -/
theorem wold_type_pair_contractions_unique {T₁ T₂ : H →L[ℂ] H}
    (hT : IsDoublyTwistedContraction T₁ T₂)
    {M : Bool × Bool → Submodule ℂ H} [∀ p, CompleteSpace ↥(M p)]
    (hortho : OrthogonalFamily ℂ (fun p ↦ ↥(M p)) (fun p ↦ (M p).subtypeₗᵢ))
    (hspan : (⨆ p, M p).topologicalClosure = ⊤)
    (hinv₁ : ∀ p, ∀ x ∈ M p, T₁ x ∈ M p) (hinv₂ : ∀ p, ∀ x ∈ M p, T₂ x ∈ M p)
    (hred₁ : ∀ p, (M p).IsReducing T₁.toLinearMap)
    (hred₂ : ∀ p, (M p).IsReducing T₂.toLinearMap)
    (hu₁ : ∀ b, T₁.restrict (hinv₁ (true, b)) ∈ unitary (↥(M (true, b)) →L[ℂ] ↥(M (true, b))))
    (hcnu₁ : ∀ b, (T₁.restrict (hinv₁ (false, b))).IsCompletelyNonUnitary)
    (hu₂ : ∀ b, T₂.restrict (hinv₂ (b, true)) ∈ unitary (↥(M (b, true)) →L[ℂ] ↥(M (b, true))))
    (hcnu₂ : ∀ b, (T₂.restrict (hinv₂ (b, false))).IsCompletelyNonUnitary) :
    ∀ p, M p = pairWoldSubspace T₁ T₂ p := by
  have hM_le : ∀ p : Bool × Bool, M p ≤ pairWoldSubspace T₁ T₂ p := by
    rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
    · exact le_inf
        (le_canonicalCnuSubspace_of_isCompletelyNonUnitary_restrict hT.1 (hred₁ _) (hinv₁ _)
          (hcnu₁ false))
        (le_canonicalCnuSubspace_of_isCompletelyNonUnitary_restrict hT.2.1 (hred₂ _) (hinv₂ _)
          (hcnu₂ false))
    · exact le_inf
        (le_canonicalCnuSubspace_of_isCompletelyNonUnitary_restrict hT.1 (hred₁ _) (hinv₁ _)
          (hcnu₁ true))
        (le_canonicalUnitarySubspace_of_mem_unitary_restrict (hred₂ _) (hinv₂ _) (hu₂ false))
    · exact le_inf
        (le_canonicalUnitarySubspace_of_mem_unitary_restrict (hred₁ _) (hinv₁ _) (hu₁ false))
        (le_canonicalCnuSubspace_of_isCompletelyNonUnitary_restrict hT.2.1 (hred₂ _) (hinv₂ _)
          (hcnu₂ true))
    · exact le_inf
        (le_canonicalUnitarySubspace_of_mem_unitary_restrict (hred₁ _) (hinv₁ _) (hu₁ true))
        (le_canonicalUnitarySubspace_of_mem_unitary_restrict (hred₂ _) (hinv₂ _) (hu₂ true))
  let hMsum := IsHilbertSum.mkInternal M hortho hspan.ge
  intro p; refine le_antisymm (hM_le p) fun w hw ↦ ?_
  let u := hMsum.linearIsometryEquiv w
  have hsum : ∑ q : Bool × Bool, ((u q : ↥(M q)) : H) = w := by
    have hf := hMsum.hasSum_linearIsometryEquiv_symm u
    rw [LinearIsometryEquiv.symm_apply_apply] at hf; exact (hasSum_fintype _).unique hf
  have hw_sub : w - ((u p : ↥(M p)) : H) = ∑ q ∈ Finset.univ.erase p, ((u q : ↥(M q)) : H) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_sub_cancel_left]
  have hz_mem : w - ((u p : ↥(M p)) : H) ∈ pairWoldSubspace T₁ T₂ p :=
    (pairWoldSubspace T₁ T₂ p).sub_mem hw (hM_le p (u p).2)
  have hinner : ⟪∑ q ∈ Finset.univ.erase p, ((u q : ↥(M q)) : H),
      w - ((u p : ↥(M p)) : H)⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun q hq ↦ ?_
    exact pairWoldSubspace_orthogonalFamily T₁ T₂ (Finset.ne_of_mem_erase hq)
      ⟨(u q : H), hM_le q (u q).2⟩ ⟨_, hz_mem⟩
  rw [← hw_sub, inner_self_eq_zero, sub_eq_zero] at hinner; rw [hinner]; exact (u p).2

/-- Every doubly commuting pair of contractions `(T₁, T₂)` is a doubly twisted contraction. -/
theorem doublyTwistedContraction_of_isDoublyCommuting_pair {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂]) :
    IsDoublyTwistedContraction T₁ T₂ :=
  isTwistedContraction_fin_two_iff.mp
    (isTwistedContraction_of_isDoublyCommuting hdc (Fin.forall_fin_two.mpr ⟨hT₁, hT₂⟩))

/-- **Słociński's decomposition for pairs of doubly commuting contractions**:
every doubly commuting pair of contractions `(T₁, T₂)` on `H` admits the four-fold joint-reducing
orthogonal Hilbert direct-sum decomposition `pairWoldSubspace T₁ T₂` into unitary (`true`) and
completely non-unitary (`false`) parts for `T₁` and `T₂`. -/
theorem slocinski_doublyCommuting_pair_contractions {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂]) :
    let hT := doublyTwistedContraction_of_isDoublyCommuting_pair hT₁ hT₂ hdc
    (∀ p : Bool × Bool,
        (pairWoldSubspace T₁ T₂ p).IsReducing T₁.toLinearMap ∧
          (pairWoldSubspace T₁ T₂ p).IsReducing T₂.toLinearMap) ∧
      IsHilbertSum ℂ (fun p : Bool × Bool ↦ ↥(pairWoldSubspace T₁ T₂ p))
        (fun p ↦ (pairWoldSubspace T₁ T₂ p).subtypeₗᵢ) ∧
      pairSubspaceUU T₁ T₂ ⊔ pairSubspaceUCnu T₁ T₂ ⊔
        pairSubspaceCnuU T₁ T₂ ⊔ pairSubspaceCnuCnu T₁ T₂ = ⊤ ∧
      (∀ b : Bool,
        T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (true, b)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (true, b)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (true, b))) ∧
        (T₁.restrict (hT.mapsTo_pairWoldSubspace_fst (false, b))).IsCompletelyNonUnitary) ∧
      (∀ b : Bool,
        T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, true)) ∈
          unitary (↥(pairWoldSubspace T₁ T₂ (b, true)) →L[ℂ]
            ↥(pairWoldSubspace T₁ T₂ (b, true))) ∧
        (T₂.restrict (hT.mapsTo_pairWoldSubspace_snd (b, false))).IsCompletelyNonUnitary) :=
  wold_type_pair_contractions (doublyTwistedContraction_of_isDoublyCommuting_pair hT₁ hT₂ hdc)

/-- **Uniqueness in Słociński's theorem** for pairs of doubly commuting contractions `(T₁, T₂)`.
-/
theorem slocinski_doublyCommuting_pair_contractions_unique {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hdc : OperatorDilation.IsDoublyCommuting ![T₁, T₂])
    {M : Bool × Bool → Submodule ℂ H} [∀ p, CompleteSpace ↥(M p)]
    (hortho : OrthogonalFamily ℂ (fun p ↦ ↥(M p)) (fun p ↦ (M p).subtypeₗᵢ))
    (hspan : (⨆ p, M p).topologicalClosure = ⊤)
    (hinv₁ : ∀ p, ∀ x ∈ M p, T₁ x ∈ M p) (hinv₂ : ∀ p, ∀ x ∈ M p, T₂ x ∈ M p)
    (hred₁ : ∀ p, (M p).IsReducing T₁.toLinearMap)
    (hred₂ : ∀ p, (M p).IsReducing T₂.toLinearMap)
    (hu₁ : ∀ b, T₁.restrict (hinv₁ (true, b)) ∈ unitary (↥(M (true, b)) →L[ℂ] ↥(M (true, b))))
    (hcnu₁ : ∀ b, (T₁.restrict (hinv₁ (false, b))).IsCompletelyNonUnitary)
    (hu₂ : ∀ b, T₂.restrict (hinv₂ (b, true)) ∈ unitary (↥(M (b, true)) →L[ℂ] ↥(M (b, true))))
    (hcnu₂ : ∀ b, (T₂.restrict (hinv₂ (b, false))).IsCompletelyNonUnitary) :
    ∀ p, M p = pairWoldSubspace T₁ T₂ p :=
  wold_type_pair_contractions_unique
    (doublyTwistedContraction_of_isDoublyCommuting_pair hT₁ hT₂ hdc)
    hortho hspan hinv₁ hinv₂ hred₁ hred₂ hu₁ hcnu₁ hu₂ hcnu₂

end WoldTypePairContractions

end Papers.arxiv_2207_02115
