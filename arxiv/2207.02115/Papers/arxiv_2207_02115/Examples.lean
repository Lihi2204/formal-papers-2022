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

public import PaperLib.Analysis.OperatorDilation.HardyMultiplier
public import Papers.arxiv_2207_02115.TwistedPermanence

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Scalar Bidisk Hardy-Space Models and Isometric Counterexamples (`arXiv:2207.02115`, §3)

Formalization of Example 3.4 (`\label{Example-doubly non commuting}`, lines 597–690) and
Example 3.6 (lines 773–828) of Satyabrata Majee and Amit Maji, *Wold-type decomposition for
$\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), constructed on canonical Hardy spaces
(`HardyMultidisk.HardySpace` and `WithLp 2`) under standard Lean axioms:

1. **Radial-phase weighted shifts on $H^2(\mathbb{D})$, $H^2(\mathbb{D}^2)$, and
   $H^2(\mathbb{D}^2) \oplus H^2(\mathbb{D}^2)$**:
   `weightedDiskShift`, `bidiskSplitEquiv`, `radialHalfOp` ($A_r z^n = (r^n / 2) z^n$), bidisk
   operators `bidiskHalfShiftFst` ($A_r \otimes M_z^\alpha$) and `bidiskHalfShiftSnd`
   ($M_z^\alpha \otimes I$), and block-sum operators `bidiskHalfDiagFst`, `bidiskHalfDiagSnd`, and
   `bidiskPhaseTwist` on `WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ)`, establishing
   `IsDoublyTwistedWith`, `IsDoublyTwistedContraction`, `IsTwistedContraction`, and genuine
   non-commutativity (`α ≠ 0`, `r ≠ 1`).
2. **Isometric twisted-commutation without adjoint twist on $H^2(\mathbb{D}^2) \oplus
   H^2(\mathbb{D}^2)$**:
   `phaseShiftOp` ($B_r z^n = r^{n + 1} z^{n + 1}$), `bidiskPhaseIsoFst` ($B_r \otimes M_z$),
   `bidiskPhaseIsoSnd` ($M_z \otimes I$), and block-diagonal isometries `bidiskPhaseIsoDiagFst`
   and `bidiskPhaseIsoDiagSnd` satisfying $T_1' T_2' = U T_2' T_1'$, $T_1' U = U T_1'$, and
   $T_2' U = U T_2'$ while refuting $(T_2')^* T_1' = U T_1' (T_2')^*$ and
   `IsDoublyTwistedWith U T₁' T₂'` for every unit-modulus scalar $r \in S^1$.

## Main declarations

* `Papers.«arxiv-2207.02115».diskMonomial`, `Papers.«arxiv-2207.02115».weightedDiskShift`,
  `Papers.«arxiv-2207.02115».finTwoSplitEquiv`, `Papers.«arxiv-2207.02115».bidiskSplitEquiv`,
  `Papers.«arxiv-2207.02115».bidiskMonomial`, `Papers.«arxiv-2207.02115».radialHalfOp`,
  `Papers.«arxiv-2207.02115».bidiskHalfShiftFst`, `Papers.«arxiv-2207.02115».bidiskHalfShiftSnd`,
  `Papers.«arxiv-2207.02115».bidiskHalfDiagFst`, `Papers.«arxiv-2207.02115».bidiskHalfDiagSnd`,
  `Papers.«arxiv-2207.02115».bidiskPhaseTwist`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedWith_bidiskHalfDiag`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedContraction_bidiskHalfDiag`,
  `Papers.«arxiv-2207.02115».bidiskHalfDiag_not_commute`.
* `Papers.«arxiv-2207.02115».phaseShiftOp`, `Papers.«arxiv-2207.02115».bidiskPhaseIsoFst`,
  `Papers.«arxiv-2207.02115».bidiskPhaseIsoSnd`,
  `Papers.«arxiv-2207.02115».bidiskPhaseIsoDiagFst`,
  `Papers.«arxiv-2207.02115».bidiskPhaseIsoDiagSnd`,
  `Papers.«arxiv-2207.02115».not_isDoublyTwistedWith_bidiskPhaseIso`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 597–690 and 773–828):
* `\label{Example-doubly non commuting}` (Example 3.4, lines 597–690):
  `weightedDiskShift`, `bidiskSplitEquiv`, `radialHalfOp`,
  `radialHalfOp_comp_weightedDiskShift`, `weightedDiskShift_adjoint_comp_radialHalfOp`,
  `bidiskHalfShiftFst`, `bidiskHalfShiftSnd`, `bidiskHalfShiftFst_comp_snd`,
  `bidiskHalfShiftSnd_adjoint_comp_fst`, `bidiskHalfDiagFst`, `bidiskHalfDiagSnd`,
  `bidiskPhaseTwist`, `isDoublyTwistedWith_bidiskHalfDiag`,
  `isDoublyTwistedContraction_bidiskHalfDiag`, `isTwistedContraction_bidiskHalfDiag`,
  `bidiskHalfDiag_not_commute`.
* Example 3.6 (lines 773–828): `phaseShiftOp`, `isometry_phaseShiftOp`,
  `phaseShiftOp_comp_coordShift`, `coordShift_adjoint_comp_phaseShiftOp_ne`,
  `bidiskPhaseIsoFst`, `bidiskPhaseIsoSnd`, `bidiskPhaseIso_adjoint_snd_comp_fst_ne`,
  `bidiskPhaseIsoDiagFst`, `bidiskPhaseIsoDiagSnd`,
  `bidiskPhaseIsoDiag_relations`, `not_isDoublyTwistedWith_bidiskPhaseIso`,
  `not_isTwistedIsometryWith_bidiskPhaseIso`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap HardyMultidisk OperatorDilation
open scoped ENNReal InnerProduct InnerProductSpace lp

section Helpers

private lemma one_comp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L A = A := one_mul A

private lemma comp_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : A ∘L (1 : H →L[ℂ] H) = A := mul_one A

private lemma adjoint_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A : H →L[ℂ] H) : (c • A)† = star c • (A†) := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma opNorm_le_one_of_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {V : E →L[ℂ] F} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  opNorm_le_bound V zero_le_one fun x ↦ by rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]

private lemma opNorm_le_one_of_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : U† ∘L U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  exact opNorm_le_one_of_isometry ((isometry_iff_adjoint_comp_self U).mpr h1)

private lemma isometry_smul_of_norm_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {α : ℂ} (hα : ‖α‖ = 1) {V : E →L[ℂ] F}
    (hV : Isometry V) : Isometry (α • V) :=
  AddMonoidHomClass.isometry_of_norm (α • V) fun x ↦ by
    rw [smul_apply, norm_smul, hα, one_mul, hV.norm_map_of_map_zero (map_zero V)]

private lemma smul_one_mem_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℂ} (hr : ‖r‖ = 1) : r • (1 : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  have hsr : star r * r = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr, one_pow,
      Complex.ofReal_one]
  have hrs : r * star r = 1 := by rw [mul_comm, hsr]
  rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul, smul_mul_smul, one_mul, hsr, hrs,
    one_smul]
  exact ⟨rfl, rfl⟩

private lemma mapCoeffCLM_eq_ampliation {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) :
    mapCoeffCLM ι T = lp.ampliation (ι →₀ ℕ) 2 T := by
  ext f α; simp

private lemma mapCoeffCLM_comp {ι E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    (A : E₂ →L[ℂ] E₃) (B : E₁ →L[ℂ] E₂) :
    mapCoeffCLM ι (A ∘L B) = mapCoeffCLM ι A ∘L mapCoeffCLM ι B := by
  ext f α; simp

private lemma mapCoeffCLM_one {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    mapCoeffCLM ι (1 : E →L[ℂ] E) = 1 := by
  ext f α; simp

private lemma adjoint_mapCoeffCLM {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (T : E₁ →L[ℂ] E₂) : (mapCoeffCLM ι T)† = mapCoeffCLM ι (T†) := by
  rw [mapCoeffCLM_eq_ampliation, mapCoeffCLM_eq_ampliation, lp.adjoint_ampliation]

private lemma withLpProdMap_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    (1 : H₁ →L[ℂ] H₁).withLpProdMap 2 (1 : H₂ →L[ℂ] H₂) = 1 := by
  ext x; rw [withLpProdMap_apply]; exact WithLp.toLp_ofLp 2 x

private lemma withLpProdMap_comp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A₁ B₁ : H₁ →L[ℂ] H₁) (A₂ B₂ : H₂ →L[ℂ] H₂) :
    (A₁ ∘L B₁).withLpProdMap 2 (A₂ ∘L B₂) =
      (A₁.withLpProdMap 2 A₂) ∘L (B₁.withLpProdMap 2 B₂) := by
  ext x; simp [withLpProdMap_apply]

private lemma adjoint_withLpProdMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A₁ : H₁ →L[ℂ] H₁) (A₂ : H₂ →L[ℂ] H₂) :
    (A₁.withLpProdMap 2 A₂)† = (A₁†).withLpProdMap 2 (A₂†) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [WithLp.prod_inner_apply, adjoint_inner_left]

private lemma isometry_withLpProdMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {V₁ : H₁ →L[ℂ] H₁} {V₂ : H₂ →L[ℂ] H₂} (h₁ : Isometry V₁) (h₂ : Isometry V₂) :
    Isometry (V₁.withLpProdMap 2 V₂) := by
  rw [isometry_iff_adjoint_comp_self, adjoint_withLpProdMap, ← withLpProdMap_comp,
    (isometry_iff_adjoint_comp_self V₁).mp h₁, (isometry_iff_adjoint_comp_self V₂).mp h₂,
    withLpProdMap_one]

end Helpers

/-! ### 1. Radial-Phase Weighted Shifts on $H^2(\mathbb{D})$, $H^2(\mathbb{D}^2)$, and
$H^2(\mathbb{D}^2) \oplus H^2(\mathbb{D}^2)$ -/

section RadialHalfExample

/-- The `n`-th orthonormal basis monomial `z^n` in the disk Hardy space `HardySpace Unit ℂ`. -/
noncomputable def diskMonomial (n : ℕ) : HardySpace Unit ℂ :=
  monomialVec Unit (Finsupp.single () n) 1

theorem diskMonomial_def (n : ℕ) :
    diskMonomial n = monomialVec Unit (Finsupp.single () n) 1 := by rfl

@[simp, grind =]
theorem diskMonomial_zero : diskMonomial 0 = constVec Unit 1 := by
  rw [diskMonomial_def, Finsupp.single_zero, constVec_def]

@[simp]
theorem norm_diskMonomial (n : ℕ) : ‖diskMonomial n‖ = 1 := by
  rw [diskMonomial_def, norm_monomialVec, norm_one]

private lemma ext_diskMonomial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L₁ L₂ : HardySpace Unit ℂ →L[ℂ] E} (h : ∀ n : ℕ, L₁ (diskMonomial n) = L₂ (diskMonomial n)) :
    L₁ = L₂ := by
  refine ContinuousLinearMap.ext_on dense_span_monomialVec ?_
  rintro _ ⟨α, c, rfl⟩
  have hα : α = Finsupp.single () (α ()) := by ext; simp
  have hc : monomialVec Unit α c = c • diskMonomial (α ()) := by
    nth_rw 1 [hα]
    rw [diskMonomial_def, ← monomialVec_smul, smul_eq_mul, mul_one]
  rw [hc, L₁.map_smul, L₂.map_smul, h]

/-- Weighted unilateral shift `M_z^α := α • M_z` on `HardySpace Unit ℂ`. -/
noncomputable def weightedDiskShift (α : ℂ) : HardySpace Unit ℂ →L[ℂ] HardySpace Unit ℂ :=
  α • coordShift Unit ℂ ()

theorem weightedDiskShift_def (α : ℂ) :
    weightedDiskShift α = α • coordShift Unit ℂ () := by rfl

/-- When `‖α‖ ≤ 1`, `weightedDiskShift α` is a contraction. -/
theorem norm_weightedDiskShift_le_one {α : ℂ} (hα : ‖α‖ ≤ 1) : ‖weightedDiskShift α‖ ≤ 1 := by
  rw [weightedDiskShift_def, norm_smul]
  exact (mul_le_mul hα (opNorm_le_one_of_isometry (isometry_coordShift ()))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

@[simp, grind =]
theorem weightedDiskShift_diskMonomial (α : ℂ) (n : ℕ) :
    weightedDiskShift α (diskMonomial n) = α • diskMonomial (n + 1) := by
  rw [weightedDiskShift_def, diskMonomial_def, diskMonomial_def, smul_apply,
    coordShift_monomialVec, ← Finsupp.single_add]

@[grind =]
theorem weightedDiskShift_adjoint_diskMonomial_zero (α : ℂ) :
    ((weightedDiskShift α)†) (diskMonomial 0) = 0 := by
  rw [weightedDiskShift_def, adjoint_smul_eq, diskMonomial_def, Finsupp.single_zero,
    smul_apply, coordShift_adjoint_monomialVec]
  simp

@[simp, grind =]
theorem weightedDiskShift_adjoint_diskMonomial_succ (α : ℂ) (n : ℕ) :
    ((weightedDiskShift α)†) (diskMonomial (n + 1)) = star α • diskMonomial n := by
  rw [weightedDiskShift_def, adjoint_smul_eq, diskMonomial_def, diskMonomial_def,
    smul_apply, coordShift_adjoint_monomialVec]
  have hle : 1 ≤ (Finsupp.single () (n + 1) : Unit →₀ ℕ) () := by simp
  have hsub : (Finsupp.single () (n + 1) : Unit →₀ ℕ) - Finsupp.single () 1 =
      Finsupp.single () n := by ext; simp
  split_ifs; rw [hsub]

/-- Canonical splitting equivalence `Fin 2 ≃ Unit ⊕ Unit` sending `0 ↦ inl ()` and `1 ↦ inr ()`. -/
def finTwoSplitEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun s := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) s
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

@[simp]
theorem finTwoSplitEquiv_zero : finTwoSplitEquiv 0 = Sum.inl () := by rfl

@[simp]
theorem finTwoSplitEquiv_one : finTwoSplitEquiv 1 = Sum.inr () := by rfl

@[simp]
theorem finTwoSplitEquiv_symm_inl (u : Unit) : finTwoSplitEquiv.symm (Sum.inl u) = 0 := by rfl

@[simp]
theorem finTwoSplitEquiv_symm_inr (u : Unit) : finTwoSplitEquiv.symm (Sum.inr u) = 1 := by rfl

/-- Canonical unitary identification `H²(𝔻²) ≃ₗᵢ[ℂ] H²(𝔻, H²(𝔻))` mapping `z₁^{m₁} z₂^{m₂}` to
`(z^{m₁}) z^{m₂}`. -/
noncomputable def bidiskSplitEquiv :
    HardySpace (Fin 2) ℂ ≃ₗᵢ[ℂ] HardySpace Unit (HardySpace Unit ℂ) :=
  splitVarEquiv finTwoSplitEquiv

theorem bidiskSplitEquiv_def : bidiskSplitEquiv = splitVarEquiv finTwoSplitEquiv := by rfl

/-- The `(m₁, m₂)` orthonormal basis monomial `z₁^{m₁} z₂^{m₂}` in `HardySpace (Fin 2) ℂ`. -/
noncomputable def bidiskMonomial (m₁ m₂ : ℕ) : HardySpace (Fin 2) ℂ :=
  monomialVec (Fin 2) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) 1

theorem bidiskMonomial_def (m₁ m₂ : ℕ) :
    bidiskMonomial m₁ m₂ =
      monomialVec (Fin 2) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) 1 := by rfl

@[simp, grind =]
theorem bidiskMonomial_zero_zero : bidiskMonomial 0 0 = constVec (Fin 2) 1 := by
  rw [bidiskMonomial_def, Finsupp.single_zero, Finsupp.single_zero, add_zero, constVec_def]

@[simp]
theorem norm_bidiskMonomial (m₁ m₂ : ℕ) : ‖bidiskMonomial m₁ m₂‖ = 1 := by
  rw [bidiskMonomial_def, norm_monomialVec, norm_one]

/-- `bidiskSplitEquiv` sends `z₁^{m₁} z₂^{m₂}` to `(z^{m₁}) z^{m₂}`. -/
@[simp]
theorem bidiskSplitEquiv_bidiskMonomial (m₁ m₂ : ℕ) :
    bidiskSplitEquiv (bidiskMonomial m₁ m₂) =
      monomialVec Unit (Finsupp.single () m₂) (diskMonomial m₁) := by
  rw [bidiskSplitEquiv_def, bidiskMonomial_def, splitVarEquiv_monomialVec, diskMonomial_def]
  have h1 : (splitMultiIndexEquiv finTwoSplitEquiv
      (Finsupp.single 0 m₁ + Finsupp.single 1 m₂)).1 = Finsupp.single () m₁ := by ext; simp
  have h2 : (splitMultiIndexEquiv finTwoSplitEquiv
      (Finsupp.single 0 m₁ + Finsupp.single 1 m₂)).2 = Finsupp.single () m₂ := by ext; simp
  rw [h1, h2]

private lemma ext_bidiskMonomial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {L₁ L₂ : HardySpace (Fin 2) ℂ →L[ℂ] E}
    (h : ∀ m₁ m₂ : ℕ, L₁ (bidiskMonomial m₁ m₂) = L₂ (bidiskMonomial m₁ m₂)) : L₁ = L₂ := by
  refine ContinuousLinearMap.ext_on dense_span_monomialVec ?_
  rintro _ ⟨α, c, rfl⟩
  have hα : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) := by
    ext i; fin_cases i <;> simp
  have hc : monomialVec (Fin 2) α c = c • bidiskMonomial (α 0) (α 1) := by
    nth_rw 1 [hα]
    rw [bidiskMonomial_def, ← monomialVec_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, h]

/-- Unitary radial-phase rotation `z^n ↦ r^n z^n` on `HardySpace Unit ℂ` for `‖r‖ = 1`. -/
private noncomputable def diskPhaseDiag (r : ℂ) (hr : ‖r‖ = 1) :
    HardySpace Unit ℂ →L[ℂ] HardySpace Unit ℂ :=
  lp.mapCLM 2 (fun α : Unit →₀ ℕ ↦ (r ^ α ()) • ContinuousLinearMap.id ℂ ℂ) zero_le_one fun α ↦ by
    rw [norm_smul, norm_pow, hr, one_pow, one_mul]; exact norm_id_le

private lemma diskPhaseDiag_diskMonomial (r : ℂ) (hr : ‖r‖ = 1) (n : ℕ) :
    diskPhaseDiag r hr (diskMonomial n) = (r ^ n) • diskMonomial n := by
  classical
  rw [diskPhaseDiag, diskMonomial_def, monomialVec_def, lp.mapCLM_single]
  simp only [← monomialVec_def, smul_apply, id_apply, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  rw [← monomialVec_smul, smul_eq_mul, mul_one]

private lemma isometry_diskPhaseDiag (r : ℂ) (hr : ‖r‖ = 1) : Isometry (diskPhaseDiag r hr) := by
  have hbound : ∀ α : Unit →₀ ℕ, ‖(r ^ α ()) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := fun α ↦ by
    rw [norm_smul, norm_pow, hr, one_pow, one_mul]; exact norm_id_le
  have hadj_bound : ∀ α : Unit →₀ ℕ, ‖((r ^ α ()) • ContinuousLinearMap.id ℂ ℂ)†‖ ≤ 1 := fun α ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hbound α
  rw [isometry_iff_adjoint_comp_self]
  dsimp only [diskPhaseDiag]
  rw [lp.adjoint_mapCLM _ zero_le_one hbound zero_le_one hadj_bound]
  have hcomp_bound : ∀ α : Unit →₀ ℕ,
      ‖((r ^ α ()) • ContinuousLinearMap.id ℂ ℂ)† ∘L ((r ^ α ()) • ContinuousLinearMap.id ℂ ℂ)‖ ≤
        1 := fun α ↦
    (opNorm_comp_le _ _).trans
      ((mul_le_mul (hadj_bound α) (hbound α) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [← lp.mapCLM_comp _ _ zero_le_one hadj_bound zero_le_one hbound zero_le_one hcomp_bound]
  refine (lp.mapCLM_congr (funext fun α ↦ ?_) zero_le_one hcomp_bound zero_le_one
    fun _ ↦ norm_id_le).trans (lp.mapCLM_id zero_le_one fun _ ↦ norm_id_le)
  have hru := smul_one_mem_unitary (H := ℂ) (r := r ^ α ()) (by rw [norm_pow, hr, one_pow])
  have h1 := (Unitary.mem_iff.mp hru).1
  rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h1

private lemma diskPhaseDiag_comp_coordShift (r : ℂ) (hr : ‖r‖ = 1) :
    diskPhaseDiag r hr ∘L coordShift Unit ℂ () =
      r • (coordShift Unit ℂ () ∘L diskPhaseDiag r hr) := by
  refine ext_diskMonomial fun n ↦ ?_
  have h1 := weightedDiskShift_diskMonomial 1 n
  simp only [weightedDiskShift_def, one_smul] at h1
  rw [comp_apply, h1, diskPhaseDiag_diskMonomial, smul_apply, comp_apply,
    diskPhaseDiag_diskMonomial, map_smul, h1, smul_smul, pow_succ']

private lemma coordShift_adjoint_comp_diskPhaseDiag (r : ℂ) (hr : ‖r‖ = 1) :
    (coordShift Unit ℂ ())† ∘L diskPhaseDiag r hr =
      r • (diskPhaseDiag r hr ∘L (coordShift Unit ℂ ())†) := by
  refine ext_diskMonomial fun n ↦ ?_
  cases n with
  | zero =>
    have h0 := weightedDiskShift_adjoint_diskMonomial_zero 1
    simp only [weightedDiskShift_def, one_smul] at h0
    rw [comp_apply, diskPhaseDiag_diskMonomial, pow_zero, one_smul, h0, smul_apply, comp_apply,
      h0, map_zero, smul_zero]
  | succ k =>
    have hs := weightedDiskShift_adjoint_diskMonomial_succ 1 k
    simp only [weightedDiskShift_def, one_smul, star_one] at hs
    rw [comp_apply, diskPhaseDiag_diskMonomial, map_smul, hs, smul_apply, comp_apply, hs,
      diskPhaseDiag_diskMonomial, smul_smul, pow_succ']

/-- Diagonal radial-phase half-scaling operator `A_r` on `HardySpace Unit ℂ` (`‖r‖ = 1`), sending
`z^n ↦ (r^n / 2) • z^n`. -/
noncomputable def radialHalfOp (r : ℂ) (hr : ‖r‖ = 1) :
    HardySpace Unit ℂ →L[ℂ] HardySpace Unit ℂ :=
  (2⁻¹ : ℂ) • diskPhaseDiag r hr

@[simp, grind =]
theorem radialHalfOp_diskMonomial (r : ℂ) (hr : ‖r‖ = 1) (n : ℕ) :
    radialHalfOp r hr (diskMonomial n) = (r ^ n / 2) • diskMonomial n := by
  rw [radialHalfOp, smul_apply, diskPhaseDiag_diskMonomial, smul_smul, div_eq_inv_mul]

/-- `radialHalfOp r hr` has operator norm at most `1 / 2`, hence is a contraction. -/
theorem norm_radialHalfOp_le_half (r : ℂ) (hr : ‖r‖ = 1) : ‖radialHalfOp r hr‖ ≤ 1 / 2 := by
  rw [radialHalfOp, norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖diskPhaseDiag r hr‖ ≤ 1 := opNorm_le_one_of_isometry (isometry_diskPhaseDiag r hr)
  linarith

theorem norm_radialHalfOp_le_one (r : ℂ) (hr : ‖r‖ = 1) : ‖radialHalfOp r hr‖ ≤ 1 :=
  (norm_radialHalfOp_le_half r hr).trans (by norm_num)

/-- Commutation law `A_r M_z^α = r M_z^α A_r` on `HardySpace Unit ℂ`. -/
theorem radialHalfOp_comp_weightedDiskShift (r α : ℂ) (hr : ‖r‖ = 1) :
    radialHalfOp r hr ∘L weightedDiskShift α =
      r • (weightedDiskShift α ∘L radialHalfOp r hr) := by
  rw [radialHalfOp, weightedDiskShift_def, smul_comp, comp_smul, smul_comp, comp_smul,
    diskPhaseDiag_comp_coordShift, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- Adjoint commutation law `(M_z^α)† A_r = r A_r (M_z^α)†` on `HardySpace Unit ℂ`. -/
theorem weightedDiskShift_adjoint_comp_radialHalfOp (r α : ℂ) (hr : ‖r‖ = 1) :
    (weightedDiskShift α)† ∘L radialHalfOp r hr =
      r • (radialHalfOp r hr ∘L (weightedDiskShift α)†) := by
  rw [radialHalfOp, weightedDiskShift_def, adjoint_smul_eq, smul_comp, comp_smul, smul_comp,
    comp_smul, coordShift_adjoint_comp_diskPhaseDiag, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- First bidisk contraction `T₁ = A_r ⊗ M_z^α` on `HardySpace (Fin 2) ℂ`, realized via
`bidiskSplitEquiv` as `(α • M_{z₂}) ∘L (I ⊗ A_r)`. -/
noncomputable def bidiskHalfShiftFst (r α : ℂ) (hr : ‖r‖ = 1) :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  bidiskSplitEquiv.symm.conjStarAlgEquiv
    ((α • coordShift Unit (HardySpace Unit ℂ) ()) ∘L mapCoeffCLM Unit (radialHalfOp r hr))

/-- Second bidisk contraction `T₂ = M_z^α ⊗ I = α • M_{z₁}` on `HardySpace (Fin 2) ℂ`. -/
noncomputable def bidiskHalfShiftSnd (α : ℂ) :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  α • coordShift (Fin 2) ℂ 0

@[simp]
theorem bidiskHalfShiftFst_bidiskMonomial (r α : ℂ) (hr : ‖r‖ = 1) (m₁ m₂ : ℕ) :
    bidiskHalfShiftFst r α hr (bidiskMonomial m₁ m₂) =
      ((α * r ^ m₁) / 2) • bidiskMonomial m₁ (m₂ + 1) := by
  apply bidiskSplitEquiv.injective
  rw [bidiskHalfShiftFst, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply, comp_apply, smul_apply,
    bidiskSplitEquiv_bidiskMonomial, mapCoeffCLM_monomialVec, radialHalfOp_diskMonomial,
    coordShift_monomialVec, ← Finsupp.single_add, monomialVec_smul, smul_smul, map_smul,
    bidiskSplitEquiv_bidiskMonomial]
  congr 1; ring

@[simp]
theorem bidiskHalfShiftSnd_bidiskMonomial (α : ℂ) (m₁ m₂ : ℕ) :
    bidiskHalfShiftSnd α (bidiskMonomial m₁ m₂) = α • bidiskMonomial (m₁ + 1) m₂ := by
  rw [bidiskHalfShiftSnd, smul_apply, bidiskMonomial_def, bidiskMonomial_def,
    coordShift_monomialVec]
  have hadd : Finsupp.single (0 : Fin 2) m₁ + Finsupp.single 1 m₂ + Finsupp.single 0 1 =
      Finsupp.single 0 (m₁ + 1) + Finsupp.single 1 m₂ := by
    rw [add_right_comm, ← Finsupp.single_add]
  rw [hadd]

theorem bidiskHalfShiftSnd_eq_conj (α : ℂ) :
    bidiskHalfShiftSnd α =
      bidiskSplitEquiv.symm.conjStarAlgEquiv (mapCoeffCLM Unit (weightedDiskShift α)) := by
  refine ext_bidiskMonomial fun m₁ m₂ ↦ bidiskSplitEquiv.injective ?_
  rw [bidiskHalfShiftSnd_bidiskMonomial, map_smul, bidiskSplitEquiv_bidiskMonomial,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply, bidiskSplitEquiv_bidiskMonomial,
    mapCoeffCLM_monomialVec, weightedDiskShift_diskMonomial, monomialVec_smul]

private lemma bidiskHalfShiftSnd_adjoint_zero (α : ℂ) (m₂ : ℕ) :
    ((bidiskHalfShiftSnd α)†) (bidiskMonomial 0 m₂) = 0 := by
  rw [bidiskHalfShiftSnd, adjoint_smul_eq, smul_apply, bidiskMonomial_def,
    coordShift_adjoint_monomialVec]
  simp

private lemma bidiskHalfShiftSnd_adjoint_succ (α : ℂ) (m₁ m₂ : ℕ) :
    ((bidiskHalfShiftSnd α)†) (bidiskMonomial (m₁ + 1) m₂) = star α • bidiskMonomial m₁ m₂ := by
  rw [bidiskHalfShiftSnd, adjoint_smul_eq, smul_apply, bidiskMonomial_def, bidiskMonomial_def,
    coordShift_adjoint_monomialVec]
  have hle : 1 ≤ (Finsupp.single (0 : Fin 2) (m₁ + 1) + Finsupp.single 1 m₂ : Fin 2 →₀ ℕ) 0 := by
    simp
  have hsub : Finsupp.single (0 : Fin 2) (m₁ + 1) + Finsupp.single 1 m₂ - Finsupp.single 0 1 =
      Finsupp.single 0 m₁ + Finsupp.single 1 m₂ := by
    ext i; fin_cases i <;> simp
  split_ifs with h
  · rw [hsub]
  · exact absurd hle h

/-- When `‖α‖ ≤ 1` and `‖r‖ = 1`, `bidiskHalfShiftFst r α hr` is a contraction. -/
theorem norm_bidiskHalfShiftFst_le_one {r α : ℂ} (hr : ‖r‖ = 1) (hα : ‖α‖ ≤ 1) :
    ‖bidiskHalfShiftFst r α hr‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, bidiskHalfShiftFst, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.norm_map, comp_apply, smul_apply, norm_smul, norm_coordShift_apply]
  have hmap : ‖mapCoeffCLM Unit (radialHalfOp r hr) (bidiskSplitEquiv x)‖ ≤ ‖x‖ := by
    calc ‖mapCoeffCLM Unit (radialHalfOp r hr) (bidiskSplitEquiv x)‖
        ≤ ‖mapCoeffCLM Unit (radialHalfOp r hr)‖ * ‖bidiskSplitEquiv x‖ := le_opNorm _ _
      _ ≤ 1 * ‖x‖ := by
          rw [mapCoeffCLM_eq_ampliation, LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right
            ((lp.norm_ampliation_le _).trans (norm_radialHalfOp_le_one r hr)) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  exact (mul_le_mul hα hmap (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- When `‖α‖ ≤ 1`, `bidiskHalfShiftSnd α` is a contraction. -/
theorem norm_bidiskHalfShiftSnd_le_one {α : ℂ} (hα : ‖α‖ ≤ 1) :
    ‖bidiskHalfShiftSnd α‖ ≤ 1 := by
  rw [bidiskHalfShiftSnd, norm_smul]
  exact (mul_le_mul hα (opNorm_le_one_of_isometry (isometry_coordShift 0))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Bidisk twist relation `T₁ T₂ = r T₂ T₁` on `HardySpace (Fin 2) ℂ`. -/
theorem bidiskHalfShiftFst_comp_snd (r α : ℂ) (hr : ‖r‖ = 1) :
    bidiskHalfShiftFst r α hr ∘L bidiskHalfShiftSnd α =
      r • (bidiskHalfShiftSnd α ∘L bidiskHalfShiftFst r α hr) := by
  refine ext_bidiskMonomial fun m₁ m₂ ↦ ?_
  rw [comp_apply, bidiskHalfShiftSnd_bidiskMonomial, map_smul, bidiskHalfShiftFst_bidiskMonomial,
    smul_apply, comp_apply, bidiskHalfShiftFst_bidiskMonomial, map_smul,
    bidiskHalfShiftSnd_bidiskMonomial, smul_smul, smul_smul, smul_smul, pow_succ']
  congr 1; ring

/-- Bidisk adjoint twist relation `T₂† T₁ = r T₁ T₂†` on `HardySpace (Fin 2) ℂ`. -/
theorem bidiskHalfShiftSnd_adjoint_comp_fst (r α : ℂ) (hr : ‖r‖ = 1) :
    (bidiskHalfShiftSnd α)† ∘L bidiskHalfShiftFst r α hr =
      r • (bidiskHalfShiftFst r α hr ∘L (bidiskHalfShiftSnd α)†) := by
  refine ext_bidiskMonomial fun m₁ m₂ ↦ ?_
  cases m₁ with
  | zero =>
    rw [comp_apply, bidiskHalfShiftFst_bidiskMonomial, map_smul, bidiskHalfShiftSnd_adjoint_zero,
      smul_zero, smul_apply, comp_apply, bidiskHalfShiftSnd_adjoint_zero, map_zero, smul_zero]
  | succ k =>
    rw [comp_apply, bidiskHalfShiftFst_bidiskMonomial, map_smul, bidiskHalfShiftSnd_adjoint_succ,
      smul_apply, comp_apply, bidiskHalfShiftSnd_adjoint_succ, map_smul,
      bidiskHalfShiftFst_bidiskMonomial, smul_smul, smul_smul, smul_smul, pow_succ']
    congr 1; ring

/-- On `HardySpace (Fin 2) ℂ`, `(bidiskHalfShiftFst r α hr, bidiskHalfShiftSnd α)` is doubly
twisted with scalar unitary twist `r • 1`. -/
theorem isDoublyTwistedWith_bidiskHalfShift (r α : ℂ) (hr : ‖r‖ = 1) :
    IsDoublyTwistedWith (r • (1 : HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ))
      (bidiskHalfShiftFst r α hr) (bidiskHalfShiftSnd α) := by
  refine isDoublyTwistedWith_iff_adjoint_snd.mpr ⟨smul_one_mem_unitary hr, ?_, ?_, ?_, ?_⟩
  · rw [smul_comp, one_comp_eq]; exact bidiskHalfShiftFst_comp_snd r α hr
  · rw [smul_comp, one_comp_eq]; exact bidiskHalfShiftSnd_adjoint_comp_fst r α hr
  · rw [comp_smul, smul_comp, comp_one_eq, one_comp_eq]
  · rw [comp_smul, smul_comp, comp_one_eq, one_comp_eq]

/-- Block-diagonal operator `T₁' = diag(T₁, T₂)` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
noncomputable def bidiskHalfDiagFst (r α : ℂ) (hr : ‖r‖ = 1) :
    WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
      WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) :=
  (bidiskHalfShiftFst r α hr).withLpProdMap 2 (bidiskHalfShiftSnd α)

/-- Block-diagonal operator `T₂' = diag(T₂, T₁)` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
noncomputable def bidiskHalfDiagSnd (r α : ℂ) (hr : ‖r‖ = 1) :
    WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
      WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) :=
  (bidiskHalfShiftSnd α).withLpProdMap 2 (bidiskHalfShiftFst r α hr)

/-- Non-scalar block-diagonal unitary twist `U = diag(r I, star r I)` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
noncomputable def bidiskPhaseTwist (r : ℂ) :
    WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
      WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) :=
  (r • (1 : HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ)).withLpProdMap 2
    (star r • (1 : HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ))

/-- `(T₁', T₂')` on `H²(𝔻²) ⊕ H²(𝔻²)` is doubly twisted with respect to `bidiskPhaseTwist r`. -/
theorem isDoublyTwistedWith_bidiskHalfDiag (r α : ℂ) (hr : ‖r‖ = 1) :
    IsDoublyTwistedWith (bidiskPhaseTwist r) (bidiskHalfDiagFst r α hr)
      (bidiskHalfDiagSnd r α hr) := by
  have h1 := isDoublyTwistedWith_bidiskHalfShift r α hr
  have h2 := IsDoublyTwistedWith.symm h1
  have hadj : (r • (1 : HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ))† = star r • 1 := by
    rw [adjoint_smul_eq, ← star_eq_adjoint, star_one]
  rw [hadj] at h2
  exact h1.withLpProdMap h2

/-- `bidiskPhaseTwist r` is unitary whenever `‖r‖ = 1`. -/
theorem bidiskPhaseTwist_mem_unitary {r : ℂ} (hr : ‖r‖ = 1) :
    bidiskPhaseTwist r ∈
      unitary (WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
        WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ)) :=
  (isDoublyTwistedWith_bidiskHalfDiag r 0 hr).1

/-- Explicit block-sum twist relations `T₁' T₂' = U T₂' T₁'`, `(T₂')† T₁' = U T₁' (T₂')†`,
`T₁' U = U T₁'`, and `T₂' U = U T₂'` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
theorem bidiskHalfDiag_relations (r α : ℂ) (hr : ‖r‖ = 1) :
    bidiskHalfDiagFst r α hr ∘L bidiskHalfDiagSnd r α hr =
        bidiskPhaseTwist r ∘L bidiskHalfDiagSnd r α hr ∘L bidiskHalfDiagFst r α hr ∧
      (bidiskHalfDiagSnd r α hr)† ∘L bidiskHalfDiagFst r α hr =
        bidiskPhaseTwist r ∘L bidiskHalfDiagFst r α hr ∘L (bidiskHalfDiagSnd r α hr)† ∧
      bidiskHalfDiagFst r α hr ∘L bidiskPhaseTwist r =
        bidiskPhaseTwist r ∘L bidiskHalfDiagFst r α hr ∧
      bidiskHalfDiagSnd r α hr ∘L bidiskPhaseTwist r =
        bidiskPhaseTwist r ∘L bidiskHalfDiagSnd r α hr :=
  (isDoublyTwistedWith_iff_adjoint_snd.mp (isDoublyTwistedWith_bidiskHalfDiag r α hr)).2

/-- When `‖r‖ = 1` and `‖α‖ ≤ 1`, `(bidiskHalfDiagFst r α hr, bidiskHalfDiagSnd r α hr)` is a
doubly twisted contraction on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
theorem isDoublyTwistedContraction_bidiskHalfDiag {r α : ℂ} (hr : ‖r‖ = 1) (hα : ‖α‖ ≤ 1) :
    IsDoublyTwistedContraction (bidiskHalfDiagFst r α hr) (bidiskHalfDiagSnd r α hr) :=
  ⟨by rw [bidiskHalfDiagFst, norm_withLpProdMap]
      exact max_le (norm_bidiskHalfShiftFst_le_one hr hα) (norm_bidiskHalfShiftSnd_le_one hα),
   by rw [bidiskHalfDiagSnd, norm_withLpProdMap]
      exact max_le (norm_bidiskHalfShiftSnd_le_one hα) (norm_bidiskHalfShiftFst_le_one hr hα),
   bidiskPhaseTwist r, isDoublyTwistedWith_bidiskHalfDiag r α hr⟩

/-- Equivalently, `![bidiskHalfDiagFst r α hr, bidiskHalfDiagSnd r α hr]` is a
$\mathcal{U}_2$-twisted contraction. -/
theorem isTwistedContraction_bidiskHalfDiag {r α : ℂ} (hr : ‖r‖ = 1) (hα : ‖α‖ ≤ 1) :
    IsTwistedContraction ![bidiskHalfDiagFst r α hr, bidiskHalfDiagSnd r α hr] :=
  isTwistedContraction_fin_two_iff.mpr (isDoublyTwistedContraction_bidiskHalfDiag hr hα)

/-- Genuine non-commutativity: when `α ≠ 0` and `r ≠ 1`, `bidiskHalfDiagFst` and
`bidiskHalfDiagSnd` do not commute. -/
theorem bidiskHalfDiag_not_commute {r α : ℂ} (hr : ‖r‖ = 1) (hα : α ≠ 0) (hr1 : r ≠ 1) :
    bidiskHalfDiagFst r α hr ∘L bidiskHalfDiagSnd r α hr ≠
      bidiskHalfDiagSnd r α hr ∘L bidiskHalfDiagFst r α hr := by
  intro heq
  let v := WithLp.toLp 2 (bidiskMonomial 0 0, (0 : HardySpace (Fin 2) ℂ))
  have hv := congrArg WithLp.fst (DFunLike.congr_fun heq v)
  simp only [bidiskHalfDiagFst, bidiskHalfDiagSnd, ← withLpProdMap_comp, withLpProdMap_apply,
    WithLp.toLp_fst, comp_apply, v, bidiskHalfShiftSnd_bidiskMonomial,
    bidiskHalfShiftFst_bidiskMonomial, map_smul, smul_smul, Nat.zero_add, pow_zero, pow_one,
    mul_one] at hv
  have h11 : bidiskMonomial 1 1 ≠ 0 := by
    intro h0
    have hn := norm_bidiskMonomial 1 1
    rw [h0, norm_zero] at hn
    exact one_ne_zero hn.symm
  have hscalar : α * (α * r / 2) = α / 2 * α := by
    have hsub : (α * (α * r / 2) - α / 2 * α) • bidiskMonomial 1 1 = 0 := by
      rw [sub_smul, hv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h11)
  have hne : α * α / 2 ≠ 0 := div_ne_zero (mul_ne_zero hα hα) two_ne_zero
  apply hr1
  apply mul_left_cancel₀ hne
  linear_combination hscalar

end RadialHalfExample

/-! ### 2. Isometric Twisted Pair Failing the Adjoint-Twist Condition -/

section IsometricCounterexample

/-- Weighted shift isometry `B_r` on `HardySpace Unit ℂ` (`‖r‖ = 1`), sending
`z^n ↦ r^{n + 1} • z^{n + 1}`. -/
noncomputable def phaseShiftOp (r : ℂ) (hr : ‖r‖ = 1) :
    HardySpace Unit ℂ →L[ℂ] HardySpace Unit ℂ :=
  diskPhaseDiag r hr ∘L coordShift Unit ℂ ()

@[simp, grind =]
theorem phaseShiftOp_diskMonomial (r : ℂ) (hr : ‖r‖ = 1) (n : ℕ) :
    phaseShiftOp r hr (diskMonomial n) = (r ^ (n + 1)) • diskMonomial (n + 1) := by
  have h1 := weightedDiskShift_diskMonomial 1 n
  simp only [weightedDiskShift_def, one_smul] at h1
  rw [phaseShiftOp, comp_apply, h1, diskPhaseDiag_diskMonomial]

/-- `phaseShiftOp r hr` is an isometry on `HardySpace Unit ℂ`. -/
theorem isometry_phaseShiftOp (r : ℂ) (hr : ‖r‖ = 1) : Isometry (phaseShiftOp r hr) :=
  (isometry_diskPhaseDiag r hr).comp (isometry_coordShift ())

/-- Forward twist relation `B_r M_z = r M_z B_r` on `HardySpace Unit ℂ`. -/
theorem phaseShiftOp_comp_coordShift (r : ℂ) (hr : ‖r‖ = 1) :
    phaseShiftOp r hr ∘L coordShift Unit ℂ () =
      r • (coordShift Unit ℂ () ∘L phaseShiftOp r hr) := by
  rw [phaseShiftOp, ← comp_assoc, diskPhaseDiag_comp_coordShift, smul_comp, comp_assoc]

/-- `(M_z† ∘L B_r)(z^n) = r^{n + 1} • z^n` for all `n : ℕ`. -/
theorem coordShift_adjoint_comp_phaseShiftOp_diskMonomial (r : ℂ) (hr : ‖r‖ = 1) (n : ℕ) :
    ((coordShift Unit ℂ ())† ∘L phaseShiftOp r hr) (diskMonomial n) =
      (r ^ (n + 1)) • diskMonomial n := by
  have hs := weightedDiskShift_adjoint_diskMonomial_succ 1 n
  simp only [weightedDiskShift_def, one_smul, star_one] at hs
  rw [comp_apply, phaseShiftOp_diskMonomial, map_smul, hs]

/-- `(B_r ∘L M_z†)(1) = 0` at `1 = diskMonomial 0 = constVec Unit 1`. -/
theorem phaseShiftOp_comp_coordShift_adjoint_constVec (r : ℂ) (hr : ‖r‖ = 1) :
    (phaseShiftOp r hr ∘L (coordShift Unit ℂ ())†) (constVec Unit 1) = 0 := by
  have h0 := weightedDiskShift_adjoint_diskMonomial_zero 1
  simp only [weightedDiskShift_def, one_smul, diskMonomial_zero] at h0
  rw [comp_apply, h0, map_zero]

/-- For every `r` with `‖r‖ = 1`, `M_z† ∘L B_r ≠ r • (B_r ∘L M_z†)`. -/
theorem coordShift_adjoint_comp_phaseShiftOp_ne (r : ℂ) (hr : ‖r‖ = 1) :
    (coordShift Unit ℂ ())† ∘L phaseShiftOp r hr ≠
      r • (phaseShiftOp r hr ∘L (coordShift Unit ℂ ())†) := by
  intro heq
  have heval := DFunLike.congr_fun heq (diskMonomial 0)
  rw [coordShift_adjoint_comp_phaseShiftOp_diskMonomial, zero_add, pow_one, smul_apply,
    diskMonomial_zero, phaseShiftOp_comp_coordShift_adjoint_constVec, smul_zero] at heval
  have hn := congrArg norm heval
  rw [norm_smul, hr, norm_constVec, norm_one, mul_one, norm_zero] at hn
  exact one_ne_zero hn

/-- First bidisk isometry `T₁ = B_r ⊗ M_z` on `HardySpace (Fin 2) ℂ`. -/
noncomputable def bidiskPhaseIsoFst (r : ℂ) (hr : ‖r‖ = 1) :
    HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  bidiskSplitEquiv.symm.conjStarAlgEquiv
    (coordShift Unit (HardySpace Unit ℂ) () ∘L mapCoeffCLM Unit (phaseShiftOp r hr))

/-- Second bidisk isometry `T₂ = M_z ⊗ I = coordShift (Fin 2) ℂ 0` on `HardySpace (Fin 2) ℂ`. -/
noncomputable def bidiskPhaseIsoSnd : HardySpace (Fin 2) ℂ →L[ℂ] HardySpace (Fin 2) ℂ :=
  coordShift (Fin 2) ℂ 0

theorem bidiskPhaseIsoSnd_eq_conj :
    bidiskPhaseIsoSnd =
      bidiskSplitEquiv.symm.conjStarAlgEquiv (mapCoeffCLM Unit (coordShift Unit ℂ ())) := by
  simpa [bidiskPhaseIsoSnd, bidiskHalfShiftSnd, weightedDiskShift_def] using
    bidiskHalfShiftSnd_eq_conj 1

@[simp]
theorem bidiskPhaseIsoFst_bidiskMonomial (r : ℂ) (hr : ‖r‖ = 1) (m₁ m₂ : ℕ) :
    bidiskPhaseIsoFst r hr (bidiskMonomial m₁ m₂) =
      (r ^ (m₁ + 1)) • bidiskMonomial (m₁ + 1) (m₂ + 1) := by
  apply bidiskSplitEquiv.injective
  rw [bidiskPhaseIsoFst, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply, comp_apply,
    bidiskSplitEquiv_bidiskMonomial, mapCoeffCLM_monomialVec, phaseShiftOp_diskMonomial,
    coordShift_monomialVec, ← Finsupp.single_add, monomialVec_smul, map_smul,
    bidiskSplitEquiv_bidiskMonomial]

@[simp]
theorem bidiskPhaseIsoSnd_bidiskMonomial (m₁ m₂ : ℕ) :
    bidiskPhaseIsoSnd (bidiskMonomial m₁ m₂) = bidiskMonomial (m₁ + 1) m₂ := by
  simpa [bidiskPhaseIsoSnd, bidiskHalfShiftSnd] using bidiskHalfShiftSnd_bidiskMonomial 1 m₁ m₂

/-- `bidiskPhaseIsoFst r hr` is an isometry on `HardySpace (Fin 2) ℂ`. -/
theorem isometry_bidiskPhaseIsoFst (r : ℂ) (hr : ‖r‖ = 1) : Isometry (bidiskPhaseIsoFst r hr) :=
  bidiskSplitEquiv.symm.isometry.comp
    (((isometry_coordShift ()).comp (isometry_mapCoeffCLM (isometry_phaseShiftOp r hr))).comp
      bidiskSplitEquiv.isometry)

/-- `bidiskPhaseIsoSnd` is an isometry on `HardySpace (Fin 2) ℂ`. -/
theorem isometry_bidiskPhaseIsoSnd : Isometry bidiskPhaseIsoSnd := isometry_coordShift 0

/-- Forward twist relation `T₁ ∘L T₂ = r • (T₂ ∘L T₁)` on `HardySpace (Fin 2) ℂ`. -/
theorem bidiskPhaseIsoFst_comp_snd (r : ℂ) (hr : ‖r‖ = 1) :
    bidiskPhaseIsoFst r hr ∘L bidiskPhaseIsoSnd =
      r • (bidiskPhaseIsoSnd ∘L bidiskPhaseIsoFst r hr) := by
  refine ext_bidiskMonomial fun m₁ m₂ ↦ ?_
  rw [comp_apply, bidiskPhaseIsoSnd_bidiskMonomial, bidiskPhaseIsoFst_bidiskMonomial,
    smul_apply, comp_apply, bidiskPhaseIsoFst_bidiskMonomial, map_smul,
    bidiskPhaseIsoSnd_bidiskMonomial, smul_smul, pow_succ']

/-- Failure of the adjoint twist relation `T₂† ∘L T₁ ≠ r • (T₁ ∘L T₂†)` on `HardySpace (Fin 2) ℂ`
for every `‖r‖ = 1`. -/
theorem bidiskPhaseIso_adjoint_snd_comp_fst_ne (r : ℂ) (hr : ‖r‖ = 1) :
    bidiskPhaseIsoSnd† ∘L bidiskPhaseIsoFst r hr ≠
      r • (bidiskPhaseIsoFst r hr ∘L bidiskPhaseIsoSnd†) := by
  intro heq
  have heval := DFunLike.congr_fun heq (bidiskMonomial 0 0)
  have h1 : (bidiskPhaseIsoSnd†) (bidiskMonomial 0 0) = 0 := by
    simpa [bidiskPhaseIsoSnd, bidiskHalfShiftSnd] using bidiskHalfShiftSnd_adjoint_zero 1 0
  have h2 : (bidiskPhaseIsoSnd†) (bidiskMonomial 1 1) = bidiskMonomial 0 1 := by
    simpa [bidiskPhaseIsoSnd, bidiskHalfShiftSnd] using bidiskHalfShiftSnd_adjoint_succ 1 0 1
  rw [comp_apply, bidiskPhaseIsoFst_bidiskMonomial, zero_add, pow_one, map_smul, h2,
    smul_apply, comp_apply, h1, map_zero, smul_zero] at heval
  have hn := congrArg norm heval
  rw [norm_smul, hr, norm_bidiskMonomial, mul_one, norm_zero] at hn
  exact one_ne_zero hn

/-- Block-diagonal isometry `T₁' = diag(T₁, T₂)` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
noncomputable def bidiskPhaseIsoDiagFst (r : ℂ) (hr : ‖r‖ = 1) :
    WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
      WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) :=
  (bidiskPhaseIsoFst r hr).withLpProdMap 2 bidiskPhaseIsoSnd

/-- Block-diagonal isometry `T₂' = diag(T₂, T₁)` on `H²(𝔻²) ⊕ H²(𝔻²)`. -/
noncomputable def bidiskPhaseIsoDiagSnd (r : ℂ) (hr : ‖r‖ = 1) :
    WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
      WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) :=
  bidiskPhaseIsoSnd.withLpProdMap 2 (bidiskPhaseIsoFst r hr)

/-- On `H²(𝔻²) ⊕ H²(𝔻²)`, `T₁'` and `T₂'` are isometries, `U = diag(r I, star r I)` is unitary,
`T₁' T₂' = U T₂' T₁'`, `T₁' U = U T₁'`, and `T₂' U = U T₂'`, yet `(T₂')† T₁' ≠ U T₁' (T₂')†`. -/
theorem bidiskPhaseIsoDiag_relations (r : ℂ) (hr : ‖r‖ = 1) :
    Isometry (bidiskPhaseIsoDiagFst r hr) ∧
      Isometry (bidiskPhaseIsoDiagSnd r hr) ∧
      bidiskPhaseTwist r ∈
        unitary (WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ) →L[ℂ]
          WithLp 2 (HardySpace (Fin 2) ℂ × HardySpace (Fin 2) ℂ)) ∧
      bidiskPhaseIsoDiagFst r hr ∘L bidiskPhaseIsoDiagSnd r hr =
        bidiskPhaseTwist r ∘L bidiskPhaseIsoDiagSnd r hr ∘L bidiskPhaseIsoDiagFst r hr ∧
      bidiskPhaseIsoDiagFst r hr ∘L bidiskPhaseTwist r =
        bidiskPhaseTwist r ∘L bidiskPhaseIsoDiagFst r hr ∧
      bidiskPhaseIsoDiagSnd r hr ∘L bidiskPhaseTwist r =
        bidiskPhaseTwist r ∘L bidiskPhaseIsoDiagSnd r hr ∧
      (bidiskPhaseIsoDiagSnd r hr)† ∘L bidiskPhaseIsoDiagFst r hr ≠
        bidiskPhaseTwist r ∘L bidiskPhaseIsoDiagFst r hr ∘L (bidiskPhaseIsoDiagSnd r hr)† := by
  refine ⟨isometry_withLpProdMap (isometry_bidiskPhaseIsoFst r hr) isometry_bidiskPhaseIsoSnd,
    isometry_withLpProdMap isometry_bidiskPhaseIsoSnd (isometry_bidiskPhaseIsoFst r hr),
    bidiskPhaseTwist_mem_unitary hr, ?_, ?_, ?_, ?_⟩
  · have hsr : star r * r = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr, one_pow,
        Complex.ofReal_one]
    have h21 : bidiskPhaseIsoSnd ∘L bidiskPhaseIsoFst r hr =
        star r • (bidiskPhaseIsoFst r hr ∘L bidiskPhaseIsoSnd) := by
      rw [bidiskPhaseIsoFst_comp_snd r hr, smul_smul, hsr, one_smul]
    simp only [bidiskPhaseIsoDiagFst, bidiskPhaseIsoDiagSnd, bidiskPhaseTwist,
      ← withLpProdMap_comp, smul_comp, one_comp_eq]
    exact congrArg₂ (fun a b ↦ a.withLpProdMap 2 b) (bidiskPhaseIsoFst_comp_snd r hr) h21
  · simp only [bidiskPhaseIsoDiagFst, bidiskPhaseTwist, ← withLpProdMap_comp,
      comp_smul, smul_comp, comp_one_eq, one_comp_eq]
  · simp only [bidiskPhaseIsoDiagSnd, bidiskPhaseTwist, ← withLpProdMap_comp,
      comp_smul, smul_comp, comp_one_eq, one_comp_eq]
  · intro heq
    apply bidiskPhaseIso_adjoint_snd_comp_fst_ne r hr
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hv := congrArg WithLp.fst
      (DFunLike.congr_fun heq (WithLp.toLp 2 (f, (0 : HardySpace (Fin 2) ℂ))))
    simpa [bidiskPhaseIsoDiagFst, bidiskPhaseIsoDiagSnd, bidiskPhaseTwist, adjoint_withLpProdMap,
      ← withLpProdMap_comp, smul_comp, one_comp_eq] using hv

/-- `(T₁', T₂')` is not a doubly twisted pair on `H²(𝔻²) ⊕ H²(𝔻²)` with twist
`bidiskPhaseTwist r`. -/
theorem not_isDoublyTwistedWith_bidiskPhaseIso (r : ℂ) (hr : ‖r‖ = 1) :
    ¬ IsDoublyTwistedWith (bidiskPhaseTwist r) (bidiskPhaseIsoDiagFst r hr)
        (bidiskPhaseIsoDiagSnd r hr) := fun h ↦
  (bidiskPhaseIsoDiag_relations r hr).2.2.2.2.2.2
    (isDoublyTwistedWith_iff_adjoint_snd.mp h).2.2.1

/-- Equivalently, `![T₁', T₂']` is not a $\mathcal{U}_2$-twisted isometry with twist
`pairUnitaryTwist (bidiskPhaseTwist r)`. -/
theorem not_isTwistedIsometryWith_bidiskPhaseIso (r : ℂ) (hr : ‖r‖ = 1) :
    ¬ IsTwistedIsometryWith (pairUnitaryTwist (bidiskPhaseTwist r))
        ![bidiskPhaseIsoDiagFst r hr, bidiskPhaseIsoDiagSnd r hr] := fun h ↦
  not_isDoublyTwistedWith_bidiskPhaseIso r hr
    (isTwistedTupleWith_pairUnitaryTwist_iff.mp h.2)

end IsometricCounterexample

end Papers.arxiv_2207_02115
