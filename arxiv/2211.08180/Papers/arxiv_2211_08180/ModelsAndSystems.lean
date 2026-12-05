module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.LinearAlgebra.LinearSet.MinimumSize
public import Papers.arxiv_2211_08180.Defs
public import TauCeti.InformationTheory.Coding.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Divisible Linear Rank Metric Codes: Vector Codes and Linearized Polynomial Codes

This module formalizes Subsections 3.2 and 3.3 of Olga Polverino, Paolo Santonastaso, John
Sheekey, and Ferdinando Zullo, *"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180` (IEEE
Transactions on Information Theory, 2023):

1. **Subsection 3.2 — Vector codes and matrix expansion `Γ_q` (`main.tex:299-366`)**:
   - Reuses `RankMetric.vectorRankWeight`, `RankMetric.basisCoordMatrix`,
     `RankMetric.basisCoordMatrixLinearEquiv`, and `RankMetric.rank_basisCoordMatrix` from
     `PaperLib.InformationTheory.Coding.Gabidulin`.
   - `vectorRankDist`, `minVectorRankDist`, `IsDivisibleVectorCode`, `IsVectorRankCodeParams`.
   - Column-wise matrix expansion `RankMetric.basisCoordMatrixLinearEquiv` (`Γ_q`), proving
     distance preservation (`rankDist_basisCoordMatrix_eq`), Equation (2) (`\label{eq:Gammaqlin}`,
     `basisCoordMatrix_smul`), Proposition 3.2 (`isFqMLinearMatrixCode_map_basisCoordMatrix` and
     the Singer-cycle conjugacy converse `exists_equiv_preimage_basisCoordMatrix_submodule`), and
     `ArisesFromExtensionVectorCode` (`arisesFromExtensionVectorCode_dvd_and_divisible`).
2. **Subsection 3.3 — Linearized polynomial codes (`main.tex:367-412`)**:
   - Endomorphism rank (`linPolyRank`), polynomial evaluation bridge
     (`existsUnique_qLinearized_repr`), code equivalence (`AreEquivLinPolyCodes`), left idealizer
     (`linPolyLeftIdealizer`), `IsFqMLinearLinPolyCode`, Remark 3.3
     (`exists_equiv_linPoly_submodule`), and the rank-preserving evaluation isomorphism `ev_B`
     (`evalBasisEquiv`, `vectorRankWeight_evalBasisEquiv`).

## Main declarations

* `Papers.arxiv_2211_08180.vectorRankDist`, `Papers.arxiv_2211_08180.minVectorRankDist`,
  `Papers.arxiv_2211_08180.IsDivisibleVectorCode`,
  `Papers.arxiv_2211_08180.IsVectorRankCodeParams`
* `Papers.arxiv_2211_08180.isFqMLinearMatrixCode_map_basisCoordMatrix`,
  `Papers.arxiv_2211_08180.exists_equiv_preimage_basisCoordMatrix_submodule`,
  `Papers.arxiv_2211_08180.ArisesFromExtensionVectorCode`
* `Papers.arxiv_2211_08180.linPolyRank`, `Papers.arxiv_2211_08180.AreEquivLinPolyCodes`,
  `Papers.arxiv_2211_08180.linPolyLeftIdealizer`,
  `Papers.arxiv_2211_08180.IsFqMLinearLinPolyCode`,
  `Papers.arxiv_2211_08180.exists_equiv_linPoly_submodule`,
  `Papers.arxiv_2211_08180.evalBasisEquiv`,
  `Papers.arxiv_2211_08180.vectorRankWeight_evalBasisEquiv`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`):
  * Subsection 3.2 (`main.tex:299-366`): `vectorRankDist`,
    `minVectorRankDist`, `IsDivisibleVectorCode`, `IsVectorRankCodeParams`,
    `basisCoordMatrix_smul`, `rankDist_basisCoordMatrix_eq`,
    `isFqMLinearMatrixCode_map_basisCoordMatrix`,
    `exists_equiv_preimage_basisCoordMatrix_submodule`, `ArisesFromExtensionVectorCode`,
    `arisesFromExtensionVectorCode_dvd_and_divisible`.
  * Subsection 3.3 (`main.tex:367-412`): `linPolyRank`, `existsUnique_qLinearized_repr`,
    `AreEquivLinPolyCodes`, `linPolyLeftIdealizer`, `IsFqMLinearLinPolyCode`,
    `exists_equiv_linPoly_submodule`, `evalBasisEquiv`, `vectorRankWeight_evalBasisEquiv`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. Subsection 3.2 — Vector Rank Metric Codes and Matrix Expansion `Γ_q` -/

section VectorCodes

theorem vectorRankWeight_smul_unit (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (c : Eˣ) (v : n → E) :
    RankMetric.vectorRankWeight F ((c : E) • v) = RankMetric.vectorRankWeight F v := by
  rw [RankMetric.vectorRankWeight_def, RankMetric.vectorRankWeight_def]
  let φ : E ≃ₗ[F] E :=
    { toFun := fun x ↦ (c : E) * x
      invFun := fun x ↦ (↑c⁻¹ : E) * x
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ mul_add (c : E) x y
      map_smul' := fun a x ↦ by simp [Algebra.smul_def, mul_left_comm] }
  have hspan : Submodule.span F (Set.range ((c : E) • v)) =
      (Submodule.span F (Set.range v)).map φ.toLinearMap := by
    rw [Submodule.map_span]
    congr 1
    ext z
    simp [φ, smul_eq_mul]
  rw [hspan, LinearEquiv.finrank_map_eq]

/-- The `F`-rank distance `d_q(x, y) = w_q(x - y)` on `n → E` (`main.tex:307`). -/
noncomputable def vectorRankDist (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (x y : n → E) : ℕ :=
  RankMetric.vectorRankWeight F (x - y)

theorem vectorRankDist_def (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (x y : n → E) :
    vectorRankDist F x y = RankMetric.vectorRankWeight F (x - y) := by rfl

/-- Minimum rank distance `d(C) = min {w_q(x) | x ∈ C, x ≠ 0}` of a linear vector code
`C : TauCeti.LinearCode E n` (`main.tex:314`). -/
noncomputable def minVectorRankDist (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (C : TauCeti.LinearCode E n) : ℕ :=
  sInf (RankMetric.vectorRankWeight F '' {x : n → E | x ∈ C ∧ x ≠ 0})

theorem minVectorRankDist_def (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (C : TauCeti.LinearCode E n) :
    minVectorRankDist F C =
      sInf (RankMetric.vectorRankWeight F '' {x : n → E | x ∈ C ∧ x ≠ 0}) := by rfl

@[grind =]
theorem minVectorRankDist_bot (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E] :
    minVectorRankDist F (⊥ : TauCeti.LinearCode E n) = 0 := by
  rw [minVectorRankDist_def]
  have hemp : RankMetric.vectorRankWeight F ''
      {x : n → E | x ∈ (⊥ : TauCeti.LinearCode E n) ∧ x ≠ 0} = ∅ := by
    ext d; simp
  rw [hemp, Nat.sInf_empty]

theorem minVectorRankDist_le_of_mem (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    {C : TauCeti.LinearCode E n} {x : n → E} (hx : x ∈ C) (hne : x ≠ 0) :
    minVectorRankDist F C ≤ RankMetric.vectorRankWeight F x := by
  rw [minVectorRankDist_def]
  exact Nat.sInf_le ⟨x, ⟨hx, hne⟩, rfl⟩

theorem exists_mem_ne_zero_vectorRankWeight_eq_minVectorRankDist
    (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    {C : TauCeti.LinearCode E n} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ RankMetric.vectorRankWeight F x = minVectorRankDist F C := by
  rw [minVectorRankDist_def]
  obtain ⟨x₀, hx₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : (RankMetric.vectorRankWeight F '' {x : n → E | x ∈ C ∧ x ≠ 0}).Nonempty :=
    ⟨RankMetric.vectorRankWeight F x₀, x₀, ⟨hx₀, hne₀⟩, rfl⟩
  obtain ⟨x, ⟨hx, hne'⟩, hx_eq⟩ := Nat.sInf_mem hne
  exact ⟨x, hx, hne', hx_eq⟩

theorem le_minVectorRankDist_iff (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    {C : TauCeti.LinearCode E n} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minVectorRankDist F C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ RankMetric.vectorRankWeight F x := by
  refine ⟨fun h x hx hne ↦ h.trans (minVectorRankDist_le_of_mem F hx hne), fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀, hne₀, heq⟩ := exists_mem_ne_zero_vectorRankWeight_eq_minVectorRankDist F hC
  rw [← heq]
  exact h x₀ hx₀ hne₀

/-- A linear vector rank metric code `C : TauCeti.LinearCode E n` is `e`-divisible over `F` if
every codeword `v ∈ C` has `e ∣ RankMetric.vectorRankWeight F v`. -/
def IsDivisibleVectorCode (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (e : ℕ) (C : TauCeti.LinearCode E n) : Prop :=
  ∀ v ∈ C, e ∣ RankMetric.vectorRankWeight F v

theorem isDivisibleVectorCode_def (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (e : ℕ) (C : TauCeti.LinearCode E n) :
    IsDivisibleVectorCode F e C = ∀ v ∈ C, e ∣ RankMetric.vectorRankWeight F v := by rfl

@[simp, grind =]
theorem isDivisibleVectorCode_iff {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {e : ℕ} {C : TauCeti.LinearCode E n} :
    IsDivisibleVectorCode F e C ↔ ∀ v ∈ C, e ∣ RankMetric.vectorRankWeight F v := by rfl

/-- Parameter predicate stating that `C : TauCeti.LinearCode E (Fin n)` is an `[n, k, d]_{E/F}`
vector rank metric code (`main.tex:312-315`). -/
def IsVectorRankCodeParams (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (k d : ℕ) (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  Module.finrank E C = k ∧ minVectorRankDist F C = d

theorem isVectorRankCodeParams_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (k d : ℕ) (C : TauCeti.LinearCode E (Fin n)) :
    IsVectorRankCodeParams F k d C =
      (Module.finrank E C = k ∧ minVectorRankDist F C = d) := by rfl

@[simp, grind =]
theorem isVectorRankCodeParams_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n k d : ℕ} {C : TauCeti.LinearCode E (Fin n)} :
    IsVectorRankCodeParams F k d C ↔
      Module.finrank E C = k ∧ minVectorRankDist F C = d := by rfl

/-- Column expansion identity `x i = ∑ j, RankMetric.basisCoordMatrix b x j i • b j`
(`main.tex:331`). -/
theorem sum_basisCoordMatrix_smul {F E m n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype m] (b : Module.Basis m F E) (x : n → E) (i : n) :
    (∑ j : m, RankMetric.basisCoordMatrix b x j i • b j) = x i := by
  simp only [RankMetric.basisCoordMatrix_apply]
  exact b.sum_repr (x i)

/-- **`Γ_q` is a rank-distance isometry** (`main.tex:335`). -/
theorem rankDist_basisCoordMatrix_eq {F E m n : Type*} [Field F] [Field E] [Algebra F E]
    [Finite m] [Fintype n] (b : Module.Basis m F E) (x y : n → E) :
    RankMetric.rankDist (RankMetric.basisCoordMatrix b x) (RankMetric.basisCoordMatrix b y) =
      vectorRankDist F x y := by
  have hsub : RankMetric.basisCoordMatrix b x - RankMetric.basisCoordMatrix b y =
      RankMetric.basisCoordMatrix b (x - y) := by
    ext j i
    simp
  rw [RankMetric.rankDist_def, hsub, RankMetric.rank_basisCoordMatrix, vectorRankDist_def]

/-- **Equation (2)** (`\label{eq:Gammaqlin}`, `main.tex:352-354`): for every `α : E` and
`c : n → E`, `RankMetric.basisCoordMatrix b (α • c)` equals
`LinearMap.toMatrix b b (LinearMap.mulLeft F α) * RankMetric.basisCoordMatrix b c`. -/
theorem basisCoordMatrix_smul {F E m n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype m] [DecidableEq m] (b : Module.Basis m F E) (α : E) (c : n → E) :
    RankMetric.basisCoordMatrix b (α • c) =
      LinearMap.toMatrix b b (LinearMap.mulLeft F α) * RankMetric.basisCoordMatrix b c := by
  ext j i
  have hmul := congr_fun
    (LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft F α) (c i)) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul.symm

/-- **Proposition 3.2, Forward Direction** (`main.tex:338-355`): if `C : TauCeti.LinearCode E n` is
an `E`-linear vector rank metric code, then
`(C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv b).toLinearMap` is an `E`-linear
matrix rank metric code (`IsFqMLinearMatrixCode E`). -/
theorem isFqMLinearMatrixCode_map_basisCoordMatrix {F E m n : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype m] [DecidableEq m] (b : Module.Basis m F E)
    (C : TauCeti.LinearCode E n) :
    IsFqMLinearMatrixCode E
      ((C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv b).toLinearMap) := by
  let _ : FiniteDimensional F E := Module.Basis.finiteDimensional_of_finite b
  have hm_ne : Nonempty m := by
    by_contra hempty
    let _ : IsEmpty m := not_nonempty_iff.mp hempty
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero] at hpos
    omega
  obtain ⟨i₀⟩ := hm_ne
  let _ : Nontrivial (Matrix m m F) :=
    ⟨⟨1, 0, fun h ↦
      (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun (congr_fun h i₀) i₀)⟩⟩
  let τ : E →+* Matrix m m F :=
    (LinearMap.toMatrixAlgEquiv b).toRingHom.comp (Algebra.lmul F E).toRingHom
  have hτ_inj : Function.Injective τ := RingHom.injective τ
  rw [isFqMLinearMatrixCode_iff]
  refine ⟨τ.range, ?_, ⟨(RingEquiv.ofBijective τ.rangeRestrict
    ⟨fun x y h ↦ hτ_inj (congr_arg Subtype.val h), τ.rangeRestrict_surjective⟩).symm⟩⟩
  rintro M ⟨α, rfl⟩
  rw [mem_leftIdealizer_iff]
  rintro _ ⟨c, hcC, rfl⟩
  refine ⟨α • c, C.smul_mem α hcC, ?_⟩
  change RankMetric.basisCoordMatrixLinearEquiv b (α • c) =
    τ α * RankMetric.basisCoordMatrixLinearEquiv b c
  rw [RankMetric.basisCoordMatrixLinearEquiv_apply, RankMetric.basisCoordMatrixLinearEquiv_apply,
    basisCoordMatrix_smul b α c]
  rfl

/-- Every ring embedding `ψ₀ : E →+* Matrix m m F` over finite fields with `[E : F] = |m|` can be
precomposed with a ring automorphism `σE : E ≃+* E` to become an `F`-algebra homomorphism
`E →ₐ[F] Matrix m m F`. -/
private lemma exists_algHom_of_ringHom_matrix {F E m : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Fintype m] [DecidableEq m]
    (b : Module.Basis m F E) (ψ₀ : E →+* Matrix m m F) :
    ∃ σE : E ≃+* E,
      ∀ d : F, ψ₀ (σE (algebraMap F E d)) = d • (1 : Matrix m m F) := by
  classical
  let _ : FiniteDimensional F E := Module.Basis.finiteDimensional_of_finite b
  let _ : Finite E := Module.finite_of_finite F
  have hcard_vec : Nat.card (m → F) = Nat.card E := by
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype E := Fintype.ofFinite E
    have hdim : Module.finrank F E = Fintype.card m := Module.finrank_eq_card_basis b
    have hE := Module.natCard_eq_pow_finrank (K := F) (V := E)
    rw [hdim] at hE
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact hE.symm
  have hm_ne : Nonempty m := by
    by_contra hempty
    let _ : IsEmpty m := not_nonempty_iff.mp hempty
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero] at hpos
    omega
  obtain ⟨i₀⟩ := hm_ne
  let _ : Nontrivial (Matrix m m F) :=
    ⟨⟨1, 0, fun h ↦
      (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun (congr_fun h i₀) i₀)⟩⟩
  let v₀ : m → F := Pi.single i₀ 1
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have := congr_fun h i₀
    simp [v₀] at this
  have heval_inj : Function.Injective (fun α : E ↦ ψ₀ α *ᵥ v₀) := by
    intro α β h
    change ψ₀ α *ᵥ v₀ = ψ₀ β *ᵥ v₀ at h
    by_contra hne
    have hsub : ψ₀ (α - β) *ᵥ v₀ = 0 := by
      rw [map_sub, Matrix.sub_mulVec, h, sub_self]
    have hinv : ψ₀ (α - β)⁻¹ * ψ₀ (α - β) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
    have hv₀0 : v₀ = 0 := by
      calc v₀ = 1 *ᵥ v₀ := (Matrix.one_mulVec v₀).symm
        _ = (ψ₀ (α - β)⁻¹ * ψ₀ (α - β)) *ᵥ v₀ := by rw [hinv]
        _ = ψ₀ (α - β)⁻¹ *ᵥ (ψ₀ (α - β) *ᵥ v₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsub, Matrix.mulVec_zero]
    exact hv₀_ne hv₀0
  let _ : Finite (m → F) := Pi.finite
  have heval_bij : Function.Bijective (fun α : E ↦ ψ₀ α *ᵥ v₀) := by
    refine ⟨heval_inj, ?_⟩
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype F := Fintype.ofFinite F
    have hcard_fin : Fintype.card E = Fintype.card (m → F) := by
      simpa [Nat.card_eq_fintype_card] using hcard_vec.symm
    exact (Fintype.bijective_iff_injective_and_card (fun α : E ↦ ψ₀ α *ᵥ v₀)).mpr
      ⟨heval_inj, hcard_fin⟩ |>.2
  have hscalar_in_ψ₀ : ∀ c : F, ∃ α : E, ψ₀ α = c • (1 : Matrix m m F) := by
    intro c
    obtain ⟨α, hα⟩ := heval_bij.2 (c • v₀)
    change ψ₀ α *ᵥ v₀ = c • v₀ at hα
    refine ⟨α, ?_⟩
    have hmulVec_eq : ∀ w : m → F, ψ₀ α *ᵥ w = (c • (1 : Matrix m m F)) *ᵥ w := by
      intro w
      obtain ⟨β, rfl⟩ := heval_bij.2 w
      change ψ₀ α *ᵥ (ψ₀ β *ᵥ v₀) = (c • (1 : Matrix m m F)) *ᵥ (ψ₀ β *ᵥ v₀)
      calc ψ₀ α *ᵥ (ψ₀ β *ᵥ v₀)
          = (ψ₀ α * ψ₀ β) *ᵥ v₀ := Matrix.mulVec_mulVec _ _ _
        _ = (ψ₀ β * ψ₀ α) *ᵥ v₀ := by rw [← map_mul, mul_comm, map_mul]
        _ = ψ₀ β *ᵥ (ψ₀ α *ᵥ v₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = ψ₀ β *ᵥ (c • v₀) := by rw [hα]
        _ = c • (ψ₀ β *ᵥ v₀) := Matrix.mulVec_smul _ _ _
        _ = (c • (1 : Matrix m m F)) *ᵥ (ψ₀ β *ᵥ v₀) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext r s
    have := congr_fun (hmulVec_eq (Pi.single s 1)) r
    simpa [Matrix.mulVec] using this
  have hmem_base : ∀ c : F, ∀ α : E, ψ₀ α = c • (1 : Matrix m m F) →
      ∃ d : F, algebraMap F E d = α := by
    intro c α hα
    let _ : Fintype F := Fintype.ofFinite F
    have hpow : α ^ Nat.card F = α := by
      apply ψ₀.injective
      rw [map_pow, hα, smul_pow, one_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hbot : α ∈ IntermediateField.frobeniusPow F E 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one]
      exact hpow
    rw [IntermediateField.frobeniusPow_one] at hbot
    exact IntermediateField.mem_bot.mp hbot
  let gFun : F → E := fun c ↦ Classical.choose (hscalar_in_ψ₀ c)
  have hg_spec : ∀ c : F, ψ₀ (gFun c) = c • (1 : Matrix m m F) :=
    fun c ↦ Classical.choose_spec (hscalar_in_ψ₀ c)
  let dFun : F → F := fun c ↦ Classical.choose (hmem_base c (gFun c) (hg_spec c))
  have hd_spec : ∀ c : F, algebraMap F E (dFun c) = gFun c :=
    fun c ↦ Classical.choose_spec (hmem_base c (gFun c) (hg_spec c))
  have hψ_d : ∀ c : F, ψ₀ (algebraMap F E (dFun c)) = c • (1 : Matrix m m F) := by
    intro c; rw [hd_spec, hg_spec]
  let dHom : F →+* F :=
    { toFun := dFun
      map_one' := (algebraMap F E).injective (ψ₀.injective (by
        rw [hψ_d 1, map_one, map_one, one_smul]))
      map_mul' := fun x y ↦ (algebraMap F E).injective (ψ₀.injective (by
        rw [hψ_d (x * y), map_mul, map_mul, hψ_d x, hψ_d y,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]))
      map_zero' := (algebraMap F E).injective (ψ₀.injective (by
        rw [hψ_d 0, map_zero, map_zero, zero_smul]))
      map_add' := fun x y ↦ (algebraMap F E).injective (ψ₀.injective (by
        rw [hψ_d (x + y), map_add, map_add, hψ_d x, hψ_d y, add_smul])) }
  have hd_bij : Function.Bijective dHom :=
    ⟨dHom.injective, Finite.injective_iff_surjective.mp dHom.injective⟩
  let dEquiv : F ≃+* F := RingEquiv.ofBijective dHom hd_bij
  let p : ℕ := ringChar F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : CharP F p := ringChar.of_eq rfl
  let _ : CharP E p := (RingHom.charP_iff_charP (algebraMap F E) p).mp inferInstance
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have hcomp_zmod : (algebraMap F E).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) E :=
    Subsingleton.elim _ _
  let _ : IsScalarTower (ZMod p) F E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (RingHom.congr_fun hcomp_zmod c).symm
  let dGal : Gal(F / ZMod p) :=
    { dEquiv with
      commutes' := fun c ↦ by
        have h : dEquiv.toRingHom.comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F :=
          Subsingleton.elim _ _
        exact RingHom.congr_fun h c }
  have hsurj := AlgHom.restrictNormalHom_surjective (IsScalarTower.toAlgHom (ZMod p) F E)
  obtain ⟨σGal, hσGal⟩ := hsurj dGal
  refine ⟨σGal.toRingEquiv, fun c ↦ ?_⟩
  have hcomm := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom (ZMod p) F E) σGal c
  rw [hσGal] at hcomm
  change algebraMap F E (dFun c) = σGal.toRingEquiv (algebraMap F E c) at hcomm
  rw [← hcomm, hψ_d c]

/-- **Proposition 3.2, Converse Direction** (`main.tex:339-361`): for any finite extension `E / F`
of finite fields with ordered `F`-basis `b : Module.Basis m F E` and any `E`-linear matrix rank
metric code `C ≤ Matrix m n F` (`IsFqMLinearMatrixCode E C`), there exist `H ∈ GL(m, F)`, an
equivalent matrix code `C' = H⁻¹ * C` (`AreEquivMatrixCodes C C'`), and an `E`-linear vector code
`C_vec : TauCeti.LinearCode E n` such that
`C' = (C_vec.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv b).toLinearMap` and
`Module.finrank F C = Fintype.card m * Module.finrank E C_vec`. -/
theorem exists_equiv_preimage_basisCoordMatrix_submodule
    {F E m n : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (b : Module.Basis m F E) {C : Submodule F (Matrix m n F)}
    (hlin : IsFqMLinearMatrixCode E C) :
    ∃ (H : Matrix.GeneralLinearGroup m F) (C' : Submodule F (Matrix m n F))
      (C_vec : TauCeti.LinearCode E n),
      C' = C.map
        ({ toFun := fun A ↦ (H⁻¹).1 * A
           map_add' := fun A B ↦ Matrix.mul_add _ A B
           map_smul' := fun c A ↦ by rw [Matrix.mul_smul]; rfl } :
          Matrix m n F →ₗ[F] Matrix m n F) ∧
      AreEquivMatrixCodes C C' ∧
      C' = (C_vec.restrictScalars F).map
        (RankMetric.basisCoordMatrixLinearEquiv b).toLinearMap ∧
      Module.finrank F C = Fintype.card m * Module.finrank E C_vec := by
  classical
  let _ : FiniteDimensional F E := Module.Basis.finiteDimensional_of_finite b
  rw [isFqMLinearMatrixCode_iff] at hlin
  obtain ⟨R, hR, ⟨φ₀⟩⟩ := hlin
  let ψ₀ : E →+* Matrix m m F := R.subtype.comp φ₀.symm.toRingHom
  obtain ⟨σE, hσE⟩ := exists_algHom_of_ringHom_matrix b ψ₀
  let φ : E →ₐ[F] Matrix m m F :=
    { ψ₀.comp σE.toRingHom with
      commutes' := fun d ↦ by
        change ψ₀ (σE (algebraMap F E d)) = algebraMap F (Matrix m m F) d
        rw [hσE d, Algebra.algebraMap_eq_smul_one] }
  have hφL : ∀ α : E, φ α ∈ leftIdealizer C := by
    intro α
    exact hR (φ₀.symm (σE α)).2
  let ψEnd : E →+* Module.End F (m → F) :=
    (LinearMap.toMatrixAlgEquiv (Pi.basisFun F m)).symm.toRingHom.comp φ.toRingHom
  have hψEnd_apply : ∀ (α : E) (v : m → F), ψEnd α v = φ α *ᵥ v := by
    intro α v
    simp [ψEnd, LinearMap.toMatrixAlgEquiv]
  let _ : Module E (m → F) := Module.compHom (m → F) ψEnd
  let _ : IsScalarTower F E (m → F) :=
    { smul_assoc := fun c α v ↦ by
        change ψEnd (c • α) v = c • ψEnd α v
        rw [hψEnd_apply, hψEnd_apply, AlgHom.map_smul_of_tower, Matrix.smul_mulVec] }
  have hdim_eq : Module.finrank F (m → F) = Module.finrank F E := by
    rw [Module.finrank_pi, Module.finrank_eq_card_basis b]
  have hdimE_one : Module.finrank E (m → F) = 1 := by
    have hmul := Module.finrank_mul_finrank F E (m → F)
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    rw [hdim_eq] at hmul
    nlinarith
  let bE : Module.Basis (Fin 1) E (m → F) := Module.finBasisOfFinrankEq E (m → F) hdimE_one
  let v₀ : m → F := bE 0
  have hv₀_ne : v₀ ≠ 0 := bE.ne_zero 0
  let θF : E →ₗ[F] (m → F) :=
    { toFun := fun α ↦ φ α *ᵥ v₀
      map_add' := fun α β ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun c α ↦ by rw [AlgHom.map_smul_of_tower, Matrix.smul_mulVec]; rfl }
  have hθ_inj : Function.Injective θF := by
    intro α β h
    by_contra hne
    have hsub : φ (α - β) *ᵥ v₀ = 0 := by
      rw [map_sub, Matrix.sub_mulVec]
      exact sub_eq_zero.mpr h
    have hinv : φ (α - β)⁻¹ * φ (α - β) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
    have hv₀0 : v₀ = 0 := by
      calc v₀ = 1 *ᵥ v₀ := (Matrix.one_mulVec v₀).symm
        _ = (φ (α - β)⁻¹ * φ (α - β)) *ᵥ v₀ := by rw [hinv]
        _ = φ (α - β)⁻¹ *ᵥ (φ (α - β) *ᵥ v₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsub, Matrix.mulVec_zero]
    exact hv₀_ne hv₀0
  let _ : Finite E := Module.finite_of_finite F
  let _ : Finite (m → F) := Pi.finite
  have hθ_bij : Function.Bijective θF := by
    refine ⟨hθ_inj, ?_⟩
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype F := Fintype.ofFinite F
    have hcard_fin : Fintype.card E = Fintype.card (m → F) := by
      have hE := Module.natCard_eq_pow_finrank (K := F) (V := E)
      rw [Module.finrank_eq_card_basis b] at hE
      simpa [Nat.card_eq_fintype_card] using hE
    exact (Fintype.bijective_iff_injective_and_card θF).mpr ⟨hθ_inj, hcard_fin⟩ |>.2
  let eθ : E ≃ₗ[F] (m → F) := LinearEquiv.ofBijective θF hθ_bij
  have hinter : ∀ (α x : E), eθ (α * x) = φ α *ᵥ eθ x := by
    intro α x
    change φ (α * x) *ᵥ v₀ = φ α *ᵥ (φ x *ᵥ v₀)
    rw [map_mul, Matrix.mulVec_mulVec]
  let eH : (m → F) ≃ₗ[F] (m → F) := b.equivFun.symm.trans eθ
  let Hmat : Matrix m m F := LinearMap.toMatrix (Pi.basisFun F m) (Pi.basisFun F m) eH.toLinearMap
  let Hinv : Matrix m m F :=
    LinearMap.toMatrix (Pi.basisFun F m) (Pi.basisFun F m) eH.symm.toLinearMap
  have hHHinv : Hmat * Hinv = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  have hHinvH : Hinv * Hmat = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  let H : Matrix.GeneralLinearGroup m F := ⟨Hmat, Hinv, hHHinv, hHinvH⟩
  have hH_mulVec : ∀ w : m → F, H.1 *ᵥ w = eH w := by
    intro w
    simp [H, Hmat]
  have hHinv_mulVec : ∀ w : m → F, (H⁻¹).1 *ᵥ w = eH.symm w := by
    intro w
    simp [H, Hinv]
  have hconj : ∀ α : E,
      (H⁻¹).1 * φ α * H.1 = LinearMap.toMatrix b b (LinearMap.mulLeft F α) := by
    intro α
    ext j k
    have hcol : ∀ w : m → F,
        ((H⁻¹).1 * φ α * H.1) *ᵥ w =
          LinearMap.toMatrix b b (LinearMap.mulLeft F α) *ᵥ w := by
      intro w
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hH_mulVec, hHinv_mulVec]
      have heH_w : eH w = eθ (b.equivFun.symm w) := rfl
      have heH_symm : ∀ u : m → F, eH.symm u = b.equivFun (eθ.symm u) := fun _ ↦ rfl
      rw [heH_symm, heH_w, ← hinter α (b.equivFun.symm w), eθ.symm_apply_apply]
      have hw : w = ⇑(b.repr (b.equivFun.symm w)) := by
        ext r
        change w r = b.equivFun (b.equivFun.symm w) r
        rw [b.equivFun.apply_symm_apply]
      conv_rhs => rw [hw]
      rw [LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft F α)]
      rfl
    have := congr_fun (hcol (Pi.single k 1)) j
    simpa [Matrix.mulVec] using this
  let mulHinv : Matrix m n F ≃ₗ[F] Matrix m n F :=
    { toFun := fun A ↦ (H⁻¹).1 * A
      invFun := fun A ↦ H.1 * A
      left_inv := fun A ↦ by dsimp only; rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      right_inv := fun A ↦ by dsimp only; rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      map_add' := fun A B ↦ Matrix.mul_add _ A B
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul]; rfl }
  let C' : Submodule F (Matrix m n F) := C.map mulHinv.toLinearMap
  let γ := RankMetric.basisCoordMatrixLinearEquiv (ν := n) b
  let S_set : Set (n → E) := γ.symm '' (C' : Set (Matrix m n F))
  have hsmul_mem : ∀ (α : E) {x : n → E}, x ∈ S_set → α • x ∈ S_set := by
    rintro α _ ⟨M, ⟨A, hAC, rfl⟩, rfl⟩
    refine ⟨γ (α • γ.symm (mulHinv A)), ?_, γ.symm_apply_apply _⟩
    have hmul_eq0 : γ (α • γ.symm (mulHinv A)) =
        RankMetric.basisCoordMatrix b (α • γ.symm (mulHinv A)) :=
      RankMetric.basisCoordMatrixLinearEquiv_apply b _
    rw [hmul_eq0, basisCoordMatrix_smul, ← RankMetric.basisCoordMatrixLinearEquiv_apply b,
      show γ (γ.symm (mulHinv A)) = mulHinv A from γ.apply_symm_apply _, ← hconj α]
    change ((H⁻¹).1 * φ α * H.1) * ((H⁻¹).1 * A) ∈ C'
    have hmul_eq : ((H⁻¹).1 * φ α * H.1) * ((H⁻¹).1 * A) = mulHinv (φ α * A) := by
      change ((H⁻¹).1 * φ α * H.1) * ((H⁻¹).1 * A) = (H⁻¹).1 * (φ α * A)
      have hassoc : ((H⁻¹).1 * φ α * H.1) * ((H⁻¹).1 * A) =
          (H⁻¹).1 * φ α * (H.1 * (H⁻¹).1) * A := by simp only [Matrix.mul_assoc]
      rw [hassoc, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul_eq]
    exact ⟨φ α * A, mem_leftIdealizer_iff.mp (hφL α) A hAC, rfl⟩
  let C_vec : TauCeti.LinearCode E n :=
    { carrier := S_set
      add_mem' := fun {x y} ⟨M₁, hM₁, hx⟩ ⟨M₂, hM₂, hy⟩ ↦ by
        subst hx; subst hy
        exact ⟨M₁ + M₂, C'.add_mem hM₁ hM₂, map_add γ.symm M₁ M₂⟩
      zero_mem' := ⟨0, C'.zero_mem, map_zero γ.symm⟩
      smul_mem' := fun α {x} hx ↦ hsmul_mem α hx }
  have hC'_eq : C' = (C_vec.restrictScalars F).map γ.toLinearMap := by
    ext M
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
    constructor
    · intro hM
      exact ⟨γ.symm M, ⟨M, hM, rfl⟩, γ.apply_symm_apply M⟩
    · rintro ⟨x, ⟨N, hN, rfl⟩, rfl⟩
      have hsymm : γ.toLinearMap (γ.symm N) = N := γ.apply_symm_apply N
      rwa [hsymm]
  have hequiv : AreEquivMatrixCodes C C' := by
    rw [areEquivMatrixCodes_iff]
    refine ⟨H⁻¹, 1, RingEquiv.refl F, ?_⟩
    ext M
    simp only [C', SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
    refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
    have hid : A.map (RingEquiv.refl F).toRingHom = A := by ext r s; rfl
    rw [hid, Units.val_one, Matrix.mul_one]
    rfl
  refine ⟨H, C', C_vec, rfl, hequiv, hC'_eq, ?_⟩
  have h1 : Module.finrank F C = Module.finrank F C' :=
    (LinearEquiv.finrank_map_eq mulHinv C).symm
  have h2 : Module.finrank F C' = Module.finrank F (C_vec.restrictScalars F) := by
    rw [hC'_eq, LinearEquiv.finrank_map_eq]
  rw [h1, h2]
  change Module.finrank F ↥C_vec = Fintype.card m * Module.finrank E ↥C_vec
  rw [← Module.finrank_mul_finrank F E ↥C_vec, Module.finrank_eq_card_basis b]

/-- A vector rank metric code `C ≤ (n' → E)` over `(E / F)` **arises from a rank metric code over
`K`** (`K` an intermediate extension `F ≤ K ≤ E`, `main.tex:365`) if there exist `m', m₀, n₀ : ℕ`,
an `F`-basis `bF : Module.Basis (Fin m') F E`, a `K`-basis `bK : Module.Basis (Fin m₀) K E`,
`F`-bases `bDom : Module.Basis n' F (Fin n₀ → K)` and `bCod : Module.Basis (Fin m') F (Fin m₀ → K)`,
and a `K`-rank metric vector code `C' : TauCeti.LinearCode E (Fin n₀)` such that
`Γ_q(C) = Em(Γ_{q^e}(C'))`. -/
def ArisesFromExtensionVectorCode (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E n' : Type*} [Field E] [Algebra F E] [Algebra K E]
    [Fintype n'] [DecidableEq n']
    (C : TauCeti.LinearCode E n') : Prop :=
  ∃ (m' m₀ n₀ : ℕ)
    (bF : Module.Basis (Fin m') F E)
    (bK : Module.Basis (Fin m₀) K E)
    (bDom : Module.Basis n' F (Fin n₀ → K))
    (bCod : Module.Basis (Fin m') F (Fin m₀ → K))
    (C' : TauCeti.LinearCode E (Fin n₀)),
    (C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap =
      embedMatrixCode bDom bCod
        ((C'.restrictScalars K).map (RankMetric.basisCoordMatrixLinearEquiv bK).toLinearMap)

theorem arisesFromExtensionVectorCode_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E n' : Type*} [Field E] [Algebra F E] [Algebra K E]
    [Fintype n'] [DecidableEq n']
    (C : TauCeti.LinearCode E n') :
    ArisesFromExtensionVectorCode F K C =
      ∃ (m' m₀ n₀ : ℕ)
        (bF : Module.Basis (Fin m') F E)
        (bK : Module.Basis (Fin m₀) K E)
        (bDom : Module.Basis n' F (Fin n₀ → K))
        (bCod : Module.Basis (Fin m') F (Fin m₀ → K))
        (C' : TauCeti.LinearCode E (Fin n₀)),
        (C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap =
          embedMatrixCode bDom bCod
            ((C'.restrictScalars K).map
              (RankMetric.basisCoordMatrixLinearEquiv bK).toLinearMap) := by rfl

@[simp, grind =]
theorem arisesFromExtensionVectorCode_iff (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E n' : Type*} [Field E] [Algebra F E] [Algebra K E]
    [Fintype n'] [DecidableEq n']
    {C : TauCeti.LinearCode E n'} :
    ArisesFromExtensionVectorCode F K C ↔
      ∃ (m' m₀ n₀ : ℕ)
        (bF : Module.Basis (Fin m') F E)
        (bK : Module.Basis (Fin m₀) K E)
        (bDom : Module.Basis n' F (Fin n₀ → K))
        (bCod : Module.Basis (Fin m') F (Fin m₀ → K))
        (C' : TauCeti.LinearCode E (Fin n₀)),
        (C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap =
          embedMatrixCode bDom bCod
            ((C'.restrictScalars K).map
              (RankMetric.basisCoordMatrixLinearEquiv bK).toLinearMap) := by rfl

/-- If `C : TauCeti.LinearCode E (Fin n)` arises from a rank metric code over an intermediate
extension `K` (`[K : F] = e`), then `e ∣ [E : F]`, `e ∣ n`, and `C` is `e`-divisible over `F`
(`main.tex:365`, used in Section 5 Corollary 5.2). -/
theorem arisesFromExtensionVectorCode_dvd_and_divisible {F K E : Type*} [Field F] [Field K]
    [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
    {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (h : ArisesFromExtensionVectorCode F K C) :
    Module.finrank F K ∣ Module.finrank F E ∧
      Module.finrank F K ∣ n ∧
      IsDivisibleVectorCode F (Module.finrank F K) C := by
  obtain ⟨m', m₀, n₀, bF, bK, bDom, bCod, C', hmap⟩ := h
  have hm' : Module.finrank F E = m' := by
    rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]
  have har : ArisesFromExtensionMatrixCode K
      ((C.restrictScalars F).map (RankMetric.basisCoordMatrixLinearEquiv bF).toLinearMap) := by
    rw [arisesFromExtensionMatrixCode_def]
    exact ⟨m₀, n₀, bDom, bCod,
      (C'.restrictScalars K).map (RankMetric.basisCoordMatrixLinearEquiv bK).toLinearMap, hmap⟩
  have hdvd := arisesFromExtensionMatrixCode_dvd_and_divisible har
  refine ⟨hm' ▸ hdvd.1, hdvd.2.1, fun v hv ↦ ?_⟩
  rw [← RankMetric.rank_basisCoordMatrix bF v, ← RankMetric.basisCoordMatrixLinearEquiv_apply bF v]
  exact isDivisibleMatrixCode_iff.mp hdvd.2.2
    (RankMetric.basisCoordMatrixLinearEquiv bF v) ⟨v, hv, rfl⟩

end VectorCodes

/-! ### 2. Subsection 3.3 — Linearized Polynomial Codes (`main.tex:367-412`) -/

section LinearizedPolynomialCodes

/-- Rank `rk(f) = dim_F(Im(f))` of a linearized polynomial endomorphism `f : E →ₗ[F] E`
(`main.tex:382`). -/
noncomputable def linPolyRank {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] E) : ℕ :=
  Module.finrank F (LinearMap.range f)

@[simp, grind =]
theorem linPolyRank_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E →ₗ[F] E) :
    linPolyRank f = Module.finrank F (LinearMap.range f) := by rfl

/-- Rank–nullity identity `linPolyRank f + dim_F(ker f) = [E : F]` (`main.tex:382`, `488-490`). -/
theorem linPolyRank_add_finrank_ker {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (f : E →ₗ[F] E) :
    linPolyRank f + Module.finrank F (LinearMap.ker f) = Module.finrank F E :=
  LinearMap.finrank_range_add_finrank_ker f

/-- **Unique linearized polynomial representation** (`main.tex:377-381`): every `F`-linear
endomorphism `f : E →ₗ[F] E` of a finite field extension `E / F` is uniquely represented on `E` by
a `q`-linearized polynomial `qLinearizedMap E |F| g` with `deg g < [E : F]`. -/
theorem existsUnique_qLinearized_repr {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (f : E →ₗ[F] E) :
    ∃! g : Polynomial E, g.degree < Module.finrank F E ∧
      ∀ x : E, f x = (Polynomial.qLinearizedMap E (Nat.card F) g).eval x := by
  let _ : Finite E := Module.finite_of_finite F
  exact LinearMap.existsUnique_qLinearizedMap_eval_eq f

/-- A linearized polynomial code `C : Submodule F (E →ₗ[F] E)` is `e`-divisible if every `f ∈ C`
has `e ∣ linPolyRank f`. -/
def IsDivisibleLinPolyCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    (e : ℕ) (C : Submodule F (E →ₗ[F] E)) : Prop :=
  ∀ f ∈ C, e ∣ linPolyRank f

@[simp, grind =]
theorem isDivisibleLinPolyCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e : ℕ} {C : Submodule F (E →ₗ[F] E)} :
    IsDivisibleLinPolyCode e C ↔ ∀ f ∈ C, e ∣ linPolyRank f := by rfl

/-- Twist `f ↦ ρ ∘ f ∘ ρ⁻¹` of an `F`-linear endomorphism `f : E →ₗ[F] E` by a field automorphism
`(ρ : E ≃+* E, ρF : F ≃+* F)` compatible with `algebraMap F E` (`main.tex:389`). -/
def conjEndByAut {F E : Type*} [Field F] [Field E] [Algebra F E]
    (ρ : E ≃+* E) (ρF : F ≃+* F)
    (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c))
    (f : E →ₗ[F] E) : E →ₗ[F] E where
  toFun x := ρ (f (ρ.symm x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    have hsymm : ρ.symm (algebraMap F E c) = algebraMap F E (ρF.symm c) :=
      ρ.symm_apply_eq.mpr (by rw [hcompat, ρF.apply_symm_apply])
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, hsymm]
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def, map_mul, hcompat, ρF.apply_symm_apply]

@[simp, grind =]
theorem conjEndByAut_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (ρ : E ≃+* E) (ρF : F ≃+* F)
    (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c))
    (f : E →ₗ[F] E) (x : E) :
    conjEndByAut ρ ρF hcompat f x = ρ (f (ρ.symm x)) := by rfl

/-- On a `q`-linearized polynomial `f(x) = ∑_{i < n} a_i x^{q^i}`, `conjEndByAut ρ ρF hcompat f`
evaluates as `∑_{i < n} ρ(a_i) x^{q^i}` (`main.tex:389`). -/
theorem conjEndByAut_sum_pow_natCard {F E : Type*} [Field F] [Field E] [Algebra F E]
    (ρ : E ≃+* E) (ρF : F ≃+* F)
    (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c))
    {n : ℕ} (a : Fin n → E) (f : E →ₗ[F] E)
    (hf : ∀ x : E, f x = ∑ i : Fin n, a i * x ^ (Nat.card F ^ (i : ℕ))) (x : E) :
    conjEndByAut ρ ρF hcompat f x = ∑ i : Fin n, ρ (a i) * x ^ (Nat.card F ^ (i : ℕ)) := by
  rw [conjEndByAut_apply, hf (ρ.symm x), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ρ.apply_symm_apply]

/-- Equivalence of linearized polynomial codes (`main.tex:385-389`): `C₁` and `C₂` in `E →ₗ[F] E`
are equivalent if there exist invertible `F`-linear maps `g, h : E ≃ₗ[F] E` and a compatible field
automorphism `(ρ : E ≃+* E, ρF : F ≃+* F)` such that
`C₁ = {g ∘ conjEndByAut ρ ρF hcompat f ∘ h | f ∈ C₂}`. -/
def AreEquivLinPolyCodes {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C₁ C₂ : Submodule F (E →ₗ[F] E)) : Prop :=
  ∃ (g h : E ≃ₗ[F] E) (ρ : E ≃+* E) (ρF : F ≃+* F)
    (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c)),
    (C₁ : Set (E →ₗ[F] E)) =
      (fun f : E →ₗ[F] E ↦
        g.toLinearMap.comp ((conjEndByAut ρ ρF hcompat f).comp h.toLinearMap)) ''
        (C₂ : Set (E →ₗ[F] E))

theorem areEquivLinPolyCodes_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C₁ C₂ : Submodule F (E →ₗ[F] E)) :
    AreEquivLinPolyCodes C₁ C₂ =
      ∃ (g h : E ≃ₗ[F] E) (ρ : E ≃+* E) (ρF : F ≃+* F)
        (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c)),
        (C₁ : Set (E →ₗ[F] E)) =
          (fun f : E →ₗ[F] E ↦
            g.toLinearMap.comp ((conjEndByAut ρ ρF hcompat f).comp h.toLinearMap)) ''
            (C₂ : Set (E →ₗ[F] E)) := by rfl

theorem areEquivLinPolyCodes_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C₁ C₂ : Submodule F (E →ₗ[F] E)} :
    AreEquivLinPolyCodes C₁ C₂ ↔
      ∃ (g h : E ≃ₗ[F] E) (ρ : E ≃+* E) (ρF : F ≃+* F)
        (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c)),
        (C₁ : Set (E →ₗ[F] E)) =
          (fun f : E →ₗ[F] E ↦
            g.toLinearMap.comp ((conjEndByAut ρ ρF hcompat f).comp h.toLinearMap)) ''
            (C₂ : Set (E →ₗ[F] E)) := by rfl

/-- Rank `linPolyRank` is invariant under `(g, h, ρ)` linearized-polynomial code equivalence. -/
theorem linPolyRank_equiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g h : E ≃ₗ[F] E) (ρ : E ≃+* E) (ρF : F ≃+* F)
    (hcompat : ∀ c : F, ρ (algebraMap F E c) = algebraMap F E (ρF c))
    (f : E →ₗ[F] E) :
    linPolyRank (g.toLinearMap.comp ((conjEndByAut ρ ρF hcompat f).comp h.toLinearMap)) =
      linPolyRank f := by
  rw [linPolyRank_apply, linPolyRank_apply, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  let _ : RingHomInvPair ρF.toRingHom ρF.symm.toRingHom :=
    ⟨RingEquiv.symm_comp ρF, RingEquiv.comp_symm ρF⟩
  let _ : RingHomInvPair ρF.symm.toRingHom ρF.toRingHom :=
    ⟨RingEquiv.comp_symm ρF, RingEquiv.symm_comp ρF⟩
  let φ : E ≃ₛₗ[ρF.toRingHom] E :=
    { toFun := ρ
      invFun := ρ.symm
      left_inv := ρ.left_inv
      right_inv := ρ.right_inv
      map_add' := map_add ρ
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, map_mul, hcompat, ← Algebra.smul_def]; rfl }
  have hrange : LinearMap.range (conjEndByAut ρ ρF hcompat f) =
      Submodule.map φ.toLinearMap (LinearMap.range f) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f (ρ.symm x), ⟨ρ.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨ρ x, by change ρ (f (ρ.symm (ρ x))) = ρ (f x); rw [ρ.symm_apply_apply]⟩
  rw [hrange]
  exact (LinearEquiv.finrank_eqₛₗ (φ.submoduleMap (LinearMap.range f))).symm

/-- Equivalent linearized polynomial codes have identical `e`-divisibility (`main.tex:385-389`). -/
theorem AreEquivLinPolyCodes.isDivisibleLinPolyCode_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {e : ℕ} {C₁ C₂ : Submodule F (E →ₗ[F] E)} (heq : AreEquivLinPolyCodes C₁ C₂) :
    IsDivisibleLinPolyCode e C₁ ↔ IsDivisibleLinPolyCode e C₂ := by
  obtain ⟨g, h, ρ, ρF, hcompat, hC₁⟩ := heq
  constructor
  · intro hdiv f hf
    have hmem : g.toLinearMap.comp ((conjEndByAut ρ ρF hcompat f).comp h.toLinearMap) ∈
        (C₁ : Set (E →ₗ[F] E)) := by
      rw [hC₁]; exact ⟨f, hf, rfl⟩
    have hd := hdiv _ hmem
    rwa [linPolyRank_equiv_apply g h ρ ρF hcompat f] at hd
  · intro hdiv f₁ hf₁
    have hmem : f₁ ∈ (C₁ : Set (E →ₗ[F] E)) := hf₁
    rw [hC₁] at hmem
    obtain ⟨f, hf, rfl⟩ := hmem
    rw [linPolyRank_equiv_apply g h ρ ρF hcompat f]
    exact hdiv f hf

/-- The **left idealizer** `L(C) = {g ∈ End_F(E) | ∀ f ∈ C, g ∘ f ∈ C}` of a linearized polynomial
code `C : Submodule F (E →ₗ[F] E)` (`main.tex:391`). -/
def linPolyLeftIdealizer {F E : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule F (E →ₗ[F] E)) : Subring (Module.End F E) where
  carrier := {g : E →ₗ[F] E | ∀ f ∈ C, g.comp f ∈ C}
  mul_mem' {g₁ g₂} h₁ h₂ f hf := by
    change (g₁.comp g₂).comp f ∈ C
    rw [LinearMap.comp_assoc]
    exact h₁ _ (h₂ f hf)
  one_mem' f hf := hf
  add_mem' {g₁ g₂} h₁ h₂ f hf := by
    rw [LinearMap.add_comp]
    exact C.add_mem (h₁ f hf) (h₂ f hf)
  zero_mem' _ _ := by
    rw [LinearMap.zero_comp]
    exact C.zero_mem
  neg_mem' {g} h f hf := by
    rw [LinearMap.neg_comp]
    exact C.neg_mem (h f hf)

@[simp, grind =]
theorem mem_linPolyLeftIdealizer_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {C : Submodule F (E →ₗ[F] E)} {g : E →ₗ[F] E} :
    g ∈ linPolyLeftIdealizer C ↔ ∀ f ∈ C, g.comp f ∈ C := by rfl

/-- A linearized polynomial code `C : Submodule F (E →ₗ[F] E)` is **`K`-linear** (`𝔽_{q^n}`-linear
when `K = E`, `main.tex:392-393`) if `linPolyLeftIdealizer C` contains a subring isomorphic to
`K`. -/
def IsFqMLinearLinPolyCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : Type*) [Field K] (C : Submodule F (E →ₗ[F] E)) : Prop :=
  ∃ R : Subring (Module.End F E), R ≤ linPolyLeftIdealizer C ∧ Nonempty (R ≃+* K)

theorem isFqMLinearLinPolyCode_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : Type*) [Field K] (C : Submodule F (E →ₗ[F] E)) :
    IsFqMLinearLinPolyCode K C =
      ∃ R : Subring (Module.End F E), R ≤ linPolyLeftIdealizer C ∧ Nonempty (R ≃+* K) := by rfl

@[simp, grind =]
theorem isFqMLinearLinPolyCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K : Type*} [Field K] {C : Submodule F (E →ₗ[F] E)} :
    IsFqMLinearLinPolyCode K C ↔
      ∃ R : Subring (Module.End F E), R ≤ linPolyLeftIdealizer C ∧ Nonempty (R ≃+* K) := by rfl

/-- **Evaluation isomorphism `ev_B`** (`main.tex:402-411`): given an `F`-basis
`b : Module.Basis m F E`, `evalBasisEquiv b : (E →ₗ[F] E) ≃ₗ[E] (m → E)` sends `f` to
`fun i ↦ f (b i)`. -/
noncomputable def evalBasisEquiv {F E m : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype m] (b : Module.Basis m F E) :
    (E →ₗ[F] E) ≃ₗ[E] (m → E) where
  toFun f i := f (b i)
  invFun v := b.constr F v
  left_inv f := b.ext fun i ↦ by
    classical
    simp
  right_inv v := funext fun i ↦ by
    classical
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem evalBasisEquiv_apply {F E m : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype m] (b : Module.Basis m F E) (f : E →ₗ[F] E) (i : m) :
    evalBasisEquiv b f i = f (b i) := by rfl

/-- **`ev_B` preserves rank** (`main.tex:411`): `RankMetric.vectorRankWeight F (evalBasisEquiv b f)`
equals `linPolyRank f`. -/
theorem vectorRankWeight_evalBasisEquiv {F E m : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype m] (b : Module.Basis m F E) (f : E →ₗ[F] E) :
    RankMetric.vectorRankWeight F (evalBasisEquiv b f) = linPolyRank f := by
  rw [RankMetric.vectorRankWeight_def, linPolyRank_apply]
  have hrange : LinearMap.range f = Submodule.span F (Set.range (evalBasisEquiv b f)) := by
    have htop : LinearMap.range f = Submodule.map f (⊤ : Submodule F E) :=
      (Submodule.map_top f).symm
    rw [htop, ← b.span_eq, Submodule.map_span]
    congr 1
    ext y
    simp
  rw [hrange]

/-- **Remark 3.3** (`main.tex:394-399`): if `C : Submodule F (E →ₗ[F] E)` over finite fields `E / F`
is `E`-linear (`IsFqMLinearLinPolyCode E C`), then there exist an invertible `F`-linear map
`g : E ≃ₗ[F] E` and an `E`-subspace `C' : Submodule E (E →ₗ[F] E)` such that
`C'.restrictScalars F = {g⁻¹ ∘ f | f ∈ C}` and `AreEquivLinPolyCodes C (C'.restrictScalars F)`. -/
theorem exists_equiv_linPoly_submodule {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {C : Submodule F (E →ₗ[F] E)}
    (hlin : IsFqMLinearLinPolyCode E C) :
    ∃ (g : E ≃ₗ[F] E) (C' : Submodule E (E →ₗ[F] E)),
      (C'.restrictScalars F : Set (E →ₗ[F] E)) =
        (fun f : E →ₗ[F] E ↦ g.symm.toLinearMap.comp f) '' (C : Set (E →ₗ[F] E)) ∧
      AreEquivLinPolyCodes C (C'.restrictScalars F) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨R, hR, ⟨φ₀⟩⟩ := hlin
  let toMat : Module.End F E ≃ₐ[F] Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F :=
    LinearMap.toMatrixAlgEquiv b
  let C_mat : Submodule F (Matrix (Fin (Module.finrank F E)) (Fin (Module.finrank F E)) F) :=
    C.map toMat.toLinearMap
  have hlin_mat : IsFqMLinearMatrixCode E C_mat := by
    rw [isFqMLinearMatrixCode_iff]
    refine ⟨R.map toMat.toRingHom, ?_, ⟨(RingEquiv.subringMap toMat.toRingEquiv).symm.trans φ₀⟩⟩
    rintro M ⟨g₀, hg₀, rfl⟩
    rw [mem_leftIdealizer_iff]
    rintro _ ⟨f, hf, rfl⟩
    change toMat g₀ * toMat f ∈ C_mat
    rw [← map_mul]
    exact ⟨g₀.comp f, hR hg₀ f hf, rfl⟩
  obtain ⟨H, C'_mat, C_vec, hC'_map, _, hC'_eq, _⟩ :=
    exists_equiv_preimage_basisCoordMatrix_submodule b hlin_mat
  let mulH : (Fin (Module.finrank F E) → F) ≃ₗ[F] (Fin (Module.finrank F E) → F) :=
    { toFun := fun v ↦ H.1 *ᵥ v
      invFun := fun v ↦ (H⁻¹).1 *ᵥ v
      left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add H.1 u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul H.1 c v }
  let eH : E ≃ₗ[F] E := b.equivFun.trans (mulH.trans b.equivFun.symm)
  have htoMat_eH_symm : toMat eH.symm.toLinearMap = (H⁻¹).1 := by
    ext i j
    have hmul : ∀ v : Fin (Module.finrank F E) → F,
        toMat eH.symm.toLinearMap *ᵥ v = (H⁻¹).1 *ᵥ v := by
      intro v
      have hv : v = ⇑(b.repr (b.equivFun.symm v)) := by
        ext r
        change v r = b.equivFun (b.equivFun.symm v) r
        rw [b.equivFun.apply_symm_apply]
      conv_lhs => rw [hv]
      change LinearMap.toMatrix b b eH.symm.toLinearMap *ᵥ ⇑(b.repr (b.equivFun.symm v)) =
        (H⁻¹).1 *ᵥ v
      rw [LinearMap.toMatrix_mulVec_repr]
      change b.equivFun (eH.symm (b.equivFun.symm v)) = (H⁻¹).1 *ᵥ v
      have hsymm_eq : eH.symm (b.equivFun.symm v) = b.equivFun.symm ((H⁻¹).1 *ᵥ v) := by
        change b.equivFun.symm ((H⁻¹).1 *ᵥ b.equivFun (b.equivFun.symm v)) =
          b.equivFun.symm ((H⁻¹).1 *ᵥ v)
        rw [b.equivFun.apply_symm_apply]
      rw [hsymm_eq, b.equivFun.apply_symm_apply]
    have := congr_fun (hmul (Pi.single j 1)) i
    simpa [Matrix.mulVec] using this
  let γ := RankMetric.basisCoordMatrixLinearEquiv (ν := Fin (Module.finrank F E)) b
  have hexp_evB : ∀ f : E →ₗ[F] E, γ (evalBasisEquiv b f) = toMat f := by
    intro f
    ext j i
    simp [γ, toMat, LinearMap.toMatrixAlgEquiv_apply]
  let C' : Submodule E (E →ₗ[F] E) := C_vec.comap (evalBasisEquiv b).toLinearMap
  have hC'_set :
      (C'.restrictScalars F : Set (E →ₗ[F] E)) =
        (fun f : E →ₗ[F] E ↦ eH.symm.toLinearMap.comp f) '' (C : Set (E →ₗ[F] E)) := by
    ext f'
    simp only [SetLike.mem_coe, Submodule.restrictScalars_mem, C', Submodule.mem_comap,
      Set.mem_image]
    constructor
    · intro hf'
      have hmem_mat : toMat f' ∈ C'_mat := by
        rw [hC'_eq]
        exact ⟨evalBasisEquiv b f', hf', hexp_evB f'⟩
      rw [hC'_map] at hmem_mat
      obtain ⟨_, ⟨f, hfC, rfl⟩, hMf'⟩ := hmem_mat
      refine ⟨f, hfC, toMat.injective ?_⟩
      change toMat (eH.symm.toLinearMap * f) = toMat f'
      rw [map_mul, htoMat_eH_symm]
      exact hMf'
    · rintro ⟨f, hfC, rfl⟩
      have hmem_mat : toMat (eH.symm.toLinearMap.comp f) ∈ C'_mat := by
        rw [hC'_map]
        refine ⟨toMat f, ⟨f, hfC, rfl⟩, ?_⟩
        change (H⁻¹).1 * toMat f = toMat (eH.symm.toLinearMap * f)
        rw [map_mul, htoMat_eH_symm]
      rw [hC'_eq] at hmem_mat
      obtain ⟨v, hv, hv_eq⟩ := hmem_mat
      have hev : (evalBasisEquiv b).toLinearMap (eH.symm.toLinearMap.comp f) = v :=
        γ.injective ((hexp_evB _).trans hv_eq.symm)
      rwa [hev]
  refine ⟨eH, C', hC'_set, ?_⟩
  refine ⟨eH, LinearEquiv.refl F E, RingEquiv.refl E, RingEquiv.refl F, fun _ ↦ rfl, ?_⟩
  rw [hC'_set, Set.image_image]
  ext f
  simp only [Set.mem_image, SetLike.mem_coe]
  have hid : ∀ f₀ : E →ₗ[F] E,
      eH.toLinearMap.comp
        ((conjEndByAut (RingEquiv.refl E) (RingEquiv.refl F) (fun _ ↦ rfl)
          (eH.symm.toLinearMap.comp f₀)).comp (LinearEquiv.refl F E).toLinearMap) = f₀ := by
    intro f₀
    ext x
    change eH (eH.symm (f₀ x)) = f₀ x
    exact eH.apply_symm_apply (f₀ x)
  constructor
  · intro hf
    exact ⟨f, hf, hid f⟩
  · rintro ⟨f₀, hf₀, rfl⟩
    rwa [hid f₀]

end LinearizedPolynomialCodes

end Papers.arxiv_2211_08180
