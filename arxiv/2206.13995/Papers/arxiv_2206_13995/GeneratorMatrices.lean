module

public import Papers.arxiv_2206_13995.Defs
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generator Matrices and Arbitrary-Dimension Hull Scaling

This module formalizes Section 2 of Hao Chen, "New MDS Entanglement-Assisted Quantum Codes from
MDS Hermitian Self-Orthogonal Codes" (`arXiv:2206.13995v5`):

1. **Systematic generator matrices of self-dual and Hermitian self-orthogonal codes**
   (`proposition_2_1_euclidean`, `proposition_2_1_hermitian`, `proposition_2_2`): if `(I_k, P)` is
   a systematic generator matrix of a Euclidean self-orthogonal/self-dual or Hermitian
   self-orthogonal/self-dual code, then `P * Pᵀ = -1` (respectively `P * (P.map σ)ᵀ = -1`), so `P`
   is invertible when square and has full row rank `k` in general.
2. **Unified Galois-hull dimension reduction** (`exists_unitDiagScale_galoisHullDim_eq`): for any
   ring automorphism `σ : F ≃+* F` admitting `lam : Fˣ` with `(lam : F) * σ (lam : F) ≠ 1` and
   any linear code `C ≤ (ι → F)` of Galois hull dimension `h`, every integer `0 ≤ l' ≤ h` is
   realized as `galoisHullDim σ (C.unitDiagScale u)` for a coordinatewise unit scaling `u : ι → Fˣ`.
3. **Main Section 2 theorems** (`theorem_2_1`, `corollary_2_1`, `corollary_2_2_hull`,
   `corollary_2_2_eaqecc`):
   - `theorem_2_1`: over `𝔽_{q^2}` with `q ≥ 3`, any Hermitian self-orthogonal `[n, k]_{q^2}` code
     is monomially equivalent (via `unitDiagScale`) to an `h`-dimension Hermitian hull code for
     every `0 ≤ h ≤ k`.
   - `corollary_2_1`: the `l`-Galois analogue over `𝔽_{p^e}` under the sharp non-divisibility
     hypothesis `¬ (p ^ e - 1 ∣ p ^ l + 1)`.
   - `corollary_2_2_hull` and `corollary_2_2_eaqecc`: reducing the Hermitian hull dimension from `h`
     to any `0 ≤ l ≤ h` and constructing the resulting `[[n, n - k - l, d⊥, k - l]]_q` EAQEC code.

## Source correspondence

* `main.tex`:
  * Proposition 2.1 (line 67) -> `proposition_2_1_euclidean`, `proposition_2_1_hermitian`.
  * Proposition 2.2 (line 71) -> `proposition_2_2`.
  * Theorem 2.1 (line 75) -> `theorem_2_1`.
  * Corollary 2.1 (line 141) -> `corollary_2_1`.
  * Corollary 2.2 (line 145) -> `corollary_2_2_hull`, `corollary_2_2_eaqecc`.

## Formalization notes

* In Corollary 2.1 (`main.tex`, line 141), the source states only `q ≥ 3` rather than excluding
  `p ^ e - 1 ∣ p ^ l + 1`; at `(p^e, l) = (3, 0)` every unit `lam ∈ 𝔽_3ˣ` satisfies
  `lam ^ 2 = 1`, so no scaling changes the `0`-Galois hull dimension (see
  `Papers/arxiv-2206.13995/Errata.lean` and `Papers/arxiv-2206.13995/README.md`).
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open scoped Matrix

/-! ### 1. Systematic generator matrices (Propositions 2.1 and 2.2) -/

section SystematicGenerator

variable {F : Type*} [Field F]

/-- Helper identity: for a systematic block matrix `G = (I_k, P)` and any ring endomorphism
`σ : F →+* F`, `G * (G.map σ)ᵀ = 1 + P * (P.map σ)ᵀ`. -/
private lemma fromCols_one_mul_map_transpose {k m : ℕ} (σ : F →+* F)
    (P : Matrix (Fin k) (Fin m) F) :
    Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P *
      ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P).map σ)ᵀ =
      1 + P * (P.map σ)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.fromCols_apply_inl]
      · have hji : j ≠ i := Ne.symm hij
        simp [Matrix.fromCols_apply_inl, hij, hji]
    · intro l _ hli
      have hil : i ≠ l := Ne.symm hli
      simp [Matrix.fromCols_apply_inl, hil]

/-- **Proposition 2.1 (Euclidean part)**: if `(I_n, P)` is a generator matrix of a Euclidean
self-orthogonal (in particular, self-dual) linear code of length `2n` and dimension `n`, then
`P * Pᵀ = -1` and `P` is invertible (`IsUnit P`). -/
theorem proposition_2_1_euclidean {n : ℕ} {C : TauCeti.LinearCode F (Fin n ⊕ Fin n)}
    (hso : C.IsSelfOrthogonal)
    {P : Matrix (Fin n) (Fin n) F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) P)) :
    P * Pᵀ = -1 ∧ IsUnit P := by
  let G := Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) P
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hgram : G * Gᵀ = 0 := by
    rw [← Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero, hgen]
    exact hso
  have h1 : (1 : Matrix (Fin n) (Fin n) F) + P * Pᵀ = 0 := by
    have hmap : G.map (RingHom.id F) = G := by
      ext i j
      rfl
    have hmul := fromCols_one_mul_map_transpose (RingHom.id F) P
    rw [hmap] at hmul
    exact hmul.symm.trans hgram
  have hP : P * Pᵀ = -1 := eq_neg_of_add_eq_zero_right h1
  have hmul_one : P * (-Pᵀ) = 1 := by
    rw [Matrix.mul_neg, hP, neg_neg]
  have hdet : P.det * (-Pᵀ).det = 1 := by
    rw [← Matrix.det_mul, hmul_one, Matrix.det_one]
  exact ⟨hP, (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_exists_inv.mpr ⟨(-Pᵀ).det, hdet⟩)⟩

/-- **Proposition 2.2**: if `(I_k, P)` is a generator matrix of a Hermitian self-orthogonal
`[k + m, k]_{q^2}` linear code, then `P * (P.map σ)ᵀ = -1` (where `σ` is the `q`-Frobenius
automorphism) and `P` has full row rank `k`. -/
theorem proposition_2_2 [Finite F] {q k m : ℕ} (hq : Nat.card F = q ^ 2)
    {C : TauCeti.LinearCode F (Fin k ⊕ Fin m)}
    (hso : C.IsHermitianSelfOrthogonal q hq)
    {P : Matrix (Fin k) (Fin m) F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P)) :
    P * (P.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F))ᵀ = -1 ∧ P.rank = k := by
  let σ : F →+* F := (FiniteField.qFrobeniusEquiv F q hq : F →+* F)
  let G := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hgram : G * (G.map σ)ᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hi : G.row i ∈ C.hermitianDual q hq := by
      apply hso.le_hermitianDual
      rw [← hgen]
      exact Matrix.row_mem_generatedBy G i
    have hj : G.row j ∈ C := by
      rw [← hgen]
      exact Matrix.row_mem_generatedBy G j
    have hinner := (Submodule.mem_hermitianDual' hq).mp hi (G.row j) hj
    rw [CodingTheory.hermitianInner_def] at hinner
    refine Eq.trans ?_ hinner
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, σ, RingHom.coe_coe,
      FiniteField.qFrobeniusEquiv_apply, Matrix.row_apply, mul_comm]
  have h1 : (1 : Matrix (Fin k) (Fin k) F) + P * (P.map σ)ᵀ = 0 :=
    (fromCols_one_mul_map_transpose σ P).symm.trans hgram
  have hP : P * (P.map σ)ᵀ = -1 := eq_neg_of_add_eq_zero_right h1
  refine ⟨hP, ?_⟩
  have hmul_one : P * (-(P.map σ)ᵀ) = 1 := by
    rw [Matrix.mul_neg, hP, neg_neg]
  have hle1 : k ≤ P.rank := by
    have hr := Matrix.rank_mul_le_left P (-(P.map σ)ᵀ)
    rw [hmul_one, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  have hle2 : P.rank ≤ k := by
    simpa only [Fintype.card_fin] using P.rank_le_card_height
  exact le_antisymm hle2 hle1

/-- **Proposition 2.1 (Hermitian part)**: if `(I_n, A)` is a generator matrix of a Hermitian
self-orthogonal (in particular, Hermitian self-dual) linear code of length `2n` and dimension `n`,
then `A * (A.map σ)ᵀ = -1` and `A` is invertible (`IsUnit A`). -/
theorem proposition_2_1_hermitian [Finite F] {q n : ℕ} (hq : Nat.card F = q ^ 2)
    {C : TauCeti.LinearCode F (Fin n ⊕ Fin n)}
    (hso : C.IsHermitianSelfOrthogonal q hq)
    {A : Matrix (Fin n) (Fin n) F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) A)) :
    A * (A.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F))ᵀ = -1 ∧ IsUnit A := by
  obtain ⟨hA, _⟩ := proposition_2_2 hq hso hG
  let B := -(A.map (FiniteField.qFrobeniusEquiv F q hq : F →+* F))ᵀ
  have hmul_one : A * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_neg, hA, neg_neg]
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul_one, Matrix.det_one]
  exact ⟨hA, (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩)⟩

end SystematicGenerator

/-! ### 2. Unified Galois-hull dimension scaling (Theorem 2.1, Corollaries 2.1 & 2.2) -/

section HullScaling

variable {F ι : Type*} [Field F]

/-- For any finite-dimensional subspace `H ≤ (ι → F)` of dimension `h`, there exists a subset
`S : Finset ι` of cardinality `h` such that coordinate restriction `H →ₗ[F] (S → F)` is a
linear isomorphism. -/
private lemma exists_finset_card_eq_finrank_and_coordEquiv [Finite ι] (H : Submodule F (ι → F)) :
    ∃ (S : Finset ι) (e : H ≃ₗ[F] (S → F)),
      S.card = Module.finrank F H ∧ ∀ (x : H) (s : S), e x s = x.1 s.1 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let evalF : ι → Module.Dual F H := fun i ↦ (LinearMap.proj i).comp H.subtype
  let W : Submodule F (Module.Dual F H) := Submodule.span F (Set.range evalF)
  have hspan : W = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank F W < Module.finrank F (Module.Dual F H) :=
      Submodule.finrank_lt hne_top
    let f : Module.Dual F (Module.Dual F H) →ₗ[F] Module.Dual F W := Module.Dual.transpose W.subtype
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hrange_le : Module.finrank F (LinearMap.range f) ≤ Module.finrank F (Module.Dual F W) :=
      Submodule.finrank_le (LinearMap.range f)
    have hdH : Module.finrank F (Module.Dual F H) = Module.finrank F H := Subspace.dual_finrank_eq
    have hdDH : Module.finrank F (Module.Dual F (Module.Dual F H)) = Module.finrank F H := by
      rw [Subspace.dual_finrank_eq, hdH]
    have hdW : Module.finrank F (Module.Dual F W) = Module.finrank F W := Subspace.dual_finrank_eq
    rw [hdDH] at hrank
    rw [hdW] at hrange_le
    rw [hdH] at hlt
    have hker_pos : 0 < Module.finrank F (LinearMap.ker f) := by omega
    have hker_ne : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker] at hψ_ker
    let x : H := (Module.evalEquiv F H).symm ψ
    have hx_eval : ∀ i : ι, x.1 i = 0 := by
      intro i
      have hmem : evalF i ∈ W := Submodule.subset_span (Set.mem_range_self i)
      have h0 : f ψ ⟨evalF i, hmem⟩ = 0 := congrFun (congrArg DFunLike.coe hψ_ker) ⟨evalF i, hmem⟩
      have hev : (Module.evalEquiv F H x) (evalF i) = evalF i x := rfl
      have hψx : Module.evalEquiv F H x = ψ := (Module.evalEquiv F H).apply_symm_apply ψ
      rw [hψx] at hev
      exact hev.symm.trans h0
    have hx0 : x = 0 := Subtype.ext (funext hx_eval)
    apply hψ_ne
    rw [← (Module.evalEquiv F H).apply_symm_apply ψ]
    change Module.evalEquiv F H x = 0
    rw [hx0, map_zero]
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' F evalF
  change Submodule.span F (Set.range (evalF ∘ a)) = W at ha_span
  rw [hspan] at ha_span
  have hκ_fin : Finite κ := Finite.of_injective a ha_inj
  let : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ F (Module.Dual F H) := Module.Basis.mk ha_li (ge_of_eq ha_span)
  let S : Finset ι := Finset.univ.image a
  have hScard : S.card = Module.finrank F H := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, ← Module.finrank_eq_card_basis b,
      Subspace.dual_finrank_eq]
  let res : H →ₗ[F] (S → F) :=
    { toFun := fun x s ↦ x.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    have hdual_zero : ∀ φ : Module.Dual F H, φ x = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span F (Set.range (evalF ∘ a)) := by
        rw [ha_span]
        trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hjS : a j ∈ S := Finset.mem_image_of_mem a (Finset.mem_univ j)
        exact congrFun hx ⟨a j, hjS⟩
      · simp
      · intro u v _ _ hu hv
        simp [hu, hv]
      · intro c u _ hu
        simp [hu]
    by_contra hx0
    have hne : Module.evalEquiv F H x ≠ 0 := by
      intro h0
      exact hx0 ((Module.evalEquiv F H).injective (h0.trans (map_zero _).symm))
    obtain ⟨φ, hφ⟩ := DFunLike.ne_iff.mp hne
    exact hφ (hdual_zero φ)
  have hfin_eq : Module.finrank F H = Module.finrank F (S → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hScard]
  let e : H ≃ₗ[F] (S → F) :=
    LinearEquiv.ofBijective res ⟨hres_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfin_eq).mp hres_inj⟩
  exact ⟨S, e, hScard, fun _ _ ↦ rfl⟩

/-- **Unified Galois-hull dimension scaling theorem**: let `σ : F ≃+* F` be a ring automorphism
admitting a unit `lam : Fˣ` with `(lam : F) * σ (lam : F) ≠ 1`. For any linear code
`C ≤ (ι → F)` and any integer `l' ≤ galoisHullDim σ C`, there exists `u : ι → Fˣ` such that
`galoisHullDim σ (C.unitDiagScale u) = l'`. -/
theorem exists_unitDiagScale_galoisHullDim_eq [Fintype ι] {σ : F ≃+* F}
    (hlam : ∃ lam : Fˣ, (lam : F) * σ (lam : F) ≠ 1)
    (C : Submodule F (ι → F)) (hcase : Function.Involutive σ ∨ C ≤ σ.galoisDual C)
    {l' : ℕ} (hl' : l' ≤ galoisHullDim σ C) :
    ∃ u : ι → Fˣ, galoisHullDim σ (C.unitDiagScale u) = l' := by
  classical
  obtain ⟨lam, hlam_ne⟩ := hlam
  let H₀ := galoisHull σ C
  obtain ⟨S, eS, hScard, heS_apply⟩ := exists_finset_card_eq_finrank_and_coordEquiv H₀
  have hScard_eq : S.card = galoisHullDim σ C := by
    rw [hScard, galoisHullDim_def]
  obtain ⟨S', hS'S, hS'card⟩ :=
    Finset.exists_subset_card_eq (by omega : galoisHullDim σ C - l' ≤ S.card)
  let u : ι → Fˣ := fun i ↦ if i ∈ S' then lam else 1
  let H₁ : Submodule F (ι → F) :=
    { carrier := {x | x ∈ H₀ ∧ ∀ i ∈ S', x i = 0}
      zero_mem' := ⟨H₀.zero_mem, fun _ _ ↦ rfl⟩
      add_mem' := fun hx hy ↦ ⟨H₀.add_mem hx.1 hy.1, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
      smul_mem' := fun {c x} hx ↦ ⟨H₀.smul_mem c hx.1, fun i hi ↦ by simp [hx.2 i hi]⟩ }
  let U : (ι → F) ≃ₗ[F] (ι → F) := TauCeti.monomialEquiv u (Equiv.refl ι)
  have hhull_eq : galoisHull σ (C.unitDiagScale u) = H₁.map U.toLinearMap := by
    ext y
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [mem_galoisHull, galoisDual_unitDiagScale, Submodule.unitDiagScale_def,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_unitDiagScale,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    change (x ∈ C ∧ ∃ z ∈ σ.galoisDual C,
        (fun i ↦ (((Units.map σ.symm.toMonoidHom (u i))⁻¹ : Fˣ) : F) * z i) = U x) ↔
      x ∈ H₀ ∧ ∀ i ∈ S', x i = 0
    constructor
    · rintro ⟨hxC, z, hz_dual, hz_eq⟩
      have hDz : ∀ i : ι, z i = σ.symm (u i : F) * (u i : F) * x i := by
        intro i
        have hi := congrFun hz_eq i
        simp only [U, TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply] at hi
        let w : Fˣ := Units.map σ.symm.toMonoidHom (u i)
        have hmul : (w : F) * (((w⁻¹ : Fˣ) : F) * z i) = (w : F) * ((u i : F) * x i) :=
          congrArg ((w : F) * ·) hi
        have hleft : (w : F) * (((w⁻¹ : Fˣ) : F) * z i) = z i := by
          rw [← mul_assoc, Units.mul_inv, one_mul]
        have hw : (w : F) = σ.symm (u i : F) := rfl
        rw [hleft, hw, ← mul_assoc] at hmul
        exact hmul
      have hσDz : ∀ i : ι, σ (z i) = (u i : F) * σ (u i : F) * σ (x i) := by
        intro i
        rw [hDz i, map_mul, map_mul, RingEquiv.apply_symm_apply]
      have hxS' : ∀ j ∈ S', x j = 0 := by
        intro j hjS'
        let sj : S := ⟨j, hS'S hjS'⟩
        let wj : H₀ := eS.symm (Pi.single (M := fun _ : S ↦ F) sj 1)
        have hwj_apply : ∀ s : S, wj.1 s.1 = Pi.single (M := fun _ : S ↦ F) sj 1 s := by
          intro s
          rw [← heS_apply wj s, LinearEquiv.apply_symm_apply]
        have horth1 : ∑ i : ι, wj.1 i * σ (z i) = 0 :=
          (RingEquiv.mem_galoisDual σ C z).mp hz_dual wj.1 (galoisHull_le_self σ C wj.2)
        have horth2 : ∑ i : ι, wj.1 i * σ (x i) = 0 := by
          rcases hcase with hinv | hso
          · have h0 : ∑ i : ι, x i * σ (wj.1 i) = 0 :=
              (RingEquiv.mem_galoisDual σ C wj.1).mp (galoisHull_le_galoisDual σ C wj.2) x hxC
            have h1 := congrArg σ h0
            rw [map_sum, map_zero] at h1
            refine Eq.trans ?_ h1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, hinv (wj.1 i), mul_comm]
          · exact (RingEquiv.mem_galoisDual σ C x).mp (hso hxC) wj.1
              (galoisHull_le_self σ C wj.2)
        have hdiff : ∑ i : ι, wj.1 i * (σ (z i) - σ (x i)) = 0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, horth1, horth2, sub_self]
        have hterm_zero : ∀ i : ι, i ≠ j → wj.1 i * (σ (z i) - σ (x i)) = 0 := by
          intro i hij
          by_cases hiS' : i ∈ S'
          · have hiS : i ∈ S := hS'S hiS'
            have hne_s : (⟨i, hiS⟩ : S) ≠ sj := fun h ↦ hij (congrArg Subtype.val h)
            have hw0 : wj.1 i = 0 := by
              have hsp := hwj_apply ⟨i, hiS⟩
              rw [Pi.single_eq_of_ne hne_s] at hsp
              exact hsp
            rw [hw0, zero_mul]
          · have hui : u i = 1 := by simp [u, hiS']
            have hzi : σ (z i) = σ (x i) := by
              rw [hσDz i, hui]
              simp
            rw [hzi, sub_self, mul_zero]
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          (fun i _ hij ↦ hterm_zero i hij)] at hdiff
        have hwj_j : wj.1 j = 1 := by
          have hsp := hwj_apply sj
          rw [Pi.single_eq_same] at hsp
          exact hsp
        have hzj : σ (z j) = (lam : F) * σ (lam : F) * σ (x j) := by
          rw [hσDz j]
          simp [u, hjS']
        rw [hzj, hwj_j, one_mul, ← sub_one_mul, mul_eq_zero] at hdiff
        exact (map_eq_zero σ).mp (hdiff.resolve_left (sub_ne_zero.mpr hlam_ne))
      have hzx : z = x := by
        ext i
        rw [hDz i]
        by_cases hiS' : i ∈ S'
        · rw [hxS' i hiS', mul_zero]
        · simp [u, hiS']
      refine ⟨(mem_galoisHull).mpr ⟨hxC, ?_⟩, hxS'⟩
      rwa [← hzx]
    · rintro ⟨hxH₀, hxS'⟩
      refine ⟨galoisHull_le_self σ C hxH₀, x, galoisHull_le_galoisDual σ C hxH₀, ?_⟩
      ext i
      simp only [U, TauCeti.monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply]
      by_cases hiS' : i ∈ S'
      · rw [hxS' i hiS', mul_zero, mul_zero]
      · simp [u, hiS']
  have hdim_H₁ : Module.finrank F H₁ = l' := by
    let H₁' : Submodule F H₀ := H₁.comap H₀.subtype
    have hmap_H₁' : H₁'.map H₀.subtype = H₁ :=
      Submodule.map_comap_eq_of_le fun x hx ↦ ⟨⟨x, hx.1⟩, rfl⟩
    have hfin1 : Module.finrank F H₁ = Module.finrank F H₁' := by
      rw [← hmap_H₁', (Submodule.equivMapOfInjective H₀.subtype
        (Submodule.injective_subtype H₀) H₁').finrank_eq]
    let K : Submodule F (S → F) :=
      { carrier := {f | ∀ s : S, s.1 ∈ S' → f s = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hf hg s hs ↦ by simp [hf s hs, hg s hs]
        smul_mem' := fun {c f} hf s hs ↦ by simp [hf s hs] }
    have hmap_K : H₁'.map eS.toLinearMap = K := by
      ext f
      obtain ⟨w, rfl⟩ := eS.surjective f
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
      change (w.1 ∈ H₀ ∧ ∀ i ∈ S', w.1 i = 0) ↔ ∀ s : S, s.1 ∈ S' → eS w s = 0
      constructor
      · intro hw s hs
        rw [heS_apply]
        exact hw.2 s.1 hs
      · intro hf
        refine ⟨w.2, fun i hi ↦ ?_⟩
        have hiS : i ∈ S := hS'S hi
        rw [← heS_apply w ⟨i, hiS⟩]
        exact hf ⟨i, hiS⟩ hi
    have hfin2 : Module.finrank F H₁' = Module.finrank F K := by
      rw [← hmap_K, LinearEquiv.finrank_map_eq]
    let eK : K ≃ₗ[F] ({s : S // s.1 ∉ S'} → F) :=
      { toFun := fun f t ↦ f.1 t.1
        invFun := fun g ↦ ⟨fun s ↦ if hs : s.1 ∈ S' then 0 else g ⟨s, hs⟩,
          fun s hs ↦ by simp [hs]⟩
        left_inv := fun f ↦ Subtype.ext (funext fun s ↦ by
          by_cases hs : s.1 ∈ S'
          · simp [hs, f.2 s hs]
          · simp [hs])
        right_inv := fun g ↦ funext fun t ↦ by simp [t.2]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin3 : Module.finrank F K = Fintype.card {s : S // s.1 ∉ S'} := by
      rw [eK.finrank_eq, Module.finrank_fintype_fun_eq_card]
    have hcard_compl : Fintype.card {s : S // s.1 ∉ S'} = (S \ S').card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun t ↦ ⟨t.1.1, Finset.mem_sdiff.mpr ⟨t.1.2, t.2⟩⟩
          invFun := fun x ↦ ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, (Finset.mem_sdiff.mp x.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hfin1, hfin2, hfin3, hcard_compl, Finset.card_sdiff_of_subset hS'S, hScard_eq, hS'card]
    omega
  refine ⟨u, ?_⟩
  rw [galoisHullDim_def, hhull_eq, LinearEquiv.finrank_map_eq, hdim_H₁]

/-- Over a finite field `F` of cardinality `q ^ 2` with `3 ≤ q`, there exists a unit `lam : Fˣ`
such that `lam ^ (q + 1) ≠ 1`. -/
theorem exists_unit_mul_qFrobenius_ne_one [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (hq3 : 3 ≤ q) :
    ∃ lam : Fˣ, (lam : F) * FiniteField.qFrobeniusEquiv F q hq (lam : F) ≠ 1 := by
  obtain ⟨lam, hlam⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨lam, fun heq ↦ ?_⟩
  rw [FiniteField.qFrobeniusEquiv_apply] at heq
  have hpow : (lam : F) ^ (q + 1) = 1 := by
    calc (lam : F) ^ (q + 1) = (lam : F) * (lam : F) ^ q := by ring
      _ = 1 := heq
  have hupow : lam ^ (q + 1) = 1 := Units.ext hpow
  have hdvd : orderOf lam ∣ q + 1 := orderOf_dvd_of_pow_eq_one hupow
  have hord : orderOf lam = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hlam, Nat.card_units, hq]
  rw [hord] at hdvd
  have hle : q ^ 2 - 1 ≤ q + 1 := Nat.le_of_dvd (by omega) hdvd
  have hsq : q ^ 2 ≤ q + 2 := by omega
  nlinarith

/-- **Theorem 2.1**: let `q ≥ 3` be a prime power and let `C ≤ (ι → F)` be a Hermitian
self-orthogonal `[n, k]_{q^2}` linear code (`Nat.card F = q ^ 2`). Then for every integer
`0 ≤ h ≤ k`, there exists a coordinatewise unit scaling `u : ι → Fˣ` such that
`C.unitDiagScale u` (which is monomially equivalent to `C`) has Hermitian hull dimension `h`. -/
theorem theorem_2_1 [Fintype ι] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {C : Submodule F (ι → F)} (hso : C.IsHermitianSelfOrthogonal q hq)
    {h : ℕ} (hh : h ≤ Module.finrank F C) :
    ∃ u : ι → Fˣ,
      TauCeti.IsMonomialEquivalent C (C.unitDiagScale u) ∧
        hermitianHullDim q hq (C.unitDiagScale u) = h := by
  have hhull_le : h ≤ galoisHullDim (FiniteField.qFrobeniusEquiv F q hq) C := by
    rw [← hermitianHullDim_eq_galoisHullDim,
      (isHermitianSelfOrthogonal_iff_hermitianHullDim_eq_finrank hq C).mp hso]
    exact hh
  obtain ⟨u, hu⟩ := exists_unitDiagScale_galoisHullDim_eq
    (exists_unit_mul_qFrobenius_ne_one hq hq3) C
    (Or.inl (FiniteField.qFrobeniusEquiv_involutive hq)) hhull_le
  refine ⟨u, Submodule.isMonomialEquivalent_unitDiagScale C u, ?_⟩
  rwa [hermitianHullDim_eq_galoisHullDim]

/-- **Corollary 2.1**: over a finite field `F` of cardinality `p ^ e` (`p` prime, `l : ℕ`), let
`σ := frobeniusEquiv F p ^ l` (`x ↦ x ^ (p ^ l)`). Under the sharp non-divisibility condition
`¬ (p ^ e - 1 ∣ p ^ l + 1)`, every `l`-Galois self-orthogonal linear code `C ≤ σ.galoisDual C`
of dimension `k` is monomially equivalent (via `unitDiagScale`) to a code of `l`-Galois hull
dimension `h` for every `0 ≤ h ≤ k`. -/
theorem corollary_2_1 [Fintype ι] [Finite F] {p e l : ℕ}
    [ExpChar F p] (hp : Nat.card F = p ^ e) (hdiv : ¬ (p ^ e - 1 ∣ p ^ l + 1))
    {C : Submodule F (ι → F)}
    (hso : C ≤ (frobeniusEquiv F p ^ l).galoisDual C)
    {h : ℕ} (hh : h ≤ Module.finrank F C) :
    ∃ u : ι → Fˣ,
      TauCeti.IsMonomialEquivalent C (C.unitDiagScale u) ∧
        galoisHullDim (frobeniusEquiv F p ^ l) (C.unitDiagScale u) = h := by
  let σ : F ≃+* F := frobeniusEquiv F p ^ l
  have hσ_apply : ∀ (m : ℕ) (x : F), ((frobeniusEquiv F p ^ m : F ≃+* F) x) = x ^ (p ^ m) := by
    intro m
    induction m with
    | zero =>
      intro x
      simp
    | succ m ih =>
      intro x
      have hmul : ((frobeniusEquiv F p ^ (m + 1) : F ≃+* F) x) =
          frobeniusEquiv F p ((frobeniusEquiv F p ^ m : F ≃+* F) x) := by
        rw [pow_succ']
        rfl
      rw [hmul, ih, frobeniusEquiv_def, ← pow_mul, ← pow_succ]
  have hlam : ∃ lam : Fˣ, (lam : F) * σ (lam : F) ≠ 1 := by
    obtain ⟨lam, hlam_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine ⟨lam, fun heq ↦ ?_⟩
    change (lam : F) * ((frobeniusEquiv F p ^ l : F ≃+* F) (lam : F)) = 1 at heq
    rw [hσ_apply l (lam : F)] at heq
    have hpow : (lam : F) ^ (p ^ l + 1) = 1 := by
      calc (lam : F) ^ (p ^ l + 1) = (lam : F) * (lam : F) ^ (p ^ l) := by ring
        _ = 1 := heq
    have hdvd : orderOf lam ∣ p ^ l + 1 := orderOf_dvd_of_pow_eq_one (Units.ext hpow)
    have hord : orderOf lam = p ^ e - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hlam_gen, Nat.card_units, hp]
    rw [hord] at hdvd
    exact hdiv hdvd
  have hhull_eq : galoisHull σ C = C := by
    rw [galoisHull_def]
    exact inf_eq_left.mpr hso
  have hhull_le : h ≤ galoisHullDim σ C := by
    rw [galoisHullDim_def, hhull_eq]
    exact hh
  obtain ⟨u, hu⟩ := exists_unitDiagScale_galoisHullDim_eq hlam C (Or.inr hso) hhull_le
  exact ⟨u, Submodule.isMonomialEquivalent_unitDiagScale C u, hu⟩

/-- **Corollary 2.2 (hull-reduction part)**: let `q ≥ 3` be a prime power and let `C ≤ (ι → F)` be
any linear code over `F` (`Nat.card F = q ^ 2`). For every integer
`0 ≤ l' ≤ hermitianHullDim q hq C`, there exists `u : ι → Fˣ` such that `C.unitDiagScale u`
(which is monomially equivalent to `C`) has Hermitian hull dimension `l'`. -/
theorem corollary_2_2_hull [Fintype ι] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (C : Submodule F (ι → F)) {l' : ℕ} (hl' : l' ≤ hermitianHullDim q hq C) :
    ∃ u : ι → Fˣ,
      TauCeti.IsMonomialEquivalent C (C.unitDiagScale u) ∧
        hermitianHullDim q hq (C.unitDiagScale u) = l' := by
  rw [hermitianHullDim_eq_galoisHullDim] at hl'
  obtain ⟨u, hu⟩ := exists_unitDiagScale_galoisHullDim_eq
    (exists_unit_mul_qFrobenius_ne_one hq hq3) C
    (Or.inl (FiniteField.qFrobeniusEquiv_involutive hq)) hl'
  refine ⟨u, Submodule.isMonomialEquivalent_unitDiagScale C u, ?_⟩
  rwa [hermitianHullDim_eq_galoisHullDim]

/-- **Corollary 2.2 (EAQECC construction)**: given a linear `[n, k]_{q^2}` code `C ≤ (ι → F)`
(`Nat.card F = q ^ 2`, `3 ≤ q`) with Hermitian hull dimension `h = hermitianHullDim q hq C` and any
integer `0 ≤ l ≤ h`, scaling `C` to Hermitian hull dimension `l` and taking the Hermitian EAQEC
stabilizer code of its Hermitian dual yields an `[[n, n - k - l, d⊥, k - l]]_q` EAQEC code over
`fixedSubfield q hq` (where `d⊥` is the minimum Hamming distance of `C.hermitianDual q hq`). -/
theorem corollary_2_2_eaqecc [Fintype ι] [Finite F] [DecidableEq F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (C : Submodule F (ι → F)) {l : ℕ}
    (hl : l ≤ hermitianHullDim q hq C) :
    ∃ D : Submodule F (ι → F),
      TauCeti.IsMonomialEquivalent C D ∧
        hermitianHullDim q hq D = l ∧
        TauCeti.eaqeccLogicalDim (hermitianEAQECC hq (D.hermitianDual q hq)) =
          Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist (hermitianEAQECC hq (D.hermitianDual q hq)) =
          ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist ∧
        TauCeti.eaqeccEbits (hermitianEAQECC hq (D.hermitianDual q hq)) =
          Module.finrank F C - l := by
  classical
  obtain ⟨u, hequiv, hdim_D⟩ := corollary_2_2_hull hq hq3 C hl
  let D := C.unitDiagScale u
  have hfin_D : Module.finrank F D = Module.finrank F C := Submodule.finrank_unitDiagScale C u
  have hfin_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hdual_fin : Module.finrank F (D.hermitianDual q hq) =
      Fintype.card ι - Module.finrank F C := by
    have := Submodule.finrank_add_finrank_hermitianDual hq D
    omega
  have hdual_hull : hermitianHullDim q hq (D.hermitianDual q hq) = l := by
    rw [hermitianHullDim_hermitianDual, hdim_D]
  have hdual_dist : ((D.hermitianDual q hq : Set (ι → F))).hammingMinDist =
      ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist := by
    change (((C.unitDiagScale u).hermitianDual q hq : Set (ι → F))).hammingMinDist = _
    rw [hermitianDual_unitDiagScale, Submodule.hammingMinDist_unitDiagScale]
  refine ⟨D, hequiv, hdim_D, ?_, ?_, ?_⟩
  · rw [eaqeccLogicalDim_hermitianEAQECC, hdual_fin, hdual_hull]
  · rw [eaqeccMinDist_hermitianEAQECC, hdual_dist]
  · rw [eaqeccEbits_hermitianEAQECC, hdual_fin, hdual_hull]
    omega

end HullScaling

end

end

end Papers.arxiv_2206_13995
