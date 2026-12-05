module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs
public import Papers.arxiv_2202_02086.ShortenedIncidence

/-!
# Indecomposability, Example 1, Composite Fields, and Row-Removal Invariance

Formalizes the remainder of Section 3.2 and the mathematical remark of Section 4 of Bouyukliev and
Bouyuklieva, *"About Code Equivalence -- a Geometric Approach"* (`arXiv:2202.02086v1`),
establishing:

* **Indecomposability & Case (2) order formula (`main.tex` line 395)**: `IsIndecomposableCode`,
  diagonal-automorphism constancy (`eq_const_of_isIndecomposableCode_of_diagonal`), the exact
  order formula $|\mathrm{Aut}_{\mathrm{mon}}(C_1)| = (q - 1)|H_1|$ for indecomposable codes
  (`card_monomialAut_eq_of_isIndecomposable`, `card_semilinearAut_zmod_eq_of_isIndecomposable`),
  and the counterexample $G_1 = I_3$ over $\mathbb{F}_3$ showing that strict inequality can occur
  for decomposable projective codes (`erratum_case_two_order_formula_false`).
* **Example 1 (`main.tex` lines 400–432)**: full verification of the ternary $[6, 3]_3$ pair
  $C_1, C_2$ (`ex1G1`, `ex1G2`, `ex1Sigma`, `ex1Q`, `ex1Lam`), including nontriviality of
  $H_1, H_2$, matching of $\mathcal{N}(A_{G_1})$ and $\mathcal{N}(A_{G_2})$ under $\sigma$, the
  exact homogeneous linear system solution family $p(1, 2, 1, 2, 1, 2)$, sequential equivalence
  (`ex1_props`), and a proof that the swapped matrix equation at line 412 has no invertible
  diagonal solution (`erratum_example1_swapped_equation_false`).
* **Remark 2 (`main.tex` lines 439–446)**: the composite-field systematic semilinear equivalence
  criterion Eq. (5) with automatic invertibility (`remark_two_systematic_semilinear_iff`), together
  with cyclicity and exact order $m$ of $\mathrm{Aut}(\mathbb{F}_{p^m})$
  (`isCyclic_ringAut_finiteField`, `natCard_ringAut_finiteField`).
* **Section 4 remark (`main.tex` line 462)**: rows of $A_G$ of maximum weight $n$ normalize to
  all-ones rows (`hammingNorm_row_shortenedSimplexMatrix_eq_length_iff`), and removing all-ones
  rows preserves both the column automorphism group (`mem_matrixColAutGroup_iff_nonAllOnesRows`)
  and matrix isomorphism (`matrixIsomorphic_iff_nonAllOnesRows`).

## Main declarations

* `IsIndecomposableCode`, `eq_const_of_isIndecomposableCode_of_diagonal`,
  `card_monomialAut_eq_of_isIndecomposable`, `card_semilinearAut_zmod_eq_of_isIndecomposable`,
  `erratum_case_two_order_formula_false`.
* `ex1G1`, `ex1G2`, `ex1C1`, `ex1C2`, `ex1Sigma`, `ex1Q`, `ex1LamVec`, `ex1Lam`, `ex1_props`,
  `erratum_example1_swapped_equation_false`.
* `remark_two_systematic_semilinear_iff`, `isCyclic_ringAut_finiteField`,
  `natCard_ringAut_finiteField`.
* `hammingNorm_row_shortenedSimplexMatrix_eq_length_iff`, `nonAllOnesRowsSubmatrix`,
  `mem_matrixColAutGroup_iff_nonAllOnesRows`, `matrixIsomorphic_iff_nonAllOnesRows`.

## Source correspondence

* `main.tex` (Section 3.2, lines 395, 400–446; Section 4, line 462):
  * Line 395: `IsIndecomposableCode`, `eq_const_of_isIndecomposableCode_of_diagonal`,
    `card_monomialAut_eq_of_isIndecomposable`, `card_semilinearAut_zmod_eq_of_isIndecomposable`,
    `erratum_case_two_order_formula_false`.
  * Example 1 (lines 400–432): `ex1G1`, `ex1G2`, `ex1C1`, `ex1C2`, `ex1Sigma`, `ex1Q`,
    `ex1LamVec`, `ex1Lam`, `ex1_props`, `erratum_example1_swapped_equation_false`.
  * Remark 2 (lines 439–446): `remark_two_systematic_semilinear_iff`,
    `isCyclic_ringAut_finiteField`, `natCard_ringAut_finiteField`.
  * Section 4 remark (line 462): `hammingNorm_row_shortenedSimplexMatrix_eq_length_iff`,
    `nonAllOnesRowsSubmatrix`, `mem_matrixColAutGroup_iff_nonAllOnesRows`,
    `matrixIsomorphic_iff_nonAllOnesRows`.

## Formalization Notes

* Line 395 states that if every generator $\tau_i$ of $H_1$ lifts to $C_1$, then
  $|\mathrm{Aut}(C_1)| = (q - 1)|H_1|$. Over prime fields this equality holds for indecomposable
  codes (`card_semilinearAut_zmod_eq_of_isIndecomposable`), but fails for decomposable codes such
  as $G_1 = I_3$ over $\mathbb{F}_3$, where $(q - 1)|H_1| = 12$ while $|\mathrm{Aut}(C_1)| = 48$
  (`erratum_case_two_order_formula_false`).
* Line 412 writes $Q G_1 = G_2 P_\sigma \mathrm{diag}(\lambda_1, \dots, \lambda_6)$ with $G_1$
  and $G_2$ swapped; that equation forces $\lambda_2 = 0$ (0-based `lam 1 = 0`,
  `erratum_example1_swapped_equation_false`), whereas the system lines 414–428 and matrix $Q$ at
  line 430 solve $Q G_2 = G_1 P_\sigma \mathrm{diag}(\lambda_1, \dots, \lambda_6)$ (`ex1_props`).
-/

public section

namespace Papers.arxiv_2202_02086

open Finset Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

section IndecomposableAndOrderFormula

/-- A linear code $C \subseteq F^n$ is *indecomposable* if no nontrivial partition
$\mathrm{Fin}\,n = I \sqcup I^c$ ($I \ne \emptyset$, $I^c \ne \emptyset$) preserves $C$ under
coordinate restriction onto $I$. -/
def IsIndecomposableCode {n : ℕ} {F : Type*} [DivisionRing F] (C : LinearCode F (Fin n)) :
    Prop :=
  ∀ I : Finset (Fin n), I.Nonempty → Iᶜ.Nonempty →
    ∃ v ∈ C, (fun j ↦ if j ∈ I then v j else 0) ∉ C

theorem isIndecomposableCode_def {n : ℕ} {F : Type*} [DivisionRing F]
    (C : LinearCode F (Fin n)) :
    IsIndecomposableCode C ↔
      ∀ I : Finset (Fin n), I.Nonempty → Iᶜ.Nonempty →
        ∃ v ∈ C, (fun j ↦ if j ∈ I then v j else 0) ∉ C := Iff.rfl

@[simp, grind =] theorem isIndecomposableCode_iff {n : ℕ} {F : Type*} [DivisionRing F]
    {C : LinearCode F (Fin n)} :
    IsIndecomposableCode C ↔
      ∀ I : Finset (Fin n), I.Nonempty → Iᶜ.Nonempty →
        ∃ v ∈ C, (fun j ↦ if j ∈ I then v j else 0) ∉ C := Iff.rfl

private def polyEvalDiagOp {n : ℕ} {F : Type*} [Field F] (d : Fin n → F) :
    List F → (Fin n → F) → (Fin n → F)
  | [] => id
  | a :: t => fun v j ↦ (d j - a) * polyEvalDiagOp d t v j

private lemma polyEvalDiagOp_mem {n : ℕ} {F : Type*} [Field F] {C : LinearCode F (Fin n)}
    {d : Fin n → F} (hd : ∀ v ∈ C, (fun j ↦ d j * v j) ∈ C)
    (L : List F) {v : Fin n → F} (hv : v ∈ C) :
    polyEvalDiagOp d L v ∈ C := by
  induction L with
  | nil => exact hv
  | cons a t ih =>
    have hw : polyEvalDiagOp d t v ∈ C := ih
    have hmul : (fun j ↦ d j * polyEvalDiagOp d t v j) ∈ C := hd _ hw
    have hsub : (fun j ↦ d j * polyEvalDiagOp d t v j) - a • polyEvalDiagOp d t v ∈ C :=
      C.sub_mem hmul (C.smul_mem a hw)
    convert hsub using 1
    ext j
    simp [polyEvalDiagOp, sub_mul, smul_eq_mul]

private lemma polyEvalDiagOp_apply {n : ℕ} {F : Type*} [Field F] (d : Fin n → F)
    (L : List F) (v : Fin n → F) (j : Fin n) :
    polyEvalDiagOp d L v j = (L.map (fun a ↦ d j - a)).prod * v j := by
  induction L with
  | nil => simp [polyEvalDiagOp]
  | cons a t ih =>
    simp only [polyEvalDiagOp, List.map_cons, List.prod_cons, ih, mul_assoc]

/-- Any diagonal linear map preserving an indecomposable code $C$ must act by a constant scalar
across all coordinates. -/
theorem eq_const_of_isIndecomposableCode_of_diagonal {n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} (hC : IsIndecomposableCode C)
    (d : Fin n → F) (hd : ∀ v ∈ C, (fun j ↦ d j * v j) ∈ C) (i j : Fin n) :
    d i = d j := by
  classical
  let c : F := d i
  let S : Finset F := (Finset.univ.image d).erase c
  let L : List F := S.toList
  let r : F := (L.map (fun a ↦ c - a)).prod
  have hr0 : r ≠ 0 := by
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨a, haL, ha_eq⟩ := List.mem_map.mp h0
    have haS : a ∈ S := Finset.mem_toList.mp haL
    exact (Finset.ne_of_mem_erase haS).symm (sub_eq_zero.mp ha_eq)
  have hprod_ne : ∀ k : Fin n, d k ≠ c → (L.map (fun a ↦ d k - a)).prod = 0 := by
    intro k hk
    refine List.prod_eq_zero (List.mem_map.mpr ⟨d k, Finset.mem_toList.mpr ?_, sub_self _⟩)
    exact Finset.mem_erase.mpr ⟨hk, Finset.mem_image_of_mem d (Finset.mem_univ k)⟩
  let I : Finset (Fin n) := Finset.univ.filter fun k ↦ d k = c
  have hrest : ∀ v ∈ C, (fun k ↦ if k ∈ I then v k else 0) ∈ C := by
    intro v hv
    have hw : r⁻¹ • polyEvalDiagOp d L v ∈ C := C.smul_mem r⁻¹ (polyEvalDiagOp_mem hd L hv)
    convert hw using 1
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, polyEvalDiagOp_apply, I, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hk : d k = c
    · simp [hk, r, inv_mul_cancel_left₀ hr0]
    · simp [hk, hprod_ne k hk]
  by_contra hne
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hjIc : j ∈ Iᶜ := by
    rw [Finset.mem_compl, Finset.mem_filter]
    exact fun h ↦ hne h.2.symm
  obtain ⟨v, hv, hvnot⟩ := hC I ⟨i, hiI⟩ ⟨j, hjIc⟩
  exact hvnot (hrest v hv)

private lemma diagonal_mul_permMatrix_ex {n : ℕ} {F : Type*} [Field F]
    (d : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    Matrix.diagonal d * σ.permMatrix F =
      σ.permMatrix F * Matrix.diagonal (fun j ↦ d (σ.symm j)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h]

/-- **Sharpness of the Case (2) order formula (`main.tex` line 395)**: when $n > 0$, $C_1$ is
indecomposable, and every element of $H_1 = \mathrm{Aut}(\mathcal{N}(A_{G_1}))$ lifts to $C_1$,
the monomial automorphism group has exact order $(q - 1)|H_1|$. -/
theorem card_monomialAut_eq_of_isIndecomposable {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F] (hn : 0 < n)
    {C₁ : LinearCode F (Fin n)} {G₁ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hind : IsIndecomposableCode C₁)
    (hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁) :
    Nat.card (TauCeti.monomialAut C₁) =
      (Fintype.card F - 1) *
        Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) := by
  classical
  let B := { M : monomialMatrixSubgroup F n //
    ∃ Q : Matrix.GeneralLinearGroup (Fin k) F, Q.1 * G₁ = G₁ * M.1.1 }
  have hcardB : Nat.card (TauCeti.monomialAut C₁) = Nat.card B :=
    Nat.card_congr (monomialAutEquivMatrixAut hG₁).toEquiv
  let φ : B →* Equiv.Perm (Fin n) :=
    { toFun := fun M ↦ (monomialMatrixSubgroupEquiv F n M.1).1⁻¹
      map_one' := by
        have h1 : (1 : B).1 =
            ⟨monomialMatrixGL F (1 : Equiv.Perm (Fin n)) 1, monomialMatrixGL_mem F 1 1⟩ := by
          apply Subtype.ext; apply Units.ext
          change (1 : Matrix (Fin n) (Fin n) F) = _
          simp
        change (monomialMatrixSubgroupEquiv F n (1 : B).1).1⁻¹ = 1
        rw [h1, monomialMatrixSubgroupEquiv_mk]; simp
      map_mul' := fun M₁ M₂ ↦ by
        let p₁ := monomialMatrixSubgroupEquiv F n M₁.1
        let p₂ := monomialMatrixSubgroupEquiv F n M₂.1
        have hM1 : (M₁.1.1 : Matrix (Fin n) (Fin n) F) =
            p₁.1.permMatrix F * Matrix.diagonal (fun j ↦ (p₁.2 j : F)) := by
          rw [← coe_monomialMatrixSubgroupEquiv_symm_apply F n p₁,
            (monomialMatrixSubgroupEquiv F n).symm_apply_apply]
        have hM2 : (M₂.1.1 : Matrix (Fin n) (Fin n) F) =
            p₂.1.permMatrix F * Matrix.diagonal (fun j ↦ (p₂.2 j : F)) := by
          rw [← coe_monomialMatrixSubgroupEquiv_symm_apply F n p₂,
            (monomialMatrixSubgroupEquiv F n).symm_apply_apply]
        have hmul : (M₁ * M₂).1 = ⟨monomialMatrixGL F (p₂.1 * p₁.1)
            (fun j ↦ p₁.2 (p₂.1.symm j) * p₂.2 j), monomialMatrixGL_mem F _ _⟩ := by
          apply Subtype.ext; apply Units.ext
          change (M₁.1.1 : Matrix (Fin n) (Fin n) F) * (M₂.1.1 : Matrix (Fin n) (Fin n) F) =
            (monomialMatrixGL F (p₂.1 * p₁.1)
              (fun j ↦ p₁.2 (p₂.1.symm j) * p₂.2 j) : Matrix (Fin n) (Fin n) F)
          rw [hM1, hM2, coe_monomialMatrixGL, Matrix.mul_assoc,
            ← Matrix.mul_assoc (Matrix.diagonal _),
            diagonal_mul_permMatrix_ex (fun j ↦ (p₁.2 j : F)) p₂.1,
            ← Matrix.mul_assoc (p₁.1.permMatrix F), ← Matrix.mul_assoc (p₁.1.permMatrix F),
            ← Matrix.permMatrix_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
          simp
        change (monomialMatrixSubgroupEquiv F n (M₁ * M₂).1).1⁻¹ = _
        rw [hmul, monomialMatrixSubgroupEquiv_mk]
        simp [p₁, p₂] }
  have hcard_prod : Nat.card B = Nat.card φ.ker * Nat.card φ.range := by
    have hidx := Subgroup.card_mul_index φ.ker
    have hq : φ.ker.index = Nat.card φ.range := by
      rw [Subgroup.index]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq] at hidx; exact hidx.symm
  let ι : Fˣ →* φ.ker :=
    { toFun := fun c ↦
        ⟨⟨⟨monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c),
            monomialMatrixGL_mem F 1 (fun _ ↦ c)⟩,
          ⟨{ val := Matrix.diagonal (fun _ ↦ (c : F))
             inv := Matrix.diagonal (fun _ ↦ ((c⁻¹ : Fˣ) : F))
             val_inv := by
               rw [Matrix.diagonal_mul_diagonal]
               ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
             inv_val := by
               rw [Matrix.diagonal_mul_diagonal]
               ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply] }, by
            ext i j
            simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]⟩⟩, by
          rw [MonoidHom.mem_ker]
          change (monomialMatrixSubgroupEquiv F n
            ⟨monomialMatrixGL F 1 (fun _ ↦ c), monomialMatrixGL_mem F 1 (fun _ ↦ c)⟩).1⁻¹ = 1
          rw [monomialMatrixSubgroupEquiv_mk]; simp⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
        change (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ (1 : Fˣ)) :
          Matrix (Fin n) (Fin n) F) = 1
        simp
      map_mul' := fun c₁ c₂ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
        change (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₁ * c₂) :
            Matrix (Fin n) (Fin n) F) =
          (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₁) :
              Matrix (Fin n) (Fin n) F) *
            (monomialMatrixGL F (1 : Equiv.Perm (Fin n)) (fun _ ↦ c₂) :
              Matrix (Fin n) (Fin n) F)
        simp [Matrix.diagonal_mul_diagonal] }
  have hι_bij : Function.Bijective ι := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨⟨M, ⟨Q, hQ⟩⟩, hker⟩ ↦ ?_⟩
    · let j₀ : Fin n := ⟨0, hn⟩
      have hmat : (ι c₁).1.1.1.1 j₀ j₀ = (ι c₂).1.1.1.1 j₀ j₀ := by rw [h]
      have hc : (c₁ : F) = (c₂ : F) := by simpa [ι, Matrix.diagonal_apply] using hmat
      exact Units.ext hc
    · have hp1 : (monomialMatrixSubgroupEquiv F n M).1 = 1 := by
        rw [MonoidHom.mem_ker] at hker
        exact inv_eq_one.mp hker
      have hM_sub : M =
          (monomialMatrixSubgroupEquiv F n).symm (monomialMatrixSubgroupEquiv F n M) :=
        ((monomialMatrixSubgroupEquiv F n).symm_apply_apply M).symm
      have hM_eq : (M.1 : Matrix (Fin n) (Fin n) F) =
          Matrix.diagonal (fun j ↦ ((monomialMatrixSubgroupEquiv F n M).2 j : F)) := by
        conv_lhs => rw [hM_sub]
        rw [coe_monomialMatrixSubgroupEquiv_symm_apply, hp1, Matrix.permMatrix_one,
          Matrix.one_mul]
      have hdiag : ∀ v ∈ C₁,
          (fun j ↦ ((monomialMatrixSubgroupEquiv F n M).2 j : F) * v j) ∈ C₁ := by
        intro v hv
        rw [← (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁.1, Matrix.mem_generatedBy_iff]
          at hv ⊢
        obtain ⟨a, rfl⟩ := hv
        refine ⟨a ᵥ* Q.1, funext fun j ↦ ?_⟩
        have hmul : (a ᵥ* (Q.1 * G₁)) j = (a ᵥ* (G₁ * M.1.1)) j := by rw [hQ]
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hmul
        change ((a ᵥ* Q.1) ᵥ* G₁) j = (a ᵥ* G₁ ᵥ* (M.1 : Matrix (Fin n) (Fin n) F)) j at hmul
        rw [hmul, hM_eq, Matrix.vecMul_diagonal, mul_comm]
      have hconst : ∀ j : Fin n,
          (monomialMatrixSubgroupEquiv F n M).2 j =
            (monomialMatrixSubgroupEquiv F n M).2 ⟨0, hn⟩ := fun j ↦
        Units.ext (eq_const_of_isIndecomposableCode_of_diagonal hind _ hdiag j ⟨0, hn⟩)
      refine ⟨(monomialMatrixSubgroupEquiv F n M).2 ⟨0, hn⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
      change (monomialMatrixGL F (1 : Equiv.Perm (Fin n))
        (fun _ ↦ (monomialMatrixSubgroupEquiv F n M).2 ⟨0, hn⟩) : Matrix (Fin n) (Fin n) F) =
        (M.1 : Matrix (Fin n) (Fin n) F)
      rw [hM_eq, coe_monomialMatrixGL, Matrix.permMatrix_one, Matrix.one_mul]
      ext a b; by_cases hab : a = b <;> simp [hab, hconst]
  have hcard_ker : Nat.card φ.ker = Fintype.card F - 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective ι hι_bij), Nat.card_eq_fintype_card,
      Fintype.card_units]
  have hrange_eq :
      φ.range = matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨M, ⟨Q, hQ⟩⟩, rfl⟩
      let p := monomialMatrixSubgroupEquiv F n M
      have hM : (M.1 : Matrix (Fin n) (Fin n) F) =
          p.1.permMatrix F * Matrix.diagonal (fun j ↦ (p.2 j : F)) := by
        rw [← coe_monomialMatrixSubgroupEquiv_symm_apply F n p,
          (monomialMatrixSubgroupEquiv F n).symm_apply_apply]
      have hQ' : Q.1 * G₁ =
          matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ * p.1.permMatrix F *
            Matrix.diagonal (fun j ↦ (p.2 j : F)) := by
        have hid : matrixMapRingEquiv (RingEquiv.refl F).toRingHom G₁ = G₁ := by ext i j; rfl
        rw [hid, Matrix.mul_assoc, ← hM, hQ]
      obtain ⟨ρ₀, hρ₀⟩ := semilinear_shortenedSimplexMatrix_relation hQ'
      exact mem_matrixColAutGroup.mpr ⟨ρ₀, hρ₀⟩
    · intro τ hτ
      have hinv : τ⁻¹ ∈ liftableColPerms G₁ := (liftableColPerms G₁).inv_mem (hH hτ)
      obtain ⟨Q, D, hQ⟩ := mem_liftableColPerms.mp hinv
      refine ⟨⟨⟨monomialMatrixGL F τ⁻¹ D, monomialMatrixGL_mem F τ⁻¹ D⟩, ⟨Q, ?_⟩⟩, ?_⟩
      · rw [coe_monomialMatrixGL, ← Matrix.mul_assoc]; exact hQ
      · change (monomialMatrixSubgroupEquiv F n
          ⟨monomialMatrixGL F τ⁻¹ D, monomialMatrixGL_mem F τ⁻¹ D⟩).1⁻¹ = τ
        rw [monomialMatrixSubgroupEquiv_mk]; simp
  rw [hcardB, hcard_prod, hcard_ker, hrange_eq]

/-- **Sharpness of Case (2) order formula over prime fields (`main.tex` line 395)**: for an
indecomposable code $C_1$ over $\mathbb{F}_p$ ($n > 0$) with
$H_1 \le \mathrm{liftableColPerms}(G_1)$, $|\mathrm{Aut}(C_1)| = (p - 1)|H_1|$. -/
theorem card_semilinearAut_zmod_eq_of_isIndecomposable {p k n : ℕ} [Fact p.Prime]
    (hn : 0 < n) [LinearOrder (ZMod p)] {C₁ : LinearCode (ZMod p) (Fin n)}
    {G₁ : Matrix (Fin k) (Fin n) (ZMod p)} (hG₁ : IsFullRankGenerator C₁ G₁)
    (hind : IsIndecomposableCode C₁)
    (hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁) :
    Nat.card (TauCeti.semilinearAut C₁) =
      (p - 1) * Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) := by
  have hinj : Function.Injective
      (MulAction.toPermHom ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (Fin n → ZMod p)) :=
    fun f g h ↦ LinearEquiv.ext fun x ↦ by simpa using Equiv.Perm.ext_iff.mp h x
  rw [semilinearAut_zmod_eq_map_monomialAut, Subgroup.card_map_of_injective hinj,
    card_monomialAut_eq_of_isIndecomposable hn hG₁ hind (by convert hH)]
  congr 2
  · rw [ZMod.card p]
  · convert rfl

/-- **Erratum counterexample for `main.tex` line 395**: taking $G_1 = I_3$ over $\mathbb{F}_3$
yields a full-rank, systematic, full-length, projective $[3, 3, 1]_3$ code for which every
$\tau \in H_1 = S_3$ lifts to $C_1$, yet $(q - 1)|H_1| = 12 \ne 48 = |\mathrm{Aut}(C_1)|$. -/
theorem erratum_case_two_order_formula_false :
    let _ := zmodLinearOrder 3
    let G₁ : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
    let C₁ : LinearCode (ZMod 3) (Fin 3) := G₁.generatedBy
    IsFullRankGenerator C₁ G₁ ∧
      IsSystematicMatrix G₁ ∧
      C₁.IsFullLength ∧
      C₁.IsProjective ∧
      matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤ liftableColPerms G₁ ∧
      (Fintype.card (ZMod 3) - 1) *
        Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) = 12 ∧
      Nat.card (TauCeti.monomialAut C₁) = 48 ∧
      Nat.card (TauCeti.semilinearAut C₁) = 48 := by
  let _ := zmodLinearOrder 3
  let G₁ : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
  let C₁ : LinearCode (ZMod 3) (Fin 3) := G₁.generatedBy
  have hli : LinearIndependent (ZMod 3) G₁.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [G₁, Matrix.one_apply] using congrFun hc i
  have hG₁ : IsFullRankGenerator C₁ G₁ := ⟨G₁.isGeneratorMatrix_generatedBy, hli⟩
  have hsys : IsSystematicMatrix G₁ := ⟨le_rfl, fun i j ↦ by simp [G₁, Matrix.one_apply]⟩
  have hcol : ∀ j : Fin 3, G₁.col j ≠ 0 := fun j h0 ↦ by
    have hj := congrFun h0 j; norm_num [G₁] at hj
  have hfull : C₁.IsFullLength := (isFullLength_iff_col_ne_zero hG₁.1).mpr hcol
  have hproj : C₁.IsProjective := by
    rw [isProjective_iff_isProjectiveMultiset hfull hG₁.1,
      isProjectiveMultiset_multisetOfCols_iff hcol]
    intro j₁ j₂ hmk
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ (hcol j₁) (hcol j₂)).mp hmk
    by_contra hne
    have hj := congrFun hc j₁
    simp [G₁, hne] at hj
  have htop_lift : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≤ liftableColPerms G₁ := fun τ _ ↦ by
    refine mem_liftableColPerms.mpr ⟨⟨τ.permMatrix (ZMod 3), τ⁻¹.permMatrix (ZMod 3),
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, 1, ?_⟩
    simp [G₁]
  have hH : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) ≤
      liftableColPerms G₁ := le_trans le_top htop_lift
  have hH_top : matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁)) = ⊤ :=
    top_le_iff.mp (le_trans htop_lift (by convert liftableColPerms_le_matrixColAutGroup G₁))
  have hcard12 : (Fintype.card (ZMod 3) - 1) *
      Nat.card (matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix G₁))) = 12 := by
    rw [hH_top, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardMon : Nat.card (TauCeti.monomialAut C₁) = 48 := by
    let B := { M : monomialMatrixSubgroup (ZMod 3) 3 //
      ∃ Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3), Q.1 * G₁ = G₁ * M.1.1 }
    have heq : B ≃ monomialMatrixSubgroup (ZMod 3) 3 :=
      { toFun := Subtype.val
        invFun := fun M ↦ ⟨M, ⟨M.1, by simp [G₁]⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (monomialAutEquivMatrixAut hG₁).toEquiv, Nat.card_congr heq,
      Nat.card_congr (monomialMatrixSubgroupEquiv (ZMod 3) 3), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
    decide
  have hcardSem : Nat.card (TauCeti.semilinearAut C₁) = 48 := by
    have hinj : Function.Injective
        (MulAction.toPermHom ((Fin 3 → ZMod 3) ≃ₗ[ZMod 3] (Fin 3 → ZMod 3)) (Fin 3 → ZMod 3)) :=
      fun f g h ↦ LinearEquiv.ext fun x ↦ by simpa using Equiv.Perm.ext_iff.mp h x
    rw [semilinearAut_zmod_eq_map_monomialAut, Subgroup.card_map_of_injective hinj, hcardMon]
  exact ⟨hG₁, hsys, hfull, hproj, hH, hcard12, hcardMon, hcardSem⟩

end IndecomposableAndOrderFormula

section ExampleOne

/-- First $3 \times 6$ ternary generator matrix $G_1$ in Example 1 (`main.tex` lines 402–406). -/
@[expose] def ex1G1 : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 0

/-- Second $3 \times 6$ ternary generator matrix $G_2$ in Example 1 (`main.tex` lines 406–410). -/
@[expose] def ex1G2 : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 2

theorem ex1G1_def : ex1G1 =
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 0 :
      Matrix (Fin 3) (Fin 6) (ZMod 3)) := rfl

theorem ex1G2_def : ex1G2 =
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 2 :
      Matrix (Fin 3) (Fin 6) (ZMod 3)) := rfl

/-- First ternary $[6, 3]_3$ code $C_1$ of Example 1. -/
@[expose] def ex1C1 : LinearCode (ZMod 3) (Fin 6) := ex1G1.generatedBy

/-- Second ternary $[6, 3]_3$ code $C_2$ of Example 1. -/
@[expose] def ex1C2 : LinearCode (ZMod 3) (Fin 6) := ex1G2.generatedBy

theorem ex1C1_def : ex1C1 = ex1G1.generatedBy := rfl
theorem ex1C2_def : ex1C2 = ex1G2.generatedBy := rfl

/-- Column permutation $\sigma = (2\ 3\ 4)$ (in $1$-based indexing, i.e., `1 ↦ 2 ↦ 3 ↦ 1` in
`Fin 6`) from Example 1 (`main.tex` line 412). -/
@[expose] def ex1Sigma : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 2 3

theorem ex1Sigma_def : ex1Sigma = Equiv.swap (1 : Fin 6) 2 * Equiv.swap 2 3 := rfl

/-- Invertible $3 \times 3$ matrix $Q \in \mathrm{GL}(3, 3)$ from Example 1
(`main.tex` line 430). -/
@[expose] def ex1Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) where
  val := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

theorem ex1Q_val_def :
    ex1Q.1 =
      (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
        | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0 :
        Matrix (Fin 3) (Fin 3) (ZMod 3)) := rfl

/-- Base solution vector $(1, 2, 1, 2, 1, 2)$ of the linear system in Example 1 (`main.tex` line
429). -/
@[expose] def ex1LamVec : Fin 6 → ZMod 3 := ![1, 2, 1, 2, 1, 2]

theorem ex1LamVec_def : ex1LamVec = ![(1 : ZMod 3), 2, 1, 2, 1, 2] := rfl

/-- Unit vector $\lambda = (1, 2, 1, 2, 1, 2) \in (\mathbb{F}_3^\times)^6$ in Example 1. -/
@[expose] def ex1Lam : Fin 6 → (ZMod 3)ˣ :=
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  ![1, u2, 1, u2, 1, u2]

theorem ex1Lam_coe (j : Fin 6) : (ex1Lam j : ZMod 3) = ex1LamVec j := by
  fin_cases j <;> decide

private lemma ex1_linearIndependent_of_systematic {n : ℕ} (G : Matrix (Fin 3) (Fin n) (ZMod 3))
    (hn : 3 ≤ n) (hsys : ∀ i r : Fin 3, G i (Fin.castLE hn r) = if i = r then 1 else 0) :
    LinearIndependent (ZMod 3) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h := congrFun hc (Fin.castLE hn r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have hs : (∑ i : Fin 3, c i * G.row i (Fin.castLE hn r)) = c r := by
    rw [Finset.sum_eq_single r]
    · have hr : G.row r (Fin.castLE hn r) = 1 := by simpa using hsys r r
      rw [hr, mul_one]
    · intro i _ hir
      have hi : G.row i (Fin.castLE hn r) = 0 := by simpa [hir] using hsys i r
      rw [hi, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  exact hs ▸ h

/-- **Complete verification of Example 1 (`main.tex` lines 400–432)**: $G_1$ and $G_2$ are
systematic full-row-rank generator matrices, both $H_1$ and $H_2$ are nontrivial, $\sigma$ matches
$\mathcal{N}(A_{G_1})$ to $\mathcal{N}(A_{G_2})$, $p(1, 2, 1, 2, 1, 2)$ solves the homogeneous
linear system for all $p \in \mathbb{F}_3$, $Q G_2 = G_1 P_\sigma \mathrm{diag}(\lambda)$, and
$C_1$ is sequentially equivalent to $C_2$. -/
theorem ex1_props :
    IsFullRankGenerator ex1C1 ex1G1 ∧
      IsFullRankGenerator ex1C2 ex1G2 ∧
      IsSystematicMatrix ex1G1 ∧
      IsSystematicMatrix ex1G2 ∧
      (let _ := zmodLinearOrder 3
       matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix ex1G1)) ≠ ⊥ ∧
         matrixColAutGroup (normalizeMatrix (shortenedSimplexMatrix ex1G2)) ≠ ⊥) ∧
      (let _ := zmodLinearOrder 3
       ∃ τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card (ZMod 3)) 3)),
         (normalizeMatrix (shortenedSimplexMatrix ex1G1)).submatrix τ ex1Sigma.symm =
           normalizeMatrix (shortenedSimplexMatrix ex1G2)) ∧
      ex1Q.1 * ex1G2 =
        ex1G1 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal (fun j ↦ (ex1Lam j : ZMod 3)) ∧
      (∀ (p : ZMod 3) (j : Fin 6), 3 ≤ j.1 →
        shortenedLeftFactor ex1G1 (by decide : 3 ≤ 6) ex1Sigma (p • ex1LamVec) *ᵥ ex1G2.col j =
          (p • ex1LamVec) j • ex1G1.col (ex1Sigma.symm j)) ∧
      IsSeqCodeEquivalent ex1C1 ex1C2 := by
  have hsys1 : IsSystematicMatrix ex1G1 :=
    ⟨by decide, by decide⟩
  have hsys2 : IsSystematicMatrix ex1G2 :=
    ⟨by decide, by decide⟩
  have hG1 : IsFullRankGenerator ex1C1 ex1G1 :=
    ⟨ex1G1.isGeneratorMatrix_generatedBy,
      ex1_linearIndependent_of_systematic ex1G1 (by decide) hsys1.2⟩
  have hG2 : IsFullRankGenerator ex1C2 ex1G2 :=
    ⟨ex1G2.isGeneratorMatrix_generatedBy,
      ex1_linearIndependent_of_systematic ex1G2 (by decide) hsys2.2⟩
  have hQeq : ex1Q.1 * ex1G2 =
      ex1G1 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal (fun j ↦ (ex1Lam j : ZMod 3)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hlin : ∀ (p : ZMod 3) (j : Fin 6), 3 ≤ j.1 →
      shortenedLeftFactor ex1G1 (by decide : 3 ≤ 6) ex1Sigma (p • ex1LamVec) *ᵥ ex1G2.col j =
        (p • ex1LamVec) j • ex1G1.col (ex1Sigma.symm j) := by
    intro p j hj
    have hmul : (p • ex1Q.1) * ex1G2 =
        ex1G1 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal (p • ex1LamVec) := by
      calc (p • ex1Q.1) * ex1G2
          = p • (ex1Q.1 * ex1G2) := Matrix.smul_mul p ex1Q.1 ex1G2
        _ = p • (ex1G1 * ex1Sigma.permMatrix (ZMod 3) *
              Matrix.diagonal (fun s ↦ (ex1Lam s : ZMod 3))) := by rw [hQeq]
        _ = ex1G1 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal (p • ex1LamVec) := by
              ext a b; simp [Matrix.mul_apply, Finset.mul_sum, ex1Lam_coe, mul_left_comm]
    exact ((mul_systematic_eq_iff_shortenedLeftFactor hsys2.2 (p • ex1Q.1) ex1Sigma
      (p • ex1LamVec)).mp hmul).2 j hj
  have hseq : IsSeqCodeEquivalent ex1C1 ex1C2 :=
    isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent.mpr
      ((isMonomialEquivalent_iff_exists_matrix_eq hG1 hG2).mpr ⟨ex1Q, ex1Sigma, ex1Lam, hQeq⟩)
  refine ⟨hG1, hG2, hsys1, hsys2, ?_, ?_, hQeq, hlin, hseq⟩
  · dsimp only
    let _ := zmodLinearOrder 3
    have h1 : Equiv.swap (1 : Fin 6) 5 ∈ liftableColPerms ex1G1 := by
      refine mem_liftableColPerms.mpr ⟨1, 1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h2 : Equiv.swap (2 : Fin 6) 5 ∈ liftableColPerms ex1G2 := by
      let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
      refine mem_liftableColPerms.mpr ⟨1, ![1, 1, u2, 1, 1, u2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> decide
    refine ⟨fun hbot ↦ ?_, fun hbot ↦ ?_⟩
    · have hmem : Equiv.swap (1 : Fin 6) 5 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 6))) := by
        rw [← hbot]
        exact (by convert liftableColPerms_le_matrixColAutGroup ex1G1 h1)
      have heq1 : Equiv.swap (1 : Fin 6) 5 = 1 := Subgroup.mem_bot.mp hmem
      have h5 : Equiv.swap (1 : Fin 6) 5 1 = (1 : Fin 6) := congrArg (· 1) heq1
      norm_num at h5
    · have hmem : Equiv.swap (2 : Fin 6) 5 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 6))) := by
        rw [← hbot]
        exact (by convert liftableColPerms_le_matrixColAutGroup ex1G2 h2)
      have heq2 : Equiv.swap (2 : Fin 6) 5 = 1 := Subgroup.mem_bot.mp hmem
      have h5 : Equiv.swap (2 : Fin 6) 5 2 = (2 : Fin 6) := congrArg (· 2) heq2
      norm_num at h5
  · dsimp only
    let _ := zmodLinearOrder 3
    have hQ' : ex1Q.1 * ex1G2 =
        matrixMapRingEquiv (RingEquiv.refl (ZMod 3)).toRingHom ex1G1 *
          ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal (fun j ↦ (ex1Lam j : ZMod 3)) := by
      have hid : matrixMapRingEquiv (RingEquiv.refl (ZMod 3)).toRingHom ex1G1 = ex1G1 := by
        ext i j; rfl
      rwa [hid]
    obtain ⟨τ, hτ⟩ := semilinear_shortenedSimplexMatrix_relation hQ'
    exact ⟨τ, by convert hτ⟩

/-- **Erratum note for `main.tex` line 412**: the printed matrix equation
$Q G_1 = G_2 P_\sigma \mathrm{diag}(\lambda_1, \dots, \lambda_6)$ (with $G_1$ and $G_2$ swapped)
forces $\lambda_2 = 0$ (0-based `lam 1 = 0`), so it has no invertible diagonal solution. -/
theorem erratum_example1_swapped_equation_false
    (Q : Matrix (Fin 3) (Fin 3) (ZMod 3)) (lam : Fin 6 → ZMod 3)
    (h : Q * ex1G1 = ex1G2 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal lam) :
    lam 1 = 0 := by
  have h1 : (Q * ex1G1) 0 1 =
      (ex1G2 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal lam) 0 1 := by rw [h]
  have h5 : (Q * ex1G1) 0 5 =
      (ex1G2 * ex1Sigma.permMatrix (ZMod 3) * Matrix.diagonal lam) 0 5 := by rw [h]
  have hP : ex1G2 * ex1Sigma.permMatrix (ZMod 3) =
      (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 2 | 1, 5 => 0
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 2 :
        Matrix (Fin 3) (Fin 6) (ZMod 3)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL1 : (Q * ex1G1) 0 1 = Q 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, ex1G1_def]
  have hL5 : (Q * ex1G1) 0 5 = Q 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, ex1G1_def]
  rw [hL1, hP, Matrix.mul_diagonal] at h1
  rw [hL5, hP, Matrix.mul_diagonal] at h5
  have h1' : Q 0 1 = lam 1 := by simpa using h1
  have h5' : Q 0 1 = 0 := by simpa using h5
  exact h1'.symm.trans h5'

end ExampleOne

section RemarkTwoCompositeField

private lemma linearIndependent_map_ringEquiv {k n : ℕ} {F : Type*} [Field F]
    (ρ : F ≃+* F) {G : Matrix (Fin k) (Fin n) F} (hli : LinearIndependent F G.row) :
    LinearIndependent F (matrixMapRingEquiv ρ.toRingHom G).row := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have h0 : ∑ r : Fin k, ρ.symm (c r) • G.row r = 0 := by
    ext j
    have hj := congrArg ρ.symm (congrFun hc j)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      matrixMapRingEquiv_apply] using hj
  exact ρ.symm.injective ((hli (fun r ↦ ρ.symm (c r)) h0 i).trans (map_zero ρ.symm).symm)

/-- **Remark 2 (Eq. (5) over composite finite fields, `main.tex` lines 439–445)**: when
$G_2 = [I_k \mid E]$ is systematic, $C_1$ and $C_2$ are sequentially equivalent if and only if
there exist a column permutation $\sigma$ matching $\mathcal{N}(A_{G_1})$ to
$\mathcal{N}(A_{G_2})$, nonzero scalars $\lambda_1, \dots, \lambda_n \in F^\times$, and a field
automorphism $\rho \in \mathrm{Aut}(F)$ solving the homogeneous semilinear system for $j \ge k$.
(Any such solution makes $Q(\sigma, \lambda, \rho)$ automatically invertible.) -/
theorem remark_two_systematic_semilinear_iff {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂)
    (hsys₂ : IsSystematicMatrix G₂) :
    IsSeqCodeEquivalent C₁ C₂ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) (ρ : RingAut F),
        (∃ τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k)),
          (normalizeMatrix (shortenedSimplexMatrix G₁)).submatrix τ σ.symm =
            normalizeMatrix (shortenedSimplexMatrix G₂)) ∧
        ∀ j : Fin n, k ≤ j.1 →
          shortenedLeftFactor (matrixMapRingEquiv ρ.toRingHom G₁) hsys₂.le σ
            (fun s ↦ (lam s : F)) *ᵥ G₂.col j = (lam j : F) • (ρ ∘ G₁.col (σ.symm j)) := by
  rw [isSeqCodeEquivalent_iff_isSemilinearEquivalent,
    isSemilinearEquivalent_iff_exists_matrix_eq hG₁ hG₂]
  constructor
  · rintro ⟨Q, σ, lam, ρ, hQ⟩
    obtain ⟨τ, hτ⟩ := semilinear_shortenedSimplexMatrix_relation hQ
    have hsys := ((mul_systematic_eq_iff_shortenedLeftFactor (hk := hsys₂.le) hsys₂.2 Q.1 σ
      (fun s ↦ (lam s : F))).mp hQ).2
    refine ⟨σ, lam, ρ, ⟨τ, hτ⟩, fun j hj ↦ ?_⟩
    exact hsys j hj
  · rintro ⟨σ, lam, ρ, _, hsys⟩
    have heq : shortenedLeftFactor (matrixMapRingEquiv ρ.toRingHom G₁) hsys₂.le σ
        (fun s ↦ (lam s : F)) * G₂ =
        matrixMapRingEquiv ρ.toRingHom G₁ * σ.permMatrix F *
          Matrix.diagonal (fun s ↦ (lam s : F)) :=
      (mul_systematic_eq_iff_shortenedLeftFactor (hk := hsys₂.le) hsys₂.2 _ σ
        (fun s ↦ (lam s : F))).mpr ⟨rfl, fun j hj ↦ hsys j hj⟩
    have hunit := isUnit_shortenedLeftFactor_of_eq (linearIndependent_map_ringEquiv ρ hG₁.2)
      σ lam heq
    exact ⟨hunit.unit, σ, lam, ρ, heq⟩

/-- **Remark 2 (`main.tex` line 445)**: the automorphism group $\mathrm{Aut}(\mathbb{F}_q)$ of
any finite field is cyclic. -/
theorem isCyclic_ringAut_finiteField (F : Type*) [Field F] [Finite F] :
    IsCyclic (RingAut F) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _, _, hp, _⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hord :
      orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) = Nat.card Gal(F/ZMod p) := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, IsGalois.card_aut_eq_finrank]
  have : IsCyclic Gal(F/ZMod p) := isCyclic_of_orderOf_eq_card _ hord
  exact isCyclic_of_surjective (PaperLib.SemilinearGroup.ringAutEquivGalZMod p F).symm
    (PaperLib.SemilinearGroup.ringAutEquivGalZMod p F).symm.surjective

/-- **Remark 2 (`main.tex` line 445)**: for a finite field $F$ of cardinality $q = p^m$ ($p$
prime), the automorphism group $\mathrm{Aut}(F)$ has order $m$. -/
theorem natCard_ringAut_finiteField {F : Type*} [Field F] [Finite F] {p m : ℕ} [Fact p.Prime]
    (hcard : Nat.card F = p ^ m) :
    Nat.card (RingAut F) = m := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p', _, n', hp', hcard'⟩ := FiniteField.card' F
  have hpow_eq : p' ^ (n' : ℕ) = p ^ m := by
    rw [← hcard', ← Nat.card_eq_fintype_card, hcard]
  have hp_dvd : p' ∣ p ^ m := ⟨p' ^ ((n' : ℕ) - 1), by
    rw [← pow_succ', Nat.sub_add_cancel n'.pos, hpow_eq]⟩
  have hpeq : p' = p :=
    ((Nat.Prime.dvd_iff_eq (Fact.out : Nat.Prime p) hp'.ne_one).mp
      (hp'.dvd_of_dvd_pow hp_dvd)).symm
  subst hpeq
  let _ : Algebra (ZMod p') F := ZMod.algebra F p'
  have hfin_pow : p' ^ Module.finrank (ZMod p') F = p' ^ m := by
    have hm := Module.card_eq_pow_finrank (K := ZMod p') (V := F)
    rw [ZMod.card p', ← Nat.card_eq_fintype_card, hcard] at hm
    exact hm.symm
  rw [PaperLib.SemilinearGroup.card_ringAut p']
  exact Nat.pow_right_injective hp'.one_lt hfin_pow

end RemarkTwoCompositeField

section RowRemovalInvariance

/-- A row $i$ of $A_G$ has maximum Hamming weight $n$ (full support) if and only if row $i$ of
$\mathcal{N}(A_G)$ is the all-ones vector (`main.tex` line 462). -/
theorem hammingNorm_row_shortenedSimplexMatrix_eq_length_iff {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (G : Matrix (Fin k) (Fin n) F) (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    hammingNorm ((shortenedSimplexMatrix G).row i) = n ↔
      ∀ j : Fin n, normalizeMatrix (shortenedSimplexMatrix G) i j = 1 := by
  simp only [hammingNorm, normalizeMatrix_eq_one_iff, Matrix.row_apply]
  constructor
  · intro h j
    have huniv := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin n).symm)
    have hj : j ∈ Finset.univ := Finset.mem_univ j
    rw [← huniv] at hj
    exact (@Finset.mem_filter _ _ _ _ _).mp hj |>.2
  · intro hall
    have hcard : ∀ d : DecidablePred (fun j : Fin n ↦ shortenedSimplexMatrix G i j ≠ 0),
        (@Finset.filter (Fin n) (fun j ↦ shortenedSimplexMatrix G i j ≠ 0) d Finset.univ).card =
          n := by
      intro d
      have heq : @Finset.filter (Fin n) (fun j ↦ shortenedSimplexMatrix G i j ≠ 0) d
          Finset.univ = Finset.univ := by
        ext j
        rw [@Finset.mem_filter _ _ d]
        exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, hall j⟩⟩
      rw [heq, Finset.card_univ, Fintype.card_fin]
    exact hcard _

/-- Submatrix obtained from a binary matrix $B$ by removing all all-ones rows (`main.tex` line
462). -/
@[expose] def nonAllOnesRowsSubmatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix { i : Fin m // B.row i ≠ fun _ ↦ 1 } (Fin n) (ZMod 2) :=
  B.submatrix Subtype.val id

theorem nonAllOnesRowsSubmatrix_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nonAllOnesRowsSubmatrix B = B.submatrix Subtype.val id := rfl

@[simp, grind =] theorem nonAllOnesRowsSubmatrix_apply {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : { i : Fin m // B.row i ≠ fun _ ↦ 1 }) (j : Fin n) :
    nonAllOnesRowsSubmatrix B i j = B i.1 j := rfl

private lemma row_eq_ones_of_perm_row_eq {m n : ℕ} {B₁ B₂ : Matrix (Fin m) (Fin n) (ZMod 2)}
    {τ : Equiv.Perm (Fin m)} {σ : Equiv.Perm (Fin n)} (hτσ : B₁.submatrix τ σ = B₂)
    (i : Fin m) :
    B₁.row (τ i) = (fun _ ↦ 1) ↔ B₂.row i = (fun _ ↦ 1) := by
  constructor <;> intro h <;> ext j
  · have he := congrFun (congrFun hτσ i) j
    rw [Matrix.submatrix_apply] at he
    rw [Matrix.row_apply, ← he]
    exact congrFun h (σ j)
  · have he := congrFun (congrFun hτσ i) (σ.symm j)
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply] at he
    rw [Matrix.row_apply, he]
    exact congrFun h (σ.symm j)

/-- **Automorphism-group invariance under all-ones row removal (`main.tex` line 462)**:
$\sigma \in \mathrm{Aut}(B)$ if and only if $\sigma$ preserves the submatrix
`nonAllOnesRowsSubmatrix B` up to a permutation of its non-all-ones rows. -/
theorem mem_matrixColAutGroup_iff_nonAllOnesRows {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ matrixColAutGroup B ↔
      ∃ τ : Equiv.Perm { i : Fin m // B.row i ≠ fun _ ↦ 1 },
        (nonAllOnesRowsSubmatrix B).submatrix τ σ = nonAllOnesRowsSubmatrix B := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    have hpres : ∀ i : Fin m, B.row (τ i) ≠ (fun _ ↦ 1) ↔ B.row i ≠ (fun _ ↦ 1) := fun i ↦
      not_congr (row_eq_ones_of_perm_row_eq hτ i)
    let τsub : Equiv.Perm { i : Fin m // B.row i ≠ fun _ ↦ 1 } :=
      { toFun := fun i ↦ ⟨τ i.1, (hpres i.1).mpr i.2⟩
        invFun := fun i ↦ ⟨τ.symm i.1, by
          intro h
          apply i.2
          have h1 := (row_eq_ones_of_perm_row_eq hτ (τ.symm i.1)).mpr h
          rw [Equiv.apply_symm_apply] at h1
          exact h1⟩
        left_inv := fun i ↦ Subtype.ext (τ.left_inv i.1)
        right_inv := fun i ↦ Subtype.ext (τ.right_inv i.1) }
    refine ⟨τsub, ext fun i j ↦ ?_⟩
    simpa [τsub] using congrFun (congrFun hτ i.1) j
  · rintro ⟨τsub, hτsub⟩
    let g : Fin m → Fin m := fun i ↦ if hi : B.row i ≠ fun _ ↦ 1 then (τsub ⟨i, hi⟩).1 else i
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ h
      dsimp only [g] at h
      by_cases h1 : B.row i₁ ≠ fun _ ↦ 1 <;> by_cases h2 : B.row i₂ ≠ fun _ ↦ 1 <;>
        split_ifs at h
      · exact congrArg Subtype.val (τsub.injective (Subtype.ext h))
      · exact absurd (h ▸ (τsub ⟨i₁, h1⟩).2) h2
      · exact absurd (h.symm ▸ (τsub ⟨i₂, h2⟩).2) h1
      · exact h
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine mem_matrixColAutGroup.mpr ⟨τ, ext fun i j ↦ ?_⟩
    rw [Matrix.submatrix_apply]
    change B (g i) (σ j) = B i j
    dsimp only [g]
    split_ifs with hi
    · simpa using congrFun (congrFun hτsub ⟨i, hi⟩) j
    · have hrow : B.row i = fun _ ↦ 1 := not_not.mp hi
      exact (congrFun hrow (σ j)).trans (congrFun hrow j).symm

/-- **Matrix-isomorphism invariance under all-ones row removal (`main.tex` line 462)**: two
$m \times n$ binary matrices are isomorphic if and only if their submatrices
`nonAllOnesRowsSubmatrix` (obtained by deleting all-ones rows) are isomorphic via a bijection on
their non-all-ones rows and a column permutation $\sigma \in S_n$. -/
theorem matrixIsomorphic_iff_nonAllOnesRows {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) (ZMod 2)) :
    MatrixIsomorphic B₁ B₂ ↔
      ∃ (e : { i : Fin m // B₂.row i ≠ fun _ ↦ 1 } ≃
          { i : Fin m // B₁.row i ≠ fun _ ↦ 1 }) (σ : Equiv.Perm (Fin n)),
        (nonAllOnesRowsSubmatrix B₁).submatrix e σ = nonAllOnesRowsSubmatrix B₂ := by
  classical
  constructor
  · rintro ⟨τ, σ, hτσ⟩
    have hpres : ∀ i : Fin m, B₁.row (τ i) ≠ (fun _ ↦ 1) ↔ B₂.row i ≠ (fun _ ↦ 1) := fun i ↦
      not_congr (row_eq_ones_of_perm_row_eq hτσ i)
    let e : { i : Fin m // B₂.row i ≠ fun _ ↦ 1 } ≃
        { i : Fin m // B₁.row i ≠ fun _ ↦ 1 } :=
      { toFun := fun i ↦ ⟨τ i.1, (hpres i.1).mpr i.2⟩
        invFun := fun i ↦ ⟨τ.symm i.1, by
          intro h
          apply i.2
          have h1 := (row_eq_ones_of_perm_row_eq hτσ (τ.symm i.1)).mpr
          rw [Equiv.apply_symm_apply] at h1
          exact h1 h⟩
        left_inv := fun i ↦ Subtype.ext (τ.left_inv i.1)
        right_inv := fun i ↦ Subtype.ext (τ.right_inv i.1) }
    refine ⟨e, σ, ext fun i j ↦ ?_⟩
    simpa [e] using congrFun (congrFun hτσ i.1) j
  · rintro ⟨e, σ, heσ⟩
    let S₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ B₂.row i ≠ fun _ ↦ 1
    let S₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ B₁.row i ≠ fun _ ↦ 1
    have hcardS : S₂.card = S₁.card := by
      rw [← Fintype.card_coe S₂, ← Fintype.card_coe S₁]
      let eq₂ : S₂ ≃ { i : Fin m // B₂.row i ≠ fun _ ↦ 1 } :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eq₁ : S₁ ≃ { i : Fin m // B₁.row i ≠ fun _ ↦ 1 } :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.card_congr ((eq₂.trans e).trans eq₁.symm)
    have hcardComp : Fintype.card { i : Fin m // B₂.row i = fun _ ↦ 1 } =
        Fintype.card { i : Fin m // B₁.row i = fun _ ↦ 1 } := by
      have hc2 : Fintype.card { i : Fin m // B₂.row i = fun _ ↦ 1 } = S₂ᶜ.card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr (by
              simp [S₂, Finset.mem_filter, x.2])⟩
            invFun := fun x ↦ ⟨x.1, by
              have hx := Finset.mem_compl.mp x.2
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
              exact hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hc1 : Fintype.card { i : Fin m // B₁.row i = fun _ ↦ 1 } = S₁ᶜ.card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr (by
              simp [S₁, Finset.mem_filter, x.2])⟩
            invFun := fun x ↦ ⟨x.1, by
              have hx := Finset.mem_compl.mp x.2
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
              exact hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hc2, hc1, Finset.card_compl, Finset.card_compl, hcardS]
    let eComp : { i : Fin m // B₂.row i = fun _ ↦ 1 } ≃
        { i : Fin m // B₁.row i = fun _ ↦ 1 } := Fintype.equivOfCardEq hcardComp
    let g : Fin m → Fin m := fun i ↦
      if hi : B₂.row i ≠ fun _ ↦ 1 then (e ⟨i, hi⟩).1 else (eComp ⟨i, not_not.mp hi⟩).1
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ h
      dsimp only [g] at h
      by_cases h1 : B₂.row i₁ ≠ fun _ ↦ 1 <;> by_cases h2 : B₂.row i₂ ≠ fun _ ↦ 1 <;>
        split_ifs at h
      · exact congrArg Subtype.val (e.injective (Subtype.ext h))
      · exact absurd (eComp ⟨i₂, not_not.mp h2⟩).2 (h ▸ (e ⟨i₁, h1⟩).2)
      · exact absurd (eComp ⟨i₁, not_not.mp h1⟩).2 (h.symm ▸ (e ⟨i₂, h2⟩).2)
      · exact congrArg Subtype.val (eComp.injective (Subtype.ext h))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨τ, σ, ext fun i j ↦ ?_⟩
    rw [Matrix.submatrix_apply]
    change B₁ (g i) (σ j) = B₂ i j
    dsimp only [g]
    split_ifs with hi
    · simpa using congrFun (congrFun heσ ⟨i, hi⟩) j
    · have h1 : B₁.row (eComp ⟨i, not_not.mp hi⟩).1 = fun _ ↦ 1 :=
        (eComp ⟨i, not_not.mp hi⟩).2
      have h2 : B₂.row i = fun _ ↦ 1 := not_not.mp hi
      exact (congrFun h1 (σ j)).trans (congrFun h2 j).symm

end RowRemovalInvariance

end Papers.arxiv_2202_02086
