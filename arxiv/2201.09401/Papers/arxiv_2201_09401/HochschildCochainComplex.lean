module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Papers.arxiv_2201_09401.LeftTensorPowers
public import Papers.arxiv_2201_09401.MonoidAndBimoduleObjects

/-!
# Tuples of a Monoid Object, the Hochschild Cochain Complex, and Hochschild Cohomology

Formalization of Section 2 (`lines 1206–1467`) of Magnus Hellstrøm-Finnsen,
*Hochschild Cohomology, Monoid Objects and Monoidal Categories* (`arXiv:2201.09401v1`,
`hochschild_bims_jul_rev_submission.tex`), built on top of
`MonoidAndBimoduleObjects.lean` and `LeftTensorPowers.lean`.

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

- **Cochain groups (`lines 1368–1376`)**:
  - `Papers.arxiv_2201_09401.hochschildObj`: degree-`n` cochain group
    `AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X)`.
  - `Papers.arxiv_2201_09401.hochschildGroup`: `ℤ`-graded cochain groups vanishing in negative
    degrees.
- **Coface operators and differentials (Definition 2.5, `lines 1384–1403`)**:
  - `Papers.arxiv_2201_09401.hochschildCofaceAddHom`,
    `Papers.arxiv_2201_09401.hochschildCoface`: the `n + 2` coface maps
    `hochschildObj M X n ⟶ hochschildObj M X (n + 1)`.
  - `Papers.arxiv_2201_09401.hochschildCoface_comp_hochschildCoface`: the coface-coface
    simplicial identity `δ^j ∘ δ^i = δ^i ∘ δ^{j+1}` for `i ≤ j`.
  - `Papers.arxiv_2201_09401.hochschildNatDiff`,
    `Papers.arxiv_2201_09401.hochschildNatDiff_comp_hochschildNatDiff`: alternating-sum
    differentials satisfying `d^{n+1} ∘ d^n = 0`.
  - `Papers.arxiv_2201_09401.hochschildNatCochainComplex`: `ℕ`-indexed Hochschild cochain
    complex.
  - `Papers.arxiv_2201_09401.hochschildCochainComplex`: `ℤ`-indexed Hochschild cochain complex.
  - `Papers.arxiv_2201_09401.hochschildCochainComplexIsoExtend`: canonical isomorphism
    identifying `hochschildCochainComplex M X` with the zero-extension of
    `hochschildNatCochainComplex M X` along `ComplexShape.embeddingUpNat`.
- **Hochschild cohomology and quasi-centre (Definition 2.6, `lines 1421–1431`)**:
  - `Papers.arxiv_2201_09401.hochschildCohomology`: the `i`-th Hochschild cohomology group
    `(hochschildCochainComplex M X).homology i`.
  - `Papers.arxiv_2201_09401.hochschildCohomologyIsoQuotient`: explicit identification with
    `ker(d^i) ⧸ im(d^{i-1})` via `ShortComplex.abHomologyIso`.
  - `Papers.arxiv_2201_09401.quasiCentre`, `Papers.arxiv_2201_09401.quasiCentreIsoKer`,
    `Papers.arxiv_2201_09401.mem_ker_hochschildNatDiff_zero_iff`: identification of the
    quasi-centre `HH^0(M; X)` with `ker(d^0)`.
- **Functoriality in bimodules (Definition 1.7, Proposition 1.8)**:
  - `Papers.arxiv_2201_09401.hochschildCochainComplexMap`,
    `Papers.arxiv_2201_09401.hochschildCochainComplexFunctor`,
    `Papers.arxiv_2201_09401.hochschildCohomologyFunctor`: functoriality of the Hochschild
    cochain complex and Hochschild cohomology on `Bimod M M`.
- **Non-degenerate `ModuleCat ℤ` instantiation**:
  - `Papers.arxiv_2201_09401.matrixTwoInt_hochschild_witness`: non-triviality of `d^0` and
    `quasiCentre` on `Matrix (Fin 2) (Fin 2) ℤ` in `ModuleCat ℤ`.

## Source correspondence

- `hochschild_bims_jul_rev_submission.tex`, Section 2:
  - Setup (`lines 1210–1263`): preadditive monoidal category (`Preadditive`, `MonoidalCategory`,
    `MonoidalPreadditive`) and `CochainComplex AddCommGrpCat ℤ`.
  - Conventions (Convention 2.4, `lines 1272–1364`): `leftTensorPow`,
    `splitLeftAssoc`, and `leftMulFin` from `LeftTensorPowers.lean`.
  - Definition (Definition 2.5, `lines 1367–1416`): `Papers.arxiv_2201_09401.hochschildObj`,
    `Papers.arxiv_2201_09401.hochschildGroup`, `Papers.arxiv_2201_09401.hochschildCoface`,
    `Papers.arxiv_2201_09401.hochschildNatDiff`,
    `Papers.arxiv_2201_09401.hochschildCochainComplex`,
    `Papers.arxiv_2201_09401.hochschildCochainComplexIsoExtend`.
  - Definition (Definition 2.6, `lines 1421–1431`):
    `Papers.arxiv_2201_09401.hochschildCohomology`,
    `Papers.arxiv_2201_09401.hochschildCohomologyIsoQuotient`,
    `Papers.arxiv_2201_09401.quasiCentre`, `Papers.arxiv_2201_09401.quasiCentreIsoKer`.
-/

public section

universe v u

namespace Papers.arxiv_2201_09401

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj
open Papers.arxiv_2201_09401.Bimod
open scoped ZeroObject

section Cochains

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The degree-`n` Hochschild cochain group `Hom_C(M^{⊗ n}, X)` of a monoid object `M` with
coefficients in an `M`-bimodule object `X`. -/
@[expose, nolint defsWithUnderscore]
def hochschildObj (M : Mon C) (X : Bimod M M) (n : ℕ) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X)

theorem hochschildObj_def (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildObj M X n = AddCommGrpCat.of (leftTensorPow M.X n ⟶ X.X) :=
  rfl

/-- The `ℤ`-graded Hochschild cochain groups `C^i(M; X)`, equal to `hochschildObj M X n` for
`i = Int.ofNat n` and `0` for `i = Int.negSucc _`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildGroup (M : Mon C) (X : Bimod M M) : ℤ → AddCommGrpCat.{v}
  | Int.ofNat n => hochschildObj M X n
  | Int.negSucc _ => 0

@[simp]
theorem hochschildGroup_natCast (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildGroup M X (n : ℤ) = hochschildObj M X n :=
  rfl

@[simp]
theorem hochschildGroup_ofNat (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildGroup M X (Int.ofNat n) = hochschildObj M X n :=
  rfl

@[simp]
theorem hochschildGroup_negSucc (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildGroup M X (Int.negSucc n) = 0 :=
  rfl

end Cochains

section Cofaces

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The `i`-th Hochschild coface operator `hochschildObj M X n →+ hochschildObj M X (n + 1)`
as an additive group homomorphism. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCofaceAddHom (M : Mon C) (X : Bimod M M) :
    (n : ℕ) → Fin (n + 2) → (hochschildObj M X n →+ hochschildObj M X (n + 1))
  | 0 =>
      Fin.cases
        (AddMonoidHom.mk' (fun f ↦ (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft) fun f g ↦ by
          let f₀ : 𝟙_ C ⟶ X.X := f; let g₀ : 𝟙_ C ⟶ X.X := g
          change (ρ_ M.X).inv ≫ (M.X ◁ (f₀ + g₀)) ≫ X.actLeft =
            ((ρ_ M.X).inv ≫ (M.X ◁ f₀) ≫ X.actLeft) +
              ((ρ_ M.X).inv ≫ (M.X ◁ g₀) ≫ X.actLeft)
          rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add])
        (fun _ ↦ AddMonoidHom.mk' (fun f ↦ (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight) fun f g ↦ by
          let f₀ : 𝟙_ C ⟶ X.X := f; let g₀ : 𝟙_ C ⟶ X.X := g
          change (λ_ M.X).inv ≫ ((f₀ + g₀) ▷ M.X) ≫ X.actRight =
            ((λ_ M.X).inv ≫ (f₀ ▷ M.X) ≫ X.actRight) +
              ((λ_ M.X).inv ≫ (g₀ ▷ M.X) ≫ X.actRight)
          rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add])
  | k + 1 =>
      Fin.cases
        (AddMonoidHom.mk' (fun f ↦ splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft) fun f g ↦ by
          let f₀ : leftTensorPow M.X (k + 1) ⟶ X.X := f
          let g₀ : leftTensorPow M.X (k + 1) ⟶ X.X := g
          change splitLeftAssoc M.X k ≫ (M.X ◁ (f₀ + g₀)) ≫ X.actLeft =
            (splitLeftAssoc M.X k ≫ (M.X ◁ f₀) ≫ X.actLeft) +
              (splitLeftAssoc M.X k ≫ (M.X ◁ g₀) ≫ X.actLeft)
          rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add])
        (Fin.lastCases
          (AddMonoidHom.mk' (fun f ↦ (f ▷ M.X) ≫ X.actRight) fun f g ↦ by
            let f₀ : leftTensorPow M.X (k + 1) ⟶ X.X := f
            let g₀ : leftTensorPow M.X (k + 1) ⟶ X.X := g
            change ((f₀ + g₀) ▷ M.X) ≫ X.actRight =
              ((f₀ ▷ M.X) ≫ X.actRight) + ((g₀ ▷ M.X) ≫ X.actRight)
            rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp])
          (fun r ↦ AddMonoidHom.mk' (fun f ↦ leftMulFin M.X k r ≫ f) fun f g ↦ by
            let f₀ : leftTensorPow M.X (k + 1) ⟶ X.X := f
            let g₀ : leftTensorPow M.X (k + 1) ⟶ X.X := g
            change leftMulFin M.X k r ≫ (f₀ + g₀) =
              (leftMulFin M.X k r ≫ f₀) + (leftMulFin M.X k r ≫ g₀)
            rw [Preadditive.comp_add]))

/-- The `i`-th Hochschild coface morphism `hochschildObj M X n ⟶ hochschildObj M X (n + 1)` in
`AddCommGrpCat`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCoface (M : Mon C) (X : Bimod M M) (n : ℕ)
    (i : Fin (n + 2)) :
    hochschildObj M X n ⟶ hochschildObj M X (n + 1) :=
  AddCommGrpCat.ofHom (hochschildCofaceAddHom M X n i)

@[simp]
theorem hochschildCoface_zero_zero (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    hochschildCoface M X 0 0 f = (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft :=
  rfl

@[simp]
theorem hochschildCoface_zero_one (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    hochschildCoface M X 0 1 f = (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight :=
  rfl

@[simp]
theorem hochschildCoface_succ_zero (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    hochschildCoface M X (k + 1) 0 f = splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft :=
  rfl

@[simp]
theorem hochschildCoface_succ_inner (M : Mon C) (X : Bimod M M) (k : ℕ) (r : Fin (k + 1))
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    hochschildCoface M X (k + 1) r.castSucc.succ f = leftMulFin M.X k r ≫ f := by
  change (hochschildCofaceAddHom M X (k + 1) r.castSucc.succ) f = _
  simp only [hochschildCofaceAddHom, Fin.cases_succ, Fin.lastCases_castSucc]
  rfl

@[simp]
theorem hochschildCoface_succ_last (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    hochschildCoface M X (k + 1) (Fin.last (k + 2)) f = (f ▷ M.X) ≫ X.actRight := by
  change (hochschildCofaceAddHom M X (k + 1) (Fin.last (k + 1)).succ) f = _
  simp only [hochschildCofaceAddHom, Fin.cases_succ, Fin.lastCases_last]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_zero_zero_zero (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    μ[M.X] ≫ (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft =
      (M.X ◁ ((ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft)) ≫ X.actLeft := by
  have hr : (M.X ◁ (ρ_ M.X).inv) ≫ (α_ M.X M.X (𝟙_ C)).inv = (ρ_ (M.X ⊗ M.X)).inv := by
    monoidal
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← Iso.inv_hom_id_assoc (α_ M.X M.X X.X) ((M.X ◁ X.actLeft) ≫ X.actLeft),
    ← _root_.Bimod.left_assoc, associator_inv_naturality_right_assoc,
    ← Category.assoc (M.X ◁ (ρ_ M.X).inv), hr, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_zero_zero_one (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    (((ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft) ▷ M.X) ≫ X.actRight =
      (M.X ◁ ((λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight)) ≫ X.actLeft := by
  have ht : ((ρ_ M.X).inv ▷ M.X) ≫ (α_ M.X (𝟙_ C) M.X).hom = M.X ◁ (λ_ M.X).inv := by
    monoidal
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [X.middle_assoc, associator_naturality_middle_assoc,
    ← Category.assoc ((ρ_ M.X).inv ▷ M.X), ht]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_zero_one_one (M : Mon C) (X : Bimod M M) (f : 𝟙_ C ⟶ X.X) :
    (((λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight) ▷ M.X) ≫ X.actRight =
      μ[M.X] ≫ (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight := by
  have hl : ((λ_ M.X).inv ▷ M.X) ≫ (α_ (𝟙_ C) M.X M.X).hom = (λ_ (M.X ⊗ M.X)).inv := by
    monoidal
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Iso.hom_inv_id_assoc (α_ X.X M.X M.X) ((X.actRight ▷ M.X) ≫ X.actRight),
    ← _root_.Bimod.right_assoc, associator_naturality_left_assoc,
    ← Category.assoc ((λ_ M.X).inv ▷ M.X), hl, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_succ_zero_zero (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    leftMulFin M.X (k + 1) 0 ≫ splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft =
      splitLeftAssoc M.X (k + 1) ≫
        (M.X ◁ (splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft)) ≫ X.actLeft := by
  rw [leftMulFin_zero_comp_splitLeftAssoc_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  congr 2
  rw [← Category.assoc (μ[M.X] ▷ leftTensorPow M.X (k + 1)), ← whisker_exchange,
    Category.assoc, ← associator_inv_naturality_right_assoc,
    ← Iso.inv_hom_id_assoc (α_ M.X M.X X.X) ((M.X ◁ X.actLeft) ≫ X.actLeft),
    ← _root_.Bimod.left_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_succ_zero_last (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    ((splitLeftAssoc M.X k ≫ (M.X ◁ f) ≫ X.actLeft) ▷ M.X) ≫ X.actRight =
      splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ ((f ▷ M.X) ≫ X.actRight)) ≫ X.actLeft := by
  refine Eq.trans ?_
    (congrArg (fun φ ↦ φ ≫ (M.X ◁ ((f ▷ M.X) ≫ X.actRight)) ≫ X.actLeft)
      (splitLeftAssoc_succ M.X k).symm)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  congr 1
  rw [X.middle_assoc, associator_naturality_middle_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma coface_succ_last_last (M : Mon C) (X : Bimod M M) (k : ℕ)
    (f : leftTensorPow M.X (k + 1) ⟶ X.X) :
    (((f ▷ M.X) ≫ X.actRight) ▷ M.X) ≫ X.actRight =
      leftMulFin M.X (k + 1) (Fin.last (k + 1)) ≫ (f ▷ M.X) ≫ X.actRight := by
  rw [leftMulFin_succ_last]
  change ((f ▷ M.X ≫ X.actRight) ▷ M.X) ≫ X.actRight =
    ((α_ (leftTensorPow M.X (k + 1)) M.X M.X).hom ≫
      (leftTensorPow M.X (k + 1) ◁ μ[M.X])) ≫ (f ▷ M.X) ≫ X.actRight
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Iso.hom_inv_id_assoc (α_ X.X M.X M.X) ((X.actRight ▷ M.X) ≫ X.actRight),
    ← _root_.Bimod.right_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private lemma fin_eq_zero_or_inner_or_last {m : ℕ} (i : Fin (m + 2)) :
    i = 0 ∨ i = Fin.last (m + 1) ∨ ∃ r : Fin m, i = r.castSucc.succ := by
  refine Fin.cases (Or.inl rfl) (fun j ↦ ?_) i
  refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun r ↦ Or.inr (Or.inr ⟨r, rfl⟩)) j

/-- Coface-coface simplicial identity for `hochschildCoface`: for `i ≤ j` in `Fin (n + 2)`,
`δ^i ≫ δ^{j + 1} = δ^j ≫ δ^i`. -/
theorem hochschildCoface_comp_hochschildCoface (M : Mon C) (X : Bimod M M)
    {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    hochschildCoface M X n i ≫ hochschildCoface M X (n + 1) j.succ =
      hochschildCoface M X n j ≫ hochschildCoface M X (n + 1) i.castSucc := by
  cases n with
  | zero =>
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (f : 𝟙_ C ⟶ X.X) ↦ ?_)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    fin_cases i <;> fin_cases j <;> dsimp only
    · change hochschildCoface M X 1 (0 : Fin 1).castSucc.succ (hochschildCoface M X 0 0 f) =
        hochschildCoface M X 1 0 (hochschildCoface M X 0 0 f)
      refine (hochschildCoface_succ_inner M X 0 0 _).trans <|
        (congrArg (leftMulFin M.X 0 0 ≫ ·) (hochschildCoface_zero_zero M X f)).trans ?_
      rw [leftMulFin_zero]
      refine (coface_zero_zero_zero M X f).trans <| Eq.trans ?_
        (hochschildCoface_succ_zero M X 0 _).symm
      refine Eq.trans ?_ (congrArg (fun g ↦ splitLeftAssoc M.X 0 ≫ (M.X ◁ g) ≫ X.actLeft)
        (hochschildCoface_zero_zero M X f).symm)
      rw [splitLeftAssoc_zero]; exact (Category.id_comp _).symm
    · change hochschildCoface M X 1 (Fin.last 2) (hochschildCoface M X 0 0 f) =
        hochschildCoface M X 1 0 (hochschildCoface M X 0 1 f)
      refine (hochschildCoface_succ_last M X 0 _).trans <|
        (congrArg (fun g ↦ (g ▷ M.X) ≫ X.actRight) (hochschildCoface_zero_zero M X f)).trans ?_
      refine (coface_zero_zero_one M X f).trans <| Eq.trans ?_
        (hochschildCoface_succ_zero M X 0 _).symm
      refine Eq.trans ?_ (congrArg (fun g ↦ splitLeftAssoc M.X 0 ≫ (M.X ◁ g) ≫ X.actLeft)
        (hochschildCoface_zero_one M X f).symm)
      rw [splitLeftAssoc_zero]; exact (Category.id_comp _).symm
    · exact absurd hij (by decide)
    · change hochschildCoface M X 1 (Fin.last 2) (hochschildCoface M X 0 1 f) =
        hochschildCoface M X 1 (0 : Fin 1).castSucc.succ (hochschildCoface M X 0 1 f)
      refine (hochschildCoface_succ_last M X 0 _).trans <|
        (congrArg (fun g ↦ (g ▷ M.X) ≫ X.actRight) (hochschildCoface_zero_one M X f)).trans ?_
      refine (coface_zero_one_one M X f).trans <| Eq.trans ?_
        (hochschildCoface_succ_inner M X 0 0 _).symm
      rw [leftMulFin_zero]; exact congrArg (μ[M.X] ≫ ·) (hochschildCoface_zero_one M X f).symm
  | succ k =>
    refine AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun (f : leftTensorPow M.X (k + 1) ⟶ X.X) ↦ ?_)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    rcases fin_eq_zero_or_inner_or_last i with rfl | rfl | ⟨r, rfl⟩ <;>
      rcases fin_eq_zero_or_inner_or_last j with rfl | rfl | ⟨s, rfl⟩
    · refine (hochschildCoface_succ_inner M X (k + 1) 0 _).trans <|
        (congrArg (leftMulFin M.X (k + 1) 0 ≫ ·) (hochschildCoface_succ_zero M X k f)).trans ?_
      refine (coface_succ_zero_zero M X k f).trans <| Eq.trans ?_
        (hochschildCoface_succ_zero M X (k + 1) _).symm
      exact congrArg (fun g ↦ splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ g) ≫ X.actLeft)
        (hochschildCoface_succ_zero M X k f).symm
    · refine (hochschildCoface_succ_last M X (k + 1) _).trans <|
        (congrArg (fun g ↦ (g ▷ M.X) ≫ X.actRight) (hochschildCoface_succ_zero M X k f)).trans ?_
      refine (coface_succ_zero_last M X k f).trans <| Eq.trans ?_
        (hochschildCoface_succ_zero M X (k + 1) _).symm
      exact congrArg (fun g ↦ splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ g) ≫ X.actLeft)
        (hochschildCoface_succ_last M X k f).symm
    · refine (hochschildCoface_succ_inner M X (k + 1) s.succ _).trans <|
        (congrArg (leftMulFin M.X (k + 1) s.succ ≫ ·)
          (hochschildCoface_succ_zero M X k f)).trans ?_
      refine Eq.trans ?_ (hochschildCoface_succ_zero M X (k + 1) _).symm
      rw [leftMulFin_succ_comp_splitLeftAssoc_assoc, ← Category.assoc (M.X ◁ leftMulFin M.X k s),
        ← whiskerLeft_comp]
      exact congrArg (fun g ↦ splitLeftAssoc M.X (k + 1) ≫ (M.X ◁ g) ≫ X.actLeft)
        (hochschildCoface_succ_inner M X k s f).symm
    · exact absurd hij (Fin.not_le.mpr (Fin.pos_iff_ne_zero.mpr (Fin.last_pos.ne')))
    · refine (hochschildCoface_succ_last M X (k + 1) _).trans <|
        (congrArg (fun g ↦ (g ▷ M.X) ≫ X.actRight) (hochschildCoface_succ_last M X k f)).trans ?_
      refine (coface_succ_last_last M X k f).trans <| Eq.trans ?_
        (hochschildCoface_succ_inner M X (k + 1) (Fin.last (k + 1)) _).symm
      exact congrArg (leftMulFin M.X (k + 1) (Fin.last (k + 1)) ≫ ·)
        (hochschildCoface_succ_last M X k f).symm
    · exfalso
      have hs : s.castSucc.succ.val < k + 2 := by
        simpa [Fin.val_succ, Fin.val_castSucc] using s.isLt
      have hl : (Fin.last (k + 2)).val = k + 2 := Fin.val_last _
      have hij' : (Fin.last (k + 2)).val ≤ s.castSucc.succ.val := hij
      omega
    · exact absurd hij (Fin.not_le.mpr (Fin.succ_pos _))
    · refine (hochschildCoface_succ_last M X (k + 1) _).trans <|
        (congrArg (fun g ↦ (g ▷ M.X) ≫ X.actRight)
          (hochschildCoface_succ_inner M X k r f)).trans ?_
      refine Eq.trans ?_ (hochschildCoface_succ_inner M X (k + 1) r.castSucc _).symm
      rw [comp_whiskerRight, Category.assoc, ← leftMulFin_succ_castSucc]
      exact congrArg (leftMulFin M.X (k + 1) r.castSucc ≫ ·)
        (hochschildCoface_succ_last M X k f).symm
    · have hrs : r ≤ s := by
        change (r.castSucc.succ : ℕ) ≤ s.castSucc.succ at hij
        simp only [Fin.val_succ, Fin.val_castSucc] at hij
        exact Nat.le_of_succ_le_succ hij
      refine (hochschildCoface_succ_inner M X (k + 1) s.succ _).trans <|
        (congrArg (leftMulFin M.X (k + 1) s.succ ≫ ·)
          (hochschildCoface_succ_inner M X k r f)).trans ?_
      refine Eq.trans ?_ (hochschildCoface_succ_inner M X (k + 1) r.castSucc _).symm
      rw [← Category.assoc, ← leftMulFin_comp_leftMulFin M.X hrs, Category.assoc]
      exact congrArg (leftMulFin M.X (k + 1) r.castSucc ≫ ·)
        (hochschildCoface_succ_inner M X k s f).symm

end Cofaces

section Differentials

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The degree-`n` Hochschild differential `d^n : hochschildObj M X n ⟶ hochschildObj M X (n + 1)`
defined as the alternating sum `∑ i : Fin (n + 2), (-1)^i • δ^i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildNatDiff (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildObj M X n ⟶ hochschildObj M X (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i

theorem hochschildNatDiff_def (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildNatDiff M X n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i :=
  rfl

theorem hochschildNatDiff_zero (M : Mon C) (X : Bimod M M) :
    hochschildNatDiff M X 0 = hochschildCoface M X 0 0 - hochschildCoface M X 0 1 := by
  rw [hochschildNatDiff_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

@[simp]
theorem hochschildNatDiff_apply (M : Mon C) (X : Bimod M M) (n : ℕ)
    (f : hochschildObj M X n) :
    hochschildNatDiff M X n f =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i f := by
  rw [hochschildNatDiff_def]
  let evalHom : (hochschildObj M X n ⟶ hochschildObj M X (n + 1)) →+
      hochschildObj M X (n + 1) :=
    AddMonoidHom.mk' (fun φ ↦ φ f) fun _ _ ↦ rfl
  change evalHom (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i) = _
  rw [map_sum evalHom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((-1 : ℤ) ^ (i : ℕ) • hochschildCoface M X n i).hom f = _
  rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]

/-- Adjacent Hochschild differentials compose to zero: `d^n ≫ d^{n + 1} = 0`. -/
theorem hochschildNatDiff_comp_hochschildNatDiff (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildNatDiff M X n ≫ hochschildNatDiff M X (n + 1) = 0 := by
  rw [hochschildNatDiff_def, hochschildNatDiff_def, Preadditive.sum_comp]
  simp_rw [Preadditive.comp_sum]
  rw [← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij ↦
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  refine Finset.sum_bij φ ?_ ?_ ?_ ?_
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castLT]
      at hij ⊢; omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext (by simpa [φ] using congrArg Fin.val h.2),
      Fin.ext (by simpa [φ] using congrArg Fin.val h.1)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred (fun h0 ↦ by simp [h0] at hij'), i'.castSucc), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]; omega
    · ext <;> simp [φ]
  · rintro ⟨i, j⟩ hij
    dsimp only [φ]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, _root_.mul_one]; ring
    · have hij' : Fin.castLT j (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt i)) ≤
          i := (Finset.mem_filter.mp hij).right
      have hcast : (Fin.castLT j (lt_of_le_of_lt (Finset.mem_filter.mp hij).right
          (Fin.is_lt i))).castSucc = j := by ext; simp
      nth_rw 1 [← hcast]
      exact (hochschildCoface_comp_hochschildCoface M X hij').symm

/-- The `ℕ`-indexed Hochschild cochain complex of `M` with coefficients in `X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildNatCochainComplex (M : Mon C) (X : Bimod M M) :
    CochainComplex AddCommGrpCat.{v} ℕ :=
  CochainComplex.of (hochschildObj M X) (hochschildNatDiff M X)
    (hochschildNatDiff_comp_hochschildNatDiff M X)

@[simp]
theorem hochschildNatCochainComplex_X (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildNatCochainComplex M X).X n = hochschildObj M X n := rfl

@[simp]
theorem hochschildNatCochainComplex_d (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildNatCochainComplex M X).d n (n + 1) = hochschildNatDiff M X n :=
  CochainComplex.of_d _ _ n

/-- The `ℤ`-indexed Hochschild cochain complex `(C^•(M; X), d^•)` (Definition 2.5), with
`hochschildGroup M X` as objects and differentials `hochschildNatDiff M X n` in degrees
`n ≥ 0` (`0` in negative degrees). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCochainComplex (M : Mon C) (X : Bimod M M) :
    CochainComplex AddCommGrpCat.{v} ℤ where
  X := hochschildGroup M X
  d
    | Int.ofNat n, Int.ofNat m =>
        if h : m = n + 1 then
          eqToHom (hochschildGroup_ofNat M X n) ≫
            hochschildNatDiff M X n ≫
              eqToHom (by rw [hochschildGroup_ofNat, h])
        else 0
    | _, _ => 0
  shape i j hij := by
    cases i with
    | negSucc n => rfl
    | ofNat n =>
      cases j with
      | negSucc m => rfl
      | ofNat m =>
        have hne : m ≠ n + 1 := fun h ↦ hij (by
          change (Int.ofNat n) + 1 = Int.ofNat m
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)
        exact dite_eq_right hne
  d_comp_d' i j k hij hjk := by
    cases i with
    | negSucc n => exact Limits.zero_comp
    | ofNat a =>
      cases j with
      | negSucc n => exact Limits.comp_zero
      | ofNat b =>
        cases k with
        | negSucc n => exact Limits.comp_zero
        | ofNat c =>
          have hb : b = a + 1 := by
            change (Int.ofNat a) + 1 = Int.ofNat b at hij
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hij; omega
          have hc : c = b + 1 := by
            change (Int.ofNat b) + 1 = Int.ofNat c at hjk
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hjk; omega
          subst hb hc; dsimp only
          rw [dite_eq_left rfl, dite_eq_left rfl]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (hochschildNatDiff M X a),
            hochschildNatDiff_comp_hochschildNatDiff, Limits.zero_comp, Limits.comp_zero]

@[simp]
theorem hochschildCochainComplex_X_natCast (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).X (n : ℤ) = hochschildObj M X n := rfl

@[simp]
theorem hochschildCochainComplex_X_ofNat (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).X (Int.ofNat n) = hochschildObj M X n := rfl

@[simp]
theorem hochschildCochainComplex_X_negSucc (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).X (Int.negSucc n) = 0 := rfl

theorem hochschildCochainComplex_d_ofNat_eq (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).d (Int.ofNat n) (Int.ofNat (n + 1)) =
      eqToHom (hochschildCochainComplex_X_ofNat M X n) ≫
        hochschildNatDiff M X n ≫
          eqToHom (hochschildCochainComplex_X_ofNat M X (n + 1)).symm := by
  dsimp only [hochschildCochainComplex]; rw [dite_eq_left rfl]

theorem hochschildCochainComplex_d_ofNat (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).d (Int.ofNat n) (Int.ofNat (n + 1)) =
      hochschildNatDiff M X n := by
  rw [hochschildCochainComplex_d_ofNat_eq]
  change (𝟙 (hochschildObj M X n)) ≫ hochschildNatDiff M X n ≫
      (𝟙 (hochschildObj M X (n + 1))) = _
  rw [Category.id_comp, Category.comp_id]

@[simp]
theorem hochschildCochainComplex_d_natCast (M : Mon C) (X : Bimod M M) (n : ℕ) :
    (hochschildCochainComplex M X).d (n : ℤ) ((n : ℤ) + 1) = hochschildNatDiff M X n :=
  hochschildCochainComplex_d_ofNat M X n

@[simp]
theorem hochschildCochainComplex_d_neg (M : Mon C) (X : Bimod M M) {i j : ℤ} (hi : i < 0) :
    (hochschildCochainComplex M X).d i j = 0 := by
  cases i with
  | ofNat n => rw [Int.ofNat_eq_natCast] at hi; omega
  | negSucc n => rfl

/-- Canonical isomorphism between `hochschildCochainComplex M X` and the zero-extension of
`hochschildNatCochainComplex M X` along `ComplexShape.embeddingUpNat`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCochainComplexIsoExtend (M : Mon C) (X : Bimod M M) :
    hochschildCochainComplex M X ≅
      (hochschildNatCochainComplex M X).extend ComplexShape.embeddingUpNat := by
  have hX (m : ℕ) : (hochschildCochainComplex M X).X (Int.ofNat m) =
      (hochschildNatCochainComplex M X).X m :=
    (hochschildCochainComplex_X_ofNat M X m).trans (hochschildNatCochainComplex_X M X m).symm
  let f : (i : ℤ) → (hochschildCochainComplex M X).X i ≅
      ((hochschildNatCochainComplex M X).extend ComplexShape.embeddingUpNat).X i
    | Int.ofNat n => eqToIso (hX n) ≪≫ ((hochschildNatCochainComplex M X).extendXIso
        ComplexShape.embeddingUpNat (Int.ofNat_eq_natCast n).symm).symm
    | Int.negSucc n => (isZero_zero AddCommGrpCat.{v}).iso
        ((hochschildNatCochainComplex M X).isZero_extend_X ComplexShape.embeddingUpNat
          (Int.negSucc n) (fun m hm ↦ by have hm' : (m : ℤ) = Int.negSucc n := hm; omega))
  have hf (n : ℕ) : (f (Int.ofNat n)).hom = eqToHom (hX n) ≫
      ((hochschildNatCochainComplex M X).extendXIso
        ComplexShape.embeddingUpNat (Int.ofNat_eq_natCast n).symm).inv := rfl
  refine HomologicalComplex.Hom.isoOfComponents f (fun i j hij ↦ ?_)
  cases i with
  | negSucc n =>
    exact ((isZero_zero AddCommGrpCat.{v}).of_iso
      (eqToIso (hochschildCochainComplex_X_negSucc M X n))).eq_of_src _ _
  | ofNat n =>
    have hj : j = Int.ofNat (n + 1) := by
      change (Int.ofNat n) + 1 = j at hij
      rw [Int.ofNat_eq_natCast] at hij; rw [Int.ofNat_eq_natCast, Nat.cast_succ]; exact hij.symm
    subst hj
    have hdK : (hochschildCochainComplex M X).d (Int.ofNat n) (Int.ofNat (n + 1)) =
        eqToHom (hX n) ≫ (hochschildNatCochainComplex M X).d n (n + 1) ≫
          eqToHom (hX (n + 1)).symm := by
      rw [hochschildCochainComplex_d_ofNat_eq]
      exact congrArg (fun φ ↦ eqToHom (hX n) ≫ φ ≫ eqToHom (hX (n + 1)).symm)
        (hochschildNatCochainComplex_d M X n).symm
    have hExt := (hochschildNatCochainComplex M X).extend_d_eq ComplexShape.embeddingUpNat
      (i := n) (j := n + 1) (Int.ofNat_eq_natCast n).symm (Int.ofNat_eq_natCast (n + 1)).symm
    rw [hf n, hf (n + 1), hdK, hExt]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

end Differentials

section Cohomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The `i`-th Hochschild cohomology group `HH^i(M; X)` (Definition 2.6), defined as the
degree-`i` homology of `hochschildCochainComplex M X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCohomology (M : Mon C) (X : Bimod M M) (i : ℤ) :
    AddCommGrpCat.{v} :=
  (hochschildCochainComplex M X).homology i

theorem hochschildCohomology_def (M : Mon C) (X : Bimod M M) (i : ℤ) :
    hochschildCohomology M X i = (hochschildCochainComplex M X).homology i :=
  rfl

/-- Hochschild cohomology vanishes in strictly negative degrees (`i < 0`). -/
theorem isZero_hochschildCohomology_of_neg (M : Mon C) (X : Bimod M M) {i : ℤ} (hi : i < 0) :
    IsZero (hochschildCohomology M X i) := by
  have hX : IsZero ((hochschildCochainComplex M X).X i) := by
    cases i with
    | ofNat n => rw [Int.ofNat_eq_natCast] at hi; omega
    | negSucc n =>
      exact (isZero_zero AddCommGrpCat.{v}).of_iso
        (eqToIso (hochschildCochainComplex_X_negSucc M X n))
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology

/-- Explicit identification of `hochschildCohomology M X i` with the quotient
`ker(d^i) ⧸ im(d^{i - 1})` via `ShortComplex.abHomologyIso`. -/
@[nolint defsWithUnderscore]
noncomputable def hochschildCohomologyIsoQuotient (M : Mon C) (X : Bimod M M) (i : ℤ) :
    hochschildCohomology M X i ≅
      AddCommGrpCat.of
        ((AddMonoidHom.ker ((hochschildCochainComplex M X).d i (i + 1)).hom) ⧸
          (ShortComplex.abToCycles
            ((hochschildCochainComplex M X).sc' (i - 1) i (i + 1))).range) :=
  (ShortComplex.homologyMapIso
      ((hochschildCochainComplex M X).isoSc' (i - 1) i (i + 1)
        (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i))).trans
    (ShortComplex.abHomologyIso _)

/-- An element `⟨f, hf⟩` of `ker(d^i)` lies in the coboundary subgroup
`(ShortComplex.abToCycles ((hochschildCochainComplex M X).sc' (i - 1) i (i + 1))).range`
if and only if `f = d^{i - 1} g` for some `(i - 1)`-cochain `g`. -/
theorem mem_range_abToCycles_hochschild_iff (M : Mon C) (X : Bimod M M) (i : ℤ)
    (f : AddMonoidHom.ker ((hochschildCochainComplex M X).d i (i + 1)).hom) :
    f ∈ (ShortComplex.abToCycles
        ((hochschildCochainComplex M X).sc' (i - 1) i (i + 1))).range ↔
      ∃ g : (hochschildCochainComplex M X).X (i - 1),
        (hochschildCochainComplex M X).d (i - 1) i g = f := by
  simp only [AddMonoidHom.mem_range, Subtype.ext_iff]
  rfl

/-- The quasi-centre `Z(X) := HH^0(M; X)` of a bimodule object `X` over `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quasiCentre (M : Mon C) (X : Bimod M M) : AddCommGrpCat.{v} :=
  hochschildCohomology M X 0

theorem quasiCentre_def (M : Mon C) (X : Bimod M M) :
    quasiCentre M X = hochschildCohomology M X 0 :=
  rfl

/-- Canonical isomorphism identifying `quasiCentre M X` with the kernel of the degree-`0`
Hochschild differential `hochschildNatDiff M X 0`. -/
@[nolint defsWithUnderscore]
noncomputable def quasiCentreIsoKer (M : Mon C) (X : Bimod M M) :
    quasiCentre M X ≅
      AddCommGrpCat.of (AddMonoidHom.ker (hochschildNatDiff M X 0).hom) := by
  let S₀ : ShortComplex AddCommGrpCat.{v} :=
    ShortComplex.mk (0 : (0 : AddCommGrpCat.{v}) ⟶ hochschildObj M X 0)
      (hochschildNatDiff M X 0) zero_comp
  have e0 : (hochschildCochainComplex M X).sc 0 ≅ S₀ :=
    ((hochschildCochainComplex M X).isoSc' (-1) 0 1 (by simp) (by simp)).trans
      (ShortComplex.isoMk
        (eqToIso (by exact hochschildCochainComplex_X_negSucc M X 0))
        (eqToIso (by exact hochschildCochainComplex_X_natCast M X 0))
        (eqToIso (by exact hochschildCochainComplex_X_natCast M X 1))
        (by
          dsimp [S₀]
          rw [hochschildCochainComplex_d_neg M X (by omega), Limits.comp_zero, Limits.zero_comp])
        (by
          dsimp [S₀]
          change eqToHom _ ≫ hochschildNatDiff M X 0 =
            (hochschildCochainComplex M X).d (Int.ofNat 0) (Int.ofNat 1) ≫ eqToHom _
          rw [hochschildCochainComplex_d_ofNat_eq M X 0, Category.assoc, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id]))
  have hbot : (ShortComplex.abToCycles S₀).range = ⊥ := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot, Subtype.ext_iff,
      ShortComplex.abToCycles_apply_coe, ZeroMemClass.coe_zero]
    exact ⟨fun ⟨g, hg⟩ ↦ hg.symm.trans rfl, fun hx ↦ ⟨0, hx.symm⟩⟩
  let e1 := QuotientAddGroup.quotientAddEquivOfEq hbot
  let e2 := QuotientAddGroup.quotientBot (G := AddMonoidHom.ker S₀.g.hom)
  exact ((ShortComplex.homologyMapIso e0).trans (ShortComplex.abHomologyIso S₀)).trans
    (e1.trans e2).toAddCommGrpIso

/-- Characterization of `0`-cocycles: `f : hochschildObj M X 0` lies in `ker(d^0)` if and only if
`(ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft = (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight`. -/
theorem mem_ker_hochschildNatDiff_zero_iff (M : Mon C) (X : Bimod M M)
    (f : hochschildObj M X 0) :
    f ∈ AddMonoidHom.ker (hochschildNatDiff M X 0).hom ↔
      (ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft =
        (λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight := by
  have hsub : hochschildNatDiff M X 0 f =
      hochschildCoface M X 0 0 f - hochschildCoface M X 0 1 f := by
    rw [hochschildNatDiff_zero]; rfl
  have hlhs := hochschildCoface_zero_zero M X f
  have hrhs := hochschildCoface_zero_one M X f
  rw [AddMonoidHom.mem_ker]
  change hochschildNatDiff M X 0 f = 0 ↔ _
  rw [hsub, sub_eq_zero]
  exact ⟨fun h ↦ hlhs.symm.trans (h.trans hrhs), fun h ↦ hlhs.trans (h.trans hrhs.symm)⟩

end Cohomology

section ObjMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Postcomposition map `hochschildObj M X n ⟶ hochschildObj M Y n` induced by a bimodule
morphism `φ : X ⟶ Y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildObjMap (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ) :
    hochschildObj M X n ⟶ hochschildObj M Y n :=
  AddCommGrpCat.ofHom (Preadditive.rightComp (leftTensorPow M.X n) φ.hom)

@[simp]
theorem hochschildObjMap_apply (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ)
    (f : hochschildObj M X n) : hochschildObjMap M φ n f = f ≫ φ.hom := rfl

@[simp]
theorem hochschildObjMap_id (M : Mon C) (X : Bimod M M) (n : ℕ) :
    hochschildObjMap M (𝟙 X) n = 𝟙 (hochschildObj M X n) := by
  ext f; let f₀ : leftTensorPow M.X n ⟶ X.X := f
  change f₀ ≫ (𝟙 X : X ⟶ X).hom = f₀; simp

@[simp]
theorem hochschildObjMap_comp (M : Mon C) {X Y Z : Bimod M M} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (n : ℕ) :
    hochschildObjMap M (φ ≫ ψ) n = hochschildObjMap M φ n ≫ hochschildObjMap M ψ n := by
  ext f; let f₀ : leftTensorPow M.X n ⟶ X.X := f
  change f₀ ≫ (φ ≫ ψ).hom = (f₀ ≫ φ.hom) ≫ ψ.hom; simp

end ObjMap

section Functoriality

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Bimodule morphisms commute with all Hochschild coface operators. -/
theorem hochschildObjMap_comp_hochschildCoface (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y)
    (n : ℕ) (i : Fin (n + 2)) :
    hochschildObjMap M φ n ≫ hochschildCoface M Y n i =
      hochschildCoface M X n i ≫ hochschildObjMap M φ (n + 1) := by
  cases n with
  | zero =>
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (f : 𝟙_ C ⟶ X.X) ↦ ?_)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    fin_cases i <;> dsimp only
    · have h : (ρ_ M.X).inv ≫ (M.X ◁ (f ≫ φ.hom)) ≫ Y.actLeft =
          ((ρ_ M.X).inv ≫ (M.X ◁ f) ≫ X.actLeft) ≫ φ.hom := by
        rw [whiskerLeft_comp]; simp only [Category.assoc, _root_.Bimod.Hom.left_act_hom]
      exact (hochschildCoface_zero_zero M Y (f ≫ φ.hom)).trans <|
        h.trans (congrArg (· ≫ φ.hom) (hochschildCoface_zero_zero M X f).symm)
    · have h : (λ_ M.X).inv ≫ ((f ≫ φ.hom) ▷ M.X) ≫ Y.actRight =
          ((λ_ M.X).inv ≫ (f ▷ M.X) ≫ X.actRight) ≫ φ.hom := by
        rw [comp_whiskerRight]; simp only [Category.assoc, _root_.Bimod.Hom.right_act_hom]
      exact (hochschildCoface_zero_one M Y (f ≫ φ.hom)).trans <|
        h.trans (congrArg (· ≫ φ.hom) (hochschildCoface_zero_one M X f).symm)
  | succ k =>
    refine AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun (f : leftTensorPow M.X (k + 1) ⟶ X.X) ↦ ?_)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    rcases fin_eq_zero_or_inner_or_last i with rfl | rfl | ⟨r, rfl⟩
    · change hochschildCoface M Y (k + 1) 0 (f ≫ φ.hom) =
        hochschildCoface M X (k + 1) 0 f ≫ φ.hom
      rw [hochschildCoface_succ_zero, hochschildCoface_succ_zero, whiskerLeft_comp]
      simp only [Category.assoc, _root_.Bimod.Hom.left_act_hom]; rfl
    · have h : ((f ≫ φ.hom) ▷ M.X) ≫ Y.actRight = ((f ▷ M.X) ≫ X.actRight) ≫ φ.hom := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc, _root_.Bimod.Hom.right_act_hom]
      exact (hochschildCoface_succ_last M Y k (f ≫ φ.hom)).trans <|
        h.trans (congrArg (· ≫ φ.hom) (hochschildCoface_succ_last M X k f).symm)
    · change hochschildCoface M Y (k + 1) r.castSucc.succ (f ≫ φ.hom) =
        hochschildCoface M X (k + 1) r.castSucc.succ f ≫ φ.hom
      rw [hochschildCoface_succ_inner, hochschildCoface_succ_inner, Category.assoc]

/-- Bimodule morphisms commute with the degree-`n` Hochschild differential. -/
theorem hochschildObjMap_comp_hochschildNatDiff (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y)
    (n : ℕ) :
    hochschildObjMap M φ n ≫ hochschildNatDiff M Y n =
      hochschildNatDiff M X n ≫ hochschildObjMap M φ (n + 1) := by
  simp only [hochschildNatDiff_def, Preadditive.comp_sum, Preadditive.sum_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, hochschildObjMap_comp_hochschildCoface]

/-- Morphism of `ℕ`-indexed Hochschild cochain complexes induced by `φ : X ⟶ Y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildNatCochainComplexMap (M : Mon C) {X Y : Bimod M M}
    (φ : X ⟶ Y) :
    hochschildNatCochainComplex M X ⟶ hochschildNatCochainComplex M Y :=
  CochainComplex.ofHom (hochschildObjMap M φ) fun n ↦ by
    change hochschildObjMap M φ n ≫ (hochschildNatCochainComplex M Y).d n (n + 1) =
      (hochschildNatCochainComplex M X).d n (n + 1) ≫ hochschildObjMap M φ (n + 1)
    rw [hochschildNatCochainComplex_d, hochschildNatCochainComplex_d]
    exact hochschildObjMap_comp_hochschildNatDiff M φ n

@[simp]
theorem hochschildNatCochainComplexMap_f (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ) :
    (hochschildNatCochainComplexMap M φ).f n = hochschildObjMap M φ n := rfl

/-- Morphism of `ℤ`-indexed Hochschild cochain complexes induced by `φ : X ⟶ Y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCochainComplexMap (M : Mon C) {X Y : Bimod M M}
    (φ : X ⟶ Y) :
    hochschildCochainComplex M X ⟶ hochschildCochainComplex M Y where
  f
    | Int.ofNat n => eqToHom (hochschildCochainComplex_X_ofNat M X n) ≫
        hochschildObjMap M φ n ≫ eqToHom (hochschildCochainComplex_X_ofNat M Y n).symm
    | Int.negSucc _ => 0
  comm' i j hij := by
    cases i with
    | negSucc n =>
      exact ((isZero_zero AddCommGrpCat.{v}).of_iso
        (eqToIso (hochschildCochainComplex_X_negSucc M X n))).eq_of_src _ _
    | ofNat n =>
      have hj : j = Int.ofNat (n + 1) := by
        change (Int.ofNat n) + 1 = j at hij
        rw [Int.ofNat_eq_natCast] at hij; rw [Int.ofNat_eq_natCast, Nat.cast_succ]; exact hij.symm
      subst hj; dsimp only
      rw [hochschildCochainComplex_d_ofNat_eq, hochschildCochainComplex_d_ofNat_eq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (hochschildObjMap M φ n), hochschildObjMap_comp_hochschildNatDiff,
        Category.assoc]

@[simp]
theorem hochschildCochainComplexMap_f_natCast (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y)
    (n : ℕ) :
    (hochschildCochainComplexMap M φ).f (n : ℤ) = hochschildObjMap M φ n := rfl

@[simp]
theorem hochschildCochainComplexMap_f_ofNat (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) (n : ℕ) :
    (hochschildCochainComplexMap M φ).f (Int.ofNat n) = hochschildObjMap M φ n := rfl

@[simp]
theorem hochschildCochainComplexMap_f_neg (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y)
    {i : ℤ} (hi : i < 0) :
    (hochschildCochainComplexMap M φ).f i = 0 := by
  cases i with
  | ofNat n => rw [Int.ofNat_eq_natCast] at hi; omega
  | negSucc n => rfl

@[simp]
theorem hochschildCochainComplexMap_id (M : Mon C) (X : Bimod M M) :
    hochschildCochainComplexMap M (𝟙 X) = 𝟙 (hochschildCochainComplex M X) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  cases i with
  | ofNat n => simp
  | negSucc n => exact (isZero_zero AddCommGrpCat.{v}).eq_of_src _ _

@[simp]
theorem hochschildCochainComplexMap_comp (M : Mon C) {X Y Z : Bimod M M}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    hochschildCochainComplexMap M (φ ≫ ψ) =
      hochschildCochainComplexMap M φ ≫ hochschildCochainComplexMap M ψ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  cases i with
  | ofNat n => simp
  | negSucc n => exact (isZero_zero AddCommGrpCat.{v}).eq_of_src _ _

theorem hochschildCochainComplexMap_homOfIsModHom (M : Mon C) {X Y : Bimod M M}
    (f : X.X ⟶ Y.X) (hfL : X.actLeft ≫ f = M.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) (n : ℕ)
    (g : hochschildObj M X n) :
    (hochschildCochainComplexMap M (homOfIsModHom f hfL hfR)).f (n : ℤ) g = g ≫ f := rfl

/-- Functoriality of the Hochschild cochain complex in the `M`-bimodule coefficient object. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCochainComplexFunctor (M : Mon C) :
    Bimod M M ⥤ CochainComplex AddCommGrpCat.{v} ℤ where
  obj X := hochschildCochainComplex M X
  map φ := hochschildCochainComplexMap M φ

@[simp]
theorem hochschildCochainComplexFunctor_obj (M : Mon C) (X : Bimod M M) :
    (hochschildCochainComplexFunctor M).obj X = hochschildCochainComplex M X := rfl

@[simp]
theorem hochschildCochainComplexFunctor_map (M : Mon C) {X Y : Bimod M M} (φ : X ⟶ Y) :
    (hochschildCochainComplexFunctor M).map φ = hochschildCochainComplexMap M φ := rfl

/-- Functoriality of the `i`-th Hochschild cohomology group `HH^i(M; -)` in the `M`-bimodule
coefficient object. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hochschildCohomologyFunctor (M : Mon C) (i : ℤ) :
    Bimod M M ⥤ AddCommGrpCat.{v} :=
  hochschildCochainComplexFunctor M ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) i

@[simp]
theorem hochschildCohomologyFunctor_obj (M : Mon C) (i : ℤ) (X : Bimod M M) :
    (hochschildCohomologyFunctor M i).obj X = hochschildCohomology M X i := rfl

@[simp]
theorem hochschildCohomologyFunctor_map (M : Mon C) (i : ℤ) {X Y : Bimod M M} (φ : X ⟶ Y) :
    (hochschildCohomologyFunctor M i).map φ =
      HomologicalComplex.homologyMap (hochschildCochainComplexMap M φ) i := rfl

end Functoriality

section Witness

private noncomputable def unitArrowMat2Z (a : Mat2Z) :
    𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X :=
  ModuleCat.ofHom (X := (ℤ : Type)) (Y := Mat2Z)
    { toFun := fun n ↦ n • a
      map_add' := fun x y ↦ add_zsmul a x y
      map_smul' := fun r x ↦ mul_smul r x a }

private lemma witness_actLeft_apply (a : Mat2Z) (x : matrixTwoIntMon.X) :
    ((ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ unitArrowMat2Z a) ≫
        μ[matrixTwoIntMon.X]) x = (let x' : Mat2Z := x; x' * a) := by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  have ha : unitArrowMat2Z a (1 : ℤ) = a := one_zsmul a
  rw [ha]; rfl

private lemma witness_actRight_apply (a : Mat2Z) (x : matrixTwoIntMon.X) :
    ((λ_ matrixTwoIntMon.X).inv ≫ (unitArrowMat2Z a ▷ matrixTwoIntMon.X) ≫
        μ[matrixTwoIntMon.X]) x = (let x' : Mat2Z := x; a * x') := by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  have ha : unitArrowMat2Z a (1 : ℤ) = a := one_zsmul a
  rw [ha]; rfl

/-- Non-degenerate instantiation on `matrixTwoIntMon` in `ModuleCat ℤ`:
- `hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 ≠ 0`, witnessed by
  a non-central matrix element.
- `quasiCentre matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon)` is nontrivial, witnessed by
  the multiplicative unit of `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem matrixTwoInt_hochschild_witness :
    let B := _root_.Bimod.regular matrixTwoIntMon
    hochschildNatDiff matrixTwoIntMon B 0 ≠ 0 ∧
      Nontrivial (quasiCentre matrixTwoIntMon B) := by
  intro B
  let e12 : Mat2Z := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0
  let e21 : Mat2Z := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0
  have hne : hochschildNatDiff matrixTwoIntMon B 0 ≠ 0 := by
    intro h
    let ua12 : hochschildObj matrixTwoIntMon B 0 := unitArrowMat2Z e12
    have hf : ua12 ∈ AddMonoidHom.ker (hochschildNatDiff matrixTwoIntMon B 0).hom := by
      rw [AddMonoidHom.mem_ker]
      change hochschildNatDiff matrixTwoIntMon B 0 ua12 = 0
      rw [h]; rfl
    rw [mem_ker_hochschildNatDiff_zero_iff] at hf
    let e21m : matrixTwoIntMon.X := e21
    have heq0 := congrArg (fun φ : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X ↦ (φ e21m : Mat2Z) 0 0)
      hf
    change ((ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ unitArrowMat2Z e12) ≫
        μ[matrixTwoIntMon.X]) e21m 0 0 =
      ((λ_ matrixTwoIntMon.X).inv ≫ (unitArrowMat2Z e12 ▷ matrixTwoIntMon.X) ≫
        μ[matrixTwoIntMon.X]) e21m 0 0 at heq0
    rw [witness_actLeft_apply, witness_actRight_apply] at heq0
    simp [e12, e21, e21m, Matrix.mul_apply] at heq0
  let ua1 : hochschildObj matrixTwoIntMon B 0 := unitArrowMat2Z (1 : Mat2Z)
  have hcent : ua1 ∈ AddMonoidHom.ker (hochschildNatDiff matrixTwoIntMon B 0).hom := by
    rw [mem_ker_hochschildNatDiff_zero_iff]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : matrixTwoIntMon.X) ↦ ?_)
    change ((ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ unitArrowMat2Z 1) ≫
        μ[matrixTwoIntMon.X]) x =
      ((λ_ matrixTwoIntMon.X).inv ≫ (unitArrowMat2Z 1 ▷ matrixTwoIntMon.X) ≫
        μ[matrixTwoIntMon.X]) x
    rw [witness_actLeft_apply, witness_actRight_apply]
    exact (_root_.mul_one (show Mat2Z from x)).trans (_root_.one_mul (show Mat2Z from x)).symm
  have h1ne0 : (⟨ua1, hcent⟩ :
      AddMonoidHom.ker (hochschildNatDiff matrixTwoIntMon B 0).hom) ≠ 0 := by
    intro h0
    have hev := congrArg (fun k : AddMonoidHom.ker (hochschildNatDiff matrixTwoIntMon B 0).hom ↦
      (show 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X from k.1) (1 : ℤ) 0 0) h0
    have h1 : (unitArrowMat2Z (1 : Mat2Z) (1 : ℤ) : Mat2Z) 0 0 = 1 := by
      change ((1 : ℤ) • (1 : Mat2Z)) 0 0 = 1; simp
    have h0' : ((0 : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X) (1 : ℤ) : Mat2Z) 0 0 = 0 := by
      change (0 : Mat2Z) 0 0 = 0; simp
    change (unitArrowMat2Z (1 : Mat2Z) (1 : ℤ) : Mat2Z) 0 0 =
      ((0 : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X) (1 : ℤ) : Mat2Z) 0 0 at hev
    rw [h1, h0'] at hev; omega
  refine ⟨hne, ?_⟩
  let q := (quasiCentreIsoKer matrixTwoIntMon B).inv ⟨ua1, hcent⟩
  refine ⟨⟨q, 0, fun hq ↦ h1ne0 ?_⟩⟩
  have hq' := congrArg (quasiCentreIsoKer matrixTwoIntMon B).hom hq
  rw [map_zero] at hq'
  change ((quasiCentreIsoKer matrixTwoIntMon B).inv ≫
      (quasiCentreIsoKer matrixTwoIntMon B).hom) ⟨ua1, hcent⟩ = 0 at hq'
  rwa [Iso.inv_hom_id, ConcreteCategory.id_apply] at hq'

end Witness
end Papers.arxiv_2201_09401

