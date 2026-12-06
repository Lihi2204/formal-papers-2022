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

public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Papers.arxiv_2201_09401.HochschildCochainComplex
public import Papers.arxiv_2201_09401.HochschildCosimplicial

/-!
# Intended-Domain Benchmarks and Discrepancy Counterexamples

Non-degenerate intended-domain benchmarks in `ModuleCat ℤ` and genuine-carrier counterexamples
for `hochschild_bims_jul_rev_submission.tex` (`arXiv:2201.09401v1`).

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

- **Part A (Benchmarks in `ModuleCat ℤ`)**: `Papers.arxiv_2201_09401.cochainToHom`, `simpToHom`,
  `intOfMod`, `intOfAddGrp`, `matE11`, `matE12`, `matE21`, `mat2ZUnitHom`,
  `matrixTwoIntQuasiCentreIsoInt`, `matrixTwoInt_quasiCentre_iso_int`,
  `matrixTwoInt_deg1_coboundary_witness`.
- **Part B (Discrepancy counterexamples)**: `biproductAddCommGrp_not_monoidalPreadditive`,
  `biproductIntMon`, `biprodPair`, `biproductAddCommGrp_literal_d1_zero_ne_zero`,
  `literalDefHochD1`, `literalDefHochD1_comp_d0_ne_zero`, `prodIntMon`, `prodIntSwitchBimod`,
  `swappedDeg0Coface0`, `swappedDeg0Coface1`,
  `prodIntBimod_swapped_deg0_coface_fails_cosimplicial`, `prodIntDiagCochain2`,
  `prodInt_cosimplicial_third_identity_swapped_ne`,
  `prodIntSwitchBimod_cosimplicial_third_identity_swapped_ne`,
  `matrixTwoInt_cosimplicial_third_identity_swapped_ne`.

## Source correspondence & discrepancies

`hochschild_bims_jul_rev_submission.tex`: Section 2
(`lines 1210–1214`, Definition 2.5, Definition 2.6) and Section 3 (Proposition 3.4,
`line 1542`; Definition 3.6, `lines 1561–1581`). Discrepancies witnessed on genuine carriers:
1. Section 2 (`lines 1210–1214`): `Preadditive` + `MonoidalCategory` do not imply
   `MonoidalPreadditive` (`AddCommGrpCat` under cartesian product fails coface additivity and
   `d^1(d^0(0)) = 0`).
2. Definition 2.5 (`lines 1389–1402`): `0 ≤ i ≤ k` omits `μ` at `k = 1`, breaking
   `d^1 ∘ d^0 = 0` on `Matrix (Fin 2) (Fin 2) ℤ`.
3. Definition 3.6 (`lines 1564–1565`): swapping `δ^0` and `δ^1` at `k = 0`
   breaks `δ^1 δ^0 = δ^0 δ^0`, `δ^2 δ^0 = δ^0 δ^1`, and `σ^0 δ^2 = δ^1 σ^0`.
4. Proposition 3.4 (`line 1542`): printing `σ^j δ^i = σ^{i-1} δ^j` instead of
   `σ^j δ^i = δ^{i-1} σ^j` (`i > j + 1`) fails on `ℤ × ℤ` (degree `2`), `prodIntSwitchBimod`, and
   `Matrix (Fin 2) (Fin 2) ℤ` (degree `1`), matching `Simplex.delta_two_comp_sigma_zero_ne`.
-/

public section

universe v u

namespace Papers.arxiv_2201_09401

open CategoryTheory CategoryTheory.MonoidalCategory MonObj
open Papers.arxiv_2201_09401.Simplex
open scoped Simplicial

/-- View an element of `hochschildObj M X n` as a morphism `leftTensorPow M.X n ⟶ X.X`. -/
@[nolint defsWithUnderscore]
abbrev cochainToHom {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    {M : Mon C} {X : Bimod M M} {n : ℕ} (f : hochschildObj M X n) : leftTensorPow M.X n ⟶ X.X :=
  f

/-- View `hochschildCosimplicialTerm M X n` as a morphism `leftTensorPow M.X n ⟶ X.X`. -/
@[nolint defsWithUnderscore]
abbrev simpToHom {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    {M : Mon C} {X : Bimod M M} {n : ℕ} (f : hochschildCosimplicialTerm M X n) :
    leftTensorPow M.X n ⟶ X.X := f

/-- View an element of `ModuleCat.of ℤ ℤ` as an integer `ℤ`. -/
@[nolint defsWithUnderscore]
abbrev intOfMod (x : ModuleCat.of ℤ ℤ) : ℤ := x

/-- View an element of `AddCommGrpCat.of ℤ` as an integer `ℤ`. -/
@[nolint defsWithUnderscore]
abbrev intOfAddGrp (x : AddCommGrpCat.of ℤ) : ℤ := x

private lemma cosimp_comp_apply {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {M : Mon C} {X : Bimod M M} {a b c : ℕ}
    (f : (hochschildCosimplicialObject M X) ^⦋a⦌ ⟶ (hochschildCosimplicialObject M X) ^⦋b⦌)
    (g : (hochschildCosimplicialObject M X) ^⦋b⦌ ⟶ (hochschildCosimplicialObject M X) ^⦋c⦌)
    (x : hochschildCosimplicialTerm M X a) : (f ≫ g) x = g (f x) := rfl

private lemma cosimp_delta_apply {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {M : Mon C} {X : Bimod M M} {n : ℕ} (i : Fin (n + 2))
    (x : hochschildCosimplicialTerm M X n) : (hochschildCosimplicialObject M X).δ i x =
      hochschildCosimplicialCoface M X n i x := by rw [hochschildCosimplicialObject_δ]; rfl

private lemma cosimp_sigma_apply {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {M : Mon C} {X : Bimod M M} {n : ℕ} (j : Fin (n + 1))
    (x : hochschildCosimplicialTerm M X (n + 1)) : (hochschildCosimplicialObject M X).σ j x =
      hochschildCosimplicialCodegeneracy M X n j x := by rw [hochschildCosimplicialObject_σ]; rfl

private lemma cosimp_deg1_coface1 {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : Mon C) (X : Bimod M M) (f : hochschildCosimplicialTerm M X 1) :
    simpToHom (hochschildCosimplicialCoface M X 1 1 f) = μ[M.X] ≫ simpToHom f :=
  (hochschildCosimplicialCoface_succ_inner M X 0 0 f).trans (by rw [leftMulFin_zero]; rfl)

private lemma cosimp_deg1_coface2 {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : Mon C) (X : Bimod M M) (f : hochschildCosimplicialTerm M X 1) :
    simpToHom (hochschildCosimplicialCoface M X 1 2 f) = (simpToHom f ▷ M.X) ≫ X.actRight :=
  hochschildCosimplicialCoface_succ_last M X 0 f

private lemma cosimp_deg0_sigma0 {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    (M : Mon C) (X : Bimod M M) (f : hochschildCosimplicialTerm M X 1) :
    simpToHom (hochschildCosimplicialCodegeneracy M X 0 0 f) = η[M.X] ≫ simpToHom f :=
  hochschildCosimplicialCodegeneracy_zero M X 0 f

/-! ### Part A: Intended-domain benchmarks in `ModuleCat ℤ` -/

section MatrixTwoIntBenchmarks

open scoped TensorProduct

/-- The elementary matrix `E₁₁` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[expose, nolint defsWithUnderscore]
def matE11 : Mat2Z := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℤ) else 0

/-- The elementary matrix `E₁₂` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[expose, nolint defsWithUnderscore]
def matE12 : Mat2Z := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0

/-- The elementary matrix `E₂₁` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[expose, nolint defsWithUnderscore]
def matE21 : Mat2Z := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0

/-- The `ℤ`-linear morphism `𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X` sending `1` to `a`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mat2ZUnitHom (a : Mat2Z) : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X :=
  ModuleCat.ofHom (X := (ℤ : Type)) (Y := Mat2Z)
    { toFun := fun n ↦ n • a, map_add' := fun x y ↦ add_zsmul a x y,
      map_smul' := fun r x ↦ mul_smul r x a }

@[simp] theorem mat2ZUnitHom_apply (a : Mat2Z) (n : ℤ) : (mat2ZUnitHom a n : Mat2Z) = n • a := rfl

@[simp] theorem mat2ZUnitHom_zero : mat2ZUnitHom (0 : Mat2Z) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_); change n • (0 : Mat2Z) = 0; simp

@[simp] theorem mat2ZUnitHom_add (a b : Mat2Z) :
    mat2ZUnitHom (a + b) = mat2ZUnitHom a + mat2ZUnitHom b := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
  change n • (a + b) = n • a + n • b; exact smul_add n a b

private lemma mat2Z_actLeft_apply (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X)
    (x : matrixTwoIntMon.X) :
    ((ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ f) ≫ μ[matrixTwoIntMon.X]) x =
      (let x' : Mat2Z := x; let a : Mat2Z := f (1 : ℤ); x' * a) := by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]; rfl

private lemma mat2Z_actRight_apply (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X)
    (x : matrixTwoIntMon.X) :
    ((λ_ matrixTwoIntMon.X).inv ≫ (f ▷ matrixTwoIntMon.X) ≫ μ[matrixTwoIntMon.X]) x =
      (let x' : Mat2Z := x; let a : Mat2Z := f (1 : ℤ); a * x') := by
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]; rfl

private lemma mat2Z_hom_eq_mat2ZUnitHom (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X) :
    f = mat2ZUnitHom (f (1 : ℤ) : Mat2Z) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_); change f n = n • (f (1 : ℤ) : Mat2Z)
  have h := f.hom.map_smul n (1 : ℤ); rwa [(smul_eq_mul n 1).trans (_root_.mul_one n)] at h

private lemma mat2Z_central_eq_smul_one (a : Mat2Z) (h11 : matE11 * a = a * matE11)
    (h12 : matE12 * a = a * matE12) (h21 : matE21 * a = a * matE21) :
    a = (a 0 0) • (1 : Mat2Z) := by
  have h01 := congrArg (fun m : Mat2Z ↦ m 0 1) h11
  have h10 := congrArg (fun m : Mat2Z ↦ m 1 0) h11
  have h12' := congrArg (fun m : Mat2Z ↦ m 0 1) h12
  have h21' := congrArg (fun m : Mat2Z ↦ m 1 0) h21
  simp only [matE11, matE12, matE21, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    at h01 h10 h12' h21'; norm_num at h01 h10 h12' h21'
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, ← h10, h12']

private lemma mat2Z_smul_one_mem_ker (k : ℤ) :
    (mat2ZUnitHom (k • (1 : Mat2Z)) :
      hochschildObj matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0) ∈
      AddMonoidHom.ker
        (hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0).hom := by
  let f : hochschildObj matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 :=
    mat2ZUnitHom (k • (1 : Mat2Z))
  change f ∈ AddMonoidHom.ker _; rw [mem_ker_hochschildNatDiff_zero_iff]
  change (ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ mat2ZUnitHom (k • (1 : Mat2Z))) ≫
      μ[matrixTwoIntMon.X] = (λ_ matrixTwoIntMon.X).inv ≫
    (mat2ZUnitHom (k • (1 : Mat2Z)) ▷ matrixTwoIntMon.X) ≫ μ[matrixTwoIntMon.X]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [mat2Z_actLeft_apply, mat2Z_actRight_apply]; let x' : Mat2Z := x
  change x' * ((1 : ℤ) • (k • (1 : Mat2Z))) = ((1 : ℤ) • (k • (1 : Mat2Z))) * x'
  rw [one_zsmul, mul_smul_comm, smul_mul_assoc, _root_.mul_one, _root_.one_mul]

/-- Explicit isomorphism `AddCommGrpCat.of ℤ ≅ quasiCentre matrixTwoIntMon B` identifying the
quasi-centre of `Matrix (Fin 2) (Fin 2) ℤ` with `ℤ` via `k ↦ k • 1`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixTwoIntQuasiCentreIsoInt :
    AddCommGrpCat.of ℤ ≅
      quasiCentre matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) := by
  let B := _root_.Bimod.regular matrixTwoIntMon
  let e : ℤ ≃+ AddMonoidHom.ker (hochschildNatDiff matrixTwoIntMon B 0).hom :=
    { toFun := fun k ↦ ⟨mat2ZUnitHom (k • (1 : Mat2Z)), mat2Z_smul_one_mem_ker k⟩
      invFun := fun f ↦ (show Mat2Z from (show 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X from
        f.1) (1 : ℤ)) 0 0
      left_inv := fun k ↦ by
        change ((mat2ZUnitHom (k • (1 : Mat2Z)) (1 : ℤ) : Mat2Z) 0 0) = k
        rw [mat2ZUnitHom_apply, one_zsmul]; simp
      right_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        have hker := (mem_ker_hochschildNatDiff_zero_iff matrixTwoIntMon B f).mp hf
        let f' : 𝟙_ (ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X := f
        change (ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ f') ≫ μ[matrixTwoIntMon.X] =
          (λ_ matrixTwoIntMon.X).inv ≫ (f' ▷ matrixTwoIntMon.X) ≫ μ[matrixTwoIntMon.X] at hker
        let a : Mat2Z := f' (1 : ℤ)
        have hcomm : ∀ y : Mat2Z, y * a = a * y := fun y ↦ by
          let ym : matrixTwoIntMon.X := y
          have hy := congrArg (fun φ : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X ↦
            (φ ym : matrixTwoIntMon.X)) hker
          change ((ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ f') ≫
              μ[matrixTwoIntMon.X]) ym = ((λ_ matrixTwoIntMon.X).inv ≫
            (f' ▷ matrixTwoIntMon.X) ≫ μ[matrixTwoIntMon.X]) ym at hy
          rw [mat2Z_actLeft_apply, mat2Z_actRight_apply] at hy; exact hy
        have ha : a = (a 0 0) • (1 : Mat2Z) :=
          mat2Z_central_eq_smul_one a (hcomm matE11) (hcomm matE12) (hcomm matE21)
        change mat2ZUnitHom ((a 0 0) • (1 : Mat2Z)) = f
        rw [← ha]; exact (mat2Z_hom_eq_mat2ZUnitHom f').symm
      map_add' := fun a b ↦ by
        apply Subtype.ext; change mat2ZUnitHom ((a + b) • (1 : Mat2Z)) =
          mat2ZUnitHom (a • (1 : Mat2Z)) + mat2ZUnitHom (b • (1 : Mat2Z))
        rw [add_smul, mat2ZUnitHom_add] }
  exact e.toAddCommGrpIso.trans (quasiCentreIsoKer matrixTwoIntMon B).symm

/-- `quasiCentre` and `hochschildCohomology ... 0` of `Matrix (Fin 2) (Fin 2) ℤ` with
coefficients in the regular bimodule are both isomorphic to `AddCommGrpCat.of ℤ`. -/
theorem matrixTwoInt_quasiCentre_iso_int :
    Nonempty (AddCommGrpCat.of ℤ ≅
        quasiCentre matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon)) ∧
      Nonempty (hochschildCohomology matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 ≅
        AddCommGrpCat.of ℤ) :=
  ⟨⟨matrixTwoIntQuasiCentreIsoInt⟩, ⟨(eqToIso (quasiCentre_def matrixTwoIntMon
    (_root_.Bimod.regular matrixTwoIntMon)).symm).trans matrixTwoIntQuasiCentreIsoInt.symm⟩⟩

private lemma mat2Z_d0_apply (a : Mat2Z) (y : matrixTwoIntMon.X) :
    (cochainToHom (hochschildNatDiff matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 0 (mat2ZUnitHom a)) y : Mat2Z) =
      (let y' : Mat2Z := y; y' * a - a * y') := by
  let B := _root_.Bimod.regular matrixTwoIntMon
  let f0 : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X :=
    cochainToHom (hochschildCoface matrixTwoIntMon B 0 0 (mat2ZUnitHom a))
  let f1 : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X :=
    cochainToHom (hochschildCoface matrixTwoIntMon B 0 1 (mat2ZUnitHom a))
  have hsub : hochschildNatDiff matrixTwoIntMon B 0 (mat2ZUnitHom a) =
      hochschildCoface matrixTwoIntMon B 0 0 (mat2ZUnitHom a) -
        hochschildCoface matrixTwoIntMon B 0 1 (mat2ZUnitHom a) := by
    rw [hochschildNatDiff_zero]; rfl
  have h0 : f0 = (ρ_ matrixTwoIntMon.X).inv ≫ (matrixTwoIntMon.X ◁ mat2ZUnitHom a) ≫
      μ[matrixTwoIntMon.X] := hochschildCoface_zero_zero matrixTwoIntMon B (mat2ZUnitHom a)
  have h1 : f1 = (λ_ matrixTwoIntMon.X).inv ≫ (mat2ZUnitHom a ▷ matrixTwoIntMon.X) ≫
      μ[matrixTwoIntMon.X] := hochschildCoface_zero_one matrixTwoIntMon B (mat2ZUnitHom a)
  have heq0 := congrArg (fun φ : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X ↦ (φ y : Mat2Z)) h0
  have heq1 := congrArg (fun φ : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X ↦ (φ y : Mat2Z)) h1
  rw [mat2Z_actLeft_apply, mat2ZUnitHom_apply, one_zsmul] at heq0
  rw [mat2Z_actRight_apply, mat2ZUnitHom_apply, one_zsmul] at heq1
  change (cochainToHom (hochschildNatDiff matrixTwoIntMon B 0 (mat2ZUnitHom a)) y : Mat2Z) = _
  rw [hsub]; change (f0 y : Mat2Z) - (f1 y : Mat2Z) = _; rw [heq0, heq1]; rfl

/-- Concrete degree-`1` coboundary witness `g := d^0(mat2ZUnitHom matE11)` on `matrixTwoIntMon`:
`g ≠ 0`, `hochschildNatDiff matrixTwoIntMon B 1 g = 0`, `σ^0 g = 0`, and `δ^0 g ≠ 0` sending
`E₁₂ ⊗ₜ E₂₁` to `E₁₁`. -/
theorem matrixTwoInt_deg1_coboundary_witness :
    let B := _root_.Bimod.regular matrixTwoIntMon
    let g := hochschildNatDiff matrixTwoIntMon B 0 (mat2ZUnitHom matE11)
    let A := hochschildCosimplicialObject matrixTwoIntMon B
    g ≠ 0 ∧ hochschildNatDiff matrixTwoIntMon B 1 g = 0 ∧ A.σ (0 : Fin 1) g = 0 ∧
      A.δ (0 : Fin 3) g ≠ 0 ∧
      (simpToHom (A.δ (0 : Fin 3) g)
          ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) =
        matE11 := by
  intro B g A; dsimp only [B, g, A]
  let g0 : hochschildObj matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1 :=
    hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0
      (mat2ZUnitHom matE11)
  let g0s : hochschildCosimplicialTerm matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) 1 := g0
  let g0f : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X := cochainToHom g0
  have hg0 : ∀ y : matrixTwoIntMon.X, (g0f y : Mat2Z) =
      (let y' : Mat2Z := y; y' * matE11 - matE11 * y') := fun y ↦ mat2Z_d0_apply matE11 y
  have hg_ne : g0 ≠ 0 := by
    intro h0; have hev := congrArg (fun φ : hochschildObj matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 1 ↦
      (cochainToHom φ (matE12 : matrixTwoIntMon.X) : Mat2Z) 0 1) h0
    have hz : (cochainToHom (0 : hochschildObj matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 1)
        (matE12 : matrixTwoIntMon.X) : Mat2Z) 0 1 = 0 := rfl
    change (g0f (matE12 : matrixTwoIntMon.X) : Mat2Z) 0 1 = _ at hev
    rw [hg0 (matE12 : matrixTwoIntMon.X), hz] at hev; simp [matE11, matE12, Matrix.mul_apply] at hev
  have hd1g :
      hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1 g0 = 0 := by
    change (hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 ≫
      hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1)
      (mat2ZUnitHom matE11) = 0; rw [hochschildNatDiff_comp_hochschildNatDiff]; rfl
  have hσ0g : (hochschildCosimplicialObject matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon)).σ (0 : Fin 1) g0s = 0 := by
    have hs := cosimp_sigma_apply (M := matrixTwoIntMon)
      (X := _root_.Bimod.regular matrixTwoIntMon) (0 : Fin 1) g0s
    have hσ := cosimp_deg0_sigma0 matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) g0s
    change simpToHom ((hochschildCosimplicialObject matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon)).σ (0 : Fin 1) g0s) = 0
    rw [hs, hσ]; refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
    have h1 : (η[matrixTwoIntMon.X] ≫ simpToHom g0s) (1 : ℤ) = 0 := by
      change (g0f (η[matrixTwoIntMon.X] (1 : ℤ)) : Mat2Z) = 0
      rw [hg0]; change ((1 : Mat2Z) * matE11 - matE11 * 1 : Mat2Z) = 0
      rw [_root_.one_mul, _root_.mul_one, sub_self]
    have hsmul := (η[matrixTwoIntMon.X] ≫ simpToHom g0s).hom.map_smul n (1 : ℤ)
    have hmul : n • (1 : ℤ) = n := (smul_eq_mul n 1).trans (_root_.mul_one n)
    change (η[matrixTwoIntMon.X] ≫ simpToHom g0s) n = 0; rw [← hmul, hsmul, h1, smul_zero]
  have hδ0_eval : (simpToHom ((hochschildCosimplicialObject matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon)).δ (0 : Fin 3) g0s)
      ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) = matE11 := by
    rw [cosimp_delta_apply, hochschildCosimplicialCoface_succ_zero, splitLeftAssoc_zero]
    let m21 : Mat2Z := g0f (matE21 : matrixTwoIntMon.X); change matE12 * m21 = matE11
    have hm21 : m21 = matE21 * matE11 - matE11 * matE21 := hg0 (matE21 : matrixTwoIntMon.X)
    rw [hm21]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE11, matE12, matE21, Matrix.mul_apply]
  have hδ0_ne : (hochschildCosimplicialObject matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon)).δ (0 : Fin 3) g0s ≠ 0 := by
    intro h0; have hev := congrArg (fun φ : hochschildCosimplicialTerm matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 2 ↦ (simpToHom φ ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ]
      (matE21 : matrixTwoIntMon.X)) : Mat2Z) 0 0) h0
    change (simpToHom ((hochschildCosimplicialObject matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon)).δ (0 : Fin 3) g0s) ((matE12 : matrixTwoIntMon.X)
      ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) 0 0 = 0 at hev
    rw [hδ0_eval] at hev; simp [matE11] at hev
  exact ⟨hg_ne, hd1g, hσ0g, hδ0_ne, hδ0_eval⟩

end MatrixTwoIntBenchmarks

/-! ### Part B, Discrepancy 1: Preadditive + MonoidalCategory without MonoidalPreadditive -/

section BiproductCounterexample

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

/-- Genuine internal monoid object on `AddCommGrpCat.of ℤ` in `(AddCommGrpCat.{0}, ×, PUnit)`:
unit `0 : 𝟙_ _ ⟶ of ℤ` and addition `fst + snd : of ℤ ⊗ of ℤ ⟶ of ℤ` (sending `(a, b) ↦ a + b`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def biproductIntMon : Mon AddCommGrpCat.{0} where
  X := AddCommGrpCat.of ℤ
  mon :=
    { one := 0
      mul := CartesianMonoidalCategory.fst (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ) +
        CartesianMonoidalCategory.snd (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ)
      one_mul := by
        rw [Preadditive.comp_add, CartesianMonoidalCategory.whiskerRight_fst, Limits.comp_zero,
          CartesianMonoidalCategory.whiskerRight_snd, ← CartesianMonoidalCategory.leftUnitor_hom,
          zero_add]
      mul_one := by
        rw [Preadditive.comp_add, CartesianMonoidalCategory.whiskerLeft_fst,
          ← CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_snd,
          Limits.comp_zero, add_zero]
      mul_assoc := by
        let Z := AddCommGrpCat.of ℤ
        have hR : (Z ◁ (CartesianMonoidalCategory.fst Z Z + CartesianMonoidalCategory.snd Z Z)) ≫
            (CartesianMonoidalCategory.fst Z Z + CartesianMonoidalCategory.snd Z Z) =
            CartesianMonoidalCategory.fst Z (Z ⊗ Z) + (CartesianMonoidalCategory.snd Z (Z ⊗ Z) ≫
              CartesianMonoidalCategory.fst Z Z + CartesianMonoidalCategory.snd Z (Z ⊗ Z) ≫
              CartesianMonoidalCategory.snd Z Z) := by
          rw [Preadditive.comp_add, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.whiskerLeft_snd, Preadditive.comp_add]
        change ((CartesianMonoidalCategory.fst Z Z + CartesianMonoidalCategory.snd Z Z) ▷ Z) ≫
            (CartesianMonoidalCategory.fst Z Z + CartesianMonoidalCategory.snd Z Z) =
          (α_ Z Z Z).hom ≫ (Z ◁ (CartesianMonoidalCategory.fst Z Z +
            CartesianMonoidalCategory.snd Z Z)) ≫ (CartesianMonoidalCategory.fst Z Z +
            CartesianMonoidalCategory.snd Z Z)
        rw [hR, Preadditive.comp_add, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.whiskerRight_snd, Preadditive.comp_add, Preadditive.comp_add,
          Preadditive.comp_add, CartesianMonoidalCategory.associator_hom_fst,
          CartesianMonoidalCategory.associator_hom_snd_fst,
          CartesianMonoidalCategory.associator_hom_snd_snd]; abel }

/-- The ordered pair `(a, b)` inside `biproductIntMon.X ⊗ biproductIntMon.X` in
`(AddCommGrpCat.{0}, ×)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def biprodPair (a b : ℤ) :
    (biproductIntMon.X ⊗ biproductIntMon.X : AddCommGrpCat.{0}) :=
  CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X) (b • 𝟙 biproductIntMon.X)
    (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))

private lemma biprodPair_fst (a b : ℤ) :
    intOfAddGrp (CartesianMonoidalCategory.fst biproductIntMon.X biproductIntMon.X
      (biprodPair a b)) = a := by
  change intOfAddGrp ((CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X)
    (b • 𝟙 biproductIntMon.X) ≫ CartesianMonoidalCategory.fst biproductIntMon.X biproductIntMon.X)
      (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))) = a
  rw [CartesianMonoidalCategory.lift_fst]; exact (smul_eq_mul a 1).trans (_root_.mul_one a)

private lemma biprodPair_snd (a b : ℤ) :
    intOfAddGrp (CartesianMonoidalCategory.snd biproductIntMon.X biproductIntMon.X
      (biprodPair a b)) = b := by
  change intOfAddGrp ((CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X)
    (b • 𝟙 biproductIntMon.X) ≫ CartesianMonoidalCategory.snd biproductIntMon.X biproductIntMon.X)
      (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))) = b
  rw [CartesianMonoidalCategory.lift_snd]; exact (smul_eq_mul b 1).trans (_root_.mul_one b)

/-- `AddCommGrpCat.{0}` equipped with its cartesian (biproduct) monoidal structure is preadditive
and monoidal, yet fails `MonoidalPreadditive`: `(0 : of ℤ ⟶ of ℤ) ▷ of ℤ ≠ 0`. -/
theorem biproductAddCommGrp_not_monoidalPreadditive :
    ¬ MonoidalPreadditive AddCommGrpCat.{0} := by
  intro hmp
  have hev := congrArg (fun φ : biproductIntMon.X ⊗ biproductIntMon.X ⟶
      biproductIntMon.X ⊗ biproductIntMon.X ↦ intOfAddGrp
      (CartesianMonoidalCategory.snd biproductIntMon.X biproductIntMon.X (φ (biprodPair 0 1))))
    (MonoidalPreadditive.zero_whiskerRight (X := biproductIntMon.X) (Y := biproductIntMon.X))
  have hl : intOfAddGrp (CartesianMonoidalCategory.snd biproductIntMon.X biproductIntMon.X
      (((0 : biproductIntMon.X ⟶ biproductIntMon.X) ▷ biproductIntMon.X)
        (biprodPair 0 1))) = 1 := by
    change intOfAddGrp ((CartesianMonoidalCategory.lift ((0 : ℤ) • 𝟙 biproductIntMon.X)
      ((1 : ℤ) • 𝟙 biproductIntMon.X) ≫ ((0 : biproductIntMon.X ⟶ biproductIntMon.X) ▷
      biproductIntMon.X) ≫ CartesianMonoidalCategory.snd biproductIntMon.X biproductIntMon.X)
      (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))) = 1
    rw [CartesianMonoidalCategory.whiskerRight_snd]; exact biprodPair_snd 0 1
  rw [hl] at hev; exact absurd hev (by decide)

/-- Evaluation of `μ[biproductIntMon.X]` on `biprodPair a b`. -/
@[simp] theorem biproductIntMon_mul_apply (a b : ℤ) :
    intOfAddGrp (μ[biproductIntMon.X] (biprodPair a b)) = a + b := by
  change intOfAddGrp (CartesianMonoidalCategory.fst biproductIntMon.X biproductIntMon.X
      (biprodPair a b)) + intOfAddGrp (CartesianMonoidalCategory.snd biproductIntMon.X
      biproductIntMon.X (biprodPair a b)) = a + b
  rw [biprodPair_fst, biprodPair_snd]

private lemma biprod_actR_zero (a b : ℤ) :
    intOfAddGrp ((((0 : biproductIntMon.X ⟶ biproductIntMon.X) ▷ biproductIntMon.X) ≫
      μ[biproductIntMon.X]) (biprodPair a b)) = b := by
  rw [ConcreteCategory.comp_apply]
  have hm : CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X) (b • 𝟙 biproductIntMon.X) ≫
      ((0 : biproductIntMon.X ⟶ biproductIntMon.X) ▷ biproductIntMon.X) =
      CartesianMonoidalCategory.lift ((0 : ℤ) • 𝟙 biproductIntMon.X) (b • 𝟙 biproductIntMon.X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]; simp
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
  have hp : ((0 : biproductIntMon.X ⟶ biproductIntMon.X) ▷ biproductIntMon.X) (biprodPair a b) =
      biprodPair 0 b := congrArg (fun φ : biproductIntMon.X ⟶ biproductIntMon.X ⊗
        biproductIntMon.X ↦ φ (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))) hm
  rw [hp, biproductIntMon_mul_apply, zero_add]

private lemma biprod_actL_split_zero (a b : ℤ) :
    intOfAddGrp ((splitLeftAssoc biproductIntMon.X 0 ≫ (biproductIntMon.X ◁
      (0 : biproductIntMon.X ⟶ biproductIntMon.X)) ≫ μ[biproductIntMon.X]) (biprodPair a b)) =
      a := by
  have h1 := (congrArg (· ≫ ((biproductIntMon.X ◁ (0 : biproductIntMon.X ⟶ biproductIntMon.X)) ≫
    μ[biproductIntMon.X])) (splitLeftAssoc_zero biproductIntMon.X)).trans (Category.id_comp _)
  have ha := congrArg (fun φ : (biproductIntMon.X ⊗ biproductIntMon.X) ⟶ biproductIntMon.X ↦
    intOfAddGrp (φ (biprodPair a b))) h1
  have hm : CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X) (b • 𝟙 biproductIntMon.X) ≫
      (biproductIntMon.X ◁ (0 : biproductIntMon.X ⟶ biproductIntMon.X)) =
      CartesianMonoidalCategory.lift (a • 𝟙 biproductIntMon.X) ((0 : ℤ) • 𝟙 biproductIntMon.X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]; simp
  have hp : (biproductIntMon.X ◁ (0 : biproductIntMon.X ⟶ biproductIntMon.X)) (biprodPair a b) =
      biprodPair a 0 := congrArg (fun φ : biproductIntMon.X ⟶ biproductIntMon.X ⊗
        biproductIntMon.X ↦ φ (AddCommGrpCat.ofHom (AddMonoidHom.id ℤ) (1 : ℤ))) hm
  exact ha.trans (by rw [ConcreteCategory.comp_apply, hp, biproductIntMon_mul_apply, add_zero])

private lemma biprod_ne_zero_of_eval_ne_zero
    {φ : leftTensorPow biproductIntMon.X 2 ⟶ (_root_.Bimod.regular biproductIntMon).X}
    {c : ℤ} (hc : c ≠ 0) (hev : intOfAddGrp (φ (biprodPair 0 1)) = c) : φ ≠ 0 := by
  intro h
  have h0 := congrArg (fun ψ : leftTensorPow biproductIntMon.X 2 ⟶
    (_root_.Bimod.regular biproductIntMon).X ↦ intOfAddGrp (ψ (biprodPair 0 1))) h
  rw [hev] at h0; exact hc h0

/-- Refutation of the Section 2 setup omission (Definition 2.5, `lines 1210–1214`):
for `biproductIntMon` and `_root_.Bimod.regular biproductIntMon` in `AddCommGrpCat.{0}` under
cartesian product, literal coface maps fail `map_zero`/additivity and `d^1(d^0(0)) ≠ 0`. -/
theorem biproductAddCommGrp_literal_d1_zero_ne_zero :
    let actR : (biproductIntMon.X ⟶ (_root_.Bimod.regular biproductIntMon).X) →
        (leftTensorPow biproductIntMon.X 2 ⟶ (_root_.Bimod.regular biproductIntMon).X) :=
      fun f ↦ (f ▷ biproductIntMon.X) ≫ (_root_.Bimod.regular biproductIntMon).actRight
    let actL : (biproductIntMon.X ⟶ (_root_.Bimod.regular biproductIntMon).X) →
        (leftTensorPow biproductIntMon.X 2 ⟶ (_root_.Bimod.regular biproductIntMon).X) :=
      fun f ↦ splitLeftAssoc biproductIntMon.X 0 ≫
        (biproductIntMon.X ◁ f) ≫ (_root_.Bimod.regular biproductIntMon).actLeft
    let litD0 : (𝟙_ AddCommGrpCat.{0} ⟶ (_root_.Bimod.regular biproductIntMon).X) →
        (biproductIntMon.X ⟶ (_root_.Bimod.regular biproductIntMon).X) :=
      fun f ↦ (ρ_ biproductIntMon.X).inv ≫ (biproductIntMon.X ◁ f) ≫
          (_root_.Bimod.regular biproductIntMon).actLeft -
        (λ_ biproductIntMon.X).inv ≫ (f ▷ biproductIntMon.X) ≫
          (_root_.Bimod.regular biproductIntMon).actRight
    intOfAddGrp (actR 0 (biprodPair 0 1)) = 1 ∧ actR 0 ≠ 0 ∧ actR (0 + 0) ≠ actR 0 + actR 0 ∧
      intOfAddGrp (actL 0 (biprodPair 1 0)) = 1 ∧ litD0 0 = 0 ∧
      intOfAddGrp ((actL 0 - actR 0) (biprodPair 0 1)) = -1 ∧
      intOfAddGrp ((actL 0 - (leftMulFin biproductIntMon.X 0 0 ≫
          (0 : biproductIntMon.X ⟶ (_root_.Bimod.regular biproductIntMon).X)) +
          actR 0) (biprodPair 0 1)) = 1 ∧
      (actL (litD0 0) - actR (litD0 0)) ≠ 0 ∧
      (actL (litD0 0) - (leftMulFin biproductIntMon.X 0 0 ≫ litD0 0) +
          actR (litD0 0)) ≠ 0 := by
  intro actR actL litD0
  have hactR_01 : intOfAddGrp (actR 0 (biprodPair 0 1)) = 1 := biprod_actR_zero 0 1
  have hactL_10 : intOfAddGrp (actL 0 (biprodPair 1 0)) = 1 := biprod_actL_split_zero 1 0
  have hactL_01 : intOfAddGrp (actL 0 (biprodPair 0 1)) = 0 := biprod_actL_split_zero 0 1
  have hactR_not_add : actR (0 + 0) ≠ actR 0 + actR 0 := by
    intro h; rw [add_zero] at h
    have hev := congrArg (fun φ : leftTensorPow biproductIntMon.X 2 ⟶
        (_root_.Bimod.regular biproductIntMon).X ↦ intOfAddGrp (φ (biprodPair 0 1))) h
    have hr : intOfAddGrp ((actR 0 + actR 0) (biprodPair 0 1)) =
        intOfAddGrp (actR 0 (biprodPair 0 1)) + intOfAddGrp (actR 0 (biprodPair 0 1)) := rfl
    rw [hr, hactR_01] at hev; omega
  have hlitD0 : litD0 0 = 0 := by
    have hL : (ρ_ biproductIntMon.X).inv ≫ (biproductIntMon.X ◁ η[biproductIntMon.X]) ≫
      μ[biproductIntMon.X] = 𝟙 biproductIntMon.X := by rw [MonObj.mul_one, Iso.inv_hom_id]
    have hR : (λ_ biproductIntMon.X).inv ≫ (η[biproductIntMon.X] ▷ biproductIntMon.X) ≫
      μ[biproductIntMon.X] = 𝟙 biproductIntMon.X := by rw [MonObj.one_mul, Iso.inv_hom_id]
    change (ρ_ biproductIntMon.X).inv ≫ (biproductIntMon.X ◁ η[biproductIntMon.X]) ≫
        μ[biproductIntMon.X] - (λ_ biproductIntMon.X).inv ≫ (η[biproductIntMon.X] ▷
      biproductIntMon.X) ≫ μ[biproductIntMon.X] = 0
    rw [hL, hR, sub_self]
  have hdiff2 : intOfAddGrp ((actL 0 - actR 0) (biprodPair 0 1)) = -1 := by
    change intOfAddGrp (actL 0 (biprodPair 0 1)) - intOfAddGrp (actR 0 (biprodPair 0 1)) = -1
    rw [hactL_01, hactR_01]; norm_num
  have hdiff3 : intOfAddGrp ((actL 0 - (leftMulFin biproductIntMon.X 0 0 ≫
      (0 : biproductIntMon.X ⟶ (_root_.Bimod.regular biproductIntMon).X)) + actR 0)
      (biprodPair 0 1)) = 1 := by
    rw [show leftMulFin biproductIntMon.X 0 0 ≫ (0 : biproductIntMon.X ⟶
      (_root_.Bimod.regular biproductIntMon).X) = 0 from Limits.comp_zero, sub_zero]
    change intOfAddGrp (actL 0 (biprodPair 0 1)) + intOfAddGrp (actR 0 (biprodPair 0 1)) = 1
    rw [hactL_01, hactR_01]; norm_num
  refine ⟨hactR_01, biprod_ne_zero_of_eval_ne_zero (by omega) hactR_01, hactR_not_add, hactL_10,
    hlitD0, hdiff2, hdiff3, ?_, ?_⟩
  · rw [hlitD0]; exact biprod_ne_zero_of_eval_ne_zero (by omega) hdiff2
  · rw [hlitD0]; exact biprod_ne_zero_of_eval_ne_zero (by omega) hdiff3

end BiproductCounterexample

/-! ### Part B, Discrepancy 2: Omitting `μ` in `d^1` (Definition 2.5, `lines 1389–1402`) -/

section LiteralDefHochD1

open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The literal `k = 1` differential from Definition 2.5 (`lines 1389–1402`), summing only
`0 ≤ i ≤ 1`: `hochschildCoface M X 1 0 - hochschildCoface M X 1 (Fin.last 2)`, omitting `μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def literalDefHochD1 (M : Mon C) (X : Bimod M M) :
    hochschildObj M X 1 ⟶ hochschildObj M X 2 :=
  hochschildCoface M X 1 0 - hochschildCoface M X 1 (Fin.last 2)

@[simp] theorem literalDefHochD1_apply (M : Mon C) (X : Bimod M M) (f : hochschildObj M X 1) :
    literalDefHochD1 M X f =
      hochschildCoface M X 1 0 f - hochschildCoface M X 1 (Fin.last 2) f := rfl

/-- Refutation of the literal `k = 1` differential formula from Definition 2.5 (`lines
1389–1402`) on `matrixTwoIntMon`. -/
theorem literalDefHochD1_comp_d0_ne_zero :
    let B := _root_.Bimod.regular matrixTwoIntMon
    let x : hochschildObj matrixTwoIntMon B 0 := mat2ZUnitHom matE11
    let g := hochschildNatDiff matrixTwoIntMon B 0 x
    literalDefHochD1 matrixTwoIntMon B g ≠ 0 ∧
      (cochainToHom (literalDefHochD1 matrixTwoIntMon B g)
          ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) =
        (2 : ℤ) • matE11 ∧
      (cochainToHom (literalDefHochD1 matrixTwoIntMon B (-g))
          ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) =
        -(2 : ℤ) • matE11 ∧
      hochschildNatDiff matrixTwoIntMon B 1 g = 0 := by
  intro B x g; dsimp only [B, x, g]
  let g0 : hochschildObj matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1 :=
    hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0
      (mat2ZUnitHom matE11)
  let g0f : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X := cochainToHom g0
  have hg0 : ∀ y : matrixTwoIntMon.X, (g0f y : Mat2Z) =
      (let y' : Mat2Z := y; y' * matE11 - matE11 * y') := fun y ↦ mat2Z_d0_apply matE11 y
  have heval : (cochainToHom (literalDefHochD1 matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) g0)
      ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) =
      (2 : ℤ) • matE11 := by
    rw [literalDefHochD1_apply]
    let m21 : Mat2Z := g0f (matE21 : matrixTwoIntMon.X)
    let m12 : Mat2Z := g0f (matE12 : matrixTwoIntMon.X)
    let a1 : Mat2Z := cochainToHom (hochschildCoface matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) 1 0 g0)
      ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X))
    let a2 : Mat2Z := cochainToHom (hochschildCoface matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) 1 (Fin.last 2) g0)
      ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X))
    have hl : a1 = matE12 * m21 := by
      have h : (cochainToHom (hochschildCoface matrixTwoIntMon
          (_root_.Bimod.regular matrixTwoIntMon) 1 0 g0) : (matrixTwoIntMon.X ⊗
          matrixTwoIntMon.X : ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X) = splitLeftAssoc
          matrixTwoIntMon.X 0 ≫ (matrixTwoIntMon.X ◁ g0f) ≫ μ[matrixTwoIntMon.X] :=
        hochschildCoface_succ_zero matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 g0
      rw [splitLeftAssoc_zero] at h
      exact (congrArg (fun φ : (matrixTwoIntMon.X ⊗ matrixTwoIntMon.X : ModuleCat.{0} ℤ) ⟶
        matrixTwoIntMon.X ↦ (φ ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) :
        Mat2Z)) h).trans rfl
    have hr : a2 = m12 * matE21 := (congrArg (fun φ : (matrixTwoIntMon.X ⊗
        matrixTwoIntMon.X : ModuleCat.{0} ℤ) ⟶ matrixTwoIntMon.X ↦ (φ ((matE12 :
        matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z))
      (hochschildCoface_succ_last matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 g0 :
        (cochainToHom (hochschildCoface matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1
          (Fin.last 2) g0) : (matrixTwoIntMon.X ⊗ matrixTwoIntMon.X : ModuleCat.{0} ℤ) ⟶
          matrixTwoIntMon.X) = (g0f ▷ matrixTwoIntMon.X) ≫ μ[matrixTwoIntMon.X])).trans rfl
    change a1 - a2 = (2 : ℤ) • matE11
    have hm21 : m21 = matE21 * matE11 - matE11 * matE21 := hg0 (matE21 : matrixTwoIntMon.X)
    have hm12 : m12 = matE12 * matE11 - matE11 * matE12 := hg0 (matE12 : matrixTwoIntMon.X)
    rw [hl, hr, hm21, hm12]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE11, matE12, matE21, Matrix.mul_apply]
  have heval_neg : (cochainToHom (literalDefHochD1 matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) (-g0))
      ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) =
      -(2 : ℤ) • matE11 := by
    rw [map_neg]; change -(cochainToHom (literalDefHochD1 matrixTwoIntMon
      (_root_.Bimod.regular matrixTwoIntMon) g0) ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ]
      (matE21 : matrixTwoIntMon.X)) : Mat2Z) = _; rw [heval, neg_smul]; rfl
  have hne : literalDefHochD1 matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) g0 ≠ 0 := by
    intro h0; have hev := congrArg (fun φ : hochschildObj matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 2 ↦ (cochainToHom φ ((matE12 : matrixTwoIntMon.X)
      ⊗ₜ[ℤ] (matE21 : matrixTwoIntMon.X)) : Mat2Z) 0 0) h0
    rw [heval] at hev; have h2 : ((2 : ℤ) • matE11 : Mat2Z) 0 0 = 2 := by simp [matE11]
    have hz : (cochainToHom (0 : hochschildObj matrixTwoIntMon
        (_root_.Bimod.regular matrixTwoIntMon) 2) ((matE12 : matrixTwoIntMon.X) ⊗ₜ[ℤ]
        (matE21 : matrixTwoIntMon.X)) : Mat2Z) 0 0 = 0 := rfl
    rw [h2, hz] at hev; omega
  have hd1g :
      hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1 g0 = 0 := by
    change (hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 0 ≫
      hochschildNatDiff matrixTwoIntMon (_root_.Bimod.regular matrixTwoIntMon) 1)
      (mat2ZUnitHom matE11) = 0; rw [hochschildNatDiff_comp_hochschildNatDiff]; rfl
  exact ⟨hne, heval, heval_neg, hd1g⟩

end LiteralDefHochD1

/-! ### Part B, Discrepancies 3 & 4: `ℤ × ℤ` monoid object and bimodules in `ModuleCat ℤ` -/

section ProdIntCounterexamples

open scoped TensorProduct

/-- The commutative ring `ℤ × ℤ` viewed as a monoid object in `ModuleCat ℤ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prodIntMon : Mon (ModuleCat.{0} ℤ) :=
  { X := ModuleCat.of ℤ (AlgCat.of ℤ (ℤ × ℤ))
    mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (ℤ × ℤ)) }

@[simp] theorem prodIntMon_one_apply (r : ℤ) : (η[prodIntMon.X] r : ℤ × ℤ) = (r, r) := rfl

@[simp] theorem prodIntMon_mul_apply (a b c d : ℤ) :
    (μ[prodIntMon.X] (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) : ℤ × ℤ) =
      (a * c, b * d) := rfl

/-- A `prodIntMon`-`prodIntMon`-bimodule on `ModuleCat.of ℤ ℤ` where `(a, b)` acts on the left by
`a * x` and on the right by `x * b`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prodIntSwitchBimod : Bimod prodIntMon prodIntMon where
  X := ModuleCat.of ℤ ℤ
  actLeft := ModuleCat.MonoidalCategory.tensorLift
    (fun (p : prodIntMon.X) (x : ModuleCat.of ℤ ℤ) ↦ (p : ℤ × ℤ).1 * (x : ℤ))
    (fun p q x ↦ by change (p.1 + q.1) * (x : ℤ) = p.1 * (x : ℤ) + q.1 * (x : ℤ); ring)
    (fun r p x ↦ by change (r * p.1) * (x : ℤ) = r * (p.1 * (x : ℤ)); ring)
    (fun p x y ↦ by change p.1 * ((x : ℤ) + (y : ℤ)) = p.1 * (x : ℤ) + p.1 * (y : ℤ); ring)
    (fun r p x ↦ by change p.1 * (r * (x : ℤ)) = r * (p.1 * (x : ℤ)); ring)
  one_actLeft := by
    refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun r ↦ LinearMap.ext fun x ↦ ?_))
    change (η[prodIntMon.X] r : ℤ × ℤ).1 * (x : ℤ) = r • (x : ℤ); rw [prodIntMon_one_apply]; rfl
  left_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun p q x ↦ ?_
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    change ((μ[prodIntMon.X] (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) :
      ℤ × ℤ)).1 * (x : ℤ) = a * (c * (x : ℤ))
    rw [prodIntMon_mul_apply]; exact _root_.mul_assoc a c (x : ℤ)
  actRight := ModuleCat.MonoidalCategory.tensorLift
    (fun (x : ModuleCat.of ℤ ℤ) (p : prodIntMon.X) ↦ (x : ℤ) * (p : ℤ × ℤ).2)
    (fun x y p ↦ by change ((x : ℤ) + (y : ℤ)) * p.2 = (x : ℤ) * p.2 + (y : ℤ) * p.2; ring)
    (fun r x p ↦ by change (r * (x : ℤ)) * p.2 = r * ((x : ℤ) * p.2); ring)
    (fun x p q ↦ by change (x : ℤ) * (p.2 + q.2) = (x : ℤ) * p.2 + (x : ℤ) * q.2; ring)
    (fun r x p ↦ by change (x : ℤ) * (r * p.2) = r * ((x : ℤ) * p.2); ring)
  actRight_one := by
    refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun r ↦ ?_))
    change (x : ℤ) * (η[prodIntMon.X] r : ℤ × ℤ).2 = r • (x : ℤ)
    rw [prodIntMon_one_apply]; exact _root_.mul_comm (x : ℤ) r
  right_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃ fun x p q ↦ ?_
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    change (x : ℤ) * ((μ[prodIntMon.X] (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) :
      ℤ × ℤ)).2 = ((x : ℤ) * b) * d
    rw [prodIntMon_mul_apply]; exact (_root_.mul_assoc (x : ℤ) b d).symm
  middle_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun p x q ↦ ?_
    change ((p : ℤ × ℤ).1 * (x : ℤ)) * (q : ℤ × ℤ).2 =
      (p : ℤ × ℤ).1 * ((x : ℤ) * (q : ℤ × ℤ).2); exact _root_.mul_assoc _ _ _

/-- The swapped degree-`0` coface `δ^0` from Definition 3.6 (`line 1564`), using the right
action `hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 0 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swappedDeg0Coface0 : hochschildCosimplicialTerm prodIntMon
    prodIntSwitchBimod 0 ⟶ hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 :=
  hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 0 1

/-- The swapped degree-`0` coface `δ^1` from Definition 3.6 (`line 1565`), using the left
action `hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 0 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swappedDeg0Coface1 : hochschildCosimplicialTerm prodIntMon
    prodIntSwitchBimod 0 ⟶ hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 :=
  hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 0 0

private lemma swappedDeg0Coface0_apply
    (f : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 0) (a b : ℤ) :
    intOfMod (simpToHom (swappedDeg0Coface0 f) ((a, b) : prodIntMon.X)) =
      intOfMod (simpToHom f (1 : ℤ)) * b := by
  rw [show simpToHom (swappedDeg0Coface0 f) = (λ_ prodIntMon.X).inv ≫ (simpToHom f ▷ prodIntMon.X)
    ≫ prodIntSwitchBimod.actRight from hochschildCosimplicialCoface_zero_one _ _ f]; rfl

private lemma swappedDeg0Coface1_apply
    (f : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 0) (a b : ℤ) :
    intOfMod (simpToHom (swappedDeg0Coface1 f) ((a, b) : prodIntMon.X)) =
      a * intOfMod (simpToHom f (1 : ℤ)) := by
  rw [show simpToHom (swappedDeg0Coface1 f) = (ρ_ prodIntMon.X).inv ≫ (prodIntMon.X ◁ simpToHom f)
    ≫ prodIntSwitchBimod.actLeft from hochschildCosimplicialCoface_zero_zero _ _ f]; rfl

private lemma prodIntSwitch_delta2_sigma0_apply
    (g : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1) (a b : ℤ) :
    intOfMod (simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0
      (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 (Fin.last 2) g))
      ((a, b) : prodIntMon.X)) = intOfMod (simpToHom g (η[prodIntMon.X] (1 : ℤ))) * b := by
  let g' : prodIntMon.X ⟶ prodIntSwitchBimod.X := simpToHom g
  have h1 : (simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0
      (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 g)) : prodIntMon.X ⟶
      prodIntSwitchBimod.X) = insertUnitFin prodIntMon.X 0 0 ≫
      ((g' ▷ prodIntMon.X) ≫ prodIntSwitchBimod.actRight) :=
    (hochschildCosimplicialCodegeneracy_succ prodIntMon prodIntSwitchBimod 0 0 _).trans
      (congrArg (insertUnitFin prodIntMon.X 0 0 ≫ ·)
        (cosimp_deg1_coface2 prodIntMon prodIntSwitchBimod g))
  change intOfMod ((simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0
    (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 g)) : prodIntMon.X ⟶
    prodIntSwitchBimod.X) ((a, b) : prodIntMon.X)) = _; rw [h1, insertUnitFin_zero_zero]; rfl

private lemma prodIntSwitch_delta0_sigma1_apply
    (g : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1) (a b : ℤ) :
    intOfMod (simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 1
      (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 g))
      ((a, b) : prodIntMon.X)) = a * intOfMod (simpToHom g (η[prodIntMon.X] (1 : ℤ))) := by
  let g' : prodIntMon.X ⟶ prodIntSwitchBimod.X := simpToHom g
  have hc : (simpToHom (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 g) :
      leftTensorPow prodIntMon.X 2 ⟶ prodIntSwitchBimod.X) = (prodIntMon.X ◁ g') ≫
      prodIntSwitchBimod.actLeft := (hochschildCosimplicialCoface_succ_zero prodIntMon
    prodIntSwitchBimod 0 g).trans (by rw [splitLeftAssoc_zero]; exact Category.id_comp _)
  have h1 : (simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 1
      (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 g)) : prodIntMon.X ⟶
      prodIntSwitchBimod.X) = insertUnitFin prodIntMon.X 0 1 ≫
      ((prodIntMon.X ◁ g') ≫ prodIntSwitchBimod.actLeft) :=
    (hochschildCosimplicialCodegeneracy_succ prodIntMon prodIntSwitchBimod 0 1 _).trans
      (congrArg (insertUnitFin prodIntMon.X 0 1 ≫ ·) hc)
  change intOfMod ((simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 1
    (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 g)) : prodIntMon.X ⟶
    prodIntSwitchBimod.X) ((a, b) : prodIntMon.X)) = _; rw [h1, insertUnitFin_zero_one]; rfl

private lemma prodIntSwitch_deg0_delta0_delta1_eval
    (f : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 0)
    (hf1 : intOfMod (simpToHom f (1 : ℤ)) = 1) :
    intOfMod (simpToHom ((swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
      prodIntSwitchBimod 1 1) f) (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X))) =
      1 := by
  let f' : prodIntMon.X ⟶ prodIntSwitchBimod.X := simpToHom (swappedDeg0Coface0 f)
  have ha := congrArg (fun φ : (prodIntMon.X ⊗ prodIntMon.X : ModuleCat.{0} ℤ) ⟶
      prodIntSwitchBimod.X ↦ intOfMod (φ (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X))))
    (cosimp_deg1_coface1 prodIntMon prodIntSwitchBimod (swappedDeg0Coface0 f) :
      (simpToHom ((swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
        prodIntSwitchBimod 1 1) f) : (prodIntMon.X ⊗ prodIntMon.X : ModuleCat.{0} ℤ) ⟶
        prodIntSwitchBimod.X) = μ[prodIntMon.X] ≫ f')
  change intOfMod (simpToHom ((swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
    prodIntSwitchBimod 1 1) f) _) = intOfMod (f' (μ[prodIntMon.X] (((0, 1) : prodIntMon.X)
    ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X)))) at ha
  rw [prodIntMon_mul_apply] at ha
  exact ha.trans ((swappedDeg0Coface0_apply f _ _).trans (by rw [hf1]; norm_num))

private lemma prodIntSwitch_deg0_delta_delta0_eval
    (c : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1) :
    intOfMod (simpToHom (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 c)
      (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X))) = 0 := by
  rw [hochschildCosimplicialCoface_succ_zero, splitLeftAssoc_zero]
  change 0 * intOfMod (simpToHom c ((0, 1) : prodIntMon.X)) = 0; exact Int.zero_mul _

/-- Refutation of the swapped degree-`0` cofaces in Definition 3.6 (`lines 1564–1565`). -/
theorem prodIntBimod_swapped_deg0_coface_fails_cosimplicial :
    let A := hochschildCosimplicialObject prodIntMon prodIntSwitchBimod
    (swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 1 ≠
        swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0) ∧
      (swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 ≠
        swappedDeg0Coface1 ≫ hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0) ∧
      (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 ≫
          hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0 ≠
        hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 0 0 ≫
          swappedDeg0Coface1) ∧
      (A.δ (0 : Fin 2) ≫ A.δ (1 : Fin 3) = A.δ (0 : Fin 2) ≫ A.δ (0 : Fin 3)) ∧
      (A.δ (0 : Fin 2) ≫ A.δ (2 : Fin 3) = A.δ (1 : Fin 2) ≫ A.δ (0 : Fin 3)) ∧
      (A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) = A.σ (0 : Fin 1) ≫ A.δ (1 : Fin 2)) := by
  intro A
  let f0 : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 0 :=
    ModuleCat.ofHom (X := ℤ) (Y := ℤ) LinearMap.id
  have hf0_1 : intOfMod (simpToHom f0 (1 : ℤ)) = 1 := rfl
  have hfail1 : swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
      prodIntSwitchBimod 1 1 ≠ swappedDeg0Coface0 ≫
      hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 := by
    intro h; have hev := congrArg (fun φ : hochschildCosimplicialTerm prodIntMon
        prodIntSwitchBimod 0 ⟶ hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 2 ↦
      intOfMod (simpToHom (φ f0) (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X)))) h
    rw [prodIntSwitch_deg0_delta0_delta1_eval f0 hf0_1] at hev
    have hr := prodIntSwitch_deg0_delta_delta0_eval (swappedDeg0Coface0 f0)
    change intOfMod (simpToHom ((swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
      prodIntSwitchBimod 1 0) f0) _) = 0 at hr; rw [hr] at hev; omega
  have hfail2 : swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
      prodIntSwitchBimod 1 2 ≠ swappedDeg0Coface1 ≫
      hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 0 := by
    intro h; have hev := congrArg (fun φ : hochschildCosimplicialTerm prodIntMon
        prodIntSwitchBimod 0 ⟶ hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 2 ↦
      intOfMod (simpToHom (φ f0) (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X)))) h
    have hl : intOfMod (simpToHom ((swappedDeg0Coface0 ≫ hochschildCosimplicialCoface prodIntMon
        prodIntSwitchBimod 1 2) f0) (((0, 1) : prodIntMon.X) ⊗ₜ[ℤ] ((0, 1) : prodIntMon.X))) =
        1 := by
      change intOfMod (simpToHom (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2
        (swappedDeg0Coface0 f0)) _) = 1; rw [cosimp_deg1_coface2]
      change intOfMod (simpToHom (swappedDeg0Coface0 f0) ((0, 1) : prodIntMon.X)) * 1 = 1
      rw [swappedDeg0Coface0_apply, hf0_1]; norm_num
    have hr := prodIntSwitch_deg0_delta_delta0_eval (swappedDeg0Coface1 f0)
    change intOfMod (simpToHom ((swappedDeg0Coface1 ≫ hochschildCosimplicialCoface prodIntMon
      prodIntSwitchBimod 1 0) f0) _) = 0 at hr; rw [hl, hr] at hev; omega
  have hfail3 : hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 ≫
      hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0 ≠
      hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 0 0 ≫
      swappedDeg0Coface1 := by
    intro h; let gFst : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 :=
      ModuleCat.ofHom (X := ℤ × ℤ) (Y := ℤ)
        { toFun := fun p ↦ p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hev := congrArg (fun φ : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 ⟶
        hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 ↦
      intOfMod (simpToHom (φ gFst) ((0, 1) : prodIntMon.X))) h
    have hl : intOfMod (simpToHom ((hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 2 ≫
        hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod 1 0) gFst)
        ((0, 1) : prodIntMon.X)) = 1 := by
      change intOfMod (simpToHom (hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod
        1 0 (hochschildCosimplicialCoface prodIntMon prodIntSwitchBimod 1 (Fin.last 2) gFst))
        ((0, 1) : prodIntMon.X)) = 1
      rw [prodIntSwitch_delta2_sigma0_apply, prodIntMon_one_apply]; change (1 : ℤ) * 1 = 1; norm_num
    have hr : intOfMod (simpToHom ((hochschildCosimplicialCodegeneracy prodIntMon prodIntSwitchBimod
        0 0 ≫ swappedDeg0Coface1) gFst) ((0, 1) : prodIntMon.X)) = 0 := by
      change intOfMod (simpToHom (swappedDeg0Coface1 (hochschildCosimplicialCodegeneracy
        prodIntMon prodIntSwitchBimod 0 0 gFst)) ((0, 1) : prodIntMon.X)) = 0
      rw [swappedDeg0Coface1_apply, cosimp_deg0_sigma0]
      change 0 * intOfMod (simpToHom gFst (η[prodIntMon.X] (1 : ℤ))) = 0; exact Int.zero_mul _
    rw [hl, hr] at hev; omega
  exact ⟨hfail1, hfail2, hfail3, A.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide),
    A.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide),
    A.δ_comp_σ_of_gt (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)⟩

/-- The `2`-cochain `(a, b) ⊗ₜ (c, d) ↦ (a * d, 0)` in
`hochschildCosimplicialTerm prodIntMon (_root_.Bimod.regular prodIntMon) 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prodIntDiagCochain2 :
    hochschildCosimplicialTerm prodIntMon (_root_.Bimod.regular prodIntMon) 2 :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun (p q : prodIntMon.X) ↦ (((p : ℤ × ℤ).1 * (q : ℤ × ℤ).2, (0 : ℤ)) : prodIntMon.X))
    (fun p₁ p₂ q ↦ _root_.Prod.ext (by
      change ((p₁ : ℤ × ℤ).1 + (p₂ : ℤ × ℤ).1) * (q : ℤ × ℤ).2 =
        (p₁ : ℤ × ℤ).1 * (q : ℤ × ℤ).2 + (p₂ : ℤ × ℤ).1 * (q : ℤ × ℤ).2; ring) rfl)
    (fun r p q ↦ _root_.Prod.ext (by
      change (r * (p : ℤ × ℤ).1) * (q : ℤ × ℤ).2 = r * ((p : ℤ × ℤ).1 * (q : ℤ × ℤ).2); ring)
      (by change (0 : ℤ) = r * 0; ring))
    (fun p q₁ q₂ ↦ _root_.Prod.ext (by
      change (p : ℤ × ℤ).1 * ((q₁ : ℤ × ℤ).2 + (q₂ : ℤ × ℤ).2) =
        (p : ℤ × ℤ).1 * (q₁ : ℤ × ℤ).2 + (p : ℤ × ℤ).1 * (q₂ : ℤ × ℤ).2; ring) rfl)
    (fun r p q ↦ _root_.Prod.ext (by
      change (p : ℤ × ℤ).1 * (r * (q : ℤ × ℤ).2) = r * ((p : ℤ × ℤ).1 * (q : ℤ × ℤ).2); ring)
      (by change (0 : ℤ) = r * 0; ring))

theorem prodIntDiagCochain2_apply (a b c d : ℤ) :
    (simpToHom prodIntDiagCochain2 (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) :
      ℤ × ℤ) = (a * d, 0) := rfl

private lemma prodInt_sigma0_delta2_eval (a b c d : ℤ) :
    (simpToHom (hochschildCosimplicialCoface prodIntMon (_root_.Bimod.regular prodIntMon) 1 2
      (hochschildCosimplicialCodegeneracy prodIntMon (_root_.Bimod.regular prodIntMon) 1 0
        prodIntDiagCochain2)) (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) : ℤ × ℤ) =
      (b * c, 0) := by
  change (simpToHom (hochschildCosimplicialCoface prodIntMon (_root_.Bimod.regular prodIntMon) 1
    (Fin.last 2) (hochschildCosimplicialCodegeneracy prodIntMon (_root_.Bimod.regular prodIntMon) 1
      0 prodIntDiagCochain2)) _ : ℤ × ℤ) = _
  rw [hochschildCosimplicialCoface_succ_last, hochschildCosimplicialCodegeneracy_succ,
    insertUnitFin_zero_zero]
  change (μ[prodIntMon.X] ((simpToHom prodIntDiagCochain2 (((η[prodIntMon.X] (1 : ℤ)) :
    prodIntMon.X) ⊗ₜ[ℤ] ((a, b) : prodIntMon.X))) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) : ℤ × ℤ) =
    (b * c, 0)
  rw [prodIntMon_one_apply, prodIntDiagCochain2_apply, prodIntMon_mul_apply]
  change (1 * b * c, 0 * d) = (b * c, 0); simp [zero_mul]

private lemma prodInt_sigma1_delta0_eval (a b c d : ℤ) :
    (simpToHom (hochschildCosimplicialCoface prodIntMon (_root_.Bimod.regular prodIntMon) 1 0
      (hochschildCosimplicialCodegeneracy prodIntMon (_root_.Bimod.regular prodIntMon) 1 1
        prodIntDiagCochain2)) (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] ((c, d) : prodIntMon.X)) : ℤ × ℤ) =
      (a * c, 0) := by
  rw [hochschildCosimplicialCoface_succ_zero, hochschildCosimplicialCodegeneracy_succ,
    splitLeftAssoc_zero]
  change (μ[prodIntMon.X] (((a, b) : prodIntMon.X) ⊗ₜ[ℤ] (simpToHom prodIntDiagCochain2
    (((c, d) : prodIntMon.X) ⊗ₜ[ℤ] (η[prodIntMon.X] (1 : ℤ))))) : ℤ × ℤ) = (a * c, 0)
  rw [prodIntMon_one_apply, prodIntDiagCochain2_apply, prodIntMon_mul_apply]
  change (a * (c * 1), b * 0) = (a * c, 0); simp [mul_zero]

/-- Refutation of the swapped third cosimplicial identity `σ^j δ^i = σ^{i-1} δ^j` (`i > j + 1`)
from Proposition 3.4 (`line 1542`) on the regular bimodule over `ℤ × ℤ` (`prodIntMon`). -/
theorem prodInt_cosimplicial_third_identity_swapped_ne :
    let B := _root_.Bimod.regular prodIntMon
    let A := hochschildCosimplicialObject prodIntMon B
    let x01 : prodIntMon.X := ((0, 1) : ℤ × ℤ)
    let x10 : prodIntMon.X := ((1, 0) : ℤ × ℤ)
    A.δ (3 : Fin 4) ≫ A.σ (0 : Fin 3) ≠ A.δ (0 : Fin 4) ≫ A.σ (2 : Fin 3) ∧
      A.δ (3 : Fin 4) ≫ A.σ (0 : Fin 3) = A.σ (0 : Fin 2) ≫ A.δ (2 : Fin 3) ∧
      A.σ (0 : Fin 2) ≫ A.δ (2 : Fin 3) ≠ A.σ (1 : Fin 2) ≫ A.δ (0 : Fin 3) ∧
      A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) = A.σ (0 : Fin 1) ≫ A.δ (1 : Fin 2) ∧
      (simpToHom ((A.δ (3 : Fin 4) ≫ A.σ (0 : Fin 3)) prodIntDiagCochain2)
        (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (1, 0) ∧
      (simpToHom ((A.δ (0 : Fin 4) ≫ A.σ (2 : Fin 3)) prodIntDiagCochain2)
        (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (0, 0) ∧
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) ≠
        SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) := by
  intro B A x01 x10; dsimp only [B, A]
  let A₀ := hochschildCosimplicialObject prodIntMon (_root_.Bimod.regular prodIntMon)
  have hσ0δ2_eval : (simpToHom ((A₀.σ (0 : Fin 2) ≫ A₀.δ (2 : Fin 3)) prodIntDiagCochain2)
      (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (1, 0) := by
    rw [cosimp_comp_apply, cosimp_sigma_apply, cosimp_delta_apply]
    exact prodInt_sigma0_delta2_eval 0 1 1 0
  have htrue3 : A₀.δ (3 : Fin 4) ≫ A₀.σ (0 : Fin 3) = A₀.σ (0 : Fin 2) ≫ A₀.δ (2 : Fin 3) :=
    A₀.δ_comp_σ_of_gt (n := 1) (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide)
  have hLHS_eval : (simpToHom ((A₀.δ (3 : Fin 4) ≫ A₀.σ (0 : Fin 3)) prodIntDiagCochain2)
      (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (1, 0) := by rw [htrue3]; exact hσ0δ2_eval
  have hσ1δ0_eval : (simpToHom ((A₀.σ (1 : Fin 2) ≫ A₀.δ (0 : Fin 3)) prodIntDiagCochain2)
      (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (0, 0) := by
    rw [cosimp_comp_apply, cosimp_sigma_apply, cosimp_delta_apply]
    exact prodInt_sigma1_delta0_eval 0 1 1 0
  have hRHS_eval : (simpToHom ((A₀.δ (0 : Fin 4) ≫ A₀.σ (2 : Fin 3)) prodIntDiagCochain2)
      (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ) = (0, 0) := by
    have htrue0 : A₀.δ (0 : Fin 4) ≫ A₀.σ (2 : Fin 3) = A₀.σ (1 : Fin 2) ≫ A₀.δ (0 : Fin 3) :=
      A₀.δ_comp_σ_of_le (n := 1) (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide)
    rw [htrue0]; exact hσ1δ0_eval
  have hne1 : A₀.δ (3 : Fin 4) ≫ A₀.σ (0 : Fin 3) ≠ A₀.δ (0 : Fin 4) ≫ A₀.σ (2 : Fin 3) := by
    intro h; have hev := congrArg (fun φ : A₀ ^⦋2⦌ ⟶ A₀ ^⦋2⦌ ↦
      (simpToHom (φ prodIntDiagCochain2) (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ)) h
    rw [hLHS_eval, hRHS_eval] at hev; have hfst := congrArg _root_.Prod.fst hev; norm_num at hfst
  have hne2 : A₀.σ (0 : Fin 2) ≫ A₀.δ (2 : Fin 3) ≠ A₀.σ (1 : Fin 2) ≫ A₀.δ (0 : Fin 3) := by
    intro h; have hev := congrArg (fun φ : A₀ ^⦋2⦌ ⟶ A₀ ^⦋2⦌ ↦
      (simpToHom (φ prodIntDiagCochain2) (x01 ⊗ₜ[ℤ] x10) : ℤ × ℤ)) h
    rw [hσ0δ2_eval, hσ1δ0_eval] at hev; have hfst := congrArg _root_.Prod.fst hev; norm_num at hfst
  exact ⟨hne1, htrue3, hne2, A₀.δ_comp_σ_of_gt (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1))
    (by decide), hLHS_eval, hRHS_eval, Simplex.delta_two_comp_sigma_zero_ne⟩

/-- Counterexample in degree `1` (`i = 2 : Fin 3`, `j = 0 : Fin 2`) for the swapped third
cosimplicial identity on the non-symmetric bimodule `prodIntSwitchBimod`. -/
theorem prodIntSwitchBimod_cosimplicial_third_identity_swapped_ne :
    let A := hochschildCosimplicialObject prodIntMon prodIntSwitchBimod
    A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) ≠ A.δ (0 : Fin 3) ≫ A.σ (1 : Fin 2) ∧
      A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) = A.σ (0 : Fin 1) ≫ A.δ (1 : Fin 2) := by
  intro A; dsimp only [A]
  let A₀ := hochschildCosimplicialObject prodIntMon prodIntSwitchBimod
  refine ⟨?_, A₀.δ_comp_σ_of_gt (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)⟩
  intro h; let gFst : hochschildCosimplicialTerm prodIntMon prodIntSwitchBimod 1 :=
    ModuleCat.ofHom (X := ℤ × ℤ) (Y := ℤ)
      { toFun := fun p ↦ p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev := congrArg (fun φ : A₀ ^⦋1⦌ ⟶ A₀ ^⦋1⦌ ↦
    intOfMod (simpToHom (φ gFst) ((0, 1) : prodIntMon.X))) h
  have hl : intOfMod (simpToHom ((A₀.δ (2 : Fin 3) ≫ A₀.σ (0 : Fin 2)) gFst)
      ((0, 1) : prodIntMon.X)) = 1 := by
    rw [cosimp_comp_apply, cosimp_delta_apply, cosimp_sigma_apply]
    exact prodIntSwitch_delta2_sigma0_apply gFst 0 1
  have hr : intOfMod (simpToHom ((A₀.δ (0 : Fin 3) ≫ A₀.σ (1 : Fin 2)) gFst)
      ((0, 1) : prodIntMon.X)) = 0 := by
    rw [cosimp_comp_apply, cosimp_delta_apply, cosimp_sigma_apply]
    exact prodIntSwitch_delta0_sigma1_apply gFst 0 1
  rw [hl, hr] at hev; omega

/-- Counterexample in degree `1` (`i = 2 : Fin 3`, `j = 0 : Fin 2`) for the swapped third
cosimplicial identity on the noncommutative ring `matrixTwoIntMon` with its regular bimodule. -/
theorem matrixTwoInt_cosimplicial_third_identity_swapped_ne :
    let B := _root_.Bimod.regular matrixTwoIntMon
    let A := hochschildCosimplicialObject matrixTwoIntMon B
    A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) ≠ A.δ (0 : Fin 3) ≫ A.σ (1 : Fin 2) ∧
      A.δ (2 : Fin 3) ≫ A.σ (0 : Fin 2) = A.σ (0 : Fin 1) ≫ A.δ (1 : Fin 2) := by
  intro B A; dsimp only [B, A]; let B₀ := _root_.Bimod.regular matrixTwoIntMon
  let A₀ := hochschildCosimplicialObject matrixTwoIntMon B₀
  refine ⟨?_, A₀.δ_comp_σ_of_gt (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)⟩
  intro h; let gRight : hochschildCosimplicialTerm matrixTwoIntMon B₀ 1 :=
    ModuleCat.ofHom (X := Mat2Z) (Y := Mat2Z)
      { toFun := fun m ↦ m * matE12, map_add' := fun x y ↦ add_mul x y matE12,
        map_smul' := fun r x ↦ smul_mul_assoc r x matE12 }
  have hev := congrArg (fun φ : A₀ ^⦋1⦌ ⟶ A₀ ^⦋1⦌ ↦
    (simpToHom (φ gRight) (matE21 : matrixTwoIntMon.X) : Mat2Z) 0 0) h
  have hl : (simpToHom ((A₀.δ (2 : Fin 3) ≫ A₀.σ (0 : Fin 2)) gRight) (matE21 : matrixTwoIntMon.X)
      : Mat2Z) 0 0 = 1 := by
    rw [cosimp_comp_apply, cosimp_delta_apply, cosimp_sigma_apply,
      hochschildCosimplicialCodegeneracy_succ]
    change (simpToHom (hochschildCosimplicialCoface matrixTwoIntMon B₀ 1 (Fin.last 2) gRight)
      (insertUnitFin matrixTwoIntMon.X 0 0 (matE21 : matrixTwoIntMon.X)) : Mat2Z) 0 0 = 1
    rw [hochschildCosimplicialCoface_succ_last, insertUnitFin_zero_zero]
    change (((1 : Mat2Z) * matE12) * matE21) 0 0 = 1; simp [matE12, matE21, Matrix.mul_apply]
  have hr : (simpToHom ((A₀.δ (0 : Fin 3) ≫ A₀.σ (1 : Fin 2)) gRight) (matE21 : matrixTwoIntMon.X)
      : Mat2Z) 0 0 = 0 := by
    rw [cosimp_comp_apply, cosimp_delta_apply, cosimp_sigma_apply,
      hochschildCosimplicialCodegeneracy_succ, hochschildCosimplicialCoface_succ_zero,
      splitLeftAssoc_zero, insertUnitFin_zero_one]
    change (matE21 * ((1 : Mat2Z) * matE12)) 0 0 = 0; simp [matE12, matE21, Matrix.mul_apply]
  rw [hl, hr] at hev; omega

end ProdIntCounterexamples

end Papers.arxiv_2201_09401
