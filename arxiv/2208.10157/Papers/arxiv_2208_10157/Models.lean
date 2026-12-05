module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LowDimSolvable
public import Papers.arxiv_2208_10157.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stem Nilpotent Model Lie Algebras `L_{4,3}`, `L_{5,5}`, `L_{5,6}`, and `L_{5,7}`

This module constructs the canonical $4$- and $5$-dimensional stem nilpotent Lie algebras appearing
in the main classification theorems of A. Shamsaki and P. Niroomand (`arXiv:2208.10157v1`):

1. **`L43 R` ($L_{4,3}$)**:
   The $4$-dimensional filiform Lie algebra $\langle x_1, x_2, x_3, x_4 \mid [x_1, x_2] = x_3,
   [x_1, x_3] = x_4 \rangle$, together with its Lie algebra equivalence `L43.equivEngel` to
   `LieAlgebra.Engel R`, stemness, central quotient isomorphism to `HeisenbergLieAlg K 1`,
   `schurDeficiency K (L43 K) = 1`, and `L43.violates_eq_2_4` witnessing that the intermediate
   inequality `(2.4)` in the paper's proof of Proposition 2.3 fails on `L43 K` (`3 > 2`).
2. **`L55 R`, `L56 R`, `L57 R` ($L_{5,5}, L_{5,6}, L_{5,7}$)**:
   The three $5$-dimensional stem nilpotent Lie algebras of deficiency $t(L) = 2$, their structural
   invariants ($\dim(L/Z(L)) = 4$, $d(L/Z(L)) \in \{3, 2, 2\}$, $\dim L^2 \in \{2, 3, 3\}$), and
   pairwise non-isomorphism of `L55 K × AbelianLieAlg K k`, `L56 K × AbelianLieAlg K k`, and
   `L57 K × AbelianLieAlg K k` over any field $K$ (distinguishing `L56` and `L57` via the
   centralizer dimension of $L^2$).

## Main declarations

* `Papers.arxiv_2208_10157.L43`, `Papers.arxiv_2208_10157.L43.equivEngel`,
  `Papers.arxiv_2208_10157.L43.schurDeficiency_eq_one`,
  `Papers.arxiv_2208_10157.L43.violates_eq_2_4`.
* `Papers.arxiv_2208_10157.L55`, `Papers.arxiv_2208_10157.L56`,
  `Papers.arxiv_2208_10157.L57`,
  `Papers.arxiv_2208_10157.L55.schurDeficiency_eq_two`,
  `Papers.arxiv_2208_10157.L56.schurDeficiency_eq_two`,
  `Papers.arxiv_2208_10157.L57.schurDeficiency_eq_two`,
  `Papers.arxiv_2208_10157.isEmpty_lieEquiv_l55_l56_prod`,
  `Papers.arxiv_2208_10157.isEmpty_lieEquiv_l55_l57_prod`,
  `Papers.arxiv_2208_10157.isEmpty_lieEquiv_l56_l57_prod`.

## Source correspondence

* `main.tex` (`arXiv:2208.10157v1`), lines 96, 98--100, 169--173,
  and 292.

## Formalization Notes

* `L43.violates_eq_2_4` records a formal counterexample on $L_{4,3}$ to the intermediate proof
  inequality `(2.4)` (`main.tex`, line 292); Proposition 2.3 itself holds unconditionally via
  `finrank_derived_sub_one_le_schurDeficiency`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra PaperLib.LieAlgebra

private lemma mkQ_eq_zero_iff_mem' {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} {x : L} :
    I.mkQ x = 0 ↔ x ∈ I := by
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker]

private lemma derivedSeries_one_eq_lcs_one' {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

private noncomputable def quotEquivOfSurjectiveEqKer' {R M N : Type*} [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]
    (I : LieIdeal R M) (π : M →ₗ⁅R⁆ N) (hsurj : Function.Surjective π) (hker : π.ker = I) :
    (M ⧸ I) ≃ₗ⁅R⁆ N := by
  have hle : I.toSubmodule ≤ LinearMap.ker π.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact LieHom.mem_ker.mp (hker ▸ hx)
  let g : (M ⧸ I) →ₗ[R] N := I.toSubmodule.liftQ π.toLinearMap hle
  have hg_mk : ∀ x : M, g (I.mkQ x) = π x := fun _ ↦ rfl
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    have hπx : x ∈ π.ker := LieHom.mem_ker.mpr hq
    rw [hker] at hπx
    exact mkQ_eq_zero_iff_mem'.mpr hπx
  have hsurj_g : Function.Surjective g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨I.mkQ x, rfl⟩
  let eLin : (M ⧸ I) ≃ₗ[R] N := LinearEquiv.ofBijective g ⟨hinj, hsurj_g⟩
  exact
    { eLin with
      map_lie' := fun {q₁ q₂} ↦ by
        obtain ⟨x₁, rfl⟩ := I.surjective_mkQ q₁
        obtain ⟨x₂, rfl⟩ := I.surjective_mkQ q₂
        change g ⁅I.mkQ x₁, I.mkQ x₂⁆ = ⁅g (I.mkQ x₁), g (I.mkQ x₂)⁆
        rw [← I.mkQ.map_lie x₁ x₂, hg_mk, hg_mk, hg_mk, π.map_lie] }

private lemma finrank_eq_of_surjective_ker_bot {K V : Type*} {n : ℕ} [Field K]
    [AddCommGroup V] [Module K V] (f : V →ₗ[K] (Fin n → K))
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    Module.finrank K V = n := by
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-! ### 1. The 4-Dimensional Stem Filiform Lie Algebra `L_{4,3}` -/

/-- **The 4-dimensional stem nilpotent Lie algebra $L_{4,3}$** (`main.tex`, line 96):
$\langle x_1, x_2, x_3, x_4 \mid [x_1, x_2] = x_3,\; [x_1, x_3] = x_4 \rangle$. -/
@[ext]
structure L43 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3 = [x_1, x_2]$. -/
  x3 : R
  /-- Coordinate along $x_4 = [x_1, x_3]$. -/
  x4 : R

namespace L43

/-- Coordinate bijection `L43 R ≃ (R × R) × (R × R)`. -/
@[expose] def toProdEquiv (R : Type*) : L43 R ≃ (R × R) × (R × R) where
  toFun u := ((u.x1, u.x2), (u.x3, u.x4))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L43 R`. -/
instance instAddCommGroup : AddCommGroup (L43 R) :=
  (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L43 R`. -/
instance instModule : Module R (L43 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L43 R ≃+ (R × R) × (R × R)).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L43 R ≃ₗ[R] ((R × R) × (R × R))`. -/
def toProdLinearEquiv : L43 R ≃ₗ[R] (R × R) × (R × R) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L43 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L43 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

/-- `L43 R` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (L43 R) :=
  Module.Free.of_equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L43 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L43 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L43 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L43 R).x4 = 0 := rfl
@[simp] theorem add_x1 (a b : L43 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L43 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L43 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L43 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem neg_x1 (a : L43 R) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : L43 R) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : L43 R) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : L43 R) : (-a).x4 = -a.x4 := rfl
@[simp] theorem sub_x1 (a b : L43 R) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : L43 R) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : L43 R) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : L43 R) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem smul_x1 (r : R) (a : L43 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L43 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L43 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L43 R) : (r • a).x4 = r * a.x4 := rfl

/-- Lie ring structure on `L43 R` with `[x₁, x₂] = x₃` and `[x₁, x₃] = x₄`. -/
instance instLieRing : LieRing (L43 R) where
  bracket a b := ⟨0, 0, a.x1 * b.x2 - b.x1 * a.x2, a.x1 * b.x3 - b.x1 * a.x3⟩
  add_lie a b c := L43.ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  lie_add a b c := L43.ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L43.ext (by simp) (by simp) (by simp) (by simp; ring)

@[simp] theorem lie_x1 (a b : L43 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L43 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L43 R) : ⁅a, b⁆.x3 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x4 (a b : L43 R) : ⁅a, b⁆.x4 = a.x1 * b.x3 - b.x1 * a.x3 := rfl

/-- `R`-Lie algebra structure on `L43 R`. -/
instance instLieAlgebra : LieAlgebra R (L43 R) where
  lie_smul r a b := L43.ext (by simp) (by simp) (by simp; ring) (by simp; ring)

variable (R) in
/-- Canonical isomorphism between `L43 R` and `LieAlgebra.Engel R`. -/
def equivEngel : L43 R ≃ₗ⁅R⁆ LieAlgebra.Engel R where
  toFun u := ⟨u.x4, -u.x3, u.x2, u.x1⟩
  invFun v := ⟨v.c4, v.c3, -v.c2, v.c1⟩
  map_add' a b := by ext <;> simp; ring
  map_smul' r a := by ext <;> simp
  map_lie' {a b} := by ext <;> simp <;> ring
  left_inv u := by ext <;> simp
  right_inv v := by ext <;> simp

/-- `L43 R` is nilpotent (of class at most `3`). -/
instance instIsNilpotent : LieRing.IsNilpotent (L43 R) :=
  (equivEngel R).nilpotent_iff_equiv_nilpotent.mpr inferInstance

end Ring

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, `L43 K` has dimension `4`. -/
@[simp]
theorem finrank_eq : Module.finrank K (L43 K) = 4 := by
  rw [(toProdLinearEquiv K).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

/-- Characterization of `derivedSeries K (L43 K) 1`. -/
theorem mem_derivedSeries_one_iff (u : L43 K) :
    u ∈ derivedSeries K (L43 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
  rw [derivedSeries_one_eq_lcs_one', ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · rintro ⟨h1, h2⟩
    have heq : u = u.x3 • ⁅(⟨1, 0, 0, 0⟩ : L43 K), ⟨0, 1, 0, 0⟩⁆ +
        u.x4 • ⁅(⟨1, 0, 0, 0⟩ : L43 K), ⟨0, 0, 1, 0⟩⁆ := by
      ext <;> simp [h1, h2]
    rw [heq]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))

/-- `derivedSeries K (L43 K) 1` has dimension `2`. -/
@[simp]
theorem finrank_derived_eq : Module.finrank K (derivedSeries K (L43 K) 1) = 2 := by
  let e : derivedSeries K (L43 K) 1 ≃ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x3, u.1.x4)
      invFun := fun p ↦ ⟨⟨0, 0, p.1, p.2⟩, (mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2⟩ := (mem_derivedSeries_one_iff K u.1).mp u.2
        exact Subtype.ext (L43.ext h1.symm h2.symm rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Characterization of `center K (L43 K)`. -/
theorem mem_center_iff (u : L43 K) :
    u ∈ center K (L43 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hu
    have h1 := hu ⟨1, 0, 0, 0⟩
    have h2 := hu ⟨0, 1, 0, 0⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg x3 h2; simpa using this
    · have := congrArg x3 h1; simpa using this
    · have := congrArg x4 h1; simpa using this
  · rintro ⟨h1, h2, h3⟩ v
    ext <;> simp [h1, h2, h3]

/-- `center K (L43 K)` has dimension `1`. -/
@[simp]
theorem finrank_center_eq : Module.finrank K (center K (L43 K)) = 1 := by
  let e : center K (L43 K) ≃ₗ[K] K :=
    { toFun := fun u ↦ u.1.x4
      invFun := fun c ↦ ⟨⟨0, 0, 0, c⟩, (mem_center_iff K _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3⟩ := (mem_center_iff K u.1).mp u.2
        ext <;> simp [h1, h2, h3]
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- `L43 K` is a stem Lie algebra (`center ≤ derivedSeries 1`). -/
instance instIsStem : IsStem K (L43 K) where
  center_le_derived u hu := by
    obtain ⟨h1, h2, -⟩ := (mem_center_iff K u).mp hu
    exact (mem_derivedSeries_one_iff K u).mpr ⟨h1, h2⟩

/-- Central quotient `L43 K ⧸ center K (L43 K)` is isomorphic to `HeisenbergLieAlg K 1`. -/
noncomputable def quotientCenterEquiv :
    (L43 K ⧸ center K (L43 K)) ≃ₗ⁅K⁆ HeisenbergLieAlg K 1 := by
  let π : L43 K →ₗ⁅K⁆ HeisenbergLieAlg K 1 :=
    { toFun := fun u ↦ ⟨![u.x1, u.x2], u.x3⟩
      map_add' := fun a b ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      map_smul' := fun r a ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
      map_lie' := fun {a b} ↦ by
        ext i
        · fin_cases i <;> rfl
        · simp [SymplecticHeisenbergLie.sympForm_def, mul_comm b.x1 a.x2] }
  have hsurj : Function.Surjective π := fun h ↦
    ⟨⟨h.vec 0, h.vec 1, h.centerCoord, 0⟩, by
      ext i
      · fin_cases i <;> rfl
      · rfl⟩
  have hker : π.ker = center K (L43 K) := by
    ext u
    rw [LieHom.mem_ker, mem_center_iff K]
    constructor
    · intro hp
      exact ⟨congrFun (congrArg SymplecticHeisenbergLie.vec hp) 0,
        congrFun (congrArg SymplecticHeisenbergLie.vec hp) 1,
        congrArg SymplecticHeisenbergLie.centerCoord hp⟩
    · rintro ⟨h1, h2, h3⟩
      ext i
      · fin_cases i <;> simp [π, h1, h2]
      · simp [π, h3]
  exact quotEquivOfSurjectiveEqKer' (center K (L43 K)) π hsurj hker

/-- `L43 K ⧸ center K (L43 K)` has dimension `3`. -/
@[simp]
theorem finrank_quotient_center_eq :
    Module.finrank K (L43 K ⧸ center K (L43 K)) = 3 :=
  (quotientCenterEquiv K).toLinearEquiv.finrank_eq.trans (finrank_heisenbergLieAlg K 1)

/-- `minGen K (L43 K ⧸ center K (L43 K)) = 2`. -/
@[simp]
theorem minGen_quotient_center_eq :
    minGen K (L43 K ⧸ center K (L43 K)) = 2 := by
  have hnil : LieRing.IsNilpotent (HeisenbergLieAlg K 1) := isNilpotent_heisenbergLieAlg K 1
  rw [minGen_congr (quotientCenterEquiv K)]
  have hb := @minGen_eq_finrank_sub_finrank_derived K _ (HeisenbergLieAlg K 1) _ _ _ hnil
  rw [hb, finrank_heisenbergLieAlg K 1, finrank_derived_heisenbergLieAlg K le_rfl]

/-- `schurDeficiency K (L43 K) = 1`. -/
@[simp]
theorem schurDeficiency_eq_one : schurDeficiency K (L43 K) = 1 := by
  rw [schurDeficiency_def, minGen_quotient_center_eq, finrank_derived_eq,
    finrank_quotient_center_eq]

/-- **Counterexample to intermediate display `(2.4)` (`main.tex`, line 292)**: on `L = L43 K`,
`finrank K (L ⧸ center K L) = 3`, whereas
`d * finrank K L² - d * (finrank K (L² ⊓ Z(L)) - 1) - finrank K (L ⧸ Z₂(L)) = 2`, so the stated
intermediate upper bound `(2.4)` fails strictly (`¬ (3 ≤ 2)`). -/
theorem violates_eq_2_4 :
    let L := L43 K
    let d := minGen K (L ⧸ center K L)
    let Z₂ : LieIdeal K L := (⊥ : LieIdeal K L).ucs 2
    ¬ (Module.finrank K (L ⧸ center K L) ≤
      d * Module.finrank K (derivedSeries K L 1) -
        d * (Module.finrank K ↥(derivedSeries K L 1 ⊓ center K L) - 1) -
        Module.finrank K (L ⧸ Z₂)) := by
  intro L d Z₂
  have hZ2_iff : ∀ u : L43 K, u ∈ Z₂ ↔ u.x1 = 0 ∧ u.x2 = 0 := by
    intro u
    change u ∈ ((⊥ : LieIdeal K (L43 K)).ucs 1).normalizer ↔ u.x1 = 0 ∧ u.x2 = 0
    rw [LieSubmodule.ucs_bot_one, LieSubmodule.mem_normalizer]
    constructor
    · intro hu
      have h1 := (mem_center_iff K _).mp (hu ⟨1, 0, 0, 0⟩)
      have h2 := (mem_center_iff K _).mp (hu ⟨0, 1, 0, 0⟩)
      exact ⟨by simpa using h2.2.2, by simpa using h1.2.2⟩
    · rintro ⟨h1, h2⟩ v
      rw [mem_center_iff K]
      simp [h1, h2]
  have hZ2_eq : Z₂.toSubmodule = (derivedSeries K (L43 K) 1).toSubmodule := by
    ext u
    exact (hZ2_iff u).trans (mem_derivedSeries_one_iff K u).symm
  have hfrZ2 : Module.finrank K Z₂.toSubmodule = 2 := by
    rw [hZ2_eq]
    exact finrank_derived_eq K
  have hfrQZ2 : Module.finrank K (L43 K ⧸ Z₂) = 2 := by
    have hrn := Submodule.finrank_quotient_add_finrank Z₂.toSubmodule
    have hq : Module.finrank K (L43 K ⧸ Z₂.toSubmodule) = Module.finrank K (L43 K ⧸ Z₂) := rfl
    rw [hq, hfrZ2, finrank_eq K] at hrn
    omega
  have hinf : derivedSeries K (L43 K) 1 ⊓ center K (L43 K) = center K (L43 K) :=
    inf_eq_right.mpr IsStem.center_le_derived
  have hfrInf : Module.finrank K ↥(derivedSeries K (L43 K) 1 ⊓ center K (L43 K)) = 1 := by
    rw [hinf]
    exact finrank_center_eq K
  change ¬ (Module.finrank K (L43 K ⧸ center K (L43 K)) ≤
    minGen K (L43 K ⧸ center K (L43 K)) * Module.finrank K (derivedSeries K (L43 K) 1) -
      minGen K (L43 K ⧸ center K (L43 K)) *
        (Module.finrank K ↥(derivedSeries K (L43 K) 1 ⊓ center K (L43 K)) - 1) -
      Module.finrank K (L43 K ⧸ Z₂))
  rw [finrank_quotient_center_eq K, minGen_quotient_center_eq K, finrank_derived_eq K,
    hfrInf, hfrQZ2]
  omega

end Field

end L43

/-! ### 2. The Three 5-Dimensional Stem Lie Algebras `L_{5,5}`, `L_{5,6}`, and `L_{5,7}` -/

/-- **The 5-dimensional stem nilpotent Lie algebra $L_{5,5}$** (`main.tex`, line 98):
$\langle x_1, x_2, x_3, x_4, x_5 \mid [x_1, x_2] = x_3,\; [x_1, x_3] = [x_2, x_4] = x_5 \rangle$. -/
@[ext]
structure L55 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3 = [x_1, x_2]$. -/
  x3 : R
  /-- Coordinate along $x_4$. -/
  x4 : R
  /-- Coordinate along $x_5 = [x_1, x_3] = [x_2, x_4]$. -/
  x5 : R

namespace L55

/-- Coordinate bijection `L55 R ≃ (R × R) × (R × (R × R))`. -/
@[expose] def toProdEquiv (R : Type*) : L55 R ≃ (R × R) × (R × (R × R)) where
  toFun u := ((u.x1, u.x2), (u.x3, (u.x4, u.x5)))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L55 R`. -/
instance instAddCommGroup : AddCommGroup (L55 R) :=
  (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L55 R`. -/
instance instModule : Module R (L55 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L55 R ≃+ (R × R) × (R × (R × R))).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L55 R ≃ₗ[R] (R × R) × (R × (R × R))`. -/
def toProdLinearEquiv : L55 R ≃ₗ[R] (R × R) × (R × (R × R)) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L55 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L55 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

/-- `L55 R` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (L55 R) :=
  Module.Free.of_equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L55 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L55 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L55 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L55 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : L55 R).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : L55 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L55 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L55 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L55 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : L55 R) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem smul_x1 (r : R) (a : L55 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L55 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L55 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L55 R) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : L55 R) : (r • a).x5 = r * a.x5 := rfl

/-- Lie ring structure on `L55 R`. -/
instance instLieRing : LieRing (L55 R) where
  bracket a b :=
    ⟨0, 0, a.x1 * b.x2 - b.x1 * a.x2, 0,
      (a.x1 * b.x3 - b.x1 * a.x3) + (a.x2 * b.x4 - b.x2 * a.x4)⟩
  add_lie a b c := L55.ext (by simp) (by simp) (by simp; ring) (by simp) (by simp; ring)
  lie_add a b c := L55.ext (by simp) (by simp) (by simp; ring) (by simp) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L55.ext (by simp) (by simp) (by simp) (by simp) (by simp; ring)

@[simp] theorem lie_x1 (a b : L55 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L55 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L55 R) : ⁅a, b⁆.x3 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x4 (a b : L55 R) : ⁅a, b⁆.x4 = 0 := rfl
@[simp] theorem lie_x5 (a b : L55 R) :
    ⁅a, b⁆.x5 = (a.x1 * b.x3 - b.x1 * a.x3) + (a.x2 * b.x4 - b.x2 * a.x4) := rfl

/-- `R`-Lie algebra structure on `L55 R`. -/
instance instLieAlgebra : LieAlgebra R (L55 R) where
  lie_smul r a b := L55.ext (by simp) (by simp) (by simp; ring) (by simp) (by simp; ring)

/-- `L55 R` is nilpotent (of class at most `3`). -/
instance instIsNilpotent : LieRing.IsNilpotent (L55 R) := by
  refine (LieModule.isNilpotent_iff R (L55 R) (L55 R)).mpr ⟨3, ?_⟩
  have hlcs1 : ∀ u ∈ LieModule.lowerCentralSeries R (L55 R) (L55 R) 1,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x4 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L55 R) (L55 R) 1).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hlcs2 : ∀ u ∈ LieModule.lowerCentralSeries R (L55 R) (L55 R) 2,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L55 R) (L55 R) 2).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2, _⟩ := hlcs1 b hb
      simp [h1, h2]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  obtain ⟨h1, h2, h3, h4⟩ := hlcs2 b hb
  ext <;> simp [h1, h2, h3, h4]

end Ring

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, `L55 K` has dimension `5`. -/
@[simp]
theorem finrank_eq : Module.finrank K (L55 K) = 5 := by
  rw [(toProdLinearEquiv K).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

/-- Characterization of `derivedSeries K (L55 K) 1`. -/
theorem mem_derivedSeries_one_iff (u : L55 K) :
    u ∈ derivedSeries K (L55 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x4 = 0 := by
  rw [derivedSeries_one_eq_lcs_one', ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · rintro ⟨h1, h2, h4⟩
    have heq : u = u.x3 • ⁅(⟨1, 0, 0, 0, 0⟩ : L55 K), ⟨0, 1, 0, 0, 0⟩⁆ +
        u.x5 • ⁅(⟨1, 0, 0, 0, 0⟩ : L55 K), ⟨0, 0, 1, 0, 0⟩⁆ := by
      ext <;> simp [h1, h2, h4]
    rw [heq]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))

/-- `derivedSeries K (L55 K) 1` has dimension `2`. -/
@[simp]
theorem finrank_derived_eq : Module.finrank K (derivedSeries K (L55 K) 1) = 2 := by
  let f : derivedSeries K (L55 K) 1 →ₗ[K] K × K :=
    { toFun := fun u ↦ (u.1.x3, u.1.x5)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f :=
    ⟨fun a b h ↦ by
      obtain ⟨ha1, ha2, ha4⟩ := (mem_derivedSeries_one_iff K a.1).mp a.2
      obtain ⟨hb1, hb2, hb4⟩ := (mem_derivedSeries_one_iff K b.1).mp b.2
      exact Subtype.ext (L55.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
        (congrArg Prod.fst h) (ha4.trans hb4.symm) (congrArg Prod.snd h)),
     fun ⟨c, d⟩ ↦ ⟨⟨⟨0, 0, c, 0, d⟩, (mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl, rfl⟩⟩, rfl⟩⟩
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Characterization of `center K (L55 K)`. -/
theorem mem_center_iff (u : L55 K) :
    u ∈ center K (L55 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
  refine ⟨fun hu ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ v ↦ by ext <;> simp [h1, h2, h3, h4]⟩
  · simpa using congrArg x3 (hu ⟨0, 1, 0, 0, 0⟩)
  · simpa using congrArg x3 (hu ⟨1, 0, 0, 0, 0⟩)
  · simpa using congrArg x5 (hu ⟨1, 0, 0, 0, 0⟩)
  · simpa using congrArg x5 (hu ⟨0, 1, 0, 0, 0⟩)

/-- `center K (L55 K)` has dimension `1`. -/
@[simp]
theorem finrank_center_eq : Module.finrank K (center K (L55 K)) = 1 := by
  let e : center K (L55 K) ≃ₗ[K] K :=
    { toFun := fun u ↦ u.1.x5
      invFun := fun c ↦ ⟨⟨0, 0, 0, 0, c⟩, (mem_center_iff K _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := (mem_center_iff K u.1).mp u.2
        ext <;> simp [h1, h2, h3, h4]
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- `L55 K` is a stem Lie algebra. -/
instance instIsStem : IsStem K (L55 K) where
  center_le_derived u hu := by
    obtain ⟨h1, h2, -, h4⟩ := (mem_center_iff K u).mp hu
    exact (mem_derivedSeries_one_iff K u).mpr ⟨h1, h2, h4⟩

/-- Central quotient `L55 K ⧸ center K (L55 K)` is isomorphic to
`HeisenbergLieAlg K 1 × AbelianLieAlg K 1`. -/
noncomputable def quotientCenterEquiv :
    (L55 K ⧸ center K (L55 K)) ≃ₗ⁅K⁆ HeisenbergLieAlg K 1 × AbelianLieAlg K 1 := by
  let π : L55 K →ₗ⁅K⁆ HeisenbergLieAlg K 1 × AbelianLieAlg K 1 :=
    { toFun := fun u ↦ (⟨![u.x1, u.x2], u.x3⟩, ⟨![u.x4]⟩)
      map_add' := fun a b ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
        · fin_cases i; rfl
      map_smul' := fun r a ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
        · fin_cases i; rfl
      map_lie' := fun {a b} ↦ by
        ext i
        · fin_cases i <;> rfl
        · simp [SymplecticHeisenbergLie.sympForm_def, mul_comm b.x1 a.x2]
        · fin_cases i; rfl }
  have hsurj : Function.Surjective π := fun ⟨h, w⟩ ↦
    ⟨⟨h.vec 0, h.vec 1, h.centerCoord, w.val 0, 0⟩, by
      ext i
      · fin_cases i <;> rfl
      · rfl
      · fin_cases i; rfl⟩
  have hker : π.ker = center K (L55 K) := by
    ext u
    rw [LieHom.mem_ker, mem_center_iff K]
    constructor
    · intro hp
      exact ⟨congrFun (congrArg (fun p ↦ p.1.vec) hp) 0,
        congrFun (congrArg (fun p ↦ p.1.vec) hp) 1,
        congrArg (fun p ↦ p.1.centerCoord) hp,
        congrFun (congrArg (fun p ↦ p.2.val) hp) 0⟩
    · rintro ⟨h1, h2, h3, h4⟩
      ext i
      · fin_cases i <;> simp [π, h1, h2]
      · simp [π, h3]
      · fin_cases i; simp [π, h4]
  exact quotEquivOfSurjectiveEqKer' (center K (L55 K)) π hsurj hker

/-- `L55 K ⧸ center K (L55 K)` has dimension `4`. -/
@[simp]
theorem finrank_quotient_center_eq :
    Module.finrank K (L55 K ⧸ center K (L55 K)) = 4 := by
  have hfdA : FiniteDimensional K (AbelianLieAlg K 1) := moduleFinite_abelianLieAlg K 1
  rw [(quotientCenterEquiv K).toLinearEquiv.finrank_eq, Module.finrank_prod,
    finrank_heisenbergLieAlg K 1, finrank_abelianLieAlg K 1]

/-- `minGen K (L55 K ⧸ center K (L55 K)) = 3`. -/
@[simp]
theorem minGen_quotient_center_eq :
    minGen K (L55 K ⧸ center K (L55 K)) = 3 := by
  have hfdA : FiniteDimensional K (AbelianLieAlg K 1) := moduleFinite_abelianLieAlg K 1
  have hnilH : LieRing.IsNilpotent (HeisenbergLieAlg K 1) := isNilpotent_heisenbergLieAlg K 1
  have hnilP : LieRing.IsNilpotent (HeisenbergLieAlg K 1 × AbelianLieAlg K 1) :=
    @isNilpotent_prod K (HeisenbergLieAlg K 1) (AbelianLieAlg K 1) _ _ _ _ _ hnilH inferInstance
  rw [minGen_congr (quotientCenterEquiv K)]
  have hb := @minGen_eq_finrank_sub_finrank_derived K _
    (HeisenbergLieAlg K 1 × AbelianLieAlg K 1) _ _ _ hnilP
  rw [hb, Module.finrank_prod, finrank_heisenbergLieAlg K 1, finrank_abelianLieAlg K 1,
    finrank_derived_prod_abelian, finrank_derived_heisenbergLieAlg K le_rfl]

/-- `schurDeficiency K (L55 K) = 2`. -/
@[simp]
theorem schurDeficiency_eq_two : schurDeficiency K (L55 K) = 2 := by
  rw [schurDeficiency_def, minGen_quotient_center_eq, finrank_derived_eq,
    finrank_quotient_center_eq]

end Field

end L55

/-- **The 5-dimensional stem nilpotent Lie algebra $L_{5,6}$** (`main.tex`, line 99):
$\langle x_1, x_2, x_3, x_4, x_5 \mid [x_1, x_2] = x_3,\; [x_1, x_3] = x_4,\;
[x_1, x_4] = [x_2, x_3] = x_5 \rangle$. -/
@[ext]
structure L56 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3 = [x_1, x_2]$. -/
  x3 : R
  /-- Coordinate along $x_4 = [x_1, x_3]$. -/
  x4 : R
  /-- Coordinate along $x_5 = [x_1, x_4] = [x_2, x_3]$. -/
  x5 : R

namespace L56

/-- Coordinate bijection `L56 R ≃ (R × R) × (R × (R × R))`. -/
@[expose] def toProdEquiv (R : Type*) : L56 R ≃ (R × R) × (R × (R × R)) where
  toFun u := ((u.x1, u.x2), (u.x3, (u.x4, u.x5)))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L56 R`. -/
instance instAddCommGroup : AddCommGroup (L56 R) :=
  (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L56 R`. -/
instance instModule : Module R (L56 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L56 R ≃+ (R × R) × (R × (R × R))).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L56 R ≃ₗ[R] (R × R) × (R × (R × R))`. -/
def toProdLinearEquiv : L56 R ≃ₗ[R] (R × R) × (R × (R × R)) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L56 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L56 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

/-- `L56 R` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (L56 R) :=
  Module.Free.of_equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L56 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L56 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L56 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L56 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : L56 R).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : L56 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L56 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L56 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L56 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : L56 R) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem smul_x1 (r : R) (a : L56 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L56 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L56 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L56 R) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : L56 R) : (r • a).x5 = r * a.x5 := rfl

/-- Lie ring structure on `L56 R`. -/
instance instLieRing : LieRing (L56 R) where
  bracket a b :=
    ⟨0, 0, a.x1 * b.x2 - b.x1 * a.x2, a.x1 * b.x3 - b.x1 * a.x3,
      (a.x1 * b.x4 - b.x1 * a.x4) + (a.x2 * b.x3 - b.x2 * a.x3)⟩
  add_lie a b c := L56.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_add a b c := L56.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L56.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)

@[simp] theorem lie_x1 (a b : L56 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L56 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L56 R) : ⁅a, b⁆.x3 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x4 (a b : L56 R) : ⁅a, b⁆.x4 = a.x1 * b.x3 - b.x1 * a.x3 := rfl
@[simp] theorem lie_x5 (a b : L56 R) :
    ⁅a, b⁆.x5 = (a.x1 * b.x4 - b.x1 * a.x4) + (a.x2 * b.x3 - b.x2 * a.x3) := rfl

/-- `R`-Lie algebra structure on `L56 R`. -/
instance instLieAlgebra : LieAlgebra R (L56 R) where
  lie_smul r a b := L56.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)

/-- `L56 R` is nilpotent (of class at most `4`). -/
instance instIsNilpotent : LieRing.IsNilpotent (L56 R) := by
  refine (LieModule.isNilpotent_iff R (L56 R) (L56 R)).mpr ⟨4, ?_⟩
  have hlcs1 : ∀ u ∈ LieModule.lowerCentralSeries R (L56 R) (L56 R) 1,
      u.x1 = 0 ∧ u.x2 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L56 R) (L56 R) 1).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hlcs2 : ∀ u ∈ LieModule.lowerCentralSeries R (L56 R) (L56 R) 2,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L56 R) (L56 R) 2).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := hlcs1 b hb
      simp [h1, h2]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hlcs3 : ∀ u ∈ LieModule.lowerCentralSeries R (L56 R) (L56 R) 3,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L56 R) (L56 R) 3).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hlcs2 b hb
      simp [h1, h2, h3]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  obtain ⟨h1, h2, h3, h4⟩ := hlcs3 b hb
  ext <;> simp [h1, h2, h3, h4]

end Ring

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, `L56 K` has dimension `5`. -/
@[simp]
theorem finrank_eq : Module.finrank K (L56 K) = 5 := by
  rw [(toProdLinearEquiv K).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

/-- Characterization of `derivedSeries K (L56 K) 1`. -/
theorem mem_derivedSeries_one_iff (u : L56 K) :
    u ∈ derivedSeries K (L56 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
  rw [derivedSeries_one_eq_lcs_one', ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · rintro ⟨h1, h2⟩
    have heq : u = u.x3 • ⁅(⟨1, 0, 0, 0, 0⟩ : L56 K), ⟨0, 1, 0, 0, 0⟩⁆ +
        u.x4 • ⁅(⟨1, 0, 0, 0, 0⟩ : L56 K), ⟨0, 0, 1, 0, 0⟩⁆ +
        u.x5 • ⁅(⟨1, 0, 0, 0, 0⟩ : L56 K), ⟨0, 0, 0, 1, 0⟩⁆ := by
      ext <;> simp [h1, h2]
    rw [heq]
    exact add_mem
      (add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))

/-- `derivedSeries K (L56 K) 1` has dimension `3`. -/
@[simp]
theorem finrank_derived_eq : Module.finrank K (derivedSeries K (L56 K) 1) = 3 := by
  let f : derivedSeries K (L56 K) 1 →ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x3, (u.1.x4, u.1.x5))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f :=
    ⟨fun a b h ↦ by
      obtain ⟨ha1, ha2⟩ := (mem_derivedSeries_one_iff K a.1).mp a.2
      obtain ⟨hb1, hb2⟩ := (mem_derivedSeries_one_iff K b.1).mp b.2
      exact Subtype.ext (L56.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
        (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h) (congrArg (fun p ↦ p.2.2) h)),
     fun ⟨c, d, e⟩ ↦ ⟨⟨⟨0, 0, c, d, e⟩, (mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩⟩, rfl⟩⟩
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- Characterization of `center K (L56 K)`. -/
theorem mem_center_iff (u : L56 K) :
    u ∈ center K (L56 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hu
    have h1 := hu ⟨1, 0, 0, 0, 0⟩
    have h2 := hu ⟨0, 1, 0, 0, 0⟩
    exact ⟨by have := congrArg x3 h2; simpa using this,
      by have := congrArg x3 h1; simpa using this,
      by have := congrArg x4 h1; simpa using this,
      by have := congrArg x5 h1; simpa using this⟩
  · rintro ⟨h1, h2, h3, h4⟩ v
    ext <;> simp [h1, h2, h3, h4]

/-- `L56 K` is a stem Lie algebra. -/
instance instIsStem : IsStem K (L56 K) where
  center_le_derived u hu := by
    obtain ⟨h1, h2, -, -⟩ := (mem_center_iff K u).mp hu
    exact (mem_derivedSeries_one_iff K u).mpr ⟨h1, h2⟩

/-- Central quotient `L56 K ⧸ center K (L56 K)` is isomorphic to `L43 K`. -/
noncomputable def quotientCenterEquiv :
    (L56 K ⧸ center K (L56 K)) ≃ₗ⁅K⁆ L43 K := by
  let π : L56 K →ₗ⁅K⁆ L43 K :=
    { toFun := fun u ↦ ⟨u.x1, u.x2, u.x3, u.x4⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hsurj : Function.Surjective π := fun v ↦ ⟨⟨v.x1, v.x2, v.x3, v.x4, 0⟩, rfl⟩
  have hker : π.ker = center K (L56 K) := by
    ext u
    rw [LieHom.mem_ker, mem_center_iff K]
    exact ⟨fun hp ↦ ⟨congrArg L43.x1 hp, congrArg L43.x2 hp, congrArg L43.x3 hp,
      congrArg L43.x4 hp⟩, fun ⟨h1, h2, h3, h4⟩ ↦ L43.ext h1 h2 h3 h4⟩
  exact quotEquivOfSurjectiveEqKer' (center K (L56 K)) π hsurj hker

/-- `L56 K ⧸ center K (L56 K)` has dimension `4`. -/
@[simp]
theorem finrank_quotient_center_eq :
    Module.finrank K (L56 K ⧸ center K (L56 K)) = 4 :=
  (quotientCenterEquiv K).toLinearEquiv.finrank_eq.trans (L43.finrank_eq K)

/-- `minGen K (L56 K ⧸ center K (L56 K)) = 2`. -/
@[simp]
theorem minGen_quotient_center_eq :
    minGen K (L56 K ⧸ center K (L56 K)) = 2 := by
  rw [minGen_congr (quotientCenterEquiv K), minGen_eq_finrank_sub_finrank_derived,
    L43.finrank_eq K, L43.finrank_derived_eq K]

/-- `schurDeficiency K (L56 K) = 2`. -/
@[simp]
theorem schurDeficiency_eq_two : schurDeficiency K (L56 K) = 2 := by
  rw [schurDeficiency_def, minGen_quotient_center_eq, finrank_derived_eq,
    finrank_quotient_center_eq]

end Field

end L56

/-- **The 5-dimensional stem nilpotent Lie algebra $L_{5,7}$** (`main.tex`, line 100):
$\langle x_1, x_2, x_3, x_4, x_5 \mid [x_1, x_2] = x_3,\; [x_1, x_3] = x_4,\;
[x_1, x_4] = x_5 \rangle$. -/
@[ext]
structure L57 (R : Type*) where
  /-- Coordinate along $x_1$. -/
  x1 : R
  /-- Coordinate along $x_2$. -/
  x2 : R
  /-- Coordinate along $x_3 = [x_1, x_2]$. -/
  x3 : R
  /-- Coordinate along $x_4 = [x_1, x_3]$. -/
  x4 : R
  /-- Coordinate along $x_5 = [x_1, x_4]$. -/
  x5 : R

namespace L57

/-- Coordinate bijection `L57 R ≃ (R × R) × (R × (R × R))`. -/
@[expose] def toProdEquiv (R : Type*) : L57 R ≃ (R × R) × (R × (R × R)) where
  toFun u := ((u.x1, u.x2), (u.x3, (u.x4, u.x5)))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `L57 R`. -/
instance instAddCommGroup : AddCommGroup (L57 R) :=
  (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `L57 R`. -/
instance instModule : Module R (L57 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } :
    L57 R ≃+ (R × R) × (R × (R × R))).module R

variable (R) in
/-- Canonical `R`-linear equivalence `L57 R ≃ₗ[R] (R × R) × (R × (R × R))`. -/
def toProdLinearEquiv : L57 R ≃ₗ[R] (R × R) × (R × (R × R)) where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L57 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (L57 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

/-- `L57 R` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (L57 R) :=
  Module.Free.of_equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x1 : (0 : L57 R).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : L57 R).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : L57 R).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : L57 R).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : L57 R).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : L57 R) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : L57 R) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : L57 R) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : L57 R) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : L57 R) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem smul_x1 (r : R) (a : L57 R) : (r • a).x1 = r * a.x1 := rfl
@[simp] theorem smul_x2 (r : R) (a : L57 R) : (r • a).x2 = r * a.x2 := rfl
@[simp] theorem smul_x3 (r : R) (a : L57 R) : (r • a).x3 = r * a.x3 := rfl
@[simp] theorem smul_x4 (r : R) (a : L57 R) : (r • a).x4 = r * a.x4 := rfl
@[simp] theorem smul_x5 (r : R) (a : L57 R) : (r • a).x5 = r * a.x5 := rfl

/-- Lie ring structure on `L57 R`. -/
instance instLieRing : LieRing (L57 R) where
  bracket a b :=
    ⟨0, 0, a.x1 * b.x2 - b.x1 * a.x2, a.x1 * b.x3 - b.x1 * a.x3, a.x1 * b.x4 - b.x1 * a.x4⟩
  add_lie a b c := L57.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_add a b c := L57.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := L57.ext (by simp) (by simp) (by simp) (by simp; ring) (by simp; ring)

@[simp] theorem lie_x1 (a b : L57 R) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem lie_x2 (a b : L57 R) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem lie_x3 (a b : L57 R) : ⁅a, b⁆.x3 = a.x1 * b.x2 - b.x1 * a.x2 := rfl
@[simp] theorem lie_x4 (a b : L57 R) : ⁅a, b⁆.x4 = a.x1 * b.x3 - b.x1 * a.x3 := rfl
@[simp] theorem lie_x5 (a b : L57 R) : ⁅a, b⁆.x5 = a.x1 * b.x4 - b.x1 * a.x4 := rfl

/-- `R`-Lie algebra structure on `L57 R`. -/
instance instLieAlgebra : LieAlgebra R (L57 R) where
  lie_smul r a b := L57.ext (by simp) (by simp) (by simp; ring) (by simp; ring) (by simp; ring)

/-- `L57 R` is nilpotent (of class at most `4`). -/
instance instIsNilpotent : LieRing.IsNilpotent (L57 R) := by
  refine (LieModule.isNilpotent_iff R (L57 R) (L57 R)).mpr ⟨4, ?_⟩
  have hlcs1 : ∀ u ∈ LieModule.lowerCentralSeries R (L57 R) (L57 R) 1,
      u.x1 = 0 ∧ u.x2 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L57 R) (L57 R) 1).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hlcs2 : ∀ u ∈ LieModule.lowerCentralSeries R (L57 R) (L57 R) 2,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L57 R) (L57 R) 2).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := hlcs1 b hb
      simp [h1, h2]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  have hlcs3 : ∀ u ∈ LieModule.lowerCentralSeries R (L57 R) (L57 R) 3,
      u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
    intro u hu
    have hu' : u ∈ (LieModule.lowerCentralSeries R (L57 R) (L57 R) 3).toSubmodule := hu
    clear hu
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu'
    induction hu' using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, -, b, hb, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hlcs2 b hb
      simp [h1, h2, h3]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro a _ b hb
  obtain ⟨h1, h2, h3, h4⟩ := hlcs3 b hb
  ext <;> simp [h1, h2, h3, h4]

end Ring

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, `L57 K` has dimension `5`. -/
@[simp]
theorem finrank_eq : Module.finrank K (L57 K) = 5 := by
  rw [(toProdLinearEquiv K).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

/-- Characterization of `derivedSeries K (L57 K) 1`. -/
theorem mem_derivedSeries_one_iff (u : L57 K) :
    u ∈ derivedSeries K (L57 K) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
  rw [derivedSeries_one_eq_lcs_one', ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · rintro ⟨h1, h2⟩
    have heq : u = u.x3 • ⁅(⟨1, 0, 0, 0, 0⟩ : L57 K), ⟨0, 1, 0, 0, 0⟩⁆ +
        u.x4 • ⁅(⟨1, 0, 0, 0, 0⟩ : L57 K), ⟨0, 0, 1, 0, 0⟩⁆ +
        u.x5 • ⁅(⟨1, 0, 0, 0, 0⟩ : L57 K), ⟨0, 0, 0, 1, 0⟩⁆ := by
      ext <;> simp [h1, h2]
    rw [heq]
    exact add_mem
      (add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩))

/-- `derivedSeries K (L57 K) 1` has dimension `3`. -/
@[simp]
theorem finrank_derived_eq : Module.finrank K (derivedSeries K (L57 K) 1) = 3 := by
  let f : derivedSeries K (L57 K) 1 →ₗ[K] K × (K × K) :=
    { toFun := fun u ↦ (u.1.x3, (u.1.x4, u.1.x5))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f :=
    ⟨fun a b h ↦ by
      obtain ⟨ha1, ha2⟩ := (mem_derivedSeries_one_iff K a.1).mp a.2
      obtain ⟨hb1, hb2⟩ := (mem_derivedSeries_one_iff K b.1).mp b.2
      exact Subtype.ext (L57.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
        (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h) (congrArg (fun p ↦ p.2.2) h)),
     fun ⟨c, d, e⟩ ↦ ⟨⟨⟨0, 0, c, d, e⟩, (mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩⟩, rfl⟩⟩
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]

/-- Characterization of `center K (L57 K)`. -/
theorem mem_center_iff (u : L57 K) :
    u ∈ center K (L57 K) ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hu
    have h1 := hu ⟨1, 0, 0, 0, 0⟩
    have h2 := hu ⟨0, 1, 0, 0, 0⟩
    exact ⟨by have := congrArg x3 h2; simpa using this,
      by have := congrArg x3 h1; simpa using this,
      by have := congrArg x4 h1; simpa using this,
      by have := congrArg x5 h1; simpa using this⟩
  · rintro ⟨h1, h2, h3, h4⟩ v
    ext <;> simp [h1, h2, h3, h4]

/-- `L57 K` is a stem Lie algebra. -/
instance instIsStem : IsStem K (L57 K) where
  center_le_derived u hu := by
    obtain ⟨h1, h2, -, -⟩ := (mem_center_iff K u).mp hu
    exact (mem_derivedSeries_one_iff K u).mpr ⟨h1, h2⟩

/-- Central quotient `L57 K ⧸ center K (L57 K)` is isomorphic to `L43 K`. -/
noncomputable def quotientCenterEquiv :
    (L57 K ⧸ center K (L57 K)) ≃ₗ⁅K⁆ L43 K := by
  let π : L57 K →ₗ⁅K⁆ L43 K :=
    { toFun := fun u ↦ ⟨u.x1, u.x2, u.x3, u.x4⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hsurj : Function.Surjective π := fun v ↦ ⟨⟨v.x1, v.x2, v.x3, v.x4, 0⟩, rfl⟩
  have hker : π.ker = center K (L57 K) := by
    ext u
    rw [LieHom.mem_ker, mem_center_iff K]
    exact ⟨fun hp ↦ ⟨congrArg L43.x1 hp, congrArg L43.x2 hp, congrArg L43.x3 hp,
      congrArg L43.x4 hp⟩, fun ⟨h1, h2, h3, h4⟩ ↦ L43.ext h1 h2 h3 h4⟩
  exact quotEquivOfSurjectiveEqKer' (center K (L57 K)) π hsurj hker

/-- `L57 K ⧸ center K (L57 K)` has dimension `4`. -/
@[simp]
theorem finrank_quotient_center_eq :
    Module.finrank K (L57 K ⧸ center K (L57 K)) = 4 :=
  (quotientCenterEquiv K).toLinearEquiv.finrank_eq.trans (L43.finrank_eq K)

/-- `minGen K (L57 K ⧸ center K (L57 K)) = 2`. -/
@[simp]
theorem minGen_quotient_center_eq :
    minGen K (L57 K ⧸ center K (L57 K)) = 2 := by
  rw [minGen_congr (quotientCenterEquiv K), minGen_eq_finrank_sub_finrank_derived,
    L43.finrank_eq K, L43.finrank_derived_eq K]

/-- `schurDeficiency K (L57 K) = 2`. -/
@[simp]
theorem schurDeficiency_eq_two : schurDeficiency K (L57 K) = 2 := by
  rw [schurDeficiency_def, minGen_quotient_center_eq, finrank_derived_eq,
    finrank_quotient_center_eq]

end Field

end L57

/-! ### 3. Pairwise Non-Isomorphism of `L_{5,5} × A(k)`, `L_{5,6} × A(k)`, and `L_{5,7} × A(k)` -/

section NonIsomorphism

private def derivedCentralizer (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    Submodule K L where
  carrier := {x : L | ∀ d ∈ derivedSeries K L 1, ⁅x, d⁆ = 0}
  add_mem' {a b} ha hb d hd := by rw [add_lie, ha d hd, hb d hd, add_zero]
  zero_mem' d _ := zero_lie d
  smul_mem' r {a} ha d hd := by rw [smul_lie, ha d hd, smul_zero]

private def derivedCentralizerCongr {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    derivedCentralizer K L ≃ₗ[K] derivedCentralizer K L' where
  toFun x := ⟨e x.1, fun d' hd' ↦ by
    have hd : e.symm d' ∈ derivedSeries K L 1 := map_mem_derivedSeries_one e.symm.toLieHom hd'
    apply e.symm.injective
    change e.symm ⁅e x.1, d'⁆ = e.symm 0
    rw [map_zero, e.symm.map_lie, e.symm_apply_apply]
    exact x.2 (e.symm d') hd⟩
  invFun y := ⟨e.symm y.1, fun d hd ↦ by
    have hd' : e d ∈ derivedSeries K L' 1 := map_mem_derivedSeries_one e.toLieHom hd
    apply e.injective
    change e ⁅e.symm y.1, d⁆ = e 0
    rw [map_zero, e.map_lie, e.apply_symm_apply]
    exact y.2 (e d) hd'⟩
  map_add' a b := Subtype.ext (e.map_add a.1 b.1)
  map_smul' r a := Subtype.ext (e.map_smul r a.1)
  left_inv a := Subtype.ext (e.left_inv a.1)
  right_inv b := Subtype.ext (e.right_inv b.1)

/-- `L55 K × AbelianLieAlg K k` and `L56 K × AbelianLieAlg K k` are non-isomorphic over any field
`K`. -/
theorem isEmpty_lieEquiv_l55_l56_prod (K : Type*) [Field K] (k : ℕ) :
    IsEmpty ((L55 K × AbelianLieAlg K k) ≃ₗ⁅K⁆ (L56 K × AbelianLieAlg K k)) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derived_congr e
  rw [finrank_derived_prod_abelian, finrank_derived_prod_abelian,
    L55.finrank_derived_eq K, L56.finrank_derived_eq K] at h
  omega

/-- `L55 K × AbelianLieAlg K k` and `L57 K × AbelianLieAlg K k` are non-isomorphic over any field
`K`. -/
theorem isEmpty_lieEquiv_l55_l57_prod (K : Type*) [Field K] (k : ℕ) :
    IsEmpty ((L55 K × AbelianLieAlg K k) ≃ₗ⁅K⁆ (L57 K × AbelianLieAlg K k)) := by
  refine ⟨fun e ↦ ?_⟩
  have h := finrank_derived_congr e
  rw [finrank_derived_prod_abelian, finrank_derived_prod_abelian,
    L55.finrank_derived_eq K, L57.finrank_derived_eq K] at h
  omega

/-- `L56 K × AbelianLieAlg K k` and `L57 K × AbelianLieAlg K k` are non-isomorphic over any field
`K` (distinguished by `finrank` of the centralizer of the derived ideal: `3 + k` vs. `4 + k`). -/
theorem isEmpty_lieEquiv_l56_l57_prod (K : Type*) [Field K] (k : ℕ) :
    IsEmpty ((L56 K × AbelianLieAlg K k) ≃ₗ⁅K⁆ (L57 K × AbelianLieAlg K k)) := by
  refine ⟨fun e ↦ ?_⟩
  have hfdA : FiniteDimensional K (AbelianLieAlg K k) := moduleFinite_abelianLieAlg K k
  have hmem56 : ∀ p : L56 K × AbelianLieAlg K k,
      p ∈ derivedCentralizer K (L56 K × AbelianLieAlg K k) ↔ p.1.x1 = 0 ∧ p.1.x2 = 0 := by
    intro ⟨u, a⟩
    constructor
    · intro hp
      have hd3 : ((⟨0, 0, 1, 0, 0⟩ : L56 K), (0 : AbelianLieAlg K k)) ∈
          derivedSeries K (L56 K × AbelianLieAlg K k) 1 :=
        map_mem_derivedSeries_one (LieHom.inl K (L56 K) (AbelianLieAlg K k))
          ((L56.mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩)
      have hd4 : ((⟨0, 0, 0, 1, 0⟩ : L56 K), (0 : AbelianLieAlg K k)) ∈
          derivedSeries K (L56 K × AbelianLieAlg K k) 1 :=
        map_mem_derivedSeries_one (LieHom.inl K (L56 K) (AbelianLieAlg K k))
          ((L56.mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩)
      have h1 : u.x1 = 0 := by
        have := congrArg (fun q ↦ q.1.x5) (hp _ hd4)
        simpa using this
      have h2 : u.x2 = 0 := by
        have := congrArg (fun q ↦ q.1.x5) (hp _ hd3)
        simpa [h1] using this
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ ⟨d, b⟩ hd
      have h1' : u.x1 = 0 := h1
      have h2' : u.x2 = 0 := h2
      have hd' : d ∈ derivedSeries K (L56 K) 1 :=
        map_mem_derivedSeries_one (LieHom.fst K (L56 K) (AbelianLieAlg K k)) hd
      obtain ⟨hd1, hd2⟩ := (L56.mem_derivedSeries_one_iff K d).mp hd'
      apply Prod.ext
      · ext <;> simp [h1', h2', hd1, hd2]
      · rfl
  have hmem57 : ∀ p : L57 K × AbelianLieAlg K k,
      p ∈ derivedCentralizer K (L57 K × AbelianLieAlg K k) ↔ p.1.x1 = 0 := by
    intro ⟨u, a⟩
    constructor
    · intro hp
      have hd3 : ((⟨0, 0, 1, 0, 0⟩ : L57 K), (0 : AbelianLieAlg K k)) ∈
          derivedSeries K (L57 K × AbelianLieAlg K k) 1 :=
        map_mem_derivedSeries_one (LieHom.inl K (L57 K) (AbelianLieAlg K k))
          ((L57.mem_derivedSeries_one_iff K _).mpr ⟨rfl, rfl⟩)
      have := congrArg (fun q ↦ q.1.x4) (hp _ hd3)
      simpa using this
    · intro h1 ⟨d, b⟩ hd
      have h1' : u.x1 = 0 := h1
      have hd' : d ∈ derivedSeries K (L57 K) 1 :=
        map_mem_derivedSeries_one (LieHom.fst K (L57 K) (AbelianLieAlg K k)) hd
      obtain ⟨hd1, hd2⟩ := (L57.mem_derivedSeries_one_iff K d).mp hd'
      apply Prod.ext
      · ext <;> simp [h1', hd1, hd2]
      · rfl
  let f56 : derivedCentralizer K (L56 K × AbelianLieAlg K k) →ₗ[K]
      (K × (K × K)) × AbelianLieAlg K k :=
    { toFun := fun p ↦ ((p.1.1.x3, (p.1.1.x4, p.1.1.x5)), p.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij56 : Function.Bijective f56 :=
    ⟨fun a b h ↦ by
      obtain ⟨ha1, ha2⟩ := (hmem56 a.1).mp a.2
      obtain ⟨hb1, hb2⟩ := (hmem56 b.1).mp b.2
      exact Subtype.ext (Prod.ext
        (L56.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
          (congrArg (fun q ↦ q.1.1) h) (congrArg (fun q ↦ q.1.2.1) h)
          (congrArg (fun q ↦ q.1.2.2) h))
        (congrArg (fun q ↦ q.2) h)),
     fun ⟨⟨c3, c4, c5⟩, a⟩ ↦ ⟨⟨(⟨0, 0, c3, c4, c5⟩, a), (hmem56 _).mpr ⟨rfl, rfl⟩⟩, rfl⟩⟩
  let f57 : derivedCentralizer K (L57 K × AbelianLieAlg K k) →ₗ[K]
      ((K × K) × (K × K)) × AbelianLieAlg K k :=
    { toFun := fun p ↦ (((p.1.1.x2, p.1.1.x3), (p.1.1.x4, p.1.1.x5)), p.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij57 : Function.Bijective f57 :=
    ⟨fun a b h ↦ by
      have ha1 := (hmem57 a.1).mp a.2
      have hb1 := (hmem57 b.1).mp b.2
      exact Subtype.ext (Prod.ext
        (L57.ext (ha1.trans hb1.symm)
          (congrArg (fun q ↦ q.1.1.1) h) (congrArg (fun q ↦ q.1.1.2) h)
          (congrArg (fun q ↦ q.1.2.1) h) (congrArg (fun q ↦ q.1.2.2) h))
        (congrArg (fun q ↦ q.2) h)),
     fun ⟨⟨⟨c2, c3⟩, ⟨c4, c5⟩⟩, a⟩ ↦ ⟨⟨(⟨0, c2, c3, c4, c5⟩, a), (hmem57 _).mpr rfl⟩, rfl⟩⟩
  have hfr56 : Module.finrank K (derivedCentralizer K (L56 K × AbelianLieAlg K k)) = 3 + k := by
    rw [(LinearEquiv.ofBijective f56 hbij56).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_self, finrank_abelianLieAlg K k]
  have hfr57 : Module.finrank K (derivedCentralizer K (L57 K × AbelianLieAlg K k)) = 4 + k := by
    rw [(LinearEquiv.ofBijective f57 hbij57).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_self, finrank_abelianLieAlg K k]
  have heq := (derivedCentralizerCongr e).finrank_eq
  omega

end NonIsomorphism

end Papers.arxiv_2208_10157
