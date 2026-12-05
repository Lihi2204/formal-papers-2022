module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Xu, "The classification of
   $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional
   annihilator", arXiv:2203.03416, https://arxiv.org/abs/2203.03416. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03416.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 4-Dimensional Nilpotent Anticommutative Algebras and Invariants of $A_3$

Classification of 4-dimensional nilpotent anticommutative algebras over any field `K`,
Tortkara property of all central extensions of `Alg4_1` and `Alg4_2`, and explicit
computation of `H²(A₃, K)`, `H_T²(A₃, K)`, and `Aut(A₃)`, following Section 3 of Shun Xu
(`arXiv:2203.03416`):

1. **Model 4-dimensional algebras `Alg4_1`, `Alg4_2`, `Alg4_3`**:
   - `Alg4_1 K` (`A₁`): 4-dimensional trivial algebra (`annihilator` dimension `4`).
   - `Alg4_2 K` (`A₂`): 4-dimensional nilpotent anticommutative algebra with `e₀ * e₁ = e₂`
     (`annihilator` dimension `2`).
   - `Alg4_3 K` (`A₃`): 4-dimensional nilpotent anticommutative algebra with `e₀ * e₁ = e₂` and
     `e₀ * e₂ = e₃` (`annihilator` dimension `1`).
2. **Classification (`dimFour_nilpotent_anticommutative_classification`)**:
   Every 4-dimensional nilpotent anticommutative algebra over a field `K` is isomorphic to
   `Alg4_1 K`, `Alg4_2 K`, or `Alg4_3 K`.
3. **Central extensions of `Alg4_1` and `Alg4_2`**:
   Every central extension `CentralExt θ` of `Alg4_1 K` or `Alg4_2 K` is a Tortkara algebra.
4. **Cohomology and automorphisms of `Alg4_3`**:
   Explicit 4-dimensional basis `[Δ₁₄], [Δ₂₃], [Δ₂₄], [Δ₃₄]` of `H²(A₃, K)`, characterization of
   Tortkara cocycles (`a 3 = 0`), lower-triangular parameterization `AutAlg4_3Param` of `Aut(A₃)`,
   surjectivity onto `Alg4_3 K ≃ₙₐ[K] Alg4_3 K`, and the induced coordinate action on `H²(A₃, K)`.

## Main declarations

- `Papers.arxiv_2203_03416.alg4_1Mul`, `Papers.arxiv_2203_03416.alg4_2Mul`,
  `Papers.arxiv_2203_03416.alg4_3Mul`, `Papers.arxiv_2203_03416.Alg4_1`,
  `Papers.arxiv_2203_03416.Alg4_2`, `Papers.arxiv_2203_03416.Alg4_3`
- `Papers.arxiv_2203_03416.dimFour_nilpotent_anticommutative_classification`
- `Papers.arxiv_2203_03416.isTortkaraAlg_centralExt_alg4_1`,
  `Papers.arxiv_2203_03416.isTortkaraAlg_centralExt_alg4_2`
- `Papers.arxiv_2203_03416.delta4`, `Papers.arxiv_2203_03416.secondCohomologyAlg4_3Equiv`,
  `Papers.arxiv_2203_03416.twoCocycle_alg4_3_tortkara_iff`
- `Papers.arxiv_2203_03416.cocyclePullback`, `Papers.arxiv_2203_03416.cohomPullback`,
  `Papers.arxiv_2203_03416.AutAlg4_3Param`, `Papers.arxiv_2203_03416.autAlg4_3OfParam`,
  `Papers.arxiv_2203_03416.autAlg4_3_surjective_param`,
  `Papers.arxiv_2203_03416.autAlg4_3OfParam_cohomAction`

## Source correspondence

- `document.tex` (Section 3 intro, lines 214–243):
  - Classification table `A₁, A₂, A₃` (`\cite{kaygorodov2020algebraic}`):
    `Alg4_1`, `Alg4_2`, `Alg4_3`, `dimFour_nilpotent_anticommutative_classification`.
  - Central extensions of `A₁, A₂` are Tortkara (`\cite{gorshkov2019variety}`):
    `isTortkaraAlg_centralExt_alg4_1`, `isTortkaraAlg_centralExt_alg4_2`.
  - Bases of `H_T²(A₃, K)` and `H²(A₃, K)`: `delta4`, `secondCohomologyAlg4_3Equiv`,
    `twoCocycle_alg4_3_tortkara_iff`.
  - Explicit form of `Aut(A₃)` and action on `H²(A₃, K)`: `AutAlg4_3Param`,
    `autAlg4_3OfParam`, `autAlg4_3_surjective_param`, `autAlg4_3OfParam_cohomAction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Concrete 4-Dimensional Nilpotent Anticommutative Algebras `A₁`, `A₂`, `A₃` -/

section ConcreteAlgebras

variable (K : Type*) [CommRing K]

/-- Zero `K`-bilinear multiplication on `Fin 4 → K` defining the trivial 4-dimensional algebra
`A₁`. -/
def alg4_1Mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := 0

/-- `K`-bilinear multiplication on `Fin 4 → K` with `e₀ * e₁ = e₂` and `e₁ * e₀ = -e₂` defining
`A₂`. -/
def alg4_2Mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun u :=
    { toFun := fun v ↦ ![0, 0, u 0 * v 1 - u 1 * v 0, 0]
      map_add' := fun v₁ v₂ ↦ by
        ext i
        fin_cases i <;> simp; ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp; ring }
  map_add' u₁ u₂ := by
    ext v i
    fin_cases i <;> simp; ring
  map_smul' r u := by
    ext v i
    fin_cases i <;> simp; ring

/-- `K`-bilinear multiplication on `Fin 4 → K` with `e₀ * e₁ = e₂`, `e₁ * e₀ = -e₂`,
`e₀ * e₂ = e₃`, and `e₂ * e₀ = -e₃` defining `A₃`. -/
def alg4_3Mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun u :=
    { toFun := fun v ↦ ![0, 0, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0]
      map_add' := fun v₁ v₂ ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  map_add' u₁ u₂ := by
    ext v i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    ext v i
    fin_cases i <;> simp <;> ring

/-- The 4-dimensional trivial `K`-algebra `A₁`. -/
abbrev Alg4_1 : Type _ := LinearMap.BilinAlg (alg4_1Mul K)

/-- The 4-dimensional nilpotent anticommutative `K`-algebra `A₂` (`e₀ * e₁ = e₂`). -/
abbrev Alg4_2 : Type _ := LinearMap.BilinAlg (alg4_2Mul K)

/-- The 4-dimensional nilpotent anticommutative `K`-algebra `A₃`
(`e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`). -/
abbrev Alg4_3 : Type _ := LinearMap.BilinAlg (alg4_3Mul K)

@[simp, grind =]
theorem alg4_1Mul_apply (u v : Fin 4 → K) : alg4_1Mul K u v = 0 := rfl

@[simp, grind =]
theorem alg4_2Mul_apply (u v : Fin 4 → K) :
    alg4_2Mul K u v = ![0, 0, u 0 * v 1 - u 1 * v 0, 0] := rfl

@[simp, grind =]
theorem alg4_3Mul_apply (u v : Fin 4 → K) :
    alg4_3Mul K u v = ![0, 0, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0] := rfl

theorem alg4_2Mul_single_zero_one :
    alg4_2Mul K (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp

theorem alg4_2Mul_single_one_zero :
    alg4_2Mul K (Pi.single 1 1) (Pi.single 0 1) = -Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp

theorem alg4_3Mul_single_zero_one :
    alg4_3Mul K (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp

theorem alg4_3Mul_single_one_zero :
    alg4_3Mul K (Pi.single 1 1) (Pi.single 0 1) = -Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp

theorem alg4_3Mul_single_zero_two :
    alg4_3Mul K (Pi.single 0 1) (Pi.single 2 1) = Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp

theorem alg4_3Mul_single_two_zero :
    alg4_3Mul K (Pi.single 2 1) (Pi.single 0 1) = -Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp

/-- `Alg4_1 K` is anticommutative. -/
theorem isAnticommutativeMul_alg4_1 : NonAssocAlg.IsAnticommutativeMul (Alg4_1 K) := by
  intro x
  ext i
  simp

/-- `Alg4_2 K` is anticommutative. -/
theorem isAnticommutativeMul_alg4_2 : NonAssocAlg.IsAnticommutativeMul (Alg4_2 K) := by
  intro x
  ext i
  fin_cases i <;> simp; ring

/-- `Alg4_3 K` is anticommutative. -/
theorem isAnticommutativeMul_alg4_3 : NonAssocAlg.IsAnticommutativeMul (Alg4_3 K) := by
  intro x
  ext i
  fin_cases i <;> simp <;> ring

/-- `Alg4_1 K` is nilpotent (`L₁ = ⊥`). -/
theorem isNilpotentAlg_alg4_1 : NonAssocAlg.IsNilpotentAlg K (Alg4_1 K) := by
  refine ⟨1, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
  rw [(isAnticommutativeMul_alg4_1 K).lowerCentralSubmodule_succ_eq_right 0] at hx
  refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hx
  rintro _ ⟨a, _, b, _, rfl⟩
  ext i
  simp

private theorem alg4_2_mul_mul_eq_zero (x y z : Alg4_2 K) : (x * y) * z = 0 := by
  ext i
  fin_cases i <;> simp

/-- `Alg4_2 K` is nilpotent (`L₂ = ⊥`). -/
theorem isNilpotentAlg_alg4_2 : NonAssocAlg.IsNilpotentAlg K (Alg4_2 K) := by
  refine ⟨2, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
  rw [(isAnticommutativeMul_alg4_2 K).lowerCentralSubmodule_succ_eq_right 1,
    (isAnticommutativeMul_alg4_2 K).lowerCentralSubmodule_succ_eq_right 0] at hx
  refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hx
  rintro _ ⟨u, hu, z, _, rfl⟩
  refine Submodule.span_induction (p := fun w _ ↦ w * z = 0) ?_ (zero_mul z)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, h₁, smul_zero]) hu
  rintro _ ⟨a, _, b, _, rfl⟩
  exact alg4_2_mul_mul_eq_zero K a b z

private theorem alg4_3_mul_mul_mul_eq_zero (x y z w : Alg4_3 K) : ((x * y) * z) * w = 0 := by
  ext i
  fin_cases i <;> simp

/-- `Alg4_3 K` is nilpotent (`L₃ = ⊥`). -/
theorem isNilpotentAlg_alg4_3 : NonAssocAlg.IsNilpotentAlg K (Alg4_3 K) := by
  refine ⟨3, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
  rw [(isAnticommutativeMul_alg4_3 K).lowerCentralSubmodule_succ_eq_right 2,
    (isAnticommutativeMul_alg4_3 K).lowerCentralSubmodule_succ_eq_right 1,
    (isAnticommutativeMul_alg4_3 K).lowerCentralSubmodule_succ_eq_right 0] at hx
  refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hx
  rintro _ ⟨u, hu, w, _, rfl⟩
  refine Submodule.span_induction (p := fun p _ ↦ p * w = 0) ?_ (zero_mul w)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, h₁, smul_zero]) hu
  rintro _ ⟨v, hv, z, _, rfl⟩
  refine Submodule.span_induction (p := fun q _ ↦ (q * z) * w = 0) ?_
    (by rw [zero_mul, zero_mul])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, smul_mul_assoc, h₁, smul_zero]) hv
  rintro _ ⟨a, _, b, _, rfl⟩
  exact alg4_3_mul_mul_mul_eq_zero K a b z w

/-- `Alg4_1 K` is a Tortkara algebra. -/
theorem isTortkaraAlg_alg4_1 : NonAssocAlg.IsTortkaraAlg (Alg4_1 K) := by
  refine ⟨isAnticommutativeMul_alg4_1 K, fun a b c ↦ ?_⟩
  ext i
  simp [NonAssocAlg.algJacobian_apply]

/-- `Alg4_2 K` is a Tortkara algebra. -/
theorem isTortkaraAlg_alg4_2 : NonAssocAlg.IsTortkaraAlg (Alg4_2 K) := by
  refine ⟨isAnticommutativeMul_alg4_2 K, fun a b c ↦ ?_⟩
  rw [NonAssocAlg.algJacobian_apply]
  simp [alg4_2_mul_mul_eq_zero]

/-- `Alg4_3 K` is a Tortkara algebra. -/
theorem isTortkaraAlg_alg4_3 : NonAssocAlg.IsTortkaraAlg (Alg4_3 K) := by
  refine ⟨isAnticommutativeMul_alg4_3 K, fun a b c ↦ ?_⟩
  ext i
  fin_cases i <;> simp [NonAssocAlg.algJacobian_apply]

end ConcreteAlgebras

section ConcreteAnnihilators

variable (K : Type*) [Field K]

/-- The annihilator of `Alg4_1 K` has dimension `4`. -/
theorem finrank_annihilator_alg4_1 : Module.finrank K (annihilator K (Alg4_1 K)) = 4 := by
  have htop : annihilator K (Alg4_1 K) = ⊤ :=
    annihilator_eq_top_iff.mpr fun x y ↦ by ext i; simp
  rw [htop, finrank_top]
  exact (LinearMap.ofBilinAlg (alg4_1Mul K)).finrank_eq.trans (Module.finrank_fin_fun K)

/-- The annihilator of `Alg4_2 K` has dimension `2`. -/
theorem finrank_annihilator_alg4_2 : Module.finrank K (annihilator K (Alg4_2 K)) = 2 := by
  have hmem : ∀ x : Alg4_2 K, x ∈ annihilator K (Alg4_2 K) ↔ x.val 0 = 0 ∧ x.val 1 = 0 := by
    intro x
    rw [mem_annihilator_iff_of_anticommutative (isAnticommutativeMul_alg4_2 K)]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ y ↦ ?_⟩
    · have h01 := congrArg (fun z : Alg4_2 K ↦ z.val 2) (h ⟨Pi.single 1 1⟩)
      have h10 := congrArg (fun z : Alg4_2 K ↦ z.val 2) (h ⟨Pi.single 0 1⟩)
      exact ⟨by simpa using h01, by simpa using h10⟩
    · ext i
      fin_cases i <;> simp [h0, h1]
  let e : annihilator K (Alg4_2 K) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun x ↦ ![x.1.val 2, x.1.val 3]
      invFun := fun w ↦ ⟨⟨![0, 0, w 0, w 1]⟩, (hmem _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨hx0, hx1⟩ := (hmem x.1).mp x.2
        ext i
        fin_cases i <;> simp [hx0, hx1]
      right_inv := fun w ↦ by
        ext i
        fin_cases i <;> rfl
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The annihilator of `Alg4_3 K` has dimension `1`. -/
theorem finrank_annihilator_alg4_3 : Module.finrank K (annihilator K (Alg4_3 K)) = 1 := by
  have hmem : ∀ x : Alg4_3 K,
      x ∈ annihilator K (Alg4_3 K) ↔ x.val 0 = 0 ∧ x.val 1 = 0 ∧ x.val 2 = 0 := by
    intro x
    rw [mem_annihilator_iff_of_anticommutative (isAnticommutativeMul_alg4_3 K)]
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ y ↦ ?_⟩
    · have h01 := congrArg (fun z : Alg4_3 K ↦ z.val 2) (h ⟨Pi.single 1 1⟩)
      have h10 := congrArg (fun z : Alg4_3 K ↦ z.val 2) (h ⟨Pi.single 0 1⟩)
      have h20 := congrArg (fun z : Alg4_3 K ↦ z.val 3) (h ⟨Pi.single 0 1⟩)
      exact ⟨by simpa using h01, by simpa using h10, by simpa using h20⟩
    · ext i
      fin_cases i <;> simp [h0, h1, h2]
  let e : annihilator K (Alg4_3 K) ≃ₗ[K] K :=
    { toFun := fun x ↦ x.1.val 3
      invFun := fun c ↦ ⟨⟨![0, 0, 0, c]⟩, (hmem _).mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨hx0, hx1, hx2⟩ := (hmem x.1).mp x.2
        ext i
        fin_cases i <;> simp [hx0, hx1, hx2]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

end ConcreteAnnihilators

/-! ### 2. Classification of 4-Dimensional Nilpotent Anticommutative Algebras -/

section DimFourClassification

private noncomputable def equivAlg4OfBasis
    {K B : Type*} [Field K] [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    {mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (b : Module.Basis (Fin 4) K B)
    (hmul : ∀ j k : Fin 4, b.equivFun (b j * b k) = mul (Pi.single j 1) (Pi.single k 1)) :
    B ≃ₙₐ[K] LinearMap.BilinAlg mul where
  toFun x := ⟨b.equivFun x⟩
  invFun y := b.equivFun.symm y.val
  left_inv x := b.equivFun.symm_apply_apply x
  right_inv y := LinearMap.BilinAlg.ext (b.equivFun.apply_symm_apply y.val)
  map_mul' x y := LinearMap.BilinAlg.ext <| by
    have hu : x = ∑ j : Fin 4, b.equivFun x j • b j := (b.sum_equivFun x).symm
    have hv : y = ∑ k : Fin 4, b.equivFun y k • b k := (b.sum_equivFun y).symm
    conv_lhs => rw [hu, hv]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, Finset.smul_sum, hmul]
    have hmul_sum :
        (∑ k : Fin 4, ∑ j : Fin 4,
          b.equivFun y k • b.equivFun x j • mul (Pi.single j 1) (Pi.single k 1)) =
          mul (∑ j : Fin 4, b.equivFun x j • Pi.single j 1)
            (∑ k : Fin 4, b.equivFun y k • Pi.single k 1) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin 4,
          (∑ k : Fin 4,
            b.equivFun y k • b.equivFun x j • mul (Pi.single j 1) (Pi.single k 1)) =
            mul (b.equivFun x j • Pi.single j 1)
              (∑ k : Fin 4, b.equivFun y k • Pi.single k 1) := by
        intro j
        simp only [map_sum, map_smul, LinearMap.smul_apply]
      simp_rw [hinner]
      simp only [map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    have harg1 : (∑ j : Fin 4, b.equivFun x j • (Pi.single j (1 : K) : Fin 4 → K)) =
        b.equivFun x := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have harg2 : (∑ k : Fin 4, b.equivFun y k • (Pi.single k (1 : K) : Fin 4 → K)) =
        b.equivFun y := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hmul_sum, harg1, harg2]
    rfl
  map_add' x y := LinearMap.BilinAlg.ext (b.equivFun.map_add x y)
  map_smul' r x := LinearMap.BilinAlg.ext (b.equivFun.map_smul r x)

private noncomputable def basisFourOfSpan
    {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    (hdim : Module.finrank K B = 4) (v : Fin 4 → B)
    (hspan : ∀ x : B, ∃ c : Fin 4 → K, ∑ i : Fin 4, c i • v i = x) :
    Module.Basis (Fin 4) K B :=
  basisOfTopLeSpanOfCardEqFinrank v
    (fun x _ ↦ by
      rcases hspan x with ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (by rw [Fintype.card_fin, hdim])

private lemma finrank_add_finrank_of_isCompl'
    {K B : Type*} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {p q : Submodule K B} (h : IsCompl p q) :
    Module.finrank K p + Module.finrank K q = Module.finrank K B := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p q
  rw [h.sup_eq_top, h.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  exact hsum.symm

private lemma dimFour_case_finrank_one
    {K B : Type*} [Field K] [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (hanti : NonAssocAlg.IsAnticommutativeMul B)
    (hnil : NonAssocAlg.IsNilpotentAlg K B)
    (hdim : Module.finrank K B = 4)
    (hL1 : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K B 1) = 1) :
    Nonempty (B ≃ₙₐ[K] Alg4_2 K) := by
  have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ hdim
  set L1 := NonAssocAlg.lowerCentralSubmodule K B 1
  set L2 := NonAssocAlg.lowerCentralSubmodule K B 2
  have hL2_lt : L2 < L1 := by
    refine lt_of_le_of_ne (NonAssocAlg.lowerCentralSubmodule_succ_le K B 1) fun heq ↦ ?_
    obtain ⟨m, hm⟩ := hnil
    have hbot : NonAssocAlg.lowerCentralSubmodule K B 1 = ⊥ :=
      (NonAssocAlg.lowerCentralSubmodule_eq_of_eq_succ K B heq (max 1 m)
        (le_max_left 1 m)).symm.trans
        (NonAssocAlg.lowerCentralSubmodule_eq_bot_of_le K B (le_max_right 1 m) hm)
    rw [show L1 = NonAssocAlg.lowerCentralSubmodule K B 1 from rfl, hbot, finrank_bot] at hL1
    omega
  have hL2_bot : L2 = ⊥ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hL2_lt
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hL1_ann : ∀ x ∈ L1, ∀ y : B, x * y = 0 ∧ y * x = 0 := by
    intro x hx y
    have h1 : x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 2 := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ K B 1]
      exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
    have h2 : y * x ∈ NonAssocAlg.lowerCentralSubmodule K B 2 := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ K B 1]
      exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
    change x * y ∈ L2 at h1
    change y * x ∈ L2 at h2
    rw [hL2_bot, Submodule.mem_bot] at h1 h2
    exact ⟨h1, h2⟩
  let bL1 : Module.Basis (Fin 1) K L1 := Module.finBasisOfFinrankEq K L1 hL1
  let e2 : B := (bL1 0).1
  have he2_mem : e2 ∈ L1 := (bL1 0).2
  have hL1_span : ∀ x ∈ L1, ∃ c : K, c • e2 = x := by
    intro x hx
    refine ⟨bL1.equivFun ⟨x, hx⟩ 0, ?_⟩
    have hsum := bL1.sum_equivFun ⟨x, hx⟩
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
    exact congrArg Subtype.val hsum
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L1
  have hdimW : Module.finrank K W = 3 := by
    have hsum := finrank_add_finrank_of_isCompl' hW
    omega
  let bW : Module.Basis (Fin 3) K W := Module.finBasisOfFinrankEq K W hdimW
  let u0 : B := (bW 0).1
  let u1 : B := (bW 1).1
  let u2 : B := (bW 2).1
  have hdecomp : ∀ x : B, ∃ c : Fin 4 → K,
      c 0 • u0 + c 1 • u1 + c 2 • e2 + c 3 • u2 = x := by
    intro x
    have hx_top : x ∈ L1 ⊔ W := hW.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨y, hy, w, hw, rfl⟩
    rcases hL1_span y hy with ⟨c2, rfl⟩
    have hw_sum := bW.sum_equivFun ⟨w, hw⟩
    rw [Fin.sum_univ_three] at hw_sum
    have hw_eq : bW.equivFun ⟨w, hw⟩ 0 • u0 + bW.equivFun ⟨w, hw⟩ 1 • u1 +
        bW.equivFun ⟨w, hw⟩ 2 • u2 = w := congrArg Subtype.val hw_sum
    refine ⟨![bW.equivFun ⟨w, hw⟩ 0, bW.equivFun ⟨w, hw⟩ 1, c2,
      bW.equivFun ⟨w, hw⟩ 2], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    conv_rhs => rw [← hw_eq]
    abel
  have hprod_mem : ∀ x y : B, x * y ∈ L1 := by
    intro x y
    change x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 1
    rw [hanti.lowerCentralSubmodule_succ_eq_right 0]
    exact NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  obtain ⟨p, hp⟩ := hL1_span (u0 * u1) (hprod_mem u0 u1)
  obtain ⟨q, hq⟩ := hL1_span (u0 * u2) (hprod_mem u0 u2)
  obtain ⟨r, hr⟩ := hL1_span (u1 * u2) (hprod_mem u1 u2)
  have hpqr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨hp0, hq0, hr0⟩ := hall
    rw [hp0, zero_smul] at hp
    rw [hq0, zero_smul] at hq
    rw [hr0, zero_smul] at hr
    have hu10 : u1 * u0 = 0 := by rw [hanti.mul_swap u1 u0, hp.symm, neg_zero]
    have hu20 : u2 * u0 = 0 := by rw [hanti.mul_swap u2 u0, hq.symm, neg_zero]
    have hu21 : u2 * u1 = 0 := by rw [hanti.mul_swap u2 u1, hr.symm, neg_zero]
    have hzero : ∀ x y : B, x * y = 0 := by
      intro x y
      rcases hdecomp x with ⟨cx, rfl⟩
      rcases hdecomp y with ⟨cy, rfl⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hanti.mul_self,
        (hL1_ann e2 he2_mem _).1, (hL1_ann e2 he2_mem _).2,
        hp.symm, hq.symm, hr.symm, hu10, hu20, hu21, smul_zero, add_zero]
    have hbot : NonAssocAlg.lowerCentralSubmodule K B 1 = ⊥ := by
      rw [hanti.lowerCentralSubmodule_succ_eq_right 0, NonAssocAlg.mulSubmodule_eq_bot_iff]
      exact fun x _ y _ ↦ hzero x y
    rw [show L1 = NonAssocAlg.lowerCentralSubmodule K B 1 from rfl, hbot, finrank_bot] at hL1
    omega
  have hex_pair : ∃ (a0 a1 a2 : B) (α β γ : K),
      α ≠ 0 ∧ a0 * a1 = α • e2 ∧ a0 * a2 = β • e2 ∧ a1 * a2 = γ • e2 ∧
      (∀ x : B, ∃ c : Fin 4 → K, c 0 • a0 + c 1 • a1 + c 2 • e2 + c 3 • a2 = x) := by
    rcases hpqr with hp_ne | hq_ne | hr_ne
    · exact ⟨u0, u1, u2, p, q, r, hp_ne, hp.symm, hq.symm, hr.symm, hdecomp⟩
    · refine ⟨u0, u2, u1, q, p, -r, hq_ne, hq.symm, hp.symm, ?_, fun x ↦ ?_⟩
      · rw [hanti.mul_swap u2 u1, hr.symm, neg_smul]
      · rcases hdecomp x with ⟨c, rfl⟩
        refine ⟨![c 0, c 3, c 2, c 1], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        abel
    · refine ⟨u1, u2, u0, r, -p, -q, hr_ne, hr.symm, ?_, ?_, fun x ↦ ?_⟩
      · rw [hanti.mul_swap u1 u0, hp.symm, neg_smul]
      · rw [hanti.mul_swap u2 u0, hq.symm, neg_smul]
      · rcases hdecomp x with ⟨c, rfl⟩
        refine ⟨![c 1, c 3, c 2, c 0], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        abel
  rcases hex_pair with ⟨a0, a1, a2, α, β, γ, hα, ha01, ha02, ha12, hspan_a⟩
  let e0 : B := a0
  let e1 : B := α⁻¹ • a1
  let γ' : K := α⁻¹ * γ
  let e3 : B := γ' • e0 - β • e1 + a2
  have he01 : e0 * e1 = e2 := by
    simp only [e0, e1, mul_smul_comm, ha01, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have he10 : e1 * e0 = -e2 := by
    rw [hanti.mul_swap e1 e0, he01]
  have he0_a2 : e0 * a2 = β • e2 := ha02
  have he1_a2 : e1 * a2 = γ' • e2 := by
    simp only [e1, smul_mul_assoc, ha12, smul_smul]
    rfl
  have he03 : e0 * e3 = 0 := by
    simp only [e3, sub_eq_add_neg, mul_add, mul_neg, mul_smul_comm, hanti.mul_self e0,
      he01, he0_a2, smul_zero, zero_add]
    abel
  have he13 : e1 * e3 = 0 := by
    simp only [e3, sub_eq_add_neg, mul_add, mul_neg, mul_smul_comm, he10,
      hanti.mul_self e1, he1_a2, smul_zero, smul_neg]
    abel
  let v : Fin 4 → B := ![e0, e1, e2, e3]
  have hspan_v : ∀ x : B, ∃ c : Fin 4 → K, ∑ i : Fin 4, c i • v i = x := by
    intro x
    rcases hspan_a x with ⟨c, rfl⟩
    refine ⟨![c 0 - c 3 * γ', α * c 1 + c 3 * β, c 2, c 3], ?_⟩
    rw [Fin.sum_univ_four]
    dsimp only [v]
    have h1 : (α * c 1 + c 3 * β) • e1 = c 1 • a1 + (c 3 * β) • e1 := by
      rw [add_smul]
      congr 1
      simp only [e1, smul_smul, mul_right_comm α (c 1) α⁻¹, mul_inv_cancel₀ hα, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1]
    simp only [e0, e3, sub_smul, smul_add, smul_sub, smul_smul]
    abel
  let b : Module.Basis (Fin 4) K B := basisFourOfSpan hdim v hspan_v
  refine ⟨equivAlg4OfBasis b fun j k ↦ ?_⟩
  have hbv : ∀ i : Fin 4, b i = v i := fun i ↦
    coe_basisOfTopLeSpanOfCardEqFinrank (R := K) v _ _ ▸ rfl
  have hb0 : b 0 = e0 := by rw [hbv 0]; simp [v]
  have hb1 : b 1 = e1 := by rw [hbv 1]; simp [v]
  have hb2 : b 2 = e2 := by rw [hbv 2]; simp [v]
  have hb3 : b 3 = e3 := by rw [hbv 3]; simp [v]
  have hmap_zero : b.equivFun (0 : B) = 0 := map_zero _
  have hmap_e2 : b.equivFun e2 = Pi.single 2 1 := by
    ext m; rw [← hb2, b.equivFun_self, Pi.single_apply]; simp only [eq_comm]
  have hmap_neg_e2 : b.equivFun (-e2) = -Pi.single 2 1 := by rw [map_neg, hmap_e2]
  have hmul_val : ∀ j k : Fin 4, b.equivFun (b j * b k) =
      if j = 0 ∧ k = 1 then Pi.single 2 1 else if j = 1 ∧ k = 0 then -Pi.single 2 1
      else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [hb0, hb1, hb2, hb3, hanti.mul_self,
        (hL1_ann e2 he2_mem e0).1, (hL1_ann e2 he2_mem e1).1, (hL1_ann e2 he2_mem e3).1,
        (hL1_ann e2 he2_mem e0).2, (hL1_ann e2 he2_mem e1).2, (hL1_ann e2 he2_mem e3).2,
        he01, he10, he03, he13, hanti.mul_swap e3 e0, hanti.mul_swap e3 e1,
        hmap_zero, hmap_e2, hmap_neg_e2]
  rw [hmul_val]; ext i; fin_cases j <;> fin_cases k <;> fin_cases i <;> simp

private lemma dimFour_case_finrank_two
    {K B : Type*} [Field K] [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (hanti : NonAssocAlg.IsAnticommutativeMul B)
    (hnil : NonAssocAlg.IsNilpotentAlg K B)
    (hdim : Module.finrank K B = 4)
    (hL1 : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K B 1) = 2) :
    Nonempty (B ≃ₙₐ[K] Alg4_3 K) := by
  have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ hdim
  set L1 := NonAssocAlg.lowerCentralSubmodule K B 1
  set L2 := NonAssocAlg.lowerCentralSubmodule K B 2
  set L3 := NonAssocAlg.lowerCentralSubmodule K B 3
  have hL2_lt : L2 < L1 := by
    refine lt_of_le_of_ne (NonAssocAlg.lowerCentralSubmodule_succ_le K B 1) fun heq ↦ ?_
    obtain ⟨m, hm⟩ := hnil
    have hbot : NonAssocAlg.lowerCentralSubmodule K B 1 = ⊥ :=
      (NonAssocAlg.lowerCentralSubmodule_eq_of_eq_succ K B heq (max 1 m)
        (le_max_left 1 m)).symm.trans
        (NonAssocAlg.lowerCentralSubmodule_eq_bot_of_le K B (le_max_right 1 m) hm)
    rw [show L1 = NonAssocAlg.lowerCentralSubmodule K B 1 from rfl, hbot, finrank_bot] at hL1
    omega
  have hL2_ne_bot : L2 ≠ ⊥ := by
    intro hL2_bot
    obtain ⟨W0, hW0⟩ := Submodule.exists_isCompl L1
    have hdimW0 : Module.finrank K W0 = 2 := by
      have hsum := finrank_add_finrank_of_isCompl' hW0
      omega
    let bW0 : Module.Basis (Fin 2) K W0 := Module.finBasisOfFinrankEq K W0 hdimW0
    let w0 : B := (bW0 0).1
    let w1 : B := (bW0 1).1
    have hL1_ann0 : ∀ x ∈ L1, ∀ y : B, x * y = 0 ∧ y * x = 0 := by
      intro x hx y
      have h1 : x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 2 := by
        rw [NonAssocAlg.lowerCentralSubmodule_succ K B 1]
        exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
      have h2 : y * x ∈ NonAssocAlg.lowerCentralSubmodule K B 2 := by
        rw [NonAssocAlg.lowerCentralSubmodule_succ K B 1]
        exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
      change x * y ∈ L2 at h1
      change y * x ∈ L2 at h2
      rw [hL2_bot, Submodule.mem_bot] at h1 h2
      exact ⟨h1, h2⟩
    have hL1_le_span : L1 ≤ Submodule.span K ({w0 * w1} : Set B) := by
      change NonAssocAlg.lowerCentralSubmodule K B 1 ≤ _
      rw [hanti.lowerCentralSubmodule_succ_eq_right 0, NonAssocAlg.mulSubmodule_le_iff]
      intro x _ y _
      have hx_top : x ∈ L1 ⊔ W0 := hW0.sup_eq_top.symm ▸ Submodule.mem_top
      have hy_top : y ∈ L1 ⊔ W0 := hW0.sup_eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx_top with ⟨xL, hxL, xW, hxW, rfl⟩
      rcases Submodule.mem_sup.mp hy_top with ⟨yL, hyL, yW, hyW, rfl⟩
      have hxW_eq : bW0.equivFun ⟨xW, hxW⟩ 0 • w0 + bW0.equivFun ⟨xW, hxW⟩ 1 • w1 = xW := by
        have hs := bW0.sum_equivFun ⟨xW, hxW⟩
        rw [Fin.sum_univ_two] at hs
        exact congrArg Subtype.val hs
      have hyW_eq : bW0.equivFun ⟨yW, hyW⟩ 0 • w0 + bW0.equivFun ⟨yW, hyW⟩ 1 • w1 = yW := by
        have hs := bW0.sum_equivFun ⟨yW, hyW⟩
        rw [Fin.sum_univ_two] at hs
        exact congrArg Subtype.val hs
      rw [add_mul, mul_add, mul_add, (hL1_ann0 xL hxL _).1, (hL1_ann0 xL hxL _).1,
        (hL1_ann0 yL hyL _).2, zero_add, zero_add, zero_add, ← hxW_eq, ← hyW_eq]
      set a0 := bW0.equivFun ⟨xW, hxW⟩ 0
      set a1 := bW0.equivFun ⟨xW, hxW⟩ 1
      set b0 := bW0.equivFun ⟨yW, hyW⟩ 0
      set b1 := bW0.equivFun ⟨yW, hyW⟩ 1
      have hexpr : (a0 • w0 + a1 • w1) * (b0 • w0 + b1 • w1) =
          (a0 * b1 - a1 * b0) • (w0 * w1) := by
        have h1 : (a0 • w0 + a1 • w1) * (b0 • w0 + b1 • w1) =
            (a0 * b1) • (w0 * w1) - (a1 * b0) • (w0 * w1) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hanti.mul_self,
            hanti.mul_swap w1 w0, smul_zero, zero_add, add_zero, smul_neg, smul_smul]
          rw [mul_comm b0 a1, add_comm, ← sub_eq_add_neg, mul_comm b1 a0]
        rw [h1, ← sub_smul]
      rw [hexpr]
      exact Submodule.smul_mem (Submodule.span K ({w0 * w1} : Set B)) _
        (Submodule.subset_span (Set.mem_singleton _))
    have hfin_le := Submodule.finrank_mono hL1_le_span
    have hfin_sp : Module.finrank K (Submodule.span K ({w0 * w1} : Set B)) ≤ 1 := by
      refine (finrank_span_le_card ({w0 * w1} : Set B)).trans ?_
      simp
    omega
  have hdimL2 : Module.finrank K L2 = 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hL2_lt
    have hpos : 0 < Module.finrank K L2 :=
      Nat.pos_of_ne_zero fun h0 ↦ hL2_ne_bot (Submodule.finrank_eq_zero.mp h0)
    omega
  have hL3_lt : L3 < L2 := by
    refine lt_of_le_of_ne (NonAssocAlg.lowerCentralSubmodule_succ_le K B 2) fun heq ↦ ?_
    obtain ⟨m, hm⟩ := hnil
    have hbot := (NonAssocAlg.lowerCentralSubmodule_eq_of_eq_succ K B heq (max 2 m)
      (le_max_left 2 m)).symm.trans
      (NonAssocAlg.lowerCentralSubmodule_eq_bot_of_le K B (le_max_right 2 m) hm)
    exact hL2_ne_bot hbot
  have hL3_bot : L3 = ⊥ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hL3_lt
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hL2_ann : ∀ x ∈ L2, ∀ y : B, x * y = 0 ∧ y * x = 0 := by
    intro x hx y
    have h1 : x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 3 := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ K B 2]
      exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
    have h2 : y * x ∈ NonAssocAlg.lowerCentralSubmodule K B 3 := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ K B 2]
      exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
    change x * y ∈ L3 at h1
    change y * x ∈ L3 at h2
    rw [hL3_bot, Submodule.mem_bot] at h1 h2
    exact ⟨h1, h2⟩
  let bL2 : Module.Basis (Fin 1) K L2 := Module.finBasisOfFinrankEq K L2 hdimL2
  let e3 : B := (bL2 0).1
  have he3_mem : e3 ∈ L2 := (bL2 0).2
  have hL2_span : ∀ x ∈ L2, ∃ c : K, c • e3 = x := by
    intro x hx
    refine ⟨bL2.equivFun ⟨x, hx⟩ 0, ?_⟩
    have hs := bL2.sum_equivFun ⟨x, hx⟩
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
    exact congrArg Subtype.val hs
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L2
  have hdimW : Module.finrank K W = 3 := by
    have hsum := finrank_add_finrank_of_isCompl' hW
    omega
  have hL2_le_L1 : L2 ≤ L1 := NonAssocAlg.lowerCentralSubmodule_succ_le K B 1
  have hL1_split : L2 ⊔ (L1 ⊓ W) = L1 := by
    refine le_antisymm (sup_le hL2_le_L1 inf_le_left) fun x hx ↦ ?_
    have hx_top : x ∈ L2 ⊔ W := hW.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨y, hy, w, hw, rfl⟩
    refine Submodule.mem_sup.mpr ⟨y, hy, w, ⟨?_, hw⟩, rfl⟩
    have hw_eq : y + w - y = w := add_sub_cancel_left y w
    rw [← hw_eq]
    exact Submodule.sub_mem L1 hx (hL2_le_L1 hy)
  have hdim_inf : Module.finrank K ↥(L1 ⊓ W) = 1 := by
    have hdisj : Disjoint L2 (L1 ⊓ W) := hW.disjoint.mono_right inf_le_right
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L2 (L1 ⊓ W)
    rw [hL1_split, hdisj.eq_bot, finrank_bot, add_zero] at hsum
    omega
  let bInf : Module.Basis (Fin 1) K ↥(L1 ⊓ W) := Module.finBasisOfFinrankEq K _ hdim_inf
  let u2 : B := (bInf 0).1
  have hu2_mem_L1 : u2 ∈ L1 := (bInf 0).2.1
  have hL1_span : ∀ x ∈ L1, ∃ a c : K, a • u2 + c • e3 = x := by
    intro x hx
    rw [← hL1_split] at hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rcases hL2_span y hy with ⟨c, rfl⟩
    have hz_eq : bInf.equivFun ⟨z, hz⟩ 0 • u2 = z := by
      have hs := bInf.sum_equivFun ⟨z, hz⟩
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
      exact congrArg Subtype.val hs
    refine ⟨bInf.equivFun ⟨z, hz⟩ 0, c, ?_⟩
    rw [hz_eq, add_comm]
  let Ksub : Submodule K W := (L1 ⊓ W).comap W.subtype
  have hdimKsub : Module.finrank K Ksub = 1 := by
    have heq : Ksub.map W.subtype = L1 ⊓ W :=
      (Submodule.map_comap_eq W.subtype (L1 ⊓ W)).trans
        (by rw [Submodule.range_subtype]; exact inf_of_le_right inf_le_right)
    rw [← hdim_inf, ← heq]
    exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype Ksub).finrank_eq
  obtain ⟨Usub, hUsub⟩ := Submodule.exists_isCompl Ksub
  have hdimUsub : Module.finrank K Usub = 2 := by
    have hsum := finrank_add_finrank_of_isCompl' hUsub
    omega
  let bU : Module.Basis (Fin 2) K Usub := Module.finBasisOfFinrankEq K Usub hdimUsub
  let u0 : B := ((bU 0).1 : W)
  let u1 : B := ((bU 1).1 : W)
  have hspan_u : ∀ x : B, ∃ c : Fin 4 → K,
      c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • e3 = x := by
    intro x
    have hx_top : x ∈ L2 ⊔ W := hW.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨y, hy, w, hw, rfl⟩
    rcases hL2_span y hy with ⟨c3, rfl⟩
    have hw_top : (⟨w, hw⟩ : W) ∈ Ksub ⊔ Usub := hUsub.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw_top with ⟨k, hk, u, hu, hkw⟩
    have hk_mem : (k : B) ∈ L1 ⊓ W := hk
    have hk_eq : bInf.equivFun ⟨(k : B), hk_mem⟩ 0 • u2 = (k : B) := by
      have hs := bInf.sum_equivFun ⟨(k : B), hk_mem⟩
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hs
      exact congrArg Subtype.val hs
    have hu_eq : bU.equivFun ⟨u, hu⟩ 0 • u0 + bU.equivFun ⟨u, hu⟩ 1 • u1 = (u : B) := by
      have hs := bU.sum_equivFun ⟨u, hu⟩
      rw [Fin.sum_univ_two] at hs
      exact congrArg (fun z : Usub ↦ ((z.1 : W) : B)) hs
    have hw_val : w = (k : B) + (u : B) := congrArg Subtype.val hkw.symm
    refine ⟨![bU.equivFun ⟨u, hu⟩ 0, bU.equivFun ⟨u, hu⟩ 1,
      bInf.equivFun ⟨(k : B), hk_mem⟩ 0, c3], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    conv_rhs => rw [hw_val, ← hk_eq, ← hu_eq]
    abel
  have hprod_L1 : ∀ x y : B, x * y ∈ L1 := by
    intro x y
    change x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 1
    rw [hanti.lowerCentralSubmodule_succ_eq_right 0]
    exact NonAssocAlg.mul_mem_mulSubmodule trivial trivial
  have hprod_L2 : ∀ x ∈ L1, ∀ y : B, x * y ∈ L2 ∧ y * x ∈ L2 := by
    intro x hx y
    change x * y ∈ NonAssocAlg.lowerCentralSubmodule K B 2 ∧
      y * x ∈ NonAssocAlg.lowerCentralSubmodule K B 2
    rw [NonAssocAlg.lowerCentralSubmodule_succ K B 1]
    exact ⟨Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top),
      Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)⟩
  obtain ⟨a, c01, ha01⟩ := hL1_span (u0 * u1) (hprod_L1 u0 u1)
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul, zero_add] at ha01
    have hu01_L2 : u0 * u1 ∈ L2 := ha01 ▸ Submodule.smul_mem _ c01 he3_mem
    have hu10_L2 : u1 * u0 ∈ L2 := by
      rw [hanti.mul_swap u1 u0]
      exact Submodule.neg_mem _ hu01_L2
    have hL1_le_L2 : L1 ≤ L2 := by
      change NonAssocAlg.lowerCentralSubmodule K B 1 ≤ L2
      rw [hanti.lowerCentralSubmodule_succ_eq_right 0, NonAssocAlg.mulSubmodule_le_iff]
      intro x _ y _
      rcases hspan_u x with ⟨cx, rfl⟩
      rcases hspan_u y with ⟨cy, rfl⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, hanti.mul_self,
        (hL2_ann e3 he3_mem _).1, (hL2_ann e3 he3_mem _).2, smul_zero, add_zero, zero_add]
      repeat' apply Submodule.add_mem L2
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _ hu10_L2)
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _
          (hprod_L2 u2 hu2_mem_L1 u0).1)
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _ hu01_L2)
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _
          (hprod_L2 u2 hu2_mem_L1 u1).1)
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _
          (hprod_L2 u2 hu2_mem_L1 u0).2)
      · exact Submodule.smul_mem L2 _ (Submodule.smul_mem L2 _
          (hprod_L2 u2 hu2_mem_L1 u1).2)
    have hfin_le := Submodule.finrank_mono hL1_le_L2
    omega
  let a0 : B := a⁻¹ • u0
  let v2 : B := a0 * u1
  have hv2_mem_L1 : v2 ∈ L1 := hprod_L1 a0 u1
  have hv2_eq : v2 = u2 + (a⁻¹ * c01) • e3 := by
    simp only [v2, a0, smul_mul_assoc, ← ha01, smul_add, smul_smul, inv_mul_cancel₀ ha_ne,
      one_smul]
  obtain ⟨α, hα_eq⟩ := hL2_span (a0 * v2) (hprod_L2 v2 hv2_mem_L1 a0).2
  obtain ⟨β, hβ_eq⟩ := hL2_span (u1 * v2) (hprod_L2 v2 hv2_mem_L1 u1).2
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨hα0, hβ0⟩ := hall
    rw [hα0, zero_smul] at hα_eq
    rw [hβ0, zero_smul] at hβ_eq
    have hv2_a0 : v2 * a0 = 0 := by rw [hanti.mul_swap v2 a0, hα_eq.symm, neg_zero]
    have hv2_u1 : v2 * u1 = 0 := by rw [hanti.mul_swap v2 u1, hβ_eq.symm, neg_zero]
    have hL1_le_v2 : L1 ≤ Submodule.span K ({v2} : Set B) := by
      change NonAssocAlg.lowerCentralSubmodule K B 1 ≤ _
      rw [hanti.lowerCentralSubmodule_succ_eq_right 0, NonAssocAlg.mulSubmodule_le_iff]
      intro x _ y _
      rcases hspan_u x with ⟨cx, rfl⟩
      rcases hspan_u y with ⟨cy, rfl⟩
      have hdecomp_v : ∀ z : B, ∃ d : Fin 4 → K,
          d 0 • a0 + d 1 • u1 + d 2 • v2 + d 3 • e3 = z := by
        intro z
        rcases hspan_u z with ⟨d, rfl⟩
        refine ⟨![a * d 0, d 1, d 2, d 3 - d 2 * (a⁻¹ * c01)], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          a0, hv2_eq, smul_smul, mul_right_comm a (d 0) a⁻¹, mul_inv_cancel₀ ha_ne,
          one_mul, smul_add, sub_smul]
        abel
      rcases hdecomp_v (cx 0 • u0 + cx 1 • u1 + cx 2 • u2 + cx 3 • e3) with ⟨dx, hdx⟩
      rcases hdecomp_v (cy 0 • u0 + cy 1 • u1 + cy 2 • u2 + cy 3 • e3) with ⟨dy, hdy⟩
      rw [← hdx, ← hdy]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hanti.mul_self,
        (hL2_ann e3 he3_mem _).1, (hL2_ann e3 he3_mem _).2,
        hα_eq.symm, hβ_eq.symm, hv2_a0, hv2_u1, hanti.mul_swap u1 a0,
        smul_zero, zero_add, add_zero, smul_neg, smul_smul]
      have hcoeff : -((dy 0 * dx 1) • v2) + (dy 1 * dx 0) • v2 =
          (dy 1 * dx 0 - dy 0 * dx 1) • v2 := by
        rw [sub_smul]
        abel
      change -((dy 0 * dx 1) • v2) + (dy 1 * dx 0) • v2 ∈ Submodule.span K ({v2} : Set B)
      rw [hcoeff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hfin_le := Submodule.finrank_mono hL1_le_v2
    have hfin_sp : Module.finrank K (Submodule.span K ({v2} : Set B)) ≤ 1 := by
      refine (finrank_span_le_card ({v2} : Set B)).trans ?_
      simp
    omega
  have hex_good : ∃ (b0 b1 b2 : B) (γ : K),
      γ ≠ 0 ∧ b0 * b1 = b2 ∧ b0 * b2 = γ • e3 ∧ b1 * b2 = 0 ∧
      (∀ x : B, ∃ c : Fin 4 → K, c 0 • b0 + c 1 • b1 + c 2 • b2 + c 3 • e3 = x) := by
    have hspan_v : ∀ x : B, ∃ d : Fin 4 → K,
        d 0 • a0 + d 1 • u1 + d 2 • v2 + d 3 • e3 = x := by
      intro x
      rcases hspan_u x with ⟨d, rfl⟩
      refine ⟨![a * d 0, d 1, d 2, d 3 - d 2 * (a⁻¹ * c01)], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        a0, hv2_eq, smul_smul, mul_right_comm a (d 0) a⁻¹, mul_inv_cancel₀ ha_ne,
        one_mul, smul_add, sub_smul]
      abel
    rcases hαβ with hα_ne | hβ_ne
    · let δ : K := β * α⁻¹
      refine ⟨a0, u1 - δ • a0, v2, α, hα_ne, ?_, hα_eq.symm, ?_, fun x ↦ ?_⟩
      · simp only [sub_eq_add_neg, mul_add, mul_neg, mul_smul_comm, hanti.mul_self a0,
          smul_zero, neg_zero, add_zero]
        rfl
      · simp only [sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, hβ_eq.symm,
          hα_eq.symm, δ, smul_smul]
        rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one, add_neg_cancel]
      · rcases hspan_v x with ⟨d, rfl⟩
        refine ⟨![d 0 + d 1 * δ, d 1, d 2, d 3], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_smul, smul_sub, smul_smul]
        abel
    · let δ : K := α * β⁻¹
      have hnegβ : -β ≠ 0 := neg_ne_zero.mpr hβ_ne
      refine ⟨u1, a0 - δ • u1, -v2, -β, hnegβ, ?_, ?_, ?_, fun x ↦ ?_⟩
      · simp only [sub_eq_add_neg, mul_add, mul_neg, mul_smul_comm, hanti.mul_self u1,
          smul_zero, neg_zero, add_zero, hanti.mul_swap u1 a0]
        rfl
      · simp only [mul_neg, hβ_eq.symm, neg_smul]
      · simp only [sub_eq_add_neg, add_mul, neg_mul, mul_neg, smul_mul_assoc,
          hα_eq.symm, hβ_eq.symm, δ, smul_smul]
        rw [mul_assoc, inv_mul_cancel₀ hβ_ne, mul_one, add_neg_cancel, neg_zero]
      · rcases hspan_v x with ⟨d, rfl⟩
        refine ⟨![d 1 + d 0 * δ, d 0, -d 2, d 3], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_smul, smul_sub, smul_smul, neg_smul, smul_neg, neg_neg]
        abel
  rcases hex_good with ⟨e0, e1, e2, γ, hγ, he01, he02, he12, hspan_e⟩
  obtain ⟨w3, hw3⟩ : ∃ w3 : B, w3 = γ • e3 := ⟨γ • e3, rfl⟩
  rw [← hw3] at he02
  have hw3_ann : ∀ y : B, w3 * y = 0 ∧ y * w3 = 0 := by
    intro y
    refine ⟨?_, ?_⟩
    · simp only [hw3, smul_mul_assoc, (hL2_ann e3 he3_mem y).1, smul_zero]
    · simp only [hw3, mul_smul_comm, (hL2_ann e3 he3_mem y).2, smul_zero]
  let v : Fin 4 → B := ![e0, e1, e2, w3]
  have hspan_v : ∀ x : B, ∃ c : Fin 4 → K, ∑ i : Fin 4, c i • v i = x := by
    intro x
    rcases hspan_e x with ⟨c, rfl⟩
    refine ⟨![c 0, c 1, c 2, c 3 * γ⁻¹], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [v, hw3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_smul, mul_assoc, inv_mul_cancel₀ hγ, mul_one]
  let b : Module.Basis (Fin 4) K B := basisFourOfSpan hdim v hspan_v
  refine ⟨equivAlg4OfBasis b fun j k ↦ ?_⟩
  have hbv : ∀ i : Fin 4, b i = v i := fun i ↦
    coe_basisOfTopLeSpanOfCardEqFinrank (R := K) v _ _ ▸ rfl
  have hb0 : b 0 = e0 := by rw [hbv 0]; simp [v]
  have hb1 : b 1 = e1 := by rw [hbv 1]; simp [v]
  have hb2 : b 2 = e2 := by rw [hbv 2]; simp [v]
  have hb3 : b 3 = w3 := by rw [hbv 3]; simp [v]
  have hmap_zero : b.equivFun (0 : B) = 0 := map_zero _
  have hmap_e2 : b.equivFun e2 = Pi.single 2 1 := by
    ext m; rw [← hb2, b.equivFun_self, Pi.single_apply]; simp only [eq_comm]
  have hmap_neg_e2 : b.equivFun (-e2) = -Pi.single 2 1 := by rw [map_neg, hmap_e2]
  have hmap_w3 : b.equivFun w3 = Pi.single 3 1 := by
    ext m; rw [← hb3, b.equivFun_self, Pi.single_apply]; simp only [eq_comm]
  have hmap_neg_w3 : b.equivFun (-w3) = -Pi.single 3 1 := by rw [map_neg, hmap_w3]
  have hmul_val : ∀ j k : Fin 4, b.equivFun (b j * b k) =
      if j = 0 ∧ k = 1 then Pi.single 2 1 else if j = 1 ∧ k = 0 then -Pi.single 2 1
      else if j = 0 ∧ k = 2 then Pi.single 3 1 else if j = 2 ∧ k = 0 then -Pi.single 3 1
      else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [hb0, hb1, hb2, hb3, hanti.mul_self,
        (hw3_ann e0).1, (hw3_ann e1).1, (hw3_ann e2).1,
        (hw3_ann e0).2, (hw3_ann e1).2, (hw3_ann e2).2,
        he01, he02, he12, hanti.mul_swap e1 e0, hanti.mul_swap e2 e0, hanti.mul_swap e2 e1,
        hmap_zero, hmap_e2, hmap_neg_e2, hmap_w3, hmap_neg_w3]
  rw [hmul_val]; ext i; fin_cases j <;> fin_cases k <;> fin_cases i <;> simp

/-- Every 4-dimensional nilpotent anticommutative algebra `B` over any field `K`
is isomorphic to `Alg4_1 K`, `Alg4_2 K`, or `Alg4_3 K`. -/
theorem dimFour_nilpotent_anticommutative_classification
    (K : Type*) [Field K]
    (B : Type*) [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (hanti : NonAssocAlg.IsAnticommutativeMul B)
    (hnil : NonAssocAlg.IsNilpotentAlg K B)
    (hdim : Module.finrank K B = 4) :
    Nonempty (B ≃ₙₐ[K] Alg4_1 K) ∨
      Nonempty (B ≃ₙₐ[K] Alg4_2 K) ∨
      Nonempty (B ≃ₙₐ[K] Alg4_3 K) := by
  have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ hdim
  have hle2 : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K B 1) ≤ 2 := by
    have h := hanti.finrank_lowerCentralSubmodule_one_le hnil (by omega)
    omega
  rcases Nat.le_iff_lt_or_eq.mp hle2 with hlt2 | heq2
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
    · left
      have h0 : Module.finrank K (NonAssocAlg.lowerCentralSubmodule K B 1) = 0 := by omega
      have hL1_bot : NonAssocAlg.lowerCentralSubmodule K B 1 = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hzero : ∀ x y : B, x * y = 0 := by
        rw [hanti.lowerCentralSubmodule_succ_eq_right 0,
          NonAssocAlg.mulSubmodule_eq_bot_iff] at hL1_bot
        exact fun x y ↦ hL1_bot x trivial y trivial
      let b : Module.Basis (Fin 4) K B := Module.finBasisOfFinrankEq K B hdim
      refine ⟨equivAlg4OfBasis b fun j k ↦ ?_⟩
      simp [hzero]
    · right
      left
      exact dimFour_case_finrank_one hanti hnil hdim heq1
  · right
    right
    exact dimFour_case_finrank_two hanti hnil hdim heq2

end DimFourClassification

/-! ### 3. Tortkara Property of Central Extensions of `Alg4_1` and `Alg4_2` -/

section CentralExtensionsAlg4

/-- Every central extension of `Alg4_1 K` is a Tortkara algebra. -/
theorem isTortkaraAlg_centralExt_alg4_1
    (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (θ : twoCocycle K (Alg4_1 K) V) :
    NonAssocAlg.IsTortkaraAlg (CentralExt θ) := by
  refine ⟨(isAnticommutativeMul_centralExt θ).mpr (isAnticommutativeMul_alg4_1 K), fun a b c ↦ ?_⟩
  have hzero : ∀ x y : Alg4_1 K, x * y = 0 := fun x y ↦ by ext i; simp
  ext
  · simp [NonAssocAlg.algJacobian_apply, hzero]
  · simp [NonAssocAlg.algJacobian_apply, hzero]

/-- Every central extension of `Alg4_2 K` is a Tortkara algebra. -/
theorem isTortkaraAlg_centralExt_alg4_2
    (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (θ : twoCocycle K (Alg4_2 K) V) :
    NonAssocAlg.IsTortkaraAlg (CentralExt θ) := by
  refine ⟨(isAnticommutativeMul_centralExt θ).mpr (isAnticommutativeMul_alg4_2 K), fun a b c ↦ ?_⟩
  let e2 : Alg4_2 K := ⟨Pi.single 2 1⟩
  have hprod : ∀ x y : Alg4_2 K, x * y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) • e2 := by
    intro x y
    ext i
    fin_cases i <;> simp [e2]
  ext
  · rw [NonAssocAlg.algJacobian_apply]
    simp [alg4_2_mul_mul_eq_zero]
  · simp only [LinearMap.BilinAlg.mul_val, centralExtMul_apply, NonAssocAlg.algJacobian_apply,
      LinearMap.BilinAlg.add_val, Prod.fst_add, alg4_2_mul_mul_eq_zero, add_zero, map_zero,
      LinearMap.zero_apply]
    simp only [hprod a.val.1 b.val.1, hprod c.val.1 b.val.1,
      map_smul, LinearMap.smul_apply, twoCocycle_self, smul_zero]

end CentralExtensionsAlg4

/-! ### 4. Second Cohomology, Tortkara Subspace, and Automorphism Group of `Alg4_3` -/

section CohomologyAndAutAlg4_3

/-- Elementary skew-symmetric `2`-cocycle `Δ_{ij}` on `Alg4_3 K` sending `(x, y)` to
`x i * y j - x j * y i`. -/
def delta4 (K : Type*) [Field K] (i j : Fin 4) : twoCocycle K (Alg4_3 K) K where
  val :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x.val i * y.val j - x.val j * y.val i
          map_add' := fun y₁ y₂ ↦ by simp; ring
          map_smul' := fun r y ↦ by simp; ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp
        ring
      map_smul' := fun r x ↦ by
        ext y
        simp
        ring }
  property x := by
    simp
    ring

@[simp, grind =]
theorem delta4_apply (K : Type*) [Field K] (i j : Fin 4) (x y : Alg4_3 K) :
    ((delta4 K i j : twoCocycle K (Alg4_3 K) K) : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) x y =
      x.val i * y.val j - x.val j * y.val i := rfl

/-- Explicit `2`-cocycle on `Alg4_3 K` with cohomology coordinates `a : Fin 4 → K` along
`[Δ₁₄], [Δ₂₃], [Δ₂₄], [Δ₃₄]`. -/
def cocycleOfCoords4_3 (K : Type*) [Field K] (a : Fin 4 → K) : twoCocycle K (Alg4_3 K) K :=
  a 0 • delta4 K 0 3 + a 1 • delta4 K 1 2 + a 2 • delta4 K 1 3 + a 3 • delta4 K 2 3

@[simp, grind =]
theorem cocycleOfCoords4_3_apply (K : Type*) [Field K] (a : Fin 4 → K) (x y : Alg4_3 K) :
    ((cocycleOfCoords4_3 K a : twoCocycle K (Alg4_3 K) K) :
      Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) x y =
      a 0 * (x.val 0 * y.val 3 - x.val 3 * y.val 0) +
        a 1 * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
        a 2 * (x.val 1 * y.val 3 - x.val 3 * y.val 1) +
        a 3 * (x.val 2 * y.val 3 - x.val 3 * y.val 2) := rfl

private lemma alg4_3_expand_elem (K : Type*) [CommRing K] (x : Alg4_3 K) :
    x = x.val 0 • ⟨Pi.single 0 1⟩ + x.val 1 • ⟨Pi.single 1 1⟩ +
      x.val 2 • ⟨Pi.single 2 1⟩ + x.val 3 • ⟨Pi.single 3 1⟩ := by
  ext i
  fin_cases i <;> simp

private lemma twoCocycle_alg4_3_expand (K : Type*) [Field K]
    (θ : twoCocycle K (Alg4_3 K) K) (x y : Alg4_3 K) :
    (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) x y =
      (x.val 0 * y.val 1 - x.val 1 * y.val 0) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 1 1⟩ +
      (x.val 0 * y.val 2 - x.val 2 * y.val 0) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 2 1⟩ +
      (x.val 0 * y.val 3 - x.val 3 * y.val 0) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 3 1⟩ +
      (x.val 1 * y.val 2 - x.val 2 * y.val 1) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 2 1⟩ +
      (x.val 1 * y.val 3 - x.val 3 * y.val 1) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 3 1⟩ +
      (x.val 2 * y.val 3 - x.val 3 * y.val 2) *
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩ := by
  have h10 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 0 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 1 1⟩ :=
    twoCocycle_swap θ _ _
  have h20 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 0 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 2 1⟩ :=
    twoCocycle_swap θ _ _
  have h30 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 3 1⟩ ⟨Pi.single 0 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 3 1⟩ :=
    twoCocycle_swap θ _ _
  have h21 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 1 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 2 1⟩ :=
    twoCocycle_swap θ _ _
  have h31 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 3 1⟩ ⟨Pi.single 1 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 3 1⟩ :=
    twoCocycle_swap θ _ _
  have h32 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 3 1⟩ ⟨Pi.single 2 1⟩ =
      -(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩ :=
    twoCocycle_swap θ _ _
  conv_lhs => rw [alg4_3_expand_elem K x, alg4_3_expand_elem K y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    twoCocycle_self θ, h10, h20, h30, h21, h31, h32]
  ring

private def evalCohom4_3 (K : Type*) [Field K] : twoCocycle K (Alg4_3 K) K →ₗ[K] (Fin 4 → K) where
  toFun θ :=
    ![(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 3 1⟩,
      (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 2 1⟩,
      (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 3 1⟩,
      (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩]
  map_add' θ₁ θ₂ := by
    ext i
    fin_cases i <;> rfl
  map_smul' r θ := by
    ext i
    fin_cases i <;> rfl

private lemma ker_evalCohom4_3 (K : Type*) [Field K] :
    LinearMap.ker (evalCohom4_3 K) =
      twoCoboundary K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) := by
  ext θ
  rw [LinearMap.mem_ker, mem_twoCoboundary_iff]
  refine ⟨fun hker ↦ ?_, ?_⟩
  · have h03 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 3 1⟩ = 0 :=
      congrFun hker 0
    have h12 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 2 1⟩ = 0 :=
      congrFun hker 1
    have h13 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 3 1⟩ = 0 :=
      congrFun hker 2
    have h23 : (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩ = 0 :=
      congrFun hker 3
    let c01 := (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 1 1⟩
    let c02 := (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 2 1⟩
    refine ⟨{ toFun := fun x ↦ x.val 2 * c01 + x.val 3 * c02
              map_add' := fun x y ↦ by simp; ring
              map_smul' := fun r x ↦ by simp; ring }, ?_⟩
    ext x y
    rw [coboundaryMap_apply, twoCocycle_alg4_3_expand K θ x y]
    simp [c01, c02, h03, h12, h13, h23]
  · rintro ⟨f, rfl⟩
    have hm03 : (⟨Pi.single 0 1⟩ : Alg4_3 K) * ⟨Pi.single 3 1⟩ = 0 := by ext j; fin_cases j <;> simp
    have hm12 : (⟨Pi.single 1 1⟩ : Alg4_3 K) * ⟨Pi.single 2 1⟩ = 0 := by ext j; fin_cases j <;> simp
    have hm13 : (⟨Pi.single 1 1⟩ : Alg4_3 K) * ⟨Pi.single 3 1⟩ = 0 := by ext j; fin_cases j <;> simp
    have hm23 : (⟨Pi.single 2 1⟩ : Alg4_3 K) * ⟨Pi.single 3 1⟩ = 0 := by ext j; fin_cases j <;> simp
    ext i
    fin_cases i <;> simp [evalCohom4_3, hm03, hm12, hm13, hm23]

private lemma surjective_evalCohom4_3 (K : Type*) [Field K] :
    Function.Surjective (evalCohom4_3 K) := by
  intro a
  refine ⟨cocycleOfCoords4_3 K a, ?_⟩
  ext i
  fin_cases i <;> simp [evalCohom4_3]

end CohomologyAndAutAlg4_3

end Papers.arxiv_2203_03416

end

public section

namespace Papers.arxiv_2203_03416

section CohomologyEquivAlg4_3

/-- Explicit `K`-linear isomorphism `H²(Alg4_3 K, K) ≃ₗ[K] (Fin 4 → K)` sending
`[delta4 K 0 3]`, `[delta4 K 1 2]`, `[delta4 K 1 3]`, `[delta4 K 2 3]` to the standard basis
vectors `0, 1, 2, 3`. -/
noncomputable def secondCohomologyAlg4_3Equiv (K : Type*) [Field K] :
    secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) ≃ₗ[K] (Fin 4 → K) :=
  (Submodule.quotEquivOfEq _ _ (ker_evalCohom4_3 K).symm).trans
    (LinearMap.quotKerEquivOfSurjective (evalCohom4_3 K) (surjective_evalCohom4_3 K))

@[simp, grind =]
theorem secondCohomologyAlg4_3Equiv_mk (K : Type*) [Field K]
    (θ : twoCocycle K (Alg4_3 K) K) :
    secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ) =
      ![(θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 0 1⟩ ⟨Pi.single 3 1⟩,
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 2 1⟩,
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 1 1⟩ ⟨Pi.single 3 1⟩,
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩] := by
  rw [secondCohomologyAlg4_3Equiv]
  rfl

@[simp, grind =]
theorem secondCohomologyAlg4_3Equiv_symm_apply (K : Type*) [Field K] (a : Fin 4 → K) :
    (secondCohomologyAlg4_3Equiv K).symm a =
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleOfCoords4_3 K a) := by
  apply (secondCohomologyAlg4_3Equiv K).injective
  rw [LinearEquiv.apply_symm_apply, secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp

theorem secondCohomologyAlg4_3Equiv_delta4_zero_three (K : Type*) [Field K] :
    secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (delta4 K 0 3)) =
      Pi.single 0 1 := by
  rw [secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp

theorem secondCohomologyAlg4_3Equiv_delta4_one_two (K : Type*) [Field K] :
    secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (delta4 K 1 2)) =
      Pi.single 1 1 := by
  rw [secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp

theorem secondCohomologyAlg4_3Equiv_delta4_one_three (K : Type*) [Field K] :
    secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (delta4 K 1 3)) =
      Pi.single 2 1 := by
  rw [secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp

theorem secondCohomologyAlg4_3Equiv_delta4_two_three (K : Type*) [Field K] :
    secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (delta4 K 2 3)) =
      Pi.single 3 1 := by
  rw [secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp

/-- A `2`-cocycle `θ` on `Alg4_3 K` satisfies the Tortkara cocycle condition if and only if the
`[Δ₃₄]`-coordinate (index `3`) of `[θ]` vanishes. -/
theorem twoCocycle_alg4_3_tortkara_iff (K : Type*) [Field K]
    (θ : twoCocycle K (Alg4_3 K) K) :
    (∀ a b c : Alg4_3 K,
      (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) (a * b) (c * b) =
        (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) (NonAssocAlg.algJacobian a b c) b) ↔
      (secondCohomologyAlg4_3Equiv K
        (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ)) 3 = 0 := by
  have hjac : ∀ a b c : Alg4_3 K, NonAssocAlg.algJacobian a b c = 0 := by
    intro a b c
    ext i
    fin_cases i <;> simp [NonAssocAlg.algJacobian_apply]; ring
  have hlhs : ∀ a b c : Alg4_3 K,
      (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) (a * b) (c * b) =
        ((a.val 0 * b.val 1 - a.val 1 * b.val 0) * (c.val 0 * b.val 2 - c.val 2 * b.val 0) -
          (a.val 0 * b.val 2 - a.val 2 * b.val 0) * (c.val 0 * b.val 1 - c.val 1 * b.val 0)) *
          (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩ := by
    intro a b c
    rw [twoCocycle_alg4_3_expand K θ (a * b) (c * b)]
    simp
  rw [secondCohomologyAlg4_3Equiv_mk]
  simp only [Matrix.cons_val, hjac, map_zero, LinearMap.zero_apply, hlhs]
  refine ⟨fun h ↦ ?_, fun h a b c ↦ by simp [h]⟩
  have hspec := h ⟨Pi.single 1 1⟩ ⟨Pi.single 0 1⟩ ⟨Pi.single 2 1⟩
  simp only [Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
    Fin.reduceEq, mul_zero, mul_one, zero_sub, sub_zero, neg_mul, one_mul, neg_neg] at hspec
  exact hspec

end CohomologyEquivAlg4_3

end Papers.arxiv_2203_03416

end

@[expose] public section

namespace Papers.arxiv_2203_03416

section AutAlg4_3

/-- Pullback `(φ · θ)(x, y) = θ(φ x, φ y)` of a `2`-cocycle `θ` along a `NonUnitalAlgEquiv`. -/
def cocyclePullback {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V] (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    twoCocycle K A V where
  val :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (θ : A →ₗ[K] A →ₗ[K] V) (φ x) (φ y)
          map_add' := fun y₁ y₂ ↦ by simp
          map_smul' := fun r y ↦ by simp }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp
      map_smul' := fun r x ↦ by
        ext y
        simp }
  property x := twoCocycle_self θ (φ x)

@[simp, grind =]
theorem cocyclePullback_apply {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V] (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) (x y : A) :
    ((cocyclePullback φ θ : twoCocycle K A V) : A →ₗ[K] A →ₗ[K] V) x y =
      (θ : A →ₗ[K] A →ₗ[K] V) (φ x) (φ y) := rfl

/-- Induced `K`-linear action `[θ] ↦ [φ · θ]` of `φ : A ≃ₙₐ[K] A` on `secondCohomology`. -/
def cohomPullback {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    [AddCommGroup V] [Module K V] {hanti : NonAssocAlg.IsAnticommutativeMul A}
    (φ : A ≃ₙₐ[K] A) :
    secondCohomology K A V hanti →ₗ[K] secondCohomology K A V hanti :=
  Submodule.mapQ (twoCoboundary K A V hanti) (twoCoboundary K A V hanti)
    { toFun := cocyclePullback φ
      map_add' := fun _ _ ↦ by ext x y; rfl
      map_smul' := fun _ _ ↦ by ext x y; rfl }
    fun θ hθ ↦ by
      rcases (mem_twoCoboundary_iff K A V hanti).mp hθ with ⟨f, rfl⟩
      rw [Submodule.mem_comap, mem_twoCoboundary_iff]
      let φlin : A →ₗ[K] A :=
        (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) φ).toLinearMap
      refine ⟨f.comp φlin, Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)⟩
      simp [φlin]

@[simp, grind =]
theorem cohomPullback_mk {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    [AddCommGroup V] [Module K V] {hanti : NonAssocAlg.IsAnticommutativeMul A}
    (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    cohomPullback (hanti := hanti) φ (secondCohomologyMk K A V hanti θ) =
      secondCohomologyMk K A V hanti (cocyclePullback φ θ) := by
  exact Submodule.mapQ_apply _ _ _ θ

/-- Parameters `(x, z, y, u, v, h, g)` with `x * z ≠ 0` specifying an automorphism of `Alg4_3 K`. -/
@[ext]
structure AutAlg4_3Param (K : Type*) [Field K] where
  /-- `(0, 0)` entry of the automorphism matrix. -/
  x : K
  /-- `(1, 1)` entry of the automorphism matrix. -/
  z : K
  /-- `(1, 0)` entry of the automorphism matrix. -/
  y : K
  /-- `(2, 0)` entry of the automorphism matrix. -/
  u : K
  /-- `(2, 1)` entry of the automorphism matrix. -/
  v : K
  /-- `(3, 0)` entry of the automorphism matrix. -/
  h : K
  /-- `(3, 1)` entry of the automorphism matrix. -/
  g : K
  /-- Invertibility condition `x * z ≠ 0`. -/
  hxz : x * z ≠ 0

/-- The automorphism of `Alg4_3 K` with lower-triangular matrix
`[[x, 0, 0, 0], [y, z, 0, 0], [u, v, x*z, 0], [h, g, x*v, x^2*z]]`. -/
def autAlg4_3OfParam {K : Type*} [Field K] (p : AutAlg4_3Param K) :
    Alg4_3 K ≃ₙₐ[K] Alg4_3 K where
  toFun w :=
    ⟨![p.x * w.val 0,
       p.y * w.val 0 + p.z * w.val 1,
       p.u * w.val 0 + p.v * w.val 1 + p.x * p.z * w.val 2,
       p.h * w.val 0 + p.g * w.val 1 + p.x * p.v * w.val 2 + p.x ^ 2 * p.z * w.val 3]⟩
  invFun w :=
    let w0 := p.x⁻¹ * w.val 0
    let w1 := p.z⁻¹ * (w.val 1 - p.y * w0)
    let w2 := (p.x * p.z)⁻¹ * (w.val 2 - p.u * w0 - p.v * w1)
    let w3 := (p.x ^ 2 * p.z)⁻¹ * (w.val 3 - p.h * w0 - p.g * w1 - p.x * p.v * w2)
    ⟨![w0, w1, w2, w3]⟩
  left_inv w := by
    have hx : p.x ≠ 0 := left_ne_zero_of_mul p.hxz
    have hz : p.z ≠ 0 := right_ne_zero_of_mul p.hxz
    ext i
    fin_cases i <;> simp <;> field_simp [hx, hz] <;> ring
  right_inv w := by
    have hx : p.x ≠ 0 := left_ne_zero_of_mul p.hxz
    have hz : p.z ≠ 0 := right_ne_zero_of_mul p.hxz
    ext i
    fin_cases i <;> simp <;> field_simp [hx, hz] <;> ring
  map_mul' a b := by
    ext i
    fin_cases i <;> simp <;> ring
  map_add' a b := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r a := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem autAlg4_3OfParam_apply_val {K : Type*} [Field K] (p : AutAlg4_3Param K) (w : Alg4_3 K) :
    (autAlg4_3OfParam p w).val =
      ![p.x * w.val 0,
        p.y * w.val 0 + p.z * w.val 1,
        p.u * w.val 0 + p.v * w.val 1 + p.x * p.z * w.val 2,
        p.h * w.val 0 + p.g * w.val 1 + p.x * p.v * w.val 2 + p.x ^ 2 * p.z * w.val 3] := rfl

/-- Every `K`-algebra automorphism of `Alg4_3 K` arises from `autAlg4_3OfParam`. -/
theorem autAlg4_3_surjective_param {K : Type*} [Field K] (φ : Alg4_3 K ≃ₙₐ[K] Alg4_3 K) :
    ∃ p : AutAlg4_3Param K, autAlg4_3OfParam p = φ := by
  let e : Fin 4 → Alg4_3 K := fun i ↦ ⟨Pi.single i 1⟩
  let x := (φ (e 0)).val 0
  let y := (φ (e 0)).val 1
  let u := (φ (e 0)).val 2
  let h := (φ (e 0)).val 3
  let a10 := (φ (e 1)).val 0
  let z := (φ (e 1)).val 1
  let v := (φ (e 1)).val 2
  let g := (φ (e 1)).val 3
  have he01 : e 0 * e 1 = e 2 := by
    ext i
    fin_cases i <;> simp [e]
  have he02 : e 0 * e 2 = e 3 := by
    ext i
    fin_cases i <;> simp [e]
  have he12 : e 1 * e 2 = 0 := by
    ext i
    fin_cases i <;> simp [e]
  have hφ2 : φ (e 2) = φ (e 0) * φ (e 1) := by rw [← he01, map_mul]
  have hφ3 : φ (e 3) = φ (e 0) * φ (e 2) := by rw [← he02, map_mul]
  have hφ2_0 : (φ (e 2)).val 0 = 0 := by simp [hφ2]
  have hφ2_1 : (φ (e 2)).val 1 = 0 := by simp [hφ2]
  have hφ2_2 : (φ (e 2)).val 2 = x * z - y * a10 := by simp [hφ2, x, y, a10, z]
  have hφ2_3 : (φ (e 2)).val 3 = x * v - u * a10 := by simp [hφ2, x, u, a10, v]
  have hφ3_0 : (φ (e 3)).val 0 = 0 := by simp [hφ3]
  have hφ3_1 : (φ (e 3)).val 1 = 0 := by simp [hφ3]
  have hφ3_2 : (φ (e 3)).val 2 = 0 := by simp [hφ3, hφ2_0, hφ2_1]
  have hφ3_3 : (φ (e 3)).val 3 = x * (x * z - y * a10) := by
    simp [hφ3, hφ2_0, hφ2_2, x]
  have he3_ne : e 3 ≠ 0 := by
    intro h0
    have hval := congrArg (fun w : Alg4_3 K ↦ w.val 3) h0
    simp [e] at hval
  have hφ3_ne : φ (e 3) ≠ 0 := by
    intro h0
    exact he3_ne (φ.injective (h0.trans (map_zero φ).symm))
  have hφ3_3_ne : (φ (e 3)).val 3 ≠ 0 := by
    intro h0
    apply hφ3_ne
    ext i
    fin_cases i <;> simp [hφ3_0, hφ3_1, hφ3_2, h0]
  rw [hφ3_3] at hφ3_3_ne
  have hdet_ne : x * z - y * a10 ≠ 0 := right_ne_zero_of_mul hφ3_3_ne
  have h12_eq : φ (e 1) * φ (e 2) = 0 := by rw [← map_mul, he12, map_zero]
  have ha10_det : a10 * (x * z - y * a10) = 0 := by
    have h3 := congrArg (fun w : Alg4_3 K ↦ w.val 3) h12_eq
    simp only [LinearMap.BilinAlg.mul_val, alg4_3Mul_apply, Matrix.cons_val, hφ2_0, hφ2_2,
      mul_zero, sub_zero, LinearMap.BilinAlg.zero_val, Pi.zero_apply] at h3
    exact h3
  have ha10 : (φ (e 1)).val 0 = 0 := (mul_eq_zero.mp ha10_det).resolve_right hdet_ne
  have hxz : x * z ≠ 0 := by
    have ha10' : a10 = 0 := ha10
    rw [ha10', mul_zero, sub_zero] at hdet_ne
    exact hdet_ne
  refine ⟨⟨x, z, y, u, v, h, g, hxz⟩, ?_⟩
  ext w i
  conv_lhs => rw [alg4_3_expand_elem K w]
  conv_rhs => rw [alg4_3_expand_elem K w]
  simp only [map_add, map_smul, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (autAlg4_3OfParam ⟨x, z, y, u, v, h, g, hxz⟩ (e 0)).val i = (φ (e 0)).val i := by
    fin_cases i <;> simp [e, x, y, u, h]
  have h1 : (autAlg4_3OfParam ⟨x, z, y, u, v, h, g, hxz⟩ (e 1)).val i = (φ (e 1)).val i := by
    fin_cases i <;> simp [e, ha10, z, v, g]
  have h2 : (autAlg4_3OfParam ⟨x, z, y, u, v, h, g, hxz⟩ (e 2)).val i = (φ (e 2)).val i := by
    have ha10' : a10 = 0 := ha10
    fin_cases i <;> simp [e, hφ2_0, hφ2_1, hφ2_2, hφ2_3, ha10']
  have h3 : (autAlg4_3OfParam ⟨x, z, y, u, v, h, g, hxz⟩ (e 3)).val i = (φ (e 3)).val i := by
    have ha10' : a10 = 0 := ha10
    fin_cases i <;> simp [e, hφ3_0, hφ3_1, hφ3_2, hφ3_3, ha10', sq, mul_assoc]
  rw [h0, h1, h2, h3]

/-- Exact coordinate formula for the action of `autAlg4_3OfParam p` on `H²(Alg4_3 K, K)` in the
ordered basis `[Δ₁₄], [Δ₂₃], [Δ₂₄], [Δ₃₄]`. -/
theorem autAlg4_3OfParam_cohomAction (K : Type*) [Field K]
    (p : AutAlg4_3Param K) (a : Fin 4 → K) :
    secondCohomologyAlg4_3Equiv K
      (cohomPullback (autAlg4_3OfParam p) ((secondCohomologyAlg4_3Equiv K).symm a)) =
      ![p.x ^ 3 * p.z * a 0 + p.x ^ 2 * p.z * p.y * a 2 + p.x ^ 2 * p.z * p.u * a 3,
        p.x * p.z ^ 2 * a 1 + p.x * p.z * p.v * a 2 + p.x * (p.v ^ 2 - p.z * p.g) * a 3,
        p.x ^ 2 * p.z ^ 2 * a 2 + p.x ^ 2 * p.z * p.v * a 3,
        p.x ^ 3 * p.z ^ 2 * a 3] := by
  rw [secondCohomologyAlg4_3Equiv_symm_apply, cohomPullback_mk, secondCohomologyAlg4_3Equiv_mk]
  ext i
  fin_cases i <;> simp <;> ring

end AutAlg4_3

end Papers.arxiv_2203_03416
