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

public import Papers.arxiv_2203_03416.SkjelbredSund
public import Papers.arxiv_2203_03416.DimFourBase

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of `Aut(Alg4_3 K)`-Orbits on `U_s(Alg4_3 K)`

Formalization of Subsections 3.2--3.5 and `n ≥ 9` of Shun Xu (`arXiv:2203.03416`), classifying
the `Aut(Alg4_3 K)`-orbits on the non-Tortkara admissible Grassmannian `U_s(Alg4_3 K)` for every
dimension `s : ℕ` over an arbitrary field `K`:

1. **Coordinate characterization of `U_s(Alg4_3 K)`**:
   - Agreement of `autActCohom` and `cohomPullback` (`autActCohom_eq_cohomPullback`).
   - Characterization `mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff`: a subspace
     `W ∈ Grassmannian K s (secondCohomology K (Alg4_3 K) K _)` lies in `U_s(Alg4_3 K)` iff
     some `w ∈ W.submodule` has nonzero `[Δ₃₄]`-coordinate
      `(secondCohomologyAlg4_3Equiv K w) 3 ≠ 0`.
2. **Orbit index type and explicit representatives (`UOrbitIndex`, `repUCocycle`, `repU`)**:
   - `1` orbit for `s = 1` (`[Δ₃₄]`).
   - `4` orbits for `s = 2`: `W₁ = ⟨[Δ₃₄], [Δ₂₄]⟩`, `W₂ = ⟨[Δ₃₄], [Δ₂₃]⟩`,
     `W₃ = ⟨[Δ₃₄], [Δ₁₄]⟩`, and `W₄ = ⟨[Δ₃₄], [Δ₂₃] + [Δ₁₄]⟩`.
   - `4` orbits for `s = 3`: `W₁ = ⟨[Δ₃₄], [Δ₂₄], [Δ₂₃]⟩`, `W₂ = ⟨[Δ₃₄], [Δ₂₄], [Δ₁₄]⟩`,
     `W₃ = ⟨[Δ₃₄], [Δ₁₄], [Δ₂₃]⟩`, and `W₄ = ⟨[Δ₃₄], [Δ₂₄], [Δ₁₄] + [Δ₂₃]⟩`.
   - `1` orbit for `s = 4`: `⟨[Δ₁₄], [Δ₂₃], [Δ₂₄], [Δ₃₄]⟩ = H²(Alg4_3 K, K)`.
   - `0` orbits for `s = 0` and `5 ≤ s`.
3. **Complete orbit classification (`orbit_U_equiv`)**:
   - Exhaustiveness and pairwise disjointness for `s = 1, 2, 3, 4` and emptiness for `s = 0` and
     `5 ≤ s`, assembled into `GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) s (U_s(A₃)) ≃
     UOrbitIndex s`.

## Main declarations

- `Papers.arxiv_2203_03416.autActCohom_eq_cohomPullback`
- `Papers.arxiv_2203_03416.mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff`
- `Papers.arxiv_2203_03416.UOrbitIndex`, `Papers.arxiv_2203_03416.repUCocycle`,
  `Papers.arxiv_2203_03416.repU`, `Papers.arxiv_2203_03416.repUCocycle_isAdmissibleCocycle`
- `Papers.arxiv_2203_03416.orbit_U1_exhaustive`,
  `Papers.arxiv_2203_03416.orbit_U2_exhaustive`,
  `Papers.arxiv_2203_03416.orbit_U2_pairwise_disjoint`,
  `Papers.arxiv_2203_03416.orbit_U3_exhaustive`,
  `Papers.arxiv_2203_03416.orbit_U3_pairwise_disjoint`,
  `Papers.arxiv_2203_03416.orbit_U4_exhaustive`,
  `Papers.arxiv_2203_03416.nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`,
  `Papers.arxiv_2203_03416.orbit_U_equiv`

## Source correspondence

- `document.tex` (Section 3, Subsections 3.2--3.5 & `n ≥ 9`,
  lines 248--574):
  - `s = 1` (, lines 248--262): `orbit_U1_exhaustive`.
  - `s = 2` (, lines 263--381): `orbit_U2_exhaustive`, `orbit_U2_pairwise_disjoint`.
  - `s = 3` (lines 383--561): `orbit_U3_exhaustive`, `orbit_U3_pairwise_disjoint`.
  - `s = 4` (, lines 563--568): `orbit_U4_exhaustive`.
  - `n ≥ 9` (`5 ≤ s`, lines 570--574):
    `nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Coordinate Characterization of `U_s(Alg4_3 K)` -/

section NonTortkaraCharacterization

/-- The cohomology action `autActCohom` agrees with `cohomPullback` for `V = K`. -/
theorem autActCohom_eq_cohomPullback {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A) :
    (autActCohom hanti φ).toLinearMap = cohomPullback (V := K) (hanti := hanti) φ := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn' x fun θ ↦ ?_
  change autActCohom hanti φ (secondCohomologyMk K A K hanti θ) =
    cohomPullback (hanti := hanti) φ (secondCohomologyMk K A K hanti θ)
  rw [autActCohom_mk, cohomPullback_mk]
  exact congrArg (secondCohomologyMk K A K hanti) (by
    ext a b
    simp [autActCocycle_apply, cocyclePullback_apply])

private def cocycleOfCoordsFin {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {s : ℕ} (f : Fin s → twoCocycle K A K) : twoCocycle K A (Fin s → K) where
  val :=
    { toFun := fun x ↦
        { toFun := fun y j ↦ (f j : A →ₗ[K] A →ₗ[K] K) x y
          map_add' := fun _ _ ↦ by ext j; simp
          map_smul' := fun _ _ ↦ by ext j; simp }
      map_add' := fun _ _ ↦ by ext y j; simp
      map_smul' := fun _ _ ↦ by ext y j; simp }
  property x := by ext j; exact twoCocycle_self (f j) x

@[simp]
private theorem cocycleCoord_cocycleOfCoordsFin {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {s : ℕ} (f : Fin s → twoCocycle K A K) (j : Fin s) :
    cocycleCoord (cocycleOfCoordsFin f) j = f j := by
  ext x y
  simp [cocycleOfCoordsFin]

private theorem mem_tortkaraSecondCohomology_alg4_3_iff (K : Type*) [Field K]
    (w : secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)) :
    w ∈ tortkaraSecondCohomology K (Alg4_3 K) (isAnticommutativeMul_alg4_3 K) ↔
      (secondCohomologyAlg4_3Equiv K w) 3 = 0 := by
  refine Quotient.inductionOn' w fun θ ↦ ?_
  change secondCohomologyMk K (Alg4_3 K) K (isTortkaraAlg_alg4_3 K).1 θ ∈
    tortkaraSecondCohomology K (Alg4_3 K) (isTortkaraAlg_alg4_3 K).1 ↔
    (secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ)) 3 = 0
  rw [mem_tortkaraSecondCohomology_iff (isTortkaraAlg_alg4_3 K) θ,
    mem_tortkaraTwoCocycle_iff, twoCocycle_alg4_3_tortkara_iff K θ]

private theorem mem_annihilator_alg4_3_coords {K : Type*} [Field K] {x : Alg4_3 K}
    (hx : x ∈ annihilator K (Alg4_3 K)) :
    x.val 0 = 0 ∧ x.val 1 = 0 ∧ x.val 2 = 0 := by
  rw [mem_annihilator_iff_of_anticommutative (isAnticommutativeMul_alg4_3 K)] at hx
  have h01 := congrArg (fun z : Alg4_3 K ↦ z.val 2) (hx ⟨Pi.single 1 1⟩)
  have h10 := congrArg (fun z : Alg4_3 K ↦ z.val 2) (hx ⟨Pi.single 0 1⟩)
  have h20 := congrArg (fun z : Alg4_3 K ↦ z.val 3) (hx ⟨Pi.single 0 1⟩)
  exact ⟨by simpa using h01, by simpa using h10, by simpa using h20⟩

private theorem cocycleRadical_inf_annihilator_alg4_3_eq_bot {K : Type*} [Field K] {s : ℕ}
    (θ : twoCocycle K (Alg4_3 K) (Fin s → K)) {i₀ : Fin s}
    (h23 : ((cocycleCoord θ i₀ : twoCocycle K (Alg4_3 K) K) :
      Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] K) ⟨Pi.single 2 1⟩ ⟨Pi.single 3 1⟩ ≠ 0) :
    cocycleRadical K (Alg4_3 K) (Fin s → K) θ ⊓ annihilator K (Alg4_3 K) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨hx0, hx1, hx2⟩ := mem_annihilator_alg4_3_coords hx.2
  have hx_eq : x = x.val 3 • (⟨Pi.single 3 1⟩ : Alg4_3 K) := by
    ext k
    fin_cases k <;> simp [hx0, hx1, hx2]
  have hrad := congrFun (mem_cocycleRadical_iff.mp hx.1 ⟨Pi.single 2 1⟩) i₀
  change (θ : Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] (Fin s → K)) x ⟨Pi.single 2 1⟩ i₀ = 0 at hrad
  rw [hx_eq, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    twoCocycle_swap θ, Pi.neg_apply, mul_neg, neg_eq_zero, mul_eq_zero] at hrad
  rw [cocycleCoord_apply] at h23
  have hx3 : x.val 3 = 0 := hrad.resolve_right h23
  rw [hx_eq, hx3, zero_smul]

/-- A point `W` of `Grassmannian K s (secondCohomology K (Alg4_3 K) K _)` belongs to the
non-Tortkara admissible Grassmannian `U_s(Alg4_3 K)` if and only if `W.submodule` contains an
element with nonzero `[Δ₃₄]`-coordinate (index `3`). -/
theorem mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff
    (K : Type*) [Field K] (s : ℕ)
    (W : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K))) :
    W ∈ nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s (isAnticommutativeMul_alg4_3 K) ↔
      ∃ w ∈ W.submodule, (secondCohomologyAlg4_3Equiv K w) 3 ≠ 0 := by
  rw [mem_nonTortkaraAdmissibleGrassmannian_iff]
  have hnot_le : ¬ (W.submodule ≤
      tortkaraSecondCohomology K (Alg4_3 K) (isAnticommutativeMul_alg4_3 K)) ↔
      ∃ w ∈ W.submodule, (secondCohomologyAlg4_3Equiv K w) 3 ≠ 0 := by
    rw [IsConcreteLE.not_le_iff_exists]
    exact ⟨fun ⟨w, hw, hnot⟩ ↦
      ⟨w, hw, mt (mem_tortkaraSecondCohomology_alg4_3_iff K w).mpr hnot⟩,
      fun ⟨w, hw, hne⟩ ↦
      ⟨w, hw, mt (mem_tortkaraSecondCohomology_alg4_3_iff K w).mp hne⟩⟩
  refine ⟨fun ⟨_, hnot⟩ ↦ hnot_le.mp (fun hle ↦ hnot hle), fun hex ↦ ?_⟩
  have hnot_le' : ¬ (W.submodule ≤
      tortkaraSecondCohomology K (Alg4_3 K) (isAnticommutativeMul_alg4_3 K)) := hnot_le.mpr hex
  refine ⟨?_, hnot_le'⟩
  let b : Module.Basis (Fin s) K W.submodule :=
    Module.finBasisOfFinrankEq K W.submodule W.finrank_submodule
  have hex_rep : ∀ i : Fin s, ∃ c : twoCocycle K (Alg4_3 K) K,
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) c = (b i).1 :=
    fun i ↦ Submodule.Quotient.mk_surjective _ (b i).1
  choose f hf using hex_rep
  let θ : twoCocycle K (Alg4_3 K) (Fin s → K) := cocycleOfCoordsFin f
  have hspan : W.submodule = Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (cocycleCoord θ i))) := by
    have hrng : Set.range (fun i : Fin s ↦
        secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) (cocycleCoord θ i)) =
        Set.range (fun i : Fin s ↦ (b i).1) := by
      ext x
      simp only [Set.mem_range, θ, cocycleCoord_cocycleOfCoordsFin, hf]
    rw [hrng]
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hsum := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
      rw [← hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact (b i).2
  rcases hex with ⟨w, hw, hw3⟩
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hw
  rcases hw with ⟨c, rfl⟩
  have hsum3 : (∑ i : Fin s, c i • (secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord θ i)))) 3 ≠ 0 := by
    simpa only [map_sum, map_smul] using hw3
  rw [Finset.sum_apply] at hsum3
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum3
  simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, secondCohomologyAlg4_3Equiv_mk,
    Matrix.cons_val] at hi₀
  exact ⟨θ, hspan, cocycleRadical_inf_annihilator_alg4_3_eq_bot θ hi₀.2⟩

end NonTortkaraCharacterization

/-! ### 2. Orbit Index Type and Explicit Representatives `repU` -/

section OrbitRepresentatives

/-- Indexing type for `Aut(Alg4_3 K)`-orbits on `U_s(Alg4_3 K)`: `1` orbit for `s = 1`, `4` for
`s = 2`, `4` for `s = 3`, `1` for `s = 4`, and empty otherwise. -/
abbrev UOrbitIndex : ℕ → Type
  | 1 => Fin 1
  | 2 => Fin 4
  | 3 => Fin 4
  | 4 => Fin 1
  | _ => Empty

/-- Explicit `s`-tuple of `2`-cocycles on `Alg4_3 K` representing the `i`-th `Aut(Alg4_3 K)`-orbit
on `U_s(Alg4_3 K)`. -/
def repUCocycle (K : Type*) [Field K] :
    (s : ℕ) → UOrbitIndex s → twoCocycle K (Alg4_3 K) (Fin s → K)
  | 1, ⟨0, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3]
  | 2, ⟨0, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 3]
  | 2, ⟨1, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 2]
  | 2, ⟨2, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 0 3]
  | 2, ⟨3, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 2 + delta4 K 0 3]
  | 3, ⟨0, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 3, delta4 K 1 2]
  | 3, ⟨1, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 3, delta4 K 0 3]
  | 3, ⟨2, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 0 3, delta4 K 1 2]
  | 3, ⟨3, _⟩ => cocycleOfCoordsFin ![delta4 K 2 3, delta4 K 1 3, delta4 K 0 3 + delta4 K 1 2]
  | 4, ⟨0, _⟩ => cocycleOfCoordsFin ![delta4 K 0 3, delta4 K 1 2, delta4 K 1 3, delta4 K 2 3]
  | 0, i => Empty.elim i
  | _ + 5, i => Empty.elim i

/-- Coordinate evaluation formula for `repUCocycle`. -/
@[simp, grind =]
theorem repUCocycle_apply (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s)
    (x y : Alg4_3 K) :
    ((repUCocycle K s i : twoCocycle K (Alg4_3 K) (Fin s → K)) :
      Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] (Fin s → K)) x y =
      match s, i with
      | 1, ⟨0, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2]
      | 2, ⟨0, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 1 * y.val 3 - x.val 3 * y.val 1]
      | 2, ⟨1, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 1 * y.val 2 - x.val 2 * y.val 1]
      | 2, ⟨2, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 0 * y.val 3 - x.val 3 * y.val 0]
      | 2, ⟨3, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          (x.val 1 * y.val 2 - x.val 2 * y.val 1) + (x.val 0 * y.val 3 - x.val 3 * y.val 0)]
      | 3, ⟨0, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 1 * y.val 3 - x.val 3 * y.val 1,
          x.val 1 * y.val 2 - x.val 2 * y.val 1]
      | 3, ⟨1, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 1 * y.val 3 - x.val 3 * y.val 1,
          x.val 0 * y.val 3 - x.val 3 * y.val 0]
      | 3, ⟨2, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 0 * y.val 3 - x.val 3 * y.val 0,
          x.val 1 * y.val 2 - x.val 2 * y.val 1]
      | 3, ⟨3, _⟩ => ![x.val 2 * y.val 3 - x.val 3 * y.val 2,
          x.val 1 * y.val 3 - x.val 3 * y.val 1,
          (x.val 0 * y.val 3 - x.val 3 * y.val 0) + (x.val 1 * y.val 2 - x.val 2 * y.val 1)]
      | 4, ⟨0, _⟩ => ![x.val 0 * y.val 3 - x.val 3 * y.val 0,
          x.val 1 * y.val 2 - x.val 2 * y.val 1,
          x.val 1 * y.val 3 - x.val 3 * y.val 1,
          x.val 2 * y.val 3 - x.val 3 * y.val 2]
      | 0, i => Empty.elim i
      | _ + 5, i => Empty.elim i := by
  match s, i with
  | 0, i => exact Empty.elim i
  | _ + 5, i => exact Empty.elim i
  | 1, ⟨0, _⟩ => ext m; fin_cases m; simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨0, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨1, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨2, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨3, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨0, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨1, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨2, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨3, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]
  | 4, ⟨0, _⟩ => ext m; fin_cases m <;> simp [repUCocycle, cocycleOfCoordsFin, delta4_apply]

private theorem repUCocycle_coord_li_and_has3 (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    LinearIndependent K (fun j : Fin s ↦
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord (repUCocycle K s i) j)) ∧
    ∃ j₀ : Fin s, (secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord (repUCocycle K s i) j₀))) 3 ≠ 0 := by
  have hli_iff : LinearIndependent K (fun j : Fin s ↦
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord (repUCocycle K s i) j)) ↔
      LinearIndependent K (fun j : Fin s ↦ secondCohomologyAlg4_3Equiv K
        (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
          (cocycleCoord (repUCocycle K s i) j))) :=
    ((secondCohomologyAlg4_3Equiv K).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _)).symm
  rw [hli_iff]
  match s, i with
  | 0, i => exact Empty.elim i
  | _ + 5, i => exact Empty.elim i
  | 1, ⟨0, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m
        have h3 := congrFun hc 3
        dsimp only [repUCocycle] at h3
        simpa [cocycleOfCoordsFin, delta4_apply] using h3
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨0, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [cocycleOfCoordsFin, delta4_apply] using h3
        · have h2 := congrFun hc 2; dsimp only [repUCocycle] at h2
          simpa [cocycleOfCoordsFin, delta4_apply] using h2
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨1, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [cocycleOfCoordsFin, delta4_apply] using h3
        · have h1 := congrFun hc 1; dsimp only [repUCocycle] at h1
          simpa [cocycleOfCoordsFin, delta4_apply] using h1
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨2, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [cocycleOfCoordsFin, delta4_apply] using h3
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [cocycleOfCoordsFin, delta4_apply] using h0
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 2, ⟨3, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [cocycleOfCoordsFin, delta4_apply] using h3
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [cocycleOfCoordsFin, delta4_apply] using h0
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨0, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m <;> dsimp only
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h3
        · have h2 := congrFun hc 2; dsimp only [repUCocycle] at h2
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h2
        · have h1 := congrFun hc 1; dsimp only [repUCocycle] at h1
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h1
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨1, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m <;> dsimp only
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h3
        · have h2 := congrFun hc 2; dsimp only [repUCocycle] at h2
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h2
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h0
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨2, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m <;> dsimp only
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h3
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h0
        · have h1 := congrFun hc 1; dsimp only [repUCocycle] at h1
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h1
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 3, ⟨3, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases m <;> dsimp only
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h3
        · have h2 := congrFun hc 2; dsimp only [repUCocycle] at h2
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h2
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [Fin.sum_univ_three, cocycleOfCoordsFin, delta4_apply] using h0
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]
  | 4, ⟨0, _⟩ =>
      refine ⟨Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_, ⟨3, ?_⟩⟩
      · fin_cases m <;> dsimp only
        · have h0 := congrFun hc 0; dsimp only [repUCocycle] at h0
          simpa [Fin.sum_univ_four, cocycleOfCoordsFin, delta4_apply] using h0
        · have h1 := congrFun hc 1; dsimp only [repUCocycle] at h1
          simpa [Fin.sum_univ_four, cocycleOfCoordsFin, delta4_apply] using h1
        · have h2 := congrFun hc 2; dsimp only [repUCocycle] at h2
          simpa [Fin.sum_univ_four, cocycleOfCoordsFin, delta4_apply] using h2
        · have h3 := congrFun hc 3; dsimp only [repUCocycle] at h3
          simpa [Fin.sum_univ_four, cocycleOfCoordsFin, delta4_apply] using h3
      · dsimp only [repUCocycle]; simp [cocycleOfCoordsFin, delta4_apply]

/-- Explicit representative subspace in `nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s _`
spanned by the coordinate cohomology classes of `repUCocycle K s i`. -/
noncomputable def repU (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s (isAnticommutativeMul_alg4_3 K) :=
  let h := repUCocycle_coord_li_and_has3 K s i
  let W : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)) :=
    ⟨Submodule.span K (Set.range (fun j : Fin s ↦
        secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
          (cocycleCoord (repUCocycle K s i) j))),
      FiniteDimensional.span_of_finite K (Set.finite_range _),
      by rw [finrank_span_eq_card h.1, Fintype.card_fin]⟩
  ⟨W, (mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff K s W).mpr <| by
    rcases h.2 with ⟨j₀, hj₀⟩
    exact ⟨secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
      (cocycleCoord (repUCocycle K s i) j₀), Submodule.subset_span ⟨j₀, rfl⟩, hj₀⟩⟩

/-- Definitional unfolding of `(repU K s i).1.submodule`. -/
theorem repU_submodule_def (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    (repU K s i).1.submodule = Submodule.span K (Set.range (fun j : Fin s ↦
      secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord (repUCocycle K s i) j))) := by
  unfold repU; rfl

/-- Each representative cocycle `repUCocycle K s i` is admissible (trivial radical intersection with
`annihilator K (Alg4_3 K)` and no annihilator component in `CentralExt (repUCocycle K s i)`). -/
theorem repUCocycle_isAdmissibleCocycle (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    IsAdmissibleCocycle (repUCocycle K s i) := by
  have h := repUCocycle_coord_li_and_has3 K s i
  rcases h.2 with ⟨j₀, hj₀⟩
  rw [secondCohomologyAlg4_3Equiv_mk] at hj₀
  have hrad := cocycleRadical_inf_annihilator_alg4_3_eq_bot (repUCocycle K s i) hj₀
  change cocycleRadical K (Alg4_3 K) (Fin s → K) (repUCocycle K s i) ⊓
      annihilator K (Alg4_3 K) = ⊥ ∧
    ¬ HasAnnihilatorComponent K (CentralExt (repUCocycle K s i))
  refine ⟨hrad, ?_⟩
  rw [hasAnnihilatorComponent_centralExt_iff (isAnticommutativeMul_alg4_3 K)
    (repUCocycle K s i) hrad, not_not]
  exact h.1

end OrbitRepresentatives

/-! ### 3. Coordinate Action Infrastructure on `Fin 4 → K` -/

section CoordinateAction

/-- Induced linear action of an `Aut(Alg4_3 K)` parameter tuple `p` on cohomology coordinates
`Fin 4 → K`. -/
def coordAct (K : Type*) [Field K] (p : AutAlg4_3Param K) (a : Fin 4 → K) : Fin 4 → K :=
  ![p.x ^ 3 * p.z * a 0 + p.x ^ 2 * p.z * p.y * a 2 + p.x ^ 2 * p.z * p.u * a 3,
    p.x * p.z ^ 2 * a 1 + p.x * p.z * p.v * a 2 + p.x * (p.v ^ 2 - p.z * p.g) * a 3,
    p.x ^ 2 * p.z ^ 2 * a 2 + p.x ^ 2 * p.z * p.v * a 3,
    p.x ^ 3 * p.z ^ 2 * a 3]

/-- Coordinate formula for `coordAct K p a`. -/
@[simp, grind =]
theorem coordAct_apply (K : Type*) [Field K] (p : AutAlg4_3Param K) (a : Fin 4 → K) :
    coordAct K p a =
      ![p.x ^ 3 * p.z * a 0 + p.x ^ 2 * p.z * p.y * a 2 + p.x ^ 2 * p.z * p.u * a 3,
        p.x * p.z ^ 2 * a 1 + p.x * p.z * p.v * a 2 + p.x * (p.v ^ 2 - p.z * p.g) * a 3,
        p.x ^ 2 * p.z ^ 2 * a 2 + p.x ^ 2 * p.z * p.v * a 3,
        p.x ^ 3 * p.z ^ 2 * a 3] := by
  dsimp only [coordAct]

/-- Bundled `K`-linear map `(Fin 4 → K) →ₗ[K] (Fin 4 → K)` corresponding to `coordAct K p`. -/
@[expose] def coordActLin (K : Type*) [Field K] (p : AutAlg4_3Param K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun := coordAct K p
  map_add' a b := by
    ext i
    fin_cases i <;> simp [coordAct] <;> ring
  map_smul' r a := by
    ext i
    fin_cases i <;> simp [coordAct] <;> ring

/-- Evaluation of `coordActLin K p`. -/
@[simp, grind =]
theorem coordActLin_apply (K : Type*) [Field K] (p : AutAlg4_3Param K) (a : Fin 4 → K) :
    coordActLin K p a = coordAct K p a := rfl

private theorem equiv_autActCohom_param (K : Type*) [Field K] (p : AutAlg4_3Param K)
    (w : secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)) :
    secondCohomologyAlg4_3Equiv K
      (autActCohom (isAnticommutativeMul_alg4_3 K) (autAlg4_3OfParam p) w) =
      coordAct K p (secondCohomologyAlg4_3Equiv K w) := by
  have hw : w = (secondCohomologyAlg4_3Equiv K).symm (secondCohomologyAlg4_3Equiv K w) :=
    ((secondCohomologyAlg4_3Equiv K).symm_apply_apply w).symm
  have hact := congrArg
    (fun f : secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) →ₗ[K] _ ↦
      secondCohomologyAlg4_3Equiv K
        (f ((secondCohomologyAlg4_3Equiv K).symm (secondCohomologyAlg4_3Equiv K w))))
    (autActCohom_eq_cohomPullback (isAnticommutativeMul_alg4_3 K) (autAlg4_3OfParam p))
  conv_lhs => rw [hw]
  exact hact.trans (autAlg4_3OfParam_cohomAction K p (secondCohomologyAlg4_3Equiv K w))

/-- Image of a Grassmannian subspace `W` in cohomology coordinates `Fin 4 → K`. -/
@[expose] noncomputable def coordSubspace (K : Type*) [Field K] {s : ℕ}
    (W : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K))) :
    Submodule K (Fin 4 → K) :=
  W.submodule.map (secondCohomologyAlg4_3Equiv K).toLinearMap

/-- Dimension of `coordSubspace K W` equals `s`. -/
theorem finrank_coordSubspace (K : Type*) [Field K] {s : ℕ}
    (W : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K))) :
    Module.finrank K (coordSubspace K W) = s := by
  rw [coordSubspace, (secondCohomologyAlg4_3Equiv K).finrank_map_eq, W.finrank_submodule]

/-- If `coordActLin K p` maps `coordSubspace K W₁` to `coordSubspace K W₂`, then `W₁` and `W₂` lie
in the same `Aut(Alg4_3 K)`-orbit. -/
theorem grassmannianAutRel_of_coordMap (K : Type*) [Field K] {s : ℕ}
    {W₁ W₂ : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K))}
    (p : AutAlg4_3Param K)
    (hmap : (coordSubspace K W₁).map (coordActLin K p) = coordSubspace K W₂) :
    GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) s W₁ W₂ := by
  change ∃ φ : Alg4_3 K ≃ₙₐ[K] Alg4_3 K,
    autActGrassmann (isAnticommutativeMul_alg4_3 K) s φ W₁ = W₂
  refine ⟨autAlg4_3OfParam p, Grassmannian.ext ?_⟩
  apply Submodule.map_injective_of_injective (secondCohomologyAlg4_3Equiv K).injective
  change ((autActGrassmann (isAnticommutativeMul_alg4_3 K) s (autAlg4_3OfParam p) W₁).submodule).map
    (secondCohomologyAlg4_3Equiv K).toLinearMap = coordSubspace K W₂
  rw [autActGrassmann_submodule, ← Submodule.map_comp, ← hmap, coordSubspace, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro w
  induction w using Submodule.Quotient.induction_on with
  | H θ =>
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      exact equiv_autActCohom_param K p
        (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ)

/-- Conversely, if `W₁` and `W₂` lie in the same `Aut(Alg4_3 K)`-orbit, some `p : AutAlg4_3Param K`
maps `coordSubspace K W₁` to `coordSubspace K W₂`. -/
theorem exists_param_coordMap_of_grassmannianAutRel (K : Type*) [Field K] {s : ℕ}
    {W₁ W₂ : Grassmannian K s (secondCohomology K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K))}
    (hrel : GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) s W₁ W₂) :
    ∃ p : AutAlg4_3Param K, (coordSubspace K W₁).map (coordActLin K p) = coordSubspace K W₂ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Alg4_3 K ≃ₙₐ[K] Alg4_3 K,
      autActGrassmann (isAnticommutativeMul_alg4_3 K) s φ W₁ = W₂ := hrel
  rcases autAlg4_3_surjective_param φ with ⟨p, rfl⟩
  refine ⟨p, ?_⟩
  rw [← hφ]
  change (coordSubspace K W₁).map (coordActLin K p) =
    ((autActGrassmann (isAnticommutativeMul_alg4_3 K) s (autAlg4_3OfParam p) W₁).submodule).map
      (secondCohomologyAlg4_3Equiv K).toLinearMap
  rw [autActGrassmann_submodule, ← Submodule.map_comp, coordSubspace, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro w
  induction w using Submodule.Quotient.induction_on with
  | H θ =>
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      exact (equiv_autActCohom_param K p
        (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ)).symm

/-- `coordActLin K p` is injective for every `p : AutAlg4_3Param K`. -/
theorem coordActLin_injective (K : Type*) [Field K] (p : AutAlg4_3Param K) :
    Function.Injective (coordActLin K p) := by
  have heq : (coordActLin K p).comp (secondCohomologyAlg4_3Equiv K).toLinearMap =
      (secondCohomologyAlg4_3Equiv K).toLinearMap.comp
        (autActCohom (isAnticommutativeMul_alg4_3 K) (autAlg4_3OfParam p)).toLinearMap := by
    apply LinearMap.ext
    intro w
    induction w using Submodule.Quotient.induction_on with
    | H θ =>
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        exact (equiv_autActCohom_param K p
          (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K) θ)).symm
  have hinj : Function.Injective
      ((coordActLin K p).comp (secondCohomologyAlg4_3Equiv K).toLinearMap) := by
    rw [heq]
    exact (secondCohomologyAlg4_3Equiv K).injective.comp
      (autActCohom (isAnticommutativeMul_alg4_3 K) (autAlg4_3OfParam p)).injective
  intro a b hab
  have h1 := hinj (by simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, coordActLin_apply]; exact hab :
    ((coordActLin K p).comp (secondCohomologyAlg4_3Equiv K).toLinearMap)
      ((secondCohomologyAlg4_3Equiv K).symm a) =
    ((coordActLin K p).comp (secondCohomologyAlg4_3Equiv K).toLinearMap)
      ((secondCohomologyAlg4_3Equiv K).symm b))
  exact (secondCohomologyAlg4_3Equiv K).symm.injective h1

/-- Image of a span under `coordActLin K p`. -/
theorem span_coordAct_eq_map (K : Type*) [Field K] (p : AutAlg4_3Param K)
    (S : Set (Fin 4 → K)) :
    (Submodule.span K S).map (coordActLin K p) = Submodule.span K (coordAct K p '' S) :=
  Submodule.map_span (coordActLin K p) S

/-- Coordinate subspace of `repU K 1 ⟨0, Nat.zero_lt_one⟩`. -/
theorem coordSubspace_repU_one (K : Type*) [Field K] :
    coordSubspace K (repU K 1 ⟨0, Nat.zero_lt_one⟩).1 = Submodule.span K {Pi.single 3 1} := by
  have h0 : secondCohomologyAlg4_3Equiv K
      (secondCohomologyMk K (Alg4_3 K) K (isAnticommutativeMul_alg4_3 K)
        (cocycleCoord (repUCocycle K 1 ⟨0, Nat.zero_lt_one⟩) 0)) = Pi.single 3 1 := by
    ext m
    fin_cases m <;> simp [repUCocycle]
  rw [coordSubspace, repU_submodule_def, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨0, h0.trans h.symm⟩⟩
  rintro ⟨j, rfl⟩
  fin_cases j
  exact h0

/-- Coordinate subspaces of `repU K 2 i` for `i : Fin 4`. -/
theorem coordSubspace_repU_two (K : Type*) [Field K] (i : Fin 4) :
    coordSubspace K (repU K 2 i).1 =
      match i with
      | 0 => Submodule.span K {Pi.single 3 1, Pi.single 2 1}
      | 1 => Submodule.span K {Pi.single 3 1, Pi.single 1 1}
      | 2 => Submodule.span K {Pi.single 3 1, Pi.single 0 1}
      | 3 => Submodule.span K {Pi.single 3 1, Pi.single 1 1 + Pi.single 0 1} := by
  rw [coordSubspace, repU_submodule_def, Submodule.map_span]
  fin_cases i <;>
    · dsimp only
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact Or.inl (by ext m; fin_cases m <;> simp [repUCocycle])
        · exact Or.inr (by ext m; fin_cases m <;> simp [repUCocycle])
      · rintro (rfl | rfl)
        · exact ⟨0, by ext m; fin_cases m <;> simp [repUCocycle]⟩
        · exact ⟨1, by ext m; fin_cases m <;> simp [repUCocycle]⟩

/-- Coordinate subspaces of `repU K 3 i` for `i : Fin 4`. -/
theorem coordSubspace_repU_three (K : Type*) [Field K] (i : Fin 4) :
    coordSubspace K (repU K 3 i).1 =
      match i with
      | 0 => Submodule.span K {Pi.single 3 1, Pi.single 2 1, Pi.single 1 1}
      | 1 => Submodule.span K {Pi.single 3 1, Pi.single 2 1, Pi.single 0 1}
      | 2 => Submodule.span K {Pi.single 3 1, Pi.single 0 1, Pi.single 1 1}
      | 3 => Submodule.span K {Pi.single 3 1, Pi.single 2 1, Pi.single 0 1 + Pi.single 1 1} := by
  rw [coordSubspace, repU_submodule_def, Submodule.map_span]
  fin_cases i <;>
    · dsimp only
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        fin_cases j
        · exact Or.inl (by ext m; fin_cases m <;> simp [repUCocycle])
        · exact Or.inr (Or.inl (by ext m; fin_cases m <;> simp [repUCocycle]))
        · exact Or.inr (Or.inr (by ext m; fin_cases m <;> simp [repUCocycle]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by ext m; fin_cases m <;> simp [repUCocycle]⟩
        · exact ⟨1, by ext m; fin_cases m <;> simp [repUCocycle]⟩
        · exact ⟨2, by ext m; fin_cases m <;> simp [repUCocycle]⟩

/-- Composition of two `AutAlg4_3Param` coordinate actions. -/
theorem exists_param_comp (K : Type*) [Field K] (p₁ p₂ : AutAlg4_3Param K) :
    ∃ p : AutAlg4_3Param K, ∀ a : Fin 4 → K, coordAct K p a = coordAct K p₂ (coordAct K p₁ a) := by
  rcases autAlg4_3_surjective_param ((autAlg4_3OfParam p₂).trans (autAlg4_3OfParam p₁)) with
    ⟨p, hp⟩
  refine ⟨p, fun a ↦ ?_⟩
  have h1 := equiv_autActCohom_param K p ((secondCohomologyAlg4_3Equiv K).symm a)
  rw [hp, autActCohom_trans, LinearEquiv.trans_apply,
    equiv_autActCohom_param K p₂, equiv_autActCohom_param K p₁,
    LinearEquiv.apply_symm_apply] at h1
  exact h1.symm

end CoordinateAction

/-! ### 4. Exhaustiveness and Disjointness for `s = 1` and `s = 2` -/

section OrbitClassificationOneTwo

/-- Parameter tuple normalizing a vector `a` with `a 3 ≠ 0` to `a 3 • Pi.single 3 1`. -/
@[expose] noncomputable def normalizeTopVectorParam (K : Type*) [Field K] (a : Fin 4 → K) :
    AutAlg4_3Param K where
  x := 1
  z := 1
  y := 0
  u := -(a 0 / a 3)
  v := -(a 2 / a 3)
  h := 0
  g := a 1 / a 3
  hxz := by simp

/-- `normalizeTopVectorParam K a` maps `a` to `a 3 • Pi.single 3 1` when `a 3 ≠ 0`. -/
theorem coordAct_normalizeTopVectorParam (K : Type*) [Field K] {a : Fin 4 → K}
    (ha3 : a 3 ≠ 0) :
    coordAct K (normalizeTopVectorParam K a) a = a 3 • Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp [normalizeTopVectorParam] <;> field_simp [ha3] <;> ring

/-- Every `AutAlg4_3Param` preserves vanishing of the `3`-rd coordinate. -/
theorem coordAct_three_eq_zero (K : Type*) [Field K] (p : AutAlg4_3Param K)
    {a : Fin 4 → K} (ha3 : a 3 = 0) :
    coordAct K p a 3 = 0 := by
  simp [ha3]

/-- `normalizeTopVectorParam K a` preserves vanishing of the `3`-rd coordinate. -/
theorem coordAct_normalizeTopVectorParam_three_eq_zero (K : Type*) [Field K]
    {a : Fin 4 → K} (ha3 : a 3 = 0) :
    coordAct K (normalizeTopVectorParam K a) a 3 = 0 :=
  coordAct_three_eq_zero K (normalizeTopVectorParam K a) ha3

/-- **Subsection 3.2 (`s = 1`)**: Every `W ∈ U_1(Alg4_3 K)` lies in the `Aut(Alg4_3 K)`-orbit of
`repU K 1 ⟨0, Nat.zero_lt_one⟩` (`⟨[Δ₃₄]⟩`). -/
theorem orbit_U1_exhaustive (K : Type*) [Field K]
    (W : nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 1 (isAnticommutativeMul_alg4_3 K)) :
    GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 1 W.1 (repU K 1 ⟨0, Nat.zero_lt_one⟩).1 := by
  rcases (mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff K 1 W.1).mp W.2 with ⟨w, hw, hw3⟩
  set a : Fin 4 → K := secondCohomologyAlg4_3Equiv K w
  have ha_mem : a ∈ coordSubspace K W.1 := ⟨w, hw, rfl⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ hw3 (by simp [a, h0])
  have hspan : coordSubspace K W.1 = Submodule.span K {a} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)) ?_).symm
    rw [finrank_coordSubspace, finrank_span_singleton ha_ne]
  let p := normalizeTopVectorParam K a
  refine grassmannianAutRel_of_coordMap K p ?_
  rw [hspan, span_coordAct_eq_map, Set.image_singleton, coordAct_normalizeTopVectorParam K hw3,
    coordSubspace_repU_one, Submodule.span_singleton_smul_eq (IsUnit.mk0 (a 3) hw3)]

private theorem orbit_U2_case_span (K : Type*) [Field K] {a₀ a₁ a₂ : K}
    (hne : ![a₀, a₁, a₂, (0 : K)] ≠ 0) :
    ∃ (p : AutAlg4_3Param K) (i : Fin 4),
      (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), ![a₀, a₁, a₂, 0]}).map (coordActLin K p) =
        coordSubspace K (repU K 2 i).1 := by
  by_cases ha₂ : a₂ ≠ 0
  · let p : AutAlg4_3Param K :=
      { x := 1, z := 1, y := -(a₀ / a₂), u := 0, v := -(a₁ / a₂), h := 0,
        g := (-(a₁ / a₂)) ^ 2, hxz := by simp }
    refine ⟨p, 0, ?_⟩
    rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_singleton, coordSubspace_repU_two]
    have he3 : coordAct K p (Pi.single 3 1) = Pi.single 3 1 + (-(a₁ / a₂)) • Pi.single 2 1 := by
      ext m; fin_cases m <;> simp [coordAct, p]
    have hw2 : coordAct K p ![a₀, a₁, a₂, 0] = a₂ • Pi.single 2 1 := by
      ext m; fin_cases m <;> simp [coordAct, p] <;> field_simp [ha₂] <;> ring
    rw [he3, hw2]
    set v₁ : Fin 4 → K := Pi.single 3 1 + (-(a₁ / a₂)) • Pi.single 2 1
    set v₂ : Fin 4 → K := a₂ • Pi.single 2 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · have hv₁_mem : v₁ ∈ Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hv₂_mem : v₂ ∈ Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rintro _ (rfl | rfl)
      · have hsub : v₁ - (-(a₁ / a₂) * a₂⁻¹) • v₂ = (Pi.single 3 1 : Fin 4 → K) := by
          simp only [v₁, v₂, smul_smul, mul_assoc, inv_mul_cancel₀ ha₂, mul_one,
            add_sub_cancel_right]
        rw [← hsub]
        exact Submodule.sub_mem _ hv₁_mem (Submodule.smul_mem _ _ hv₂_mem)
      · have hsmul : a₂⁻¹ • v₂ = (Pi.single 2 1 : Fin 4 → K) := by
          simp only [v₂, smul_smul, inv_mul_cancel₀ ha₂, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ hv₂_mem
  · push Not at ha₂
    by_cases ha₀ : a₀ = 0
    · have ha₁ : a₁ ≠ 0 := by
        intro h1; apply hne; ext m; fin_cases m <;> simp [ha₀, h1, ha₂]
      let p : AutAlg4_3Param K :=
        { x := 1, z := 1, y := 0, u := 0, v := 0, h := 0, g := 0, hxz := by simp }
      refine ⟨p, 1, ?_⟩
      rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_singleton, coordSubspace_repU_two]
      have he3 : coordAct K p (Pi.single 3 1) = Pi.single 3 1 := by
        ext m; fin_cases m <;> simp [coordAct, p]
      have hw2 : coordAct K p ![a₀, a₁, a₂, 0] = a₁ • Pi.single 1 1 := by
        ext m; fin_cases m <;> simp [coordAct, p, ha₀, ha₂]
      rw [he3, hw2]
      set v₂ : Fin 4 → K := a₁ • Pi.single 1 1
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · have hv₂_mem : v₂ ∈ Submodule.span K ({(Pi.single 3 1 : Fin 4 → K), v₂} :
            Set (Fin 4 → K)) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · have hsmul : a₁⁻¹ • v₂ = (Pi.single 1 1 : Fin 4 → K) := by
            simp only [v₂, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hv₂_mem
    · by_cases ha₁ : a₁ = 0
      · let p : AutAlg4_3Param K :=
          { x := 1, z := 1, y := 0, u := 0, v := 0, h := 0, g := 0, hxz := by simp }
        refine ⟨p, 2, ?_⟩
        rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_singleton, coordSubspace_repU_two]
        have he3 : coordAct K p (Pi.single 3 1) = Pi.single 3 1 := by
          ext m; fin_cases m <;> simp [coordAct, p]
        have hw2 : coordAct K p ![a₀, a₁, a₂, 0] = a₀ • Pi.single 0 1 := by
          ext m; fin_cases m <;> simp [coordAct, p, ha₁, ha₂]
        rw [he3, hw2]
        set v₂ : Fin 4 → K := a₀ • Pi.single 0 1
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ (rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · have hv₂_mem : v₂ ∈ Submodule.span K ({(Pi.single 3 1 : Fin 4 → K), v₂} :
              Set (Fin 4 → K)) :=
            Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          rintro _ (rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · have hsmul : a₀⁻¹ • v₂ = (Pi.single 0 1 : Fin 4 → K) := by
              simp only [v₂, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
            rw [← hsmul]
            exact Submodule.smul_mem _ _ hv₂_mem
      · let p : AutAlg4_3Param K :=
          { x := a₁, z := a₀ * a₁, y := 0, u := 0, v := 0, h := 0, g := 0,
            hxz := mul_ne_zero ha₁ (mul_ne_zero ha₀ ha₁) }
        have hc3 : a₁ ^ 3 * (a₀ * a₁) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 3 ha₁) (pow_ne_zero 2 (mul_ne_zero ha₀ ha₁))
        have hc12 : a₀ ^ 2 * a₁ ^ 4 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 ha₀) (pow_ne_zero 4 ha₁)
        refine ⟨p, 3, ?_⟩
        rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_singleton, coordSubspace_repU_two]
        have he3 : coordAct K p (Pi.single 3 1) = (a₁ ^ 3 * (a₀ * a₁) ^ 2) • Pi.single 3 1 := by
          ext m; fin_cases m <;> simp [coordAct, p]
        have hw2 : coordAct K p ![a₀, a₁, a₂, 0] =
            (a₀ ^ 2 * a₁ ^ 4) • (Pi.single 1 1 + Pi.single 0 1) := by
          ext m; fin_cases m <;> simp [coordAct, p, ha₂] <;> ring
        rw [he3, hw2]
        set v₁ : Fin 4 → K := (a₁ ^ 3 * (a₀ * a₁) ^ 2) • Pi.single 3 1
        set v₂ : Fin 4 → K := (a₀ ^ 2 * a₁ ^ 4) • (Pi.single 1 1 + Pi.single 0 1)
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ (rfl | rfl)
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
          · exact Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · have hv₁_mem : v₁ ∈ Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) :=
            Submodule.subset_span (Set.mem_insert _ _)
          have hv₂_mem : v₂ ∈ Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) :=
            Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          rintro _ (rfl | rfl)
          · have hsmul : (a₁ ^ 3 * (a₀ * a₁) ^ 2)⁻¹ • v₁ = (Pi.single 3 1 : Fin 4 → K) := by
              simp only [v₁, smul_smul, inv_mul_cancel₀ hc3, one_smul]
            rw [← hsmul]
            exact Submodule.smul_mem _ _ hv₁_mem
          · have hsmul : (a₀ ^ 2 * a₁ ^ 4)⁻¹ • v₂ =
                (Pi.single 1 1 + Pi.single 0 1 : Fin 4 → K) := by
              simp only [v₂, smul_smul, inv_mul_cancel₀ hc12, one_smul]
            rw [← hsmul]
            exact Submodule.smul_mem _ _ hv₂_mem

/-- **Subsection 3.3 (`s = 2`, exhaustiveness)**: Every `W ∈ U_2(Alg4_3 K)` lies in the
`Aut(Alg4_3 K)`-orbit of `repU K 2 i` (`W₁`, `W₂`, `W₃`, or `W₄`) for some `i : Fin 4`. -/
theorem orbit_U2_exhaustive (K : Type*) [Field K]
    (W : nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 2 (isAnticommutativeMul_alg4_3 K)) :
    ∃ i : Fin 4, GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 2 W.1 (repU K 2 i).1 := by
  rcases (mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff K 2 W.1).mp W.2 with ⟨w₁, hw₁, hw₁3⟩
  set v₁ : Fin 4 → K := secondCohomologyAlg4_3Equiv K w₁
  have hv₁_mem : v₁ ∈ coordSubspace K W.1 := ⟨w₁, hw₁, rfl⟩
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hw₁3 (by simp [v₁, h0])
  have hex_v₂ : ∃ v₂ ∈ coordSubspace K W.1, v₂ ∉ Submodule.span K {v₁} := by
    by_contra hall
    push Not at hall
    have hle : coordSubspace K W.1 ≤ Submodule.span K {v₁} := hall
    have hfin := Submodule.finrank_mono hle
    rw [finrank_coordSubspace, finrank_span_singleton hv₁_ne] at hfin
    omega
  rcases hex_v₂ with ⟨v₂, hv₂_mem, hv₂_not⟩
  let v₂' : Fin 4 → K := v₂ - (v₂ 3 / v₁ 3) • v₁
  have hv₂'_mem : v₂' ∈ coordSubspace K W.1 :=
    (coordSubspace K W.1).sub_mem hv₂_mem ((coordSubspace K W.1).smul_mem _ hv₁_mem)
  have hv₂'_3 : v₂' 3 = 0 := by
    simp only [v₂', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hw₁3]
    ring
  have hv₂'_ne : v₂' ≠ 0 := by
    intro h0
    apply hv₂_not
    have heq : v₂ = (v₂ 3 / v₁ 3) • v₁ := sub_eq_zero.mp h0
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let p₁ := normalizeTopVectorParam K v₁
  let w₂ : Fin 4 → K := coordAct K p₁ v₂'
  have hw₂_3 : w₂ 3 = 0 := coordAct_normalizeTopVectorParam_three_eq_zero K hv₂'_3
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    apply hv₂'_ne
    apply coordActLin_injective K p₁
    rw [coordActLin_apply, map_zero]
    exact h0
  have hw₂_vec : w₂ = ![w₂ 0, w₂ 1, w₂ 2, 0] := by
    ext m; fin_cases m <;> simp [hw₂_3]
  have hli : LinearIndependent K ![Pi.single 3 1, w₂] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have hc0 : c 0 = 0 := by
      have h3 := congrFun hc 3
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hw₂_3, smul_eq_mul,
        mul_one, mul_zero, add_zero] at h3
      exact h3
    fin_cases m
    · exact hc0
    · rw [Fin.sum_univ_two, hc0, zero_smul, zero_add, smul_eq_zero] at hc
      exact hc.resolve_right hw₂_ne
  have hmap₁ : (coordSubspace K W.1).map (coordActLin K p₁) =
      Submodule.span K {(Pi.single 3 1 : Fin 4 → K), w₂} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr ?_ :
        Submodule.span K {(Pi.single 3 1 : Fin 4 → K), w₂} ≤
          (coordSubspace K W.1).map (coordActLin K p₁)) ?_).symm
    · rintro _ (rfl | rfl)
      · have hsmul : (v₁ 3)⁻¹ • coordAct K p₁ v₁ = Pi.single 3 1 := by
          rw [coordAct_normalizeTopVectorParam K hw₁3, smul_smul, inv_mul_cancel₀ hw₁3, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ ⟨v₁, hv₁_mem, rfl⟩
      · exact ⟨v₂', hv₂'_mem, rfl⟩
    · have hfin1 : Module.finrank K ((coordSubspace K W.1).map (coordActLin K p₁)) = 2 :=
        (((coordSubspace K W.1).equivMapOfInjective (coordActLin K p₁)
          (coordActLin_injective K p₁)).finrank_eq.symm).trans (finrank_coordSubspace K W.1)
      have hrng : ({(Pi.single 3 1 : Fin 4 → K), w₂} : Set (Fin 4 → K)) =
          Set.range ![Pi.single 3 1, w₂] := by
        ext x; simp [or_comm]
      rw [hfin1, hrng, finrank_span_eq_card hli, Fintype.card_fin]
  rcases orbit_U2_case_span K (a₀ := w₂ 0) (a₁ := w₂ 1) (a₂ := w₂ 2)
    (hw₂_vec ▸ hw₂_ne) with ⟨p₂, i, hp₂⟩
  rw [← hw₂_vec] at hp₂
  rcases exists_param_comp K p₁ p₂ with ⟨p, hp⟩
  refine ⟨i, grassmannianAutRel_of_coordMap K p ?_⟩
  have hmap_comp : (coordSubspace K W.1).map (coordActLin K p) =
      ((coordSubspace K W.1).map (coordActLin K p₁)).map (coordActLin K p₂) := by
    rw [← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun a ↦ hp a
  rw [hmap_comp, hmap₁, hp₂]

private theorem not_grassmannianAutRel_repU_two_of_lt (K : Type*) [Field K] {i j : Fin 4}
    (hij : i < j) :
    ¬ GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 2 (repU K 2 i).1 (repU K 2 j).1 := by
  intro hrel
  rcases exists_param_coordMap_of_grassmannianAutRel K hrel with ⟨p, hmap⟩
  have hx : p.x ≠ 0 := left_ne_zero_of_mul p.hxz
  have hz : p.z ≠ 0 := right_ne_zero_of_mul p.hxz
  have hxz : ¬ (p.x = 0 ∨ p.z = 0) := not_or.mpr ⟨hx, hz⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp only at hmap
  · have hmem : (Pi.single 1 1 : Fin 4 → K) ∈ (coordSubspace K (repU K 2 ⟨0, by omega⟩).1).map
        (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h2 : c₂ = 0 ∨ p.x = 0 ∨ p.z = 0 := by
        have h2' := congrFun hfv 2
        simpa [coordActLin_apply, coordAct] using h2'
      rcases h2 with rfl | hxz0
      · have h1 := congrFun hfv 1
        simp [coordActLin_apply, coordAct] at h1
      · exact hxz hxz0
  · have hmem : (Pi.single 0 1 : Fin 4 → K) ∈ (coordSubspace K (repU K 2 ⟨0, by omega⟩).1).map
        (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h2 : c₂ = 0 ∨ p.x = 0 ∨ p.z = 0 := by
        have h2' := congrFun hfv 2
        simpa [coordActLin_apply, coordAct] using h2'
      rcases h2 with rfl | hxz0
      · have h0 := congrFun hfv 0
        simp [coordActLin_apply, coordAct] at h0
      · exact hxz hxz0
  · have hmem : (Pi.single 1 1 + Pi.single 0 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 2 ⟨0, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h2 : c₂ = 0 ∨ p.x = 0 ∨ p.z = 0 := by
        have h2' := congrFun hfv 2
        simpa [coordActLin_apply, coordAct] using h2'
      rcases h2 with rfl | hxz0
      · have h0 := congrFun hfv 0
        simp [coordActLin_apply, coordAct] at h0
      · exact hxz hxz0
  · have hmem : (Pi.single 0 1 : Fin 4 → K) ∈ (coordSubspace K (repU K 2 ⟨1, by omega⟩).1).map
        (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h0 := congrFun hfv 0
      simp [coordActLin_apply, coordAct] at h0
  · have hmem : (Pi.single 1 1 + Pi.single 0 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 2 ⟨1, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h0 := congrFun hfv 0
      simp [coordActLin_apply, coordAct] at h0
  · have hmem : (Pi.single 1 1 + Pi.single 0 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 2 ⟨2, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_two]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [coordSubspace_repU_two, Submodule.mem_map] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    have h3 : (p.x = 0 ∨ p.z = 0) ∨ c₁ = 0 := by
      have h3' := congrFun hfv 3
      simpa [coordActLin_apply, coordAct] using h3'
    rcases h3 with hxz0 | rfl
    · exact hxz hxz0
    · have h1 := congrFun hfv 1
      simp [coordActLin_apply, coordAct] at h1

/-- **Subsection 3.3 (`s = 2`, pairwise disjointness)**: Distinct representatives `repU K 2 i`
and `repU K 2 j` (`i ≠ j`) lie in disjoint `Aut(Alg4_3 K)`-orbits. -/
theorem orbit_U2_pairwise_disjoint (K : Type*) [Field K] {i j : Fin 4} (hij : i ≠ j) :
    ¬ GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 2 (repU K 2 i).1 (repU K 2 j).1 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_grassmannianAutRel_repU_two_of_lt K hlt
  · intro hrel
    obtain ⟨φ, hφ⟩ : ∃ φ : Alg4_3 K ≃ₙₐ[K] Alg4_3 K,
        autActGrassmann (isAnticommutativeMul_alg4_3 K) 2 φ (repU K 2 i).1 = (repU K 2 j).1 :=
      hrel
    exact not_grassmannianAutRel_repU_two_of_lt K hgt
      ⟨φ.symm, by rw [← hφ, autActGrassmann_symm_self]⟩

end OrbitClassificationOneTwo

end Papers.arxiv_2203_03416
