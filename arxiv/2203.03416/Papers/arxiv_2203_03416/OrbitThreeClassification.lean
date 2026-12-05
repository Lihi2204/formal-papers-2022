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

public import Papers.arxiv_2203_03416.OrbitClassification

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of `Aut(Alg4_3 K)`-Orbits on `U_s(Alg4_3 K)` for `s ≥ 3` and Assembly

Continuation of `Papers.arxiv_2203_03416.OrbitClassification` completing Subsections 3.4, 3.5,
and `n ≥ 9` of Shun Xu (`arXiv:2203.03416`) and assembling the full `Aut(Alg4_3 K)`-orbit
bijection `orbit_U_equiv`:

1. **`s = 3` (`orbit_U3_exhaustive`, `orbit_U3_pairwise_disjoint`)**: classification into the `4`
   disjoint orbits of `W₁ = ⟨[Δ₃₄], [Δ₂₄], [Δ₂₃]⟩`, `W₂ = ⟨[Δ₃₄], [Δ₂₄], [Δ₁₄]⟩`,
   `W₃ = ⟨[Δ₃₄], [Δ₁₄], [Δ₂₃]⟩`, and `W₄ = ⟨[Δ₃₄], [Δ₂₄], [Δ₁₄] + [Δ₂₃]⟩`.
2. **`s = 4` and `5 ≤ s`**: unique orbit `H²(Alg4_3 K, K)` for `s = 4` (`orbit_U4_exhaustive`)
   and emptiness of `U_s(Alg4_3 K)` for `5 ≤ s`
   (`nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`).
3. **Complete orbit bijection (`orbit_U_equiv`)**: canonical equivalence
   `GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) s (U_s(A₃)) ≃ UOrbitIndex s` for all
   `s : ℕ`.

## Main declarations

- `Papers.arxiv_2203_03416.orbit_U3_exhaustive`,
  `Papers.arxiv_2203_03416.orbit_U3_pairwise_disjoint`
- `Papers.arxiv_2203_03416.orbit_U4_exhaustive`,
  `Papers.arxiv_2203_03416.nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`
- `Papers.arxiv_2203_03416.orbit_U_equiv`,
  `Papers.arxiv_2203_03416.orbit_U_equiv_symm_apply`,
  `Papers.arxiv_2203_03416.orbit_U_equiv_mk_repU`

## Source correspondence

- `document.tex` (Section 3, lines 383–574):
  - `s = 3` (lines 383–561): `orbit_U3_exhaustive`, `orbit_U3_pairwise_disjoint`.
  - `s = 4` (, lines 563–568): `orbit_U4_exhaustive`.
  - `n ≥ 9` (`5 ≤ s`, lines 570–574):
    `nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_03416

section OrbitClassificationThreeFour

private theorem orbit_U3_s1_case (K : Type*) [Field K] {a₀ a₁ : K} (hne : a₀ ≠ 0 ∨ a₁ ≠ 0) :
    ∃ (p : AutAlg4_3Param K) (i : Fin 4),
      (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), Pi.single 2 1,
        a₀ • Pi.single 0 1 + a₁ • Pi.single 1 1}).map (coordActLin K p) =
        coordSubspace K (repU K 3 i).1 := by
  by_cases ha₀ : a₀ = 0
  · have ha₁ : a₁ ≠ 0 := hne.resolve_left (not_not.mpr ha₀)
    let p : AutAlg4_3Param K :=
      { x := 1, z := 1, y := 0, u := 0, v := 0, h := 0, g := 0, hxz := by simp }
    refine ⟨p, 0, ?_⟩
    rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      coordSubspace_repU_three]
    have he3 : coordAct K p (Pi.single 3 1) = Pi.single 3 1 := by
      ext m; fin_cases m <;> simp [p]
    have he2 : coordAct K p (Pi.single 2 1) = Pi.single 2 1 := by
      ext m; fin_cases m <;> simp [p]
    have hv : coordAct K p (a₀ • Pi.single 0 1 + a₁ • Pi.single 1 1) = a₁ • Pi.single 1 1 := by
      ext m; fin_cases m <;> simp [p, ha₀]
    rw [he3, he2, hv]
    set v₃ : Fin 4 → K := a₁ • Pi.single 1 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · have hv₃_mem : v₃ ∈ Submodule.span K ({(Pi.single 3 1 : Fin 4 → K),
          Pi.single 2 1, v₃} : Set (Fin 4 → K)) :=
        Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have hsmul : a₁⁻¹ • v₃ = (Pi.single 1 1 : Fin 4 → K) := by
          simp only [v₃, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ hv₃_mem
  · by_cases ha₁ : a₁ = 0
    · let p : AutAlg4_3Param K :=
        { x := 1, z := 1, y := 0, u := 0, v := 0, h := 0, g := 0, hxz := by simp }
      refine ⟨p, 1, ?_⟩
      rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        coordSubspace_repU_three]
      have he3 : coordAct K p (Pi.single 3 1) = Pi.single 3 1 := by
        ext m; fin_cases m <;> simp [p]
      have he2 : coordAct K p (Pi.single 2 1) = Pi.single 2 1 := by
        ext m; fin_cases m <;> simp [p]
      have hv : coordAct K p (a₀ • Pi.single 0 1 + a₁ • Pi.single 1 1) = a₀ • Pi.single 0 1 := by
        ext m; fin_cases m <;> simp [p, ha₁]
      rw [he3, he2, hv]
      set v₃ : Fin 4 → K := a₀ • Pi.single 0 1
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · have hv₃_mem : v₃ ∈ Submodule.span K ({(Pi.single 3 1 : Fin 4 → K),
            Pi.single 2 1, v₃} : Set (Fin 4 → K)) :=
          Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rintro _ (rfl | rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · have hsmul : a₀⁻¹ • v₃ = (Pi.single 0 1 : Fin 4 → K) := by
            simp only [v₃, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hv₃_mem
    · let p : AutAlg4_3Param K :=
        { x := a₁, z := a₀ * a₁, y := 0, u := 0, v := 0, h := 0, g := 0,
          hxz := mul_ne_zero ha₁ (mul_ne_zero ha₀ ha₁) }
      have hc3 : a₁ ^ 3 * (a₀ * a₁) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 ha₁) (pow_ne_zero 2 (mul_ne_zero ha₀ ha₁))
      have hc2 : a₁ ^ 2 * (a₀ * a₁) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ha₁) (pow_ne_zero 2 (mul_ne_zero ha₀ ha₁))
      have hc01 : a₀ ^ 2 * a₁ ^ 4 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ha₀) (pow_ne_zero 4 ha₁)
      refine ⟨p, 3, ?_⟩
      rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        coordSubspace_repU_three]
      have he3 : coordAct K p (Pi.single 3 1) = (a₁ ^ 3 * (a₀ * a₁) ^ 2) • Pi.single 3 1 := by
        ext m; fin_cases m <;> simp [p]
      have he2 : coordAct K p (Pi.single 2 1) = (a₁ ^ 2 * (a₀ * a₁) ^ 2) • Pi.single 2 1 := by
        ext m; fin_cases m <;> simp [p]
      have hv : coordAct K p (a₀ • Pi.single 0 1 + a₁ • Pi.single 1 1) =
          (a₀ ^ 2 * a₁ ^ 4) • (Pi.single 0 1 + Pi.single 1 1) := by
        ext m; fin_cases m <;> simp [p] <;> ring
      rw [he3, he2, hv]
      set v₁ : Fin 4 → K := (a₁ ^ 3 * (a₀ * a₁) ^ 2) • Pi.single 3 1
      set v₂ : Fin 4 → K := (a₁ ^ 2 * (a₀ * a₁) ^ 2) • Pi.single 2 1
      set v₃ : Fin 4 → K := (a₀ ^ 2 * a₁ ^ 4) • (Pi.single 0 1 + Pi.single 1 1)
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl | rfl)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · have hv₁_mem : v₁ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
          Submodule.subset_span (Set.mem_insert _ _)
        have hv₂_mem : v₂ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hv₃_mem : v₃ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
          Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rintro _ (rfl | rfl | rfl)
        · have hsmul : (a₁ ^ 3 * (a₀ * a₁) ^ 2)⁻¹ • v₁ = (Pi.single 3 1 : Fin 4 → K) := by
            simp only [v₁, smul_smul, inv_mul_cancel₀ hc3, one_smul]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hv₁_mem
        · have hsmul : (a₁ ^ 2 * (a₀ * a₁) ^ 2)⁻¹ • v₂ = (Pi.single 2 1 : Fin 4 → K) := by
            simp only [v₂, smul_smul, inv_mul_cancel₀ hc2, one_smul]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hv₂_mem
        · have hsmul : (a₀ ^ 2 * a₁ ^ 4)⁻¹ • v₃ =
              (Pi.single 0 1 + Pi.single 1 1 : Fin 4 → K) := by
            simp only [v₃, smul_smul, inv_mul_cancel₀ hc01, one_smul]
          rw [← hsmul]
          exact Submodule.smul_mem _ _ hv₃_mem

private theorem orbit_U3_s1_u2_case (K : Type*) [Field K] {u₂ u₃ : Fin 4 → K}
    (hu₂3 : u₂ 3 = 0) (hu₂2 : u₂ 2 ≠ 0) (hu₃3 : u₃ 3 = 0) (hu₃2 : u₃ 2 = 0)
    (hu₃01 : u₃ 0 ≠ 0 ∨ u₃ 1 ≠ 0) :
    ∃ (p : AutAlg4_3Param K) (i : Fin 4),
      (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃}).map (coordActLin K p) =
        coordSubspace K (repU K 3 i).1 := by
  let p₂ : AutAlg4_3Param K :=
    { x := 1, z := 1, y := -(u₂ 0 / u₂ 2), u := 0, v := -(u₂ 1 / u₂ 2), h := 0,
      g := (-(u₂ 1 / u₂ 2)) ^ 2, hxz := by simp }
  have hmap₂ : (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃}).map (coordActLin K p₂) =
      Submodule.span K {(Pi.single 3 1 : Fin 4 → K), Pi.single 2 1,
        u₃ 0 • Pi.single 0 1 + u₃ 1 • Pi.single 1 1} := by
    rw [span_coordAct_eq_map, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have he3 : coordAct K p₂ (Pi.single 3 1) =
        Pi.single 3 1 + (-(u₂ 1 / u₂ 2)) • Pi.single 2 1 := by
      ext m; fin_cases m <;> simp [p₂]
    have hw2 : coordAct K p₂ u₂ = u₂ 2 • Pi.single 2 1 := by
      ext m; fin_cases m <;> simp [p₂, hu₂3] <;> field_simp [hu₂2] <;> ring
    have hw3 : coordAct K p₂ u₃ = u₃ 0 • Pi.single 0 1 + u₃ 1 • Pi.single 1 1 := by
      ext m; fin_cases m <;> simp [p₂, hu₃3, hu₃2]
    rw [he3, hw2, hw3]
    set v₁ : Fin 4 → K := Pi.single 3 1 + (-(u₂ 1 / u₂ 2)) • Pi.single 2 1
    set v₂ : Fin 4 → K := u₂ 2 • Pi.single 2 1
    set v₃ : Fin 4 → K := u₃ 0 • Pi.single 0 1 + u₃ 1 • Pi.single 1 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl)
      · exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · have hv₁_mem : v₁ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hv₂_mem : v₂ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hv₃_mem : v₃ ∈ Submodule.span K ({v₁, v₂, v₃} : Set (Fin 4 → K)) :=
        Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rintro _ (rfl | rfl | rfl)
      · have hsub : v₁ - (-(u₂ 1 / u₂ 2) * (u₂ 2)⁻¹) • v₂ =
            (Pi.single 3 1 : Fin 4 → K) := by
          simp only [v₁, v₂, smul_smul, mul_assoc, inv_mul_cancel₀ hu₂2, mul_one,
            add_sub_cancel_right]
        rw [← hsub]
        exact Submodule.sub_mem _ hv₁_mem (Submodule.smul_mem _ _ hv₂_mem)
      · have hsmul : (u₂ 2)⁻¹ • v₂ = (Pi.single 2 1 : Fin 4 → K) := by
          simp only [v₂, smul_smul, inv_mul_cancel₀ hu₂2, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ hv₂_mem
      · exact hv₃_mem
  rcases orbit_U3_s1_case K hu₃01 with ⟨p₃, i, hp₃⟩
  rcases exists_param_comp K p₂ p₃ with ⟨p, hp⟩
  refine ⟨p, i, ?_⟩
  have hcomp : (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃}).map (coordActLin K p) =
      ((Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃}).map (coordActLin K p₂)).map
        (coordActLin K p₃) := by
    rw [← Submodule.map_comp]
    congr 1; exact LinearMap.ext fun a ↦ hp a
  rw [hcomp, hmap₂, hp₃]

private lemma finrank_span_pair_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u v : V) : Module.finrank K (Submodule.span K ({u, v} : Set V)) ≤ 2 := by
  let f : (Fin 2 → K) →ₗ[K] V :=
    { toFun := fun c ↦ c 0 • u + c 1 • v
      map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
  have hle : Submodule.span K ({u, v} : Set V) ≤ LinearMap.range f := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact ⟨![1, 0], by simp [f]⟩
    · exact ⟨![0, 1], by simp [f]⟩
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le f).trans (by rw [Module.finrank_fin_fun]))

/-- **Subsection 3.4 (`s = 3`, exhaustiveness)**: Every `W ∈ U_3(Alg4_3 K)` lies in the
`Aut(Alg4_3 K)`-orbit of `repU K 3 i` (`W₁`, `W₂`, `W₃`, or `W₄`) for some `i : Fin 4`. -/
theorem orbit_U3_exhaustive (K : Type*) [Field K]
    (W : nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 3 (isAnticommutativeMul_alg4_3 K)) :
    ∃ i : Fin 4, GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 3 W.1 (repU K 3 i).1 := by
  rcases (mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff K 3 W.1).mp W.2 with ⟨w₁, hw₁, hw₁3⟩
  set v₁ : Fin 4 → K := secondCohomologyAlg4_3Equiv K w₁
  have hv₁_mem : v₁ ∈ coordSubspace K W.1 := ⟨w₁, hw₁, rfl⟩
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hw₁3 (by simp [v₁, h0])
  have hex_v₂ : ∃ v₂ ∈ coordSubspace K W.1, v₂ ∉ Submodule.span K {v₁} := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono hall
    rw [finrank_coordSubspace, finrank_span_singleton hv₁_ne] at hfin
    omega
  rcases hex_v₂ with ⟨v₂, hv₂_mem, hv₂_not⟩
  let v₂' : Fin 4 → K := v₂ - (v₂ 3 / v₁ 3) • v₁
  have hv₂'_mem : v₂' ∈ coordSubspace K W.1 :=
    (coordSubspace K W.1).sub_mem hv₂_mem ((coordSubspace K W.1).smul_mem _ hv₁_mem)
  have hv₂'_3 : v₂' 3 = 0 := by
    simp only [v₂', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hw₁3]; ring
  have hv₂'_ne : v₂' ≠ 0 := by
    intro h0; apply hv₂_not
    rw [sub_eq_zero.mp h0]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hex_v₃ : ∃ v₃ ∈ coordSubspace K W.1, v₃ ∉ Submodule.span K {v₁, v₂'} := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono hall
    rw [finrank_coordSubspace] at hfin
    have hsp : Module.finrank K (Submodule.span K ({v₁, v₂'} : Set (Fin 4 → K))) ≤ 2 :=
      finrank_span_pair_le v₁ v₂'
    omega
  rcases hex_v₃ with ⟨v₃, hv₃_mem, hv₃_not⟩
  let v₃' : Fin 4 → K := v₃ - (v₃ 3 / v₁ 3) • v₁
  have hv₃'_mem : v₃' ∈ coordSubspace K W.1 :=
    (coordSubspace K W.1).sub_mem hv₃_mem ((coordSubspace K W.1).smul_mem _ hv₁_mem)
  have hv₃'_3 : v₃' 3 = 0 := by
    simp only [v₃', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hw₁3]; ring
  have hv₃'_not : v₃' ∉ Submodule.span K {v₁, v₂'} := by
    intro hmem; apply hv₃_not
    have heq : v₃ = v₃' + (v₃ 3 / v₁ 3) • v₁ := by simp [v₃']
    rw [heq]
    exact Submodule.add_mem _ hmem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  let p₁ := normalizeTopVectorParam K v₁
  let w₂ : Fin 4 → K := coordAct K p₁ v₂'
  let w₃ : Fin 4 → K := coordAct K p₁ v₃'
  have hw₂_3 : w₂ 3 = 0 := coordAct_three_eq_zero K p₁ hv₂'_3
  have hw₃_3 : w₃ 3 = 0 := coordAct_three_eq_zero K p₁ hv₃'_3
  have hli : LinearIndependent K ![Pi.single 3 1, w₂, w₃] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have hc0 : c 0 = 0 := by
      simpa [Fin.sum_univ_three, hw₂_3, hw₃_3] using congrFun hc 3
    have hlin : coordActLin K p₁ (c 1 • v₂' + c 2 • v₃') = 0 := by
      rw [map_add, map_smul, map_smul, coordActLin_apply, coordActLin_apply]
      simpa [Fin.sum_univ_three, hc0, w₂, w₃] using hc
    have hvlin : c 1 • v₂' + c 2 • v₃' = 0 :=
      coordActLin_injective K p₁ (hlin.trans (map_zero _).symm)
    have hc2 : c 2 = 0 := by
      by_contra hne
      apply hv₃'_not
      have hv3_eq : v₃' = (-(c 2)⁻¹ * c 1) • v₂' := by
        have h1 : c 2 • v₃' = (-c 1) • v₂' := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hvlin
        calc v₃' = (c 2)⁻¹ • (c 2 • v₃') := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (-(c 2)⁻¹ * c 1) • v₂' := by rw [h1, smul_smul]; ring_nf
      rw [hv3_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_smul, add_zero, smul_eq_zero] at hvlin
      exact hvlin.resolve_right hv₂'_ne
    fin_cases m <;> assumption
  have hmap₁ : (coordSubspace K W.1).map (coordActLin K p₁) =
      Submodule.span K {(Pi.single 3 1 : Fin 4 → K), w₂, w₃} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr ?_ :
        Submodule.span K {(Pi.single 3 1 : Fin 4 → K), w₂, w₃} ≤
          (coordSubspace K W.1).map (coordActLin K p₁)) ?_).symm
    · rintro _ (rfl | rfl | rfl)
      · have hsmul : (v₁ 3)⁻¹ • coordAct K p₁ v₁ = Pi.single 3 1 := by
          rw [coordAct_normalizeTopVectorParam K hw₁3, smul_smul, inv_mul_cancel₀ hw₁3, one_smul]
        rw [← hsmul]; exact Submodule.smul_mem _ _ ⟨v₁, hv₁_mem, rfl⟩
      · exact ⟨v₂', hv₂'_mem, rfl⟩
      · exact ⟨v₃', hv₃'_mem, rfl⟩
    · have hfin1 : Module.finrank K ((coordSubspace K W.1).map (coordActLin K p₁)) = 3 :=
        (((coordSubspace K W.1).equivMapOfInjective (coordActLin K p₁)
          (coordActLin_injective K p₁)).finrank_eq.symm).trans (finrank_coordSubspace K W.1)
      have hrng : ({(Pi.single 3 1 : Fin 4 → K), w₂, w₃} : Set (Fin 4 → K)) =
          Set.range ![Pi.single 3 1, w₂, w₃] := by
        ext x
        constructor
        · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      rw [hfin1, hrng, finrank_span_eq_card hli, Fintype.card_fin]
  by_cases hw23 : w₂ 2 = 0 ∧ w₃ 2 = 0
  · refine ⟨2, grassmannianAutRel_of_coordMap K p₁ ?_⟩
    rw [hmap₁, coordSubspace_repU_three]
    have hsp01 : Submodule.span K {w₂, w₃} =
        Submodule.span K {(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1} := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro u (rfl | rfl)
        · have hu : w₂ = w₂ 0 • Pi.single 0 1 + w₂ 1 • Pi.single 1 1 := by
            ext m; fin_cases m <;> simp [hw₂_3, hw23.1]
          rw [hu]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · have hu : w₃ = w₃ 0 • Pi.single 0 1 + w₃ 1 • Pi.single 1 1 := by
            ext m; fin_cases m <;> simp [hw₃_3, hw23.2]
          rw [hu]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · have hli23 : LinearIndependent K ![w₂, w₃] := by
          convert hli.comp ![1, 2]
            (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
          ext k; fin_cases k <;> rfl
        have hli01 : LinearIndependent K ![(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1] := by
          refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
          fin_cases m
          · simpa using congrFun hc 0
          · simpa using congrFun hc 1
        have hr23 : ({w₂, w₃} : Set (Fin 4 → K)) = Set.range ![w₂, w₃] := by
          ext x
          constructor
          · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp
        have hr01 : ({(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1} : Set (Fin 4 → K)) =
            Set.range ![(Pi.single 0 1 : Fin 4 → K), Pi.single 1 1] := by
          ext x
          constructor
          · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp
        rw [hr23, hr01, finrank_span_eq_card hli23, finrank_span_eq_card hli01]
    have h_insert : ∀ (x : Fin 4 → K) (S : Set (Fin 4 → K)),
        Submodule.span K (insert x S) = K ∙ x ⊔ Submodule.span K S :=
      fun x S ↦ Submodule.span_insert x S
    rw [h_insert, hsp01, ← h_insert]
  · have hex_u : ∃ u₂ u₃ : Fin 4 → K, u₂ 3 = 0 ∧ u₂ 2 ≠ 0 ∧ u₃ 3 = 0 ∧
        Submodule.span K {(Pi.single 3 1 : Fin 4 → K), w₂, w₃} =
          Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃} := by
      by_cases hw2_2 : w₂ 2 ≠ 0
      · exact ⟨w₂, w₃, hw₂_3, hw2_2, hw₃_3, rfl⟩
      · push Not at hw2_2
        have hw3_2 : w₃ 2 ≠ 0 := fun h3 ↦ hw23 ⟨hw2_2, h3⟩
        refine ⟨w₃, w₂, hw₃_3, hw3_2, hw₂_3, ?_⟩
        congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rcases hex_u with ⟨u₂, u₃, hu₂3, hu₂2, hu₃3, hsp_u⟩
    let u₃' : Fin 4 → K := u₃ - (u₃ 2 / u₂ 2) • u₂
    have hu₃'3 : u₃' 3 = 0 := by simp [u₃', hu₃3, hu₂3]
    have hu₃'2 : u₃' 2 = 0 := by
      simp only [u₃', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hu₂2]; ring
    have heq_u₃ : u₃ = u₃' + (u₃ 2 / u₂ 2) • u₂ := by simp [u₃']
    have hsp_u' : Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃} =
        Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃'} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ (rfl | rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · rw [heq_u₃]; exact Submodule.add_mem _
            (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · rintro _ (rfl | rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Submodule.sub_mem _
            (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    have hu₃'_ne : u₃' ≠ 0 := by
      intro h0
      have hfin3 : Module.finrank K
          (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃'}) = 3 := by
        rw [← hsp_u', ← hsp_u, ← hmap₁]
        exact (((coordSubspace K W.1).equivMapOfInjective (coordActLin K p₁)
          (coordActLin_injective K p₁)).finrank_eq.symm).trans (finrank_coordSubspace K W.1)
      have hsp2 : Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃'} =
          Submodule.span K ({(Pi.single 3 1 : Fin 4 → K), u₂} : Set (Fin 4 → K)) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ (rfl | rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · rw [h0]; exact Submodule.zero_mem _
        · rintro _ (rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hle2 : Module.finrank K
          (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), u₂, u₃'}) ≤ 2 := by
        rw [hsp2]
        exact finrank_span_pair_le (Pi.single 3 1 : Fin 4 → K) u₂
      omega
    have hu₃'01 : u₃' 0 ≠ 0 ∨ u₃' 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hu₃'_ne; ext m; fin_cases m <;> simp [hall.1, hall.2, hu₃'2, hu₃'3]
    rcases orbit_U3_s1_u2_case K hu₂3 hu₂2 hu₃'3 hu₃'2 hu₃'01 with ⟨p₂, i, hp₂⟩
    rcases exists_param_comp K p₁ p₂ with ⟨p, hp⟩
    refine ⟨i, grassmannianAutRel_of_coordMap K p ?_⟩
    have hcomp : (coordSubspace K W.1).map (coordActLin K p) =
        ((coordSubspace K W.1).map (coordActLin K p₁)).map (coordActLin K p₂) := by
      rw [← Submodule.map_comp]
      congr 1; exact LinearMap.ext fun a ↦ hp a
    rw [hcomp, hmap₁, hsp_u, hsp_u', hp₂]

private theorem mem_span_triple_iff {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v₁ v₂ v₃ x : M) :
    x ∈ Submodule.span K ({v₁, v₂, v₃} : Set M) ↔
      ∃ c₁ c₂ c₃ : K, c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = x := by
  have h1 : Submodule.span K ({v₁, v₂, v₃} : Set M) =
      Submodule.span K (Set.range ![v₁, v₂, v₃]) := by
    congr 1; ext y
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  rw [h1, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, add_assoc] using hc⟩,
    fun ⟨c₁, c₂, c₃, hc⟩ ↦ ⟨![c₁, c₂, c₃], by simpa [Fin.sum_univ_three, add_assoc] using hc⟩⟩

private theorem not_mem_map_span_three_coord (K : Type*) [Field K] (p : AutAlg4_3Param K)
    {a b c : Fin 4} (ha : a ≠ 3) (hb : b ≠ 3) (hc : c ≠ 3) (hab : a ≠ b) (hac : a ≠ c) :
    (Pi.single a 1 : Fin 4 → K) ∉
      (Submodule.span K {(Pi.single 3 1 : Fin 4 → K), Pi.single b 1, Pi.single c 1}).map
        (coordActLin K p) := by
  have hx : p.x ≠ 0 := left_ne_zero_of_mul p.hxz
  have hz : p.z ≠ 0 := right_ne_zero_of_mul p.hxz
  rintro ⟨v, hv, hfv⟩
  rcases (mem_span_triple_iff _ _ _ v).mp hv with ⟨c₁, c₂, c₃, rfl⟩
  set v' : Fin 4 → K := c₁ • Pi.single 3 1 + c₂ • Pi.single b 1 + c₃ • Pi.single c 1
  have h3 := congrFun hfv 3; have h2 := congrFun hfv 2
  have h1 := congrFun hfv 1; have h0 := congrFun hfv 0
  have hv'3 : v' 3 = c₁ := by
    simp [v', Pi.single_eq_of_ne hb.symm, Pi.single_eq_of_ne hc.symm]
  have hv'a : v' a = 0 := by
    simp [v', Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac]
  have hv3_zero : v' 3 = 0 := by
    simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val] at h3
    rw [Pi.single_eq_of_ne ha.symm] at h3
    simpa [hx, hz] using h3
  have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by
    rcases a with ⟨_ | _ | _ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl ha
    · omega
  rcases ha012 with rfl | rfl | rfl
  · have hv'2_zero : v' 2 = 0 := by
      simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val] at h2
      rw [hv3_zero, Pi.single_eq_of_ne (by decide)] at h2
      simpa [hx, hz] using h2
    simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val_zero] at h0
    rw [hv'a, hv'2_zero, hv3_zero] at h0
    simp at h0
  · have hv'2_zero : v' 2 = 0 := by
      simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val] at h2
      rw [hv3_zero, Pi.single_eq_of_ne (by decide)] at h2
      simpa [hx, hz] using h2
    simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val_one] at h1
    rw [hv'a, hv'2_zero, hv3_zero] at h1
    simp at h1
  · simp only [coordActLin_apply, coordAct_apply, Matrix.cons_val] at h2
    rw [hv'a, hv3_zero] at h2
    simp at h2

private theorem not_grassmannianAutRel_repU_three_of_lt (K : Type*) [Field K] {i j : Fin 4}
    (hij : i < j) :
    ¬ GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 3 (repU K 3 i).1 (repU K 3 j).1 := by
  intro hrel
  rcases exists_param_coordMap_of_grassmannianAutRel K hrel with ⟨p, hmap⟩
  have hx : p.x ≠ 0 := left_ne_zero_of_mul p.hxz
  have hz : p.z ≠ 0 := right_ne_zero_of_mul p.hxz
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> dsimp only at hmap
  · have hm : (Pi.single 0 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 (⟨0, by decide⟩ : Fin 4)).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [coordSubspace_repU_three] at hm
    exact not_mem_map_span_three_coord K p (a := 0) (b := 2) (c := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) hm
  · have hm : (Pi.single 0 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 (⟨0, by decide⟩ : Fin 4)).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [coordSubspace_repU_three] at hm
    exact not_mem_map_span_three_coord K p (a := 0) (b := 2) (c := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) hm
  · have he3_mem : (Pi.single 3 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨0, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]; exact Submodule.subset_span (Set.mem_insert _ _)
    have he2_mem : (Pi.single 2 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨0, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have he01_mem : (Pi.single 0 1 + Pi.single 1 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨0, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [coordSubspace_repU_three] at he3_mem he2_mem he01_mem
    rcases he3_mem with ⟨v₃, hv₃, hfv₃⟩
    rcases (mem_span_triple_iff _ _ _ v₃).mp hv₃ with ⟨c₁, c₂, c₃, rfl⟩
    rcases he2_mem with ⟨v₂, hv₂, hfv₂⟩
    rcases (mem_span_triple_iff _ _ _ v₂).mp hv₂ with ⟨d₁, d₂, d₃, rfl⟩
    rcases he01_mem with ⟨v₀, hv₀, hfv₀⟩
    rcases (mem_span_triple_iff _ _ _ v₀).mp hv₀ with ⟨f₁, f₂, f₃, rfl⟩
    have hc3 : p.x ^ 3 * p.z ^ 2 * c₁ = 1 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 3
    have hc0 : p.x ^ 2 * p.z * p.y * c₂ + p.x ^ 2 * p.z * p.u * c₁ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 0
    have hd3 : p.x ^ 3 * p.z ^ 2 * d₁ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 3
    have hd₁ : d₁ = 0 :=
      (mul_eq_zero.mp hd3).resolve_left (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hz))
    subst hd₁
    have hd2 : p.x ^ 2 * p.z ^ 2 * d₂ = 1 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 2
    have hd0 : p.x ^ 2 * p.z * p.y * d₂ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 0
    have hc₁ : c₁ ≠ 0 := fun h ↦ by simp [h] at hc3
    have hd₂ : d₂ ≠ 0 := fun h ↦ by simp [h] at hd2
    have hy : p.y = 0 := by
      rcases mul_eq_zero.mp hd0 with hxy | hnd
      · exact (mul_eq_zero.mp hxy).resolve_left (mul_ne_zero (pow_ne_zero 2 hx) hz)
      · exact absurd hnd hd₂
    have hu : p.u = 0 := by
      have hc0' : p.x ^ 2 * p.z * p.u * c₁ = 0 := by simpa [hy] using hc0
      rcases mul_eq_zero.mp hc0' with hxu | hnc
      · exact (mul_eq_zero.mp hxu).resolve_left (mul_ne_zero (pow_ne_zero 2 hx) hz)
      · exact absurd hnc hc₁
    have hf0 : (0 : K) = 1 := by
      simpa [coordActLin_apply, hy, hu] using congrFun hfv₀ 0
    exact one_ne_zero hf0.symm
  · have hm : (Pi.single 1 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 (⟨1, by decide⟩ : Fin 4)).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [coordSubspace_repU_three] at hm
    exact not_mem_map_span_three_coord K p (a := 1) (b := 2) (c := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) hm
  · have he3_mem : (Pi.single 3 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨1, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]; exact Submodule.subset_span (Set.mem_insert _ _)
    have he2_mem : (Pi.single 2 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨1, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have he01_mem : (Pi.single 0 1 + Pi.single 1 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨1, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [coordSubspace_repU_three] at he3_mem he2_mem he01_mem
    rcases he3_mem with ⟨v₃, hv₃, hfv₃⟩
    rcases (mem_span_triple_iff _ _ _ v₃).mp hv₃ with ⟨c₁, c₂, c₃, rfl⟩
    rcases he2_mem with ⟨v₂, hv₂, hfv₂⟩
    rcases (mem_span_triple_iff _ _ _ v₂).mp hv₂ with ⟨d₁, d₂, d₃, rfl⟩
    rcases he01_mem with ⟨v₀, hv₀, hfv₀⟩
    rcases (mem_span_triple_iff _ _ _ v₀).mp hv₀ with ⟨f₁, f₂, f₃, rfl⟩
    have hc3 : p.x ^ 3 * p.z ^ 2 * c₁ = 1 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 3
    have hc1 : p.x * p.z * p.v * c₂ + p.x * (p.v ^ 2 - p.z * p.g) * c₁ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 1
    have hd3 : p.x ^ 3 * p.z ^ 2 * d₁ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 3
    have hd₁ : d₁ = 0 :=
      (mul_eq_zero.mp hd3).resolve_left (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hz))
    subst hd₁
    have hd2 : p.x ^ 2 * p.z ^ 2 * d₂ = 1 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 2
    have hd1 : p.x * p.z * p.v * d₂ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₂ 1
    have hc₁ : c₁ ≠ 0 := fun h ↦ by simp [h] at hc3
    have hd₂ : d₂ ≠ 0 := fun h ↦ by simp [h] at hd2
    have hv : p.v = 0 := by
      rcases mul_eq_zero.mp hd1 with hxv | hnd
      · exact (mul_eq_zero.mp hxv).resolve_left (mul_ne_zero hx hz)
      · exact absurd hnd hd₂
    have hg : p.g = 0 := by
      have hc1' : p.x * -(p.z * p.g) * c₁ = 0 := by simpa [hv] using hc1
      rcases mul_eq_zero.mp hc1' with hxg | hnc
      · have hzg : p.z * p.g = 0 := by
          simpa [hx] using hxg
        exact (mul_eq_zero.mp hzg).resolve_left hz
      · exact absurd hnc hc₁
    have hf1 : (0 : K) = 1 := by
      simpa [coordActLin_apply, hv, hg] using congrFun hfv₀ 1
    exact one_ne_zero hf1.symm
  · have he3_mem : (Pi.single 3 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨2, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]; exact Submodule.subset_span (Set.mem_insert _ _)
    have he2_mem : (Pi.single 2 1 : Fin 4 → K) ∈
        (coordSubspace K (repU K 3 ⟨2, by omega⟩).1).map (coordActLin K p) := by
      rw [hmap, coordSubspace_repU_three]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [coordSubspace_repU_three] at he3_mem he2_mem
    rcases he3_mem with ⟨v₃, hv₃, hfv₃⟩
    rcases (mem_span_triple_iff _ _ _ v₃).mp hv₃ with ⟨c₁, c₂, c₃, rfl⟩
    rcases he2_mem with ⟨v₂, hv₂, hfv₂⟩
    rcases (mem_span_triple_iff _ _ _ v₂).mp hv₂ with ⟨d₁, d₂, d₃, rfl⟩
    have hc3 : p.x ^ 3 * p.z ^ 2 * c₁ = 1 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 3
    have hc2 : p.x ^ 2 * p.z * p.v * c₁ = 0 := by
      simpa [coordActLin_apply] using congrFun hfv₃ 2
    have hc₁ : c₁ ≠ 0 := fun h ↦ by simp [h] at hc3
    have hv : p.v = 0 := by
      rcases mul_eq_zero.mp hc2 with hxv | hnc
      · exact (mul_eq_zero.mp hxv).resolve_left (mul_ne_zero (pow_ne_zero 2 hx) hz)
      · exact absurd hnc hc₁
    have hd2 : (0 : K) = 1 := by
      simpa [coordActLin_apply, hv] using congrFun hfv₂ 2
    exact one_ne_zero hd2.symm

/-- **Subsection 3.4 (`s = 3`, pairwise disjointness)**: Distinct representatives `repU K 3 i`
and `repU K 3 j` (`i ≠ j`) lie in disjoint `Aut(Alg4_3 K)`-orbits. -/
theorem orbit_U3_pairwise_disjoint (K : Type*) [Field K] {i j : Fin 4} (hij : i ≠ j) :
    ¬ GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 3 (repU K 3 i).1 (repU K 3 j).1 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_grassmannianAutRel_repU_three_of_lt K hlt
  · intro hrel
    rcases hrel with ⟨φ, hφ⟩
    exact not_grassmannianAutRel_repU_three_of_lt K hgt
      ⟨φ.symm, by rw [← hφ, autActGrassmann_symm_self]⟩

/-- **Subsection 3.5 (`s = 4`)**: Every `W ∈ U_4(Alg4_3 K)` equals `repU K 4 (0 : Fin 1)`, hence
lies in its `Aut(Alg4_3 K)`-orbit. -/
theorem orbit_U4_exhaustive (K : Type*) [Field K]
    (W : nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 4 (isAnticommutativeMul_alg4_3 K)) :
    GrassmannianAutRel (isAnticommutativeMul_alg4_3 K) 4 W.1 (repU K 4 (0 : Fin 1)).1 := by
  refine ⟨NonUnitalAlgEquiv.refl K (Alg4_3 K), ?_⟩
  rw [autActGrassmann_refl, Equiv.refl_apply]
  apply Grassmannian.ext
  apply Submodule.map_injective_of_injective (secondCohomologyAlg4_3Equiv K).injective
  have htop1 : coordSubspace K W.1 = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_coordSubspace K W.1).trans (Module.finrank_fin_fun K).symm)
  have htop2 : coordSubspace K (repU K 4 (0 : Fin 1)).1 = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_coordSubspace K (repU K 4 (0 : Fin 1)).1).trans (Module.finrank_fin_fun K).symm)
  exact htop1.trans htop2.symm

/-- **Subsection `n ≥ 9` (`5 ≤ s`)**: The non-Tortkara admissible Grassmannian `U_s(Alg4_3 K)` is
empty for all `5 ≤ s`. -/
theorem nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le (K : Type*) [Field K]
    {s : ℕ} (hs : 5 ≤ s) :
    nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s (isAnticommutativeMul_alg4_3 K) = ∅ := by
  ext W
  simp only [Set.mem_empty_iff_false, iff_false]
  intro _
  have hle : Module.finrank K (coordSubspace K W) ≤ Module.finrank K (Fin 4 → K) :=
    Submodule.finrank_le _
  rw [finrank_coordSubspace, Module.finrank_fin_fun] at hle
  omega

private theorem nonTortkaraAdmissibleGrassmannian_alg4_3_zero_eq_empty (K : Type*) [Field K] :
    nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 0 (isAnticommutativeMul_alg4_3 K) = ∅ := by
  ext W
  simp only [Set.mem_empty_iff_false, iff_false,
    mem_nonTortkaraAdmissibleGrassmannian_alg4_3_iff]
  rintro ⟨w, hw, hw3⟩
  rw [W.submodule_eq_bot_iff.mpr rfl, Submodule.mem_bot] at hw
  subst hw
  simp at hw3

private noncomputable def orbitEquivOfExhaustiveDisjoint
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {hanti : NonAssocAlg.IsAnticommutativeMul A} {s : ℕ}
    {S : Set (Grassmannian K s (secondCohomology K A K hanti))}
    {ι : Type*} (rep : ι → S)
    (hexh : ∀ W : S, ∃ i : ι, GrassmannianAutRel hanti s W.1 (rep i).1)
    (hdisj : ∀ i j : ι, i ≠ j → ¬ GrassmannianAutRel hanti s (rep i).1 (rep j).1) :
    GrassmannianAutOrbit hanti s S ≃ ι :=
  let setoid := grassmannianOrbitSetoid hanti s S
  { toFun := Quotient.lift (fun W ↦ Classical.choose (hexh W))
      fun W₁ W₂ (hrel : setoid.r W₁ W₂) ↦ by
        by_contra hne
        have h1 : setoid.r W₁ (rep (Classical.choose (hexh W₁))) :=
          Classical.choose_spec (hexh W₁)
        have h2 : setoid.r W₂ (rep (Classical.choose (hexh W₂))) :=
          Classical.choose_spec (hexh W₂)
        exact hdisj _ _ hne (setoid.trans (setoid.symm h1) (setoid.trans hrel h2))
    invFun := fun i ↦ Quotient.mk _ (rep i)
    left_inv := fun q ↦ Quotient.inductionOn q fun W ↦ by
      have h1 : setoid.r W (rep (Classical.choose (hexh W))) := Classical.choose_spec (hexh W)
      exact Quotient.sound (setoid.symm h1)
    right_inv := fun i ↦ by
      by_contra hne
      have h1 : setoid.r (rep i) (rep (Classical.choose (hexh (rep i)))) :=
        Classical.choose_spec (hexh (rep i))
      exact hdisj _ _ hne (setoid.symm h1) }

/-- **Complete Orbit Classification**: Canonical bijection between `Aut(Alg4_3 K)`-orbits on
`nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s (isAnticommutativeMul_alg4_3 K)` and
`UOrbitIndex s` for every `s : ℕ`, sending each index `i` to the orbit of `repU K s i`. -/
noncomputable def orbit_U_equiv (K : Type*) [Field K] (s : ℕ) :
    GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) s
      (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) s (isAnticommutativeMul_alg4_3 K)) ≃
      UOrbitIndex s :=
  match s with
  | 0 =>
      have hemp : IsEmpty (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 0
          (isAnticommutativeMul_alg4_3 K)) := by
        rw [nonTortkaraAdmissibleGrassmannian_alg4_3_zero_eq_empty K]
        exact Set.isEmpty_coe_sort.mpr rfl
      have hq : IsEmpty (GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) 0
          (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) 0
            (isAnticommutativeMul_alg4_3 K))) :=
        ⟨fun q ↦ Quotient.inductionOn q fun W ↦ hemp.elim W⟩
      @Equiv.equivOfIsEmpty (GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) 0 _) Empty
        hq inferInstance
  | 1 =>
      orbitEquivOfExhaustiveDisjoint (ι := Fin 1) (repU K 1)
        (fun W ↦ ⟨⟨0, Nat.zero_lt_one⟩, orbit_U1_exhaustive K W⟩)
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  | 2 =>
      orbitEquivOfExhaustiveDisjoint (repU K 2) (orbit_U2_exhaustive K)
        (fun _ _ hij ↦ orbit_U2_pairwise_disjoint K hij)
  | 3 =>
      orbitEquivOfExhaustiveDisjoint (repU K 3) (orbit_U3_exhaustive K)
        (fun _ _ hij ↦ orbit_U3_pairwise_disjoint K hij)
  | 4 =>
      orbitEquivOfExhaustiveDisjoint (ι := Fin 1) (repU K 4)
        (fun W ↦ ⟨(0 : Fin 1), orbit_U4_exhaustive K W⟩)
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  | n + 5 =>
      have hemp : IsEmpty (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) (n + 5)
          (isAnticommutativeMul_alg4_3 K)) := by
        rw [nonTortkaraAdmissibleGrassmannian_alg4_3_eq_empty_of_five_le K (by omega)]
        exact Set.isEmpty_coe_sort.mpr rfl
      have hq : IsEmpty (GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) (n + 5)
          (nonTortkaraAdmissibleGrassmannian K (Alg4_3 K) (n + 5)
            (isAnticommutativeMul_alg4_3 K))) :=
        ⟨fun q ↦ Quotient.inductionOn q fun W ↦ hemp.elim W⟩
      @Equiv.equivOfIsEmpty (GrassmannianAutOrbit (isAnticommutativeMul_alg4_3 K) (n + 5) _) Empty
        hq inferInstance

/-- Evaluating `(orbit_U_equiv K s).symm` returns the orbit of `repU K s i`. -/
@[simp, grind =]
theorem orbit_U_equiv_symm_apply (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    (orbit_U_equiv K s).symm i = Quotient.mk _ (repU K s i) := by
  cases s with
  | zero => exact Empty.elim i
  | succ s =>
      cases s with
      | zero => rfl
      | succ s =>
          cases s with
          | zero => rfl
          | succ s =>
              cases s with
              | zero => rfl
              | succ s =>
                  cases s with
                  | zero => rfl
                  | succ n => exact Empty.elim i

/-- Evaluating `orbit_U_equiv K s` on the orbit of `repU K s i` returns `i`. -/
@[simp, grind =]
theorem orbit_U_equiv_mk_repU (K : Type*) [Field K] (s : ℕ) (i : UOrbitIndex s) :
    orbit_U_equiv K s (Quotient.mk _ (repU K s i)) = i := by
  rw [← orbit_U_equiv_symm_apply]
  exact (orbit_U_equiv K s).apply_symm_apply i

end OrbitClassificationThreeFour

end Papers.arxiv_2203_03416
