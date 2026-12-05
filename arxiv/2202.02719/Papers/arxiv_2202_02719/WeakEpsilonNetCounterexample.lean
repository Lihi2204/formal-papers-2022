module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.WeakEpsilonNet
public import Papers.arxiv_2202_02719.HyperbolicParaboloid
public import Papers.arxiv_2202_02719.LineCompactness
public import Papers.arxiv_2202_02719.LineSpace

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Order.Compact

/-!
# No Weak $\varepsilon$-Nets for Lines and Convex Sets in Space

This module completes the proof of the main counterexample from `arXiv:2202.02719v12`
(*No weak $\varepsilon$-nets for lines and convex sets in space* by Otfried Cheong, Xavier Goaoc,
and Andreas F. Holmsen), establishing that in every dimension $d \ge 3$ and for every
$0 < \varepsilon < 1$ and integer $k$, there exist a finite family $F$ of convex sets and a finite
family $L$ of lines in general position in $\mathbb{R}^d$ such that every $K \in F$ meets at least
$\varepsilon |L|$ lines of $L$, while every set of $k$ lines in $\mathbb{R}^d$ misses at least one
member of $F$.

In contrast to the Alon–Bárány–Füredi–Kleitman weak $\varepsilon$-net theorem for finite point sets
in $\mathbb{R}^d$ (proved here for unweighted finite sets via `IsPointWeakEpsNet`,
`weak_epsilon_net_points`, and `weak_epsilon_net_euclidean` from
`Convex.exists_weak_eps_net_points`), this refutes Bárány's conjecture for lines and convex sets in
all dimensions $d \ge 3$.

## Main declarations

(All declarations below live inside `namespace Papers.arxiv_2202_02719`.)

- `IsLineWeakEpsNet`, `isLineWeakEpsNet_def`, `isLineWeakEpsNet_iff`, `IsLineWeakEpsNet.mono_net`,
  `IsLineWeakEpsNet.mono_eps`, `isLineWeakEpsNet_self`, `not_isLineWeakEpsNet_empty`: weak
  $\varepsilon$-net predicate for finite families of affine lines and elementary properties.
- `exists_specialPosition_no_weak_eps_net_three`: three-dimensional special-position construction
  combining `stabConfig` with hypergraph compactness (`finite_subfamily_misses_k_lines_three`).
- `exists_specialPosition_no_weak_eps_net`: higher-dimensional special-position lifting to
  $\mathbb{R}^d$ ($d \ge 3$) via isometric subspace embedding and orthogonal projection.
- `exists_compact_no_weak_eps_net_lines_le`: compact-body strengthening after Minkowski closed-ball
  inflation and general-position line perturbation.
- `no_weak_eps_net_lines_three`, `no_weak_eps_net_lines_nat`, `no_weak_eps_net_lines`: main
  counterexample in $\mathbb{R}^3$ and in $\mathbb{R}^d$ ($d \ge 3$) for natural and arbitrary
  integer piercing sizes $k$.
- `IsPointWeakEpsNet`, `isPointWeakEpsNet_def`, `isPointWeakEpsNet_iff`,
  `weak_epsilon_net_points`, `weak_epsilon_net_euclidean`: unweighted weak $\varepsilon$-net
  theorem for finite point sets in $\mathbb{R}^d$ deduced from `Convex.exists_weak_eps_net_points`.
- `not_exists_lineWeakEpsNet_of_three_le`: non-existence of constant-size weak $\varepsilon$-nets
  for lines in general position in $\mathbb{R}^d$ ($d \ge 3$), contrasting directly with
  `weak_epsilon_net_euclidean`.

## Source correspondence

Formalizes Section 1 ( and the unnumbered Weak $\varepsilon$-net theorem),
Section 4, and Section 5 of `arXiv:2202.02719`:

- Section 1, unnumbered Weak $\varepsilon$-net theorem: `IsPointWeakEpsNet`,
  `weak_epsilon_net_points`, `weak_epsilon_net_euclidean` (deduced from
  `Convex.exists_weak_eps_net_points` in `PaperLib.Geometry.Convex.WeakEpsilonNet`).
- Section 1, : `no_weak_eps_net_lines`, `no_weak_eps_net_lines_nat`,
  `exists_compact_no_weak_eps_net_lines_le`, `IsLineWeakEpsNet`,
  `not_exists_lineWeakEpsNet_of_three_le`.
- Section 4 ($d = 3$ proof): `exists_specialPosition_no_weak_eps_net_three`,
  `no_weak_eps_net_lines_three`.
- Section 5 ($d \ge 4$ proof): `exists_specialPosition_no_weak_eps_net`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02719

open scoped Pointwise

/-! ### Weak `ε`-nets for finite families of affine lines -/

section LineWeakEpsNet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite set of lines `T : Finset (AffineLine E)` is a **weak `ε`-net** for a finite set of
lines `L : Finset (AffineLine E)` if every convex set `K : Set E` intersecting at least
`ε * L.card` lines of `L` intersects at least one line in `T`. -/
def IsLineWeakEpsNet (L : Finset (AffineLine E)) (ε : ℝ) (T : Finset (AffineLine E)) : Prop := by
  classical
  exact ∀ K : Set E, Convex ℝ K →
    ε * (L.card : ℝ) ≤
      ((L.filter fun ℓ : AffineLine E ↦ (K ∩ (ℓ : Set E)).Nonempty).card : ℝ) →
    ∃ ℓ ∈ T, (K ∩ (ℓ : Set E)).Nonempty

/-- Definitional unfolding of `IsLineWeakEpsNet`. -/
theorem isLineWeakEpsNet_def (L : Finset (AffineLine E)) (ε : ℝ) (T : Finset (AffineLine E)) :
    IsLineWeakEpsNet L ε T = by
      classical
      exact ∀ K : Set E, Convex ℝ K →
        ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine E ↦ (K ∩ (ℓ : Set E)).Nonempty).card : ℝ) →
        ∃ ℓ ∈ T, (K ∩ (ℓ : Set E)).Nonempty := rfl

/-- Characterization of `IsLineWeakEpsNet`. -/
@[simp, grind =]
theorem isLineWeakEpsNet_iff {L : Finset (AffineLine E)} {ε : ℝ} {T : Finset (AffineLine E)} :
    IsLineWeakEpsNet L ε T ↔ by
      classical
      exact ∀ K : Set E, Convex ℝ K →
        ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine E ↦ (K ∩ (ℓ : Set E)).Nonempty).card : ℝ) →
        ∃ ℓ ∈ T, (K ∩ (ℓ : Set E)).Nonempty := Iff.rfl

/-- Enlarging the transversal set `T` preserves `IsLineWeakEpsNet`. -/
theorem IsLineWeakEpsNet.mono_net {L : Finset (AffineLine E)} {ε : ℝ}
    {T₁ T₂ : Finset (AffineLine E)} (h : IsLineWeakEpsNet L ε T₁) (hsub : T₁ ⊆ T₂) :
    IsLineWeakEpsNet L ε T₂ := fun K hK hcard ↦
  let ⟨ℓ, hℓ, hinter⟩ := h K hK hcard
  ⟨ℓ, hsub hℓ, hinter⟩

/-- Increasing `ε` preserves `IsLineWeakEpsNet`. -/
theorem IsLineWeakEpsNet.mono_eps {L : Finset (AffineLine E)} {ε₁ ε₂ : ℝ}
    {T : Finset (AffineLine E)} (h : IsLineWeakEpsNet L ε₁ T) (hε : ε₁ ≤ ε₂) :
    IsLineWeakEpsNet L ε₂ T := fun K hK hcard ↦
  h K hK ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcard)

/-- Any nonempty finite family `L` of lines is a weak `ε`-net for itself whenever `0 < ε`. -/
theorem isLineWeakEpsNet_self {L : Finset (AffineLine E)} (hL : L.Nonempty) {ε : ℝ}
    (hε : 0 < ε) : IsLineWeakEpsNet L ε L := by
  classical
  intro K _ hcard
  have hpos : 0 < ε * (L.card : ℝ) := mul_pos hε (Nat.cast_pos.mpr hL.card_pos)
  have hfilt_pos : 0 < (L.filter fun ℓ : AffineLine E ↦ (K ∩ (ℓ : Set E)).Nonempty).card := by
    exact_mod_cast lt_of_lt_of_le hpos hcard
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hfilt_pos
  rw [Finset.mem_filter] at hℓ
  exact ⟨ℓ, hℓ.1, hℓ.2⟩

/-- Negative witness: the empty line family `∅` admits no weak `ε`-net `T`, as witnessed by the
empty convex set. -/
theorem not_isLineWeakEpsNet_empty (ε : ℝ) (T : Finset (AffineLine E)) :
    ¬ IsLineWeakEpsNet (∅ : Finset (AffineLine E)) ε T := by
  classical
  intro h
  obtain ⟨ℓ, _, hx⟩ := h ∅ convex_empty (by simp)
  simp at hx

end LineWeakEpsNet

/-! ### Special-position construction in three dimensions -/

section SpecialPositionThree

/-- Special-position three-dimensional construction: for every `0 < ε < 1` and `k : ℕ`, choosing
`n = ⌊k / (1 - ε)⌋₊ + 1` in `stabConfig n` and applying hypergraph compactness produces a nonempty
finite family `F` of nonempty compact convex sets in `ℝ³` and a nonempty finite line family `L` in
`ℝ³` such that every `K ∈ F` meets at least `ε * L.card` lines of `L`, while every set `R` of at
most `k` lines in `ℝ³` misses at least one member of `F`. -/
theorem exists_specialPosition_no_weak_eps_net_three {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℕ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin 3))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      F.Nonempty ∧ L.Nonempty ∧
      (∀ K ∈ F, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty) ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty).card : ℝ)) ∧
      (∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card ≤ k →
        ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let n : ℕ := Nat.floor ((k : ℝ) / (1 - ε)) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hfl : (k : ℝ) / (1 - ε) < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
  have hk_lt : (k : ℝ) < (1 - ε) * (n : ℝ) := by linarith [(div_lt_iff₀ h1ε).mp hfl]
  let L : Finset (AffineLine E₃) := stabConfig n
  have hL_card : L.card = n := stabConfig_card n
  have hL_ne : L.Nonempty := Finset.card_pos.mp (hL_card ▸ hn_pos)
  let Fhat : Set (Set E₃) := { K : Set E₃ | IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
    ε * (L.card : ℝ) ≤ ((L.filter fun ℓ : AffineLine E₃ ↦ (K ∩ (ℓ : Set E₃)).Nonempty).card : ℝ) }
  have hmiss_Fhat : ∀ R : Finset (AffineLine E₃), R.card ≤ k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set E₃) := by
    intro R hRk
    let B : Finset (AffineLine E₃) := L \ R
    have hBL : B ⊆ stabConfig n := Finset.sdiff_subset
    have hBR : Disjoint B R := Finset.sdiff_disjoint
    have hL_sub : L ⊆ B ∪ R := fun ℓ hℓ ↦ by
      by_cases hℓR : ℓ ∈ R
      · exact Finset.mem_union_right B hℓR
      · exact Finset.mem_union_left R (Finset.mem_sdiff.mpr ⟨hℓ, hℓR⟩)
    have hcard_sum : (n : ℝ) ≤ (B.card : ℝ) + (R.card : ℝ) := by
      rw [← hL_card]
      exact_mod_cast (Finset.card_le_card hL_sub).trans (Finset.card_union_le B R)
    have hRk_real : (R.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hRk
    have hεn_lt_B : ε * (n : ℝ) < (B.card : ℝ) := by linarith
    have hB_pos : 0 < B.card := by
      exact_mod_cast (mul_pos hε0 (Nat.cast_pos.mpr hn_pos)).trans hεn_lt_B
    obtain ⟨I, β, m, _, _, _, hK_comp, hK_conv, hK_ne, hK_hit, hK_miss⟩ :=
      stabConfig_effective hBL (Finset.card_pos.mp hB_pos) R hBR
    let K := stabPolytope I β m
    have hB_filt : B ⊆ L.filter fun ℓ : AffineLine E₃ ↦ (K ∩ (ℓ : Set E₃)).Nonempty := fun b hb ↦
      Finset.mem_filter.mpr ⟨hBL hb, hK_hit b hb⟩
    have hB_le_filt :
        (B.card : ℝ) ≤ ((L.filter fun ℓ : AffineLine E₃ ↦ (K ∩ (ℓ : Set E₃)).Nonempty).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hB_filt
    exact ⟨K, ⟨hK_comp, hK_conv, hK_ne, hL_card ▸ hεn_lt_B.le.trans hB_le_filt⟩, hK_miss⟩
  obtain ⟨F, hFFhat, hF_miss⟩ :=
    finite_subfamily_misses_k_lines_three Fhat (fun K hK ↦ hK.1) (fun K hK ↦ hK.2.1) k hmiss_Fhat
  obtain ⟨K₀, hK₀, -⟩ := hF_miss ∅ (Nat.zero_le k)
  exact ⟨F, L, ⟨K₀, hK₀⟩, hL_ne, fun K hK ↦ ⟨(hFFhat hK).1, (hFFhat hK).2.1, (hFFhat hK).2.2.1⟩,
    fun K hK ↦ (hFFhat hK).2.2.2, hF_miss⟩

end SpecialPositionThree

/-! ### Isometric lifting and orthogonal projection in higher dimensions -/

section HigherDimensionalLift

private noncomputable def embedThree {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun j : Fin d ↦ if hj : j.1 < 3 then v ⟨j.1, hj⟩ else 0
  map_add' x y := by
    ext j; simp only [PiLp.add_apply]; split_ifs with hj
    · rfl
    · simp
  map_smul' c x := by
    ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs with hj
    · rfl
    · simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    let emb : Fin 3 ↪ Fin d :=
      ⟨fun i ↦ ⟨i.1, i.2.trans_le hd⟩, fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsum : (∑ j : Fin d, ‖(WithLp.toLp 2 fun j : Fin d ↦
          if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0) j‖ ^ 2) =
        ∑ j ∈ Finset.univ.map emb, ‖(WithLp.toLp 2 fun j : Fin d ↦
          if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0) j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      have hj3 : ¬ j.1 < 3 := fun hj3 ↦
        hj_not (Finset.mem_map.mpr ⟨⟨j.1, hj3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hj3]
    rw [hsum, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(if hj : (emb i).1 < 3 then x ⟨(emb i).1, hj⟩ else 0 : ℝ)‖ ^ 2 = ‖x i‖ ^ 2
    have hi : (emb i).1 = i.1 := rfl
    simp [hi, i.2]

private def projThree {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w := WithLp.toLp 2 fun i : Fin 3 ↦ w ⟨i.1, i.2.trans_le hd⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma projThree_embedThree {d : ℕ} (hd : 3 ≤ d) (v : EuclideanSpace ℝ (Fin 3)) :
    projThree hd (embedThree hd v) = v := by
  ext i; simp [projThree, embedThree]

private noncomputable def embedLine {d : ℕ} (hd : 3 ≤ d)
    (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))) : AffineLine (EuclideanSpace ℝ (Fin d)) where
  toAffineSubspace := ℓ.toAffineSubspace.map (embedThree hd).toLinearMap.toAffineMap
  finrank_direction := by
    obtain ⟨u, hu_norm, hu_dir⟩ := ℓ.exists_unit_dir
    have hu' : (embedThree hd).toLinearMap u ≠ 0 := by
      change embedThree hd u ≠ 0
      rw [← norm_ne_zero_iff, (embedThree hd).norm_map, hu_norm]
      exact one_ne_zero
    rw [AffineSubspace.map_direction, hu_dir]
    change Module.finrank ℝ ↥(Submodule.map (embedThree hd).toLinearMap (ℝ ∙ u)) = 1
    rw [Submodule.map_span, Set.image_singleton, finrank_span_singleton hu']

private lemma coe_embedLine {d : ℕ} (hd : 3 ≤ d) (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))) :
    (embedLine hd ℓ : Set (EuclideanSpace ℝ (Fin d))) =
      embedThree hd '' (ℓ : Set (EuclideanSpace ℝ (Fin 3))) :=
  AffineSubspace.coe_map _ _

private lemma embedLine_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (embedLine hd) := fun ℓ₁ ℓ₂ h ↦ by
  apply AffineLine.ext_set
  have hset : (embedLine hd ℓ₁ : Set (EuclideanSpace ℝ (Fin d))) =
      (embedLine hd ℓ₂ : Set (EuclideanSpace ℝ (Fin d))) := congrArg SetLike.coe h
  rw [coe_embedLine, coe_embedLine] at hset
  exact (embedThree hd).injective.image_injective hset

private lemma exists_line_superset_projThree {d : ℕ} (hd : 3 ≤ d)
    (r : AffineLine (EuclideanSpace ℝ (Fin d))) :
    ∃ ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)), ∀ x ∈ r, projThree hd x ∈ ℓ := by
  obtain ⟨p, hp⟩ := r.nonempty
  obtain ⟨u, hu_norm, hu_dir⟩ := r.exists_unit_dir
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hr_eq : r = AffineLine.mkLine p u hu :=
    AffineLine.eq_mkLine_of_mem_of_direction_eq hp hu hu_dir
  by_cases hπu : projThree hd u = 0
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [e₀] at h0
    refine ⟨AffineLine.mkLine (projThree hd p) e₀ he₀, fun x hx ↦ ?_⟩
    rw [hr_eq, AffineLine.mem_mkLine_iff] at hx; obtain ⟨t, rfl⟩ := hx
    rw [map_add, map_smul, hπu, smul_zero, add_zero]
    exact AffineLine.self_mem_mkLine _ _ _
  · refine ⟨AffineLine.mkLine (projThree hd p) (projThree hd u) hπu, fun x hx ↦ ?_⟩
    rw [hr_eq, AffineLine.mem_mkLine_iff] at hx; obtain ⟨t, rfl⟩ := hx
    rw [map_add, map_smul, AffineLine.mem_mkLine_iff]
    exact ⟨t, rfl⟩

/-- Special-position construction in `ℝ^d` (`d ≥ 3`): for every `0 < ε < 1` and `k : ℕ`, embedding
the three-dimensional family into a three-dimensional coordinate subspace of `ℝ^d` and projecting
arbitrary lines in `ℝ^d` orthogonally onto that subspace yields a nonempty finite family `F` of
nonempty compact convex sets and a nonempty finite line family `L` in `ℝ^d` satisfying the
`ε`-intersection and `k`-line avoidance properties. -/
theorem exists_specialPosition_no_weak_eps_net {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin d))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))),
      F.Nonempty ∧ L.Nonempty ∧
      (∀ K ∈ F, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty) ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin d)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty).card : ℝ)) ∧
      (∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), R.card ≤ k →
        ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let Ed := EuclideanSpace ℝ (Fin d)
  obtain ⟨F₃, L₃, hF₃_ne, hL₃_ne, hF₃_props, hF₃_hit, hF₃_miss⟩ :=
    exists_specialPosition_no_weak_eps_net_three hε0 hε1 k
  let ι := embedThree hd
  let F : Finset (Set Ed) := F₃.image fun K ↦ ι '' K
  let L : Finset (AffineLine Ed) := L₃.image (embedLine hd)
  have hL_card : L.card = L₃.card := Finset.card_image_of_injective L₃ (embedLine_injective hd)
  refine ⟨F, L, hF₃_ne.image _, hL₃_ne.image _, ?_, ?_, ?_⟩
  · intro Kd hKd
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hKd
    obtain ⟨hcomp, hconv, hne⟩ := hF₃_props K hK
    exact ⟨hcomp.image ι.continuous, hconv.linear_image ι.toLinearMap, hne.image ι⟩
  · intro Kd hKd
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hKd
    have hfilt_eq : L.filter (fun ℓ : AffineLine Ed ↦ ((ι '' K) ∩ (ℓ : Set Ed)).Nonempty) =
        (L₃.filter fun ℓ₃ : AffineLine E₃ ↦
          (K ∩ (ℓ₃ : Set E₃)).Nonempty).image (embedLine hd) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_image, L]
      constructor
      · rintro ⟨⟨ℓ₃, hℓ₃, rfl⟩, hne⟩
        rw [coe_embedLine, ← Set.image_inter ι.injective, Set.image_nonempty] at hne
        exact ⟨ℓ₃, ⟨hℓ₃, hne⟩, rfl⟩
      · rintro ⟨ℓ₃, ⟨hℓ₃, hne⟩, rfl⟩
        refine ⟨⟨ℓ₃, hℓ₃, rfl⟩, ?_⟩
        rw [coe_embedLine, ← Set.image_inter ι.injective, Set.image_nonempty]
        exact hne
    rw [hL_card, hfilt_eq, Finset.card_image_of_injective _ (embedLine_injective hd)]
    exact hF₃_hit K hK
  · intro R hRk
    choose projLine hprojLine using exists_line_superset_projThree hd
    let R₃ : Finset (AffineLine E₃) := R.image projLine
    obtain ⟨K, hKF₃, hK_disj⟩ := hF₃_miss R₃ (Finset.card_image_le.trans hRk)
    refine ⟨ι '' K, Finset.mem_image_of_mem _ hKF₃, fun r hr ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨y, hyK, rfl⟩ hxr
    have hy_proj : y ∈ projLine r := by
      have hmem := hprojLine r (ι y) hxr
      rwa [projThree_embedThree] at hmem
    exact Set.disjoint_left.mp (hK_disj (projLine r) (Finset.mem_image_of_mem _ hr)) hyK hy_proj

end HigherDimensionalLift

/-! ### Inflation and perturbation into general position -/

section InflationAndPerturbation

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    {s : Finset α} (hs : s.Nonempty) {g : α → X → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ g a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have ha : Continuous (g a) := hg a (Finset.mem_cons_self a t)
    have ht : Continuous (fun x ↦ t.inf' hne (fun b ↦ g b x)) :=
      ih fun b hb ↦ hg b (Finset.mem_cons.mpr (Or.inr hb))
    have heq : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun b ↦ g b x)) =
        fun x ↦ min (g a x) (t.inf' hne (fun b ↦ g b x)) :=
      funext fun x ↦ Finset.inf'_cons hne _
    rw [heq]; exact ha.min ht

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    {s : Finset α} (hs : s.Nonempty) {g : α → X → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ g a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have ha : Continuous (g a) := hg a (Finset.mem_cons_self a t)
    have ht : Continuous (fun x ↦ t.sup' hne (fun b ↦ g b x)) :=
      ih fun b hb ↦ hg b (Finset.mem_cons.mpr (Or.inr hb))
    have heq : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun b ↦ g b x)) =
        fun x ↦ max (g a x) (t.sup' hne (fun b ↦ g b x)) :=
      funext fun x ↦ Finset.sup'_cons hne _
    rw [heq]; exact ha.max ht

private lemma exists_uniform_norm_bound {E : Type*} [NormedAddCommGroup E]
    (F₀ : Finset (Set E)) (hcomp : ∀ K ∈ F₀, IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ K ∈ F₀, ∀ y ∈ K, ‖y‖ ≤ M := by
  have hU_comp : IsCompact (⋃ K ∈ F₀, K) :=
    F₀.finite_toSet.isCompact_biUnion fun K hK ↦ hcomp K hK
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hU_comp.isBounded
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun K hK y hy ↦ ?_⟩
  exact (hM₀ y (Set.mem_iUnion₂.mpr ⟨K, hK, hy⟩)).trans (le_max_left M₀ 1)

private lemma one_le_lineDist_of_disjoint_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) {M : ℝ} (hKM : ∀ y ∈ K, ‖y‖ ≤ M) {ℓ : AffineLine E}
    (hmiss : ¬ ((ℓ : Set E) ∩ Metric.closedBall (0 : E) (M + 1)).Nonempty) :
    1 ≤ lineDist K ℓ := by
  obtain ⟨y, hyK, hy_eq⟩ := exists_mem_ptLineDist_eq_lineDist hKne hKcomp ℓ
  obtain ⟨z, hzℓ, hz_eq⟩ := exists_mem_dist_eq_ptLineDist y ℓ
  have hy_norm : ‖y‖ ≤ M := hKM y hyK
  have hz_not : z ∉ Metric.closedBall (0 : E) (M + 1) := fun hzB ↦ hmiss ⟨z, hzℓ, hzB⟩
  have hz_norm : M + 1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_not
  have hdiff : ‖z‖ - ‖y‖ ≤ dist y z := by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le z y
  linarith

private lemma exists_uniform_lineDist_margin {d : ℕ} (hd : 3 ≤ d)
    (F₀ : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hF₀_ne : F₀.Nonempty)
    (hF₀_props : ∀ K ∈ F₀, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty) (k : ℕ)
    (hF₀_miss : ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), R.card ≤ k →
      ∃ K ∈ F₀, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ δ > 0, ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), R.card ≤ k →
      ∃ K ∈ F₀, ∀ ℓ ∈ R, δ ≤ lineDist K ℓ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, fun R hR0 ↦ ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at hR0; subst hR0
    obtain ⟨K, hK⟩ := hF₀_ne
    exact ⟨K, hK, fun ℓ hℓ ↦ False.elim (Finset.notMem_empty ℓ hℓ)⟩
  · obtain ⟨M, hM1, hKM⟩ := exists_uniform_norm_bound F₀ fun K hK ↦ (hF₀_props K hK).1
    let B' : Set E := Metric.closedBall 0 (M + 1)
    let Hit : Set (AffineLine E) := { ℓ : AffineLine E | ((ℓ : Set E) ∩ B').Nonempty }
    have hHit_comp : IsCompact Hit := AffineLine.isCompact_hitting (isCompact_closedBall 0 (M + 1))
    let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : E ↦ v ⟨0, by omega⟩) h; simp [e₀] at h0
    let ℓ₀ : AffineLine E := AffineLine.mkLine 0 e₀ he₀
    have hℓ₀_hit : ℓ₀ ∈ Hit :=
      ⟨0, AffineLine.self_mem_mkLine 0 e₀ he₀, Metric.mem_closedBall_self (by linarith)⟩
    let X : Set (Fin k → AffineLine E) := Set.pi Set.univ fun _ : Fin k ↦ Hit
    have hX_comp : IsCompact X := isCompact_univ_pi fun _ ↦ hHit_comp
    have hX_ne : X.Nonempty := ⟨fun _ ↦ ℓ₀, fun _ _ ↦ hℓ₀_hit⟩
    have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩
    let f : (Fin k → AffineLine E) → ℝ := fun x ↦ F₀.sup' hF₀_ne fun K ↦
      (Finset.univ : Finset (Fin k)).inf' hfin_ne fun i ↦ lineDist K (x i)
    have hf_cont : Continuous f :=
      continuous_finset_sup' hF₀_ne fun K hK ↦ continuous_finset_inf' hfin_ne fun i _ ↦
        (continuous_lineDist (hF₀_props K hK).2.2 (hF₀_props K hK).1).comp (continuous_apply i)
    have hf_pos : ∀ x : Fin k → AffineLine E, 0 < f x := fun x ↦ by
      obtain ⟨K, hKF₀, hKdisj⟩ := hF₀_miss (Finset.univ.image x)
        (Finset.card_image_le.trans (by simp))
      have hinf_pos : 0 < (Finset.univ : Finset (Fin k)).inf' hfin_ne fun i ↦ lineDist K (x i) :=
        (Finset.lt_inf'_iff _).mpr fun i _ ↦
          (lineDist_pos_iff_disjoint (hF₀_props K hKF₀).2.2 (hF₀_props K hKF₀).1 (x i)).mpr
            (hKdisj (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)))
      exact hinf_pos.trans_le (Finset.le_sup'
        (f := fun K ↦ (Finset.univ : Finset (Fin k)).inf' hfin_ne fun i ↦ lineDist K (x i)) hKF₀)
    obtain ⟨x₀, _, hx₀_min⟩ := hX_comp.exists_isMinOn hX_ne hf_cont.continuousOn
    let δ₀ : ℝ := f x₀
    let δ : ℝ := min 1 δ₀
    refine ⟨δ, lt_min zero_lt_one (hf_pos x₀), fun R hRk ↦ ?_⟩
    let R' : Finset (AffineLine E) := R.filter fun ℓ : AffineLine E ↦ ((ℓ : Set E) ∩ B').Nonempty
    have hR'k : R'.card ≤ k := (Finset.card_filter_le R _).trans hRk
    by_cases hR'ne : R'.Nonempty
    · let eR : R' ≃ Fin R'.card := R'.equivFin
      let x : Fin k → AffineLine E := fun i ↦
        if hi : i.1 < R'.card then (eR.symm ⟨i.1, hi⟩).1 else hR'ne.choose
      have hx_mem : x ∈ X := fun i _ ↦ by
        dsimp only [x]; split_ifs with hi
        · exact (Finset.mem_filter.mp (eR.symm ⟨i.1, hi⟩).2).2
        · exact (Finset.mem_filter.mp hR'ne.choose_spec).2
      have hδ₀_le_fx : δ₀ ≤ f x := hx₀_min hx_mem
      obtain ⟨K, hKF₀, hK_eq⟩ := Finset.exists_mem_eq_sup' hF₀_ne
        (fun K ↦ (Finset.univ : Finset (Fin k)).inf' hfin_ne fun i ↦ lineDist K (x i))
      have hK_inf : δ₀ ≤ (Finset.univ : Finset (Fin k)).inf' hfin_ne fun i ↦ lineDist K (x i) :=
        hK_eq ▸ hδ₀_le_fx
      refine ⟨K, hKF₀, fun ℓ hℓR ↦ ?_⟩
      by_cases hℓB : ((ℓ : Set E) ∩ B').Nonempty
      · have hℓR' : ℓ ∈ R' := Finset.mem_filter.mpr ⟨hℓR, hℓB⟩
        let j : Fin R'.card := eR ⟨ℓ, hℓR'⟩
        let i : Fin k := ⟨j.1, j.2.trans_le hR'k⟩
        have hxi : x i = ℓ := by
          have hj : i.1 < R'.card := j.2
          simp only [x, hj, ↓reduceDIte]
          exact congrArg Subtype.val (eR.symm_apply_apply ⟨ℓ, hℓR'⟩)
        rw [← hxi]
        exact (min_le_right 1 δ₀).trans (hK_inf.trans (Finset.inf'_le _ (Finset.mem_univ i)))
      · exact (min_le_left 1 δ₀).trans (one_le_lineDist_of_disjoint_closedBall
          (hF₀_props K hKF₀).2.2 (hF₀_props K hKF₀).1 (hKM K hKF₀) hℓB)
    · obtain ⟨K, hKF₀⟩ := hF₀_ne
      refine ⟨K, hKF₀, fun ℓ hℓR ↦ (min_le_left 1 δ₀).trans ?_⟩
      exact one_le_lineDist_of_disjoint_closedBall (hF₀_props K hKF₀).2.2 (hF₀_props K hKF₀).1
        (hKM K hKF₀) fun hne ↦ hR'ne ⟨ℓ, Finset.mem_filter.mpr ⟨hℓR, hne⟩⟩

private lemma mem_add_closedBall_of_dist_le {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {y z : E} {r : ℝ} (hy : y ∈ K) (hdist : dist z y ≤ r) :
    z ∈ K + Metric.closedBall (0 : E) r := by
  refine ⟨y, hy, z - y, ?_, add_sub_cancel y z⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hdist

private lemma hit_inflated_of_perturbed_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {M r η : ℝ} (hKM : ∀ y ∈ K, ‖y‖ ≤ M)
    {p u p' u' : E} (hp_norm : ‖p‖ ≤ M) (hu_norm : ‖u‖ = 1) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hp_dist : dist p' p < η) (hu_dist : dist u' u < η) (hη : η * (1 + 2 * M) ≤ r)
    (hhit : (K ∩ (AffineLine.mkLine p u hu : Set E)).Nonempty) :
    ((K + Metric.closedBall (0 : E) r) ∩ (AffineLine.mkLine p' u' hu' : Set E)).Nonempty := by
  obtain ⟨y, hyK, hyℓ⟩ := hhit
  rw [SetLike.mem_coe, AffineLine.mem_mkLine_iff] at hyℓ
  obtain ⟨t, rfl⟩ := hyℓ
  have hy_norm : ‖p + t • u‖ ≤ M := hKM _ hyK
  have ht_abs : |t| ≤ 2 * M := by
    have htu : ‖t • u‖ = |t| := by rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    have hsub : ‖t • u‖ ≤ ‖p + t • u‖ + ‖p‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (p + t • u) p
    linarith
  let y' : E := p' + t • u'
  have hy'_mem : y' ∈ (AffineLine.mkLine p' u' hu' : Set E) :=
    (AffineLine.mem_mkLine_iff _ _ _ _).mpr ⟨t, rfl⟩
  have hdist_y : dist y' (p + t • u) ≤ r := by
    rw [dist_eq_norm,
      show y' - (p + t • u) = (p' - p) + t • (u' - u) by dsimp [y']; rw [smul_sub]; abel]
    calc ‖(p' - p) + t • (u' - u)‖
        ≤ ‖p' - p‖ + ‖t • (u' - u)‖ := norm_add_le _ _
      _ = dist p' p + |t| * dist u' u := by
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ η + (2 * M) * η := by
          have h2 : |t| * dist u' u ≤ (2 * M) * η :=
            mul_le_mul ht_abs hu_dist.le dist_nonneg (by linarith [abs_nonneg t])
          linarith [hp_dist.le]
      _ = η * (1 + 2 * M) := by ring
      _ ≤ r := hη
  exact ⟨y', mem_add_closedBall_of_dist_le hyK hdist_y, hy'_mem⟩

/-- Compact-body counterexample in `ℝ^d` (`d ≥ 3`): for every `0 < ε < 1` and `k : ℕ`, there exist
a nonempty finite family `F` of nonempty compact convex sets and a nonempty finite family `L` of
lines in general position in `ℝ^d` such that every `K ∈ F` intersects at least `ε * L.card` lines
of `L`, while every set `T` of at most `k` lines in `ℝ^d` misses at least one member of `F`. -/
theorem exists_compact_no_weak_eps_net_lines_le {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin d))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))),
      F.Nonempty ∧ L.Nonempty ∧
      (∀ K ∈ F, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty) ∧
      LinesInGeneralPosition L ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin d)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty).card : ℝ)) ∧
      (∀ T : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), T.card ≤ k →
        ∃ K ∈ F, ∀ ℓ ∈ T, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨F₀, L₀, hF₀_ne, hL₀_ne, hF₀_props, hF₀_hit, hF₀_miss⟩ :=
    exists_specialPosition_no_weak_eps_net hd hε0 hε1 k
  obtain ⟨δ, hδ_pos, hδ_margin⟩ :=
    exists_uniform_lineDist_margin hd F₀ hF₀_ne hF₀_props k hF₀_miss
  obtain ⟨M, hM1, hKM⟩ := exists_uniform_norm_bound F₀ fun K hK ↦ (hF₀_props K hK).1
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hr_lt_δ : r < δ := half_lt_self hδ_pos
  let F : Finset (Set E) := F₀.image fun K ↦ K + Metric.closedBall (0 : E) r
  let p : L₀ → E := fun i ↦ i.1.footpoint
  choose u hu_norm hu_dir using fun i : L₀ ↦ i.1.exists_unit_dir
  have hu_ne : ∀ i : L₀, u i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [hu_norm i]; exact one_ne_zero)
  have hmk_eq : ∀ i : L₀, AffineLine.mkLine (p i) (u i) (hu_ne i) = i.1 := fun i ↦
    (AffineLine.eq_mkLine_of_mem_of_direction_eq i.1.footpoint_mem (hu_ne i) (hu_dir i)).symm
  let η : ℝ := r / (2 * (1 + 2 * M))
  have hη_pos : 0 < η := div_pos hr_pos (by positivity)
  have hη_bound : η * (1 + 2 * M) ≤ r := by
    have hpos : (0 : ℝ) < 1 + 2 * M := by positivity
    have heq : η * (1 + 2 * M) = r / 2 := by dsimp only [η]; field_simp
    linarith
  obtain ⟨p', u', hu', hdist', hinj', hgp'⟩ :=
    exists_perturbation_linesInGeneralPosition hd p u hu_ne hη_pos
  let ℓ' : L₀ → AffineLine E := fun i ↦ AffineLine.mkLine (p' i) (u' i) (hu' i)
  let L : Finset (AffineLine E) := Finset.univ.image ℓ'
  have hL_card : L.card = L₀.card := by
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_coe]
  have hL_ne : L.Nonempty := Finset.card_pos.mp (hL_card ▸ hL₀_ne.card_pos)
  refine ⟨F, L, hF₀_ne.image _, hL_ne, ?_, hgp', ?_, ?_⟩
  · intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨hcomp, hconv, hne⟩ := hF₀_props K hK
    exact ⟨hcomp.add (isCompact_closedBall 0 r), hconv.add (convex_closedBall 0 r),
      hne.add (Metric.nonempty_closedBall.mpr hr_pos.le)⟩
  · intro K' hK'
    obtain ⟨K, hKF₀, rfl⟩ := Finset.mem_image.mp hK'
    let S₀ : Finset (AffineLine E) :=
      L₀.filter fun ℓ : AffineLine E ↦ (K ∩ (ℓ : Set E)).Nonempty
    let S_sub : Finset L₀ := Finset.univ.filter fun i : L₀ ↦ (K ∩ (i.1 : Set E)).Nonempty
    have hS₀_eq : S₀ = S_sub.image Subtype.val := by
      ext ℓ; simp only [S₀, S_sub, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Subtype.exists]
      exact ⟨fun ⟨hℓ, hne⟩ ↦ ⟨ℓ, hℓ, hne, rfl⟩, fun ⟨_, hℓ, hne, rfl⟩ ↦ ⟨hℓ, hne⟩⟩
    have himg_sub : S_sub.image ℓ' ⊆
        L.filter fun ℓ : AffineLine E ↦
          ((K + Metric.closedBall (0 : E) r) ∩ (ℓ : Set E)).Nonempty := by
      intro ℓ hℓ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hℓ
      have hhit_i : (K ∩ (i.1 : Set E)).Nonempty := (Finset.mem_filter.mp hi).2
      have ⟨y₀, hy₀K, hy₀ℓ⟩ := hhit_i
      have hp_norm : ‖p i‖ ≤ M := (AffineLine.norm_footpoint_le hy₀ℓ).trans (hKM K hKF₀ y₀ hy₀K)
      have hhit_mk : (K ∩ (AffineLine.mkLine (p i) (u i) (hu_ne i) : Set E)).Nonempty := by
        rwa [hmk_eq i]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ℓ' (Finset.mem_univ i),
        hit_inflated_of_perturbed_line (hKM K hKF₀) hp_norm (hu_norm i) (hu_ne i) (hu' i)
          (hdist' i).1 (hdist' i).2 hη_bound hhit_mk⟩
    have hcard_le : S₀.card ≤
        (L.filter fun ℓ : AffineLine E ↦
          ((K + Metric.closedBall (0 : E) r) ∩ (ℓ : Set E)).Nonempty).card := by
      rw [hS₀_eq, Finset.card_image_of_injective _ Subtype.val_injective,
        ← Finset.card_image_of_injective S_sub hinj']
      exact Finset.card_le_card himg_sub
    rw [hL_card]
    exact (hF₀_hit K hKF₀).trans (by exact_mod_cast hcard_le)
  · intro T hTk
    obtain ⟨K, hKF₀, hK_dist⟩ := hδ_margin T hTk
    refine ⟨K + Metric.closedBall (0 : E) r, Finset.mem_image_of_mem _ hKF₀, fun ℓ hℓT ↦ ?_⟩
    exact disjoint_add_closedBall_of_lt_lineDist (hr_lt_δ.trans_le (hK_dist ℓ hℓT))

end InflationAndPerturbation

/-! ### Main counterexample theorems and contrast with weak `ε`-nets for points -/

section MainTheorems

/-- Three-dimensional counterexample to weak `ε`-nets for lines and convex sets: for every
`0 < ε < 1` and `k : ℕ`, there exist a finite family `F` of convex sets and a nonempty finite
family `L` of lines in general position in `ℝ³` such that every `K ∈ F` intersects at least
`ε * L.card` lines of `L`, while every set of `k` lines in `ℝ³` misses at least one `K ∈ F`. -/
theorem no_weak_eps_net_lines_three {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin 3))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      (∀ K ∈ F, Convex ℝ K) ∧
      LinesInGeneralPosition L ∧
      L.Nonempty ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin 3)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty).card : ℝ)) ∧
      (∀ T : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), T.card = k →
        ∃ K ∈ F, ∀ ℓ ∈ T, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨F, L, _, hL_ne, hF_props, hgp, hhit, hmiss⟩ :=
    exists_compact_no_weak_eps_net_lines_le (le_refl 3) hε0 hε1 k
  exact ⟨F, L, fun K hK ↦ (hF_props K hK).2.1, hgp, hL_ne, hhit, fun T hTk ↦ hmiss T hTk.le⟩

/-- Counterexample to weak `ε`-nets for lines and convex sets in `ℝ^d` (`d ≥ 3`, natural `k`): for
every `3 ≤ d`, `0 < ε < 1`, and `k : ℕ`, there exist a finite family `F` of convex sets and a
nonempty finite family `L` of lines in general position in `ℝ^d` such that every `K ∈ F` intersects
at least `ε * L.card` lines of `L`, while every set `T` of `k` lines in `ℝ^d` misses at least one
member `K ∈ F`. -/
theorem no_weak_eps_net_lines_nat {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℕ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin d))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))),
      (∀ K ∈ F, Convex ℝ K) ∧
      LinesInGeneralPosition L ∧
      L.Nonempty ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin d)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty).card : ℝ)) ∧
      (∀ T : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), T.card = k →
        ∃ K ∈ F, ∀ ℓ ∈ T, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨F, L, _, hL_ne, hF_props, hgp, hhit, hmiss⟩ :=
    exists_compact_no_weak_eps_net_lines_le hd hε0 hε1 k
  exact ⟨F, L, fun K hK ↦ (hF_props K hK).2.1, hgp, hL_ne, hhit, fun T hTk ↦ hmiss T hTk.le⟩

/-- Counterexample to weak `ε`-nets for lines and convex sets in `ℝ^d` (`d ≥ 3`, arbitrary integer
`k`): for every `3 ≤ d`, `0 < ε < 1`, and `k : ℤ`, there exist a nonempty finite family `F` of
convex sets and a nonempty finite family `L` of lines in general position in `ℝ^d` such that every
`K ∈ F` intersects at least `ε * L.card` lines of `L`, while every finite set `T` of lines in `ℝ^d`
with `(T.card : ℤ) = k` misses at least one member `K ∈ F`. -/
theorem no_weak_eps_net_lines {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℤ) :
    ∃ (F : Finset (Set (EuclideanSpace ℝ (Fin d))))
      (L : Finset (AffineLine (EuclideanSpace ℝ (Fin d)))),
      F.Nonempty ∧ L.Nonempty ∧
      (∀ K ∈ F, Convex ℝ K) ∧
      LinesInGeneralPosition L ∧
      (∀ K ∈ F, by
        classical
        exact ε * (L.card : ℝ) ≤
          ((L.filter fun ℓ : AffineLine (EuclideanSpace ℝ (Fin d)) ↦
            (K ∩ (ℓ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty).card : ℝ)) ∧
      (∀ T : Finset (AffineLine (EuclideanSpace ℝ (Fin d))), (T.card : ℤ) = k →
        ∃ K ∈ F, ∀ ℓ ∈ T, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨F, L, hF_ne, hL_ne, hF_props, hgp, hhit, hmiss⟩ :=
    exists_compact_no_weak_eps_net_lines_le hd hε0 hε1 k.toNat
  refine ⟨F, L, hF_ne, hL_ne, fun K hK ↦ (hF_props K hK).2.1, hgp, hhit, fun T hTk ↦ ?_⟩
  have hTcard : T.card ≤ k.toNat := by omega
  exact hmiss T hTcard

section PointWeakEpsNet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite set of points `T : Finset E` is a **weak `ε`-net** for a finite set of points
`X : Finset E` if every convex set `K : Set E` containing at least `ε * X.card` points of `X`
intersects `T`. -/
def IsPointWeakEpsNet (X : Finset E) (ε : ℝ) (T : Finset E) : Prop := by
  classical
  exact ∀ K : Set E, Convex ℝ K →
    ε * (X.card : ℝ) ≤ ((X.filter fun x ↦ x ∈ K).card : ℝ) →
    (K ∩ (T : Set E)).Nonempty

/-- Definitional unfolding of `IsPointWeakEpsNet`. -/
theorem isPointWeakEpsNet_def (X : Finset E) (ε : ℝ) (T : Finset E) :
    IsPointWeakEpsNet X ε T = by
      classical
      exact ∀ K : Set E, Convex ℝ K →
        ε * (X.card : ℝ) ≤ ((X.filter fun x ↦ x ∈ K).card : ℝ) →
        (K ∩ (T : Set E)).Nonempty := rfl

/-- Characterization of `IsPointWeakEpsNet`. -/
@[simp, grind =]
theorem isPointWeakEpsNet_iff {X : Finset E} {ε : ℝ} {T : Finset E} :
    IsPointWeakEpsNet X ε T ↔ by
      classical
      exact ∀ K : Set E, Convex ℝ K →
        ε * (X.card : ℝ) ≤ ((X.filter fun x ↦ x ∈ K).card : ℝ) →
        (K ∩ (T : Set E)).Nonempty := Iff.rfl

/-- Enlarging the transversal set `T` preserves `IsPointWeakEpsNet`. -/
theorem IsPointWeakEpsNet.mono_net {X : Finset E} {ε : ℝ} {T₁ T₂ : Finset E}
    (h : IsPointWeakEpsNet X ε T₁) (hsub : T₁ ⊆ T₂) : IsPointWeakEpsNet X ε T₂ :=
  fun K hK hcard ↦ let ⟨x, hxK, hxT₁⟩ := h K hK hcard; ⟨x, hxK, hsub hxT₁⟩

/-- Increasing `ε` preserves `IsPointWeakEpsNet`. -/
theorem IsPointWeakEpsNet.mono_eps {X : Finset E} {ε₁ ε₂ : ℝ} {T : Finset E}
    (h : IsPointWeakEpsNet X ε₁ T) (hε : ε₁ ≤ ε₂) : IsPointWeakEpsNet X ε₂ T :=
  fun K hK hcard ↦ h K hK ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcard)

/-- Any nonempty finite set `X` of points is a weak `ε`-net for itself whenever `0 < ε`. -/
theorem isPointWeakEpsNet_self {X : Finset E} (hX : X.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    IsPointWeakEpsNet X ε X := by
  classical
  intro K _ hcard
  have hpos : 0 < ε * (X.card : ℝ) := mul_pos hε (Nat.cast_pos.mpr hX.card_pos)
  have hfilt_pos : 0 < (X.filter fun x ↦ x ∈ K).card := by
    exact_mod_cast lt_of_lt_of_le hpos hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hfilt_pos
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.2, hx.1⟩

/-- Negative witness: the empty point set `∅` admits no weak `ε`-net `T`, as witnessed by the
empty convex set. -/
theorem not_isPointWeakEpsNet_empty (ε : ℝ) (T : Finset E) :
    ¬ IsPointWeakEpsNet (∅ : Finset E) ε T := by
  classical
  intro h
  obtain ⟨x, hx, -⟩ := h ∅ convex_empty (by simp)
  exact hx

end PointWeakEpsNet

/-- **Weak `ε`-net theorem for finite point sets** (Alon–Bárány–Füredi–Kleitman; Section 1 of
`arXiv:2202.02719v12`), deduced in any finite-dimensional real vector space `E` with
`0 < Module.finrank ℝ E` from `Convex.exists_weak_eps_net_points`. The tacit nonemptiness
hypothesis `X.Nonempty` excludes `X = ∅`, for which `K = ∅` satisfies `ε * |∅| = 0 ≤ 0`. -/
theorem weak_epsilon_net_points {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ X : Finset E, X.Nonempty →
      ∃ T : Finset E, T.card = k ∧ IsPointWeakEpsNet X ε T := by
  classical
  have hne : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have : Infinite E := Infinite.of_injective (fun t : ℝ ↦ t • u) fun t₁ t₂ h ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by dsimp only at h; rw [sub_smul, h, sub_self])).resolve_right
      hu)
  by_cases hε1 : ε ≤ 1
  · obtain ⟨f, hf⟩ := Convex.exists_weak_eps_net_points (Module.finrank ℝ E)
    refine ⟨f ε, fun X hX ↦ ?_⟩
    let w : E → ℝ := fun _ ↦ (X.card : ℝ)⁻¹
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
    have hw0 : ∀ x ∈ X, 0 ≤ w x := fun _ _ ↦ inv_nonneg.mpr hXpos.le
    have hw1 : ∑ x ∈ X, w x = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hXpos.ne']
    obtain ⟨T₀, _, hT₀card, hT₀net⟩ := hf rfl X w hw0 hw1 ⟨hε, hε1⟩
    obtain ⟨T₁, hT₁compl, hT₁card⟩ :=
      (T₀.finite_toSet.infinite_compl).exists_subset_card_eq (f ε - T₀.card)
    have hdisj : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦
      (Set.mem_compl_iff _ _).mp (hT₁compl hx₁) hx₀
    refine ⟨T₀ ∪ T₁, ?_, fun K hK hcard ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hT₁card]
      omega
    · have hwt : ε ≤ ∑ x ∈ X, K.indicator w x := by
        have hite : ∑ x ∈ X, K.indicator w x =
            ∑ x ∈ X, if x ∈ K then (X.card : ℝ)⁻¹ else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by by_cases hxK : x ∈ K <;> simp [w, hxK]
        have hsum_eq : ∑ x ∈ X, K.indicator w x =
            ((X.filter fun x ↦ x ∈ K).card : ℝ) * (X.card : ℝ)⁻¹ := by
          rw [hite, ← Finset.sum_filter]
          simp [nsmul_eq_mul]
        rw [hsum_eq, le_mul_inv_iff₀ hXpos]
        exact hcard
      obtain ⟨t, htK, htT₀⟩ := hT₀net K hK hwt
      exact ⟨t, htK, Finset.mem_coe.mpr (Finset.mem_union_left T₁ (Finset.mem_coe.mp htT₀))⟩
  · refine ⟨0, fun X hX ↦ ⟨∅, rfl, fun K _ hcard ↦ ?_⟩⟩
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
    have hle : ((X.filter fun x ↦ x ∈ K).card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le X _
    have hlt : (X.card : ℝ) < ε * (X.card : ℝ) := by
      calc (X.card : ℝ) = 1 * (X.card : ℝ) := (one_mul _).symm
        _ < ε * (X.card : ℝ) := mul_lt_mul_of_pos_right hεgt hXpos
    linarith

/-- Euclidean specialization of `weak_epsilon_net_points` (`ℝ^d`, `0 < d`), matching the
unnumbered Weak `ε`-net theorem of `arXiv:2202.02719v12` (Section 1). -/
theorem weak_epsilon_net_euclidean {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin d)), X.Nonempty →
      ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = k ∧ IsPointWeakEpsNet X ε T :=
  weak_epsilon_net_points (by rw [finrank_euclideanSpace_fin]; exact hd) hε

/-- Non-existence of constant-size weak `ε`-nets for lines in general position in `ℝ^d` (`d ≥ 3`):
for every `3 ≤ d` and `0 < ε < 1`, there is no bound `k : ℕ` such that every nonempty
general-position finite family `L` of lines in `ℝ^d` admits a weak `ε`-net `T` of lines of
cardinality at most `k`. This contrasts directly with `weak_epsilon_net_euclidean` for
finite sets of points. -/
theorem not_exists_lineWeakEpsNet_of_three_le {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ k : ℕ, ∀ L : Finset (AffineLine (EuclideanSpace ℝ (Fin d))),
      L.Nonempty → LinesInGeneralPosition L →
      ∃ T : Finset (AffineLine (EuclideanSpace ℝ (Fin d))),
        T.card ≤ k ∧ IsLineWeakEpsNet L ε T := by
  rintro ⟨k, hk⟩
  obtain ⟨F, L, _, hL_ne, hF_props, hgp, hhit, hmiss⟩ :=
    exists_compact_no_weak_eps_net_lines_le hd hε0 hε1 k
  obtain ⟨T, hTk, hnet⟩ := hk L hL_ne hgp
  obtain ⟨K, hKF, hdisj⟩ := hmiss T hTk
  obtain ⟨ℓ, hℓT, hinter⟩ := isLineWeakEpsNet_iff.mp hnet K (hF_props K hKF).2.1 (hhit K hKF)
  exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hdisj ℓ hℓT)

end MainTheorems

end Papers.arxiv_2202_02719
