module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2211_07140.RigidTiles

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Main Tiling Reduction Theorem and Periodicity Reduction Corollary

Formalizes Theorem 1.1 (, `\eqref{eq:tiling_reduction1}`) and
Corollary 1.2 of Meyerovitch, Sanadhya, and Solomon,
*A note on reduction of tiling problems* (`arXiv:2211.07140`), together with the finitely
generated abelian group specialization.

## Main declarations

- `Papers.arxiv_2211_07140.cosetRep`, `Papers.arxiv_2211_07140.cosetLiftFinset`: explicit
  fundamental-domain section of a surjective group homomorphism $\pi : M \to+ \Gamma$ and
  finite pullback $\pi^{-1}(S) \cap D$ of a finite subset $S \subset \Gamma$.
- `Papers.arxiv_2211_07140.reducedTile`: explicit lifted tile tuple
  $\tilde F_j := (N(\pi^{-1}(F_j \setminus \{0\}) \cap D) \oplus T_j) \uplus T_{k+j} \subset
  \mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.tiling_reduction`: **Theorem 1.1** (,
  `\eqref{eq:tiling_reduction1}`), proving
  $\mathrm{Tile}_0(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d) =
  N((\pi^{\otimes k})^{-1} \mathrm{Tile}_0(F_1, \dots, F_k; \Gamma))$.
- `exists_isAperiodicTuple_of_surjective`: **Corollary 1.2**, proving that an aperiodic
  $k$-tuple in $\Gamma$ yields
  an aperiodic $k$-tuple in $\mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.exists_isAperiodicTuple_of_fg`: finitely generated abelian group
  version of Corollary 1.2.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  / `\eqref{eq:tiling_reduction1}` (lines 166–181, proof
    lines 340–424): `reducedTile`, `tiling_reduction`.
  -  (lines 186–188, proof lines 435–437):
    `exists_isAperiodicTuple_of_surjective`.
  - Abstract / Section 1 (lines 124, 132): `exists_surjective_from_fin_int_of_fg`,
    `exists_isAperiodicTuple_of_fg`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Fundamental-Domain Coset Representatives and Lifted Tiles -/

section ReducedTileDef

/-- Unique coset representative of $g \in \Gamma$ inside a fundamental domain $D \subseteq M$ for
$\ker(\pi)$, where $\pi : M \to+ \Gamma$ is surjective. -/
noncomputable def cosetRep {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (hsurj : Surjective π) {D : Set M} (hD : IsFundamentalDomain D π.ker)
    (g : Γ) : M :=
  (((isDirectSum_iff.mp hD).2.2 (hsurj g).choose (Set.mem_univ _)).choose)

theorem cosetRep_mem_domain {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (hsurj : Surjective π) {D : Set M} (hD : IsFundamentalDomain D π.ker)
    (g : Γ) : cosetRep π hsurj hD g ∈ D :=
  ((isDirectSum_iff.mp hD).2.2 (hsurj g).choose (Set.mem_univ _)).choose_spec.1

theorem map_cosetRep {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (hsurj : Surjective π) {D : Set M} (hD : IsFundamentalDomain D π.ker)
    (g : Γ) : π (cosetRep π hsurj hD g) = g := by
  have hspec := ((isDirectSum_iff.mp hD).2.2 (hsurj g).choose (Set.mem_univ _)).choose_spec.2
  obtain ⟨l, hl, hdl⟩ := hspec
  have hπl : π l = 0 := AddMonoidHom.mem_ker.mp hl
  have hsum : cosetRep π hsurj hD g + l = (hsurj g).choose := hdl
  calc π (cosetRep π hsurj hD g) = π (cosetRep π hsurj hD g) + π l := by rw [hπl, add_zero]
    _ = π (cosetRep π hsurj hD g + l) := (map_add π _ _).symm
    _ = π (hsurj g).choose := congrArg π hsum
    _ = g := (hsurj g).choose_spec

theorem cosetRep_eq_of_mem_domain {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (hsurj : Surjective π) {D : Set M} (hD : IsFundamentalDomain D π.ker)
    {d : M} (hd : d ∈ D) : cosetRep π hsurj hD (π d) = d := by
  have hker : d - cosetRep π hsurj hD (π d) ∈ π.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_cosetRep, sub_self]
  have hsum : cosetRep π hsurj hD (π d) + (d - cosetRep π hsurj hD (π d)) = d + (0 : M) := by
    abel
  exact ((isDirectSum_iff.mp hD).2.1 _ (cosetRep_mem_domain π hsurj hD (π d)) _ hker
    d hd 0 π.ker.zero_mem hsum).1

/-- Finite set $\pi^{-1}(S) \cap D \subset M$ lifting a finite subset $S \subset \Gamma$ into a
fundamental domain $D$ for $\ker(\pi)$. -/
noncomputable def cosetLiftFinset {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    [DecidableEq M] (π : M →+ Γ) (hsurj : Surjective π)
    {D : Set M} (hD : IsFundamentalDomain D π.ker) (S : Finset Γ) : Finset M :=
  S.image (cosetRep π hsurj hD)

theorem cosetLiftFinset_def {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    [DecidableEq M] (π : M →+ Γ) (hsurj : Surjective π)
    {D : Set M} (hD : IsFundamentalDomain D π.ker) (S : Finset Γ) :
    cosetLiftFinset π hsurj hD S = S.image (cosetRep π hsurj hD) :=
  rfl

@[simp, grind =]
theorem mem_cosetLiftFinset_iff {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    [DecidableEq M] (π : M →+ Γ) (hsurj : Surjective π)
    {D : Set M} (hD : IsFundamentalDomain D π.ker) (S : Finset Γ) (x : M) :
    x ∈ cosetLiftFinset π hsurj hD S ↔ ∃ g ∈ S, cosetRep π hsurj hD g = x := by
  simp [cosetLiftFinset]

theorem coe_cosetLiftFinset {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    [DecidableEq M] (π : M →+ Γ) (hsurj : Surjective π)
    {D : Set M} (hD : IsFundamentalDomain D π.ker) (S : Finset Γ) :
    (cosetLiftFinset π hsurj hD S : Set M) = π ⁻¹' (S : Set Γ) ∩ D := by
  ext x
  simp only [cosetLiftFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [map_cosetRep]
    exact ⟨hg, cosetRep_mem_domain π hsurj hD g⟩
  · rintro ⟨hxS, hxD⟩
    exact ⟨π x, hxS, cosetRep_eq_of_mem_domain π hsurj hD hxD⟩

/-- Lifted tile $\tilde F_j := (N(\pi^{-1}(F_j \setminus \{0\}) \cap D) \oplus T_j) \uplus
T_{k+j} \subset \mathbb{Z}^d$ from `\eqref{eq:tiling_reduction1}`. -/
noncomputable def reducedTile {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (N : ℕ) (T_tuple : Fin (2 * k) → Finset (Fin d → ℤ))
    (F : Fin k → Finset Γ) (j : Fin k) : Finset (Fin d → ℤ) :=
  let _ : DecidableEq Γ := Classical.decEq Γ
  ((cosetLiftFinset π hsurj hD (F j \ {0})).image (fun v ↦ (N : ℤ) • v) +
      T_tuple ⟨j.1, by omega⟩) ∪
    T_tuple ⟨k + j.1, by omega⟩

theorem coe_reducedTile {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (N : ℕ) (T_tuple : Fin (2 * k) → Finset (Fin d → ℤ))
    (F : Fin k → Finset Γ) (j : Fin k) :
    (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ)) =
      (scaleSet N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
        (T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))) ∪
      (T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) := by
  let _ : DecidableEq Γ := Classical.decEq Γ
  have hlift : ((cosetLiftFinset π hsurj hD (F j \ {0})).image (fun v ↦ (N : ℤ) • v) :
      Set (Fin d → ℤ)) = scaleSet N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) := by
    rw [Finset.coe_image, coe_cosetLiftFinset]
    ext x
    simp only [mem_scaleSet_iff, Set.mem_image, Finset.coe_sdiff, Finset.coe_singleton,
      natCast_zsmul]
  dsimp only [reducedTile]
  rw [Finset.coe_union, Finset.coe_add, hlift]

end ReducedTileDef

/-! ### Helper Decomposition Identities for Theorem 1.1 -/

section ReductionHelpers

private lemma unique_domain_ker_mem {M : Type*} [AddCommGroup M]
    {D : Set M} {L : AddSubgroup M} (hD : IsFundamentalDomain D L) :
    ∃! d₀ : M, d₀ ∈ D ∧ d₀ ∈ L := by
  obtain ⟨d₀, hd₀D, l₀, hl₀L, hsum⟩ := (isDirectSum_iff.mp hD).2.2 0 (Set.mem_univ 0)
  have hd₀L : d₀ ∈ L := by
    have : d₀ = -l₀ := eq_neg_of_add_eq_zero_left hsum
    rw [this]; exact L.neg_mem hl₀L
  refine ⟨d₀, ⟨hd₀D, hd₀L⟩, fun d ⟨hdD, hdL⟩ ↦ ?_⟩
  have heq : d + (0 : M) = d₀ + (d - d₀) := by abel
  exact ((isDirectSum_iff.mp hD).2.1 d hdD 0 L.zero_mem d₀ hd₀D (d - d₀)
    (L.sub_mem hdL hd₀L) heq).1

private lemma scaleSet_fundamentalDomain_directSum {d N : ℕ} (hN : 0 < N)
    {D : Set (Fin d → ℤ)} {L : AddSubgroup (Fin d → ℤ)} (hD : IsFundamentalDomain D L) :
    IsDirectSum (scaleSet N D) (scaleSubgroup N L : Set (Fin d → ℤ))
      (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
  have h1 := hD.map_injective (f := nsmulAddMonoidHom N) (nsmul_fin_int_injective hN)
  have hL : (nsmulAddMonoidHom N : (Fin d → ℤ) →+ (Fin d → ℤ)) '' (L : Set (Fin d → ℤ)) =
      (scaleSubgroup N L : Set (Fin d → ℤ)) := rfl
  have htop : (nsmulAddMonoidHom N : (Fin d → ℤ) →+ (Fin d → ℤ)) '' Set.univ =
      (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
  rwa [hL, htop] at h1

private lemma rigid_master_isFundamentalDomain {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (R : RigidTileSystem d s L) :
    IsFundamentalDomain (R.T : Set (Fin d → ℤ))
      (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ))) := by
  have hmem : (fun _ : Fin 1 ↦
      (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))) ∈
      TileZero (fun _ : Fin 1 ↦ (R.T : Set (Fin d → ℤ))) Set.univ := by
    rw [R.tileZero_T_eq]; exact Set.mem_singleton _
  rw [mem_tileZero_iff, mem_tile_iff] at hmem
  have h0 := hmem.1.1 0
  have hunion := hmem.1.2.2
  simp only [Set.iUnion_const] at hunion
  rw [isFundamentalDomain_def]
  rwa [hunion] at h0

private lemma rigid_master_directSum_scaleSubgroup {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (R : RigidTileSystem d s L) :
    IsDirectSum (R.T : Set (Fin d → ℤ)) (scaleSubgroup R.N L : Set (Fin d → ℤ))
      ((R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ))) := by
  have hT_fd := (isDirectSum_iff.mp (rigid_master_isFundamentalDomain R)).2.1
  rw [isDirectSum_add_iff]
  intro t₁ ht₁ l₁ hl₁ t₂ ht₂ l₂ hl₂ heq
  obtain ⟨u₁, _, rfl⟩ := hl₁
  obtain ⟨u₂, _, rfl⟩ := hl₂
  exact hT_fd t₁ ht₁ _ ⟨u₁, trivial, rfl⟩ t₂ ht₂ _ ⟨u₂, trivial, rfl⟩ heq

private lemma rigid_shifted_directSum {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (R : RigidTileSystem d s L) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D L)
    (j : Fin s) :
    IsDirectSum ((R.T_tuple j : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ)))
      (scaleSet R.N D) Set.univ := by
  have hT_fd := rigid_master_isFundamentalDomain R
  rw [isFundamentalDomain_def] at hT_fd
  have hNL_ND := isDirectSum_comm.mp (scaleSet_fundamentalDomain_directSum R.N_pos hD)
  have hXT : IsDirectSum (scaleSubgroup R.N L : Set (Fin d → ℤ)) (R.T : Set (Fin d → ℤ))
      ((R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ))) :=
    isDirectSum_comm.mp (rigid_master_directSum_scaleSubgroup R)
  have hassoc := hXT.assoc_to_mid hNL_ND hT_fd
  have h1 := R.directSum_T_tuple_eq j
  rw [isDirectSum_iff] at h1 hassoc ⊢
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, l₁, hl₁, rfl⟩ y₁ hy₁ _ ⟨t₂, ht₂, l₂, hl₂, rfl⟩ y₂ hy₂ heq
    have hx₁ : t₁ + l₁ ∈ (R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ)) :=
      h1.1 t₁ ht₁ l₁ hl₁
    have hx₂ : t₂ + l₂ ∈ (R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ)) :=
      h1.1 t₂ ht₂ l₂ hl₂
    exact hassoc.2.1 (t₁ + l₁) hx₁ y₁ hy₁ (t₂ + l₂) hx₂ y₂ hy₂ heq
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hassoc.2.2 z hz
    obtain ⟨t, ht, l, hl, rfl⟩ := h1.2.2 x hx
    exact ⟨t + l, ⟨t, ht, l, hl, rfl⟩, y, hy, rfl⟩

private lemma rigid_tuple_isFundamentalDomain {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (R : RigidTileSystem d s L) (j : Fin s) :
    IsFundamentalDomain (R.T_tuple j : Set (Fin d → ℤ))
      (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ))) := by
  obtain ⟨D, hD, _⟩ := L.exists_isComplement_left 0
  have hD' : IsFundamentalDomain D L := (isFundamentalDomain_iff_isComplement D L).mpr hD
  have h1 := R.directSum_T_tuple_eq j
  have h2 := rigid_shifted_directSum R hD' j
  have h3 := isDirectSum_comm.mp (scaleSet_fundamentalDomain_directSum R.N_pos hD')
  have h2' : IsDirectSum ((R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N L : Set (Fin d → ℤ)))
      (scaleSet R.N D) Set.univ := by
    rwa [← h1.add_eq]
  have hassoc := (isDirectSum_comm.mp h1).assoc_of_left ⟨0, R.zero_mem_T_tuple j⟩ h2'
  rw [h3.add_eq] at hassoc
  exact hassoc.2

private lemma scaleSet_add_left_directSum {d N : ℕ} (hN : 0 < N)
    {A B : Set (Fin d → ℤ)} (hB : IsFundamentalDomain B (scaleSubgroup N ⊤)) :
    IsDirectSum (scaleSet N A) B (scaleSet N A + B) := by
  rw [isDirectSum_add_iff]
  rintro _ ⟨a₁, _, rfl⟩ b₁ hb₁ _ ⟨a₂, _, rfl⟩ b₂ hb₂ heq
  have h1 : b₁ + (nsmulAddMonoidHom N a₁) = b₂ + (nsmulAddMonoidHom N a₂) := by
    calc b₁ + nsmulAddMonoidHom N a₁ = nsmulAddMonoidHom N a₁ + b₁ := add_comm _ _
      _ = nsmulAddMonoidHom N a₂ + b₂ := heq
      _ = b₂ + nsmulAddMonoidHom N a₂ := add_comm _ _
  obtain ⟨rfl, ha⟩ := (isDirectSum_iff.mp hB).2.1 b₁ hb₁ (nsmulAddMonoidHom N a₁)
    ⟨a₁, trivial, rfl⟩ b₂ hb₂ (nsmulAddMonoidHom N a₂) ⟨a₂, trivial, rfl⟩ h1
  exact ⟨congrArg (fun u ↦ (nsmulAddMonoidHom N u)) (nsmul_fin_int_injective hN ha), rfl⟩

private lemma reducedTile_parts_disjoint {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker) (F : Fin k → Finset Γ) (j : Fin k) :
    Disjoint
      (scaleSet R.N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
        (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)))
      (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) := by
  obtain ⟨d₀, ⟨hd₀D, hd₀L⟩, _⟩ := unique_domain_ker_mem hD
  have hshift := rigid_shifted_directSum R hD ⟨j.1, by omega⟩
  have hTeq : ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) +
      (scaleSubgroup R.N π.ker : Set (Fin d → ℤ))) =
      ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) +
      (scaleSubgroup R.N π.ker : Set (Fin d → ℤ))) :=
    (R.directSum_T_tuple_eq ⟨j.1, by omega⟩).add_eq.trans
      (R.directSum_T_tuple_eq ⟨k + j.1, by omega⟩).add_eq.symm
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨v, ⟨hvF, hvD⟩, rfl⟩, t₁, ht₁, rfl⟩ ht₂
  have hv_ne : v ≠ d₀ := by
    rintro rfl
    exact hvF.2 (AddMonoidHom.mem_ker.mp hd₀L)
  let t₂ : Fin d → ℤ := R.N • v + t₁
  have ht₂' : t₂ ∈ (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) := ht₂
  have h1 : (t₁ + 0) + nsmulAddMonoidHom R.N v =
      (t₂ + nsmulAddMonoidHom R.N (-d₀)) + nsmulAddMonoidHom R.N d₀ := by
    have hd₀_sum : nsmulAddMonoidHom R.N (-d₀) + nsmulAddMonoidHom R.N d₀ = 0 := by
      rw [← map_add, neg_add_cancel, map_zero]
    calc (t₁ + 0) + nsmulAddMonoidHom R.N v = t₂ := by dsimp [t₂]; abel
      _ = t₂ + (nsmulAddMonoidHom R.N (-d₀) + nsmulAddMonoidHom R.N d₀) := by rw [hd₀_sum, add_zero]
      _ = (t₂ + nsmulAddMonoidHom R.N (-d₀)) + nsmulAddMonoidHom R.N d₀ := by abel
  have ht₁_mem : t₁ + 0 ∈ (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) +
      (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) :=
    ⟨t₁, ht₁, 0, (scaleSubgroup R.N π.ker).zero_mem, rfl⟩
  have ht₂_mem : t₂ + nsmulAddMonoidHom R.N (-d₀) ∈
      (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) +
      (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) := by
    rw [hTeq]
    exact ⟨t₂, ht₂', nsmulAddMonoidHom R.N (-d₀), ⟨-d₀, π.ker.neg_mem hd₀L, rfl⟩, rfl⟩
  obtain ⟨_, hveq⟩ := (isDirectSum_iff.mp hshift).2.1
    (t₁ + 0) ht₁_mem (nsmulAddMonoidHom R.N v) ⟨v, hvD, rfl⟩
    (t₂ + nsmulAddMonoidHom R.N (-d₀)) ht₂_mem (nsmulAddMonoidHom R.N d₀) ⟨d₀, hd₀D, rfl⟩ h1
  exact hv_ne (nsmul_fin_int_injective R.N_pos hveq)

private lemma isSubgroupPeriodic_add_left {M : Type*} [AddCommGroup M]
    {L : AddSubgroup M} {A B : Set M} (hB : IsSubgroupPeriodic L B) :
    IsSubgroupPeriodic L (A + B) := by
  rintro v hv _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b + v, hB.add_mem hb hv, (add_assoc a b v).symm⟩

private lemma isDirectSum_singleton_of_periodic {M : Type*} [AddCommGroup M]
    {L : AddSubgroup M} {B : Set M} (hB : IsSubgroupPeriodic L B) {v : M} (hv : v ∈ L) :
    IsDirectSum ({v} : Set M) B B ∧ ({v} : Set M) + B = B := by
  have hsum : ({v} : Set M) + B = B := by
    ext x
    simp only [Set.singleton_add, Set.mem_image]
    exact ⟨fun ⟨b, hb, hbx⟩ ↦ hbx ▸ (add_comm v b ▸ hB.add_mem hb hv),
      fun hx ↦ ⟨x + (-v), hB.add_mem hx (L.neg_mem hv), by abel⟩⟩
  refine ⟨?_, hsum⟩
  rw [isDirectSum_iff]
  refine ⟨fun _ h1 b hb ↦ ?_, ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp h1, add_comm]; exact hB.add_mem hb hv
  · rintro _ h1 b₁ _ _ h2 b₂ _ heq
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2] at heq ⊢
    exact ⟨rfl, add_left_cancel heq⟩
  · intro x hx
    exact ⟨v, rfl, x + (-v), hB.add_mem hx (L.neg_mem hv), by abel⟩

private lemma isDirectSum_union_left_iff {M : Type*} [AddCommGroup M]
    {A₁ A₂ B : Set M} (hdisj : Disjoint A₁ A₂) :
    IsDirectSum (A₁ ∪ A₂) B ((A₁ ∪ A₂) + B) ↔
      IsDirectSum A₁ B (A₁ + B) ∧ IsDirectSum A₂ B (A₂ + B) ∧
        Disjoint (A₁ + B) (A₂ + B) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, _⟩ := h.split_union_left hdisj
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [Set.union_add]
    exact h1.union_left h2 h3

private lemma reducedTile_add_of_periodic {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker) (F : Fin k → Finset Γ) (h0 : ∀ j, (0 : Γ) ∈ F j)
    {B : Fin k → Set (Fin d → ℤ)} (hB : ∀ j, IsSubgroupPeriodic (scaleSubgroup R.N π.ker) (B j))
    (j : Fin k) :
    (IsDirectSum (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) (B j)
        ((reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + B j) ↔
      IsDirectSum (scaleSet R.N (π ⁻¹' (F j : Set Γ) ∩ D) + (R.T : Set (Fin d → ℤ))) (B j)
        ((scaleSet R.N (π ⁻¹' (F j : Set Γ) ∩ D) + (R.T : Set (Fin d → ℤ))) + B j)) ∧
    ((reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + B j =
      (scaleSet R.N (π ⁻¹' (F j : Set Γ) ∩ D) + (R.T : Set (Fin d → ℤ))) + B j) := by
  let S0 : Set (Fin d → ℤ) := scaleSet R.N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D)
  let S : Set (Fin d → ℤ) := scaleSet R.N (π ⁻¹' (F j : Set Γ) ∩ D)
  let Tj : Set (Fin d → ℤ) := R.T_tuple ⟨j.1, by omega⟩
  let Tkj : Set (Fin d → ℤ) := R.T_tuple ⟨k + j.1, by omega⟩
  let T : Set (Fin d → ℤ) := R.T
  have hS0_Tj : IsDirectSum S0 Tj (S0 + Tj) :=
    scaleSet_add_left_directSum R.N_pos (rigid_tuple_isFundamentalDomain R ⟨j.1, by omega⟩)
  have hS_T : IsDirectSum S T (S + T) :=
    scaleSet_add_left_directSum R.N_pos (rigid_master_isFundamentalDomain R)
  have hT_ss := rigid_master_directSum_scaleSubgroup R
  have hTj_rep := (R.directSum_T_tuple_eq ⟨j.1, by omega⟩).replace_of_periodic hT_ss (hB j)
  have hTkj_rep := (R.directSum_T_tuple_eq ⟨k + j.1, by omega⟩).replace_of_periodic hT_ss (hB j)
  obtain ⟨d₀, ⟨hd₀D, hd₀L⟩, hd₀_uniq⟩ := unique_domain_ker_mem hD
  have hS_union : S = S0 ∪ {nsmulAddMonoidHom R.N d₀} := by
    ext x
    simp only [S, S0, mem_scaleSet_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro ⟨v, ⟨hvF, hvD⟩, rfl⟩
      by_cases hv0 : π v = 0
      · right
        have hvd₀ : v = d₀ := hd₀_uniq v ⟨hvD, AddMonoidHom.mem_ker.mpr hv0⟩
        rw [hvd₀]; rfl
      · left; exact ⟨v, ⟨⟨hvF, hv0⟩, hvD⟩, rfl⟩
    · rintro (⟨v, ⟨⟨hvF, _⟩, hvD⟩, rfl⟩ | rfl)
      · exact ⟨v, ⟨hvF, hvD⟩, rfl⟩
      · refine ⟨d₀, ⟨?_, hd₀D⟩, rfl⟩
        rw [AddMonoidHom.mem_ker.mp hd₀L]
        exact h0 j
  have hS_disj : Disjoint S0 {nsmulAddMonoidHom R.N d₀} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨v, ⟨hvF, _⟩, heq⟩
    have hvd₀ : v = d₀ := nsmul_fin_int_injective R.N_pos heq
    exact hvF.2 (hvd₀ ▸ AddMonoidHom.mem_ker.mp hd₀L)
  have hTB_per : IsSubgroupPeriodic (scaleSubgroup R.N π.ker) (T + B j) :=
    isSubgroupPeriodic_add_left (hB j)
  have hsing := isDirectSum_singleton_of_periodic hTB_per
    (⟨d₀, hd₀L, rfl⟩ : nsmulAddMonoidHom R.N d₀ ∈ scaleSubgroup R.N π.ker)
  have hFtilde_coe : (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) =
      (S0 + Tj) ∪ Tkj := coe_reducedTile π hsurj hD R.N R.T_tuple F j
  have hsum_eq : (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + B j =
      (S + T) + B j := by
    rw [hFtilde_coe, Set.union_add, add_assoc S0 Tj (B j), hTj_rep.2, hTkj_rep.2,
      add_assoc S T (B j), hS_union, Set.union_add, hsing.2]
  refine ⟨?_, hsum_eq⟩
  rw [hFtilde_coe, isDirectSum_union_left_iff (reducedTile_parts_disjoint π hD R F j)]
  have h_lhs : (IsDirectSum (S0 + Tj) (B j) ((S0 + Tj) + B j) ∧
        IsDirectSum Tkj (B j) (Tkj + B j) ∧ Disjoint ((S0 + Tj) + B j) (Tkj + B j)) ↔
      IsDirectSum S0 (T + B j) (S0 + (T + B j)) ∧
        IsDirectSum T (B j) (T + B j) ∧ Disjoint (S0 + (T + B j)) (T + B j) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hTB : IsDirectSum T (B j) (T + B j) := hTkj_rep.1.mp h2
      have hdisj' : Disjoint (S0 + (T + B j)) (T + B j) := by
        rwa [add_assoc S0 Tj (B j), hTj_rep.2, hTkj_rep.2] at h3
      have hS0_TB : IsDirectSum S0 (T + B j) (S0 + (T + B j)) := by
        rcases Set.eq_empty_or_nonempty S0 with hS0_emp | hS0_ne
        · rw [hS0_emp, Set.empty_add]; exact isDirectSum_empty_left _
        · have hassoc := (isDirectSum_comm.mp hS0_Tj).assoc_of_left hS0_ne h1
          rw [add_assoc S0 Tj (B j), hTj_rep.2] at hassoc
          exact hassoc.2
      exact ⟨hS0_TB, hTB, hdisj'⟩
    · rintro ⟨hS0_TB, hTB, hdisj'⟩
      have hTjB : IsDirectSum Tj (B j) (Tj + B j) := hTj_rep.1.mpr hTB
      have hTkjB : IsDirectSum Tkj (B j) (Tkj + B j) := hTkj_rep.1.mpr hTB
      have h1 : IsDirectSum (S0 + Tj) (B j) ((S0 + Tj) + B j) := by
        have hS0_TjB : IsDirectSum S0 (Tj + B j) ((Tj + S0) + B j) := by
          rw [add_comm Tj S0, add_assoc S0 Tj (B j), hTj_rep.2]
          exact hS0_TB
        have hassoc := (isDirectSum_comm.mp hS0_Tj).assoc_to_mid hTjB hS0_TjB
        rwa [add_comm Tj S0] at hassoc
      have h3 : Disjoint ((S0 + Tj) + B j) (Tkj + B j) := by
        rwa [add_assoc S0 Tj (B j), hTj_rep.2, hTkj_rep.2]
      exact ⟨h1, hTkjB, h3⟩
  have h_rhs : IsDirectSum (S + T) (B j) ((S + T) + B j) ↔
      IsDirectSum S0 (T + B j) (S0 + (T + B j)) ∧
        IsDirectSum T (B j) (T + B j) ∧ Disjoint (S0 + (T + B j)) (T + B j) := by
    have hS_ne : S.Nonempty := by
      refine ⟨nsmulAddMonoidHom R.N d₀, d₀, ⟨?_, hd₀D⟩, rfl⟩
      change π d₀ ∈ F j
      rw [AddMonoidHom.mem_ker.mp hd₀L]; exact h0 j
    have hsplit_S : IsDirectSum S (T + B j) (S + (T + B j)) ↔
        IsDirectSum S0 (T + B j) (S0 + (T + B j)) ∧
        IsDirectSum {nsmulAddMonoidHom R.N d₀} (T + B j) ({nsmulAddMonoidHom R.N d₀} + (T + B j)) ∧
        Disjoint (S0 + (T + B j)) ({nsmulAddMonoidHom R.N d₀} + (T + B j)) := by
      conv_lhs => rw [hS_union]
      exact isDirectSum_union_left_iff hS_disj
    constructor
    · intro hSTB
      have hT_S : IsDirectSum T S (S + T) := isDirectSum_comm.mp hS_T
      obtain ⟨hTB, hS_TB⟩ := hT_S.assoc_of_left hS_ne hSTB
      rw [add_assoc S T (B j), hsplit_S] at hS_TB
      obtain ⟨h1, _, h3⟩ := hS_TB
      rw [hsing.2] at h3
      exact ⟨h1, hTB, h3⟩
    · rintro ⟨hS0_TB, hTB, hdisj'⟩
      have hS_TB : IsDirectSum S (T + B j) ((S + T) + B j) := by
        rw [add_assoc S T (B j), hsplit_S]
        refine ⟨hS0_TB, ?_, ?_⟩
        · rw [hsing.2]; exact hsing.1
        · rwa [hsing.2]
      exact (isDirectSum_comm.mp hS_T).assoc_to_mid hTB hS_TB
  exact h_lhs.trans h_rhs.symm

end ReductionHelpers

/-! ### Theorem 1.1: Tiling Reduction -/

section MainTheorem

/-- **Theorem 1.1 (, `\eqref{eq:tiling_reduction1}`)**:
Let $d, k \in \mathbb{N}$, $\pi : \mathbb{Z}^d \to+ \Gamma$ a surjective group homomorphism, and
$D \subseteq \mathbb{Z}^d$ a fundamental domain for $\ker(\pi)$. Then there exist $N \in \mathbb{N}$
($N > 0$) and finite subsets $T_1, \dots, T_{2k} \subset \mathbb{Z}^d$ such that for every
$k$-tuple $(F_1, \dots, F_k)$ of finite subsets of $\Gamma$ with $0 \in F_j$ for all $j$,
$$\mathrm{Tile}_0(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d) =
N \big( (\pi^{\otimes k})^{-1} \mathrm{Tile}_0(F_1, \dots, F_k; \Gamma) \big),$$
where $\tilde F_j := (N(\pi^{-1}(F_j \setminus \{0\}) \cap D) \oplus T_j) \uplus T_{k+j}$. -/
theorem tiling_reduction {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) :
    ∃ (N : ℕ) (T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)),
      0 < N ∧ (∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l) ∧
      ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
        (∀ j : Fin k,
          IsDirectSum (scaleSet N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D))
            (T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))
            (scaleSet N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
              (T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)))) ∧
        (∀ j : Fin k,
          Disjoint
            (scaleSet N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
              (T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)))
            (T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))) ∧
        TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
          (fun A ↦ scaleTuple N (preimageTuple π A)) ''
            TileZero (fun j ↦ (F j : Set Γ)) Set.univ := by
  obtain ⟨R⟩ := exists_rigidTileSystem d (2 * k) π.ker
  refine ⟨R.N, R.T_tuple, R.N_pos, R.zero_mem_T_tuple, fun F h0 ↦
    ⟨fun j ↦ scaleSet_add_left_directSum R.N_pos
      (rigid_tuple_isFundamentalDomain R ⟨j.1, by omega⟩),
     fun j ↦ reducedTile_parts_disjoint π hD R F j, ?_⟩⟩
  let S : Fin k → Set (Fin d → ℤ) := fun j ↦ scaleSet R.N (π ⁻¹' (F j : Set Γ) ∩ D)
  let T : Set (Fin d → ℤ) := R.T
  have hT_fd := rigid_master_isFundamentalDomain R
  have hS_T : ∀ j, IsDirectSum (S j) T (S j + T) :=
    fun j ↦ scaleSet_add_left_directSum R.N_pos hT_fd
  ext A_tilde
  simp only [Set.mem_image]
  constructor
  · intro hA_tilde
    have h0_Ftilde : ∀ j : Fin k, (0 : Fin d → ℤ) ∈
        (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) := by
      intro j
      rw [coe_reducedTile]
      exact Or.inr (R.zero_mem_T_tuple ⟨k + j.1, by omega⟩)
    rw [mem_tileZero_iff_of_zero_mem h0_Ftilde, mem_tile_iff] at hA_tilde
    obtain ⟨⟨hds, hdisj, hunion⟩, h0_mem⟩ := hA_tilde
    let C_tilde : Fin (2 * k) → Set (Fin d → ℤ) := fun l ↦
      if hl : l.1 < k then
        scaleSet R.N (π ⁻¹' ((F ⟨l.1, hl⟩ : Set Γ) \ {0}) ∩ D) + A_tilde ⟨l.1, hl⟩
      else
        A_tilde ⟨l.1 - k, by omega⟩
    have hC_mem : C_tilde ∈ TileZero (fun l ↦ (R.T_tuple l : Set (Fin d → ℤ))) Set.univ := by
      have h0_T : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ (R.T_tuple l : Set (Fin d → ℤ)) :=
        fun l ↦ R.zero_mem_T_tuple l
      rw [mem_tileZero_iff_of_zero_mem h0_T, mem_tile_iff]
      have hCj : ∀ j : Fin k, C_tilde ⟨j.1, by omega⟩ =
          scaleSet R.N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) + A_tilde j := fun j ↦ by
        dsimp [C_tilde]; simp only [j.2, ↓reduceDIte]
      have hCkj : ∀ j : Fin k, C_tilde ⟨k + j.1, by omega⟩ = A_tilde j := fun j ↦ by
        dsimp [C_tilde]
        simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
        congr 1; ext; simp
      have hsplit_j : ∀ j : Fin k,
          IsDirectSum (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) (C_tilde ⟨j.1, by omega⟩)
            ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩) ∧
          IsDirectSum (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))
            (C_tilde ⟨k + j.1, by omega⟩)
            ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨k + j.1, by omega⟩) ∧
          ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩ =
            (scaleSet R.N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
              (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))) + A_tilde j) ∧
          ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨k + j.1, by omega⟩ =
            (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + A_tilde j) ∧
          Disjoint
            ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩)
            ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨k + j.1, by omega⟩) := by
        intro j
        have hdj := hds j
        rw [coe_reducedTile] at hdj
        obtain ⟨h1, h2, h3, _⟩ := hdj.split_union_left (reducedTile_parts_disjoint π hD R F j)
        have hS0_Tj := scaleSet_add_left_directSum R.N_pos
          (A := π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D)
          (rigid_tuple_isFundamentalDomain R ⟨j.1, by omega⟩)
        obtain ⟨_, hTj_S0A⟩ :=
          hS0_Tj.assoc_of_left ⟨0, R.zero_mem_T_tuple ⟨j.1, by omega⟩⟩ h1
        have hadd_eq := hTj_S0A.add_eq
        have hTjC : IsDirectSum (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))
            (C_tilde ⟨j.1, by omega⟩)
            ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩) := by
          rw [hCj j]
          rwa [← hadd_eq] at hTj_S0A
        have hTkjC : IsDirectSum (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))
            (C_tilde ⟨k + j.1, by omega⟩)
            ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) +
              C_tilde ⟨k + j.1, by omega⟩) := by
          rwa [hCkj j]
        have hsumL : (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩ =
            (scaleSet R.N (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D) +
              (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))) + A_tilde j := by
          rw [hCj j, ← hadd_eq]
        have hsumR : (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) +
            C_tilde ⟨k + j.1, by omega⟩ =
            (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + A_tilde j := by
          rw [hCkj j]
        refine ⟨hTjC, hTkjC, hsumL, hsumR, ?_⟩
        rw [hsumL, hsumR]
        exact h3
      have hpiece_eq : ∀ j : Fin k,
          ((reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + A_tilde j) =
            ((R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨j.1, by omega⟩) ∪
            ((R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) + C_tilde ⟨k + j.1, by omega⟩) := by
        intro j
        rw [coe_reducedTile, Set.union_add, (hsplit_j j).2.2.1, (hsplit_j j).2.2.2.1]
      let idxL (j : Fin k) : Fin (2 * k) := ⟨j.1, by omega⟩
      let idxR (j : Fin k) : Fin (2 * k) := ⟨k + j.1, by omega⟩
      have hidx_cases : ∀ l : Fin (2 * k),
          (∃ j : Fin k, l = idxL j) ∨ (∃ j : Fin k, l = idxR j) := fun l ↦ by
        by_cases hl : l.1 < k
        · exact Or.inl ⟨⟨l.1, hl⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨l.1 - k, by omega⟩, Fin.ext (by dsimp [idxR]; omega)⟩
      refine ⟨⟨fun l ↦ ?_, fun l₁ l₂ hl12 ↦ ?_, ?_⟩, ?_⟩
      · rcases hidx_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · dsimp only [idxL]; exact (hsplit_j j).1
        · dsimp only [idxR]; exact (hsplit_j j).2.1
      · rw [Function.onFun]
        rcases hidx_cases l₁ with ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
          rcases hidx_cases l₂ with ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
        · have hj12 : j₁ ≠ j₂ := fun h ↦ hl12 (congrArg idxL h)
          refine (hdisj hj12).mono ?_ ?_
          · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₁ : Set (Fin d → ℤ)) + A_tilde j₁
            rw [hpiece_eq j₁]; exact Set.subset_union_left
          · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₂ : Set (Fin d → ℤ)) + A_tilde j₂
            rw [hpiece_eq j₂]; exact Set.subset_union_left
        · by_cases hj12 : j₁ = j₂
          · subst hj12; dsimp only [idxL, idxR]; exact (hsplit_j j₁).2.2.2.2
          · refine (hdisj hj12).mono ?_ ?_
            · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₁ : Set (Fin d → ℤ)) + A_tilde j₁
              rw [hpiece_eq j₁]; exact Set.subset_union_left
            · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₂ : Set (Fin d → ℤ)) + A_tilde j₂
              rw [hpiece_eq j₂]; exact Set.subset_union_right
        · by_cases hj12 : j₁ = j₂
          · subst hj12; dsimp only [idxL, idxR]; exact (hsplit_j j₁).2.2.2.2.symm
          · refine (hdisj hj12).mono ?_ ?_
            · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₁ : Set (Fin d → ℤ)) + A_tilde j₁
              rw [hpiece_eq j₁]; exact Set.subset_union_right
            · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₂ : Set (Fin d → ℤ)) + A_tilde j₂
              rw [hpiece_eq j₂]; exact Set.subset_union_left
        · have hj12 : j₁ ≠ j₂ := fun h ↦ hl12 (congrArg idxR h)
          refine (hdisj hj12).mono ?_ ?_
          · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₁ : Set (Fin d → ℤ)) + A_tilde j₁
            rw [hpiece_eq j₁]; exact Set.subset_union_right
          · change _ ⊆ (reducedTile π hsurj hD R.N R.T_tuple F j₂ : Set (Fin d → ℤ)) + A_tilde j₂
            rw [hpiece_eq j₂]; exact Set.subset_union_right
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j, (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) +
            A_tilde j := hunion ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        change x ∈ (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + A_tilde j at hxj
        rw [hpiece_eq j] at hxj
        rcases hxj with hxl | hxr
        · exact ⟨idxL j, hxl⟩
        · exact ⟨idxR j, hxr⟩
      · obtain ⟨_, ⟨j, rfl⟩, h0j⟩ := h0_mem
        refine Set.mem_iUnion.mpr ⟨idxR j, ?_⟩
        have hCkj : C_tilde (idxR j) = A_tilde j := by
          dsimp [C_tilde, idxR]
          simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
          congr 1; ext; simp
        rwa [hCkj]
    obtain ⟨_, hC_union, hC_per⟩ := (R.mem_tileZero_T_tuple_iff C_tilde).mp hC_mem
    have hA_sub_N : ∀ j : Fin k,
        A_tilde j ⊆ (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      intro j x hx
      rw [← hC_union]
      have hCkj : C_tilde ⟨k + j.1, by omega⟩ = A_tilde j := by
        dsimp [C_tilde]
        simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
        congr 1; ext; simp
      exact Set.mem_iUnion.mpr ⟨⟨k + j.1, by omega⟩, hCkj ▸ hx⟩
    have hA_per : ∀ j : Fin k, IsSubgroupPeriodic (scaleSubgroup R.N π.ker) (A_tilde j) := by
      intro j
      have hCkj : C_tilde ⟨k + j.1, by omega⟩ = A_tilde j := by
        dsimp [C_tilde]
        simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
        congr 1; ext; simp
      rw [← hCkj]
      exact hC_per ⟨k + j.1, by omega⟩
    let A : Fin k → Set Γ := fun j ↦ π '' ((nsmulAddMonoidHom R.N) ⁻¹' A_tilde j)
    have hA_tilde_eq : scaleTuple R.N (preimageTuple π A) = A_tilde := by
      ext j x
      simp only [scaleTuple_apply, mem_scaleSet_iff, preimageTuple_apply, Set.mem_image,
        Set.mem_preimage, A]
      constructor
      · rintro ⟨u, ⟨w, hw, hwu⟩, rfl⟩
        have hker : u - w ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hwu, sub_self]
        have hNker : nsmulAddMonoidHom R.N (u - w) ∈ scaleSubgroup R.N π.ker := ⟨u - w, hker, rfl⟩
        have hadd := hA_per j _ hNker _ hw
        have heq : nsmulAddMonoidHom R.N w + nsmulAddMonoidHom R.N (u - w) =
            nsmulAddMonoidHom R.N u := by rw [← map_add, add_sub_cancel]
        rwa [heq] at hadd
      · intro hx
        obtain ⟨u, _, rfl⟩ := hA_sub_N j hx
        exact ⟨u, ⟨u, hx, rfl⟩, rfl⟩
    refine ⟨A, ?_, hA_tilde_eq⟩
    have hrep := fun j ↦ reducedTile_add_of_periodic π hsurj hD R F h0 hA_per j
    have hST_ds : ∀ j, IsDirectSum (S j + T) (A_tilde j) ((S j + T) + A_tilde j) := fun j ↦ by
      dsimp only [S, T]
      exact (hrep j).1.mp (hds j)
    have hST_disj : Pairwise (Disjoint on fun j ↦ (S j + T) + A_tilde j) := by
      intro i j hij
      rw [Function.onFun]
      dsimp only [S, T]
      rw [← (hrep i).2, ← (hrep j).2]
      exact hdisj hij
    have hST_union : (⋃ j, (S j + T) + A_tilde j) = Set.univ := by
      have hunion' : (⋃ j, (S j + T) + A_tilde j) =
          ⋃ j, (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) + A_tilde j :=
        Set.iUnion_congr fun j ↦ (hrep j).2.symm
      rw [hunion', hunion]
    have hT_single : (fun _ : Fin 1 ↦ ⋃ j, S j + A_tilde j) ∈
        Tile (fun _ : Fin 1 ↦ T) Set.univ := by
      rw [mem_tile_iff]
      have hassoc_j : ∀ j,
          IsDirectSum (S j) (A_tilde j) (S j + A_tilde j) ∧
          IsDirectSum T (S j + A_tilde j) ((S j + T) + A_tilde j) :=
        fun j ↦ (hS_T j).assoc_of_left ⟨0, R.zero_mem_T⟩ (hST_ds j)
      refine ⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases i
        rw [isDirectSum_add_iff]
        intro t₁ ht₁ x₁ hx₁ t₂ ht₂ x₂ hx₂ heq
        obtain ⟨_, ⟨j₁, rfl⟩, hx₁j⟩ := hx₁
        obtain ⟨_, ⟨j₂, rfl⟩, hx₂j⟩ := hx₂
        change x₁ ∈ S j₁ + A_tilde j₁ at hx₁j
        change x₂ ∈ S j₂ + A_tilde j₂ at hx₂j
        by_cases hj12 : j₁ = j₂
        · subst hj12
          exact (isDirectSum_iff.mp (hassoc_j j₁).2).2.1
            t₁ ht₁ x₁ hx₁j t₂ ht₂ x₂ hx₂j heq
        · exfalso
          have hmem1 : t₁ + x₁ ∈ (S j₁ + T) + A_tilde j₁ := by
            rw [← (hassoc_j j₁).2.add_eq]
            exact Set.add_mem_add ht₁ hx₁j
          have hmem2 : t₁ + x₁ ∈ (S j₂ + T) + A_tilde j₂ := by
            rw [heq, ← (hassoc_j j₂).2.add_eq]
            exact Set.add_mem_add ht₂ hx₂j
          exact Set.disjoint_left.mp (hST_disj hj12) hmem1 hmem2
      · ext x
        simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j, (S j + T) + A_tilde j := hST_union ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        change x ∈ (S j + T) + A_tilde j at hxj
        rw [← (hassoc_j j).2.add_eq] at hxj
        obtain ⟨t, ht, y, hy, rfl⟩ := hxj
        exact ⟨t, ht, y, Set.mem_iUnion.mpr ⟨j, hy⟩, rfl⟩
    obtain ⟨d₀, ⟨hd₀D, hd₀L⟩, _⟩ := unique_domain_ker_mem hD
    have hshift_mem : (fun _ : Fin 1 ↦ (-(nsmulAddMonoidHom R.N d₀)) +ᵥ (⋃ j, S j + A_tilde j)) ∈
        TileZero (fun _ : Fin 1 ↦ T) Set.univ := by
      have h0_T : ∀ _ : Fin 1, (0 : Fin d → ℤ) ∈ T := fun _ ↦ R.zero_mem_T
      rw [mem_tileZero_iff_of_zero_mem h0_T]
      refine ⟨Tile.vadd_univ hT_single (-(nsmulAddMonoidHom R.N d₀)), ?_⟩
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_vadd_set, vadd_eq_add]
      obtain ⟨_, ⟨j₀, rfl⟩, h0j₀⟩ := h0_mem
      have hs₀ : nsmulAddMonoidHom R.N d₀ ∈ S j₀ := by
        refine ⟨d₀, ⟨?_, hd₀D⟩, rfl⟩
        change π d₀ ∈ F j₀
        rw [AddMonoidHom.mem_ker.mp hd₀L]; exact h0 j₀
      have hmem_j₀ : nsmulAddMonoidHom R.N d₀ ∈ S j₀ + A_tilde j₀ :=
        ⟨nsmulAddMonoidHom R.N d₀, hs₀, 0, h0j₀, add_zero _⟩
      exact ⟨nsmulAddMonoidHom R.N d₀, ⟨j₀, hmem_j₀⟩, neg_add_cancel _⟩
    rw [R.tileZero_T_eq, Set.mem_singleton_iff] at hshift_mem
    have hSA_union : (⋃ j, S j + A_tilde j) =
        (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      have h0eq := congrFun hshift_mem 0
      ext x
      constructor
      · intro hx
        have hx' : -(nsmulAddMonoidHom R.N d₀) + x ∈
            (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
          h0eq ▸ ⟨x, hx, rfl⟩
        obtain ⟨u, _, hu⟩ := hx'
        refine ⟨d₀ + u, AddSubgroup.mem_top _, ?_⟩
        rw [map_add, hu]; abel
      · rintro ⟨u, _, rfl⟩
        have hmem : nsmulAddMonoidHom R.N (u - d₀) ∈
            (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
          ⟨u - d₀, AddSubgroup.mem_top _, rfl⟩
        rw [← h0eq] at hmem
        obtain ⟨y, hy, hyx⟩ := hmem
        have hy_eq : y = nsmulAddMonoidHom R.N u := by
          dsimp only at hyx
          rw [vadd_eq_add, map_sub] at hyx
          calc y = nsmulAddMonoidHom R.N d₀ + (-(nsmulAddMonoidHom R.N d₀) + y) := by abel
            _ = nsmulAddMonoidHom R.N d₀ +
                (nsmulAddMonoidHom R.N u - nsmulAddMonoidHom R.N d₀) := by rw [hyx]
            _ = nsmulAddMonoidHom R.N u := by abel
        rwa [← hy_eq]
    have hSA_tile : A_tilde ∈ Tile S (scaleSet R.N Set.univ) := by
      have huniv_eq : scaleSet R.N Set.univ =
          (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
        ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
      rw [huniv_eq, mem_tile_iff]
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, hSA_union⟩
      · exact ((hS_T j).assoc_of_left ⟨0, R.zero_mem_T⟩ (hST_ds j)).1
      · rw [Function.onFun, Set.disjoint_left]
        rintro x ⟨s₁, hs₁, a₁, ha₁, rfl⟩ ⟨s₂, hs₂, a₂, ha₂, heq⟩
        exact Set.disjoint_left.mp (hST_disj hij)
          ⟨s₁ + 0, ⟨s₁, hs₁, 0, R.zero_mem_T, rfl⟩, a₁, ha₁, by abel⟩
          ⟨s₂ + 0, ⟨s₂, hs₂, 0, R.zero_mem_T, rfl⟩, a₂, ha₂, by
            calc s₂ + 0 + a₂ = s₂ + a₂ := by abel
              _ = s₁ + a₁ := heq
              _ = s₁ + 0 + a₁ := by abel⟩
    rw [← hA_tilde_eq, scaleTuple_mem_tile_iff R.N_pos] at hSA_tile
    rw [mem_tile_iff] at hSA_tile
    rw [mem_tileZero_iff, mem_tile_iff]
    have hpre_per : ∀ j, IsSubgroupPeriodic π.ker (preimageTuple π A j) := by
      intro j v hv a ha
      change π (a + v) ∈ A j
      rw [map_add, AddMonoidHom.mem_ker.mp hv, add_zero]
      exact ha
    have hpi_img : ∀ j, π '' (π ⁻¹' (F j : Set Γ) ∩ D) = (F j : Set Γ) := by
      intro j
      ext g
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe]
      exact ⟨fun ⟨v, ⟨hvF, _⟩, hvg⟩ ↦ hvg ▸ hvF,
        fun hg ↦ ⟨cosetRep π hsurj hD g,
          ⟨by rw [map_cosetRep]; exact hg, cosetRep_mem_domain π hsurj hD g⟩,
          map_cosetRep π hsurj hD g⟩⟩
    have hpi_A : ∀ j, π '' preimageTuple π A j = A j :=
      fun j ↦ Set.image_preimage_eq (A j) hsurj
    have hset_eq : ∀ j,
        π '' (π ⁻¹' (F j : Set Γ) ∩ D + preimageTuple π A j) = (F j : Set Γ) + A j := by
      intro j
      have h1 := (hSA_tile.1 j).image_of_surjective_of_periodic π (hpre_per j)
      rw [← h1.add_eq, hpi_img j, hpi_A j]
    obtain ⟨hdisj_Γ, hunion_Γ⟩ :=
      pairwiseDisjoint_image_of_surjective_of_periodic π hSA_tile.2.1 hSA_tile.2.2
        (fun j ↦ isSubgroupPeriodic_add_left (hpre_per j))
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
    · have h1 := (hSA_tile.1 j).image_of_surjective_of_periodic π (hpre_per j)
      rwa [hpi_img j, hpi_A j, hset_eq j] at h1
    · rw [Function.onFun, ← hset_eq i, ← hset_eq j]
      exact hdisj_Γ hij
    · simp_rw [← hset_eq _]
      rw [hunion_Γ, Set.image_univ_of_surjective hsurj]
    · rw [Function.onFun]
      have hdisj_ij : Disjoint ((F i : Set Γ) + A i) ((F j : Set Γ) + A j) := by
        rw [← hset_eq i, ← hset_eq j]
        exact hdisj_Γ hij
      exact hdisj_ij.mono (a := A i) (c := A j)
        (fun a ha ↦ zero_add a ▸ Set.add_mem_add (h0 i) ha)
        (fun a ha ↦ zero_add a ▸ Set.add_mem_add (h0 j) ha)
    · obtain ⟨_, ⟨j₀, rfl⟩, h0j₀⟩ := h0_mem
      obtain ⟨u, _, hu0⟩ := hA_sub_N j₀ h0j₀
      have hu0' : u = 0 := nsmul_fin_int_injective R.N_pos (by simpa using hu0)
      subst hu0'
      refine Set.mem_iUnion.mpr ⟨j₀, 0, ?_, map_zero π⟩
      simpa using h0j₀
  · rintro ⟨A, hA, rfl⟩
    have hA_tilde_per : ∀ j : Fin k,
        IsSubgroupPeriodic (scaleSubgroup R.N π.ker) (scaleTuple R.N (preimageTuple π A) j) := by
      rintro j _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
      refine ⟨u + v, ?_, by simp [smul_add]⟩
      change π (u + v) ∈ A j
      rw [map_add, AddMonoidHom.mem_ker.mp hv, add_zero]
      exact hu
    rw [mem_tileZero_iff, mem_tile_iff] at hA ⊢
    have hpre_tile : preimageTuple π A ∈
        Tile (fun j ↦ π ⁻¹' (F j : Set Γ) ∩ D) Set.univ := by
      rw [mem_tile_iff]
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · have h1 := preimage_directSum_eq π hsurj hD (hA.1.1 j)
        rw [preimageTuple_apply]
        rwa [h1.add_eq]
      · rw [Function.onFun, Set.disjoint_left]
        rintro x ⟨d₁, ⟨hd₁F, _⟩, a₁, ha₁, rfl⟩ ⟨d₂, ⟨hd₂F, _⟩, a₂, ha₂, heq⟩
        have hπ : π d₂ + π a₂ = π d₁ + π a₁ := by
          rw [← map_add π, ← map_add π]
          exact congrArg π heq
        exact Set.disjoint_left.mp (hA.1.2.1 hij)
          ⟨π d₁, hd₁F, π a₁, ha₁, rfl⟩ ⟨π d₂, hd₂F, π a₂, ha₂, hπ⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : π x ∈ ⋃ j, (F j : Set Γ) + A j := hA.1.2.2 ▸ Set.mem_univ (π x)
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        have h1 := preimage_directSum_eq π hsurj hD (hA.1.1 j)
        obtain ⟨d, hd, a, ha, hda⟩ := (isDirectSum_iff.mp h1).2.2 x hxj
        exact ⟨j, d, hd, a, ha, hda⟩
    have hscale_tile : scaleTuple R.N (preimageTuple π A) ∈
        Tile S (scaleSet R.N Set.univ) :=
      (scaleTuple_mem_tile_iff R.N_pos).mpr hpre_tile
    have huniv_eq : scaleSet R.N Set.univ =
        (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
    rw [huniv_eq, mem_tile_iff] at hscale_tile
    have hrep := fun j ↦ reducedTile_add_of_periodic π hsurj hD R F h0 hA_tilde_per j
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
    · rw [(hrep j).1]
      have hT_SA : IsDirectSum T (S j + scaleTuple R.N (preimageTuple π A) j)
          ((S j + T) + scaleTuple R.N (preimageTuple π A) j) := by
        have hsum : T + (S j + scaleTuple R.N (preimageTuple π A) j) =
            (S j + T) + scaleTuple R.N (preimageTuple π A) j := by
          rw [add_comm (S j) T, add_assoc]
        rw [← hsum, isDirectSum_add_iff]
        intro t₁ ht₁ x₁ hx₁ t₂ ht₂ x₂ hx₂ heq
        have hx₁' : x₁ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
          hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, hx₁⟩
        have hx₂' : x₂ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
          hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, hx₂⟩
        exact (isDirectSum_iff.mp hT_fd).2.1 t₁ ht₁ x₁ hx₁' t₂ ht₂ x₂ hx₂' heq
      exact (hS_T j).assoc_to_mid (hscale_tile.1 j) hT_SA
    · rw [Function.onFun, (hrep i).2, (hrep j).2, Set.disjoint_left]
      rintro x ⟨_, ⟨si, hsi, ti, hti, rfl⟩, ai, hai, rfl⟩
        ⟨_, ⟨sj, hsj, tj, htj, rfl⟩, aj, haj, heq⟩
      have heq' : tj + (sj + aj) = ti + (si + ai) := by
        calc tj + (sj + aj) = sj + tj + aj := by abel
          _ = si + ti + ai := heq
          _ = ti + (si + ai) := by abel
      obtain ⟨rfl, hsaeq⟩ := (isDirectSum_iff.mp hT_fd).2.1
        tj htj (sj + aj) (hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨j, sj, hsj, aj, haj, rfl⟩)
        ti hti (si + ai) (hscale_tile.2.2 ▸ Set.mem_iUnion.mpr ⟨i, si, hsi, ai, hai, rfl⟩) heq'
      exact Set.disjoint_left.mp (hscale_tile.2.1 hij)
        ⟨si, hsi, ai, hai, rfl⟩ ⟨sj, hsj, aj, haj, hsaeq⟩
    · simp_rw [(hrep _).2]
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨t, ht, y, hy, rfl⟩ := (isDirectSum_iff.mp hT_fd).2.2 x (Set.mem_univ x)
      rw [← hscale_tile.2.2] at hy
      obtain ⟨_, ⟨j, rfl⟩, s, hs, a, ha, rfl⟩ := hy
      exact ⟨j, s + t, ⟨s, hs, t, ht, rfl⟩, a, ha, (add_assoc s t a).trans (add_left_comm s t a)⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      obtain rfl : u₂ = u₁ := nsmul_fin_int_injective R.N_pos heq
      exact Set.disjoint_left.mp (hA.2.1 hij) hu₁ hu₂
    · obtain ⟨_, ⟨j₀, rfl⟩, h0j₀⟩ := hA.2.2
      refine Set.mem_iUnion.mpr ⟨j₀, 0, ?_, smul_zero R.N⟩
      change π 0 ∈ A j₀
      rw [map_zero]; exact h0j₀

end MainTheorem

/-! ### Periodicity Reduction Corollary -/

section PeriodicityCorollary

/-- Every finitely generated additive abelian group is a quotient of $\mathbb{Z}^d$ for some
$d \in \mathbb{N}$ (Section 1, line 132 of `arXiv:2211.07140`). -/
theorem exists_surjective_from_fin_int_of_fg (Γ : Type*) [AddCommGroup Γ] [AddGroup.FG Γ] :
    ∃ (d : ℕ) (π : (Fin d → ℤ) →+ Γ), Surjective π := by
  classical
  obtain ⟨_, S_mul, _, hS_mul⟩ := Group.fg_iff'.mp (AddGroup.fg_iff_mul_fg.mp ‹AddGroup.FG Γ›)
  let S : Finset Γ := S_mul.image Multiplicative.toAdd
  have hcl : ∀ y ∈ Subgroup.closure (S_mul : Set (Multiplicative Γ)),
      Multiplicative.toAdd y ∈ AddSubgroup.closure (S : Set Γ) := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hx)
    | one => exact AddSubgroup.zero_mem _
    | mul _ _ _ _ ih1 ih2 => exact AddSubgroup.add_mem _ ih1 ih2
    | inv _ _ ih => exact AddSubgroup.neg_mem _ ih
  have hS : AddSubgroup.closure (S : Set Γ) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact hcl (Multiplicative.ofAdd g) (hS_mul ▸ Subgroup.mem_top _)
  let d : ℕ := S.card
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let φ : (Fin d → ℤ) →ₗ[ℤ] Γ :=
    (Finsupp.linearCombination ℤ (fun i : Fin d ↦ (e i).1)).comp
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).symm.toLinearMap
  refine ⟨d, φ.toAddMonoidHom, fun g ↦ ?_⟩
  have hg : g ∈ AddSubgroup.closure (S : Set Γ) := hS ▸ AddSubgroup.mem_top g
  have hrange : (φ.toAddMonoidHom).range = AddSubgroup.closure (S : Set Γ) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change Finsupp.linearCombination ℤ (fun i : Fin d ↦ (e i).1)
        ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).symm v) ∈ AddSubgroup.closure (S : Set Γ)
      rw [Finsupp.linearCombination_apply]
      exact sum_mem fun i _ ↦ AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (e i).2) _
    · rw [AddSubgroup.closure_le]
      rintro x hx
      let i : Fin d := e.symm ⟨x, hx⟩
      refine ⟨(Pi.single i (1 : ℤ) : Fin d → ℤ), ?_⟩
      simp [φ, i, Finsupp.linearEquivFunOnFinite_symm_single, Finsupp.linearCombination_single]
  rw [← hrange] at hg
  exact hg

/-- **Corollary 1.2**: if $\pi : \mathbb{Z}^d \to+ \Gamma$
is a surjective group homomorphism and $\Gamma$ admits an aperiodic $k$-tuple of finite tiles,
then $\mathbb{Z}^d$ also admits an aperiodic $k$-tuple of finite tiles. -/
theorem exists_isAperiodicTuple_of_surjective {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {F : Fin k → Finset Γ} (hF : IsAperiodicTuple F) :
    ∃ F_tilde : Fin k → Finset (Fin d → ℤ), IsAperiodicTuple F_tilde := by
  classical
  obtain ⟨⟨A₀, hA₀⟩, hno_per⟩ := hF
  let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ (F j).Nonempty)
  let m : ℕ := S_ne.card
  let e : Fin m ≃ S_ne := (Fintype.equivFinOfCardEq (Fintype.card_coe S_ne)).symm
  have he_ne : ∀ i : Fin m, (F (e i).1).Nonempty := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  let f₀ : Fin m → Γ := fun i ↦ (he_ne i).choose
  let F_sub : Fin m → Finset Γ := fun i ↦ (F (e i).1).image (fun x ↦ x - f₀ i)
  have hF_sub_0 : ∀ i : Fin m, (0 : Γ) ∈ F_sub i := by
    intro i
    exact Finset.mem_image.mpr ⟨f₀ i, (he_ne i).choose_spec, sub_self (f₀ i)⟩
  have hF_sub_coe : ∀ i : Fin m, (F_sub i : Set Γ) = (-f₀ i) +ᵥ (F (e i).1 : Set Γ) := by
    intro i; ext x
    simp only [F_sub, Finset.mem_coe, Finset.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx]; abel⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx]; abel⟩⟩
  obtain ⟨D, hD, _⟩ := π.ker.exists_isComplement_left 0
  have hD' : IsFundamentalDomain D π.ker :=
    (isDirectSum_univ_iff_isComplement (A := D) (B := (π.ker : Set (Fin d → ℤ)))).mpr hD
  obtain ⟨N, T_tuple, hN_pos, hT0, hred⟩ := tiling_reduction (k := m) π hsurj hD'
  let F_tilde_sub : Fin m → Finset (Fin d → ℤ) :=
    reducedTile π hsurj hD' N T_tuple F_sub
  let F_tilde : Fin k → Finset (Fin d → ℤ) := fun j ↦
    if hj : j ∈ S_ne then F_tilde_sub (e.symm ⟨j, hj⟩) else ∅
  have hF_tilde_sub_0 : ∀ i : Fin m, (0 : Fin d → ℤ) ∈ (F_tilde_sub i : Set (Fin d → ℤ)) := by
    intro i; dsimp [F_tilde_sub]; rw [coe_reducedTile]; exact Or.inr (hT0 ⟨m + i.1, by omega⟩)
  refine ⟨F_tilde, ?_, ?_⟩
  · have hA₀_sub : (fun i : Fin m ↦ f₀ i +ᵥ A₀ (e i).1) ∈
        Tile (fun i : Fin m ↦ (F_sub i : Set Γ)) Set.univ := by
      have hsub_orig : (fun i : Fin m ↦ A₀ (e i).1) ∈
          Tile (fun i : Fin m ↦ (F (e i).1 : Set Γ)) Set.univ := by
        rw [mem_tile_iff] at hA₀ ⊢
        refine ⟨fun i ↦ hA₀.1 (e i).1, fun i₁ i₂ h12 ↦ hA₀.2.1 (by
          intro heq
          exact h12 (e.injective (Subtype.ext heq))), ?_⟩
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j : Fin k, (F j : Set Γ) + A₀ j := hA₀.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, rfl⟩ := hx
        have hjS : j ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨f, hf⟩⟩
        refine ⟨e.symm ⟨j, hjS⟩, ?_⟩
        have hej : (e (e.symm ⟨j, hjS⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
        rw [hej]
        exact ⟨f, hf, a, ha, rfl⟩
      have hv := (vadd_mem_tile_iff (fun i ↦ -f₀ i)).mpr hsub_orig
      simpa [hF_sub_coe] using hv
    have h0_mem : (0 : Γ) ∈ ⋃ i : Fin m, (F_sub i : Set Γ) + (f₀ i +ᵥ A₀ (e i).1) :=
      (mem_tile_iff.mp hA₀_sub).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨i₀, rfl⟩, _, _, a, ha, _⟩ := h0_mem
    have hA₀_zero : (fun i : Fin m ↦ (-a) +ᵥ (f₀ i +ᵥ A₀ (e i).1)) ∈
        TileZero (fun i : Fin m ↦ (F_sub i : Set Γ)) Set.univ := by
      rw [mem_tileZero_iff_of_zero_mem hF_sub_0]
      refine ⟨Tile.vadd_univ hA₀_sub (-a), Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨a, ha, neg_add_cancel a⟩
    have htilde_sub_mem :
        scaleTuple N (preimageTuple π (fun i : Fin m ↦ (-a) +ᵥ (f₀ i +ᵥ A₀ (e i).1))) ∈
          TileZero (fun i : Fin m ↦ (F_tilde_sub i : Set (Fin d → ℤ))) Set.univ := by
      rw [(hred F_sub hF_sub_0).2.2]
      exact Set.mem_image_of_mem _ hA₀_zero
    let A_tilde_sub :=
      scaleTuple N (preimageTuple π (fun i : Fin m ↦ (-a) +ᵥ (f₀ i +ᵥ A₀ (e i).1)))
    have hts := mem_tileZero_iff.mp htilde_sub_mem
    refine ⟨fun j ↦ if hj : j ∈ S_ne then A_tilde_sub (e.symm ⟨j, hj⟩) else ∅, ?_⟩
    rw [mem_tile_iff] at hts ⊢
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩
    · dsimp [F_tilde]
      split_ifs with hj
      · exact hts.1.1 (e.symm ⟨j, hj⟩)
      · rw [isDirectSum_iff]; refine ⟨by simp, by simp, by simp⟩
    · dsimp [F_tilde]
      rw [Function.onFun]
      split_ifs with hj₁ hj₂
      · exact hts.1.2.1 (fun heq ↦ hj12 (congrArg Subtype.val (e.symm.injective heq)))
      · simp
      · simp
      · simp
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i : Fin m, (F_tilde_sub i : Set (Fin d → ℤ)) + A_tilde_sub i :=
        hts.1.2.2 ▸ Set.mem_univ x
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hx
      refine ⟨(e i).1, ?_⟩
      dsimp [F_tilde]
      simp only [(e i).2]
      have hei : e.symm ⟨(e i).1, (e i).2⟩ = i := e.symm_apply_apply i
      rw [hei]; exact hxi
  · rintro A_tilde hA_tilde ⟨Λ, hΛ_idx, hΛ_per⟩
    have hA_tilde_sub : (fun i : Fin m ↦ A_tilde (e i).1) ∈
        Tile (fun i : Fin m ↦ (F_tilde_sub i : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tile_iff] at hA_tilde ⊢
      refine ⟨fun i ↦ ?_, fun i₁ i₂ h12 ↦ ?_, ?_⟩
      · have h1 := hA_tilde.1 (e i).1
        dsimp [F_tilde] at h1
        simp only [(e i).2, e.symm_apply_apply i] at h1
        exact h1
      · rw [Function.onFun]
        have h1 := hA_tilde.2.1 (fun heq ↦ h12 (e.injective (Subtype.ext heq)))
        dsimp [Function.onFun, F_tilde] at h1
        simp only [(e i₁).2, (e i₂).2, e.symm_apply_apply] at h1
        exact h1
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j : Fin k, (F_tilde j : Set (Fin d → ℤ)) + A_tilde j :=
          hA_tilde.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        dsimp [F_tilde] at hxj
        by_cases hj : j ∈ S_ne
        · simp only [hj, ↓reduceDIte] at hxj
          have hei : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
          refine ⟨e.symm ⟨j, hj⟩, ?_⟩
          rw [hei]; exact hxj
        · simp only [hj, ↓reduceDIte] at hxj
          simp at hxj
    have h0_tilde : (0 : Fin d → ℤ) ∈
        ⋃ i : Fin m, (F_tilde_sub i : Set (Fin d → ℤ)) + A_tilde (e i).1 :=
      (mem_tile_iff.mp hA_tilde_sub).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨i₀, rfl⟩, _, _, v₀, hv₀, _⟩ := h0_tilde
    let A_tilde_zero : Fin m → Set (Fin d → ℤ) := fun i ↦ (-v₀) +ᵥ A_tilde (e i).1
    have hA_tilde_zero : A_tilde_zero ∈
        TileZero (fun i : Fin m ↦ (F_tilde_sub i : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tileZero_iff_of_zero_mem hF_tilde_sub_0]
      refine ⟨Tile.vadd_univ hA_tilde_sub (-v₀), Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      simp only [A_tilde_zero, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨v₀, hv₀, neg_add_cancel v₀⟩
    rw [(hred F_sub hF_sub_0).2.2] at hA_tilde_zero
    obtain ⟨A_sub, hA_sub, hA_sub_eq⟩ := hA_tilde_zero
    let Λ' : AddSubgroup Γ := (Λ.comap (nsmulAddMonoidHom N)).map π
    have hΛ_mul : Λ.toSubgroup.FiniteIndex :=
      (AddSubgroup.finiteIndex_toSubgroup_iff Λ).mpr hΛ_idx
    have hcomap_mul : (Λ.comap (nsmulAddMonoidHom N)).toSubgroup.FiniteIndex := by
      have hsub : (Λ.comap (nsmulAddMonoidHom N)).toSubgroup =
          Λ.toSubgroup.comap (nsmulAddMonoidHom N).toMultiplicative := rfl
      rw [hsub]
      let _ := hΛ_mul
      infer_instance
    have hΛ'_idx : Λ'.FiniteIndex := by
      rw [← AddSubgroup.finiteIndex_toSubgroup_iff Λ']
      have hmap :
          ((Λ.comap (nsmulAddMonoidHom N)).toSubgroup.map π.toMultiplicative).FiniteIndex :=
        @Subgroup.FiniteIndex.map_of_surjective _ _ _ _ _ π.toMultiplicative hcomap_mul hsurj
      convert hmap using 1
      ext x; simp [Λ']
    let A : Fin k → Set Γ := fun j ↦
      if hj : j ∈ S_ne then
        (-f₀ (e.symm ⟨j, hj⟩)) +ᵥ A_sub (e.symm ⟨j, hj⟩)
      else ∅
    refine hno_per A ?_ ⟨Λ', hΛ'_idx, fun j γ hγ a ha ↦ ?_⟩
    · have hA_sub_tile := (mem_tileZero_iff.mp hA_sub).1
      rw [mem_tile_iff] at hA_sub_tile ⊢
      refine ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩
      · dsimp [A]
        split_ifs with hj
        · have h1 := hA_sub_tile.1 (e.symm ⟨j, hj⟩)
          have hj_eq : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
          have hset : (F j : Set Γ) + ((-f₀ (e.symm ⟨j, hj⟩)) +ᵥ A_sub (e.symm ⟨j, hj⟩)) =
              (F_sub (e.symm ⟨j, hj⟩) : Set Γ) + A_sub (e.symm ⟨j, hj⟩) := by
            rw [hF_sub_coe, hj_eq]
            ext x
            simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
            constructor
            · rintro ⟨f', hf', _, ⟨a', ha', rfl⟩, rfl⟩
              exact ⟨-f₀ (e.symm ⟨j, hj⟩) + f', ⟨f', hf', rfl⟩, a', ha', by abel⟩
            · rintro ⟨_, ⟨f', hf', rfl⟩, a', ha', rfl⟩
              exact ⟨f', hf', -f₀ (e.symm ⟨j, hj⟩) + a', ⟨a', ha', rfl⟩, by abel⟩
          have hv : IsDirectSum (F j : Set Γ) ((-f₀ (e.symm ⟨j, hj⟩)) +ᵥ A_sub (e.symm ⟨j, hj⟩))
              ((F_sub (e.symm ⟨j, hj⟩) : Set Γ) + A_sub (e.symm ⟨j, hj⟩)) := by
            have h2 : (F j : Set Γ) = f₀ (e.symm ⟨j, hj⟩) +ᵥ
                (F_sub (e.symm ⟨j, hj⟩) : Set Γ) := by
              rw [hF_sub_coe, hj_eq, vadd_vadd, add_neg_cancel, zero_vadd]
            have h3 := (h1.vadd_left (f₀ (e.symm ⟨j, hj⟩))).vadd_right (-f₀ (e.symm ⟨j, hj⟩))
            simpa only [← h2, vadd_vadd, neg_add_cancel, zero_vadd] using h3
          rwa [hset]
        · rw [Finset.not_nonempty_iff_eq_empty.mp
              (fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))]
          rw [isDirectSum_iff]; refine ⟨by simp, by simp, by simp⟩
      · dsimp [A]
        rw [Function.onFun]
        split_ifs with hj₁ hj₂
        · have hj₁_eq : (e (e.symm ⟨j₁, hj₁⟩)).1 = j₁ := congrArg Subtype.val (e.apply_symm_apply _)
          have hj₂_eq : (e (e.symm ⟨j₂, hj₂⟩)).1 = j₂ := congrArg Subtype.val (e.apply_symm_apply _)
          have hset₁ : (F j₁ : Set Γ) + ((-f₀ (e.symm ⟨j₁, hj₁⟩)) +ᵥ A_sub (e.symm ⟨j₁, hj₁⟩)) =
              (F_sub (e.symm ⟨j₁, hj₁⟩) : Set Γ) + A_sub (e.symm ⟨j₁, hj₁⟩) := by
            rw [hF_sub_coe, hj₁_eq]
            ext x; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
            constructor
            · rintro ⟨f', hf', _, ⟨a', ha', rfl⟩, rfl⟩
              refine ⟨-f₀ _ + f', ⟨f', hf', rfl⟩, a', ha', ?_⟩; abel
            · rintro ⟨_, ⟨f', hf', rfl⟩, a', ha', rfl⟩
              refine ⟨f', hf', -f₀ _ + a', ⟨a', ha', rfl⟩, ?_⟩; abel
          have hset₂ : (F j₂ : Set Γ) + ((-f₀ (e.symm ⟨j₂, hj₂⟩)) +ᵥ A_sub (e.symm ⟨j₂, hj₂⟩)) =
              (F_sub (e.symm ⟨j₂, hj₂⟩) : Set Γ) + A_sub (e.symm ⟨j₂, hj₂⟩) := by
            rw [hF_sub_coe, hj₂_eq]
            ext x; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
            constructor
            · rintro ⟨f', hf', _, ⟨a', ha', rfl⟩, rfl⟩
              refine ⟨-f₀ _ + f', ⟨f', hf', rfl⟩, a', ha', ?_⟩; abel
            · rintro ⟨_, ⟨f', hf', rfl⟩, a', ha', rfl⟩
              refine ⟨f', hf', -f₀ _ + a', ⟨a', ha', rfl⟩, ?_⟩; abel
          rw [hset₁, hset₂]
          exact hA_sub_tile.2.1 (fun heq' ↦ hj12 (congrArg Subtype.val (e.symm.injective heq')))
        · simp
        · simp
        · simp
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ i : Fin m, (F_sub i : Set Γ) + A_sub i :=
          hA_sub_tile.2.2 ▸ Set.mem_univ x
        obtain ⟨_, ⟨i, rfl⟩, f', hf', a', ha', hfa'⟩ := hx
        rw [hF_sub_coe] at hf'
        obtain ⟨f₁, hf₁, rfl⟩ := hf'
        refine ⟨(e i).1, ?_⟩
        dsimp [A]
        simp only [(e i).2]
        have hei : e.symm ⟨(e i).1, (e i).2⟩ = i := e.symm_apply_apply i
        rw [hei]
        refine ⟨f₁, hf₁, (-f₀ i) +ᵥ a', ⟨a', ha', rfl⟩, ?_⟩
        simp only [vadd_eq_add] at hfa' ⊢
        calc f₁ + (-f₀ i + a') = -f₀ i + f₁ + a' := by abel
          _ = x := hfa'
    · dsimp [A] at ha ⊢
      split_ifs at ha ⊢ with hj
      · obtain ⟨u, huΛ, rfl⟩ := hγ
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hsurj a'
        refine ⟨π (v + u), ?_, by simp [vadd_eq_add, map_add]; abel⟩
        have h1 := congrFun hA_sub_eq (e.symm ⟨j, hj⟩)
        have hmem0 : N • v ∈ A_tilde_zero (e.symm ⟨j, hj⟩) := by
          rw [← h1]
          exact ⟨v, ha', rfl⟩
        simp only [A_tilde_zero, Set.mem_vadd_set, vadd_eq_add] at hmem0
        obtain ⟨y, hy, hy0⟩ := hmem0
        have hy_eq : y = v₀ + N • v := by
          calc y = v₀ + (-v₀ + y) := by abel
            _ = v₀ + N • v := by rw [hy0]
        have hmem2 : y + nsmulAddMonoidHom N u ∈ A_tilde (e (e.symm ⟨j, hj⟩)).1 :=
          hΛ_per (e (e.symm ⟨j, hj⟩)).1 _ huΛ _ hy
        have hmem0' : N • (v + u) ∈ A_tilde_zero (e.symm ⟨j, hj⟩) := by
          simp only [A_tilde_zero, Set.mem_vadd_set, vadd_eq_add]
          refine ⟨y + nsmulAddMonoidHom N u, hmem2, ?_⟩
          change -v₀ + (y + N • u) = N • (v + u)
          rw [hy_eq, smul_add]; abel
        rw [← h1] at hmem0'
        obtain ⟨w, hw, hweq⟩ := hmem0'
        have hweq' : w = v + u := nsmul_fin_int_injective hN_pos hweq
        rwa [← hweq']
      · simp at ha

/-- Finitely generated abelian group version of Corollary 1.2:
if any finitely generated additive abelian group $\Gamma$ admits an aperiodic $k$-tuple of finite
tiles, then $\mathbb{Z}^d$ admits an aperiodic $k$-tuple of finite tiles for some
$d \in \mathbb{N}$. -/
theorem exists_isAperiodicTuple_of_fg {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ] {k : ℕ}
    {F : Fin k → Finset Γ} (hF : IsAperiodicTuple F) :
    ∃ (d : ℕ) (F_tilde : Fin k → Finset (Fin d → ℤ)), IsAperiodicTuple F_tilde := by
  obtain ⟨d, π, hsurj⟩ := exists_surjective_from_fin_int_of_fg Γ
  obtain ⟨F_tilde, hF_tilde⟩ := exists_isAperiodicTuple_of_surjective π hsurj hF
  exact ⟨d, F_tilde, hF_tilde⟩

/-- Specialization of Corollary 1.2 to $\Gamma = \mathbb{Z}^{d - k} \times \prod_{i=1}^k
\mathbb{Z}/N_i\mathbb{Z}$ ($k \le d$, $N_i \ge 1$), stated in the abstract of
`arXiv:2211.07140`. -/
theorem exists_isAperiodicTuple_prod_zmod {d m k : ℕ} (hmd : m ≤ d)
    (M : Fin m → ℕ) [∀ i : Fin m, NeZero (M i)]
    {F : Fin k → Finset ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)))}
    (hF : IsAperiodicTuple F) :
    ∃ F_tilde : Fin k → Finset (Fin d → ℤ), IsAperiodicTuple F_tilde := by
  let eFin : Fin (d - m) ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let eSplit : (Fin d → ℤ) ≃+ (Fin (d - m) → ℤ) × (Fin m → ℤ) :=
    { toFun v := (fun i ↦ v (eFin (Sum.inl i)), fun i ↦ v (eFin (Sum.inr i)))
      invFun p j := match eFin.symm j with
        | Sum.inl i => p.1 i
        | Sum.inr i => p.2 i
      left_inv v := by
        ext j
        cases h : eFin.symm j with
        | inl i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
        | inr i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
      right_inv p := by
        ext i <;> simp
      map_add' _ _ := rfl }
  let πQuot : ((Fin (d - m) → ℤ) × (Fin m → ℤ)) →+
      (Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)) :=
    AddMonoidHom.prodMap (AddMonoidHom.id _)
      (AddMonoidHom.pi fun i : Fin m ↦ (Int.castAddHom (ZMod (M i))).comp (Pi.evalAddMonoidHom _ i))
  have hsurj : Surjective (πQuot.comp eSplit.toAddMonoidHom) := by
    rintro ⟨x, y⟩
    refine ⟨eSplit.symm ⟨x, fun i ↦ (y i).val⟩, ?_⟩
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      AddEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    ext i
    simp [πQuot]
  exact exists_isAperiodicTuple_of_surjective (πQuot.comp eSplit.toAddMonoidHom) hsurj hF

end PeriodicityCorollary

end Papers.arxiv_2211_07140
