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

public import Papers.arxiv_2211_07140.TilingLogicInternalLift

import Mathlib.Tactic.Abel

/-!
# Model-Level Helper Lemmas for First-Order Tiling Reduction

Provides internal algebraic and direct-sum helper lemmas inside `ZVec d M'` and `Grp d M'` used
by the model-level reduction theorem `tiling_reduction_in_model_of_zero_mem` in Corollary 1.4 of
Meyerovitch, Sanadhya, and Solomon, *A note on reduction
of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.castVec_T_tuple_fundamentalDomain`: internal fundamental-domain
  property of each lifted rigid piece `castVec hM '' R.T_tuple l` for $N \cdot ZVec\,d\,M'$.
- `Papers.arxiv_2211_07140.reducedTile_parts_disjointM`,
  `Papers.arxiv_2211_07140.castVec_reducedTile_eq`,
  `Papers.arxiv_2211_07140.reducedTileM_add_of_periodic`: internal disjoint-union decomposition
  and periodic replacement for lifted tiles $\tilde F_j$ inside `ZVec d M'`.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446) and
    `\eqref{eq:tiling_reduction1}`: algebraic direct-sum decomposition lemmas inside internal
    models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Group Homomorphism Images and Scaling Helpers -/

section ModelHelpers

/-- Pointwise sum commutes with taking images under an additive group homomorphism. -/
lemma addMonoidHom_image_add {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (f : M₁ →+ M₂) (A B : Set M₁) :
    f '' (A + B) = (f '' A) + (f '' B) := by
  ext y
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add f a b⟩

/-- Dilation `scaleSet N` commutes with taking images under an additive group homomorphism. -/
lemma addMonoidHom_image_scaleSet {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (f : M₁ →+ M₂) (N : ℕ) (A : Set M₁) :
    f '' scaleSet N A = scaleSet N (f '' A) := by
  ext y
  simp only [Set.mem_image, mem_scaleSet_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, (map_nsmul f N a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨N • a, ⟨a, ha, rfl⟩, map_nsmul f N a⟩

/-- When $v \mapsto N \cdot v$ is injective on $M$, tiling by `(scaleSet N F_j)` inside
`scaleSet N E` is equivalent to tiling by `F_j` inside `E`. -/
lemma scaleTuple_mem_tile_iff_of_injective {M : Type*} [AddCommGroup M] {k N : ℕ}
    (hN_inj : Injective (fun v : M ↦ N • v))
    {F : Fin k → Set M} {E : Set M} {A : Fin k → Set M} :
    scaleTuple N A ∈ Tile (fun j ↦ scaleSet N (F j)) (scaleSet N E) ↔ A ∈ Tile F E := by
  let f : M →+ M := nsmulAddMonoidHom N
  have hf : Injective f := hN_inj
  have hadd : ∀ j, scaleSet N (F j) + scaleTuple N A j = f '' (F j + A j) := fun j ↦ by
    ext x
    simp only [scaleTuple_apply, scaleSet_def, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add f u v⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, (map_add f u v).symm⟩
  simp only [mem_tile_iff]
  constructor
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · have hj := hds j
      rw [hadd j] at hj
      exact (isDirectSum_image_iff_of_injective hf).mp hj
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have hxi' : f x ∈ scaleSet N (F i) + scaleTuple N A i := by
        rw [hadd i]; exact Set.mem_image_of_mem f hxi
      have hxj' : f x ∈ scaleSet N (F j) + scaleTuple N A j := by
        rw [hadd j]; exact Set.mem_image_of_mem f hxj
      exact Set.disjoint_left.mp (hdisj hij) hxi' hxj'
    · apply Set.image_injective.mpr hf
      rw [Set.image_iUnion]
      refine Eq.trans ?_ hunion
      exact Set.iUnion_congr fun j ↦ (hadd j).symm
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [hadd j]
      exact (hds j).map_injective hf
    · rw [Function.onFun, hadd i, hadd j, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      obtain rfl : y = x := hf heq
      exact Set.disjoint_left.mp (hdisj hij) hx hy
    · simp only [hadd, ← Set.image_iUnion, hunion]
      rfl

/-- Every fundamental domain `D` for a subgroup `L` meets `L` in a unique element. -/
lemma unique_domain_ker_mem' {M : Type*} [AddCommGroup M]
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

/-- The standard master rigid tile `R.T` is a fundamental domain for `N • ⊤` in $\mathbb{Z}^d$. -/
lemma rigid_master_isFundamentalDomain' {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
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

/-- Left translation preserves subgroup periodicity. -/
lemma isSubgroupPeriodic_add_left' {M : Type*} [AddCommGroup M]
    {L : AddSubgroup M} {A B : Set M} (hB : IsSubgroupPeriodic L B) :
    IsSubgroupPeriodic L (A + B) := by
  rintro v hv _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b + v, hB.add_mem hb hv, (add_assoc a b v).symm⟩

/-- Adding a singleton from the period subgroup leaves an $L$-periodic set invariant and direct. -/
lemma isDirectSum_singleton_of_periodic' {M : Type*} [AddCommGroup M]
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

/-- Decomposition of direct sums whose left summand is a disjoint union `A₁ ∪ A₂`. -/
lemma isDirectSum_union_left_iff' {M : Type*} [AddCommGroup M]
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

/-- If $B$ is a fundamental domain for $N \cdot M$ and $N \cdot (-)$ is injective, then
`scaleSet N A ⊕ B` is always a direct sum. -/
lemma scaleSet_add_left_directSum_of_injective {M : Type*} [AddCommGroup M] {N : ℕ}
    (hN_inj : Injective (fun v : M ↦ N • v)) {A B : Set M}
    (hB : IsFundamentalDomain B (scaleSubgroup N ⊤)) :
    IsDirectSum (scaleSet N A) B (scaleSet N A + B) := by
  rw [isDirectSum_add_iff]
  rintro _ ⟨a₁, _, rfl⟩ b₁ hb₁ _ ⟨a₂, _, rfl⟩ b₂ hb₂ heq
  have h1 : b₁ + nsmulAddMonoidHom N a₁ = b₂ + nsmulAddMonoidHom N a₂ := by
    calc b₁ + nsmulAddMonoidHom N a₁ = nsmulAddMonoidHom N a₁ + b₁ := add_comm _ _
      _ = nsmulAddMonoidHom N a₂ + b₂ := heq
      _ = b₂ + nsmulAddMonoidHom N a₂ := add_comm _ _
  obtain ⟨rfl, ha⟩ := (isDirectSum_iff.mp hB).2.1 b₁ hb₁ (nsmulAddMonoidHom N a₁)
    ⟨a₁, trivial, rfl⟩ b₂ hb₂ (nsmulAddMonoidHom N a₂) ⟨a₂, trivial, rfl⟩ h1
  exact ⟨congrArg (fun u ↦ nsmulAddMonoidHom N u) (hN_inj ha), rfl⟩

/-- Inside `ZVec d M'`, every lifted rigid tile piece `castVec hM '' (R.T_tuple l)` is a
fundamental domain for `scaleSubgroup R.N ⊤`. -/
lemma castVec_T_tuple_fundamentalDomain {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) (l : Fin s) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    IsFundamentalDomain (castVec hM '' (R.T_tuple l : Set (Fin d → ℤ)))
      (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M'))) := by
  intro _
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  let Tlj : Set (ZVec d M') := castVec hM '' (R.T_tuple l : Set (Fin d → ℤ))
  let TM : Set (ZVec d M') := castVec hM '' (R.T : Set (Fin d → ℤ))
  let K : Set (ZVec d M') := (scaleSubgroup R.N (piM hM).ker : Set (ZVec d M'))
  let SD : Set (ZVec d M') := scaleSet R.N (memDSet hM)
  have hD_fd := memD_isFundamentalDomain hM
  have hSD_K : IsDirectSum SD K
      (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
    have h1 := hD_fd.map_injective (f := nsmulAddMonoidHom R.N) (nsmul_zvec_injective hM R.N_pos)
    have hK_eq : (nsmulAddMonoidHom R.N : ZVec d M' →+ ZVec d M') ''
        ((piM hM).ker : Set (ZVec d M')) = K := rfl
    have htop_eq : (nsmulAddMonoidHom R.N : ZVec d M' →+ ZVec d M') '' Set.univ =
        (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
      ext x; simp [coe_scaleSubgroup, mem_scaleSet_iff]
    rwa [hK_eq, htop_eq] at h1
  have hTM_fd := castVec_T_fundamentalDomain hM R
  rw [isFundamentalDomain_def] at hTM_fd ⊢
  have hK_TM : IsDirectSum K TM (TM + K) := isDirectSum_comm.mp (castVec_directSum_T_ker hM R)
  have hassoc := hK_TM.assoc_to_mid (isDirectSum_comm.mp hSD_K) hTM_fd
  have hTne : Tlj.Nonempty := ⟨0, 0, R.zero_mem_T_tuple l, map_zero (castVec hM)⟩
  have hK_Tlj : IsDirectSum K Tlj (TM + K) :=
    isDirectSum_comm.mp (castVec_directSum_T_tuple_eq hM R l)
  have hassoc2 := hK_Tlj.assoc_of_left hTne hassoc
  rw [(isDirectSum_comm.mp hSD_K).add_eq] at hassoc2
  exact hassoc2.2

/-- The two pieces `(scaleSet R.N (castVec hM '' (π ⁻¹' (F j \ {0}) ∩ D)) + T_j^M')` and
`T_{k+j}^M'` forming the lifted tile `reducedTile` inside `ZVec d M'` are disjoint. -/
lemma reducedTile_parts_disjointM {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker) (F : Fin k → Finset Γ)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (j : Fin k) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    Disjoint
      (scaleSet R.N (castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D)) +
        castVec hM '' (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ)))
      (castVec hM '' (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))) := by
  intro _
  let _ := hsurj
  have hT_fd := isDirectSum_iff.mp (rigid_master_isFundamentalDomain' R)
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, _, ⟨t₁, ht₁, rfl⟩, rfl⟩ ⟨t₂, ht₂, heq⟩
  have heq_std : R.N • v + t₁ = t₂ := by
    apply castVec_injective hM
    rw [map_add (castVec hM), map_nsmul (castVec hM)]
    exact heq.symm
  have ht₁_mem : t₁ ∈ (R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) := by
    rw [← (R.directSum_T_tuple_eq ⟨j.1, by omega⟩).add_eq]
    exact ⟨t₁, ht₁, 0, (scaleSubgroup R.N π.ker).zero_mem, add_zero t₁⟩
  have ht₂_mem : t₂ ∈ (R.T : Set (Fin d → ℤ)) + (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) := by
    rw [← (R.directSum_T_tuple_eq ⟨k + j.1, by omega⟩).add_eq]
    exact ⟨t₂, ht₂, 0, (scaleSubgroup R.N π.ker).zero_mem, add_zero t₂⟩
  obtain ⟨t₁', ht₁', _, ⟨l₁, hl₁, rfl⟩, htl₁⟩ := ht₁_mem
  obtain ⟨t₂', ht₂', _, ⟨l₂, hl₂, rfl⟩, htl₂⟩ := ht₂_mem
  dsimp only at htl₁ htl₂
  have hsum : t₁' + nsmulAddMonoidHom R.N (l₁ + v) = t₂' + nsmulAddMonoidHom R.N l₂ := by
    calc t₁' + nsmulAddMonoidHom R.N (l₁ + v)
        = (t₁' + nsmulAddMonoidHom R.N l₁) + R.N • v := by
          rw [map_add, add_assoc]; rfl
      _ = t₁ + R.N • v := by rw [htl₁]
      _ = R.N • v + t₁ := add_comm _ _
      _ = t₂ := heq_std
      _ = t₂' + nsmulAddMonoidHom R.N l₂ := htl₂.symm
  obtain ⟨_, hl_eq⟩ := hT_fd.2.1 t₁' ht₁' (nsmulAddMonoidHom R.N (l₁ + v)) ⟨l₁ + v, trivial, rfl⟩
    t₂' ht₂' (nsmulAddMonoidHom R.N l₂) ⟨l₂, trivial, rfl⟩ hsum
  have hv_eq : l₁ + v = l₂ := nsmul_fin_int_injective R.N_pos hl_eq
  have hv_ker : v ∈ π.ker := by
    have hv_sub : v = l₂ - l₁ := eq_sub_of_add_eq' hv_eq
    rw [hv_sub]
    exact π.ker.sub_mem hl₂ hl₁
  exact hv.1.2 (AddMonoidHom.mem_ker.mp hv_ker)

/-- Image of `reducedTile π hsurj hD R.N R.T_tuple F j` inside `ZVec d M'` as a disjoint union of
the shifted `F j \ {0}` piece and the marker piece `T_{k+j}`. -/
lemma castVec_reducedTile_eq {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker) (F : Fin k → Finset Γ)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (j : Fin k) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)) =
      (scaleSet R.N (castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D)) +
        castVec hM '' (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))) ∪
      castVec hM '' (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ)) := by
  intro _
  rw [coe_reducedTile, Set.image_union, addMonoidHom_image_add (castVec hM),
    addMonoidHom_image_scaleSet (castVec hM)]

/-- Replacing the split rigid pieces `T_j` and `T_{k+j}` in `reducedTile` inside `ZVec d M'` by
the master tile `R.T` when summing with an `N ker(π^{M'})`-periodic set `B j`. -/
lemma reducedTileM_add_of_periodic {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (R : RigidTileSystem d (2 * k) π.ker) (F : Fin k → Finset Γ) (h0 : ∀ j, (0 : Γ) ∈ F j)
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {B : Fin k → Set (ZVec d M')}
    (hB : let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
          let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
          ∀ j, IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (B j))
    (j : Fin k) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    (IsDirectSum
        (castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ)))
        (B j)
        ((castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ))) + B j) ↔
      IsDirectSum
        (scaleSet R.N (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) +
          castVec hM '' (R.T : Set (Fin d → ℤ)))
        (B j)
        ((scaleSet R.N (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) +
          castVec hM '' (R.T : Set (Fin d → ℤ))) + B j)) ∧
    (castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ))) + B j =
      (scaleSet R.N (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ))) +
        castVec hM '' (R.T : Set (Fin d → ℤ))) + B j := by
  intro _
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  let S0 : Set (ZVec d M') :=
    scaleSet R.N (castVec hM '' (π ⁻¹' ((F j : Set Γ) \ {0}) ∩ D))
  let S : Set (ZVec d M') :=
    scaleSet R.N (castVec hM '' (cosetLiftFinset π hsurj hD (F j) : Set (Fin d → ℤ)))
  let Tj : Set (ZVec d M') := castVec hM '' (R.T_tuple ⟨j.1, by omega⟩ : Set (Fin d → ℤ))
  let Tkj : Set (ZVec d M') := castVec hM '' (R.T_tuple ⟨k + j.1, by omega⟩ : Set (Fin d → ℤ))
  let TM : Set (ZVec d M') := castVec hM '' (R.T : Set (Fin d → ℤ))
  let FtildeM : Set (ZVec d M') :=
    castVec hM '' (reducedTile π hsurj hD R.N R.T_tuple F j : Set (Fin d → ℤ))
  change (IsDirectSum FtildeM (B j) (FtildeM + B j) ↔
    IsDirectSum (S + TM) (B j) ((S + TM) + B j)) ∧ FtildeM + B j = (S + TM) + B j
  have hN_inj := nsmul_zvec_injective hM R.N_pos
  have hS0_Tj : IsDirectSum S0 Tj (S0 + Tj) :=
    scaleSet_add_left_directSum_of_injective hN_inj
      (castVec_T_tuple_fundamentalDomain hM R ⟨j.1, by omega⟩)
  have hS_TM : IsDirectSum S TM (S + TM) :=
    scaleSet_add_left_directSum_of_injective hN_inj (castVec_T_fundamentalDomain hM R)
  have hT_ss := castVec_directSum_T_ker hM R
  have hTj_rep := (castVec_directSum_T_tuple_eq hM R ⟨j.1, by omega⟩).replace_of_periodic
    hT_ss (hB j)
  have hTkj_rep := (castVec_directSum_T_tuple_eq hM R ⟨k + j.1, by omega⟩).replace_of_periodic
    hT_ss (hB j)
  obtain ⟨d₀, ⟨hd₀D, hd₀L⟩, hd₀_uniq⟩ := unique_domain_ker_mem' hD
  let d₀M : ZVec d M' := castVec hM d₀
  have hd₀M_ker : d₀M ∈ (piM hM).ker := by
    rw [AddMonoidHom.mem_ker, ← (piM hM).map_zero, ← map_zero (castVec hM),
      piM_castVec_eq_iff hM, map_zero]
    exact AddMonoidHom.mem_ker.mp hd₀L
  have hS_union : S = S0 ∪ {nsmulAddMonoidHom R.N d₀M} := by
    ext x
    simp only [S, S0, mem_scaleSet_iff, Set.mem_image, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe, coe_cosetLiftFinset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff]
    constructor
    · rintro ⟨_, ⟨u, ⟨huF, huD⟩, rfl⟩, rfl⟩
      by_cases hu0 : π u = 0
      · right
        have hud₀ : u = d₀ := hd₀_uniq u ⟨huD, AddMonoidHom.mem_ker.mpr hu0⟩
        rw [hud₀]; rfl
      · left; exact ⟨castVec hM u, ⟨u, ⟨⟨huF, hu0⟩, huD⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨u, ⟨⟨huF, _⟩, huD⟩, rfl⟩, rfl⟩ | rfl)
      · exact ⟨castVec hM u, ⟨u, ⟨huF, huD⟩, rfl⟩, rfl⟩
      · refine ⟨d₀M, ⟨d₀, ⟨?_, hd₀D⟩, rfl⟩, rfl⟩
        rw [AddMonoidHom.mem_ker.mp hd₀L]
        exact h0 j
  have hS_disj : Disjoint S0 {nsmulAddMonoidHom R.N d₀M} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    have hu_eq : u = d₀ := castVec_injective hM (hN_inj heq)
    exact hu.1.2 (hu_eq ▸ AddMonoidHom.mem_ker.mp hd₀L)
  have hTB_per : IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (TM + B j) :=
    isSubgroupPeriodic_add_left' (hB j)
  have hsing := isDirectSum_singleton_of_periodic' hTB_per
    (⟨d₀M, hd₀M_ker, rfl⟩ : nsmulAddMonoidHom R.N d₀M ∈ scaleSubgroup R.N (piM hM).ker)
  have hFtilde_coe : FtildeM = (S0 + Tj) ∪ Tkj :=
    castVec_reducedTile_eq π hsurj hD R F hM j
  have hsum_eq : FtildeM + B j = (S + TM) + B j := by
    rw [hFtilde_coe, Set.union_add, add_assoc S0 Tj (B j), hTj_rep.2, hTkj_rep.2,
      add_assoc S TM (B j), hS_union, Set.union_add, hsing.2]
  refine ⟨?_, hsum_eq⟩
  rw [hFtilde_coe, isDirectSum_union_left_iff' (reducedTile_parts_disjointM π hsurj hD R F hM j)]
  have h_lhs : (IsDirectSum (S0 + Tj) (B j) ((S0 + Tj) + B j) ∧
        IsDirectSum Tkj (B j) (Tkj + B j) ∧ Disjoint ((S0 + Tj) + B j) (Tkj + B j)) ↔
      IsDirectSum S0 (TM + B j) (S0 + (TM + B j)) ∧
        IsDirectSum TM (B j) (TM + B j) ∧ Disjoint (S0 + (TM + B j)) (TM + B j) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hTB : IsDirectSum TM (B j) (TM + B j) := hTkj_rep.1.mp h2
      have hdisj' : Disjoint (S0 + (TM + B j)) (TM + B j) := by
        rwa [add_assoc S0 Tj (B j), hTj_rep.2, hTkj_rep.2] at h3
      have hS0_TB : IsDirectSum S0 (TM + B j) (S0 + (TM + B j)) := by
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
  have h_rhs : IsDirectSum (S + TM) (B j) ((S + TM) + B j) ↔
      IsDirectSum S0 (TM + B j) (S0 + (TM + B j)) ∧
        IsDirectSum TM (B j) (TM + B j) ∧ Disjoint (S0 + (TM + B j)) (TM + B j) := by
    have hS_ne : S.Nonempty := by
      refine ⟨nsmulAddMonoidHom R.N d₀M, d₀M, ⟨d₀, ?_, rfl⟩, rfl⟩
      rw [coe_cosetLiftFinset]
      exact ⟨by change π d₀ ∈ F j; rw [AddMonoidHom.mem_ker.mp hd₀L]; exact h0 j, hd₀D⟩
    have hsplit_S : IsDirectSum S (TM + B j) (S + (TM + B j)) ↔
        IsDirectSum S0 (TM + B j) (S0 + (TM + B j)) ∧
        IsDirectSum {nsmulAddMonoidHom R.N d₀M} (TM + B j)
          ({nsmulAddMonoidHom R.N d₀M} + (TM + B j)) ∧
        Disjoint (S0 + (TM + B j)) ({nsmulAddMonoidHom R.N d₀M} + (TM + B j)) := by
      conv_lhs => rw [hS_union]
      exact isDirectSum_union_left_iff' hS_disj
    constructor
    · intro hSTB
      have hT_S : IsDirectSum TM S (S + TM) := isDirectSum_comm.mp hS_TM
      obtain ⟨hTB, hS_TB⟩ := hT_S.assoc_of_left hS_ne hSTB
      rw [add_assoc S TM (B j), hsplit_S] at hS_TB
      obtain ⟨h1, _, h3⟩ := hS_TB
      rw [hsing.2] at h3
      exact ⟨h1, hTB, h3⟩
    · rintro ⟨hS0_TB, hTB, hdisj'⟩
      have hS_TB : IsDirectSum S (TM + B j) ((S + TM) + B j) := by
        rw [add_assoc S TM (B j), hsplit_S]
        refine ⟨hS0_TB, ?_, ?_⟩
        · rw [hsing.2]; exact hsing.1
        · rwa [hsing.2]
      exact (isDirectSum_comm.mp hS_TM).assoc_to_mid hTB hS_TB
  exact h_lhs.trans h_rhs.symm

end ModelHelpers

end Papers.arxiv_2211_07140
