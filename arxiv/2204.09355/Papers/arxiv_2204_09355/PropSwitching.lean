module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09355.Defs
public import Papers.arxiv_2204_09355.WQHSwitching
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Non-Geometric Cospectral Mates via WQH-Switching

Formalization of Section 2 and Proposition `prop:switching` of Ferdinand Ihringer, *"Non-Geometric
Cospectral Mates of Line Graphs with a Linear Representation"* (`arXiv:2204.09355`), proved
under standard Lean axioms.

1. **Universal clique dichotomy**: in any incomplete `(s, t, α)`-geometry, every clique `C` in
   `lineGraph P L` either lies inside a single point-pencil `{l | p ∈ l}` or has size at most
   `(s + 1) * (α - 1) + 1` (`clique_subset_linesThrough_or_card_le`).
2. **Parallel-plane WQH-switching**: given a projective plane `plane` (`finrank = 3`) containing
   `K_set`, a projective line `K_line ≤ plane`, a vector `v ∈ plane.submodule \ K_line.submodule`,
   and a point `P ∈ K_line ∩ K_set`, the parallel affine planes `M₁ = 0 + K_line` and
   `M₂ = v + K_line` induce independent `q`-sets `C₁, C₂` of `P`-parallel lines whose
   WQH-switching `propSwitchGraph K_set K_line v P` is generalized cospectral (and cospectral)
   with `lineGraph V (TStarLine K_set)`.
3. **Non-geometricity and repaired switching proposition**: under `q * (α - 1) < t`,
   `2 ≤ |K_line ∩ K_set|`, and `Q₁, Q₂ ∈ K_set \ K_line` with `⟨Q₁, Q₂⟩ ∩ K_line ∉ K_set`,
   every `(t + 1)`-clique in the switched graph containing `mkLineProj 0 Q₁` and
   `mkLineProj 0 Q₂` must also be a clique in the original line graph, forcing a contradiction at
   the full pencil through `0` (`propSwitching_planar` and its three-dimensional ambient
   specialization `propSwitching_dim_three`).
4. **Concrete witness**: `ovalZMod2` satisfies every hypothesis of `propSwitching_dim_three`,
   producing a concrete `16`-vertex `srg(16, 6, 2, 2)` graph that is not the line graph of any
   incomplete `(s', 3, α')`-geometry.

## Main declarations

- `Papers.«arxiv-2204.09355».clique_subset_linesThrough_or_card_le`,
  `Papers.«arxiv-2204.09355».isNClique_eq_linesThrough_of_lt`.
- `Papers.«arxiv-2204.09355».propSwitchPlane`, `Papers.«arxiv-2204.09355».propSwitchPart`,
  `Papers.«arxiv-2204.09355».propSwitchGraph`,
  `Papers.«arxiv-2204.09355».propSwitchPart_not_adj`.
- `Papers.«arxiv-2204.09355».propSwitchGraph_areGeneralizedCospectral`,
  `Papers.«arxiv-2204.09355».propSwitchGraph_areCospectral`,
  `Papers.«arxiv-2204.09355».propSwitchGraph_non_geometric`.
- `Papers.«arxiv-2204.09355».propSwitching_planar`,
  `Papers.«arxiv-2204.09355».propSwitching_dim_three`.
- `Papers.«arxiv-2204.09355».ovalZMod2_switchLine`,
  `Papers.«arxiv-2204.09355».ovalZMod2_propSwitch_witness`.

## Source correspondence

Corresponds to `main.tex`, Proposition `prop:switching` (lines
139–149) and Section 2 (lines 207–285).

## Formalization notes

- Proposition `prop:switching` (`main.tex` lines 139–149) omits the planarity assumption
  `K_set ⊆ plane` for a projective plane `plane` (`finrank = 3`, automatic when `n = 2`, i.e.
  `finrank V = 3`), which is needed in the exterior-line intersection step of Section 2; the
  repaired statement `propSwitching_planar` makes `plane` explicit and `propSwitching_dim_three`
  recovers the unconditioned statement when `finrank F V = 3`.
- Section 2 (`main.tex` line 217) states that a line `L ∈ C_i` is adjacent to all lines in `C_i`;
  in fact, lines in `C_i` are parallel affine lines with common direction point `P` and are
  pairwise non-adjacent (`propSwitchPart_not_adj`), so `C_1`, `C_2`, and `C_1 ∪ C_2` induce
  `0`-regular edgeless subgraphs rather than cliques (the regularity hypotheses of WQH-switching
  still hold).
- Section 2 (`main.tex` lines 235 and 275) writes `|L ∩ \cK| ≥ 2` as a typographical slip for
  `|K ∩ \cK| ≥ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped LinearAlgebra.Projectivization

universe u u' v w

private lemma natCard_subtype_ne_aux {α : Type*} (P : α → Prop) [Finite {x : α // P x}]
    {a : α} (ha : P a) :
    Nat.card {x : α // P x ∧ x ≠ a} = Nat.card {x : α // P x} - 1 := by
  classical
  cases nonempty_fintype {x : α // P x}
  let e : {x : α // P x ∧ x ≠ a} ≃ {y : {x : α // P x} // y.1 ≠ a} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl fun y : {x : α // P x} ↦ y.1 = a]
  have h1 : Fintype.card {y : {x : α // P x} // y.1 = a} = 1 := by
    convert Fintype.card_subtype_eq (⟨a, ha⟩ : {x : α // P x}) using 2
    simp [Subtype.ext_iff]
  rw [h1, Nat.card_eq_fintype_card]

/-! ### 1. Universal Clique Dichotomy in Incomplete Geometries -/

section CliqueDichotomy

/-- **Universal clique dichotomy**: in any incomplete `(s, t, α)`-geometry `(P, L)`, any clique
`C : Finset L` in `lineGraph P L` either lies inside a single point-pencil `{l : L | p ∈ l}` or
satisfies `C.card ≤ (s + 1) * (α - 1) + 1`. -/
theorem clique_subset_linesThrough_or_card_le {P L : Type*} [Membership P L]
    {s t α : ℕ} [IsIncompleteGeometry P L s t α] {C : Finset L}
    (hC : (lineGraph P L).IsClique (C : Set L)) :
    (∃ p : P, ∀ l ∈ C, p ∈ l) ∨ C.card ≤ (s + 1) * (α - 1) + 1 := by
  classical
  by_cases hpen : ∃ p : P, ∀ l ∈ C, p ∈ l
  · exact Or.inl hpen
  right
  by_cases hCne : C.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨L₀, hL₀⟩ := hCne
  have hpts_pos : 0 < Nat.card {p : P // p ∈ L₀} := by
    rw [← Configuration.pointCount,
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) L₀]
    exact Nat.succ_pos s
  obtain ⟨p_any, hp_any⟩ := (Nat.card_pos_iff.mp hpts_pos).1
  have hL₁_ex : ∃ L₁ ∈ C, L₁ ≠ L₀ := by
    by_contra hnone
    push Not at hnone
    exact hpen ⟨p_any, fun l hl ↦ (hnone l hl).symm ▸ hp_any⟩
  obtain ⟨L₁, hL₁, hL₁ne⟩ := hL₁_ex
  obtain ⟨_, p₀, hp₀L₀, hp₀L₁⟩ := hC hL₀ hL₁ hL₁ne.symm
  have hL₂_ex : ∃ L₂ ∈ C, p₀ ∉ L₂ := by
    by_contra hall
    push Not at hall
    exact hpen ⟨p₀, hall⟩
  obtain ⟨L₂, hL₂, hp₀nL₂⟩ := hL₂_ex
  have hfin_L₀ : Finite {p : P // p ∈ L₀} :=
    Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) L₀
  have hset_L₀ : ({p : P | p ∈ L₀} : Set P).Finite := hfin_L₀
  let pts : Finset P := hset_L₀.toFinset
  have hpts_card : pts.card = s + 1 := by
    rw [← Set.ncard_coe_finset, hset_L₀.coe_toFinset, ← Nat.card_coe_set_eq]
    change Nat.card {p : P // p ∈ L₀} = s + 1
    rw [← Configuration.pointCount,
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) L₀]
  have hf_ex : ∀ L ∈ C.erase L₀, ∃ p : P, p ∈ L₀ ∧ p ∈ L := fun L hL ↦
    (hC hL₀ (Finset.mem_of_mem_erase hL) (Finset.ne_of_mem_erase hL).symm).2
  let f : L → P := fun L ↦ if h : L ∈ C.erase L₀ then Classical.choose (hf_ex L h) else p₀
  have hf_mem_pts : ∀ L ∈ C.erase L₀, f L ∈ pts := fun L hL ↦ by
    dsimp [f]
    split_ifs
    rw [hset_L₀.mem_toFinset]
    exact (Classical.choose_spec (hf_ex L hL)).1
  have hf_mem_L : ∀ {L : L}, L ∈ C.erase L₀ → f L ∈ L := fun {L} hL ↦ by
    dsimp [f]
    split_ifs
    exact (Classical.choose_spec (hf_ex L hL)).2
  have hfib : ∀ p ∈ pts, ((C.erase L₀).filter fun L ↦ f L = p).card ≤ α - 1 := by
    intro p hp
    have hpL₀ : p ∈ L₀ := hset_L₀.mem_toFinset.mp hp
    let Fp := (C.erase L₀).filter fun L ↦ f L = p
    change Fp.card ≤ α - 1
    by_cases hpp₀ : p = p₀
    · subst hpp₀
      have : Finite {l' : L // p ∈ l'} :=
        Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p
      have : Finite {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l'} :=
        Finite.of_injective (fun l' ↦ (⟨l'.1, l'.2.1⟩ : {l' : L // p ∈ l'}))
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
      have : Finite {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l') ∧ l' ≠ L₀} :=
        Finite.of_injective (fun l' ↦ (⟨l'.1, l'.2.1⟩ : {l' : L // p ∈ l' ∧ ∃ q, q ∈ L₂ ∧ q ∈ l'}))
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
      cases nonempty_fintype {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l') ∧ l' ≠ L₀}
      have hL₀S : p ∈ L₀ ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ L₀ := by
        have hne02 : L₀ ≠ L₂ := fun h ↦ hp₀nL₂ (h ▸ hpL₀)
        obtain ⟨_, q, hq0, hq2⟩ := hC hL₀ hL₂ hne02
        exact ⟨hpL₀, q, hq2, hq0⟩
      let g : Fp → {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l') ∧ l' ≠ L₀} := fun L ↦
        have hmem := Finset.mem_filter.mp L.2
        have hLC : L.1 ∈ C := Finset.mem_of_mem_erase hmem.1
        have hLne : L.1 ≠ L₀ := Finset.ne_of_mem_erase hmem.1
        have hpL : p ∈ L.1 := hmem.2 ▸ hf_mem_L hmem.1
        have hLne2 : L.1 ≠ L₂ := fun h ↦ hp₀nL₂ (h ▸ hpL)
        ⟨L.1, ⟨hpL, let ⟨_, q, hqL, hq2⟩ := hC hLC hL₂ hLne2; ⟨q, hq2, hqL⟩⟩, hLne⟩
      have hginj : Function.Injective g := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        exact Subtype.ext (congrArg (fun x ↦ x.1) hab)
      have hle_card : Fp.card ≤
          Nat.card {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l') ∧ l' ≠ L₀} := by
        rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective g hginj
      rw [natCard_subtype_ne_aux (fun l' ↦ p ∈ l' ∧ ∃ q : P, q ∈ L₂ ∧ q ∈ l') hL₀S] at hle_card
      have hleα := IsIncompleteGeometry.card_linesThrough_meeting_le
        (P := P) (L := L) (s := s) (t := t) (α := α) hp₀nL₂
      exact hle_card.trans (Nat.sub_le_sub_right hleα 1)
    · have hpnL₁ : p ∉ L₁ := fun hpL₁ ↦
        hpp₀ (Configuration.PartialLinear.eq_of_ne_line hL₁ne.symm hpL₀ hp₀L₀ hpL₁ hp₀L₁)
      have : Finite {l' : L // p ∈ l'} :=
        Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p
      have : Finite {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l'} :=
        Finite.of_injective (fun l' ↦ (⟨l'.1, l'.2.1⟩ : {l' : L // p ∈ l'}))
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
      have : Finite {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l') ∧ l' ≠ L₀} :=
        Finite.of_injective (fun l' ↦ (⟨l'.1, l'.2.1⟩ : {l' : L // p ∈ l' ∧ ∃ q, q ∈ L₁ ∧ q ∈ l'}))
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
      cases nonempty_fintype {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l') ∧ l' ≠ L₀}
      have hL₀S : p ∈ L₀ ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ L₀ := ⟨hpL₀, p₀, hp₀L₁, hp₀L₀⟩
      let g : Fp → {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l') ∧ l' ≠ L₀} := fun L ↦
        have hmem := Finset.mem_filter.mp L.2
        have hLC : L.1 ∈ C := Finset.mem_of_mem_erase hmem.1
        have hLne : L.1 ≠ L₀ := Finset.ne_of_mem_erase hmem.1
        have hpL : p ∈ L.1 := hmem.2 ▸ hf_mem_L hmem.1
        have hLne1 : L.1 ≠ L₁ := fun h ↦ hpnL₁ (h ▸ hpL)
        ⟨L.1, ⟨hpL, let ⟨_, q, hqL, hq1⟩ := hC hLC hL₁ hLne1; ⟨q, hq1, hqL⟩⟩, hLne⟩
      have hginj : Function.Injective g := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        exact Subtype.ext (congrArg (fun x ↦ x.1) hab)
      have hle_card : Fp.card ≤
          Nat.card {l' : L // (p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l') ∧ l' ≠ L₀} := by
        rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective g hginj
      rw [natCard_subtype_ne_aux (fun l' ↦ p ∈ l' ∧ ∃ q : P, q ∈ L₁ ∧ q ∈ l') hL₀S] at hle_card
      have hleα := IsIncompleteGeometry.card_linesThrough_meeting_le
        (P := P) (L := L) (s := s) (t := t) (α := α) hpnL₁
      exact hle_card.trans (Nat.sub_le_sub_right hleα 1)
  have herase_le : (C.erase L₀).card ≤ (s + 1) * (α - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hf_mem_pts]
    calc ∑ p ∈ pts, ((C.erase L₀).filter fun L ↦ f L = p).card
        ≤ ∑ _p ∈ pts, (α - 1) := Finset.sum_le_sum hfib
      _ = pts.card * (α - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (s + 1) * (α - 1) := by rw [hpts_card]
  have hC_eq : C.card = (C.erase L₀).card + 1 := (Finset.card_erase_add_one hL₀).symm
  omega

/-- Every `(t + 1)`-clique in the line graph of an incomplete `(s, t, α)`-geometry with
`(s + 1) * (α - 1) < t` is precisely the pencil of lines through a single point. -/
theorem isNClique_eq_linesThrough_of_lt {P L : Type*} [Membership P L]
    {s t α : ℕ} [IsIncompleteGeometry P L s t α] {C : Finset L}
    (hC : (lineGraph P L).IsNClique (t + 1) C) (ht : (s + 1) * (α - 1) < t) :
    ∃ p : P, ∀ l : L, l ∈ C ↔ p ∈ l := by
  have hnot : ¬ C.card ≤ (s + 1) * (α - 1) + 1 := by rw [hC.card_eq]; omega
  obtain ⟨p, hpC⟩ :=
    (clique_subset_linesThrough_or_card_le (s := s) (t := t) (α := α) hC.isClique).resolve_right
      hnot
  obtain ⟨S, hS_mem, hS_clique⟩ :=
    exists_isNClique_linesThrough (P := P) (L := L) (r := t + 1) p
  have hsub : C ⊆ S := fun l hl ↦ (hS_mem l).mpr (hpC l hl)
  have hcard : S.card ≤ C.card := by rw [hC.card_eq, hS_clique.card_eq]
  have heq : C = S := Finset.eq_of_subset_of_card_le hsub hcard
  exact ⟨p, fun l ↦ by rw [heq, hS_mem]⟩

end CliqueDichotomy

/-! ### 2. Parallel-Plane WQH-Switching for `T_n^*(K)` -/

section ParallelPlaneSwitching

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma submodule_le_of_mem_subspace {S : Projectivization.Subspace F V}
    {P : ℙ F V} (hP : P ∈ S) : P.submodule ≤ S.submodule := by
  rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem,
    Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero, Projectivization.mk_rep]
  exact hP

private lemma exists_mem_sdiff_of_finrank_lt {S T : Submodule F V}
    (hST : S ≤ T) (hlt : Module.finrank F S < Module.finrank F T) :
    ∃ u : V, u ∈ T ∧ u ∉ S := by
  by_contra hnone
  push Not at hnone
  have hTS : T ≤ S := fun u hu ↦ hnone u hu
  have heq : S = T := le_antisymm hST hTS
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma sup_span_eq_of_finrank {S T : Submodule F V} [Module.Finite F T]
    (hST : S ≤ T) {u : V} (huT : u ∈ T) (huS : u ∉ S)
    (hdim : Module.finrank F S + 1 = Module.finrank F T) :
    ∀ w ∈ T, ∃ y ∈ S, ∃ c : F, w = y + c • u := by
  let S' : Submodule F T := S.comap T.subtype
  have hmap : S'.map T.subtype = S := Submodule.map_comap_subtype T S |>.trans (inf_of_le_right hST)
  have hfinS' : Module.finrank F S' = Module.finrank F S := by
    rw [← Submodule.finrank_map_subtype_eq T S', hmap]
  let u' : T := ⟨u, huT⟩
  have huS' : u' ∉ S' := fun h ↦ huS h
  have hfin_sup : Module.finrank F (↥(S' ⊔ Submodule.span F {u'})) = Module.finrank F T := by
    rw [Submodule.finrank_sup_span_singleton huS', hfinS', hdim]
  have htop : S' ⊔ Submodule.span F {u'} = ⊤ := Submodule.eq_top_of_finrank_eq hfin_sup
  intro w hwT
  have hmem : (⟨w, hwT⟩ : T) ∈ S' ⊔ Submodule.span F {u'} := htop ▸ Submodule.mem_top
  obtain ⟨y', hy', z', hz', hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  refine ⟨y'.1, hy', c, ?_⟩
  simpa [Subtype.ext_iff] using hyz.symm

/-- The affine plane `v + K_line.submodule` parallel to the projective line `K_line` through `v`. -/
def propSwitchPlane (K_line : Projectivization.Subspace F V) (v : V) : AffineSubspace F V :=
  AffineSubspace.mk' v K_line.submodule

/-- Definitional unfolding of `propSwitchPlane`. -/
lemma propSwitchPlane_def (K_line : Projectivization.Subspace F V) (v : V) :
    propSwitchPlane K_line v = AffineSubspace.mk' v K_line.submodule := rfl

/-- Membership characterization for `propSwitchPlane`. -/
@[simp, grind =]
lemma mem_propSwitchPlane {K_line : Projectivization.Subspace F V} {v x : V} :
    x ∈ propSwitchPlane K_line v ↔ x - v ∈ K_line.submodule := by
  simp [propSwitchPlane, AffineSubspace.mem_mk', vsub_eq_sub]

/-- The direction submodule of `propSwitchPlane K_line v` is `K_line.submodule`. -/
@[simp, grind =]
lemma direction_propSwitchPlane (K_line : Projectivization.Subspace F V) (v : V) :
    (propSwitchPlane K_line v).direction = K_line.submodule :=
  AffineSubspace.direction_mk' v K_line.submodule

/-- Parallel-plane switching class: lines of `TStarLine K_set` contained in the affine plane
`propSwitchPlane K_line v` with direction point `P`. -/
def propSwitchPart (K_set : Set (ℙ F V)) (K_line : Projectivization.Subspace F V) (v : V)
    (P : ℙ F V) : Set (TStarLine K_set) :=
  {L | L.toAffineSubspace ≤ propSwitchPlane K_line v ∧ L.directionPoint = P}

/-- Definitional unfolding of `propSwitchPart`. -/
lemma propSwitchPart_def (K_set : Set (ℙ F V)) (K_line : Projectivization.Subspace F V) (v : V)
    (P : ℙ F V) :
    propSwitchPart K_set K_line v P =
      {L | L.toAffineSubspace ≤ propSwitchPlane K_line v ∧ L.directionPoint = P} := rfl

/-- Membership characterization for `propSwitchPart`. -/
@[simp, grind =]
lemma mem_propSwitchPart {K_set : Set (ℙ F V)} {K_line : Projectivization.Subspace F V} {v : V}
    {P : ℙ F V} {L : TStarLine K_set} :
    L ∈ propSwitchPart K_set K_line v P ↔
      L.toAffineSubspace ≤ propSwitchPlane K_line v ∧ L.directionPoint = P := Iff.rfl

/-- The WQH-switched graph `propSwitchGraph K_set K_line v P` obtained from `lineGraph V
(TStarLine K_set)` by switching across the parallel `P`-pencils `propSwitchPart K_set K_line 0 P`
and `propSwitchPart K_set K_line v P`. -/
def propSwitchGraph (K_set : Set (ℙ F V)) (K_line : Projectivization.Subspace F V) (v : V)
    (P : ℙ F V) : SimpleGraph (TStarLine K_set) :=
  wqhSwitch (lineGraph V (TStarLine K_set))
    (propSwitchPart K_set K_line 0 P) (propSwitchPart K_set K_line v P)

/-- Definitional unfolding of `propSwitchGraph`. -/
lemma propSwitchGraph_def (K_set : Set (ℙ F V)) (K_line : Projectivization.Subspace F V) (v : V)
    (P : ℙ F V) :
    propSwitchGraph K_set K_line v P =
      wqhSwitch (lineGraph V (TStarLine K_set))
        (propSwitchPart K_set K_line 0 P) (propSwitchPart K_set K_line v P) := rfl

/-- Classical adjacency decidability for `propSwitchGraph K_set K_line v P`. -/
noncomputable instance (priority := 100) instDecidableRelPropSwitchGraphAdj
    {K_set : Set (ℙ F V)} {K_line : Projectivization.Subspace F V} {v : V} {P : ℙ F V} :
    DecidableRel (propSwitchGraph K_set K_line v P).Adj :=
  Classical.decRel _

/-- The parallel affine planes `propSwitchPlane K_line 0` and `propSwitchPlane K_line v` are
disjoint whenever `v ∉ K_line.submodule`. -/
lemma disjoint_propSwitchPlane {K_line : Projectivization.Subspace F V} {v : V}
    (hv : v ∉ K_line.submodule) :
    Disjoint (propSwitchPlane K_line (0 : V) : Set V) (propSwitchPlane K_line v : Set V) := by
  rw [Set.disjoint_left]
  intro x hx0 hxv
  rw [SetLike.mem_coe, mem_propSwitchPlane, sub_zero] at hx0
  rw [SetLike.mem_coe, mem_propSwitchPlane] at hxv
  have hsub : v = x - (x - v) := by abel
  exact hv (hsub ▸ K_line.submodule.sub_mem hx0 hxv)

/-- The switching parts `propSwitchPart K_set K_line 0 P` and `propSwitchPart K_set K_line v P` are
disjoint whenever `v ∉ K_line.submodule`. -/
lemma propSwitchPart_disjoint (K_set : Set (ℙ F V)) {K_line : Projectivization.Subspace F V}
    {v : V} (hv : v ∉ K_line.submodule) (P : ℙ F V) :
    Disjoint (propSwitchPart K_set K_line 0 P) (propSwitchPart K_set K_line v P) := by
  rw [Set.disjoint_left]
  intro L hL0 hLv
  obtain ⟨p, hp⟩ := L.exists_mem
  exact Set.disjoint_left.mp (disjoint_propSwitchPlane hv) (hL0.1 hp) (hLv.1 hp)

/-- Every parallel switching class `propSwitchPart K_set K_line v P` with `P ∈ K_line ∩ K_set` and
`finrank K_line.submodule = 2` has cardinality `Nat.card F`. -/
theorem propSwitchPart_ncard {K_set : Set (ℙ F V)}
    {K_line : Projectivization.Subspace F V} (hKl_dim : Module.finrank F K_line.submodule = 2)
    (v : V) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set) :
    (propSwitchPart K_set K_line v P).ncard = Nat.card F := by
  have : Module.Finite F K_line.submodule := Module.finite_of_finrank_eq_succ hKl_dim
  have hPKl_sub : P.submodule ≤ K_line.submodule := submodule_le_of_mem_subspace hPKl
  have hdim_lt : Module.finrank F P.submodule < Module.finrank F K_line.submodule := by
    rw [P.finrank_submodule, hKl_dim]; omega
  obtain ⟨u, huKl, huP⟩ := exists_mem_sdiff_of_finrank_lt hPKl_sub hdim_lt
  have hdim_add : Module.finrank F P.submodule + 1 = Module.finrank F K_line.submodule := by
    rw [P.finrank_submodule, hKl_dim]
  let f : F → propSwitchPart K_set K_line v P := fun c ↦
    ⟨TStarLine.mkLineProj (v + c • u) P hPK, by
      rw [mem_propSwitchPart, TStarLine.toAffineSubspace_le_iff,
        TStarLine.directionPoint_mkLineProj, direction_propSwitchPlane]
      refine ⟨⟨⟨v + c • u, TStarLine.self_mem_mkLineProj _ _ _, ?_⟩, hPKl_sub⟩, rfl⟩
      rw [mem_propSwitchPlane, add_sub_cancel_left]
      exact K_line.submodule.smul_mem c huKl⟩
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hmem : v + c₁ • u ∈ (f c₂).1 := by
      rw [← heq]
      exact TStarLine.self_mem_mkLineProj (v + c₁ • u) P hPK
    change v + c₁ • u ∈ TStarLine.mkLineProj (v + c₂ • u) P hPK at hmem
    rw [TStarLine.mem_mkLineProj_iff hPK, add_sub_add_left_eq_sub, ← sub_smul] at hmem
    by_contra hne
    exact huP ((P.submodule.smul_mem_iff (sub_ne_zero.mpr hne)).mp hmem)
  have hsurj : Function.Surjective f := by
    rintro ⟨L, hLle, hLdir⟩
    obtain ⟨p, hpL⟩ := L.exists_mem
    have hpM : p - v ∈ K_line.submodule := mem_propSwitchPlane.mp (hLle hpL)
    obtain ⟨y, hyP, c, hpy⟩ := sup_span_eq_of_finrank hPKl_sub huKl huP hdim_add (p - v) hpM
    refine ⟨c, Subtype.ext ?_⟩
    dsimp only
    have hvcuL : v + c • u ∈ L := by
      rw [← TStarLine.mkLineProj_directionPoint hpL,
        TStarLine.mem_mkLineProj_iff L.directionPoint_mem, hLdir]
      have hsub : v + c • u - p = -y := by
        have hp_eq : p = v + y + c • u := by
          calc p = (p - v) + v := (sub_add_cancel p v).symm
            _ = (y + c • u) + v := by rw [hpy]
            _ = v + y + c • u := by abel
        rw [hp_eq]
        abel
      rw [hsub]
      exact P.submodule.neg_mem hyP
    exact (TStarLine.eq_iff_directionPoint_eq_of_mem
      (TStarLine.self_mem_mkLineProj (v + c • u) P hPK) hvcuL).mpr
      ((TStarLine.directionPoint_mkLineProj (v + c • u) P hPK).trans hLdir.symm)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]

/-- Any subset of parallel lines in `TStarLine K_set` sharing a common direction point `P`
induces an edgeless (`0`-regular) subgraph of `lineGraph V (TStarLine K_set)`. -/
theorem induce_isRegularOfDegree_zero_of_subset_directionPoint (K_set : Set (ℙ F V))
    (P : ℙ F V) (S : Set (TStarLine K_set))
    (hS : S ⊆ {L : TStarLine K_set | L.directionPoint = P})
    [((lineGraph V (TStarLine K_set)).induce S).LocallyFinite] :
    ((lineGraph V (TStarLine K_set)).induce S).IsRegularOfDegree 0 := by
  rw [induce_isRegularOfDegree_iff_ncard]
  intro L hL
  suffices (lineGraph V (TStarLine K_set)).neighborSet L ∩ S = ∅ by simp [this]
  ext L'
  simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, lineGraph_adj,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hne, p, hpL, hpL'⟩ hL'
  exact hne ((TStarLine.eq_iff_directionPoint_eq_of_mem hpL hpL').mpr ((hS hL).trans (hS hL').symm))

/-- Refutation of the clique claim for a parallel switching class: lines in
`propSwitchPart K_set K_line v P` share the common direction point `P`, so they are pairwise
non-adjacent in `lineGraph V (TStarLine K_set)`, and whenever `F` is finite every line in
`propSwitchPart K_set K_line v P` admits a distinct non-adjacent line in the same class. -/
theorem propSwitchPart_not_adj {K_set : Set (ℙ F V)}
    {K_line : Projectivization.Subspace F V} (hKl_dim : Module.finrank F K_line.submodule = 2)
    (v : V) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set) :
    (∀ L₁ ∈ propSwitchPart K_set K_line v P, ∀ L₂ ∈ propSwitchPart K_set K_line v P,
      ¬ (lineGraph V (TStarLine K_set)).Adj L₁ L₂) ∧
    (∀ [Finite F], ∀ L ∈ propSwitchPart K_set K_line v P,
      ∃ L' ∈ propSwitchPart K_set K_line v P,
        L' ≠ L ∧ ¬ (lineGraph V (TStarLine K_set)).Adj L L') := by
  have hnot_adj : ∀ L₁ ∈ propSwitchPart K_set K_line v P,
      ∀ L₂ ∈ propSwitchPart K_set K_line v P,
      ¬ (lineGraph V (TStarLine K_set)).Adj L₁ L₂ := by
    intro L₁ hL₁ L₂ hL₂ hadj
    rw [lineGraph_adj] at hadj
    obtain ⟨hne, p, hp₁, hp₂⟩ := hadj
    exact hne ((TStarLine.eq_iff_directionPoint_eq_of_mem hp₁ hp₂).mpr (hL₁.2.trans hL₂.2.symm))
  refine ⟨hnot_adj, fun [Finite F] L hL ↦ ?_⟩
  have hcard : 1 < (propSwitchPart K_set K_line v P).ncard := by
    rw [propSwitchPart_ncard hKl_dim v hPKl hPK]
    exact Finite.one_lt_card
  obtain ⟨L', hL', hne⟩ := Set.exists_ne_of_one_lt_ncard hcard L
  exact ⟨L', hL', hne, hnot_adj L hL L' hL'⟩

private lemma neighborSet_inter_propSwitchPart_of_le {K_set : Set (ℙ F V)}
    {K_line : Projectivization.Subspace F V} (hKl_dim : Module.finrank F K_line.submodule = 2)
    (v : V) {P : ℙ F V} (hPKl : P ∈ K_line) {L : TStarLine K_set}
    (hLle : L.toAffineSubspace ≤ propSwitchPlane K_line v) (hLne : L.directionPoint ≠ P) :
    (lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line v P =
      propSwitchPart K_set K_line v P := by
  have : Module.Finite F K_line.submodule := Module.finite_of_finrank_eq_succ hKl_dim
  have hLsub : L.directionPoint.submodule ≤ K_line.submodule := by
    rw [TStarLine.submodule_directionPoint]
    simpa [direction_propSwitchPlane] using AffineSubspace.direction_le hLle
  have hPsub : P.submodule ≤ K_line.submodule := submodule_le_of_mem_subspace hPKl
  let A : Submodule F K_line.submodule := L.directionPoint.submodule.comap K_line.submodule.subtype
  let B : Submodule F K_line.submodule := P.submodule.comap K_line.submodule.subtype
  have hmapA : A.map K_line.submodule.subtype = L.directionPoint.submodule :=
    (Submodule.map_comap_subtype K_line.submodule _).trans (inf_of_le_right hLsub)
  have hmapB : B.map K_line.submodule.subtype = P.submodule :=
    (Submodule.map_comap_subtype K_line.submodule _).trans (inf_of_le_right hPsub)
  have hfinA : Module.finrank F A = 1 := by
    rw [← Submodule.finrank_map_subtype_eq K_line.submodule A, hmapA,
      L.directionPoint.finrank_submodule]
  have hfinB : Module.finrank F B = 1 := by
    rw [← Submodule.finrank_map_subtype_eq K_line.submodule B, hmapB, P.finrank_submodule]
  have hABne : A ≠ B := fun h ↦ by
    have hsub : L.directionPoint.submodule = P.submodule := by
      rw [← hmapA, ← hmapB, h]
    exact hLne (Projectivization.submodule_injective hsub)
  have hAB_inf : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxA, hxB⟩
    by_contra hx0
    have hspA : F ∙ x = A := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem x A).mpr hxA)
      (by rw [finrank_span_singleton hx0, hfinA])
    have hspB : F ∙ x = B := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem x B).mpr hxB)
      (by rw [finrank_span_singleton hx0, hfinB])
    exact hABne (hspA.symm.trans hspB)
  have hfin_sup : Module.finrank F (↥(A ⊔ B)) = Module.finrank F K_line.submodule := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB_inf, finrank_bot, add_zero, hfinA, hfinB] at h
    exact h.trans hKl_dim.symm
  have hAB_top : A ⊔ B = ⊤ := Submodule.eq_top_of_finrank_eq hfin_sup
  ext L'
  refine ⟨And.right, fun hL' ↦ ⟨?_, hL'⟩⟩
  rw [SimpleGraph.mem_neighborSet, lineGraph_adj]
  refine ⟨fun heq ↦ hLne (heq ▸ hL'.2), ?_⟩
  obtain ⟨p, hpL⟩ := L.exists_mem
  obtain ⟨p', hp'L'⟩ := L'.exists_mem
  have hdiff : p' - p ∈ K_line.submodule := by
    have hpM := mem_propSwitchPlane.mp (hLle hpL)
    have hp'M := mem_propSwitchPlane.mp (hL'.1 hp'L')
    have heq : p' - p = (p' - v) - (p - v) := by abel
    exact heq ▸ K_line.submodule.sub_mem hp'M hpM
  have hmem : (⟨p' - p, hdiff⟩ : K_line.submodule) ∈ A ⊔ B := hAB_top ▸ Submodule.mem_top
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hmem
  have hqL : p + w₁.1 ∈ L := by
    rw [← TStarLine.mkLineProj_directionPoint hpL, TStarLine.mem_mkLineProj_iff]
    simp only [add_sub_cancel_left]
    exact hw₁
  have hqL' : p + w₁.1 ∈ L' := by
    have hq_eq : p + w₁.1 = p' - w₂.1 := by
      have hs : w₁.1 + w₂.1 = p' - p := by simpa [Subtype.ext_iff] using hsum
      calc p + w₁.1 = p + (p' - p - w₂.1) := by rw [← hs]; abel
        _ = p' - w₂.1 := by abel
    rw [hq_eq, ← TStarLine.mkLineProj_directionPoint hp'L', TStarLine.mem_mkLineProj_iff, hL'.2]
    simp only [sub_sub_cancel_left]
    exact P.submodule.neg_mem hw₂
  exact ⟨p + w₁.1, hqL, hqL'⟩

private lemma neighborSet_inter_propSwitchPart_empty_of_disjoint {K_set : Set (ℙ F V)}
    {K_line : Projectivization.Subspace F V} {v₁ v₂ : V} (hv : v₂ - v₁ ∉ K_line.submodule)
    {P : ℙ F V} {L : TStarLine K_set} (hLle : L.toAffineSubspace ≤ propSwitchPlane K_line v₁) :
    (lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line v₂ P = ∅ := by
  ext L'
  simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, lineGraph_adj, mem_propSwitchPart,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨_, q, hqL, hqL'⟩ hL'le _
  have hq₁ := mem_propSwitchPlane.mp (hLle hqL)
  have hq₂ := mem_propSwitchPlane.mp (hL'le hqL')
  have hsub : v₂ - v₁ = (q - v₁) - (q - v₂) := by abel
  exact hv (hsub ▸ K_line.submodule.sub_mem hq₁ hq₂)

private lemma exists_unique_inter_propSwitchPlane {K_set : Set (ℙ F V)}
    {plane K_line : Projectivization.Subspace F V} (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule) {L : TStarLine K_set}
    (hLnKl : L.directionPoint ∉ K_line) :
    let p := L.exists_mem.choose
    (p ∈ plane.submodule → ∃! q : V, q ∈ L ∧ q ∈ propSwitchPlane K_line v) ∧
    (p ∉ plane.submodule → ∀ q : V, ¬ (q ∈ L ∧ q ∈ propSwitchPlane K_line v)) := by
  have : Module.Finite F plane.submodule := Module.finite_of_finrank_eq_succ hplane
  have hKl_sub : K_line.submodule ≤ plane.submodule :=
    Projectivization.Subspace.submodule.monotone hKlplane
  have hLplane_sub : L.directionPoint.submodule ≤ plane.submodule :=
    submodule_le_of_mem_subspace (hKplane L.directionPoint_mem)
  let d := L.directionPoint.rep
  have hd0 : d ≠ 0 := L.directionPoint.rep_ne_zero
  have hdplane : d ∈ plane.submodule := by
    apply hLplane_sub
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton d)
  have hdnKl : d ∉ K_line.submodule := fun hdKl ↦
    hLnKl (by
      rw [← Projectivization.mk_rep L.directionPoint,
        ← Projectivization.Subspace.mem_submodule_iff _ hd0]
      exact hdKl)
  have hdim_add : Module.finrank F K_line.submodule + 1 = Module.finrank F plane.submodule := by
    rw [hKl_dim, hplane]
  let p := L.exists_mem.choose
  have hpL : p ∈ L := L.exists_mem.choose_spec
  refine ⟨fun hpplane ↦ ?_, fun hpnplane q ⟨hqL, hqM⟩ ↦ ?_⟩
  · have hpmem : p - v ∈ plane.submodule := plane.submodule.sub_mem hpplane hvplane
    obtain ⟨k, hkKl, c, hpk⟩ :=
      sup_span_eq_of_finrank hKl_sub hdplane hdnKl hdim_add (p - v) hpmem
    let q := p - c • d
    have hq_eq : q = v + k := by
      have hp_eq : p = v + k + c • d := by
        calc p = (p - v) + v := (sub_add_cancel p v).symm
          _ = (k + c • d) + v := by rw [hpk]
          _ = v + k + c • d := by abel
      dsimp [q]; rw [hp_eq]; abel
    have hqL : q ∈ L := by
      rw [← TStarLine.mkLineProj_directionPoint hpL, TStarLine.mem_mkLineProj_iff,
        Projectivization.submodule_eq, Submodule.mem_span_singleton]
      exact ⟨-c, by dsimp [q]; rw [neg_smul]; abel⟩
    have hqM : q ∈ propSwitchPlane K_line v := by
      rw [mem_propSwitchPlane, hq_eq, add_sub_cancel_left]; exact hkKl
    refine ⟨q, ⟨hqL, hqM⟩, fun q' ⟨hq'L, hq'M⟩ ↦ ?_⟩
    have hdiffL : q' - q ∈ L.directionPoint.submodule := by
      rw [TStarLine.submodule_directionPoint]
      exact AffineSubspace.vsub_mem_direction hq'L hqL
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hdiffL
    obtain ⟨a, ha⟩ := hdiffL
    have hdiffM : q' - q ∈ K_line.submodule := by
      have h1 := mem_propSwitchPlane.mp hq'M
      have h2 := mem_propSwitchPlane.mp hqM
      have hsub : q' - q = (q' - v) - (q - v) := by abel
      exact hsub ▸ K_line.submodule.sub_mem h1 h2
    have ha0 : a = 0 := by
      by_contra hane
      exact hdnKl ((K_line.submodule.smul_mem_iff hane).mp (ha.symm ▸ hdiffM))
    have hzero : q' - q = 0 := by rw [← ha, ha0, zero_smul]
    exact sub_eq_zero.mp hzero
  · have hqp : q - p ∈ plane.submodule := by
      apply hLplane_sub
      rw [TStarLine.submodule_directionPoint]
      exact AffineSubspace.vsub_mem_direction hqL hpL
    have hqplane : q ∈ plane.submodule := by
      have hq_eq : q = v + (q - v) := by abel
      rw [hq_eq]
      exact plane.submodule.add_mem hvplane (hKl_sub (mem_propSwitchPlane.mp hqM))
    have hpplane : p ∈ plane.submodule := by
      have hp_eq : p = q - (q - p) := by abel
      exact hp_eq ▸ plane.submodule.sub_mem hqplane hqp
    exact hpnplane hpplane

private lemma neighborSet_inter_propSwitchPart_of_not_le {K_set : Set (ℙ F V)}
    {plane K_line : Projectivization.Subspace F V} (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule) (P : ℙ F V)
    (hPKl : P ∈ K_line) (hPK : P ∈ K_set) {L : TStarLine K_set}
    (hn0 : ¬ L.toAffineSubspace ≤ propSwitchPlane K_line 0)
    (hnv : ¬ L.toAffineSubspace ≤ propSwitchPlane K_line v) :
    ((lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line 0 P).ncard =
      ((lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line v P).ncard := by
  by_cases hLKl : L.directionPoint ∈ K_line
  · have hsub : L.directionPoint.submodule ≤ K_line.submodule := submodule_le_of_mem_subspace hLKl
    have hempty : ∀ (w : V), ¬ L.toAffineSubspace ≤ propSwitchPlane K_line w →
        (lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line w P = ∅ := by
      intro w hnw
      ext L'
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, lineGraph_adj, mem_propSwitchPart,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, q, hqL, hqL'⟩ hL'le _
      apply hnw
      rw [TStarLine.toAffineSubspace_le_iff]
      refine ⟨⟨q, hqL, hL'le hqL'⟩, ?_⟩
      simpa [direction_propSwitchPlane] using hsub
    rw [hempty 0 hn0, hempty v hnv]
  · have h0 :=
      exists_unique_inter_propSwitchPlane hplane hKplane hKl_dim hKlplane plane.submodule.zero_mem
        hLKl
    have hv :=
      exists_unique_inter_propSwitchPlane hplane hKplane hKl_dim hKlplane hvplane hLKl
    by_cases hpplane : L.exists_mem.choose ∈ plane.submodule
    · have hcard1 : ∀ (w : V),
          (∃! q : V, q ∈ L ∧ q ∈ propSwitchPlane K_line w) →
          ((lineGraph V (TStarLine K_set)).neighborSet L ∩
            propSwitchPart K_set K_line w P).ncard = 1 := by
        rintro w ⟨q, ⟨hqL, hqM⟩, hquniq⟩
        have heq : (lineGraph V (TStarLine K_set)).neighborSet L ∩
            propSwitchPart K_set K_line w P = {TStarLine.mkLineProj q P hPK} := by
          ext L'
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, lineGraph_adj,
            mem_propSwitchPart, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨_, r, hrL, hrL'⟩, hL'le, hL'dir⟩
            have hr_eq : r = q := hquniq r ⟨hrL, hL'le hrL'⟩
            subst hr_eq
            exact (TStarLine.eq_iff_directionPoint_eq_of_mem hrL'
              (TStarLine.self_mem_mkLineProj r P hPK)).mpr
              (hL'dir.trans (TStarLine.directionPoint_mkLineProj r P hPK).symm)
          · rintro rfl
            refine ⟨⟨fun heq ↦ hLKl (by simpa [heq] using hPKl), q, hqL,
              TStarLine.self_mem_mkLineProj q P hPK⟩,
              ?_, TStarLine.directionPoint_mkLineProj q P hPK⟩
            rw [TStarLine.toAffineSubspace_le_iff, TStarLine.directionPoint_mkLineProj,
              direction_propSwitchPlane]
            exact ⟨⟨q, TStarLine.self_mem_mkLineProj q P hPK, hqM⟩,
              submodule_le_of_mem_subspace hPKl⟩
        rw [heq, Set.ncard_singleton]
      rw [hcard1 0 (h0.1 hpplane), hcard1 v (hv.1 hpplane)]
    · have hempty : ∀ (w : V),
          (∀ q : V, ¬ (q ∈ L ∧ q ∈ propSwitchPlane K_line w)) →
          (lineGraph V (TStarLine K_set)).neighborSet L ∩ propSwitchPart K_set K_line w P = ∅ := by
        intro w hnone
        ext L'
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, lineGraph_adj,
          mem_propSwitchPart, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, q, hqL, hqL'⟩ hL'le _
        exact hnone q ⟨hqL, hL'le hqL'⟩
      rw [hempty 0 (h0.2 hpplane), hempty v (hv.2 hpplane)]

/-- Characterization of exterior neighborhoods in `lineGraph V (TStarLine K_set)` relative to the
parallel switching classes `C₁ = propSwitchPart K_set K_line 0 P` and
`C₂ = propSwitchPart K_set K_line v P` when `K_set ⊆ plane`. -/
theorem propSwitch_exterior_dichotomy [Finite F] {K_set : Set (ℙ F V)}
    {plane K_line : Projectivization.Subspace F V} (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule)
    (hvKl : v ∉ K_line.submodule) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set)
    {L : TStarLine K_set}
    (hLD : L ∉ propSwitchPart K_set K_line 0 P ∪ propSwitchPart K_set K_line v P) :
    let Γ := lineGraph V (TStarLine K_set)
    let C₁ := propSwitchPart K_set K_line 0 P
    let C₂ := propSwitchPart K_set K_line v P
    (L.toAffineSubspace ≤ propSwitchPlane K_line 0 → Γ.neighborSet L ∩ (C₁ ∪ C₂) = C₁) ∧
    (L.toAffineSubspace ≤ propSwitchPlane K_line v → Γ.neighborSet L ∩ (C₁ ∪ C₂) = C₂) ∧
    (¬ L.toAffineSubspace ≤ propSwitchPlane K_line 0 →
      ¬ L.toAffineSubspace ≤ propSwitchPlane K_line v →
      ¬ wqhSwitchVertex Γ C₁ C₂ L ∧
        (Γ.neighborSet L ∩ C₁).ncard = (Γ.neighborSet L ∩ C₂).ncard) := by
  intro Γ C₁ C₂
  have hv_neg : (0 : V) - v ∉ K_line.submodule := by
    simpa [zero_sub, neg_mem_iff] using hvKl
  have hv_pos : v - (0 : V) ∉ K_line.submodule := by simpa [sub_zero] using hvKl
  refine ⟨fun hL0 ↦ ?_, fun hLv ↦ ?_, fun hn0 hnv ↦ ?_⟩
  · have hLne : L.directionPoint ≠ P := fun heq ↦ hLD (Or.inl ⟨hL0, heq⟩)
    rw [Set.inter_union_distrib_left,
      neighborSet_inter_propSwitchPart_of_le hKl_dim 0 hPKl hL0 hLne,
      neighborSet_inter_propSwitchPart_empty_of_disjoint hv_pos hL0, Set.union_empty]
  · have hLne : L.directionPoint ≠ P := fun heq ↦ hLD (Or.inr ⟨hLv, heq⟩)
    rw [Set.inter_union_distrib_left,
      neighborSet_inter_propSwitchPart_of_le hKl_dim v hPKl hLv hLne,
      neighborSet_inter_propSwitchPart_empty_of_disjoint hv_neg hLv, Set.empty_union]
  · have hcard_eq : (Γ.neighborSet L ∩ C₁).ncard = (Γ.neighborSet L ∩ C₂).ncard :=
      neighborSet_inter_propSwitchPart_of_not_le hplane hKplane hKl_dim hKlplane hvplane P hPKl hPK
        hn0 hnv
    refine ⟨?_, hcard_eq⟩
    rintro ⟨_, h1 | h2⟩
    · have hC₁_pos : 0 < C₁.ncard := by
        rw [propSwitchPart_ncard hKl_dim 0 hPKl hPK]
        exact Nat.card_pos
      have hdisj : Disjoint C₁ C₂ := propSwitchPart_disjoint K_set hvKl P
      have hi1 : Γ.neighborSet L ∩ C₁ = C₁ := by
        ext x; refine ⟨And.right, fun hx ↦ ⟨(h1 ▸ hx).1, hx⟩⟩
      have hi2 : Γ.neighborSet L ∩ C₂ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hx2
        have hx1 : x ∈ C₁ := by rw [← h1]; exact ⟨hadj, Or.inr hx2⟩
        exact Set.disjoint_left.mp hdisj hx1 hx2
      rw [hi1, hi2, Set.ncard_empty] at hcard_eq
      omega
    · have hC₂_pos : 0 < C₂.ncard := by
        rw [propSwitchPart_ncard hKl_dim v hPKl hPK]
        exact Nat.card_pos
      have hdisj : Disjoint C₁ C₂ := propSwitchPart_disjoint K_set hvKl P
      have hi2 : Γ.neighborSet L ∩ C₂ = C₂ := by
        ext x; refine ⟨And.right, fun hx ↦ ⟨(h2 ▸ hx).1, hx⟩⟩
      have hi1 : Γ.neighborSet L ∩ C₁ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hx1
        have hx2 : x ∈ C₂ := by rw [← h2]; exact ⟨hadj, Or.inl hx1⟩
        exact Set.disjoint_left.mp hdisj hx1 hx2
      rw [hi1, hi2, Set.ncard_empty] at hcard_eq
      omega

/-- Under the planar WQH-switching hypotheses, `lineGraph V (TStarLine K_set)` and
`propSwitchGraph K_set K_line v P` are generalized cospectral. -/
theorem propSwitchGraph_areGeneralizedCospectral [Finite F] {K_set : Set (ℙ F V)}
    [Fintype (TStarLine K_set)] [DecidableEq (TStarLine K_set)]
    [DecidableRel (lineGraph V (TStarLine K_set)).Adj]
    {plane K_line : Projectivization.Subspace F V} (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule)
    (hvKl : v ∉ K_line.submodule) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set)
    [DecidableRel (propSwitchGraph K_set K_line v P).Adj] :
    (lineGraph V (TStarLine K_set)).AreGeneralizedCospectral
      (propSwitchGraph K_set K_line v P) := by
  classical
  let Γ := lineGraph V (TStarLine K_set)
  let C₁ := propSwitchPart K_set K_line 0 P
  let C₂ := propSwitchPart K_set K_line v P
  let D := (C₁ ∪ C₂)ᶜ
  have h₁₂ : Disjoint C₁ C₂ := propSwitchPart_disjoint K_set hvKl P
  have h₁D : Disjoint C₁ D := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx (Or.inl hx)
  have h₂D : Disjoint C₂ D := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx (Or.inr hx)
  have huniv : C₁ ∪ C₂ ∪ D = Set.univ := Set.union_compl_self (C₁ ∪ C₂)
  have hcard : C₁.ncard = C₂.ncard := by
    rw [propSwitchPart_ncard hKl_dim 0 hPKl hPK, propSwitchPart_ncard hKl_dim v hPKl hPK]
  have hreg1 : (Γ.induce C₁).IsRegularOfDegree 0 :=
    induce_isRegularOfDegree_zero_of_subset_directionPoint K_set P C₁ fun _ h ↦ h.2
  have hreg2 : (Γ.induce C₂).IsRegularOfDegree 0 :=
    induce_isRegularOfDegree_zero_of_subset_directionPoint K_set P C₂ fun _ h ↦ h.2
  have hreg12 : (Γ.induce (C₁ ∪ C₂)).IsRegularOfDegree 0 :=
    induce_isRegularOfDegree_zero_of_subset_directionPoint K_set P (C₁ ∪ C₂)
      (Set.union_subset (fun _ h ↦ h.2) (fun _ h ↦ h.2))
  have hx : ∀ L ∈ D, (Γ.neighborSet L ∩ C₁).ncard = (Γ.neighborSet L ∩ C₂).ncard ∨
      Γ.neighborSet L ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet L ∩ (C₁ ∪ C₂) = C₂ := by
    intro L hLD
    have hD_dich :=
      propSwitch_exterior_dichotomy hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK hLD
    by_cases hL0 : L.toAffineSubspace ≤ propSwitchPlane K_line 0
    · exact Or.inr (Or.inl (hD_dich.1 hL0))
    · by_cases hLv : L.toAffineSubspace ≤ propSwitchPlane K_line v
      · exact Or.inr (Or.inr (hD_dich.2.1 hLv))
      · exact Or.inl (hD_dich.2.2 hL0 hLv).2
  have hres := wqhSwitch_areGeneralizedCospectral Γ C₁ C₂ D h₁₂ h₁D h₂D huniv hcard
    ⟨0, hreg1, hreg2⟩ ⟨0, hreg12⟩ hx
  rw [SimpleGraph.areGeneralizedCospectral_iff, SimpleGraph.areCospectral_def,
    SimpleGraph.areCospectral_def] at hres ⊢
  convert hres <;> exact propSwitchGraph_def K_set K_line v P

/-- Under the planar WQH-switching hypotheses, `lineGraph V (TStarLine K_set)` and
`propSwitchGraph K_set K_line v P` are cospectral. -/
theorem propSwitchGraph_areCospectral [Finite F] {K_set : Set (ℙ F V)}
    [Fintype (TStarLine K_set)] [DecidableEq (TStarLine K_set)]
    [DecidableRel (lineGraph V (TStarLine K_set)).Adj]
    {plane K_line : Projectivization.Subspace F V} (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule)
    (hvKl : v ∉ K_line.submodule) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set)
    [DecidableRel (propSwitchGraph K_set K_line v P).Adj] :
    (lineGraph V (TStarLine K_set)).AreCospectral (propSwitchGraph K_set K_line v P) :=
  (propSwitchGraph_areGeneralizedCospectral hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl
    hPK).areCospectral

end ParallelPlaneSwitching

/-! ### 3. Non-Geometricity and Repaired Proposition `prop:switching` -/

section NonGeometricity

private lemma no_common_neighbor_in_plane {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K_set : Set (ℙ F V)} {K_line : Projectivization.Subspace F V} {v : V}
    (hvKl : v ∉ K_line.submodule) {Q₁ Q₂ : ℙ F V} (hQ₁ : Q₁ ∈ K_set) (hQ₂ : Q₂ ∈ K_set)
    (hQne : Q₁ ≠ Q₂) (hspan : ∀ R_pt : ℙ F V, R_pt ∈ K_line →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_set)
    {L : TStarLine K_set} (hL : L.toAffineSubspace ≤ propSwitchPlane K_line v) :
    ¬ ((lineGraph V (TStarLine K_set)).Adj (TStarLine.mkLineProj (0 : V) Q₁ hQ₁) L ∧
       (lineGraph V (TStarLine K_set)).Adj (TStarLine.mkLineProj (0 : V) Q₂ hQ₂) L) := by
  rintro ⟨⟨_, S₁, hS₁L₁, hS₁L⟩, ⟨_, S₂, hS₂L₂, hS₂L⟩⟩
  have hS₁M : S₁ ∈ propSwitchPlane K_line v := hL hS₁L
  have hS₂M : S₂ ∈ propSwitchPlane K_line v := hL hS₂L
  have h0nM : (0 : V) ∉ propSwitchPlane K_line v := by
    rw [mem_propSwitchPlane, zero_sub, neg_mem_iff]
    exact hvKl
  have hS₁0 : S₁ ≠ 0 := fun h ↦ h0nM (h ▸ hS₁M)
  have hS₂0 : S₂ ≠ 0 := fun h ↦ h0nM (h ▸ hS₂M)
  have hS₁Q₁ : S₁ ∈ Q₁.submodule := by simpa [TStarLine.mem_mkLineProj_iff] using hS₁L₁
  have hS₂Q₂ : S₂ ∈ Q₂.submodule := by simpa [TStarLine.mem_mkLineProj_iff] using hS₂L₂
  have hmk₁ : Projectivization.mk F S₁ hS₁0 = Q₁ := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk]
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem S₁ Q₁.submodule).mpr hS₁Q₁)
      (by rw [finrank_span_singleton hS₁0, Q₁.finrank_submodule])
  have hmk₂ : Projectivization.mk F S₂ hS₂0 = Q₂ := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk]
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem S₂ Q₂.submodule).mpr hS₂Q₂)
      (by rw [finrank_span_singleton hS₂0, Q₂.finrank_submodule])
  have hS₁₂ : S₁ ≠ S₂ := fun h ↦ hQne (by
    rw [← hmk₁, ← hmk₂]
    congr 1)
  let R_pt := L.directionPoint
  have hR_eq : R_pt = Projectivization.mk F (S₁ - S₂) (sub_ne_zero.mpr hS₁₂) :=
    TStarLine.directionPoint_eq_mk_sub hS₁L hS₂L hS₁₂
  have hS₁₂Kl : S₁ - S₂ ∈ K_line.submodule := by
    have h1 := mem_propSwitchPlane.mp hS₁M
    have h2 := mem_propSwitchPlane.mp hS₂M
    have hsub : S₁ - S₂ = (S₁ - v) - (S₂ - v) := by abel
    exact hsub ▸ K_line.submodule.sub_mem h1 h2
  have hRK : R_pt ∈ K_line := by
    rw [hR_eq, ← Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr hS₁₂)]
    exact hS₁₂Kl
  let SP := Projectivization.Subspace.span ({Q₁, Q₂} : Set (ℙ F V))
  have hQ₁SP : Q₁ ∈ SP := Projectivization.Subspace.subset_span _ (Set.mem_insert Q₁ _)
  have hQ₂SP : Q₂ ∈ SP :=
    Projectivization.Subspace.subset_span _ (Set.mem_insert_of_mem Q₁ (Set.mem_singleton Q₂))
  have hS₁SP : S₁ ∈ SP.submodule := submodule_le_of_mem_subspace hQ₁SP hS₁Q₁
  have hS₂SP : S₂ ∈ SP.submodule := submodule_le_of_mem_subspace hQ₂SP hS₂Q₂
  have hRSP : R_pt ∈ SP := by
    rw [hR_eq, ← Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr hS₁₂)]
    exact SP.submodule.sub_mem hS₁SP hS₂SP
  exact hspan R_pt hRK hRSP L.directionPoint_mem

/-- The switched graph `propSwitchGraph K_set K_line v P` is not isomorphic to the line graph of
any incomplete `(s', t, α')`-geometry under the planar switching hypotheses. -/
theorem propSwitchGraph_non_geometric {F : Type u} {V : Type u'} [Field F] [AddCommGroup V]
    [Module F V] [Finite F] (K_set : Set (ℙ F V)) {t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K_set) (Nat.card F - 1) t α]
    (ht : Nat.card F * (α - 1) < t)
    (plane K_line : Projectivization.Subspace F V) (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V))) (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane) {v : V} (hvplane : v ∈ plane.submodule)
    (hvKl : v ∉ K_line.submodule) {P : ℙ F V} (hPKl : P ∈ K_line) (hPK : P ∈ K_set)
    (hKl_card : 2 ≤ Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)))
    {Q₁ Q₂ : ℙ F V} (hQ₁ : Q₁ ∈ K_set) (hQ₂ : Q₂ ∈ K_set) (hQne : Q₁ ≠ Q₂)
    (hQ₁n : Q₁ ∉ K_line) (hQ₂n : Q₂ ∉ K_line)
    (hspan : ∀ R_pt : ℙ F V, R_pt ∈ K_line →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_set) :
    ∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
      [IsIncompleteGeometry P' L' s' t α'] →
      IsEmpty (propSwitchGraph K_set K_line v P ≃g lineGraph P' L') := by
  classical
  intro P' L' _ s' α' _
  refine ⟨fun e ↦ ?_⟩
  let Γ := lineGraph V (TStarLine K_set)
  let C₁ := propSwitchPart K_set K_line 0 P
  let C₂ := propSwitchPart K_set K_line v P
  let Γ' := propSwitchGraph K_set K_line v P
  let L₁ := TStarLine.mkLineProj (0 : V) Q₁ hQ₁
  let L₂ := TStarLine.mkLineProj (0 : V) Q₂ hQ₂
  have hL₁_not_M₁ : ¬ L₁.toAffineSubspace ≤ propSwitchPlane K_line 0 := by
    intro hle
    have hsub : Q₁.submodule ≤ K_line.submodule := by
      have hdir := AffineSubspace.direction_le hle
      dsimp only [L₁] at hdir
      rwa [← TStarLine.submodule_directionPoint, TStarLine.directionPoint_mkLineProj,
        direction_propSwitchPlane] at hdir
    apply hQ₁n
    rw [← Projectivization.mk_rep Q₁,
      ← Projectivization.Subspace.mem_submodule_iff _ Q₁.rep_ne_zero]
    apply hsub
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hL₂_not_M₁ : ¬ L₂.toAffineSubspace ≤ propSwitchPlane K_line 0 := by
    intro hle
    have hsub : Q₂.submodule ≤ K_line.submodule := by
      have hdir := AffineSubspace.direction_le hle
      dsimp only [L₂] at hdir
      rwa [← TStarLine.submodule_directionPoint, TStarLine.directionPoint_mkLineProj,
        direction_propSwitchPlane] at hdir
    apply hQ₂n
    rw [← Projectivization.mk_rep Q₂,
      ← Projectivization.Subspace.mem_submodule_iff _ Q₂.rep_ne_zero]
    apply hsub
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hL₁_not_M₂ : ¬ L₁.toAffineSubspace ≤ propSwitchPlane K_line v := by
    intro hle
    have h0 := mem_propSwitchPlane.mp (hle (TStarLine.self_mem_mkLineProj (0 : V) Q₁ hQ₁))
    rw [zero_sub, neg_mem_iff] at h0
    exact hvKl h0
  have hL₂_not_M₂ : ¬ L₂.toAffineSubspace ≤ propSwitchPlane K_line v := by
    intro hle
    have h0 := mem_propSwitchPlane.mp (hle (TStarLine.self_mem_mkLineProj (0 : V) Q₂ hQ₂))
    rw [zero_sub, neg_mem_iff] at h0
    exact hvKl h0
  have hL₁_nU : L₁ ∉ C₁ ∪ C₂ := by
    rintro (h | h)
    · exact hL₁_not_M₁ h.1
    · exact hL₁_not_M₂ h.1
  have hL₂_nU : L₂ ∉ C₁ ∪ C₂ := by
    rintro (h | h)
    · exact hL₂_not_M₁ h.1
    · exact hL₂_not_M₂ h.1
  have hL₁_nsw : ¬ wqhSwitchVertex Γ C₁ C₂ L₁ :=
    (propSwitch_exterior_dichotomy hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK
      hL₁_nU).2.2 hL₁_not_M₁ hL₁_not_M₂ |>.1
  have hL₂_nsw : ¬ wqhSwitchVertex Γ C₁ C₂ L₂ :=
    (propSwitch_exterior_dichotomy hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK
      hL₂_nU).2.2 hL₂_not_M₁ hL₂_not_M₂ |>.1
  have hadj_L₁ : ∀ X : TStarLine K_set, Γ'.Adj L₁ X ↔ Γ.Adj L₁ X := by
    intro X
    by_cases hX : X ∈ C₁ ∪ C₂
    · exact wqhSwitch_adj_of_not_switchVertex hX hL₁_nsw
    · exact wqhSwitch_adj_of_notMem_union hL₁_nU hX
  have hadj_L₂ : ∀ X : TStarLine K_set, Γ'.Adj L₂ X ↔ Γ.Adj L₂ X := by
    intro X
    by_cases hX : X ∈ C₁ ∪ C₂
    · exact wqhSwitch_adj_of_not_switchVertex hX hL₂_nsw
    · exact wqhSwitch_adj_of_notMem_union hL₂_nU hX
  have hL₁₂ne : L₁ ≠ L₂ := fun h ↦ hQne <| by
    have h1 := TStarLine.directionPoint_mkLineProj (0 : V) Q₁ hQ₁
    have h2 := TStarLine.directionPoint_mkLineProj (0 : V) Q₂ hQ₂
    rw [← h1, ← h2]
    exact congrArg TStarLine.directionPoint h
  have hadj_Γ : Γ.Adj L₁ L₂ :=
    ⟨hL₁₂ne, 0, TStarLine.self_mem_mkLineProj _ _ _, TStarLine.self_mem_mkLineProj _ _ _⟩
  have hadj_Γ' : Γ'.Adj L₁ L₂ := (hadj_L₁ L₂).mpr hadj_Γ
  have hadj_img : (lineGraph P' L').Adj (e L₁) (e L₂) := e.map_rel_iff.mpr hadj_Γ'
  obtain ⟨S', hS'clique, hS'₁, hS'₂⟩ :=
    exists_isNClique_of_lineGraph_adj (P := P') (L := L') (r := t + 1) hadj_img
  let C' : Finset (TStarLine K_set) := S'.map e.symm.toEquiv.toEmbedding
  have hC'clique : Γ'.IsNClique (t + 1) C' := by
    refine ⟨?_, by rw [Finset.card_map, hS'clique.card_eq]⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hne' : x' ≠ y' := fun h ↦ hxy (congrArg e.symm.toEquiv h)
    exact e.symm.map_rel_iff.mpr (hS'clique.isClique hx' hy' hne')
  have hL₁C' : L₁ ∈ C' := Finset.mem_map.mpr ⟨e L₁, hS'₁, e.symm_apply_apply L₁⟩
  have hL₂C' : L₂ ∈ C' := Finset.mem_map.mpr ⟨e L₂, hS'₂, e.symm_apply_apply L₂⟩
  have hnoM₂ : ∀ X ∈ C', ¬ X.toAffineSubspace ≤ propSwitchPlane K_line v := by
    intro X hXC' hXM₂
    by_cases hX1 : X = L₁
    · exact hL₁_not_M₂ (hX1 ▸ hXM₂)
    · by_cases hX2 : X = L₂
      · exact hL₂_not_M₂ (hX2 ▸ hXM₂)
      · have h1 : Γ'.Adj L₁ X := hC'clique.isClique hL₁C' hXC' (Ne.symm hX1)
        have h2 : Γ'.Adj L₂ X := hC'clique.isClique hL₂C' hXC' (Ne.symm hX2)
        exact no_common_neighbor_in_plane hvKl hQ₁ hQ₂ hQne hspan hXM₂
          ⟨(hadj_L₁ X).mp h1, (hadj_L₂ X).mp h2⟩
  have hC'nC₂ : ∀ X ∈ C', X ∉ C₂ := fun X hX hXC₂ ↦ hnoM₂ X hX hXC₂.1
  have hΓ_clique : Γ.IsClique (C' : Set (TStarLine K_set)) := by
    intro X hX Y hY hXY
    have hadj' : Γ'.Adj X Y := hC'clique.isClique hX hY hXY
    by_contra hnadj
    have hsw : (wqhSwitchVertex Γ C₁ C₂ X ∧ Y ∈ C₁ ∪ C₂) ∨
        (wqhSwitchVertex Γ C₁ C₂ Y ∧ X ∈ C₁ ∪ C₂) := by
      dsimp only [Γ'] at hadj'
      rw [propSwitchGraph_def, wqhSwitch_adj] at hadj'
      exact hadj'.2.mpr hnadj
    have hcontra : ∀ A B : TStarLine K_set, A ∈ C' → B ∈ C' → ¬ Γ.Adj A B →
        wqhSwitchVertex Γ C₁ C₂ A → B ∈ C₁ ∪ C₂ → False := by
      intro A B _ hBC' hnAB hswA hBU
      have hBC₁ : B ∈ C₁ := hBU.resolve_right (hC'nC₂ B hBC')
      have hA_dich :=
        propSwitch_exterior_dichotomy hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK hswA.1
      by_cases hAM₁ : A.toAffineSubspace ≤ propSwitchPlane K_line 0
      · have hN : Γ.neighborSet A ∩ (C₁ ∪ C₂) = C₁ := hA_dich.1 hAM₁
        have hmem : B ∈ Γ.neighborSet A ∩ (C₁ ∪ C₂) := hN.symm ▸ hBC₁
        exact hnAB hmem.1
      · by_cases hAM₂ : A.toAffineSubspace ≤ propSwitchPlane K_line v
        · exact hnoM₂ A ‹A ∈ C'› hAM₂
        · exact (hA_dich.2.2 hAM₁ hAM₂).1 hswA
    rcases hsw with ⟨hswX, hYU⟩ | ⟨hswY, hXU⟩
    · exact hcontra X Y hX hY hnadj hswX hYU
    · exact hcontra Y X hY hX (fun h ↦ hnadj h.symm) hswY hXU
  have ht' : (Nat.card F - 1 + 1) * (α - 1) < t := by
    have hpos : 0 < Nat.card F := Nat.card_pos
    rwa [Nat.sub_add_cancel hpos]
  obtain ⟨p, hp_pen⟩ :=
    isNClique_eq_linesThrough_of_lt ⟨hΓ_clique, hC'clique.card_eq⟩ ht'
  have hpL₁ : p ∈ L₁ := (hp_pen L₁).mp hL₁C'
  have hpL₂ : p ∈ L₂ := (hp_pen L₂).mp hL₂C'
  have hp0 : p = 0 := Configuration.PartialLinear.eq_of_ne_line hL₁₂ne
    hpL₁ (TStarLine.self_mem_mkLineProj _ _ _) hpL₂ (TStarLine.self_mem_mkLineProj _ _ _)
  subst hp0
  have hP'_ex : ∃ P' : ℙ F V, P' ∈ K_line ∧ P' ∈ K_set ∧ P' ≠ P := by
    by_contra hnone
    push Not at hnone
    have hsubsing : Subsingleton ↥((K_line : Set (ℙ F V)) ∩ K_set) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hnone a ha.1 ha.2).trans (hnone b hb.1 hb.2).symm)⟩
    have hle1 : Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsubsing
    omega
  obtain ⟨P', hP'Kl, hP'K, hP'ne⟩ := hP'_ex
  let L_P := TStarLine.mkLineProj (0 : V) P hPK
  let L_P' := TStarLine.mkLineProj (0 : V) P' hP'K
  have hLP_C' : L_P ∈ C' := (hp_pen L_P).mpr (TStarLine.self_mem_mkLineProj _ _ _)
  have hLP'_C' : L_P' ∈ C' := (hp_pen L_P').mpr (TStarLine.self_mem_mkLineProj _ _ _)
  have hLP_ne : L_P' ≠ L_P := fun h ↦ hP'ne <| by
    have h1 := TStarLine.directionPoint_mkLineProj (0 : V) P' hP'K
    have h2 := TStarLine.directionPoint_mkLineProj (0 : V) P hPK
    rw [← h1, ← h2]
    exact congrArg TStarLine.directionPoint h
  have hadj_C' : Γ'.Adj L_P' L_P := hC'clique.isClique hLP'_C' hLP_C' hLP_ne
  have hLP'_M₁ : L_P'.toAffineSubspace ≤ propSwitchPlane K_line 0 := by
    rw [TStarLine.toAffineSubspace_le_iff, TStarLine.directionPoint_mkLineProj,
      direction_propSwitchPlane]
    exact ⟨⟨0, TStarLine.self_mem_mkLineProj _ _ _, by simp⟩, submodule_le_of_mem_subspace hP'Kl⟩
  have hLP'_nU : L_P' ∉ C₁ ∪ C₂ := by
    rintro (h | h)
    · exact hP'ne (by simpa [L_P'] using h.2)
    · exact hP'ne (by simpa [L_P'] using h.2)
  have hLP'_sw : wqhSwitchVertex Γ C₁ C₂ L_P' := by
    refine ⟨hLP'_nU, Or.inl ?_⟩
    exact (propSwitch_exterior_dichotomy hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK
      hLP'_nU).1 hLP'_M₁
  have hLP_U : L_P ∈ C₁ ∪ C₂ := by
    refine Or.inl ⟨?_, TStarLine.directionPoint_mkLineProj _ _ _⟩
    rw [TStarLine.toAffineSubspace_le_iff, TStarLine.directionPoint_mkLineProj,
      direction_propSwitchPlane]
    exact ⟨⟨0, TStarLine.self_mem_mkLineProj _ _ _, by simp⟩, submodule_le_of_mem_subspace hPKl⟩
  have hadj_Γ_P : Γ.Adj L_P' L_P :=
    ⟨hLP_ne, 0, TStarLine.self_mem_mkLineProj _ _ _, TStarLine.self_mem_mkLineProj _ _ _⟩
  exact ((wqhSwitch_adj_of_switchVertex hLP'_sw hLP_U).mp hadj_C') hadj_Γ_P

/-- **Repaired Proposition `prop:switching` (planar hypothesis explicit)**:
if `(V, TStarLine K_set)` is an incomplete `(q - 1, t, α)`-geometry with `q * (α - 1) < t`,
`K_set` lies in a projective plane `plane` (`finrank = 3`), `K_line ≤ plane` is a projective line
with `|K_line ∩ K_set| ≥ 2`, and `Q₁, Q₂ ∈ K_set \ K_line` satisfy
`⟨Q₁, Q₂⟩ ∩ K_line ∉ K_set`, then there exists a graph `Γ'` cospectral (and generalized
cospectral) with `lineGraph V (TStarLine K_set)` that is not isomorphic to the line graph of any
incomplete `(s', t, α')`-geometry. -/
theorem propSwitching_planar {F : Type u} {V : Type u'} [Field F] [AddCommGroup V] [Module F V]
    [Finite F] (K_set : Set (ℙ F V)) {t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K_set) (Nat.card F - 1) t α]
    [Fintype (TStarLine K_set)] [DecidableEq (TStarLine K_set)]
    [DecidableRel (lineGraph V (TStarLine K_set)).Adj]
    (ht : Nat.card F * (α - 1) < t)
    (plane K_line : Projectivization.Subspace F V)
    (hplane : Module.finrank F plane.submodule = 3)
    (hKplane : K_set ⊆ (plane : Set (ℙ F V)))
    (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKlplane : K_line ≤ plane)
    (hKl_card : 2 ≤ Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)))
    {Q₁ Q₂ : ℙ F V} (hQ₁ : Q₁ ∈ K_set) (hQ₂ : Q₂ ∈ K_set) (hQne : Q₁ ≠ Q₂)
    (hQ₁n : Q₁ ∉ K_line) (hQ₂n : Q₂ ∉ K_line)
    (hspan : ∀ R_pt : ℙ F V, R_pt ∈ K_line →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_set) :
    ∃ (Γ' : SimpleGraph (TStarLine K_set)) (dΓ' : DecidableRel Γ'.Adj),
      @SimpleGraph.AreGeneralizedCospectral (TStarLine K_set) (TStarLine K_set)
          _ _ _ _ (lineGraph V (TStarLine K_set)) Γ' _ dΓ' ∧
      @SimpleGraph.AreCospectral (TStarLine K_set) (TStarLine K_set)
          _ _ _ _ (lineGraph V (TStarLine K_set)) Γ' _ dΓ' ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' t α'] → IsEmpty (Γ' ≃g lineGraph P' L') := by
  classical
  have : Module.Finite F plane.submodule := Module.finite_of_finrank_eq_succ hplane
  have hKl_sub : K_line.submodule ≤ plane.submodule :=
    Projectivization.Subspace.submodule.monotone hKlplane
  have hdim_lt : Module.finrank F K_line.submodule < Module.finrank F plane.submodule := by
    rw [hKl_dim, hplane]; omega
  obtain ⟨v, hvplane, hvKl⟩ := exists_mem_sdiff_of_finrank_lt hKl_sub hdim_lt
  have hne : ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)).Nonempty := by
    have hpos : 0 < Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)) := by omega
    obtain ⟨⟨P, hP⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨P, hP⟩
  obtain ⟨P, hPKl, hPK⟩ := hne
  let Γ' := propSwitchGraph K_set K_line v P
  let dΓ' : DecidableRel Γ'.Adj := Classical.decRel Γ'.Adj
  refine ⟨Γ', dΓ',
    propSwitchGraph_areGeneralizedCospectral hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK,
    propSwitchGraph_areCospectral hplane hKplane hKl_dim hKlplane hvplane hvKl hPKl hPK,
    propSwitchGraph_non_geometric K_set ht plane K_line hplane hKplane hKl_dim hKlplane hvplane
      hvKl hPKl hPK hKl_card hQ₁ hQ₂ hQne hQ₁n hQ₂n hspan⟩

/-- **Three-dimensional specialization (`n = 2`, `finrank F V = 3`) of Proposition
`prop:switching`**: when `V` has dimension `3`, taking `plane = ⊤` makes planarity automatic. -/
theorem propSwitching_dim_three {F : Type u} {V : Type u'} [Field F] [AddCommGroup V] [Module F V]
    [Finite F] (K_set : Set (ℙ F V)) {t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K_set) (Nat.card F - 1) t α]
    [Fintype (TStarLine K_set)] [DecidableEq (TStarLine K_set)]
    [DecidableRel (lineGraph V (TStarLine K_set)).Adj]
    (hV : Module.finrank F V = 3)
    (ht : Nat.card F * (α - 1) < t)
    (K_line : Projectivization.Subspace F V)
    (hKl_dim : Module.finrank F K_line.submodule = 2)
    (hKl_card : 2 ≤ Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)))
    {Q₁ Q₂ : ℙ F V} (hQ₁ : Q₁ ∈ K_set) (hQ₂ : Q₂ ∈ K_set) (hQne : Q₁ ≠ Q₂)
    (hQ₁n : Q₁ ∉ K_line) (hQ₂n : Q₂ ∉ K_line)
    (hspan : ∀ R_pt : ℙ F V, R_pt ∈ K_line →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_set) :
    ∃ (Γ' : SimpleGraph (TStarLine K_set)) (dΓ' : DecidableRel Γ'.Adj),
      @SimpleGraph.AreGeneralizedCospectral (TStarLine K_set) (TStarLine K_set)
          _ _ _ _ (lineGraph V (TStarLine K_set)) Γ' _ dΓ' ∧
      @SimpleGraph.AreCospectral (TStarLine K_set) (TStarLine K_set)
          _ _ _ _ (lineGraph V (TStarLine K_set)) Γ' _ dΓ' ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' t α'] → IsEmpty (Γ' ≃g lineGraph P' L') := by
  have hplane : Module.finrank F (⊤ : Projectivization.Subspace F V).submodule = 3 := by
    rw [Projectivization.Subspace.submodule.map_top, finrank_top, hV]
  exact propSwitching_planar K_set ht ⊤ K_line hplane
    (fun x _ ↦ Projectivization.Subspace.span_univ (K := F) (V := V) ▸
      Projectivization.Subspace.subset_span _ (Set.mem_univ x))
    hKl_dim le_top hKl_card hQ₁ hQ₂ hQne hQ₁n hQ₂n hspan

end NonGeometricity

/-! ### 4. Concrete Non-Vacuity Witness on `T_2^*(ovalZMod2)` -/

section ConcreteWitness

private lemma units_zmod2_eq_one (a : (ZMod 2)ˣ) : (a : ZMod 2) = 1 := by revert a; decide

private lemma mk_mem_ovalZMod2_iff' {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) w hw ∈ ovalZMod2 ↔ w 0 + w 1 + w 2 = 1 := by
  refine ⟨?_, fun hwsum ↦ ⟨w, hw, hwsum, rfl⟩⟩
  rintro ⟨v, hv, _, heq⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) w v hw hv).mp heq.symm
  rw [Units.smul_def, units_zmod2_eq_one a, one_smul] at ha
  rwa [← ha]

/-- Secant line `{x : Fin 3 → ZMod 2 | x 2 = 0}` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, intersecting
`ovalZMod2` in the two projective points `[e₀]` and `[e₁]`. -/
def ovalZMod2_switchLine : Projectivization.Subspace (ZMod 2) (Fin 3 → ZMod 2) :=
  (LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 2)).projectivization

private lemma finrank_ovalZMod2_switchLine :
    Module.finrank (ZMod 2) ovalZMod2_switchLine.submodule = 2 := by
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 2
  have hsub : ovalZMod2_switchLine.submodule = LinearMap.ker f := by
    simp [ovalZMod2_switchLine, f]
  have hsurj : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨fun _ ↦ c, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  rw [hsub]
  omega

/-- Concrete non-vacuity witness: `ovalZMod2` satisfies every hypothesis of
`propSwitching_dim_three`, yielding a strongly regular `srg(16, 6, 2, 2)` graph (generalized
cospectral with `lineGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)`) that is not isomorphic to the
line graph of any incomplete `(s', 3, α')`-geometry. -/
theorem ovalZMod2_propSwitch_witness [DecidableEq (TStarLine ovalZMod2)]
    [DecidableRel (lineGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)).Adj] :
    ∃ (Γ' : SimpleGraph (TStarLine ovalZMod2)) (dΓ' : DecidableRel Γ'.Adj),
      @SimpleGraph.AreGeneralizedCospectral (TStarLine ovalZMod2) (TStarLine ovalZMod2)
          _ _ _ _ (lineGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)) Γ' _ dΓ' ∧
      (@SimpleGraph.IsSRGWith (TStarLine ovalZMod2) _ Γ' dΓ' 16 6 2 2) ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' 3 α'] → IsEmpty (Γ' ≃g lineGraph P' L') := by
  classical
  have hPG : IsPartialGeometry (Fin 3 → ZMod 2) (TStarLine ovalZMod2) 1 3 1 :=
    isPartialGeometry_ovalZMod2
  let _ : IsIncompleteGeometry (Fin 3 → ZMod 2) (TStarLine ovalZMod2)
      (Nat.card (ZMod 2) - 1) 3 1 := by
    have hcard : Nat.card (ZMod 2) - 1 = 1 := by simp
    rw [hcard]
    infer_instance
  have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun _
  have ht : Nat.card (ZMod 2) * (1 - 1) < 3 := by simp
  let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let e₁ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let P₀ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) e₀ (by decide)
  let P₁ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) e₁ (by decide)
  have hP₀Kl : P₀ ∈ ovalZMod2_switchLine := by
    dsimp [P₀, ovalZMod2_switchLine]
    rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
    decide
  have hP₁Kl : P₁ ∈ ovalZMod2_switchLine := by
    dsimp [P₁, ovalZMod2_switchLine]
    rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
    decide
  have hP₀K : P₀ ∈ ovalZMod2 := (mk_mem_ovalZMod2_iff' (by decide)).mpr (by decide)
  have hP₁K : P₁ ∈ ovalZMod2 := (mk_mem_ovalZMod2_iff' (by decide)).mpr (by decide)
  have hPne : P₀ ≠ P₁ := fun heq ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) e₀ e₁ _ _).mp heq
    rw [Units.smul_def, units_zmod2_eq_one a, one_smul] at ha
    exact (by decide : e₁ ≠ e₀) ha
  have hKl_card : 2 ≤ Nat.card ((ovalZMod2_switchLine : Set _) ∩ ovalZMod2 : Set _) := by
    cases nonempty_fintype (↥((ovalZMod2_switchLine : Set _) ∩ ovalZMod2))
    let g : Fin 2 → ↥((ovalZMod2_switchLine : Set _) ∩ ovalZMod2) := fun i ↦
      if i = 0 then ⟨P₀, hP₀Kl, hP₀K⟩ else ⟨P₁, hP₁Kl, hP₁K⟩
    have hginj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; apply hPne; simpa [g] using congrArg Subtype.val hij
      · exfalso; apply hPne.symm; simpa [g] using congrArg Subtype.val hij
      · rfl
    rw [Nat.card_eq_fintype_card]
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ ≤ Fintype.card ↥((ovalZMod2_switchLine : Set _) ∩ ovalZMod2) :=
          Fintype.card_le_of_injective g hginj
  let v₁ : Fin 3 → ZMod 2 := ![0, 0, 1]
  let v₂ : Fin 3 → ZMod 2 := ![1, 1, 1]
  let Q₁ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) v₁ (by decide)
  let Q₂ : ℙ (ZMod 2) (Fin 3 → ZMod 2) := Projectivization.mk (ZMod 2) v₂ (by decide)
  have hQ₁ : Q₁ ∈ ovalZMod2 := (mk_mem_ovalZMod2_iff' (by decide)).mpr (by decide)
  have hQ₂ : Q₂ ∈ ovalZMod2 := (mk_mem_ovalZMod2_iff' (by decide)).mpr (by decide)
  have hQne : Q₁ ≠ Q₂ := fun heq ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) v₁ v₂ _ _).mp heq
    rw [Units.smul_def, units_zmod2_eq_one a, one_smul] at ha
    exact (by decide : v₂ ≠ v₁) ha
  have hQ₁n : Q₁ ∉ ovalZMod2_switchLine := by
    dsimp [Q₁, ovalZMod2_switchLine]
    rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
    decide
  have hQ₂n : Q₂ ∉ ovalZMod2_switchLine := by
    dsimp [Q₂, ovalZMod2_switchLine]
    rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]
    decide
  have hspan : ∀ R_pt : ℙ (ZMod 2) (Fin 3 → ZMod 2), R_pt ∈ ovalZMod2_switchLine →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ ovalZMod2 := by
    intro R_pt hRKl hRsp hRK
    let S := Submodule.span (ZMod 2) ({v₁, v₂} : Set (Fin 3 → ZMod 2))
    have hle : Projectivization.Subspace.span {Q₁, Q₂} ≤ S.projectivization := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert v₁ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂))
    have hR_in_S : R_pt.rep ∈ S := by
      have hmem := hle hRsp
      rw [← Projectivization.mk_rep R_pt, Submodule.mk_mem_projectivization_iff] at hmem
      exact hmem
    have hR_in_Kl : R_pt.rep 2 = 0 := by
      have hmem := hRKl
      rw [← Projectivization.mk_rep R_pt] at hmem
      exact hmem
    have hR_sum : R_pt.rep 0 + R_pt.rep 1 + R_pt.rep 2 = 1 := by
      have hmem := hRK
      rw [← Projectivization.mk_rep R_pt, mk_mem_ovalZMod2_iff'] at hmem
      exact hmem
    have hmem_comb : ∃ a b : ZMod 2, a • v₁ + b • v₂ = R_pt.rep := by
      rw [Submodule.mem_span_pair] at hR_in_S
      exact hR_in_S
    obtain ⟨a, b, hab⟩ := hmem_comb
    have hcomb_contra : ∀ x : Fin 3 → ZMod 2, ∀ a b : ZMod 2,
        a • v₁ + b • v₂ = x → x 2 = 0 → x 0 + x 1 + x 2 = 1 → False := by
      decide
    exact hcomb_contra R_pt.rep a b hab hR_in_Kl hR_sum
  obtain ⟨Γ', dΓ', hgen, hcos, hnon⟩ :=
    propSwitching_dim_three ovalZMod2 hV ht ovalZMod2_switchLine finrank_ovalZMod2_switchLine
      hKl_card hQ₁ hQ₂ hQne hQ₁n hQ₂n hspan
  have hsrg : @SimpleGraph.IsSRGWith (TStarLine ovalZMod2) _ Γ' dΓ' 16 6 2 2 := by
    let _ : DecidableRel Γ'.Adj := dΓ'
    exact isSRGWith_of_areCospectral isSRGWith_lineGraph_ovalZMod2 (by decide) (by decide) hcos
  exact ⟨Γ', dΓ', hgen, hsrg, hnon⟩

end ConcreteWitness

end Papers.arxiv_2204_09355
