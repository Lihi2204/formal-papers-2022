module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06324.Basic
public import Papers.arxiv_2208_06324.FlagGraph
public import PaperLib.Combinatorics.Configuration.CyclicPlane

import PaperLib.Combinatorics.Configuration.MOLS
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Geodeticity and Diameter of Affine and Projective Plane Flag Graphs

This module formalizes Section 3.1 (`Flag(AG_2(q))`) and Section 3.2 (`Flag(PG_2(q))`) of
Asaf Etgar and Nati Linial, *On the Connectivity and Diameter of Geodetic Graphs*
(`arXiv:2208.06324`), together with the resulting prime-power infinite families of 2-connected
geodetic graphs of diameters `5` and `4`.

Using `isGeodetic_iff_forall_verticalGraph_isTree` from `Papers.arxiv_2208_06324.Basic`,
we prove geodeticity and compute the exact diameters directly for **arbitrary** (possibly infinite)
combinatorial affine planes (`[Configuration.AffinePlane P L]`, diameter `5`) and projective
planes (`[Configuration.ProjectivePlane P L]`, diameter `4`), with no finiteness assumptions on
the core theorems.

## Main declarations

* `Papers.arxiv_2208_06324.isTree_verticalGraph_flagGraph_inl_of_hasLines`,
  `Papers.arxiv_2208_06324.dist_flagGraph_inl_le_four`: vertical spanning tree and distance
  bound (`≤ 4`) from any point vertex `Sum.inl p₀` in `flagGraph P L` for any
  `[Configuration.HasLines P L]`.
* `Papers.arxiv_2208_06324.isTree_verticalGraph_flagGraph_inr_affinePlane`,
  `Papers.arxiv_2208_06324.isGeodetic_flagGraph_affinePlane`,
  `Papers.arxiv_2208_06324.ediam_flagGraph_affinePlane`,
  `Papers.arxiv_2208_06324.diam_flagGraph_affinePlane`,
  `Papers.arxiv_2208_06324.flagGraph_affinePlane_isGeodetic_and_diam`: geodeticity and exact
  diameter `5` of `flagGraph P L` for arbitrary (finite or infinite) affine planes.
* `Papers.arxiv_2208_06324.isTree_verticalGraph_flagGraph_inr_projectivePlane`,
  `Papers.arxiv_2208_06324.isGeodetic_flagGraph_projectivePlane`,
  `Papers.arxiv_2208_06324.ediam_flagGraph_projectivePlane`,
  `Papers.arxiv_2208_06324.diam_flagGraph_projectivePlane`,
  `Papers.arxiv_2208_06324.flagGraph_projectivePlane_isVertexConnected_isGeodetic_and_diam`:
  2-connectivity, geodeticity, and exact diameter `4` of `flagGraph P L` for arbitrary
  projective planes.
* `Papers.arxiv_2208_06324.exists_flagGraph_affinePlane_of_isPrimePow`,
  `Papers.arxiv_2208_06324.exists_flagGraph_projectivePlane_of_isPrimePow`,
  `Papers.arxiv_2208_06324.exists_flagGraph_affinePlane_minDegree_ge`,
  `Papers.arxiv_2208_06324.exists_flagGraph_projectivePlane_minDegree_ge`: prime-power infinite
  families of 2-connected geodetic graphs of diameters `5` and `4` with arbitrarily large minimum
  degree (`3 ≤ δ` for affine prime powers `q ≥ 3` and all projective prime powers `q ≥ 2`).
* `Papers.arxiv_2208_06324.zmodTwoAffine_flagGraph_geodetic_and_diam`,
  `Papers.arxiv_2208_06324.fanoCyclic_flagGraph_cubic_geodetic_and_diam`: concrete benchmark
  verifications on `AG(2, 2)` (`ZMod 2 × ZMod 2`) and `PG(2, 2)` (`(ZMod 7, FanoCyclicLine)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.06324`):
* Section 1 & Section 3 overview (`main.tex:51, 80-84, 266-278`): prime-power infinite families of
  geodetic blocks with diameter `5` and `4` and arbitrarily large minimal degree.
* Section 3.1 (`main.tex:291-379`, ):
  `isGeodetic_flagGraph_affinePlane`, `ediam_flagGraph_affinePlane`,
  `diam_flagGraph_affinePlane`, `flagGraph_affinePlane_isGeodetic_and_diam`,
  `degree_flagGraph_affinePlane_inl`, `degree_flagGraph_affinePlane_inr`,
  `exists_flagGraph_affinePlane_of_isPrimePow`.
* Section 3.2 (`main.tex:381-399`) and Section 4 remark (`main.tex:410`):
  `isGeodetic_flagGraph_projectivePlane`, `ediam_flagGraph_projectivePlane`,
  `diam_flagGraph_projectivePlane`,
  `flagGraph_projectivePlane_isVertexConnected_isGeodetic_and_diam`,
  `isRegularOfDegree_flagGraph_projectivePlane`, `exists_flagGraph_projectivePlane_of_isPrimePow`,
  `fanoCyclic_flagGraph_cubic_geodetic_and_diam`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

open SimpleGraph

/-! ### 1. General Level-Function Vertical-Tree Engine -/

section LevelTree

private lemma connected_of_levelFun {V : Type*} {G : SimpleGraph V} (v : V) (d : V → ℕ)
    (hd0 : ∀ x, d x = 0 → x = v)
    (hd_pred : ∀ x, 0 < d x → ∃ u, G.Adj x u ∧ d u + 1 = d x) : G.Connected := by
  have hreach : ∀ n x, d x = n → G.Reachable v x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [hd0 x hx]
    | succ n ih =>
      intro x hx
      obtain ⟨u, hxu, hdu⟩ := hd_pred x (by omega)
      exact (ih u (by omega)).trans hxu.symm.reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    ⟨v, fun x ↦ hreach (d x) x rfl⟩

private lemma level_le_add_walk_length {V : Type*} {G : SimpleGraph V} (d : V → ℕ)
    (hd_adj : ∀ ⦃a b : V⦄, G.Adj a b → d a ≤ d b + 1) :
    ∀ {a b : V} (w : G.Walk a b), d b ≤ d a + w.length
  | _, _, .nil => Nat.le_add_right _ _
  | _, _, .cons hadj w => by
    have ih := level_le_add_walk_length d hd_adj w
    have hstep := hd_adj hadj.symm
    simp only [Walk.length_cons]
    omega

private lemma dist_eq_of_levelFun {V : Type*} {G : SimpleGraph V} (v : V) (d : V → ℕ)
    (hd0 : ∀ x, d x = 0 ↔ x = v)
    (hd_adj : ∀ ⦃a b : V⦄, G.Adj a b → d a ≤ d b + 1)
    (hd_pred : ∀ x, 0 < d x → ∃ u, G.Adj x u ∧ d u + 1 = d x) :
    ∀ x, G.dist v x = d x := by
  have hconn := connected_of_levelFun v d (fun x h ↦ (hd0 x).mp h) hd_pred
  have hdv : d v = 0 := (hd0 v).mpr rfl
  have hle : ∀ n x, d x = n → G.dist v x ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [(hd0 x).mp hx, G.dist_self]
    | succ n ih =>
      intro x hx
      obtain ⟨u, hxu, hdu⟩ := hd_pred x (by omega)
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
      have hwalk := G.dist_le (p.concat hxu.symm)
      rw [Walk.length_concat, hp] at hwalk
      have ihu := ih u (by omega)
      omega
  intro x
  apply le_antisymm (hle (d x) x rfl)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist v x
  have hwalk := level_le_add_walk_length d hd_adj w
  omega

private lemma isTree_verticalGraph_of_levelFun {V : Type*} {G : SimpleGraph V} (v : V)
    (d : V → ℕ) (hd0 : ∀ x, d x = 0 ↔ x = v)
    (hd_adj : ∀ ⦃a b : V⦄, G.Adj a b → d a ≤ d b + 1)
    (hd_eu : ∀ x, 0 < d x → ∃! u, G.Adj x u ∧ d u + 1 = d x) :
    (verticalGraph G v).IsTree := by
  have hd_pred : ∀ x, 0 < d x → ∃ u, G.Adj x u ∧ d u + 1 = d x :=
    fun x hx ↦ (hd_eu x hx).exists
  have hdist := dist_eq_of_levelFun v d hd0 hd_adj hd_pred
  refine ⟨?_, ?_⟩
  · have hreach : ∀ n x, d x = n → (verticalGraph G v).Reachable v x := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [(hd0 x).mp hx]
      | succ n ih =>
        intro x hx
        obtain ⟨u, hxu, hdu⟩ := hd_pred x (by omega)
        have hvadj : (verticalGraph G v).Adj u x :=
          ⟨hxu.symm, Or.inl (by rw [hdist u, hdist x]; exact hdu)⟩
        exact (ih u (by omega)).trans hvadj.reachable
    exact (SimpleGraph.connected_iff_exists_forall_reachable (verticalGraph G v)).mpr
      ⟨v, fun x ↦ hreach (d x) x rfl⟩
  · refine isAcyclic_of_forall_adj_le_eq d fun x u w hxu hxw hu hw ↦ ?_
    rw [verticalGraph_adj, hdist u, hdist x] at hxu
    rw [verticalGraph_adj, hdist w, hdist x] at hxw
    have hxu' : d u + 1 = d x := by rcases hxu.2 with h | h <;> omega
    have hxw' : d w + 1 = d x := by rcases hxw.2 with h | h <;> omega
    exact (hd_eu x (by omega)).unique ⟨hxu.1, hxu'⟩ ⟨hxw.1, hxw'⟩

end LevelTree

/-! ### 2. Shared Point-Rooted Vertical Tree (`v = Sum.inl p₀`) -/

section PointRootLevel

private noncomputable def levelPoint {P L : Type*} [Membership P L] (p₀ : P) :
    FlagVertex P L → ℕ
  | .inl p => by classical exact if p = p₀ then 0 else 3
  | .inr f => by classical exact if f.1.1 = p₀ then 1 else if p₀ ∈ f.1.2 then 2 else 4

private lemma levelPoint_inl {P L : Type*} [Membership P L] (p₀ p : P) :
    levelPoint (L := L) p₀ (.inl p) = by classical exact if p = p₀ then 0 else 3 := rfl

private lemma levelPoint_inr {P L : Type*} [Membership P L] (p₀ : P) (f : Flag P L) :
    levelPoint (L := L) p₀ (.inr f) =
      by classical exact if f.1.1 = p₀ then 1 else if p₀ ∈ f.1.2 then 2 else 4 := rfl

private lemma levelPoint_le_four {P L : Type*} [Membership P L] (p₀ : P) (x : FlagVertex P L) :
    levelPoint (L := L) p₀ x ≤ 4 := by
  classical
  rcases x with p | f
  · rw [levelPoint_inl]; split_ifs <;> decide
  · rw [levelPoint_inr]; split_ifs <;> decide

private lemma levelPoint_eq_zero_iff {P L : Type*} [Membership P L] (p₀ : P)
    (x : FlagVertex P L) : levelPoint (L := L) p₀ x = 0 ↔ x = .inl p₀ := by
  classical
  rcases x with p | f
  · rw [levelPoint_inl]; split_ifs with h <;> simp [h]
  · rw [levelPoint_inr]; split_ifs <;> simp

private lemma levelPoint_adj_le {P L : Type*} [Membership P L] (p₀ : P) :
    ∀ ⦃a b : FlagVertex P L⦄, (flagGraph P L).Adj a b →
      levelPoint p₀ a ≤ levelPoint p₀ b + 1 := by
  classical
  intro a b hab
  rcases a with p | f <;> rcases b with q | g
  · exact False.elim hab
  · rw [flagGraph_adj_inl_inr] at hab
    rw [levelPoint_inl, levelPoint_inr, ← hab]
    split_ifs <;> omega
  · rw [flagGraph_adj_inr_inl] at hab
    rw [levelPoint_inr, levelPoint_inl, hab]
    split_ifs <;> omega
  · rw [flagGraph_adj_inr_inr] at hab
    rcases hab with ⟨hl, -⟩
    rw [levelPoint_inr, levelPoint_inr, hl]
    by_cases hmem : p₀ ∈ g.1.2
    · by_cases hf : f.1.1 = p₀ <;> by_cases hg : g.1.1 = p₀ <;> simp [hmem, hf, hg]
    · have hf : f.1.1 ≠ p₀ := fun h ↦ hmem (hl ▸ h ▸ f.2)
      have hg : g.1.1 ≠ p₀ := fun h ↦ hmem (h ▸ g.2)
      simp [hmem, hf, hg]

private lemma levelPoint_existsUnique_pred {P L : Type*} [Membership P L]
    [Configuration.HasLines P L] (p₀ : P) (x : FlagVertex P L) (hx : 0 < levelPoint p₀ x) :
    ∃! u : FlagVertex P L,
      (flagGraph P L).Adj x u ∧ levelPoint p₀ u + 1 = levelPoint p₀ x := by
  classical
  rcases x with p | f
  · rw [levelPoint_inl] at hx ⊢
    by_cases hp : p = p₀
    · simp [hp] at hx
    · simp only [hp, ↓reduceIte]
      have hp₀p : p₀ ≠ p := Ne.symm hp
      let l := Configuration.HasLines.mkLine (L := L) hp₀p
      have hl : p₀ ∈ l ∧ p ∈ l := Configuration.HasLines.mkLine_ax hp₀p
      refine ⟨.inr (mkFlag p l hl.2), ⟨rfl, ?_⟩, ?_⟩
      · rw [levelPoint_inr]
        simp [hp, hl.1]
      · rintro (q | g) ⟨hadj, hlev⟩
        · exact False.elim hadj
        · rw [flagGraph_adj_inl_inr] at hadj
          rw [levelPoint_inr, ← hadj] at hlev
          simp only [hp, ↓reduceIte] at hlev
          have hmem : p₀ ∈ g.1.2 := by by_contra hnot; simp [hnot] at hlev
          have hlg : g.1.2 = l :=
            Configuration.PartialLinear.eq_of_ne_point hp₀p hmem (hadj ▸ g.2) hl.1 hl.2
          exact congrArg Sum.inr (flag_ext hadj.symm hlg)
  · rw [levelPoint_inr]
    by_cases hf : f.1.1 = p₀
    · simp only [hf, ↓reduceIte]
      refine ⟨.inl p₀, ⟨hf, by rw [levelPoint_inl]; simp⟩, ?_⟩
      intro u ⟨_, hlev⟩
      exact (levelPoint_eq_zero_iff p₀ u).mp (by omega)
    · by_cases hmem : p₀ ∈ f.1.2
      · simp only [hf, ↓reduceIte, hmem]
        refine ⟨.inr (mkFlag p₀ f.1.2 hmem), ⟨⟨rfl, hf⟩, ?_⟩, ?_⟩
        · rw [levelPoint_inr]; simp
        · rintro (q | g) ⟨hadj, hlev⟩
          · rw [levelPoint_inl] at hlev; split_ifs at hlev <;> omega
          · rw [flagGraph_adj_inr_inr] at hadj
            rw [levelPoint_inr] at hlev
            have hg : g.1.1 = p₀ := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hlev
              split_ifs at hlev <;> omega
            exact congrArg Sum.inr (flag_ext hg hadj.1.symm)
      · simp only [hf, ↓reduceIte, hmem]
        refine ⟨.inl f.1.1, ⟨rfl, by rw [levelPoint_inl]; simp [hf]⟩, ?_⟩
        rintro (q | g) ⟨hadj, hlev⟩
        · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl hadj.symm
        · rw [levelPoint_inr] at hlev; split_ifs at hlev <;> omega

/-- For any configuration `(P, L)` with `Configuration.HasLines P L`, the `v`-vertical subgraph of
`flagGraph P L` at any point vertex `v = Sum.inl p₀` is a spanning tree. -/
theorem isTree_verticalGraph_flagGraph_inl_of_hasLines {P L : Type*} [Membership P L]
    [Configuration.HasLines P L] (p₀ : P) :
    (verticalGraph (flagGraph P L) (.inl p₀)).IsTree :=
  isTree_verticalGraph_of_levelFun (.inl p₀) (levelPoint p₀)
    (levelPoint_eq_zero_iff p₀) (levelPoint_adj_le p₀) (levelPoint_existsUnique_pred p₀)

private lemma dist_flagGraph_inl_eq {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    (p₀ : P) (x : FlagVertex P L) :
    (flagGraph P L).dist (.inl p₀) x = levelPoint p₀ x :=
  dist_eq_of_levelFun (.inl p₀) (levelPoint p₀)
    (levelPoint_eq_zero_iff p₀) (levelPoint_adj_le p₀)
    (fun z hz ↦ (levelPoint_existsUnique_pred p₀ z hz).exists) x

/-- Every vertex of `flagGraph P L` lies at distance at most `4` from any point vertex `Sum.inl p₀`
whenever `Configuration.HasLines P L` holds. -/
theorem dist_flagGraph_inl_le_four {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    (p₀ : P) (x : FlagVertex P L) :
    (flagGraph P L).dist (.inl p₀) x ≤ 4 := by
  rw [dist_flagGraph_inl_eq]
  exact levelPoint_le_four p₀ x

end PointRootLevel

/-! ### 3. Flag Graph of an Affine Plane (`isGeodetic` and Diameter `5`) -/

section AffinePlaneGeodetic

private noncomputable def levelFlagAffine {P L : Type*} [Membership P L] (f₀ : Flag P L) :
    FlagVertex P L → ℕ
  | .inl p => by
    classical exact if p = f₀.1.1 then 1 else if p ∈ f₀.1.2 then 2 else 4
  | .inr f => by
    classical exact
      if f.1.2 = f₀.1.2 then (if f.1.1 = f₀.1.1 then 0 else 1)
      else if f.1.1 = f₀.1.1 then 2
      else if f₀.1.1 ∈ f.1.2 ∨ f.1.1 ∈ f₀.1.2 then 3
      else if ¬ Configuration.Parallel P f.1.2 f₀.1.2 then 4
      else 5

private lemma levelFlagAffine_inl {P L : Type*} [Membership P L] (f₀ : Flag P L) (p : P) :
    levelFlagAffine f₀ (.inl p) =
      by classical exact if p = f₀.1.1 then 1 else if p ∈ f₀.1.2 then 2 else 4 := rfl

private lemma levelFlagAffine_inr {P L : Type*} [Membership P L] (f₀ f : Flag P L) :
    levelFlagAffine f₀ (.inr f) = by
      classical exact
        if f.1.2 = f₀.1.2 then (if f.1.1 = f₀.1.1 then 0 else 1)
        else if f.1.1 = f₀.1.1 then 2
        else if f₀.1.1 ∈ f.1.2 ∨ f.1.1 ∈ f₀.1.2 then 3
        else if ¬ Configuration.Parallel P f.1.2 f₀.1.2 then 4
        else 5 := rfl

private lemma levelFlagAffine_le_five {P L : Type*} [Membership P L] (f₀ : Flag P L)
    (x : FlagVertex P L) : levelFlagAffine f₀ x ≤ 5 := by
  classical
  rcases x with p | f
  · rw [levelFlagAffine_inl]; split_ifs <;> decide
  · rw [levelFlagAffine_inr]; split_ifs <;> decide

private lemma levelFlagAffine_eq_zero_iff {P L : Type*} [Membership P L] (f₀ : Flag P L)
    (x : FlagVertex P L) : levelFlagAffine f₀ x = 0 ↔ x = .inr f₀ := by
  classical
  rcases x with p | f
  · rw [levelFlagAffine_inl]; split_ifs <;> simp
  · rw [levelFlagAffine_inr, Sum.inr.injEq]
    by_cases hl : f.1.2 = f₀.1.2 <;> by_cases hp : f.1.1 = f₀.1.1
    · simp [flag_ext hp hl]
    · simp [hl, hp, show f ≠ f₀ from fun h ↦ hp (h ▸ rfl)]
    · simp [hl, hp, show f ≠ f₀ from fun h ↦ hl (h ▸ rfl)]
    · simp only [hl, ↓reduceIte, hp]
      have hne : f ≠ f₀ := fun h ↦ hl (h ▸ rfl)
      simp only [hne, iff_false]
      split_ifs <;> decide

private lemma levelFlagAffine_adj_le {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
    (f₀ : Flag P L) :
    ∀ ⦃a b : FlagVertex P L⦄, (flagGraph P L).Adj a b →
      levelFlagAffine f₀ a ≤ levelFlagAffine f₀ b + 1 := by
  classical
  intro a b hab
  rcases a with p | f <;> rcases b with q | g
  · exact False.elim hab
  · rw [flagGraph_adj_inl_inr] at hab
    rw [levelFlagAffine_inl, levelFlagAffine_inr, ← hab]
    by_cases hpf₀ : p = f₀.1.1
    · simp [hpf₀]
    · by_cases hpl₀ : p ∈ f₀.1.2
      · by_cases hgl₀ : g.1.2 = f₀.1.2 <;> simp [hpf₀, hpl₀, hgl₀]
      · have hgl₀ : g.1.2 ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hab ▸ g.2)
        simp only [hpf₀, ↓reduceIte, hpl₀, hgl₀]
        split_ifs <;> omega
  · rw [flagGraph_adj_inr_inl] at hab
    rw [levelFlagAffine_inr, levelFlagAffine_inl, hab]
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · have hql₀ : q ∈ f₀.1.2 := hfl₀ ▸ hab ▸ f.2
      simp only [hfl₀, ↓reduceIte, hql₀]
      split_ifs <;> omega
    · by_cases hqf₀ : q = f₀.1.1
      · simp [hfl₀, hqf₀]
      · by_cases hql₀ : q ∈ f₀.1.2
        · simp [hfl₀, hqf₀, hql₀]
        · have hle := levelFlagAffine_le_five f₀ (.inr f)
          rw [levelFlagAffine_inr, hab] at hle
          refine le_trans hle ?_
          simp [hqf₀, hql₀]
  · rw [flagGraph_adj_inr_inr] at hab
    rcases hab with ⟨hl, hne⟩
    rw [levelFlagAffine_inr, levelFlagAffine_inr, ← hl]
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · simp only [hfl₀, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hp₀f : f₀.1.1 ∈ f.1.2
      · simp only [hfl₀, ↓reduceIte, hp₀f, true_or]
        split_ifs <;> omega
      · have hfp₀ : f.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (h ▸ f.2)
        have hgp₀ : g.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (hl ▸ h ▸ g.2)
        simp only [hfl₀, ↓reduceIte, hfp₀, hgp₀, hp₀f, false_or]
        by_cases hpar : Configuration.Parallel P f.1.2 f₀.1.2
        · have hfnot : f.1.1 ∉ f₀.1.2 := fun h ↦ hfl₀ (hpar.eq_of_mem f.2 h)
          have hgnot : g.1.1 ∉ f₀.1.2 := fun h ↦ hfl₀ (hpar.eq_of_mem (hl ▸ g.2) h)
          simp only [hfnot, hgnot, ↓reduceIte, hpar, not_true_eq_false]
          omega
        · by_cases hfmem : f.1.1 ∈ f₀.1.2
          · have hgnot : g.1.1 ∉ f₀.1.2 := fun h ↦
              hfl₀ (Configuration.PartialLinear.eq_of_ne_point hne f.2 (hl ▸ g.2) hfmem h)
            simp only [hfmem, hgnot, ↓reduceIte]
            split_ifs; omega
          · split_ifs <;> omega

private lemma levelFlagAffine_existsUnique_pred {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] (f₀ : Flag P L) (x : FlagVertex P L)
    (hx : 0 < levelFlagAffine f₀ x) :
    ∃! u : FlagVertex P L,
      (flagGraph P L).Adj x u ∧ levelFlagAffine f₀ u + 1 = levelFlagAffine f₀ x := by
  classical
  let _ := Configuration.AffinePlane.toHasLines (P := P) (L := L)
  rcases x with p | f
  · rw [levelFlagAffine_inl] at hx ⊢
    by_cases hpp₀ : p = f₀.1.1
    · subst hpp₀
      simp only [↓reduceIte]
      refine ⟨.inr f₀, ⟨rfl, by rw [levelFlagAffine_inr]; simp⟩, ?_⟩
      intro u ⟨_, hlev⟩
      exact (levelFlagAffine_eq_zero_iff f₀ u).mp (by omega)
    · by_cases hpl₀ : p ∈ f₀.1.2
      · simp only [hpp₀, ↓reduceIte, hpl₀]
        refine ⟨.inr (mkFlag p f₀.1.2 hpl₀), ⟨rfl, ?_⟩, ?_⟩
        · rw [levelFlagAffine_inr]; simp [hpp₀]
        · rintro (q | g) ⟨hadj, hlev⟩
          · exact False.elim hadj
          · rw [flagGraph_adj_inl_inr] at hadj
            rw [levelFlagAffine_inr, ← hadj] at hlev
            have hgl₀ : g.1.2 = f₀.1.2 := by
              by_contra hnot
              simp only [hnot, ↓reduceIte, hpp₀] at hlev
              split_ifs at hlev <;> omega
            exact congrArg Sum.inr (flag_ext hadj.symm hgl₀)
      · simp only [hpp₀, ↓reduceIte, hpl₀]
        have hp₀p : f₀.1.1 ≠ p := ne_of_mem_of_not_mem f₀.2 hpl₀
        let l := Configuration.HasLines.mkLine (L := L) hp₀p
        have hl : f₀.1.1 ∈ l ∧ p ∈ l := Configuration.HasLines.mkLine_ax hp₀p
        have hll₀ : l ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hl.2)
        refine ⟨.inr (mkFlag p l hl.2), ⟨rfl, ?_⟩, ?_⟩
        · rw [levelFlagAffine_inr]
          simp [hll₀, hpp₀, hl.1]
        · rintro (q | g) ⟨hadj, hlev⟩
          · exact False.elim hadj
          · rw [flagGraph_adj_inl_inr] at hadj
            rw [levelFlagAffine_inr, ← hadj] at hlev
            have hgl₀ : g.1.2 ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hadj ▸ g.2)
            simp only [hgl₀, ↓reduceIte, hpp₀, hpl₀, or_false] at hlev
            have hp₀g : f₀.1.1 ∈ g.1.2 := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hlev
              split_ifs at hlev <;> omega
            have hgl : g.1.2 = l :=
              Configuration.PartialLinear.eq_of_ne_point hp₀p hp₀g (hadj ▸ g.2) hl.1 hl.2
            exact congrArg Sum.inr (flag_ext hadj.symm hgl)
  · rw [levelFlagAffine_inr] at hx ⊢
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · by_cases hfp₀ : f.1.1 = f₀.1.1
      · simp [hfl₀, hfp₀] at hx
      · simp only [hfl₀, ↓reduceIte, hfp₀]
        refine ⟨.inr f₀, ⟨⟨hfl₀, hfp₀⟩, by rw [levelFlagAffine_inr]; simp⟩, ?_⟩
        intro u ⟨_, hlev⟩
        exact (levelFlagAffine_eq_zero_iff f₀ u).mp (by omega)
    · by_cases hfp₀ : f.1.1 = f₀.1.1
      · simp only [hfl₀, ↓reduceIte, hfp₀]
        refine ⟨.inl f₀.1.1, ⟨hfp₀, by rw [levelFlagAffine_inl]; simp⟩, ?_⟩
        rintro (q | g) ⟨hadj, hlev⟩
        · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl (hadj.symm.trans hfp₀)
        · rw [flagGraph_adj_inr_inr] at hadj
          rw [levelFlagAffine_inr, ← hadj.1] at hlev
          simp only [hfl₀, ↓reduceIte] at hlev
          split_ifs at hlev <;> omega
      · by_cases hp₀f : f₀.1.1 ∈ f.1.2
        · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, true_or]
          have hfnot : f.1.1 ∉ f₀.1.2 := fun h ↦
            hfl₀ (Configuration.PartialLinear.eq_of_ne_point hfp₀ f.2 hp₀f h f₀.2)
          refine ⟨.inr (mkFlag f₀.1.1 f.1.2 hp₀f), ⟨⟨rfl, hfp₀⟩, ?_⟩, ?_⟩
          · rw [levelFlagAffine_inr]; simp [hfl₀]
          · rintro (q | g) ⟨hadj, hlev⟩
            · rw [flagGraph_adj_inr_inl] at hadj
              rw [levelFlagAffine_inl, ← hadj] at hlev
              simp [hfp₀, hfnot] at hlev
            · rw [flagGraph_adj_inr_inr] at hadj
              rw [levelFlagAffine_inr, ← hadj.1] at hlev
              simp only [hfl₀, ↓reduceIte] at hlev
              have hgp₀ : g.1.1 = f₀.1.1 := by
                by_contra hnot
                simp only [hnot, ↓reduceIte] at hlev
                split_ifs at hlev <;> omega
              exact congrArg Sum.inr (flag_ext hgp₀ hadj.1.symm)
        · by_cases hflmem : f.1.1 ∈ f₀.1.2
          · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, hflmem, or_true]
            refine ⟨.inl f.1.1, ⟨rfl, by rw [levelFlagAffine_inl]; simp [hfp₀, hflmem]⟩, ?_⟩
            rintro (q | g) ⟨hadj, hlev⟩
            · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl hadj.symm
            · rw [flagGraph_adj_inr_inr] at hadj
              rw [levelFlagAffine_inr, ← hadj.1] at hlev
              simp only [hfl₀, ↓reduceIte] at hlev
              by_cases hgp₀ : g.1.1 = f₀.1.1
              · exact (hp₀f (hadj.1 ▸ hgp₀ ▸ g.2)).elim
              · simp only [hgp₀, ↓reduceIte] at hlev
                split_ifs at hlev <;> omega
          · by_cases hpar : Configuration.Parallel P f.1.2 f₀.1.2
            · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, hflmem, or_self, hpar, not_true_eq_false]
              refine ⟨.inl f.1.1, ⟨rfl, by rw [levelFlagAffine_inl]; simp [hfp₀, hflmem]⟩, ?_⟩
              rintro (q | g) ⟨hadj, hlev⟩
              · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl hadj.symm
              · rw [flagGraph_adj_inr_inr] at hadj
                rw [levelFlagAffine_inr, ← hadj.1] at hlev
                have hgp₀ : g.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (hadj.1 ▸ h ▸ g.2)
                have hgmem : g.1.1 ∉ f₀.1.2 := fun h ↦
                  hfl₀ (hpar.eq_of_mem (hadj.1 ▸ g.2) h)
                simp only [hfl₀, ↓reduceIte, hgp₀, hp₀f, hgmem, or_self, hpar,
                  not_true_eq_false] at hlev
                omega
            · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, hflmem, or_self, hpar, not_false_eq_true]
              let q := Configuration.AffinePlane.interPoint hpar
              have hqf : q ∈ f.1.2 := Configuration.AffinePlane.interPoint_mem_left hpar
              have hql₀ : q ∈ f₀.1.2 := Configuration.AffinePlane.interPoint_mem_right hpar
              have hqp₀ : q ≠ f₀.1.1 := fun h ↦ hp₀f (h ▸ hqf)
              have hfq : f.1.1 ≠ q := fun h ↦ hflmem (h ▸ hql₀)
              refine ⟨.inr (mkFlag q f.1.2 hqf), ⟨⟨rfl, hfq⟩, ?_⟩, ?_⟩
              · rw [levelFlagAffine_inr]
                simp [hfl₀, hqp₀, hql₀]
              · rintro (r | g) ⟨hadj, hlev⟩
                · rw [flagGraph_adj_inr_inl] at hadj
                  rw [levelFlagAffine_inl] at hlev
                  split_ifs at hlev <;> omega
                · rw [flagGraph_adj_inr_inr] at hadj
                  rw [levelFlagAffine_inr, ← hadj.1] at hlev
                  have hgp₀ : g.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (hadj.1 ▸ h ▸ g.2)
                  simp only [hfl₀, ↓reduceIte, hgp₀, hp₀f, false_or] at hlev
                  have hgmem : g.1.1 ∈ f₀.1.2 := by
                    by_contra hnot
                    simp only [hnot, ↓reduceIte] at hlev
                    split_ifs at hlev; omega
                  have hgq : g.1.1 = q :=
                    (Configuration.AffinePlane.eq_interPoint_iff hpar).mpr
                      ⟨hadj.1 ▸ g.2, hgmem⟩
                  exact congrArg Sum.inr (flag_ext hgq hadj.1.symm)

/-- For any (finite or infinite) affine plane `(P, L)`, the `v`-vertical subgraph of
`flagGraph P L` at any flag vertex `v = Sum.inr f₀` is a spanning tree. -/
theorem isTree_verticalGraph_flagGraph_inr_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] (f₀ : Flag P L) :
    (verticalGraph (flagGraph P L) (.inr f₀)).IsTree :=
  isTree_verticalGraph_of_levelFun (.inr f₀) (levelFlagAffine f₀)
    (levelFlagAffine_eq_zero_iff f₀) (levelFlagAffine_adj_le f₀)
    (levelFlagAffine_existsUnique_pred f₀)

private lemma dist_flagGraph_inr_affinePlane_eq {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] (f₀ : Flag P L) (x : FlagVertex P L) :
    (flagGraph P L).dist (.inr f₀) x = levelFlagAffine f₀ x :=
  dist_eq_of_levelFun (.inr f₀) (levelFlagAffine f₀)
    (levelFlagAffine_eq_zero_iff f₀) (levelFlagAffine_adj_le f₀)
    (fun z hz ↦ (levelFlagAffine_existsUnique_pred f₀ z hz).exists) x

/-- The flag graph of any (finite or infinite) affine plane is geodetic. -/
theorem isGeodetic_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] : (flagGraph P L).IsGeodetic := by
  let _ := Configuration.AffinePlane.toHasLines (P := P) (L := L)
  obtain ⟨p, -⟩ := Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
  have : Nonempty (FlagVertex P L) := ⟨.inl p⟩
  refine (isGeodetic_iff_forall_verticalGraph_isTree (flagGraph P L)).mpr fun v ↦ ?_
  rcases v with p₀ | f₀
  · exact isTree_verticalGraph_flagGraph_inl_of_hasLines p₀
  · exact isTree_verticalGraph_flagGraph_inr_affinePlane f₀

/-- The flag graph of any (finite or infinite) affine plane has extended diameter `5`. -/
@[simp, grind =] theorem ediam_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] : (flagGraph P L).ediam = 5 := by
  let _ := Configuration.AffinePlane.toHasLines (P := P) (L := L)
  have hconn :=
    (isVertexConnected_two_flagGraph_affinePlane (P := P) (L := L)).connected (by decide)
  apply le_antisymm
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    norm_cast
    rcases u with p₀ | f₀
    · exact (dist_flagGraph_inl_le_four p₀ v).trans (by decide)
    · rw [dist_flagGraph_inr_affinePlane_eq]
      exact levelFlagAffine_le_five f₀ v
  · obtain ⟨p₁, p₂, p₃, h₁₂, -, -, hnc⟩ :=
      Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
    let l₀ := Configuration.HasLines.mkLine (L := L) h₁₂
    have hl₀ : p₁ ∈ l₀ ∧ p₂ ∈ l₀ := Configuration.HasLines.mkLine_ax h₁₂
    have hp₃l₀ : p₃ ∉ l₀ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h⟩
    obtain ⟨m, ⟨hp₃m, hpar⟩, -⟩ := Configuration.AffinePlane.existsUnique_parallel p₃ l₀
    have hml₀ : m ≠ l₀ := fun h ↦ hp₃l₀ (h ▸ hp₃m)
    have hpar' : Configuration.Parallel P m l₀ := hpar.symm
    have hp₁m : p₁ ∉ m := fun h ↦ hml₀ (hpar'.eq_of_mem h hl₀.1)
    let f₀ := mkFlag p₁ l₀ hl₀.1
    let f₁ := mkFlag p₃ m hp₃m
    have hdist : (flagGraph P L).dist (.inr f₀) (.inr f₁) = 5 := by
      rw [dist_flagGraph_inr_affinePlane_eq, levelFlagAffine_inr]
      have hp₃p₁ : p₃ ≠ p₁ := ne_of_mem_of_not_mem hp₃m hp₁m
      simp only [f₀, f₁, mkFlag_coe, hml₀, ↓reduceIte, hp₃p₁, hp₁m, hp₃l₀, or_self, hpar',
        not_true_eq_false]
    have hed : (flagGraph P L).edist (.inr f₀) (.inr f₁) = 5 := by
      rw [← (hconn (.inr f₀) (.inr f₁)).coe_dist_eq_edist, hdist]
      rfl
    exact hed ▸ edist_le_ediam

/-- The flag graph of any (finite or infinite) affine plane has `ℕ`-valued diameter `5`. -/
@[simp, grind =] theorem diam_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] : (flagGraph P L).diam = 5 := by
  rw [SimpleGraph.diam, ediam_flagGraph_affinePlane]
  rfl

/-- For any (finite or infinite) affine plane `(P, L)`, `flagGraph P L` is 2-vertex-connected,
geodetic, and of diameter `5`. -/
theorem flagGraph_affinePlane_isGeodetic_and_diam {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] :
    (flagGraph P L).IsVertexConnected 2 ∧ (flagGraph P L).IsGeodetic ∧
      (flagGraph P L).ediam = 5 ∧ (flagGraph P L).diam = 5 :=
  ⟨isVertexConnected_two_flagGraph_affinePlane, isGeodetic_flagGraph_affinePlane,
    ediam_flagGraph_affinePlane, diam_flagGraph_affinePlane⟩

/-- In a finite affine plane of order `q`, every point vertex `Sum.inl p` has degree `q + 1` in
`flagGraph P L`. -/
theorem degree_flagGraph_affinePlane_inl {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite (Configuration.Direction P L)] (p : P)
    [Fintype ((flagGraph P L).neighborSet (.inl p))] :
    (flagGraph P L).degree (.inl p) = Configuration.AffinePlane.order P L + 1 := by
  rw [degree_flagGraph_inl, Configuration.AffinePlane.lineCount_eq p]

/-- In a finite affine plane of order `q`, every flag vertex `Sum.inr f` has degree `q` in
`flagGraph P L`. -/
theorem degree_flagGraph_affinePlane_inr {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite (Configuration.Direction P L)] (f : Flag P L)
    [Fintype ((flagGraph P L).neighborSet (.inr f))] :
    (flagGraph P L).degree (.inr f) = Configuration.AffinePlane.order P L := by
  rw [degree_flagGraph_inr, Configuration.AffinePlane.pointCount_eq f.1.2]

/-- In an affine plane of finite order `q ≥ 3`, every vertex of `flagGraph P L` has at least `3`
neighbors (`Set.encard`). -/
theorem three_le_encard_neighborSet_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite (Configuration.Direction P L)]
    (hq : 3 ≤ Configuration.AffinePlane.order P L) (v : FlagVertex P L) :
    3 ≤ ((flagGraph P L).neighborSet v).encard := by
  rw [← ENat.card_coe_set_eq]
  rcases v with p | f
  · rw [enatCard_neighborSet_flagGraph_inl]
    have : Finite {l : L // p ∈ l} :=
      (Configuration.AffinePlane.instIsTactical (P := P) (L := L)).finite_linesThrough p
    cases nonempty_fintype {l : L // p ∈ l}
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
      Configuration.AffinePlane.lineCount_eq p]
    exact_mod_cast (by omega : 3 ≤ Configuration.AffinePlane.order P L + 1)
  · rw [enatCard_neighborSet_flagGraph_inr]
    have : Finite {q : P // q ∈ f.1.2} :=
      (Configuration.AffinePlane.instIsTactical (P := P) (L := L)).finite_pointsOn f.1.2
    cases nonempty_fintype {q : P // q ∈ f.1.2}
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, ← Configuration.pointCount,
      Configuration.AffinePlane.pointCount_eq f.1.2]
    exact_mod_cast hq

end AffinePlaneGeodetic

/-! ### 4. Flag Graph of a Projective Plane (`isGeodetic` and Diameter `4`) -/

section ProjectivePlaneGeodetic

private noncomputable def levelFlagProj {P L : Type*} [Membership P L] (f₀ : Flag P L) :
    FlagVertex P L → ℕ
  | .inl p => by
    classical exact if p = f₀.1.1 then 1 else if p ∈ f₀.1.2 then 2 else 4
  | .inr f => by
    classical exact
      if f.1.2 = f₀.1.2 then (if f.1.1 = f₀.1.1 then 0 else 1)
      else if f.1.1 = f₀.1.1 then 2
      else if f₀.1.1 ∈ f.1.2 ∨ f.1.1 ∈ f₀.1.2 then 3
      else 4

private lemma levelFlagProj_inl {P L : Type*} [Membership P L] (f₀ : Flag P L) (p : P) :
    levelFlagProj f₀ (.inl p) =
      by classical exact if p = f₀.1.1 then 1 else if p ∈ f₀.1.2 then 2 else 4 := rfl

private lemma levelFlagProj_inr {P L : Type*} [Membership P L] (f₀ f : Flag P L) :
    levelFlagProj f₀ (.inr f) = by
      classical exact
        if f.1.2 = f₀.1.2 then (if f.1.1 = f₀.1.1 then 0 else 1)
        else if f.1.1 = f₀.1.1 then 2
        else if f₀.1.1 ∈ f.1.2 ∨ f.1.1 ∈ f₀.1.2 then 3
        else 4 := rfl

private lemma levelFlagProj_le_four {P L : Type*} [Membership P L] (f₀ : Flag P L)
    (x : FlagVertex P L) : levelFlagProj f₀ x ≤ 4 := by
  classical
  rcases x with p | f
  · rw [levelFlagProj_inl]; split_ifs <;> decide
  · rw [levelFlagProj_inr]; split_ifs <;> decide

private lemma levelFlagProj_eq_zero_iff {P L : Type*} [Membership P L] (f₀ : Flag P L)
    (x : FlagVertex P L) : levelFlagProj f₀ x = 0 ↔ x = .inr f₀ := by
  classical
  rcases x with p | f
  · rw [levelFlagProj_inl]; split_ifs <;> simp
  · rw [levelFlagProj_inr, Sum.inr.injEq]
    by_cases hl : f.1.2 = f₀.1.2 <;> by_cases hp : f.1.1 = f₀.1.1
    · simp [flag_ext hp hl]
    · simp [hl, hp, show f ≠ f₀ from fun h ↦ hp (h ▸ rfl)]
    · simp [hl, hp, show f ≠ f₀ from fun h ↦ hl (h ▸ rfl)]
    · simp only [hl, ↓reduceIte, hp]
      have hne : f ≠ f₀ := fun h ↦ hl (h ▸ rfl)
      simp only [hne, iff_false]
      split_ifs <;> decide

private lemma levelFlagProj_adj_le {P L : Type*} [Membership P L] (f₀ : Flag P L) :
    ∀ ⦃a b : FlagVertex P L⦄, (flagGraph P L).Adj a b →
      levelFlagProj f₀ a ≤ levelFlagProj f₀ b + 1 := by
  classical
  intro a b hab
  rcases a with p | f <;> rcases b with q | g
  · exact False.elim hab
  · rw [flagGraph_adj_inl_inr] at hab
    rw [levelFlagProj_inl, levelFlagProj_inr, ← hab]
    by_cases hpf₀ : p = f₀.1.1
    · simp [hpf₀]
    · by_cases hpl₀ : p ∈ f₀.1.2
      · by_cases hgl₀ : g.1.2 = f₀.1.2 <;> simp [hpf₀, hpl₀, hgl₀]
      · have hgl₀ : g.1.2 ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hab ▸ g.2)
        simp only [hpf₀, ↓reduceIte, hpl₀, hgl₀]
        split_ifs <;> omega
  · rw [flagGraph_adj_inr_inl] at hab
    rw [levelFlagProj_inr, levelFlagProj_inl, hab]
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · have hql₀ : q ∈ f₀.1.2 := hfl₀ ▸ hab ▸ f.2
      simp only [hfl₀, ↓reduceIte, hql₀]
      split_ifs <;> omega
    · by_cases hqf₀ : q = f₀.1.1
      · simp [hfl₀, hqf₀]
      · by_cases hql₀ : q ∈ f₀.1.2
        · simp [hfl₀, hqf₀, hql₀]
        · have hle := levelFlagProj_le_four f₀ (.inr f)
          rw [levelFlagProj_inr, hab] at hle
          refine le_trans hle ?_
          simp [hqf₀, hql₀]
  · rw [flagGraph_adj_inr_inr] at hab
    rcases hab with ⟨hl, -⟩
    rw [levelFlagProj_inr, levelFlagProj_inr, ← hl]
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · simp only [hfl₀, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hp₀f : f₀.1.1 ∈ f.1.2
      · simp only [hfl₀, ↓reduceIte, hp₀f, true_or]
        split_ifs <;> omega
      · have hfp₀ : f.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (h ▸ f.2)
        have hgp₀ : g.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (hl ▸ h ▸ g.2)
        simp only [hfl₀, ↓reduceIte, hfp₀, hgp₀, hp₀f, false_or]
        split_ifs <;> omega

private lemma levelFlagProj_existsUnique_pred {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (f₀ : Flag P L) (x : FlagVertex P L)
    (hx : 0 < levelFlagProj f₀ x) :
    ∃! u : FlagVertex P L,
      (flagGraph P L).Adj x u ∧ levelFlagProj f₀ u + 1 = levelFlagProj f₀ x := by
  classical
  rcases x with p | f
  · rw [levelFlagProj_inl] at hx ⊢
    by_cases hpp₀ : p = f₀.1.1
    · subst hpp₀
      simp only [↓reduceIte]
      refine ⟨.inr f₀, ⟨rfl, by rw [levelFlagProj_inr]; simp⟩, ?_⟩
      intro u ⟨_, hlev⟩
      exact (levelFlagProj_eq_zero_iff f₀ u).mp (by omega)
    · by_cases hpl₀ : p ∈ f₀.1.2
      · simp only [hpp₀, ↓reduceIte, hpl₀]
        refine ⟨.inr (mkFlag p f₀.1.2 hpl₀), ⟨rfl, ?_⟩, ?_⟩
        · rw [levelFlagProj_inr]; simp [hpp₀]
        · rintro (q | g) ⟨hadj, hlev⟩
          · exact False.elim hadj
          · rw [flagGraph_adj_inl_inr] at hadj
            rw [levelFlagProj_inr, ← hadj] at hlev
            have hgl₀ : g.1.2 = f₀.1.2 := by
              by_contra hnot
              simp only [hnot, ↓reduceIte, hpp₀] at hlev
              split_ifs at hlev <;> omega
            exact congrArg Sum.inr (flag_ext hadj.symm hgl₀)
      · simp only [hpp₀, ↓reduceIte, hpl₀]
        have hp₀p : f₀.1.1 ≠ p := ne_of_mem_of_not_mem f₀.2 hpl₀
        let l := Configuration.HasLines.mkLine (L := L) hp₀p
        have hl : f₀.1.1 ∈ l ∧ p ∈ l := Configuration.HasLines.mkLine_ax hp₀p
        have hll₀ : l ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hl.2)
        refine ⟨.inr (mkFlag p l hl.2), ⟨rfl, ?_⟩, ?_⟩
        · rw [levelFlagProj_inr]
          simp [hll₀, hpp₀, hl.1]
        · rintro (q | g) ⟨hadj, hlev⟩
          · exact False.elim hadj
          · rw [flagGraph_adj_inl_inr] at hadj
            rw [levelFlagProj_inr, ← hadj] at hlev
            have hgl₀ : g.1.2 ≠ f₀.1.2 := fun h ↦ hpl₀ (h ▸ hadj ▸ g.2)
            simp only [hgl₀, ↓reduceIte, hpp₀, hpl₀, or_false] at hlev
            have hp₀g : f₀.1.1 ∈ g.1.2 := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hlev
              omega
            have hgl : g.1.2 = l :=
              Configuration.PartialLinear.eq_of_ne_point hp₀p hp₀g (hadj ▸ g.2) hl.1 hl.2
            exact congrArg Sum.inr (flag_ext hadj.symm hgl)
  · rw [levelFlagProj_inr] at hx ⊢
    by_cases hfl₀ : f.1.2 = f₀.1.2
    · by_cases hfp₀ : f.1.1 = f₀.1.1
      · simp [hfl₀, hfp₀] at hx
      · simp only [hfl₀, ↓reduceIte, hfp₀]
        refine ⟨.inr f₀, ⟨⟨hfl₀, hfp₀⟩, by rw [levelFlagProj_inr]; simp⟩, ?_⟩
        intro u ⟨_, hlev⟩
        exact (levelFlagProj_eq_zero_iff f₀ u).mp (by omega)
    · by_cases hfp₀ : f.1.1 = f₀.1.1
      · simp only [hfl₀, ↓reduceIte, hfp₀]
        refine ⟨.inl f₀.1.1, ⟨hfp₀, by rw [levelFlagProj_inl]; simp⟩, ?_⟩
        rintro (q | g) ⟨hadj, hlev⟩
        · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl (hadj.symm.trans hfp₀)
        · rw [flagGraph_adj_inr_inr] at hadj
          rw [levelFlagProj_inr, ← hadj.1] at hlev
          simp only [hfl₀, ↓reduceIte] at hlev
          split_ifs at hlev <;> omega
      · by_cases hp₀f : f₀.1.1 ∈ f.1.2
        · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, true_or]
          have hfnot : f.1.1 ∉ f₀.1.2 := fun h ↦
            hfl₀ (Configuration.PartialLinear.eq_of_ne_point hfp₀ f.2 hp₀f h f₀.2)
          refine ⟨.inr (mkFlag f₀.1.1 f.1.2 hp₀f), ⟨⟨rfl, hfp₀⟩, ?_⟩, ?_⟩
          · rw [levelFlagProj_inr]; simp [hfl₀]
          · rintro (q | g) ⟨hadj, hlev⟩
            · rw [flagGraph_adj_inr_inl] at hadj
              rw [levelFlagProj_inl, ← hadj] at hlev
              simp [hfp₀, hfnot] at hlev
            · rw [flagGraph_adj_inr_inr] at hadj
              rw [levelFlagProj_inr, ← hadj.1] at hlev
              simp only [hfl₀, ↓reduceIte] at hlev
              have hgp₀ : g.1.1 = f₀.1.1 := by
                by_contra hnot
                simp only [hnot, ↓reduceIte] at hlev
                split_ifs at hlev <;> omega
              exact congrArg Sum.inr (flag_ext hgp₀ hadj.1.symm)
        · by_cases hflmem : f.1.1 ∈ f₀.1.2
          · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, hflmem, or_true]
            refine ⟨.inl f.1.1, ⟨rfl, by rw [levelFlagProj_inl]; simp [hfp₀, hflmem]⟩, ?_⟩
            rintro (q | g) ⟨hadj, hlev⟩
            · rw [flagGraph_adj_inr_inl] at hadj; exact congrArg Sum.inl hadj.symm
            · rw [flagGraph_adj_inr_inr] at hadj
              rw [levelFlagProj_inr, ← hadj.1] at hlev
              simp only [hfl₀, ↓reduceIte] at hlev
              by_cases hgp₀ : g.1.1 = f₀.1.1
              · exact (hp₀f (hadj.1 ▸ hgp₀ ▸ g.2)).elim
              · simp only [hgp₀, ↓reduceIte] at hlev
                split_ifs at hlev <;> omega
          · simp only [hfl₀, ↓reduceIte, hfp₀, hp₀f, hflmem, or_self]
            let q := Configuration.HasPoints.mkPoint (P := P) hfl₀
            have hq : q ∈ f.1.2 ∧ q ∈ f₀.1.2 := Configuration.HasPoints.mkPoint_ax hfl₀
            have hqp₀ : q ≠ f₀.1.1 := fun h ↦ hp₀f (h ▸ hq.1)
            have hfq : f.1.1 ≠ q := fun h ↦ hflmem (h ▸ hq.2)
            refine ⟨.inr (mkFlag q f.1.2 hq.1), ⟨⟨rfl, hfq⟩, ?_⟩, ?_⟩
            · rw [levelFlagProj_inr]
              simp [hfl₀, hqp₀, hq.2]
            · rintro (r | g) ⟨hadj, hlev⟩
              · rw [flagGraph_adj_inr_inl] at hadj
                rw [levelFlagProj_inl] at hlev
                split_ifs at hlev <;> omega
              · rw [flagGraph_adj_inr_inr] at hadj
                rw [levelFlagProj_inr, ← hadj.1] at hlev
                have hgp₀ : g.1.1 ≠ f₀.1.1 := fun h ↦ hp₀f (hadj.1 ▸ h ▸ g.2)
                simp only [hfl₀, ↓reduceIte, hgp₀, hp₀f, false_or] at hlev
                have hgmem : g.1.1 ∈ f₀.1.2 := by
                  by_contra hnot
                  simp only [hnot, ↓reduceIte] at hlev
                  omega
                have hgq : g.1.1 = q :=
                  Configuration.PartialLinear.eq_of_ne_line hfl₀ (hadj.1 ▸ g.2) hq.1 hgmem hq.2
                exact congrArg Sum.inr (flag_ext hgq hadj.1.symm)

/-- For any (finite or infinite) projective plane `(P, L)`, the `v`-vertical subgraph of
`flagGraph P L` at any flag vertex `v = Sum.inr f₀` is a spanning tree. -/
theorem isTree_verticalGraph_flagGraph_inr_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (f₀ : Flag P L) :
    (verticalGraph (flagGraph P L) (.inr f₀)).IsTree :=
  isTree_verticalGraph_of_levelFun (.inr f₀) (levelFlagProj f₀)
    (levelFlagProj_eq_zero_iff f₀) (levelFlagProj_adj_le f₀)
    (levelFlagProj_existsUnique_pred f₀)

private lemma dist_flagGraph_inr_projectivePlane_eq {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (f₀ : Flag P L) (x : FlagVertex P L) :
    (flagGraph P L).dist (.inr f₀) x = levelFlagProj f₀ x :=
  dist_eq_of_levelFun (.inr f₀) (levelFlagProj f₀)
    (levelFlagProj_eq_zero_iff f₀) (levelFlagProj_adj_le f₀)
    (fun z hz ↦ (levelFlagProj_existsUnique_pred f₀ z hz).exists) x

/-- The flag graph of any (finite or infinite) projective plane is geodetic. -/
theorem isGeodetic_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (flagGraph P L).IsGeodetic := by
  obtain ⟨p, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have : Nonempty (FlagVertex P L) := ⟨.inl p⟩
  refine (isGeodetic_iff_forall_verticalGraph_isTree (flagGraph P L)).mpr fun v ↦ ?_
  rcases v with p₀ | f₀
  · exact isTree_verticalGraph_flagGraph_inl_of_hasLines p₀
  · exact isTree_verticalGraph_flagGraph_inr_projectivePlane f₀

/-- The flag graph of any (finite or infinite) projective plane has extended diameter `4`. -/
@[simp, grind =] theorem ediam_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (flagGraph P L).ediam = 4 := by
  have hconn :=
    (isVertexConnected_two_flagGraph_projectivePlane (P := P) (L := L)).connected (by decide)
  apply le_antisymm
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    norm_cast
    rcases u with p₀ | f₀
    · exact dist_flagGraph_inl_le_four p₀ v
    · rw [dist_flagGraph_inr_projectivePlane_eq]
      exact levelFlagProj_le_four f₀ v
  · obtain ⟨p₁, p₂, _, _, l₂, _, h₁₂, _, _, h₂₂, -⟩ :=
      Configuration.ProjectivePlane.exists_config (P := P) (L := L)
    let f₀ := mkFlag p₂ l₂ h₂₂
    have hp₁p₂ : p₁ ≠ p₂ := (ne_of_mem_of_not_mem h₂₂ h₁₂).symm
    have hdist : (flagGraph P L).dist (.inr f₀) (.inl p₁) = 4 := by
      rw [dist_flagGraph_inr_projectivePlane_eq, levelFlagProj_inl]
      simp [f₀, hp₁p₂, h₁₂]
    have hed : (flagGraph P L).edist (.inr f₀) (.inl p₁) = 4 := by
      rw [← (hconn (.inr f₀) (.inl p₁)).coe_dist_eq_edist, hdist]
      rfl
    exact hed ▸ edist_le_ediam

/-- The flag graph of any (finite or infinite) projective plane has `ℕ`-valued diameter `4`. -/
@[simp, grind =] theorem diam_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (flagGraph P L).diam = 4 := by
  rw [SimpleGraph.diam, ediam_flagGraph_projectivePlane]
  rfl

/-- For any (finite or infinite) projective plane `(P, L)`, `flagGraph P L` is 2-vertex-connected,
geodetic, and of diameter `4`. -/
theorem flagGraph_projectivePlane_isVertexConnected_isGeodetic_and_diam {P L : Type*}
    [Membership P L] [Configuration.ProjectivePlane P L] :
    (flagGraph P L).IsVertexConnected 2 ∧ (flagGraph P L).IsGeodetic ∧
      (flagGraph P L).ediam = 4 ∧ (flagGraph P L).diam = 4 :=
  ⟨isVertexConnected_two_flagGraph_projectivePlane, isGeodetic_flagGraph_projectivePlane,
    ediam_flagGraph_projectivePlane, diam_flagGraph_projectivePlane⟩

/-- The flag graph of a finite projective plane of order `q` is `(q + 1)`-regular. -/
theorem isRegularOfDegree_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Configuration.ProjectivePlane P L] [(flagGraph P L).LocallyFinite] :
    (flagGraph P L).IsRegularOfDegree (Configuration.ProjectivePlane.order P L + 1) :=
  isRegularOfDegree_flagGraph_of_isSymmetricConfig

/-- Every vertex of `flagGraph P L` for an arbitrary (finite or infinite) projective plane `(P, L)`
has at least `3` neighbors (`Set.encard`). -/
theorem three_le_encard_neighborSet_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (v : FlagVertex P L) :
    3 ≤ ((flagGraph P L).neighborSet v).encard := by
  rw [← ENat.card_coe_set_eq]
  rcases v with p | f
  · rw [enatCard_neighborSet_flagGraph_inl]
    exact Configuration.ProjectivePlane.three_le_enatCard_linesThrough p
  · rw [enatCard_neighborSet_flagGraph_inr]
    exact Configuration.ProjectivePlane.three_le_enatCard_pointsOn f.1.2

end ProjectivePlaneGeodetic

/-! ### 5. Prime-Power Infinite Families of Diameters `5` and `4` -/

section PrimePowerFamilies

/-- For every prime power `q`, the affine flag graph `Flag(AG_2(q))` exists on `q ^ 3 + 2 * q ^ 2`
vertices and is 2-vertex-connected, geodetic, and of diameter `5`, with point vertices of degree
`q + 1` and flag vertices of degree `q` (hence minimum degree at least `3` whenever `3 ≤ q`). -/
theorem exists_flagGraph_affinePlane_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : Fintype (FlagVertex P L)) (_ : Configuration.AffinePlane P L)
      (_ : (flagGraph P L).LocallyFinite),
      Configuration.AffinePlane.order P L = q ∧
      Fintype.card (FlagVertex P L) = q ^ 3 + 2 * q ^ 2 ∧
      (flagGraph P L).IsGeodetic ∧
      (flagGraph P L).IsVertexConnected 2 ∧
      (flagGraph P L).diam = 5 ∧
      (∀ p : P, (flagGraph P L).degree (.inl p) = q + 1) ∧
      (∀ f : Flag P L, (flagGraph P L).degree (.inr f) = q) ∧
      (3 ≤ q → ∀ v : FlagVertex P L, 3 ≤ (flagGraph P L).degree v ∧
        3 ≤ ((flagGraph P L).neighborSet v).encard) := by
  classical
  obtain ⟨p, k, hp, hk, hpe⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨P, L, hMem, hFinP, hFinL, hAff, hOrd⟩ :=
    Configuration.existsFiniteAffinePlane_of_prime_pow hp hk.ne'
  rw [hpe] at hOrd
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Finite (FlagVertex P L) := inferInstance
  let _ : Fintype (FlagVertex P L) := Fintype.ofFinite (FlagVertex P L)
  let _ : (flagGraph P L).LocallyFinite := locallyFiniteFlagGraph P L
  refine ⟨P, L, hMem, inferInstance, inferInstance, inferInstance, hAff, inferInstance, hOrd, ?_,
    isGeodetic_flagGraph_affinePlane, isVertexConnected_two_flagGraph_affinePlane,
    diam_flagGraph_affinePlane, fun p₀ ↦ ?_, fun f ↦ ?_, fun hq3 v ↦ ⟨?_, ?_⟩⟩
  · rw [fintypeCard_flagVertex_affinePlane, hOrd]
  · rw [degree_flagGraph_affinePlane_inl, hOrd]
  · rw [degree_flagGraph_affinePlane_inr, hOrd]
  · rcases v with p₀ | f
    · rw [degree_flagGraph_affinePlane_inl, hOrd]; omega
    · rw [degree_flagGraph_affinePlane_inr, hOrd]; exact hq3
  · exact three_le_encard_neighborSet_flagGraph_affinePlane (hOrd ▸ hq3) v

/-- For every prime power `q`, Singer's cyclic projective plane `(ZMod (q ^ 2 + q + 1), CyclicLine)`
yields `Flag(PG_2(q))` on `(q + 1) ^ 3 + 1` vertices, which is `(q + 1)`-regular (hence minimum
degree `q + 1 ≥ 3`), 2-vertex-connected, geodetic, and of diameter `4`. -/
theorem exists_flagGraph_projectivePlane_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (D : Finset (ZMod (q ^ 2 + q + 1)))
      (_ : Configuration.ProjectivePlane (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)),
      D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 ∧
      Configuration.ProjectivePlane.order (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D) = q ∧
      Fintype.card (FlagVertex (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)) = (q + 1) ^ 3 + 1 ∧
      (flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).IsRegularOfDegree (q + 1) ∧
      (∀ v, 3 ≤ (flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).degree v) ∧
      (∀ v, 3 ≤ ((flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).neighborSet v).encard) ∧
      (flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).IsVertexConnected 2 ∧
      (flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).IsGeodetic ∧
      (flagGraph (ZMod (q ^ 2 + q + 1))
        (Configuration.CyclicLine (q ^ 2 + q + 1) D)).diam = 4 := by
  obtain ⟨D, inst, hD, hOrd⟩ := Configuration.exists_cyclicProjectivePlane_order_eq_of_isPrimePow hq
  have hreg : (flagGraph (ZMod (q ^ 2 + q + 1))
      (Configuration.CyclicLine (q ^ 2 + q + 1) D)).IsRegularOfDegree (q + 1) := by
    have h := isRegularOfDegree_flagGraph_projectivePlane
      (P := ZMod (q ^ 2 + q + 1)) (L := Configuration.CyclicLine (q ^ 2 + q + 1) D)
    rwa [hOrd] at h
  refine ⟨D, inst, hD, hOrd, ?_, hreg, fun v ↦ ?_, fun v ↦ ?_,
    isVertexConnected_two_flagGraph_projectivePlane, isGeodetic_flagGraph_projectivePlane,
    diam_flagGraph_projectivePlane⟩
  · rw [fintypeCard_flagVertex_projectivePlane, hOrd]
  · rw [hreg v]
    have hq2 := hq.two_le
    omega
  · exact three_le_encard_neighborSet_flagGraph_projectivePlane v

/-- For every threshold `m : ℕ`, there exists a finite 2-vertex-connected geodetic graph of
diameter `5` whose vertices all have degree at least `max m 3` (in particular, at least `3` and
arbitrarily large minimal degree). -/
theorem exists_flagGraph_affinePlane_minDegree_ge (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.IsGeodetic ∧ G.IsVertexConnected 2 ∧ G.diam = 5 ∧ ∀ v : V, max m 3 ≤ G.degree v := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max m 3)
  obtain ⟨P, L, _, _, _, _, _, _, _, _, hgeo, hconn, hdiam, hdegP, hdegF, _⟩ :=
    exists_flagGraph_affinePlane_of_isPrimePow hp.isPrimePow
  refine ⟨FlagVertex P L, inferInstance, flagGraph P L, inferInstance, hgeo, hconn, hdiam, ?_⟩
  rintro (p₀ | f)
  · rw [hdegP p₀]; omega
  · rw [hdegF f]; exact hpm

/-- For every threshold `m : ℕ`, there exists a finite regular 2-vertex-connected geodetic graph
of diameter `4` and degree at least `max m 3`. -/
theorem exists_flagGraph_projectivePlane_minDegree_ge (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite) (d : ℕ),
      max m 3 ≤ d ∧ G.IsRegularOfDegree d ∧ G.IsGeodetic ∧ G.IsVertexConnected 2 ∧ G.diam = 4 := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max m 3)
  obtain ⟨D, inst, _, _, _, hreg, _, _, hconn, hgeo, hdiam⟩ :=
    exists_flagGraph_projectivePlane_of_isPrimePow hp.isPrimePow
  exact ⟨FlagVertex (ZMod (p ^ 2 + p + 1)) (Configuration.CyclicLine (p ^ 2 + p + 1) D),
    inferInstance, flagGraph _ _, inferInstance, p + 1, by omega, hreg, hgeo, hconn, hdiam⟩

end PrimePowerFamilies

/-! ### 6. Concrete Benchmark Checks (`AG(2, 2)` and `PG(2, 2)`) -/

section BenchmarkWitnesses

/-- The flag graph of `AG(2, 2)` (`(ZMod 2 × ZMod 2, AffinePlaneLine (ZMod 2))`) has `16`
vertices, is 2-vertex-connected and geodetic, has extended and `ℕ`-valued diameter `5`, and has
neighbor-set cardinalities `3` at points and `2` at flags. -/
theorem zmodTwoAffine_flagGraph_geodetic_and_diam :
    Nat.card (FlagVertex (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))) = 16 ∧
      (flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).IsVertexConnected 2 ∧
      (flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).IsGeodetic ∧
      (flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).ediam = 5 ∧
      (flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).diam = 5 ∧
      (∀ p : ZMod 2 × ZMod 2,
        ((flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).neighborSet
          (.inl p)).encard = 3) ∧
      (∀ f : Flag (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2)),
        ((flagGraph (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))).neighborSet
          (.inr f)).encard = 2) := by
  obtain ⟨hcard, hconn⟩ := zmodTwoAffine_flagGraph_card_and_isVertexConnected
  have hfin : Finite (Configuration.AffinePlaneLine (ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by rw [Configuration.card_lines_coord_zmodTwo]; decide)
  refine ⟨hcard, hconn, isGeodetic_flagGraph_affinePlane, ediam_flagGraph_affinePlane,
    diam_flagGraph_affinePlane, fun p ↦ ?_, fun f ↦ ?_⟩
  · rw [← ENat.card_coe_set_eq, enatCard_neighborSet_flagGraph_inl]
    have : Finite {l : Configuration.AffinePlaneLine (ZMod 2) // p ∈ l} :=
      (Configuration.AffinePlane.instIsTactical (P := ZMod 2 × ZMod 2)
        (L := Configuration.AffinePlaneLine (ZMod 2))).finite_linesThrough p
    cases nonempty_fintype {l : Configuration.AffinePlaneLine (ZMod 2) // p ∈ l}
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, ← Configuration.lineCount,
      Configuration.AffinePlane.lineCount_eq p, Configuration.affineOrder_coord_zmodTwo]
    norm_num
  · rw [← ENat.card_coe_set_eq, enatCard_neighborSet_flagGraph_inr]
    have : Finite {q : ZMod 2 × ZMod 2 // q ∈ f.1.2} :=
      (Configuration.AffinePlane.instIsTactical (P := ZMod 2 × ZMod 2)
        (L := Configuration.AffinePlaneLine (ZMod 2))).finite_pointsOn f.1.2
    cases nonempty_fintype {q : ZMod 2 × ZMod 2 // q ∈ f.1.2}
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, ← Configuration.pointCount,
      Configuration.AffinePlane.pointCount_eq f.1.2, Configuration.affineOrder_coord_zmodTwo]
    norm_num

/-- The flag graph of the Fano plane `PG(2, 2)` (`(ZMod 7, Configuration.FanoCyclicLine)`) is a
cubic (`3`-regular) 2-vertex-connected geodetic graph on `28` vertices with extended and
`ℕ`-valued diameter `4`. -/
theorem fanoCyclic_flagGraph_cubic_geodetic_and_diam :
    Fintype.card (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) = 28 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsRegularOfDegree 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 2 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsGeodetic ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).ediam = 4 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).diam = 4 := by
  obtain ⟨hcard, hreg, hconn⟩ := fanoCyclic_flagGraph_card_regular_and_isVertexConnected
  exact ⟨hcard, hreg, hconn, isGeodetic_flagGraph_projectivePlane,
    ediam_flagGraph_projectivePlane, diam_flagGraph_projectivePlane⟩

end BenchmarkWitnesses

end Papers.arxiv_2208_06324

end
