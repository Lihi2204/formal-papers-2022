module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2207_07532.Defs

/-!
# Structural Decomposition of Graphs with at Least Six Edges

Every finite simple graph $H$ with at least $6$ edges contains a copy of at least one member of the
six-graph family
$$\mathcal{H}_6 = \{C_4,\, P_4,\, I_4,\, S_4,\, P_2 \sqcup P_2,\, P_2 \sqcup K_2 \sqcup K_2\}.$$
Together with isolated-vertex padding of subgraph copies into spanning copies, this structural
lemma reduces polynomial lower bounds on $C(n, H)$ for arbitrary graphs with at least $6$ edges to
lower bounds on the members of $\mathcal{H}_6$ augmented by isolated vertices.

## Main declarations

* `Papers.arxiv_2207_07532.exists_copy_family_six_edges`: any finite simple graph `H` satisfying
  `6 ≤ H.edgeFinset.card` contains a copy of `cycleGraph 4`, `pathGraph 5`, `matchingGraph 4`,
  `starGraph (0 : Fin 5)`, `pathGraph 3 ⊕g pathGraph 3`, or `pathGraph 3 ⊕g matchingGraph 2`.
* `Papers.arxiv_2207_07532.exists_copy_family_six_edges_of_ncard`: `Set.ncard` formulation of
  `exists_copy_family_six_edges` assuming only `[Finite W]`.
* `Papers.arxiv_2207_07532.pathGraphThreeSumMatchingGraphTwoIso`: graph isomorphism identifying
  `pathGraph 3 ⊕g matchingGraph 2` with the iterated disjoint sum
  `(pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g (⊤ : SimpleGraph (Fin 2))`.
* `Papers.arxiv_2207_07532.exists_bijective_copy_sum_bot_of_copy`: extends any copy `φ : F.Copy H`
  between finite graphs to a vertex-bijective copy of `F ⊕g (⊥ : SimpleGraph (Fin r))` into `H`.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_of_copy_sum_bot`: transfers uniform
  asymptotic $\Omega(n^\alpha)$ lower bounds on `localRainbowNumber` for isolated-vertex extensions
  `F ⊕g (⊥ : SimpleGraph (Fin r))` along an arbitrary copy `φ : F.Copy H`.

## Source correspondence

Formalizes Lemma 5.1 and the isolated-vertex reduction used at the end of
Section 5 of Cheng and Xu, *Local Rainbow Colorings for Various Graphs*,
`arXiv:2207.07532` (`main.tex`, lines 424–436 and 454).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section SumIsoAndIsolatedExtension

/-- Graph isomorphism identifying `pathGraph 3 ⊕g matchingGraph 2` with the iterated disjoint sum
`(pathGraph 3 ⊕g ⊤) ⊕g ⊤` representing $P_2 \sqcup K_2 \sqcup K_2$. -/
def pathGraphThreeSumMatchingGraphTwoIso :
    (pathGraph 3 ⊕g matchingGraph 2) ≃g
      ((pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  (Iso.sumCongr Iso.refl matchingGraphTwoIso).trans Iso.sumAssoc.symm

@[simp]
lemma pathGraphThreeSumMatchingGraphTwoIso_apply_inl (u : Fin 3) :
    pathGraphThreeSumMatchingGraphTwoIso (.inl u) = .inl (.inl u) :=
  rfl

@[simp]
lemma pathGraphThreeSumMatchingGraphTwoIso_symm_apply_inl_inl (u : Fin 3) :
    pathGraphThreeSumMatchingGraphTwoIso.symm (.inl (.inl u)) = .inl u :=
  rfl

@[simp]
lemma pathGraphThreeSumMatchingGraphTwoIso_symm_apply_inl_inr (a : Fin 2) :
    pathGraphThreeSumMatchingGraphTwoIso.symm (.inl (.inr a)) = .inr (0, a) :=
  rfl

@[simp]
lemma pathGraphThreeSumMatchingGraphTwoIso_symm_apply_inr (a : Fin 2) :
    pathGraphThreeSumMatchingGraphTwoIso.symm (.inr a) = .inr (1, a) :=
  rfl

/-- Any copy `φ : F.Copy H` between finite simple graphs extends to a vertex-bijective copy of
`F ⊕g (⊥ : SimpleGraph (Fin r))` into `H` by mapping `Fin r` onto the vertices outside the range
of `φ`. -/
theorem exists_bijective_copy_sum_bot_of_copy {V W : Type*} [Finite V] [Finite W]
    {F : SimpleGraph V} {H : SimpleGraph W} (φ : F.Copy H) :
    ∃ (r : ℕ) (ψ : (F ⊕g (⊥ : SimpleGraph (Fin r))).Copy H), Function.Bijective ψ := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  classical
  let S : Finset W := Finset.univ.image φ
  let T : Finset W := Finset.univ \ S
  let e : Fin T.card ≃ {w : W // w ∈ T} := T.equivFin.symm
  let g : V ⊕ Fin T.card → W := Sum.elim φ fun i ↦ (e i).1
  have hg_inj : Function.Injective g := by
    rintro (v₁ | i₁) (v₂ | i₂) h
    · exact congrArg Sum.inl (φ.injective h)
    · exfalso
      have hmem : (e i₂).1 ∈ S := by
        simpa [g, S] using ⟨v₁, h⟩
      exact (Finset.mem_sdiff.mp (e i₂).2).2 hmem
    · exfalso
      have hmem : (e i₁).1 ∈ S := by
        simpa [g, S] using ⟨v₂, h.symm⟩
      exact (Finset.mem_sdiff.mp (e i₁).2).2 hmem
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))
  have hg_surj : Function.Surjective g := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨.inl v, rfl⟩
    · have hwT : w ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      refine ⟨.inr (e.symm ⟨w, hwT⟩), ?_⟩
      simp [g]
  let hom : (F ⊕g (⊥ : SimpleGraph (Fin T.card))) →g H :=
    { toFun := g
      map_rel' := by
        rintro (u₁ | i₁) (u₂ | i₂) hadj
        · exact φ.toHom.map_rel (sum_adj_inl.mp hadj)
        · simp at hadj
        · simp at hadj
        · simp at hadj }
  exact ⟨T.card, ⟨hom, hg_inj⟩, hg_inj, hg_surj⟩

/-- If a finite graph `H` contains a copy of a nonempty finite graph `F` and every isolated-vertex
extension `F ⊕g (⊥ : SimpleGraph (Fin r))` satisfies an asymptotic $\Omega(n^\alpha)$ lower bound
on `localRainbowNumber`, then `H` satisfies the same asymptotic lower bound. -/
theorem isBigO_rpow_localRainbowNumber_of_copy_sum_bot {V W : Type*} [Finite V] [Nonempty V]
    [Finite W] {F : SimpleGraph V} {H : SimpleGraph W} (φ : F.Copy H) {α : ℝ}
    (h : ∀ r : ℕ,
      (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
        (fun n : ℕ ↦ (localRainbowNumber n (F ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H : ℝ)) := by
  have : Nonempty W := ⟨φ (Classical.arbitrary V)⟩
  obtain ⟨r, ψ, hbij⟩ := exists_bijective_copy_sum_bot_of_copy φ
  exact isBigO_rpow_localRainbowNumber_of_bijective_copy ψ hbij (h r)

end SumIsoAndIsolatedExtension

section CopyConstructors

private def copySum {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (φ₁ : G₁.Copy H) (φ₂ : G₂.Copy H)
    (hdisj : ∀ x y, φ₁ x ≠ φ₂ y) : (G₁ ⊕g G₂).Copy H where
  toHom :=
    { toFun := Sum.elim φ₁ φ₂
      map_rel' := by
        rintro (u | u) (v | v) h
        · exact φ₁.toHom.map_rel (sum_adj_inl.mp h)
        · simp at h
        · simp at h
        · exact φ₂.toHom.map_rel (sum_adj_inr.mp h) }
  injective' := by
    rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (φ₁.injective h)
    · exact (hdisj u v h).elim
    · exact (hdisj v u h.symm).elim
    · exact congrArg Sum.inr (φ₂.injective h)

private lemma copySum_inl {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (φ₁ : G₁.Copy H) (φ₂ : G₂.Copy H) (hdisj : ∀ x y, φ₁ x ≠ φ₂ y) (x : V₁) :
    copySum φ₁ φ₂ hdisj (.inl x) = φ₁ x :=
  rfl

private lemma copySum_inr {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (φ₁ : G₁.Copy H) (φ₂ : G₂.Copy H) (hdisj : ∀ x y, φ₁ x ≠ φ₂ y) (y : V₂) :
    copySum φ₁ φ₂ hdisj (.inr y) = φ₂ y :=
  rfl

private def copyPathGraphThree {W : Type*} {H : SimpleGraph W} {v a b : W}
    (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b) : (pathGraph 3).Copy H where
  toHom :=
    { toFun := ![a, v, b]
      map_rel' := by
        intro i j hij
        rw [pathGraph_adj] at hij
        fin_cases i <;> fin_cases j <;> simp_all [hva.symm, hvb.symm] }
  injective' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.symm, hva.ne, hva.ne.symm, hvb.ne, hvb.ne.symm]

private lemma copyPathGraphThree_mem {W : Type*} [DecidableEq W] {H : SimpleGraph W} {v a b : W}
    (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b) (i : Fin 3) :
    copyPathGraphThree hab hva hvb i ∈ ({v, a, b} : Finset W) := by
  change (![a, v, b] : Fin 3 → W) i ∈ ({v, a, b} : Finset W)
  fin_cases i <;> simp

private def copyMatchingGraphOne {W : Type*} {H : SimpleGraph W} {x y : W}
    (hxy : H.Adj x y) : (matchingGraph 1).Copy H where
  toHom :=
    { toFun := fun p ↦ if p.2 = 0 then x else y
      map_rel' := by
        rintro ⟨i, a⟩ ⟨j, b⟩ hadj
        rw [matchingGraph_adj] at hadj
        fin_cases i
        fin_cases j
        fin_cases a <;> fin_cases b <;> simp_all [hxy.symm] }
  injective' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    fin_cases i
    fin_cases j
    fin_cases a <;> fin_cases b <;> simp_all [hxy.ne, hxy.ne.symm]

private lemma copyMatchingGraphOne_mem {W : Type*} [DecidableEq W] {H : SimpleGraph W} {x y : W}
    (hxy : H.Adj x y) (p : Fin 1 × Fin 2) :
    copyMatchingGraphOne hxy p ∈ ({x, y} : Finset W) := by
  rcases p with ⟨i, a⟩
  change (if a = 0 then x else y) ∈ ({x, y} : Finset W)
  fin_cases a <;> simp

private lemma nonempty_copy_cycleGraph_four {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    Nonempty ((cycleGraph 4).Copy H) := by
  let f : Fin 4 → W
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  have hmap : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → H.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hab
    · exact absurd hij (by decide)
    · exact hda.symm
    · exact hab.symm
    · exact absurd hij (by decide)
    · exact hbc
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact hbc.symm
    · exact absurd hij (by decide)
    · exact hcd
    · exact hda
    · exact absurd hij (by decide)
    · exact hcd.symm
    · exact absurd hij (by decide)
  refine ⟨{
    toHom := { toFun := f, map_rel' := hmap }
    injective' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [f, hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hcd.ne, hcd.ne.symm,
          hda.ne, hda.ne.symm, hac.symm, hbd.symm] }⟩

private lemma nonempty_copy_pathGraph_five {W : Type*} {H : SimpleGraph W} {a b c d e : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hde : H.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    Nonempty ((pathGraph 5).Copy H) := by
  refine ⟨{
    toHom :=
      { toFun := ![a, b, c, d, e]
        map_rel' := by
          intro i j hij
          rw [pathGraph_adj] at hij
          fin_cases i <;> fin_cases j <;>
            simp_all [hab.symm, hbc.symm, hcd.symm, hde.symm] }
    injective' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hcd.ne, hcd.ne.symm,
          hde.ne, hde.ne.symm, hac.symm, had.symm, hae.symm,
          hbd.symm, hbe.symm, hce.symm] }⟩

private lemma nonempty_copy_starGraph_of_four_le_degree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v : W} (hv : 4 ≤ H.degree v) :
    Nonempty ((starGraph (0 : Fin 5)).Copy H) := by
  classical
  rw [← H.card_neighborFinset_eq_degree v] at hv
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.le_card_iff_exists_subset_card.mp hv
  let f : Fin 5 → W := Fin.cases v fun i ↦ (s.equivFin.symm (i.cast hs_card.symm)).1
  have hf_adj : ∀ i : Fin 4, H.Adj v (f i.succ) := by
    intro i
    exact H.mem_neighborFinset v _ |>.mp (hs_sub (s.equivFin.symm (i.cast hs_card.symm)).2)
  refine ⟨{
    toHom :=
      { toFun := f
        map_rel' := by
          intro x y hxy
          rw [starGraph_adj] at hxy
          rcases hxy with ⟨hne, rfl | rfl⟩
          · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j _ ↦ hf_adj j) y hne
          · refine Fin.cases (fun h ↦ (h rfl).elim) (fun i _ ↦ (hf_adj i).symm) x hne.symm }
    injective' := by
      intro x y
      refine Fin.cases ?_ (fun i ↦ ?_) x
      · refine Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_) y
        exact ((hf_adj j).ne h).elim
      · refine Fin.cases (fun h ↦ ((hf_adj i).ne h.symm).elim) (fun j h ↦ ?_) y
        have heq := s.equivFin.symm.injective (Subtype.ext h)
        exact congrArg Fin.succ (Fin.cast_injective hs_card.symm heq) }⟩

private lemma nonempty_copy_matchingGraph_of_forall_degree_le_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {t : ℕ}
    (hdeg : ∀ v : W, H.degree v ≤ 1) (ht : t ≤ H.edgeFinset.card) :
    Nonempty ((matchingGraph t).Copy H) := by
  classical
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.le_card_iff_exists_subset_card.mp ht
  let e : Fin t → {x : Sym2 W // x ∈ s} := fun i ↦ s.equivFin.symm (i.cast hs_card.symm)
  have he_inj : Function.Injective e := fun i j hij ↦
    Fin.cast_injective hs_card.symm (s.equivFin.symm.injective hij)
  have hex : ∀ i : Fin t, ∃ p : W × W, s(p.1, p.2) = (e i).1 ∧ H.Adj p.1 p.2 := by
    intro i
    rcases e i with ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl, H.mem_edgeFinset.mp (hs_sub hx)⟩
  choose p hp_eq hp_adj using hex
  let f : Fin t × Fin 2 → W := fun x ↦ if x.2 = 0 then (p x.1).1 else (p x.1).2
  let g : Fin t × Fin 2 → W := fun x ↦ if x.2 = 0 then (p x.1).2 else (p x.1).1
  have hfg_adj : ∀ x : Fin t × Fin 2, H.Adj (f x) (g x) := by
    rintro ⟨i, a⟩
    fin_cases a
    · exact hp_adj i
    · exact (hp_adj i).symm
  have hfg_edge : ∀ x : Fin t × Fin 2, s(f x, g x) = (e x.1).1 := by
    rintro ⟨i, a⟩
    fin_cases a
    · exact hp_eq i
    · exact Sym2.eq_swap.trans (hp_eq i)
  refine ⟨{
    toHom :=
      { toFun := f
        map_rel' := by
          rintro ⟨i, a⟩ ⟨j, b⟩ hadj
          rw [matchingGraph_adj] at hadj
          rcases hadj with ⟨rfl, hab⟩
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · exact hp_adj i
          · exact (hp_adj i).symm
          · exact (hab rfl).elim }
    injective' := by
      intro x y hfx
      change f x = f y at hfx
      have hgx_mem : g x ∈ H.neighborFinset (f x) := (H.mem_neighborFinset _ _).mpr (hfg_adj x)
      have hgy_mem : g y ∈ H.neighborFinset (f x) := by
        rw [hfx]
        exact (H.mem_neighborFinset _ _).mpr (hfg_adj y)
      have hcard_le : (H.neighborFinset (f x)).card ≤ 1 := by
        rw [H.card_neighborFinset_eq_degree]
        exact hdeg (f x)
      have hgx_eq : g x = g y := Finset.card_le_one.mp hcard_le (g x) hgx_mem (g y) hgy_mem
      have hedge_eq : (e x.1).1 = (e y.1).1 := by
        rw [← hfg_edge x, ← hfg_edge y, hfx, hgx_eq]
      have hx1 : x.1 = y.1 := he_inj (Subtype.ext hedge_eq)
      rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      dsimp only at hx1
      subst hx1
      fin_cases a <;> fin_cases b
      · rfl
      · exact ((hp_adj i).ne hfx).elim
      · exact ((hp_adj i).ne hfx.symm).elim
      · rfl }⟩

private lemma copy_of_p2_and_two_disjoint_edges {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {v a b : W} (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b)
    (hcard : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e}.card) :
    Nonempty ((pathGraph 3 ⊕g pathGraph 3).Copy H) ∨
      Nonempty ((pathGraph 3 ⊕g matchingGraph 2).Copy H) := by
  have hlt : 1 < {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e}.card := by omega
  obtain ⟨e₁, e₂, he₁, he₂, he_ne⟩ := Finset.one_lt_card_iff.mp hlt
  simp only [Finset.mem_filter, mem_edgeFinset] at he₁ he₂
  rcases he₁ with ⟨he₁_mem, hv₁, ha₁, hb₁⟩
  rcases he₂ with ⟨he₂_mem, hv₂, ha₂, hb₂⟩
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      rw [mem_edgeSet] at he₁_mem he₂_mem
      simp only [Sym2.mem_iff, not_or] at hv₁ ha₁ hb₁ hv₂ ha₂ hb₂
      have hnot_S : ∀ w ∈ ({x₁, y₁, x₂, y₂} : Finset W), w ∉ ({v, a, b} : Finset W) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl | rfl <;> tauto
      let φ₁ := copyPathGraphThree hab hva hvb
      by_cases hdisj : Disjoint ({x₁, y₁} : Finset W) {x₂, y₂}
      · right
        let ψ_edges := copySum (copyMatchingGraphOne he₁_mem) (copyMatchingGraphOne he₂_mem)
          fun p q hpq ↦ by
            have hp := copyMatchingGraphOne_mem he₁_mem p
            have hq := copyMatchingGraphOne_mem he₂_mem q
            rw [hpq] at hp
            exact Finset.disjoint_left.mp hdisj hp hq
        let φ₂ : (matchingGraph 2).Copy H := ψ_edges.comp (matchingGraphAddIso 1 1).toCopy
        refine ⟨copySum φ₁ φ₂ fun i p hip ↦ ?_⟩
        have hi := copyPathGraphThree_mem hab hva hvb i
        have hp : φ₂ p ∈ ({x₁, y₁, x₂, y₂} : Finset W) := by
          change ψ_edges (matchingGraphAddIso 1 1 p) ∈ ({x₁, y₁, x₂, y₂} : Finset W)
          cases hm : matchingGraphAddIso 1 1 p with
          | inl q =>
            rw [copySum_inl]
            have hq := copyMatchingGraphOne_mem he₁_mem q
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with hq | hq <;> simp [hq]
          | inr q =>
            rw [copySum_inr]
            have hq := copyMatchingGraphOne_mem he₂_mem q
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with hq | hq <;> simp [hq]
        rw [hip] at hi
        exact hnot_S _ hp hi
      · left
        obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp hdisj
        have hex₁ : ∃ z₁ ∈ ({x₁, y₁} : Finset W), H.Adj u z₁ ∧ s(x₁, y₁) = s(u, z₁) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁
          rcases hu₁ with rfl | rfl
          · exact ⟨y₁, by simp, he₁_mem, rfl⟩
          · exact ⟨x₁, by simp, he₁_mem.symm, Sym2.eq_swap⟩
        have hex₂ : ∃ z₂ ∈ ({x₂, y₂} : Finset W), H.Adj u z₂ ∧ s(x₂, y₂) = s(u, z₂) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂
          rcases hu₂ with rfl | rfl
          · exact ⟨y₂, by simp, he₂_mem, rfl⟩
          · exact ⟨x₂, by simp, he₂_mem.symm, Sym2.eq_swap⟩
        obtain ⟨z₁, hz₁_mem, huz₁, hs₁⟩ := hex₁
        obtain ⟨z₂, hz₂_mem, huz₂, hs₂⟩ := hex₂
        have hz_ne : z₁ ≠ z₂ := by
          intro hzeq
          apply he_ne
          rw [hs₁, hs₂, hzeq]
        let φ₂ := copyPathGraphThree hz_ne huz₁ huz₂
        refine ⟨copySum φ₁ φ₂ fun i j hij ↦ ?_⟩
        have hi := copyPathGraphThree_mem hab hva hvb i
        have hj := copyPathGraphThree_mem hz_ne huz₁ huz₂ j
        have hj_four : φ₂ j ∈ ({x₁, y₁, x₂, y₂} : Finset W) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj hu₁ hz₁_mem hz₂_mem ⊢
          rcases hj with hj | hj | hj <;> rw [hj] <;> tauto
        rw [hij] at hi
        exact hnot_S _ hj_four hi

end CopyConstructors

section SixEdgesMain

private lemma false_of_deg_three_ext_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 6 ≤ H.edgeFinset.card)
    (hc4 : ¬ Nonempty ((cycleGraph 4).Copy H))
    (hp4 : ¬ Nonempty ((pathGraph 5).Copy H))
    (hpp : ¬ Nonempty ((pathGraph 3 ⊕g pathGraph 3).Copy H))
    (hpm : ¬ Nonempty ((pathGraph 3 ⊕g matchingGraph 2).Copy H))
    {v a b c x : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hneigh_v : H.neighborFinset v = {a, b, c})
    (hx_out : x ∉ ({v, a, b, c} : Finset W))
    (hax : H.Adj a x) : False := by
  have hva : H.Adj v a := (H.mem_neighborFinset v a).mp (by simp [hneigh_v])
  have hvb : H.Adj v b := (H.mem_neighborFinset v b).mp (by simp [hneigh_v])
  have hvc : H.Adj v c := (H.mem_neighborFinset v c).mp (by simp [hneigh_v])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_out
  rcases hx_out with ⟨hxv, hxa, hxb, hxc⟩
  have hleaf_no_adj :
      ∀ {w w' : W}, H.Adj v w → H.Adj v w' → a ≠ w → a ≠ w' → w ≠ w' → x ≠ w → x ≠ w' →
        ∀ y : W, y ≠ v → ¬ H.Adj w y := by
    intro w w' hvw hvw' haw haw' hww' hxw hxw' y hyv hwy
    by_cases hya : y = a
    · subst hya
      exact hp4 (nonempty_copy_pathGraph_five hax.symm hwy.symm hvw.symm hvw'
        hxw hxv hxw' hva.ne.symm haw' hww')
    · by_cases hyw' : y = w'
      · subst hyw'
        exact hp4 (nonempty_copy_pathGraph_five hax.symm hva.symm hvw hwy
          hxv hxw hxw' haw haw' hvw'.ne)
      · by_cases hyx : y = x
        · subst hyx
          exact hc4 (nonempty_copy_cycleGraph_four hva hax hwy.symm hvw.symm (Ne.symm hxv) haw)
        · exact hp4 (nonempty_copy_pathGraph_five hax.symm hva.symm hvw hwy
            hxv hxw (Ne.symm hyx) haw (Ne.symm hya) hyv.symm)
  have hb_only_v : ∀ y : W, y ≠ v → ¬ H.Adj b y :=
    hleaf_no_adj hvb hvc hab hac hbc hxb hxc
  have hc_only_v : ∀ y : W, y ≠ v → ¬ H.Adj c y :=
    hleaf_no_adj hvc hvb hac hab hbc.symm hxc hxb
  have hsub :
      {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e)} ⊆
        ({s(v, a), s(v, b), s(v, c), s(a, x)} : Finset (Sym2 W)) := by
    intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    rcases he with ⟨he_adj, hmem⟩
    push Not at hmem
    have hu_cases : v ∈ e ∨ a ∈ e ∨ b ∈ e ∨ c ∈ e ∨ x ∈ e := by tauto
    have hadj_mem :
        ∀ u : W, (v = u ∨ a = u ∨ b = u ∨ c = u ∨ x = u) → u ∈ e →
          e ∈ ({s(v, a), s(v, b), s(v, c), s(a, x)} : Finset (Sym2 W)) := by
      intro u hu hue
      obtain ⟨y, rfl⟩ : ∃ y : W, e = s(u, y) := by
        induction e using Sym2.ind with
        | _ p q =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨q, rfl⟩
          · exact ⟨p, Sym2.eq_swap⟩
      rw [mem_edgeSet] at he_adj
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · have hy : y ∈ H.neighborFinset v := (H.mem_neighborFinset v y).mpr he_adj
        rw [hneigh_v] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> simp
      · by_cases hyv : y = v
        · subst hyv
          simp [Sym2.eq_swap]
        · by_cases hyx : y = x
          · subst hyx
            simp
          · exfalso
            have hyb : y ≠ b := fun h ↦ hb_only_v a hva.ne.symm (h ▸ he_adj.symm)
            have hyc : y ≠ c := fun h ↦ hc_only_v a hva.ne.symm (h ▸ he_adj.symm)
            refine hpp ⟨copySum (copyPathGraphThree hbc hvb hvc)
              (copyPathGraphThree hyx he_adj hax) fun i j hij ↦ ?_⟩
            have hi := copyPathGraphThree_mem hbc hvb hvc i
            have hj := copyPathGraphThree_mem hyx he_adj hax j
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hj with hj | hj | hj <;> rw [hj] at hij <;> rw [hij] at hi
            · rcases hi with h | h | h
              · exact hva.ne h.symm
              · exact hab h
              · exact hac h
            · rcases hi with h | h | h
              · exact hyv h
              · exact hyb h
              · exact hyc h
            · rcases hi with h | h | h
              · exact hxv h
              · exact hxb h
              · exact hxc h
      · by_cases hyv : y = v
        · subst hyv
          simp [Sym2.eq_swap]
        · exact (hb_only_v y hyv he_adj).elim
      · by_cases hyv : y = v
        · subst hyv
          simp [Sym2.eq_swap]
        · exact (hc_only_v y hyv he_adj).elim
      · by_cases hya : y = a
        · subst hya
          simp [Sym2.eq_swap]
        · exfalso
          have hyv : y ≠ v := by
            intro h
            subst y
            have hx_in : x ∈ H.neighborFinset v := (H.mem_neighborFinset v x).mpr he_adj.symm
            rw [hneigh_v] at hx_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            tauto
          have hyb : y ≠ b := fun h ↦ hb_only_v x hxv (h ▸ he_adj.symm)
          exact hp4 (nonempty_copy_pathGraph_five hvb.symm hva hax he_adj
            hab.symm (Ne.symm hxb) hyb.symm (Ne.symm hxv) hyv.symm (Ne.symm hya))
    rcases hu_cases with h | h | h | h | h
    · exact hadj_mem v (Or.inl rfl) h
    · exact hadj_mem a (Or.inr (Or.inl rfl)) h
    · exact hadj_mem b (Or.inr (Or.inr (Or.inl rfl))) h
    · exact hadj_mem c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
    · exact hadj_mem x (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  have hbad_le :
      {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e)}.card ≤ 4 := by
    calc {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e)}.card
        ≤ ({s(v, a), s(v, b), s(v, c), s(a, x)} : Finset (Sym2 W)).card :=
          Finset.card_le_card hsub
      _ ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
          refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
          exact Finset.card_le_two
  have hpart :=
    H.edgeFinset.card_filter_add_card_filter_not
      (fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e)
  have hgood_ge : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e}.card := by
    omega
  have hgood_sub :
      {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ x ∉ e} ⊆
        {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e} := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    tauto
  have htwo : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e}.card :=
    hgood_ge.trans (Finset.card_le_card hgood_sub)
  rcases copy_of_p2_and_two_disjoint_edges hab hva hvb htwo with h | h
  · exact hpp h
  · exact hpm h

/-- Every finite simple graph `H` with at least `6` edges contains a copy of at least one member
of the six-graph family $\mathcal{H}_6$: `cycleGraph 4` ($C_4$), `pathGraph 5` ($P_4$),
`matchingGraph 4` ($I_4$), `starGraph (0 : Fin 5)` ($S_4$), `pathGraph 3 ⊕g pathGraph 3`
($P_2 \sqcup P_2$), or `pathGraph 3 ⊕g matchingGraph 2` ($P_2 \sqcup K_2 \sqcup K_2$). -/
theorem exists_copy_family_six_edges {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hcard : 6 ≤ H.edgeFinset.card) :
    Nonempty ((cycleGraph 4).Copy H) ∨
    Nonempty ((pathGraph 5).Copy H) ∨
    Nonempty ((matchingGraph 4).Copy H) ∨
    Nonempty ((starGraph (0 : Fin 5)).Copy H) ∨
    Nonempty ((pathGraph 3 ⊕g pathGraph 3).Copy H) ∨
    Nonempty ((pathGraph 3 ⊕g matchingGraph 2).Copy H) := by
  classical
  by_contra hall
  simp only [not_or] at hall
  rcases hall with ⟨hc4, hp4, hi4, hs4, hpp, hpm⟩
  by_cases hdeg1 : ∀ v : W, H.degree v ≤ 1
  · exact hi4 (nonempty_copy_matchingGraph_of_forall_degree_le_one hdeg1 (by omega))
  push Not at hdeg1
  have hdeg3 : ∀ u : W, H.degree u ≤ 3 := by
    intro u
    by_contra hgt
    push Not at hgt
    exact hs4 (nonempty_copy_starGraph_of_four_le_degree hgt)
  by_cases hex3 : ∃ v : W, H.degree v = 3
  · obtain ⟨v, hv3⟩ := hex3
    rw [← H.card_neighborFinset_eq_degree v] at hv3
    obtain ⟨a, b, c, hab, hac, hbc, hneigh_v⟩ := Finset.card_eq_three.mp hv3
    have hva : H.Adj v a := (H.mem_neighborFinset v a).mp (by simp [hneigh_v])
    have hvb : H.Adj v b := (H.mem_neighborFinset v b).mp (by simp [hneigh_v])
    have hvc : H.Adj v c := (H.mem_neighborFinset v c).mp (by simp [hneigh_v])
    by_cases hext : ∃ u ∈ ({a, b, c} : Finset W), ∃ x : W,
        x ∉ ({v, a, b, c} : Finset W) ∧ H.Adj u x
    · obtain ⟨u, hu_mem, x, hx_out, hux⟩ := hext
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exact false_of_deg_three_ext_neighbor hcard hc4 hp4 hpp hpm
          hab hac hbc hneigh_v hx_out hux
      · have hneigh_v' : H.neighborFinset v = {u, a, c} := by
          rw [hneigh_v]
          ext z
          simp [or_left_comm]
        have hx_out' : x ∉ ({v, u, a, c} : Finset W) := by
          simpa [Finset.mem_insert, Finset.mem_singleton, or_left_comm] using hx_out
        exact false_of_deg_three_ext_neighbor hcard hc4 hp4 hpp hpm
          hab.symm hbc hac hneigh_v' hx_out' hux
      · have hneigh_v' : H.neighborFinset v = {u, a, b} := by
          rw [hneigh_v]
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hx_out' : x ∉ ({v, u, a, b} : Finset W) := by
          intro h
          apply hx_out
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          tauto
        exact false_of_deg_three_ext_neighbor hcard hc4 hp4 hpp hpm
          hac.symm hbc.symm hab hneigh_v' hx_out' hux
    · push Not at hext
      have hno_two_tri :
          ¬(H.Adj a b ∧ H.Adj b c) ∧ ¬(H.Adj a b ∧ H.Adj a c) ∧ ¬(H.Adj b c ∧ H.Adj a c) := by
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hab_adj, hbc_adj⟩
          exact hc4 (nonempty_copy_cycleGraph_four hva hab_adj hbc_adj hvc.symm hvb.ne hac)
        · rintro ⟨hab_adj, hac_adj⟩
          exact hc4 (nonempty_copy_cycleGraph_four hvb hab_adj.symm hac_adj hvc.symm hva.ne hbc)
        · rintro ⟨hbc_adj, hac_adj⟩
          exact hc4 (nonempty_copy_cycleGraph_four
            hvb hbc_adj hac_adj.symm hva.symm hvc.ne hab.symm)
      have hsub_comp :
          {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e)} ⊆
            ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 W)) ∪
              ({s(a, b), s(b, c), s(a, c)} ∩ H.edgeFinset) := by
        intro e he
        simp only [Finset.mem_filter, mem_edgeFinset] at he
        rcases he with ⟨he_adj, hmem⟩
        push Not at hmem
        have hu_cases : v ∈ e ∨ a ∈ e ∨ b ∈ e ∨ c ∈ e := by tauto
        have hadj_in :
            ∀ u : W, (v = u ∨ a = u ∨ b = u ∨ c = u) → u ∈ e →
              e ∈ ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 W)) ∪
                ({s(a, b), s(b, c), s(a, c)} ∩ H.edgeFinset) := by
          intro u hu hue
          obtain ⟨y, rfl⟩ : ∃ y : W, e = s(u, y) := by
            induction e using Sym2.ind with
            | _ p q =>
              rcases Sym2.mem_iff.mp hue with rfl | rfl
              · exact ⟨q, rfl⟩
              · exact ⟨p, Sym2.eq_swap⟩
          have he_fin : s(u, y) ∈ H.edgeFinset := H.mem_edgeFinset.mpr he_adj
          rw [mem_edgeSet] at he_adj
          rcases hu with rfl | rfl | rfl | rfl
          · have hy : y ∈ H.neighborFinset v := (H.mem_neighborFinset v y).mpr he_adj
            rw [hneigh_v] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy_in : y ∈ ({v, a, b, c} : Finset W) := by
              by_contra hy_out
              exact hext a (by simp) y hy_out he_adj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl | rfl | rfl
            · simp [Sym2.eq_swap]
            · exact (he_adj.ne rfl).elim
            · simp [he_fin]
            · simp [he_fin]
          · have hy_in : y ∈ ({v, a, b, c} : Finset W) := by
              by_contra hy_out
              exact hext b (by simp) y hy_out he_adj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl | rfl | rfl
            · simp [Sym2.eq_swap]
            · simp [Sym2.eq_swap, he_fin]
            · exact (he_adj.ne rfl).elim
            · simp [he_fin]
          · have hy_in : y ∈ ({v, a, b, c} : Finset W) := by
              by_contra hy_out
              exact hext c (by simp) y hy_out he_adj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl | rfl | rfl
            · simp [Sym2.eq_swap]
            · simp [Sym2.eq_swap, he_fin]
            · simp [Sym2.eq_swap, he_fin]
            · exact (he_adj.ne rfl).elim
        rcases hu_cases with h | h | h | h
        · exact hadj_in v (Or.inl rfl) h
        · exact hadj_in a (Or.inr (Or.inl rfl)) h
        · exact hadj_in b (Or.inr (Or.inr (Or.inl rfl))) h
        · exact hadj_in c (Or.inr (Or.inr (Or.inr rfl))) h
      have htri_le : (({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 W)) ∩ H.edgeFinset).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_edgeFinset]
          at he₁ he₂
        rcases he₁ with ⟨rfl | rfl | rfl, h₁⟩ <;> rcases he₂ with ⟨rfl | rfl | rfl, h₂⟩
        · rfl
        · exact (hno_two_tri.1 ⟨h₁, h₂⟩).elim
        · exact (hno_two_tri.2.1 ⟨h₁, h₂⟩).elim
        · exact (hno_two_tri.1 ⟨h₂, h₁⟩).elim
        · rfl
        · exact (hno_two_tri.2.2 ⟨h₁, h₂⟩).elim
        · exact (hno_two_tri.2.1 ⟨h₂, h₁⟩).elim
        · exact (hno_two_tri.2.2 ⟨h₂, h₁⟩).elim
        · rfl
      have hbad_le :
          {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e)}.card ≤ 4 := by
        calc {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e)}.card
            ≤ (({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 W)) ∪
                ({s(a, b), s(b, c), s(a, c)} ∩ H.edgeFinset)).card :=
              Finset.card_le_card hsub_comp
          _ ≤ ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 W)).card +
                (({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 W)) ∩ H.edgeFinset).card :=
              Finset.card_union_le _ _
          _ ≤ 3 + 1 := Nat.add_le_add Finset.card_le_three htri_le
      have hpart :=
        H.edgeFinset.card_filter_add_card_filter_not
          (fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e)
      have hgood_ge : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e}.card := by omega
      have hgood_sub :
          {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e ∧ c ∉ e} ⊆
            {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e} := by
        intro e he
        simp only [Finset.mem_filter] at he ⊢
        tauto
      have htwo : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e}.card :=
        hgood_ge.trans (Finset.card_le_card hgood_sub)
      rcases copy_of_p2_and_two_disjoint_edges hab hva hvb htwo with h | h
      · exact hpp h
      · exact hpm h
  · push Not at hex3
    have hdeg2 : ∀ u : W, H.degree u ≤ 2 := fun u ↦ by
      have h1 := hdeg3 u
      have h2 := hex3 u
      omega
    obtain ⟨v, hv_gt1⟩ := hdeg1
    rw [← H.card_neighborFinset_eq_degree v] at hv_gt1
    obtain ⟨a, b, ha_mem, hb_mem, hab⟩ := Finset.one_lt_card_iff.mp hv_gt1
    have hva : H.Adj v a := (H.mem_neighborFinset v a).mp ha_mem
    have hvb : H.Adj v b := (H.mem_neighborFinset v b).mp hb_mem
    have hsub_deg2 :
        {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e)} ⊆
          H.incidenceFinset v ∪ (H.incidenceFinset a).erase s(v, a) ∪
            (H.incidenceFinset b).erase s(v, b) := by
      intro e he
      simp only [Finset.mem_filter] at he
      rcases he with ⟨he_mem, hmem⟩
      push Not at hmem
      have hcases : v ∈ e ∨ a ∈ e ∨ b ∈ e := by tauto
      simp only [Finset.mem_union, Finset.mem_erase, H.incidenceFinset_eq_filter,
        Finset.mem_filter]
      by_cases hva_eq : e = s(v, a)
      · subst hva_eq
        left; left
        exact ⟨he_mem, Sym2.mem_mk_left v a⟩
      · by_cases hvb_eq : e = s(v, b)
        · subst hvb_eq
          left; left
          exact ⟨he_mem, Sym2.mem_mk_left v b⟩
        · rcases hcases with hv_in | ha_in | hb_in
          · left; left
            exact ⟨he_mem, hv_in⟩
          · left; right
            exact ⟨hva_eq, he_mem, ha_in⟩
          · right
            exact ⟨hvb_eq, he_mem, hb_in⟩
    have hva_inc_a : s(v, a) ∈ H.incidenceFinset a := by
      rw [H.incidenceFinset_eq_filter, Finset.mem_filter]
      exact ⟨H.mem_edgeFinset.mpr hva, Sym2.mem_mk_right v a⟩
    have hvb_inc_b : s(v, b) ∈ H.incidenceFinset b := by
      rw [H.incidenceFinset_eq_filter, Finset.mem_filter]
      exact ⟨H.mem_edgeFinset.mpr hvb, Sym2.mem_mk_right v b⟩
    have hcard_va : ((H.incidenceFinset a).erase s(v, a)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hva_inc_a, H.card_incidenceFinset_eq_degree]
      have ha2 := hdeg2 a
      omega
    have hcard_vb : ((H.incidenceFinset b).erase s(v, b)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hvb_inc_b, H.card_incidenceFinset_eq_degree]
      have hb2 := hdeg2 b
      omega
    have hbad_le : {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e)}.card ≤ 4 := by
      calc {e ∈ H.edgeFinset | ¬(v ∉ e ∧ a ∉ e ∧ b ∉ e)}.card
          ≤ (H.incidenceFinset v ∪ (H.incidenceFinset a).erase s(v, a) ∪
              (H.incidenceFinset b).erase s(v, b)).card :=
            Finset.card_le_card hsub_deg2
        _ ≤ (H.incidenceFinset v ∪ (H.incidenceFinset a).erase s(v, a)).card +
              ((H.incidenceFinset b).erase s(v, b)).card :=
            Finset.card_union_le _ _
        _ ≤ (H.incidenceFinset v).card + ((H.incidenceFinset a).erase s(v, a)).card +
              ((H.incidenceFinset b).erase s(v, b)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 2 + 1 + 1 := by
            rw [H.card_incidenceFinset_eq_degree]
            have hv2 := hdeg2 v
            omega
    have hpart :=
      H.edgeFinset.card_filter_add_card_filter_not
        (fun e ↦ v ∉ e ∧ a ∉ e ∧ b ∉ e)
    have htwo : 2 ≤ {e ∈ H.edgeFinset | v ∉ e ∧ a ∉ e ∧ b ∉ e}.card := by omega
    rcases copy_of_p2_and_two_disjoint_edges hab hva hvb htwo with h | h
    · exact hpp h
    · exact hpm h

/-- `Set.ncard` formulation of `exists_copy_family_six_edges`: every finite simple graph `H` with
`6 ≤ H.edgeSet.ncard` contains a copy of `cycleGraph 4`, `pathGraph 5`, `matchingGraph 4`,
`starGraph (0 : Fin 5)`, `pathGraph 3 ⊕g pathGraph 3`, or `pathGraph 3 ⊕g matchingGraph 2`. -/
theorem exists_copy_family_six_edges_of_ncard {W : Type*} [Finite W] {H : SimpleGraph W}
    (hcard : 6 ≤ H.edgeSet.ncard) :
    Nonempty ((cycleGraph 4).Copy H) ∨
    Nonempty ((pathGraph 5).Copy H) ∨
    Nonempty ((matchingGraph 4).Copy H) ∨
    Nonempty ((starGraph (0 : Fin 5)).Copy H) ∨
    Nonempty ((pathGraph 3 ⊕g pathGraph 3).Copy H) ∨
    Nonempty ((pathGraph 3 ⊕g matchingGraph 2).Copy H) := by
  cases nonempty_fintype W
  classical
  apply exists_copy_family_six_edges
  rwa [← H.coe_edgeFinset, Set.ncard_coe_finset] at hcard

end SixEdgesMain

end Papers.arxiv_2207_07532
