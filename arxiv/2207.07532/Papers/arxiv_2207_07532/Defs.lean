module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Local Rainbow Colorings: Core Definitions and Basic API

This file defines the matching graph $I_t$, Alon and Ben-Eliezer's local rainbow coloring
condition, and the local rainbow number $C(n, H)$, together with monotonicity, invariance,
asymptotic $\Omega(n^\alpha)$ bridge lemmas, and small exact values.

## Main declarations

* `Papers.arxiv_2207_07532.matchingGraph`: the matching graph $I_t$ of $t$ vertex-disjoint edges
  on `Fin t × Fin 2`, with cardinality of edges and disjoint-sum isomorphisms
  (`Papers.arxiv_2207_07532.card_edgeFinset_matchingGraph`,
  `Papers.arxiv_2207_07532.matchingGraphOneIso`,
  `Papers.arxiv_2207_07532.matchingGraphAddIso`,
  `Papers.arxiv_2207_07532.matchingGraphTwoIso`).
* `Papers.arxiv_2207_07532.IsLocalRainbowColoring`: predicate stating that a family of $n$ edge
  colorings of $K_n$ induces a rainbow copy of $H$ from at least one vertex of every copy of $H$ in
  $K_n$.
* `Papers.arxiv_2207_07532.HasLocalRainbowColoring`: existence of a local rainbow $k$-coloring
  of $K_n$ for $H$.
* `Papers.arxiv_2207_07532.localRainbowNumber`: the local rainbow number $C(n, H)$, defined as
  the least $k \in \mathbb{N}$ admitting a local rainbow $k$-coloring of $K_n$ for $H$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_of_scaled`,
  `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber`: asymptotic bridge lemmas deriving
  $n^\alpha = O(C(n, H))$ from finite non-existence bounds.
* `Papers.arxiv_2207_07532.localRainbowNumber_top_fin_two`,
  `Papers.arxiv_2207_07532.localRainbowNumber_pathGraph_three_three`: non-vacuity sanity checks
  evaluating $C(n, K_2) = 1$ for $n \ge 2$ and $C(3, P_2) = 2$.

## Source correspondence

Formalizes the definitions of $C(n, H)$, the matching graph $I_t$, and the same-vertex-set
subgraph monotonicity property from Cheng and Xu, *Local Rainbow Colorings for Various Graphs*,
`arXiv:2207.07532` (`main.tex`, Abstract, Section 1, and
Section ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section MatchingGraph

/-- The matching graph $I_t$ consisting of $t$ pairwise vertex-disjoint edges on
`Fin t × Fin 2`, where `(i, a)` and `(j, b)` are adjacent iff `i = j` and `a ≠ b`. -/
def matchingGraph (t : ℕ) : SimpleGraph (Fin t × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Decidability of adjacency in `matchingGraph t`. -/
instance instDecidableRelMatchingGraphAdj (t : ℕ) : DecidableRel (matchingGraph t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

@[simp, grind =]
lemma matchingGraph_adj {t : ℕ} {u v : Fin t × Fin 2} :
    (matchingGraph t).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 :=
  Iff.rfl

/-- Unfolding lemma for the adjacency relation of `matchingGraph t`. -/
lemma matchingGraph_def (t : ℕ) :
    (matchingGraph t).Adj = fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2 :=
  rfl

/-- The matching graph `matchingGraph t` has exactly `t` edges. -/
theorem card_edgeFinset_matchingGraph (t : ℕ) : (matchingGraph t).edgeFinset.card = t := by
  have hmem :
      (matchingGraph t).edgeFinset =
        Finset.univ.image (fun i : Fin t ↦ s((i, (0 : Fin 2)), (i, (1 : Fin 2)))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, matchingGraph_adj, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨u.1, ?_⟩
        rcases u with ⟨i, a⟩
        rcases v with ⟨j, b⟩
        dsimp only at h1 h2
        subst h1
        fin_cases a <;> fin_cases b
        · exact (h2 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h2 rfl).elim
      · rintro ⟨i, hi⟩
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [hmem, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.fst h

/-- Graph isomorphism between the single-edge matching `matchingGraph 1` and the complete graph
on `Fin 2`. -/
def matchingGraphOneIso : matchingGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun u := u.2
  invFun b := (0, b)
  left_inv u := by
    rcases u with ⟨i, b⟩
    fin_cases i
    rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp [Subsingleton.elim u.1 v.1]

@[simp]
lemma matchingGraphOneIso_apply (u : Fin 1 × Fin 2) : matchingGraphOneIso u = u.2 :=
  rfl

@[simp]
lemma matchingGraphOneIso_symm_apply (b : Fin 2) : matchingGraphOneIso.symm b = (0, b) :=
  rfl

/-- Graph isomorphism decomposing `matchingGraph (s + t)` as the disjoint sum of
`matchingGraph s` and `matchingGraph t`. -/
def matchingGraphAddIso (s t : ℕ) :
    matchingGraph (s + t) ≃g (matchingGraph s ⊕g matchingGraph t) where
  toEquiv :=
    (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin 2))).trans
      (Equiv.sumProdDistrib (Fin s) (Fin t) (Fin 2))
  map_rel_iff' {u v} := by
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    change (matchingGraph s ⊕g matchingGraph t).Adj
        (Equiv.sumProdDistrib (Fin s) (Fin t) (Fin 2) (finSumFinEquiv.symm i, a))
        (Equiv.sumProdDistrib (Fin s) (Fin t) (Fin 2) (finSumFinEquiv.symm j, b)) ↔
      i = j ∧ a ≠ b
    cases hi : finSumFinEquiv.symm i with
    | inl i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' =>
        have hij : i' = j' ↔ i = j := by
          constructor
          · intro h
            subst h
            exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
          · intro h
            subst h
            exact Sum.inl.inj (hi.symm.trans hj)
        simp [hij]
      | inr j' =>
        have hne : i ≠ j := by
          intro h
          subst h
          exact Sum.inl_ne_inr (hi.symm.trans hj)
        simp [hne]
    | inr i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' =>
        have hne : i ≠ j := by
          intro h
          subst h
          exact Sum.inr_ne_inl (hi.symm.trans hj)
        simp [hne]
      | inr j' =>
        have hij : i' = j' ↔ i = j := by
          constructor
          · intro h
            subst h
            exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
          · intro h
            subst h
            exact Sum.inr.inj (hi.symm.trans hj)
        simp [hij]

@[simp]
lemma matchingGraphAddIso_symm_inl (s t : ℕ) (u : Fin s × Fin 2) :
    (matchingGraphAddIso s t).symm (.inl u) = (Fin.castAdd t u.1, u.2) := by
  rfl

@[simp]
lemma matchingGraphAddIso_symm_inr (s t : ℕ) (v : Fin t × Fin 2) :
    (matchingGraphAddIso s t).symm (.inr v) = (Fin.natAdd s v.1, v.2) := by
  rfl

@[simp]
lemma matchingGraphAddIso_apply_castAdd (s t : ℕ) (i : Fin s) (a : Fin 2) :
    matchingGraphAddIso s t (Fin.castAdd t i, a) = .inl (i, a) := by
  simpa using (matchingGraphAddIso s t).apply_symm_apply (.inl (i, a))

@[simp]
lemma matchingGraphAddIso_apply_natAdd (s t : ℕ) (j : Fin t) (a : Fin 2) :
    matchingGraphAddIso s t (Fin.natAdd s j, a) = .inr (j, a) := by
  simpa using (matchingGraphAddIso s t).apply_symm_apply (.inr (j, a))

/-- Graph isomorphism between `matchingGraph 2` and the disjoint sum of two copies of the
complete graph on `Fin 2`. -/
def matchingGraphTwoIso :
    matchingGraph 2 ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  (matchingGraphAddIso 1 1).trans (Iso.sumCongr matchingGraphOneIso matchingGraphOneIso)

end MatchingGraph

section LocalRainbowColoring

/-- A family `f` of `n` edge labelings of the complete graph on `Fin n` with colors in `K` is a
local rainbow coloring for `H` if for every copy `T` of `H` in `K_n`, at least one vertex `T w`
of the copy assigns distinct colors to all edges of `T`. -/
def IsLocalRainbowColoring {W K : Type*} (n : ℕ) (H : SimpleGraph W)
    (f : Fin n → TopEdgeLabeling (Fin n) K) : Prop :=
  ∀ T : H.Copy (⊤ : SimpleGraph (Fin n)),
    ∃ w : W, Function.Injective (EdgeLabeling.pullback (f (T w)) T.toHom)

/-- Definitional unfolding of `IsLocalRainbowColoring`. -/
lemma isLocalRainbowColoring_def {W K : Type*} (n : ℕ) (H : SimpleGraph W)
    (f : Fin n → TopEdgeLabeling (Fin n) K) :
    IsLocalRainbowColoring n H f =
      ∀ T : H.Copy (⊤ : SimpleGraph (Fin n)),
        ∃ w : W, Function.Injective (EdgeLabeling.pullback (f (T w)) T.toHom) :=
  rfl

@[simp, grind =]
lemma isLocalRainbowColoring_iff {W K : Type*} (n : ℕ) (H : SimpleGraph W)
    (f : Fin n → TopEdgeLabeling (Fin n) K) :
    IsLocalRainbowColoring n H f ↔
      ∀ T : H.Copy (⊤ : SimpleGraph (Fin n)),
        ∃ w : W, Function.Injective (EdgeLabeling.pullback (f (T w)) T.toHom) :=
  Iff.rfl

/-- To refute `IsLocalRainbowColoring n H f`, it suffices to exhibit a copy `T` of `H` in `K_n`
such that for every vertex `w` of `H`, the coloring `f (T w)` assigns the same color to two
distinct edges of `T`. -/
lemma not_isLocalRainbowColoring_of_copy {W K : Type*} {n : ℕ} {H : SimpleGraph W}
    {f : Fin n → TopEdgeLabeling (Fin n) K} (T : H.Copy (⊤ : SimpleGraph (Fin n)))
    (h : ∀ w : W, ∃ e₁ e₂ : H.edgeSet,
      e₁ ≠ e₂ ∧ f (T w) (T.mapEdgeSet e₁) = f (T w) (T.mapEdgeSet e₂)) :
    ¬ IsLocalRainbowColoring n H f := by
  intro hf
  obtain ⟨w, hw⟩ := hf T
  obtain ⟨e₁, e₂, hne, heq⟩ := h w
  exact hne (hw heq)

/-- Vertex-level criterion refuting `IsLocalRainbowColoring n H f`: given a copy `T` of `H` in
`K_n`, if for every vertex `w` of `H` there exist two distinct edges `s(a, b)` and `s(c, d)` of
`H` receiving the same color under `f (T w)`, then `f` is not a local rainbow coloring. -/
lemma not_isLocalRainbowColoring_of_copy_adj {W K : Type*} {n : ℕ} {H : SimpleGraph W}
    {f : Fin n → TopEdgeLabeling (Fin n) K} (T : H.Copy (⊤ : SimpleGraph (Fin n)))
    (h : ∀ w : W, ∃ a b c d : W, ∃ hab : H.Adj a b, ∃ hcd : H.Adj c d,
      s(a, b) ≠ s(c, d) ∧
      (f (T w)).get (T a) (T b) (T.toHom.map_adj hab) =
        (f (T w)).get (T c) (T d) (T.toHom.map_adj hcd)) :
    ¬ IsLocalRainbowColoring n H f := by
  refine not_isLocalRainbowColoring_of_copy T fun w ↦ ?_
  obtain ⟨a, b, c, d, hab, hcd, hne, heq⟩ := h w
  exact ⟨⟨s(a, b), hab⟩, ⟨s(c, d), hcd⟩, fun hsub ↦ hne (congrArg Subtype.val hsub), heq⟩

/-- Existence of a local rainbow `k`-coloring of `K_n` for a graph `H`. -/
def HasLocalRainbowColoring {W : Type*} (n : ℕ) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ f : Fin n → TopEdgeLabeling (Fin n) (Fin k), IsLocalRainbowColoring n H f

/-- Definitional unfolding of `HasLocalRainbowColoring`. -/
lemma hasLocalRainbowColoring_def {W : Type*} (n : ℕ) (H : SimpleGraph W) (k : ℕ) :
    HasLocalRainbowColoring n H k =
      ∃ f : Fin n → TopEdgeLabeling (Fin n) (Fin k), IsLocalRainbowColoring n H f :=
  rfl

@[simp, grind =]
lemma hasLocalRainbowColoring_iff {W : Type*} (n : ℕ) (H : SimpleGraph W) (k : ℕ) :
    HasLocalRainbowColoring n H k ↔
      ∃ f : Fin n → TopEdgeLabeling (Fin n) (Fin k), IsLocalRainbowColoring n H f :=
  Iff.rfl

/-- Increasing the number of available colors preserves existence of a local rainbow coloring. -/
theorem HasLocalRainbowColoring.mono_colors {W : Type*} {n k₁ k₂ : ℕ} {H : SimpleGraph W}
    (hk : k₁ ≤ k₂) (h : HasLocalRainbowColoring n H k₁) :
    HasLocalRainbowColoring n H k₂ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun v ↦ (f v).compRight (Fin.castLE hk), fun T ↦ ?_⟩
  obtain ⟨w, hw⟩ := hf T
  refine ⟨w, fun e₁ e₂ heq ↦ hw (Fin.castLE_injective hk heq)⟩

/-- Restricting a local rainbow `k`-coloring of `K_{n₂}` to `K_{n₁}` (for `n₁ ≤ n₂`) yields a
local rainbow `k`-coloring of `K_{n₁}`. -/
theorem HasLocalRainbowColoring.mono_vertices {W : Type*} {n₁ n₂ k : ℕ} {H : SimpleGraph W}
    (hn : n₁ ≤ n₂) (h : HasLocalRainbowColoring n₂ H k) :
    HasLocalRainbowColoring n₁ H k := by
  obtain ⟨f, hf⟩ := h
  let ι : (⊤ : SimpleGraph (Fin n₁)) ↪g (⊤ : SimpleGraph (Fin n₂)) :=
    { toEmbedding := Fin.castLEEmb hn
      map_rel_iff' := by intro x y; simp }
  refine ⟨fun v ↦ (f (Fin.castLE hn v)).pullback (Fin.castLEEmb hn), fun T ↦ ?_⟩
  obtain ⟨w, hw⟩ := hf (ι.toCopy.comp T)
  refine ⟨w, fun e₁ e₂ heq ↦ hw ?_⟩
  have hmap : ∀ e : H.edgeSet,
      ((ι.toCopy.comp T).toHom.mapEdgeSet e : (⊤ : SimpleGraph (Fin n₂)).edgeSet) =
        (Hom.mapEdgeSet ⟨Fin.castLEEmb hn, by simp⟩ (T.toHom.mapEdgeSet e)) := by
    intro e
    apply Subtype.ext
    simp [Copy.comp, Hom.mapEdgeSet, Sym2.map_map, ι, Function.comp_def]
  change f (ι (T w)) ((ι.toCopy.comp T).toHom.mapEdgeSet e₁) =
    f (ι (T w)) ((ι.toCopy.comp T).toHom.mapEdgeSet e₂)
  rw [hmap e₁, hmap e₂]
  exact heq

/-- If `φ : H₁.Copy H₂` is bijective on vertices, then every local rainbow `k`-coloring of `K_n`
for `H₂` is also a local rainbow `k`-coloring of `K_n` for `H₁`. -/
theorem HasLocalRainbowColoring.of_bijective_copy {W₁ W₂ : Type*} {n k : ℕ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : H₁.Copy H₂) (hbij : Function.Bijective φ)
    (h : HasLocalRainbowColoring n H₂ k) :
    HasLocalRainbowColoring n H₁ k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun T ↦ ?_⟩
  let e : W₁ ≃ W₂ := Equiv.ofBijective φ hbij
  let T₂ : H₂.Copy (⊤ : SimpleGraph (Fin n)) :=
    { toHom :=
        { toFun := fun w₂ ↦ T (e.symm w₂)
          map_rel' := fun hadj ↦ T.injective.ne (e.symm.injective.ne hadj.ne) }
      injective' := T.injective.comp e.symm.injective }
  obtain ⟨w₂, hw₂⟩ := hf T₂
  refine ⟨e.symm w₂, fun e₁ e₂ heq ↦ ?_⟩
  have hmap : ∀ x : H₁.edgeSet,
      T.toHom.mapEdgeSet x = T₂.toHom.mapEdgeSet (φ.mapEdgeSet x) := by
    intro x
    apply Subtype.ext
    have hfun : (fun w₁ ↦ T₂ (φ w₁)) = fun w₁ ↦ T w₁ := by
      funext w₁
      change T (e.symm (e w₁)) = T w₁
      simp
    simp [Hom.mapEdgeSet, Copy.mapEdgeSet, Sym2.map_map, hfun]
  have heq' :
      EdgeLabeling.pullback (f (T₂ w₂)) T₂.toHom (φ.mapEdgeSet e₁) =
        EdgeLabeling.pullback (f (T₂ w₂)) T₂.toHom (φ.mapEdgeSet e₂) := by
    change f (T (e.symm w₂)) (T₂.toHom.mapEdgeSet (φ.mapEdgeSet e₁)) =
      f (T (e.symm w₂)) (T₂.toHom.mapEdgeSet (φ.mapEdgeSet e₂))
    rw [← hmap e₁, ← hmap e₂]
    exact heq
  exact φ.mapEdgeSet.injective (hw₂ heq')

/-- Same-vertex-set subgraph monotonicity: if `H₁ ≤ H₂`, then every local rainbow `k`-coloring of
`K_n` for `H₂` is also a local rainbow `k`-coloring of `K_n` for `H₁`. -/
theorem HasLocalRainbowColoring.of_le {W : Type*} {n k : ℕ} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) (h : HasLocalRainbowColoring n H₂ k) :
    HasLocalRainbowColoring n H₁ k :=
  h.of_bijective_copy (Copy.ofLE H₁ H₂ hle) Function.bijective_id

/-- Existence of a local rainbow `k`-coloring is invariant under graph isomorphism. -/
theorem hasLocalRainbowColoring_congr {W₁ W₂ : Type*} {n k : ℕ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    HasLocalRainbowColoring n H₁ k ↔ HasLocalRainbowColoring n H₂ k :=
  ⟨fun h ↦ h.of_bijective_copy e.symm.toCopy e.symm.bijective,
    fun h ↦ h.of_bijective_copy e.toCopy e.bijective⟩

/-- For `2 ≤ n`, no `0`-coloring of `K_n` exists, so `HasLocalRainbowColoring n H 0` is false. -/
theorem not_hasLocalRainbowColoring_zero {W : Type*} {n : ℕ} (hn : 2 ≤ n) (H : SimpleGraph W) :
    ¬ HasLocalRainbowColoring n H 0 := by
  rintro ⟨f, _⟩
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hne : v₀ ≠ v₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [v₀, v₁] at hv
  exact Fin.elim0 ((f v₀).get v₀ v₁ hne)

/-- Every graph `H` on a nonempty vertex type admits a local rainbow `k`-coloring of `K_n` for
some `k : ℕ`. -/
theorem exists_hasLocalRainbowColoring {W : Type*} [Nonempty W] (n : ℕ) (H : SimpleGraph W) :
    ∃ k : ℕ, HasLocalRainbowColoring n H k := by
  classical
  let e := Fintype.equivFin (⊤ : SimpleGraph (Fin n)).edgeSet
  refine ⟨Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet, fun _ x ↦ e x, fun T ↦ ?_⟩
  refine ⟨Classical.arbitrary W, fun e₁ e₂ heq ↦ ?_⟩
  exact T.mapEdgeSet.injective (e.injective heq)

/-- The local rainbow number $C(n, H)$: the least number of colors $k$ for which there exists a
local rainbow $k$-coloring of $K_n$ for $H$. -/
noncomputable def localRainbowNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | HasLocalRainbowColoring n H k}

/-- Definitional unfolding of `localRainbowNumber`. -/
lemma localRainbowNumber_def {W : Type*} (n : ℕ) (H : SimpleGraph W) :
    localRainbowNumber n H = sInf {k : ℕ | HasLocalRainbowColoring n H k} :=
  rfl

/-- Any witness of a local rainbow `k`-coloring yields `localRainbowNumber n H ≤ k`. -/
theorem localRainbowNumber_le_of_hasLocalRainbowColoring {W : Type*} {n k : ℕ} {H : SimpleGraph W}
    (h : HasLocalRainbowColoring n H k) :
    localRainbowNumber n H ≤ k :=
  Nat.sInf_le h

/-- For a graph `H` on a nonempty vertex type, the minimum `localRainbowNumber n H` is attained by
a local rainbow coloring. -/
theorem hasLocalRainbowColoring_localRainbowNumber {W : Type*} [Nonempty W] (n : ℕ)
    (H : SimpleGraph W) :
    HasLocalRainbowColoring n H (localRainbowNumber n H) :=
  Nat.sInf_mem (s := {k : ℕ | HasLocalRainbowColoring n H k})
    (exists_hasLocalRainbowColoring n H)

/-- If no local rainbow `k`-coloring of `K_n` for `H` exists (with `W` nonempty), then
`k < localRainbowNumber n H`. -/
theorem lt_localRainbowNumber_of_not_hasLocalRainbowColoring {W : Type*} [Nonempty W] {n k : ℕ}
    {H : SimpleGraph W} (h : ¬ HasLocalRainbowColoring n H k) :
    k < localRainbowNumber n H := by
  by_contra hle
  push Not at hle
  exact h ((hasLocalRainbowColoring_localRainbowNumber n H).mono_colors hle)

/-- `localRainbowNumber n H` is monotone in the host clique size `n`. -/
theorem localRainbowNumber_mono_left {W : Type*} [Nonempty W] {n₁ n₂ : ℕ} {H : SimpleGraph W}
    (hn : n₁ ≤ n₂) :
    localRainbowNumber n₁ H ≤ localRainbowNumber n₂ H :=
  localRainbowNumber_le_of_hasLocalRainbowColoring
    ((hasLocalRainbowColoring_localRainbowNumber n₂ H).mono_vertices hn)

/-- `localRainbowNumber n H` is monotone under subgraph inclusion on the same vertex set. -/
theorem localRainbowNumber_mono_of_le {W : Type*} [Nonempty W] {n : ℕ} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) :
    localRainbowNumber n H₁ ≤ localRainbowNumber n H₂ :=
  localRainbowNumber_le_of_hasLocalRainbowColoring
    ((hasLocalRainbowColoring_localRainbowNumber n H₂).of_le hle)

/-- If `φ : H₁.Copy H₂` is bijective on vertices (with `W₂` nonempty), then
`localRainbowNumber n H₁ ≤ localRainbowNumber n H₂`. -/
theorem localRainbowNumber_mono_of_bijective_copy {W₁ W₂ : Type*} [Nonempty W₂] {n : ℕ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : H₁.Copy H₂) (hbij : Function.Bijective φ) :
    localRainbowNumber n H₁ ≤ localRainbowNumber n H₂ :=
  localRainbowNumber_le_of_hasLocalRainbowColoring
    ((hasLocalRainbowColoring_localRainbowNumber n H₂).of_bijective_copy φ hbij)

/-- `localRainbowNumber n H` is invariant under graph isomorphism. -/
theorem localRainbowNumber_congr {W₁ W₂ : Type*} {n : ℕ}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    localRainbowNumber n H₁ = localRainbowNumber n H₂ := by
  simp only [localRainbowNumber_def, hasLocalRainbowColoring_congr e]

/-- For `2 ≤ n` and a graph `H` on a nonempty vertex type, `1 ≤ localRainbowNumber n H`. -/
theorem one_le_localRainbowNumber {W : Type*} [Nonempty W] {n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph W) :
    1 ≤ localRainbowNumber n H :=
  lt_localRainbowNumber_of_not_hasLocalRainbowColoring (not_hasLocalRainbowColoring_zero hn H)

end LocalRainbowColoring

section Asymptotics

/-- Asymptotic $\Omega(n^\alpha)$ bridge for scaled host cliques $K_{m n}$: if for all
$n \ge N_0$ and all $1 \le k \le c n^\alpha$ no local rainbow $k$-coloring of $K_{m n}$ for $H$
exists (with $m \ge 1$, $\alpha > 0$, $c > 0$, and `W` nonempty), then
$N^\alpha = O(C(N, H))$ as $N \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_of_scaled {W : Type*} [Nonempty W]
    {H : SimpleGraph W} {α c : ℝ} {m N₀ : ℕ}
    (hm : 1 ≤ m) (hα : 0 < α) (hc : 0 < c)
    (hbound : ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c * (n : ℝ) ^ α →
      ¬ HasLocalRainbowColoring (m * n) H k) :
    (fun N : ℕ ↦ (N : ℝ) ^ α) =O[Filter.atTop]
      (fun N : ℕ ↦ (localRainbowNumber N H : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((2 * (m : ℝ)) ^ α / c) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (m * N₀) (2 * m))] with N hN
  have hmpos : 0 < m := by omega
  set n : ℕ := N / m
  have hn0 : N₀ ≤ n := (Nat.le_div_iff_mul_le hmpos).2 (by
    have h1 : m * N₀ ≤ N := le_trans (le_max_left _ _) hN
    linarith)
  have hn2 : 2 ≤ n := (Nat.le_div_iff_mul_le hmpos).2 (by
    have h2 : 2 * m ≤ N := le_trans (le_max_right _ _) hN
    linarith)
  have hmn_le : m * n ≤ N := Nat.mul_div_le N m
  have hmn_ge2 : 2 ≤ m * n := by nlinarith
  have hN_le : N ≤ 2 * m * n := by
    have hlt : N < m * (n + 1) := Nat.lt_mul_div_succ N hmpos
    nlinarith
  have hN_le_real : (N : ℝ) ≤ (2 * (m : ℝ)) * (n : ℝ) := by
    exact_mod_cast hN_le
  have hk_ge1 : 1 ≤ localRainbowNumber (m * n) H :=
    one_le_localRainbowNumber hmn_ge2 H
  have hk_gt : c * (n : ℝ) ^ α < (localRainbowNumber (m * n) H : ℝ) := by
    by_contra hle
    push Not at hle
    exact hbound n hn0 (localRainbowNumber (m * n) H) hk_ge1 hle
      (hasLocalRainbowColoring_localRainbowNumber (m * n) H)
  have hmono : (localRainbowNumber (m * n) H : ℝ) ≤ (localRainbowNumber N H : ℝ) := by
    exact_mod_cast localRainbowNumber_mono_left hmn_le
  have hpow : (N : ℝ) ^ α ≤ (2 * (m : ℝ)) ^ α * (n : ℝ) ^ α := by
    calc (N : ℝ) ^ α
        ≤ ((2 * (m : ℝ)) * (n : ℝ)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_real hα.le
      _ = (2 * (m : ℝ)) ^ α * (n : ℝ) ^ α :=
          Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) α),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (N : ℝ) ^ α
      ≤ (2 * (m : ℝ)) ^ α * (n : ℝ) ^ α := hpow
    _ = ((2 * (m : ℝ)) ^ α / c) * (c * (n : ℝ) ^ α) := by field_simp [hc.ne']
    _ ≤ ((2 * (m : ℝ)) ^ α / c) * (localRainbowNumber N H : ℝ) := by
        gcongr
        exact hk_gt.le.trans hmono

/-- Asymptotic $\Omega(n^\alpha)$ bridge for unscaled host cliques $K_n$: if for all $n \ge N_0$
and all $1 \le k \le c n^\alpha$ no local rainbow $k$-coloring of $K_n$ for $H$ exists (with
$\alpha > 0$, $c > 0$, and `W` nonempty), then $N^\alpha = O(C(N, H))$ as $N \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber {W : Type*} [Nonempty W]
    {H : SimpleGraph W} {α c : ℝ} {N₀ : ℕ}
    (hα : 0 < α) (hc : 0 < c)
    (hbound : ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c * (n : ℝ) ^ α →
      ¬ HasLocalRainbowColoring n H k) :
    (fun N : ℕ ↦ (N : ℝ) ^ α) =O[Filter.atTop]
      (fun N : ℕ ↦ (localRainbowNumber N H : ℝ)) :=
  isBigO_rpow_localRainbowNumber_of_scaled (m := 1) le_rfl hα hc fun n hn k hk hle ↦ by
    simpa only [one_mul] using hbound n hn k hk hle

/-- Transfer an asymptotic $\Omega(n^\alpha)$ lower bound along a bijective copy
`φ : H₁.Copy H₂`. -/
theorem isBigO_rpow_localRainbowNumber_of_bijective_copy {W₁ W₂ : Type*} [Nonempty W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : H₁.Copy H₂) (hbij : Function.Bijective φ) {α : ℝ}
    (h : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₁ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₂ : ℝ)) := by
  refine h.trans (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_))
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast localRainbowNumber_mono_of_bijective_copy φ hbij

/-- Transfer an asymptotic $\Omega(n^\alpha)$ lower bound along a same-vertex-set subgraph
inclusion `H₁ ≤ H₂`. -/
theorem isBigO_rpow_localRainbowNumber_of_le {W : Type*} [Nonempty W]
    {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {α : ℝ}
    (h : (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₁ : ℝ))) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₂ : ℝ)) :=
  isBigO_rpow_localRainbowNumber_of_bijective_copy (Copy.ofLE H₁ H₂ hle) Function.bijective_id h

/-- An asymptotic $\Omega(n^\alpha)$ lower bound on `localRainbowNumber` is invariant under
graph isomorphism. -/
theorem isBigO_rpow_localRainbowNumber_congr {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {α : ℝ} :
    ((fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₁ : ℝ))) ↔
    ((fun n : ℕ ↦ (n : ℝ) ^ α) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n H₂ : ℝ))) := by
  simp only [localRainbowNumber_congr e]

end Asymptotics

section SanityChecks

/-- For every `n ≥ 2`, the single-edge graph `⊤ : SimpleGraph (Fin 2)` has local rainbow number
`1`. -/
theorem localRainbowNumber_top_fin_two {n : ℕ} (hn : 2 ≤ n) :
    localRainbowNumber n (⊤ : SimpleGraph (Fin 2)) = 1 := by
  refine le_antisymm ?_ (one_le_localRainbowNumber hn _)
  refine localRainbowNumber_le_of_hasLocalRainbowColoring ?_
  refine ⟨fun _ _ ↦ (0 : Fin 1), fun T ↦ ⟨0, fun e₁ e₂ _ ↦ ?_⟩⟩
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      simp only [mem_edgeSet, top_adj] at he₁ he₂
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        first | exact (he₁ rfl).elim | exact (he₂ rfl).elim | rfl | exact Sym2.eq_swap

/-- The 2-edge path `pathGraph 3` has local rainbow number `2` in `K_3`. -/
theorem localRainbowNumber_pathGraph_three_three :
    localRainbowNumber 3 (pathGraph 3) = 2 := by
  refine le_antisymm ?_ ?_
  · refine localRainbowNumber_le_of_hasLocalRainbowColoring ?_
    let f : Fin 3 → TopEdgeLabeling (Fin 3) (Fin 2) := fun v ↦
      EdgeLabeling.mk (fun x y _ ↦ if x = v ∨ y = v then 0 else 1) (by
        intro x y _
        simp [or_comm])
    refine ⟨f, fun T ↦ ⟨0, fun e₁ e₂ heq ↦ ?_⟩⟩
    have hedge : ∀ e : (pathGraph 3).edgeSet,
        e.1 = s((0 : Fin 3), (1 : Fin 3)) ∨ e.1 = s((1 : Fin 3), (2 : Fin 3)) := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeSet, pathGraph_adj] at he
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have h01 : s((0 : Fin 3), (1 : Fin 3)) ∈ (pathGraph 3).edgeSet := by
      simp [pathGraph_adj]
    have h12 : s((1 : Fin 3), (2 : Fin 3)) ∈ (pathGraph 3).edgeSet := by
      simp [pathGraph_adj]
    have hval01 :
        EdgeLabeling.pullback (f (T 0)) T.toHom ⟨s((0 : Fin 3), (1 : Fin 3)), h01⟩ = 0 := by
      change (f (T 0)).get (T 0) (T 1) (T.toHom.map_adj h01) = 0
      simp [f, EdgeLabeling.get_mk]
    have hval12 :
        EdgeLabeling.pullback (f (T 0)) T.toHom ⟨s((1 : Fin 3), (2 : Fin 3)), h12⟩ = 1 := by
      change (f (T 0)).get (T 1) (T 2) (T.toHom.map_adj h12) = 1
      have h10 : T 1 ≠ T 0 := T.injective.ne (by decide)
      have h20 : T 2 ≠ T 0 := T.injective.ne (by decide)
      simp [f, EdgeLabeling.get_mk, h10, h20]
    rcases hedge e₁ with h1 | h1 <;> rcases hedge e₂ with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      have he1 : e₁ = ⟨s((0 : Fin 3), (1 : Fin 3)), h01⟩ := Subtype.ext h1
      have he2 : e₂ = ⟨s((1 : Fin 3), (2 : Fin 3)), h12⟩ := Subtype.ext h2
      rw [he1, he2, hval01, hval12] at heq
      exact (by decide : (0 : Fin 2) ≠ 1) heq
    · exfalso
      have he1 : e₁ = ⟨s((1 : Fin 3), (2 : Fin 3)), h12⟩ := Subtype.ext h1
      have he2 : e₂ = ⟨s((0 : Fin 3), (1 : Fin 3)), h01⟩ := Subtype.ext h2
      rw [he1, he2, hval12, hval01] at heq
      exact (by decide : (1 : Fin 2) ≠ 0) heq
    · exact Subtype.ext (h1.trans h2.symm)
  · suffices h : ¬ HasLocalRainbowColoring 3 (pathGraph 3) 1 from
      lt_localRainbowNumber_of_not_hasLocalRainbowColoring h
    rintro ⟨f, hf⟩
    refine not_isLocalRainbowColoring_of_copy_adj
      (Copy.ofLE (pathGraph 3) (⊤ : SimpleGraph (Fin 3)) le_top) ?_ hf
    intro w
    refine ⟨0, 1, 1, 2, by simp [pathGraph_adj], by simp [pathGraph_adj], ?_,
      Subsingleton.elim _ _⟩
    decide

end SanityChecks

end Papers.arxiv_2207_07532
