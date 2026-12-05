module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Hoang Ha, "Spanning trees of
   $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices", arXiv:2201.01043
   (v1), https://arxiv.org/abs/2201.01043. Original paper copyright (c) 2022 Pham Hoang Ha,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01043.Defs

/-!
# Sharpness Construction and Non-Vacuity Witness for `arXiv:2201.01043v1`

Formalizes the extremal family from Section 2 (`main.tex:205-209`) of Pham Hoang Ha,
*Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices*
(`arXiv:2201.01043v1`), showing sharpness of the degree-sum bound for $m = k + 1$:

- For positive integers $k, p \ge 1$, `sharpnessGraph k p` consists of a path
  $P = x_1 x_2 \dots x_{k+1}$ and $k + 3$ disjoint cliques $D_0, D_1, \dots, D_{k+2}$ of order $p$,
  joining $x_i$ completely to $D_i$ ($1 \le i \le k + 1$), $x_1$ to $D_0$, and $x_{k+1}$ to
  $D_{k+2}$.
- Its true order is $n = k + 1 + (k + 3)p$, refuting the typographical formula
  $n = k + 1 + (k + 2)p$ printed in `main.tex:208` for every $p \ge 1$.
- The graph is connected and $K_{1,4}$-free, satisfies
  $\sigma_{k+3}(G) = (k + 3)p = n - k - 1$, and every spanning tree $T$ of $G$ satisfies
  $|L(T)| + |B(T)| \ge 2k + 4$.
- Also provides a non-vacuity witness showing that the hypotheses of the main theorem are jointly
  inhabited on `starGraph (0 : Fin 4)` with finite independent degree sum and a branch vertex.
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

/-! ### 1. Vertex Type, Anchor Map, and Sharpness Graph -/

section SharpnessDef

/-- Vertex type of the sharpness graph: the path vertices `Fin (k + 1)` together with `k + 3`
disjoint cliques of size `p` indexed by `Fin (k + 3) × Fin p`. -/
abbrev SharpnessVert (k p : ℕ) := Fin (k + 1) ⊕ (Fin (k + 3) × Fin p)

/-- Anchor path vertex `x_i` joined completely to clique `D_j`: cliques `D_0` and `D_1` attach to
`0`, clique `D_{j}` (`1 ≤ j ≤ k + 1`) attaches to `j - 1`, and `D_{k+2}` attaches to `k`. -/
def sharpnessAnchor (k : ℕ) (j : Fin (k + 3)) : Fin (k + 1) :=
  if h0 : j.val = 0 then ⟨0, Nat.succ_pos k⟩
  else if hk : j.val = k + 2 then ⟨k, Nat.lt_succ_self k⟩
  else ⟨j.val - 1, by omega⟩

/-- Value formula for `sharpnessAnchor`. -/
theorem sharpnessAnchor_val (k : ℕ) (j : Fin (k + 3)) :
    (sharpnessAnchor k j).val =
      if j.val = 0 then 0 else if j.val = k + 2 then k else j.val - 1 := by
  unfold sharpnessAnchor
  split_ifs <;> rfl

/-- Clique `0` attaches to path vertex `0`. -/
@[simp] theorem sharpnessAnchor_zero (k : ℕ) :
    sharpnessAnchor k 0 = 0 := by
  apply Fin.ext
  rw [sharpnessAnchor_val]
  simp

/-- Clique `1` attaches to path vertex `0`. -/
theorem sharpnessAnchor_one (k : ℕ) :
    sharpnessAnchor k ⟨1, by omega⟩ = 0 := by
  apply Fin.ext
  rw [sharpnessAnchor_val]
  dsimp only [Fin.val_zero]
  split_ifs <;> omega

/-- Clique `k + 2` attaches to path vertex `k`. -/
theorem sharpnessAnchor_last (k : ℕ) :
    sharpnessAnchor k ⟨k + 2, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
  apply Fin.ext
  rw [sharpnessAnchor_val]
  simp

/-- Clique `k + 1` attaches to path vertex `k`. -/
theorem sharpnessAnchor_penultimate (k : ℕ) :
    sharpnessAnchor k ⟨k + 1, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
  apply Fin.ext
  rw [sharpnessAnchor_val]
  simp

/-- For `1 ≤ j.val ≤ k + 1`, the anchor of `j` has value `j.val - 1`. -/
theorem sharpnessAnchor_val_of_pos_of_lt {k : ℕ} {j : Fin (k + 3)}
    (h0 : 0 < j.val) (hk : j.val < k + 2) :
    (sharpnessAnchor k j).val = j.val - 1 := by
  rw [sharpnessAnchor_val]
  have h1 : j.val ≠ 0 := by omega
  have h2 : j.val ≠ k + 2 := by omega
  simp [h1, h2]

/-- The sharpness graph constructed from a path of order `k + 1` and `k + 3` disjoint cliques of
order `p`, each joined to its anchor vertex on the path. -/
def sharpnessGraph (k p : ℕ) : SimpleGraph (SharpnessVert k p) where
  Adj u v := match u, v with
    | Sum.inl i₁, Sum.inl i₂ => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
    | Sum.inr (j₁, q₁), Sum.inr (j₂, q₂) => j₁ = j₂ ∧ q₁ ≠ q₂
    | Sum.inl i, Sum.inr (j, _) => i = sharpnessAnchor k j
    | Sum.inr (j, _), Sum.inl i => i = sharpnessAnchor k j
  symm := ⟨by
    intro u v h
    rcases u with i₁ | ⟨j₁, q₁⟩ <;> rcases v with i₂ | ⟨j₂, q₂⟩
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases u with i | ⟨j, q⟩
    · omega
    · exact h.2 rfl⟩

/-- Adjacency between two path vertices in `sharpnessGraph`. -/
@[scoped simp] theorem sharpnessGraph_adj_inl_inl (k p : ℕ) (i₁ i₂ : Fin (k + 1)) :
    (sharpnessGraph k p).Adj (Sum.inl i₁) (Sum.inl i₂) ↔
      i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := Iff.rfl

/-- Adjacency between two clique vertices in `sharpnessGraph`. -/
@[scoped simp] theorem sharpnessGraph_adj_inr_inr (k p : ℕ) (j₁ j₂ : Fin (k + 3)) (q₁ q₂ : Fin p) :
    (sharpnessGraph k p).Adj (Sum.inr (j₁, q₁)) (Sum.inr (j₂, q₂)) ↔
      j₁ = j₂ ∧ q₁ ≠ q₂ := Iff.rfl

/-- Adjacency between a path vertex and a clique vertex in `sharpnessGraph`. -/
@[scoped simp] theorem sharpnessGraph_adj_inl_inr (k p : ℕ) (i : Fin (k + 1))
    (j : Fin (k + 3)) (q : Fin p) :
    (sharpnessGraph k p).Adj (Sum.inl i) (Sum.inr (j, q)) ↔ i = sharpnessAnchor k j := Iff.rfl

/-- Adjacency between a clique vertex and a path vertex in `sharpnessGraph`. -/
@[scoped simp] theorem sharpnessGraph_adj_inr_inl (k p : ℕ) (j : Fin (k + 3)) (q : Fin p)
    (i : Fin (k + 1)) :
    (sharpnessGraph k p).Adj (Sum.inr (j, q)) (Sum.inl i) ↔ i = sharpnessAnchor k j := Iff.rfl

end SharpnessDef

/-- Decidable adjacency instance for `sharpnessGraph`. -/
local instance instDecidableRelSharpnessGraphAdj (k p : ℕ) :
    DecidableRel (sharpnessGraph k p).Adj := by
  intro u v
  rcases u with i₁ | ⟨j₁, q₁⟩ <;> rcases v with i₂ | ⟨j₂, q₂⟩
  · exact decidable_of_iff (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val)
      (sharpnessGraph_adj_inl_inl k p i₁ i₂).symm
  · exact decidable_of_iff (i₁ = sharpnessAnchor k j₂)
      (sharpnessGraph_adj_inl_inr k p i₁ j₂ q₂).symm
  · exact decidable_of_iff (i₂ = sharpnessAnchor k j₁)
      (sharpnessGraph_adj_inr_inl k p j₁ q₁ i₂).symm
  · exact decidable_of_iff (j₁ = j₂ ∧ q₁ ≠ q₂)
      (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).symm

/-! ### 2. Order, Formula Disproof, Connectedness, and $K_{1,4}$-Freeness -/

section BasicProperties

/-- Exact order of `sharpnessGraph k p`: `k + 1` path vertices and `k + 3` cliques of order `p`. -/
theorem card_sharpnessVert (k p : ℕ) :
    Fintype.card (SharpnessVert k p) = k + 1 + (k + 3) * p := by
  simp [SharpnessVert]

/-- For every `p ≥ 1`, the true order `k + 1 + (k + 3) * p` differs from the typographical formula
`k + 1 + (k + 2) * p`. -/
theorem card_sharpnessVert_ne_paper_formula {k p : ℕ} (hp : 1 ≤ p) :
    Fintype.card (SharpnessVert k p) ≠ k + 1 + (k + 2) * p := by
  rw [card_sharpnessVert]
  have h : (k + 3) * p = (k + 2) * p + p := by ring
  omega

/-- Every path vertex is reachable from path vertex `0` in `sharpnessGraph k p`. -/
private theorem reachable_inl_zero (k p : ℕ) :
    ∀ (n : ℕ) (hn : n < k + 1),
      (sharpnessGraph k p).Reachable (Sum.inl ⟨0, Nat.succ_pos k⟩) (Sum.inl ⟨n, hn⟩)
  | 0, _ => Reachable.refl _
  | n + 1, hn => by
    have ih := reachable_inl_zero k p n (by omega)
    have hadj : (sharpnessGraph k p).Adj (Sum.inl ⟨n, by omega⟩) (Sum.inl ⟨n + 1, hn⟩) := by
      simp
    exact ih.trans hadj.reachable

/-- Every vertex of `sharpnessGraph k p` is reachable from path vertex `0`. -/
private theorem reachable_from_origin (k p : ℕ) (v : SharpnessVert k p) :
    (sharpnessGraph k p).Reachable (Sum.inl ⟨0, Nat.succ_pos k⟩) v := by
  rcases v with i | ⟨j, q⟩
  · exact reachable_inl_zero k p i.val i.isLt
  · have h1 := reachable_inl_zero k p (sharpnessAnchor k j).val (sharpnessAnchor k j).isLt
    have h2 : (sharpnessGraph k p).Adj (Sum.inl (sharpnessAnchor k j)) (Sum.inr (j, q)) := by
      simp
    exact h1.trans h2.reachable

/-- The sharpness graph `sharpnessGraph k p` is connected for all `k, p`. -/
theorem connected_sharpnessGraph (k p : ℕ) : (sharpnessGraph k p).Connected := by
  refine Connected.mk ?_
  intro u v
  exact (reachable_from_origin k p u).symm.trans (reachable_from_origin k p v)

/-- If a vertex set `S` is covered by three cliques (encoded as fibers of a map `V → Fin 3`), then
`S` contains no `4`-element independent set. -/
private theorem indepSetFreeOn_four_of_fin3_cliqueCover {V : Type*} {G : SimpleGraph V}
    {S : Set V} (c : V → Fin 3)
    (hc : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → c x = c y → G.Adj x y) :
    G.IndepSetFreeOn S 4 := by
  intro t ht hInd
  have hinj : Set.InjOn c (t : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    exact hInd.1 hx hy hne (hc (ht hx) (ht hy) hne hxy)
  have hle : t.card ≤ Fintype.card (Fin 3) := by
    simpa [Finset.card_univ] using
      Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard : t.card = 4 := hInd.2
  simp at hle
  omega

/-- The sharpness graph `sharpnessGraph k p` is $K_{1,4}$-free for all `k, p`. -/
theorem isStarFree_four_sharpnessGraph (k p : ℕ) : IsStarFree (sharpnessGraph k p) 4 := by
  rw [isStarFree_def]
  intro v
  rcases v with i | ⟨j, q⟩
  · by_cases hk : k = 0
    · refine indepSetFreeOn_four_of_fin3_cliqueCover
        (fun u ↦ match u with
          | Sum.inl _ => ⟨0, by omega⟩
          | Sum.inr (j', _) => ⟨j'.val, by omega⟩) ?_
      intro x y hx hy hxy hcol
      simp only [mem_neighborSet] at hx hy
      rcases x with a | ⟨j₁, q₁⟩ <;> rcases y with b | ⟨j₂, q₂⟩
      · simp only [sharpnessGraph_adj_inl_inl] at hx
        omega
      · simp only [sharpnessGraph_adj_inl_inl] at hx
        omega
      · simp only [sharpnessGraph_adj_inl_inl] at hy
        omega
      · have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hcol)
        have hq : q₁ ≠ q₂ := by
          intro hq
          exact hxy (by rw [hj, hq])
        exact (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).mpr ⟨hj, hq⟩
    · by_cases hi0 : i.val = 0
      · refine indepSetFreeOn_four_of_fin3_cliqueCover
          (fun u ↦ match u with
            | Sum.inl _ => ⟨2, by omega⟩
            | Sum.inr (j', _) => if j'.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_
        intro x y hx hy hxy hcol
        simp only [mem_neighborSet] at hx hy
        rcases x with a | ⟨j₁, q₁⟩ <;> rcases y with b | ⟨j₂, q₂⟩
        · simp only [sharpnessGraph_adj_inl_inl] at hx hy
          exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hxy
        · dsimp only at hcol
          split_ifs at hcol <;> simp at hcol
        · dsimp only at hcol
          split_ifs at hcol <;> simp at hcol
        · dsimp only at hcol
          simp only [sharpnessGraph_adj_inl_inr] at hx hy
          have ha1 := congrArg Fin.val hx
          have ha2 := congrArg Fin.val hy
          rw [sharpnessAnchor_val] at ha1 ha2
          have hj1 : j₁.val = 0 ∨ j₁.val = 1 := by
            split_ifs at ha1 <;> omega
          have hj2 : j₂.val = 0 ∨ j₂.val = 1 := by
            split_ifs at ha2 <;> omega
          have hj : j₁ = j₂ := by
            apply Fin.ext
            split_ifs at hcol with h1 h2 h2
            · omega
            · simp at hcol
            · simp at hcol
            · omega
          have hq : q₁ ≠ q₂ := fun hq ↦ hxy (by rw [hj, hq])
          exact (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).mpr ⟨hj, hq⟩
      · by_cases hik : i.val = k
        · refine indepSetFreeOn_four_of_fin3_cliqueCover
            (fun u ↦ match u with
              | Sum.inl _ => ⟨2, by omega⟩
              | Sum.inr (j', _) =>
                if j'.val = k + 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_
          intro x y hx hy hxy hcol
          simp only [mem_neighborSet] at hx hy
          rcases x with a | ⟨j₁, q₁⟩ <;> rcases y with b | ⟨j₂, q₂⟩
          · simp only [sharpnessGraph_adj_inl_inl] at hx hy
            exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hxy
          · dsimp only at hcol
            split_ifs at hcol <;> simp at hcol
          · dsimp only at hcol
            split_ifs at hcol <;> simp at hcol
          · dsimp only at hcol
            simp only [sharpnessGraph_adj_inl_inr] at hx hy
            have ha1 := congrArg Fin.val hx
            have ha2 := congrArg Fin.val hy
            rw [sharpnessAnchor_val] at ha1 ha2
            have hj1 : j₁.val = k + 1 ∨ j₁.val = k + 2 := by
              split_ifs at ha1 <;> omega
            have hj2 : j₂.val = k + 1 ∨ j₂.val = k + 2 := by
              split_ifs at ha2 <;> omega
            have hj : j₁ = j₂ := by
              apply Fin.ext
              split_ifs at hcol with h1 h2 h2
              · omega
              · simp at hcol
              · simp at hcol
              · omega
            have hq : q₁ ≠ q₂ := fun hq ↦ hxy (by rw [hj, hq])
            exact (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).mpr ⟨hj, hq⟩
        · refine indepSetFreeOn_four_of_fin3_cliqueCover
            (fun u ↦ match u with
              | Sum.inl a => if a.val < i.val then ⟨0, by omega⟩ else ⟨1, by omega⟩
              | Sum.inr _ => ⟨2, by omega⟩) ?_
          intro x y hx hy hxy hcol
          simp only [mem_neighborSet] at hx hy
          rcases x with a | ⟨j₁, q₁⟩ <;> rcases y with b | ⟨j₂, q₂⟩
          · dsimp only at hcol
            simp only [sharpnessGraph_adj_inl_inl] at hx hy
            split_ifs at hcol with h1 h2 h2
            · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hxy
            · simp at hcol
            · simp at hcol
            · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hxy
          · dsimp only at hcol
            split_ifs at hcol <;> simp at hcol
          · dsimp only at hcol
            split_ifs at hcol <;> simp at hcol
          · simp only [sharpnessGraph_adj_inl_inr] at hx hy
            have ha1 := congrArg Fin.val hx
            have ha2 := congrArg Fin.val hy
            rw [sharpnessAnchor_val] at ha1 ha2
            have hj1 : j₁.val = i.val + 1 := by
              split_ifs at ha1 <;> omega
            have hj2 : j₂.val = i.val + 1 := by
              split_ifs at ha2 <;> omega
            have hj : j₁ = j₂ := Fin.ext (by omega)
            have hq : q₁ ≠ q₂ := fun hq ↦ hxy (by rw [hj, hq])
            exact (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).mpr ⟨hj, hq⟩
  · refine indepSetFreeOn_four_of_fin3_cliqueCover (fun _ ↦ ⟨0, by omega⟩) ?_
    intro x y hx hy hxy _
    simp only [mem_neighborSet] at hx hy
    rcases x with a | ⟨j₁, q₁⟩ <;> rcases y with b | ⟨j₂, q₂⟩
    · simp only [sharpnessGraph_adj_inr_inl] at hx hy
      exact absurd (congrArg Sum.inl (hx.trans hy.symm)) hxy
    · simp only [sharpnessGraph_adj_inr_inl] at hx
      simp only [sharpnessGraph_adj_inr_inr] at hy
      exact (sharpnessGraph_adj_inl_inr k p a j₂ q₂).mpr (hx.trans (by rw [hy.1]))
    · simp only [sharpnessGraph_adj_inr_inr] at hx
      simp only [sharpnessGraph_adj_inr_inl] at hy
      exact (sharpnessGraph_adj_inr_inl k p j₁ q₁ b).mpr (hy.trans (by rw [hx.1]))
    · simp only [sharpnessGraph_adj_inr_inr] at hx hy
      have hj : j₁ = j₂ := hx.1.symm.trans hy.1
      have hq : q₁ ≠ q₂ := fun hq ↦ hxy (by rw [hj, hq])
      exact (sharpnessGraph_adj_inr_inr k p j₁ j₂ q₁ q₂).mpr ⟨hj, hq⟩

end BasicProperties

/-! ### 3. Degrees and Independent Degree Sum $\sigma_{k+3}(G)$ -/

section DegreeAndSigma

/-- Every clique vertex of `sharpnessGraph k p` has degree exactly `p`. -/
theorem degree_sharpnessGraph_inr (k p : ℕ) (j : Fin (k + 3)) (q : Fin p) :
    (sharpnessGraph k p).degree (Sum.inr (j, q)) = p := by
  have hnb : (sharpnessGraph k p).neighborFinset (Sum.inr (j, q)) =
      insert (Sum.inl (sharpnessAnchor k j))
        ((Finset.univ.erase q).image fun q' : Fin p ↦ Sum.inr (j, q')) := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    rcases u with i | ⟨j', q'⟩
    · simp [eq_comm]
    · constructor
      · rintro ⟨rfl, hne⟩
        exact Or.inr ⟨q', hne.symm, rfl⟩
      · rintro (h | ⟨q'', hne, h⟩)
        · cases h
        · rcases Sum.inr.inj h with ⟨rfl, rfl⟩
          exact ⟨rfl, hne.symm⟩
  rw [← card_neighborFinset_eq_degree, hnb]
  have hnotmem : Sum.inl (sharpnessAnchor k j) ∉
      (Finset.univ.erase q).image (fun q' : Fin p ↦ (Sum.inr (j, q') : SharpnessVert k p)) := by
    simp
  rw [Finset.card_insert_of_notMem hnotmem]
  have hinj : Function.Injective (fun q' : Fin p ↦ (Sum.inr (j, q') : SharpnessVert k p)) := by
    intro a b h
    exact (Prod.mk.inj (Sum.inr.inj h)).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ q),
    Finset.card_univ, Fintype.card_fin]
  have hp : 0 < p := Fin.pos q
  omega

/-- Auxiliary: the clique finset `D_j` inside `SharpnessVert k p` has cardinality `p`. -/
private def cliqueFinset (k p : ℕ) (j : Fin (k + 3)) : Finset (SharpnessVert k p) :=
  Finset.univ.image fun q : Fin p ↦ Sum.inr (j, q)

private theorem card_cliqueFinset (k p : ℕ) (j : Fin (k + 3)) :
    (cliqueFinset k p j).card = p := by
  unfold cliqueFinset
  have hinj : Function.Injective (fun q : Fin p ↦ (Sum.inr (j, q) : SharpnessVert k p)) := by
    intro a b h
    exact (Prod.mk.inj (Sum.inr.inj h)).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem cliqueFinset_subset_neighborFinset (k p : ℕ) (j : Fin (k + 3)) :
    cliqueFinset k p j ⊆ (sharpnessGraph k p).neighborFinset (Sum.inl (sharpnessAnchor k j)) := by
  intro u hu
  unfold cliqueFinset at hu
  rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
  simp

private theorem disjoint_cliqueFinset {k p : ℕ} {j₁ j₂ : Fin (k + 3)} (h : j₁ ≠ j₂) :
    Disjoint (cliqueFinset k p j₁) (cliqueFinset k p j₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  unfold cliqueFinset at h1 h2
  rcases Finset.mem_image.mp h1 with ⟨q₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨q₂, _, h2'⟩
  exact h (Prod.mk.inj (Sum.inr.inj h2')).1.symm

/-- For `k ≥ 1` and `p ≥ 1`, every path vertex of `sharpnessGraph k p` has degree at least
`p + 2`. -/
theorem degree_sharpnessGraph_inl_ge {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (i : Fin (k + 1)) :
    p + 2 ≤ (sharpnessGraph k p).degree (Sum.inl i) := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    let S : Finset (SharpnessVert k p) :=
      insert (Sum.inl ⟨1, by omega⟩) (cliqueFinset k p 0 ∪
        cliqueFinset k p ⟨1, by omega⟩)
    have hsub : S ⊆ (sharpnessGraph k p).neighborFinset (Sum.inl 0) := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | h0 | h1
      · simp only [mem_neighborFinset, sharpnessGraph_adj_inl_inl]
        left
        rfl
      · have h0' := cliqueFinset_subset_neighborFinset k p 0 h0
        rwa [sharpnessAnchor_zero] at h0'
      · have h1' := cliqueFinset_subset_neighborFinset k p ⟨1, by omega⟩ h1
        rwa [sharpnessAnchor_one] at h1'
    have hnot : (Sum.inl ⟨1, by omega⟩ : SharpnessVert k p) ∉
        cliqueFinset k p 0 ∪ cliqueFinset k p ⟨1, by omega⟩ := by
      simp [cliqueFinset]
    have hdisj : Disjoint (cliqueFinset k p 0) (cliqueFinset k p ⟨1, by omega⟩) :=
      disjoint_cliqueFinset (by simp)
    have hcard : S.card = 2 * p + 1 := by
      simp only [S, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
        card_cliqueFinset]
      omega
    have hle := Finset.card_le_card hsub
    omega
  · by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi
      let S : Finset (SharpnessVert k p) :=
        insert (Sum.inl ⟨k - 1, by omega⟩) (cliqueFinset k p ⟨k + 1, by omega⟩ ∪
          cliqueFinset k p ⟨k + 2, by omega⟩)
      have hsub : S ⊆ (sharpnessGraph k p).neighborFinset (Sum.inl ⟨k, Nat.lt_succ_self k⟩) := by
        intro u hu
        simp only [S, Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | h1 | h2
        · simp only [mem_neighborFinset, sharpnessGraph_adj_inl_inl]
          right
          omega
        · have h1' := cliqueFinset_subset_neighborFinset k p ⟨k + 1, by omega⟩ h1
          rwa [sharpnessAnchor_penultimate] at h1'
        · have h2' := cliqueFinset_subset_neighborFinset k p ⟨k + 2, by omega⟩ h2
          rwa [sharpnessAnchor_last] at h2'
      have hnot : (Sum.inl ⟨k - 1, by omega⟩ : SharpnessVert k p) ∉
          cliqueFinset k p ⟨k + 1, by omega⟩ ∪ cliqueFinset k p ⟨k + 2, by omega⟩ := by
        simp [cliqueFinset]
      have hdisj :
          Disjoint (cliqueFinset k p ⟨k + 1, by omega⟩) (cliqueFinset k p ⟨k + 2, by omega⟩) :=
        disjoint_cliqueFinset (by simp [Fin.ext_iff])
      have hcard : S.card = 2 * p + 1 := by
        simp only [S, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
          card_cliqueFinset]
        omega
      have hle := Finset.card_le_card hsub
      omega
    · let j : Fin (k + 3) := ⟨i.val + 1, by omega⟩
      have hanch : sharpnessAnchor k j = i := by
        apply Fin.ext
        rw [sharpnessAnchor_val_of_pos_of_lt (by dsimp [j]; omega) (by dsimp [j]; omega)]
        dsimp [j]
      let S : Finset (SharpnessVert k p) :=
        insert (Sum.inl ⟨i.val - 1, by omega⟩)
          (insert (Sum.inl ⟨i.val + 1, by omega⟩) (cliqueFinset k p j))
      have hsub : S ⊆ (sharpnessGraph k p).neighborFinset (Sum.inl i) := by
        intro u hu
        simp only [S, Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hj
        · simp only [mem_neighborFinset, sharpnessGraph_adj_inl_inl]
          right
          omega
        · simp only [mem_neighborFinset, sharpnessGraph_adj_inl_inl]
          left
          trivial
        · have hj' := cliqueFinset_subset_neighborFinset k p j hj
          rwa [hanch] at hj'
      have hnot2 : (Sum.inl ⟨i.val + 1, by omega⟩ : SharpnessVert k p) ∉ cliqueFinset k p j := by
        simp [cliqueFinset]
      have hnot1 : (Sum.inl ⟨i.val - 1, by omega⟩ : SharpnessVert k p) ∉
          insert (Sum.inl ⟨i.val + 1, by omega⟩) (cliqueFinset k p j) := by
        simp only [Finset.mem_insert, Sum.inl.injEq, Fin.mk.injEq, not_or]
        refine ⟨by omega, ?_⟩
        simp [cliqueFinset]
      have hcard : S.card = p + 2 := by
        simp only [S, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
          card_cliqueFinset]
      have hle := Finset.card_le_card hsub
      omega

/-- Every vertex of `sharpnessGraph k p` has degree at least `p` when `k ≥ 1` and `p ≥ 1`. -/
private theorem p_le_degree_sharpnessGraph {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (v : SharpnessVert k p) : p ≤ (sharpnessGraph k p).degree v := by
  rcases v with i | ⟨j, q⟩
  · have h := degree_sharpnessGraph_inl_ge hk hp i
    omega
  · rw [degree_sharpnessGraph_inr]

/-- Exact independent degree sum $\sigma_{k+3}(G) = (k + 3)p$ for `sharpnessGraph k p`. -/
theorem minIndepDegreeSum_sharpnessGraph {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    minIndepDegreeSum (sharpnessGraph k p) (k + 3) = (((k + 3) * p : ℕ) : ℕ∞) := by
  let f : Fin (k + 3) → SharpnessVert k p := fun j ↦ Sum.inr (j, ⟨0, hp⟩)
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h
    exact (Prod.mk.inj (Sum.inr.inj h)).1
  let S : Finset (SharpnessVert k p) := Finset.univ.image f
  have hS : (sharpnessGraph k p).IsNIndepSet (k + 3) S := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j₂, _, rfl⟩
      simp only [f, sharpnessGraph_adj_inr_inr] at hadj
      exact hadj.2 rfl
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ v ∈ S, (sharpnessGraph k p).degree v = (k + 3) * p := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
    have hdeg : ∀ j : Fin (k + 3), (sharpnessGraph k p).degree (f j) = p :=
      fun j ↦ degree_sharpnessGraph_inr k p j ⟨0, hp⟩
    simp [hdeg]
  refine minIndepDegreeSum_eq_of_isNIndepSet_and_le hS hsum ?_
  intro U hU
  calc (k + 3) * p = U.card * p := by rw [hU.2]
    _ = ∑ _v ∈ U, p := by simp
    _ ≤ ∑ v ∈ U, (sharpnessGraph k p).degree v :=
      Finset.sum_le_sum fun v _ ↦ p_le_degree_sharpnessGraph hk hp v

/-- Expressed in terms of the order $n = |V(G)|$, `sharpnessGraph k p` satisfies
$\sigma_{k+3}(G) = n - k - 1$. -/
theorem minIndepDegreeSum_sharpnessGraph_eq_order_sub {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    minIndepDegreeSum (sharpnessGraph k p) (k + 3) =
      ((Fintype.card (SharpnessVert k p) - k - 1 : ℕ) : ℕ∞) := by
  rw [minIndepDegreeSum_sharpnessGraph hk hp, card_sharpnessVert]
  congr 1
  omega

end DegreeAndSigma

/-! ### 4. Lower Bound $|L(T)| + |B(T)| \ge 2k + 4$ for Every Spanning Tree -/

section SpanningTreeLowerBound

/-- Along any walk from a vertex satisfying `P` to a vertex violating `P`, some step crosses from
`P` to `¬ P`. -/
private theorem exists_adj_crossing_of_walk {V : Type*} {T : SimpleGraph V} {P : V → Prop}
    {u v : V} (w : T.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : V, T.Adj a b ∧ P a ∧ ¬ P b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons a b c hab w' ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, hb⟩

/-- Every path edge `{inl m, inl (m + 1)}` is a bridge of `sharpnessGraph k p`, hence lies in every
spanning tree `T`. -/
private theorem adj_path_edge_of_isTree {k p : ℕ} {T : SimpleGraph (SharpnessVert k p)}
    (hTG : T ≤ sharpnessGraph k p) (hT : T.IsTree) {m : ℕ} (hm : m < k) :
    T.Adj (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, by omega⟩) := by
  let P : SharpnessVert k p → Prop := fun v ↦ match v with
    | Sum.inl a => a.val ≤ m
    | Sum.inr (j, _) => (sharpnessAnchor k j).val ≤ m
  have hu : P (Sum.inl ⟨m, by omega⟩) := le_rfl
  have hv : ¬ P (Sum.inl ⟨m + 1, by omega⟩) := by simp [P]
  obtain ⟨w⟩ := hT.connected (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, by omega⟩)
  obtain ⟨a, b, hab, ha, hb⟩ := exists_adj_crossing_of_walk w hu hv
  have habG : (sharpnessGraph k p).Adj a b := hTG hab
  rcases a with i₁ | ⟨j₁, q₁⟩ <;> rcases b with i₂ | ⟨j₂, q₂⟩
  · simp only [sharpnessGraph_adj_inl_inl] at habG
    simp only [P] at ha hb
    have h1 : i₁ = ⟨m, by omega⟩ := Fin.ext (by simp only; omega)
    have h2 : i₂ = ⟨m + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rwa [← h1, ← h2]
  · simp only [sharpnessGraph_adj_inl_inr] at habG
    simp only [P, ← habG] at ha hb
    exact absurd ha hb
  · simp only [sharpnessGraph_adj_inr_inl] at habG
    simp only [P, ← habG] at ha hb
    exact absurd ha hb
  · simp only [sharpnessGraph_adj_inr_inr] at habG
    simp only [P, habG.1] at ha hb
    exact absurd ha hb

/-- Every clique `D_j` must send at least one edge of a spanning tree `T` to its anchor path
vertex `inl (sharpnessAnchor k j)`. -/
private theorem exists_adj_anchor_clique_of_isTree {k p : ℕ} (hp : 1 ≤ p)
    {T : SimpleGraph (SharpnessVert k p)} (hTG : T ≤ sharpnessGraph k p) (hT : T.IsTree)
    (j : Fin (k + 3)) :
    ∃ q : Fin p, T.Adj (Sum.inl (sharpnessAnchor k j)) (Sum.inr (j, q)) := by
  let Q : SharpnessVert k p → Prop := fun v ↦ match v with
    | Sum.inl _ => False
    | Sum.inr (j', _) => j' = j
  have hu : Q (Sum.inr (j, ⟨0, hp⟩)) := rfl
  have hv : ¬ Q (Sum.inl (sharpnessAnchor k j)) := by simp [Q]
  obtain ⟨w⟩ := hT.connected (Sum.inr (j, ⟨0, hp⟩)) (Sum.inl (sharpnessAnchor k j))
  obtain ⟨a, b, hab, ha, hb⟩ := exists_adj_crossing_of_walk w hu hv
  have habG : (sharpnessGraph k p).Adj a b := hTG hab
  rcases a with i₁ | ⟨j₁, q₁⟩
  · exact absurd ha (by simp [Q])
  · simp only [Q] at ha
    subst ha
    rcases b with i₂ | ⟨j₂, q₂⟩
    · simp only [sharpnessGraph_adj_inr_inl] at habG
      subst habG
      exact ⟨q₁, hab.symm⟩
    · simp only [sharpnessGraph_adj_inr_inr] at habG
      exact absurd habG.1.symm hb

/-- Every path vertex `inl i` is a branch vertex of every spanning tree `T` of
`sharpnessGraph k p` when `k ≥ 1` and `p ≥ 1`. -/
private theorem isBranchVertex_inl_of_isTree {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {T : SimpleGraph (SharpnessVert k p)} (hTG : T ≤ sharpnessGraph k p) (hT : T.IsTree)
    (i : Fin (k + 1)) : T.IsBranchVertex (Sum.inl i) := by
  rw [isBranchVertex_iff]
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hpath : T.Adj (Sum.inl (0 : Fin (k + 1))) (Sum.inl ⟨1, by omega⟩) :=
      adj_path_edge_of_isTree hTG hT (m := 0) (by omega)
    obtain ⟨q₀, hq₀⟩ := exists_adj_anchor_clique_of_isTree hp hTG hT 0
    obtain ⟨q₁, hq₁⟩ := exists_adj_anchor_clique_of_isTree hp hTG hT ⟨1, by omega⟩
    rw [sharpnessAnchor_zero] at hq₀
    rw [sharpnessAnchor_one] at hq₁
    exact ⟨Sum.inl ⟨1, by omega⟩, Sum.inr (0, q₀), Sum.inr (⟨1, by omega⟩, q₁),
      hpath, hq₀, hq₁, by simp, by simp, by simp [Fin.ext_iff]⟩
  · by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi
      have hpath : T.Adj (Sum.inl ⟨k, Nat.lt_succ_self k⟩) (Sum.inl ⟨k - 1, by omega⟩) := by
        have h := adj_path_edge_of_isTree hTG hT (m := k - 1) (by omega)
        have hEq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hEq] at h
        exact h.symm
      obtain ⟨q₁, hq₁⟩ := exists_adj_anchor_clique_of_isTree hp hTG hT ⟨k + 1, by omega⟩
      obtain ⟨q₂, hq₂⟩ := exists_adj_anchor_clique_of_isTree hp hTG hT ⟨k + 2, by omega⟩
      rw [sharpnessAnchor_penultimate] at hq₁
      rw [sharpnessAnchor_last] at hq₂
      exact ⟨Sum.inl ⟨k - 1, by omega⟩, Sum.inr (⟨k + 1, by omega⟩, q₁),
        Sum.inr (⟨k + 2, by omega⟩, q₂), hpath, hq₁, hq₂, by simp, by simp,
        by simp [Fin.ext_iff]⟩
    · have hprev : T.Adj (Sum.inl i) (Sum.inl ⟨i.val - 1, by omega⟩) := by
        have h := adj_path_edge_of_isTree hTG hT (m := i.val - 1) (by omega)
        have hEq : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hEq] at h
        exact h.symm
      have hnext : T.Adj (Sum.inl i) (Sum.inl ⟨i.val + 1, by omega⟩) :=
        adj_path_edge_of_isTree hTG hT (m := i.val) (by omega)
      obtain ⟨q, hq⟩ := exists_adj_anchor_clique_of_isTree hp hTG hT ⟨i.val + 1, by omega⟩
      have hanch : sharpnessAnchor k ⟨i.val + 1, by omega⟩ = i := by
        apply Fin.ext
        rw [sharpnessAnchor_val_of_pos_of_lt (by dsimp only; omega) (by dsimp only; omega)]
        dsimp only
        omega
      rw [hanch] at hq
      refine ⟨Sum.inl ⟨i.val - 1, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩,
        Sum.inr (⟨i.val + 1, by omega⟩, q), hprev, hnext, hq, ?_, by simp, by simp⟩
      intro h
      have hv := congrArg Fin.val (Sum.inl.inj h)
      dsimp only at hv
      omega

/-- Every clique `D_j` contains at least one leaf of any spanning tree `T` of `sharpnessGraph k p`
when `p ≥ 1`. -/
private theorem exists_isLeaf_in_clique_of_isTree {k p : ℕ} (hp : 1 ≤ p)
    {T : SimpleGraph (SharpnessVert k p)} (hTG : T ≤ sharpnessGraph k p) (hT : T.IsTree)
    (j : Fin (k + 3)) :
    ∃ q : Fin p, T.IsLeaf (Sum.inr (j, q)) := by
  let r : SharpnessVert k p := Sum.inl (sharpnessAnchor k j)
  let D : Finset (SharpnessVert k p) := cliqueFinset k p j
  have hD : D.Nonempty := ⟨Sum.inr (j, ⟨0, hp⟩),
    Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v, hvD, hvMax⟩ := Finset.exists_max_image D (fun u ↦ T.dist r u) hD
  rcases Finset.mem_image.mp hvD with ⟨q, _, rfl⟩
  refine ⟨q, ?_⟩
  have hvr : (Sum.inr (j, q) : SharpnessVert k p) ≠ r := by simp [r]
  let w : SharpnessVert k p := hT.treeParent r (Sum.inr (j, q))
  refine ⟨w, (hT.adj_treeParent hvr).symm, fun u hu ↦ ?_⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hu with hchild | hpar
  · exfalso
    have hdist : T.dist r u = T.dist r (Sum.inr (j, q)) + 1 :=
      ((hT.isChild_iff_adj_and_dist_eq (o := r)).mp hchild).2
    have hur : u ≠ r := by
      intro h
      rw [h, dist_self] at hdist
      omega
    have huG : (sharpnessGraph k p).Adj (Sum.inr (j, q)) u := hTG hu
    rcases u with i | ⟨j', q'⟩
    · simp only [sharpnessGraph_adj_inr_inl] at huG
      exact hur (congrArg Sum.inl huG)
    · simp only [sharpnessGraph_adj_inr_inr] at huG
      have huD : Sum.inr (j', q') ∈ D := by
        rw [← huG.1]
        exact Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩
      have hle := hvMax _ huD
      omega
  · exact (hT.isAncestor_treeParent_of_isChild hpar).symm

/-- Every spanning tree `T` of `sharpnessGraph k p` (`k ≥ 1, p ≥ 1`) satisfies
`|L(T)| + |B(T)| ≥ 2k + 4`. -/
theorem card_leafFinset_add_branchVertexFinset_ge_sharpnessGraph {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) {T : SimpleGraph (SharpnessVert k p)}
    (hTG : T ≤ sharpnessGraph k p) (hT : T.IsTree) :
    2 * k + 4 ≤ T.leafFinset.card + T.branchVertexFinset.card := by
  have hB : k + 1 ≤ T.branchVertexFinset.card := by
    let fB : Fin (k + 1) → SharpnessVert k p := Sum.inl
    have hsub : Finset.univ.image fB ⊆ T.branchVertexFinset := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact mem_branchVertexFinset.mpr (isBranchVertex_inl_of_isTree hk hp hTG hT i)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin] at hle
    exact hle
  have hL : k + 3 ≤ T.leafFinset.card := by
    choose qLeaf hqLeaf using fun j : Fin (k + 3) ↦
      exists_isLeaf_in_clique_of_isTree hp hTG hT j
    let fL : Fin (k + 3) → SharpnessVert k p := fun j ↦ Sum.inr (j, qLeaf j)
    have hfL : Function.Injective fL := by
      intro j₁ j₂ h
      exact (Prod.mk.inj (Sum.inr.inj h)).1
    have hsub : Finset.univ.image fL ⊆ T.leafFinset := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      exact mem_leafFinset.mpr (hqLeaf j)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfL, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  omega

end SpanningTreeLowerBound

/-! ### 5. Non-Vacuity Witness for the Main Theorem -/

section NonVacuity

/-- The star graph on `Fin 4` is $K_{1,4}$-free (every vertex has at most `3` neighbors). -/
theorem isStarFree_four_starGraph_fin4 : IsStarFree (starGraph (0 : Fin 4)) 4 := by
  classical
  rw [isStarFree_iff]
  intro v t ht hInd
  have hsub : t ⊆ (starGraph (0 : Fin 4)).neighborFinset v := by
    intro x hx
    rw [mem_neighborFinset]
    exact ht hx
  have hle : t.card ≤ (starGraph (0 : Fin 4)).degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hdeg : (starGraph (0 : Fin 4)).degree v ≤ 3 := by
    have hlt := (starGraph (0 : Fin 4)).degree_lt_card_verts v
    simp at hlt
    omega
  have hcard : t.card = 4 := hInd.2
  omega

/-- The independent degree sum $\sigma_3$ of the star graph on `Fin 4` equals `3`. -/
theorem minIndepDegreeSum_starGraph_fin4 :
    minIndepDegreeSum (starGraph (0 : Fin 4)) 3 = (3 : ℕ∞) := by
  classical
  let S : Finset (Fin 4) := {1, 2, 3}
  have hS : (starGraph (0 : Fin 4)).IsNIndepSet 3 S := by
    refine ⟨?_, by decide⟩
    intro x hx y hy hxy hadj
    simp only [S, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [starGraph_adj] at hadj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals simp at hadj
  have hdeg_pos : ∀ v : Fin 4, 1 ≤ (starGraph (0 : Fin 4)).degree v := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv : v = 0
    · subst hv
      refine Finset.card_pos.mpr ⟨1, ?_⟩
      rw [mem_neighborFinset, starGraph_adj]
      decide
    · refine Finset.card_pos.mpr ⟨0, ?_⟩
      rw [mem_neighborFinset, starGraph_adj]
      exact ⟨hv, Or.inr rfl⟩
  have hdeg_leaf : ∀ v : Fin 4, v ≠ 0 → (starGraph (0 : Fin 4)).degree v = 1 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree]
    have hnb : (starGraph (0 : Fin 4)).neighborFinset v = {0} := by
      ext u
      rw [mem_neighborFinset, Finset.mem_singleton, starGraph_adj]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · exact absurd h1 hv
        · exact h2
      · rintro rfl
        exact ⟨hv, Or.inr rfl⟩
    rw [hnb, Finset.card_singleton]
  have hsum : ∑ v ∈ S, (starGraph (0 : Fin 4)).degree v = 3 := by
    have h12 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_pair h23,
      hdeg_leaf 1 (by decide), hdeg_leaf 2 (by decide), hdeg_leaf 3 (by decide)]
    rfl
  refine minIndepDegreeSum_eq_of_isNIndepSet_and_le hS hsum ?_
  intro U hU
  calc 3 = U.card * 1 := by rw [hU.2, mul_one]
    _ = ∑ _v ∈ U, 1 := by simp
    _ ≤ ∑ v ∈ U, (starGraph (0 : Fin 4)).degree v :=
      Finset.sum_le_sum fun v _ ↦ hdeg_pos v

/-- Non-vacuity witness: the hypotheses of the main theorem (`m ≤ k + 1`, connected,
$K_{1,4}$-free, and `|V| ≤ σ_{m+2}(G) + k`) are jointly inhabited on `starGraph (0 : Fin 4)` with
finite `σ_{m+2}(G)` and a branch vertex. -/
theorem exists_nonvacuous_main_theorem_witness :
    ∃ (k m : ℕ) (G : SimpleGraph (Fin 4)),
      m ≤ k + 1 ∧
      G.Connected ∧
      IsStarFree G 4 ∧
      (Fintype.card (Fin 4) : ℕ∞) ≤ minIndepDegreeSum G (m + 2) + k ∧
      minIndepDegreeSum G (m + 2) ≠ ⊤ ∧
      G.branchVertexSet.Nonempty := by
  refine ⟨1, 1, starGraph (0 : Fin 4), by omega,
    (isStarlike_starGraph (0 : Fin 4)).isTree.connected,
    isStarFree_four_starGraph_fin4, ?_, ?_, exists_isBranchVertex_nontrivial⟩
  · rw [minIndepDegreeSum_starGraph_fin4]
    norm_num
  · rw [minIndepDegreeSum_starGraph_fin4]
    simp

end NonVacuity

end Papers.arxiv_2201_01043
