module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
   word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
   https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeBruijnGraph

/-!
# Simplified de Bruijn Graphs `S(n, k)`

This module introduces the paper's notation `simplifiedDeBruijnGraph n k` for the simplified de
Bruijn graph $S(n, k)$ over the $k$-letter alphabet $\{0, 1, \dots, k - 1\}$ (Section 1.2 of
Petyuk, *On word-representability of simplified de Bruijn graphs*, arXiv:2210.14762), instantiated
directly on the canonical `PaperLib` carrier `deBruijnGraph (Fin k) n`, and proves the
hereditary induced-subgraph embedding $S(n, k) \hookrightarrow_g S(n, k')$ for $k \le k'$.
-/

namespace Papers.arxiv_2210_14762

public section

/-- The simplified de Bruijn graph $S(n, k)$ over the $k$-letter alphabet `Fin k` (Section 1.2),
defined directly as the canonical simple graph `deBruijnGraph (Fin k) n` obtained from the
de Bruijn digraph $B(n, k)$ by removing orientations, loops, and parallel edges. -/
abbrev simplifiedDeBruijnGraph (n k : ℕ) : SimpleGraph (DeBruijnVertex (Fin k) n) :=
  deBruijnGraph (Fin k) n

/-- Lifting a word vertex along an injective alphabet map is injective. -/
lemma deBruijnVertex_map_injective {α β : Type*} {n : ℕ} {f : α → β}
    (hf : Function.Injective f) :
    Function.Injective (DeBruijnVertex.map f : DeBruijnVertex α n → DeBruijnVertex β n) := by
  intro u v h
  apply DeBruijnVertex.ext
  have hval := congrArg DeBruijnVertex.val h
  simp only [DeBruijnVertex.val_map] at hval
  exact List.map_injective_iff.mpr hf hval

/-- Lifting a word vertex along an injective alphabet map preserves and reflects `DeBruijnAdj`. -/
lemma deBruijnAdj_map_iff {α β : Type*} {n : ℕ} {f : α → β} (hf : Function.Injective f)
    (u v : DeBruijnVertex α n) :
    DeBruijnAdj (u.map f) (v.map f) ↔ DeBruijnAdj u v := by
  simp only [deBruijnAdj_iff, DeBruijnVertex.val_map]
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    cases h_u : u.val with
    | nil =>
      rw [h_u] at hu
      simp at hu
    | cons a₀ xs =>
      rw [h_u] at hu
      simp only [List.map_cons, List.cons.injEq] at hu
      rcases List.eq_nil_or_concat v.val with hnil | ⟨ys, b₀, h_v⟩
      · rw [hnil] at hv
        simp at hv
      · rw [h_v, List.concat_eq_append] at hv
        simp only [List.map_append, List.map_singleton] at hv
        have hlen : (ys.map f).length = x.length := by
          have h1 := congrArg List.length hv
          simp at h1
          simpa using h1
        have hxy : ys.map f = xs.map f := (List.append_inj hv hlen).1.trans hu.2.symm
        have hys : ys = xs := List.map_injective_iff.mpr hf hxy
        exact ⟨xs, a₀, b₀, rfl, by rw [h_v, List.concat_eq_append, hys]⟩
  · rintro ⟨x, a, b, hu, hv⟩
    exact ⟨x.map f, f a, f b, by rw [hu, List.map_cons],
      by rw [hv, List.map_append, List.map_singleton]⟩

/-- Any injective alphabet map `f : α → β` induces a graph embedding
`deBruijnGraph α n ↪g deBruijnGraph β n`. -/
def deBruijnGraphEmbeddingOfInjective {α β : Type*} (n : ℕ) {f : α → β}
    (hf : Function.Injective f) : deBruijnGraph α n ↪g deBruijnGraph β n where
  toFun := DeBruijnVertex.map f
  inj' := deBruijnVertex_map_injective hf
  map_rel_iff' {u v} := by
    change (deBruijnGraph β n).Adj (u.map f) (v.map f) ↔ (deBruijnGraph α n).Adj u v
    simp only [deBruijnGraph_adj, deBruijnAdj_map_iff hf]
    exact and_congr_left' (deBruijnVertex_map_injective hf).ne_iff

/-- Evaluating `deBruijnGraphEmbeddingOfInjective` on a vertex. -/
@[simp]
lemma deBruijnGraphEmbeddingOfInjective_apply {α β : Type*} (n : ℕ) {f : α → β}
    (hf : Function.Injective f) (u : DeBruijnVertex α n) :
    deBruijnGraphEmbeddingOfInjective n hf u = u.map f := by
  rfl

/-- For `k ≤ k'`, the simplified de Bruijn graph $S(n, k)$ embeds as an induced subgraph of
$S(n, k')$ via the canonical inclusion `Fin.castLE hk : Fin k → Fin k'` (Section 3). -/
def simplifiedDeBruijnGraphEmbedding {n k k' : ℕ} (hk : k ≤ k') :
    simplifiedDeBruijnGraph n k ↪g simplifiedDeBruijnGraph n k' :=
  deBruijnGraphEmbeddingOfInjective n (Fin.castLE_injective hk)

/-- Evaluating `simplifiedDeBruijnGraphEmbedding` on a vertex. -/
@[simp]
lemma simplifiedDeBruijnGraphEmbedding_apply {n k k' : ℕ} (hk : k ≤ k')
    (u : DeBruijnVertex (Fin k) n) :
    simplifiedDeBruijnGraphEmbedding hk u = u.map (Fin.castLE hk) := by
  rfl

end

end Papers.arxiv_2210_14762
