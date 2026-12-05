module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.VertexSplitEmbed

/-!
# Residual Part Independence for Tree Edge Blow-Ups (`arXiv:2206.05162`)

This module formalizes the residual-part independence lemma (`not_adj_in_part`) used in the
Case 1/2 contradiction of Theorem 1.4 (`THM:main result 1`, `main.tex:303-313`) of Cheng Chi and
Long-Tu Yuan's paper (`arXiv:2206.05162`), strictly under standard Lean axioms:

1. **Embedding target map (`psiTarget`)**: maps the vertex set of `T.edgeBlowUp (p + 1)` into
   `PsiTarget (↑(A_P \ {u})) p` around an edge `(u', u'')` inside a residual part `C' i₀`,
   establishing injectivity on `.uPrime`, `.uDoublePrime`, and `.inE` fibers as well as
   `PsiCompat i₀` adjacency preservation (`psiTarget_adj`).
2. **Evaluation and part independence (`evalPsi`, `not_adj_in_part`)**: evaluates `psiTarget`
   into `(E, B', C')` via `evalPsi` and proves `not_adj_in_part`, showing that any edge inside
   `C' i₀` yields an embedding of `T.edgeBlowUp (p + 1)` into `L`, contradicting
   `(T.edgeBlowUp (p + 1)).Free L`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

private noncomputable def psiTarget {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    (x : W ⊕ (T.edgeSet × Fin (p + 1 - 2))) : PsiTarget (↑(A_P \ {u})) p := by
  classical
  exact match x with
  | .inl w =>
    if hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u} then
      .inE ⟨.inl ⟨w, hw.choose⟩, hw.choose_spec⟩
    else
      .inB (c_W w)
  | .inr (e, k) =>
    if he : e = splitSingletonEdge U hu_nbr then
      if hk0 : k.1 = 0 then .uPrime
      else if hk1 : k.1 = 1 then .uDoublePrime
      else .inB (pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1)
    else
      psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k

private theorem psiTarget_inl_pos {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y) {w : W}
    (hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w) =
      .inE ⟨.inl ⟨w, hw.choose⟩, hw.choose_spec⟩ := by
  dsimp only [psiTarget]
  exact dite_eq_left hw

private theorem psiTarget_inl_neg {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y) {w : W}
    (hw : ¬ ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w) = .inB (c_W w) := by
  dsimp only [psiTarget]
  exact dite_eq_right hw

private theorem psiTarget_inr_e0_zero {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k : Fin (p + 1 - 2)} (hk : k.1 = 0) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj
      (.inr (splitSingletonEdge U hu_nbr, k)) = .uPrime := by
  dsimp only [psiTarget]
  rw [dite_eq_left (rfl : splitSingletonEdge U hu_nbr = splitSingletonEdge U hu_nbr),
    dite_eq_left hk]

private theorem psiTarget_inr_e0_one {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k : Fin (p + 1 - 2)} (hk : k.1 = 1) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj
      (.inr (splitSingletonEdge U hu_nbr, k)) = .uDoublePrime := by
  dsimp only [psiTarget]
  rw [dite_eq_left (rfl : splitSingletonEdge U hu_nbr = splitSingletonEdge U hu_nbr),
    dite_eq_right (by omega : k.1 ≠ 0), dite_eq_left hk]

private theorem psiTarget_inr_e0_ge2 {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {k : Fin (p + 1 - 2)} (hk0 : k.1 ≠ 0) (hk1 : k.1 ≠ 1) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj
      (.inr (splitSingletonEdge U hu_nbr, k)) =
      .inB (pickColorThree hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1) := by
  dsimp only [psiTarget]
  rw [dite_eq_left (rfl : splitSingletonEdge U hu_nbr = splitSingletonEdge U hu_nbr),
    dite_eq_right hk0, dite_eq_right hk1]

private theorem psiTarget_inr_ne {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} (he : e ≠ splitSingletonEdge U hu_nbr) (k : Fin (p + 1 - 2)) :
    psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inr (e, k)) =
      psiTargetOtherEdge hAP hu_nbr hp c_W hc_W_adj he k := by
  dsimp only [psiTarget]
  exact dite_eq_right he

private theorem psiTarget_uPrime {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {x : W ⊕ (T.edgeSet × Fin (p + 1 - 2))}
    (hx : psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x = .uPrime) :
    x = .inr (splitSingletonEdge U hu_nbr, ⟨0, by omega⟩) := by
  rcases x with w | ⟨e, k⟩
  · by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
    · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx; cases hx
    · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx; cases hx
  · by_cases he : e = splitSingletonEdge U hu_nbr
    · subst he
      by_cases hk0 : k.1 = 0
      · exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hk0))
      · by_cases hk1 : k.1 = 1
        · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk1] at hx; cases hx
        · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0 hk1] at hx; cases hx
    · rw [psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he] at hx
      exact False.elim (psiTargetOtherEdge_ne_uPrime hAP hu_nbr hp c_W hc_W_adj he k hx)

private theorem psiTarget_uDoublePrime {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {x : W ⊕ (T.edgeSet × Fin (p + 1 - 2))}
    (hx : psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x = .uDoublePrime) :
    x = .inr (splitSingletonEdge U hu_nbr, ⟨1, by omega⟩) := by
  rcases x with w | ⟨e, k⟩
  · by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
    · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx; cases hx
    · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx; cases hx
  · by_cases he : e = splitSingletonEdge U hu_nbr
    · subst he
      by_cases hk0 : k.1 = 0
      · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0] at hx; cases hx
      · by_cases hk1 : k.1 = 1
        · exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hk1))
        · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0 hk1] at hx; cases hx
    · rw [psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he] at hx
      exact False.elim
        (psiTargetOtherEdge_ne_uDoublePrime hAP hu_nbr hp c_W hc_W_adj he k hx)

private theorem psiTarget_inE_spec {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {x : W ⊕ (T.edgeSet × Fin (p + 1 - 2))} {s : ↑(A_P \ {u})}
    (hx : psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x = .inE s) :
    (∃ (w : W) (hw : w ∉ U), x = .inl w ∧ s.1 = .inl ⟨w, hw⟩) ∨
      (∃ (e : T.edgeSet) (q_A : _),
        x = .inr (e, ⟨0, by omega⟩) ∧ s.1 = .inr q_A ∧ q_A.1.2 = e) := by
  rcases x with w | ⟨e, k⟩
  · by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
    · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx
      cases hx
      exact Or.inl ⟨w, hw.choose, rfl, rfl⟩
    · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw] at hx; cases hx
  · by_cases he : e = splitSingletonEdge U hu_nbr
    · subst he
      by_cases hk0 : k.1 = 0
      · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0] at hx; cases hx
      · by_cases hk1 : k.1 = 1
        · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk1] at hx; cases hx
        · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0 hk1] at hx; cases hx
    · rw [psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he] at hx
      obtain ⟨q_A, rfl, hs_eq, hq_eq⟩ :=
        psiTargetOtherEdge_inE_spec hAP hu_nbr hp c_W hc_W_adj he hx
      exact Or.inr ⟨e, q_A, rfl, hs_eq, hq_eq⟩

private theorem psiTarget_inE_inj {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {x₁ x₂ : W ⊕ (T.edgeSet × Fin (p + 1 - 2))} {s : ↑(A_P \ {u})}
    (h1 : psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x₁ = .inE s)
    (h2 : psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x₂ = .inE s) : x₁ = x₂ := by
  rcases psiTarget_inE_spec hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h1 with
    ⟨w₁, hw₁, rfl, hs1⟩ | ⟨e₁, q₁, rfl, hs1, hq1⟩ <;>
    rcases psiTarget_inE_spec hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h2 with
      ⟨w₂, hw₂, rfl, hs2⟩ | ⟨e₂, q₂, rfl, hs2, hq2⟩
  · exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj (hs1.symm.trans hs2)))
  · cases (hs1.symm.trans hs2)
  · cases (hs1.symm.trans hs2)
  · have hq := Sum.inr.inj (hs1.symm.trans hs2)
    subst hq; rw [hq1] at hq2; subst hq2; rfl

private theorem psiTarget_adj_inl_inl {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {w₁ w₂ : W} (hadj : T.Adj w₁ w₂) :
    PsiCompat i₀
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w₁))
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w₂)) := by
  by_cases h1 : ∃ h : w₁ ∉ U, (.inl ⟨w₁, h⟩ : VertexSplitVert T U) ∈ A_P \ {u} <;>
    by_cases h2 : ∃ h : w₂ ∉ U, (.inl ⟨w₂, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
  · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h1,
      psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h2]
    have hadjP : (T.vertexSplit U).Adj (.inl ⟨w₁, h1.choose⟩) (.inl ⟨w₂, h2.choose⟩) :=
      vertexSplit_adj_inl_inl.mpr hadj
    exact False.elim
      ((isIndepVertexCover_iff.mp hAP).1 h1.choose_spec.1 h2.choose_spec.1 hadjP.ne hadjP)
  · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h1,
      psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h2]
    exact trivial
  · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h1,
      psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h2]
    exact trivial
  · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h1,
      psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj h2]
    exact hc_W_adj hadj

private theorem psiTarget_adj_inl_inr_e0 {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    (hv_nmem : v ∉ A_P)
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {w : W} {k : Fin (p + 1 - 2)}
    (hw_mem : w ∈ (splitSingletonEdge U hu_nbr : Sym2 W)) :
    PsiCompat i₀
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w))
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj
        (.inr (splitSingletonEdge U hu_nbr, k))) := by
  have hw_uv : w = vertexSplitProj u ∨ w = vertexSplitProj v := by
    rw [splitSingletonEdge_coe, Sym2.mem_iff] at hw_mem
    exact hw_mem
  have hno_inl := no_inl_in_sdiff_of_eq_proj_u_or_v hv_nmem hw_uv
  rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hno_inl]
  by_cases hk0 : k.1 = 0
  · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0]; exact hc_W w
  · by_cases hk1 : k.1 = 1
    · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk1]; exact hc_W w
    · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk0 hk1]
      have hnot := pickColorThree_notMem hu_nbr i₀ c_W hc_W hc_W_adj hk0 hk1
      rcases hw_uv with rfl | rfl
      · exact Ne.symm hnot.2.1
      · exact Ne.symm hnot.2.2

private theorem psiTarget_adj_inl_inr_ne {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {w : W} {e : T.edgeSet} {k : Fin (p + 1 - 2)}
    (he : e ≠ splitSingletonEdge U hu_nbr) (hw_mem : w ∈ (e : Sym2 W)) :
    PsiCompat i₀
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inl w))
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inr (e, k))) := by
  rw [psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he]
  set hpair := exists_split_edge_pair hAP hu_nbr he
  set p_A := hpair.choose
  set p_B := hpair.choose_spec.choose
  set hspec := hpair.choose_spec.choose_spec
  have hw_AB : w = vertexSplitProj p_A.1 ∨ w = vertexSplitProj p_B.1 := by
    rw [hspec.2.2.1, Sym2.mem_iff] at hw_mem
    exact hw_mem
  by_cases h_inl : ∃ u_A, p_A.1 = .inl u_A
  · rw [psiTargetOtherEdge_of_inl hAP hu_nbr hp c_W hc_W_adj he k h_inl]
    by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
    · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw]
      exact trivial
    · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw]
      rcases hw_AB with rfl | rfl
      · exfalso
        obtain ⟨u_A, hpA⟩ := h_inl
        exact hw (by rw [hpA, vertexSplitProj_inl]; exact ⟨u_A.2, hpA ▸ p_A.2⟩)
      · have hnot := pickColor_notMem {c_W (vertexSplitProj p_B.1)} k.1
          (by rw [Finset.card_singleton]; have := k.2; omega)
        simp only [Finset.mem_singleton] at hnot
        exact Ne.symm hnot
  · by_cases hk0 : k.1 = 0
    · rw [psiTargetOtherEdge_of_not_inl_zero hAP hu_nbr hp c_W hc_W_adj he k h_inl hk0]
      by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
      · exfalso
        rcases hpA : p_A.1 with u_A | q_A
        · exact h_inl ⟨u_A, hpA⟩
        · rcases hw_AB with rfl | rfl
          · exact (hspec.2.2.2.2 q_A hpA).2 hw
          · exact hspec.2.2.2.1 hw
      · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw]
        exact trivial
    · rw [psiTargetOtherEdge_of_not_inl_ne_zero hAP hu_nbr hp c_W hc_W_adj he k h_inl hk0]
      by_cases hw : ∃ h : w ∉ U, (.inl ⟨w, h⟩ : VertexSplitVert T U) ∈ A_P \ {u}
      · rw [psiTarget_inl_pos hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw]
        exact trivial
      · rw [psiTarget_inl_neg hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hw]
        have hadj_W : T.Adj (vertexSplitProj p_A.1) (vertexSplitProj p_B.1) := by
          rw [← vertexSplitProjHom_apply T U p_A.1, ← vertexSplitProjHom_apply T U p_B.1]
          exact (T.vertexSplitProjHom U).map_rel hspec.2.1
        have hcard2 : #{c_W (vertexSplitProj p_A.1), c_W (vertexSplitProj p_B.1)} = 2 :=
          Finset.card_pair (hc_W_adj hadj_W)
        have hnot := pickColor_notMem
          {c_W (vertexSplitProj p_A.1), c_W (vertexSplitProj p_B.1)} (k.1 - 1)
          (by rw [hcard2]; have := k.2; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hw_AB with rfl | rfl
        · exact Ne.symm hnot.1
        · exact Ne.symm hnot.2

private theorem psiTarget_adj_inr_inr {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p) (hc_W : ∀ w, c_W w ≠ i₀)
    (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {e : T.edgeSet} {k₁ k₂ : Fin (p + 1 - 2)} (hne : k₁ ≠ k₂) :
    PsiCompat i₀
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inr (e, k₁)))
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj (.inr (e, k₂))) := by
  by_cases he : e = splitSingletonEdge U hu_nbr
  · subst he
    by_cases hk10 : k₁.1 = 0
    · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk10]
      by_cases hk20 : k₂.1 = 0
      · exact False.elim (hne (Fin.ext (by omega)))
      · by_cases hk21 : k₂.1 = 1
        · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk21]; exact trivial
        · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk20 hk21]
          exact (pickColorThree_notMem hu_nbr i₀ c_W hc_W hc_W_adj hk20 hk21).1
    · by_cases hk11 : k₁.1 = 1
      · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk11]
        by_cases hk20 : k₂.1 = 0
        · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk20]; exact trivial
        · by_cases hk21 : k₂.1 = 1
          · exact False.elim (hne (Fin.ext (by omega)))
          · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk20 hk21]
            exact (pickColorThree_notMem hu_nbr i₀ c_W hc_W hc_W_adj hk20 hk21).1
      · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk10 hk11]
        by_cases hk20 : k₂.1 = 0
        · rw [psiTarget_inr_e0_zero hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk20]
          exact (pickColorThree_notMem hu_nbr i₀ c_W hc_W hc_W_adj hk10 hk11).1
        · by_cases hk21 : k₂.1 = 1
          · rw [psiTarget_inr_e0_one hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk21]
            exact (pickColorThree_notMem hu_nbr i₀ c_W hc_W hc_W_adj hk10 hk11).1
          · rw [psiTarget_inr_e0_ge2 hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hk20 hk21]
            intro heq
            exact hne (pickColorThree_inj hu_nbr i₀ c_W hc_W hc_W_adj hk10 hk11 hk20 hk21 heq)
  · rw [psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he,
      psiTarget_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he]
    by_cases h_inl : ∃ u_A, (exists_split_edge_pair hAP hu_nbr he).choose.1 = .inl u_A
    · rw [psiTargetOtherEdge_of_inl hAP hu_nbr hp c_W hc_W_adj he k₁ h_inl,
        psiTargetOtherEdge_of_inl hAP hu_nbr hp c_W hc_W_adj he k₂ h_inl]
      exact fun heq ↦ hne (Fin.ext (pickColor_inj _ _ _ heq))
    · by_cases hk10 : k₁.1 = 0 <;> by_cases hk20 : k₂.1 = 0
      · exact False.elim (hne (Fin.ext (by omega)))
      · rw [psiTargetOtherEdge_of_not_inl_zero hAP hu_nbr hp c_W hc_W_adj he k₁ h_inl hk10,
          psiTargetOtherEdge_of_not_inl_ne_zero hAP hu_nbr hp c_W hc_W_adj he k₂ h_inl hk20]
        exact trivial
      · rw [psiTargetOtherEdge_of_not_inl_ne_zero hAP hu_nbr hp c_W hc_W_adj he k₁ h_inl hk10,
          psiTargetOtherEdge_of_not_inl_zero hAP hu_nbr hp c_W hc_W_adj he k₂ h_inl hk20]
        exact trivial
      · rw [psiTargetOtherEdge_of_not_inl_ne_zero hAP hu_nbr hp c_W hc_W_adj he k₁ h_inl hk10,
          psiTargetOtherEdge_of_not_inl_ne_zero hAP hu_nbr hp c_W hc_W_adj he k₂ h_inl hk20]
        exact fun heq ↦ hne (Fin.ext (by have := pickColor_inj _ _ _ heq; omega))

private theorem psiTarget_adj {W : Type*} {T : SimpleGraph W} {U : Set W}
    {A_P : Set (VertexSplitVert T U)} (hAP : IsIndepVertexCover (T.vertexSplit U) A_P)
    {u v : VertexSplitVert T U} (hu_nbr : (T.vertexSplit U).neighborSet u = {v})
    (hv_nmem : v ∉ A_P) {p : ℕ} (hp : 3 ≤ p) (i₀ : Fin p) (c_W : W → Fin p)
    (hc_W : ∀ w, c_W w ≠ i₀) (hc_W_adj : ∀ {x y}, T.Adj x y → c_W x ≠ c_W y)
    {x y : W ⊕ (T.edgeSet × Fin (p + 1 - 2))} (hxy : (T.edgeBlowUp (p + 1)).Adj x y) :
    PsiCompat i₀
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj x)
      (psiTarget hAP hu_nbr hp i₀ c_W hc_W hc_W_adj y) := by
  rcases x with w₁ | ⟨e₁, k₁⟩ <;> rcases y with w₂ | ⟨e₂, k₂⟩
  · rw [edgeBlowUp_adj_inl_inl] at hxy
    exact psiTarget_adj_inl_inl hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hxy
  · rw [edgeBlowUp_adj_inl_inr] at hxy
    by_cases he : e₂ = splitSingletonEdge U hu_nbr
    · subst he
      exact psiTarget_adj_inl_inr_e0 hAP hu_nbr hv_nmem hp i₀ c_W hc_W hc_W_adj hxy
    · exact psiTarget_adj_inl_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he hxy
  · rw [edgeBlowUp_adj_inr_inl] at hxy
    apply PsiCompat.symm
    by_cases he : e₁ = splitSingletonEdge U hu_nbr
    · subst he
      exact psiTarget_adj_inl_inr_e0 hAP hu_nbr hv_nmem hp i₀ c_W hc_W hc_W_adj hxy
    · exact psiTarget_adj_inl_inr_ne hAP hu_nbr hp i₀ c_W hc_W hc_W_adj he hxy
  · rw [edgeBlowUp_adj_inr_inr] at hxy
    rcases hxy with ⟨rfl, hne⟩
    exact psiTarget_adj_inr_inr hAP hu_nbr hp i₀ c_W hc_W hc_W_adj hne

private def evalPsi {n p : ℕ} {S : Type*} {E : Finset (Fin n)} {B' : Fin p → Finset (Fin n)}
    (u' u'' : Fin n) (g_E : S ≃ E) {α : Type*} (ι : ∀ j : Fin p, α ↪ B' j)
    (tg : α → PsiTarget S p) (x : α) : Fin n :=
  match tg x with
  | .uPrime => u'
  | .uDoublePrime => u''
  | .inE s => (g_E s).1
  | .inB j => (ι j x).1

private theorem eval_psi_inj {n p : ℕ} {S : Type*} {L : SimpleGraph (Fin n)}
    {E : Finset (Fin n)} {B' C' : Fin p → Finset (Fin n)} {i₀ : Fin p}
    (hEB'_disj : ∀ j, Disjoint E (B' j)) (hEC'_disj : ∀ j, Disjoint E (C' j))
    (hBC'_disj : ∀ j, Disjoint (B' j) (C' j))
    (hBB'_disj : Pairwise fun a b ↦ Disjoint (B' a) (B' b))
    (hBC'_ne_disj : ∀ a b, a ≠ b → Disjoint (B' a) (C' b))
    {u' u'' : Fin n} (hu' : u' ∈ C' i₀) (hu'' : u'' ∈ C' i₀) (hu_adj : L.Adj u' u'')
    (g_E : S ≃ E) {α : Type*} (ι : ∀ j : Fin p, α ↪ B' j)
    (tg : α → PsiTarget S p)
    (htg_u1 : ∀ x, tg x = .uPrime → ∀ y, tg y = .uPrime → x = y)
    (htg_u2 : ∀ x, tg x = .uDoublePrime → ∀ y, tg y = .uDoublePrime → x = y)
    (htg_E : ∀ s x y, tg x = .inE s → tg y = .inE s → x = y) :
    Function.Injective (evalPsi u' u'' g_E ι tg) := by
  intro x y hxy
  have hdisj_BC : ∀ j, Disjoint (B' j) (C' i₀) := fun j ↦
    if hj : j = i₀ then hj ▸ hBC'_disj i₀ else hBC'_ne_disj j i₀ hj
  dsimp only [evalPsi] at hxy
  cases hx : tg x <;> cases hy : tg y <;> rw [hx, hy] at hxy <;> dsimp only at hxy
  · exact htg_u1 x hx y hy
  · exact False.elim (hu_adj.ne hxy)
  · exact False.elim (Finset.disjoint_left.mp (hEC'_disj i₀) (g_E _).2 (hxy ▸ hu'))
  · exact False.elim (Finset.disjoint_left.mp (hdisj_BC _) (ι _ y).2 (hxy ▸ hu'))
  · exact False.elim (hu_adj.ne hxy.symm)
  · exact htg_u2 x hx y hy
  · exact False.elim (Finset.disjoint_left.mp (hEC'_disj i₀) (g_E _).2 (hxy ▸ hu''))
  · exact False.elim (Finset.disjoint_left.mp (hdisj_BC _) (ι _ y).2 (hxy ▸ hu''))
  · exact False.elim (Finset.disjoint_left.mp (hEC'_disj i₀) (g_E _).2 (hxy.symm ▸ hu'))
  · exact False.elim (Finset.disjoint_left.mp (hEC'_disj i₀) (g_E _).2 (hxy.symm ▸ hu''))
  · have hs := g_E.injective (Subtype.ext hxy)
    subst hs
    exact htg_E _ x y hx hy
  · exact False.elim (Finset.disjoint_left.mp (hEB'_disj _) (g_E _).2 (hxy ▸ (ι _ y).2))
  · exact False.elim (Finset.disjoint_left.mp (hdisj_BC _) (ι _ x).2 (hxy.symm ▸ hu'))
  · exact False.elim (Finset.disjoint_left.mp (hdisj_BC _) (ι _ x).2 (hxy.symm ▸ hu''))
  · exact False.elim (Finset.disjoint_left.mp (hEB'_disj _) (g_E _).2 (hxy.symm ▸ (ι _ x).2))
  · rename_i j₁ j₂
    have hj : j₁ = j₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hBB'_disj hne) (ι j₁ x).2 (hxy ▸ (ι j₂ y).2)
    subst hj
    exact (ι j₁).injective (Subtype.ext hxy)

private theorem eval_psi_adj {n p : ℕ} {S : Type*} {L : SimpleGraph (Fin n)}
    {E : Finset (Fin n)} {B' C' : Fin p → Finset (Fin n)} {i₀ : Fin p}
    (hB'_adj : ∀ a b, a ≠ b → ∀ x ∈ B' a, ∀ y ∈ B' b, L.Adj x y)
    (hEB'_adj : ∀ x ∈ E, ∀ j, ∀ y ∈ B' j, L.Adj x y)
    (hC'_complete : ∀ i, ∀ x ∈ C' i, ∀ j, i ≠ j → ∀ y ∈ B' j, L.Adj x y)
    {u' u'' : Fin n} (hu' : u' ∈ C' i₀) (hu'' : u'' ∈ C' i₀) (hu_adj : L.Adj u' u'')
    (g_E : S ≃ E) {α : Type*} (ι : ∀ j : Fin p, α ↪ B' j)
    (tg : α → PsiTarget S p) {x y : α} (hcomp : PsiCompat i₀ (tg x) (tg y)) :
    L.Adj (evalPsi u' u'' g_E ι tg x) (evalPsi u' u'' g_E ι tg y) := by
  dsimp only [evalPsi]
  cases hx : tg x with
  | uPrime =>
    cases hy : tg y with
    | uPrime => rw [hx, hy] at hcomp; exact False.elim hcomp
    | uDoublePrime => exact hu_adj
    | inE _ => rw [hx, hy] at hcomp; exact False.elim hcomp
    | inB j =>
      rw [hx, hy] at hcomp
      exact hC'_complete i₀ u' hu' j (Ne.symm hcomp) _ (ι j y).2
  | uDoublePrime =>
    cases hy : tg y with
    | uPrime => exact hu_adj.symm
    | uDoublePrime => rw [hx, hy] at hcomp; exact False.elim hcomp
    | inE _ => rw [hx, hy] at hcomp; exact False.elim hcomp
    | inB j =>
      rw [hx, hy] at hcomp
      exact hC'_complete i₀ u'' hu'' j (Ne.symm hcomp) _ (ι j y).2
  | inE s =>
    cases hy : tg y with
    | uPrime => rw [hx, hy] at hcomp; exact False.elim hcomp
    | uDoublePrime => rw [hx, hy] at hcomp; exact False.elim hcomp
    | inE _ => rw [hx, hy] at hcomp; exact False.elim hcomp
    | inB j => exact hEB'_adj (g_E s).1 (g_E s).2 j (ι j y).1 (ι j y).2
  | inB j =>
    cases hy : tg y with
    | uPrime =>
      rw [hx, hy] at hcomp
      exact (hC'_complete i₀ u' hu' j (Ne.symm hcomp) _ (ι j x).2).symm
    | uDoublePrime =>
      rw [hx, hy] at hcomp
      exact (hC'_complete i₀ u'' hu'' j (Ne.symm hcomp) _ (ι j x).2).symm
    | inE s => exact (hEB'_adj (g_E s).1 (g_E s).2 j (ι j x).1 (ι j x).2).symm
    | inB j' =>
      rw [hx, hy] at hcomp
      exact hB'_adj j j' hcomp _ (ι j x).2 _ (ι j' y).2

/-- In a `(T.edgeBlowUp (p + 1))`-free graph `L : SimpleGraph (Fin n)` equipped with a clean
split `(E, B', C')` around a finite tree `T` with covering bipartition `(A, B)` satisfying
`A.ncard ≤ B.ncard` and `T.minDegreeOn A = 1`, each residual part `C' i₀` is an independent set
in `L`. -/
theorem not_adj_in_part {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {p : ℕ} (hp : 3 ≤ p) {A B : Set W} (hAB : T.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard) (hmin : T.minDegreeOn A = 1)
    {n n₄ : ℕ} {L : SimpleGraph (Fin n)} (hL_free : (T.edgeBlowUp (p + 1)).Free L)
    (hm_n₄ : Nat.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ n₄)
    {E : Finset (Fin n)} {B' C' : Fin p → Finset (Fin n)}
    (hE_card : #E = treeBlowUpParamQ T p - 1)
    (hB'_card : ∀ i, (B' i).card = n₄)
    (hEB'_disj : ∀ i, Disjoint E (B' i)) (hEC'_disj : ∀ i, Disjoint E (C' i))
    (hBC'_disj : ∀ i, Disjoint (B' i) (C' i))
    (hBB'_disj : Pairwise fun i j ↦ Disjoint (B' i) (B' j))
    (hBC'_ne_disj : ∀ i j, i ≠ j → Disjoint (B' i) (C' j))
    (hB'_adj : ∀ i j, i ≠ j → ∀ x ∈ B' i, ∀ y ∈ B' j, L.Adj x y)
    (hEB'_adj : ∀ x ∈ E, ∀ i, ∀ y ∈ B' i, L.Adj x y)
    (hC'_complete : ∀ i, ∀ x ∈ C' i, ∀ j, i ≠ j → ∀ y ∈ B' j, L.Adj x y) :
    ∀ i₀ : Fin p, L.IsIndepSet (C' i₀ : Set (Fin n)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Fintype (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) := Fintype.ofFinite _
  intro i₀ u' hu' u'' hu'' _ hu_adj
  obtain ⟨U, A_P, u, v, hAP_ic, hAP_card, hu_mem, hu_nbr, hv_nmem⟩ :=
    exists_vertexSplit_isIndepVertexCover_singleton_neighbor hT hp hAB hcov hle hmin
  obtain ⟨c_W, hc_W⟩ := exists_coloring_avoiding hAB.isBipartite hp i₀
  have hS_ncard : (A_P \ {u}).ncard = #E := by
    rw [Set.ncard_sdiff_singleton_of_mem hu_mem, hAP_card, hE_card]
  have hS_card : Fintype.card ↑(A_P \ {u}) = Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hS_ncard, Fintype.card_coe]
  let g_E : ↑(A_P \ {u}) ≃ E := Fintype.equivOfCardEq hS_card
  have hle_B :
      ∀ j : Fin p, Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ Fintype.card (B' j) :=
    fun j ↦ by
      rw [← Nat.card_eq_fintype_card, Fintype.card_coe, hB'_card j]
      exact hm_n₄
  let ι : ∀ j : Fin p, (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ↪ B' j := fun j ↦
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (hle_B j)).trans (Fintype.equivFin (B' j)).symm.toEmbedding)
  let tg := psiTarget hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h)
  let ψ : W ⊕ (T.edgeSet × Fin (p + 1 - 2)) → Fin n := evalPsi u' u'' g_E ι tg
  have hψ_inj : Function.Injective ψ :=
    eval_psi_inj hEB'_disj hEC'_disj hBC'_disj hBB'_disj hBC'_ne_disj hu' hu'' hu_adj
      g_E ι tg
      (fun x hx y hy ↦
        (psiTarget_uPrime hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hx).trans
          (psiTarget_uPrime hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hy).symm)
      (fun x hx y hy ↦
        (psiTarget_uDoublePrime hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hx).trans
          (psiTarget_uDoublePrime hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hy).symm)
      (fun _ x y hx hy ↦
        psiTarget_inE_inj hAP_ic hu_nbr hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hx hy)
  have hψ_adj : ∀ {x y : W ⊕ (T.edgeSet × Fin (p + 1 - 2))},
      (T.edgeBlowUp (p + 1)).Adj x y → L.Adj (ψ x) (ψ y) := fun hxy ↦
    eval_psi_adj hB'_adj hEB'_adj hC'_complete hu' hu'' hu_adj g_E ι tg
      (psiTarget_adj hAP_ic hu_nbr hv_nmem hp i₀ c_W hc_W (fun h ↦ c_W.valid h) hxy)
  exact hL_free ⟨{ toHom := { toFun := ψ, map_rel' := hψ_adj }, injective' := hψ_inj }⟩

end Papers.arxiv_2206_05162
