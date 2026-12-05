module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aymen Takie Eddine Selmi, Mohamed Faouzi
   Zerarka, Abdelhakim Cheriet, "Dilation two embedding one-by-one particular sub-quadtree into
   M-dimentional crossed cubes", arXiv:2208.11172, https://arxiv.org/abs/2208.11172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11172.EmbedPQT8

import Mathlib.Tactic.IntervalCases

/-!
# Main Theorems: Dilation-Two Embedding of `PQT_n` into `CQ_m`

This module assembles the complete dilation-`2` embedding family
`pqtEmbedding n : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n))` for all `n : ℕ`
and proves all main results of Selmi, Zerarka, and Cheriet (`arXiv:2208.11172`):

* `lemma_1` (`main.tex:304-305`): one-by-one vertex embedding of `PQT_n` into `CQ_{dimCQ n}`
  for `n < 5`.
* `lemma_2` (`main.tex:370`): one-by-one vertex embedding of `PQT_5` into `CQ_7`.
* `theorem_1` (`main.tex:434`): one-by-one vertex embedding of `PQT_n` into `CQ_{dimCQ n}`
  for `n > 5`.
* `lemma_3` (`main.tex:590-591`): dilation-`2` one-by-one edge embedding of `PQT_n` into
  `CQ_{dimCQ n}` for `n < 5` (exact dilation `2` for `2 ≤ n < 5`).
* `lemma_4` (`main.tex:630-631`): for all `n ≥ 5`, every sub-`PQT_5` of `PQT_n` embeds with
  dilation `2` onto paths wholly contained inside a dedicated sub-`CQ_7` of `CQ_{dimCQ n}`,
  with distinct sub-`PQT_5`s assigned to disjoint sub-`CQ_7`s.
* `theorem_2` (`main.tex:683`): dilation-`2` one-by-one edge embedding of `PQT_n` into
  `CQ_{dimCQ n}` for all `n > 5` (exact dilation `2`).
* Counterexample and repair theorems verifying the crossed-cube adjacency discrepancies in
  Table 7 (`main.tex:643, 647, 652-653`) and Table 9 (`main.tex:750`).
-/

public section

namespace Papers.arxiv_2208_11172

open SimpleGraph

/-! ### 1. Cast-Free Inductive Family for `n = 6, 7` and `n ≥ 8` -/

private noncomputable def embedPQT6 : GraphEmbedding (pqtGraph 6) (crossedCubeGraph 9) :=
  liftPQTEmbeddingTwo (by omega) embedPQT5 embedPQT5_root

private theorem embedPQT6_root :
    embedPQT6.toFun (KAryTreeVertex.root (by omega : 1 ≤ 6)) = allZeros 9 :=
  liftPQTEmbeddingTwo_root (by omega) embedPQT5 embedPQT5_root

private theorem embedPQT6_hasRouteDilationLe : embedPQT6.HasRouteDilationLe 2 :=
  liftPQTEmbeddingTwo_hasRouteDilationLe (by omega) embedPQT5 embedPQT5_root
    embedPQT5_hasRouteDilationLe

private theorem embedPQT6_dilation_eq_two :
    embeddingDilation (pqtGraph 6) (crossedCubeGraph 9) embedPQT6.toFun = 2 :=
  liftPQTEmbeddingTwo_dilation_eq_two (by omega) embedPQT5 embedPQT5_root
    embedPQT5_hasRouteDilationLe

private noncomputable def embedPQT7 : GraphEmbedding (pqtGraph 7) (crossedCubeGraph 11) :=
  liftPQTEmbeddingTwo (by omega) embedPQT6 embedPQT6_root

private theorem embedPQT7_root :
    embedPQT7.toFun (KAryTreeVertex.root (by omega : 1 ≤ 7)) = allZeros 11 :=
  liftPQTEmbeddingTwo_root (by omega) embedPQT6 embedPQT6_root

private theorem embedPQT7_hasRouteDilationLe : embedPQT7.HasRouteDilationLe 2 :=
  liftPQTEmbeddingTwo_hasRouteDilationLe (by omega) embedPQT6 embedPQT6_root
    embedPQT6_hasRouteDilationLe

private theorem embedPQT7_dilation_eq_two :
    embeddingDilation (pqtGraph 7) (crossedCubeGraph 11) embedPQT7.toFun = 2 :=
  liftPQTEmbeddingTwo_dilation_eq_two (by omega) embedPQT6 embedPQT6_root
    embedPQT6_hasRouteDilationLe

private noncomputable def embedPQTFrom8Aux : (k : ℕ) →
    { e : GraphEmbedding (pqtGraph (8 + k)) (crossedCubeGraph (12 + 2 * k)) //
      e.toFun (KAryTreeVertex.root (by omega : 1 ≤ 8 + k)) = allZeros (12 + 2 * k) }
  | 0 => ⟨embedPQT8, embedPQT8_root⟩
  | k + 1 =>
    ⟨liftPQTEmbeddingTwo (by omega : 1 ≤ 8 + k) (embedPQTFrom8Aux k).1 (embedPQTFrom8Aux k).2,
     liftPQTEmbeddingTwo_root (by omega : 1 ≤ 8 + k)
       (embedPQTFrom8Aux k).1 (embedPQTFrom8Aux k).2⟩

private theorem embedPQTFrom8Aux_hasRouteDilationLe :
    ∀ k : ℕ, (embedPQTFrom8Aux k).1.HasRouteDilationLe 2
  | 0 => embedPQT8_hasRouteDilationLe
  | k + 1 =>
    liftPQTEmbeddingTwo_hasRouteDilationLe (by omega : 1 ≤ 8 + k)
      (embedPQTFrom8Aux k).1 (embedPQTFrom8Aux k).2 (embedPQTFrom8Aux_hasRouteDilationLe k)

private theorem embedPQTFrom8Aux_dilation_eq_two :
    ∀ k : ℕ,
      embeddingDilation (pqtGraph (8 + k)) (crossedCubeGraph (12 + 2 * k))
        (embedPQTFrom8Aux k).1.toFun = 2
  | 0 => embedPQT8_dilation_eq_two
  | k + 1 =>
    liftPQTEmbeddingTwo_dilation_eq_two (by omega : 1 ≤ 8 + k)
      (embedPQTFrom8Aux k).1 (embedPQTFrom8Aux k).2 (embedPQTFrom8Aux_hasRouteDilationLe k)

private theorem dimCQ_add_eight (k : ℕ) : dimCQ (k + 8) = 12 + 2 * k := by
  induction k with
  | zero => exact dimCQ_eight
  | succ k ih =>
    have hstep : dimCQ (k + 8 + 1) = dimCQ (k + 8) + 2 := dimCQ_succ_of_eight_le (by omega)
    have heq : k + 1 + 8 = k + 8 + 1 := by omega
    rw [heq, hstep, ih]
    omega

/-! ### 2. Sub-`PQT_5` Containment in Sub-`CQ_7` Under the `+2` Lift -/

private def SubPQT5InSubCQ7 {n m : ℕ} (hn : 5 ≤ n) (hm : 7 ≤ m)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m)) : Prop :=
  ∃ subPref : (Fin (n - 5) → Fin 3) → (Fin (m - 7) → Bool),
    Function.Injective subPref ∧
    (∀ (pref : Fin (n - 5) → Fin 3) (s : PQTVertex 5),
      InSubCQ hm (subPref pref) (e.toFun (subPQT5Embedding hn pref s))) ∧
    (∀ (pref : Fin (n - 5) → Fin 3) {u v : PQTVertex 5} (h : (pqtGraph 5).Adj u v),
      ∀ x ∈ (e.route ((subPQT5Embedding hn pref).map_rel_iff.2 h)).support,
        InSubCQ hm (subPref pref) x)

private theorem subPQT5Embedding_succ_eq_cons {n : ℕ} (hn : 5 ≤ n)
    (pref : Fin (n + 1 - 5) → Fin 3) (s : PQTVertex 5) :
    subPQT5Embedding (by omega : 5 ≤ n + 1) pref s =
      (subPQT5Embedding hn (fun i ↦ pref ⟨i.1 + 1, by omega⟩) s).cons (pref ⟨0, by omega⟩) := by
  apply KAryTreeVertex.ext
  rw [subPQT5Embedding_path, KAryTreeVertex.path_cons, subPQT5Embedding_path, ← List.cons_append]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    cases i with
    | zero => simp
    | succ j => simp

private def liftSubCQ7Prefix {n m : ℕ} (hn : 5 ≤ n) (hm : 7 ≤ m)
    (subPref : (Fin (n - 5) → Fin 3) → (Fin (m - 7) → Bool))
    (pref : Fin (n + 1 - 5) → Fin 3) : Fin (m + 2 - 7) → Bool :=
  fun j ↦ prependTwo (branchBits (pref ⟨0, by omega⟩)).1
    (branchBits (pref ⟨0, by omega⟩)).2
    (subPref (fun i ↦ pref ⟨i.1 + 1, by omega⟩))
    ⟨j.1, by omega⟩

private theorem branchBits_injective : Function.Injective branchBits := by
  intro a b h
  let f : PQTVertex 1 → (Fin 0 → Bool) := fun _ ↦ allZeros 0
  let r : PQTVertex 1 := KAryTreeVertex.root (by omega : 1 ≤ 1)
  have h1 : liftVertexTwo f (r.cons a) = liftVertexTwo f (r.cons b) := by
    rw [liftVertexTwo_cons, liftVertexTwo_cons, h]
  have hf : Function.Injective f := fun u v _ ↦ by
    have hu : u.path = [] := List.eq_nil_of_length_eq_zero (by have := u.length_lt; omega)
    have hv : v.path = [] := List.eq_nil_of_length_eq_zero (by have := v.length_lt; omega)
    exact KAryTreeVertex.ext (hu.trans hv.symm)
  have hp := congrArg KAryTreeVertex.path (liftVertexTwo_injective hf h1)
  rw [KAryTreeVertex.path_cons, KAryTreeVertex.path_cons] at hp
  exact (List.cons.inj hp).1

private theorem liftSubCQ7Prefix_injective {n m : ℕ} (hn : 5 ≤ n) (hm : 7 ≤ m)
    {subPref : (Fin (n - 5) → Fin 3) → (Fin (m - 7) → Bool)}
    (hinj : Function.Injective subPref) :
    Function.Injective (liftSubCQ7Prefix hn hm subPref) := by
  intro p₁ p₂ h
  have hp : prependTwo (branchBits (p₁ ⟨0, by omega⟩)).1 (branchBits (p₁ ⟨0, by omega⟩)).2
      (subPref (fun i ↦ p₁ ⟨i.1 + 1, by omega⟩)) =
      prependTwo (branchBits (p₂ ⟨0, by omega⟩)).1 (branchBits (p₂ ⟨0, by omega⟩)).2
        (subPref (fun i ↦ p₂ ⟨i.1 + 1, by omega⟩)) := by
    funext j
    exact congrFun h ⟨j.1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := prependTwo_inj hp
  have h0 : p₁ ⟨0, by omega⟩ = p₂ ⟨0, by omega⟩ :=
    branchBits_injective (Prod.ext h1 h2)
  have htail : (fun i : Fin (n - 5) ↦ p₁ ⟨i.1 + 1, by omega⟩) =
      (fun i : Fin (n - 5) ↦ p₂ ⟨i.1 + 1, by omega⟩) := hinj h3
  funext i
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => exact h0
  | succ j => exact congrFun htail ⟨j, by omega⟩

private theorem inSubCQ_prependTwo {n m : ℕ} (hn : 5 ≤ n) (hm : 7 ≤ m)
    (subPref : (Fin (n - 5) → Fin 3) → (Fin (m - 7) → Bool))
    (pref : Fin (n + 1 - 5) → Fin 3) {y : Fin m → Bool}
    (hy : InSubCQ hm (subPref (fun i ↦ pref ⟨i.1 + 1, by omega⟩)) y) :
    InSubCQ (by omega : 7 ≤ m + 2) (liftSubCQ7Prefix hn hm subPref pref)
      (prependTwo (branchBits (pref ⟨0, by omega⟩)).1
        (branchBits (pref ⟨0, by omega⟩)).2 y) := by
  rw [inSubCQ_iff] at hy ⊢
  intro j
  dsimp only [liftSubCQ7Prefix]
  by_cases hj : j.1 < m - 7
  · have h1 : (⟨7 + j.1, by omega⟩ : Fin (m + 2)) =
        ⟨(⟨7 + j.1, by omega⟩ : Fin m).1, by omega⟩ := rfl
    have h2 : (⟨j.1, by omega⟩ : Fin (m - 7 + 2)) =
        ⟨(⟨j.1, hj⟩ : Fin (m - 7)).1, by omega⟩ := rfl
    rw [h1, prependTwo_low, h2, prependTwo_low]
    exact hy ⟨j.1, hj⟩
  · by_cases hjeq : j.1 = m - 7
    · have h1 : (⟨7 + j.1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨j.1, by omega⟩ : Fin (m - 7 + 2)) = ⟨m - 7, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, prependTwo_mid, prependTwo_mid]
    · have h1 : (⟨7 + j.1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨j.1, by omega⟩ : Fin (m - 7 + 2)) = ⟨m - 7 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, prependTwo_high, prependTwo_high]

private theorem liftPQTEmbeddingTwo_subPQT5 {n m : ℕ} (hn : 5 ≤ n) (hm : 7 ≤ m)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root (by omega : 1 ≤ n)) = allZeros m)
    (hsub : SubPQT5InSubCQ7 hn hm e) :
    SubPQT5InSubCQ7 (by omega : 5 ≤ n + 1) (by omega : 7 ≤ m + 2)
      (liftPQTEmbeddingTwo (by omega : 1 ≤ n) e hroot) := by
  obtain ⟨subPref, hinj, hvert, hroute⟩ := hsub
  refine ⟨liftSubCQ7Prefix hn hm subPref, liftSubCQ7Prefix_injective hn hm hinj, ?_, ?_⟩
  · intro pref s
    rw [subPQT5Embedding_succ_eq_cons hn pref s, liftPQTEmbeddingTwo_toFun, liftVertexTwo_cons]
    exact inSubCQ_prependTwo hn hm subPref pref (hvert _ s)
  · intro pref u v h x hx
    let tail : Fin (n - 5) → Fin 3 := fun i ↦ pref ⟨i.1 + 1, by omega⟩
    let b : Fin 3 := pref ⟨0, by omega⟩
    have hu : subPQT5Embedding (by omega : 5 ≤ n + 1) pref u =
        (subPQT5Embedding hn tail u).cons b := subPQT5Embedding_succ_eq_cons hn pref u
    have hv : subPQT5Embedding (by omega : 5 ≤ n + 1) pref v =
        (subPQT5Embedding hn tail v).cons b := subPQT5Embedding_succ_eq_cons hn pref v
    have hlow : (pqtGraph n).Adj (subPQT5Embedding hn tail u) (subPQT5Embedding hn tail v) :=
      (subPQT5Embedding hn tail).map_rel_iff.2 h
    have hhi : (pqtGraph (n + 1)).Adj ((subPQT5Embedding hn tail u).cons b)
        ((subPQT5Embedding hn tail v).cons b) := by
      rw [← hu, ← hv]; exact (subPQT5Embedding (by omega : 5 ≤ n + 1) pref).map_rel_iff.2 h
    have hx' : x ∈ ((liftPQTEmbeddingTwo (by omega : 1 ≤ n) e hroot).route hhi).support := by
      have hcast : ∀ {a₁ b₁ a₂ b₂ : PQTVertex (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h₁ : (pqtGraph (n + 1)).Adj a₁ b₁) (h₂ : (pqtGraph (n + 1)).Adj a₂ b₂),
          ((liftPQTEmbeddingTwo (by omega : 1 ≤ n) e hroot).route h₁).support =
          ((liftPQTEmbeddingTwo (by omega : 1 ≤ n) e hroot).route h₂).support := by
        intro a₁ b₁ a₂ b₂ ha hb h₁ h₂; subst ha; subst hb; rfl
      rw [← hcast hu hv _ hhi]
      exact hx
    obtain ⟨y, hy, rfl⟩ :=
      liftPQTEmbeddingTwo_route_cons (by omega : 1 ≤ n) e hroot b hlow hhi x hx'
    exact inSubCQ_prependTwo hn hm subPref pref (hroute tail h y hy)

private theorem embedPQT5_subPQT5 : SubPQT5InSubCQ7 (by omega : 5 ≤ 5) (by omega : 7 ≤ 7)
    embedPQT5 := by
  refine ⟨fun _ j ↦ Fin.elim0 j, ?_, ?_, ?_⟩
  · intro p₁ p₂ _; funext i; exact Fin.elim0 i
  · intro _ _; rw [inSubCQ_iff]; intro j; exact Fin.elim0 j
  · intro _ _ _ _ _ _; rw [inSubCQ_iff]; intro j; exact Fin.elim0 j

private theorem embedPQT6_subPQT5 : SubPQT5InSubCQ7 (by omega : 5 ≤ 6) (by omega : 7 ≤ 9)
    embedPQT6 :=
  liftPQTEmbeddingTwo_subPQT5 (by omega) (by omega) embedPQT5 embedPQT5_root embedPQT5_subPQT5

private theorem embedPQT7_subPQT5 : SubPQT5InSubCQ7 (by omega : 5 ≤ 7) (by omega : 7 ≤ 11)
    embedPQT7 :=
  liftPQTEmbeddingTwo_subPQT5 (by omega) (by omega) embedPQT6 embedPQT6_root embedPQT6_subPQT5

private theorem embedPQT8_subPQT5 : SubPQT5InSubCQ7 (by omega : 5 ≤ 8) (by omega : 7 ≤ 12)
    embedPQT8 :=
  ⟨embedPQT8SubCQ7Prefix, embedPQT8SubCQ7Prefix_injective,
   embedPQT8_subPQT5_vertex, fun pref _ _ h ↦ embedPQT8_subPQT5_route pref h _⟩

private theorem embedPQTFrom8Aux_subPQT5 :
    ∀ k : ℕ, SubPQT5InSubCQ7 (by omega : 5 ≤ 8 + k) (by omega : 7 ≤ 12 + 2 * k)
      (embedPQTFrom8Aux k).1
  | 0 => embedPQT8_subPQT5
  | k + 1 =>
    liftPQTEmbeddingTwo_subPQT5 (by omega) (by omega)
      (embedPQTFrom8Aux k).1 (embedPQTFrom8Aux k).2 (embedPQTFrom8Aux_subPQT5 k)

/-! ### 3. Unified Embedding Family `pqtEmbedding` for All `n : ℕ` -/

private def castPQTEmbedding {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (e : GraphEmbedding (pqtGraph n₁) (crossedCubeGraph m₁)) :
    GraphEmbedding (pqtGraph n₂) (crossedCubeGraph m₂) := by
  subst hn; subst hm; exact e

private theorem castPQTEmbedding_root {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (e : GraphEmbedding (pqtGraph n₁) (crossedCubeGraph m₁)) (h1 : 1 ≤ n₁)
    (hroot : e.toFun (KAryTreeVertex.root h1) = allZeros m₁) :
    (castPQTEmbedding hn hm e).toFun (KAryTreeVertex.root (hn ▸ h1)) = allZeros m₂ := by
  subst hn; subst hm; exact hroot

private theorem castPQTEmbedding_hasRouteDilationLe {n₁ n₂ m₁ m₂ d : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂)
    (e : GraphEmbedding (pqtGraph n₁) (crossedCubeGraph m₁))
    (hd : e.HasRouteDilationLe d) :
    (castPQTEmbedding hn hm e).HasRouteDilationLe d := by
  subst hn; subst hm; exact hd

private theorem castPQTEmbedding_dilation {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (e : GraphEmbedding (pqtGraph n₁) (crossedCubeGraph m₁)) (d : ℕ∞)
    (hd : embeddingDilation (pqtGraph n₁) (crossedCubeGraph m₁) e.toFun = d) :
    embeddingDilation (pqtGraph n₂) (crossedCubeGraph m₂) (castPQTEmbedding hn hm e).toFun = d := by
  subst hn; subst hm; exact hd

private theorem castPQTEmbedding_subPQT5 {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (e : GraphEmbedding (pqtGraph n₁) (crossedCubeGraph m₁))
    (h5 : 5 ≤ n₁) (h7 : 7 ≤ m₁) (hsub : SubPQT5InSubCQ7 h5 h7 e) :
    SubPQT5InSubCQ7 (hn ▸ h5) (hm ▸ h7) (castPQTEmbedding hn hm e) := by
  subst hn; subst hm; exact hsub

/-- Unified dilation-`2` one-by-one embedding of `PQT_n` into `CQ_{dimCQ n}` for every `n : ℕ`. -/
noncomputable def pqtEmbedding (n : ℕ) :
    GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n)) :=
  match n with
  | 0 => castPQTEmbedding rfl dimCQ_zero.symm embedPQT0
  | 1 => castPQTEmbedding rfl dimCQ_one.symm embedPQT1
  | 2 => castPQTEmbedding rfl dimCQ_two.symm embedPQT2
  | 3 => castPQTEmbedding rfl dimCQ_three.symm embedPQT3
  | 4 => castPQTEmbedding rfl dimCQ_four.symm embedPQT4
  | 5 => castPQTEmbedding rfl dimCQ_five.symm embedPQT5
  | 6 => castPQTEmbedding rfl dimCQ_six.symm embedPQT6
  | 7 => castPQTEmbedding rfl dimCQ_seven.symm embedPQT7
  | k + 8 =>
    castPQTEmbedding (Nat.add_comm 8 k) (dimCQ_add_eight k).symm (embedPQTFrom8Aux k).1

/-- For every `1 ≤ n`, `pqtEmbedding n` maps the root `0` of `PQT_n` to `0^{dimCQ n}`. -/
theorem pqtEmbedding_root {n : ℕ} (hn : 1 ≤ n) :
    (pqtEmbedding n).toFun (KAryTreeVertex.root hn) = allZeros (dimCQ n) := by
  match n with
  | 0 => omega
  | 1 => exact castPQTEmbedding_root rfl dimCQ_one.symm embedPQT1 (by omega) embedPQT1_root
  | 2 => exact castPQTEmbedding_root rfl dimCQ_two.symm embedPQT2 (by omega) embedPQT2_root
  | 3 => exact castPQTEmbedding_root rfl dimCQ_three.symm embedPQT3 (by omega) embedPQT3_root
  | 4 => exact castPQTEmbedding_root rfl dimCQ_four.symm embedPQT4 (by omega) embedPQT4_root
  | 5 => exact castPQTEmbedding_root rfl dimCQ_five.symm embedPQT5 (by omega) embedPQT5_root
  | 6 => exact castPQTEmbedding_root rfl dimCQ_six.symm embedPQT6 (by omega) embedPQT6_root
  | 7 => exact castPQTEmbedding_root rfl dimCQ_seven.symm embedPQT7 (by omega) embedPQT7_root
  | k + 8 =>
    exact castPQTEmbedding_root (Nat.add_comm 8 k) (dimCQ_add_eight k).symm
      (embedPQTFrom8Aux k).1 (by omega) (embedPQTFrom8Aux k).2

/-- Every edge of `PQT_n` is routed by `pqtEmbedding n` along a simple path of length `≤ 2`. -/
theorem pqtEmbedding_hasRouteDilationLe (n : ℕ) : (pqtEmbedding n).HasRouteDilationLe 2 := by
  match n with
  | 0 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_zero.symm _ embedPQT0_hasRouteDilationLe
  | 1 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_one.symm _ embedPQT1_hasRouteDilationLe
  | 2 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_two.symm _ embedPQT2_hasRouteDilationLe
  | 3 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_three.symm _ embedPQT3_hasRouteDilationLe
  | 4 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_four.symm _ embedPQT4_hasRouteDilationLe
  | 5 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_five.symm _ embedPQT5_hasRouteDilationLe
  | 6 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_six.symm _ embedPQT6_hasRouteDilationLe
  | 7 =>
    exact castPQTEmbedding_hasRouteDilationLe rfl dimCQ_seven.symm _ embedPQT7_hasRouteDilationLe
  | k + 8 =>
    exact castPQTEmbedding_hasRouteDilationLe (Nat.add_comm 8 k) (dimCQ_add_eight k).symm _
      (embedPQTFrom8Aux_hasRouteDilationLe k)

/-- The dilation of `pqtEmbedding n` is at most `2` for every `n : ℕ`. -/
theorem pqtEmbedding_dilation_le_two (n : ℕ) :
    embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) (pqtEmbedding n).toFun ≤ 2 :=
  (pqtEmbedding n).embeddingDilation_le (pqtEmbedding_hasRouteDilationLe n)

/-- For every `2 ≤ n`, the exact dilation of `pqtEmbedding n` is `2`. -/
theorem pqtEmbedding_dilation_eq_two {n : ℕ} (hn : 2 ≤ n) :
    embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) (pqtEmbedding n).toFun = 2 := by
  match n with
  | 0 | 1 => omega
  | 2 => exact castPQTEmbedding_dilation rfl dimCQ_two.symm _ 2 embedPQT2_dilation_eq_two
  | 3 => exact castPQTEmbedding_dilation rfl dimCQ_three.symm _ 2 embedPQT3_dilation_eq_two
  | 4 => exact castPQTEmbedding_dilation rfl dimCQ_four.symm _ 2 embedPQT4_dilation_eq_two
  | 5 => exact castPQTEmbedding_dilation rfl dimCQ_five.symm _ 2 embedPQT5_dilation_eq_two
  | 6 => exact castPQTEmbedding_dilation rfl dimCQ_six.symm _ 2 embedPQT6_dilation_eq_two
  | 7 => exact castPQTEmbedding_dilation rfl dimCQ_seven.symm _ 2 embedPQT7_dilation_eq_two
  | k + 8 =>
    exact castPQTEmbedding_dilation (Nat.add_comm 8 k) (dimCQ_add_eight k).symm _ 2
      (embedPQTFrom8Aux_dilation_eq_two k)

private theorem pqtEmbedding_subPQT5 {n : ℕ} (hn : 5 ≤ n) :
    SubPQT5InSubCQ7 hn (seven_le_dimCQ hn) (pqtEmbedding n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 =>
    exact castPQTEmbedding_subPQT5 rfl dimCQ_five.symm _ (by omega) (by omega) embedPQT5_subPQT5
  | 6 =>
    exact castPQTEmbedding_subPQT5 rfl dimCQ_six.symm _ (by omega) (by omega) embedPQT6_subPQT5
  | 7 =>
    exact castPQTEmbedding_subPQT5 rfl dimCQ_seven.symm _ (by omega) (by omega) embedPQT7_subPQT5
  | k + 8 =>
    exact castPQTEmbedding_subPQT5 (Nat.add_comm 8 k) (dimCQ_add_eight k).symm _
      (by omega) (by omega) (embedPQTFrom8Aux_subPQT5 k)

/-! ### 4. Paper Main Results (Lemmas 1–4 and Theorems 1–2) -/

/-- **Lemma 1** (`main.tex:304-305`): For `n < 5`, the particular sub-quadtree `PQT_n` admits a
one-to-one ("one-by-one") vertex embedding into `CQ_{dimCQ n}`. -/
theorem lemma_1 {n : ℕ} (hn : n < 5) :
    ∃ f : PQTVertex n → (Fin (dimCQ n) → Bool), Function.Injective f := by
  interval_cases n
  · exact ⟨(pqtEmbedding 0).toFun, (pqtEmbedding 0).injective⟩
  · exact ⟨(pqtEmbedding 1).toFun, (pqtEmbedding 1).injective⟩
  · exact ⟨(pqtEmbedding 2).toFun, (pqtEmbedding 2).injective⟩
  · exact ⟨(pqtEmbedding 3).toFun, (pqtEmbedding 3).injective⟩
  · exact ⟨(pqtEmbedding 4).toFun, (pqtEmbedding 4).injective⟩

/-- **Lemma 2** (`main.tex:370`): For `n = 5`, the particular sub-quadtree `PQT_5` admits a
one-to-one ("one-by-one") vertex embedding into `CQ_7` (`dimCQ 5 = 7`). -/
theorem lemma_2 :
    ∃ f : PQTVertex 5 → (Fin (dimCQ 5) → Bool), Function.Injective f :=
  ⟨(pqtEmbedding 5).toFun, (pqtEmbedding 5).injective⟩

/-- **Theorem 1** (`main.tex:434`): For `n > 5`, the particular sub-quadtree `PQT_n` admits a
one-to-one ("one-by-one") vertex embedding into `CQ_{dimCQ n}`. -/
theorem theorem_1 {n : ℕ} (hn : 5 < n) :
    ∃ f : PQTVertex n → (Fin (dimCQ n) → Bool), Function.Injective f := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | 6 => exact ⟨(pqtEmbedding 6).toFun, (pqtEmbedding 6).injective⟩
  | 7 => exact ⟨(pqtEmbedding 7).toFun, (pqtEmbedding 7).injective⟩
  | k + 8 => exact ⟨(pqtEmbedding (k + 8)).toFun, (pqtEmbedding (k + 8)).injective⟩

/-- **Lemma 3** (`main.tex:590-591`): For any `n < 5`, `PQT_n` admits a dilation-`2` one-to-one
edge embedding into `CQ_{dimCQ n}` (achieving exact dilation `2` for `2 ≤ n < 5`, Table 6). -/
theorem lemma_3 {n : ℕ} (hn : n < 5) :
    ∃ e : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n)),
      e.HasRouteDilationLe 2 ∧
      embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun ≤ 2 ∧
      (2 ≤ n → embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun = 2) := by
  interval_cases n
  · exact ⟨pqtEmbedding 0, pqtEmbedding_hasRouteDilationLe 0, pqtEmbedding_dilation_le_two 0,
      fun h ↦ by omega⟩
  · exact ⟨pqtEmbedding 1, pqtEmbedding_hasRouteDilationLe 1, pqtEmbedding_dilation_le_two 1,
      fun h ↦ by omega⟩
  · exact ⟨pqtEmbedding 2, pqtEmbedding_hasRouteDilationLe 2, pqtEmbedding_dilation_le_two 2,
      fun _ ↦ pqtEmbedding_dilation_eq_two (by omega)⟩
  · exact ⟨pqtEmbedding 3, pqtEmbedding_hasRouteDilationLe 3, pqtEmbedding_dilation_le_two 3,
      fun _ ↦ pqtEmbedding_dilation_eq_two (by omega)⟩
  · exact ⟨pqtEmbedding 4, pqtEmbedding_hasRouteDilationLe 4, pqtEmbedding_dilation_le_two 4,
      fun _ ↦ pqtEmbedding_dilation_eq_two (by omega)⟩

/-- **Lemma 4** (`main.tex:630-631`): For any `n ≥ 5`, there exists a dilation-`2` one-to-one
embedding of `PQT_n` into `CQ_{dimCQ n}` such that every sub-`PQT_5` and all of its routed edges
lie wholly inside a dedicated sub-`CQ_7`, with distinct sub-`PQT_5`s assigned to disjoint
sub-`CQ_7`s. -/
theorem lemma_4 {n : ℕ} (hn : 5 ≤ n) :
    ∃ (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n)))
      (subPref : (Fin (n - 5) → Fin 3) → (Fin (dimCQ n - 7) → Bool)),
      Function.Injective subPref ∧
      e.HasRouteDilationLe 2 ∧
      embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun = 2 ∧
      (∀ (pref : Fin (n - 5) → Fin 3) (s : PQTVertex 5),
        InSubCQ (seven_le_dimCQ hn) (subPref pref) (e.toFun (subPQT5Embedding hn pref s))) ∧
      (∀ (pref : Fin (n - 5) → Fin 3) {u v : PQTVertex 5}
        (h' : (pqtGraph n).Adj (subPQT5Embedding hn pref u) (subPQT5Embedding hn pref v)),
        (e.route h').length ≤ 2 ∧
        ∀ x ∈ (e.route h').support, InSubCQ (seven_le_dimCQ hn) (subPref pref) x) := by
  obtain ⟨subPref, hinj, hvert, hroute⟩ := pqtEmbedding_subPQT5 hn
  refine ⟨pqtEmbedding n, subPref, hinj, pqtEmbedding_hasRouteDilationLe n,
    pqtEmbedding_dilation_eq_two (by omega), hvert, ?_⟩
  intro pref u v h'
  have h : (pqtGraph 5).Adj u v := (subPQT5Embedding hn pref).map_rel_iff.1 h'
  exact ⟨(GraphEmbedding.hasRouteDilationLe_iff.1 (pqtEmbedding_hasRouteDilationLe n)) _,
    hroute pref h⟩

/-- **Theorem 2** (`main.tex:683`): For any `n > 5`, `PQT_n` admits a dilation-`2` one-to-one
edge embedding into `CQ_{dimCQ n}` with exact dilation `2`. -/
theorem theorem_2 {n : ℕ} (hn : 5 < n) :
    ∃ e : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n)),
      e.HasRouteDilationLe 2 ∧
      embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun = 2 :=
  ⟨pqtEmbedding n, pqtEmbedding_hasRouteDilationLe n, pqtEmbedding_dilation_eq_two (by omega)⟩

/-- Unified dilation-`2` embedding theorem covering all heights `n : ℕ` simultaneously. -/
theorem pqt_dilation_two_embedding (n : ℕ) :
    ∃ e : GraphEmbedding (pqtGraph n) (crossedCubeGraph (dimCQ n)),
      e.HasRouteDilationLe 2 ∧
      embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun ≤ 2 ∧
      (2 ≤ n → embeddingDilation (pqtGraph n) (crossedCubeGraph (dimCQ n)) e.toFun = 2) :=
  ⟨pqtEmbedding n, pqtEmbedding_hasRouteDilationLe n, pqtEmbedding_dilation_le_two n,
    fun hn ↦ pqtEmbedding_dilation_eq_two hn⟩

/-! ### 5. Source-Table Discrepancy Counterexamples and Repairs (`## Formalization Notes`) -/

private theorem not_adj_ofNatBits {m u v : ℕ}
    (h : ∀ d : Fin m, ∃ j : Fin m,
      (if j = d then !(u.testBit j.1)
       else if j.1 < d.1 ∧ j.1 % 2 = 1 then u.testBit j.1 != u.testBit (j.1 - 1)
       else u.testBit j.1) ≠ v.testBit j.1) :
    ¬ (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v) := by
  intro hadj
  obtain ⟨d, hd⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadj
  obtain ⟨j, hj⟩ := h d
  have hne : crossedCubeNbr m (ofNatBits m u) d j ≠ ofNatBits m v j := by
    rw [crossedCubeNbr_apply]; simp only [ofNatBits_apply]; exact hj
  exact hne (congrFun hd.symm j)

/-- Table 7 row A2 (`main.tex:643`) lists the step `0010000 - 1010000` (`16 - 80`) in `CQ_7`,
which is not an edge because bits `(5, 4) = (0, 1)` fail pair-relatedness at dimension `6`. -/
theorem table7_rowA2_not_adj :
    ¬ (crossedCubeGraph 7).Adj (ofNatBits 7 16) (ofNatBits 7 80) :=
  not_adj_ofNatBits (by decide)

/-- Repaired dilation-`2` path `0000000 - 1000000 - 1010000` (`0 - 64 - 80`) in `CQ_7` for Table 7
row A2 (`main.tex:643`). -/
theorem table7_rowA2_repaired_path :
    (crossedCubeGraph 7).Adj (ofNatBits 7 0) (ofNatBits 7 64) ∧
    (crossedCubeGraph 7).Adj (ofNatBits 7 64) (ofNatBits 7 80) :=
  ⟨adj_ofNatBits_of_nbr (6 : Fin 7) (by decide), adj_ofNatBits_of_nbr (4 : Fin 7) (by decide)⟩

/-- Table 7 row B3 (`main.tex:647`) writes `0010010 - 0110000` (`18 - 48`) in `CQ_7`, which is
not an edge (bits `5` and `1` both differ, failing pair-relatedness on `(1, 0)`). -/
theorem table7_rowB3_not_adj :
    ¬ (crossedCubeGraph 7).Adj (ofNatBits 7 18) (ofNatBits 7 48) :=
  not_adj_ofNatBits (by decide)

/-- Repaired edge `0010000 - 0110000` (`16 - 48`) in `CQ_7` for Table 7 row B3
(`main.tex:647`). -/
theorem table7_rowB3_repaired_adj :
    (crossedCubeGraph 7).Adj (ofNatBits 7 16) (ofNatBits 7 48) :=
  adj_ofNatBits_of_nbr (5 : Fin 7) (by decide)

/-- Table 7 rows D2–D3 (`main.tex:652-653`) use the step `1010010 - 0010010` (`82 - 18`) in
`CQ_7`, which is not an edge because pair `(5, 4) = (0, 1)` fails pair-relatedness at dimension
`6`. -/
theorem table7_rowD2_not_adj :
    ¬ (crossedCubeGraph 7).Adj (ofNatBits 7 82) (ofNatBits 7 18) :=
  not_adj_ofNatBits (by decide)

/-- Table 9 row E2 (`main.tex:750`) lists the step `001011010000 - 001010010000` (`720 - 656`) in
`CQ_12`, which is not an edge because pair `(5, 4) = (0, 1)` fails pair-relatedness at dimension
`6`. -/
theorem table9_rowE2_not_adj :
    ¬ (crossedCubeGraph 12).Adj (ofNatBits 12 720) (ofNatBits 12 656) :=
  not_adj_ofNatBits (by decide)

/-- Repaired dilation-`2` path `001011000000 - 001010000000 - 001010010000` (`704 - 640 - 656`)
in `CQ_12` for Table 9 row E2 (`main.tex:750`). -/
theorem table9_rowE2_repaired_path :
    (crossedCubeGraph 12).Adj (ofNatBits 12 704) (ofNatBits 12 640) ∧
    (crossedCubeGraph 12).Adj (ofNatBits 12 640) (ofNatBits 12 656) :=
  ⟨adj_ofNatBits_of_nbr (6 : Fin 12) (by decide), adj_ofNatBits_of_nbr (4 : Fin 12) (by decide)⟩

/-! ### 6. Non-Degenerate Intended-Domain Concrete Instances -/

/-- Joint non-degenerate verification on concrete intended-domain heights `n = 2, 5, 8, 9`,
witnessing vertex counts `(3^n - 1) / 2`, crossed-cube dimensions `dimCQ n`, tree structure,
and exact dilation `2`. -/
theorem pqt_embedding_concrete_instances :
    Fintype.card (PQTVertex 2) = 4 ∧ dimCQ 2 = 2 ∧
    Fintype.card (PQTVertex 5) = 121 ∧ dimCQ 5 = 7 ∧
    Fintype.card (PQTVertex 8) = 3280 ∧ dimCQ 8 = 12 ∧
    Fintype.card (PQTVertex 9) = 9841 ∧ dimCQ 9 = 14 ∧
    (pqtGraph 5).IsTree ∧ (pqtGraph 8).IsTree ∧
    embeddingDilation (pqtGraph 2) (crossedCubeGraph (dimCQ 2)) (pqtEmbedding 2).toFun = 2 ∧
    embeddingDilation (pqtGraph 5) (crossedCubeGraph (dimCQ 5)) (pqtEmbedding 5).toFun = 2 ∧
    embeddingDilation (pqtGraph 8) (crossedCubeGraph (dimCQ 8)) (pqtEmbedding 8).toFun = 2 ∧
    embeddingDilation (pqtGraph 9) (crossedCubeGraph (dimCQ 9)) (pqtEmbedding 9).toFun = 2 := by
  refine ⟨by rw [card_pqtVertex]; decide, dimCQ_two,
    by rw [card_pqtVertex]; decide, dimCQ_five,
    by rw [card_pqtVertex]; decide, dimCQ_eight,
    by rw [card_pqtVertex]; decide, dimCQ_add_eight 1,
    pqtGraph_isTree 5 (by omega), pqtGraph_isTree 8 (by omega),
    pqtEmbedding_dilation_eq_two (by omega), pqtEmbedding_dilation_eq_two (by omega),
    pqtEmbedding_dilation_eq_two (by omega), pqtEmbedding_dilation_eq_two (by omega)⟩

end Papers.arxiv_2208_11172
