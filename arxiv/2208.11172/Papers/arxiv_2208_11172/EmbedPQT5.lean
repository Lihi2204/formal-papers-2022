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

public import Papers.arxiv_2208_11172.CrossedCubeLift

import Mathlib.Tactic.FinCases

/-!
# Base Embeddings `PQT_0`–`PQT_4` and `PQT_5 ↪ CQ_7`

This module constructs the base dilation-`2` embeddings of particular sub-quadtrees `PQT_n`
into crossed cubes `CQ_{dimCQ n}` for `n ≤ 5` from `arXiv:2208.11172`:

* Small cases `n = 0, 1, 2, 3, 4` (`embedPQT0`–`embedPQT4`), matching Tables 1, 2, and 6
  (`main.tex:304-368, 590-628`).
* `embedPQT5 : GraphEmbedding (pqtGraph 5) (crossedCubeGraph 7)` (`main.tex:370-432, 630-681`):
  packs all `121` vertices of `PQT_5` into `CQ_7` with dilation exactly `2`, root at `0000000`,
  and vertex `0000001` unused, by embedding eight `PQT_3` subtrees into the eight `CQ_4` blocks
  of `CQ_7` and routing the remaining `17` skeleton vertices through their free `00 CQ_2` slots.
-/

public section

namespace Papers.arxiv_2208_11172

open SimpleGraph

/-! ### 1. Decidable Adjacency and Short-Walk Helpers on `ofNatBits` -/

/-- Prove `(crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v)` by exhibiting a single
dimension `d : Fin m` whose crossed-cube neighbor matches `v` bitwise. -/
theorem adj_ofNatBits_of_nbr {m u v : ℕ} (d : Fin m)
    (h : ∀ j : Fin m,
      (if j = d then !(u.testBit j.1)
       else if j.1 < d.1 ∧ j.1 % 2 = 1 then u.testBit j.1 != u.testBit (j.1 - 1)
       else u.testBit j.1) = v.testBit j.1) :
    (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v) := by
  have heq : crossedCubeNbr m (ofNatBits m u) d = ofNatBits m v := by
    funext j
    rw [crossedCubeNbr_apply]
    simp only [ofNatBits_apply]
    exact h j
  exact heq ▸ crossedCubeNbr_adj m (ofNatBits m u) d

private def walk1 {m u v : ℕ} (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v)) :
    (crossedCubeGraph m).Walk (ofNatBits m u) (ofNatBits m v) :=
  Walk.cons h Walk.nil

private def walk2 {m u w v : ℕ}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v)) :
    (crossedCubeGraph m).Walk (ofNatBits m u) (ofNatBits m v) :=
  Walk.cons h₁ (Walk.cons h₂ Walk.nil)

private theorem walk1_length_le {m u v : ℕ}
    (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v)) : (walk1 h).length ≤ 2 := by
  simp [walk1]

private theorem walk2_length_le {m u w v : ℕ}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v)) :
    (walk2 h₁ h₂).length ≤ 2 := by
  simp [walk2]

private def walk1Copy {m u v : ℕ} {x y : Fin m → Bool}
    (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (crossedCubeGraph m).Walk x y :=
  (walk1 h).copy hx hy

private def walk2Copy {m u w v : ℕ} {x y : Fin m → Bool}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (crossedCubeGraph m).Walk x y :=
  (walk2 h₁ h₂).copy hx hy

private theorem walk1Copy_isPath {m u v : ℕ} {x y : Fin m → Bool}
    (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (walk1Copy h hx hy).IsPath :=
  walk_copy_isPath (walk_cons_nil_isPath h) hx hy

private theorem walk2Copy_isPath {m u w v : ℕ} {x y : Fin m → Bool}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y)
    (huv : ofNatBits m u ≠ ofNatBits m v) :
    (walk2Copy h₁ h₂ hx hy).IsPath :=
  walk_copy_isPath (walk_two_isPath h₁ h₂ huv) hx hy

private theorem walk1Copy_length_le {m u v : ℕ} {x y : Fin m → Bool}
    (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (walk1Copy h hx hy).length ≤ 2 := by
  simp [walk1Copy, walk1]

private theorem walk2Copy_length_le {m u w v : ℕ} {x y : Fin m → Bool}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (walk2Copy h₁ h₂ hx hy).length ≤ 2 := by
  simp [walk2Copy, walk2]

/-! ### 2. Small Base Cases `n = 0, 1, 2, 3, 4` -/

/-- Empty embedding `PQT_0 ↪ CQ_0`. -/
def embedPQT0 : GraphEmbedding (pqtGraph 0) (crossedCubeGraph 0) where
  toFun v := absurd v.length_lt (Nat.not_lt_zero _)
  injective u _ _ := absurd u.length_lt (Nat.not_lt_zero _)
  route {u _} _ := absurd u.length_lt (Nat.not_lt_zero _)
  route_isPath {u _} _ := absurd u.length_lt (Nat.not_lt_zero _)
  route_symm {u _} _ := absurd u.length_lt (Nat.not_lt_zero _)

theorem embedPQT0_hasRouteDilationLe : embedPQT0.HasRouteDilationLe 2 := by
  rw [GraphEmbedding.hasRouteDilationLe_iff]
  intro u _ _; exact absurd u.length_lt (Nat.not_lt_zero _)

private theorem not_adj_pqtGraph_one {u v : PQTVertex 1} (h : (pqtGraph 1).Adj u v) : False := by
  rcases karyTreeGraph_adj_iff.1 h with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hlen := congrArg List.length hc
    rw [List.length_append, List.length_singleton] at hlen
    have hv := v.length_lt
    omega
  · have hlen := congrArg List.length hc
    rw [List.length_append, List.length_singleton] at hlen
    have hu := u.length_lt
    omega

/-- Single-vertex embedding `PQT_1 ↪ CQ_0`. -/
def embedPQT1 : GraphEmbedding (pqtGraph 1) (crossedCubeGraph 0) where
  toFun _ := allZeros 0
  injective u v _ := by
    have hu : u.path = [] := List.eq_nil_of_length_eq_zero (by have := u.length_lt; omega)
    have hv : v.path = [] := List.eq_nil_of_length_eq_zero (by have := v.length_lt; omega)
    exact KAryTreeVertex.ext (hu.trans hv.symm)
  route {_ _} h := absurd h not_adj_pqtGraph_one
  route_isPath {_ _} h := absurd h not_adj_pqtGraph_one
  route_symm {_ _} h := absurd h not_adj_pqtGraph_one

@[simp]
theorem embedPQT1_root :
    embedPQT1.toFun (KAryTreeVertex.root (by omega : 1 ≤ 1)) = allZeros 0 := by rfl

theorem embedPQT1_hasRouteDilationLe : embedPQT1.HasRouteDilationLe 2 := by
  rw [GraphEmbedding.hasRouteDilationLe_iff]
  intro _ _ h; exact absurd h not_adj_pqtGraph_one

/-- Dilation-`2` embedding `PQT_2 ↪ CQ_2` (Table 6, `main.tex:602-604`). -/
noncomputable def embedPQT2 : GraphEmbedding (pqtGraph 2) (crossedCubeGraph 2) :=
  liftPQTEmbeddingTwo (by omega) embedPQT1 embedPQT1_root

theorem embedPQT2_root :
    embedPQT2.toFun (KAryTreeVertex.root (by omega : 1 ≤ 2)) = allZeros 2 :=
  liftPQTEmbeddingTwo_root (by omega) embedPQT1 embedPQT1_root

theorem embedPQT2_hasRouteDilationLe : embedPQT2.HasRouteDilationLe 2 :=
  liftPQTEmbeddingTwo_hasRouteDilationLe (by omega) embedPQT1 embedPQT1_root
    embedPQT1_hasRouteDilationLe

theorem embedPQT2_dilation_eq_two :
    embeddingDilation (pqtGraph 2) (crossedCubeGraph 2) embedPQT2.toFun = 2 :=
  liftPQTEmbeddingTwo_dilation_eq_two (by omega) embedPQT1 embedPQT1_root
    embedPQT1_hasRouteDilationLe

/-- Dilation-`2` embedding `PQT_3 ↪ CQ_4` (Table 1 & Table 6, `main.tex:318-331, 605-607`). -/
noncomputable def embedPQT3 : GraphEmbedding (pqtGraph 3) (crossedCubeGraph 4) :=
  liftPQTEmbeddingTwo (by omega) embedPQT2 embedPQT2_root

theorem embedPQT3_root :
    embedPQT3.toFun (KAryTreeVertex.root (by omega : 1 ≤ 3)) = allZeros 4 :=
  liftPQTEmbeddingTwo_root (by omega) embedPQT2 embedPQT2_root

theorem embedPQT3_hasRouteDilationLe : embedPQT3.HasRouteDilationLe 2 :=
  liftPQTEmbeddingTwo_hasRouteDilationLe (by omega) embedPQT2 embedPQT2_root
    embedPQT2_hasRouteDilationLe

theorem embedPQT3_dilation_eq_two :
    embeddingDilation (pqtGraph 3) (crossedCubeGraph 4) embedPQT3.toFun = 2 :=
  liftPQTEmbeddingTwo_dilation_eq_two (by omega) embedPQT2 embedPQT2_root
    embedPQT2_hasRouteDilationLe

/-- Dilation-`2` embedding `PQT_4 ↪ CQ_6` (Table 2 & Table 6, `main.tex:340-353, 608-610`). -/
noncomputable def embedPQT4 : GraphEmbedding (pqtGraph 4) (crossedCubeGraph 6) :=
  liftPQTEmbeddingTwo (by omega) embedPQT3 embedPQT3_root

theorem embedPQT4_root :
    embedPQT4.toFun (KAryTreeVertex.root (by omega : 1 ≤ 4)) = allZeros 6 :=
  liftPQTEmbeddingTwo_root (by omega) embedPQT3 embedPQT3_root

theorem embedPQT4_hasRouteDilationLe : embedPQT4.HasRouteDilationLe 2 :=
  liftPQTEmbeddingTwo_hasRouteDilationLe (by omega) embedPQT3 embedPQT3_root
    embedPQT3_hasRouteDilationLe

theorem embedPQT4_dilation_eq_two :
    embeddingDilation (pqtGraph 4) (crossedCubeGraph 6) embedPQT4.toFun = 2 :=
  liftPQTEmbeddingTwo_dilation_eq_two (by omega) embedPQT3 embedPQT3_root
    embedPQT3_hasRouteDilationLe

/-! ### 3. Parameterized `PQT_3 ↪ CQ_4` Template with Arbitrary Root in `00 CQ_2` -/

private def cq4LowPartner (r0 : Fin 4) : ℕ :=
  r0.1 ^^^ (if r0.1 % 2 = 1 then 2 else 0)

private def cq4ChildRoot (r0 : Fin 4) (a : Fin 3) : ℕ :=
  match a.1 with
  | 0 => 4 ||| cq4LowPartner r0
  | 1 => 8 ||| cq4LowPartner r0
  | _ => 12 ||| r0.1

private def pqt3InCQ4Code (r0 : Fin 4) : List (Fin 3) → ℕ
  | [] => r0.1
  | [a] => cq4ChildRoot r0 a
  | [a, c] => cq4ChildRoot r0 a ^^^ (c.1 + 1)
  | _ => 0

private theorem cq4ChildRoot_lt : ∀ (r : Fin 4) (x : Fin 3), cq4ChildRoot r x < 16 := by decide
private theorem cq4ChildRoot_xor_lt :
    ∀ (r : Fin 4) (x y : Fin 3), cq4ChildRoot r x ^^^ (y.1 + 1) < 16 := by decide
private theorem cq4ChildRoot_ge_four : ∀ (r : Fin 4) (x : Fin 3), 4 ≤ cq4ChildRoot r x := by decide
private theorem cq4ChildRoot_xor_ge_four :
    ∀ (r : Fin 4) (x y : Fin 3), 4 ≤ cq4ChildRoot r x ^^^ (y.1 + 1) := by decide

private theorem pqt3InCQ4Code_lt (r0 : Fin 4) (s : List (Fin 3)) (hs : s.length < 3) :
    pqt3InCQ4Code r0 s < 16 := by
  match s with
  | [] => have := r0.2; dsimp [pqt3InCQ4Code]; omega
  | [a] => exact cq4ChildRoot_lt r0 a
  | [a, b] => exact cq4ChildRoot_xor_lt r0 a b
  | _ :: _ :: _ :: _ => simp at hs; omega

private theorem pqt3InCQ4Code_ge_four (r0 : Fin 4) (s : List (Fin 3)) (hne : s ≠ [])
    (hs : s.length < 3) : 4 ≤ pqt3InCQ4Code r0 s := by
  match s with
  | [] => exact absurd rfl hne
  | [a] => exact cq4ChildRoot_ge_four r0 a
  | [a, b] => exact cq4ChildRoot_xor_ge_four r0 a b
  | _ :: _ :: _ :: _ => simp at hs; omega

private theorem cq4ChildRoot_div4 :
    ∀ (r0 : Fin 4) (a : Fin 3), cq4ChildRoot r0 a / 4 = a.1 + 1 := by decide
private theorem cq4ChildRoot_xor_div4 :
    ∀ (r0 : Fin 4) (a c : Fin 3), (cq4ChildRoot r0 a ^^^ (c.1 + 1)) / 4 = a.1 + 1 := by decide
private theorem cq4ChildRoot_ne_xor :
    ∀ (r0 : Fin 4) (a c : Fin 3), cq4ChildRoot r0 a ≠ cq4ChildRoot r0 a ^^^ (c.1 + 1) := by decide
private theorem cq4ChildRoot_xor_inj :
    ∀ (r0 : Fin 4) (a c d : Fin 3),
      cq4ChildRoot r0 a ^^^ (c.1 + 1) = cq4ChildRoot r0 a ^^^ (d.1 + 1) → c = d := by decide

private theorem pqt3InCQ4Code_inj (r0 : Fin 4) {s₁ s₂ : List (Fin 3)}
    (hs₁ : s₁.length < 3) (hs₂ : s₂.length < 3)
    (heq : pqt3InCQ4Code r0 s₁ = pqt3InCQ4Code r0 s₂) : s₁ = s₂ := by
  match s₁, s₂ with
  | [], [] => rfl
  | [], b :: rs =>
    have h1 : pqt3InCQ4Code r0 [] < 4 := r0.2
    have h2 := pqt3InCQ4Code_ge_four r0 (b :: rs) (by simp) hs₂
    omega
  | a :: rs, [] =>
    have h1 := pqt3InCQ4Code_ge_four r0 (a :: rs) (by simp) hs₁
    have h2 : pqt3InCQ4Code r0 [] < 4 := r0.2
    omega
  | [a], [b] =>
    have hd := congrArg (· / 4) heq
    dsimp only [pqt3InCQ4Code] at hd
    rw [cq4ChildRoot_div4, cq4ChildRoot_div4] at hd
    exact congrArg (fun x ↦ [x]) (Fin.ext (by omega))
  | [a], [b, c] =>
    have hd := congrArg (· / 4) heq
    dsimp only [pqt3InCQ4Code] at hd
    rw [cq4ChildRoot_div4, cq4ChildRoot_xor_div4] at hd
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact absurd heq (cq4ChildRoot_ne_xor r0 a c)
  | [a, c], [b] =>
    have hd := congrArg (· / 4) heq
    dsimp only [pqt3InCQ4Code] at hd
    rw [cq4ChildRoot_xor_div4, cq4ChildRoot_div4] at hd
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact absurd heq.symm (cq4ChildRoot_ne_xor r0 a c)
  | [a, c], [b, d] =>
    have hd := congrArg (· / 4) heq
    dsimp only [pqt3InCQ4Code] at hd
    rw [cq4ChildRoot_xor_div4, cq4ChildRoot_xor_div4] at hd
    have hab : a = b := Fin.ext (by omega)
    subst hab
    have hcd := cq4ChildRoot_xor_inj r0 a c d heq
    subst hcd; rfl
  | _ :: _ :: _ :: _, _ => simp at hs₁; omega
  | _, _ :: _ :: _ :: _ => simp at hs₂; omega

private theorem adj_cq4_root_child0 (r0 : Fin 4) :
    (crossedCubeGraph 4).Adj (ofNatBits 4 r0.1) (ofNatBits 4 (cq4ChildRoot r0 ⟨0, by omega⟩)) :=
  adj_ofNatBits_of_nbr 2
    ((by decide : ∀ (r : Fin 4) (j : Fin 4),
      (if j = 2 then !(r.1.testBit j.1)
       else if j.1 < 2 ∧ j.1 % 2 = 1 then r.1.testBit j.1 != r.1.testBit (j.1 - 1)
       else r.1.testBit j.1) = (cq4ChildRoot r ⟨0, by omega⟩).testBit j.1) r0)

private theorem adj_cq4_root_child1 (r0 : Fin 4) :
    (crossedCubeGraph 4).Adj (ofNatBits 4 r0.1) (ofNatBits 4 (cq4ChildRoot r0 ⟨1, by omega⟩)) :=
  adj_ofNatBits_of_nbr 3
    ((by decide : ∀ (r : Fin 4) (j : Fin 4),
      (if j = 3 then !(r.1.testBit j.1)
       else if j.1 < 3 ∧ j.1 % 2 = 1 then r.1.testBit j.1 != r.1.testBit (j.1 - 1)
       else r.1.testBit j.1) = (cq4ChildRoot r ⟨1, by omega⟩).testBit j.1) r0)

private theorem adj_cq4_child1_child2 (r0 : Fin 4) :
    (crossedCubeGraph 4).Adj
      (ofNatBits 4 (cq4ChildRoot r0 ⟨1, by omega⟩))
      (ofNatBits 4 (cq4ChildRoot r0 ⟨2, by omega⟩)) :=
  adj_ofNatBits_of_nbr 2
    ((by decide : ∀ (r : Fin 4) (j : Fin 4),
      (if j = 2 then !((cq4ChildRoot r ⟨1, by omega⟩).testBit j.1)
       else if j.1 < 2 ∧ j.1 % 2 = 1 then
         (cq4ChildRoot r ⟨1, by omega⟩).testBit j.1 !=
           (cq4ChildRoot r ⟨1, by omega⟩).testBit (j.1 - 1)
       else (cq4ChildRoot r ⟨1, by omega⟩).testBit j.1) =
        (cq4ChildRoot r ⟨2, by omega⟩).testBit j.1) r0)

private theorem adj_cq4_xor1 (r0 : Fin 4) (a : Fin 3) :
    (crossedCubeGraph 4).Adj
      (ofNatBits 4 (cq4ChildRoot r0 a))
      (ofNatBits 4 (cq4ChildRoot r0 a ^^^ 1)) :=
  adj_ofNatBits_of_nbr 0
    ((by decide : ∀ (r : Fin 4) (x : Fin 3) (j : Fin 4),
      (if j = 0 then !((cq4ChildRoot r x).testBit j.1)
       else if j.1 < 0 ∧ j.1 % 2 = 1 then
         (cq4ChildRoot r x).testBit j.1 != (cq4ChildRoot r x).testBit (j.1 - 1)
       else (cq4ChildRoot r x).testBit j.1) =
        (cq4ChildRoot r x ^^^ 1).testBit j.1) r0 a)

private theorem adj_cq4_xor2 (r0 : Fin 4) (a : Fin 3) :
    (crossedCubeGraph 4).Adj
      (ofNatBits 4 (cq4ChildRoot r0 a))
      (ofNatBits 4 (cq4ChildRoot r0 a ^^^ 2)) :=
  adj_ofNatBits_of_nbr 1
    ((by decide : ∀ (r : Fin 4) (x : Fin 3) (j : Fin 4),
      (if j = 1 then !((cq4ChildRoot r x).testBit j.1)
       else if j.1 < 1 ∧ j.1 % 2 = 1 then
         (cq4ChildRoot r x).testBit j.1 != (cq4ChildRoot r x).testBit (j.1 - 1)
       else (cq4ChildRoot r x).testBit j.1) =
        (cq4ChildRoot r x ^^^ 2).testBit j.1) r0 a)

private theorem adj_cq4_xor1_xor3 (r0 : Fin 4) (a : Fin 3) :
    (crossedCubeGraph 4).Adj
      (ofNatBits 4 (cq4ChildRoot r0 a ^^^ 1))
      (ofNatBits 4 (cq4ChildRoot r0 a ^^^ 3)) :=
  adj_ofNatBits_of_nbr 1
    ((by decide : ∀ (r : Fin 4) (x : Fin 3) (j : Fin 4),
      (if j = 1 then !((cq4ChildRoot r x ^^^ 1).testBit j.1)
       else if j.1 < 1 ∧ j.1 % 2 = 1 then
         (cq4ChildRoot r x ^^^ 1).testBit j.1 != (cq4ChildRoot r x ^^^ 1).testBit (j.1 - 1)
       else (cq4ChildRoot r x ^^^ 1).testBit j.1) =
        (cq4ChildRoot r x ^^^ 3).testBit j.1) r0 a)

private def pqt3InCQ4Walk (r0 : Fin 4) (s : List (Fin 3)) (c : Fin 3) (hs : s.length + 1 < 3) :
    (crossedCubeGraph 4).Walk
      (ofNatBits 4 (pqt3InCQ4Code r0 s)) (ofNatBits 4 (pqt3InCQ4Code r0 (s ++ [c]))) :=
  match s with
  | [] =>
    match c with
    | ⟨0, _⟩ => walk1 (adj_cq4_root_child0 r0)
    | ⟨1, _⟩ => walk1 (adj_cq4_root_child1 r0)
    | ⟨2, _⟩ => walk2 (adj_cq4_root_child1 r0) (adj_cq4_child1_child2 r0)
  | [a] =>
    match c with
    | ⟨0, _⟩ => walk1 (adj_cq4_xor1 r0 a)
    | ⟨1, _⟩ => walk1 (adj_cq4_xor2 r0 a)
    | ⟨2, _⟩ => walk2 (adj_cq4_xor1 r0 a) (adj_cq4_xor1_xor3 r0 a)
  | _ :: _ :: _ => absurd hs (by simp)

private theorem pqt3InCQ4Walk_isPath (r0 : Fin 4) (s : List (Fin 3)) (c : Fin 3)
    (hs : s.length + 1 < 3) : (pqt3InCQ4Walk r0 s c hs).IsPath := by
  have hne : ofNatBits 4 (pqt3InCQ4Code r0 s) ≠ ofNatBits 4 (pqt3InCQ4Code r0 (s ++ [c])) := by
    intro h
    have h1 := pqt3InCQ4Code_inj r0 (by omega) (by simp; omega)
      (ofNatBits_injective (pqt3InCQ4Code_lt r0 s (by omega))
        (pqt3InCQ4Code_lt r0 (s ++ [c]) (by simp; omega)) h)
    have := congrArg List.length h1; simp at this
  match s with
  | [] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => exact walk_cons_nil_isPath _
    | 1 => exact walk_cons_nil_isPath _
    | 2 => exact walk_two_isPath _ _ hne
    | _ + 3 => omega
  | [a] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => exact walk_cons_nil_isPath _
    | 1 => exact walk_cons_nil_isPath _
    | 2 => exact walk_two_isPath _ _ hne
    | _ + 3 => omega
  | _ :: _ :: _ => simp at hs; omega

private theorem pqt3InCQ4Walk_length (r0 : Fin 4) (s : List (Fin 3)) (c : Fin 3)
    (hs : s.length + 1 < 3) : (pqt3InCQ4Walk r0 s c hs).length ≤ 2 := by
  match s with
  | [] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => exact walk1_length_le _
    | 1 => exact walk1_length_le _
    | 2 => exact walk2_length_le _ _
    | _ + 3 => omega
  | [a] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => exact walk1_length_le _
    | 1 => exact walk1_length_le _
    | 2 => exact walk2_length_le _ _
    | _ + 3 => omega
  | _ :: _ :: _ => simp at hs; omega

/-! ### 4. Explicit Dilation-`2` Embedding `PQT_5 ↪ CQ_7` (Lemmas 2 & 4 Base) -/

private def pqt5BlockOf (a b : Fin 3) : ℕ × Fin 4 :=
  match a.1, b.1 with
  | 0, 0 => (1, ⟨1, by omega⟩)
  | 0, 1 => (2, ⟨0, by omega⟩)
  | 0, 2 => (3, ⟨0, by omega⟩)
  | 1, 0 => (5, ⟨1, by omega⟩)
  | 1, 1 => (6, ⟨0, by omega⟩)
  | 1, 2 => (7, ⟨0, by omega⟩)
  | 2, 0 => (4, ⟨1, by omega⟩)
  | 2, 1 => (0, ⟨3, by omega⟩)
  | _, _ => (0, ⟨0, by omega⟩)

private def pqt5Branch22Code : List (Fin 3) → ℕ
  | [] => 66
  | [c] => if c.1 = 0 then 82 else if c.1 = 1 then 98 else 114
  | [c, d] =>
    if c.1 = 0 then (if d.1 = 0 then 83 else if d.1 = 1 then 67 else 2)
    else if c.1 = 1 then (if d.1 = 0 then 97 else if d.1 = 1 then 99 else 34)
    else (if d.1 = 0 then 113 else if d.1 = 1 then 115 else 18)
  | _ => 0

/-- Integer code in `{0, ..., 127}` for every vertex of `PQT_5` embedded into `CQ_7`.
The root maps to `0` (`0000000`), vertex `1` (`0000001`) is unused, and the eight `PQT_3`
subtrees at `011, 012, 013, 021, 022, 023, 031, 032` occupy the eight `CQ_4` blocks of `CQ_7`. -/
def pqt5Code : List (Fin 3) → ℕ
  | [] => 0
  | [a] => if a.1 = 0 then 16 else if a.1 = 1 then 80 else 64
  | a :: b :: s =>
    if a.1 = 2 ∧ b.1 = 2 then pqt5Branch22Code s
    else ((pqt5BlockOf a b).1 <<< 4) ||| pqt3InCQ4Code (pqt5BlockOf a b).2 s

private theorem shift4_or_add {p x : ℕ} (hx : x < 16) : (p <<< 4) ||| x = p * 16 + x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hmul : p * 16 + x = 2 ^ 4 * p + x := by omega
  rw [hmul, Nat.testBit_two_pow_mul_add p hx]
  by_cases hi : 4 ≤ i
  · have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    have hx' : x < 2 ^ i := lt_of_lt_of_le (show x < 2 ^ 4 by omega) hpow
    simp [hi, Nat.testBit_lt_two_pow hx']
  · simp [hi]

private theorem pqt5BlockOf_lt : ∀ a b : Fin 3, (pqt5BlockOf a b).1 < 8 := by decide
private theorem pqt5BlockOf_zero_eq :
    ∀ x y : Fin 3, ¬ (x.1 = 2 ∧ y.1 = 2) → (pqt5BlockOf x y).1 = 0 →
      x = ⟨2, by omega⟩ ∧ y = ⟨1, by omega⟩ := by decide

private theorem pqt5Branch22Code_lt (s : List (Fin 3)) (hs : s.length < 3) :
    pqt5Branch22Code s < 128 := by
  match s with
  | [] => decide
  | [c] => exact (by decide : ∀ x : Fin 3, pqt5Branch22Code [x] < 128) c
  | [c, d] => exact (by decide : ∀ x y : Fin 3, pqt5Branch22Code [x, y] < 128) c d
  | _ :: _ :: _ :: _ => simp at hs; omega

private theorem pqt5Code_lt (v : PQTVertex 5) : pqt5Code v.path < 128 := by
  rcases v with ⟨p, hp⟩
  dsimp only
  match p with
  | [] => decide
  | [a] => exact (by decide : ∀ x : Fin 3, pqt5Code [x] < 128) a
  | a :: b :: s =>
    have hs : s.length < 3 := by simp at hp; omega
    dsimp only [pqt5Code]
    split_ifs with h22
    · exact pqt5Branch22Code_lt s hs
    · have hx := pqt3InCQ4Code_lt (pqt5BlockOf a b).2 s hs
      have hp8 := pqt5BlockOf_lt a b
      rw [shift4_or_add hx]; omega

/-- Vertex `1` (`0000001`) of `CQ_7` is left unused by `pqt5Code`, enabling the `31`-block
`PQT_8 ↪ CQ_12` decomposition. -/
theorem pqt5Code_ne_one (v : PQTVertex 5) : pqt5Code v.path ≠ 1 := by
  rcases v with ⟨p, hp⟩
  dsimp only
  match p with
  | [] => decide
  | [a] => exact (by decide : ∀ x : Fin 3, pqt5Code [x] ≠ 1) a
  | a :: b :: s =>
    have hs : s.length < 3 := by simp at hp; omega
    dsimp only [pqt5Code]
    split_ifs with h22
    · match s with
      | [] => decide
      | [c] => exact (by decide : ∀ x : Fin 3, pqt5Branch22Code [x] ≠ 1) c
      | [c, d] => exact (by decide : ∀ x y : Fin 3, pqt5Branch22Code [x, y] ≠ 1) c d
      | _ :: _ :: _ :: _ => simp at hs; omega
    · have hx := pqt3InCQ4Code_lt (pqt5BlockOf a b).2 s hs
      rw [shift4_or_add hx]
      by_cases hp0 : (pqt5BlockOf a b).1 = 0
      · obtain ⟨ha, hb⟩ := pqt5BlockOf_zero_eq a b h22 hp0
        rw [ha, hb]
        cases s with
        | nil => decide
        | cons c rs =>
          have h4 := pqt3InCQ4Code_ge_four (pqt5BlockOf ⟨2, by omega⟩ ⟨1, by omega⟩).2 (c :: rs)
            (by simp) hs
          omega
      · omega

private def IsPQT5Skel : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: _ => a.1 = 2 ∧ b.1 = 2

private theorem pqt5Code_mod_lt_four_of_skel {p : List (Fin 3)} (hp : p.length < 5)
    (hs : IsPQT5Skel p) : pqt5Code p % 16 < 4 := by
  match p with
  | [] => decide
  | [a] => exact (by decide : ∀ x : Fin 3, pqt5Code [x] % 16 < 4) a
  | [a, b] => exact (by decide : ∀ x y : Fin 3, pqt5Code [x, y] % 16 < 4) a b
  | a :: b :: c :: rest =>
    have h22 : a.1 = 2 ∧ b.1 = 2 := hs
    dsimp only [pqt5Code]
    simp only [h22, and_self, ↓reduceIte]
    match rest with
    | [] => exact (by decide : ∀ x : Fin 3, pqt5Branch22Code [x] % 16 < 4) c
    | [d] => exact (by decide : ∀ x y : Fin 3, pqt5Branch22Code [x, y] % 16 < 4) c d
    | _ :: _ :: _ => simp at hp; omega

private def pqt5SkelList (i : Fin 25) : List (Fin 3) :=
  match i.1 with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [0, 1]
  | 6 => [0, 2]
  | 7 => [1, 0]
  | 8 => [1, 1]
  | 9 => [1, 2]
  | 10 => [2, 0]
  | 11 => [2, 1]
  | 12 => [2, 2]
  | 13 => [2, 2, 0]
  | 14 => [2, 2, 0, 0]
  | 15 => [2, 2, 0, 1]
  | 16 => [2, 2, 0, 2]
  | 17 => [2, 2, 1]
  | 18 => [2, 2, 1, 0]
  | 19 => [2, 2, 1, 1]
  | 20 => [2, 2, 1, 2]
  | 21 => [2, 2, 2]
  | 22 => [2, 2, 2, 0]
  | 23 => [2, 2, 2, 1]
  | _ => [2, 2, 2, 2]

private theorem exists_pqt5Skel_eq {p : List (Fin 3)} (hp : p.length < 5) (hs : IsPQT5Skel p) :
    ∃ i : Fin 25, pqt5SkelList i = p := by
  match p with
  | [] => exact ⟨⟨0, by omega⟩, rfl⟩
  | [a] =>
    fin_cases a
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨3, by omega⟩, rfl⟩
  | [a, b] =>
    fin_cases a <;> fin_cases b
    · exact ⟨⟨4, by omega⟩, rfl⟩
    · exact ⟨⟨5, by omega⟩, rfl⟩
    · exact ⟨⟨6, by omega⟩, rfl⟩
    · exact ⟨⟨7, by omega⟩, rfl⟩
    · exact ⟨⟨8, by omega⟩, rfl⟩
    · exact ⟨⟨9, by omega⟩, rfl⟩
    · exact ⟨⟨10, by omega⟩, rfl⟩
    · exact ⟨⟨11, by omega⟩, rfl⟩
    · exact ⟨⟨12, by omega⟩, rfl⟩
  | a :: b :: c :: rest =>
    have ha : a = 2 := Fin.ext hs.1
    have hb : b = 2 := Fin.ext hs.2
    subst ha; subst hb
    match rest with
    | [] =>
      fin_cases c
      · exact ⟨⟨13, by omega⟩, rfl⟩
      · exact ⟨⟨17, by omega⟩, rfl⟩
      · exact ⟨⟨21, by omega⟩, rfl⟩
    | [d] =>
      fin_cases c <;> fin_cases d
      · exact ⟨⟨14, by omega⟩, rfl⟩
      · exact ⟨⟨15, by omega⟩, rfl⟩
      · exact ⟨⟨16, by omega⟩, rfl⟩
      · exact ⟨⟨18, by omega⟩, rfl⟩
      · exact ⟨⟨19, by omega⟩, rfl⟩
      · exact ⟨⟨20, by omega⟩, rfl⟩
      · exact ⟨⟨22, by omega⟩, rfl⟩
      · exact ⟨⟨23, by omega⟩, rfl⟩
      · exact ⟨⟨24, by omega⟩, rfl⟩
    | _ :: _ :: _ => simp at hp; omega

private theorem pqt5Skel_code_inj :
    ∀ i j : Fin 25, pqt5Code (pqt5SkelList i) = pqt5Code (pqt5SkelList j) → i = j := by
  decide

private theorem pqt5Code_not_skel_ge_four {p : List (Fin 3)} (hp : p.length < 5)
    (hns : ¬ IsPQT5Skel p) : 4 ≤ pqt5Code p % 16 := by
  match p with
  | [] => exact absurd trivial hns
  | [_] => exact absurd trivial hns
  | [_, _] => exact absurd trivial hns
  | a :: b :: c :: rest =>
    have h22 : ¬ (a.1 = 2 ∧ b.1 = 2) := hns
    have hs : (c :: rest).length < 3 := by simp only [List.length_cons] at hp ⊢; omega
    dsimp only [pqt5Code]
    simp only [h22, ↓reduceIte]
    rw [shift4_or_add (pqt3InCQ4Code_lt _ _ hs)]
    have hlt := pqt3InCQ4Code_lt (pqt5BlockOf a b).2 (c :: rest) hs
    have hge := pqt3InCQ4Code_ge_four (pqt5BlockOf a b).2 (c :: rest) (by simp) hs
    omega

private theorem pqt5BlockOf_inj :
    ∀ a₁ b₁ a₂ b₂ : Fin 3, ¬ (a₁.1 = 2 ∧ b₁.1 = 2) → ¬ (a₂.1 = 2 ∧ b₂.1 = 2) →
      (pqt5BlockOf a₁ b₁).1 = (pqt5BlockOf a₂ b₂).1 → a₁ = a₂ ∧ b₁ = b₂ := by decide

/-- `pqt5Code` is injective on all `121` vertices of `PQT_5`. -/
theorem pqt5Code_injective : Function.Injective (fun v : PQTVertex 5 ↦ pqt5Code v.path) := by
  intro u v huv
  dsimp only at huv
  by_cases hu : IsPQT5Skel u.path
  · by_cases hv : IsPQT5Skel v.path
    · obtain ⟨i, hi⟩ := exists_pqt5Skel_eq u.length_lt hu
      obtain ⟨j, hj⟩ := exists_pqt5Skel_eq v.length_lt hv
      have hij : i = j := pqt5Skel_code_inj i j (by rw [hi, hj]; exact huv)
      subst hij
      exact KAryTreeVertex.ext (hi.symm.trans hj)
    · exfalso
      have h1 := pqt5Code_mod_lt_four_of_skel u.length_lt hu
      have h2 := pqt5Code_not_skel_ge_four v.length_lt hv
      rw [huv] at h1; omega
  · by_cases hv : IsPQT5Skel v.path
    · exfalso
      have h1 := pqt5Code_not_skel_ge_four u.length_lt hu
      have h2 := pqt5Code_mod_lt_four_of_skel v.length_lt hv
      rw [huv] at h1; omega
    · rcases u with ⟨pu, hpu⟩
      rcases v with ⟨pv, hpv⟩
      match pu, pv with
      | a₁ :: b₁ :: c₁ :: r₁, a₂ :: b₂ :: c₂ :: r₂ =>
        have h22₁ : ¬ (a₁.1 = 2 ∧ b₁.1 = 2) := hu
        have h22₂ : ¬ (a₂.1 = 2 ∧ b₂.1 = 2) := hv
        have hs₁ : (c₁ :: r₁).length < 3 := by simp only [List.length_cons] at hpu ⊢; omega
        have hs₂ : (c₂ :: r₂).length < 3 := by simp only [List.length_cons] at hpv ⊢; omega
        dsimp only [pqt5Code] at huv
        simp only [h22₁, h22₂, ↓reduceIte] at huv
        rw [shift4_or_add (pqt3InCQ4Code_lt _ _ hs₁),
          shift4_or_add (pqt3InCQ4Code_lt _ _ hs₂)] at huv
        have hlt₁ := pqt3InCQ4Code_lt (pqt5BlockOf a₁ b₁).2 (c₁ :: r₁) hs₁
        have hlt₂ := pqt3InCQ4Code_lt (pqt5BlockOf a₂ b₂).2 (c₂ :: r₂) hs₂
        have hblk : (pqt5BlockOf a₁ b₁).1 = (pqt5BlockOf a₂ b₂).1 := by omega
        obtain ⟨rfl, rfl⟩ := pqt5BlockOf_inj a₁ b₁ a₂ b₂ h22₁ h22₂ hblk
        have hmod : pqt3InCQ4Code (pqt5BlockOf a₁ b₁).2 (c₁ :: r₁) =
            pqt3InCQ4Code (pqt5BlockOf a₁ b₁).2 (c₂ :: r₂) := by omega
        have hrs := pqt3InCQ4Code_inj (pqt5BlockOf a₁ b₁).2 hs₁ hs₂ hmod
        exact KAryTreeVertex.ext (by simp [hrs])
      | [], _ | [_], _ | [_, _], _ => exact absurd trivial hu
      | _, [] | _, [_] | _, [_, _] => exact absurd trivial hv

/-- Vertex mapping `PQT_5 → CQ_7`. -/
def embedPQT5Fun (v : PQTVertex 5) : Fin 7 → Bool :=
  ofNatBits 7 (pqt5Code v.path)

theorem embedPQT5Fun_injective : Function.Injective embedPQT5Fun := fun u v h ↦
  pqt5Code_injective (ofNatBits_injective (pqt5Code_lt u) (pqt5Code_lt v) h)

private def liftBlock4To7 (p : ℕ) {x y : ℕ} (hx : x < 16) (hy : y < 16)
    (w : (crossedCubeGraph 4).Walk (ofNatBits 4 x) (ofNatBits 4 y)) :
    (crossedCubeGraph 7).Walk (ofNatBits 7 ((p <<< 4) ||| x)) (ofNatBits 7 ((p <<< 4) ||| y)) :=
  (w.map (concatBitsEmbedding (m := 4) (k := 3) (ofNatBits 3 p)).toHom).copy
    ((concatBitsEmbedding_apply _ _).trans (concatBits_ofNatBits p x (show x < 2 ^ 4 by omega)))
    ((concatBitsEmbedding_apply _ _).trans (concatBits_ofNatBits p y (show y < 2 ^ 4 by omega)))

private theorem liftBlock4To7_isPath (p : ℕ) {x y : ℕ} (hx : x < 16) (hy : y < 16)
    {w : (crossedCubeGraph 4).Walk (ofNatBits 4 x) (ofNatBits 4 y)} (hw : w.IsPath) :
    (liftBlock4To7 p hx hy w).IsPath :=
  walk_copy_isPath
    (walk_map_isPath_of_injective
      (concatBitsEmbedding (m := 4) (k := 3) (ofNatBits 3 p)).toHom
      (concatBitsEmbedding (m := 4) (k := 3) (ofNatBits 3 p)).injective hw) _ _

private theorem liftBlock4To7_length (p : ℕ) {x y : ℕ} (hx : x < 16) (hy : y < 16)
    (w : (crossedCubeGraph 4).Walk (ofNatBits 4 x) (ofNatBits 4 y)) :
    (liftBlock4To7 p hx hy w).length = w.length := by
  simp [liftBlock4To7]

private theorem adj7 (u v : ℕ) (d : Fin 7)
    (h : ∀ j : Fin 7,
      (if j = d then !(u.testBit j.1)
       else if j.1 < d.1 ∧ j.1 % 2 = 1 then u.testBit j.1 != u.testBit (j.1 - 1)
       else u.testBit j.1) = v.testBit j.1) :
    (crossedCubeGraph 7).Adj (ofNatBits 7 u) (ofNatBits 7 v) :=
  adj_ofNatBits_of_nbr d h

private def pqt5Branch22Walk (s : List (Fin 3)) (c : Fin 3) (hs : s.length + 1 < 3) :
    (crossedCubeGraph 7).Walk
      (ofNatBits 7 (pqt5Branch22Code s)) (ofNatBits 7 (pqt5Branch22Code (s ++ [c]))) :=
  match s with
  | [] =>
    match hc : c.1 with
    | 0 => walk1Copy (adj7 66 82 4 (by decide)) (by simp [pqt5Branch22Code])
        (by simp [pqt5Branch22Code, hc])
    | 1 => walk1Copy (adj7 66 98 5 (by decide)) (by simp [pqt5Branch22Code])
        (by simp [pqt5Branch22Code, hc])
    | 2 =>
      walk2Copy (adj7 66 82 4 (by decide)) (adj7 82 114 5 (by decide))
        (by simp [pqt5Branch22Code]) (by simp [pqt5Branch22Code, hc])
    | _ + 3 => absurd c.2 (by omega)
  | [a] =>
    match ha : a.1, hc : c.1 with
    | 0, 0 =>
      walk1Copy (adj7 82 83 0 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 0, 1 =>
      walk2Copy (adj7 82 66 4 (by decide)) (adj7 66 67 0 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 0, 2 =>
      walk2Copy (adj7 82 66 4 (by decide)) (adj7 66 2 6 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 1, 0 =>
      walk2Copy (adj7 98 99 0 (by decide)) (adj7 99 97 1 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 1, 1 =>
      walk1Copy (adj7 98 99 0 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 1, 2 =>
      walk1Copy (adj7 98 34 6 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 2, 0 =>
      walk2Copy (adj7 114 115 0 (by decide)) (adj7 115 113 1 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 2, 1 =>
      walk1Copy (adj7 114 115 0 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | 2, 2 =>
      walk1Copy (adj7 114 18 6 (by decide))
        (by simp [pqt5Branch22Code, ha]) (by simp [pqt5Branch22Code, ha, hc])
    | _ + 3, _ => absurd a.2 (by omega)
    | _, _ + 3 => absurd c.2 (by omega)
  | _ :: _ :: _ => absurd hs (by simp)

private theorem walk1Copy_spec {m u v : ℕ} {x y : Fin m → Bool}
    (h : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y) :
    (walk1Copy h hx hy).IsPath ∧ (walk1Copy h hx hy).length ≤ 2 :=
  ⟨walk1Copy_isPath h hx hy, walk1Copy_length_le h hx hy⟩

private theorem walk2Copy_spec {m u w v : ℕ} {x y : Fin m → Bool}
    (h₁ : (crossedCubeGraph m).Adj (ofNatBits m u) (ofNatBits m w))
    (h₂ : (crossedCubeGraph m).Adj (ofNatBits m w) (ofNatBits m v))
    (hx : ofNatBits m u = x) (hy : ofNatBits m v = y)
    (hu : u < 2 ^ m) (hv : v < 2 ^ m) (huv : u ≠ v) :
    (walk2Copy h₁ h₂ hx hy).IsPath ∧ (walk2Copy h₁ h₂ hx hy).length ≤ 2 :=
  ⟨walk2Copy_isPath h₁ h₂ hx hy (fun h ↦ huv (ofNatBits_injective hu hv h)),
   walk2Copy_length_le h₁ h₂ hx hy⟩

private theorem pqt5Branch22Walk_spec (s : List (Fin 3)) (c : Fin 3) (hs : s.length + 1 < 3) :
    (pqt5Branch22Walk s c hs).IsPath ∧ (pqt5Branch22Walk s c hs).length ≤ 2 := by
  match s with
  | [] =>
    fin_cases c
    · exact walk1Copy_spec _ _ _
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
  | [a] =>
    fin_cases a <;> fin_cases c
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
    · exact walk1Copy_spec _ _ _
  | _ :: _ :: _ => simp at hs; omega

private def pqt5PathWalk (p : List (Fin 3)) (c : Fin 3) (hp : (p ++ [c]).length < 5) :
    (crossedCubeGraph 7).Walk
      (ofNatBits 7 (pqt5Code p)) (ofNatBits 7 (pqt5Code (p ++ [c]))) :=
  match p with
  | [] =>
    match hcv : c.1 with
    | 0 => walk1Copy (adj7 0 16 4 (by decide)) (by simp [pqt5Code]) (by simp [pqt5Code, hcv])
    | 1 =>
      walk2Copy (adj7 0 64 6 (by decide)) (adj7 64 80 4 (by decide))
        (by simp [pqt5Code]) (by simp [pqt5Code, hcv])
    | 2 => walk1Copy (adj7 0 64 6 (by decide)) (by simp [pqt5Code]) (by simp [pqt5Code, hcv])
    | _ + 3 => absurd c.2 (by omega)
  | [a] =>
    match ha : a.1, hcv : c.1 with
    | 0, 0 =>
      walk1Copy (adj7 16 17 0 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 0, 1 =>
      walk2Copy (adj7 16 0 4 (by decide)) (adj7 0 32 5 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 0, 2 =>
      walk1Copy (adj7 16 48 5 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 1, 0 =>
      walk1Copy (adj7 80 81 0 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 1, 1 =>
      walk2Copy (adj7 80 64 4 (by decide)) (adj7 64 96 5 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 1, 2 =>
      walk1Copy (adj7 80 112 5 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 2, 0 =>
      walk1Copy (adj7 64 65 0 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 2, 1 =>
      walk2Copy (adj7 64 65 0 (by decide)) (adj7 65 3 6 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5BlockOf, pqt3InCQ4Code, ha, hcv])
    | 2, 2 =>
      walk1Copy (adj7 64 66 1 (by decide))
        (by simp [pqt5Code, ha]) (by simp [pqt5Code, pqt5Branch22Code, ha, hcv])
    | _ + 3, _ => absurd a.2 (by omega)
    | _, _ + 3 => absurd c.2 (by omega)
  | a :: b :: s =>
    have hs : s.length + 1 < 3 := by simp at hp; omega
    if h22 : a.1 = 2 ∧ b.1 = 2 then
      (pqt5Branch22Walk s c hs).copy
        (by simp [pqt5Code, h22]) (by simp [pqt5Code, h22])
    else
      (liftBlock4To7 (pqt5BlockOf a b).1
        (pqt3InCQ4Code_lt _ s (by omega))
        (pqt3InCQ4Code_lt _ (s ++ [c]) (by simp; omega))
        (pqt3InCQ4Walk (pqt5BlockOf a b).2 s c hs)).copy
        (by simp [pqt5Code, h22]) (by simp [pqt5Code, h22])

private theorem pqt5PathWalk_spec (p : List (Fin 3)) (c : Fin 3) (hp : (p ++ [c]).length < 5) :
    (pqt5PathWalk p c hp).IsPath ∧ (pqt5PathWalk p c hp).length ≤ 2 := by
  match p with
  | [] =>
    fin_cases c
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
  | [a] =>
    fin_cases a <;> fin_cases c
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
    · exact walk1Copy_spec _ _ _
    · exact walk2Copy_spec _ _ _ _ (by decide) (by decide) (by decide)
    · exact walk1Copy_spec _ _ _
  | a :: b :: s =>
    dsimp only [pqt5PathWalk]
    split_ifs
    · exact ⟨walk_copy_isPath (pqt5Branch22Walk_spec _ _ _).1 _ _,
        (Walk.length_copy _ _ _).trans_le (pqt5Branch22Walk_spec _ _ _).2⟩
    · exact ⟨walk_copy_isPath (liftBlock4To7_isPath _ _ _ (pqt3InCQ4Walk_isPath _ _ _ _)) _ _,
        (Walk.length_copy _ _ _).trans_le ((liftBlock4To7_length _ _ _ _).trans_le
          (pqt3InCQ4Walk_length _ _ _ _))⟩

private def pqt5ChildWalk (u v : PQTVertex 5) (c : Fin 3) (hc : v.path = u.path ++ [c]) :
    (crossedCubeGraph 7).Walk (embedPQT5Fun u) (embedPQT5Fun v) :=
  (pqt5PathWalk u.path c (hc ▸ v.length_lt)).copy
    (by simp [embedPQT5Fun]) (by simp [embedPQT5Fun, hc])

private theorem pqt5ChildWalk_isPath (u v : PQTVertex 5) (c : Fin 3)
    (hc : v.path = u.path ++ [c]) : (pqt5ChildWalk u v c hc).IsPath :=
  walk_copy_isPath (pqt5PathWalk_spec u.path c (hc ▸ v.length_lt)).1 _ _

private theorem pqt5ChildWalk_length (u v : PQTVertex 5) (c : Fin 3)
    (hc : v.path = u.path ++ [c]) : (pqt5ChildWalk u v c hc).length ≤ 2 :=
  (Walk.length_copy _ _ _).trans_le (pqt5PathWalk_spec u.path c (hc ▸ v.length_lt)).2

/-- Explicit dilation-`2` embedding `PQT_5 ↪ CQ_7` (Lemma 2 and Lemma 4 base case). -/
noncomputable def embedPQT5 : GraphEmbedding (pqtGraph 5) (crossedCubeGraph 7) :=
  mkPQTGraphEmbedding embedPQT5Fun embedPQT5Fun_injective pqt5ChildWalk pqt5ChildWalk_isPath

@[simp]
theorem embedPQT5_toFun : embedPQT5.toFun = embedPQT5Fun :=
  mkPQTGraphEmbedding_toFun _ _ _ _

theorem embedPQT5_root :
    embedPQT5.toFun (KAryTreeVertex.root (by omega : 1 ≤ 5)) = allZeros 7 := by
  rw [embedPQT5_toFun]; simp [embedPQT5Fun, pqt5Code]

theorem embedPQT5_ne_one (v : PQTVertex 5) : embedPQT5.toFun v ≠ ofNatBits 7 1 := by
  rw [embedPQT5_toFun]
  intro h
  exact pqt5Code_ne_one v (ofNatBits_injective (m := 7) (pqt5Code_lt v) (by decide) h)

theorem embedPQT5_hasRouteDilationLe : embedPQT5.HasRouteDilationLe 2 :=
  mkPQTGraphEmbedding_hasRouteDilationLe _ _ _ _ pqt5ChildWalk_length

/-- Exact dilation of `embedPQT5` is `2`, achieved on edge `0 — 02` (`0000000` to `1010000`). -/
theorem embedPQT5_dilation_eq_two :
    embeddingDilation (pqtGraph 5) (crossedCubeGraph 7) embedPQT5.toFun = 2 := by
  apply embeddingDilation_eq_of_le_of_exists
  · exact embedPQT5.embeddingDilation_le embedPQT5_hasRouteDilationLe
  · refine ⟨⟨[], by simp⟩, ⟨[⟨1, by omega⟩], by simp⟩,
      karyTreeGraph_adj_iff.2 (Or.inl ⟨⟨1, by omega⟩, rfl⟩), ?_⟩
    have h0 : embedPQT5.toFun ⟨[], by simp⟩ = ofNatBits 7 0 := by simp [embedPQT5Fun, pqt5Code]
    have h1 : embedPQT5.toFun ⟨[⟨1, by omega⟩], by simp⟩ = ofNatBits 7 80 := by
      simp [embedPQT5Fun, pqt5Code]
    rw [h0, h1]
    refine two_le_edist_of_ne_of_not_adj ?_ ?_
    · intro h
      have := ofNatBits_injective (m := 7) (by decide) (by decide) h
      omega
    · intro hadj
      obtain ⟨d, hd⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadj
      have hdec : ∀ d'' : Fin 7, ∃ j : Fin 7,
          (if j = d'' then !((0 : ℕ).testBit j.1)
           else if j.1 < d''.1 ∧ j.1 % 2 = 1 then (0 : ℕ).testBit j.1 != (0 : ℕ).testBit (j.1 - 1)
           else (0 : ℕ).testBit j.1) ≠ (80 : ℕ).testBit j.1 := by decide
      obtain ⟨j, hj⟩ := hdec d
      have hne : crossedCubeNbr 7 (ofNatBits 7 0) d j ≠ ofNatBits 7 80 j := by
        rw [crossedCubeNbr_apply]; simp only [ofNatBits_apply]; exact hj
      exact hne (congrFun hd.symm j)

end Papers.arxiv_2208_11172
