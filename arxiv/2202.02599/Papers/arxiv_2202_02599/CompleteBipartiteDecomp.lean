module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02599.StrongOrdering

/-!
# Uehara–Valiente Complete Bipartite Decomposition

This module formalizes the Uehara–Valiente complete bipartite decomposition $(K_i, J_i)$ of a
connected bipartite graph equipped with a strong bipartite ordering, its properties `(a)`–`(g)`,
and its inductive construction (`completeBipartiteDecomp`), from Gómez and Gutiérrez, *Path
eccentricity of graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Complete bipartite decomposition**: `bipartiteSuffixSet`, `CompleteBipartiteDecomp`,
  `completeBipartiteDecomp`.
- **Structural properties `(a)`–`(g)`**: `CompleteBipartiteDecomp.prop_a_completeBipartite`,
  `CompleteBipartiteDecomp.prop_a_adj_succ`, `CompleteBipartiteDecomp.prop_a_not_adj_gt_succ`,
  `CompleteBipartiteDecomp.prop_b_J_subset`, `CompleteBipartiteDecomp.prop_c_J_xConvex`,
  `CompleteBipartiteDecomp.prop_c_J_yConvex`, `CompleteBipartiteDecomp.prop_c_bounds_X`,
  `CompleteBipartiteDecomp.prop_c_bounds_Y`,
  `CompleteBipartiteDecomp.prop_d_neighborSet_J_subset`,
  `CompleteBipartiteDecomp.prop_d_neighborSet_anti_X`,
  `CompleteBipartiteDecomp.prop_d_neighborSet_anti_Y`, `CompleteBipartiteDecomp.prop_e_xy`,
  `CompleteBipartiteDecomp.prop_e_yx`, `CompleteBipartiteDecomp.prop_f_Y`,
  `CompleteBipartiteDecomp.prop_f_X`, `CompleteBipartiteDecomp.prop_g_J_empty`.

## Source correspondence

- `convex.tex` lines 166–229: `CompleteBipartiteDecomp`, `completeBipartiteDecomp`, properties
  `(a)`–`(g)`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### Uehara–Valiente Complete Bipartite Decomposition -/

section CompleteBipartiteDecomp

variable {V : Type*}

/-- Suffix vertex set `{x_j : p ≤ j} ∪ {y_b : q ≤ b}` in a bipartite ordering `(xOrd, yOrd)`. -/
def bipartiteSuffixSet {X Y : Set V} {n m : ℕ} (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
    (p q : ℕ) : Set V :=
  {v : V | ∃ j : Fin n, p ≤ j.1 ∧ v = (xOrd j).1} ∪
    {v : V | ∃ b : Fin m, q ≤ b.1 ∧ v = (yOrd b).1}

/-- The **Uehara–Valiente complete bipartite decomposition** $(K_1, J_1), \dots, (K_k, J_k)$ of a
connected bipartite graph `G` equipped with a strong bipartite ordering `(xOrd, yOrd)`. -/
structure CompleteBipartiteDecomp (G : SimpleGraph V) (X Y : Set V) {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) where
  /-- Number $k \ge 1$ of blocks $(K_i, J_i)$ in the complete bipartite decomposition. -/
  len : ℕ
  /-- Positivity $0 < k$ of the number of decomposition blocks. -/
  len_pos : 0 < len
  /-- Leftmost $X$-index $\ell_X(K_i)$ of block $i$. -/
  lXIdx : Fin len → Fin n
  /-- Rightmost $X$-index $r_X(K_i)$ of block $i$. -/
  rXIdx : Fin len → Fin n
  /-- Leftmost $Y$-index $\ell_Y(K_i)$ of block $i$. -/
  lYIdx : Fin len → Fin m
  /-- Rightmost $Y$-index $r_Y(K_i)$ of block $i$. -/
  rYIdx : Fin len → Fin m
  /-- Vertex set $V(K_i)$ of the complete bipartite block $K_i$. -/
  K : Fin len → Set V
  /-- Set $J_i$ of vertices isolated in the residual graph after deleting $K_i$. -/
  J : Fin len → Set V
  /-- The initial block starts at the first $X$-vertex $\ell_X(K_0) = x_0$. -/
  lXIdx_zero_val : (lXIdx ⟨0, len_pos⟩).1 = 0
  /-- The initial block starts at the first $Y$-vertex $\ell_Y(K_0) = y_0$. -/
  lYIdx_zero_val : (lYIdx ⟨0, len_pos⟩).1 = 0
  /-- Every block has nonempty $X$-interval $\ell_X(K_i) \le r_X(K_i)$. -/
  lXIdx_le_rXIdx : ∀ i : Fin len, lXIdx i ≤ rXIdx i
  /-- Every block has nonempty $Y$-interval $\ell_Y(K_i) \le r_Y(K_i)$. -/
  lYIdx_le_rYIdx : ∀ i : Fin len, lYIdx i ≤ rYIdx i
  /-- Consecutive $X$-intervals are strictly separated: $r_X(K_i) < \ell_X(K_{i+1})$. -/
  rXIdx_lt_succ : ∀ (i : Fin len) (hi : i.1 + 1 < len), (rXIdx i).1 < (lXIdx ⟨i.1 + 1, hi⟩).1
  /-- Consecutive $Y$-intervals are strictly separated: $r_Y(K_i) < \ell_Y(K_{i+1})$. -/
  rYIdx_lt_succ : ∀ (i : Fin len) (hi : i.1 + 1 < len), (rYIdx i).1 < (lYIdx ⟨i.1 + 1, hi⟩).1
  /-- Interval characterization of $V(K_i)$ along `xOrd` and `yOrd`. -/
  K_iff : ∀ (i : Fin len) (v : V), v ∈ K i ↔
    (∃ j : Fin n, lXIdx i ≤ j ∧ j ≤ rXIdx i ∧ v = (xOrd j).1) ∨
    (∃ b : Fin m, lYIdx i ≤ b ∧ b ≤ rYIdx i ∧ v = (yOrd b).1)
  /-- Gap-interval characterization of $J_i$ between block $i$ and block $i + 1$. -/
  J_iff : ∀ (i : Fin len) (v : V), v ∈ J i ↔
    (∃ j : Fin n, (rXIdx i).1 < j.1 ∧
      j.1 < (if hi : i.1 + 1 < len then (lXIdx ⟨i.1 + 1, hi⟩).1 else n) ∧ v = (xOrd j).1) ∨
    (∃ b : Fin m, (rYIdx i).1 < b.1 ∧
      b.1 < (if hi : i.1 + 1 < len then (lYIdx ⟨i.1 + 1, hi⟩).1 else m) ∧ v = (yOrd b).1)
  /-- Inductive step characterization
      $V(K_i) = (N_G(\ell_X(K_i)) \cup N_G(\ell_Y(K_i))) \cap S_i$. -/
  K_eq_step : ∀ i : Fin len,
    K i = (G.neighborSet (xOrd (lXIdx i)).1 ∪ G.neighborSet (yOrd (lYIdx i)).1) ∩
      bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1
  /-- Inductive step characterization of $J_i$ as isolated vertices in $S_i \setminus V(K_i)$. -/
  J_eq_step : ∀ i : Fin len,
    J i = {v ∈ bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1 \ K i |
      ∀ w ∈ bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1 \ K i, ¬ G.Adj v w}
  /-- Connectedness of each residual suffix subgraph induced by $S_i$. -/
  residual_connected : ∀ i : Fin len,
    (G.induce (bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1)).Connected

namespace CompleteBipartiteDecomp

variable {G : SimpleGraph V} {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}

/-- Minimum $X$-vertex $\ell_X(K_i)$ of block `i`. -/
@[expose]
def lX (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) : V := (xOrd (d.lXIdx i)).1

/-- Definitional expansion of `CompleteBipartiteDecomp.lX`. -/
theorem lX_def (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.lX i = (xOrd (d.lXIdx i)).1 := rfl

/-- Maximum $X$-vertex $r_X(K_i)$ of block `i`. -/
@[expose]
def rX (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) : V := (xOrd (d.rXIdx i)).1

/-- Definitional expansion of `CompleteBipartiteDecomp.rX`. -/
theorem rX_def (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.rX i = (xOrd (d.rXIdx i)).1 := rfl

/-- Minimum $Y$-vertex $\ell_Y(K_i)$ of block `i`. -/
@[expose]
def lY (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) : V := (yOrd (d.lYIdx i)).1

/-- Definitional expansion of `CompleteBipartiteDecomp.lY`. -/
theorem lY_def (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.lY i = (yOrd (d.lYIdx i)).1 := rfl

/-- Maximum $Y$-vertex $r_Y(K_i)$ of block `i`. -/
@[expose]
def rY (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) : V := (yOrd (d.rYIdx i)).1

/-- Definitional expansion of `CompleteBipartiteDecomp.rY`. -/
theorem rY_def (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.rY i = (yOrd (d.rYIdx i)).1 := rfl

/-- Residual vertex set at the start of step `i`. -/
@[expose]
def residual (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) : Set V :=
  bipartiteSuffixSet xOrd yOrd (d.lXIdx i).1 (d.lYIdx i).1

/-- Last block index `k - 1` in `Fin d.len`. -/
@[expose]
def lastIdx (d : CompleteBipartiteDecomp G X Y xOrd yOrd) : Fin d.len :=
  ⟨d.len - 1, Nat.sub_lt d.len_pos Nat.one_pos⟩

/-- Definitional expansion of `CompleteBipartiteDecomp.lastIdx`. -/
theorem lastIdx_def (d : CompleteBipartiteDecomp G X Y xOrd yOrd) :
    d.lastIdx = ⟨d.len - 1, Nat.sub_lt d.len_pos Nat.one_pos⟩ := rfl

/-- Swapping `X` and `Y` in a `CompleteBipartiteDecomp` swaps the part-indexed endpoints. -/
def symm (d : CompleteBipartiteDecomp G X Y xOrd yOrd) :
    CompleteBipartiteDecomp G Y X yOrd xOrd where
  len := d.len
  len_pos := d.len_pos
  lXIdx := d.lYIdx
  rXIdx := d.rYIdx
  lYIdx := d.lXIdx
  rYIdx := d.rXIdx
  K := d.K
  J := d.J
  lXIdx_zero_val := d.lYIdx_zero_val
  lYIdx_zero_val := d.lXIdx_zero_val
  lXIdx_le_rXIdx := d.lYIdx_le_rYIdx
  lYIdx_le_rYIdx := d.lXIdx_le_rXIdx
  rXIdx_lt_succ := d.rYIdx_lt_succ
  rYIdx_lt_succ := d.rXIdx_lt_succ
  K_iff i v := (d.K_iff i v).trans Or.comm
  J_iff i v := (d.J_iff i v).trans Or.comm
  K_eq_step i := by
    have hc : bipartiteSuffixSet yOrd xOrd (d.lYIdx i).1 (d.lXIdx i).1 =
        bipartiteSuffixSet xOrd yOrd (d.lXIdx i).1 (d.lYIdx i).1 := Set.union_comm _ _
    rw [hc, Set.union_comm (G.neighborSet _) (G.neighborSet _)]; exact d.K_eq_step i
  J_eq_step i := by
    have hc : bipartiteSuffixSet yOrd xOrd (d.lYIdx i).1 (d.lXIdx i).1 =
        bipartiteSuffixSet xOrd yOrd (d.lXIdx i).1 (d.lYIdx i).1 := Set.union_comm _ _
    rw [hc]; exact d.J_eq_step i
  residual_connected i := by
    have hc : bipartiteSuffixSet yOrd xOrd (d.lYIdx i).1 (d.lXIdx i).1 =
        bipartiteSuffixSet xOrd yOrd (d.lXIdx i).1 (d.lYIdx i).1 := Set.union_comm _ _
    rw [hc]; exact d.residual_connected i

theorem lXIdx_strictMono (d : CompleteBipartiteDecomp G X Y xOrd yOrd) : StrictMono d.lXIdx := by
  have hnat : ∀ (b : ℕ) (hb : b < d.len) (a : ℕ) (hab : a < b),
      (d.lXIdx ⟨a, lt_trans hab hb⟩).1 < (d.lXIdx ⟨b, hb⟩).1 := by
    intro b
    induction b with
    | zero => intro _ _ hab; exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
      intro hb a hab
      have hb0 : b < d.len := Nat.lt_of_succ_lt hb
      have hstep := lt_of_le_of_lt (d.lXIdx_le_rXIdx ⟨b, hb0⟩) (d.rXIdx_lt_succ ⟨b, hb0⟩ hb)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact lt_trans (ih hb0 a hlt) hstep
      · exact hstep
  intro i j hij
  exact hnat j.1 j.2 i.1 hij

theorem lYIdx_strictMono (d : CompleteBipartiteDecomp G X Y xOrd yOrd) : StrictMono d.lYIdx :=
  d.symm.lXIdx_strictMono

theorem lXIdx_zero (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (hn : 0 < n) :
    d.lXIdx ⟨0, d.len_pos⟩ = ⟨0, hn⟩ := Fin.ext d.lXIdx_zero_val

theorem lYIdx_zero (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (hm : 0 < m) :
    d.lYIdx ⟨0, d.len_pos⟩ = ⟨0, hm⟩ := Fin.ext d.lYIdx_zero_val

/-- Initial block equation $V(K_1) = N_G(x_1) \cup N_G(y_1)$. -/
theorem K_zero_eq (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hn : 0 < n) (hm : 0 < m) :
    d.K ⟨0, d.len_pos⟩ = G.neighborSet (xOrd ⟨0, hn⟩).1 ∪ G.neighborSet (yOrd ⟨0, hm⟩).1 := by
  have hres : bipartiteSuffixSet xOrd yOrd (d.lXIdx ⟨0, d.len_pos⟩).1
      (d.lYIdx ⟨0, d.len_pos⟩).1 = Set.univ := by
    ext v; simp only [bipartiteSuffixSet, d.lXIdx_zero_val, d.lYIdx_zero_val, Nat.zero_le,
      true_and, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hS.exists_ord v
  have hK := d.K_eq_step ⟨0, d.len_pos⟩
  rw [hres, Set.inter_univ, d.lXIdx_zero hn, d.lYIdx_zero hm] at hK; exact hK

theorem mem_K_xOrd_iff (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (j : Fin n) :
    (xOrd j).1 ∈ d.K i ↔ d.lXIdx i ≤ j ∧ j ≤ d.rXIdx i := by
  rw [d.K_iff]; refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨j, h1, h2, rfl⟩⟩
  rintro (⟨j', h1, h2, heq⟩ | ⟨b, _, _, heq⟩)
  · exact (xOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
  · exact absurd heq (hS.xOrd_ne_yOrd j b)

theorem mem_K_yOrd_iff (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (b : Fin m) :
    (yOrd b).1 ∈ d.K i ↔ d.lYIdx i ≤ b ∧ b ≤ d.rYIdx i :=
  d.symm.mem_K_xOrd_iff hS.symm i b

theorem mem_J_xOrd_iff (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (j : Fin n) :
    (xOrd j).1 ∈ d.J i ↔ (d.rXIdx i).1 < j.1 ∧
      j.1 < (if hi : i.1 + 1 < d.len then (d.lXIdx ⟨i.1 + 1, hi⟩).1 else n) := by
  rw [d.J_iff]; refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨j, h1, h2, rfl⟩⟩
  rintro (⟨j', h1, h2, heq⟩ | ⟨b, _, _, heq⟩)
  · exact (xOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
  · exact absurd heq (hS.xOrd_ne_yOrd j b)

theorem mem_J_yOrd_iff (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (b : Fin m) :
    (yOrd b).1 ∈ d.J i ↔ (d.rYIdx i).1 < b.1 ∧
      b.1 < (if hi : i.1 + 1 < d.len then (d.lYIdx ⟨i.1 + 1, hi⟩).1 else m) :=
  d.symm.mem_J_xOrd_iff hS.symm i b

theorem lX_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.lX i ∈ d.K i ∧ d.lX i ∈ X :=
  ⟨(d.K_iff i _).mpr (Or.inl ⟨d.lXIdx i, le_rfl, d.lXIdx_le_rXIdx i, rfl⟩), (xOrd (d.lXIdx i)).2⟩

theorem rX_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.rX i ∈ d.K i ∧ d.rX i ∈ X :=
  ⟨(d.K_iff i _).mpr (Or.inl ⟨d.rXIdx i, d.lXIdx_le_rXIdx i, le_rfl, rfl⟩), (xOrd (d.rXIdx i)).2⟩

theorem lY_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.lY i ∈ d.K i ∧ d.lY i ∈ Y := d.symm.lX_mem_K i

theorem rY_mem_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len) :
    d.rY i ∈ d.K i ∧ d.rY i ∈ Y := d.symm.rX_mem_K i

/-- The maximum vertex of `X` either equals $r_X(K_k)$ or belongs to $J_k$. -/
theorem mem_last_rX_or_J (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hn : 0 < n) :
    (xOrd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1 = d.rX d.lastIdx ∨
      (xOrd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1 ∈ d.J d.lastIdx := by
  let j : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hrlt := (d.rXIdx d.lastIdx).2
  rcases eq_or_lt_of_le (show (d.rXIdx d.lastIdx).1 ≤ j.1 by dsimp [j]; omega) with heq | hlt
  · exact Or.inl (congrArg (fun idx ↦ (xOrd idx).1) (Fin.ext heq.symm))
  · right; rw [d.mem_J_xOrd_iff hS]
    have hnot : ¬ (d.lastIdx.1 + 1 < d.len) := by dsimp [lastIdx]; have := d.len_pos; omega
    split_ifs; exact ⟨hlt, j.2⟩

/-- Blocks `K i` and `J i` are disjoint. -/
theorem disjoint_K_J (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) :
    Disjoint (d.K i) (d.J i) := by
  rw [Set.disjoint_left]; intro v hvK hvJ
  rcases (d.K_iff i v).mp hvK with ⟨j, _, hj2, rfl⟩ | ⟨b, _, hb2, rfl⟩
  · exact not_lt_of_ge hj2 ((d.mem_J_xOrd_iff hS i j).mp hvJ).1
  · exact not_lt_of_ge hb2 ((d.mem_J_yOrd_iff hS i b).mp hvJ).1

private theorem not_mem_both_slices_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i i' : Fin d.len} (hlt : i < i')
    (j : Fin n) (h1 : (xOrd j).1 ∈ d.K i ∪ d.J i) (h2 : (xOrd j).1 ∈ d.K i' ∪ d.J i') : False := by
  have hi1 : i.1 + 1 < d.len := by have : i.1 < i'.1 := hlt; have := i'.2; omega
  have hleX : (d.lXIdx ⟨i.1 + 1, hi1⟩).1 ≤ (d.lXIdx i').1 :=
    Fin.le_iff_val_le_val.mp (d.lXIdx_strictMono.monotone
      (Fin.mk_le_mk.mpr (by have : i.1 < i'.1 := hlt; omega)))
  have hub : j.1 < (d.lXIdx ⟨i.1 + 1, hi1⟩).1 := by
    rcases h1 with hK | hJ
    · exact lt_of_le_of_lt ((d.mem_K_xOrd_iff hS i j).mp hK).2 (d.rXIdx_lt_succ i hi1)
    · have ⟨_, h2'⟩ := (d.mem_J_xOrd_iff hS i j).mp hJ; split_ifs at h2'; exact h2'
  have hlb : (d.lXIdx i').1 ≤ j.1 := by
    rcases h2 with hK | hJ
    · exact ((d.mem_K_xOrd_iff hS i' j).mp hK).1
    · exact le_trans (d.lXIdx_le_rXIdx i') ((d.mem_J_xOrd_iff hS i' j).mp hJ).1.le
  omega

/-- Distinct slices `K i ∪ J i` and `K i' ∪ J i'` are disjoint. -/
theorem pairwise_disjoint_block (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i i' : Fin d.len} (hne : i ≠ i') :
    Disjoint (d.K i ∪ d.J i) (d.K i' ∪ d.J i') := by
  wlog hlt : i < i' generalizing i i'
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  rw [Set.disjoint_left]; intro v hv1 hv2
  rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
  · exact d.not_mem_both_slices_X hS hlt j hv1 hv2
  · exact d.symm.not_mem_both_slices_X hS.symm hlt b hv1 hv2

private theorem exists_slice_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (j : Fin n) :
    ∃ i : Fin d.len, (xOrd j).1 ∈ d.K i ∪ d.J i := by
  classical
  let S : Finset (Fin d.len) := Finset.univ.filter (fun i ↦ (d.lXIdx i).1 ≤ j.1)
  have hSne : S.Nonempty := ⟨⟨0, d.len_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [d.lXIdx_zero_val]⟩⟩
  let i := S.max' hSne
  have hi_le : d.lXIdx i ≤ j :=
    Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp (S.max'_mem hSne)).2
  refine ⟨i, ?_⟩
  rcases le_or_gt j (d.rXIdx i) with hjr | hjr
  · exact Or.inl ((d.mem_K_xOrd_iff hS i j).mpr ⟨hi_le, hjr⟩)
  · refine Or.inr ((d.mem_J_xOrd_iff hS i j).mpr ⟨hjr, ?_⟩); split_ifs with hi1
    · exact lt_of_not_ge fun hge ↦ not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        (S.le_max' ⟨i.1 + 1, hi1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
    · exact j.2

/-- The slices `K i ∪ J i` cover the entire vertex set `V`. -/
theorem iUnion_K_union_J (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) :
    (⋃ i : Fin d.len, d.K i ∪ d.J i) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
  · exact d.exists_slice_X hS j
  · exact d.symm.exists_slice_X hS.symm b

/-- **Property (a), part 1**: each block `K i` induces a nonempty complete bipartite subgraph. -/
theorem prop_a_completeBipartite (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) :
    (d.K i ∩ X).Nonempty ∧ (d.K i ∩ Y).Nonempty ∧
      ∀ x ∈ d.K i ∩ X, ∀ y ∈ d.K i ∩ Y, G.Adj x y := by
  refine ⟨⟨d.lX i, (d.lX_mem_K i).1, (d.lX_mem_K i).2⟩,
    ⟨d.lY i, (d.lY_mem_K i).1, (d.lY_mem_K i).2⟩, fun x ⟨hxK, hxX⟩ y ⟨hyK, hyY⟩ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_xOrd_of_mem xOrd hxX
  obtain ⟨b, rfl⟩ := mem_xOrd_of_mem yOrd hyY
  have hj1 := ((d.mem_K_xOrd_iff hS i j).mp hxK).1
  have hb1 := ((d.mem_K_yOrd_iff hS i b).mp hyK).1
  rw [d.K_eq_step i] at hxK hyK
  have hnotXX : (xOrd j).1 ∉ G.neighborSet (d.lX i) := fun h ↦
    Set.disjoint_left.mp hS.bipartite.disjoint (xOrd j).2
      (hS.bipartite.mem_of_mem_adj (d.lX_mem_K i).2 h)
  have hnotYY : (yOrd b).1 ∉ G.neighborSet (d.lY i) := fun h ↦
    Set.disjoint_left.mp hS.bipartite.disjoint
      (hS.bipartite.mem_of_mem_adj' (d.lY_mem_K i).2 h.symm) (yOrd b).2
  exact (hS.cross hj1 hb1 (hyK.1.resolve_right hnotYY) (hxK.1.resolve_left hnotXX).symm).2

theorem adj_lX_lY (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) :
    G.Adj (d.lX i) (d.lY i) :=
  (d.prop_a_completeBipartite hS i).2.2 (d.lX i) (d.lX_mem_K i) (d.lY i) (d.lY_mem_K i)

private theorem mem_K_succ_of_adj_KX (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    {u v : V} (hu : u ∈ d.K i) (huX : u ∈ X) (hv : v ∈ d.residual ⟨i.1 + 1, hi⟩)
    (hadj : G.Adj u v) : v ∈ d.K ⟨i.1 + 1, hi⟩ := by
  let i' : Fin d.len := ⟨i.1 + 1, hi⟩
  obtain ⟨j, rfl⟩ := mem_xOrd_of_mem xOrd huX
  obtain ⟨b, rfl, hadj_jb⟩ := hS.adj_xOrd_imp hadj
  have hj_le : j ≤ d.lXIdx i' :=
    le_of_lt (lt_of_le_of_lt ((d.mem_K_xOrd_iff hS i j).mp hu).2 (d.rXIdx_lt_succ i hi))
  have hb_ge : d.lYIdx i' ≤ b := by
    rcases hv with ⟨j', _, heq⟩ | ⟨b', hb', heq⟩
    · exact absurd heq.symm (hS.xOrd_ne_yOrd j' b)
    · exact Fin.le_iff_val_le_val.mpr ((yOrd.injective (Subtype.ext heq)) ▸ hb')
  rw [d.K_eq_step i']
  exact ⟨Or.inl ((hS.cross hj_le hb_ge hadj_jb (d.adj_lX_lY hS i')).2), hv⟩

private theorem mem_K_succ_of_adj_K (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    {u v : V} (hu : u ∈ d.K i) (hv : v ∈ d.residual ⟨i.1 + 1, hi⟩) (hadj : G.Adj u v) :
    v ∈ d.K ⟨i.1 + 1, hi⟩ := by
  rcases hS.bipartite.mem_of_adj hadj with ⟨huX, _⟩ | ⟨huY, _⟩
  · exact d.mem_K_succ_of_adj_KX hS hi hu huX hv hadj
  · have hv' : v ∈ d.symm.residual ⟨i.1 + 1, hi⟩ := by
      unfold residual bipartiteSuffixSet at hv ⊢; exact hv.symm
    exact d.symm.mem_K_succ_of_adj_KX hS.symm hi hu huY hv' hadj

private theorem residual_succ_iff_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (j : Fin n) :
    (xOrd j).1 ∈ d.residual ⟨i.1 + 1, hi⟩ ↔
      (xOrd j).1 ∈ d.residual i \ (d.K i ∪ d.J i) := by
  have hres : ∀ t : Fin d.len, (xOrd j).1 ∈ d.residual t ↔ (d.lXIdx t).1 ≤ j.1 := fun t ↦ by
    simp only [residual, bipartiteSuffixSet, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ Or.inl ⟨j, h, rfl⟩⟩
    rintro (⟨j', hj', heq⟩ | ⟨b', _, heq⟩)
    · exact (xOrd.injective (Subtype.ext heq)) ▸ hj'
    · exact absurd heq (hS.xOrd_ne_yOrd j b')
  simp only [Set.mem_sdiff, Set.mem_union, hres, d.mem_K_xOrd_iff hS, d.mem_J_xOrd_iff hS,
    hi, ↓reduceDIte, Fin.le_iff_val_le_val]
  have := d.lXIdx_le_rXIdx i; have := d.rXIdx_lt_succ i hi; omega

private theorem residual_succ_eq_diff (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len) :
    d.residual ⟨i.1 + 1, hi⟩ = d.residual i \ (d.K i ∪ d.J i) := by
  ext v; rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
  · exact d.residual_succ_iff_X hS hi j
  · have h := d.symm.residual_succ_iff_X hS.symm hi b
    have hc1 : d.symm.residual ⟨i.1 + 1, hi⟩ = d.residual ⟨i.1 + 1, hi⟩ := Set.union_comm _ _
    have hc2 : d.symm.residual i = d.residual i := Set.union_comm _ _
    rw [hc1, hc2] at h; exact h

/-- **Property (a), part 2**: consecutive blocks `K i` and `K (i + 1)` are adjacent in `G`. -/
theorem prop_a_adj_succ (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (hi : i.1 + 1 < d.len) :
    ∃ u ∈ d.K i, ∃ v ∈ d.K ⟨i.1 + 1, hi⟩, G.Adj u v := by
  let i' : Fin d.len := ⟨i.1 + 1, hi⟩
  have hdiff := d.residual_succ_eq_diff hS hi
  have hx_i : d.lX i ∈ d.residual i := by
    have h := (d.lX_mem_K i).1; rw [d.K_eq_step i] at h; exact h.2
  have hx_i' : d.lX i' ∈ d.residual i' := by
    have h := (d.lX_mem_K i').1; rw [d.K_eq_step i'] at h; exact h.2
  obtain ⟨W⟩ := d.residual_connected i ⟨d.lX i', (hdiff ▸ hx_i').1⟩ ⟨d.lX i, hx_i⟩
  have hex : ∀ {a b : ↑(d.residual i)} (_ : (G.induce (d.residual i)).Walk a b),
      a.1 ∈ d.residual i' → b.1 ∉ d.residual i' →
      ∃ u ∈ d.K i, ∃ v ∈ d.K i', G.Adj u v := by
    intro a b Q ha hb
    induction Q with
    | nil => exact absurd ha hb
    | @cons p q _ hpq _ ih =>
      by_cases hq : q.1 ∈ d.residual i'
      · exact ih hq hb
      · have hqKJ : q.1 ∈ d.K i ∪ d.J i := by by_contra h; exact hq (hdiff.symm ▸ ⟨q.2, h⟩)
        rcases hqKJ with hqK | hqJ
        · exact ⟨q.1, hqK, p.1, d.mem_K_succ_of_adj_K hS hi hqK ha hpq.symm, hpq.symm⟩
        · rw [d.J_eq_step i] at hqJ
          exact absurd hpq.symm (hqJ.2 p.1 ⟨p.2, fun h ↦ (hdiff ▸ ha).2 (Or.inl h)⟩)
  exact hex W hx_i' (fun h ↦ (hdiff ▸ h).2 (Or.inl (d.lX_mem_K i).1))

private theorem residual_anti (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    {i ℓ : Fin d.len} (hle : i ≤ ℓ) : d.residual ℓ ⊆ d.residual i := by
  have hx := Fin.le_iff_val_le_val.mp (d.lXIdx_strictMono.monotone hle)
  have hy := Fin.le_iff_val_le_val.mp (d.lYIdx_strictMono.monotone hle)
  rintro v (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact Or.inl ⟨j, le_trans hx hj, rfl⟩
  · exact Or.inr ⟨b, le_trans hy hb, rfl⟩

/-- **Property (a), part 3**: `K i` has no edges to `K ℓ` for `ℓ > i + 1`. -/
theorem prop_a_not_adj_gt_succ (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i ℓ : Fin d.len} (hℓ : i.1 + 1 < ℓ.1) :
    ∀ u ∈ d.K i, ∀ v ∈ d.K ℓ, ¬ G.Adj u v := by
  intro u hu v hv hadj
  have hi1 : i.1 + 1 < d.len := lt_trans hℓ ℓ.2
  have hv_resℓ : v ∈ d.residual ℓ := by have h := hv; rw [d.K_eq_step ℓ] at h; exact h.2
  have hvK := d.mem_K_succ_of_adj_K hS hi1 hu
    (d.residual_anti (Fin.mk_le_mk.mpr hℓ.le) hv_resℓ) hadj
  exact Set.disjoint_left.mp (d.pairwise_disjoint_block hS (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hℓ)))
    (Or.inl hvK) (Or.inl hv)

/-- **Property (d), part 1**: in the full graph `G`, every neighbor of `J i` lies in `K i`. -/
theorem prop_d_neighborSet_J_subset (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) :
    ∀ v ∈ d.J i, G.neighborSet v ⊆ d.K i := by
  intro v hvJ w hvw
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (d.iUnion_K_union_J hS ▸ Set.mem_univ w)
  have hvJ_step := hvJ; rw [d.J_eq_step i] at hvJ_step
  rcases lt_trichotomy t i with hti | heq | hit
  · exfalso
    have htval : t.1 < i.1 := hti
    have ht1 : t.1 + 1 < d.len := by have := i.2; omega
    have hv_t' : v ∈ d.residual ⟨t.1 + 1, ht1⟩ :=
      d.residual_anti (Fin.mk_le_mk.mpr (by omega)) hvJ_step.1.1
    rcases ht with hwK | hwJ
    · have hv_Kt' := d.mem_K_succ_of_adj_K hS ht1 hwK hv_t' hvw.symm
      rcases eq_or_lt_of_le (show t.1 + 1 ≤ i.1 by omega) with heq1 | hlt'
      · exact Set.disjoint_left.mp (d.disjoint_K_J hS i)
          ((Fin.ext heq1 : ⟨t.1 + 1, ht1⟩ = i) ▸ hv_Kt') hvJ
      · exact Set.disjoint_left.mp
          (d.pairwise_disjoint_block hS (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hlt')))
          (Or.inl hv_Kt') (Or.inr hvJ)
    · rw [d.J_eq_step t] at hwJ; rw [d.residual_succ_eq_diff hS ht1] at hv_t'
      exact hwJ.2 v ⟨hv_t'.1, fun hk ↦ hv_t'.2 (Or.inl hk)⟩ hvw.symm
  · subst heq; rcases ht with hwK | hwJ
    · exact hwK
    · rw [d.J_eq_step t] at hwJ; exact absurd hvw (hvJ_step.2 w hwJ.1)
  · exfalso
    have hival : i.1 < t.1 := hit
    have hi1 : i.1 + 1 < d.len := by have := t.2; omega
    have hw_t : w ∈ d.residual t := by
      rcases ht with hwK | hwJ
      · rw [d.K_eq_step t] at hwK; exact hwK.2
      · rw [d.J_eq_step t] at hwJ; exact hwJ.1.1
    have hw_i1 := d.residual_anti (Fin.mk_le_mk.mpr (by omega)) (ℓ := t) (i := ⟨i.1 + 1, hi1⟩) hw_t
    rw [d.residual_succ_eq_diff hS hi1] at hw_i1
    exact hvJ_step.2 w ⟨hw_i1.1, fun hk ↦ hw_i1.2 (Or.inl hk)⟩ hvw

/-- Elementwise form of **Property (f)** for `Y`: every vertex in `J i ∩ Y` is adjacent to
`rX i`. -/
theorem adj_rX_of_mem_J_inter_Y (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) {v : V} (hv : v ∈ d.J i ∩ Y) :
    G.Adj (d.rX i) v := by
  have hne : v ≠ d.lX i := fun heq ↦
    Set.disjoint_left.mp (d.disjoint_K_J hS i) (heq ▸ (d.lX_mem_K i).1) hv.1
  obtain ⟨u, huv⟩ := exists_adj_of_ne hconn hne
  have huK : u ∈ d.K i := d.prop_d_neighborSet_J_subset hS i v hv.1 huv
  obtain ⟨c, rfl⟩ := mem_xOrd_of_mem yOrd hv.2
  obtain ⟨j, rfl, hadj_jc⟩ := hS.adj_yOrd_imp huv.symm
  have hj_le := ((d.mem_K_xOrd_iff hS i j).mp huK).2
  have hc_ge := le_trans (d.lYIdx_le_rYIdx i)
    (Fin.le_iff_val_le_val.mpr ((d.mem_J_yOrd_iff hS i c).mp hv.1).1.le)
  exact (hS.cross hj_le hc_ge hadj_jc
    ((d.prop_a_completeBipartite hS i).2.2 (d.rX i) (d.rX_mem_K i) (d.lY i) (d.lY_mem_K i))).2

/-- Elementwise form of **Property (f)** for `X`: every vertex in `J i ∩ X` is adjacent to
`rY i`. -/
theorem adj_rY_of_mem_J_inter_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) {v : V} (hv : v ∈ d.J i ∩ X) :
    G.Adj v (d.rY i) :=
  (d.symm.adj_rX_of_mem_J_inter_Y hS.symm hconn i hv).symm

/-- **Property (f)** for `J i ⊆ Y`. -/
theorem prop_f_Y (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) (hJY : d.J i ⊆ Y) :
    ∀ w ∈ d.J i, d.rX i ∈ G.neighborSet w :=
  fun _ hw ↦ (d.adj_rX_of_mem_J_inter_Y hS hconn i ⟨hw, hJY hw⟩).symm

/-- **Property (f)** for `J i ⊆ X`. -/
theorem prop_f_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) (hJX : d.J i ⊆ X) :
    ∀ w ∈ d.J i, d.rY i ∈ G.neighborSet w :=
  fun _ hw ↦ d.adj_rY_of_mem_J_inter_X hS hconn i ⟨hw, hJX hw⟩

/-- **Property (b)**: for every block `i`, either `J i ⊆ X` or `J i ⊆ Y`. -/
theorem prop_b_J_subset (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected) (i : Fin d.len) :
    d.J i ⊆ X ∨ d.J i ⊆ Y := by
  by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨u, huJ, huX⟩, ⟨v, hvJ, hvY⟩⟩ := hnot
  obtain ⟨c, rfl⟩ := mem_xOrd_of_mem yOrd ((hS.cover ▸ Set.mem_univ u).resolve_left huX)
  obtain ⟨k, rfl⟩ := mem_xOrd_of_mem xOrd ((hS.cover ▸ Set.mem_univ v).resolve_right hvY)
  have hk_gt := Fin.le_iff_val_le_val.mpr ((d.mem_J_xOrd_iff hS i k).mp hvJ).1.le
  have hc_gt := Fin.le_iff_val_le_val.mpr ((d.mem_J_yOrd_iff hS i c).mp huJ).1.le
  have hadj_vu := (hS.cross hk_gt hc_gt
    (d.adj_rX_of_mem_J_inter_Y hS hconn i ⟨huJ, (yOrd c).2⟩)
    (d.adj_rY_of_mem_J_inter_X hS hconn i ⟨hvJ, (xOrd k).2⟩)).2
  rw [d.J_eq_step i] at hvJ huJ
  exact hvJ.2 _ huJ.1 hadj_vu

/-- **Property (c)** for `X`: `J i` is contiguous in `xOrd`. -/
theorem prop_c_J_xConvex (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    {j₁ j₂ j₃ : Fin n} (h12 : j₁ ≤ j₂) (h23 : j₂ ≤ j₃)
    (hj₁ : (xOrd j₁).1 ∈ d.J i) (hj₃ : (xOrd j₃).1 ∈ d.J i) :
    (xOrd j₂).1 ∈ d.J i := by
  rw [d.mem_J_xOrd_iff hS] at hj₁ hj₃ ⊢
  exact ⟨lt_of_lt_of_le hj₁.1 h12, lt_of_le_of_lt h23 hj₃.2⟩

/-- **Property (c)** for `Y`: `J i` is contiguous in `yOrd`. -/
theorem prop_c_J_yConvex (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len)
    {b₁ b₂ b₃ : Fin m} (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ b₃)
    (hb₁ : (yOrd b₁).1 ∈ d.J i) (hb₃ : (yOrd b₃).1 ∈ d.J i) :
    (yOrd b₂).1 ∈ d.J i :=
  d.symm.prop_c_J_xConvex hS.symm i h12 h23 hb₁ hb₃

theorem prop_c_bounds_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) {j : Fin n}
    (hj : (xOrd j).1 ∈ d.J i) :
    d.rXIdx i < j ∧ ∀ hi : i.1 + 1 < d.len, j < d.lXIdx ⟨i.1 + 1, hi⟩ := by
  have ⟨h1, h2⟩ := (d.mem_J_xOrd_iff hS i j).mp hj
  exact ⟨h1, fun hi ↦ by split_ifs at h2; exact h2⟩

theorem prop_c_bounds_Y (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) {b : Fin m}
    (hb : (yOrd b).1 ∈ d.J i) :
    d.rYIdx i < b ∧ ∀ hi : i.1 + 1 < d.len, b < d.lYIdx ⟨i.1 + 1, hi⟩ :=
  d.symm.prop_c_bounds_X hS.symm i hb

/-- **Property (d), part 2** for `X`: neighborhood antitonicity on `J i ∩ X`. -/
theorem prop_d_neighborSet_anti_X (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂)
    (hj₁ : (xOrd j₁).1 ∈ d.J i) (hj₂ : (xOrd j₂).1 ∈ d.J i) :
    G.neighborSet (xOrd j₂).1 ⊆ G.neighborSet (xOrd j₁).1 := by
  intro y hy
  have hyK : y ∈ d.K i := d.prop_d_neighborSet_J_subset hS i _ hj₂ hy
  obtain ⟨b, rfl, hadj_j₂⟩ := hS.adj_xOrd_imp hy
  exact (hS.cross hle (((d.mem_K_yOrd_iff hS i b).mp hyK).2)
    (d.adj_rY_of_mem_J_inter_X hS hconn i ⟨hj₁, (xOrd j₁).2⟩) hadj_j₂).1

/-- **Property (d), part 2** for `Y`: neighborhood antitonicity on `J i ∩ Y`. -/
theorem prop_d_neighborSet_anti_Y (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (i : Fin d.len) {b₁ b₂ : Fin m} (hle : b₁ ≤ b₂)
    (hb₁ : (yOrd b₁).1 ∈ d.J i) (hb₂ : (yOrd b₂).1 ∈ d.J i) :
    G.neighborSet (yOrd b₂).1 ⊆ G.neighborSet (yOrd b₁).1 :=
  d.symm.prop_d_neighborSet_anti_X hS.symm hconn i hle hb₁ hb₂

/-- Existence of an $XY$-edge from `K i ∩ X` to `K (i + 1) ∩ Y`. -/
@[expose]
def HasXYEdge (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len)
    (hi : i.1 + 1 < d.len) : Prop :=
  ∃ x ∈ d.K i ∩ X, ∃ y ∈ d.K ⟨i.1 + 1, hi⟩ ∩ Y, G.Adj x y

/-- Existence of a $YX$-edge from `K i ∩ Y` to `K (i + 1) ∩ X`. -/
@[expose]
def HasYXEdge (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (i : Fin d.len)
    (hi : i.1 + 1 < d.len) : Prop :=
  ∃ y ∈ d.K i ∩ Y, ∃ x ∈ d.K ⟨i.1 + 1, hi⟩ ∩ X, G.Adj y x

/-- Consecutive blocks `K i` and `K (i + 1)` are linked by an $XY$-edge or a $YX$-edge. -/
theorem hasXYEdge_or_hasYXEdge (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (i : Fin d.len) (hi : i.1 + 1 < d.len) :
    d.HasXYEdge i hi ∨ d.HasYXEdge i hi := by
  obtain ⟨u, hu, v, hv, hadj⟩ := d.prop_a_adj_succ hS i hi
  exact (hS.bipartite.mem_of_adj hadj).elim
    (fun ⟨huX, hvY⟩ ↦ Or.inl ⟨u, ⟨hu, huX⟩, v, ⟨hv, hvY⟩, hadj⟩)
    (fun ⟨huY, hvX⟩ ↦ Or.inr ⟨u, ⟨hu, huY⟩, v, ⟨hv, hvX⟩, hadj⟩)

/-- **Property (e)** for $XY$-edges: $r_X(K_i)$ is adjacent to $\ell_Y(K_{i+1})$. -/
theorem prop_e_xy (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (hxy : d.HasXYEdge i hi) :
    G.Adj (d.rX i) (d.lY ⟨i.1 + 1, hi⟩) := by
  let i' : Fin d.len := ⟨i.1 + 1, hi⟩
  obtain ⟨x, ⟨hxK, hxX⟩, y, ⟨hyK, hyY⟩, hadj⟩ := hxy
  obtain ⟨j, rfl⟩ := mem_xOrd_of_mem xOrd hxX
  obtain ⟨b, rfl⟩ := mem_xOrd_of_mem yOrd hyY
  have hj_le_r := ((d.mem_K_xOrd_iff hS i j).mp hxK).2
  have hr_le_l := le_of_lt (d.rXIdx_lt_succ i hi)
  have hb_ge_l := ((d.mem_K_yOrd_iff hS i' b).mp hyK).1
  have hadj' := d.adj_lX_lY hS i'
  exact hS.xConvex hj_le_r hr_le_l
    ((hS.cross (le_trans hj_le_r hr_le_l) hb_ge_l hadj hadj').1) hadj'

/-- **Property (e)** for $YX$-edges: $r_Y(K_i)$ is adjacent to $\ell_X(K_{i+1})$. -/
theorem prop_e_yx (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (hyx : d.HasYXEdge i hi) :
    G.Adj (d.rY i) (d.lX ⟨i.1 + 1, hi⟩) :=
  d.symm.prop_e_xy hS.symm hi hyx

/-- If an $XY$-edge links `K i` to `K (i + 1)`, then `J i ⊆ Y`. -/
theorem J_subset_Y_of_hasXYEdge (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (hxy : d.HasXYEdge i hi) : d.J i ⊆ Y := by
  intro v hvJ; rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
  · exfalso
    let i' : Fin d.len := ⟨i.1 + 1, hi⟩
    have ⟨h1, h2⟩ := d.prop_c_bounds_X hS i hvJ
    have hadj_v := hS.xConvex h1.le (h2 hi).le (d.prop_e_xy hS hi hxy) (d.adj_lX_lY hS i')
    exact Set.disjoint_left.mp (d.pairwise_disjoint_block hS
      (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))))
      (Or.inl (d.prop_d_neighborSet_J_subset hS i _ hvJ hadj_v)) (Or.inl (d.lY_mem_K i').1)
  · exact (yOrd b).2

/-- If a $YX$-edge links `K i` to `K (i + 1)`, then `J i ⊆ X`. -/
theorem J_subset_X_of_hasYXEdge (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (hyx : d.HasYXEdge i hi) : d.J i ⊆ X :=
  d.symm.J_subset_Y_of_hasXYEdge hS.symm hi hyx

/-- **Property (g)**: if `K i` is linked to `K (i + 1)` by both an $XY$-edge and a $YX$-edge,
then `J i = ∅`. -/
theorem prop_g_J_empty (d : CompleteBipartiteDecomp G X Y xOrd yOrd)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) {i : Fin d.len} (hi : i.1 + 1 < d.len)
    (hxy : d.HasXYEdge i hi) (hyx : d.HasYXEdge i hi) : d.J i = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hvJ
  exact Set.disjoint_left.mp hS.bipartite.disjoint
    (d.J_subset_X_of_hasYXEdge hS hi hyx hvJ) (d.J_subset_Y_of_hasXYEdge hS hi hxy hvJ)

end CompleteBipartiteDecomp

private structure AuxSuffixCBD (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) (p q : ℕ) where
  len : ℕ
  len_pos : 0 < len
  lXIdx : Fin len → Fin n
  rXIdx : Fin len → Fin n
  lYIdx : Fin len → Fin m
  rYIdx : Fin len → Fin m
  K : Fin len → Set V
  J : Fin len → Set V
  lXIdx_zero_val : (lXIdx ⟨0, len_pos⟩).1 = p
  lYIdx_zero_val : (lYIdx ⟨0, len_pos⟩).1 = q
  lXIdx_le_rXIdx : ∀ i, lXIdx i ≤ rXIdx i
  lYIdx_le_rYIdx : ∀ i, lYIdx i ≤ rYIdx i
  rXIdx_lt_succ : ∀ i (hi : i.1 + 1 < len), (rXIdx i).1 < (lXIdx ⟨i.1 + 1, hi⟩).1
  rYIdx_lt_succ : ∀ i (hi : i.1 + 1 < len), (rYIdx i).1 < (lYIdx ⟨i.1 + 1, hi⟩).1
  K_iff : ∀ i v, v ∈ K i ↔ (∃ j, lXIdx i ≤ j ∧ j ≤ rXIdx i ∧ v = (xOrd j).1) ∨
    (∃ b, lYIdx i ≤ b ∧ b ≤ rYIdx i ∧ v = (yOrd b).1)
  J_iff : ∀ i v, v ∈ J i ↔
    (∃ j : Fin n, (rXIdx i).1 < j.1 ∧
      j.1 < (if hi : i.1 + 1 < len then (lXIdx ⟨i.1 + 1, hi⟩).1 else n) ∧ v = (xOrd j).1) ∨
    (∃ b : Fin m, (rYIdx i).1 < b.1 ∧
      b.1 < (if hi : i.1 + 1 < len then (lYIdx ⟨i.1 + 1, hi⟩).1 else m) ∧ v = (yOrd b).1)
  K_eq_step : ∀ i, K i = (G.neighborSet (xOrd (lXIdx i)).1 ∪ G.neighborSet (yOrd (lYIdx i)).1) ∩
    bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1
  J_eq_step : ∀ i, J i = {v ∈ bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1 \ K i |
    ∀ w ∈ bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1 \ K i, ¬ G.Adj v w}
  residual_connected : ∀ i,
    (G.induce (bipartiteSuffixSet xOrd yOrd (lXIdx i).1 (lYIdx i).1)).Connected

private theorem suffix_step_X {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {p q : ℕ} (hp : p < n) (hq : q < m)
    (hconnU : (G.induce (bipartiteSuffixSet xOrd yOrd p q)).Connected)
    (hadj_pq : G.Adj (xOrd ⟨p, hp⟩).1 (yOrd ⟨q, hq⟩).1) :
    let U := bipartiteSuffixSet xOrd yOrd p q
    let K0 := (G.neighborSet (xOrd ⟨p, hp⟩).1 ∪ G.neighborSet (yOrd ⟨q, hq⟩).1) ∩ U
    let J0 := {v ∈ U \ K0 | ∀ w ∈ U \ K0, ¬ G.Adj v w}
    ∃ (rX0 : Fin n) (p₁ : ℕ),
      (⟨p, hp⟩ : Fin n) ≤ rX0 ∧ rX0.1 < p₁ ∧ p₁ ≤ n ∧
      (∀ j : Fin n, (xOrd j).1 ∈ U ↔ p ≤ j.1) ∧
      (∀ j : Fin n, (xOrd j).1 ∈ K0 ↔ ⟨p, hp⟩ ≤ j ∧ j ≤ rX0) ∧
      (∀ j : Fin n, (xOrd j).1 ∈ J0 ↔ rX0.1 < j.1 ∧ j.1 < p₁) ∧
      (p₁ < n → ∃ b : Fin m, (yOrd b).1 ∈ U \ (K0 ∪ J0)) := by
  classical
  intro U K0 J0
  let pIdx : Fin n := ⟨p, hp⟩; let qIdx : Fin m := ⟨q, hq⟩
  have hU_X : ∀ j : Fin n, (xOrd j).1 ∈ U ↔ p ≤ j.1 := fun j ↦
    ⟨fun h ↦ h.elim (fun ⟨j', hj', heq⟩ ↦ (xOrd.injective (Subtype.ext heq)) ▸ hj')
      (fun ⟨b', _, heq⟩ ↦ absurd heq (hS.xOrd_ne_yOrd j b')), fun h ↦ Or.inl ⟨j, h, rfl⟩⟩
  have hU_Y : ∀ b : Fin m, (yOrd b).1 ∈ U ↔ q ≤ b.1 := fun b ↦
    ⟨fun h ↦ h.elim (fun ⟨j', _, heq⟩ ↦ absurd heq.symm (hS.xOrd_ne_yOrd j' b))
      (fun ⟨b', hb', heq⟩ ↦ (yOrd.injective (Subtype.ext heq)) ▸ hb'), fun h ↦ Or.inr ⟨b, h, rfl⟩⟩
  let SX0 : Finset (Fin n) := Finset.univ.filter (fun j ↦ pIdx ≤ j ∧ G.Adj (xOrd j).1 (yOrd qIdx).1)
  have hSX0 : SX0.Nonempty := ⟨pIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hadj_pq⟩⟩
  let rX0 : Fin n := SX0.max' hSX0
  have hp_le : pIdx ≤ rX0 := (Finset.mem_filter.mp (SX0.max'_mem hSX0)).2.1
  have hadj_rX0 : G.Adj (xOrd rX0).1 (yOrd qIdx).1 := (Finset.mem_filter.mp (SX0.max'_mem hSX0)).2.2
  let SY0 : Finset (Fin m) := Finset.univ.filter (fun b ↦ qIdx ≤ b ∧ G.Adj (xOrd pIdx).1 (yOrd b).1)
  have hSY0 : SY0.Nonempty := ⟨qIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hadj_pq⟩⟩
  let rY0 : Fin m := SY0.max' hSY0
  have hadj_rY0 : G.Adj (xOrd pIdx).1 (yOrd rY0).1 := (Finset.mem_filter.mp (SY0.max'_mem hSY0)).2.2
  have hK0_X : ∀ j : Fin n, (xOrd j).1 ∈ K0 ↔ pIdx ≤ j ∧ j ≤ rX0 := fun j ↦ by
    simp only [K0, Set.mem_inter_iff, Set.mem_union, mem_neighborSet, hU_X, Fin.le_iff_val_le_val]
    refine ⟨fun ⟨h, hge⟩ ↦ h.elim (fun h1 ↦ absurd (hS.bipartite.mem_of_mem_adj (xOrd pIdx).2 h1)
      (Set.disjoint_left.mp hS.bipartite.disjoint (xOrd j).2))
      (fun h2 ↦ ⟨hge, SX0.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, h2.symm⟩)⟩),
      fun ⟨hge, hle⟩ ↦ ⟨Or.inr (hS.xConvex hge hle hadj_pq hadj_rX0).symm, hge⟩⟩
  have hK0_Y_le : ∀ b : Fin m, (yOrd b).1 ∈ K0 → b ≤ rY0 := fun b hb ↦ by
    rcases hb.1 with h1 | h2
    · exact SY0.le_max' b (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr ((hU_Y b).mp hb.2), h1⟩)
    · exact absurd (yOrd b).2 (Set.disjoint_left.mp hS.bipartite.disjoint
        (hS.bipartite.mem_of_mem_adj' (yOrd qIdx).2 h2.symm))
  have hK0_Y_mpr : ∀ b : Fin m, qIdx ≤ b → b ≤ rY0 → (yOrd b).1 ∈ K0 := fun b hge hle ↦
    ⟨Or.inl (hS.yConvex hge hle hadj_pq hadj_rY0), (hU_Y b).mpr hge⟩
  have hJ0_rY : ∀ k : Fin n, (xOrd k).1 ∈ J0 → G.Adj (xOrd k).1 (yOrd rY0).1 := fun k hkJ ↦ by
    have hne : (⟨(xOrd k).1, hkJ.1.1⟩ : ↑U) ≠ ⟨(yOrd qIdx).1, (hU_Y qIdx).mpr le_rfl⟩ :=
      fun h ↦ hS.xOrd_ne_yOrd k qIdx (Subtype.ext_iff.mp h)
    obtain ⟨w, hkw⟩ := exists_adj_of_ne hconnU hne
    have hwK0 : w.1 ∈ K0 := by by_contra hnot; exact hkJ.2 w.1 ⟨w.2, hnot⟩ hkw
    obtain ⟨a, hwa, hadj_ka⟩ := hS.adj_xOrd_imp hkw
    exact (hS.cross (Fin.le_iff_val_le_val.mpr ((hU_X k).mp hkJ.1.1))
      (hK0_Y_le a (hwa ▸ hwK0)) hadj_rY0 hadj_ka).2
  let remX : Finset (Fin n) := Finset.univ.filter (fun j ↦ rX0 < j ∧ (xOrd j).1 ∉ J0)
  let p₁ : ℕ := if hX : remX.Nonempty then (remX.min' hX).1 else n
  have hJ0_X : ∀ j : Fin n, (xOrd j).1 ∈ J0 ↔ rX0.1 < j.1 ∧ j.1 < p₁ := fun j ↦ by
    constructor
    · intro hjJ
      have hgt : rX0 < j := lt_of_not_ge fun hle ↦
        hjJ.1.2 ((hK0_X j).mpr ⟨Fin.le_iff_val_le_val.mpr ((hU_X j).mp hjJ.1.1), hle⟩)
      refine ⟨hgt, ?_⟩; dsimp [p₁]; split_ifs with hX
      · by_contra hge
        obtain ⟨hgt', hnotJ'⟩ := (Finset.mem_filter.mp (remX.min'_mem hX)).2
        apply hnotJ'
        refine ⟨⟨(hU_X _).mpr (le_trans hp_le hgt'.le),
          fun h ↦ not_lt_of_ge ((hK0_X _).mp h).2 hgt'⟩, fun w hw hadj ↦ ?_⟩
        obtain ⟨c, rfl, hadj_mc⟩ := hS.adj_xOrd_imp hadj
        have hcgt : rY0 < c := lt_of_not_ge fun hle ↦
          hw.2 (hK0_Y_mpr c (Fin.le_iff_val_le_val.mpr ((hU_Y c).mp hw.1)) hle)
        exact hjJ.2 _ hw ((hS.cross (Fin.le_iff_val_le_val.mpr (le_of_not_gt hge))
          hcgt.le hadj_mc (hJ0_rY j hjJ)).2)
      · exact j.2
    · rintro ⟨hgt, hlt⟩; by_contra hnotJ
      have hjrem : j ∈ remX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hnotJ⟩
      have hX : remX.Nonempty := ⟨j, hjrem⟩
      have := Fin.le_iff_val_le_val.mp (remX.min'_le j hjrem)
      dsimp [p₁] at hlt; split_ifs at hlt; omega
  have hp₁_bounds : rX0.1 < p₁ ∧ p₁ ≤ n := by
    dsimp [p₁]; split_ifs with hX
    · exact ⟨(Finset.mem_filter.mp (remX.min'_mem hX)).2.1, (remX.min' hX).2.le⟩
    · exact ⟨rX0.2, le_rfl⟩
  refine ⟨rX0, p₁, hp_le, hp₁_bounds.1, hp₁_bounds.2, hU_X, hK0_X, hJ0_X, fun hp₁_lt ↦ ?_⟩
  have hX : remX.Nonempty := by
    by_contra hno; dsimp [p₁] at hp₁_lt; split_ifs at hp₁_lt; exact lt_irrefl n hp₁_lt
  let j := remX.min' hX
  obtain ⟨hgt, hnotJ⟩ := (Finset.mem_filter.mp (remX.min'_mem hX)).2
  have hjUK : (xOrd j).1 ∈ U \ K0 :=
    ⟨(hU_X j).mpr (le_trans hp_le hgt.le), fun h ↦ not_lt_of_ge ((hK0_X j).mp h).2 hgt⟩
  have hex : ∃ w ∈ U \ K0, G.Adj (xOrd j).1 w := by
    by_contra hno; push Not at hno; exact hnotJ ⟨hjUK, hno⟩
  obtain ⟨w, hwUK, hjw⟩ := hex
  obtain ⟨b, rfl, hadj_jb⟩ := hS.adj_xOrd_imp hjw
  exact ⟨b, hwUK.1, fun hKJ ↦ hKJ.elim hwUK.2 fun hbJ ↦ hbJ.2 _ hjUK hadj_jb.symm⟩

private theorem suffix_step {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {p q : ℕ} (hp : p < n) (hq : q < m)
    (hconnU : (G.induce (bipartiteSuffixSet xOrd yOrd p q)).Connected) :
    let U := bipartiteSuffixSet xOrd yOrd p q
    let K0 := (G.neighborSet (xOrd ⟨p, hp⟩).1 ∪ G.neighborSet (yOrd ⟨q, hq⟩).1) ∩ U
    let J0 := {v ∈ U \ K0 | ∀ w ∈ U \ K0, ¬ G.Adj v w}
    ∃ (rX0 : Fin n) (rY0 : Fin m) (p₁ q₁ : ℕ),
      (⟨p, hp⟩ : Fin n) ≤ rX0 ∧ (⟨q, hq⟩ : Fin m) ≤ rY0 ∧
      rX0.1 < p₁ ∧ p₁ ≤ n ∧ rY0.1 < q₁ ∧ q₁ ≤ m ∧ (p₁ < n ↔ q₁ < m) ∧
      (∀ v, v ∈ K0 ↔ (∃ j, ⟨p, hp⟩ ≤ j ∧ j ≤ rX0 ∧ v = (xOrd j).1) ∨
        (∃ b, ⟨q, hq⟩ ≤ b ∧ b ≤ rY0 ∧ v = (yOrd b).1)) ∧
      (∀ v, v ∈ J0 ↔ (∃ j : Fin n, rX0.1 < j.1 ∧ j.1 < p₁ ∧ v = (xOrd j).1) ∨
        (∃ b : Fin m, rY0.1 < b.1 ∧ b.1 < q₁ ∧ v = (yOrd b).1)) ∧
      (p₁ < n → (G.induce (bipartiteSuffixSet xOrd yOrd p₁ q₁)).Connected) := by
  intro U K0 J0
  let pIdx : Fin n := ⟨p, hp⟩; let qIdx : Fin m := ⟨q, hq⟩
  have hx0U : (xOrd pIdx).1 ∈ U := Or.inl ⟨pIdx, le_rfl, rfl⟩
  have hy0U : (yOrd qIdx).1 ∈ U := Or.inr ⟨qIdx, le_rfl, rfl⟩
  have hadj_pq : G.Adj (xOrd pIdx).1 (yOrd qIdx).1 := by
    have hne : (⟨(xOrd pIdx).1, hx0U⟩ : ↑U) ≠ ⟨(yOrd qIdx).1, hy0U⟩ :=
      fun h ↦ hS.xOrd_ne_yOrd pIdx qIdx (Subtype.ext_iff.mp h)
    obtain ⟨w₁, hw₁⟩ := exists_adj_of_ne hconnU hne
    obtain ⟨w₂, hw₂⟩ := exists_adj_of_ne hconnU hne.symm
    obtain ⟨c, hwc, hadj1⟩ := hS.adj_xOrd_imp hw₁
    obtain ⟨k, hwk, hadj2⟩ := hS.adj_yOrd_imp hw₂.symm
    have hc : qIdx ≤ c := by
      rcases (hwc ▸ w₁.2 : (yOrd c).1 ∈ U) with ⟨j', _, heq⟩ | ⟨b', hb', heq⟩
      · exact absurd heq.symm (hS.xOrd_ne_yOrd j' c)
      · exact Fin.le_iff_val_le_val.mpr ((yOrd.injective (Subtype.ext heq)) ▸ hb')
    have hk : pIdx ≤ k := by
      rcases (hwk ▸ w₂.2 : (xOrd k).1 ∈ U) with ⟨j', hj', heq⟩ | ⟨b', _, heq⟩
      · exact Fin.le_iff_val_le_val.mpr ((xOrd.injective (Subtype.ext heq)) ▸ hj')
      · exact absurd heq (hS.xOrd_ne_yOrd k b')
    exact (hS.cross hk hc hadj1 hadj2).1
  obtain ⟨rX0, p₁, hp_le, hrXlt, hp₁le, hU_X, hK0_X, hJ0_X, hp₁_wit⟩ :=
    suffix_step_X hS hp hq hconnU hadj_pq
  have hU_comm : bipartiteSuffixSet yOrd xOrd q p = U := Set.union_comm _ _
  have hconnU_symm : (G.induce (bipartiteSuffixSet yOrd xOrd q p)).Connected := hU_comm ▸ hconnU
  obtain ⟨rY0, q₁, hq_le, hrYlt, hq₁le, hU_Y', hK0_Y', hJ0_Y', hq₁_wit⟩ :=
    suffix_step_X hS.symm hq hp hconnU_symm hadj_pq.symm
  have hU_Y : ∀ b : Fin m, (yOrd b).1 ∈ U ↔ q ≤ b.1 := fun b ↦ hU_comm ▸ hU_Y' b
  have hK0_comm : (G.neighborSet (yOrd qIdx).1 ∪ G.neighborSet (xOrd pIdx).1) ∩
      bipartiteSuffixSet yOrd xOrd q p = K0 := by
    rw [hU_comm, Set.union_comm (G.neighborSet _) (G.neighborSet _)]
  have hK0_Y : ∀ b : Fin m, (yOrd b).1 ∈ K0 ↔ qIdx ≤ b ∧ b ≤ rY0 := fun b ↦ hK0_comm ▸ hK0_Y' b
  have hJ0_comm : {v ∈ bipartiteSuffixSet yOrd xOrd q p \
      ((G.neighborSet (yOrd qIdx).1 ∪ G.neighborSet (xOrd pIdx).1) ∩
        bipartiteSuffixSet yOrd xOrd q p) |
      ∀ w ∈ bipartiteSuffixSet yOrd xOrd q p \
        ((G.neighborSet (yOrd qIdx).1 ∪ G.neighborSet (xOrd pIdx).1) ∩
          bipartiteSuffixSet yOrd xOrd q p), ¬ G.Adj v w} = J0 := by
    rw [hK0_comm, hU_comm]
  have hJ0_Y : ∀ b : Fin m, (yOrd b).1 ∈ J0 ↔ rY0.1 < b.1 ∧ b.1 < q₁ := fun b ↦ hJ0_comm ▸ hJ0_Y' b
  have hpq_iff : p₁ < n ↔ q₁ < m := by
    constructor
    · intro hp₁_lt; obtain ⟨b, hbU, hbnot⟩ := hp₁_wit hp₁_lt
      by_contra hge; have hq₁_eq : q₁ = m := le_antisymm hq₁le (le_of_not_gt hge)
      rcases le_or_gt b rY0 with hle | hgt
      · exact hbnot (Or.inl ((hK0_Y b).mpr ⟨Fin.le_iff_val_le_val.mpr ((hU_Y b).mp hbU), hle⟩))
      · exact hbnot (Or.inr ((hJ0_Y b).mpr ⟨hgt, hq₁_eq ▸ b.2⟩))
    · intro hq₁_lt; obtain ⟨j, hjU, hjnot⟩ := hq₁_wit hq₁_lt
      rw [hU_comm] at hjU; rw [hJ0_comm, hK0_comm] at hjnot
      by_contra hge; have hp₁_eq : p₁ = n := le_antisymm hp₁le (le_of_not_gt hge)
      rcases le_or_gt j rX0 with hle | hgt
      · exact hjnot (Or.inl ((hK0_X j).mpr ⟨Fin.le_iff_val_le_val.mpr ((hU_X j).mp hjU), hle⟩))
      · exact hjnot (Or.inr ((hJ0_X j).mpr ⟨hgt, hp₁_eq ▸ j.2⟩))
  refine ⟨rX0, rY0, p₁, q₁, hp_le, hq_le, hrXlt, hp₁le, hrYlt, hq₁le, hpq_iff, ?_, ?_, ?_⟩
  · intro v; rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
    · rw [hK0_X]; refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨j, h1, h2, rfl⟩, ?_⟩
      rintro (⟨j', h1, h2, heq⟩ | ⟨b', _, _, heq⟩)
      · exact (xOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
      · exact absurd heq (hS.xOrd_ne_yOrd j b')
    · rw [hK0_Y]; refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨b, h1, h2, rfl⟩, ?_⟩
      rintro (⟨j', _, _, heq⟩ | ⟨b', h1, h2, heq⟩)
      · exact absurd heq.symm (hS.xOrd_ne_yOrd j' b)
      · exact (yOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
  · intro v; rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
    · rw [hJ0_X]; refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨j, h1, h2, rfl⟩, ?_⟩
      rintro (⟨j', h1, h2, heq⟩ | ⟨b', _, _, heq⟩)
      · exact (xOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
      · exact absurd heq (hS.xOrd_ne_yOrd j b')
    · rw [hJ0_Y]; refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨b, h1, h2, rfl⟩, ?_⟩
      rintro (⟨j', _, _, heq⟩ | ⟨b', h1, h2, heq⟩)
      · exact absurd heq.symm (hS.xOrd_ne_yOrd j' b)
      · exact (yOrd.injective (Subtype.ext heq)) ▸ ⟨h1, h2⟩
  · intro hp₁_lt
    have hq₁_lt : q₁ < m := hpq_iff.mp hp₁_lt
    let U₁ := bipartiteSuffixSet xOrd yOrd p₁ q₁
    have hU₁_X : ∀ j : Fin n, (xOrd j).1 ∈ U₁ ↔ p₁ ≤ j.1 := fun j ↦
      ⟨fun h ↦ h.elim (fun ⟨j', hj', heq⟩ ↦ (xOrd.injective (Subtype.ext heq)) ▸ hj')
        (fun ⟨b', _, heq⟩ ↦ absurd heq (hS.xOrd_ne_yOrd j b')), fun h ↦ Or.inl ⟨j, h, rfl⟩⟩
    have hU₁_Y : ∀ b : Fin m, (yOrd b).1 ∈ U₁ ↔ q₁ ≤ b.1 := fun b ↦
      ⟨fun h ↦ h.elim (fun ⟨j', _, heq⟩ ↦ absurd heq.symm (hS.xOrd_ne_yOrd j' b))
        (fun ⟨b', hb', heq⟩ ↦ (yOrd.injective (Subtype.ext heq)) ▸ hb'), fun h ↦ Or.inr ⟨b, h, rfl⟩⟩
    have hU₁_eq : U₁ = U \ (K0 ∪ J0) := by
      ext v; rcases hS.exists_ord v with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · have hp1 : p ≤ rX0.1 := hp_le
        have hlt1 : rX0.1 < p₁ := hrXlt
        rw [Set.mem_sdiff, Set.mem_union, hU₁_X, hU_X, hK0_X, hJ0_X]
        change p₁ ≤ j.1 ↔ p ≤ j.1 ∧ ¬ ((p ≤ j.1 ∧ j.1 ≤ rX0.1) ∨ (rX0.1 < j.1 ∧ j.1 < p₁))
        omega
      · have hq1 : q ≤ rY0.1 := hq_le
        have hlt2 : rY0.1 < q₁ := hrYlt
        rw [Set.mem_sdiff, Set.mem_union, hU₁_Y, hU_Y, hK0_Y, hJ0_Y]
        change q₁ ≤ b.1 ↔ q ≤ b.1 ∧ ¬ ((q ≤ b.1 ∧ b.1 ≤ rY0.1) ∨ (rY0.1 < b.1 ∧ b.1 < q₁))
        omega
    let p₁Idx : Fin n := ⟨p₁, hp₁_lt⟩; let q₁Idx : Fin m := ⟨q₁, hq₁_lt⟩
    have hx₁U₁ : (xOrd p₁Idx).1 ∈ U₁ := (hU₁_X p₁Idx).mpr le_rfl
    have hy₁U₁ : (yOrd q₁Idx).1 ∈ U₁ := (hU₁_Y q₁Idx).mpr le_rfl
    have hxUK : (xOrd p₁Idx).1 ∈ U \ K0 :=
      ⟨(hU₁_eq ▸ hx₁U₁).1, fun h ↦ (hU₁_eq ▸ hx₁U₁).2 (Or.inl h)⟩
    have hyUK : (yOrd q₁Idx).1 ∈ U \ K0 :=
      ⟨(hU₁_eq ▸ hy₁U₁).1, fun h ↦ (hU₁_eq ▸ hy₁U₁).2 (Or.inl h)⟩
    have hadj_p₁q₁ : G.Adj (xOrd p₁Idx).1 (yOrd q₁Idx).1 := by
      have hex1 : ∃ w ∈ U \ K0, G.Adj (xOrd p₁Idx).1 w := by
        by_contra hno; push Not at hno; exact (hU₁_eq ▸ hx₁U₁).2 (Or.inr ⟨hxUK, hno⟩)
      have hex2 : ∃ w ∈ U \ K0, G.Adj (yOrd q₁Idx).1 w := by
        by_contra hno; push Not at hno; exact (hU₁_eq ▸ hy₁U₁).2 (Or.inr ⟨hyUK, hno⟩)
      obtain ⟨w₁, hw₁UK, hw₁adj⟩ := hex1; obtain ⟨w₂, hw₂UK, hw₂adj⟩ := hex2
      have hw₁U₁ : w₁ ∈ U₁ := hU₁_eq.symm ▸
        ⟨hw₁UK.1, fun h ↦ h.elim hw₁UK.2 fun hJ ↦ hJ.2 _ hxUK hw₁adj.symm⟩
      have hw₂U₁ : w₂ ∈ U₁ := hU₁_eq.symm ▸
        ⟨hw₂UK.1, fun h ↦ h.elim hw₂UK.2 fun hJ ↦ hJ.2 _ hyUK hw₂adj.symm⟩
      obtain ⟨c, rfl, hadj1⟩ := hS.adj_xOrd_imp hw₁adj
      obtain ⟨k, rfl, hadj2⟩ := hS.adj_yOrd_imp hw₂adj.symm
      exact (hS.cross (Fin.le_iff_val_le_val.mpr ((hU₁_X k).mp hw₂U₁))
        (Fin.le_iff_val_le_val.mpr ((hU₁_Y c).mp hw₁U₁)) hadj1 hadj2).1
    have : Nonempty ↑U₁ := ⟨⟨(xOrd p₁Idx).1, hx₁U₁⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    suffices hfrom : ∀ c : ↑U₁, (G.induce U₁).Reachable ⟨(xOrd p₁Idx).1, hx₁U₁⟩ c from
      (hfrom a).symm.trans (hfrom b)
    rintro ⟨c, hcU₁⟩
    obtain ⟨W⟩ := hconnU ⟨c, (hU₁_eq ▸ hcU₁).1⟩ ⟨(xOrd pIdx).1, hx0U⟩
    have hstep : ∀ {a b : ↑U} (_ : (G.induce U).Walk a b) (ha : a.1 ∈ U₁), b.1 ∉ U₁ →
        (G.induce U₁).Reachable ⟨(xOrd p₁Idx).1, hx₁U₁⟩ ⟨a.1, ha⟩ := by
      intro a b Q ha hb
      induction Q with
      | nil => exact absurd ha hb
      | @cons u v _ huv _ ihQ =>
        by_cases hv : v.1 ∈ U₁
        · exact (ihQ hv hb).trans (Adj.reachable huv.symm)
        · have hvKJ : v.1 ∈ K0 ∪ J0 := by by_contra hnot; exact hv (hU₁_eq.symm ▸ ⟨v.2, hnot⟩)
          have hvK0 : v.1 ∈ K0 := hvKJ.elim id fun hJ ↦ absurd huv.symm
            (hJ.2 u.1 ⟨u.2, fun h ↦ (hU₁_eq ▸ ha).2 (Or.inl h)⟩)
          have huvG : G.Adj u.1 v.1 := huv
          rcases hS.bipartite.mem_of_adj huvG with ⟨huX, _⟩ | ⟨huY, _⟩
          · obtain ⟨k, hku⟩ := mem_xOrd_of_mem xOrd huX
            obtain ⟨b0, hvb, hadj_kb⟩ := hS.adj_xOrd_imp (hku ▸ huvG)
            have hk : p₁Idx ≤ k :=
              Fin.le_iff_val_le_val.mpr ((hU₁_X k).mp (hku ▸ ha))
            have hb0 : b0 ≤ q₁Idx :=
              Fin.le_iff_val_le_val.mpr (le_trans ((hK0_Y b0).mp (hvb ▸ hvK0)).2 hrYlt.le)
            have hadj_uq₁ : (G.induce U₁).Adj ⟨u.1, ha⟩ ⟨(yOrd q₁Idx).1, hy₁U₁⟩ := by
              change G.Adj u.1 (yOrd q₁Idx).1
              rw [hku]
              exact (hS.cross hk hb0 hadj_p₁q₁ hadj_kb).2
            have hadj_pq' : (G.induce U₁).Adj ⟨(xOrd p₁Idx).1, hx₁U₁⟩
                ⟨(yOrd q₁Idx).1, hy₁U₁⟩ := hadj_p₁q₁
            exact (Adj.reachable hadj_pq').trans (Adj.reachable hadj_uq₁.symm)
          · obtain ⟨c', hcu⟩ := mem_xOrd_of_mem yOrd huY
            obtain ⟨j0, hvj, hadj_jc⟩ := hS.adj_yOrd_imp (hcu ▸ huvG.symm)
            have hc' : q₁Idx ≤ c' :=
              Fin.le_iff_val_le_val.mpr ((hU₁_Y c').mp (hcu ▸ ha))
            have hj0 : j0 ≤ p₁Idx :=
              Fin.le_iff_val_le_val.mpr (le_trans ((hK0_X j0).mp (hvj ▸ hvK0)).2 hrXlt.le)
            have hadj_p₁u : (G.induce U₁).Adj ⟨(xOrd p₁Idx).1, hx₁U₁⟩ ⟨u.1, ha⟩ := by
              change G.Adj (xOrd p₁Idx).1 u.1
              rw [hcu]
              exact (hS.cross hj0 hc' hadj_jc hadj_p₁q₁).2
            exact Adj.reachable hadj_p₁u
    exact hstep W hcU₁ (fun h ↦ (hU₁_eq ▸ h).2 (Or.inl ((hK0_X pIdx).mpr ⟨le_rfl, hp_le⟩)))

/-- Construct the canonical Uehara–Valiente complete bipartite decomposition of any connected
graph `G` equipped with a strong bipartite ordering `(xOrd, yOrd)` (`0 < n`, `0 < m`). -/
noncomputable def completeBipartiteDecomp {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (hconn : G.Connected)
    (hn : 0 < n) (hm : 0 < m) : CompleteBipartiteDecomp G X Y xOrd yOrd := by
  classical
  have hrec : ∀ (rem p q : ℕ) (hp : p < n) (hq : q < m), n - p = rem →
      (G.induce (bipartiteSuffixSet xOrd yOrd p q)).Connected →
      Nonempty (AuxSuffixCBD G xOrd yOrd p q) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro p q hp hq hrem hconnU
      obtain ⟨rX0, rY0, p₁, q₁, hp_le, hq_le, hrXlt, hp₁le, hrYlt, hq₁le, hpq_iff,
        hK0_iff, hJ0_iff, hconnU₁⟩ := suffix_step hS hp hq hconnU
      let U := bipartiteSuffixSet xOrd yOrd p q
      let K0 := (G.neighborSet (xOrd ⟨p, hp⟩).1 ∪ G.neighborSet (yOrd ⟨q, hq⟩).1) ∩ U
      let J0 := {v ∈ U \ K0 | ∀ w ∈ U \ K0, ¬ G.Adj v w}
      by_cases hp₁_lt : p₁ < n
      · have hq₁_lt : q₁ < m := hpq_iff.mp hp₁_lt
        have hrem_lt : n - p₁ < rem := by have : p ≤ rX0.1 := hp_le; omega
        obtain ⟨d'⟩ := ih (n - p₁) hrem_lt p₁ q₁ hp₁_lt hq₁_lt rfl (hconnU₁ hp₁_lt)
        let lX' : Fin (d'.len + 1) → Fin n := Fin.cons (⟨p, hp⟩ : Fin n) d'.lXIdx
        let lY' : Fin (d'.len + 1) → Fin m := Fin.cons (⟨q, hq⟩ : Fin m) d'.lYIdx
        refine ⟨⟨d'.len + 1, Nat.succ_pos _, lX', Fin.cons rX0 d'.rXIdx,
          lY', Fin.cons rY0 d'.rYIdx, Fin.cons K0 d'.K, Fin.cons J0 d'.J,
          rfl, rfl, Fin.cases hp_le d'.lXIdx_le_rXIdx, Fin.cases hq_le d'.lYIdx_le_rYIdx,
          ?_, ?_, fun i v ↦ Fin.cases (hK0_iff v) (fun t ↦ d'.K_iff t v) i, ?_,
          Fin.cases rfl d'.K_eq_step, Fin.cases rfl d'.J_eq_step,
          Fin.cases hconnU d'.residual_connected⟩⟩
        · intro i hi; cases i using Fin.cases with
          | zero => change rX0.1 < (d'.lXIdx ⟨0, d'.len_pos⟩).1; rw [d'.lXIdx_zero_val]; exact hrXlt
          | succ t => exact d'.rXIdx_lt_succ t (Nat.lt_of_succ_lt_succ hi)
        · intro i hi; cases i using Fin.cases with
          | zero => change rY0.1 < (d'.lYIdx ⟨0, d'.len_pos⟩).1; rw [d'.lYIdx_zero_val]; exact hrYlt
          | succ t => exact d'.rYIdx_lt_succ t (Nat.lt_of_succ_lt_succ hi)
        · intro i v; cases i using Fin.cases with
          | zero =>
            have hcond : (0 : ℕ) + 1 < d'.len + 1 := Nat.succ_lt_succ d'.len_pos
            have hlX1 : (lX' ⟨1, hcond⟩).1 = p₁ := d'.lXIdx_zero_val
            have hlY1 : (lY' ⟨1, hcond⟩).1 = q₁ := d'.lYIdx_zero_val
            simp only [Fin.cons_zero, Fin.val_zero, hcond, ↓reduceDIte, hlX1, hlY1]
            exact hJ0_iff v
          | succ t =>
            have hJ' := d'.J_iff t v
            rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
            by_cases ht1 : t.1 + 1 < d'.len
            · have ht1' : t.succ.1 + 1 < d'.len + 1 := Nat.succ_lt_succ ht1
              have hx : (lX' ⟨t.succ.1 + 1, ht1'⟩).1 = (d'.lXIdx ⟨t.1 + 1, ht1⟩).1 := rfl
              have hy : (lY' ⟨t.succ.1 + 1, ht1'⟩).1 = (d'.lYIdx ⟨t.1 + 1, ht1⟩).1 := rfl
              simp only [ht1, ht1', hx, hy, ↓reduceDIte] at hJ' ⊢
              exact hJ'
            · have ht1' : ¬ (t.succ.1 + 1 < d'.len + 1) := fun h ↦ ht1 (Nat.lt_of_succ_lt_succ h)
              simp only [ht1, ↓reduceDIte] at hJ'
              simp only [ht1', ↓reduceDIte]
              exact hJ'
      · have hp₁_eq : p₁ = n := le_antisymm hp₁le (le_of_not_gt hp₁_lt)
        have hq₁_eq : q₁ = m := le_antisymm hq₁le (le_of_not_gt (hpq_iff.not.mp hp₁_lt))
        refine ⟨⟨1, Nat.one_pos, fun _ ↦ ⟨p, hp⟩, fun _ ↦ rX0, fun _ ↦ ⟨q, hq⟩, fun _ ↦ rY0,
          fun _ ↦ K0, fun _ ↦ J0, rfl, rfl, fun _ ↦ hp_le, fun _ ↦ hq_le,
          fun _ hi ↦ absurd hi (by omega), fun _ hi ↦ absurd hi (by omega),
          fun _ v ↦ hK0_iff v, fun i v ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ hconnU⟩⟩
        have hnot : ¬ (i.1 + 1 < 1) := by omega
        simp only [hnot, ↓reduceDIte]
        exact (hJ0_iff v).trans (by rw [hp₁_eq, hq₁_eq])
  have huniv : bipartiteSuffixSet xOrd yOrd 0 0 = Set.univ := by
    ext v; simp only [bipartiteSuffixSet, Nat.zero_le, true_and, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hS.exists_ord v
  have hconn0 : (G.induce (bipartiteSuffixSet xOrd yOrd 0 0)).Connected := by
    have : Nonempty ↑(bipartiteSuffixSet xOrd yOrd 0 0) :=
      ⟨⟨(xOrd ⟨0, hn⟩).1, huniv.symm ▸ Set.mem_univ _⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    suffices hfrom : ∀ v hv,
        (G.induce (bipartiteSuffixSet xOrd yOrd 0 0)).Reachable
          ⟨(xOrd ⟨0, hn⟩).1, huniv.symm ▸ Set.mem_univ _⟩ ⟨v, hv⟩ from
      (hfrom a ha).symm.trans (hfrom b hb)
    intro v hv
    obtain ⟨W⟩ := hconn (xOrd ⟨0, hn⟩).1 v
    have hwalk : ∀ {a b : V} (_ : G.Walk a b) (ha : a ∈ bipartiteSuffixSet xOrd yOrd 0 0)
        (hb : b ∈ bipartiteSuffixSet xOrd yOrd 0 0),
        (G.induce (bipartiteSuffixSet xOrd yOrd 0 0)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b Q ha hb
      induction Q with
      | nil => exact Reachable.rfl
      | @cons x y _ hxy _ ihQ =>
        have hxy' : (G.induce (bipartiteSuffixSet xOrd yOrd 0 0)).Adj
            ⟨x, ha⟩ ⟨y, huniv.symm ▸ Set.mem_univ y⟩ := hxy
        exact (Adj.reachable hxy').trans (ihQ (huniv.symm ▸ Set.mem_univ y) hb)
    exact hwalk W _ hv
  let a := (hrec n 0 0 hn hm (Nat.sub_zero n) hconn0).some
  exact ⟨a.len, a.len_pos, a.lXIdx, a.rXIdx, a.lYIdx, a.rYIdx, a.K, a.J,
    a.lXIdx_zero_val, a.lYIdx_zero_val, a.lXIdx_le_rXIdx, a.lYIdx_le_rYIdx,
    a.rXIdx_lt_succ, a.rYIdx_lt_succ, a.K_iff, a.J_iff, a.K_eq_step, a.J_eq_step,
    a.residual_connected⟩

end CompleteBipartiteDecomp


end Papers.arxiv_2202_02599
