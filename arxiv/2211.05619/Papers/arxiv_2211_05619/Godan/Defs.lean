module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Alternating Group Networks and Godan Graphs

This module formalizes the definitions and basic structural properties of the $n$-dimensional
alternating group network $AN_n$ and the $n$-dimensional godan graph $EA_n$ from Section 4 of
`arXiv:2211.05619`
`the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex` (`arXiv:2211.05619`):

- `\label{lemANn}` (part (1)): regularity, vertex count, and edge count of $AN_n$ for $n \ge 3$;
- `\label{defEAn}`: generator set $\Omega^*$ and godan graph $EA_n = \mathrm{Cay}(S_n, \Omega^*)$;
- `\label{lemEAn}` (parts (1)–(3)): regularity (`godanGraph_isRegularOfDegree`), vertex and edge
  counts (`card_verts_godanGraph`, `card_edgeFinset_godanGraph`), induced subgraphs on $A_n$ and
  $S_n \setminus A_n$ isomorphic to $AN_n$ (`godanInduceAlternatingIso`, `godanInduceOddIso`), and
  the cross-edge perfect matching (`godanCrossGraph_toSubgraph_isPerfectMatching`);
- cluster decomposition of $AN_{n+1}$ into $n + 1$ copies of $AN_n$ with $(n - 1)! / 2$ cross edges
  between each pair of distinct clusters.

All declarations live in `Papers.«arxiv-2211.05619»` and are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_05619

open Equiv SimpleGraph Finset
open scoped Pointwise

/-! ## Generators for `AN_n` and `EA_n` -/

/-- The transposition `(0 1)` on `Fin n` for `3 ≤ n`. -/
def genTrans01 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Definition of `genTrans01`. -/
theorem genTrans01_def {n : ℕ} (hn : 3 ≤ n) :
    genTrans01 hn = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by unfold genTrans01; rfl

@[simp] theorem genTrans01_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    genTrans01 hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := by simp [genTrans01]

@[simp] theorem genTrans01_apply_one {n : ℕ} (hn : 3 ≤ n) :
    genTrans01 hn ⟨1, by omega⟩ = ⟨0, by omega⟩ := by simp [genTrans01]

/-- `genTrans01` fixes all indices `k` with `2 ≤ k.val`. -/
theorem genTrans01_apply_of_two_le {n : ℕ} (hn : 3 ≤ n) {k : Fin n} (hk : 2 ≤ k.val) :
    genTrans01 hn k = k :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))

@[simp] theorem genTrans01_mul_self {n : ℕ} (hn : 3 ≤ n) :
    genTrans01 hn * genTrans01 hn = 1 := by rw [genTrans01, Equiv.swap_mul_self]

@[simp] theorem genTrans01_inv {n : ℕ} (hn : 3 ≤ n) : (genTrans01 hn)⁻¹ = genTrans01 hn := by
  rw [inv_eq_iff_mul_eq_one, genTrans01_mul_self]

/-- `genTrans01` is not the identity permutation. -/
theorem genTrans01_ne_one {n : ℕ} (hn : 3 ≤ n) : genTrans01 hn ≠ 1 := by
  intro h; have h0 := DFunLike.congr_fun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0

@[simp] theorem sign_genTrans01 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm.sign (genTrans01 hn) = -1 := by
  rw [genTrans01, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]

/-- `genTrans01` is an odd permutation, hence not in `alternatingGroup (Fin n)`. -/
theorem genTrans01_notMem_alternatingGroup {n : ℕ} (hn : 3 ≤ n) :
    genTrans01 hn ∉ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_genTrans01]; decide

/-- The 3-cycle `(0 1 2)` on `Fin n` sending `0 ↦ 1 ↦ 2 ↦ 0` for `3 ≤ n`. -/
def genCycle012 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Definition of `genCycle012`. -/
theorem genCycle012_def {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn =
      Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  unfold genCycle012; rfl

/-- The 3-cycle `(0 2 1)` on `Fin n` sending `0 ↦ 2 ↦ 1 ↦ 0` for `3 ≤ n`. -/
def genCycle021 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩

/-- Definition of `genCycle021`. -/
theorem genCycle021_def {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn =
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  unfold genCycle021; rfl

@[simp] theorem genCycle012_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [genCycle012, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;>
    simp [Fin.ext_iff]

@[simp] theorem genCycle012_apply_one {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [genCycle012, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

@[simp] theorem genCycle012_apply_two {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
  have h1 : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rw [genCycle012, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right]

/-- `genCycle012` fixes all indices `k` with `3 ≤ k.val`. -/
theorem genCycle012_apply_of_three_le {n : ℕ} (hn : 3 ≤ n) {k : Fin n} (hk : 3 ≤ k.val) :
    genCycle012 hn k = k := by
  have hk0 : k ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hk1 : k ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hk2 : k ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  rw [genCycle012, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
    Equiv.swap_apply_of_ne_of_ne hk0 hk2]

@[simp] theorem genCycle021_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
  rw [genCycle021, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;>
    simp [Fin.ext_iff]

@[simp] theorem genCycle021_apply_one {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  have h1 : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rw [genCycle021, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right]

@[simp] theorem genCycle021_apply_two {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
  rw [genCycle021, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

/-- `genCycle021` fixes all indices `k` with `3 ≤ k.val`. -/
theorem genCycle021_apply_of_three_le {n : ℕ} (hn : 3 ≤ n) {k : Fin n} (hk : 3 ≤ k.val) :
    genCycle021 hn k = k := by
  have hk0 : k ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hk1 : k ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hk2 : k ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  rw [genCycle021, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk2,
    Equiv.swap_apply_of_ne_of_ne hk0 hk1]

/-- `genCycle012` and `genCycle021` are inverses (`012 * 021 = 1`). -/
theorem genCycle012_mul_genCycle021 {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn * genCycle021 hn = 1 := by
  rw [genCycle012, genCycle021, mul_assoc]
  conv_lhs => rhs; rw [← mul_assoc]
  rw [Equiv.swap_mul_self, one_mul, Equiv.swap_mul_self]

/-- `genCycle021` and `genCycle012` are inverses (`021 * 012 = 1`). -/
theorem genCycle021_mul_genCycle012 {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn * genCycle012 hn = 1 := by
  rw [genCycle021, genCycle012, mul_assoc]
  conv_lhs => rhs; rw [← mul_assoc]
  rw [Equiv.swap_mul_self, one_mul, Equiv.swap_mul_self]

@[simp] theorem genCycle012_inv {n : ℕ} (hn : 3 ≤ n) : (genCycle012 hn)⁻¹ = genCycle021 hn := by
  rw [inv_eq_iff_mul_eq_one, genCycle012_mul_genCycle021]

@[simp] theorem genCycle021_inv {n : ℕ} (hn : 3 ≤ n) : (genCycle021 hn)⁻¹ = genCycle012 hn := by
  rw [inv_eq_iff_mul_eq_one, genCycle021_mul_genCycle012]

@[simp] theorem sign_genCycle012 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm.sign (genCycle012 hn) = 1 := by
  rw [genCycle012, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
    Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
  decide

@[simp] theorem sign_genCycle021 {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm.sign (genCycle021 hn) = 1 := by
  rw [genCycle021, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
    Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
  decide

/-- `genCycle012` is an even permutation. -/
theorem genCycle012_mem_alternatingGroup {n : ℕ} (hn : 3 ≤ n) :
    genCycle012 hn ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_genCycle012]

/-- `genCycle021` is an even permutation. -/
theorem genCycle021_mem_alternatingGroup {n : ℕ} (hn : 3 ≤ n) :
    genCycle021 hn ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_genCycle021]

/-- `genCycle012` and `genCycle021` are distinct. -/
theorem genCycle012_ne_genCycle021 {n : ℕ} (hn : 3 ≤ n) : genCycle012 hn ≠ genCycle021 hn := by
  intro h; have h0 := DFunLike.congr_fun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0

/-- `genCycle012` is not the identity permutation. -/
theorem genCycle012_ne_one {n : ℕ} (hn : 3 ≤ n) : genCycle012 hn ≠ 1 := by
  intro h; have h0 := DFunLike.congr_fun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0

/-- `genCycle021` is not the identity permutation. -/
theorem genCycle021_ne_one {n : ℕ} (hn : 3 ≤ n) : genCycle021 hn ≠ 1 := by
  intro h; have h0 := DFunLike.congr_fun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0

/-- The double transposition `(0 1)(2 i)` on `Fin n` for `3 ≤ n` and `3 ≤ i.val`. -/
def genDoubleSwap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (_hi : 3 ≤ i.val) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ i

/-- Definition of `genDoubleSwap`. -/
theorem genDoubleSwap_def {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi =
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ i := by
  unfold genDoubleSwap; rfl

@[simp] theorem genDoubleSwap_apply_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  have h1 : (Equiv.swap ⟨2, by omega⟩ i) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))
  rw [genDoubleSwap, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_left]

@[simp] theorem genDoubleSwap_apply_one {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  have h1 : (Equiv.swap ⟨2, by omega⟩ i) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))
  rw [genDoubleSwap, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right]

@[simp] theorem genDoubleSwap_apply_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ⟨2, by omega⟩ = i := by
  rw [genDoubleSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;>
    exact Fin.ne_of_val_ne (by dsimp; omega)

@[simp] theorem genDoubleSwap_apply_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi i = ⟨2, by omega⟩ := by
  rw [genDoubleSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne] <;>
    exact Fin.ne_of_val_ne (by dsimp; omega)

/-- `genDoubleSwap` fixes indices distinct from `0`, `1`, `2`, and `i`. -/
theorem genDoubleSwap_apply_of_ne {n : ℕ} (hn : 3 ≤ n) {i k : Fin n} (hi : 3 ≤ i.val)
    (hk0 : k.val ≠ 0) (hk1 : k.val ≠ 1) (hk2 : k.val ≠ 2) (hki : k ≠ i) :
    genDoubleSwap hn i hi k = k := by
  rw [genDoubleSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by dsimp; omega)) hki, Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]

@[simp] theorem genDoubleSwap_mul_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi * genDoubleSwap hn i hi = 1 := by
  ext k
  simp only [genDoubleSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
    Equiv.Perm.one_apply]
  split_ifs <;> simp_all <;> omega

@[simp] theorem genDoubleSwap_inv {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    (genDoubleSwap hn i hi)⁻¹ = genDoubleSwap hn i hi := by
  rw [inv_eq_iff_mul_eq_one, genDoubleSwap_mul_self]

@[simp] theorem sign_genDoubleSwap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    Equiv.Perm.sign (genDoubleSwap hn i hi) = 1 := by
  rw [genDoubleSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
    Equiv.Perm.sign_swap (by simp [Fin.ext_iff]; omega)]
  decide

/-- `genDoubleSwap` is an even permutation. -/
theorem genDoubleSwap_mem_alternatingGroup {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_genDoubleSwap]

/-- `genDoubleSwap` is not the identity permutation. -/
theorem genDoubleSwap_ne_one {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ≠ 1 := by
  intro h; have h0 := DFunLike.congr_fun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0

/-- `genDoubleSwap` is injective in `i`. -/
theorem genDoubleSwap_inj {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hi : 3 ≤ i.val)
    (hj : 3 ≤ j.val) (h : genDoubleSwap hn i hi = genDoubleSwap hn j hj) : i = j := by
  have h2 := DFunLike.congr_fun h ⟨2, by omega⟩
  simpa only [genDoubleSwap_apply_two] using h2

/-- `genDoubleSwap` is distinct from `genCycle012`. -/
theorem genDoubleSwap_ne_genCycle012 {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ≠ genCycle012 hn := by
  intro h; have h2 := DFunLike.congr_fun h ⟨2, by omega⟩
  simp only [genDoubleSwap_apply_two, genCycle012_apply_two, Fin.ext_iff] at h2
  omega

/-- `genDoubleSwap` is distinct from `genCycle021`. -/
theorem genDoubleSwap_ne_genCycle021 {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    genDoubleSwap hn i hi ≠ genCycle021 hn := by
  intro h; have h2 := DFunLike.congr_fun h ⟨2, by omega⟩
  simp only [genDoubleSwap_apply_two, genCycle021_apply_two, Fin.ext_iff] at h2
  omega

/-- `genCycle012` viewed as an element of `alternatingGroup (Fin n)`. -/
def anGenCycle012 {n : ℕ} (hn : 3 ≤ n) : alternatingGroup (Fin n) :=
  ⟨genCycle012 hn, genCycle012_mem_alternatingGroup hn⟩

/-- `genCycle021` viewed as an element of `alternatingGroup (Fin n)`. -/
def anGenCycle021 {n : ℕ} (hn : 3 ≤ n) : alternatingGroup (Fin n) :=
  ⟨genCycle021 hn, genCycle021_mem_alternatingGroup hn⟩

/-- `genDoubleSwap` viewed as an element of `alternatingGroup (Fin n)`. -/
def anGenDoubleSwap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    alternatingGroup (Fin n) :=
  ⟨genDoubleSwap hn i hi, genDoubleSwap_mem_alternatingGroup hn i hi⟩

@[simp] theorem coe_anGenCycle012 {n : ℕ} (hn : 3 ≤ n) :
    ((anGenCycle012 hn : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = genCycle012 hn := by
  unfold anGenCycle012; rfl

@[simp] theorem coe_anGenCycle021 {n : ℕ} (hn : 3 ≤ n) :
    ((anGenCycle021 hn : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = genCycle021 hn := by
  unfold anGenCycle021; rfl

@[simp] theorem coe_anGenDoubleSwap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    ((anGenDoubleSwap hn i hi : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
      genDoubleSwap hn i hi := by unfold anGenDoubleSwap; rfl

@[simp] theorem anGenCycle012_inv {n : ℕ} (hn : 3 ≤ n) :
    (anGenCycle012 hn)⁻¹ = anGenCycle021 hn := Subtype.ext (genCycle012_inv hn)

@[simp] theorem anGenCycle021_inv {n : ℕ} (hn : 3 ≤ n) :
    (anGenCycle021 hn)⁻¹ = anGenCycle012 hn := Subtype.ext (genCycle021_inv hn)

@[simp] theorem anGenDoubleSwap_inv {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    (anGenDoubleSwap hn i hi)⁻¹ = anGenDoubleSwap hn i hi :=
  Subtype.ext (genDoubleSwap_inv hn i hi)

/-! ## Generator Sets and Cayley Graphs `AN_n` and `EA_n` -/

/-- The `Finset` of double-swap generators `(0 1)(2 i)` for `3 ≤ i.val` in `A_n`. -/
def anGenDoubleSwapFinset (n : ℕ) (hn : 3 ≤ n) : Finset (alternatingGroup (Fin n)) :=
  (Finset.univ : Finset {i : Fin n // 3 ≤ i.val}).map
    ⟨fun i => anGenDoubleSwap hn i.1 i.2, fun a b hab => by
      have hab' : genDoubleSwap hn a.1 a.2 = genDoubleSwap hn b.1 b.2 := congrArg Subtype.val hab
      exact Subtype.ext (genDoubleSwap_inj hn a.2 b.2 hab')⟩

@[simp] theorem mem_anGenDoubleSwapFinset_iff {n : ℕ} (hn : 3 ≤ n)
    (s : alternatingGroup (Fin n)) :
    s ∈ anGenDoubleSwapFinset n hn ↔
      ∃ (i : Fin n) (hi : 3 ≤ i.val), s = anGenDoubleSwap hn i hi := by
  simp only [anGenDoubleSwapFinset, Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

/-- Cardinality of `anGenDoubleSwapFinset` is `n - 3`. -/
theorem card_anGenDoubleSwapFinset (n : ℕ) (hn : 3 ≤ n) :
    #(anGenDoubleSwapFinset n hn) = n - 3 := by
  have hfilter :
      (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => 3 ≤ i.val) =
        Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hcard3 : #({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
  rw [anGenDoubleSwapFinset, Finset.card_map, Finset.card_univ, Fintype.card_subtype, hfilter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard3]

/-- The finite generating set `Ω` of the alternating group network `AN_n` (`3 ≤ n`). -/
def anGenFinset (n : ℕ) (hn : 3 ≤ n) : Finset (alternatingGroup (Fin n)) :=
  {anGenCycle012 hn, anGenCycle021 hn} ∪ anGenDoubleSwapFinset n hn

@[simp] theorem mem_anGenFinset_iff {n : ℕ} (hn : 3 ≤ n) (s : alternatingGroup (Fin n)) :
    s ∈ anGenFinset n hn ↔
      s = anGenCycle012 hn ∨ s = anGenCycle021 hn ∨
        ∃ (i : Fin n) (hi : 3 ≤ i.val), s = anGenDoubleSwap hn i hi := by
  simp only [anGenFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_anGenDoubleSwapFinset_iff, or_assoc]

@[simp] theorem card_anGenFinset (n : ℕ) (hn : 3 ≤ n) : #(anGenFinset n hn) = n - 1 := by
  have hdisj : Disjoint {anGenCycle012 hn, anGenCycle021 hn} (anGenDoubleSwapFinset n hn) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨i, hi, rfl⟩ := (mem_anGenDoubleSwapFinset_iff hn s).mp hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
    rcases hs1 with h | h
    · exact genDoubleSwap_ne_genCycle012 hn i hi (congrArg Subtype.val h)
    · exact genDoubleSwap_ne_genCycle021 hn i hi (congrArg Subtype.val h)
  have hpair : #{anGenCycle012 hn, anGenCycle021 hn} = 2 :=
    Finset.card_pair (fun h => genCycle012_ne_genCycle021 hn (congrArg Subtype.val h))
  rw [anGenFinset, Finset.card_union_of_disjoint hdisj, hpair, card_anGenDoubleSwapFinset n hn]
  omega

/-- The generating set `Ω` of the alternating group network `AN_n` (empty for `n < 3`). -/
def anGenSet (n : ℕ) : Set (alternatingGroup (Fin n)) :=
  if hn : 3 ≤ n then (anGenFinset n hn : Set (alternatingGroup (Fin n))) else ∅

/-- Definition of `anGenSet`. -/
theorem anGenSet_def (n : ℕ) :
    anGenSet n =
      if hn : 3 ≤ n then (anGenFinset n hn : Set (alternatingGroup (Fin n))) else ∅ := by
  unfold anGenSet; rfl

@[simp] theorem mem_anGenSet_iff_of_le {n : ℕ} (hn : 3 ≤ n) (s : alternatingGroup (Fin n)) :
    s ∈ anGenSet n ↔ s ∈ anGenFinset n hn := by simp [anGenSet, hn]

@[simp] theorem anGenSet_eq_empty_of_lt {n : ℕ} (hn : n < 3) : anGenSet n = ∅ := by
  unfold anGenSet
  split_ifs
  · omega
  · rfl

instance instDecidablePredMemAnGenSet (n : ℕ) : DecidablePred (· ∈ anGenSet n) := fun s =>
  if hn : 3 ≤ n then decidable_of_iff (s ∈ anGenFinset n hn) (mem_anGenSet_iff_of_le hn s).symm
  else decidable_of_iff False (by rw [anGenSet_eq_empty_of_lt (by omega)]; simp)

/-- `anGenSet n` is symmetric under inversion. -/
theorem inv_mem_anGenSet_iff {n : ℕ} (s : alternatingGroup (Fin n)) :
    s⁻¹ ∈ anGenSet n ↔ s ∈ anGenSet n := by
  by_cases hn : 3 ≤ n
  · simp only [mem_anGenSet_iff_of_le hn, mem_anGenFinset_iff]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl (by simpa using congrArg Inv.inv h))
      · exact Or.inl (by simpa using congrArg Inv.inv h)
      · exact Or.inr (Or.inr ⟨i, hi, by simpa using congrArg Inv.inv h⟩)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl (anGenCycle012_inv hn))
      · exact Or.inl (anGenCycle021_inv hn)
      · exact Or.inr (Or.inr ⟨i, hi, anGenDoubleSwap_inv hn i hi⟩)
  · have hlt : n < 3 := by omega
    simp [anGenSet_eq_empty_of_lt hlt]

/-- `anGenSet n` equals its pointwise inverse. -/
theorem anGenSet_inv_eq {n : ℕ} : (anGenSet n)⁻¹ = anGenSet n := by
  ext s; exact inv_mem_anGenSet_iff s

/-- The identity is not in `anGenSet n`. -/
theorem one_notMem_anGenSet (n : ℕ) : (1 : alternatingGroup (Fin n)) ∉ anGenSet n := by
  by_cases hn : 3 ≤ n
  · rw [mem_anGenSet_iff_of_le hn, mem_anGenFinset_iff]
    rintro (h | h | ⟨i, hi, h⟩)
    · exact genCycle012_ne_one hn (congrArg Subtype.val h).symm
    · exact genCycle021_ne_one hn (congrArg Subtype.val h).symm
    · exact genDoubleSwap_ne_one hn i hi (congrArg Subtype.val h).symm
  · have hlt : n < 3 := by omega
    simp [anGenSet_eq_empty_of_lt hlt]

/-- The `n`-dimensional alternating group network `AN_n = Cay(A_n, Ω)`. -/
def alternatingGroupNet (n : ℕ) : SimpleGraph (alternatingGroup (Fin n)) :=
  SimpleGraph.mulCayley (anGenSet n)

/-- Definition of `alternatingGroupNet`. -/
theorem alternatingGroupNet_def (n : ℕ) :
    alternatingGroupNet n = SimpleGraph.mulCayley (anGenSet n) := by
  unfold alternatingGroupNet; rfl

instance instDecidableRelAlternatingGroupNetAdj (n : ℕ) :
    DecidableRel (alternatingGroupNet n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.mulCayley (anGenSet n)).Adj)

/-- Adjacency in `alternatingGroupNet n` in terms of `u⁻¹ * v ∈ anGenSet n`. -/
theorem alternatingGroupNet_adj_iff_inv {n : ℕ} (u v : alternatingGroup (Fin n)) :
    (alternatingGroupNet n).Adj u v ↔ u⁻¹ * v ∈ anGenSet n := by
  rw [alternatingGroupNet, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← inv_mem_anGenSet_iff, mul_inv_rev, inv_inv] at h; exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl; rw [inv_mul_cancel] at h; exact one_notMem_anGenSet n h

/-- Adjacency in `alternatingGroupNet n` in terms of `u = v * s`. -/
theorem alternatingGroupNet_adj_iff {n : ℕ} (u v : alternatingGroup (Fin n)) :
    (alternatingGroupNet n).Adj u v ↔ ∃ s ∈ anGenSet n, u = v * s := by
  rw [alternatingGroupNet_adj_iff_inv, ← inv_mem_anGenSet_iff, mul_inv_rev, inv_inv]
  exact ⟨fun h => ⟨v⁻¹ * u, h, by simp⟩, fun ⟨s, hs, h⟩ => by subst h; simpa using hs⟩

/-- Adjacency in `alternatingGroupNet n` in terms of `v = u * s`. -/
theorem alternatingGroupNet_adj_iff_mul_right {n : ℕ} (u v : alternatingGroup (Fin n)) :
    (alternatingGroupNet n).Adj u v ↔ ∃ s ∈ anGenSet n, v = u * s := by
  rw [adj_comm, alternatingGroupNet_adj_iff]

/-- For `n < 3`, `alternatingGroupNet n` is the empty graph. -/
theorem alternatingGroupNet_eq_bot_of_lt {n : ℕ} (hn : n < 3) : alternatingGroupNet n = ⊥ := by
  rw [alternatingGroupNet, anGenSet_eq_empty_of_lt hn, SimpleGraph.mulCayley_empty]

/-- The finite generating set `Ω^*` of the godan graph `EA_n` (`3 ≤ n`). -/
def godanGenFinset (n : ℕ) (hn : 3 ≤ n) : Finset (Equiv.Perm (Fin n)) :=
  insert (genTrans01 hn) ((anGenFinset n hn).map ⟨Subtype.val, Subtype.val_injective⟩)

@[simp] theorem mem_godanGenFinset_iff {n : ℕ} (hn : 3 ≤ n) (s : Equiv.Perm (Fin n)) :
    s ∈ godanGenFinset n hn ↔
      s = genTrans01 hn ∨ ∃ (hs : s ∈ alternatingGroup (Fin n)), ⟨s, hs⟩ ∈ anGenFinset n hn := by
  simp only [godanGenFinset, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h => h.elim Or.inl fun ⟨⟨_, ht⟩, hm, rfl⟩ => Or.inr ⟨ht, hm⟩,
    fun h => h.elim Or.inl fun ⟨hs, hm⟩ => Or.inr ⟨⟨s, hs⟩, hm, rfl⟩⟩

/-- `genTrans01` does not lie in the image of `anGenFinset`. -/
theorem genTrans01_notMem_map_anGenFinset (n : ℕ) (hn : 3 ≤ n) :
    genTrans01 hn ∉ (anGenFinset n hn).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨s, _, hs⟩; exact genTrans01_notMem_alternatingGroup hn (hs ▸ s.2)

@[simp] theorem card_godanGenFinset (n : ℕ) (hn : 3 ≤ n) : #(godanGenFinset n hn) = n := by
  rw [godanGenFinset, Finset.card_insert_of_notMem (genTrans01_notMem_map_anGenFinset n hn),
    Finset.card_map, card_anGenFinset n hn]
  omega

/-- The generating set `Ω^*` of the godan graph `EA_n` (empty for `n < 3`). -/
def godanGenSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  if hn : 3 ≤ n then (godanGenFinset n hn : Set (Equiv.Perm (Fin n))) else ∅

/-- Definition of `godanGenSet`. -/
theorem godanGenSet_def (n : ℕ) :
    godanGenSet n =
      if hn : 3 ≤ n then (godanGenFinset n hn : Set (Equiv.Perm (Fin n))) else ∅ := by
  unfold godanGenSet; rfl

@[simp] theorem mem_godanGenSet_iff_of_le {n : ℕ} (hn : 3 ≤ n) (s : Equiv.Perm (Fin n)) :
    s ∈ godanGenSet n ↔ s ∈ godanGenFinset n hn := by simp [godanGenSet, hn]

/-- For `3 ≤ n`, `godanGenSet n = insert (genTrans01 hn) (Subtype.val '' anGenSet n)`. -/
theorem godanGenSet_eq_insert {n : ℕ} (hn : 3 ≤ n) :
    godanGenSet n = insert (genTrans01 hn) (Subtype.val '' anGenSet n) := by
  ext s
  simp only [mem_godanGenSet_iff_of_le hn, mem_godanGenFinset_iff, Set.mem_insert_iff,
    Set.mem_image, mem_anGenSet_iff_of_le hn, Subtype.exists]
  exact ⟨fun h => h.elim Or.inl fun ⟨hs, hm⟩ => Or.inr ⟨s, hs, hm, rfl⟩,
    fun h => h.elim Or.inl fun ⟨_, ht, hm, rfl⟩ => Or.inr ⟨ht, hm⟩⟩

@[simp] theorem godanGenSet_eq_empty_of_lt {n : ℕ} (hn : n < 3) : godanGenSet n = ∅ := by
  unfold godanGenSet
  split_ifs
  · omega
  · rfl

instance instDecidablePredMemGodanGenSet (n : ℕ) : DecidablePred (· ∈ godanGenSet n) := fun s =>
  if hn : 3 ≤ n then
    decidable_of_iff (s ∈ godanGenFinset n hn) (mem_godanGenSet_iff_of_le hn s).symm
  else decidable_of_iff False (by rw [godanGenSet_eq_empty_of_lt (by omega)]; simp)

/-- `godanGenSet n` is symmetric under inversion. -/
theorem inv_mem_godanGenSet_iff {n : ℕ} (s : Equiv.Perm (Fin n)) :
    s⁻¹ ∈ godanGenSet n ↔ s ∈ godanGenSet n := by
  by_cases hn : 3 ≤ n
  · rw [godanGenSet_eq_insert hn]
    simp only [Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro (h | ⟨t, ht, hts⟩)
      · left; simpa [genTrans01_inv] using congrArg Inv.inv h
      · right; exact ⟨t⁻¹, (inv_mem_anGenSet_iff t).mpr ht, by simpa using congrArg Inv.inv hts⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact Or.inl (genTrans01_inv hn)
      · exact Or.inr ⟨t⁻¹, (inv_mem_anGenSet_iff t).mpr ht, rfl⟩
  · have hlt : n < 3 := by omega
    simp [godanGenSet_eq_empty_of_lt hlt]

/-- `godanGenSet n` equals its pointwise inverse. -/
theorem godanGenSet_inv_eq {n : ℕ} : (godanGenSet n)⁻¹ = godanGenSet n := by
  ext s; exact inv_mem_godanGenSet_iff s

/-- The identity is not in `godanGenSet n`. -/
theorem one_notMem_godanGenSet (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∉ godanGenSet n := by
  by_cases hn : 3 ≤ n
  · rw [godanGenSet_eq_insert hn]
    rintro (h | ⟨t, ht, hts⟩)
    · exact genTrans01_ne_one hn h.symm
    · exact one_notMem_anGenSet n ((Subtype.ext hts : t = 1) ▸ ht)
  · have hlt : n < 3 := by omega
    simp [godanGenSet_eq_empty_of_lt hlt]

/-- The `n`-dimensional godan graph `EA_n = Cay(S_n, Ω^*)`. -/
def godanGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.mulCayley (godanGenSet n)

/-- Definition of `godanGraph`. -/
theorem godanGraph_def (n : ℕ) : godanGraph n = SimpleGraph.mulCayley (godanGenSet n) := by
  unfold godanGraph; rfl

instance instDecidableRelGodanGraphAdj (n : ℕ) : DecidableRel (godanGraph n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.mulCayley (godanGenSet n)).Adj)

/-- Adjacency in `godanGraph n` in terms of `u⁻¹ * v ∈ godanGenSet n`. -/
theorem godanGraph_adj_iff_inv {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (godanGraph n).Adj u v ↔ u⁻¹ * v ∈ godanGenSet n := by
  rw [godanGraph, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← inv_mem_godanGenSet_iff, mul_inv_rev, inv_inv] at h; exact h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl; rw [inv_mul_cancel] at h; exact one_notMem_godanGenSet n h

/-- Adjacency in `godanGraph n` in terms of `u = v * s`. -/
theorem godanGraph_adj_iff {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (godanGraph n).Adj u v ↔ ∃ s ∈ godanGenSet n, u = v * s := by
  rw [godanGraph_adj_iff_inv, ← inv_mem_godanGenSet_iff, mul_inv_rev, inv_inv]
  exact ⟨fun h => ⟨v⁻¹ * u, h, by simp⟩, fun ⟨s, hs, h⟩ => by subst h; simpa using hs⟩

/-- Adjacency in `godanGraph n` in terms of `v = u * s`. -/
theorem godanGraph_adj_iff_mul_right {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (godanGraph n).Adj u v ↔ ∃ s ∈ godanGenSet n, v = u * s := by
  rw [adj_comm, godanGraph_adj_iff]

/-- For `n < 3`, `godanGraph n` is the empty graph. -/
theorem godanGraph_eq_bot_of_lt {n : ℕ} (hn : n < 3) : godanGraph n = ⊥ := by
  rw [godanGraph, godanGenSet_eq_empty_of_lt hn, SimpleGraph.mulCayley_empty]

/-! ## Regularity and Counts for `AN_n` and `EA_n` -/

/-- The neighbor finset of `u` in `AN_n` is the left translate `u • anGenFinset`. -/
theorem neighborFinset_alternatingGroupNet {n : ℕ} (hn : 3 ≤ n) (u : alternatingGroup (Fin n)) :
    (alternatingGroupNet n).neighborFinset u =
      (anGenFinset n hn).map ⟨fun s => u * s, fun _ _ h => mul_left_cancel h⟩ := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, alternatingGroupNet_adj_iff_mul_right,
    mem_anGenSet_iff_of_le hn, Finset.mem_map]
  exact ⟨fun ⟨s, hs, hv⟩ => ⟨s, hs, hv.symm⟩, fun ⟨s, hs, hv⟩ => ⟨s, hs, hv.symm⟩⟩

/-- `AN_n` is `(n - 1)`-regular for `3 ≤ n`. -/
theorem alternatingGroupNet_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (alternatingGroupNet n).IsRegularOfDegree (n - 1) := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_alternatingGroupNet hn u,
    Finset.card_map, card_anGenFinset n hn]

/-- `alternatingGroup (Fin n)` has `n! / 2` vertices for `3 ≤ n`. -/
theorem card_alternatingGroup_fin {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  rw [card_alternatingGroup, Fintype.card_fin]

/-- Four times the number of edges of `AN_n` equals `n! * (n - 1)` for `3 ≤ n`. -/
theorem four_mul_card_edgeFinset_alternatingGroupNet {n : ℕ} (hn : 3 ≤ n) :
    4 * #(alternatingGroupNet n).edgeFinset = n.factorial * (n - 1) := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (alternatingGroupNet n)
  have hdeg : ∀ v : alternatingGroup (Fin n), (alternatingGroupNet n).degree v = n - 1 :=
    alternatingGroupNet_isRegularOfDegree hn
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, card_alternatingGroup_fin hn,
    smul_eq_mul] at hsum
  have h2 : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
  calc
    4 * #(alternatingGroupNet n).edgeFinset
        = 2 * (2 * #(alternatingGroupNet n).edgeFinset) := by ring
    _ = 2 * ((n.factorial / 2) * (n - 1)) := by rw [hsum]
    _ = (2 * (n.factorial / 2)) * (n - 1) := by ring
    _ = n.factorial * (n - 1) := by rw [h2]

/-- The number of edges of `AN_n` is `n! * (n - 1) / 4` for `3 ≤ n`. -/
theorem card_edgeFinset_alternatingGroupNet {n : ℕ} (hn : 3 ≤ n) :
    #(alternatingGroupNet n).edgeFinset = n.factorial * (n - 1) / 4 := by
  rw [← four_mul_card_edgeFinset_alternatingGroupNet hn, Nat.mul_div_right _ (by decide)]

/-- For `n = 3`, `AN_3` is the complete graph on `3` vertices. -/
theorem alternatingGroupNet_three_eq_top : alternatingGroupNet 3 = ⊤ := by
  ext u v
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.ne_of_adj _, fun huv => ?_⟩
  have hdeg := (alternatingGroupNet_isRegularOfDegree (n := 3) (by omega)).degree_eq u
  have hcard : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
    rw [card_alternatingGroup_fin (by omega)]; decide
  have hsub : (alternatingGroupNet 3).neighborFinset u ⊆ Finset.univ.erase u := by
    intro w hw; rw [Finset.mem_erase]; rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨hw.ne', Finset.mem_univ w⟩
  have hcard_eq : #((alternatingGroupNet 3).neighborFinset u) = #(Finset.univ.erase u) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← heq, SimpleGraph.mem_neighborFinset] at hv
  exact hv

/-- The neighbor finset of `u` in `EA_n` is the left translate `u • godanGenFinset`. -/
theorem neighborFinset_godanGraph {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    (godanGraph n).neighborFinset u =
      (godanGenFinset n hn).map ⟨fun s => u * s, fun _ _ h => mul_left_cancel h⟩ := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, godanGraph_adj_iff_mul_right,
    mem_godanGenSet_iff_of_le hn, Finset.mem_map]
  exact ⟨fun ⟨s, hs, hv⟩ => ⟨s, hs, hv.symm⟩, fun ⟨s, hs, hv⟩ => ⟨s, hs, hv.symm⟩⟩

/-- `EA_n` is `n`-regular for `3 ≤ n`. -/
theorem godanGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).IsRegularOfDegree n := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_godanGraph hn u,
    Finset.card_map, card_godanGenFinset n hn]

/-- The number of vertices of `EA_n` (`godanGraph n`) is `n!`. -/
theorem card_verts_godanGraph (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Twice the number of edges of `EA_n` equals `n * n!` for `3 ≤ n`. -/
theorem two_mul_card_edgeFinset_godanGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * #(godanGraph n).edgeFinset = n * n.factorial := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (godanGraph n)
  have hdeg : ∀ v : Equiv.Perm (Fin n), (godanGraph n).degree v = n :=
    godanGraph_isRegularOfDegree hn
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, card_verts_godanGraph, smul_eq_mul] at hsum
  rw [mul_comm] at hsum
  exact hsum.symm

/-- The number of edges of `EA_n` is `n * n! / 2` for `3 ≤ n`. -/
theorem card_edgeFinset_godanGraph {n : ℕ} (hn : 3 ≤ n) :
    #(godanGraph n).edgeFinset = n * n.factorial / 2 := by
  rw [← two_mul_card_edgeFinset_godanGraph hn, Nat.mul_div_right _ (by decide)]

/-! ## Induced Subgraphs and Cross-Edge Matching in `EA_n` -/

/-- The unique out-neighbor of `u` across the `A_n` / `S_n \ A_n` cut in `EA_n`. -/
def godanOutNeighbor {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  u * genTrans01 hn

/-- Definition of `godanOutNeighbor`. -/
theorem godanOutNeighbor_def {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    godanOutNeighbor hn u = u * genTrans01 hn := by unfold godanOutNeighbor; rfl

@[simp] theorem godanOutNeighbor_involutive {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    godanOutNeighbor hn (godanOutNeighbor hn u) = u := by
  simp [godanOutNeighbor, mul_assoc]

/-- `godanOutNeighbor hn` is bijective. -/
theorem godanOutNeighbor_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (godanOutNeighbor hn) :=
  Function.Involutive.bijective (godanOutNeighbor_involutive hn)

/-- `godanOutNeighbor hn u` is distinct from `u`. -/
theorem godanOutNeighbor_ne_self {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    godanOutNeighbor hn u ≠ u := by
  intro h; exact genTrans01_ne_one hn (by simpa [godanOutNeighbor] using h)

/-- `u` and `godanOutNeighbor hn u` are adjacent in `EA_n`. -/
theorem godanOutNeighbor_adj {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    (godanGraph n).Adj u (godanOutNeighbor hn u) := by
  rw [godanGraph_adj_iff_mul_right]
  exact ⟨genTrans01 hn, by rw [godanGenSet_eq_insert hn]; exact Set.mem_insert _ _, rfl⟩

@[simp] theorem sign_godanOutNeighbor {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (godanOutNeighbor hn u) = -Equiv.Perm.sign u := by
  simp [godanOutNeighbor, Equiv.Perm.sign_mul, sign_genTrans01]

/-- `godanOutNeighbor` flips membership in `alternatingGroup (Fin n)`. -/
theorem godanOutNeighbor_mem_alternatingGroup_iff {n : ℕ} (hn : 3 ≤ n)
    (u : Equiv.Perm (Fin n)) :
    godanOutNeighbor hn u ∈ alternatingGroup (Fin n) ↔ u ∉ alternatingGroup (Fin n) := by
  simp only [Equiv.Perm.mem_alternatingGroup, sign_godanOutNeighbor]
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h | h <;> simp [h]

/-- `godanOutNeighbor` flips non-membership in `alternatingGroup (Fin n)`. -/
theorem godanOutNeighbor_notMem_alternatingGroup_iff {n : ℕ} (hn : 3 ≤ n)
    (u : Equiv.Perm (Fin n)) :
    godanOutNeighbor hn u ∉ alternatingGroup (Fin n) ↔ u ∈ alternatingGroup (Fin n) := by
  rw [godanOutNeighbor_mem_alternatingGroup_iff, not_not]

/-- A neighbor `v` of `u` in `EA_n` with opposite parity is necessarily `godanOutNeighbor hn u`. -/
theorem godanGraph_adj_opposite_iff {n : ℕ} (hn : 3 ≤ n) {u v : Equiv.Perm (Fin n)}
    (hopp : u ∈ alternatingGroup (Fin n) ↔ v ∉ alternatingGroup (Fin n)) :
    (godanGraph n).Adj u v ↔ v = godanOutNeighbor hn u := by
  constructor
  · intro hadj
    rw [godanGraph_adj_iff_mul_right] at hadj
    obtain ⟨s, hs, rfl⟩ := hadj
    rw [godanGenSet_eq_insert hn] at hs
    rcases hs with rfl | ⟨t, _, rfl⟩
    · rfl
    · have hsame : u * t.1 ∈ alternatingGroup (Fin n) ↔ u ∈ alternatingGroup (Fin n) :=
        (alternatingGroup (Fin n)).mul_mem_cancel_right t.2
      tauto
  · rintro rfl; exact godanOutNeighbor_adj hn u

/-- Every vertex `u` in `EA_n` has a unique neighbor of opposite parity, `godanOutNeighbor hn u`. -/
theorem godanGraph_existsUnique_adj_opposite {n : ℕ} (hn : 3 ≤ n) (u : Equiv.Perm (Fin n)) :
    ∃! v : Equiv.Perm (Fin n),
      (godanGraph n).Adj u v ∧ (u ∈ alternatingGroup (Fin n) ↔ v ∉ alternatingGroup (Fin n)) :=
  ⟨godanOutNeighbor hn u,
    ⟨godanOutNeighbor_adj hn u, (godanOutNeighbor_notMem_alternatingGroup_iff hn u).symm⟩,
    fun _ ⟨hadj, hopp⟩ => (godanGraph_adj_opposite_iff hn hopp).mp hadj⟩

/-- The induced subgraph of `EA_n` on `A_n` is isomorphic to `AN_n`. -/
def godanInduceAlternatingIso {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).induce (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) ≃g
      alternatingGroupNet n where
  toFun u := ⟨u.1, u.2⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.induce_adj, alternatingGroupNet_adj_iff_inv, godanGraph_adj_iff_inv,
      godanGenSet_eq_insert hn, Set.mem_insert_iff, Set.mem_image]
    constructor
    · intro h; exact Or.inr ⟨_, h, rfl⟩
    · rintro (h | ⟨t, ht, hts⟩)
      · exfalso
        have hmem : u.1⁻¹ * v.1 ∈ alternatingGroup (Fin n) :=
          (alternatingGroup (Fin n)).mul_mem ((alternatingGroup (Fin n)).inv_mem u.2) v.2
        exact genTrans01_notMem_alternatingGroup hn (h ▸ hmem)
      · exact (Subtype.ext hts.symm :
          (⟨u.1, u.2⟩ : alternatingGroup (Fin n))⁻¹ * ⟨v.1, v.2⟩ = t) ▸ ht

/-- Evaluation of `godanInduceAlternatingIso` on `u`. -/
theorem godanInduceAlternatingIso_apply {n : ℕ} (hn : 3 ≤ n)
    (u : alternatingGroup (Fin n)) :
    godanInduceAlternatingIso hn u = u := by
  unfold godanInduceAlternatingIso; rfl

/-- Evaluation of `(godanInduceAlternatingIso hn).symm` on `u`. -/
theorem godanInduceAlternatingIso_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (u : alternatingGroup (Fin n)) :
    ((godanInduceAlternatingIso hn).symm u : alternatingGroup (Fin n)) = u := by
  unfold godanInduceAlternatingIso; rfl

private def godanOddToEvenIso {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).induce (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))ᶜ ≃g
      (godanGraph n).induce (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) where
  toFun u := ⟨genTrans01 hn * u.1, by
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, sign_genTrans01]
    have hu : Equiv.Perm.sign u.1 ≠ 1 := fun hs => u.2 (Equiv.Perm.mem_alternatingGroup.mpr hs)
    rcases Int.units_eq_one_or (Equiv.Perm.sign u.1) with h | h
    · exact absurd h hu
    · simp [h]⟩
  invFun v := ⟨genTrans01 hn * v.1, by
    intro hmem
    have hv : Equiv.Perm.sign (genTrans01 hn * v.1) = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem
    rw [Equiv.Perm.sign_mul, sign_genTrans01, Equiv.Perm.mem_alternatingGroup.mp v.2] at hv
    revert hv; decide⟩
  left_inv u := by ext1; simp [← mul_assoc]
  right_inv v := by ext1; simp [← mul_assoc]
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.induce_adj, godanGraph]
    exact SimpleGraph.mulCayley_adj_mul_iff_right

/-- The induced subgraph of `EA_n` on `S_n \ A_n` is isomorphic to `AN_n`. -/
def godanInduceOddIso {n : ℕ} (hn : 3 ≤ n) :
    (godanGraph n).induce (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))ᶜ ≃g
      alternatingGroupNet n :=
  (godanOddToEvenIso hn).trans (godanInduceAlternatingIso hn)

@[simp] theorem godanInduceOddIso_apply_val {n : ℕ} (hn : 3 ≤ n)
    (u : ↥((alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n)))ᶜ)) :
    ((godanInduceOddIso hn u : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
      genTrans01 hn * u.1 := by
  unfold godanInduceOddIso godanOddToEvenIso godanInduceAlternatingIso; rfl

@[simp] theorem godanInduceOddIso_symm_apply_val {n : ℕ} (hn : 3 ≤ n)
    (u : alternatingGroup (Fin n)) :
    ((godanInduceOddIso hn).symm u : Equiv.Perm (Fin n)) = genTrans01 hn * u.1 := by
  unfold godanInduceOddIso godanOddToEvenIso godanInduceAlternatingIso; rfl

/-- The spanning subgraph of `EA_n` consisting of cross edges between `A_n` and `S_n \ A_n`. -/
def godanCrossGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) where
  Adj u v := (godanGraph n).Adj u v ∧ (u ∈ alternatingGroup (Fin n) ↔ v ∉ alternatingGroup (Fin n))
  symm := ⟨fun _ _ ⟨hadj, hopp⟩ => ⟨hadj.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ => hadj.ne rfl⟩

instance instDecidableRelGodanCrossGraphAdj (n : ℕ) :
    DecidableRel (godanCrossGraph n).Adj := fun u v =>
  decidable_of_iff
    ((godanGraph n).Adj u v ∧ (Equiv.Perm.sign u = 1 ↔ Equiv.Perm.sign v ≠ 1))
    (by unfold godanCrossGraph; simp only [Equiv.Perm.mem_alternatingGroup])

/-- `godanCrossGraph n` is a subgraph of `godanGraph n`. -/
theorem godanCrossGraph_le_godanGraph (n : ℕ) : godanCrossGraph n ≤ godanGraph n := by
  intro _ _ h; unfold godanCrossGraph at h; exact h.1

@[simp] theorem godanCrossGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Equiv.Perm (Fin n)) :
    (godanCrossGraph n).Adj u v ↔ v = godanOutNeighbor hn u := by
  change ((godanGraph n).Adj u v ∧ _) ↔ _
  exact ⟨fun ⟨hadj, hopp⟩ => (godanGraph_adj_opposite_iff hn hopp).mp hadj,
    fun h => h ▸ ⟨godanOutNeighbor_adj hn u,
      (godanOutNeighbor_notMem_alternatingGroup_iff hn u).symm⟩⟩

/-- Every vertex has degree `1` in `godanCrossGraph n`, so cross edges form a perfect matching. -/
theorem godanCrossGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (godanCrossGraph n).IsRegularOfDegree 1 := by
  intro u
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  exact ⟨godanOutNeighbor hn u, (godanCrossGraph_adj_iff hn u _).mpr rfl,
    fun v hv => (godanCrossGraph_adj_iff hn u v).mp hv⟩

/-- The spanning cross-edge subgraph of `EA_n` between `A_n` and `S_n \ A_n` is a perfect matching
of `EA_n` (`\label{lemEAn}` part (3)). -/
theorem godanCrossGraph_toSubgraph_isPerfectMatching {n : ℕ} (hn : 3 ≤ n) :
    ((godanGraph n).toSubgraph (godanCrossGraph n)
      (godanCrossGraph_le_godanGraph n)).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  simp only [SimpleGraph.toSubgraph_adj, godanCrossGraph_adj_iff hn]
  exact ⟨godanOutNeighbor hn u, rfl, fun _ hv => hv⟩

/-- The cross-edge subgraph `godanCrossGraph n` has `n! / 2` edges for `3 ≤ n`. -/
theorem card_edgeFinset_godanCrossGraph {n : ℕ} (hn : 3 ≤ n) :
    #(godanCrossGraph n).edgeFinset = n.factorial / 2 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (godanCrossGraph n)
  have hdeg : ∀ v : Equiv.Perm (Fin n), (godanCrossGraph n).degree v = 1 :=
    godanCrossGraph_isRegularOfDegree hn
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, card_verts_godanGraph, smul_eq_mul,
    mul_one] at hsum
  rw [hsum, Nat.mul_div_right _ (by decide)]

/-- The `Finset` of cross edges of `EA_n` between `A_n` and `S_n \ A_n`. -/
def godanCrossEdgeFinset (n : ℕ) : Finset (Sym2 (Equiv.Perm (Fin n))) :=
  (godanGraph n).edgeFinset.filter fun e =>
    ∃ u : Equiv.Perm (Fin n), Equiv.Perm.sign u = 1 ∧
      ∃ v : Equiv.Perm (Fin n), Equiv.Perm.sign v ≠ 1 ∧ e = s(u, v)

/-- `godanCrossEdgeFinset n` equals `(godanCrossGraph n).edgeFinset`. -/
theorem godanCrossEdgeFinset_eq_edgeFinset (n : ℕ) :
    godanCrossEdgeFinset n = (godanCrossGraph n).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    unfold godanCrossEdgeFinset
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change ((godanGraph n).Adj u v ∧ _) ↔ (godanGraph n).Adj u v ∧ _
    simp only [← Equiv.Perm.mem_alternatingGroup, Sym2.eq_iff]
    constructor
    · rintro ⟨hadj, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨hadj, by tauto⟩
    · rintro ⟨hadj, hopp⟩
      refine ⟨hadj, ?_⟩
      by_cases hu : u ∈ alternatingGroup (Fin n)
      · exact ⟨u, hu, v, hopp.mp hu, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, by tauto, u, hu, Or.inr ⟨rfl, rfl⟩⟩

/-- There are `n! / 2` cross edges between `A_n` and `S_n \ A_n` in `EA_n` for `3 ≤ n`. -/
theorem card_godanCrossEdgeFinset {n : ℕ} (hn : 3 ≤ n) :
    #(godanCrossEdgeFinset n) = n.factorial / 2 := by
  rw [godanCrossEdgeFinset_eq_edgeFinset, card_edgeFinset_godanCrossGraph hn]

/-! ## Cluster Decomposition of `AN_{n+1}` -/

/-- The vertex set of cluster `k` in `AN_{n+1}`: all `σ ∈ A_{n+1}` with `σ (Fin.last n) = k`. -/
def anClusterVerts (n : ℕ) (k : Fin (n + 1)) : Set (alternatingGroup (Fin (n + 1))) :=
  {σ | σ.1 (Fin.last n) = k}

@[simp] theorem mem_anClusterVerts_iff {n : ℕ} (k : Fin (n + 1))
    (σ : alternatingGroup (Fin (n + 1))) :
    σ ∈ anClusterVerts n k ↔ σ.1 (Fin.last n) = k := by unfold anClusterVerts; rfl

instance instDecidablePredMemAnClusterVerts (n : ℕ) (k : Fin (n + 1)) :
    DecidablePred (· ∈ anClusterVerts n k) := fun σ =>
  decidable_of_iff (σ.1 (Fin.last n) = k) (mem_anClusterVerts_iff k σ).symm

/-- Distinct clusters of `AN_{n+1}` are disjoint. -/
theorem anClusterVerts_disjoint {n : ℕ} {k l : Fin (n + 1)} (hkl : k ≠ l) :
    Disjoint (anClusterVerts n k) (anClusterVerts n l) := by
  rw [Set.disjoint_left]; intro σ hk hl; rw [mem_anClusterVerts_iff] at hk hl
  exact hkl (hk.symm.trans hl)

/-- The clusters `anClusterVerts n k` cover all vertices of `AN_{n+1}`. -/
theorem iUnion_anClusterVerts (n : ℕ) : (⋃ k : Fin (n + 1), anClusterVerts n k) = Set.univ := by
  ext σ; simp only [Set.mem_iUnion, mem_anClusterVerts_iff, Set.mem_univ, iff_true]
  exact ⟨σ.1 (Fin.last n), rfl⟩

/-- Every vertex of `AN_{n+1}` lies in a unique cluster. -/
theorem existsUnique_mem_anClusterVerts {n : ℕ} (σ : alternatingGroup (Fin (n + 1))) :
    ∃! k : Fin (n + 1), σ ∈ anClusterVerts n k :=
  ⟨σ.1 (Fin.last n), (mem_anClusterVerts_iff _ _).mpr rfl,
    fun _ hk => ((mem_anClusterVerts_iff _ _).mp hk).symm⟩

private def finCastSuccEquiv (n : ℕ) : Fin n ≃ {j : Fin (n + 1) // j ≠ Fin.last n} where
  toFun i := ⟨i.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩
  invFun j := ⟨j.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.1.isLt) (fun h => j.2 (Fin.ext h))⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def anLiftLast (n : ℕ) : alternatingGroup (Fin n) →* alternatingGroup (Fin (n + 1)) where
  toFun ρ := ⟨Equiv.Perm.extendDomainHom (finCastSuccEquiv n) ρ.1, by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.extendDomainHom_apply,
      Equiv.Perm.sign_extendDomain, (Equiv.Perm.mem_alternatingGroup).mp ρ.2]⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [map_mul]

private theorem anLiftLast_injective (n : ℕ) : Function.Injective (anLiftLast n) := by
  intro a b h
  exact Subtype.ext (Equiv.Perm.extendDomainHom_injective (finCastSuccEquiv n)
    (congrArg Subtype.val h))

@[simp] private theorem anLiftLast_apply_last (n : ℕ) (ρ : alternatingGroup (Fin n)) :
    (anLiftLast n ρ).1 (Fin.last n) = Fin.last n :=
  Equiv.Perm.extendDomain_apply_not_subtype ρ.1 (finCastSuccEquiv n) (by simp)

@[simp] private theorem anLiftLast_apply_castSucc (n : ℕ) (ρ : alternatingGroup (Fin n))
    (i : Fin n) : (anLiftLast n ρ).1 i.castSucc = (ρ.1 i).castSucc :=
  Equiv.Perm.extendDomain_apply_image ρ.1 (finCastSuccEquiv n) i

private theorem extendDomain_swap_finCastSucc (n : ℕ) (a b : Fin n) :
    Equiv.Perm.extendDomainHom (finCastSuccEquiv n) (Equiv.swap a b) =
      Equiv.swap a.castSucc b.castSucc := by
  ext x; rw [Equiv.Perm.extendDomainHom_apply]
  by_cases hx : x = Fin.last n
  · subst hx; rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp)]
    have hxa : Fin.last n ≠ a.castSucc := Fin.ne_of_val_ne (by have := a.isLt; simp; omega)
    have hxb : Fin.last n ≠ b.castSucc := Fin.ne_of_val_ne (by have := b.isLt; simp; omega)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · let i : Fin n := (finCastSuccEquiv n).symm ⟨x, hx⟩
    have hix : x = (finCastSuccEquiv n i).1 :=
      congrArg Subtype.val ((finCastSuccEquiv n).apply_symm_apply ⟨x, hx⟩).symm
    rw [hix, Equiv.Perm.extendDomain_apply_image]
    simp only [finCastSuccEquiv, Equiv.coe_fn_mk, Equiv.swap_apply_def, Fin.castSucc_inj]
    split_ifs <;> rfl

private theorem anLiftLast_anGenCycle012 {n : ℕ} (hn : 3 ≤ n) :
    anLiftLast n (anGenCycle012 hn) = anGenCycle012 (by omega) := by
  ext1
  change Equiv.Perm.extendDomainHom (finCastSuccEquiv n) (genCycle012 hn) = genCycle012 (by omega)
  rw [genCycle012, map_mul, extendDomain_swap_finCastSucc, extendDomain_swap_finCastSucc]; rfl

private theorem anLiftLast_anGenCycle021 {n : ℕ} (hn : 3 ≤ n) :
    anLiftLast n (anGenCycle021 hn) = anGenCycle021 (by omega) := by
  ext1
  change Equiv.Perm.extendDomainHom (finCastSuccEquiv n) (genCycle021 hn) = genCycle021 (by omega)
  rw [genCycle021, map_mul, extendDomain_swap_finCastSucc, extendDomain_swap_finCastSucc]; rfl

private theorem anLiftLast_anGenDoubleSwap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 3 ≤ i.val) :
    anLiftLast n (anGenDoubleSwap hn i hi) =
      anGenDoubleSwap (by omega) i.castSucc (by simpa using hi) := by
  ext1
  change Equiv.Perm.extendDomainHom (finCastSuccEquiv n) (genDoubleSwap hn i hi) =
    genDoubleSwap (by omega) i.castSucc (by simpa using hi)
  rw [genDoubleSwap, map_mul, extendDomain_swap_finCastSucc, extendDomain_swap_finCastSucc]; rfl

private theorem anLiftLast_mem_anGenSet_iff {n : ℕ} (hn : 3 ≤ n) (ρ : alternatingGroup (Fin n)) :
    anLiftLast n ρ ∈ anGenSet (n + 1) ↔ ρ ∈ anGenSet n := by
  rw [mem_anGenSet_iff_of_le (by omega), mem_anGenFinset_iff,
    mem_anGenSet_iff_of_le hn, mem_anGenFinset_iff]
  constructor
  · rintro (h | h | ⟨j, hj, h⟩)
    · exact Or.inl (anLiftLast_injective n (h.trans (anLiftLast_anGenCycle012 hn).symm))
    · exact Or.inr (Or.inl (anLiftLast_injective n (h.trans (anLiftLast_anGenCycle021 hn).symm)))
    · right; right
      have hjlast : j ≠ Fin.last n := by
        intro hlast; subst hlast
        have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (Fin.last n)
        rw [anLiftLast_apply_last, coe_anGenDoubleSwap, genDoubleSwap_apply_self] at h1
        simp [Fin.ext_iff] at h1; omega
      let j' : Fin n := (finCastSuccEquiv n).symm ⟨j, hjlast⟩
      have hj'_eq : j'.castSucc = j :=
        congrArg Subtype.val ((finCastSuccEquiv n).apply_symm_apply ⟨j, hjlast⟩)
      have hj' : 3 ≤ j'.val := by simpa [← hj'_eq] using hj
      refine ⟨j', hj', anLiftLast_injective n ?_⟩
      rw [h, anLiftLast_anGenDoubleSwap hn j' hj']; exact Subtype.ext (by simp [hj'_eq])
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl (anLiftLast_anGenCycle012 hn)
    · exact Or.inr (Or.inl (anLiftLast_anGenCycle021 hn))
    · exact Or.inr (Or.inr ⟨i.castSucc, by simpa using hi, anLiftLast_anGenDoubleSwap hn i hi⟩)

private theorem exists_anLiftLast_eq {n : ℕ} {σ : alternatingGroup (Fin (n + 1))}
    (hσ : σ.1 (Fin.last n) = Fin.last n) :
    ∃ ρ : alternatingGroup (Fin n), anLiftLast n ρ = σ := by
  have hmaps : ∀ i : Fin n, σ.1 i.castSucc ≠ Fin.last n := by
    intro i hi; have hinj := σ.1.injective (hi.trans hσ.symm); simp [Fin.ext_iff] at hinj; omega
  have hmaps_inv : ∀ i : Fin n, σ.1⁻¹ i.castSucc ≠ Fin.last n := by
    intro i hi; have hinj := Equiv.Perm.inv_eq_iff_eq.mp hi; rw [hσ] at hinj
    simp [Fin.ext_iff] at hinj; omega
  let ρ0 : Equiv.Perm (Fin n) :=
    { toFun := fun i => (finCastSuccEquiv n).symm ⟨σ.1 i.castSucc, hmaps i⟩
      invFun := fun i => (finCastSuccEquiv n).symm ⟨σ.1⁻¹ i.castSucc, hmaps_inv i⟩
      left_inv := fun i => by ext; simp [finCastSuccEquiv]
      right_inv := fun i => by ext; simp [finCastSuccEquiv] }
  have hext : Equiv.Perm.extendDomainHom (finCastSuccEquiv n) ρ0 = σ.1 := by
    ext x; rw [Equiv.Perm.extendDomainHom_apply]
    by_cases hx : x = Fin.last n
    · subst hx; rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp), hσ]
    · let i : Fin n := (finCastSuccEquiv n).symm ⟨x, hx⟩
      have hix : x = (finCastSuccEquiv n i).1 :=
        congrArg Subtype.val ((finCastSuccEquiv n).apply_symm_apply ⟨x, hx⟩).symm
      rw [hix, Equiv.Perm.extendDomain_apply_image]; simp [ρ0, finCastSuccEquiv]
  have hρ0_mem : ρ0 ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_extendDomain ρ0 (finCastSuccEquiv n),
      ← Equiv.Perm.extendDomainHom_apply, hext]
    exact (Equiv.Perm.mem_alternatingGroup).mp σ.2
  exact ⟨⟨ρ0, hρ0_mem⟩, Subtype.ext hext⟩

private def evenPermSending {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : alternatingGroup (Fin n) :=
  if hab : a = b then 1
  else
    let c : Fin n :=
      if hc0 : a.val ≠ 0 ∧ b.val ≠ 0 then ⟨0, by omega⟩
      else if hc1 : a.val ≠ 1 ∧ b.val ≠ 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    ⟨Equiv.swap a b * Equiv.swap b c, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap]
      · decide
      · dsimp [c]; split_ifs <;> simp [Fin.ext_iff] <;> omega⟩

private theorem evenPermSending_apply {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (evenPermSending hn a b).1 a = b := by
  by_cases hab : a = b
  · simp [evenPermSending, hab]
  · simp only [evenPermSending, hab, ↓reduceDIte, Equiv.Perm.mul_apply]
    have hac : a ≠
        (if hc0 : a.val ≠ 0 ∧ b.val ≠ 0 then ⟨0, by omega⟩
        else if hc1 : a.val ≠ 1 ∧ b.val ≠ 1 then ⟨1, by omega⟩
        else ⟨2, by omega⟩) := by
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

/-- For `3 ≤ n` and every `k : Fin (n + 1)`, the cluster `anClusterVerts n k` of `AN_{n+1}`
induces a subgraph isomorphic to `AN_n`. -/
noncomputable def anClusterIso {n : ℕ} (hn : 3 ≤ n) (k : Fin (n + 1)) :
    (alternatingGroupNet (n + 1)).induce (anClusterVerts n k) ≃g alternatingGroupNet n :=
  let τ : alternatingGroup (Fin (n + 1)) := evenPermSending (by omega) (Fin.last n) k
  have hτ : τ.1 (Fin.last n) = k := evenPermSending_apply (by omega) (Fin.last n) k
  let g : alternatingGroup (Fin n) → anClusterVerts n k := fun ρ =>
    ⟨τ * anLiftLast n ρ, by
      rw [mem_anClusterVerts_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply,
        anLiftLast_apply_last, hτ]⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun ρ₁ ρ₂ h => anLiftLast_injective n (mul_left_cancel (congrArg Subtype.val h)), ?_⟩
    rintro ⟨σ, hσ⟩
    have hlast : (τ⁻¹ * σ).1 (Fin.last n) = Fin.last n := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
        (mem_anClusterVerts_iff k σ).mp hσ, ← hτ, ← Equiv.Perm.mul_apply,
        inv_mul_cancel, Equiv.Perm.one_apply]
    obtain ⟨ρ, hρ⟩ := exists_anLiftLast_eq hlast
    exact ⟨ρ, Subtype.ext (by change τ * anLiftLast n ρ = σ; rw [hρ, mul_inv_cancel_left])⟩
  SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' := by
        intro ρ₁ ρ₂
        simp only [Equiv.ofBijective_apply, SimpleGraph.induce_adj, g, alternatingGroupNet]
        rw [SimpleGraph.mulCayley_adj_mul_iff_right]
        change (alternatingGroupNet (n + 1)).Adj (anLiftLast n ρ₁) (anLiftLast n ρ₂) ↔
          (alternatingGroupNet n).Adj ρ₁ ρ₂
        rw [alternatingGroupNet_adj_iff_inv, alternatingGroupNet_adj_iff_inv,
          ← map_inv, ← map_mul, anLiftLast_mem_anGenSet_iff hn] }

/-- Each cluster `anClusterVerts n k` has `n! / 2` vertices for `3 ≤ n`. -/
theorem card_anClusterVerts {n : ℕ} (hn : 3 ≤ n) (k : Fin (n + 1)) :
    #(Finset.univ.filter (fun σ : alternatingGroup (Fin (n + 1)) => σ ∈ anClusterVerts n k)) =
      n.factorial / 2 := by
  have h1 :
      #(Finset.univ.filter (fun σ : alternatingGroup (Fin (n + 1)) => σ ∈ anClusterVerts n k)) =
        Fintype.card (anClusterVerts n k) := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr (anClusterIso hn k).toEquiv, card_alternatingGroup_fin hn]

private noncomputable def anOutGen {n : ℕ} (hn : 3 ≤ n) : alternatingGroup (Fin (n + 1)) :=
  anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega)

/-- The unique out-neighbor of `σ` outside its cluster in `AN_{n+1}` for `3 ≤ n`. -/
def anOutNeighbor {n : ℕ} (hn : 3 ≤ n) (σ : alternatingGroup (Fin (n + 1))) :
    alternatingGroup (Fin (n + 1)) :=
  σ * anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega)

/-- Definition of `anOutNeighbor`. -/
theorem anOutNeighbor_def {n : ℕ} (hn : 3 ≤ n) (σ : alternatingGroup (Fin (n + 1))) :
    anOutNeighbor hn σ = σ * anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega) := by
  unfold anOutNeighbor; rfl

@[simp] theorem anOutNeighbor_involutive {n : ℕ} (hn : 3 ≤ n)
    (σ : alternatingGroup (Fin (n + 1))) :
    anOutNeighbor hn (anOutNeighbor hn σ) = σ := by
  have hgen :
      anGenDoubleSwap (n := n + 1) (by omega) (Fin.last n) (by simp; omega) *
        anGenDoubleSwap (n := n + 1) (by omega) (Fin.last n) (by simp; omega) = 1 :=
    Subtype.ext (genDoubleSwap_mul_self (by omega) (Fin.last n) (by simp; omega))
  rw [anOutNeighbor, anOutNeighbor, mul_assoc, hgen, mul_one]

/-- `anOutNeighbor hn` is bijective. -/
theorem anOutNeighbor_bijective {n : ℕ} (hn : 3 ≤ n) : Function.Bijective (anOutNeighbor hn) :=
  Function.Involutive.bijective (anOutNeighbor_involutive hn)

/-- `anOutNeighbor hn σ` is distinct from `σ`. -/
theorem anOutNeighbor_ne_self {n : ℕ} (hn : 3 ≤ n) (σ : alternatingGroup (Fin (n + 1))) :
    anOutNeighbor hn σ ≠ σ := by
  intro h
  exact genDoubleSwap_ne_one (by omega) (Fin.last n) (by simp; omega)
    (congrArg Subtype.val (by simpa [anOutNeighbor] using h))

/-- `σ` and `anOutNeighbor hn σ` are adjacent in `AN_{n+1}`. -/
theorem anOutNeighbor_adj {n : ℕ} (hn : 3 ≤ n) (σ : alternatingGroup (Fin (n + 1))) :
    (alternatingGroupNet (n + 1)).Adj σ (anOutNeighbor hn σ) := by
  rw [alternatingGroupNet_adj_iff_mul_right]
  refine ⟨anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega), ?_, rfl⟩
  rw [mem_anGenSet_iff_of_le (by omega), mem_anGenFinset_iff]
  exact Or.inr (Or.inr ⟨Fin.last n, by simp; omega, rfl⟩)

@[simp] theorem anOutNeighbor_apply_last {n : ℕ} (hn : 3 ≤ n)
    (σ : alternatingGroup (Fin (n + 1))) :
    (anOutNeighbor hn σ).1 (Fin.last n) = σ.1 ⟨2, by omega⟩ := by
  rw [anOutNeighbor, Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_anGenDoubleSwap,
    genDoubleSwap_apply_self]

/-- `anOutNeighbor hn σ` lies in a different cluster from `σ`. -/
theorem anOutNeighbor_notMem_same_cluster {n : ℕ} (hn : 3 ≤ n) {k : Fin (n + 1)}
    {σ : alternatingGroup (Fin (n + 1))} (hσ : σ ∈ anClusterVerts n k) :
    anOutNeighbor hn σ ∉ anClusterVerts n k := by
  rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last]
  intro h
  have hinj : (⟨2, by omega⟩ : Fin (n + 1)) = Fin.last n :=
    σ.1.injective (h.trans ((mem_anClusterVerts_iff k σ).mp hσ).symm)
  simp [Fin.ext_iff] at hinj; omega

private theorem gen_apply_last_eq_of_ne {n : ℕ} (hn : 3 ≤ n) {s : alternatingGroup (Fin (n + 1))}
    (hs : s ∈ anGenSet (n + 1))
    (hne : s ≠ anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega)) :
    s.1 (Fin.last n) = Fin.last n := by
  rw [mem_anGenSet_iff_of_le (by omega), mem_anGenFinset_iff] at hs
  rcases hs with rfl | rfl | ⟨i, hi, rfl⟩
  · exact genCycle012_apply_of_three_le (by omega) (by simp; omega)
  · exact genCycle021_apply_of_three_le (by omega) (by simp; omega)
  · have hilast : i ≠ Fin.last n := fun h => hne (by subst h; rfl)
    refine genDoubleSwap_apply_of_ne (by omega) hi ?_ ?_ ?_ hilast.symm <;> simp <;> omega

/-- If `σ` lies in cluster `k` and `τ` lies outside cluster `k`, they are adjacent in `AN_{n+1}`
iff `τ = anOutNeighbor hn σ`. -/
theorem alternatingGroupNet_adj_cross_cluster_iff {n : ℕ} (hn : 3 ≤ n) {k : Fin (n + 1)}
    {σ τ : alternatingGroup (Fin (n + 1))} (hσ : σ ∈ anClusterVerts n k)
    (hτ : τ ∉ anClusterVerts n k) :
    (alternatingGroupNet (n + 1)).Adj σ τ ↔ τ = anOutNeighbor hn σ := by
  constructor
  · intro hadj
    rw [alternatingGroupNet_adj_iff_mul_right] at hadj
    obtain ⟨s, hs, rfl⟩ := hadj
    by_cases hlast : s = anGenDoubleSwap (by omega) (Fin.last n) (by simp; omega)
    · rw [hlast]; rfl
    · exfalso; apply hτ
      rw [mem_anClusterVerts_iff, Subgroup.coe_mul, Equiv.Perm.mul_apply,
        gen_apply_last_eq_of_ne hn hs hlast]
      exact (mem_anClusterVerts_iff k σ).mp hσ
  · rintro rfl; exact anOutNeighbor_adj hn σ

/-- Every vertex `σ` in cluster `k` has a unique cross-cluster neighbor in `AN_{n+1}`, namely
`anOutNeighbor hn σ`. -/
theorem alternatingGroupNet_existsUnique_adj_cross_cluster {n : ℕ} (hn : 3 ≤ n)
    {k : Fin (n + 1)} {σ : alternatingGroup (Fin (n + 1))} (hσ : σ ∈ anClusterVerts n k) :
    ∃! τ : alternatingGroup (Fin (n + 1)),
      (alternatingGroupNet (n + 1)).Adj σ τ ∧ τ ∉ anClusterVerts n k :=
  ⟨anOutNeighbor hn σ, ⟨anOutNeighbor_adj hn σ, anOutNeighbor_notMem_same_cluster hn hσ⟩,
    fun _ ⟨hadj, hτ⟩ => (alternatingGroupNet_adj_cross_cluster_iff hn hσ hτ).mp hadj⟩

private theorem card_alternatingGroup_apply_eq {n : ℕ} (hn : 3 ≤ n) (j l : Fin n) :
    #(Finset.univ.filter (fun ρ : alternatingGroup (Fin n) => ρ.1 j = l)) =
      (n - 1).factorial / 2 := by
  let fiber : Fin n → Finset (alternatingGroup (Fin n)) :=
    fun y => Finset.univ.filter (fun ρ : alternatingGroup (Fin n) => ρ.1 j = y)
  have hconst : ∀ y : Fin n, #(fiber y) = #(fiber l) := by
    intro y
    let τ := evenPermSending hn l y
    have hτ : τ.1 l = y := evenPermSending_apply hn l y
    refine (Finset.card_bij (fun ρ _ => τ * ρ) ?_ ?_ ?_).symm
    · intro ρ hρ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hρ, hτ]
    · intro _ _ _ _ h; exact mul_left_cancel h
    · intro ρ hρ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨τ⁻¹ * ρ, ?_, mul_inv_cancel_left τ ρ⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hρ, ← hτ,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hpart : (Finset.univ : Finset (alternatingGroup (Fin n))) = Finset.univ.biUnion fiber := by
    ext ρ; simp [fiber]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) fiber := by
    intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ρ h1 h2; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have htotal : n * #(fiber l) = n.factorial / 2 := by
    calc n * #(fiber l) = ∑ _y : Fin n, #(fiber l) := by simp
      _ = ∑ y : Fin n, #(fiber y) := Finset.sum_congr rfl fun y _ => (hconst y).symm
      _ = #(Finset.univ.biUnion fiber) := (Finset.card_biUnion hdisj).symm
      _ = Fintype.card (alternatingGroup (Fin n)) := by rw [← hpart, Finset.card_univ]
      _ = n.factorial / 2 := card_alternatingGroup_fin hn
  obtain ⟨q, hq⟩ : 2 ∣ (n - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hmul : n * #(fiber l) = n * q := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hfac : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [hn1, Nat.factorial_succ, ← hn1]
    rw [htotal, hfac, hq, show n * (2 * q) = 2 * (n * q) by ring, Nat.mul_div_right _ (by decide)]
  rw [Nat.eq_of_mul_eq_mul_left (by omega) hmul, hq, Nat.mul_div_right _ (by decide)]

/-- The `Finset` of vertices in cluster `k` whose unique out-neighbor lies in cluster `l`. -/
def anCrossClusterVerts (n : ℕ) (hn : 3 ≤ n) (k l : Fin (n + 1)) :
    Finset (alternatingGroup (Fin (n + 1))) :=
  Finset.univ.filter fun σ => σ ∈ anClusterVerts n k ∧ anOutNeighbor hn σ ∈ anClusterVerts n l

@[simp] theorem mem_anCrossClusterVerts_iff {n : ℕ} (hn : 3 ≤ n) (k l : Fin (n + 1))
    (σ : alternatingGroup (Fin (n + 1))) :
    σ ∈ anCrossClusterVerts n hn k l ↔ σ.1 (Fin.last n) = k ∧ σ.1 ⟨2, by omega⟩ = l := by
  simp [anCrossClusterVerts]

/-- For `3 ≤ n` and distinct clusters `k ≠ l`, exactly `(n - 1)! / 2` vertices of cluster `k`
have their out-neighbor in cluster `l`. -/
theorem card_anCrossClusterVerts {n : ℕ} (hn : 3 ≤ n) {k l : Fin (n + 1)} (hkl : k ≠ l) :
    #(anCrossClusterVerts n hn k l) = (n - 1).factorial / 2 := by
  let τ : alternatingGroup (Fin (n + 1)) := evenPermSending (by omega) (Fin.last n) k
  have hτ : τ.1 (Fin.last n) = k := evenPermSending_apply (by omega) (Fin.last n) k
  have hτinv_l : τ.1⁻¹ l ≠ Fin.last n := by
    intro h
    have hl : l = k := by
      rw [← hτ, ← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    exact hkl hl.symm
  let l' : Fin n := (finCastSuccEquiv n).symm ⟨τ.1⁻¹ l, hτinv_l⟩
  have hl'_eq : l'.castSucc = τ.1⁻¹ l :=
    congrArg Subtype.val ((finCastSuccEquiv n).apply_symm_apply ⟨τ.1⁻¹ l, hτinv_l⟩)
  let j0 : Fin n := ⟨2, by omega⟩
  have hj0_eq : j0.castSucc = (⟨2, by omega⟩ : Fin (n + 1)) := rfl
  rw [← card_alternatingGroup_apply_eq hn j0 l']
  refine (Finset.card_bij (fun ρ _ => τ * anLiftLast n ρ) ?_ ?_ ?_).symm
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rw [mem_anCrossClusterVerts_iff]
    refine ⟨by rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, anLiftLast_apply_last, hτ], ?_⟩
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, ← hj0_eq, anLiftLast_apply_castSucc, hρ, hl'_eq,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · intro _ _ _ _ h; exact anLiftLast_injective n (mul_left_cancel h)
  · intro σ hσ
    rw [mem_anCrossClusterVerts_iff] at hσ
    have hlast : (τ⁻¹ * σ).1 (Fin.last n) = Fin.last n := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ.1, ← hτ,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    obtain ⟨ρ, hρ⟩ := exists_anLiftLast_eq hlast
    refine ⟨ρ, ?_, by rw [hρ, mul_inv_cancel_left]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : (anLiftLast n ρ).1 j0.castSucc = l'.castSucc := by
      rw [hρ, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hj0_eq, hσ.2, hl'_eq]
    rw [anLiftLast_apply_castSucc] at h2
    exact Fin.castSucc_inj.mp h2

/-- The `Finset` of cross edges in `AN_{n+1}` between cluster `k` and cluster `l`. -/
def anCrossClusterEdges (n : ℕ) (k l : Fin (n + 1)) :
    Finset (Sym2 (alternatingGroup (Fin (n + 1)))) :=
  (alternatingGroupNet (n + 1)).edgeFinset.filter fun e =>
    ∃ u ∈ anClusterVerts n k, ∃ v ∈ anClusterVerts n l, e = s(u, v)

/-- Membership characterization for `anCrossClusterEdges`. -/
theorem mem_anCrossClusterEdges_iff {n : ℕ} (k l : Fin (n + 1))
    (e : Sym2 (alternatingGroup (Fin (n + 1)))) :
    e ∈ anCrossClusterEdges n k l ↔
      e ∈ (alternatingGroupNet (n + 1)).edgeFinset ∧
        ∃ u ∈ anClusterVerts n k, ∃ v ∈ anClusterVerts n l, e = s(u, v) := by
  unfold anCrossClusterEdges; simp

/-- For `3 ≤ n` and distinct clusters `k ≠ l`, there are `(n - 1)! / 2` cross edges in
`AN_{n+1}` between `anClusterVerts n k` and `anClusterVerts n l`. -/
theorem card_anCrossClusterEdges {n : ℕ} (hn : 3 ≤ n) {k l : Fin (n + 1)} (hkl : k ≠ l) :
    #(anCrossClusterEdges n k l) = (n - 1).factorial / 2 := by
  rw [← card_anCrossClusterVerts hn hkl]
  refine (Finset.card_bij (fun σ _ => s(σ, anOutNeighbor hn σ)) ?_ ?_ ?_).symm
  · intro σ hσ
    rw [mem_anCrossClusterVerts_iff] at hσ
    rw [mem_anCrossClusterEdges_iff]
    refine ⟨?_, σ, (mem_anClusterVerts_iff k σ).mpr hσ.1, anOutNeighbor hn σ, ?_, rfl⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact anOutNeighbor_adj hn σ
    · rw [mem_anClusterVerts_iff, anOutNeighbor_apply_last]; exact hσ.2
  · intro σ₁ h1 σ₂ h2 heq
    rw [mem_anCrossClusterVerts_iff] at h1 h2; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h12, _⟩
    · rfl
    · exfalso
      have ha1 : (anOutNeighbor hn σ₂).1 (Fin.last n) = l := by
        rw [anOutNeighbor_apply_last]; exact h2.2
      rw [← h12, h1.1] at ha1; exact hkl ha1
  · intro e he
    rw [mem_anCrossClusterEdges_iff] at he
    obtain ⟨hedge, u, hu, v, hv, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedge
    have hv_not : v ∉ anClusterVerts n k :=
      fun h => (anClusterVerts_disjoint hkl).notMem_of_mem_left h hv
    have hv_eq : v = anOutNeighbor hn u :=
      (alternatingGroupNet_adj_cross_cluster_iff hn hu hv_not).mp hedge
    subst hv_eq
    refine ⟨u, ?_, rfl⟩
    rw [mem_anCrossClusterVerts_iff]
    exact ⟨(mem_anClusterVerts_iff k u).mp hu,
      by simpa [mem_anClusterVerts_iff, anOutNeighbor_apply_last] using hv⟩

/-- For `3 ≤ n` and distinct clusters `k ≠ l`, there is at least one cross edge between
cluster `k` and cluster `l` in `AN_{n+1}`. -/
theorem anCrossClusterEdges_nonempty {n : ℕ} (hn : 3 ≤ n) {k l : Fin (n + 1)} (hkl : k ≠ l) :
    (anCrossClusterEdges n k l).Nonempty := by
  rw [← Finset.card_pos, card_anCrossClusterEdges hn hkl]
  have h2 : 2 ≤ (n - 1).factorial :=
    (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le (by omega)
  omega

end Papers.arxiv_2211_05619
