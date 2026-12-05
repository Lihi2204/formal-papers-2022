module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_13849.Defs

/-!
# Fundamental Cube Decompositions (`arXiv:2210.13849`)

Formalizes the zero-dimensional base isomorphisms ($Q_0 \simeq_g K_1$, $\Gamma_0 \simeq_g K_1$,
$\Lambda_0 \simeq_g K_1$) and the fundamental vertex-partition and matching decompositions for
hypercubes ($Q_n$), Fibonacci cubes ($\Gamma_n$), Lucas cubes ($\Lambda_n$), and Alternate Lucas
cubes ($\mathcal{L}_n$) on canonical `PaperLib` carriers:

1. `Papers.arxiv_2210_13849.hypercubeGraphZeroIsoTopUnit`,
   `Papers.arxiv_2210_13849.fibonacciCubeZeroIsoTopUnit`, and
   `Papers.arxiv_2210_13849.lucasCubeZeroIsoTopUnit`.
2. `Papers.arxiv_2210_13849.hypercubeGraph_decomposition` ($Q_n = 0Q_{n-1} + 1Q_{n-1}$).
3. `Papers.arxiv_2210_13849.fibonacciCube_decomposition`
   ($\Gamma_n = 0\Gamma_{n-1} + 10\Gamma_{n-2}$).
4. `Papers.arxiv_2210_13849.lucasCube_decomposition`
   ($\Lambda_n = 0\Gamma_{n-1} + 10\Gamma_{n-3}0$).
5. `Papers.arxiv_2210_13849.altLucasCube_decomposition`
   ($\mathcal{L}_n = 0\mathcal{L}_{n-1} + 10\mathcal{L}_{n-2}$).
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Function

section ZeroDimensional

/-- The $0$-dimensional hypercube $Q_0$ is isomorphic to $K_1$ (`⊤ : SimpleGraph Unit`). -/
def hypercubeGraphZeroIsoTopUnit : SimpleGraph.hypercubeGraph 0 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv x := funext fun i ↦ i.elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by have hxy : x = y := funext fun i ↦ i.elim0; subst hxy; simp

/-- Evaluation of `hypercubeGraphZeroIsoTopUnit`. -/
@[simp, grind =] theorem hypercubeGraphZeroIsoTopUnit_apply (x : Fin 0 → Bool) :
    hypercubeGraphZeroIsoTopUnit x = () := rfl

/-- The $0$-dimensional Fibonacci cube $\Gamma_0$ is isomorphic to $K_1$
(`⊤ : SimpleGraph Unit`). -/
def fibonacciCubeZeroIsoTopUnit : SimpleGraph.fibonacciCube 0 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  left_inv x := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hxy : x = y := Subtype.ext (funext fun i ↦ i.elim0); subst hxy; simp

/-- Evaluation of `fibonacciCubeZeroIsoTopUnit`. -/
@[simp, grind =] theorem fibonacciCubeZeroIsoTopUnit_apply
    (x : {x : Fin 0 → Bool // SimpleGraph.IsFibonacciString x}) :
    fibonacciCubeZeroIsoTopUnit x = () := rfl

/-- The $0$-dimensional Lucas cube $\Lambda_0$ is isomorphic to $K_1$
(`⊤ : SimpleGraph Unit`). -/
def lucasCubeZeroIsoTopUnit : SimpleGraph.lucasCube 0 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
    fun ⟨h0, _⟩ ↦ Nat.not_lt_zero 0 h0⟩⟩
  left_inv x := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hxy : x = y := Subtype.ext (funext fun i ↦ i.elim0); subst hxy; simp

/-- Evaluation of `lucasCubeZeroIsoTopUnit`. -/
@[simp, grind =] theorem lucasCubeZeroIsoTopUnit_apply
    (x : {x : Fin 0 → Bool // SimpleGraph.IsLucasString x}) :
    lucasCubeZeroIsoTopUnit x = () := rfl

end ZeroDimensional

section Decompositions

private lemma boolSplit_disjoint_union {α : Type*} (f : α → Bool) :
    Disjoint {x | f x = false} {x | f x = true} ∧
      {x | f x = false} ∪ {x | f x = true} = Set.univ := by
  refine ⟨Set.disjoint_left.mpr fun x h0 h1 ↦ ?_, ?_⟩
  · have hf : f x = false := h0; have ht : f x = true := h1; rw [hf] at ht
    exact Bool.noConfusion ht
  · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases hx : f x <;> simp

private def projBoolVec {m n : ℕ} (ι : Fin m → Fin n) (x : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ x (ι j)
private def embedBoolVec {m n : ℕ} (π : Fin n → Option (Fin m)) (bg : Fin n → Bool)
    (z : Fin m → Bool) : Fin n → Bool :=
  fun i ↦ match π i with | some j => z j | none => bg i
private lemma projBoolVec_embedBoolVec {m n : ℕ} (ι : Fin m → Fin n)
    (π : Fin n → Option (Fin m)) (bg : Fin n → Bool) (hπ : ∀ j, π (ι j) = some j)
    (z : Fin m → Bool) : projBoolVec ι (embedBoolVec π bg z) = z := by
  funext j; simp [projBoolVec, embedBoolVec, hπ j]
private lemma embedBoolVec_projBoolVec {m n : ℕ} (ι : Fin m → Fin n)
    (π : Fin n → Option (Fin m)) (bg : Fin n → Bool) (hι : ∀ i j, π i = some j → ι j = i)
    {x : Fin n → Bool} (hbg : ∀ i, π i = none → x i = bg i) :
    embedBoolVec π bg (projBoolVec ι x) = x := by
  funext i; dsimp only [embedBoolVec, projBoolVec]
  cases h : π i with | none => exact (hbg i h).symm | some j => exact congrArg x (hι i j h)

private lemma hypercube_adj_embedBoolVec_iff {m n : ℕ} (ι : Fin m → Fin n)
    (π : Fin n → Option (Fin m)) (bg : Fin n → Bool)
    (hπ : ∀ j, π (ι j) = some j) (hι : ∀ i j, π i = some j → ι j = i)
    (z₁ z₂ : Fin m → Bool) :
    (SimpleGraph.hypercubeGraph n).Adj (embedBoolVec π bg z₁) (embedBoolVec π bg z₂) ↔
      (SimpleGraph.hypercubeGraph m).Adj z₁ z₂ := by
  rw [SimpleGraph.hypercubeGraph_adj, SimpleGraph.hypercubeGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun ⟨j, hne, heq⟩ ↦ ?_⟩
  · cases hi : π i with
    | none => simp [embedBoolVec, hi] at hne
    | some j =>
      refine ⟨j, by simpa [embedBoolVec, hi] using hne, fun k hk ↦ ?_⟩
      have h := heq (ι k) (fun h ↦ hk (Option.some.inj (by rw [← hπ k, h, hi])))
      simpa [embedBoolVec, hπ k] using h
  · refine ⟨ι j, by simpa [embedBoolVec, hπ j] using hne, fun k hk ↦ ?_⟩
    cases hk_opt : π k with
    | none => simp [embedBoolVec, hk_opt]
    | some k' =>
      have h := heq k' (fun h ↦ hk (by rw [← hι k k' hk_opt, h]))
      simpa [embedBoolVec, hk_opt] using h

private def induceSliceIso {m n : ℕ} (S : Set (Fin n → Bool)) {T : Set (Fin m → Bool)}
    (P : Set S) (ι : Fin m → Fin n) (π : Fin n → Option (Fin m)) (bg : Fin n → Bool)
    (hπ : ∀ j, π (ι j) = some j) (hι : ∀ i j, π i = some j → ι j = i)
    (hbg : ∀ x : S, x ∈ P → ∀ i, π i = none → x.1 i = bg i)
    (hto : ∀ x : S, x ∈ P → projBoolVec ι x.1 ∈ T)
    (hfrom : ∀ y : T, ∃ h : embedBoolVec π bg y.1 ∈ S, ⟨embedBoolVec π bg y.1, h⟩ ∈ P) :
    ((SimpleGraph.hypercubeGraph n).induce S).induce P ≃g
      (SimpleGraph.hypercubeGraph m).induce T where
  toFun x := ⟨projBoolVec ι x.1.1, hto x.1 x.2⟩
  invFun y := ⟨⟨embedBoolVec π bg y.1, (hfrom y).1⟩, (hfrom y).2⟩
  left_inv x := Subtype.ext (Subtype.ext (embedBoolVec_projBoolVec ι π bg hι (hbg x.1 x.2)))
  right_inv y := Subtype.ext (projBoolVec_embedBoolVec ι π bg hπ y.1)
  map_rel_iff' {x y} := by
    change (SimpleGraph.hypercubeGraph m).Adj (projBoolVec ι x.1.1) (projBoolVec ι y.1.1) ↔
      (SimpleGraph.hypercubeGraph n).Adj x.1.1 y.1.1
    rw [← hypercube_adj_embedBoolVec_iff ι π bg hπ hι,
      embedBoolVec_projBoolVec ι π bg hι (hbg x.1 x.2),
      embedBoolVec_projBoolVec ι π bg hι (hbg y.1 y.2)]

private lemma adj_head_false_true_iff {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool}
    (hx : x ⟨0, hn⟩ = false) (hy : y ⟨0, hn⟩ = true) :
    (SimpleGraph.hypercubeGraph n).Adj x y ↔ y = Function.update x ⟨0, hn⟩ true := by
  refine ⟨fun hadj ↦ ?_, fun heq ↦ ?_⟩
  · rw [SimpleGraph.hypercubeGraph_adj] at hadj; obtain ⟨i, _, heq⟩ := hadj
    have hi0 : i = ⟨0, hn⟩ := by
      by_contra hni; exact False.elim (by simpa [hx, hy] using heq ⟨0, hn⟩ (Ne.symm hni))
    subst hi0; funext j; by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [hy]
    · simp [Function.update_of_ne hj, (heq j hj).symm]
  · rw [heq]; exact SimpleGraph.adj_hypercubeGraph_update x ⟨0, hn⟩ (by rw [hx]; decide)

private lemma boolHead_matching {n : ℕ} (hn : 1 ≤ n) (S : Set (Fin n → Bool)) (S₀₀ : Set S)
    (hsub : S₀₀ ⊆ {x : S | x.1 ⟨0, hn⟩ = false})
    (hup : ∀ x : S, x ∈ S₀₀ → Function.update x.1 ⟨0, hn⟩ true ∈ S)
    (hdown : ∀ y : S, y.1 ⟨0, hn⟩ = true →
      ∃ h : Function.update y.1 ⟨0, hn⟩ false ∈ S,
        ⟨Function.update y.1 ⟨0, hn⟩ false, h⟩ ∈ S₀₀)
    (hreq : ∀ x : S, x.1 ⟨0, hn⟩ = false → ∀ y : S, y.1 ⟨0, hn⟩ = true →
      (SimpleGraph.hypercubeGraph n).Adj x.1 y.1 → x ∈ S₀₀) :
    (∀ x ∈ {x : S | x.1 ⟨0, hn⟩ = false},
      (x ∈ S₀₀ → ∃! y ∈ {x : S | x.1 ⟨0, hn⟩ = true},
        ((SimpleGraph.hypercubeGraph n).induce S).Adj x y) ∧
      (x ∉ S₀₀ → ∀ y ∈ {x : S | x.1 ⟨0, hn⟩ = true},
        ¬ ((SimpleGraph.hypercubeGraph n).induce S).Adj x y)) ∧
    (∀ y ∈ {x : S | x.1 ⟨0, hn⟩ = true},
      ∃! x ∈ S₀₀, ((SimpleGraph.hypercubeGraph n).induce S).Adj x y) := by
  refine ⟨fun x hx ↦ ⟨fun hx00 ↦ ?_, fun hnx00 y hy hadj ↦ hnx00 (hreq x hx y hy hadj)⟩,
    fun y hy ↦ ?_⟩
  · exact ⟨⟨Function.update x.1 ⟨0, hn⟩ true, hup x hx00⟩, ⟨by simp,
      (adj_head_false_true_iff hn hx (y := Function.update x.1 ⟨0, hn⟩ true)
        (by simp)).mpr rfl⟩,
      fun y ⟨hy, hadj⟩ ↦ Subtype.ext ((adj_head_false_true_iff hn hx hy).mp hadj)⟩
  · obtain ⟨hmem, hx00⟩ := hdown y hy
    refine ⟨⟨Function.update y.1 ⟨0, hn⟩ false, hmem⟩, ⟨hx00, ?_⟩, fun x ⟨hx, hadj⟩ ↦ ?_⟩
    · rw [SimpleGraph.induce_adj]; dsimp only
      refine (adj_head_false_true_iff hn (x := Function.update y.1 ⟨0, hn⟩ false)
        (by rw [Function.update_self]) hy).mpr ?_
      funext j; by_cases hj : j = ⟨0, hn⟩
      · subst hj; rw [Function.update_self]; exact hy
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · have hy_eq := (adj_head_false_true_iff hn (hsub hx) hy).mp hadj
      apply Subtype.ext; funext j; dsimp only; by_cases hj : j = ⟨0, hn⟩
      · subst hj; rw [Function.update_self]; exact hsub hx
      · have hj' := congrFun hy_eq j; rw [Function.update_of_ne hj] at hj' ⊢; exact hj'.symm

private lemma fib_second_false {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Bool}
    (hx : SimpleGraph.IsFibonacciString x) (hx0 : x ⟨0, by omega⟩ = true) :
    x ⟨1, by omega⟩ = false := by
  cases h1 : x ⟨1, by omega⟩
  · rfl
  · exact False.elim (isFibonacciString_iff_nat.mp hx 0 (by omega) ⟨hx0, h1⟩)

private def tailIdx {n : ℕ} (j : Fin (n - 1)) : Fin n := ⟨j.val + 1, by omega⟩
private def tailInv {n : ℕ} (i : Fin n) : Option (Fin (n - 1)) :=
  if hi : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
private lemma tailInv_tailIdx {n : ℕ} (j : Fin (n - 1)) : tailInv (tailIdx j) = some j := by
  simp [tailInv, tailIdx]
private lemma tailIdx_tailInv {n : ℕ} (i : Fin n) (j : Fin (n - 1)) (h : tailInv i = some j) :
    tailIdx j = i := by
  dsimp [tailInv] at h; split_ifs at h; cases h; exact Fin.ext (by dsimp [tailIdx]; omega)
private lemma tailInv_none_iff {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    tailInv i = none ↔ i = ⟨0, hn⟩ := by by_cases hi : i.val = 0 <;> simp [tailInv, hi, Fin.ext_iff]
private lemma projBoolVec_tail_isFib {n : ℕ} {x : Fin n → Bool}
    (hx : SimpleGraph.IsFibonacciString x) :
    SimpleGraph.IsFibonacciString (projBoolVec tailIdx x) :=
  isFibonacciString_iff_nat.mpr fun i hi ↦ isFibonacciString_iff_nat.mp hx (i + 1) (by omega)
private lemma embedBoolVec_tail_false_isFib {n : ℕ} {y : Fin (n - 1) → Bool}
    (hy : SimpleGraph.IsFibonacciString y) :
    SimpleGraph.IsFibonacciString (embedBoolVec tailInv (fun _ ↦ false) y) := by
  rw [isFibonacciString_iff_nat]; intro i hi; rcases i with _ | k
  · simp [embedBoolVec, tailInv]
  · simpa [embedBoolVec, tailInv] using isFibonacciString_iff_nat.mp hy k (by omega)
private def bgHead {n : ℕ} (b₀ : Bool) (i : Fin n) : Bool := if i.val = 0 then b₀ else false
private def dropTwoIdx {n : ℕ} (j : Fin (n - 2)) : Fin n := ⟨j.val + 2, by omega⟩
private def dropTwoInv {n : ℕ} (i : Fin n) : Option (Fin (n - 2)) :=
  if hi0 : i.val = 0 then none else if hi1 : i.val = 1 then none else some ⟨i.val - 2, by omega⟩
private lemma dropTwoInv_dropTwoIdx {n : ℕ} (j : Fin (n - 2)) :
    dropTwoInv (dropTwoIdx j) = some j := by simp [dropTwoInv, dropTwoIdx]
private lemma dropTwoIdx_dropTwoInv {n : ℕ} (i : Fin n) (j : Fin (n - 2))
    (h : dropTwoInv i = some j) : dropTwoIdx j = i := by
  dsimp [dropTwoInv] at h; split_ifs at h; cases h; exact Fin.ext (by dsimp [dropTwoIdx]; omega)
private lemma projBoolVec_dropTwo_isFib {n : ℕ} {x : Fin n → Bool}
    (hx : SimpleGraph.IsFibonacciString x) :
    SimpleGraph.IsFibonacciString (projBoolVec dropTwoIdx x) :=
  isFibonacciString_iff_nat.mpr fun i hi ↦ isFibonacciString_iff_nat.mp hx (i + 2) (by omega)
private lemma embedBoolVec_dropTwo_isFib {n : ℕ} (b₀ : Bool) {z : Fin (n - 2) → Bool}
    (hz : SimpleGraph.IsFibonacciString z) :
    SimpleGraph.IsFibonacciString (embedBoolVec dropTwoInv (bgHead b₀) z) := by
  rw [isFibonacciString_iff_nat]; intro i hi; rcases i with _ | _ | k
  · simp [embedBoolVec, dropTwoInv, bgHead]
  · simp [embedBoolVec, dropTwoInv, bgHead]
  · simpa [embedBoolVec, dropTwoInv] using isFibonacciString_iff_nat.mp hz k (by omega)
private def dropMidIdx {n : ℕ} (j : Fin (n - 3)) : Fin n := ⟨j.val + 2, by omega⟩
private def dropMidInv {n : ℕ} (i : Fin n) : Option (Fin (n - 3)) :=
  if hi0 : i.val = 0 then none else if hi1 : i.val = 1 then none
  else if hilast : i.val = n - 1 then none else some ⟨i.val - 2, by omega⟩
private lemma dropMidInv_dropMidIdx {n : ℕ} (j : Fin (n - 3)) :
    dropMidInv (dropMidIdx j) = some j := by
  have h1 : j.val + 2 ≠ 1 := by omega
  have h2 : j.val + 2 ≠ n - 1 := by have := j.isLt; omega
  simp [dropMidInv, dropMidIdx, h1, h2]
private lemma dropMidIdx_dropMidInv {n : ℕ} (i : Fin n) (j : Fin (n - 3))
    (h : dropMidInv i = some j) : dropMidIdx j = i := by
  dsimp [dropMidInv] at h; split_ifs at h; cases h; exact Fin.ext (by dsimp [dropMidIdx]; omega)
private lemma dropMidInv_last {n : ℕ} (hn : 3 ≤ n) :
    dropMidInv (⟨n - 1, by omega⟩ : Fin n) = none := by
  simp [dropMidInv, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
private lemma projBoolVec_dropMid_isFib {n : ℕ} {x : Fin n → Bool}
    (hx : SimpleGraph.IsFibonacciString x) :
    SimpleGraph.IsFibonacciString (projBoolVec dropMidIdx x) :=
  isFibonacciString_iff_nat.mpr fun i hi ↦ isFibonacciString_iff_nat.mp hx (i + 2) (by omega)
private lemma embedBoolVec_dropMid_isLucas {n : ℕ} (hn : 3 ≤ n) (b₀ : Bool)
    {z : Fin (n - 3) → Bool} (hz : SimpleGraph.IsFibonacciString z) :
    SimpleGraph.IsLucasString (embedBoolVec dropMidInv (bgHead b₀) z) := by
  have hn10 : n - 1 ≠ 0 := by omega
  have hn11 : n - 1 ≠ 1 := by omega
  rw [isLucasString_iff_forall]; refine ⟨?_, fun _ hboth ↦ ?_⟩
  · rw [isFibonacciString_iff_nat]; intro i hi; rcases i with _ | _ | k
    · simp [embedBoolVec, dropMidInv, bgHead]
    · simp [embedBoolVec, dropMidInv, bgHead]
    · by_cases hk : k + 3 = n - 1
      · simp [embedBoolVec, dropMidInv, show k + 1 + 2 = n - 1 by omega, bgHead, hn10]
      · simpa [embedBoolVec, dropMidInv, show k + 2 ≠ 1 by omega,
          show k + 2 ≠ n - 1 by omega, show k + 2 + 1 ≠ n - 1 by omega] using
          isFibonacciString_iff_nat.mp hz k (by omega)
  · simp [embedBoolVec, dropMidInv, hn10, hn11, bgHead] at hboth

private lemma update_head_true_isFib {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Bool}
    (hx : SimpleGraph.IsFibonacciString x) (hx1 : x ⟨1, by omega⟩ = false) :
    SimpleGraph.IsFibonacciString (Function.update x ⟨0, by omega⟩ true) := by
  rw [isFibonacciString_iff_nat]; intro i hi hboth
  have hne : ∀ m, 0 < m → (hm : m < n) → (⟨m, hm⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun m hm0 hm h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rcases i with _ | k
  · have hy1 : Function.update x ⟨0, by omega⟩ true ⟨1, hi⟩ = false := by
      simpa [Function.update_of_ne (hne 1 one_pos hi)] using hx1
    rw [hy1] at hboth; exact Bool.noConfusion hboth.2
  · simp only [Function.update_of_ne (hne (k + 1) (Nat.succ_pos k) _),
      Function.update_of_ne (hne (k + 2) (Nat.succ_pos _) hi)] at hboth
    exact isFibonacciString_iff_nat.mp hx (k + 1) hi hboth

private def tailCubeSliceIso (n : ℕ) (hn : 1 ≤ n) (S : Set (Fin n → Bool))
    {T : Set (Fin (n - 1) → Bool)} (P : Set S) (hbg : ∀ x : S, x ∈ P → x.1 ⟨0, hn⟩ = false)
    (hto : ∀ x : S, x ∈ P → projBoolVec tailIdx x.1 ∈ T)
    (hfrom : ∀ y : T, ∃ h : embedBoolVec tailInv (fun _ ↦ false) y.1 ∈ S,
      ⟨embedBoolVec tailInv (fun _ ↦ false) y.1, h⟩ ∈ P) :
    ((SimpleGraph.hypercubeGraph n).induce S).induce P ≃g
      (SimpleGraph.hypercubeGraph (n - 1)).induce T :=
  induceSliceIso S P tailIdx tailInv (fun _ ↦ false) tailInv_tailIdx tailIdx_tailInv
    (fun x hx i hi ↦ by rw [(tailInv_none_iff hn i).mp hi]; exact hbg x hx) hto hfrom

private def dropTwoCubeSliceIso (n : ℕ) (hn : 2 ≤ n) (b₀ : Bool) (S : Set (Fin n → Bool))
    {T : Set (Fin (n - 2) → Bool)} (P : Set S)
    (hbg0 : ∀ x : S, x ∈ P → x.1 ⟨0, by omega⟩ = b₀)
    (hbg1 : ∀ x : S, x ∈ P → x.1 ⟨1, by omega⟩ = false)
    (hto : ∀ x : S, x ∈ P → projBoolVec dropTwoIdx x.1 ∈ T)
    (hfrom : ∀ y : T, ∃ h : embedBoolVec dropTwoInv (bgHead b₀) y.1 ∈ S,
      ⟨embedBoolVec dropTwoInv (bgHead b₀) y.1, h⟩ ∈ P) :
    ((SimpleGraph.hypercubeGraph n).induce S).induce P ≃g
      (SimpleGraph.hypercubeGraph (n - 2)).induce T :=
  induceSliceIso S P dropTwoIdx dropTwoInv (bgHead b₀) dropTwoInv_dropTwoIdx
    dropTwoIdx_dropTwoInv (fun x hx i hi ↦ by
      dsimp [dropTwoInv] at hi; split_ifs at hi with hi0 hi1
      · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]; simp [bgHead, hbg0 x hx]
      · rw [(Fin.ext hi1 : i = ⟨1, by omega⟩)]; simp [bgHead, hbg1 x hx]) hto hfrom

private def dropMidCubeSliceIso (n : ℕ) (hn : 3 ≤ n) (b₀ : Bool) (S : Set (Fin n → Bool))
    {T : Set (Fin (n - 3) → Bool)} (P : Set S)
    (hbg0 : ∀ x : S, x ∈ P → x.1 ⟨0, by omega⟩ = b₀)
    (hbg1 : ∀ x : S, x ∈ P → x.1 ⟨1, by omega⟩ = false)
    (hbgl : ∀ x : S, x ∈ P → x.1 ⟨n - 1, by omega⟩ = false)
    (hto : ∀ x : S, x ∈ P → projBoolVec dropMidIdx x.1 ∈ T)
    (hfrom : ∀ y : T, ∃ h : embedBoolVec dropMidInv (bgHead b₀) y.1 ∈ S,
      ⟨embedBoolVec dropMidInv (bgHead b₀) y.1, h⟩ ∈ P) :
    ((SimpleGraph.hypercubeGraph n).induce S).induce P ≃g
      (SimpleGraph.hypercubeGraph (n - 3)).induce T :=
  induceSliceIso S P dropMidIdx dropMidInv (bgHead b₀) dropMidInv_dropMidIdx
    dropMidIdx_dropMidInv (fun x hx i hi ↦ by
      dsimp [dropMidInv] at hi; split_ifs at hi with hi0 hi1 hilast
      · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]; simp [bgHead, hbg0 x hx]
      · rw [(Fin.ext hi1 : i = ⟨1, by omega⟩)]; simp [bgHead, hbg1 x hx]
      · rw [(Fin.ext hilast : i = ⟨n - 1, by omega⟩)]
        simp [bgHead, show n - 1 ≠ 0 by omega, hbgl x hx]) hto hfrom

private def hypercubeTailSliceIso {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (SimpleGraph.hypercubeGraph n).induce {x : Fin n → Bool | x ⟨0, hn⟩ = b} ≃g
      SimpleGraph.hypercubeGraph (n - 1) where
  toFun x := projBoolVec tailIdx x.1
  invFun y := ⟨embedBoolVec tailInv (fun _ ↦ b) y, by simp [embedBoolVec, tailInv]⟩
  left_inv x := Subtype.ext (embedBoolVec_projBoolVec tailIdx tailInv _ tailIdx_tailInv
    fun i hi ↦ (tailInv_none_iff hn i).mp hi ▸ x.2)
  right_inv y := projBoolVec_embedBoolVec tailIdx tailInv _ tailInv_tailIdx y
  map_rel_iff' {x y} := by
    change (SimpleGraph.hypercubeGraph (n - 1)).Adj
        (projBoolVec tailIdx x.1) (projBoolVec tailIdx y.1) ↔
      (SimpleGraph.hypercubeGraph n).Adj x.1 y.1
    rw [← hypercube_adj_embedBoolVec_iff tailIdx tailInv (fun _ ↦ b) tailInv_tailIdx
        tailIdx_tailInv,
      embedBoolVec_projBoolVec tailIdx tailInv _ tailIdx_tailInv
        fun i hi ↦ (tailInv_none_iff hn i).mp hi ▸ x.2,
      embedBoolVec_projBoolVec tailIdx tailInv _ tailIdx_tailInv
        fun i hi ↦ (tailInv_none_iff hn i).mp hi ▸ y.2]

/-- **Fundamental hypercube decomposition** ($Q_n = 0Q_{n-1} + 1Q_{n-1}$ for `1 ≤ n`):
partitioning `Fin n → Bool` by the leading bit `x 0` splits `SimpleGraph.hypercubeGraph n` into
two disjoint induced copies of `SimpleGraph.hypercubeGraph (n - 1)` joined by a perfect
matching. -/
theorem hypercubeGraph_decomposition {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let S₀ : Set (Fin n → Bool) := {x | x i₀ = false}
    let S₁ : Set (Fin n → Bool) := {x | x i₀ = true}
    Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧
      Nonempty ((SimpleGraph.hypercubeGraph n).induce S₀ ≃g SimpleGraph.hypercubeGraph (n - 1)) ∧
      Nonempty ((SimpleGraph.hypercubeGraph n).induce S₁ ≃g SimpleGraph.hypercubeGraph (n - 1)) ∧
      (∀ x ∈ S₀, ∃! y ∈ S₁, (SimpleGraph.hypercubeGraph n).Adj x y) ∧
      (∀ y ∈ S₁, ∃! x ∈ S₀, (SimpleGraph.hypercubeGraph n).Adj y x) := by
  intro i₀ S₀ S₁
  have hsplit := boolSplit_disjoint_union (fun x : Fin n → Bool ↦ x i₀)
  refine ⟨hsplit.1, hsplit.2, ⟨hypercubeTailSliceIso hn false⟩, ⟨hypercubeTailSliceIso hn true⟩,
    ?_, ?_⟩
  · exact fun x hx ↦ ⟨Function.update x i₀ true, ⟨by simp [S₁],
      (adj_head_false_true_iff hn hx (by dsimp only [i₀]; rw [Function.update_self])).mpr rfl⟩,
      fun y ⟨hy, hadj⟩ ↦ (adj_head_false_true_iff hn hx hy).mp hadj⟩
  · intro y hy
    refine ⟨Function.update y i₀ false, ⟨by simp [S₀], ?_⟩, fun x ⟨hx, hadj⟩ ↦ ?_⟩
    · refine ((adj_head_false_true_iff hn (x := Function.update y i₀ false)
        (by dsimp only [i₀]; rw [Function.update_self]) hy).mpr ?_).symm
      funext j; by_cases hj : j = i₀
      · subst hj; rw [Function.update_self]; exact hy
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · have hy_eq := (adj_head_false_true_iff hn hx hy).mp hadj.symm
      funext j; by_cases hj : j = i₀
      · subst hj; rw [Function.update_self]; exact hx
      · have hj' := congrFun hy_eq j; rw [Function.update_of_ne hj] at hj' ⊢; exact hj'.symm

private lemma fibSubsetHead_matching {n : ℕ} (hn : 2 ≤ n) (S : Set (Fin n → Bool))
    (hsub_fib : ∀ x ∈ S, SimpleGraph.IsFibonacciString x)
    (hdown : ∀ x ∈ S, Function.update x ⟨0, by omega⟩ false ∈ S)
    (hup : ∀ x : S, x.1 ⟨0, by omega⟩ = false → x.1 ⟨1, by omega⟩ = false →
      Function.update x.1 ⟨0, by omega⟩ true ∈ S) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let S₀ : Set S := {x | x.1 i₀ = false}
    let S₁ : Set S := {x | x.1 i₀ = true}
    let S₀₀ : Set S := {x | x.1 i₀ = false ∧ x.1 i₁ = false}
    (∀ x ∈ S₀,
      (x ∈ S₀₀ → ∃! y ∈ S₁, ((SimpleGraph.hypercubeGraph n).induce S).Adj x y) ∧
      (x ∉ S₀₀ → ∀ y ∈ S₁, ¬ ((SimpleGraph.hypercubeGraph n).induce S).Adj x y)) ∧
    (∀ y ∈ S₁, ∃! x ∈ S₀₀, ((SimpleGraph.hypercubeGraph n).induce S).Adj x y) := by
  intro i₀ i₁ S₀ S₁ S₀₀
  have hne : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  exact boolHead_matching (by omega : 1 ≤ n) S S₀₀ (fun _ hx ↦ hx.1)
    (fun x hx00 ↦ hup x hx00.1 hx00.2)
    (fun y hy ↦ ⟨hdown y.1 y.2, ⟨by dsimp only [i₀]; rw [Function.update_self], by
      dsimp only; rw [Function.update_of_ne hne]; exact fib_second_false hn (hsub_fib y.1 y.2) hy⟩⟩)
    (fun x hx y hy hadj ↦ ⟨hx, by
      have hy_eq := (adj_head_false_true_iff (by omega) hx hy).mp hadj
      have hy1 := congrFun hy_eq i₁; rw [Function.update_of_ne hne] at hy1
      rw [← hy1, fib_second_false hn (hsub_fib y.1 y.2) hy]⟩)

/-- **Fundamental Fibonacci cube decomposition** ($\Gamma_n = 0\Gamma_{n-1} + 10\Gamma_{n-2}$ for
`2 ≤ n`): partitioning `SimpleGraph.fibonacciCube n` by the leading bit gives induced copies of
`SimpleGraph.fibonacciCube (n - 1)` ($0\Gamma_{n-1}$) and `SimpleGraph.fibonacciCube (n - 2)`
($10\Gamma_{n-2}$), with a perfect matching between $00\Gamma_{n-2} \subset 0\Gamma_{n-1}$ and
$10\Gamma_{n-2}$ and no other cross edges. -/
theorem fibonacciCube_decomposition {n : ℕ} (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let S₀ : Set {x : Fin n → Bool // SimpleGraph.IsFibonacciString x} := {x | x.1 i₀ = false}
    let S₁ : Set {x : Fin n → Bool // SimpleGraph.IsFibonacciString x} := {x | x.1 i₀ = true}
    let S₀₀ : Set {x : Fin n → Bool // SimpleGraph.IsFibonacciString x} :=
      {x | x.1 i₀ = false ∧ x.1 i₁ = false}
    Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧ S₀₀ ⊆ S₀ ∧
      Nonempty ((SimpleGraph.fibonacciCube n).induce S₀ ≃g SimpleGraph.fibonacciCube (n - 1)) ∧
      Nonempty ((SimpleGraph.fibonacciCube n).induce S₁ ≃g SimpleGraph.fibonacciCube (n - 2)) ∧
      Nonempty ((SimpleGraph.fibonacciCube n).induce S₀₀ ≃g SimpleGraph.fibonacciCube (n - 2)) ∧
      (∀ x ∈ S₀,
        (x ∈ S₀₀ → ∃! y ∈ S₁, (SimpleGraph.fibonacciCube n).Adj x y) ∧
        (x ∉ S₀₀ → ∀ y ∈ S₁, ¬ (SimpleGraph.fibonacciCube n).Adj x y)) ∧
      (∀ y ∈ S₁, ∃! x ∈ S₀₀, (SimpleGraph.fibonacciCube n).Adj x y) := by
  intro i₀ i₁ S₀ S₁ S₀₀
  have hsplit := boolSplit_disjoint_union
    (fun x : {x : Fin n → Bool // SimpleGraph.IsFibonacciString x} ↦ x.1 i₀)
  have hmatch := fibSubsetHead_matching hn {x : Fin n → Bool | SimpleGraph.IsFibonacciString x}
    (fun _ hx ↦ hx) (fun _ hx ↦ hx.update_false i₀)
    (fun x _ hx1 ↦ update_head_true_isFib hn x.2 hx1)
  rw [SimpleGraph.fibonacciCube_def n, SimpleGraph.fibonacciCube_def (n - 1),
    SimpleGraph.fibonacciCube_def (n - 2)]
  refine ⟨hsplit.1, hsplit.2, fun _ hx ↦ hx.1, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, hmatch.1, hmatch.2⟩
  · exact tailCubeSliceIso n (by omega) {x | SimpleGraph.IsFibonacciString x} S₀
      (fun _ hx ↦ hx) (fun x _ ↦ projBoolVec_tail_isFib x.2)
      (fun y ↦ ⟨embedBoolVec_tail_false_isFib y.2, rfl⟩)
  · exact dropTwoCubeSliceIso n hn true {x | SimpleGraph.IsFibonacciString x} S₁
      (fun _ hx ↦ hx) (fun x hx ↦ fib_second_false hn x.2 hx)
      (fun x _ ↦ projBoolVec_dropTwo_isFib x.2)
      (fun z ↦ ⟨embedBoolVec_dropTwo_isFib true z.2, rfl⟩)
  · exact dropTwoCubeSliceIso n hn false {x | SimpleGraph.IsFibonacciString x} S₀₀
      (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) (fun x _ ↦ projBoolVec_dropTwo_isFib x.2)
      (fun z ↦ ⟨embedBoolVec_dropTwo_isFib false z.2, ⟨rfl, rfl⟩⟩)

/-- **Fundamental Lucas cube decomposition** ($\Lambda_n = 0\Gamma_{n-1} + 10\Gamma_{n-3}0$ for
`3 ≤ n`): partitioning `SimpleGraph.lucasCube n` by the leading bit gives induced copies of
`SimpleGraph.fibonacciCube (n - 1)` ($0\Gamma_{n-1}$) and `SimpleGraph.fibonacciCube (n - 3)`
($10\Gamma_{n-3}0$), with a perfect matching between $00\Gamma_{n-3}0 \subset 0\Gamma_{n-1}$ and
$10\Gamma_{n-3}0$ and no other cross edges. -/
theorem lucasCube_decomposition {n : ℕ} (hn : 3 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let iₙ : Fin n := ⟨n - 1, by omega⟩
    let S₀ : Set {x : Fin n → Bool // SimpleGraph.IsLucasString x} := {x | x.1 i₀ = false}
    let S₁ : Set {x : Fin n → Bool // SimpleGraph.IsLucasString x} := {x | x.1 i₀ = true}
    let S₀₀ : Set {x : Fin n → Bool // SimpleGraph.IsLucasString x} :=
      {x | x.1 i₀ = false ∧ x.1 i₁ = false ∧ x.1 iₙ = false}
    Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧ S₀₀ ⊆ S₀ ∧
      Nonempty ((SimpleGraph.lucasCube n).induce S₀ ≃g SimpleGraph.fibonacciCube (n - 1)) ∧
      Nonempty ((SimpleGraph.lucasCube n).induce S₁ ≃g SimpleGraph.fibonacciCube (n - 3)) ∧
      Nonempty ((SimpleGraph.lucasCube n).induce S₀₀ ≃g SimpleGraph.fibonacciCube (n - 3)) ∧
      (∀ x ∈ S₀,
        (x ∈ S₀₀ → ∃! y ∈ S₁, (SimpleGraph.lucasCube n).Adj x y) ∧
        (x ∉ S₀₀ → ∀ y ∈ S₁, ¬ (SimpleGraph.lucasCube n).Adj x y)) ∧
      (∀ y ∈ S₁, ∃! x ∈ S₀₀, (SimpleGraph.lucasCube n).Adj x y) := by
  intro i₀ i₁ iₙ S₀ S₁ S₀₀
  have hn_of_0 : ∀ {x : {x : Fin n → Bool // SimpleGraph.IsLucasString x}},
      x.1 i₀ = true → x.1 iₙ = false := fun {x} hx ↦ by
    cases hlast : x.1 iₙ
    · rfl
    · exact False.elim ((isLucasString_iff_forall.mp x.2).2 (by omega) ⟨hx, hlast⟩)
  have hsplit := boolSplit_disjoint_union
    (fun x : {x : Fin n → Bool // SimpleGraph.IsLucasString x} ↦ x.1 i₀)
  have hne1 : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hnen : iₙ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  have hmatch := boolHead_matching (by omega : 1 ≤ n)
    {x : Fin n → Bool | SimpleGraph.IsLucasString x} S₀₀ (fun _ hx ↦ hx.1)
    (fun x hx00 ↦ (isLucasString_iff_forall.mpr
      ⟨update_head_true_isFib (by omega) x.2.1 hx00.2.1, fun _ hboth ↦ by
        have hyn : Function.update x.1 i₀ true ⟨n - 1, by omega⟩ = false := by
          simpa [Function.update_of_ne hnen, iₙ] using hx00.2.2
        rw [hyn] at hboth; exact Bool.noConfusion hboth.2⟩))
    (fun y hy ↦ ⟨y.2.update_false i₀,
      ⟨by dsimp only [i₀]; rw [Function.update_self],
       by dsimp only; rw [Function.update_of_ne hne1]
          exact fib_second_false (by omega) y.2.1 hy,
       by dsimp only; rw [Function.update_of_ne hnen]; exact hn_of_0 hy⟩⟩)
    (fun x hx y hy hadj ↦ by
      have hy_eq := (adj_head_false_true_iff (by omega) hx hy).mp hadj
      have hy1 := congrFun hy_eq i₁; have hyn := congrFun hy_eq iₙ
      rw [Function.update_of_ne hne1] at hy1; rw [Function.update_of_ne hnen] at hyn
      exact ⟨hx, by rw [← hy1]; exact fib_second_false (by omega) y.2.1 hy,
        by rw [← hyn, hn_of_0 hy]⟩)
  rw [SimpleGraph.lucasCube_def n, SimpleGraph.fibonacciCube_def (n - 1),
    SimpleGraph.fibonacciCube_def (n - 3)]
  refine ⟨hsplit.1, hsplit.2, fun _ hx ↦ hx.1, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, hmatch.1, hmatch.2⟩
  · exact tailCubeSliceIso n (by omega) {x | SimpleGraph.IsLucasString x} S₀
      (fun _ hx ↦ hx) (fun x _ ↦ projBoolVec_tail_isFib x.2.1)
      (fun y ↦ ⟨isLucasString_iff_forall.mpr ⟨embedBoolVec_tail_false_isFib y.2,
        fun _ hboth ↦ by simp [embedBoolVec, tailInv] at hboth⟩, rfl⟩)
  · exact dropMidCubeSliceIso n hn true {x | SimpleGraph.IsLucasString x} S₁
      (fun _ hx ↦ hx) (fun x hx ↦ fib_second_false (by omega) x.2.1 hx) (fun _ hx ↦ hn_of_0 hx)
      (fun x _ ↦ projBoolVec_dropMid_isFib x.2.1)
      (fun z ↦ ⟨embedBoolVec_dropMid_isLucas hn true z.2, rfl⟩)
  · exact dropMidCubeSliceIso n hn false {x | SimpleGraph.IsLucasString x} S₀₀
      (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2)
      (fun x _ ↦ projBoolVec_dropMid_isFib x.2.1)
      (fun z ↦ ⟨embedBoolVec_dropMid_isLucas hn false z.2, ⟨rfl, rfl, by
        dsimp only [S₀₀, iₙ]; rw [embedBoolVec, dropMidInv_last hn]
        simp [bgHead, show n - 1 ≠ 0 by omega]⟩⟩)

private lemma isAlternateLucasString_update_false {n : ℕ} {x : Fin n → Bool}
    (hx : IsAlternateLucasString x) (k : Fin n) :
    IsAlternateLucasString (Function.update x k false) := by
  refine ⟨hx.1.update_false k, fun hn ⟨h3, h1⟩ ↦ hx.2 hn ⟨?_, ?_⟩⟩
  · by_cases hk : (⟨n - 3, by omega⟩ : Fin n) = k
    · simp [hk] at h3
    · simpa [Function.update_of_ne hk] using h3
  · by_cases hk : (⟨n - 1, by omega⟩ : Fin n) = k
    · simp [hk] at h1
    · simpa [Function.update_of_ne hk] using h1
private lemma isAltLucas_of_shift {n m : ℕ} (hm : 3 ≤ m → 3 ≤ n) {x : Fin n → Bool}
    {y : Fin m → Bool} (hx : IsAlternateLucasString x) (hy_fib : SimpleGraph.IsFibonacciString y)
    (h3 : ∀ h : 3 ≤ m, y ⟨m - 3, by omega⟩ = x ⟨n - 3, by have := hm h; omega⟩)
    (h1 : ∀ h : 3 ≤ m, y ⟨m - 1, by omega⟩ = x ⟨n - 1, by have := hm h; omega⟩) :
    IsAlternateLucasString y :=
  ⟨hy_fib, fun h ⟨a, b⟩ ↦ hx.2 (hm h) ⟨h3 h ▸ a, h1 h ▸ b⟩⟩
private lemma projBoolVec_tail_isAltLucas {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Bool}
    (hx : IsAlternateLucasString x) : IsAlternateLucasString (projBoolVec tailIdx x) :=
  isAltLucas_of_shift (by omega) hx (projBoolVec_tail_isFib hx.1)
    (fun _ ↦ congrArg x (Fin.ext (by dsimp [tailIdx]; omega)))
    (fun _ ↦ congrArg x (Fin.ext (by dsimp [tailIdx]; omega)))
private lemma embedBoolVec_tail_false_isAltLucas {n : ℕ} (hn : 4 ≤ n)
    {y : Fin (n - 1) → Bool} (hy : IsAlternateLucasString y) :
    IsAlternateLucasString (embedBoolVec tailInv (fun _ ↦ false) y) :=
  isAltLucas_of_shift (by omega) hy (embedBoolVec_tail_false_isFib hy.1)
    (fun _ ↦ by
      simp only [embedBoolVec, tailInv, show n - 3 ≠ 0 by omega, ↓reduceDIte]
      exact congrArg y (Fin.ext (by dsimp; omega)))
    (fun _ ↦ by simp [embedBoolVec, tailInv, show n - 1 ≠ 0 by omega])
private lemma projBoolVec_dropTwo_isAltLucas {n : ℕ} (hn : 5 ≤ n) {x : Fin n → Bool}
    (hx : IsAlternateLucasString x) : IsAlternateLucasString (projBoolVec dropTwoIdx x) :=
  isAltLucas_of_shift (by omega) hx (projBoolVec_dropTwo_isFib hx.1)
    (fun _ ↦ congrArg x (Fin.ext (by dsimp [dropTwoIdx]; omega)))
    (fun _ ↦ congrArg x (Fin.ext (by dsimp [dropTwoIdx]; omega)))
private lemma embedBoolVec_dropTwo_isAltLucas {n : ℕ} (hn : 5 ≤ n) (b₀ : Bool)
    {z : Fin (n - 2) → Bool} (hz : IsAlternateLucasString z) :
    IsAlternateLucasString (embedBoolVec dropTwoInv (bgHead b₀) z) :=
  isAltLucas_of_shift (by omega) hz (embedBoolVec_dropTwo_isFib b₀ hz.1)
    (fun _ ↦ by
      simp only [embedBoolVec, dropTwoInv, show n - 3 ≠ 0 by omega, ↓reduceDIte,
        show n - 3 ≠ 1 by omega]
      exact congrArg z (Fin.ext (by dsimp; omega)))
    (fun _ ↦ by
      simp only [embedBoolVec, dropTwoInv, show n - 1 ≠ 0 by omega, ↓reduceDIte,
        show n - 1 ≠ 1 by omega]
      exact congrArg z (Fin.ext (by dsimp; omega)))

/-- **Fundamental Alternate Lucas cube decomposition**
($\mathcal{L}_n = 0\mathcal{L}_{n-1} + 10\mathcal{L}_{n-2}$ for `5 ≤ n`):
partitioning `altLucasCube n` by the leading bit gives induced copies of `altLucasCube (n - 1)`
($0\mathcal{L}_{n-1}$) and `altLucasCube (n - 2)` ($10\mathcal{L}_{n-2}$), with a perfect matching
between $00\mathcal{L}_{n-2} \subset 0\mathcal{L}_{n-1}$ and $10\mathcal{L}_{n-2}$ and no other
cross edges. -/
theorem altLucasCube_decomposition {n : ℕ} (hn : 5 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let S₀ : Set {x : Fin n → Bool // IsAlternateLucasString x} := {x | x.1 i₀ = false}
    let S₁ : Set {x : Fin n → Bool // IsAlternateLucasString x} := {x | x.1 i₀ = true}
    let S₀₀ : Set {x : Fin n → Bool // IsAlternateLucasString x} :=
      {x | x.1 i₀ = false ∧ x.1 i₁ = false}
    Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧ S₀₀ ⊆ S₀ ∧
      Nonempty ((altLucasCube n).induce S₀ ≃g altLucasCube (n - 1)) ∧
      Nonempty ((altLucasCube n).induce S₁ ≃g altLucasCube (n - 2)) ∧
      Nonempty ((altLucasCube n).induce S₀₀ ≃g altLucasCube (n - 2)) ∧
      (∀ x ∈ S₀,
        (x ∈ S₀₀ → ∃! y ∈ S₁, (altLucasCube n).Adj x y) ∧
        (x ∉ S₀₀ → ∀ y ∈ S₁, ¬ (altLucasCube n).Adj x y)) ∧
      (∀ y ∈ S₁, ∃! x ∈ S₀₀, (altLucasCube n).Adj x y) := by
  intro i₀ i₁ S₀ S₁ S₀₀
  have hsplit := boolSplit_disjoint_union
    (fun x : {x : Fin n → Bool // IsAlternateLucasString x} ↦ x.1 i₀)
  have hne3 : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨0, (by omega : 1 ≤ n)⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hne1n : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, (by omega : 1 ≤ n)⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hmatch := fibSubsetHead_matching (by omega : 2 ≤ n)
    {x : Fin n → Bool | IsAlternateLucasString x}
    (fun _ hx ↦ hx.1) (fun _ hx ↦ isAlternateLucasString_update_false hx i₀)
    (fun x _ hx1 ↦ ⟨update_head_true_isFib (by omega) x.2.1 hx1, fun _ hboth ↦ by
      simp only [Function.update_of_ne hne3, Function.update_of_ne hne1n] at hboth
      exact x.2.2 (by omega) hboth⟩)
  rw [altLucasCube_def n, altLucasCube_def (n - 1), altLucasCube_def (n - 2)]
  refine ⟨hsplit.1, hsplit.2, fun _ hx ↦ hx.1, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, hmatch.1, hmatch.2⟩
  · exact tailCubeSliceIso n (by omega) {x | IsAlternateLucasString x} S₀
      (fun _ hx ↦ hx) (fun x _ ↦ projBoolVec_tail_isAltLucas (by omega) x.2)
      (fun y ↦ ⟨embedBoolVec_tail_false_isAltLucas (by omega) y.2, rfl⟩)
  · exact dropTwoCubeSliceIso n (by omega) true {x | IsAlternateLucasString x} S₁
      (fun _ hx ↦ hx) (fun x hx ↦ fib_second_false (by omega) x.2.1 hx)
      (fun x _ ↦ projBoolVec_dropTwo_isAltLucas hn x.2)
      (fun z ↦ ⟨embedBoolVec_dropTwo_isAltLucas hn true z.2, rfl⟩)
  · exact dropTwoCubeSliceIso n (by omega) false {x | IsAlternateLucasString x} S₀₀
      (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
      (fun x _ ↦ projBoolVec_dropTwo_isAltLucas hn x.2)
      (fun z ↦ ⟨embedBoolVec_dropTwo_isAltLucas hn false z.2, ⟨rfl, rfl⟩⟩)

end Decompositions

end Papers.arxiv_2210_13849
