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

public import Papers.arxiv_2210_13849.FibonacciCubes

/-!
# Diametral Pairs and Diameter of Lucas Cubes (`arXiv:2210.13849`, Section 4)

Formalizes cyclic shift automorphisms (`lucasShift`, `lucasCubeCyclicShiftIso`), canonical
diametral endpoints (`lucasDiamEvenU`, `lucasDiamEvenV`, `lucasDiamOddBaseU`, `lucasDiamOddBaseV`),
the diameter formula `diam_lucasCube`, and the classification and enumeration of diametral pairs
(`diametralPairs_lucasCube_even`, `diametralPairs_lucasCube_odd`, `ncard_diametralPairs_lucasCube`,
`ncard_diametralPairs_lucasCube_odd_ne_sub_one`) of Lucas cubes $\Lambda_n$
(`SimpleGraph.lucasCube n`) from Section 4 of Eğecioğlu, Saygı, and Saygı (*"Euler numbers and
diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*, `arXiv:2210.13849`,
lines 462–481).

## Formalization Notes

None. Remark 1 notes a typographical error in Munarini, Cippo, and Zagaglia Salvi (2001,
Proposition 1), where the number of diametral pairs of $\Lambda_n$ for odd $n$ is misstated as
$n - 1$ instead of $n$; our formalization establishes `ncard = n`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

/-! ### 1. Cyclic Characterization and Shift Automorphisms -/

section CyclicShift

private lemma fin_add_one_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1 : Fin n).val = (i.val + 1) % n := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- For positive `n` (via `[NeZero n]`), a bitstring `x : Fin n → Bool` satisfies
`SimpleGraph.IsLucasString x` if and only if no cyclically adjacent coordinates `i` and `i + 1`
in `Fin n` are both `true`. -/
theorem isLucasString_iff_cyclic {n : ℕ} [NeZero n] {x : Fin n → Bool} :
    IsLucasString x ↔ ∀ i : Fin n, ¬ (x i = true ∧ x (i + 1) = true) := by
  have hpos : 0 < n := NeZero.pos n
  rw [isLucasString_iff_forall, isFibonacciString_iff_nat]
  constructor
  · rintro ⟨hf, hl⟩ i
    by_cases hi : i.val + 1 < n
    · have hi1 : i + 1 = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by rw [fin_add_one_val, Nat.mod_eq_of_lt hi])
      rw [hi1]
      exact hf i.val hi
    · have hilast : i.val = n - 1 := by omega
      have hi0 : i = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext hilast
      have hi1 : i + 1 = ⟨0, hpos⟩ :=
        Fin.ext (by rw [fin_add_one_val, hilast, show n - 1 + 1 = n by omega, Nat.mod_self])
      rw [hi1, hi0, and_comm]
      exact hl hpos
  · intro hcyc
    refine ⟨fun i hi ↦ ?_, fun _ hboth ↦ ?_⟩
    · have hi1 : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ :=
        Fin.ext (by rw [fin_add_one_val, Nat.mod_eq_of_lt hi])
      have h := hcyc ⟨i, by omega⟩
      rwa [hi1] at h
    · have h0 : (⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin n) + 1 = ⟨0, hpos⟩ :=
        Fin.ext (by rw [fin_add_one_val, show n - 1 + 1 = n by omega, Nat.mod_self])
      have h := hcyc ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
      rw [h0, and_comm] at h
      exact h hboth

/-- Cyclic right shift of a Lucas string `x : {x : Fin n → Bool // IsLucasString x}` by
`k : Fin n` (assuming `[NeZero n]`), mapping coordinate `i` to `x.1 (i - k)`. -/
def lucasShift {n : ℕ} [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) : {x : Fin n → Bool // IsLucasString x} :=
  ⟨fun i ↦ x.1 (i - k), isLucasString_iff_cyclic.mpr fun i ↦ by
    have hcyc := isLucasString_iff_cyclic.mp x.2 (i - k)
    have hshift : (i + 1) - k = (i - k) + 1 := add_sub_right_comm i 1 k
    rwa [hshift]⟩

/-- Definitional expansion of `lucasShift`. -/
theorem lucasShift_def {n : ℕ} [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    (lucasShift k x).1 = fun i ↦ x.1 (i - k) := rfl

/-- Coordinate evaluation of `lucasShift`. -/
@[simp, grind =] theorem lucasShift_apply {n : ℕ} [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) (i : Fin n) :
    (lucasShift k x).1 i = x.1 (i - k) := rfl

/-- Shifting by `0` fixes every Lucas string. -/
@[simp] theorem lucasShift_zero {n : ℕ} [NeZero n]
    (x : {x : Fin n → Bool // IsLucasString x}) :
    lucasShift 0 x = x :=
  Subtype.ext (funext fun i ↦ by simp [sub_zero])

/-- Composition of cyclic shifts adds the shift offsets. -/
theorem lucasShift_add {n : ℕ} [NeZero n] (k₁ k₂ : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    lucasShift (k₁ + k₂) x = lucasShift k₁ (lucasShift k₂ x) :=
  Subtype.ext (funext fun i ↦ by simp [sub_sub, add_comm k₁ k₂])

/-- Cyclic right shift by `k : Fin n` as a graph automorphism of `SimpleGraph.lucasCube n` (for
`[NeZero n]`). -/
def lucasCubeCyclicShiftIso (n : ℕ) [NeZero n] (k : Fin n) : lucasCube n ≃g lucasCube n where
  toFun := lucasShift k
  invFun := lucasShift (-k)
  left_inv x := by rw [← lucasShift_add, neg_add_cancel, lucasShift_zero]
  right_inv x := by rw [← lucasShift_add, add_neg_cancel, lucasShift_zero]
  map_rel_iff' {x y} := by
    change (lucasCube n).Adj (lucasShift k x) (lucasShift k y) ↔ (lucasCube n).Adj x y
    simp only [lucasCube_adj, hypercubeGraph_adj, lucasShift_apply]
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨i - k, hne, fun j hj ↦ ?_⟩
      have hjk : j + k ≠ i := fun h ↦ hj (eq_sub_of_add_eq h)
      simpa using heq (j + k) hjk
    · rintro ⟨i, hne, heq⟩
      refine ⟨i + k, by simpa using hne, fun j hj ↦ ?_⟩
      have hjk : j - k ≠ i := fun h ↦ hj (eq_add_of_sub_eq h)
      exact heq (j - k) hjk

/-- Definitional expansion of `lucasCubeCyclicShiftIso`. -/
theorem lucasCubeCyclicShiftIso_def (n : ℕ) [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    lucasCubeCyclicShiftIso n k x = lucasShift k x := rfl

/-- Evaluation of `lucasCubeCyclicShiftIso`. -/
@[simp, grind =] theorem lucasCubeCyclicShiftIso_apply (n : ℕ) [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    lucasCubeCyclicShiftIso n k x = lucasShift k x := rfl

/-- Evaluation of `(lucasCubeCyclicShiftIso n k).symm`. -/
@[simp, grind =] theorem lucasCubeCyclicShiftIso_symm_apply (n : ℕ) [NeZero n] (k : Fin n)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    (lucasCubeCyclicShiftIso n k).symm x = lucasShift (-k) x := rfl

end CyclicShift

/-! ### 2. Canonical Endpoints and Diameter of `SimpleGraph.lucasCube n` -/

section EndpointsAndDiameter

/-- The canonical alternating Lucas string $u = 0101\dots$ (for even `n`, $(01)^{n/2}$) with
underlying vector `(fiboDiamU n).1`. -/
def lucasDiamEvenU (n : ℕ) : {x : Fin n → Bool // IsLucasString x} :=
  ⟨(fiboDiamU n).1, isLucasString_iff_forall.mpr ⟨(fiboDiamU n).2, fun hpos hboth ↦ by
    have h0 := fiboDiamU_apply_even (n := n) (i := ⟨0, hpos⟩) Even.zero
    rw [h0] at hboth
    exact Bool.noConfusion hboth.1⟩⟩

/-- For `Even n`, the canonical Lucas string $v = (10)^{n/2}$ with underlying vector
`(fiboDiamV n).1`. -/
def lucasDiamEvenV (n : ℕ) (hn : Even n) : {x : Fin n → Bool // IsLucasString x} :=
  ⟨(fiboDiamV n).1, isLucasString_iff_forall.mpr ⟨(fiboDiamV n).2, fun hpos hboth ↦ by
    obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    have hlast := fiboDiamV_apply_odd (n := 2 * m) (i := ⟨2 * m - 1, Nat.sub_lt hpos Nat.one_pos⟩)
      hodd
    rw [hlast] at hboth
    exact Bool.noConfusion hboth.2⟩⟩

/-- Definitional characterization of the underlying bitstring of `lucasDiamEvenU`. -/
theorem lucasDiamEvenU_def (n : ℕ) :
    (lucasDiamEvenU n).1 = (fiboDiamU n).1 := rfl

/-- Definitional characterization of the underlying bitstring of `lucasDiamEvenV`. -/
theorem lucasDiamEvenV_def (n : ℕ) (hn : Even n) :
    (lucasDiamEvenV n hn).1 = (fiboDiamV n).1 := rfl

/-- Coordinate evaluation of `lucasDiamEvenU`. -/
@[simp, grind =] theorem lucasDiamEvenU_apply (n : ℕ) (i : Fin n) :
    (lucasDiamEvenU n).1 i = decide (Odd i.val) := rfl

/-- Coordinate evaluation of `lucasDiamEvenV`. -/
@[simp, grind =] theorem lucasDiamEvenV_apply (n : ℕ) (hn : Even n) (i : Fin n) :
    (lucasDiamEvenV n hn).1 i = decide (Even i.val) := rfl

/-- The Hamming distance between `lucasDiamEvenU n` and `lucasDiamEvenV n hn` equals `n`. -/
@[simp] theorem hammingDist_lucasDiamEvenU_lucasDiamEvenV (n : ℕ) (hn : Even n) :
    hammingDist (lucasDiamEvenU n).1 (lucasDiamEvenV n hn).1 = n :=
  hammingDist_fiboDiamU_fiboDiamV n

/-- The distance between `lucasDiamEvenU n` and `lucasDiamEvenV n hn` in
`SimpleGraph.lucasCube n` is `n`. -/
theorem dist_lucasDiamEvenU_lucasDiamEvenV (n : ℕ) (hn : Even n) :
    (lucasCube n).dist (lucasDiamEvenU n) (lucasDiamEvenV n hn) = n := by
  rw [dist_lucasCube_eq_hammingDist, hammingDist_lucasDiamEvenU_lucasDiamEvenV]

/-- For `Even n`, `List.ofFn (lucasDiamEvenU n).1` equals $(01)^{n/2}$. -/
theorem list_ofFn_lucasDiamEvenU {n : ℕ} (hn : Even n) :
    List.ofFn (lucasDiamEvenU n).1 = (List.replicate (n / 2) [false, true]).flatten :=
  list_ofFn_fiboDiamU_even hn

/-- For `Even n`, `List.ofFn (lucasDiamEvenV n hn).1` equals $(10)^{n/2}$. -/
theorem list_ofFn_lucasDiamEvenV {n : ℕ} (hn : Even n) :
    List.ofFn (lucasDiamEvenV n hn).1 = (List.replicate (n / 2) [true, false]).flatten :=
  list_ofFn_fiboDiamV_even hn

/-- The base odd-length diametral Lucas string $0(01)^{(n-1)/2}$, having `false` at coordinate `0`
and `decide (Even i.val)` at `i.val > 0`. -/
def lucasDiamOddBaseU (n : ℕ) : {x : Fin n → Bool // IsLucasString x} :=
  ⟨fun i ↦ if i.val = 0 then false else decide (Even i.val),
    isLucasString_iff_forall.mpr ⟨isFibonacciString_iff_nat.mpr fun i _ hboth ↦ by
      rcases i with _ | k
      · simp at hboth
      · have h1 : Even (k + 1) := of_decide_eq_true hboth.1
        have h2 : Even (k + 2) := of_decide_eq_true hboth.2
        rw [Nat.even_iff] at h1 h2
        omega,
      fun _ hboth ↦ by simp at hboth⟩⟩

/-- The base odd-length diametral Lucas string $0(10)^{(n-1)/2}$, having `false` at coordinate `0`
and `decide (Odd i.val)` at `i.val > 0`. -/
def lucasDiamOddBaseV (n : ℕ) : {x : Fin n → Bool // IsLucasString x} :=
  ⟨fun i ↦ if i.val = 0 then false else decide (Odd i.val),
    isLucasString_iff_forall.mpr ⟨isFibonacciString_iff_nat.mpr fun i _ hboth ↦ by
      rcases i with _ | k
      · simp at hboth
      · have h1 : Odd (k + 1) := of_decide_eq_true hboth.1
        have h2 : Odd (k + 2) := of_decide_eq_true hboth.2
        rw [Nat.odd_iff] at h1 h2
        omega,
      fun _ hboth ↦ by simp at hboth⟩⟩

/-- Definitional characterization of the underlying bitstring of `lucasDiamOddBaseU`. -/
theorem lucasDiamOddBaseU_def (n : ℕ) :
    (lucasDiamOddBaseU n).1 = fun i : Fin n ↦ if i.val = 0 then false else decide (Even i.val) :=
  rfl

/-- Definitional characterization of the underlying bitstring of `lucasDiamOddBaseV`. -/
theorem lucasDiamOddBaseV_def (n : ℕ) :
    (lucasDiamOddBaseV n).1 = fun i : Fin n ↦ if i.val = 0 then false else decide (Odd i.val) :=
  rfl

/-- Coordinate evaluation of `lucasDiamOddBaseU`. -/
@[simp, grind =] theorem lucasDiamOddBaseU_apply (n : ℕ) (i : Fin n) :
    (lucasDiamOddBaseU n).1 i = if i.val = 0 then false else decide (Even i.val) := rfl

/-- Coordinate evaluation of `lucasDiamOddBaseV`. -/
@[simp, grind =] theorem lucasDiamOddBaseV_apply (n : ℕ) (i : Fin n) :
    (lucasDiamOddBaseV n).1 i = if i.val = 0 then false else decide (Odd i.val) := rfl

/-- Shifting the index of `lucasDiamOddBaseU n` by `1` recovers `fiboDiamU (n - 1)`. -/
theorem lucasDiamOddBaseU_succ (n : ℕ) (j : Fin (n - 1)) :
    (lucasDiamOddBaseU n).1 ⟨j.val + 1, by omega⟩ = (fiboDiamU (n - 1)).1 j := by
  simp [Nat.even_add_one]

/-- Shifting the index of `lucasDiamOddBaseV n` by `1` recovers `fiboDiamV (n - 1)`. -/
theorem lucasDiamOddBaseV_succ (n : ℕ) (j : Fin (n - 1)) :
    (lucasDiamOddBaseV n).1 ⟨j.val + 1, by omega⟩ = (fiboDiamV (n - 1)).1 j := by
  simp [Nat.odd_add_one]

/-- `lucasDiamOddBaseU n` and `lucasDiamOddBaseV n` agree at coordinate `i` if and only if
`i.val = 0`. -/
theorem lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff {n : ℕ} (i : Fin n) :
    (lucasDiamOddBaseU n).1 i = (lucasDiamOddBaseV n).1 i ↔ i.val = 0 := by
  simp only [lucasDiamOddBaseU_apply, lucasDiamOddBaseV_apply]
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte, iff_false]
    by_cases hev : Even i.val
    · simp [hev, Nat.not_odd_iff_even.mpr hev]
    · simp [hev, Nat.not_even_iff_odd.mp hev]

/-- For `1 ≤ n`, `hammingDist (lucasDiamOddBaseU n).1 (lucasDiamOddBaseV n).1 = n - 1`. -/
theorem hammingDist_lucasDiamOddBaseU_lucasDiamOddBaseV {n : ℕ} (hn : 1 ≤ n) :
    hammingDist (lucasDiamOddBaseU n).1 (lucasDiamOddBaseV n).1 = n - 1 := by
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦
          (lucasDiamOddBaseU n).1 i ≠ (lucasDiamOddBaseV n).1 i) =
        Finset.univ.erase ⟨0, hn⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
    exact not_congr (lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff i)
  rw [hammingDist, hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- For `1 ≤ n`, the distance between `lucasDiamOddBaseU n` and `lucasDiamOddBaseV n` in
`SimpleGraph.lucasCube n` is `n - 1`. -/
theorem dist_lucasDiamOddBaseU_lucasDiamOddBaseV {n : ℕ} (hn : 1 ≤ n) :
    (lucasCube n).dist (lucasDiamOddBaseU n) (lucasDiamOddBaseV n) = n - 1 := by
  rw [dist_lucasCube_eq_hammingDist, hammingDist_lucasDiamOddBaseU_lucasDiamOddBaseV hn]

/-- For `Odd n`, `List.ofFn (lucasDiamOddBaseU n).1` equals $0(01)^{(n-1)/2}$. -/
theorem list_ofFn_lucasDiamOddBaseU {n : ℕ} (hn : Odd n) :
    List.ofFn (lucasDiamOddBaseU n).1 =
      false :: (List.replicate ((n - 1) / 2) [false, true]).flatten := by
  obtain ⟨m, rfl⟩ := hn
  have h0 : (lucasDiamOddBaseU (2 * m + 1)).1 0 = false := by simp
  have htail : (fun j : Fin (2 * m) ↦ (lucasDiamOddBaseU (2 * m + 1)).1 j.succ) =
      (fiboDiamU (2 * m)).1 := by
    funext j
    exact lucasDiamOddBaseU_succ (2 * m + 1) j
  rw [List.ofFn_succ, h0, htail, list_ofFn_fiboDiamU_even (even_two_mul m)]
  simp

/-- For `Odd n`, `List.ofFn (lucasDiamOddBaseV n).1` equals $0(10)^{(n-1)/2}$. -/
theorem list_ofFn_lucasDiamOddBaseV {n : ℕ} (hn : Odd n) :
    List.ofFn (lucasDiamOddBaseV n).1 =
      false :: (List.replicate ((n - 1) / 2) [true, false]).flatten := by
  obtain ⟨m, rfl⟩ := hn
  have h0 : (lucasDiamOddBaseV (2 * m + 1)).1 0 = false := by simp
  have htail : (fun j : Fin (2 * m) ↦ (lucasDiamOddBaseV (2 * m + 1)).1 j.succ) =
      (fiboDiamV (2 * m)).1 := by
    funext j
    exact lucasDiamOddBaseV_succ (2 * m + 1) j
  rw [List.ofFn_succ, h0, htail, list_ofFn_fiboDiamV_even (even_two_mul m)]
  simp

private lemma lucasCube_hammingDist_lt_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    (u v : {x : Fin n → Bool // IsLucasString x}) : hammingDist u.1 v.1 ≤ n - 1 := by
  have hle : hammingDist u.1 v.1 ≤ n :=
    (hammingDist_le_card_fintype (x := u.1) (y := v.1)).trans_eq (Fintype.card_fin n)
  by_contra hnot
  have hdist : hammingDist u.1 v.1 = n := by omega
  let u' : {x : Fin n → Bool // IsFibonacciString x} := ⟨u.1, u.2.isFibonacciString⟩
  let v' : {x : Fin n → Bool // IsFibonacciString x} := ⟨v.1, v.2.isFibonacciString⟩
  have hpair : IsDiametralPair (fibonacciCube n) s(u', v') :=
    (isDiametralPair_mk_of_finite (fibonacciCube n) u' v').mpr
      ⟨connected_fibonacciCube n, by
        rw [dist_fibonacciCube_eq_hammingDist, diam_fibonacciCube]; exact hdist⟩
  rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff] at hpair
  have hev_last : Even (n - 1) := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m, by omega⟩
  have hfail : ∀ w : {x : Fin n → Bool // IsLucasString x},
      (⟨w.1, w.2.isFibonacciString⟩ : {x : Fin n → Bool // IsFibonacciString x}) ≠
        fiboDiamV n := by
    intro w heq
    have hw : w.1 = (fiboDiamV n).1 := congrArg Subtype.val heq
    have h0 : w.1 ⟨0, hn⟩ = true := by rw [hw]; exact fiboDiamV_apply_even Even.zero
    have hlast : w.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = true := by
      rw [hw]; exact fiboDiamV_apply_even hev_last
    exact (isLucasString_iff_forall.mp w.2).2 hn ⟨h0, hlast⟩
  rcases hpair with ⟨_, hv⟩ | ⟨hu, _⟩
  · exact hfail v hv
  · exact hfail u hu

/-- For `1 ≤ n`, the diameter of `SimpleGraph.lucasCube n` is `n` if `n` is even and `n - 1` if
`n` is odd. -/
theorem diam_lucasCube {n : ℕ} (hn : 1 ≤ n) :
    (lucasCube n).diam = if Even n then n else n - 1 := by
  split_ifs with hev
  · refine le_antisymm ?_ ?_
    · have hed : (lucasCube n).ediam ≤ (n : ENat) := by
        rw [ediam_le_iff]
        intro u v
        rw [← (connected_lucasCube n u v).coe_dist_eq_edist, dist_lucasCube_eq_hammingDist]
        exact_mod_cast
          (hammingDist_le_card_fintype (x := u.1) (y := v.1)).trans_eq (Fintype.card_fin n)
      have hne : (lucasCube n).ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed
      rw [← ENat.natCast_toNat hne] at hed
      exact_mod_cast hed
    · have hle := (connected_lucasCube n).dist_le_diam_of_finite
        (lucasDiamEvenU n) (lucasDiamEvenV n hev)
      rwa [dist_lucasDiamEvenU_lucasDiamEvenV] at hle
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    refine le_antisymm ?_ ?_
    · have hed : (lucasCube n).ediam ≤ ((n - 1 : ℕ) : ENat) := by
        rw [ediam_le_iff]
        intro u v
        rw [← (connected_lucasCube n u v).coe_dist_eq_edist, dist_lucasCube_eq_hammingDist]
        exact_mod_cast lucasCube_hammingDist_lt_of_odd hn hodd u v
      have hne : (lucasCube n).ediam ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (n - 1)) hed
      rw [← ENat.natCast_toNat hne] at hed
      exact_mod_cast hed
    · have hle := (connected_lucasCube n).dist_le_diam_of_finite
        (lucasDiamOddBaseU n) (lucasDiamOddBaseV n)
      rwa [dist_lucasDiamOddBaseU_lucasDiamOddBaseV hn] at hle

end EndpointsAndDiameter

/-! ### 3. Diametrically Opposite Pairs -/

section DiametralPairs

/-- For `1 ≤ n` even, `{s(lucasDiamEvenU n, lucasDiamEvenV n hn)}` is the unique diametral
pair of `SimpleGraph.lucasCube n`. -/
theorem diametralPairs_lucasCube_even {n : ℕ} (hpos : 1 ≤ n) (hn : Even n) :
    diametralPairs (lucasCube n) = {s(lucasDiamEvenU n, lucasDiamEvenV n hn)} := by
  ext p
  induction p using Sym2.ind with
  | _ u v =>
    rw [mem_diametralPairs_iff, isDiametralPair_mk_of_finite, Set.mem_singleton_iff,
      diam_lucasCube hpos, ite_eq_left_iff.mpr fun h ↦ False.elim (h hn),
      dist_lucasCube_eq_hammingDist]
    constructor
    · rintro ⟨_, hd⟩
      let u' : {x : Fin n → Bool // IsFibonacciString x} := ⟨u.1, u.2.isFibonacciString⟩
      let v' : {x : Fin n → Bool // IsFibonacciString x} := ⟨v.1, v.2.isFibonacciString⟩
      have hpair : IsDiametralPair (fibonacciCube n) s(u', v') :=
        (isDiametralPair_mk_of_finite (fibonacciCube n) u' v').mpr
          ⟨connected_fibonacciCube n, by
            rw [dist_fibonacciCube_eq_hammingDist, diam_fibonacciCube]; exact hd⟩
      rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff] at hpair
      rw [Sym2.eq_iff]
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl
          ⟨Subtype.ext (congrArg (Subtype.val : {x : Fin n → Bool // IsFibonacciString x} → _) hu),
           Subtype.ext (congrArg (Subtype.val : {x : Fin n → Bool // IsFibonacciString x} → _) hv)⟩
      · exact Or.inr
          ⟨Subtype.ext (congrArg (Subtype.val : {x : Fin n → Bool // IsFibonacciString x} → _) hu),
           Subtype.ext (congrArg (Subtype.val : {x : Fin n → Bool // IsFibonacciString x} → _) hv)⟩
    · intro hp
      refine ⟨connected_lucasCube n, ?_⟩
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hammingDist_lucasDiamEvenU_lucasDiamEvenV n hn
      · rw [hammingDist_comm]
        exact hammingDist_lucasDiamEvenU_lucasDiamEvenV n hn

/-- For `1 ≤ n` even, `SimpleGraph.lucasCube n` has exactly `1` diametral pair. -/
theorem ncard_diametralPairs_lucasCube_even {n : ℕ} (hpos : 1 ≤ n) (hn : Even n) :
    (diametralPairs (lucasCube n)).ncard = 1 := by
  rw [diametralPairs_lucasCube_even hpos hn, Set.ncard_singleton]

private lemma lucasShift_oddBase_eq_iff {n : ℕ} [NeZero n] (k i : Fin n) :
    (lucasShift k (lucasDiamOddBaseU n)).1 i = (lucasShift k (lucasDiamOddBaseV n)).1 i ↔
      i = k := by
  rw [lucasShift_apply, lucasShift_apply, lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff]
  constructor
  · intro h
    exact eq_of_sub_eq_zero (Fin.ext h)
  · rintro rfl
    simp

private lemma lucasShift_oddBase_pair_injective {n : ℕ} [NeZero n] :
    Function.Injective (fun k : Fin n ↦
      s(lucasShift k (lucasDiamOddBaseU n), lucasShift k (lucasDiamOddBaseV n))) := by
  intro k₁ k₂ heq
  have hagree :
      (lucasShift k₁ (lucasDiamOddBaseU n)).1 k₁ = (lucasShift k₁ (lucasDiamOddBaseV n)).1 k₁ :=
    (lucasShift_oddBase_eq_iff k₁ k₁).mpr rfl
  rw [← lucasShift_oddBase_eq_iff k₂ k₁]
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv]; exact hagree
  · rw [← hu, ← hv]; exact hagree.symm

private lemma eq_of_head_eq_tail_eq {n : ℕ} [NeZero n]
    {x y : {x : Fin n → Bool // IsLucasString x}} (h0 : x.1 0 = y.1 0)
    (htail : ∀ j : Fin (n - 1), x.1 ⟨j.val + 1, by omega⟩ = y.1 ⟨j.val + 1, by omega⟩) :
    x = y := by
  apply Subtype.ext
  funext i
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · exact (Fin.ext (hi0.trans (Fin.val_zero n).symm) : i = 0) ▸ h0
  · have hi : i = ⟨(⟨i.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact hi ▸ htail ⟨i.val - 1, by omega⟩

private lemma lucas_odd_pair_ge_three {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {x y : {x : Fin n → Bool // IsLucasString x}} {k : Fin n}
    (hk_iff : ∀ i : Fin n, x.1 i = y.1 i ↔ i = k) :
    s(x, y) = s(lucasShift k (lucasDiamOddBaseU n), lucasShift k (lucasDiamOddBaseV n)) := by
  have hxk_false : x.1 k = false := by
    by_contra hxk
    have hxk_t : x.1 k = true := Bool.eq_true_of_not_eq_false hxk
    have hyk_t : y.1 k = true := ((hk_iff k).mpr rfl).symm.trans hxk_t
    have hx1_f : x.1 (k + 1) = false := by
      cases hx1 : x.1 (k + 1)
      · rfl
      · exact (isLucasString_iff_cyclic.mp x.2 k ⟨hxk_t, hx1⟩).elim
    have hy1_f : y.1 (k + 1) = false := by
      cases hy1 : y.1 (k + 1)
      · rfl
      · exact (isLucasString_iff_cyclic.mp y.2 k ⟨hyk_t, hy1⟩).elim
    have hk1 : k + 1 = k := (hk_iff (k + 1)).mp (hx1_f.trans hy1_f.symm)
    have h10 : (1 : Fin n) = 0 := add_left_cancel (hk1.trans (add_zero k).symm)
    have hval := congrArg Fin.val h10
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hyk_false : y.1 k = false := ((hk_iff k).mpr rfl).symm.trans hxk_false
  let x' := lucasShift (-k) x
  let y' := lucasShift (-k) y
  have hx'0 : x'.1 0 = false := by simpa [x'] using hxk_false
  have hy'0 : y'.1 0 = false := by simpa [y'] using hyk_false
  have hdiff_tail : ∀ j : Fin (n - 1), x'.1 ⟨j.val + 1, by omega⟩ ≠
      y'.1 ⟨j.val + 1, by omega⟩ := fun j heq ↦ by
    have hj_eq : (⟨j.val + 1, by omega⟩ : Fin n) - (-k) = k := (hk_iff _).mp heq
    have hj0 : (⟨j.val + 1, by omega⟩ : Fin n) = 0 := by
      rw [sub_neg_eq_add] at hj_eq
      exact add_right_cancel (hj_eq.trans (zero_add k).symm)
    have hval := congrArg Fin.val hj0
    rw [Fin.val_zero] at hval
    dsimp only at hval
    omega
  let xTail : {x : Fin (n - 1) → Bool // IsFibonacciString x} :=
    ⟨fun j ↦ x'.1 ⟨j.val + 1, by omega⟩,
      fun i hi ↦ x'.2.1 ⟨i.val + 1, by omega⟩ (by dsimp only; omega)⟩
  let yTail : {x : Fin (n - 1) → Bool // IsFibonacciString x} :=
    ⟨fun j ↦ y'.1 ⟨j.val + 1, by omega⟩,
      fun i hi ↦ y'.2.1 ⟨i.val + 1, by omega⟩ (by dsimp only; omega)⟩
  have hdist_tail :
      (fibonacciCube (n - 1)).dist xTail yTail = (fibonacciCube (n - 1)).diam := by
    rw [dist_fibonacciCube_eq_hammingDist, diam_fibonacciCube, hammingDist]
    have hfilter : (Finset.univ.filter fun j : Fin (n - 1) ↦ xTail.1 j ≠ yTail.1 j) =
        Finset.univ := Finset.filter_true_of_mem fun j _ ↦ hdiff_tail j
    rw [hfilter, Finset.card_fin]
  have hpair_tail : IsDiametralPair (fibonacciCube (n - 1)) s(xTail, yTail) :=
    (isDiametralPair_mk_of_finite (fibonacciCube (n - 1)) xTail yTail).mpr
      ⟨connected_fibonacciCube (n - 1), hdist_tail⟩
  rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff] at hpair_tail
  have hshift_back : ∀ z : {x : Fin n → Bool // IsLucasString x},
      lucasShift k (lucasShift (-k) z) = z :=
    fun z ↦ by rw [← lucasShift_add, add_neg_cancel, lucasShift_zero]
  rcases hpair_tail with ⟨hx_t, hy_t⟩ | ⟨hx_t, hy_t⟩
  · have hx_eq := eq_of_head_eq_tail_eq (x := x') (y := lucasDiamOddBaseU n) (by simp [hx'0])
      fun j ↦ by rw [lucasDiamOddBaseU_succ]; exact congrFun (congrArg Subtype.val hx_t) j
    have hy_eq := eq_of_head_eq_tail_eq (x := y') (y := lucasDiamOddBaseV n) (by simp [hy'0])
      fun j ↦ by rw [lucasDiamOddBaseV_succ]; exact congrFun (congrArg Subtype.val hy_t) j
    have hx_s : x = lucasShift k (lucasDiamOddBaseU n) := by
      rw [← hshift_back x]; exact congrArg (lucasShift k) hx_eq
    have hy_s : y = lucasShift k (lucasDiamOddBaseV n) := by
      rw [← hshift_back y]; exact congrArg (lucasShift k) hy_eq
    rw [hx_s, hy_s]
  · have hx_eq := eq_of_head_eq_tail_eq (x := x') (y := lucasDiamOddBaseV n) (by simp [hx'0])
      fun j ↦ by rw [lucasDiamOddBaseV_succ]; exact congrFun (congrArg Subtype.val hx_t) j
    have hy_eq := eq_of_head_eq_tail_eq (x := y') (y := lucasDiamOddBaseU n) (by simp [hy'0])
      fun j ↦ by rw [lucasDiamOddBaseU_succ]; exact congrFun (congrArg Subtype.val hy_t) j
    have hx_s : x = lucasShift k (lucasDiamOddBaseV n) := by
      rw [← hshift_back x]; exact congrArg (lucasShift k) hx_eq
    have hy_s : y = lucasShift k (lucasDiamOddBaseU n) := by
      rw [← hshift_back y]; exact congrArg (lucasShift k) hy_eq
    rw [hx_s, hy_s, Sym2.eq_swap]

/-- For odd `n` (`[NeZero n]`), the diametral pairs of `SimpleGraph.lucasCube n` are precisely
the `n` cyclic shifts `s(lucasShift k (lucasDiamOddBaseU n), lucasShift k (lucasDiamOddBaseV n))`
for `k : Fin n`. -/
theorem diametralPairs_lucasCube_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    diametralPairs (lucasCube n) =
      Set.range (fun k : Fin n ↦
        s(lucasShift k (lucasDiamOddBaseU n), lucasShift k (lucasDiamOddBaseV n))) := by
  have hpos : 1 ≤ n := NeZero.pos n
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    rw [mem_diametralPairs_iff, Set.mem_range]
    constructor
    · intro hpair
      rw [isDiametralPair_mk_of_finite, diam_lucasCube hpos,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        dist_lucasCube_eq_hammingDist] at hpair
      rcases hpair with ⟨_, hd⟩
      have hcard_eq :
          (Finset.univ.filter fun i : Fin n ↦ x.1 i = y.1 i).card = 1 := by
        have hcompl : (Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ y.1 i)ᶜ =
            Finset.univ.filter fun i : Fin n ↦ x.1 i = y.1 i := by
          ext i; simp
        rw [← hcompl, Finset.card_compl, Fintype.card_fin]
        change n - hammingDist x.1 y.1 = 1
        omega
      obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard_eq
      have hk_iff : ∀ i : Fin n, x.1 i = y.1 i ↔ i = k := fun i ↦ by
        have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ x.1 j = y.1 j) ↔
            i ∈ ({k} : Finset _) := by rw [hk_eq]
        simpa using hi
      refine ⟨k, ?_⟩
      rcases Nat.eq_or_lt_of_le hpos with hn1 | hn1
      · have hn_eq : n = 1 := hn1.symm
        subst hn_eq
        have hx0 : x.1 0 = false := by
          have hcyc := isLucasString_iff_cyclic.mp x.2 0
          cases hx : x.1 0 <;> [rfl; exact (hcyc ⟨hx, by simpa using hx⟩).elim]
        have hy0 : y.1 0 = false := by
          have hcyc := isLucasString_iff_cyclic.mp y.2 0
          cases hy : y.1 0 <;> [rfl; exact (hcyc ⟨hy, by simpa using hy⟩).elim]
        have hx_eq : x = lucasShift k (lucasDiamOddBaseU 1) := Subtype.ext <| funext fun i ↦ by
          fin_cases i; simp [hx0]
        have hy_eq : y = lucasShift k (lucasDiamOddBaseV 1) := Subtype.ext <| funext fun i ↦ by
          fin_cases i; simp [hy0]
        rw [hx_eq, hy_eq]
      · have hn3 : 3 ≤ n := by
          obtain ⟨m, rfl⟩ := hn
          omega
        exact (lucas_odd_pair_ge_three hn3 hk_iff).symm
    · rintro ⟨k, hk⟩
      have hmap : s(lucasShift k (lucasDiamOddBaseU n), lucasShift k (lucasDiamOddBaseV n)) =
          s(lucasDiamOddBaseU n, lucasDiamOddBaseV n).map (lucasCubeCyclicShiftIso n k) := rfl
      rw [← hk, hmap, iso_isDiametralPair_iff, isDiametralPair_mk_of_finite, diam_lucasCube hpos,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
      exact ⟨connected_lucasCube n, dist_lucasDiamOddBaseU_lucasDiamOddBaseV hpos⟩

/-- For `1 ≤ n` odd, `SimpleGraph.lucasCube n` has exactly `n` diametral pairs. -/
theorem ncard_diametralPairs_lucasCube_odd {n : ℕ} (hpos : 1 ≤ n) (hn : Odd n) :
    (diametralPairs (lucasCube n)).ncard = n := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hpos⟩
  rw [diametralPairs_lucasCube_odd hn, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofInjective _ (lucasShift_oddBase_pair_injective (n := n))).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `1 ≤ n`, the number of diametral pairs of `SimpleGraph.lucasCube n` is `1` if `n` is
even and `n` if `n` is odd. -/
theorem ncard_diametralPairs_lucasCube {n : ℕ} (hn : 1 ≤ n) :
    (diametralPairs (lucasCube n)).ncard = if Even n then 1 else n := by
  split_ifs with hev
  · exact ncard_diametralPairs_lucasCube_even hn hev
  · exact ncard_diametralPairs_lucasCube_odd hn (Nat.not_even_iff_odd.mp hev)

/-- For odd `1 ≤ n`, the number of diametral pairs of `SimpleGraph.lucasCube n` equals `n` (and
not `n - 1`). -/
theorem ncard_diametralPairs_lucasCube_odd_ne_sub_one {n : ℕ} (hpos : 1 ≤ n) (hn : Odd n) :
    (diametralPairs (lucasCube n)).ncard = n ∧ (diametralPairs (lucasCube n)).ncard ≠ n - 1 := by
  have hcard := ncard_diametralPairs_lucasCube_odd hpos hn
  exact ⟨hcard, by rw [hcard]; omega⟩

end DiametralPairs

end Papers.arxiv_2210_13849
