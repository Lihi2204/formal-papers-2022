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

public import Papers.arxiv_2210_13849.HypercubeGeodesics

/-!
# Diametral Paths in Fibonacci Cubes (`arXiv:2210.13849`, Section 3)

Formalizes Section 3 of Eğecioğlu, Saygı, and Saygı, *"Euler numbers and diametral paths in
Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*
(`main.tex`, lines 243–460):

1. **Canonical diametrically opposite endpoints and diameter**:
   `Papers.arxiv_2210_13849.fiboDiamU` ($0101\dots$) and `Papers.arxiv_2210_13849.fiboDiamV`
   ($1010\dots$) in `{x : Fin n → Bool // SimpleGraph.IsFibonacciString x}`, their coordinate parity
   and `List.ofFn` block-word characterizations matching $(01)^{n/2}$, $(01)^{(n-1)/2}0$,
   $(10)^{n/2}$, and $(10)^{(n-1)/2}1$, and `Papers.arxiv_2210_13849.diam_fibonacciCube`
   ($\mathrm{diam}(\Gamma_n) = n$).
2. **Unique diametral pair**: `Papers.arxiv_2210_13849.isDiametralPair_fibonacciCube_iff`,
   `Papers.arxiv_2210_13849.diametralPairs_fibonacciCube`,
   `Papers.arxiv_2210_13849.ncard_diametralPairs_fibonacciCube`, and the explicit even and odd
   length characterizations `Papers.arxiv_2210_13849.prop_fibo_max_distance_vertices_even` and
   `Papers.arxiv_2210_13849.prop_fibo_max_distance_vertices_odd`.
3. **Bijective enumeration of diametral paths**:
   `Papers.arxiv_2210_13849.shortestPathCount_fibonacciCube` and
   `Papers.arxiv_2210_13849.shortestPathCount_fibonacciCube_endpoints`, establishing
   $c(u, v; \Gamma_n) = E_n$ for all $n \ge 1$ and $d(u, v) = n$ via
   `Papers.arxiv_2210_13849.shortestPathCount_induce_hypercubeGraph_eq_card`,
   `Papers.arxiv_2210_13849.forall_not_geodesicStepVec_both_true_iff`, and
   `Equiv.Perm.card_downUpPerms_eq_eulerZigzag`.
4. **Small inspections and Table 1 witnesses**: exact values $E_1 = 1$, $E_2 = 1$, $E_3 = 2$,
   $E_4 = 5$, and $E_5 = 16$ (`shortestPathCount_fibonacciCube_one` through
   `shortestPathCount_fibonacciCube_five`), together with the concrete $n = 3$ Table 1 endpoints
   and a negative non-diametral check.

## Source correspondence

Corresponds to `main.tex` (Section 3, ):
* Line 246 ($\mathrm{diam}(\Gamma_n) = n$): `diam_fibonacciCube`.
* : `fiboDiamU`, `fiboDiamV`,
  `isDiametralPair_fibonacciCube_iff`, `diametralPairs_fibonacciCube`,
  `ncard_diametralPairs_fibonacciCube`, `prop_fibo_max_distance_vertices_even`,
  `prop_fibo_max_distance_vertices_odd`.
* Line 259 and : `shortestPathCount_fibonacciCube_one` through
  `shortestPathCount_fibonacciCube_five`, and `fibonacciCube_three_table_witness` (in the
  illustrative $n = 7$ example at lines 406–408 of `main.tex`, the prose swaps "0s" and "1s" above
  the marked entries, while Table 6 and the general bijection proof are
  consistent).
* : `shortestPathCount_fibonacciCube_endpoints`,
  `shortestPathCount_fibonacciCube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

/-! ### 1. Canonical Diametrically Opposite Endpoints and Diameter -/

section EndpointsAndDiameter

private lemma isDownwardClosedBoolSet_isFibonacciString (n : ℕ) :
    IsDownwardClosedBoolSet {x : Fin n → Bool | IsFibonacciString x} := by
  intro x hx y hy
  rw [Set.mem_ofPred_eq, SimpleGraph.isFibonacciString_iff] at hx ⊢
  exact fun i hi hboth ↦ hx i hi ⟨hy _ hboth.1, hy _ hboth.2⟩

/-- The canonical alternating Fibonacci string $u = 0101\dots$ of length `n`, having `false` at
even 0-based coordinates and `true` at odd 0-based coordinates. -/
def fiboDiamU (n : ℕ) : {x : Fin n → Bool // IsFibonacciString x} :=
  ⟨fun i ↦ decide (Odd i.val), isFibonacciString_iff_nat.mpr fun i _ hboth ↦ by
    have h1 : Odd i := of_decide_eq_true hboth.1
    have h2 : Odd (i + 1) := of_decide_eq_true hboth.2
    rw [Nat.odd_iff] at h1 h2
    omega⟩

/-- The canonical alternating Fibonacci string $v = 1010\dots$ of length `n`, having `true` at
even 0-based coordinates and `false` at odd 0-based coordinates. -/
def fiboDiamV (n : ℕ) : {x : Fin n → Bool // IsFibonacciString x} :=
  ⟨fun i ↦ decide (Even i.val), isFibonacciString_iff_nat.mpr fun i _ hboth ↦ by
    have h1 : Even i := of_decide_eq_true hboth.1
    have h2 : Even (i + 1) := of_decide_eq_true hboth.2
    rw [Nat.even_iff] at h1 h2
    omega⟩

/-- Definitional characterization of the underlying bitstring of `fiboDiamU`. -/
theorem fiboDiamU_def (n : ℕ) :
    (fiboDiamU n).1 = fun i : Fin n ↦ decide (Odd i.val) := rfl

/-- Definitional characterization of the underlying bitstring of `fiboDiamV`. -/
theorem fiboDiamV_def (n : ℕ) :
    (fiboDiamV n).1 = fun i : Fin n ↦ decide (Even i.val) := rfl

/-- Coordinate evaluation of `fiboDiamU`. -/
@[simp, grind =] theorem fiboDiamU_apply (n : ℕ) (i : Fin n) :
    (fiboDiamU n).1 i = decide (Odd i.val) := rfl

/-- Coordinate evaluation of `fiboDiamV`. -/
@[simp, grind =] theorem fiboDiamV_apply (n : ℕ) (i : Fin n) :
    (fiboDiamV n).1 i = decide (Even i.val) := rfl

/-- At an even 0-based coordinate, `fiboDiamU` takes value `false`. -/
theorem fiboDiamU_apply_even {n : ℕ} {i : Fin n} (hi : Even i.val) :
    (fiboDiamU n).1 i = false := by
  simp [Nat.not_odd_iff_even.mpr hi]

/-- At an odd 0-based coordinate, `fiboDiamU` takes value `true`. -/
theorem fiboDiamU_apply_odd {n : ℕ} {i : Fin n} (hi : Odd i.val) :
    (fiboDiamU n).1 i = true := by
  simp [hi]

/-- At an even 0-based coordinate, `fiboDiamV` takes value `true`. -/
theorem fiboDiamV_apply_even {n : ℕ} {i : Fin n} (hi : Even i.val) :
    (fiboDiamV n).1 i = true := by
  simp [hi]

/-- At an odd 0-based coordinate, `fiboDiamV` takes value `false`. -/
theorem fiboDiamV_apply_odd {n : ℕ} {i : Fin n} (hi : Odd i.val) :
    (fiboDiamV n).1 i = false := by
  simp [Nat.not_even_iff_odd.mpr hi]

/-- `fiboDiamV` is the hypercube antipode of `fiboDiamU`. -/
@[simp] theorem cubeAntipode_fiboDiamU (n : ℕ) :
    cubeAntipode (fiboDiamU n).1 = (fiboDiamV n).1 := by
  funext i
  rw [cubeAntipode_apply, fiboDiamU_apply, fiboDiamV_apply]
  by_cases hi : Even i.val
  · simp [hi, Nat.not_odd_iff_even.mpr hi]
  · have ho : Odd i.val := Nat.not_even_iff_odd.mp hi
    simp [hi, ho]

/-- `fiboDiamU` is the hypercube antipode of `fiboDiamV`. -/
@[simp] theorem cubeAntipode_fiboDiamV (n : ℕ) :
    cubeAntipode (fiboDiamV n).1 = (fiboDiamU n).1 := by
  rw [← cubeAntipode_fiboDiamU, cubeAntipode_cubeAntipode]

/-- `fiboDiamU` and `fiboDiamV` differ at every coordinate. -/
theorem fiboDiamU_ne_apply_fiboDiamV (n : ℕ) (i : Fin n) :
    (fiboDiamU n).1 i ≠ (fiboDiamV n).1 i := by
  rw [← cubeAntipode_fiboDiamU, cubeAntipode_apply]
  exact (Bool.not_ne_self _).symm

/-- For `1 ≤ n`, the two canonical endpoints `fiboDiamU n` and `fiboDiamV n` are distinct. -/
theorem fiboDiamU_ne_fiboDiamV {n : ℕ} (hn : 1 ≤ n) : fiboDiamU n ≠ fiboDiamV n :=
  fun heq ↦ fiboDiamU_ne_apply_fiboDiamV n ⟨0, hn⟩ (congrFun (congrArg Subtype.val heq) ⟨0, hn⟩)

/-- The Hamming distance between `fiboDiamU n` and `fiboDiamV n` equals `n`. -/
@[simp] theorem hammingDist_fiboDiamU_fiboDiamV (n : ℕ) :
    hammingDist (fiboDiamU n).1 (fiboDiamV n).1 = n := by
  rw [← dist_hypercubeGraph, ← cubeAntipode_fiboDiamU, dist_cubeAntipode]

/-- The shortest-path distance between `fiboDiamU n` and `fiboDiamV n` in `fibonacciCube n`
equals `n`. -/
theorem dist_fiboDiamU_fiboDiamV (n : ℕ) :
    (fibonacciCube n).dist (fiboDiamU n) (fiboDiamV n) = n := by
  rw [dist_fibonacciCube_eq_hammingDist, hammingDist_fiboDiamU_fiboDiamV]

private lemma length_flatten_replicate_pair {α : Type*} (a b : α) (m : ℕ) :
    (List.replicate m [a, b]).flatten.length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp [Nat.mul_succ]
    omega

private lemma getElem_flatten_replicate_pair {α : Type*} (a b : α) :
    ∀ (m i : ℕ) (hi : i < (List.replicate m [a, b]).flatten.length),
      (List.replicate m [a, b]).flatten[i] = if Even i then a else b
  | 0, i, hi => by simp at hi
  | m + 1, 0, _ => by simp [List.replicate_succ]
  | m + 1, 1, _ => by simp [List.replicate_succ]
  | m + 1, i + 2, hi => by
    have hi' : i < (List.replicate m [a, b]).flatten.length := by
      rw [length_flatten_replicate_pair] at hi ⊢
      omega
    simp only [List.replicate_succ, List.flatten_cons,
      List.getElem_append_right (by simp : ([a, b] : List α).length ≤ i + 2),
      List.length_cons, List.length_nil]
    have hidx : i + 2 - (0 + 1 + 1) = i := by omega
    simp only [hidx, getElem_flatten_replicate_pair a b m i hi', Nat.even_add]
    simp

/-- When `n` is even, `List.ofFn (fiboDiamU n).1` equals the repeated block $(01)^{n/2}$. -/
theorem list_ofFn_fiboDiamU_even {n : ℕ} (hn : Even n) :
    List.ofFn (fiboDiamU n).1 = (List.replicate (n / 2) [false, true]).flatten := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  have hm : 2 * m / 2 = m := by omega
  rw [hm]
  refine List.ext_getElem (by rw [List.length_ofFn, length_flatten_replicate_pair]) fun i h1 h2 ↦ ?_
  rw [List.getElem_ofFn, getElem_flatten_replicate_pair, fiboDiamU_apply]
  by_cases hi : Even i
  · simp [hi, Nat.not_odd_iff_even.mpr hi]
  · simp [hi, Nat.not_even_iff_odd.mp hi]

/-- When `n` is even, `List.ofFn (fiboDiamV n).1` equals the repeated block $(10)^{n/2}$. -/
theorem list_ofFn_fiboDiamV_even {n : ℕ} (hn : Even n) :
    List.ofFn (fiboDiamV n).1 = (List.replicate (n / 2) [true, false]).flatten := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  have hm : 2 * m / 2 = m := by omega
  rw [hm]
  refine List.ext_getElem (by rw [List.length_ofFn, length_flatten_replicate_pair]) fun i h1 h2 ↦ ?_
  rw [List.getElem_ofFn, getElem_flatten_replicate_pair, fiboDiamV_apply]
  by_cases hi : Even i <;> simp [hi]

/-- When `n` is odd, `List.ofFn (fiboDiamU n).1` equals $(01)^{(n-1)/2} 0$. -/
theorem list_ofFn_fiboDiamU_odd {n : ℕ} (hn : Odd n) :
    List.ofFn (fiboDiamU n).1 =
      (List.replicate ((n - 1) / 2) [false, true]).flatten ++ [false] := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · rw [List.length_ofFn, List.length_append, length_flatten_replicate_pair, List.length_singleton]
  · rw [List.getElem_ofFn, fiboDiamU_apply]
    have hlt : i < 2 * m + 1 := by simpa [List.length_ofFn] using h1
    by_cases him : i < 2 * m
    · have him' : i < (List.replicate m [false, true]).flatten.length := by
        rw [length_flatten_replicate_pair]; exact him
      rw [List.getElem_append_left him', getElem_flatten_replicate_pair]
      by_cases hi : Even i
      · simp [hi, Nat.not_odd_iff_even.mpr hi]
      · simp [hi, Nat.not_even_iff_odd.mp hi]
    · have him_eq : i = 2 * m := by omega
      subst him_eq
      have hge : (List.replicate m [false, true]).flatten.length ≤ 2 * m := by
        rw [length_flatten_replicate_pair]
      rw [List.getElem_append_right hge]
      simp [Nat.not_odd_iff_even.mpr (even_two_mul m)]

/-- When `n` is odd, `List.ofFn (fiboDiamV n).1` equals $(10)^{(n-1)/2} 1$. -/
theorem list_ofFn_fiboDiamV_odd {n : ℕ} (hn : Odd n) :
    List.ofFn (fiboDiamV n).1 =
      (List.replicate ((n - 1) / 2) [true, false]).flatten ++ [true] := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · rw [List.length_ofFn, List.length_append, length_flatten_replicate_pair, List.length_singleton]
  · rw [List.getElem_ofFn, fiboDiamV_apply]
    have hlt : i < 2 * m + 1 := by simpa [List.length_ofFn] using h1
    by_cases him : i < 2 * m
    · have him' : i < (List.replicate m [true, false]).flatten.length := by
        rw [length_flatten_replicate_pair]; exact him
      rw [List.getElem_append_left him', getElem_flatten_replicate_pair]
      by_cases hi : Even i <;> simp [hi]
    · have him_eq : i = 2 * m := by omega
      subst him_eq
      have hge : (List.replicate m [true, false]).flatten.length ≤ 2 * m := by
        rw [length_flatten_replicate_pair]
      rw [List.getElem_append_right hge]
      simp [even_two_mul m]

/-- The diameter of the $n$-dimensional Fibonacci cube `fibonacciCube n` is `n`. -/
@[simp] theorem diam_fibonacciCube (n : ℕ) : (fibonacciCube n).diam = n := by
  refine le_antisymm ?_ ?_
  · have hed : (fibonacciCube n).ediam ≤ (n : ENat) := by
      rw [ediam_le_iff]
      intro u v
      rw [← (connected_fibonacciCube n u v).coe_dist_eq_edist, dist_fibonacciCube_eq_hammingDist]
      exact_mod_cast
        (hammingDist_le_card_fintype (x := u.1) (y := v.1)).trans_eq (Fintype.card_fin n)
    have hne : (fibonacciCube n).ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed
    rw [← ENat.natCast_toNat hne] at hed
    exact_mod_cast hed
  · have hle := (connected_fibonacciCube n).dist_le_diam_of_finite (fiboDiamU n) (fiboDiamV n)
    rwa [dist_fiboDiamU_fiboDiamV] at hle

end EndpointsAndDiameter

/-! ### 2. Unique Pair of Diametrically Opposite Vertices (Proposition 1) -/

section UniqueDiametralPair

private lemma eq_fiboDiamU_or_fiboDiamV_of_cubeAntipode_mem {n : ℕ}
    {x y : {x : Fin n → Bool // IsFibonacciString x}} (hy : y.1 = cubeAntipode x.1) :
    (x = fiboDiamU n ∧ y = fiboDiamV n) ∨ (x = fiboDiamV n ∧ y = fiboDiamU n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    exact ⟨Subtype.ext (funext fun i ↦ i.elim0), Subtype.ext (funext fun i ↦ i.elim0)⟩
  · have hstep : ∀ (i : ℕ) (hi : i + 1 < n), x.1 ⟨i + 1, hi⟩ = !(x.1 ⟨i, by omega⟩) := by
      intro i hi
      have hx_adj := (isFibonacciString_iff_nat.mp x.2) i hi
      have hy_adj := (isFibonacciString_iff_nat.mp y.2) i hi
      rw [hy] at hy_adj
      simp only [cubeAntipode_apply] at hy_adj
      cases h0 : x.1 ⟨i, by omega⟩ <;> cases h1 : x.1 ⟨i + 1, hi⟩ <;> simp_all
    cases hx0 : x.1 ⟨0, hn⟩
    · left
      have hx_eq : x = fiboDiamU n := by
        apply Subtype.ext
        funext i
        rw [fiboDiamU_apply]
        obtain ⟨k, hk⟩ := i
        change x.1 ⟨k, hk⟩ = decide (Odd k)
        induction k with
        | zero => simp [hx0]
        | succ k ih =>
          rw [hstep k hk, ih (by omega)]
          cases hodd : decide (Odd k)
          · have hke : Even k := Nat.not_odd_iff_even.mp (of_decide_eq_false hodd)
            simp [hke.add_one]
          · have hko : Odd k := of_decide_eq_true hodd
            simp [Nat.not_odd_iff_even.mpr hko.add_one]
      refine ⟨hx_eq, Subtype.ext ?_⟩
      rw [hy, hx_eq, cubeAntipode_fiboDiamU]
    · right
      have hx_eq : x = fiboDiamV n := by
        apply Subtype.ext
        funext i
        rw [fiboDiamV_apply]
        obtain ⟨k, hk⟩ := i
        change x.1 ⟨k, hk⟩ = decide (Even k)
        induction k with
        | zero => simp [hx0, Even.zero]
        | succ k ih =>
          rw [hstep k hk, ih (by omega)]
          cases hev : decide (Even k)
          · have hko : Odd k := Nat.not_even_iff_odd.mp (of_decide_eq_false hev)
            simp [hko.add_one]
          · have hke : Even k := of_decide_eq_true hev
            simp [Nat.not_even_iff_odd.mpr hke.add_one]
      refine ⟨hx_eq, Subtype.ext ?_⟩
      rw [hy, hx_eq, cubeAntipode_fiboDiamV]

/-- Uniqueness of the diametral pair in `fibonacciCube n`: an unordered pair `p` of vertices in
`fibonacciCube n` is a diametral pair if and only if `p = s(fiboDiamU n, fiboDiamV n)`. -/
theorem isDiametralPair_fibonacciCube_iff (n : ℕ)
    (p : Sym2 {x : Fin n → Bool // IsFibonacciString x}) :
    IsDiametralPair (fibonacciCube n) p ↔ p = s(fiboDiamU n, fiboDiamV n) := by
  induction p using Sym2.ind with
  | _ x y =>
    rw [isDiametralPair_mk_of_finite, diam_fibonacciCube, dist_fibonacciCube_eq_hammingDist]
    refine ⟨fun ⟨_, hd⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have hdQ : (hypercubeGraph n).dist x.1 y.1 = n := by rw [dist_hypercubeGraph]; exact hd
      have hy : y.1 = cubeAntipode x.1 :=
        (dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode x.1 y.1).mp hdQ
      rcases eq_fiboDiamU_or_fiboDiamV_of_cubeAntipode_mem hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · refine ⟨connected_fibonacciCube n, ?_⟩
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hammingDist_fiboDiamU_fiboDiamV n
      · rw [hammingDist_comm]
        exact hammingDist_fiboDiamU_fiboDiamV n

/-- The set of diametral pairs in `fibonacciCube n` is the singleton
`{s(fiboDiamU n, fiboDiamV n)}`. -/
theorem diametralPairs_fibonacciCube (n : ℕ) :
    diametralPairs (fibonacciCube n) = {s(fiboDiamU n, fiboDiamV n)} := by
  ext p
  rw [mem_diametralPairs_iff, isDiametralPair_fibonacciCube_iff, Set.mem_singleton_iff]

/-- There is exactly `1` diametral pair of vertices in `fibonacciCube n`. -/
theorem ncard_diametralPairs_fibonacciCube (n : ℕ) :
    (diametralPairs (fibonacciCube n)).ncard = 1 := by
  rw [diametralPairs_fibonacciCube, Set.ncard_singleton]

/-- For even `n`, a pair `s(u, v)` in `fibonacciCube n` is diametral if and only if `{u, v}`
consists of the repeated alternating words $(01)^{n/2}$ and $(10)^{n/2}$. -/
theorem prop_fibo_max_distance_vertices_even {n : ℕ} (hn : Even n)
    (u v : {x : Fin n → Bool // IsFibonacciString x}) :
    IsDiametralPair (fibonacciCube n) s(u, v) ↔
      (List.ofFn u.1 = (List.replicate (n / 2) [false, true]).flatten ∧
          List.ofFn v.1 = (List.replicate (n / 2) [true, false]).flatten) ∨
        (List.ofFn u.1 = (List.replicate (n / 2) [true, false]).flatten ∧
          List.ofFn v.1 = (List.replicate (n / 2) [false, true]).flatten) := by
  rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨list_ofFn_fiboDiamU_even hn, list_ofFn_fiboDiamV_even hn⟩
    · exact Or.inr ⟨list_ofFn_fiboDiamV_even hn, list_ofFn_fiboDiamU_even hn⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · left
      exact ⟨Subtype.ext (List.ofFn_injective (hu.trans (list_ofFn_fiboDiamU_even hn).symm)),
        Subtype.ext (List.ofFn_injective (hv.trans (list_ofFn_fiboDiamV_even hn).symm))⟩
    · right
      exact ⟨Subtype.ext (List.ofFn_injective (hu.trans (list_ofFn_fiboDiamV_even hn).symm)),
        Subtype.ext (List.ofFn_injective (hv.trans (list_ofFn_fiboDiamU_even hn).symm))⟩

/-- For odd `n`, a pair `s(u, v)` in `fibonacciCube n` is diametral if and only if `{u, v}`
consists of the repeated alternating words $(01)^{(n-1)/2}0$ and $(10)^{(n-1)/2}1$. -/
theorem prop_fibo_max_distance_vertices_odd {n : ℕ} (hn : Odd n)
    (u v : {x : Fin n → Bool // IsFibonacciString x}) :
    IsDiametralPair (fibonacciCube n) s(u, v) ↔
      (List.ofFn u.1 = (List.replicate ((n - 1) / 2) [false, true]).flatten ++ [false] ∧
          List.ofFn v.1 = (List.replicate ((n - 1) / 2) [true, false]).flatten ++ [true]) ∨
        (List.ofFn u.1 = (List.replicate ((n - 1) / 2) [true, false]).flatten ++ [true] ∧
          List.ofFn v.1 = (List.replicate ((n - 1) / 2) [false, true]).flatten ++ [false]) := by
  rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨list_ofFn_fiboDiamU_odd hn, list_ofFn_fiboDiamV_odd hn⟩
    · exact Or.inr ⟨list_ofFn_fiboDiamV_odd hn, list_ofFn_fiboDiamU_odd hn⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · left
      exact ⟨Subtype.ext (List.ofFn_injective (hu.trans (list_ofFn_fiboDiamU_odd hn).symm)),
        Subtype.ext (List.ofFn_injective (hv.trans (list_ofFn_fiboDiamV_odd hn).symm))⟩
    · right
      exact ⟨Subtype.ext (List.ofFn_injective (hu.trans (list_ofFn_fiboDiamV_odd hn).symm)),
        Subtype.ext (List.ofFn_injective (hv.trans (list_ofFn_fiboDiamU_odd hn).symm))⟩

end UniqueDiametralPair

/-! ### 3. Bijective Enumeration of Diametral Paths (Theorem 1) -/

section DiametralPathCount

private lemma shortestPathCount_fibonacciCube_endpoints_all (n : ℕ) :
    shortestPathCount (fibonacciCube n) (fiboDiamU n) (fiboDiamV n) = Nat.eulerZigzag n := by
  rw [fibonacciCube_def,
    shortestPathCount_induce_hypercubeGraph_eq_card
      (isDownwardClosedBoolSet_isFibonacciString n)]
  let u := fiboDiamU n
  let v := fiboDiamV n
  have hdiff : ∀ i : Fin n, u.1 i ≠ v.1 i := fiboDiamU_ne_apply_fiboDiamV n
  have hdist : hammingDist u.1 v.1 = n := hammingDist_fiboDiamU_fiboDiamV n
  let e₁ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin n := Equiv.subtypeUnivEquiv hdiff
  let e₂ : Fin (hammingDist u.1 v.1) ≃ Fin n := finCongr hdist
  let e : ({i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1)) ≃ Equiv.Perm (Fin n) :=
    Equiv.equivCongr e₁ e₂
  have he_val : ∀ (σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1)) (i : Fin n),
      (e σ i).val = (σ ⟨i, hdiff i⟩).val := fun _ _ ↦ rfl
  have hiff : ∀ σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1),
      (∀ t ≤ hammingDist u.1 v.1,
        geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsFibonacciString x}) ↔
        e σ ∈ Equiv.Perm.downUpPerms n := by
    intro σ
    rw [Equiv.Perm.mem_downUpPerms_iff, Equiv.Perm.isDownUp_iff]
    simp only [Set.mem_ofPred_eq, isFibonacciString_iff_nat]
    have hswap :
        (∀ t ≤ hammingDist u.1 v.1, ∀ (j : ℕ) (hj : j + 1 < n),
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true)) ↔
          (∀ (j : ℕ) (hj : j + 1 < n), ∀ t ≤ hammingDist u.1 v.1,
            ¬ (geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true ∧
              geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true)) :=
      ⟨fun h j hj t ht ↦ h t ht j hj, fun h t ht j hj ↦ h j hj t ht⟩
    rw [hswap]
    refine forall_congr' fun j ↦ ?_
    refine forall_congr' fun hj ↦ ?_
    by_cases hev : Even j
    · simp only [hev, ↓reduceIte]
      have hu0 : u.1 ⟨j, by omega⟩ = false := fiboDiamU_apply_even hev
      have hu1 : u.1 ⟨j + 1, hj⟩ = true := fiboDiamU_apply_odd hev.add_one
      rw [forall_not_geodesicStepVec_both_true_iff σ (hdiff ⟨j, by omega⟩) (hdiff ⟨j + 1, hj⟩)
        hu0 hu1]
      simp only [Fin.lt_def, he_val]
    · simp only [hev, ↓reduceIte]
      have hodd : Odd j := Nat.not_even_iff_odd.mp hev
      have hu0 : u.1 ⟨j, by omega⟩ = true := fiboDiamU_apply_odd hodd
      have hu1 : u.1 ⟨j + 1, hj⟩ = false := fiboDiamU_apply_even hodd.add_one
      have hcomm : (∀ t ≤ hammingDist u.1 v.1,
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true)) ↔
          (∀ t ≤ hammingDist u.1 v.1,
            ¬ (geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true ∧
              geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true)) := by
        simp only [and_comm]
      rw [hcomm, forall_not_geodesicStepVec_both_true_iff σ (hdiff ⟨j + 1, hj⟩)
        (hdiff ⟨j, by omega⟩) hu1 hu0]
      simp only [Fin.lt_def, he_val]
  rw [Nat.card_congr (Equiv.subtypeEquiv e hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_downUpPerms_eq_eulerZigzag]

/-- For every `1 ≤ n`, the number of diametral paths from `fiboDiamU n` ($0101\dots$) to
`fiboDiamV n` ($1010\dots$) in `fibonacciCube n` equals `Nat.eulerZigzag n`. -/
theorem shortestPathCount_fibonacciCube_endpoints (n : ℕ) (hn : 1 ≤ n) :
    shortestPathCount (fibonacciCube n) (fiboDiamU n) (fiboDiamV n) = Nat.eulerZigzag n := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact shortestPathCount_fibonacciCube_endpoints_all (m + 1)

/-- For every `1 ≤ n` and every pair `u, v` of vertices in `fibonacciCube n` at distance `n`,
the number of shortest paths from `u` to `v` in `fibonacciCube n` equals `Nat.eulerZigzag n`. -/
theorem shortestPathCount_fibonacciCube {n : ℕ} (hn : 1 ≤ n)
    {u v : {x : Fin n → Bool // IsFibonacciString x}} (hd : (fibonacciCube n).dist u v = n) :
    shortestPathCount (fibonacciCube n) u v = Nat.eulerZigzag n := by
  have hpair : IsDiametralPair (fibonacciCube n) s(u, v) :=
    (isDiametralPair_mk_of_finite (fibonacciCube n) u v).mpr
      ⟨connected_fibonacciCube n, hd.trans (diam_fibonacciCube n).symm⟩
  have heq := (isDiametralPair_fibonacciCube_iff n s(u, v)).mp hpair
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact shortestPathCount_fibonacciCube_endpoints n hn
  · rw [shortestPathCount_comm]
    exact shortestPathCount_fibonacciCube_endpoints n hn

end DiametralPathCount

/-! ### 4. Small Inspections and Table 1 Witnesses -/

section SmallInspections

/-- Small inspection: $c(u, v; \Gamma_1) = E_1 = 1$. -/
theorem shortestPathCount_fibonacciCube_one :
    shortestPathCount (fibonacciCube 1) (fiboDiamU 1) (fiboDiamV 1) = 1 := by
  rw [shortestPathCount_fibonacciCube_endpoints 1 le_rfl, Nat.eulerZigzag_one]

/-- Small inspection: $c(u, v; \Gamma_2) = E_2 = 1$. -/
theorem shortestPathCount_fibonacciCube_two :
    shortestPathCount (fibonacciCube 2) (fiboDiamU 2) (fiboDiamV 2) = 1 := by
  rw [shortestPathCount_fibonacciCube_endpoints 2 (by decide), Nat.eulerZigzag_two]

/-- Small inspection: $c(u, v; \Gamma_3) = E_3 = 2$. -/
theorem shortestPathCount_fibonacciCube_three :
    shortestPathCount (fibonacciCube 3) (fiboDiamU 3) (fiboDiamV 3) = 2 := by
  rw [shortestPathCount_fibonacciCube_endpoints 3 (by decide), Nat.eulerZigzag_three]

/-- Small inspection: $c(u, v; \Gamma_4) = E_4 = 5$. -/
theorem shortestPathCount_fibonacciCube_four :
    shortestPathCount (fibonacciCube 4) (fiboDiamU 4) (fiboDiamV 4) = 5 := by
  rw [shortestPathCount_fibonacciCube_endpoints 4 (by decide), Nat.eulerZigzag_four]

/-- Small inspection: $c(u, v; \Gamma_5) = E_5 = 16$. -/
theorem shortestPathCount_fibonacciCube_five :
    shortestPathCount (fibonacciCube 5) (fiboDiamU 5) (fiboDiamV 5) = 16 := by
  rw [shortestPathCount_fibonacciCube_endpoints 5 (by decide), Nat.eulerZigzag_five]

/-- Non-vacuity (`[Nontrivial]`): for `1 ≤ n`, `{x : Fin n → Bool // IsFibonacciString x}` has
at least two distinct vertices, witnessed by `fiboDiamU n` and `fiboDiamV n`. -/
theorem nontrivial_fibonacciString {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial {x : Fin n → Bool // IsFibonacciString x} :=
  ⟨⟨fiboDiamU n, fiboDiamV n, fiboDiamU_ne_fiboDiamV hn⟩⟩

/-- Concrete `n = 3` positive and negative witnesses on the nontrivial carrier
`{x : Fin 3 → Bool // IsFibonacciString x}`: `010` and `101` form a diametral pair with
`shortestPathCount = 2`, whereas `(010, 010)` is not a diametral pair. -/
theorem fibonacciCube_three_table_witness :
    Nontrivial {x : Fin 3 → Bool // IsFibonacciString x} ∧
      IsDiametralPair (fibonacciCube 3)
        s(⟨![false, true, false], by decide⟩, ⟨![true, false, true], by decide⟩) ∧
      shortestPathCount (fibonacciCube 3)
        ⟨![false, true, false], by decide⟩ ⟨![true, false, true], by decide⟩ = 2 ∧
      ¬ IsDiametralPair (fibonacciCube 3) s(fiboDiamU 3, fiboDiamU 3) := by
  have hu : (⟨![false, true, false], by decide⟩ :
      {x : Fin 3 → Bool // IsFibonacciString x}) = fiboDiamU 3 :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hv : (⟨![true, false, true], by decide⟩ :
      {x : Fin 3 → Bool // IsFibonacciString x}) = fiboDiamV 3 :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  refine ⟨nontrivial_fibonacciString (by decide), ?_, ?_, ?_⟩
  · rw [hu, hv, isDiametralPair_fibonacciCube_iff]
  · rw [hu, hv]; exact shortestPathCount_fibonacciCube_three
  · rw [isDiametralPair_fibonacciCube_iff, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact fiboDiamU_ne_fiboDiamV (by decide) h

end SmallInspections

end Papers.arxiv_2210_13849
