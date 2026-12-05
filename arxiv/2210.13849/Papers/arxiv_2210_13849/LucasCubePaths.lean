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

public import Papers.arxiv_2210_13849.LucasCubePairs

/-!
# Enumeration of Diametral Paths in Lucas Cubes (`arXiv:2210.13849`, Section 4)

Formalizes the enumeration of diametral paths in Lucas cubes $\Lambda_n$ (`SimpleGraph.lucasCube n`)
and small-dimensional witnesses from Section 4 of Eğecioğlu, Saygı, and Saygı (*"Euler numbers and
diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*, `arXiv:2210.13849`,
lines 483–511), proved under standard Lean axioms:

1. **Even dimensions (`shortestPathCount_lucasCube_even`)**: for even $n \ge 2$ and diametral
   vertices $u, v$, $c(u, v; \Lambda_n) = \frac{n}{2} E_{n-1}$, proved via a bijection with
   `Equiv.Perm.circularDownUpPerms n` and `Equiv.Perm.card_circularDownUpPerms_two_mul`.
2. **Odd dimensions (`shortestPathCount_lucasCube_odd`)**: for odd $n \ge 2$ and diametral
   vertices $u, v$, $c(u, v; \Lambda_n) = E_{n-1}$, proved via cyclic shift symmetry and
   reduction to `shortestPathCount_fibonacciCube` in dimension $n - 1$.
3. **Unified formula (`shortestPathCount_lucasCube`)**: Theorem 2 for all $n \ge 2$.
4. **Non-vacuity and concrete witnesses (`nontrivial_lucasString`, `lucasCube_small_witnesses`)**:
   `[Nontrivial]` witnesses for `2 ≤ n` and exact evaluations at $n = 2, 3, 4$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph

/-! ### 1. Downward-Closed Helpers and Endpoint Lemmas -/

section DiametralPathCount

private lemma isDownwardClosedBoolSet_isLucasString (n : ℕ) :
    IsDownwardClosedBoolSet {x : Fin n → Bool | IsLucasString x} := by
  intro x hx y hy
  rw [Set.mem_ofPred_eq, isLucasString_iff_forall, isFibonacciString_iff_nat] at hx ⊢
  exact ⟨fun i hi hboth ↦ hx.1 i hi ⟨hy _ hboth.1, hy _ hboth.2⟩,
    fun hpos hboth ↦ hx.2 hpos ⟨hy _ hboth.1, hy _ hboth.2⟩⟩

private lemma isDownwardClosedBoolSet_isFibonacciString (n : ℕ) :
    IsDownwardClosedBoolSet {x : Fin n → Bool | IsFibonacciString x} := by
  intro x hx y hy
  rw [Set.mem_ofPred_eq, SimpleGraph.isFibonacciString_iff] at hx ⊢
  exact fun i hi hboth ↦ hx i hi ⟨hy _ hboth.1, hy _ hboth.2⟩

private lemma shortestPathCount_lucasCube_even_endpoints {m : ℕ} (hm : 1 ≤ m) :
    shortestPathCount (lucasCube (2 * m))
        (lucasDiamEvenU (2 * m))
        (lucasDiamEvenV (2 * m) (even_two_mul m)) =
      m * Nat.eulerZigzag (2 * m - 1) := by
  rw [lucasCube_def,
    shortestPathCount_induce_hypercubeGraph_eq_card
      (isDownwardClosedBoolSet_isLucasString (2 * m))]
  let u := lucasDiamEvenU (2 * m)
  let v := lucasDiamEvenV (2 * m) (even_two_mul m)
  have hdiff : ∀ i : Fin (2 * m), u.1 i ≠ v.1 i := fiboDiamU_ne_apply_fiboDiamV (2 * m)
  have hdist : hammingDist u.1 v.1 = 2 * m :=
    hammingDist_lucasDiamEvenU_lucasDiamEvenV (2 * m) (even_two_mul m)
  let e₁ : {i : Fin (2 * m) // u.1 i ≠ v.1 i} ≃ Fin (2 * m) := Equiv.subtypeUnivEquiv hdiff
  let e₂ : Fin (hammingDist u.1 v.1) ≃ Fin (2 * m) := finCongr hdist
  let e : ({i : Fin (2 * m) // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1)) ≃
      Equiv.Perm (Fin (2 * m)) :=
    Equiv.equivCongr e₁ e₂
  have he_val : ∀ (σ : {i : Fin (2 * m) // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1))
      (i : Fin (2 * m)), (e σ i).val = (σ ⟨i, hdiff i⟩).val := fun _ _ ↦ rfl
  have hiff : ∀ σ : {i : Fin (2 * m) // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1),
      (∀ t ≤ hammingDist u.1 v.1,
        geodesicStepVec u.1 v.1 σ t ∈ {x : Fin (2 * m) → Bool | IsLucasString x}) ↔
        e σ ∈ Equiv.Perm.circularDownUpPerms (2 * m) := by
    intro σ
    rw [Equiv.Perm.mem_circularDownUpPerms_iff, Equiv.Perm.isCircularDownUp_iff,
      Equiv.Perm.isDownUp_iff]
    simp only [Set.mem_ofPred_eq, isLucasString_iff_forall, isFibonacciString_iff_nat]
    have hsplit :
        (∀ t ≤ hammingDist u.1 v.1,
          (∀ j : ℕ, (hj : j + 1 < 2 * m) →
            ¬ (geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true ∧
              geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true)) ∧
          ∀ (hpos : 0 < 2 * m),
            ¬ (geodesicStepVec u.1 v.1 σ t ⟨0, hpos⟩ = true ∧
              geodesicStepVec u.1 v.1 σ t ⟨2 * m - 1, Nat.sub_lt hpos Nat.one_pos⟩ = true)) ↔
        (∀ (j : ℕ) (hj : j + 1 < 2 * m), ∀ t ≤ hammingDist u.1 v.1,
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨j, by omega⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨j + 1, hj⟩ = true)) ∧
        (∀ (hpos : 0 < 2 * m), ∀ t ≤ hammingDist u.1 v.1,
          ¬ (geodesicStepVec u.1 v.1 σ t ⟨0, hpos⟩ = true ∧
            geodesicStepVec u.1 v.1 σ t ⟨2 * m - 1, Nat.sub_lt hpos Nat.one_pos⟩ = true)) :=
      ⟨fun h ↦ ⟨fun j hj t ht ↦ (h t ht).1 j hj, fun hpos t ht ↦ (h t ht).2 hpos⟩,
        fun ⟨h1, h2⟩ t ht ↦ ⟨fun j hj ↦ h1 j hj t ht, fun hpos ↦ h2 hpos t ht⟩⟩
    rw [hsplit]
    refine and_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_)
      (forall_congr' fun hpos ↦ ?_)
    · by_cases hev : Even j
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
    · have hodd_last : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hu0 : u.1 ⟨0, hpos⟩ = false := fiboDiamU_apply_even Even.zero
      have hu_last : u.1 ⟨2 * m - 1, Nat.sub_lt hpos Nat.one_pos⟩ = true :=
        fiboDiamU_apply_odd hodd_last
      rw [forall_not_geodesicStepVec_both_true_iff σ (hdiff ⟨0, hpos⟩)
        (hdiff ⟨2 * m - 1, Nat.sub_lt hpos Nat.one_pos⟩) hu0 hu_last]
      simp only [Fin.lt_def, he_val]
  rw [Nat.card_congr (Equiv.subtypeEquiv e hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    Equiv.Perm.card_circularDownUpPerms_two_mul hm]

private lemma shortestPathCount_lucasCube_odd_base {n : ℕ} (hpos : 2 ≤ n) :
    shortestPathCount (lucasCube n) (lucasDiamOddBaseU n) (lucasDiamOddBaseV n) =
      Nat.eulerZigzag (n - 1) := by
  rw [lucasCube_def,
    shortestPathCount_induce_hypercubeGraph_eq_card (isDownwardClosedBoolSet_isLucasString n)]
  let u := lucasDiamOddBaseU n
  let v := lucasDiamOddBaseV n
  let u' := fiboDiamU (n - 1)
  let v' := fiboDiamV (n - 1)
  have hdiff_sub : ∀ {i : Fin n}, u.1 i ≠ v.1 i → i.val ≠ 0 := fun {i} hne hi0 ↦
    hne ((lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff i).mpr hi0)
  have hdiff_fib : ∀ j : Fin (n - 1), u'.1 j ≠ v'.1 j := fiboDiamU_ne_apply_fiboDiamV (n - 1)
  have hdist_u : hammingDist u.1 v.1 = n - 1 :=
    hammingDist_lucasDiamOddBaseU_lucasDiamOddBaseV (by omega)
  have hdist_u' : hammingDist u'.1 v'.1 = n - 1 := hammingDist_fiboDiamU_fiboDiamV (n - 1)
  let e₁ : {i : Fin n // u.1 i ≠ v.1 i} ≃ {j : Fin (n - 1) // u'.1 j ≠ v'.1 j} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨⟨i.val - 1, by have := hdiff_sub hi; omega⟩, hdiff_fib _⟩
      invFun := fun ⟨j, _⟩ ↦
        ⟨⟨j.val + 1, by omega⟩, fun heq ↦ by
          have h0 := (lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff ⟨j.val + 1, by omega⟩).mp heq
          dsimp only at h0
          omega⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by have := hdiff_sub hi; dsimp only; omega))
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }
  let e₂ : Fin (hammingDist u.1 v.1) ≃ Fin (hammingDist u'.1 v'.1) :=
    finCongr (hdist_u.trans hdist_u'.symm)
  let e : ({i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1)) ≃
      ({j : Fin (n - 1) // u'.1 j ≠ v'.1 j} ≃ Fin (hammingDist u'.1 v'.1)) :=
    Equiv.equivCongr e₁ e₂
  have hstep0 : ∀ (σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1)) (t : ℕ),
      geodesicStepVec u.1 v.1 σ t ⟨0, by omega⟩ = false := by
    intro σ t
    have hnot : ¬ (u.1 ⟨0, by omega⟩ ≠ v.1 ⟨0, by omega⟩) :=
      not_not.mpr ((lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff ⟨0, by omega⟩).mpr rfl)
    rw [geodesicStepVec_def, dite_eq_right hnot]
    simp [u]
  have hstep_succ : ∀ (σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1))
      (t : ℕ) (j : Fin (n - 1)),
      geodesicStepVec u.1 v.1 σ t ⟨j.val + 1, by omega⟩ =
        geodesicStepVec u'.1 v'.1 (e σ) t j := by
    intro σ t j
    have hij : u.1 ⟨j.val + 1, by omega⟩ ≠ v.1 ⟨j.val + 1, by omega⟩ := fun heq ↦ by
      have h0 := (lucasDiamOddBaseU_eq_lucasDiamOddBaseV_iff ⟨j.val + 1, by omega⟩).mp heq
      dsimp only at h0
      omega
    have he_val : (e σ ⟨j, hdiff_fib j⟩).val = (σ ⟨⟨j.val + 1, by omega⟩, hij⟩).val := rfl
    rw [geodesicStepVec_def, geodesicStepVec_def, dite_eq_left hij, dite_eq_left (hdiff_fib j),
      he_val, lucasDiamOddBaseU_succ, lucasDiamOddBaseV_succ]
  have hiff : ∀ σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1),
      (∀ t ≤ hammingDist u.1 v.1,
        geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsLucasString x}) ↔
        (∀ t ≤ hammingDist u'.1 v'.1,
          geodesicStepVec u'.1 v'.1 (e σ) t ∈ {x : Fin (n - 1) → Bool | IsFibonacciString x}) := by
    intro σ
    have hdist_eq : hammingDist u.1 v.1 = hammingDist u'.1 v'.1 := hdist_u.trans hdist_u'.symm
    constructor
    · intro h t ht
      have ht' := h t (ht.trans_eq hdist_eq.symm)
      rw [Set.mem_ofPred_eq, isLucasString_iff_forall, isFibonacciString_iff_nat] at ht'
      rw [Set.mem_ofPred_eq, isFibonacciString_iff_nat]
      intro j hj
      have h1 := ht'.1 (j + 1) (by omega)
      rwa [hstep_succ σ t ⟨j, by omega⟩, hstep_succ σ t ⟨j + 1, hj⟩] at h1
    · intro h t ht
      have ht' := h t (ht.trans_eq hdist_eq)
      rw [Set.mem_ofPred_eq, isFibonacciString_iff_nat] at ht'
      rw [Set.mem_ofPred_eq, isLucasString_iff_forall, isFibonacciString_iff_nat]
      refine ⟨fun i hi ↦ ?_, fun _ hboth ↦ ?_⟩
      · rcases i with _ | k
        · rw [hstep0 σ t]
          exact fun hboth ↦ Bool.noConfusion hboth.1
        · have h1 := ht' k (by omega)
          rwa [← hstep_succ σ t ⟨k, by omega⟩, ← hstep_succ σ t ⟨k + 1, by omega⟩] at h1
      · rw [hstep0 σ t] at hboth
        exact Bool.noConfusion hboth.1
  have hcard_eq := Nat.card_congr
    (Equiv.subtypeEquiv
      (p := fun σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1) ↦
        ∀ t ≤ hammingDist u.1 v.1,
          geodesicStepVec u.1 v.1 σ t ∈ {x : Fin n → Bool | IsLucasString x})
      (q := fun τ : {j : Fin (n - 1) // u'.1 j ≠ v'.1 j} ≃ Fin (hammingDist u'.1 v'.1) ↦
        ∀ t ≤ hammingDist u'.1 v'.1,
          geodesicStepVec u'.1 v'.1 τ t ∈ {x : Fin (n - 1) → Bool | IsFibonacciString x})
      e hiff)
  have hfib_eq := shortestPathCount_induce_hypercubeGraph_eq_card
    (isDownwardClosedBoolSet_isFibonacciString (n - 1)) u' v'
  rw [← fibonacciCube_def] at hfib_eq
  rw [hcard_eq, ← hfib_eq,
    shortestPathCount_fibonacciCube (by omega : 1 ≤ n - 1) (dist_fiboDiamU_fiboDiamV (n - 1))]

/-! ### 2. Theorem 2: Diametral Path Counts in `SimpleGraph.lucasCube n` -/

/-- For even `n ≥ 2` and any diametral pair `u, v` of `SimpleGraph.lucasCube n`, the number of
shortest paths from `u` to `v` equals `(n / 2) * Nat.eulerZigzag (n - 1)`. -/
theorem shortestPathCount_lucasCube_even {n : ℕ} (hpos : 2 ≤ n) (hn : Even n)
    {u v : {x : Fin n → Bool // IsLucasString x}}
    (hd : (lucasCube n).dist u v = (lucasCube n).diam) :
    shortestPathCount (lucasCube n) u v = (n / 2) * Nat.eulerZigzag (n - 1) := by
  have hpair : s(u, v) ∈ diametralPairs (lucasCube n) := by
    rw [mem_diametralPairs_iff, isDiametralPair_mk_of_finite]
    exact ⟨connected_lucasCube n, hd⟩
  rw [diametralPairs_lucasCube_even (by omega) hn, Set.mem_singleton_iff, Sym2.eq_iff] at hpair
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  have hm : 1 ≤ m := by omega
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact shortestPathCount_lucasCube_even_endpoints hm
  · rw [shortestPathCount_comm]
    exact shortestPathCount_lucasCube_even_endpoints hm

/-- For odd `n ≥ 2` (hence `3 ≤ n`) and any diametral pair `u, v` of `SimpleGraph.lucasCube n`,
the number of shortest paths from `u` to `v` equals `Nat.eulerZigzag (n - 1)`. -/
theorem shortestPathCount_lucasCube_odd {n : ℕ} (hpos : 2 ≤ n) (hn : Odd n)
    {u v : {x : Fin n → Bool // IsLucasString x}}
    (hd : (lucasCube n).dist u v = (lucasCube n).diam) :
    shortestPathCount (lucasCube n) u v = Nat.eulerZigzag (n - 1) := by
  let _ : NeZero n := ⟨by omega⟩
  have hpair : s(u, v) ∈ diametralPairs (lucasCube n) := by
    rw [mem_diametralPairs_iff, isDiametralPair_mk_of_finite]
    exact ⟨connected_lucasCube n, hd⟩
  rw [diametralPairs_lucasCube_odd hn, Set.mem_range] at hpair
  obtain ⟨k, hk⟩ := hpair
  have hiso := iso_shortestPathCount_eq (lucasCubeCyclicShiftIso n k)
    (lucasDiamOddBaseU n) (lucasDiamOddBaseV n)
  rw [lucasCubeCyclicShiftIso_apply, lucasCubeCyclicShiftIso_apply] at hiso
  rcases Sym2.eq_iff.mp hk.symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv, ← hiso]
    exact shortestPathCount_lucasCube_odd_base hpos
  · rw [hu, hv, shortestPathCount_comm, ← hiso]
    exact shortestPathCount_lucasCube_odd_base hpos

/-- For `n ≥ 2` and any diametral pair `u, v` of `SimpleGraph.lucasCube n`, the number of
shortest paths from `u` to `v` equals `(n / 2) * Nat.eulerZigzag (n - 1)` when `n` is even and
`Nat.eulerZigzag (n - 1)` when `n` is odd. -/
theorem shortestPathCount_lucasCube {n : ℕ} (hn : 2 ≤ n)
    {u v : {x : Fin n → Bool // IsLucasString x}}
    (hd : (lucasCube n).dist u v = (lucasCube n).diam) :
    shortestPathCount (lucasCube n) u v =
      if Even n then (n / 2) * Nat.eulerZigzag (n - 1) else Nat.eulerZigzag (n - 1) := by
  split_ifs with hev
  · exact shortestPathCount_lucasCube_even hn hev hd
  · exact shortestPathCount_lucasCube_odd hn (Nat.not_even_iff_odd.mp hev) hd

end DiametralPathCount

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section SmallInspections

/-- Non-vacuity (`[Nontrivial]`): for `2 ≤ n`, `{x : Fin n → Bool // IsLucasString x}` contains
at least two distinct vertices, witnessed by `00...0` and `10...0`. -/
theorem nontrivial_lucasString {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial {x : Fin n → Bool // IsLucasString x} := by
  let z0 : {x : Fin n → Bool // IsLucasString x} :=
    ⟨fun _ ↦ false, isLucasString_iff_forall.mpr
      ⟨isFibonacciString_iff_nat.mpr fun _ _ h ↦ Bool.noConfusion h.1,
        fun _ h ↦ Bool.noConfusion h.1⟩⟩
  let z1 : {x : Fin n → Bool // IsLucasString x} :=
    ⟨fun i ↦ decide (i.val = 0), by
      rw [isLucasString_iff_forall, isFibonacciString_iff_nat]
      refine ⟨fun i hi hboth ↦ ?_, fun _ hboth ↦ ?_⟩
      · have h2 : i + 1 = 0 := of_decide_eq_true hboth.2
        omega
      · have hlast : n - 1 = 0 := of_decide_eq_true hboth.2
        omega⟩
  refine ⟨⟨z0, z1, fun heq ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val heq) ⟨0, by omega⟩
  simp [z0, z1] at h0

/-- Small inspection: $c(u, v; \Lambda_2) = (2/2) E_1 = 1$. -/
theorem shortestPathCount_lucasCube_two :
    shortestPathCount (lucasCube 2)
        (lucasDiamEvenU 2) (lucasDiamEvenV 2 (by decide)) = 1 := by
  have hd : (lucasCube 2).dist (lucasDiamEvenU 2) (lucasDiamEvenV 2 (by decide)) =
      (lucasCube 2).diam := by
    rw [dist_lucasDiamEvenU_lucasDiamEvenV, diam_lucasCube (by decide)]
    decide
  rw [shortestPathCount_lucasCube_even (by decide) (by decide) hd]
  simp

/-- Small inspection: $c(u, v; \Lambda_3) = E_2 = 1$. -/
theorem shortestPathCount_lucasCube_three :
    shortestPathCount (lucasCube 3) (lucasDiamOddBaseU 3) (lucasDiamOddBaseV 3) = 1 := by
  have hd : (lucasCube 3).dist (lucasDiamOddBaseU 3) (lucasDiamOddBaseV 3) =
      (lucasCube 3).diam := by
    rw [dist_lucasDiamOddBaseU_lucasDiamOddBaseV (by decide), diam_lucasCube (by decide)]
    decide
  rw [shortestPathCount_lucasCube_odd (by decide) (by decide) hd]
  simp

/-- Small inspection: $\Lambda_3$ has `3` diametral pairs (and not `3 - 1 = 2`). -/
theorem ncard_diametralPairs_lucasCube_three :
    (diametralPairs (lucasCube 3)).ncard = 3 :=
  ncard_diametralPairs_lucasCube_odd (by decide) (by decide)

/-- Small inspection: $c(u, v; \Lambda_4) = (4/2) E_3 = 4$. -/
theorem shortestPathCount_lucasCube_four :
    shortestPathCount (lucasCube 4)
        (lucasDiamEvenU 4) (lucasDiamEvenV 4 (by decide)) = 4 := by
  have hd : (lucasCube 4).dist (lucasDiamEvenU 4) (lucasDiamEvenV 4 (by decide)) =
      (lucasCube 4).diam := by
    rw [dist_lucasDiamEvenU_lucasDiamEvenV, diam_lucasCube (by decide)]
    decide
  rw [shortestPathCount_lucasCube_even (by decide) (by decide) hd]
  simp

/-- Concrete positive and negative witnesses on the nontrivial carriers
`{x : Fin 2 → Bool // IsLucasString x}`, `{x : Fin 3 → Bool // IsLucasString x}`, and
`{x : Fin 4 → Bool // IsLucasString x}`: exact shortest-path counts `1`, `1`, and `4`,
`diametralPairs.ncard = 3` at `n = 3`, a non-diametral diagonal pair, and non-membership of `101`
in `{x : Fin 3 → Bool // IsLucasString x}`. -/
theorem lucasCube_small_witnesses :
    Nontrivial {x : Fin 2 → Bool // IsLucasString x} ∧
      Nontrivial {x : Fin 3 → Bool // IsLucasString x} ∧
      Nontrivial {x : Fin 4 → Bool // IsLucasString x} ∧
      shortestPathCount (lucasCube 2)
        ⟨![false, true], by decide⟩ ⟨![true, false], by decide⟩ = 1 ∧
      shortestPathCount (lucasCube 3)
        ⟨![false, false, true], by decide⟩ ⟨![false, true, false], by decide⟩ = 1 ∧
      (diametralPairs (lucasCube 3)).ncard = 3 ∧
      shortestPathCount (lucasCube 4)
        ⟨![false, true, false, true], by decide⟩ ⟨![true, false, true, false], by decide⟩ = 4 ∧
      ¬ IsDiametralPair (lucasCube 3) s(lucasDiamOddBaseU 3, lucasDiamOddBaseU 3) ∧
      ¬ IsLucasString ![true, false, true] := by
  have hu2 : (⟨![false, true], by decide⟩ : {x : Fin 2 → Bool // IsLucasString x}) =
      lucasDiamEvenU 2 := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hv2 : (⟨![true, false], by decide⟩ : {x : Fin 2 → Bool // IsLucasString x}) =
      lucasDiamEvenV 2 (by decide) := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hu3 : (⟨![false, false, true], by decide⟩ : {x : Fin 3 → Bool // IsLucasString x}) =
      lucasDiamOddBaseU 3 := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hv3 : (⟨![false, true, false], by decide⟩ : {x : Fin 3 → Bool // IsLucasString x}) =
      lucasDiamOddBaseV 3 := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hu4 : (⟨![false, true, false, true], by decide⟩ :
      {x : Fin 4 → Bool // IsLucasString x}) = lucasDiamEvenU 4 :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  have hv4 : (⟨![true, false, true, false], by decide⟩ :
      {x : Fin 4 → Bool // IsLucasString x}) = lucasDiamEvenV 4 (by decide) :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  refine ⟨nontrivial_lucasString (by decide), nontrivial_lucasString (by decide),
    nontrivial_lucasString (by decide), ?_, ?_, ncard_diametralPairs_lucasCube_three, ?_, ?_, ?_⟩
  · rw [hu2, hv2]; exact shortestPathCount_lucasCube_two
  · rw [hu3, hv3]; exact shortestPathCount_lucasCube_three
  · rw [hu4, hv4]; exact shortestPathCount_lucasCube_four
  · intro hdiag
    rw [isDiametralPair_mk_of_finite] at hdiag
    have hd := hdiag.2
    rw [dist_self, diam_lucasCube (by decide)] at hd
    exact absurd hd (by decide)
  · decide

end SmallInspections

end Papers.arxiv_2210_13849
