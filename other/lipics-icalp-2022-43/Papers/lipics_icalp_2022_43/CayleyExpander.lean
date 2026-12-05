module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Dor Minzer, Shir Peleg, Aaron
   Potechin, and Amnon Ta-Shma, "Expander Random Walks: The General Case and Limitations",
   lipics-icalp-2022-43, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_43.WalkFramework
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean-Eigenvector Expanders and Explicit Hypercube Cayley Expanders

This module formalizes Section 4 of the paper:
- **Claim 8** (`claim8_iteratedWalkOp_boolean_eigenvector`): exact closed form for alternating
  applications of `P` and powers of `G.walk` when `P` corresponds to a $\pm 1$ eigenvector `v₂`
  of eigenvalue $\lambda$.
- **Definition 9** (`deltaOdd`): sum of the odd-indexed (1-based; even-indexed 0-based)
  consecutive gaps of $S \subseteq [t]$.
- **Corollary 10** (`corollary10_walkExpect_chi_eq`): exact formula
  $\mathbf{E}[\chi_S(\mathrm{RW}_{G, \mathrm{val}_2})] = \lambda^{\Delta_{\mathrm{odd}}(S)}$
  for even $|S|$ and $0$ for odd $|S|$.
- **Explicit simple Boolean-cube Cayley expander** (`hypercubeExpander m` for $m \ge 2$):
  a loopless, simple Cayley graph on $\mathbb{Z}_2^{m+1}$ whose spectral expansion equals
  $\lambda_m = \frac{m}{2^{m+1} - m - 2}$ and is attained by the balanced $\pm 1$ character
  $x \mapsto \mathrm{signVal}(x_0)$, together with density `exists_hypercubeExpander` showing
  $\lambda / 2 \le \lambda_m \le \lambda$ for every $\lambda \in (0, 1]$.
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap Cslib.Probability.PMF
open scoped BigOperators

/-! ### Claim 8, Definition 9, and Corollary 10 -/

section BooleanEigenvector

/-- Sum of entries at even 0-based positions (`0, 2, 4, …`) of a list, corresponding to the
1-based odd-indexed gap sum $\Delta_1 + \Delta_3 + \cdots$. -/
@[expose] def sumEvenPos : List ℕ → ℕ
  | [] => 0
  | [d] => d
  | d :: _ :: ds => d + sumEvenPos ds

theorem sumEvenPos_nil : sumEvenPos [] = 0 := rfl
theorem sumEvenPos_singleton (d : ℕ) : sumEvenPos [d] = d := rfl
theorem sumEvenPos_cons_cons (d e : ℕ) (ds : List ℕ) :
    sumEvenPos (d :: e :: ds) = d + sumEvenPos ds := rfl

/-- Sum of entries at odd 0-based positions (`1, 3, 5, …`) of a list. -/
private def sumOddPos : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: d :: ds => d + sumOddPos ds

/-- **Definition 9**: $\Delta_{\mathrm{odd}}(S) = \sum_{j=0}^{\lfloor |S|/2 \rfloor - 1}
(s_{2j+1} - s_{2j})$, the sum of alternating (1-based odd-indexed) consecutive gaps of `S`. -/
@[expose] def deltaOdd {t : ℕ} (S : Finset (Fin t)) : ℕ :=
  sumEvenPos (gapList S)

theorem deltaOdd_eq_sumEvenPos {t : ℕ} (S : Finset (Fin t)) :
    deltaOdd S = sumEvenPos (gapList S) := rfl

theorem deltaOdd_empty (t : ℕ) : deltaOdd (∅ : Finset (Fin t)) = 0 := by
  rw [deltaOdd_eq_sumEvenPos, gapList_empty, sumEvenPos_nil]

private lemma sumEvenPos_append_even : ∀ (l₁ l₂ : List ℕ), Even l₁.length →
    sumEvenPos (l₁ ++ l₂) = sumEvenPos l₁ + sumEvenPos l₂
  | [], l₂, _ => by simp [sumEvenPos]
  | [_], _, h => by simp at h
  | a :: b :: rest, l₂, h => by
    have h' : Even rest.length := by
      simp only [List.length_cons] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r - 1, by omega⟩
    simp only [List.cons_append, sumEvenPos, sumEvenPos_append_even rest l₂ h']
    omega

private lemma sumEvenPos_reverse_odd : ∀ (l : List ℕ), Odd l.length →
    sumEvenPos l.reverse = sumEvenPos l
  | [], h => by simp at h
  | [d], _ => by simp [sumEvenPos]
  | a :: b :: rest, h => by
    have hrest : Odd rest.length := by
      simp only [List.length_cons] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r - 1, by omega⟩
    have hrev_odd : Odd rest.reverse.length := by simpa using hrest
    have hrev_b_even : Even (rest.reverse ++ [b]).length := by
      obtain ⟨r, hr⟩ := hrev_odd
      exact ⟨r + 1, by simp [hr]; omega⟩
    have h1 : (a :: b :: rest).reverse = (rest.reverse ++ [b]) ++ [a] := by simp
    rw [h1, sumEvenPos_append_even _ _ hrev_b_even]
    have h2 : sumEvenPos (rest.reverse ++ [b]) = sumEvenPos rest.reverse := by
      have hgen : ∀ (u : List ℕ), Odd u.length → sumEvenPos (u ++ [b]) = sumEvenPos u := by
        intro u
        induction u using List.twoStepInduction with
        | nil => intro hu; simp at hu
        | singleton x => intro _; simp [sumEvenPos]
        | cons_cons x y zs ih =>
          intro hu
          have hzs : Odd zs.length := by
            simp only [List.length_cons] at hu
            obtain ⟨r, hr⟩ := hu; exact ⟨r - 1, by omega⟩
          simp only [List.cons_append, sumEvenPos, ih hzs]
      exact hgen rest.reverse hrev_odd
    rw [h2, sumEvenPos_reverse_odd rest hrest]
    simp only [sumEvenPos]
    omega

private lemma walk_pow_eigen {V D : Type*} [Fintype D]
    (G : RotationMap V D) {g : V → ℝ} {lam : ℝ} (heig : G.walk g = fun v => lam * g v) :
    ∀ (d : ℕ) (v : V), (G.walk ^ d) g v = lam ^ d * g v
  | 0, v => by simp
  | d + 1, v => by
    rw [pow_succ', mul_apply_eq_comp]
    have ih : (G.walk ^ d) g = lam ^ d • g := funext fun w => walk_pow_eigen G heig d w
    rw [ih, map_smul, Pi.smul_apply, smul_eq_mul, heig, pow_succ]
    ring

/-- **Claim 8** (left-to-right product order `ds.reverse`): let `G` be a regular graph with
a $\pm 1$ eigenvector `v₂ = signVal ∘ val` of eigenvalue $\lambda$. Then for any gap list `ds`:
- if `ds.length` is odd (i.e. $k = \text{length} + 1$ is even),
  `iteratedWalkOp G (signVal ∘ val) ds.reverse 1 = λ^(sumEvenPos ds) • 1`;
- if `ds.length` is even (i.e. $k$ is odd),
  `iteratedWalkOp G (signVal ∘ val) ds.reverse 1 = λ^(sumEvenPos ds) • (signVal ∘ val)`. -/
theorem claim8_iteratedWalkOp_boolean_eigenvector {V D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    (ds : List ℕ) :
    iteratedWalkOp G (fun v => signVal (val v)) ds.reverse (fun _ => 1) =
      if Odd ds.length then fun _ => lam ^ sumEvenPos ds
      else fun v => lam ^ sumEvenPos ds * signVal (val v) := by
  let g : V → ℝ := fun v => signVal (val v)
  have hg2 : ∀ v, g v * g v = 1 := fun v => by simp only [g]; cases val v <;> norm_num
  -- Prove simultaneously for arbitrary list `l` by induction on `l` (building from right to left)
  have haux : ∀ l : List ℕ,
      iteratedWalkOp G g l (fun _ => 1) =
        if Odd l.length then fun _ => lam ^ sumEvenPos l.reverse
        else fun v => lam ^ sumEvenPos l.reverse * g v := by
    intro l
    induction l with
    | nil =>
      funext v
      simp [iteratedWalkOp_nil, sumEvenPos]
    | cons d rest ih =>
      funext v
      rw [iteratedWalkOp_cons, ih]
      by_cases hodd : Odd rest.length
      · have heven : ¬ Odd (d :: rest).length := by
          obtain ⟨r, hr⟩ := hodd
          rw [List.length_cons, hr, Nat.not_odd_iff_even]
          exact ⟨r + 1, by omega⟩
        rw [ite_eq_left hodd, ite_eq_right heven, walk_pow_const]
        have hsum : sumEvenPos (d :: rest).reverse = sumEvenPos rest.reverse := by
          rw [List.reverse_cons]
          have hgen : ∀ u : List ℕ, Odd u.length → sumEvenPos (u ++ [d]) = sumEvenPos u := by
            intro u
            induction u using List.twoStepInduction with
            | nil => intro hu; simp at hu
            | singleton x => intro _; simp [sumEvenPos]
            | cons_cons x y zs ihu =>
              intro hu
              have hzs : Odd zs.length := by
                simp only [List.length_cons] at hu
                obtain ⟨r, hr⟩ := hu; exact ⟨r - 1, by omega⟩
              simp only [List.cons_append, sumEvenPos, ihu hzs]
          exact hgen rest.reverse (by simpa using hodd)
        rw [hsum]
        ring
      · have heven_rest : Even rest.length := Nat.not_odd_iff_even.mp hodd
        have hodd_cons : Odd (d :: rest).length := by
          obtain ⟨r, hr⟩ := heven_rest
          exact ⟨r, by simp [hr]; omega⟩
        rw [ite_eq_right hodd, ite_eq_left hodd_cons]
        have hsmul : (fun w => lam ^ sumEvenPos rest.reverse * g w) =
            (lam ^ sumEvenPos rest.reverse) • g := rfl
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, walk_pow_eigen G heig d v]
        have hsum : sumEvenPos (d :: rest).reverse = sumEvenPos rest.reverse + d := by
          rw [List.reverse_cons,
            sumEvenPos_append_even rest.reverse [d] (by simpa using heven_rest)]
          simp [sumEvenPos]
        rw [hsum, pow_add]
        calc g v * (lam ^ sumEvenPos rest.reverse * (lam ^ d * g v))
            = lam ^ sumEvenPos rest.reverse * lam ^ d * (g v * g v) := by ring
          _ = lam ^ sumEvenPos rest.reverse * lam ^ d := by rw [hg2 v, mul_one]
  simpa [List.reverse_reverse] using haux ds.reverse

/-- **Corollary 10**: let `G` be a regular graph with a balanced $\pm 1$ eigenvector
`v₂ = signVal ∘ val` of eigenvalue $\lambda$. Then for every subset $S \subseteq [t]$,
$$\mathbf{E}[\chi_S(\mathrm{RW}_{G, \mathrm{val}})] =
  \begin{cases} \lambda^{\Delta_{\mathrm{odd}}(S)} & |S| \text{ even}, \\
  0 & |S| \text{ odd}. \end{cases}$$ -/
theorem corollary10_walkExpect_chi_eq {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    {t : ℕ} (S : Finset (Fin t)) :
    walkExpect G val t (chi ℝ S) = if Even #S then lam ^ deltaOdd S else 0 := by
  by_cases hS : S = ∅
  · subst hS
    have hchi : chi ℝ (∅ : Finset (Fin t)) = fun _ => 1 := funext (chi_empty)
    rw [hchi, walkExpect_const, deltaOdd_empty]
    simp
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hwalk : walkExpect G val t (chi ℝ S) =
        𝔼 v : V, iteratedWalkOp G (fun w => signVal (val w)) (gapList S) (fun _ => 1) v := by
      rw [walkExpect_eq_expect]
      simp_rw [chi_eq_prod_signVal]
      exact walkExpect_prod_eq_iteratedWalkOp G (fun w => signVal (val w)) hne
    rw [hwalk]
    have hcl := claim8_iteratedWalkOp_boolean_eigenvector G val heig (gapList S).reverse
    rw [List.reverse_reverse] at hcl
    rw [hcl]
    have hlen : (gapList S).length = #S - 1 := gapList_length S
    have hcard_pos : 1 ≤ #S := hne.card_pos
    by_cases heven : Even #S
    · have hodd_len : Odd (gapList S).reverse.length := by
        rw [List.length_reverse, hlen]
        obtain ⟨r, hr⟩ := heven
        exact ⟨r - 1, by omega⟩
      rw [ite_eq_left heven, ite_eq_left hodd_len, Fintype.expect_const]
      have hodd_gl : Odd (gapList S).length := by simpa using hodd_len
      rw [sumEvenPos_reverse_odd (gapList S) hodd_gl]
      rfl
    · have heven_len : ¬ Odd (gapList S).reverse.length := by
        rw [List.length_reverse, hlen, Nat.not_odd_iff_even]
        have hodd_S : Odd #S := Nat.not_even_iff_odd.mp heven
        obtain ⟨r, hr⟩ := hodd_S
        exact ⟨r, by omega⟩
      rw [ite_eq_right heven, ite_eq_right heven_len, ← Finset.mul_expect]
      change lam ^ _ * labelMean val = 0
      rw [hmean, mul_zero]

end BooleanEigenvector

/-! ### Explicit Simple Boolean-Cube Cayley Expander Family -/

section HypercubeExpander

/-- The `m + 2` excluded vertices in $\mathbb{Z}_2^{m+1}$: `0`, `(1, 0)`, and `(1, e_j)` for
$j \in \mathrm{Fin}\, m$. -/
@[expose] def hypercubeExcluded (m : ℕ) : Finset (Fin (m + 1) → Bool) :=
  univ.filter fun x : Fin (m + 1) → Bool =>
    (∀ i, x i = false) ∨ (x 0 = true ∧ #{j : Fin m | x j.succ = true} ≤ 1)

/-- The generator set $S_m = \mathbb{Z}_2^{m+1} \setminus \mathrm{hypercubeExcluded}(m)$ of
cardinality $2^{m+1} - m - 2$. -/
@[expose] def hypercubeGenerators (m : ℕ) : Finset (Fin (m + 1) → Bool) :=
  univ \ hypercubeExcluded m

theorem card_hypercubeExcluded (m : ℕ) : #(hypercubeExcluded m) = m + 2 := by
  let z0 : Fin (m + 1) → Bool := fun _ => false
  let e0 : Fin (m + 1) → Bool := fun i => decide (i = 0)
  let e0j (j : Fin m) : Fin (m + 1) → Bool := fun i => decide (i = 0 ∨ i = j.succ)
  have hset : hypercubeExcluded m =
      insert z0 (insert e0 ((univ : Finset (Fin m)).image e0j)) := by
    ext x
    simp only [hypercubeExcluded, mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · rintro (hall | ⟨hx0, hcard⟩)
      · left; funext i; exact hall i
      · right
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · left
          funext i
          refine Fin.cases (by simp [e0, hx0]) (fun j => ?_) i
          have hnj : j ∉ univ.filter (fun j : Fin m => x j.succ = true) := by
            rw [card_eq_zero.mp hc0]; exact notMem_empty _
          simp only [mem_filter, mem_univ, true_and] at hnj
          simp [e0, Bool.eq_false_iff.mpr hnj]
        · right
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
          refine ⟨j, ?_⟩
          funext i
          refine Fin.cases (by simp [e0j, hx0]) (fun k => ?_) i
          have hk : k ∈ univ.filter (fun j : Fin m => x j.succ = true) ↔ k = j := by
            rw [hj, mem_singleton]
          simp only [mem_filter, mem_univ, true_and] at hk
          by_cases hkj : k = j
          · subst hkj; simp [e0j, hk.mpr rfl]
          · have hnf : x k.succ = false := Bool.eq_false_iff.mpr fun ht => hkj (hk.mp ht)
            simp [e0j, hnf, hkj, Fin.succ_ne_zero]
    · rintro (rfl | rfl | ⟨j, rfl⟩)
      · left; intro i; rfl
      · right
        refine ⟨by simp [e0], ?_⟩
        have hf : (univ.filter fun j : Fin m => e0 j.succ = true) = ∅ := by
          ext j; simp [e0, Fin.succ_ne_zero]
        rw [hf]; simp
      · right
        refine ⟨by simp [e0j], ?_⟩
        have hf : (univ.filter fun k : Fin m => e0j j k.succ = true) = {j} := by
          ext k; simp [e0j, Fin.succ_ne_zero]
        rw [hf]; simp
  rw [hset]
  have hz0_not : z0 ∉ insert e0 ((univ : Finset (Fin m)).image e0j) := by
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or]
    refine ⟨fun h => by have := congrFun h 0; simp [z0, e0] at this,
      fun ⟨j, h⟩ => by have := congrFun h 0; simp [z0, e0j] at this⟩
  have he0_not : e0 ∉ (univ : Finset (Fin m)).image e0j := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro j h
    have := congrFun h j.succ
    simp [e0, e0j, Fin.succ_ne_zero] at this
  have hinj : Function.Injective e0j := by
    intro j₁ j₂ h
    have := congrFun h j₁.succ
    simpa [e0j, Fin.succ_ne_zero] using this
  rw [card_insert_of_notMem hz0_not, card_insert_of_notMem he0_not,
    card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem card_hypercubeGenerators (m : ℕ) :
    #(hypercubeGenerators m) = 2 ^ (m + 1) - (m + 2) := by
  unfold hypercubeGenerators
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, card_hypercubeExcluded]

theorem card_hypercubeGenerators_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < #(hypercubeGenerators m) := by
  rw [card_hypercubeGenerators]
  have hpow : m + 2 < 2 ^ (m + 1) := by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 2 ≤ k
      · have := ih hk
        rw [pow_succ]; omega
      · interval_cases k
        · omega
        · norm_num
  omega

/-- The degree $d_m = 2^{m+1} - m - 2$ of the `m`-th hypercube Cayley expander. -/
@[expose] def hypercubeDegree (m : ℕ) : ℕ :=
  #(hypercubeGenerators m)

/-- The exact spectral expansion $\lambda_m = \frac{m}{2^{m+1} - m - 2}$ of `hypercubeExpander m`.
-/
@[expose] noncomputable def hypercubeLambda (m : ℕ) : ℝ :=
  (m : ℝ) / (hypercubeDegree m : ℝ)

/-- Enumerating the generators of `hypercubeGenerators m` without repetition. -/
@[expose] noncomputable def hypercubeGenSeq (m : ℕ) :
    Fin (hypercubeDegree m) → Fin (m + 1) → Bool :=
  fun i => ((hypercubeGenerators m).equivFin.symm i).1

/-- The explicit simple Cayley expander $G_m$ on the Boolean hypercube $\mathbb{Z}_2^{m+1}$. -/
@[expose] noncomputable def hypercubeExpander (m : ℕ) :
    RotationMap (Fin (m + 1) → Bool) (Fin (hypercubeDegree m)) :=
  cubeCayley (hypercubeGenSeq m)

/-- The balanced $\pm 1$ labelling $\mathrm{val}_2(x) = x_0$ on $\mathbb{Z}_2^{m+1}$. -/
@[expose] def hypercubeVal (m : ℕ) : (Fin (m + 1) → Bool) → Bool :=
  fun x => x 0

theorem hypercubeExpander_isSimple (m : ℕ) : (hypercubeExpander m).IsSimple := by
  constructor
  · intro v i hEq
    simp only [hypercubeExpander, cubeCayley_neighbor] at hEq
    have h0 : ∀ j : Fin (m + 1), hypercubeGenSeq m i j = false := by
      intro j
      have hj : v j + hypercubeGenSeq m i j = v j := congrFun hEq j
      revert hj
      cases v j <;> cases hypercubeGenSeq m i j <;> decide
    have hmem := ((hypercubeGenerators m).equivFin.symm i).2
    simp only [hypercubeGenerators, mem_sdiff, mem_univ, true_and, hypercubeExcluded, mem_filter,
      not_or] at hmem
    exact hmem.1 h0
  · intro v i₁ i₂ hEq
    simp only [hypercubeExpander, cubeCayley_neighbor] at hEq
    have hs : hypercubeGenSeq m i₁ = hypercubeGenSeq m i₂ := by
      funext j
      have hj : v j + hypercubeGenSeq m i₁ j = v j + hypercubeGenSeq m i₂ j := congrFun hEq j
      revert hj
      cases v j <;> cases hypercubeGenSeq m i₁ j <;> cases hypercubeGenSeq m i₂ j <;> decide
    exact (hypercubeGenerators m).equivFin.symm.injective (Subtype.ext hs)

theorem labelMean_hypercubeVal (m : ℕ) : labelMean (hypercubeVal m) = 0 := by
  rw [labelMean_eq_expect]
  unfold hypercubeVal
  have hchi : (fun x : Fin (m + 1) → Bool => signVal (x 0)) = chi ℝ ({0} : Finset (Fin (m + 1))) :=
    funext fun x => (chi_singleton 0 x).symm
  rw [hchi]
  have h0 := biasedExpect_biasedChi (ι := Fin (m + 1)) (μ := 0) (by norm_num) {0}
  rw [biasedExpect_zero] at h0
  simpa [biasedChi_zero] using h0

private lemma sum_chi_hypercubeGenerators {m : ℕ} (T : Finset (Fin (m + 1))) (hT : T ≠ ∅) :
    ∑ x ∈ hypercubeGenerators m, chi ℝ T x =
      if T = {0} then (m : ℝ)
      else if (0 : Fin (m + 1)) ∈ T then
        (m : ℝ) - 2 * (#(univ.filter fun j : Fin m => j.succ ∈ T) : ℝ)
      else
        2 * (#(univ.filter fun j : Fin m => j.succ ∈ T) : ℝ) - (m : ℝ) - 2 := by
  let z0 : Fin (m + 1) → Bool := fun _ => false
  let e0 : Fin (m + 1) → Bool := fun i => decide (i = 0)
  let e0j (j : Fin m) : Fin (m + 1) → Bool := fun i => decide (i = 0 ∨ i = j.succ)
  have hall_zero : ∑ x : Fin (m + 1) → Bool, chi ℝ T x = 0 := by
    have h0 := biasedExpect_biasedChi (ι := Fin (m + 1)) (μ := 0) (by norm_num) T
    rw [biasedExpect_zero, ite_eq_right hT, Fintype.expect_eq_sum_div_card] at h0
    have hcard : (Fintype.card (Fin (m + 1) → Bool) : ℝ) ≠ 0 := by positivity
    have := (div_eq_zero_iff.mp h0).resolve_right hcard
    simpa [biasedChi_zero] using this
  have hgen_eq : ∑ x ∈ hypercubeGenerators m, chi ℝ T x =
      - ∑ x ∈ hypercubeExcluded m, chi ℝ T x := by
    unfold hypercubeGenerators
    have hs := Finset.sum_sdiff (subset_univ (hypercubeExcluded m)) (f := chi ℝ T)
    rw [hall_zero] at hs
    linarith
  have hset : hypercubeExcluded m =
      insert z0 (insert e0 ((univ : Finset (Fin m)).image e0j)) := by
    ext x
    simp only [hypercubeExcluded, mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · rintro (hall | ⟨hx0, hcard⟩)
      · left; funext i; exact hall i
      · right
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · left
          funext i
          refine Fin.cases (by simp [e0, hx0]) (fun j => ?_) i
          have hnj : j ∉ univ.filter (fun j : Fin m => x j.succ = true) := by
            rw [card_eq_zero.mp hc0]; exact notMem_empty _
          simp only [mem_filter, mem_univ, true_and] at hnj
          simp [e0, Bool.eq_false_iff.mpr hnj]
        · right
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
          refine ⟨j, ?_⟩
          funext i
          refine Fin.cases (by simp [e0j, hx0]) (fun k => ?_) i
          have hk : k ∈ univ.filter (fun j : Fin m => x j.succ = true) ↔ k = j := by
            rw [hj, mem_singleton]
          simp only [mem_filter, mem_univ, true_and] at hk
          by_cases hkj : k = j
          · subst hkj; simp [e0j, hk.mpr rfl]
          · have hnf : x k.succ = false := Bool.eq_false_iff.mpr fun ht => hkj (hk.mp ht)
            simp [e0j, hnf, hkj, Fin.succ_ne_zero]
    · rintro (rfl | rfl | ⟨j, rfl⟩)
      · left; intro i; rfl
      · right
        refine ⟨by simp [e0], ?_⟩
        have hf : (univ.filter fun j : Fin m => e0 j.succ = true) = ∅ := by
          ext j; simp [e0, Fin.succ_ne_zero]
        rw [hf]; simp
      · right
        refine ⟨by simp [e0j], ?_⟩
        have hf : (univ.filter fun k : Fin m => e0j j k.succ = true) = {j} := by
          ext k; simp [e0j, Fin.succ_ne_zero]
        rw [hf]; simp
  have hz0_not : z0 ∉ insert e0 ((univ : Finset (Fin m)).image e0j) := by
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or]
    refine ⟨fun h => by have := congrFun h 0; simp [z0, e0] at this,
      fun ⟨j, h⟩ => by have := congrFun h 0; simp [z0, e0j] at this⟩
  have he0_not : e0 ∉ (univ : Finset (Fin m)).image e0j := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro j h
    have := congrFun h j.succ
    simp [e0, e0j, Fin.succ_ne_zero] at this
  have hinj : Function.Injective e0j := by
    intro j₁ j₂ h
    have := congrFun h j₁.succ
    simpa [e0j, Fin.succ_ne_zero] using this
  have hchi_z0 : chi ℝ T z0 = 1 := by
    simp [chi_eq_prod_signVal, z0]
  have hchi_e0 : chi ℝ T e0 = if (0 : Fin (m + 1)) ∈ T then -1 else 1 := by
    rw [chi_eq_prod_signVal]
    by_cases h0 : (0 : Fin (m + 1)) ∈ T
    · rw [ite_eq_left h0, ← Finset.mul_prod_erase T _ h0]
      have h1 : signVal (e0 0) = -1 := by simp [e0]
      have hrest : ∏ i ∈ T.erase 0, signVal (e0 i) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [e0, (mem_erase.mp hi).1]
      rw [h1, hrest, mul_one]
    · rw [ite_eq_right h0]
      exact Finset.prod_eq_one fun i hi => by
        have hne : i ≠ 0 := fun heq => h0 (heq ▸ hi)
        simp [e0, hne]
  have hchi_e0j : ∀ j : Fin m, chi ℝ T (e0j j) =
      (if (0 : Fin (m + 1)) ∈ T then (-1 : ℝ) else 1) *
        (if j.succ ∈ T then -1 else 1) := by
    intro j
    rw [chi_eq_prod_signVal]
    have hprod_split : ∏ i ∈ T, signVal (e0j j i) =
        (∏ i ∈ T.filter (fun i => i = 0 ∨ i = j.succ), (-1 : ℝ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i = 0 ∨ i = j.succ)]
      have h1 : ∏ i ∈ T.filter (fun i => i = 0 ∨ i = j.succ), signVal (e0j j i) =
          ∏ i ∈ T.filter (fun i => i = 0 ∨ i = j.succ), (-1 : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          rcases (mem_filter.mp hi).2 with rfl | rfl <;> simp [e0j]
      have h2 : ∏ i ∈ T.filter (fun i => ¬ (i = 0 ∨ i = j.succ)), signVal (e0j j i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hnot := (mem_filter.mp hi).2
          push Not at hnot
          simp [e0j, hnot.1, hnot.2]
      rw [h1, h2, mul_one]
    rw [hprod_split]
    by_cases h0 : (0 : Fin (m + 1)) ∈ T <;> by_cases hj : j.succ ∈ T
    · have hf : T.filter (fun i => i = 0 ∨ i = j.succ) = {0, j.succ} := by
        ext i; simp only [mem_filter, mem_insert, mem_singleton]; constructor
        · rintro ⟨_, rfl | rfl⟩ <;> simp
        · rintro (rfl | rfl) <;> simp [h0, hj]
      rw [hf, Finset.prod_pair (Fin.succ_ne_zero j).symm, ite_eq_left h0, ite_eq_left hj]
    · have hf : T.filter (fun i => i = 0 ∨ i = j.succ) = {0} := by
        ext i; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hi, rfl | rfl⟩
          · rfl
          · exact absurd hi hj
        · rintro rfl; exact ⟨h0, Or.inl rfl⟩
      rw [hf, Finset.prod_singleton, ite_eq_left h0, ite_eq_right hj, mul_one]
    · have hf : T.filter (fun i => i = 0 ∨ i = j.succ) = {j.succ} := by
        ext i; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hi, rfl | rfl⟩
          · exact absurd hi h0
          · rfl
        · rintro rfl; exact ⟨hj, Or.inr rfl⟩
      rw [hf, Finset.prod_singleton, ite_eq_right h0, ite_eq_left hj, one_mul]
    · have hf : T.filter (fun i => i = 0 ∨ i = j.succ) = ∅ := by
        ext i; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨hi, rfl | rfl⟩
        · exact h0 hi
        · exact hj hi
      rw [hf, Finset.prod_empty, ite_eq_right h0, ite_eq_right hj, mul_one]
  have hsum_j : ∑ j : Fin m, (if j.succ ∈ T then (-1 : ℝ) else 1) =
      (m : ℝ) - 2 * (#(univ.filter fun j : Fin m => j.succ ∈ T) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_neg_one, mul_one]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := fun j => j.succ ∈ T)
    rw [Finset.card_univ, Fintype.card_fin] at hcomp
    have hcompR : (#(univ.filter fun j : Fin m => j.succ ∈ T) : ℝ) +
        (#(univ.filter fun j : Fin m => j.succ ∉ T) : ℝ) = (m : ℝ) := by exact_mod_cast hcomp
    linarith
  rw [hgen_eq, hset, Finset.sum_insert hz0_not, Finset.sum_insert he0_not,
    Finset.sum_image (fun a _ b _ h => hinj h), hchi_z0, hchi_e0]
  simp_rw [hchi_e0j, ← Finset.mul_sum, hsum_j]
  by_cases hT0 : T = {0}
  · subst hT0
    have hcard0 : #(univ.filter fun j : Fin m => j.succ ∈ ({0} : Finset (Fin (m + 1)))) = 0 := by
      simp [Fin.succ_ne_zero]
    rw [ite_eq_left rfl, ite_eq_left (mem_singleton_self 0), hcard0]
    norm_num
  · rw [ite_eq_right hT0]
    by_cases h0 : (0 : Fin (m + 1)) ∈ T
    · rw [ite_eq_left h0, ite_eq_left h0]; ring
    · rw [ite_eq_right h0, ite_eq_right h0]; ring

theorem hypercubeExpander_walk_val {m : ℕ} (hm : 2 ≤ m) :
    (hypercubeExpander m).walk (fun x => signVal (hypercubeVal m x)) =
      fun x => hypercubeLambda m * signVal (hypercubeVal m x) := by
  have : NeZero (hypercubeDegree m) := ⟨(card_hypercubeGenerators_pos hm).ne'⟩
  have hval : (fun x : Fin (m + 1) → Bool => signVal (hypercubeVal m x)) = chi ℝ {0} :=
    funext fun x => (chi_singleton 0 x).symm
  have hval_pt : ∀ x : Fin (m + 1) → Bool, signVal (hypercubeVal m x) = chi ℝ {0} x :=
    fun x => (chi_singleton 0 x).symm
  rw [hval]
  simp_rw [hval_pt]
  -- Compare Fourier coefficients of both sides
  have hcoeff : ∀ T : Finset (Fin (m + 1)),
      fourierCoeff ((hypercubeExpander m).walk (chi ℝ {0})) T =
        fourierCoeff (fun x => hypercubeLambda m * chi ℝ {0} x) T := by
    intro T
    rw [hypercubeExpander, fourierCoeff_walk_cubeCayley, fourierCoeff_chi,
      fourierCoeff_const_mul, fourierCoeff_chi]
    by_cases hT : {0} = T
    · subst hT
      rw [ite_eq_left rfl, mul_one, mul_one, bias_uniformOfFintype_map,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hsum : ∑ i : Fin (hypercubeDegree m), chi ℝ {0} (hypercubeGenSeq m i) =
          ∑ x ∈ hypercubeGenerators m, chi ℝ {0} x := by
        refine Finset.sum_bij (fun i _ => hypercubeGenSeq m i) ?_ ?_ ?_ ?_
        · intro i _; exact ((hypercubeGenerators m).equivFin.symm i).2
        · intro i₁ _ i₂ _ h
          exact (hypercubeGenerators m).equivFin.symm.injective (Subtype.ext h)
        · intro x hx
          refine ⟨(hypercubeGenerators m).equivFin ⟨x, hx⟩, mem_univ _, ?_⟩
          simp [hypercubeGenSeq]
        · intro _ _; rfl
      rw [hsum, sum_chi_hypercubeGenerators {0} (singleton_ne_empty 0), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hT, mul_zero, mul_zero]
  exact fourierCoeff_injective (funext hcoeff)

theorem spectralExpansion_hypercubeExpander {m : ℕ} (hm : 2 ≤ m) :
    (hypercubeExpander m).spectralExpansion = hypercubeLambda m := by
  have : NeZero (hypercubeDegree m) := ⟨(card_hypercubeGenerators_pos hm).ne'⟩
  have hlam0 : 0 ≤ hypercubeLambda m := by
    unfold hypercubeLambda; positivity
  apply le_antisymm
  · refine spectralExpansion_cubeCayley_le (hypercubeGenSeq m) hlam0 ?_
    intro T hT
    rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hsum : ∑ i : Fin (hypercubeDegree m), chi ℝ T (hypercubeGenSeq m i) =
        ∑ x ∈ hypercubeGenerators m, chi ℝ T x := by
      refine Finset.sum_bij (fun i _ => hypercubeGenSeq m i) ?_ ?_ ?_ ?_
      · intro i _; exact ((hypercubeGenerators m).equivFin.symm i).2
      · intro i₁ _ i₂ _ h
        exact (hypercubeGenerators m).equivFin.symm.injective (Subtype.ext h)
      · intro x hx
        refine ⟨(hypercubeGenerators m).equivFin ⟨x, hx⟩, mem_univ _, ?_⟩
        simp [hypercubeGenSeq]
      · intro _ _; rfl
    have hcard_pos : (0 : ℝ) < (#(hypercubeGenerators m) : ℝ) := by
      exact_mod_cast card_hypercubeGenerators_pos hm
    rw [hsum, abs_div]
    change |∑ x ∈ hypercubeGenerators m, chi ℝ T x| / |(#(hypercubeGenerators m) : ℝ)| ≤
      hypercubeLambda m
    rw [abs_of_pos hcard_pos]
    unfold hypercubeLambda
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    rw [sum_chi_hypercubeGenerators T hT.ne_empty]
    by_cases hT0 : T = {0}
    · rw [ite_eq_left hT0, abs_of_nonneg (Nat.cast_nonneg m)]
    · rw [ite_eq_right hT0]
      set r := #(univ.filter fun j : Fin m => j.succ ∈ T)
      have hr_le : r ≤ m := (card_filter_le _ _).trans (by simp)
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        apply hT0
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [mem_singleton, iff_true]
          obtain ⟨k, hk⟩ := hT
          refine Fin.cases (fun h => h) (fun j hj => ?_) k hk
          have hjmem : j ∈ univ.filter (fun j : Fin m => j.succ ∈ T) :=
            mem_filter.mpr ⟨mem_univ _, hj⟩
          rw [card_eq_zero.mp hr_eq] at hjmem
          exact absurd hjmem (notMem_empty _)
        · simp only [mem_singleton, Fin.succ_ne_zero, iff_false]
          intro hj
          have hjmem : j ∈ univ.filter (fun j : Fin m => j.succ ∈ T) :=
            mem_filter.mpr ⟨mem_univ _, hj⟩
          rw [card_eq_zero.mp hr_eq] at hjmem
          exact absurd hjmem (notMem_empty _)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_le
      by_cases h0 : (0 : Fin (m + 1)) ∈ T
      · rw [ite_eq_left h0, abs_le]; constructor <;> linarith
      · rw [ite_eq_right h0, abs_le]; constructor <;> linarith
  · -- Lower bound via the eigenvector `v₂ = signVal ∘ hypercubeVal m`
    have hmean : 𝔼 x : Fin (m + 1) → Bool, signVal (hypercubeVal m x) = 0 :=
      labelMean_hypercubeVal m
    have hsq := (hypercubeExpander m).expect_walk_sq_le_spectralExpansion_sq_mul hmean
    rw [hypercubeExpander_walk_val hm] at hsq
    have hv2 : 𝔼 x : Fin (m + 1) → Bool, signVal (hypercubeVal m x) ^ 2 = 1 := by
      have : ∀ x : Fin (m + 1) → Bool, signVal (hypercubeVal m x) ^ 2 = 1 := fun x => by
        cases hypercubeVal m x <;> norm_num
      simp_rw [this, Fintype.expect_const]
    have hmul_sq : 𝔼 x : Fin (m + 1) → Bool,
        (hypercubeLambda m * signVal (hypercubeVal m x)) ^ 2 = hypercubeLambda m ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_expect, hv2, mul_one]
    rw [hmul_sq, hv2, mul_one] at hsq
    nlinarith [(hypercubeExpander m).spectralExpansion_nonneg]

theorem hypercubeLambda_two : hypercubeLambda 2 = 1 / 2 := by
  unfold hypercubeLambda hypercubeDegree
  rw [card_hypercubeGenerators]
  norm_num

theorem hypercubeLambda_pos {m : ℕ} (hm : 2 ≤ m) : 0 < hypercubeLambda m := by
  unfold hypercubeLambda
  have hd : 0 < hypercubeDegree m := card_hypercubeGenerators_pos hm
  positivity

theorem hypercubeLambda_le_inv_two_pow {m : ℕ} (hm : 2 ≤ m) :
    hypercubeLambda m ≤ (m : ℝ) / 2 ^ m := by
  unfold hypercubeLambda hypercubeDegree
  rw [card_hypercubeGenerators]
  have hsub : 2 ^ m ≤ 2 ^ (m + 1) - (m + 2) := by
    have hle : m + 2 ≤ 2 ^ m := by
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : 2 ≤ k
        · have := ih hk; rw [pow_succ]; omega
        · interval_cases k
          · omega
          · norm_num
    rw [pow_succ]; omega
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) ?_
  exact_mod_cast hsub

theorem half_hypercubeLambda_le_succ {m : ℕ} (hm : 2 ≤ m) :
    hypercubeLambda m / 2 ≤ hypercubeLambda (m + 1) := by
  unfold hypercubeLambda hypercubeDegree
  rw [card_hypercubeGenerators, card_hypercubeGenerators]
  have hpow1 : m + 2 < 2 ^ (m + 1) := by
    have := card_hypercubeGenerators_pos hm
    rw [card_hypercubeGenerators] at this; omega
  have hpow2 : (m + 1) + 2 < 2 ^ ((m + 1) + 1) := by
    have := card_hypercubeGenerators_pos (by omega : 2 ≤ m + 1)
    rw [card_hypercubeGenerators] at this; omega
  have hd1 : (0 : ℝ) < ((2 ^ (m + 1) - (m + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hpow1
  have hd2 : (0 : ℝ) < ((2 ^ (m + 1 + 1) - (m + 1 + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hpow2
  rw [div_div, div_le_div_iff₀ (by positivity) hd2]
  have hnat : m * (2 ^ (m + 2) - (m + 3)) ≤ (m + 1) * (2 * (2 ^ (m + 1) - (m + 2))) := by
    have h2_all : ∀ n : ℕ, 2 ≤ n → n ^ 2 + 3 * n + 4 ≤ 2 ^ (n + 2) := by
      intro n
      induction n with
      | zero => omega
      | succ k ih =>
        intro hk1
        by_cases hk : 2 ≤ k
        · have hprev := ih hk
          have hk4 : 2 * k + 4 ≤ k ^ 2 + 3 * k + 4 := by nlinarith
          have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
          nlinarith
        · interval_cases k
          · omega
          · norm_num
    have h2 : m ^ 2 + 3 * m + 4 ≤ 2 ^ (m + 2) := h2_all m hm
    zify [hpow1.le, hpow2.le]
    have h2z : ((m : ℤ) ^ 2 + 3 * m + 4) ≤ 2 ^ (m + 2) := by exact_mod_cast h2
    have hpow_z : (2 : ℤ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    nlinarith
  have hreal : (m : ℝ) * ((2 ^ (m + 1 + 1) - (m + 1 + 2) : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (((2 ^ (m + 1) - (m + 2) : ℕ) : ℝ) * 2) := by
    have hnat' : m * (2 ^ (m + 1 + 1) - (m + 1 + 2)) ≤
        (m + 1) * ((2 ^ (m + 1) - (m + 2)) * 2) := by
      have : (2 ^ (m + 1) - (m + 2)) * 2 = 2 * (2 ^ (m + 1) - (m + 2)) := Nat.mul_comm _ _
      rw [this]; exact hnat
    exact_mod_cast hnat'
  simpa [Nat.cast_add, Nat.cast_one] using hreal

/-- **Density of the explicit simple hypercube Cayley expander family**: for EVERY real
$\lambda \in (0, 1]$, there exists $m \ge 2$ such that `hypercubeExpander m` has exact spectral
expansion $\lambda_m \in [\lambda / 2, \lambda]$. -/
theorem exists_hypercubeExpander {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ m : ℕ, 2 ≤ m ∧ lam / 2 ≤ hypercubeLambda m ∧ hypercubeLambda m ≤ lam := by
  by_cases hhalf : 1 / 2 ≤ lam
  · refine ⟨2, le_rfl, ?_, ?_⟩
    · rw [hypercubeLambda_two]; linarith
    · rw [hypercubeLambda_two]; exact hhalf
  · push Not at hhalf
    -- Show `∃ m ≥ 2, hypercubeLambda m ≤ lam` using `m / 2^m ≤ 2 / m → 0`
    have hex : ∃ m : ℕ, 2 ≤ m ∧ hypercubeLambda m ≤ lam := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / lam)
      refine ⟨max N 4, by omega, ?_⟩
      set m := max N 4
      have hm4 : 4 ≤ m := le_max_right N 4
      have hm2 : 2 ≤ m := by omega
      have hsq_all : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => omega
        | succ k ih =>
          intro hk
          by_cases hk4 : 4 ≤ k
          · have hprev := ih hk4
            have hk1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            nlinarith
          · interval_cases k
            · omega
            · omega
            · omega
            · norm_num
      have hsq_le : m ^ 2 ≤ 2 ^ m := hsq_all m hm4
      have h1 : hypercubeLambda m ≤ (m : ℝ) / 2 ^ m := hypercubeLambda_le_inv_two_pow hm2
      have h2 : (m : ℝ) / 2 ^ m ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast hsq_le
        nlinarith
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N 4
      have h3 : 1 / (m : ℝ) ≤ lam := by
        rw [div_le_iff₀ (by positivity)]
        have hlt := (div_lt_iff₀ hlam0).mp hN
        nlinarith
      exact h1.trans (h2.trans h3)
    -- Take the smallest `m ≥ 2` with `hypercubeLambda m ≤ lam`
    classical
    let m := Nat.find hex
    have hm_spec : 2 ≤ m ∧ hypercubeLambda m ≤ lam := Nat.find_spec hex
    refine ⟨m, hm_spec.1, ?_, hm_spec.2⟩
    by_cases hm2 : m = 2
    · rw [hm2, hypercubeLambda_two] at hm_spec ⊢
      linarith
    · have hm3 : 3 ≤ m := by omega
      have hprev_not : ¬ (2 ≤ m - 1 ∧ hypercubeLambda (m - 1) ≤ lam) :=
        Nat.find_min hex (by omega : m - 1 < m)
      have hprev_gt : lam < hypercubeLambda (m - 1) := by
        by_contra hle
        exact hprev_not ⟨by omega, not_lt.mp hle⟩
      have hstep := half_hypercubeLambda_le_succ (m := m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hstep
      linarith

end HypercubeExpander

end Papers.lipics_icalp_2022_43
