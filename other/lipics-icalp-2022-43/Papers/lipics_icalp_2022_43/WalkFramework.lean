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

public import Papers.lipics_icalp_2022_43.BiasedFourier
public import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $\mu$-Biased Expander Random Walk Framework (Section 3)

This module formalizes Section 3 of the paper for regular $\lambda$-spectral expanders
represented by `Cslib.RotationMap`:
- `labelMean`, `walkSample`, `walkExpect`, `walkError`
- **Lemma 4** (`lemma4_walkError_le_sum_biasedFourier`)
- `validGapSets` ($\mathcal{F}_k$), `gapAt`, `gapAtNat`, `gapList`
- **Definition 5** (`deltaMin`) and **Definition 6** (`deltaTotal`)
- `iteratedWalkOp` and `walkExpect_prod_eq_iteratedWalkOp`
- **Proposition 7** (`walkError_biasedChi_card_one`, `proposition7_first`, `proposition7_second`)
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### Random walk distributions and distinguishability error -/

section WalkDefs

variable {V D : Type*} [Fintype V] [Fintype D]

/-- The expectation $\mu = \mathbf{E}[\mathrm{val}(V)]$ of a vertex labelling `val : V → Bool`
interpreted in $\{\pm 1\}$ via `signVal`. -/
@[expose] noncomputable def labelMean (val : V → Bool) : ℝ :=
  𝔼 v : V, signVal (val v)

/-- The sequence of `t` labels read along a length `t - 1` random walk `p` in `G`. -/
@[expose] def walkSample (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (p : V × (Fin (t - 1) → D)) : Fin t → Bool :=
  fun i => val (G.walkAt p i)

/-- The expectation $\mathbf{E}[f(\mathrm{RW}_{G, \mathrm{val}})]$ of a test function `f` on
`t` labels sampled by a length `t - 1` random walk on `G`. -/
@[expose] noncomputable def walkExpect (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f : (Fin t → Bool) → ℝ) : ℝ :=
  𝔼 p : V × (Fin (t - 1) → D), f (walkSample G val t p)

/-- The distinguishability error
$\mathcal{E}_{G, \mathrm{val}}(f) = |\mathbf{E}[f(\mathrm{RW}_{G, \mathrm{val}})] -
\mathbf{E}[f(U_t^\mu)]|$ where $\mu = \mathbf{E}[\mathrm{val}(V)]$. -/
@[expose] noncomputable def walkError (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f : (Fin t → Bool) → ℝ) : ℝ :=
  |walkExpect G val t f - biasedExpect (labelMean val) f|

theorem labelMean_eq_expect (val : V → Bool) :
    labelMean val = 𝔼 v : V, signVal (val v) := rfl

theorem walkExpect_eq_expect (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f : (Fin t → Bool) → ℝ) :
    walkExpect G val t f =
      𝔼 p : V × (Fin (t - 1) → D), f (fun i => val (G.walkAt p i)) := rfl

theorem walkError_eq_abs_sub (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f : (Fin t → Bool) → ℝ) :
    walkError G val t f = |walkExpect G val t f - biasedExpect (labelMean val) f| := rfl

theorem walkExpect_const [Nonempty V] [Nonempty D] (G : RotationMap V D) (val : V → Bool)
    (t : ℕ) (c : ℝ) : walkExpect G val t (fun _ => c) = c := by
  simp [walkExpect]

theorem walkExpect_sum {α : Type*} (s : Finset α) (G : RotationMap V D) (val : V → Bool)
    (t : ℕ) (f : α → (Fin t → Bool) → ℝ) :
    walkExpect G val t (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, walkExpect G val t (f a) := by
  simp [walkExpect, Finset.expect_sum_comm]

theorem walkExpect_const_mul (G : RotationMap V D) (val : V → Bool) (t : ℕ) (c : ℝ)
    (f : (Fin t → Bool) → ℝ) :
    walkExpect G val t (fun x => c * f x) = c * walkExpect G val t f := by
  simp [walkExpect, ← Finset.mul_expect]

theorem walkExpect_add (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f g : (Fin t → Bool) → ℝ) :
    walkExpect G val t (fun x => f x + g x) =
      walkExpect G val t f + walkExpect G val t g := by
  simp [walkExpect, Finset.expect_add_distrib]

theorem walkError_nonneg (G : RotationMap V D) (val : V → Bool) (t : ℕ)
    (f : (Fin t → Bool) → ℝ) : 0 ≤ walkError G val t f :=
  abs_nonneg _

/-- **Lemma 4**: for any regular graph `G`, labelling `val` with $|\mu| < 1$, and test function
$f : \{\pm 1\}^t \to \mathbb{R}$,
$$\mathcal{E}_{G, \mathrm{val}}(f) \le
  \sum_{\emptyset \neq S \subseteq [t]} |\widehat{f_\mu}(S)| \cdot
    \mathcal{E}_{G, \mathrm{val}}(\chi_S^\mu).$$ -/
theorem lemma4_walkError_le_sum_biasedFourier [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : |labelMean val| < 1)
    (t : ℕ) (f : (Fin t → Bool) → ℝ) :
    walkError G val t f ≤
      ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
        |biasedFourierCoeff (labelMean val) f S| *
          walkError G val t (biasedChi (labelMean val) S) := by
  set μ := labelMean val
  have hf_exp : f = fun x => ∑ S : Finset (Fin t),
      biasedFourierCoeff μ f S * biasedChi μ S x :=
    funext fun x => (sum_biasedFourierCoeff_mul_biasedChi hμ f x).symm
  have hwalk : walkExpect G val t f =
      ∑ S : Finset (Fin t), biasedFourierCoeff μ f S *
        walkExpect G val t (biasedChi μ S) := by
    conv_lhs => rw [hf_exp]
    rw [walkExpect_sum]
    refine Finset.sum_congr rfl fun S _ => walkExpect_const_mul G val t _ _
  have hdiff : walkExpect G val t f - biasedExpect μ f =
      ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
        biasedFourierCoeff μ f S * walkExpect G val t (biasedChi μ S) := by
    rw [hwalk, ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin t)))]
    have h0 : biasedFourierCoeff μ f ∅ * walkExpect G val t (biasedChi μ ∅) =
        biasedExpect μ f := by
      have hchi0 : biasedChi μ (∅ : Finset (Fin t)) = fun _ => 1 := funext (biasedChi_empty μ)
      rw [biasedFourierCoeff_empty, hchi0, walkExpect_const, mul_one]
    linarith
  unfold walkError
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne : S ≠ ∅ := (mem_erase.mp hS).1
  rw [abs_mul, biasedExpect_biasedChi hμ S, ite_eq_right hne, sub_zero]

end WalkDefs

/-! ### Gap sequences, $\mathcal{F}_k$, Definitions 5–6, and iterated walk operators -/

section GapDefs

/-- The family $\mathcal{F}_k$ of subsets $I \subseteq \{0, \dots, k - 2\}$ containing $0$ and
$k - 2$ and hitting every consecutive pair $\{j, j + 1\}$ (Equation 3.1). For $k < 2$,
$\mathcal{F}_k = \emptyset$. -/
@[expose] def validGapSets (k : ℕ) : Finset (Finset (Fin (k - 1))) :=
  if h : 2 ≤ k then
    (univ : Finset (Finset (Fin (k - 1)))).filter fun I =>
      (⟨0, by omega⟩ : Fin (k - 1)) ∈ I ∧
      (⟨k - 2, by omega⟩ : Fin (k - 1)) ∈ I ∧
      ∀ j : Fin (k - 2), (⟨j.1, by omega⟩ : Fin (k - 1)) ∈ I ∨
        (⟨j.1 + 1, by omega⟩ : Fin (k - 1)) ∈ I
  else ∅

theorem validGapSets_zero : validGapSets 0 = ∅ := by simp [validGapSets]
theorem validGapSets_one : validGapSets 1 = ∅ := by simp [validGapSets]

theorem mem_validGapSets_of_ge {k : ℕ} (hk : 2 ≤ k) {I : Finset (Fin (k - 1))} :
    I ∈ validGapSets k ↔
      (⟨0, by omega⟩ : Fin (k - 1)) ∈ I ∧
      (⟨k - 2, by omega⟩ : Fin (k - 1)) ∈ I ∧
      ∀ j : Fin (k - 2), (⟨j.1, by omega⟩ : Fin (k - 1)) ∈ I ∨
        (⟨j.1 + 1, by omega⟩ : Fin (k - 1)) ∈ I := by
  simp [validGapSets, hk]

theorem validGapSets_eq_empty_of_lt {k : ℕ} (hk : ¬ 2 ≤ k) : validGapSets k = ∅ := by
  simp [validGapSets, hk]

theorem card_validGapSets_le (k : ℕ) : #(validGapSets k) ≤ 2 ^ (k - 1) := by
  unfold validGapSets
  split_ifs
  · calc #((univ : Finset (Finset (Fin (k - 1)))).filter _)
        ≤ #(univ : Finset (Finset (Fin (k - 1)))) := card_filter_le _ _
      _ = 2 ^ (k - 1) := by simp
  · simp

/-- The `i`-th consecutive gap $\delta_i(S) = s_{i+1} - s_i$ between sorted elements of `S`. -/
@[expose] def gapAt {t : ℕ} (S : Finset (Fin t)) (i : Fin (#S - 1)) : ℕ :=
  let e := S.orderEmbOfFin rfl
  (e ⟨i.1 + 1, by omega⟩).1 - (e ⟨i.1, by omega⟩).1

theorem gapAt_apply {t : ℕ} (S : Finset (Fin t)) (i : Fin (#S - 1)) :
    gapAt S i = (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩).1 -
      (S.orderEmbOfFin rfl ⟨i.1, by omega⟩).1 := rfl

/-- Total `ℕ`-indexed version of `gapAt`, returning `0` out of bounds. -/
@[expose] def gapAtNat {t : ℕ} (S : Finset (Fin t)) (i : ℕ) : ℕ :=
  if h : i < #S - 1 then gapAt S ⟨i, h⟩ else 0

theorem gapAtNat_eq_gapAt {t : ℕ} (S : Finset (Fin t)) (i : Fin (#S - 1)) :
    gapAtNat S i.1 = gapAt S i :=
  dite_eq_left i.2

theorem gapAt_pos {t : ℕ} (S : Finset (Fin t)) (i : Fin (#S - 1)) : 0 < gapAt S i := by
  unfold gapAt
  have hlt : (S.orderEmbOfFin rfl ⟨i.1, by omega⟩).1 <
      (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩).1 :=
    (S.orderEmbOfFin rfl).strictMono (by exact Nat.lt_succ_self i.1)
  exact Nat.sub_pos_of_lt hlt

/-- The list of consecutive gaps `[δ₀(S), …, δ_{k-2}(S)]` of a subset `S : Finset (Fin t)`. -/
@[expose] def gapList {t : ℕ} (S : Finset (Fin t)) : List ℕ :=
  List.ofFn (gapAt S)

theorem gapList_length {t : ℕ} (S : Finset (Fin t)) : (gapList S).length = #S - 1 := by
  simp [gapList]

theorem gapList_empty (t : ℕ) : gapList (∅ : Finset (Fin t)) = [] :=
  List.eq_nil_of_length_eq_zero (by rw [gapList_length]; simp)

theorem gapList_getElem {t : ℕ} (S : Finset (Fin t)) (i : ℕ) (hi : i < (gapList S).length) :
    (gapList S)[i] = gapAt S ⟨i, by rw [gapList_length] at hi; exact hi⟩ := by
  simp [gapList]

/-- **Definition 5**: $\Delta_j(S) = \min(\delta_j(S), \delta_{j+1}(S))$ for $j \in [k - 2]$. -/
@[expose] def deltaMin {t : ℕ} (S : Finset (Fin t)) (j : Fin (#S - 2)) : ℕ :=
  min (gapAt S ⟨j.1, by omega⟩) (gapAt S ⟨j.1 + 1, by omega⟩)

/-- **Definition 6**: $\Delta(S) = \delta_0(S)$ for $|S| = 2$, and
$\Delta(S) = \sum_{j=0}^{|S|-3} \Delta_j(S)$ for $|S| \ge 3$ (and `0` for $|S| < 2$). -/
@[expose] def deltaTotal {t : ℕ} (S : Finset (Fin t)) : ℕ :=
  if h2 : #S = 2 then
    gapAt S ⟨0, by omega⟩
  else if 3 ≤ #S then
    ∑ j : Fin (#S - 2), deltaMin S j
  else 0

theorem deltaTotal_le_two_mul_sum_gapAt {t : ℕ} {S : Finset (Fin t)} {I : Finset (Fin (#S - 1))}
    (hI : I ∈ validGapSets #S) :
    deltaTotal S ≤ 2 * ∑ i ∈ I, gapAt S i := by
  unfold validGapSets at hI
  by_cases hk : 2 ≤ #S
  · rw [dite_eq_left hk] at hI
    obtain ⟨_, h0, hlast, hpair⟩ := mem_filter.mp hI
    unfold deltaTotal
    by_cases h2 : #S = 2
    · rw [dite_eq_left h2]
      have hle : gapAt S ⟨0, by omega⟩ ≤ ∑ i ∈ I, gapAt S i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      omega
    · rw [dite_eq_right h2, ite_eq_left (by omega)]
      have hstep : ∀ j : Fin (#S - 2), deltaMin S j ≤
          (if (⟨j.1, by omega⟩ : Fin (#S - 1)) ∈ I then gapAt S ⟨j.1, by omega⟩ else 0) +
          (if (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)) ∈ I then
            gapAt S ⟨j.1 + 1, by omega⟩ else 0) := by
        intro j
        unfold deltaMin
        rcases hpair j with h1 | h2'
        · rw [ite_eq_left h1]; exact (min_le_left _ _).trans (Nat.le_add_right _ _)
        · rw [ite_eq_left h2']; exact (min_le_right _ _).trans (Nat.le_add_left _ _)
      calc ∑ j : Fin (#S - 2), deltaMin S j
          ≤ ∑ j : Fin (#S - 2),
              ((if (⟨j.1, by omega⟩ : Fin (#S - 1)) ∈ I then gapAt S ⟨j.1, by omega⟩ else 0) +
               (if (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)) ∈ I then
                  gapAt S ⟨j.1 + 1, by omega⟩ else 0)) :=
            Finset.sum_le_sum fun j _ => hstep j
        _ = (∑ j : Fin (#S - 2),
              if (⟨j.1, by omega⟩ : Fin (#S - 1)) ∈ I then gapAt S ⟨j.1, by omega⟩ else 0) +
            (∑ j : Fin (#S - 2),
              if (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)) ∈ I then
                gapAt S ⟨j.1 + 1, by omega⟩ else 0) := Finset.sum_add_distrib
        _ ≤ (∑ i : Fin (#S - 1), if i ∈ I then gapAt S i else 0) +
            (∑ i : Fin (#S - 1), if i ∈ I then gapAt S i else 0) := by
          refine Nat.add_le_add ?_ ?_
          · let f₁ : Fin (#S - 2) ↪ Fin (#S - 1) :=
              ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have h1 : (∑ j : Fin (#S - 2),
                if (⟨j.1, by omega⟩ : Fin (#S - 1)) ∈ I then gapAt S ⟨j.1, by omega⟩ else 0) =
                ∑ i ∈ univ.map f₁, if i ∈ I then gapAt S i else 0 := by
              rw [Finset.sum_map]; rfl
            rw [h1]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          · let f₂ : Fin (#S - 2) ↪ Fin (#S - 1) :=
              ⟨fun j => ⟨j.1 + 1, by omega⟩,
                fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
            have h2' : (∑ j : Fin (#S - 2),
                if (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)) ∈ I then
                  gapAt S ⟨j.1 + 1, by omega⟩ else 0) =
                ∑ i ∈ univ.map f₂, if i ∈ I then gapAt S i else 0 := by
              rw [Finset.sum_map]; rfl
            rw [h2']
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * ∑ i ∈ I, gapAt S i := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          omega
  · rw [dite_eq_right hk] at hI
    exact absurd hI (notMem_empty _)

end GapDefs

/-! ### Iterated walk operator and algebraic identity for characters -/

section IteratedWalk

variable {V D : Type*} [Fintype D]

/-- Iterated alternating multiplication by `g` and powers of the walk operator `G.walk`:
for `ds = [d₀, d₁, …, d_{k-2}]`, computes $P G^{d_0} P G^{d_1} \cdots P G^{d_{k-2}} P u$. -/
@[expose] noncomputable def iteratedWalkOp (G : RotationMap V D) (g : V → ℝ) :
    List ℕ → (V → ℝ) → (V → ℝ)
  | [], u => fun v => g v * u v
  | d :: ds, u => fun v => g v * (G.walk ^ d) (iteratedWalkOp G g ds u) v

theorem iteratedWalkOp_nil (G : RotationMap V D) (g u : V → ℝ) (v : V) :
    iteratedWalkOp G g [] u v = g v * u v := rfl

theorem iteratedWalkOp_cons (G : RotationMap V D) (g : V → ℝ) (d : ℕ) (ds : List ℕ)
    (u : V → ℝ) (v : V) :
    iteratedWalkOp G g (d :: ds) u v = g v * (G.walk ^ d) (iteratedWalkOp G g ds u) v := rfl

theorem walk_pow_const [Nonempty D] (G : RotationMap V D) (d : ℕ) (c : ℝ) :
    (G.walk ^ d) (fun _ => c) = fun _ => c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    exact G.walk_const c

theorem expect_walk_pow [Fintype V] [Nonempty D] (G : RotationMap V D) (d : ℕ) (u : V → ℝ) :
    𝔼 v : V, (G.walk ^ d) u v = 𝔼 v : V, u v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, G.expect_walk, ih]

private lemma weightedWalk_const_one [Nonempty D] (G : RotationMap V D) (m : ℕ) :
    G.weightedWalk m (fun _ _ => 1) = fun _ => 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [weightedWalk_succ, ih, G.walk_const]
    funext v; simp

private lemma weightedWalk_shift_one (G : RotationMap V D) (m : ℕ) (h : ℕ → V → ℝ)
    (h0 : h 0 = fun _ => 1) :
    G.weightedWalk (m + 1) h = G.walk (G.weightedWalk m (fun i => h (i + 1))) := by
  rw [weightedWalk_succ, h0]
  funext v; simp

private lemma weightedWalk_shift_pow (G : RotationMap V D) :
    ∀ (a m : ℕ) (h : ℕ → V → ℝ),
      (∀ i < a, h i = fun _ => 1) →
      G.weightedWalk (a + m) h = (G.walk ^ a) (G.weightedWalk m (fun i => h (i + a)))
  | 0, m, h, _ => by simp
  | a + 1, m, h, h1 => by
    rw [show a + 1 + m = (a + m) + 1 by omega,
      weightedWalk_shift_one G (a + m) h (h1 0 (by omega)),
      weightedWalk_shift_pow G a m (fun i => h (i + 1)) (fun i hi => h1 (i + 1) (by omega)),
      pow_succ', mul_apply_eq_comp]
    congr 2

private lemma weightedWalk_congr (G : RotationMap V D) :
    ∀ (m : ℕ) (h₁ h₂ : ℕ → V → ℝ), (∀ i ≤ m, h₁ i = h₂ i) →
      G.weightedWalk m h₁ = G.weightedWalk m h₂
  | 0, h₁, h₂, heq => heq 0 le_rfl
  | m + 1, h₁, h₂, heq => by
    rw [weightedWalk_succ, weightedWalk_succ, heq 0 (Nat.zero_le _),
      weightedWalk_congr G m _ _ fun i hi => heq (i + 1) (by omega)]

private lemma weightedWalk_of_sorted_list [Nonempty D] (G : RotationMap V D) (g : V → ℝ) :
    ∀ (pos : List ℕ) (hlen : 0 < pos.length) (_ : pos.Pairwise (· < ·))
      (m : ℕ) (_ : ∀ p ∈ pos, p ≤ m),
      G.weightedWalk m (fun i v => if i ∈ pos then g v else 1) =
        (G.walk ^ (pos.head (List.ne_nil_of_length_pos hlen)))
          (iteratedWalkOp G g (List.zipWith (fun a b => b - a) pos pos.tail) (fun _ => 1))
  | [], hlen, _, _, _ => by simp at hlen
  | [a], _, _, m, hbound => by
    have ham : a ≤ m := hbound a (by simp)
    have hrew : m = a + (m - a) := (Nat.add_sub_cancel' ham).symm
    rw [hrew, weightedWalk_shift_pow G a (m - a) _ (fun i hi => by
      funext v; simp [show i ≠ a by omega])]
    simp only [List.head_cons, List.tail_cons, List.zipWith_nil_right, iteratedWalkOp, mul_one]
    congr 1
    cases hm : m - a with
    | zero =>
      rw [weightedWalk_zero]
      funext v; simp
    | succ r =>
      rw [weightedWalk_succ]
      have h0 : (fun v => if 0 + a ∈ [a] then g v else 1) = g := by funext v; simp
      have hrest : G.weightedWalk r (fun i v => if i + 1 + a ∈ [a] then g v else 1) =
          fun _ => 1 := by
        rw [weightedWalk_congr G r _ (fun _ _ => 1) (fun i _ => by funext v; simp),
          weightedWalk_const_one]
      rw [h0, hrest, G.walk_const]
      funext v; simp
  | a :: b :: rest, _, hstrict, m, hbound => by
    have hab : a < b := (List.pairwise_cons.mp hstrict).1 b (by simp)
    have ham : a ≤ m := hbound a (by simp)
    have hrest_strict : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hstrict).2
    have hlt_all : ∀ x ∈ b :: rest, a < x := (List.pairwise_cons.mp hstrict).1
    have hrew : m = a + (m - a) := (Nat.add_sub_cancel' ham).symm
    have hma_pos : 1 ≤ m - a := by
      have hbm : b ≤ m := hbound b (by simp)
      omega
    rw [hrew, weightedWalk_shift_pow G a (m - a) _ (fun i hi => by
      funext v
      have hni : i ∉ a :: b :: rest := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · have := hlt_all i hmem'; omega
      simp [hni])]
    have hma_eq : m - a = (m - a - 1) + 1 := by omega
    rw [hma_eq, weightedWalk_succ]
    have h0 : (fun v => if 0 + a ∈ a :: b :: rest then g v else 1) = g := by funext v; simp
    rw [h0]
    let shifted : List ℕ := (b :: rest).map (fun x => x - (a + 1))
    have hshift_eq : (fun i v => if i + 1 + a ∈ a :: b :: rest then g v else 1) =
        (fun i v => if i ∈ shifted then g v else 1) := by
      funext i v
      have hiff : i + 1 + a ∈ a :: b :: rest ↔ i ∈ shifted := by
        simp only [shifted, List.mem_map]
        constructor
        · intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · omega
          · have hax := hlt_all _ h2
            exact ⟨i + 1 + a, h2, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          have hax := hlt_all x hx
          have hxe : x - (a + 1) + 1 + a = x := by omega
          rw [hxe]
          exact List.mem_cons_of_mem a hx
      simp [hiff]
    rw [hshift_eq]
    have hsh_len : 0 < shifted.length := by simp [shifted]
    have hsh_strict : shifted.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hrest_strict.imp_of_mem fun {x y} hx hy hxy => ?_
      have hax := hlt_all x hx
      have hay := hlt_all y hy
      omega
    have hsh_bound : ∀ p ∈ shifted, p ≤ m - a - 1 := by
      rintro p hp
      simp only [shifted, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have hxm : x ≤ m := hbound x (List.mem_cons_of_mem a hx)
      omega
    have ih := weightedWalk_of_sorted_list G g shifted hsh_len hsh_strict (m - a - 1) hsh_bound
    rw [ih]
    have hhead : shifted.head (List.ne_nil_of_length_pos hsh_len) = b - (a + 1) := by
      simp [shifted]
    rw [hhead]
    have hzip : List.zipWith (fun x y => y - x) shifted shifted.tail =
        List.zipWith (fun x y => y - x) (b :: rest) rest := by
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, a + 1 ≤ x) →
          List.zipWith (fun x y => y - x) (l.map (· - (a + 1))) (l.map (· - (a + 1))).tail =
            List.zipWith (fun x y => y - x) l l.tail := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihxs =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [List.map_cons, List.tail_cons, List.zipWith_cons_cons]
            have hx : a + 1 ≤ x := hl x (by simp)
            have hy : a + 1 ≤ y := hl y (by simp)
            have hsub : y - (a + 1) - (x - (a + 1)) = y - x := by omega
            rw [hsub]
            congr 1
            exact ihxs (fun z hz => hl z (List.mem_cons_of_mem x hz))
      exact hgen (b :: rest) (fun x hx => by have := hlt_all x hx; omega)
    rw [hzip]
    simp only [List.head_cons, List.tail_cons, List.zipWith_cons_cons, iteratedWalkOp]
    congr 1
    funext v
    have hpow : G.walk ((G.walk ^ (b - (a + 1)))
        (iteratedWalkOp G g (List.zipWith (fun x y => y - x) (b :: rest) rest) fun _ => 1)) v =
        (G.walk ^ (b - a))
          (iteratedWalkOp G g (List.zipWith (fun x y => y - x) (b :: rest) rest) fun _ => 1) v := by
      have hba : b - a = (b - (a + 1)) + 1 := by omega
      rw [hba, pow_succ', mul_apply_eq_comp]
    simp only [Pi.mul_apply, hpow]

private lemma sort_val_eq_ofFn_orderEmbOfFin {t : ℕ} (S : Finset (Fin t)) :
    (S.sort (· ≤ ·)).map Fin.val = List.ofFn (fun i : Fin #S => (S.orderEmbOfFin rfl i).1) := by
  apply List.ext_getElem
  · simp [Finset.length_sort]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, Finset.orderEmbOfFin_apply]
    rfl

private lemma zipWith_sub_eq_gapList {t : ℕ} (S : Finset (Fin t)) :
    List.zipWith (fun a b => b - a)
      ((S.sort (· ≤ ·)).map Fin.val) ((S.sort (· ≤ ·)).map Fin.val).tail = gapList S := by
  rw [sort_val_eq_ofFn_orderEmbOfFin]
  apply List.ext_getElem
  · simp [gapList]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_tail, gapList, gapAt]

/-- Algebraic formula expressing the expectation of a product $\prod_{i \in S} g(v_i)$ along a
length `t - 1` random walk via the iterated walk operator `iteratedWalkOp`. -/
theorem walkExpect_prod_eq_iteratedWalkOp [Fintype V] [Nonempty D]
    (G : RotationMap V D) (g : V → ℝ) {t : ℕ} {S : Finset (Fin t)} (hS : S.Nonempty) :
    𝔼 p : V × (Fin (t - 1) → D), (∏ i ∈ S, g (G.walkAt p i)) =
      𝔼 v : V, iteratedWalkOp G g (gapList S) (fun _ => 1) v := by
  have ht : 1 ≤ t := by
    obtain ⟨i, _⟩ := hS
    exact Nat.pos_of_ne_zero (Fin.pos i |>.ne')
  let pos : List ℕ := (S.sort (· ≤ ·)).map Fin.val
  have hpos_len : 0 < pos.length := by
    simp [pos, Finset.length_sort, hS.card_pos]
  have hpos_strict : pos.Pairwise (· < ·) := by
    change ((S.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·)
    rw [sort_val_eq_ofFn_orderEmbOfFin, List.pairwise_ofFn]
    intro i j hij
    exact (S.orderEmbOfFin rfl).strictMono hij
  have hpos_bound : ∀ p ∈ pos, p ≤ t - 1 := by
    rintro p hp
    simp only [pos, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    have := i.isLt; omega
  have hprod_eq : ∀ (v : V) (k : Fin (t - 1) → D),
      (∏ i ∈ S, g (G.walkAt (v, k) i)) =
        ∏ i ∈ range ((t - 1) + 1),
          (if i ∈ pos then g (G.walkAt (v, k) i) else 1) := by
    intro v k
    rw [show (t - 1) + 1 = t by omega, ← Fin.prod_univ_eq_prod_range
      (fun i => if i ∈ pos then g (G.walkAt (v, k) i) else 1)]
    have hmem_iff : ∀ i : Fin t, i.1 ∈ pos ↔ i ∈ S := by
      intro i
      simp only [pos, List.mem_map, Finset.mem_sort]
      exact ⟨fun ⟨j, hj, heq⟩ => by rwa [Fin.ext heq] at hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp_rw [hmem_iff]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hwalk_eq : (𝔼 p : V × (Fin (t - 1) → D), ∏ i ∈ S, g (G.walkAt p i)) =
      𝔼 v : V, G.weightedWalk (t - 1) (fun i w => if i ∈ pos then g w else 1) v := by
    rw [Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun v _ => ?_
    simp_rw [hprod_eq v]
    exact G.expect_prod_walkAt (t - 1) (fun i w => if i ∈ pos then g w else 1) v
  rw [hwalk_eq, weightedWalk_of_sorted_list G g pos hpos_len hpos_strict (t - 1) hpos_bound,
    expect_walk_pow, zipWith_sub_eq_gapList]

end IteratedWalk

/-! ### Proposition 7: Character error bound for arbitrary $\mu$-biased labellings -/

section Proposition7

variable {V D : Type*} [Fintype V] [Fintype D]

/-- Root-mean-square $L_2$-norm on functions `V → ℝ` with respect to the uniform distribution. -/
private noncomputable def rms (u : V → ℝ) : ℝ :=
  Real.sqrt (𝔼 v : V, u v ^ 2)

private lemma rms_nonneg (u : V → ℝ) : 0 ≤ rms u := Real.sqrt_nonneg _

private lemma rms_sq (u : V → ℝ) : rms u ^ 2 = 𝔼 v : V, u v ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

/-- Projection onto constant functions: `(projConst u) v = 𝔼 w, u w`. -/
private noncomputable def projConst (u : V → ℝ) : V → ℝ :=
  fun _ => 𝔼 w : V, u w

/-- Orthogonal part of the `d`-step walk operator: `(G.walk ^ d) u - projConst u`. -/
private noncomputable def orthWalkPow (G : RotationMap V D) (d : ℕ) (u : V → ℝ) : V → ℝ :=
  (G.walk ^ d) u - projConst u

private lemma walk_pow_eq_add (G : RotationMap V D) (d : ℕ) (u : V → ℝ) :
    (G.walk ^ d) u = orthWalkPow G d u + projConst u := by
  funext v; simp [orthWalkPow]

private lemma abs_expect_le_rms [Nonempty V] (u : V → ℝ) : |𝔼 v : V, u v| ≤ rms u := by
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset V) (fun _ => (1 : ℝ))
    (fun v => |u v|)
  simp only [one_mul, one_pow, sq_abs, Finset.expect_const, Real.sqrt_one,
    Finset.univ_nonempty] at hcs
  exact (Finset.abs_expect_le _ _).trans hcs

private lemma abs_expect_mul_le_rms (g u : V → ℝ) :
    |𝔼 v : V, g v * u v| ≤ rms g * rms u := by
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset V) (fun v => |g v|) (fun v => |u v|)
  simp only [← abs_mul, sq_abs] at hcs
  exact (Finset.abs_expect_le _ _).trans hcs

private lemma rms_projConst_le [Nonempty V] (u : V → ℝ) : rms (projConst u) ≤ rms u := by
  unfold rms projConst
  rw [Fintype.expect_const, Real.sqrt_sq_eq_abs]
  exact abs_expect_le_rms u

private lemma rms_orthWalkPow_le [Nonempty V] [Nonempty D] (G : RotationMap V D) (d : ℕ)
    (u : V → ℝ) :
    rms (orthWalkPow G d u) ≤ G.spectralExpansion ^ d * rms u := by
  have hzero : 𝔼 v : V, (u v - 𝔼 w : V, u w) = 0 := Fintype.expect_balance u
  have heq : orthWalkPow G d u = (G.walk ^ d) (fun v => u v - 𝔼 w : V, u w) := by
    have hsplit : u = (fun v => u v - 𝔼 w : V, u w) + projConst u := by
      funext v; simp [projConst]
    conv_lhs => unfold orthWalkPow; rw [hsplit, map_add]
    have hpc : (G.walk ^ d) (projConst u) = projConst u := walk_pow_const G d (𝔼 w : V, u w)
    rw [hpc]
    funext v
    simp [projConst]
  rw [heq]
  have hpow := G.expect_walk_pow_sq_le_spectralExpansion_pow_mul hzero d
  have hvar : 𝔼 v : V, (u v - 𝔼 w : V, u w) ^ 2 ≤ 𝔼 v : V, u v ^ 2 := by
    have hexp : ∀ v : V, (u v - 𝔼 w : V, u w) ^ 2 =
        u v ^ 2 - 2 * (𝔼 w : V, u w) * u v + (𝔼 w : V, u w) ^ 2 := fun v => by ring
    simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Fintype.expect_const]
    linarith [sq_nonneg (𝔼 w : V, u w)]
  have hle : 𝔼 v : V, (G.walk ^ d) (fun v => u v - 𝔼 w : V, u w) v ^ 2 ≤
      (G.spectralExpansion ^ d * rms u) ^ 2 := by
    calc 𝔼 v : V, (G.walk ^ d) (fun v => u v - 𝔼 w : V, u w) v ^ 2
        ≤ G.spectralExpansion ^ (2 * d) * 𝔼 v : V, (u v - 𝔼 w : V, u w) ^ 2 := hpow
      _ ≤ G.spectralExpansion ^ (2 * d) * 𝔼 v : V, u v ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (pow_nonneg G.spectralExpansion_nonneg _)
      _ = (G.spectralExpansion ^ d * rms u) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, rms_sq]
  have hrhs : 0 ≤ G.spectralExpansion ^ d * rms u :=
    mul_nonneg (pow_nonneg G.spectralExpansion_nonneg d) (rms_nonneg u)
  exact (Real.sqrt_le_iff).mpr ⟨hrhs, hle⟩

private lemma rms_mul_le {g u : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ v, |g v| ≤ M) :
    rms (fun v => g v * u v) ≤ M * rms u := by
  have hle : 𝔼 v : V, (g v * u v) ^ 2 ≤ (M * rms u) ^ 2 := by
    rw [mul_pow, rms_sq, Finset.mul_expect]
    refine Finset.expect_le_expect fun v _ => ?_
    rw [mul_pow]
    have hsq : g v ^ 2 ≤ M ^ 2 := by
      have h1 := hg v
      have h2 : |g v| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (g v)]
      simpa [sq_abs] using h2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (u v))
  exact (Real.sqrt_le_iff).mpr ⟨mul_nonneg hM (rms_nonneg u), hle⟩

/-- Single branch of the expanded iterated walk operator corresponding to a Boolean mask
selecting `orthWalkPow` (`true`) or `projConst` (`false`) at each gap. -/
private noncomputable def branchWalk (G : RotationMap V D) (g : V → ℝ) :
    (ds : List ℕ) → (Fin ds.length → Bool) → (V → ℝ) → (V → ℝ)
  | [], _, u => fun v => g v * u v
  | d :: ds, b, u =>
    fun v => g v * (if b 0 then orthWalkPow G d else projConst)
      (branchWalk G g ds (Fin.tail b) u) v

private lemma branchWalk_cons (G : RotationMap V D) (g : V → ℝ) (d : ℕ) (ds : List ℕ)
    (b : Fin (d :: ds).length → Bool) (u : V → ℝ) (v : V) :
    branchWalk G g (d :: ds) b u v =
      g v * (if b 0 then orthWalkPow G d else projConst)
        (branchWalk G g ds (Fin.tail b) u) v :=
  rfl

private lemma iteratedWalkOp_eq_sum_branchWalk (G : RotationMap V D) (g : V → ℝ) :
    ∀ (ds : List ℕ) (u : V → ℝ),
      iteratedWalkOp G g ds u = fun v => ∑ b : Fin ds.length → Bool, branchWalk G g ds b u v
  | [], u => by
    funext v
    simp [iteratedWalkOp, branchWalk]
  | d :: ds, u => by
    funext v
    simp only [iteratedWalkOp]
    rw [iteratedWalkOp_eq_sum_branchWalk G g ds u, walk_pow_eq_add]
    have hlin_orth : orthWalkPow G d (fun w => ∑ b : Fin ds.length → Bool,
        branchWalk G g ds b u w) v =
        ∑ b : Fin ds.length → Bool, orthWalkPow G d (branchWalk G g ds b u) v := by
      unfold orthWalkPow projConst
      have h1 : (G.walk ^ d) (fun w => ∑ b : Fin ds.length → Bool,
          branchWalk G g ds b u w) =
          ∑ b : Fin ds.length → Bool, (G.walk ^ d) (branchWalk G g ds b u) := by
        have hfn : (fun w => ∑ b : Fin ds.length → Bool, branchWalk G g ds b u w) =
            ∑ b : Fin ds.length → Bool, branchWalk G g ds b u := by
          funext w; simp
        rw [hfn, map_sum]
      simp only [Pi.sub_apply, h1, Finset.sum_apply, Finset.expect_sum_comm,
        Finset.sum_sub_distrib]
    have hlin_proj : projConst (fun w => ∑ b : Fin ds.length → Bool,
        branchWalk G g ds b u w) v =
        ∑ b : Fin ds.length → Bool, projConst (branchWalk G g ds b u) v := by
      simp [projConst, Finset.expect_sum_comm]
    simp only [Pi.add_apply, hlin_orth, hlin_proj, mul_add, Finset.mul_sum]
    symm
    have hcons := Fin.sum_univ_cons_bool (n := ds.length)
      (f := fun b : Fin (ds.length + 1) → Bool => branchWalk G g (d :: ds) b u v)
    change ∑ b : Fin (ds.length + 1) → Bool, branchWalk G g (d :: ds) b u v = _
    rw [hcons, add_comm]
    simp [branchWalk_cons]

private lemma projConst_mul_projConst_eq_zero {g : V → ℝ} (hg : 𝔼 v : V, g v = 0)
    (u : V → ℝ) : projConst (fun v => g v * projConst u v) = 0 := by
  funext v
  simp [projConst, ← Finset.expect_mul, hg]

private lemma branchWalk_zero_of_last_false [Nonempty V] (G : RotationMap V D) {g : V → ℝ}
    (hg : 𝔼 v : V, g v = 0) :
    ∀ (ds : List ℕ) (hds : 0 < ds.length) (b : Fin ds.length → Bool),
      b ⟨ds.length - 1, by omega⟩ = false →
      branchWalk G g ds b (fun _ => 1) = 0
  | [], hds, _, _ => by simp at hds
  | [d], _, b, hlast => by
    funext v
    have hb0 : b 0 = false := hlast
    rw [branchWalk_cons, hb0]
    simp [branchWalk, projConst, hg]
  | d :: d' :: ds, _, b, hlast => by
    have htail : Fin.tail b ⟨(d' :: ds).length - 1, by simp⟩ = false := by
      simpa [Fin.tail] using hlast
    have ih := branchWalk_zero_of_last_false G hg (d' :: ds) (by simp) (Fin.tail b) htail
    funext v
    rw [branchWalk_cons, ih]
    cases hb0 : b 0
    · simp [projConst]
    · simp [orthWalkPow, projConst]

private lemma branchWalk_zero_of_consec_false [Nonempty V] (G : RotationMap V D) {g : V → ℝ}
    (hg : 𝔼 v : V, g v = 0) :
    ∀ (ds : List ℕ) (b : Fin ds.length → Bool) (u : V → ℝ)
      (j : ℕ) (hj : j + 1 < ds.length),
      b ⟨j, by omega⟩ = false → b ⟨j + 1, hj⟩ = false →
      branchWalk G g ds b u = 0
  | [], _, _, _, hj, _, _ => by simp at hj
  | [_], _, _, _, hj, _, _ => by simp at hj
  | d :: d' :: ds, b, u, 0, _, hb0, hb1 => by
    funext v
    have hb0' : b 0 = false := hb0
    have htb0 : Fin.tail b 0 = false := hb1
    rw [branchWalk_cons, hb0']
    simp only [Bool.false_eq_true, ite_false, Pi.zero_apply]
    have hinner : branchWalk G g (d' :: ds) (Fin.tail b) u =
        fun w => g w * projConst (branchWalk G g ds (Fin.tail (Fin.tail b)) u) w := by
      funext w
      rw [branchWalk_cons, htb0]
      simp
    rw [hinner]
    have hz := congrFun (projConst_mul_projConst_eq_zero hg
      (branchWalk G g ds (Fin.tail (Fin.tail b)) u)) v
    simp only [Pi.zero_apply] at hz
    rw [hz, mul_zero]
  | d :: d' :: ds, b, u, j + 1, hj, hbj, hbj1 => by
    have ih := branchWalk_zero_of_consec_false G hg (d' :: ds) (Fin.tail b) u j
      (by simp at hj ⊢; omega) hbj hbj1
    funext v
    rw [branchWalk_cons, ih]
    cases hb0 : b 0
    · simp [projConst]
    · simp [orthWalkPow, projConst]

private lemma rms_branchWalk_le [Nonempty V] [Nonempty D] (G : RotationMap V D)
    {g : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ v, |g v| ≤ M) (hrms_g : rms g = 1) :
    ∀ (ds : List ℕ) (b : Fin ds.length → Bool),
      rms (branchWalk G g ds b (fun _ => 1)) ≤
        M ^ ds.length * ∏ i : Fin ds.length, if b i then G.spectralExpansion ^ ds[i.1] else 1
  | [], b => by
    simp only [branchWalk, mul_one, List.length_nil, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, hrms_g, le_rfl]
  | d :: ds, b => by
    have ih := rms_branchWalk_le G hM hgM hrms_g ds (Fin.tail b)
    have hstep : rms (branchWalk G g (d :: ds) b (fun _ => 1)) ≤
        M * (if b 0 then G.spectralExpansion ^ d else 1) *
          rms (branchWalk G g ds (Fin.tail b) (fun _ => 1)) := by
      have hfn : branchWalk G g (d :: ds) b (fun _ => 1) =
          fun v => g v * (if b 0 then orthWalkPow G d else projConst)
            (branchWalk G g ds (Fin.tail b) (fun _ => 1)) v := rfl
      rw [hfn]
      refine (rms_mul_le hM hgM).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ite_false, one_mul]
        exact rms_projConst_le _
      · simp only [ite_true]
        exact rms_orthWalkPow_le G d _
    have hprod_eq : (∏ i : Fin (d :: ds).length,
          if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1) =
        (if b 0 then G.spectralExpansion ^ d else 1) *
          ∏ i : Fin ds.length, if Fin.tail b i then G.spectralExpansion ^ ds[i.1] else 1 := by
      exact Fin.prod_univ_succ (n := ds.length)
        (fun i : Fin (ds.length + 1) =>
          if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1)
    calc rms (branchWalk G g (d :: ds) b (fun _ => 1))
        ≤ M * (if b 0 then G.spectralExpansion ^ d else 1) *
            (M ^ ds.length *
              ∏ i : Fin ds.length, if Fin.tail b i then G.spectralExpansion ^ ds[i.1] else 1) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih
            (mul_nonneg hM (by split_ifs <;> positivity)))
      _ = M ^ (d :: ds).length *
            ∏ i : Fin (d :: ds).length,
              if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1 := by
          rw [hprod_eq]
          have hpow : M ^ (d :: ds).length = M ^ ds.length * M := by
            simp [List.length_cons, pow_succ]
          rw [hpow]
          ring

private lemma abs_expect_branchWalk_le [Nonempty V] [Nonempty D] (G : RotationMap V D)
    {g : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hM1 : 1 ≤ M) (hgM : ∀ v, |g v| ≤ M) (hrms_g : rms g = 1)
    (ds : List ℕ) (hds : 0 < ds.length) (b : Fin ds.length → Bool) :
    |𝔼 v : V, branchWalk G g ds b (fun _ => 1) v| ≤
      M ^ ds.length * ∏ i : Fin ds.length, if b i then G.spectralExpansion ^ ds[i.1] else 1 := by
  cases ds with
  | nil => simp at hds
  | cons d ds =>
    have hcs := abs_expect_mul_le_rms g
      ((if b 0 then orthWalkPow G d else projConst) (branchWalk G g ds (Fin.tail b) (fun _ => 1)))
    rw [hrms_g, one_mul] at hcs
    have hop : rms ((if b 0 then orthWalkPow G d else projConst)
        (branchWalk G g ds (Fin.tail b) (fun _ => 1))) ≤
        (if b 0 then G.spectralExpansion ^ d else 1) *
          rms (branchWalk G g ds (Fin.tail b) (fun _ => 1)) := by
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ite_false, one_mul]
        exact rms_projConst_le _
      · simp only [ite_true]
        exact rms_orthWalkPow_le G d _
    have ih := rms_branchWalk_le G hM hgM hrms_g ds (Fin.tail b)
    have hle1 : M ^ ds.length ≤ M ^ (d :: ds).length := by
      simp only [List.length_cons, pow_succ]
      nlinarith [pow_nonneg hM ds.length]
    have hprod_nn : 0 ≤ ∏ i : Fin (d :: ds).length,
        if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1 :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
    have hprod_eq : (∏ i : Fin (d :: ds).length,
          if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1) =
        (if b 0 then G.spectralExpansion ^ d else 1) *
          ∏ i : Fin ds.length, if Fin.tail b i then G.spectralExpansion ^ ds[i.1] else 1 := by
      exact Fin.prod_univ_succ (n := ds.length)
        (fun i : Fin (ds.length + 1) =>
          if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1)
    calc |𝔼 v : V, branchWalk G g (d :: ds) b (fun _ => 1) v|
        ≤ (if b 0 then G.spectralExpansion ^ d else 1) *
            (M ^ ds.length *
              ∏ i : Fin ds.length, if Fin.tail b i then G.spectralExpansion ^ ds[i.1] else 1) :=
          hcs.trans (hop.trans (mul_le_mul_of_nonneg_left ih (by split_ifs <;> positivity)))
      _ = M ^ ds.length *
            ∏ i : Fin (d :: ds).length,
              if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1 := by
          rw [hprod_eq]; ring
      _ ≤ M ^ (d :: ds).length *
            ∏ i : Fin (d :: ds).length,
              if b i then G.spectralExpansion ^ (d :: ds)[i.1] else 1 :=
          mul_le_mul_of_nonneg_right hle1 hprod_nn

private lemma biasedCoord_val_mean [Nonempty V] (val : V → Bool) (hμ : |labelMean val| < 1) :
    𝔼 v : V, biasedCoord (labelMean val) (val v) = 0 := by
  have hpos : 0 < 1 - labelMean val ^ 2 := by nlinarith [abs_lt.mp hμ]
  simp_rw [biasedCoord_apply, div_eq_mul_inv]
  rw [← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const]
  change (labelMean val - labelMean val) * _ = 0
  ring

private lemma biasedCoord_val_rms [Nonempty V] (val : V → Bool) (hμ : |labelMean val| < 1) :
    rms (fun v => biasedCoord (labelMean val) (val v)) = 1 := by
  have hpos : 0 < 1 - labelMean val ^ 2 := by nlinarith [abs_lt.mp hμ]
  have hsq : Real.sqrt (1 - labelMean val ^ 2) ^ 2 = 1 - labelMean val ^ 2 := Real.sq_sqrt hpos.le
  unfold rms
  simp_rw [biasedCoord_apply]
  have hexp : 𝔼 v : V, ((signVal (val v) - labelMean val) /
      Real.sqrt (1 - labelMean val ^ 2)) ^ 2 = 1 := by
    have hterm : ∀ v : V, ((signVal (val v) - labelMean val) /
        Real.sqrt (1 - labelMean val ^ 2)) ^ 2 =
        (1 - 2 * labelMean val * signVal (val v) + labelMean val ^ 2) /
          (1 - labelMean val ^ 2) := by
      intro v
      rw [div_pow, hsq]
      congr 1
      have hsv : signVal (val v) ^ 2 = 1 := by cases val v <;> norm_num
      linarith [show (signVal (val v) - labelMean val) ^ 2 =
        signVal (val v) ^ 2 - 2 * labelMean val * signVal (val v) + labelMean val ^ 2 by ring]
    simp_rw [hterm, div_eq_mul_inv]
    rw [← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Fintype.expect_const, Fintype.expect_const, ← Finset.mul_expect]
    change (1 - 2 * labelMean val * labelMean val + labelMean val ^ 2) *
      (1 - labelMean val ^ 2)⁻¹ = 1
    have hne : 1 - labelMean val ^ 2 ≠ 0 := ne_of_gt hpos
    field_simp
    ring
  rw [hexp, Real.sqrt_one]

private lemma abs_biasedCoord_le {μ : ℝ} (hμ : |μ| < 1) (b : Bool) :
    |biasedCoord μ b| ≤ Real.sqrt ((1 + |μ|) / (1 - |μ|)) := by
  have hpos : 0 < 1 - μ ^ 2 := by nlinarith [abs_lt.mp hμ]
  have h1m : 0 < 1 - |μ| := by linarith [abs_lt.mp hμ]
  have h1p : 0 < 1 + |μ| := by linarith [abs_nonneg μ]
  rw [biasedCoord_apply, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos)]
  have hnum : |signVal b - μ| ≤ 1 + |μ| := by
    have h1 : |signVal b| = 1 := abs_signVal b
    calc |signVal b - μ| ≤ |signVal b| + |μ| := abs_sub _ _
      _ = 1 + |μ| := by rw [h1]
  have hfrac : (1 + |μ|) / Real.sqrt (1 - μ ^ 2) = Real.sqrt ((1 + |μ|) / (1 - |μ|)) := by
    have hsq1 : 1 - μ ^ 2 = (1 - |μ|) * (1 + |μ|) := by
      have : |μ| ^ 2 = μ ^ 2 := sq_abs μ
      linarith [show (1 - |μ|) * (1 + |μ|) = 1 - |μ| ^ 2 by ring]
    rw [hsq1, Real.sqrt_mul h1m.le, Real.sqrt_div h1p.le]
    have hs : Real.sqrt (1 + |μ|) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1p)
    have hsqp : Real.sqrt (1 + |μ|) * Real.sqrt (1 + |μ|) = 1 + |μ| := Real.mul_self_sqrt h1p.le
    rw [div_eq_div_iff (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h1m)) hs)
      (ne_of_gt (Real.sqrt_pos.mpr h1m))]
    calc (1 + |μ|) * Real.sqrt (1 - |μ|)
        = Real.sqrt (1 + |μ|) * Real.sqrt (1 + |μ|) * Real.sqrt (1 - |μ|) := by rw [hsqp]
      _ = Real.sqrt (1 + |μ|) * (Real.sqrt (1 - |μ|) * Real.sqrt (1 + |μ|)) := by ring
  calc |signVal b - μ| / Real.sqrt (1 - μ ^ 2)
      ≤ (1 + |μ|) / Real.sqrt (1 - μ ^ 2) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + |μ|) / (1 - |μ|)) := hfrac

/-- **Proposition 7 (exact vanishing for $|S| = 1$)**: a single-coordinate $\mu$-biased character
has zero distinguishability error. -/
theorem walkError_biasedChi_card_one [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : |labelMean val| < 1)
    {t : ℕ} {S : Finset (Fin t)} (hcard : #S = 1) :
    walkError G val t (biasedChi (labelMean val) S) = 0 := by
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hne : S ≠ ∅ := hS.ne_empty
  unfold walkError
  rw [biasedExpect_biasedChi hμ S, ite_eq_right hne, sub_zero]
  have hwalk : walkExpect G val t (biasedChi (labelMean val) S) =
      𝔼 v : V, iteratedWalkOp G (fun w => biasedCoord (labelMean val) (val w))
        (gapList S) (fun _ => 1) v := by
    unfold walkExpect walkSample
    simp_rw [biasedChi_apply]
    exact walkExpect_prod_eq_iteratedWalkOp G (fun w => biasedCoord (labelMean val) (val w)) hS
  rw [hwalk]
  have hlen : (gapList S).length = 0 := by simp [gapList, hcard]
  have hnil : gapList S = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil]
  simp [iteratedWalkOp, biasedCoord_val_mean val hμ]

/-- **Proposition 7 (first inequality)**: for any regular $\lambda$-spectral expander `G`
(`G.spectralExpansion ≤ λ`), labelling `val` with $|\mu| < 1$, and $S \subseteq [t]$ with
$|S| \ge 1$,
$$\mathcal{E}_{G, \mathrm{val}}(\chi_S^\mu) \le
  \left(\frac{1 + |\mu|}{1 - |\mu|}\right)^{(|S|-1)/2} \cdot
    \sum_{I \in \mathcal{F}_{|S|}} \lambda^{\sum_{i \in I} \delta_i(S)}.$$ -/
theorem proposition7_first [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : |labelMean val| < 1)
    {lam : ℝ} (hlam : G.spectralExpansion ≤ lam)
    {t : ℕ} {S : Finset (Fin t)} (hcard : 1 ≤ #S) :
    walkError G val t (biasedChi (labelMean val) S) ≤
      ((1 + |labelMean val|) / (1 - |labelMean val|)) ^ (((#S - 1 : ℕ) : ℝ) / 2) *
        ∑ I ∈ validGapSets #S, lam ^ (∑ i ∈ I, gapAt S i) := by
  set μ := labelMean val
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  by_cases h1 : #S = 1
  · rw [walkError_biasedChi_card_one G val hμ h1]
    have h1m : 0 < 1 - |μ| := by linarith [abs_lt.mp hμ]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg hlam0 _)
  · have hk : 2 ≤ #S := by omega
    have hS : S.Nonempty := card_pos.mp (by omega)
    have hne : S ≠ ∅ := hS.ne_empty
    unfold walkError
    rw [biasedExpect_biasedChi hμ S, ite_eq_right hne, sub_zero]
    let g : V → ℝ := fun w => biasedCoord μ (val w)
    have hwalk : walkExpect G val t (biasedChi μ S) =
        𝔼 v : V, iteratedWalkOp G g (gapList S) (fun _ => 1) v := by
      unfold walkExpect walkSample
      simp_rw [biasedChi_apply]
      exact walkExpect_prod_eq_iteratedWalkOp G g hS
    rw [hwalk, iteratedWalkOp_eq_sum_branchWalk, Finset.expect_sum_comm]
    set M := Real.sqrt ((1 + |μ|) / (1 - |μ|))
    have h1m : 0 < 1 - |μ| := by linarith [abs_lt.mp hμ]
    have hratio1 : 1 ≤ (1 + |μ|) / (1 - |μ|) := by
      rw [one_le_div h1m]; linarith [abs_nonneg μ]
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hM1 : 1 ≤ M := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hratio1
    have hg0 : 𝔼 v : V, g v = 0 := biasedCoord_val_mean val hμ
    have hgrms : rms g = 1 := biasedCoord_val_rms val hμ
    have hgM : ∀ v, |g v| ≤ M := fun v => abs_biasedCoord_le hμ (val v)
    have hlen : (gapList S).length = #S - 1 := by simp [gapList]
    have hds_pos : 0 < (gapList S).length := by omega
    have hMpow : M ^ (gapList S).length =
        ((1 + |μ|) / (1 - |μ|)) ^ (((#S - 1 : ℕ) : ℝ) / 2) := by
      rw [hlen]
      unfold M
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hzero_outside : ∀ b : Fin (gapList S).length → Bool,
        univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∉ validGapSets #S →
        𝔼 v : V, branchWalk G g (gapList S) b (fun _ => 1) v = 0 := by
      intro b hnot
      unfold validGapSets at hnot
      rw [dite_eq_left hk, mem_filter] at hnot
      have hcond : ¬ ((⟨0, by omega⟩ : Fin (#S - 1)) ∈
            univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∧
          (⟨#S - 2, by omega⟩ : Fin (#S - 1)) ∈
            univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∧
          ∀ j : Fin (#S - 2),
            (⟨j.1, by omega⟩ : Fin (#S - 1)) ∈
              univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∨
            (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)) ∈
              univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true)) :=
        fun h => hnot ⟨mem_univ _, h⟩
      by_cases hb0 : b ⟨0, hds_pos⟩ = false
      · have heq_zero : ∀ (ds : List ℕ) (hpos : 0 < ds.length) (b' : Fin ds.length → Bool),
            b' ⟨0, hpos⟩ = false → 𝔼 v : V, branchWalk G g ds b' (fun _ => 1) v = 0 := by
          intro ds hpos b' hb'
          cases ds with
          | nil => simp at hpos
          | cons d ds' =>
            have hb0' : b' 0 = false := hb'
            simp_rw [branchWalk_cons, hb0']
            simp [projConst, ← Finset.expect_mul, hg0]
        exact heq_zero (gapList S) hds_pos b hb0
      · by_cases hblast : b ⟨(gapList S).length - 1, by omega⟩ = false
        · have hz := branchWalk_zero_of_last_false G hg0 (gapList S) hds_pos b hblast
          simp [hz]
        · have hex_pair : ∃ j : Fin (#S - 2),
              b ⟨j.1, by omega⟩ = false ∧ b ⟨j.1 + 1, by omega⟩ = false := by
            by_contra hall
            push Not at hall
            apply hcond
            refine ⟨?_, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              have hidx : (⟨0, by omega⟩ : Fin (#S - 1)).cast hlen.symm = ⟨0, hds_pos⟩ := rfl
              rw [hidx]
              cases h : b ⟨0, hds_pos⟩ <;> simp_all
            · simp only [mem_filter, mem_univ, true_and]
              have hidx : (⟨#S - 2, by omega⟩ : Fin (#S - 1)).cast hlen.symm =
                  ⟨(gapList S).length - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hidx]
              cases h : b ⟨(gapList S).length - 1, by omega⟩ <;> simp_all
            · intro j
              simp only [mem_filter, mem_univ, true_and]
              have h1 : (⟨j.1, by omega⟩ : Fin (#S - 1)).cast hlen.symm =
                  ⟨j.1, by omega⟩ := rfl
              have h2 : (⟨j.1 + 1, by omega⟩ : Fin (#S - 1)).cast hlen.symm =
                  ⟨j.1 + 1, by omega⟩ := rfl
              rw [h1, h2]
              by_cases hj1 : b ⟨j.1, by omega⟩ = true
              · exact Or.inl hj1
              · have hj1f : b ⟨j.1, by omega⟩ = false := Bool.eq_false_iff.mpr hj1
                have hj2t : b ⟨j.1 + 1, by omega⟩ = true :=
                  Bool.eq_true_of_not_eq_false (hall j hj1f)
                exact Or.inr hj2t
          obtain ⟨j, hj1, hj2⟩ := hex_pair
          have hz := branchWalk_zero_of_consec_false G hg0 (gapList S) b (fun _ => 1) j.1
            (by omega) hj1 hj2
          simp [hz]
    have hsum_restrict : ∑ b : Fin (gapList S).length → Bool,
        𝔼 v : V, branchWalk G g (gapList S) b (fun _ => 1) v =
        ∑ b ∈ univ.filter (fun b : Fin (gapList S).length → Bool =>
            univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∈ validGapSets #S),
          𝔼 v : V, branchWalk G g (gapList S) b (fun _ => 1) v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∈
          validGapSets #S
      · simp [hb]
      · simp [hb, hzero_outside b hb]
    rw [hsum_restrict]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    have hbij : ∑ b ∈ univ.filter (fun b : Fin (gapList S).length → Bool =>
          univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∈ validGapSets #S),
            |𝔼 v : V, branchWalk G g (gapList S) b (fun _ => 1) v| ≤
        ∑ b ∈ univ.filter (fun b : Fin (gapList S).length → Bool =>
          univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true) ∈ validGapSets #S),
          ((1 + |μ|) / (1 - |μ|)) ^ (((#S - 1 : ℕ) : ℝ) / 2) *
            lam ^ (∑ i ∈ univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true),
              gapAt S i) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hbr := abs_expect_branchWalk_le G hM0 hM1 hgM hgrms (gapList S) hds_pos b
      rw [hMpow] at hbr
      refine hbr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hprod_le : (∏ i : Fin (gapList S).length,
          if b i then G.spectralExpansion ^ (gapList S)[i.1] else 1) ≤
          ∏ i : Fin (gapList S).length, if b i then lam ^ (gapList S)[i.1] else 1 := by
        refine Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => ?_
        split_ifs
        · exact pow_le_pow_left₀ G.spectralExpansion_nonneg hlam _
        · exact le_rfl
      refine hprod_le.trans_eq ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      have hreindex : (∏ i : Fin (gapList S).length, if b i then lam ^ (gapList S)[i.1] else 1) =
          ∏ i : Fin (#S - 1), if b (i.cast hlen.symm) = true then lam ^ gapAt S i else 1 := by
        refine Finset.prod_bij (fun (i : Fin (gapList S).length) _ => i.cast hlen) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ c _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _; exact ⟨i.cast hlen.symm, mem_univ _, by ext; simp⟩
        · intro i _
          have hcast : (i.cast hlen).cast hlen.symm = i := by ext; simp
          rw [hcast]
          simp only [gapList, List.getElem_ofFn]
          rfl
      rw [hreindex, ← Finset.prod_filter]
    refine hbij.trans_eq ?_
    refine Finset.sum_bij (fun b _ =>
        univ.filter (fun i : Fin (#S - 1) => b (i.cast hlen.symm) = true)) ?_ ?_ ?_ ?_
    · intro b hb; exact (mem_filter.mp hb).2
    · intro b₁ _ b₂ _ heq
      funext i
      have hi : i.cast hlen ∈ univ.filter (fun j : Fin (#S - 1) => b₁ (j.cast hlen.symm) = true) ↔
          i.cast hlen ∈ univ.filter (fun j : Fin (#S - 1) => b₂ (j.cast hlen.symm) = true) := by
        rw [heq]
      simp only [mem_filter, mem_univ, true_and] at hi
      have hcast : (i.cast hlen).cast hlen.symm = i := by ext; simp
      rw [hcast] at hi
      exact Bool.eq_iff_iff.mpr hi
    · intro I hI
      refine ⟨fun i => decide (i.cast hlen ∈ I), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        convert hI using 1
        ext j; simp
      · ext j; simp
    · intro b _; rfl

/-- **Proposition 7 (second inequality)**: for $0 \le \lambda \le 1$ and $|S| \ge 1$,
$$\mathcal{E}_{G, \mathrm{val}}(\chi_S^\mu) \le
  \left(\frac{1 + |\mu|}{1 - |\mu|}\right)^{(|S|-1)/2} 2^{|S|} \cdot \lambda^{\Delta(S)/2}.$$ -/
theorem proposition7_second [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : |labelMean val| < 1)
    {lam : ℝ} (hlam : G.spectralExpansion ≤ lam) (hlam1 : lam ≤ 1)
    {t : ℕ} {S : Finset (Fin t)} (hcard : 1 ≤ #S) :
    walkError G val t (biasedChi (labelMean val) S) ≤
      ((1 + |labelMean val|) / (1 - |labelMean val|)) ^ (((#S - 1 : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ #S * lam ^ ((deltaTotal S : ℝ) / 2) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  have h1m : 0 < 1 - |labelMean val| := by linarith [abs_lt.mp hμ]
  have hfirst := proposition7_first G val hμ hlam hcard
  refine hfirst.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : ∀ I ∈ validGapSets #S,
      lam ^ (∑ i ∈ I, gapAt S i) ≤ lam ^ ((deltaTotal S : ℝ) / 2) := by
    intro I hI
    have hle := deltaTotal_le_two_mul_sum_gapAt hI
    have hreal : (deltaTotal S : ℝ) / 2 ≤ ((∑ i ∈ I, gapAt S i : ℕ) : ℝ) := by
      have : (deltaTotal S : ℝ) ≤ 2 * ((∑ i ∈ I, gapAt S i : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    by_cases hlam_eq : lam = 0
    · subst hlam_eq
      have hsum_pos : 0 < ∑ i ∈ I, gapAt S i := by
        unfold validGapSets at hI
        by_cases hk : 2 ≤ #S
        · rw [dite_eq_left hk] at hI
          have h0 := (mem_filter.mp hI).2.1
          exact (gapAt_pos S ⟨0, by omega⟩).trans_le
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)
        · rw [dite_eq_right hk] at hI; exact absurd hI (notMem_empty _)
      rw [zero_pow hsum_pos.ne']
      exact Real.rpow_nonneg le_rfl _
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_eq)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam1 hreal
  calc ∑ I ∈ validGapSets #S, lam ^ (∑ i ∈ I, gapAt S i)
      ≤ ∑ _I ∈ validGapSets #S, lam ^ ((deltaTotal S : ℝ) / 2) := Finset.sum_le_sum hterm
    _ = (#(validGapSets #S) : ℝ) * lam ^ ((deltaTotal S : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ #S * lam ^ ((deltaTotal S : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlam0 _)
        have hc : #(validGapSets #S) ≤ 2 ^ #S :=
          (card_validGapSets_le #S).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le #S 1))
        exact_mod_cast hc

end Proposition7

end Papers.lipics_icalp_2022_43
