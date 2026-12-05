module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Set.Functor

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.TakeDrop

/-!
# Preliminaries: Starred Semirings, Formal Series, and Preliminary Monads

This module formalizes Section 2 (Preliminaries) of Attou, Mignot, Miklarz, and Nicart,
*Monadic Expressions and their Derivatives* (`arXiv:2208.14724`, `main.tex:194-342`):

* Starred semirings (`StarredSemiring`) with `k⋆ = 1 + k * k⋆ = 1 + k⋆ * k`.
* Formal `K`-series over the free monoid `A*` (`FormalSeries A K`) with their semiring structure
  (Cauchy product), proper series star (`FormalSeries.star`), equivalence with the explicit
  non-empty factorization sum (`star_coeff_eq_factorization_sum`), and pointwise `n`-ary
  function application (`FormalSeries.applyOp`, Eq. (1)).
* Monadic `n`-ary lifting (`liftN`).
* The three preliminary monads of Section 2: `Option` (`Maybe`, Example 1; with unit semiring
  lemmas `optionPUnit_zero` and `optionPUnit_one`), `SetM` / `FinsetM` (`Set`, Example 2), and
  `LinComb K` (`LinComb(𝕂)`, Example 3), together with the semiring structures on their
  evaluations at `PUnit`.
-/

public section

namespace Papers.arxiv_2208_14724

universe u v

/-! ## Starred Semirings -/

/-- A starred semiring is a semiring endowed with a unary operation `kstar` satisfying
`k⋆ = 1 + k * k⋆ = 1 + k⋆ * k` (`main.tex:202-205`). -/
class StarredSemiring (K : Type u) extends Semiring K where
  /-- The unary star operation `k⋆`. -/
  kstar : K → K
  /-- Right unfolding axiom `k⋆ = 1 + k * k⋆`. -/
  kstar_eq_one_add_mul (k : K) : kstar k = 1 + k * kstar k
  /-- Left unfolding axiom `k⋆ = 1 + k⋆ * k`. -/
  kstar_eq_one_add_mul_left (k : K) : kstar k = 1 + kstar k * k

/-- In any starred semiring, `0⋆ = 1`. -/
@[simp]
theorem StarredSemiring.kstar_zero {K : Type u} [StarredSemiring K] :
    StarredSemiring.kstar (0 : K) = 1 := by
  rw [StarredSemiring.kstar_eq_one_add_mul, zero_mul, add_zero]

/-! ## Formal `K`-Series over `A*` -/

/-- A `K`-series over the free monoid `A*` is a function `List A → K` (`main.tex:212`). -/
@[ext]
structure FormalSeries (A : Type u) (K : Type v) where
  /-- Coefficient (weight) assigned to a word `w : List A`. -/
  coeff : List A → K

namespace FormalSeries

/-- Pointwise application of an `n`-ary function `f : (Fin n → K) → K` to `n` series
(Eq. (1), `main.tex:230-232`). -/
def applyOp {A : Type u} {K : Type v} {n : ℕ} (f : (Fin n → K) → K)
    (Ss : Fin n → FormalSeries A K) : FormalSeries A K :=
  ⟨fun w ↦ f (fun i ↦ (Ss i).coeff w)⟩

@[simp]
theorem applyOp_coeff {A : Type u} {K : Type v} {n : ℕ} (f : (Fin n → K) → K)
    (Ss : Fin n → FormalSeries A K) (w : List A) :
    (applyOp f Ss).coeff w = f (fun i ↦ (Ss i).coeff w) := by rfl

section Semiring

variable {A : Type u} {K : Type v} [Semiring K]

/-- Zero series `0(w) = 0` (`main.tex:220`). -/
instance : Zero (FormalSeries A K) where
  zero := ⟨fun _ ↦ 0⟩

/-- Unit series `1(ε) = 1`, `1(w) = 0` for `w ≠ ε` (`main.tex:215-219`). -/
instance : One (FormalSeries A K) where
  one := ⟨fun w ↦ if w = [] then 1 else 0⟩

/-- Pointwise addition `(S₁ + S₂)(w) = S₁(w) + S₂(w)` (`main.tex:221`). -/
instance : Add (FormalSeries A K) where
  add S₁ S₂ := ⟨fun w ↦ S₁.coeff w + S₂.coeff w⟩

/-- Cauchy product `(S₁ * S₂)(w) = ∑_{u · v = w} S₁(u) * S₂(v)` (`main.tex:222`). -/
instance : Mul (FormalSeries A K) where
  mul S₁ S₂ :=
    ⟨fun w ↦ ∑ i ∈ Finset.range (w.length + 1), S₁.coeff (w.take i) * S₂.coeff (w.drop i)⟩

@[simp]
theorem zero_coeff (w : List A) : (0 : FormalSeries A K).coeff w = 0 := by rfl

theorem one_coeff (w : List A) :
    (1 : FormalSeries A K).coeff w = if w = [] then 1 else 0 := by rfl

@[simp]
theorem one_coeff_nil : (1 : FormalSeries A K).coeff [] = 1 := by rfl

@[simp]
theorem one_coeff_cons (a : A) (w : List A) : (1 : FormalSeries A K).coeff (a :: w) = 0 := by rfl

@[simp]
theorem add_coeff (S₁ S₂ : FormalSeries A K) (w : List A) :
    (S₁ + S₂).coeff w = S₁.coeff w + S₂.coeff w := by rfl

theorem mul_coeff (S₁ S₂ : FormalSeries A K) (w : List A) :
    (S₁ * S₂).coeff w =
      ∑ i ∈ Finset.range (w.length + 1), S₁.coeff (w.take i) * S₂.coeff (w.drop i) := by rfl

@[simp]
theorem mul_coeff_nil (S₁ S₂ : FormalSeries A K) :
    (S₁ * S₂).coeff [] = S₁.coeff [] * S₂.coeff [] := by
  simp [mul_coeff]

/-- Splitting formula for the Cauchy product at a non-empty word `a :: w`. -/
theorem mul_coeff_cons (S₁ S₂ : FormalSeries A K) (a : A) (w : List A) :
    (S₁ * S₂).coeff (a :: w) =
      S₁.coeff [] * S₂.coeff (a :: w) +
        ∑ i ∈ Finset.range (w.length + 1),
          S₁.coeff (a :: w.take i) * S₂.coeff (w.drop i) := by
  rw [mul_coeff, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons, add_comm]

/-- Alternative splitting formula separating the `u = ε` term at the end. -/
theorem mul_coeff_reverse_split (S₁ S₂ : FormalSeries A K) (a : A) (w : List A) :
    (S₁ * S₂).coeff (a :: w) =
      (∑ i ∈ Finset.range (w.length + 1),
        S₁.coeff (a :: w.take i) * S₂.coeff (w.drop i)) +
        S₁.coeff [] * S₂.coeff (a :: w) := by
  rw [mul_coeff_cons, add_comm]

private theorem cauchy_assoc_aux (S₁ S₂ S₃ : FormalSeries A K) (w : List A) :
    ((S₁ * S₂) * S₃).coeff w = (S₁ * (S₂ * S₃)).coeff w := by
  simp only [mul_coeff]
  have h1 :
      ∑ j ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take j).length + 1),
          S₁.coeff ((w.take j).take i) * S₂.coeff ((w.take j).drop i)) * S₃.coeff (w.drop j) =
      ∑ j ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range (j + 1),
        S₁.coeff (w.take i) * S₂.coeff ((w.drop i).take (j - i)) * S₃.coeff (w.drop j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [List.length_take_of_le hjle, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_take, Nat.min_eq_left hile, List.drop_take]
  have h2 :
      ∑ i ∈ Finset.range (w.length + 1),
        S₁.coeff (w.take i) *
          (∑ k ∈ Finset.range ((w.drop i).length + 1),
            S₂.coeff ((w.drop i).take k) * S₃.coeff ((w.drop i).drop k)) =
      ∑ i ∈ Finset.range (w.length + 1), ∑ k ∈ Finset.range (w.length - i + 1),
        S₁.coeff (w.take i) * (S₂.coeff ((w.drop i).take k) * S₃.coeff (w.drop (i + k))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.length_drop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.drop_drop, Nat.add_comm]
  rw [h1, h2]
  have h3 :
      ∑ j ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range (j + 1),
        S₁.coeff (w.take i) * S₂.coeff ((w.drop i).take (j - i)) * S₃.coeff (w.drop j) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma fun j ↦ Finset.range (j + 1),
        S₁.coeff (w.take p.2) * S₂.coeff ((w.drop p.2).take (p.1 - p.2)) *
          S₃.coeff (w.drop p.1) := by
    rw [Finset.sum_sigma]
  have h4 :
      ∑ i ∈ Finset.range (w.length + 1), ∑ k ∈ Finset.range (w.length - i + 1),
        S₁.coeff (w.take i) * (S₂.coeff ((w.drop i).take k) * S₃.coeff (w.drop (i + k))) =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma fun i ↦ Finset.range (w.length - i + 1),
        S₁.coeff (w.take q.1) * (S₂.coeff ((w.drop q.1).take q.2) *
          S₃.coeff (w.drop (q.1 + q.2))) := by
    rw [Finset.sum_sigma]
  rw [h3, h4]
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    cases p₁ with | mk j₁ i₁ =>
    cases p₂ with | mk j₂ i₂ =>
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hj : j₁ = j₂ := by omega
    subst hj
    have hi : i₁ = i₂ := heq.1
    subst hi
    rfl
  · intro q hq
    cases q with | mk i k =>
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨i + k, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨trivial, Nat.add_sub_cancel_left i k⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hle : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
    rw [Nat.add_sub_cancel' hle, mul_assoc]

/-- The semiring structure on `K`-series over `A*` (`main.tex:213-223`). -/
instance : Semiring (FormalSeries A K) where
  add := (· + ·)
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  add_comm a b := by ext w; exact add_comm _ _
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc a b c := by ext w; exact cauchy_assoc_aux a b c w
  one := 1
  one_mul a := by
    ext w
    rw [mul_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hne
      have htake : w.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      simp [one_coeff, htake]
    · intro h; simp at h
  mul_one a := by
    ext w
    rw [mul_coeff]
    rw [Finset.sum_eq_single w.length]
    · simp
    · intro i hi hne
      have hlt : i < w.length := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      have hdrop : w.drop i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      simp [one_coeff, hdrop]
    · intro h; simp at h
  left_distrib a b c := by
    ext w
    simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext w
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    ext w
    simp [mul_coeff]
  mul_zero a := by
    ext w
    simp [mul_coeff]

/-- Characteristic series of a single symbol `a ∈ A`: `1` on `[a]`, `0` otherwise
(`main.tex:438-442`). -/
noncomputable def char (a : A) : FormalSeries A K :=
  ⟨fun w ↦ by classical exact if w = [a] then 1 else 0⟩

@[simp]
theorem char_coeff_nil (a : A) : (char a : FormalSeries A K).coeff [] = 0 := by
  classical simp [char]

theorem char_coeff_cons (a b : A) (w : List A) :
    (char b : FormalSeries A K).coeff (a :: w) =
      by classical exact if a = b ∧ w = [] then 1 else 0 := by
  classical simp [char]

/-- Left scalar multiplication `(α ⊙ S)(w) = α * S(w)` (`main.tex:452`). -/
def lsmul (α : K) (S : FormalSeries A K) : FormalSeries A K :=
  ⟨fun w ↦ α * S.coeff w⟩

/-- Right scalar multiplication `(S ⊙ α)(w) = S(w) * α` (`main.tex:453`). -/
def rsmul (S : FormalSeries A K) (α : K) : FormalSeries A K :=
  ⟨fun w ↦ S.coeff w * α⟩

@[simp]
theorem lsmul_coeff (α : K) (S : FormalSeries A K) (w : List A) :
    (lsmul α S).coeff w = α * S.coeff w := by rfl

@[simp]
theorem rsmul_coeff (S : FormalSeries A K) (α : K) (w : List A) :
    (rsmul S α).coeff w = S.coeff w * α := by rfl

/-- A formal series `S` is *proper* if `S(ε) = 0` (`main.tex:224`). -/
def IsProper (S : FormalSeries A K) : Prop := S.coeff [] = 0

theorem isProper_iff (S : FormalSeries A K) : S.IsProper ↔ S.coeff [] = 0 := Iff.rfl

/-- Coefficient of the star series `S⋆`, defined recursively on word length (`main.tex:226-228`).
For every proper series `S`, this agrees with the explicit sum over non-empty factorizations
(see `star_coeff_eq_factorization_sum`). -/
def starCoeff (S : FormalSeries A K) : List A → K
  | [] => 1
  | a :: v =>
      ∑ i ∈ Finset.range (v.length + 1),
        S.coeff (a :: v.take i) * starCoeff S (v.drop i)
termination_by w => w.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- The star `S⋆` of a formal series (`main.tex:224-228`). -/
def star (S : FormalSeries A K) : FormalSeries A K :=
  ⟨starCoeff S⟩

@[simp]
theorem star_coeff_nil (S : FormalSeries A K) : (star S).coeff [] = 1 := by
  simp [star, starCoeff]

theorem star_coeff_cons (S : FormalSeries A K) (a : A) (v : List A) :
    (star S).coeff (a :: v) =
      ∑ i ∈ Finset.range (v.length + 1),
        S.coeff (a :: v.take i) * (star S).coeff (v.drop i) := by
  simp only [star]
  rw [starCoeff]

/-- Enumeration of all factorizations `w = u₁ ++ ⋯ ++ uₙ` with each `uⱼ ≠ []`
(`main.tex:227`). -/
def nonEmptyFactorizations : List A → List (List (List A))
  | [] => [[]]
  | a :: v =>
      (List.range (v.length + 1)).flatMap fun i ↦
        (nonEmptyFactorizations (v.drop i)).map fun rest ↦
          (a :: v.take i) :: rest
termination_by w => w.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Every factorization in `nonEmptyFactorizations w` consists of non-empty words whose
concatenation is `w`, and conversely every such factorization appears. -/
theorem mem_nonEmptyFactorizations_iff (w : List A) (us : List (List A)) :
    us ∈ nonEmptyFactorizations w ↔ (∀ u ∈ us, u ≠ []) ∧ us.flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w us with
  | _ n ih =>
    cases w with
    | nil =>
      rw [nonEmptyFactorizations]
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hne, hflat⟩
        cases us with
        | nil => rfl
        | cons u rest =>
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
          exact absurd hflat.1 (hne u (List.mem_cons_self ..))
    | cons a v =>
      rw [nonEmptyFactorizations]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, rest, hrest, rfl⟩
        have hlen : (v.drop i).length < n := by
          rw [← hn, List.length_drop, List.length_cons]; omega
        obtain ⟨hne, hflat⟩ := (ih _ hlen (v.drop i) rest rfl).mp hrest
        refine ⟨?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp
          · exact hne u hu'
        · simp [hflat]
      · rintro ⟨hne, hflat⟩
        cases us with
        | nil => simp at hflat
        | cons u rest =>
          have hu_ne : u ≠ [] := hne u (List.mem_cons_self ..)
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons b u' =>
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            obtain ⟨rfl, hv⟩ := hflat
            have hu'_le : u'.length ≤ v.length := by
              rw [← hv, List.length_append]; omega
            refine ⟨u'.length, Nat.lt_succ_of_le hu'_le, rest, ?_, ?_⟩
            · have hlen : (v.drop u'.length).length < n := by
                rw [← hn, List.length_drop, List.length_cons]; omega
              rw [ih _ hlen (v.drop u'.length) rest rfl]
              refine ⟨fun x hx ↦ hne x (List.mem_cons_of_mem _ hx), ?_⟩
              rw [← hv, List.drop_left]
            · simp [← hv]

/-- `nonEmptyFactorizations w` has no duplicate factorizations. -/
theorem nodup_nonEmptyFactorizations (w : List A) : (nonEmptyFactorizations w).Nodup := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil =>
      rw [nonEmptyFactorizations]
      exact List.nodup_singleton _
    | cons a v =>
      rw [nonEmptyFactorizations, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hlen : (v.drop i).length < n := by
          rw [← hn, List.length_drop, List.length_cons]; omega
        exact (ih _ hlen (v.drop i) rfl).map (List.cons_injective (a := a :: v.take i))
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro us h₁ h₂
        simp only [List.mem_map] at h₁ h₂
        obtain ⟨r₁, _, rfl⟩ := h₁
        obtain ⟨r₂, _, heq⟩ := h₂
        simp only [List.cons.injEq] at heq
        have htake := congrArg List.length heq.1.2
        simp only [List.mem_range] at hi hj
        rw [List.length_take_of_le (Nat.lt_succ_iff.mp hi),
          List.length_take_of_le (Nat.lt_succ_iff.mp hj)] at htake
        exact hij htake.symm

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List K) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_range_map_sum (n : ℕ) (f : ℕ → K) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- `starCoeff` coincides exactly with the explicit sum over all non-empty factorizations
`w = u₁ ⋯ uₙ` (`main.tex:226-228`). -/
theorem star_coeff_eq_factorization_sum (S : FormalSeries A K) (w : List A) :
    (star S).coeff w =
      ((nonEmptyFactorizations w).map fun us ↦ (us.map S.coeff).prod).sum := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil =>
      rw [star_coeff_nil, nonEmptyFactorizations]
      simp
    | cons a v =>
      rw [star_coeff_cons, nonEmptyFactorizations]
      rw [List.map_flatMap, list_sum_flatMap, list_range_map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlen : (v.drop i).length < n := by
        rw [← hn, List.length_drop, List.length_cons]; omega
      rw [ih _ hlen (v.drop i) rfl, List.map_map]
      have hmul :
          ∀ l : List (List (List A)),
            S.coeff (a :: v.take i) * (l.map fun us ↦ (us.map S.coeff).prod).sum =
              (l.map fun rest ↦ (((a :: v.take i) :: rest).map S.coeff).prod).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, ihx]
      exact hmul (nonEmptyFactorizations (v.drop i))

/-- Right star unfolding identity `S⋆ = 1 + S * S⋆` for a proper series `S`. -/
theorem star_eq_one_add_mul {S : FormalSeries A K} (hS : S.IsProper) :
    star S = 1 + S * star S := by
  ext w
  cases w with
  | nil =>
    simp only [IsProper] at hS
    simp [hS]
  | cons a v =>
    rw [star_coeff_cons, add_coeff, one_coeff_cons, zero_add, mul_coeff_cons]
    simp only [IsProper] at hS
    simp [hS]

/-- Left star unfolding identity `S⋆ = 1 + S⋆ * S` for a proper series `S`. -/
theorem star_eq_one_add_mul_left {S : FormalSeries A K} (hS : S.IsProper) :
    star S = 1 + star S * S := by
  ext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil =>
      simp only [IsProper] at hS
      simp [hS]
    | cons a v =>
      have hright : (star S).coeff (a :: v) = (S * star S).coeff (a :: v) := by
        have h := congrArg (fun T ↦ T.coeff (a :: v)) (star_eq_one_add_mul hS)
        simpa using h
      rw [add_coeff, one_coeff_cons, zero_add]
      have hmul_assoc :
          (S * star S).coeff (a :: v) = (S * (1 + star S * S)).coeff (a :: v) := by
        rw [mul_coeff_cons, mul_coeff_cons]
        simp only [IsProper] at hS
        rw [hS, zero_mul, zero_mul, zero_add, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlen : (v.drop i).length < n := by
          rw [← hn, List.length_drop, List.length_cons]; omega
        rw [ih _ hlen (v.drop i) rfl]
      rw [hright, hmul_assoc, mul_add, mul_one, ← mul_assoc]
      have hfold : S + S * star S * S = (1 + S * star S) * S := by
        rw [add_mul, one_mul]
      rw [hfold, ← star_eq_one_add_mul hS]

end Semiring

end FormalSeries

/-! ## Monadic `n`-ary Lifting -/

/-- Monadic lifting of an `n`-ary function (`main.tex:331-336`):
`liftN f (m₁, ..., mₙ) = m₁ >>= fun s₁ ↦ ⋯ mₙ >>= fun sₙ ↦ pure (f (s₁, ..., sₙ))`. -/
def liftN {M : Type u → Type u} [Monad M] :
    ∀ {n : ℕ} {α : Fin n → Type u} {β : Type u},
      (((i : Fin n) → α i) → β) → ((i : Fin n) → M (α i)) → M β
  | 0, _, _, f, _ => pure (f fun i ↦ Fin.elim0 i)
  | _ + 1, _, _, f, ms =>
      ms 0 >>= fun s₀ ↦
        liftN (fun rest ↦ f (Fin.cons s₀ rest)) (fun i ↦ ms i.succ)

@[simp]
theorem liftN_zero {M : Type u → Type u} [Monad M] {α : Fin 0 → Type u} {β : Type u}
    (f : ((i : Fin 0) → α i) → β) (ms : (i : Fin 0) → M (α i)) :
    liftN f ms = pure (f fun i ↦ Fin.elim0 i) := by rfl

theorem liftN_succ {M : Type u → Type u} [Monad M] {n : ℕ}
    {α : Fin (n + 1) → Type u} {β : Type u}
    (f : ((i : Fin (n + 1)) → α i) → β) (ms : (i : Fin (n + 1)) → M (α i)) :
    liftN f ms =
      ms 0 >>= fun s₀ ↦
        liftN (fun rest ↦ f (Fin.cons s₀ rest)) (fun i ↦ ms i.succ) := by rfl

/-- `liftN` on `Option` applied to all `some` values returns `some (f v)`. -/
theorem liftN_option_some {n : ℕ} {α : Fin n → Type u} {β : Type u}
    (f : ((i : Fin n) → α i) → β) (v : (i : Fin n) → α i) :
    liftN (M := Option) f (fun i ↦ some (v i)) = some (f v) := by
  induction n with
  | zero =>
    rw [liftN_zero]
    change some (f fun i ↦ Fin.elim0 i) = some (f v)
    exact congrArg some (congrArg f (funext fun i ↦ Fin.elim0 i))
  | succ k ih =>
    rw [liftN_succ]
    change liftN (M := Option) (fun rest ↦ f (Fin.cons (v 0) rest))
      (fun i ↦ some (v i.succ)) = some (f v)
    rw [ih (fun rest ↦ f (Fin.cons (v 0) rest)) (fun i ↦ v i.succ)]
    congr 1; exact congrArg f (Fin.cons_self_tail v)

/-- `liftN` on `Option` is `some` iff every argument is `some`. -/
theorem liftN_option_isSome_iff {n : ℕ} {α : Fin n → Type u} {β : Type u}
    (f : ((i : Fin n) → α i) → β) (ms : (i : Fin n) → Option (α i)) :
    (liftN (M := Option) f ms).isSome ↔ ∀ i, (ms i).isSome := by
  induction n with
  | zero =>
    rw [liftN_zero]
    simp
  | succ k ih =>
    rw [liftN_succ]
    cases h0 : ms 0 with
    | none =>
      change (none : Option β).isSome = true ↔ _
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, by simp [h0]⟩
    | some s₀ =>
      change (liftN (M := Option) (fun rest ↦ f (Fin.cons s₀ rest))
        (fun i ↦ ms i.succ)).isSome = true ↔ _
      rw [ih]
      constructor
      · intro h i
        refine Fin.cases ?_ (fun j ↦ h j) i
        simp [h0]
      · intro h j
        exact h j.succ

/-- Extracting the value of `liftN` on `Option` when all arguments are `some`. -/
theorem liftN_option_eq_some {n : ℕ} {α : Fin n → Type u} {β : Type u}
    (f : ((i : Fin n) → α i) → β) (ms : (i : Fin n) → Option (α i))
    (h : ∀ i, (ms i).isSome) :
    liftN (M := Option) f ms = some (f (fun i ↦ (ms i).get (h i))) := by
  have hms : ms = fun i ↦ some ((ms i).get (h i)) := by
    funext i; exact (Option.some_get (h i)).symm
  conv_lhs => rw [hms]
  exact liftN_option_some f (fun i ↦ (ms i).get (h i))

/-! ## Preliminary Monads (Examples 1–3, `main.tex:271-322`) -/

/-- Scoped zero `none` on `Option PUnit`. -/
scoped instance instZeroOptionPUnit : Zero (Option PUnit.{u + 1}) where
  zero := none

/-- Scoped one `some PUnit.unit` on `Option PUnit`. -/
scoped instance instOneOptionPUnit : One (Option PUnit.{u + 1}) where
  one := some PUnit.unit

/-- Scoped addition (logical OR) on `Option PUnit`. -/
scoped instance instAddOptionPUnit : Add (Option PUnit.{u + 1}) where
  add a b := match a, b with
    | none, m => m
    | some PUnit.unit, _ => some PUnit.unit

/-- Scoped multiplication (logical AND) on `Option PUnit`. -/
scoped instance instMulOptionPUnit : Mul (Option PUnit.{u + 1}) where
  mul a b := match a, b with
    | some PUnit.unit, some PUnit.unit => some PUnit.unit
    | _, _ => none

/-- Scoped Boolean-like semiring structure on `Option PUnit` (`main.tex:591-609`):
`0 = none`, `1 = some PUnit.unit`, addition is logical OR, multiplication is logical AND. -/
scoped instance instSemiringOptionPUnit : Semiring (Option PUnit.{u + 1}) where
  add := (· + ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := 0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := 1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

/-- Scoped starred semiring structure on `Option PUnit`, with `k⋆ = some PUnit.unit`. -/
scoped instance instStarredSemiringOptionPUnit : StarredSemiring (Option PUnit.{u + 1}) where
  kstar _ := some PUnit.unit
  kstar_eq_one_add_mul k := by cases k <;> rfl
  kstar_eq_one_add_mul_left k := by cases k <;> rfl

theorem optionPUnit_zero : (0 : Option PUnit.{u + 1}) = none := by rfl

theorem optionPUnit_one : (1 : Option PUnit.{u + 1}) = some PUnit.unit := by rfl

theorem optionPUnit_add_eq_some_iff (x y : Option PUnit.{u + 1}) :
    x + y = some PUnit.unit ↔ x = some PUnit.unit ∨ y = some PUnit.unit := by
  cases x with
  | none =>
    cases y with
    | none => change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ _; simp
    | some u => cases u; change some PUnit.unit = some PUnit.unit ↔ _; simp
  | some u =>
    cases u
    cases y with
    | none => change some PUnit.unit = some PUnit.unit ↔ _; simp
    | some v => cases v; change some PUnit.unit = some PUnit.unit ↔ _; simp

theorem optionPUnit_mul_eq_some_iff (x y : Option PUnit.{u + 1}) :
    x * y = some PUnit.unit ↔ x = some PUnit.unit ∧ y = some PUnit.unit := by
  cases x with
  | none =>
    cases y with
    | none => change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ _; simp
    | some u => cases u; change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ _; simp
  | some u =>
    cases u
    cases y with
    | none => change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ _; simp
    | some v => cases v; change some PUnit.unit = some PUnit.unit ↔ _; simp

/-- Scoped zero `∅` on `SetM PUnit`. -/
scoped instance instZeroSetMPUnit : Zero (SetM PUnit.{u + 1}) where
  zero := (∅ : Set PUnit.{u + 1})

/-- Scoped one `{PUnit.unit}` on `SetM PUnit`. -/
scoped instance instOneSetMPUnit : One (SetM PUnit.{u + 1}) where
  one := ({PUnit.unit} : Set PUnit.{u + 1})

/-- Scoped addition (union) on `SetM PUnit`. -/
scoped instance instAddSetMPUnit : Add (SetM PUnit.{u + 1}) where
  add a b := (Set.union a b : Set PUnit.{u + 1})

/-- Scoped multiplication (intersection) on `SetM PUnit`. -/
scoped instance instMulSetMPUnit : Mul (SetM PUnit.{u + 1}) where
  mul a b := (Set.inter a b : Set PUnit.{u + 1})

/-- Scoped Boolean-like semiring structure on `SetM PUnit` (`main.tex:630-635`):
`0 = ∅`, `1 = {PUnit.unit}`, addition is union, multiplication is intersection. -/
scoped instance instSemiringSetMPUnit : Semiring (SetM PUnit.{u + 1}) where
  add := (· + ·)
  add_assoc := Set.union_assoc
  zero := 0
  zero_add := Set.empty_union
  add_zero := Set.union_empty
  add_comm := Set.union_comm
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc := Set.inter_assoc
  one := 1
  one_mul a := by
    change ({PUnit.unit} : Set PUnit.{u + 1}) ∩ a.run = a.run
    exact Set.inter_eq_right.mpr fun ⟨⟩ _ ↦ rfl
  mul_one a := by
    change a.run ∩ ({PUnit.unit} : Set PUnit.{u + 1}) = a.run
    exact Set.inter_eq_left.mpr fun ⟨⟩ _ ↦ rfl
  left_distrib := Set.inter_union_distrib_left
  right_distrib := Set.union_inter_distrib_right
  zero_mul := Set.empty_inter
  mul_zero := Set.inter_empty

/-- The finite-set monad `FinsetM` modeling the finitary `Set` support of Section 4
(`main.tex:294-305, 624-648`), where `toExp` sums finitely many expressions. -/
@[ext]
structure FinsetM (α : Type u) where
  /-- Underlying finite set. -/
  toFinset : Finset α

namespace FinsetM

/-- Functor, `pure`, and `bind` for `FinsetM` (`pure s = {s}`, `bind R f = ⋃ r ∈ R, f r`). -/
noncomputable instance : Monad FinsetM where
  pure a := ⟨{a}⟩
  bind R f := by
    classical exact ⟨R.toFinset.biUnion (fun r ↦ (f r).toFinset)⟩
  map f R := by
    classical exact ⟨R.toFinset.image f⟩

@[simp]
theorem pure_toFinset {α : Type u} (a : α) : (pure a : FinsetM α).toFinset = {a} := by rfl

theorem mem_bind_iff {α β : Type u} (R : FinsetM α) (f : α → FinsetM β) (b : β) :
    b ∈ (R >>= f).toFinset ↔ ∃ a ∈ R.toFinset, b ∈ (f a).toFinset := by
  classical
  change b ∈ R.toFinset.biUnion (fun r ↦ (f r).toFinset) ↔ _
  exact Finset.mem_biUnion

theorem mem_map_iff {α β : Type u} (f : α → β) (R : FinsetM α) (b : β) :
    b ∈ (f <$> R).toFinset ↔ ∃ a ∈ R.toFinset, f a = b := by
  classical
  change b ∈ R.toFinset.image f ↔ _
  exact Finset.mem_image

/-- `FinsetM` is a lawful monad (`main.tex:294-305`). -/
noncomputable instance : LawfulMonad FinsetM := LawfulMonad.mk'
  (id_map := fun R ↦ by
    ext x; simp [mem_map_iff])
  (pure_bind := fun a f ↦ by
    ext x; simp [mem_bind_iff])
  (bind_assoc := fun R f g ↦ by
    ext x
    simp only [mem_bind_iff]
    constructor
    · rintro ⟨b, ⟨a, ha, hb⟩, hx⟩; exact ⟨a, ha, b, hb, hx⟩
    · rintro ⟨a, ha, b, hb, hx⟩; exact ⟨b, ⟨a, ha, hb⟩, hx⟩)
  (bind_pure_comp := fun f R ↦ by
    ext x
    simp only [mem_bind_iff, mem_map_iff, pure_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩⟩)

/-- Zero element `∅` of `FinsetM PUnit`. -/
instance : Zero (FinsetM PUnit.{u + 1}) where
  zero := ⟨∅⟩

/-- Unit element `{PUnit.unit}` of `FinsetM PUnit`. -/
instance : One (FinsetM PUnit.{u + 1}) where
  one := ⟨{PUnit.unit}⟩

/-- Addition (union) on `FinsetM PUnit`. -/
noncomputable instance : Add (FinsetM PUnit.{u + 1}) where
  add a b := by classical exact ⟨a.toFinset ∪ b.toFinset⟩

/-- Multiplication (intersection) on `FinsetM PUnit`. -/
noncomputable instance : Mul (FinsetM PUnit.{u + 1}) where
  mul a b := by classical exact ⟨a.toFinset ∩ b.toFinset⟩

@[simp]
theorem zero_toFinset : (0 : FinsetM PUnit.{u + 1}).toFinset = ∅ := by rfl

@[simp]
theorem one_toFinset : (1 : FinsetM PUnit.{u + 1}).toFinset = {PUnit.unit} := by rfl

theorem mem_add_toFinset (a b : FinsetM PUnit.{u + 1}) (x : PUnit.{u + 1}) :
    x ∈ (a + b).toFinset ↔ x ∈ a.toFinset ∨ x ∈ b.toFinset := by
  classical exact Finset.mem_union

theorem mem_mul_toFinset (a b : FinsetM PUnit.{u + 1}) (x : PUnit.{u + 1}) :
    x ∈ (a * b).toFinset ↔ x ∈ a.toFinset ∧ x ∈ b.toFinset := by
  classical exact Finset.mem_inter

/-- Semiring structure on `FinsetM PUnit` (`+ = ∪`, `* = ∩`, `1 = {()}`, `0 = ∅`,
`main.tex:630-635`). -/
noncomputable instance : Semiring (FinsetM PUnit.{u + 1}) where
  add := (· + ·)
  add_assoc a b c := by ext x; simp [mem_add_toFinset, or_assoc]
  zero := 0
  zero_add a := by ext x; simp [mem_add_toFinset]
  add_zero a := by ext x; simp [mem_add_toFinset]
  add_comm a b := by ext x; simp [mem_add_toFinset, or_comm]
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc a b c := by ext x; simp [mem_mul_toFinset, and_assoc]
  one := 1
  one_mul a := by ext ⟨⟩; simp [mem_mul_toFinset]
  mul_one a := by ext ⟨⟩; simp [mem_mul_toFinset]
  left_distrib a b c := by ext x; simp [mem_add_toFinset, mem_mul_toFinset, and_or_left]
  right_distrib a b c := by ext x; simp [mem_add_toFinset, mem_mul_toFinset, or_and_right]
  zero_mul a := by ext x; simp [mem_mul_toFinset]
  mul_zero a := by ext x; simp [mem_mul_toFinset]

/-- Starred semiring structure on `FinsetM PUnit`, with `k⋆ = {()}`. -/
noncomputable instance : StarredSemiring (FinsetM PUnit.{u + 1}) where
  kstar _ := 1
  kstar_eq_one_add_mul k := by ext ⟨⟩; simp [mem_add_toFinset]
  kstar_eq_one_add_mul_left k := by ext ⟨⟩; simp [mem_add_toFinset]

end FinsetM

/-- The `LinComb(𝕂)` monad of finite formal `K`-linear combinations (Example 3,
`main.tex:307-322`), represented canonically via Mathlib's `Finsupp`. -/
@[ext]
structure LinComb (K : Type u) [Semiring K] (α : Type u) where
  /-- Underlying finitely supported function `α →₀ K`. -/
  toFinsupp : α →₀ K

namespace LinComb

variable {K : Type u} [Semiring K]

/-- Left scalar action `k ⊗ R = ⊞_{(k', r) ∈ R} (k * k', r)` (`main.tex:320`). -/
noncomputable def smulLC {α : Type u} (k : K) (R : LinComb K α) : LinComb K α :=
  ⟨R.toFinsupp.mapRange (k * ·) (mul_zero k)⟩

/-- Addition `R₁ ⊞ R₂` of formal linear combinations (`main.tex:310`). -/
noncomputable instance {α : Type u} : Add (LinComb K α) where
  add R₁ R₂ := ⟨R₁.toFinsupp + R₂.toFinsupp⟩

/-- Empty linear combination `0`. -/
instance {α : Type u} : Zero (LinComb K α) where
  zero := ⟨0⟩

@[simp]
theorem add_toFinsupp {α : Type u} (R₁ R₂ : LinComb K α) :
    (R₁ + R₂).toFinsupp = R₁.toFinsupp + R₂.toFinsupp := by rfl

@[simp]
theorem zero_toFinsupp {α : Type u} : (0 : LinComb K α).toFinsupp = 0 := by rfl

@[simp]
theorem smulLC_toFinsupp_apply {α : Type u} (k : K) (R : LinComb K α) (a : α) :
    (smulLC k R).toFinsupp a = k * R.toFinsupp a := by
  simp [smulLC]

@[simp]
theorem smulLC_zero {α : Type u} (R : LinComb K α) : smulLC (0 : K) R = 0 := by
  ext a; simp

@[simp]
theorem smulLC_one {α : Type u} (R : LinComb K α) : smulLC (1 : K) R = R := by
  ext a; simp

theorem smulLC_add {α : Type u} (k : K) (R₁ R₂ : LinComb K α) :
    smulLC k (R₁ + R₂) = smulLC k R₁ + smulLC k R₂ := by
  ext a; simp [mul_add]

theorem add_smulLC {α : Type u} (k₁ k₂ : K) (R : LinComb K α) :
    smulLC (k₁ + k₂) R = smulLC k₁ R + smulLC k₂ R := by
  ext a; simp [add_mul]

theorem mul_smulLC {α : Type u} (k₁ k₂ : K) (R : LinComb K α) :
    smulLC (k₁ * k₂) R = smulLC k₁ (smulLC k₂ R) := by
  ext a; simp [mul_assoc]

/-- Commutative monoid structure on `LinComb K α` under formal sum `⊞`. -/
noncomputable instance {α : Type u} : AddCommMonoid (LinComb K α) where
  add := (· + ·)
  add_assoc a b c := by ext x; simp [add_assoc]
  zero := 0
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  nsmul := nsmulRec

/-- Singleton linear combination `(k, a)`. -/
noncomputable def single {α : Type u} (a : α) (k : K) : LinComb K α :=
  ⟨Finsupp.single a k⟩

@[simp]
theorem single_toFinsupp {α : Type u} (a : α) (k : K) :
    (single a k).toFinsupp = Finsupp.single a k := by rfl

/-- Monad structure on `LinComb K` (`main.tex:311-320`):
`pure s = (1, s)`, `bind R f = ⊞_{(k, r) ∈ R} k ⊗ f(r)`, `map f R = ⊞_{(k, r) ∈ R} (k, f(r))`. -/
noncomputable instance : Monad (LinComb K) where
  pure s := single s 1
  bind R f := ⟨R.toFinsupp.sum fun r k ↦ (smulLC k (f r)).toFinsupp⟩
  map f R := ⟨R.toFinsupp.mapDomain f⟩

@[simp]
theorem pure_toFinsupp {α : Type u} (s : α) :
    (pure s : LinComb K α).toFinsupp = Finsupp.single s 1 := by rfl

theorem bind_toFinsupp {α β : Type u} (R : LinComb K α) (f : α → LinComb K β) :
    (R >>= f).toFinsupp = R.toFinsupp.sum fun r k ↦ (smulLC k (f r)).toFinsupp := by rfl

theorem bind_toFinsupp_apply {α β : Type u} (R : LinComb K α) (f : α → LinComb K β) (b : β) :
    (R >>= f).toFinsupp b = R.toFinsupp.sum fun r k ↦ k * (f r).toFinsupp b := by
  rw [bind_toFinsupp, Finsupp.sum_apply]
  rfl

theorem map_toFinsupp {α β : Type u} (f : α → β) (R : LinComb K α) :
    (f <$> R).toFinsupp = R.toFinsupp.mapDomain f := by rfl

theorem bind_add {α β : Type u} (R₁ R₂ : LinComb K α) (f : α → LinComb K β) :
    ((R₁ + R₂) >>= f) = (R₁ >>= f) + (R₂ >>= f) := by
  ext b
  simp only [bind_toFinsupp_apply, add_toFinsupp, Finsupp.add_apply]
  exact Finsupp.sum_add_index' (f := R₁.toFinsupp) (g := R₂.toFinsupp)
    (h := fun r k ↦ k * (f r).toFinsupp b)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem bind_smulLC {α β : Type u} (k : K) (R : LinComb K α) (f : α → LinComb K β) :
    (smulLC k R >>= f) = smulLC k (R >>= f) := by
  ext b
  simp only [bind_toFinsupp_apply, smulLC_toFinsupp_apply]
  change (∑ a ∈ (smulLC k R).toFinsupp.support, (smulLC k R).toFinsupp a * (f a).toFinsupp b) =
    k * ∑ a ∈ R.toFinsupp.support, R.toFinsupp a * (f a).toFinsupp b
  rw [Finset.mul_sum]
  have hsub : (smulLC k R).toFinsupp.support ⊆ R.toFinsupp.support := by
    intro a ha
    rw [Finsupp.mem_support_iff] at ha ⊢
    intro h0
    apply ha
    simp [h0]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_assoc]
  · intro a _ ha
    rw [Finsupp.notMem_support_iff] at ha
    rw [ha, zero_mul]

/-- `LinComb K` is a lawful monad for every semiring `K` (`main.tex:307-322`). -/
noncomputable instance : LawfulMonad (LinComb K) := LawfulMonad.mk'
  (id_map := fun R ↦ by
    ext x
    rw [map_toFinsupp, Finsupp.mapDomain_id])
  (pure_bind := fun s f ↦ by
    ext b
    rw [bind_toFinsupp_apply]
    change (Finsupp.single s (1 : K)).sum (fun r k ↦ k * (f r).toFinsupp b) = (f s).toFinsupp b
    rw [Finsupp.sum_single_index (zero_mul _), one_mul])
  (bind_assoc := fun R f g ↦ by
    ext c
    simp only [bind_toFinsupp_apply]
    have hsum :
        ((R >>= f).toFinsupp.sum fun b k ↦ k * (g b).toFinsupp c) =
          R.toFinsupp.sum fun a k ↦
            ((smulLC k (f a)).toFinsupp.sum fun b k' ↦ k' * (g b).toFinsupp c) := by
      rw [bind_toFinsupp]
      exact Finsupp.sum_sum_index
        (fun _ ↦ zero_mul _)
        (fun _ _ _ ↦ add_mul _ _ _)
    rw [hsum]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    have hsmul := congrArg (fun T : LinComb K _ ↦ T.toFinsupp c)
      (bind_smulLC (R.toFinsupp a) (f a) g)
    simpa [bind_toFinsupp_apply] using hsmul)
  (bind_pure_comp := fun f R ↦ by
    apply LinComb.ext
    rw [bind_toFinsupp, map_toFinsupp]
    change R.toFinsupp.sum (fun r k ↦ (smulLC k (single (f r) 1)).toFinsupp) =
      R.toFinsupp.sum (fun r k ↦ Finsupp.single (f r) k)
    refine Finsupp.sum_congr fun a _ ↦ ?_
    ext x
    simp [smulLC, single, Finsupp.mapRange_single])

/-- Scalar value extracted from `LinComb K PUnit` (`main.tex:340`). -/
def toScalar (x : LinComb K PUnit.{u + 1}) : K := x.toFinsupp PUnit.unit

theorem toScalar_eq_apply (x : LinComb K PUnit.{u + 1}) :
    toScalar x = x.toFinsupp PUnit.unit := by rfl

/-- Embedding `K → LinComb K PUnit` sending `k` to `(k, ⊤)`. -/
noncomputable def ofScalar (k : K) : LinComb K PUnit.{u + 1} := single PUnit.unit k

@[simp]
theorem ofScalar_toFinsupp (k : K) :
    (ofScalar k).toFinsupp = Finsupp.single PUnit.unit k := by rfl

@[simp]
theorem toScalar_ofScalar (k : K) : toScalar (ofScalar k) = k := by
  simp [toScalar, ofScalar]

@[simp]
theorem ofScalar_toScalar (x : LinComb K PUnit.{u + 1}) : ofScalar (toScalar x) = x := by
  apply LinComb.ext
  exact Finsupp.ext fun ⟨⟩ ↦ by simp [toScalar, ofScalar]

/-- Unit `(1, ⊤)` of `LinComb K PUnit`. -/
noncomputable instance : One (LinComb K PUnit.{u + 1}) where
  one := ofScalar 1

/-- Multiplication `(k, ⊤) * (k', ⊤) = (k * k', ⊤)` on `LinComb K PUnit`. -/
noncomputable instance : Mul (LinComb K PUnit.{u + 1}) where
  mul x y := ofScalar (toScalar x * toScalar y)

@[simp]
theorem toScalar_zero : toScalar (0 : LinComb K PUnit.{u + 1}) = 0 := by rfl

@[simp]
theorem toScalar_one : toScalar (1 : LinComb K PUnit.{u + 1}) = 1 := by
  change toScalar (ofScalar 1) = 1
  exact toScalar_ofScalar 1

@[simp]
theorem toScalar_add (x y : LinComb K PUnit.{u + 1}) :
    toScalar (x + y) = toScalar x + toScalar y := by
  simp [toScalar]

@[simp]
theorem toScalar_mul (x y : LinComb K PUnit.{u + 1}) :
    toScalar (x * y) = toScalar x * toScalar y := by
  change toScalar (ofScalar (toScalar x * toScalar y)) = _
  exact toScalar_ofScalar _

/-- Extensionality for `LinComb K PUnit` via scalar evaluation. -/
theorem ext_punit {x y : LinComb K PUnit.{u + 1}} (h : toScalar x = toScalar y) :
    x = y := by
  rw [← ofScalar_toScalar x, ← ofScalar_toScalar y, h]

/-- Semiring structure on `LinComb K PUnit` (`main.tex:656-659`):
`+ = ⊞`, `(k, ⊤) * (k', ⊤) = (k * k', ⊤)`, `1 = (1, ⊤)`, `0 = (0, ⊤)`. -/
noncomputable instance : Semiring (LinComb K PUnit.{u + 1}) where
  add := (· + ·)
  add_assoc := add_assoc
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc x y z := ext_punit (by simp [mul_assoc])
  one := 1
  one_mul x := ext_punit (by simp)
  mul_one x := ext_punit (by simp)
  left_distrib x y z := ext_punit (by simp [mul_add])
  right_distrib x y z := ext_punit (by simp [add_mul])
  zero_mul x := ext_punit (by simp)
  mul_zero x := ext_punit (by simp)

/-- Canonical ring equivalence `LinComb K PUnit ≃+* K` (`main.tex:340`). -/
noncomputable def scalarRingEquiv : LinComb K PUnit.{u + 1} ≃+* K where
  toFun := toScalar
  invFun := ofScalar
  left_inv := ofScalar_toScalar
  right_inv := toScalar_ofScalar
  map_mul' := toScalar_mul
  map_add' := toScalar_add

end LinComb

end Papers.arxiv_2208_14724
