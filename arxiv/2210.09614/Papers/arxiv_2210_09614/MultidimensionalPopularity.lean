module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_09614.CyclicPopularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Popularity Gap (`arXiv:2210.09614v1`, Section 6)

Formalization of Section 6 (`\label{s:extD}`) and Theorem 4 (`\label{t:extD}`) from Vsevolod F.
Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».exists_pairwise_distinct_higherRepCount_gt_zmod`: Theorem 4
  (`\label{t:extD}`), showing that for every prime $p \ge 3$, nonempty
  $A \subseteq \mathbb{Z}/p\mathbb{Z}$, $k \ge 3$, and $\delta \in (0, 1/(3k))$ with
  $|A - A| \le \min\{K |A|, \frac{2}{3}(p + 1)\}$ and $K < |A|^{\delta}$, there exist pairwise
  distinct nonzero $d_1, \dots, d_{k-1} \in \mathbb{Z}/p\mathbb{Z}$ such that
  $R^{(k)}_A(d_1, \dots, d_{k-1}) > 2^{k-1} K^{-(k-1)} |A| (1 - 3 \delta k^2 \ln(1 / (k \delta)))$.
* `Papers.«arxiv-2210.09614».counterexample_extD_prime_two`: explicit counterexample at $p = 2$,
  $A = \mathbb{Z}/2\mathbb{Z}$, $K = 1$, $\delta = 1/10$, $k = 3$ showing that the omitted
  hypothesis $p \ge 3$ is required because $\mathbb{Z}/2\mathbb{Z}$ has only one nonzero element.

## Source correspondence

* Section 1 (`\label{s:intro}`): Theorem 4 (`\label{t:extD}`).
* Section 6 (`\label{s:extD}`): Proof of Theorem 4 via Hölder's inequality (`\label{e:kl}`),
  higher energy symmetry (`\label{e:Ckl}`), and Corollary 1 (`\label{c:intopt}`). (For
  $\delta \in [1/(6k), 1/(3k))$, where $l = \lfloor 1/(2\delta(k-1)) \rfloor \le 1/(3\delta k)$,
  the theorem holds directly because $1 - 3\delta k^2 \ln(1/(k\delta)) < 0$.)
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2210_09614

section MultidimensionalPopularitySection

private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ x ∈ s, f x) ^ k ≤ s.card ^ (k - 1) * ∑ x ∈ s, f x ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hcheb : (∑ x ∈ s, f x) * (∑ y ∈ s, f y ^ k) ≤ s.card * ∑ x ∈ s, f x ^ (k + 1) := by
      have hpair : ∀ x y : ι,
          f x * f y ^ k + f y * f x ^ k ≤ f x ^ (k + 1) + f y ^ (k + 1) := by
        intro x y
        rcases le_total (f x) (f y) with hxy | hyx
        · have hpow : f x ^ k ≤ f y ^ k := Nat.pow_le_pow_left hxy k
          zify at hxy hpow ⊢
          have hprod : (0 : ℤ) ≤ ((f y : ℤ) - (f x : ℤ)) * ((f y : ℤ) ^ k - (f x : ℤ) ^ k) :=
            mul_nonneg (by linarith only [hxy]) (by linarith only [hpow])
          have hid :
              ((f y : ℤ) - (f x : ℤ)) * ((f y : ℤ) ^ k - (f x : ℤ) ^ k) =
                (f x : ℤ) ^ (k + 1) + (f y : ℤ) ^ (k + 1) -
                  ((f x : ℤ) * (f y : ℤ) ^ k + (f y : ℤ) * (f x : ℤ) ^ k) := by ring
          linarith only [hprod, hid]
        · have hpow : f y ^ k ≤ f x ^ k := Nat.pow_le_pow_left hyx k
          zify at hyx hpow ⊢
          have hprod : (0 : ℤ) ≤ ((f x : ℤ) - (f y : ℤ)) * ((f x : ℤ) ^ k - (f y : ℤ) ^ k) :=
            mul_nonneg (by linarith only [hyx]) (by linarith only [hpow])
          have hid :
              ((f x : ℤ) - (f y : ℤ)) * ((f x : ℤ) ^ k - (f y : ℤ) ^ k) =
                (f x : ℤ) ^ (k + 1) + (f y : ℤ) ^ (k + 1) -
                  ((f x : ℤ) * (f y : ℤ) ^ k + (f y : ℤ) * (f x : ℤ) ^ k) := by ring
          linarith only [hprod, hid]
      have hsum2 := Finset.sum_le_sum (s := s ×ˢ s)
        (fun p _ ↦ hpair p.1 p.2)
      rw [Finset.sum_product, Finset.sum_product] at hsum2
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        smul_eq_mul] at hsum2
      omega
    calc (∑ x ∈ s, f x) ^ (k + 1)
        = (∑ x ∈ s, f x) ^ k * (∑ x ∈ s, f x) := pow_succ _ k
      _ ≤ (s.card ^ (k - 1) * ∑ x ∈ s, f x ^ k) * (∑ x ∈ s, f x) :=
          Nat.mul_le_mul_right _ ih
      _ = s.card ^ (k - 1) * ((∑ x ∈ s, f x) * (∑ y ∈ s, f y ^ k)) := by ring
      _ ≤ s.card ^ (k - 1) * (s.card * ∑ x ∈ s, f x ^ (k + 1)) :=
          Nat.mul_le_mul_left _ hcheb
      _ = s.card ^ (k + 1 - 1) * ∑ x ∈ s, f x ^ (k + 1) := by
          have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hk_sub, pow_succ]
          ring

private lemma holder_higherEnergy_succ {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (A : Finset G) :
    (A.card ^ (l + 1)) ^ k ≤
      restrictedTupleCount l (A - A) (A - A) ^ (k - 1) * higherEnergy (l + 1) k A := by
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin l ↦ D)
  let supp := piD.filter fun x ↦ 0 < higherRepCount (l + 1) A x
  have hsum_eq : ∑ x ∈ supp, higherRepCount (l + 1) A x = A.card ^ (l + 1) := by
    have h1 : ∑ x ∈ supp, higherRepCount (l + 1) A x = ∑ x ∈ piD, higherRepCount (l + 1) A x := by
      refine Finset.sum_subset (Finset.filter_subset _ piD) fun x hx hnot ↦ ?_
      have : ¬ 0 < higherRepCount (l + 1) A x := fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hx, hp⟩)
      omega
    rw [h1]
    simpa [piD, D] using sum_higherRepCount (by omega : 2 ≤ l + 1) A
  have hnat_bound :
      (A.card ^ (l + 1)) ^ k ≤
        supp.card ^ (k - 1) * ∑ x ∈ supp, higherRepCount (l + 1) A x ^ k := by
    rw [← hsum_eq]
    exact sum_pow_le_card_pow_mul_sum_pow supp (higherRepCount (l + 1) A) hk
  have hsupp_le : supp.card ≤ restrictedTupleCount l D D := by
    simpa [supp, piD, D] using card_support_higherRepCount_le (l + 1) A
  have henergy_le : ∑ x ∈ supp, higherRepCount (l + 1) A x ^ k ≤ higherEnergy (l + 1) k A := by
    rw [higherEnergy_def]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ piD)
  exact hnat_bound.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hsupp_le _) henergy_le)

private lemma sum_higherRepCount_eq_zero_coord_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (A : Finset G) (i₀ : Fin (k - 1)) :
    ∑ y ∈ (Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)).filter (fun y ↦ y i₀ = 0),
      higherRepCount k A y ≤ A.card ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin (m + 2) ↦ D)
  let piD' := Fintype.piFinset (fun _ : Fin (m + 1) ↦ D)
  let e : Fin (m + 1) ↪ Fin (m + 2) := Fin.succAboveEmb i₀
  let proj : (Fin (m + 2) → G) → (Fin (m + 1) → G) := fun y j ↦ y (e j)
  have hinj : Set.InjOn proj (piD.filter fun y ↦ y i₀ = 0) := by
    intro y₁ hy₁ y₂ hy₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    ext i
    by_cases hi : i = i₀
    · subst hi; rw [hy₁.2, hy₂.2]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congr_fun h j
  have hsum :
      ∑ y ∈ piD.filter (fun y ↦ y i₀ = 0), higherRepCount (m + 3) A y ≤
        ∑ y' ∈ piD', higherRepCount (m + 2) A y' := by
    calc ∑ y ∈ piD.filter (fun y ↦ y i₀ = 0), higherRepCount (m + 3) A y
        ≤ ∑ y ∈ piD.filter (fun y ↦ y i₀ = 0), higherRepCount (m + 2) A (proj y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [higherRepCount_def, higherRepCount_def]
          refine Finset.card_le_card fun a ha ↦ ?_
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, fun i ↦ ha.2 (e i)⟩
      _ = ∑ y' ∈ (piD.filter (fun y ↦ y i₀ = 0)).image proj, higherRepCount (m + 2) A y' :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ y' ∈ piD', higherRepCount (m + 2) A y' := by
          refine Finset.sum_le_sum_of_subset fun y' hy' ↦ ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
          exact Fintype.mem_piFinset.mpr fun j ↦ hy.1 (e j)
  simpa [piD', D] using hsum.trans (sum_higherRepCount (by omega : 2 ≤ m + 2) A).le

private lemma sum_higherRepCount_eq_pair_coord_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (A : Finset G) {i₀ j₀ : Fin (k - 1)} (hij : i₀ ≠ j₀) :
    ∑ y ∈ (Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)).filter (fun y ↦ y i₀ = y j₀),
      higherRepCount k A y ≤ A.card ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin (m + 2) ↦ D)
  let piD' := Fintype.piFinset (fun _ : Fin (m + 1) ↦ D)
  let e : Fin (m + 1) ↪ Fin (m + 2) := Fin.succAboveEmb i₀
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  let proj : (Fin (m + 2) → G) → (Fin (m + 1) → G) := fun y j ↦ y (e j)
  have hinj : Set.InjOn proj (piD.filter fun y ↦ y i₀ = y j₀) := by
    intro y₁ hy₁ y₂ hy₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    ext i
    by_cases hi : i = i₀
    · subst hi
      rw [hy₁.2, hy₂.2, ← hj']
      exact congr_fun h j'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congr_fun h j
  have hsum :
      ∑ y ∈ piD.filter (fun y ↦ y i₀ = y j₀), higherRepCount (m + 3) A y ≤
        ∑ y' ∈ piD', higherRepCount (m + 2) A y' := by
    calc ∑ y ∈ piD.filter (fun y ↦ y i₀ = y j₀), higherRepCount (m + 3) A y
        ≤ ∑ y ∈ piD.filter (fun y ↦ y i₀ = y j₀), higherRepCount (m + 2) A (proj y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [higherRepCount_def, higherRepCount_def]
          refine Finset.card_le_card fun a ha ↦ ?_
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, fun i ↦ ha.2 (e i)⟩
      _ = ∑ y' ∈ (piD.filter (fun y ↦ y i₀ = y j₀)).image proj, higherRepCount (m + 2) A y' :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ y' ∈ piD', higherRepCount (m + 2) A y' := by
          refine Finset.sum_le_sum_of_subset fun y' hy' ↦ ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
          exact Fintype.mem_piFinset.mpr fun j ↦ hy.1 (e j)
  simpa [piD', D] using hsum.trans (sum_higherRepCount (by omega : 2 ≤ m + 2) A).le

private lemma sum_bad_tuples_higherRepCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (A : Finset G) :
    ∑ y ∈ (Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)).filter
      (fun y ↦ ¬ (Function.Injective y ∧ ∀ i : Fin (k - 1), y i ≠ 0)),
      higherRepCount k A y ≤ k ^ 2 * A.card ^ (k - 1) := by
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin (k - 1) ↦ D)
  let badY := piD.filter fun y ↦ ¬ (Function.Injective y ∧ ∀ i : Fin (k - 1), y i ≠ 0)
  let zeroPieces : Finset (Finset (Fin (k - 1) → G)) :=
    Finset.univ.image fun i₀ : Fin (k - 1) ↦ piD.filter fun y ↦ y i₀ = 0
  let pairPieces : Finset (Finset (Fin (k - 1) → G)) :=
    (Finset.univ ×ˢ Finset.univ).image fun ij : Fin (k - 1) × Fin (k - 1) ↦
      if ij.1 = ij.2 then ∅ else piD.filter fun y ↦ y ij.1 = y ij.2
  have hcover : badY ⊆ (zeroPieces ∪ pairPieces).biUnion id := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    by_cases hzero : ∀ i : Fin (k - 1), y i ≠ 0
    · have hnotinj : ¬ Function.Injective y := fun hinj ↦ hy.2 ⟨hinj, hzero⟩
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i₀, j₀, hyij, hij⟩ := hnotinj
      refine ⟨piD.filter fun z ↦ z i₀ = z j₀,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i₀, j₀), Finset.mem_univ _, ?_⟩),
        Finset.mem_filter.mpr ⟨hy.1, hyij⟩⟩
      simp [hij]
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      exact ⟨piD.filter fun z ↦ z i₀ = 0,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩),
        Finset.mem_filter.mpr ⟨hy.1, hi₀⟩⟩
  have hpiece_le :
      ∀ S ∈ zeroPieces ∪ pairPieces, ∑ y ∈ S, higherRepCount k A y ≤ A.card ^ (k - 1) := by
    intro S hS
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hS
    rcases hS with ⟨i₀, _, rfl⟩ | ⟨⟨i₀, j₀⟩, _, rfl⟩
    · exact sum_higherRepCount_eq_zero_coord_le hk A i₀
    · split_ifs with hij
      · simp
      · exact sum_higherRepCount_eq_pair_coord_le hk A hij
  have hcards_le : (zeroPieces ∪ pairPieces).card ≤ k ^ 2 := by
    calc (zeroPieces ∪ pairPieces).card ≤ zeroPieces.card + pairPieces.card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (k - 1))).card +
            (Finset.univ ×ˢ Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = (k - 1) + (k - 1) * (k - 1) := by simp
      _ ≤ k ^ 2 := by
          zify [show 1 ≤ k by omega]
          nlinarith
  have hbiUnion_le :
      ∑ y ∈ (zeroPieces ∪ pairPieces).biUnion id, higherRepCount k A y ≤
        ∑ S ∈ zeroPieces ∪ pairPieces, ∑ y ∈ S, higherRepCount k A y := by
    induction (zeroPieces ∪ pairPieces) using Finset.induction_on with
    | empty => simp
    | insert S T hS ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hS]
      have hunion :
          ∑ y ∈ S ∪ T.biUnion id, higherRepCount k A y ≤
            (∑ y ∈ S, higherRepCount k A y) + ∑ y ∈ T.biUnion id, higherRepCount k A y := by
        have h := Finset.sum_union_inter (s₁ := S) (s₂ := T.biUnion id) (f := higherRepCount k A)
        omega
      exact hunion.trans (Nat.add_le_add_left ih _)
  calc ∑ y ∈ badY, higherRepCount k A y
      ≤ ∑ y ∈ (zeroPieces ∪ pairPieces).biUnion id, higherRepCount k A y :=
        Finset.sum_le_sum_of_subset hcover
    _ ≤ ∑ S ∈ zeroPieces ∪ pairPieces, ∑ y ∈ S, higherRepCount k A y := hbiUnion_le
    _ ≤ ∑ _ ∈ zeroPieces ∪ pairPieces, A.card ^ (k - 1) :=
        Finset.sum_le_sum hpiece_le
    _ = (zeroPieces ∪ pairPieces).card * A.card ^ (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k ^ 2 * A.card ^ (k - 1) := Nat.mul_le_mul_right _ hcards_le

private lemma two_mul_pow_six_le_three_halves_pow_six_mul {k : ℕ} (hk : 9 ≤ k) :
    2 * (k : ℝ) ^ 6 ≤ (3 / 2 : ℝ) ^ (6 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep_poly : 2 * (((k + 1 : ℕ) : ℝ)) ^ 6 ≤ 2 * (2 * (k : ℝ) ^ 6) := by
      push_cast
      have hk1 : (k : ℝ) + 1 ≤ (10 / 9 : ℝ) * (k : ℝ) := by linarith only [hk9]
      calc 2 * ((k : ℝ) + 1) ^ 6 ≤ 2 * ((10 / 9 : ℝ) * (k : ℝ)) ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk1 6) (by norm_num)
        _ = (1000000 / 531441 : ℝ) * (2 * (k : ℝ) ^ 6) := by ring
        _ ≤ 2 * (2 * (k : ℝ) ^ 6) := by nlinarith [show 0 ≤ (k : ℝ) ^ 6 by positivity]
    have hpow_step : (3 / 2 : ℝ) ^ (6 * (k + 1)) = (3 / 2 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ (6 * k) := by
      rw [show 6 * (k + 1) = 6 + 6 * k by omega, pow_add]
    rw [hpow_step]
    have h32_6 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 6 := by norm_num
    have hmul : 2 * (2 * (k : ℝ) ^ 6) ≤ (3 / 2 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ (6 * k) :=
      mul_le_mul h32_6 ih (by positivity) (by norm_num)
    linarith only [hstep_poly, hmul]

private lemma four_mul_pow_four_le_three_halves_pow_six_mul {k : ℕ} (hk : 3 ≤ k) :
    4 * (k : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ (6 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep_poly : 4 * (((k + 1 : ℕ) : ℝ)) ^ 4 ≤ 4 * (4 * (k : ℝ) ^ 4) := by
      push_cast
      have hk1 : (k : ℝ) + 1 ≤ (4 / 3 : ℝ) * (k : ℝ) := by linarith only [hk3]
      calc 4 * ((k : ℝ) + 1) ^ 4 ≤ 4 * ((4 / 3 : ℝ) * (k : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk1 4) (by norm_num)
        _ = (256 / 81 : ℝ) * (4 * (k : ℝ) ^ 4) := by ring
        _ ≤ 4 * (4 * (k : ℝ) ^ 4) := by nlinarith [show 0 ≤ (k : ℝ) ^ 4 by positivity]
    have hpow_step : (3 / 2 : ℝ) ^ (6 * (k + 1)) = (3 / 2 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ (6 * k) := by
      rw [show 6 * (k + 1) = 6 + 6 * k by omega, pow_add]
    rw [hpow_step]
    have h32_6 : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 6 := by norm_num
    have hmul : 4 * (4 * (k : ℝ) ^ 4) ≤ (3 / 2 : ℝ) ^ 6 * (3 / 2 : ℝ) ^ (6 * k) :=
      mul_le_mul h32_6 ih (by positivity) (by norm_num)
    linarith only [hstep_poly, hmul]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h1
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
    norm_num at hinv
    exact hinv
  calc Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h6 6
    _ < 3 := by norm_num

private lemma sum_pow_succ_le_of_le {ι : Type*} (S T : Finset ι) (f : ι → ℕ)
    (M : ℝ) (hM : 0 ≤ M) (l : ℕ) (hST : S ⊆ T) (hle : ∀ y ∈ S, (f y : ℝ) ≤ M) :
    ((∑ y ∈ S, f y ^ (l + 1) : ℕ) : ℝ) ≤ M ^ l * ((∑ y ∈ T, f y : ℕ) : ℝ) := by
  have hsum_cast :
      ((∑ y ∈ S, f y ^ (l + 1) : ℕ) : ℝ) = ∑ y ∈ S, (f y : ℝ) ^ (l + 1) := by
    push_cast; rfl
  have hsum_T_cast : ((∑ y ∈ T, f y : ℕ) : ℝ) = ∑ y ∈ T, (f y : ℝ) := by
    push_cast; rfl
  rw [hsum_cast, hsum_T_cast]
  calc ∑ y ∈ S, (f y : ℝ) ^ (l + 1)
      = ∑ y ∈ S, (f y : ℝ) ^ l * (f y : ℝ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pow_succ]
    _ ≤ ∑ y ∈ S, M ^ l * (f y : ℝ) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hle y hy) l) (Nat.cast_nonneg _)
    _ = M ^ l * ∑ y ∈ S, (f y : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ M ^ l * ∑ y ∈ T, (f y : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM l)
        exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ ↦ Nat.cast_nonneg _)

private lemma exists_good_higherRepCount_gt {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA_ge2 : 2 ≤ A.card) {k l : ℕ} (hk : 3 ≤ k) (hl3 : 3 ≤ l)
    {K δ : ℝ} (hδ0 : 0 < δ) (h6kd_lt1 : 6 * (k : ℝ) * δ < 1) (hK_pos : 0 < K)
    (hAA_K : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) (hK_lt : K < (A.card : ℝ) ^ δ)
    (hpow_gt_A : (3 / 2 : ℝ) ^ (1 / δ) < (A.card : ℝ))
    (hl_le : (l : ℝ) ≤ 1 / (2 * δ * ((k : ℝ) - 1)))
    (hlt_l1 : 1 / (2 * δ * ((k : ℝ) - 1)) < (l : ℝ) + 1)
    (hcor1 : (restrictedTupleCount l (A - A) (A - A) : ℝ) ≤
      3 * (l : ℝ) * (2 : ℝ) ^ (-((l + 1 : ℕ) : ℝ)) * ((A - A).card : ℝ) ^ l) :
    ∃ d : Fin (k - 1) → G,
      Function.Injective d ∧
      (∀ i : Fin (k - 1), d i ≠ 0) ∧
      (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) *
        (1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))) <
        (higherRepCount k A d : ℝ) := by
  have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk3_real]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk3_real]
  have hl3_real : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
  have hA_pos : 0 < A.card := by omega
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  have hAA_ne : (A - A).Nonempty := hA_ne.sub hA_ne
  have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by exact_mod_cast hAA_ne.card_pos
  let D := A - A
  have hkl_nat :
      (A.card ^ (l + 1)) ^ k ≤
        restrictedTupleCount l D D ^ (k - 1) * higherEnergy k (l + 1) A := by
    rw [higherEnergy_symm (by omega : 2 ≤ k) (by omega : 2 ≤ l + 1) A]
    exact holder_higherEnergy_succ (by omega : 1 ≤ k) (by omega : 1 ≤ l) A
  let piDk := Fintype.piFinset (fun _ : Fin (k - 1) ↦ D)
  let goodY := piDk.filter fun y ↦ Function.Injective y ∧ ∀ i : Fin (k - 1), y i ≠ 0
  let badY := piDk.filter fun y ↦ ¬ (Function.Injective y ∧ ∀ i : Fin (k - 1), y i ≠ 0)
  have hsplit_energy :
      higherEnergy k (l + 1) A =
        (∑ y ∈ badY, higherRepCount k A y ^ (l + 1)) +
          (∑ y ∈ goodY, higherRepCount k A y ^ (l + 1)) := by
    rw [higherEnergy_def]
    dsimp only [piDk, goodY, badY, D]
    have hpart :=
      (Finset.sum_filter_add_sum_filter_not (Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A))
        (fun y ↦ ¬ (Function.Injective y ∧ ∀ i : Fin (k - 1), y i ≠ 0))
        (fun y ↦ higherRepCount k A y ^ (l + 1))).symm
    simpa only [not_not] using hpart
  have hsigma0_nat :
      ∑ y ∈ badY, higherRepCount k A y ^ (l + 1) ≤ k ^ 2 * A.card ^ (k + l - 1) := by
    calc ∑ y ∈ badY, higherRepCount k A y ^ (l + 1)
        = ∑ y ∈ badY, higherRepCount k A y ^ l * higherRepCount k A y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [pow_succ]
      _ ≤ ∑ y ∈ badY, A.card ^ l * higherRepCount k A y := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (higherRepCount_le_card k A y) l)
      _ = A.card ^ l * ∑ y ∈ badY, higherRepCount k A y := by
          rw [← Finset.mul_sum]
      _ ≤ A.card ^ l * (k ^ 2 * A.card ^ (k - 1)) :=
          Nat.mul_le_mul_left _ (sum_bad_tuples_higherRepCount_le hk A)
      _ = k ^ 2 * A.card ^ (k + l - 1) := by
          rw [← mul_assoc, mul_comm (A.card ^ l), mul_assoc, ← pow_add]
          congr 2
          omega
  have hT_le_D : restrictedTupleCount l D D ≤ D.card ^ l := by
    rw [restrictedTupleCount_def]
    calc ((Fintype.piFinset (fun _ : Fin l ↦ D)).filter _).card
        ≤ (Fintype.piFinset (fun _ : Fin l ↦ D)).card := Finset.card_filter_le _ _
      _ = D.card ^ l := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hK_exp : K ^ (l * (k - 1)) ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) := by
    have hexp_le : δ * ((l : ℝ) * ((k : ℝ) - 1)) ≤ 1 / 2 := by
      have h1 : (l : ℝ) * ((k : ℝ) - 1) ≤ (1 / (2 * δ * ((k : ℝ) - 1))) * ((k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hl_le (by linarith only [hk1_pos])
      have heq : (1 / (2 * δ * ((k : ℝ) - 1))) * ((k : ℝ) - 1) = 1 / (2 * δ) := by
        have : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
        field_simp
      have h2 : δ * (1 / (2 * δ)) = 1 / 2 := by field_simp
      nlinarith only [h1, heq, h2, hδ0]
    have hA1_real : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_pos
    calc K ^ (l * (k - 1)) ≤ ((A.card : ℝ) ^ δ) ^ (l * (k - 1)) :=
          pow_le_pow_left₀ hK_pos.le hK_lt.le _
      _ = (A.card : ℝ) ^ (δ * ((l * (k - 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_real_pos.le]
      _ ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hA1_real
          push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
          exact hexp_le
  have hk2_exp : 2 * (k : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 := four_mul_pow_four_le_three_halves_pow_six_mul hk
    have hpow_le : (3 / 2 : ℝ) ^ (6 * k) ≤ (3 / 2 : ℝ) ^ (1 / δ) := by
      rw [← Real.rpow_natCast]
      have h6k : ((6 * k : ℕ) : ℝ) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ0]
        push_cast
        linarith only [h6kd_lt1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h6k
    have hsq_le : (2 * (k : ℝ) ^ 2) ^ 2 ≤ ((A.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((A.card : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hA_real_pos.le]
      norm_num
      have h4_eq : (2 * (k : ℝ) ^ 2) ^ 2 = 4 * (k : ℝ) ^ 4 := by ring
      linarith only [h4_eq, h4, hpow_le, hpow_gt_A]
    nlinarith [Real.rpow_nonneg hA_real_pos.le (1 / 2 : ℝ)]
  have hterm0_real :
      (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
        ((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (A.card : ℝ) ^ (k * (l + 1)) := by
    have h1 :
        (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
          ((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) ≤
          ((D.card : ℝ) ^ l) ^ (k - 1) * ((k : ℝ) ^ 2 * (A.card : ℝ) ^ (k + l - 1)) := by
      have hT_cast : (restrictedTupleCount l D D : ℝ) ≤ (D.card : ℝ) ^ l := by
        exact_mod_cast hT_le_D
      have hsig_cast :
          ((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) ≤
            (k : ℝ) ^ 2 * (A.card : ℝ) ^ (k + l - 1) := by
        exact_mod_cast hsigma0_nat
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hT_cast _) hsig_cast
        (Nat.cast_nonneg _) (by positivity)
    have h2 :
        ((D.card : ℝ) ^ l) ^ (k - 1) ≤ K ^ (l * (k - 1)) * (A.card : ℝ) ^ (l * (k - 1)) := by
      calc ((D.card : ℝ) ^ l) ^ (k - 1)
          = (D.card : ℝ) ^ (l * (k - 1)) := (pow_mul _ _ _).symm
        _ ≤ (K * (A.card : ℝ)) ^ (l * (k - 1)) := pow_le_pow_left₀ hAA_pos.le hAA_K _
        _ = K ^ (l * (k - 1)) * (A.card : ℝ) ^ (l * (k - 1)) := mul_pow _ _ _
    have hexp_nat : l * (k - 1) + (k + l - 1) = k * (l + 1) - 1 := by
      have h1 : l * (k - 1) + l = l * k := by
        calc l * (k - 1) + l = l * (k - 1 + 1) := by ring
          _ = l * k := by congr 1; omega
      have h2 : k * (l + 1) = l * k + k := by ring
      omega
    have hpow_comb :
        (A.card : ℝ) ^ (l * (k - 1)) * (A.card : ℝ) ^ (k + l - 1) =
          (A.card : ℝ) ^ (k * (l + 1) - 1) := by
      rw [← pow_add, hexp_nat]
    have hA_split : (A.card : ℝ) ^ (k * (l + 1)) =
        (A.card : ℝ) * (A.card : ℝ) ^ (k * (l + 1) - 1) := by
      conv_lhs => rw [show k * (l + 1) = 1 + (k * (l + 1) - 1) by
        have : 1 ≤ k * (l + 1) := Nat.mul_pos (by omega) (by omega)
        omega, pow_add, pow_one]
    calc (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
            ((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ)
        ≤ ((D.card : ℝ) ^ l) ^ (k - 1) * ((k : ℝ) ^ 2 * (A.card : ℝ) ^ (k + l - 1)) := h1
      _ ≤ (K ^ (l * (k - 1)) * (A.card : ℝ) ^ (l * (k - 1))) *
            ((k : ℝ) ^ 2 * (A.card : ℝ) ^ (k + l - 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((k : ℝ) ^ 2 * K ^ (l * (k - 1))) *
            ((A.card : ℝ) ^ (l * (k - 1)) * (A.card : ℝ) ^ (k + l - 1)) := by ring
      _ = ((k : ℝ) ^ 2 * K ^ (l * (k - 1))) * (A.card : ℝ) ^ (k * (l + 1) - 1) := by
          rw [hpow_comb]
      _ ≤ ((1 / 2 : ℝ) * (A.card : ℝ)) * (A.card : ℝ) ^ (k * (l + 1) - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hprod : 2 * (k : ℝ) ^ 2 * K ^ (l * (k - 1)) ≤
              (A.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hk2_exp hK_exp (by positivity) (by positivity)
          have hhalf : (A.card : ℝ) ^ (1 / 2 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) = (A.card : ℝ) := by
            rw [← Real.rpow_add hA_real_pos]
            norm_num
          linarith only [hprod, hhalf]
      _ = (1 / 2 : ℝ) * (A.card : ℝ) ^ (k * (l + 1)) := by
          rw [hA_split]
          ring
  have hkl_real :
      (A.card : ℝ) ^ (k * (l + 1)) ≤
        (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
          (((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) +
            ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ)) := by
    have h1 :
        ((A.card ^ (l + 1)) ^ k : ℝ) ≤
          (restrictedTupleCount l D D : ℝ) ^ (k - 1) * ((higherEnergy k (l + 1) A : ℕ) : ℝ) := by
      exact_mod_cast hkl_nat
    rw [← pow_mul, mul_comm (l + 1) k, hsplit_energy, Nat.cast_add] at h1
    exact h1
  have hterm1_real :
      (1 / 2 : ℝ) * (A.card : ℝ) ^ (k * (l + 1)) ≤
        (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
          ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) := by
    have hdist :
        (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
          (((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) +
            ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ)) =
          (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
            ((∑ y ∈ badY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) +
          (restrictedTupleCount l D D : ℝ) ^ (k - 1) *
            ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) := by ring
    linarith only [hkl_real, hterm0_real, hdist]
  let rem : ℝ := 1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))
  let Mbound : ℝ := (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) * rem
  by_cases hrem_pos : rem ≤ 0
  · have hsum_good_pos : 0 < ∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) := by
      by_contra h0
      have h0' : ∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) = 0 := by omega
      rw [h0', Nat.cast_zero, mul_zero] at hterm1_real
      have hpos_half : 0 < (1 / 2 : ℝ) * (A.card : ℝ) ^ (k * (l + 1)) := by positivity
      linarith only [hterm1_real, hpos_half]
    obtain ⟨y, hy_mem, hy_pow_pos⟩ := Finset.sum_pos_iff.mp hsum_good_pos
    have hy_pos : 0 < higherRepCount k A y := Nat.pos_of_ne_zero fun h0 ↦ by
      simp [h0] at hy_pow_pos
    rw [Finset.mem_filter] at hy_mem
    refine ⟨y, hy_mem.2.1, hy_mem.2.2, ?_⟩
    have hM_le0 : Mbound ≤ 0 := by
      have : 0 < (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) := by
        have := Real.rpow_pos_of_pos hK_pos (-((k - 1 : ℕ) : ℝ))
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos this.le hrem_pos
    have hy_real_pos : (0 : ℝ) < (higherRepCount k A y : ℝ) := by exact_mod_cast hy_pos
    linarith only [hM_le0, hy_real_pos]
  push Not at hrem_pos
  by_contra hno
  push Not at hno
  have hM_pos : 0 < Mbound := by
    have := Real.rpow_pos_of_pos hK_pos (-((k - 1 : ℕ) : ℝ))
    positivity
  have hsig1_le :
      ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ) ≤
        Mbound ^ l * (A.card : ℝ) ^ k := by
    have h1 := sum_pow_succ_le_of_le goodY piDk (higherRepCount k A) Mbound hM_pos.le l
      (Finset.filter_subset _ piDk) fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        exact hno y hy.2.1 hy.2.2
    have h2 : ((∑ y ∈ piDk, higherRepCount k A y : ℕ) : ℝ) = (A.card : ℝ) ^ k := by
      rw [← Nat.cast_pow]
      congr 1
      dsimp only [piDk, D]
      exact sum_higherRepCount (by omega : 2 ≤ k) A
    rwa [h2] at h1
  have hrpow_l : (2 : ℝ) ^ (-((l + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (l + 1))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hrpow_l] at hcor1
  have hT_bound :
      (restrictedTupleCount l D D : ℝ) ≤
        (3 / 2 : ℝ) * (l : ℝ) * ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ l := by
    have h2l : ((2 : ℝ) ^ (l + 1))⁻¹ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l) := by
      rw [pow_succ', mul_inv, one_div, inv_pow]
    calc (restrictedTupleCount l D D : ℝ)
        ≤ 3 * (l : ℝ) * ((2 : ℝ) ^ (l + 1))⁻¹ * (D.card : ℝ) ^ l := hcor1
      _ ≤ 3 * (l : ℝ) * ((2 : ℝ) ^ (l + 1))⁻¹ * (K * (A.card : ℝ)) ^ l := by
          gcongr
      _ = (3 / 2 : ℝ) * (l : ℝ) * ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ l := by
          rw [h2l, mul_pow, mul_pow]
          ring
  have hKM : ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (l * (k - 1)) * Mbound ^ l =
      rem ^ l * (A.card : ℝ) ^ (k * l) := by
    have hrpow_k : K ^ (-((k - 1 : ℕ) : ℝ)) = (K ^ (k - 1))⁻¹ := by
      rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
    dsimp only [Mbound]
    rw [hrpow_k]
    have hbase :
        ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (k - 1) *
          ((2 : ℝ) ^ (k - 1) * (K ^ (k - 1))⁻¹ * (A.card : ℝ) * rem) =
          rem * (A.card : ℝ) ^ k := by
      have hpowA : (A.card : ℝ) ^ (k - 1) * (A.card : ℝ) = (A.card : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      calc ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (k - 1) *
              ((2 : ℝ) ^ (k - 1) * (K ^ (k - 1))⁻¹ * (A.card : ℝ) * rem)
          = (((1 / 2 : ℝ) * 2) ^ (k - 1)) * (K ^ (k - 1) * (K ^ (k - 1))⁻¹) *
              ((A.card : ℝ) ^ (k - 1) * (A.card : ℝ)) * rem := by
            rw [mul_pow, mul_pow, mul_pow]
            ring
        _ = rem * (A.card : ℝ) ^ k := by
            rw [one_div_mul_cancel (by norm_num), one_pow,
              mul_inv_cancel₀ (pow_ne_zero _ hK_pos.ne'), hpowA]
            ring
    calc ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (l * (k - 1)) *
            ((2 : ℝ) ^ (k - 1) * (K ^ (k - 1))⁻¹ * (A.card : ℝ) * rem) ^ l
        = (((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (k - 1) *
            ((2 : ℝ) ^ (k - 1) * (K ^ (k - 1))⁻¹ * (A.card : ℝ) * rem)) ^ l := by
          rw [mul_comm l (k - 1), pow_mul, ← mul_pow]
      _ = (rem * (A.card : ℝ) ^ k) ^ l := by rw [hbase]
      _ = rem ^ l * (A.card : ℝ) ^ (k * l) := by rw [mul_pow, ← pow_mul]
  have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have : (2 : ℕ) ≤ 2 ^ (k - 1) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h1
    exact_mod_cast this
  have hcontr : (A.card : ℝ) ^ (k * (l + 1)) ≤
      ((3 * (l : ℝ)) ^ (k - 1) * rem ^ l) * (A.card : ℝ) ^ (k * (l + 1)) := by
    calc (A.card : ℝ) ^ (k * (l + 1))
        = 2 * ((1 / 2 : ℝ) * (A.card : ℝ) ^ (k * (l + 1))) := by ring
      _ ≤ 2 * ((restrictedTupleCount l D D : ℝ) ^ (k - 1) *
            ((∑ y ∈ goodY, higherRepCount k A y ^ (l + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hterm1_real (by norm_num)
      _ ≤ 2 * (((3 / 2 : ℝ) * (l : ℝ) * ((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ l) ^ (k - 1) *
            (Mbound ^ l * (A.card : ℝ) ^ k)) := by
          gcongr
      _ = (2 * (3 / 2 : ℝ) ^ (k - 1)) * (l : ℝ) ^ (k - 1) *
            (((1 / 2 : ℝ) * K * (A.card : ℝ)) ^ (l * (k - 1)) * Mbound ^ l) * (A.card : ℝ) ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
      _ = (2 * (3 / 2 : ℝ) ^ (k - 1)) * (l : ℝ) ^ (k - 1) *
            (rem ^ l * (A.card : ℝ) ^ (k * l)) * (A.card : ℝ) ^ k := by
          rw [hKM]
      _ ≤ ((2 : ℝ) ^ (k - 1) * (3 / 2 : ℝ) ^ (k - 1)) * (l : ℝ) ^ (k - 1) *
            (rem ^ l * (A.card : ℝ) ^ (k * l)) * (A.card : ℝ) ^ k := by
          gcongr
      _ = ((3 * (l : ℝ)) ^ (k - 1) * rem ^ l) * (A.card : ℝ) ^ (k * (l + 1)) := by
          have h3 : (2 : ℝ) ^ (k - 1) * (3 / 2 : ℝ) ^ (k - 1) * (l : ℝ) ^ (k - 1) =
              (3 * (l : ℝ)) ^ (k - 1) := by
            rw [← mul_pow, ← mul_pow]
            ring
          rw [h3, show k * (l + 1) = k * l + k by ring, pow_add]
          ring
  have h1_le : 1 ≤ (3 * (l : ℝ)) ^ (k - 1) * rem ^ l := by
    have hpos_pow : 0 < (A.card : ℝ) ^ (k * (l + 1)) := by positivity
    have : 1 * (A.card : ℝ) ^ (k * (l + 1)) ≤
        ((3 * (l : ℝ)) ^ (k - 1) * rem ^ l) * (A.card : ℝ) ^ (k * (l + 1)) := by
      simpa using hcontr
    exact le_of_mul_le_mul_right this hpos_pow
  have hrem_exp :
      rem ^ l ≤ Real.exp (-3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ))) := by
    calc rem ^ l
        ≤ Real.exp (-3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))) ^ l := by
          refine pow_le_pow_left₀ hrem_pos.le ?_ l
          dsimp only [rem]
          have hexp1 := Real.add_one_le_exp (-3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ)))
          linarith only [hexp1]
      _ = Real.exp (-3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h3l_sq_lt : (3 * (l : ℝ)) ^ 2 < (1 / ((k : ℝ) * δ)) ^ 3 := by
    have h3l_le : 3 * (l : ℝ) ≤ 3 / (2 * δ * ((k : ℝ) - 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hl_le (by norm_num : (0 : ℝ) ≤ 3)
    have h4k6 : 4 * (k : ℝ) ≤ 6 * ((k : ℝ) - 1) := by linarith only [hk3_real]
    have h3_div : 3 / (2 * δ * ((k : ℝ) - 1)) ≤ (9 / 4 : ℝ) * (1 / ((k : ℝ) * δ)) := by
      have hrhs : (9 / 4 : ℝ) * (1 / ((k : ℝ) * δ)) = 9 / (4 * ((k : ℝ) * δ)) := by ring
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h4k6, hδ0]
    have h3l_bound : 3 * (l : ℝ) ≤ (9 / 4 : ℝ) * (1 / ((k : ℝ) * δ)) := by
      linarith only [h3l_le, h3_div]
    have hinv_gt6 : (6 : ℝ) < 1 / ((k : ℝ) * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [h6kd_lt1]
    have hsq_pos : (0 : ℝ) < (1 / ((k : ℝ) * δ)) ^ 2 := by positivity
    calc (3 * (l : ℝ)) ^ 2
        ≤ ((9 / 4 : ℝ) * (1 / ((k : ℝ) * δ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3l_bound 2
      _ = (81 / 16 : ℝ) * (1 / ((k : ℝ) * δ)) ^ 2 := by ring
      _ < 6 * (1 / ((k : ℝ) * δ)) ^ 2 := by nlinarith only [hsq_pos]
      _ < (1 / ((k : ℝ) * δ)) * (1 / ((k : ℝ) * δ)) ^ 2 :=
          mul_lt_mul_of_pos_right hinv_gt6 hsq_pos
      _ = (1 / ((k : ℝ) * δ)) ^ 3 := by ring
  have hlog_3l : Real.log (3 * (l : ℝ)) < (3 / 2 : ℝ) * Real.log (1 / ((k : ℝ) * δ)) := by
    have h1 := Real.log_lt_log (by positivity) h3l_sq_lt
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hlog_kd_gt1 : 1 < Real.log (1 / ((k : ℝ) * δ)) := by
    have hinv_gt3 : (3 : ℝ) < 1 / ((k : ℝ) * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [h6kd_lt1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three
      _ < Real.log (1 / ((k : ℝ) * δ)) := Real.log_lt_log (by norm_num) hinv_gt3
  have hlog_kd_pos : 0 < Real.log (1 / ((k : ℝ) * δ)) := by linarith only [hlog_kd_gt1]
  have h3dk2_lt1 : 3 * δ * (k : ℝ) ^ 2 < 1 := by
    have hrem_lt : 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ)) < 1 := by
      dsimp only [rem] at hrem_pos
      linarith only [hrem_pos]
    have hnonneg : (0 : ℝ) ≤ 3 * δ * (k : ℝ) ^ 2 := by positivity
    nlinarith only [hrem_lt, hlog_kd_gt1, hnonneg]
  have hdkl_gt : (3 / 2 : ℝ) * ((k : ℝ) - 1) < 3 * δ * (k : ℝ) ^ 2 * (l : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlt_l1 (by positivity : (0 : ℝ) < 3 * δ * (k : ℝ) ^ 2)
    have hlhs_eq :
        (3 * δ * (k : ℝ) ^ 2) * (1 / (2 * δ * ((k : ℝ) - 1))) =
          (3 / 2 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1) := by
      have hδ_ne : δ ≠ 0 := hδ0.ne'
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      field_simp
    have hrhs_eq :
        (3 * δ * (k : ℝ) ^ 2) * ((l : ℝ) + 1) =
          3 * δ * (k : ℝ) ^ 2 * (l : ℝ) + 3 * δ * (k : ℝ) ^ 2 := by ring
    have hquad : (3 / 2 : ℝ) * ((k : ℝ) - 1) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ hk1_pos]
      nlinarith only [hk3_real]
    linarith only [hmul, hlhs_eq, hrhs_eq, hquad, h3dk2_lt1]
  have hexp_neg :
      ((k - 1 : ℕ) : ℝ) * Real.log (3 * (l : ℝ)) -
        3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ)) < 0 := by
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h1 :
        ((k - 1 : ℕ) : ℝ) * Real.log (3 * (l : ℝ)) <
          ((k : ℝ) - 1) * ((3 / 2 : ℝ) * Real.log (1 / ((k : ℝ) * δ))) := by
      have ha :
          ((k - 1 : ℕ) : ℝ) * Real.log (3 * (l : ℝ)) <
            ((k - 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) * Real.log (1 / ((k : ℝ) * δ))) :=
        mul_lt_mul_of_pos_left hlog_3l (by exact_mod_cast (by omega : 0 < k - 1))
      rw [hk1_eq] at ha ⊢
      exact ha
    have h2 :
        ((k : ℝ) - 1) * ((3 / 2 : ℝ) * Real.log (1 / ((k : ℝ) * δ))) <
          3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ)) := by
      have heq :
          ((k : ℝ) - 1) * ((3 / 2 : ℝ) * Real.log (1 / ((k : ℝ) * δ))) =
            ((3 / 2 : ℝ) * ((k : ℝ) - 1)) * Real.log (1 / ((k : ℝ) * δ)) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_right hdkl_gt hlog_kd_pos
    linarith only [h1, h2]
  have hfinal_lt : (3 * (l : ℝ)) ^ (k - 1) * rem ^ l < 1 := by
    calc (3 * (l : ℝ)) ^ (k - 1) * rem ^ l
        ≤ (3 * (l : ℝ)) ^ (k - 1) *
            Real.exp (-3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ))) :=
          mul_le_mul_of_nonneg_left hrem_exp (by positivity)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (3 * (l : ℝ))) *
            Real.exp (-3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
            mul_comm (Real.log (3 * (l : ℝ)))]
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (3 * (l : ℝ)) -
            3 * δ * (k : ℝ) ^ 2 * (l : ℝ) * Real.log (1 / ((k : ℝ) * δ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hApow_pos : (0 : ℝ) < (A.card : ℝ) ^ (k * (l + 1)) := by positivity
  nlinarith only [hcontr, hfinal_lt, hApow_pos]

/-- **Theorem 4 (`\label{t:extD}`):**
Suppose that $p \ge 3$ is a prime, $A \subseteq \mathbb{Z}/p\mathbb{Z}$ is a nonempty subset,
$k \ge 3$ is an integer, and $\delta \in (0, 1/(3k))$. If
$|A - A| \le \min\{K |A|, \frac{2}{3}(p + 1)\}$ and $K < |A|^{\delta}$, then there are pairwise
distinct nonzero elements $d_1, \dots, d_{k-1} \in \mathbb{Z}/p\mathbb{Z}$ such that
$|A \cap (A + d_1) \cap \dots \cap (A + d_{k-1})| >
  2^{k-1} K^{-(k-1)} |A| (1 - 3\delta k^2 \ln(1 / (k\delta)))$. -/
theorem exists_pairwise_distinct_higherRepCount_gt_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {A : Finset (ZMod p)} (hA : A.Nonempty)
    {k : ℕ} (hk : 3 ≤ k) {K δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / (3 * (k : ℝ)))
    (hAA_le : ((A - A).card : ℝ) ≤ min (K * (A.card : ℝ)) ((2 : ℝ) * ((p : ℝ) + 1) / 3))
    (hK_lt : K < (A.card : ℝ) ^ δ) :
    ∃ d : Fin (k - 1) → ZMod p,
      Function.Injective d ∧
      (∀ i : Fin (k - 1), d i ≠ 0) ∧
      (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) *
        (1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))) <
        (higherRepCount k A d : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hA_pos : 0 < A.card := hA.card_pos
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hAA_ne : (A - A).Nonempty := hA.sub hA
  have hAA_pos : (0 : ℝ) < ((A - A).card : ℝ) := by exact_mod_cast hAA_ne.card_pos
  have hAA_K : ((A - A).card : ℝ) ≤ K * (A.card : ℝ) := hAA_le.trans (min_le_left _ _)
  have hAA_p : ((A - A).card : ℝ) ≤ (2 : ℝ) * ((p : ℝ) + 1) / 3 :=
    hAA_le.trans (min_le_right _ _)
  have hK_pos : 0 < K := by nlinarith
  have hA_ge2 : 2 ≤ A.card := by
    by_contra hlt
    have hA1 : A.card = 1 := by omega
    rw [hA1, Nat.cast_one, Real.one_rpow] at hK_lt
    rw [hA1, Nat.cast_one, mul_one] at hAA_K
    have hAA1 : (1 : ℝ) ≤ ((A - A).card : ℝ) := by exact_mod_cast hAA_ne.card_pos
    linarith
  have hcd := ZMod.cauchy_davenport hp_prime hA hA.neg
  have hsub_eq : A + -A = A - A := (sub_eq_add_neg A A).symm
  rw [hsub_eq, Finset.card_neg] at hcd
  have h3AA : 3 * (A - A).card ≤ 2 * (p + 1) := by
    have : 3 * ((A - A).card : ℝ) ≤ 2 * ((p : ℝ) + 1) := by linarith
    exact_mod_cast this
  have hp3_ne : p ≠ 3 := by
    rintro rfl
    have hAA_le2 : (A - A).card ≤ 2 := by omega
    have hmin3 : min 3 (A.card + A.card - 1) = 3 := Nat.min_eq_left (by omega)
    have h3_le : 3 ≤ (A - A).card := hmin3.symm.trans_le hcd
    linarith only [hAA_le2, h3_le]
  have hp5 : 5 ≤ p := by
    rcases eq_or_ne p 4 with rfl | hp4
    · exact absurd hp_prime (by decide)
    · omega
  have hAA_lt_p : (A - A).card < p := by omega
  have hAA_ge_cd : 2 * A.card - 1 ≤ (A - A).card := by
    have hmin : min p (A.card + A.card - 1) = 2 * A.card - 1 := by
      rw [min_eq_right (by omega : A.card + A.card - 1 ≤ p)]
      omega
    omega
  have hK_ge32 : (3 / 2 : ℝ) ≤ K := by
    have h1 : 2 * (A.card : ℝ) - 1 ≤ ((A - A).card : ℝ) := by
      have : ((2 * A.card - 1 : ℕ) : ℝ) ≤ ((A - A).card : ℝ) := by exact_mod_cast hAA_ge_cd
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * A.card), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        at this
      exact this
    have hA_ge2_real : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge2
    nlinarith
  have hpow_gt_A : (3 / 2 : ℝ) ^ (1 / δ) < (A.card : ℝ) := by
    have h32_lt : (3 / 2 : ℝ) < (A.card : ℝ) ^ δ := lt_of_le_of_lt hK_ge32 hK_lt
    calc (3 / 2 : ℝ) ^ (1 / δ) < ((A.card : ℝ) ^ δ) ^ (1 / δ) :=
          Real.rpow_lt_rpow (by norm_num) h32_lt (by positivity)
      _ = (A.card : ℝ) := by
          rw [← Real.rpow_mul hA_real_pos.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
  have h3k_lt_inv : 3 * (k : ℝ) < 1 / δ := by
    rw [lt_div_iff₀ (by positivity)] at hδ1
    rw [lt_div_iff₀ hδ0]
    linarith
  have hinv_lt_32 : 1 / δ < (3 / 2 : ℝ) ^ (1 / δ) := by
    let m : ℕ := ⌊1 / δ⌋₊
    have hm_le : (m : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hinv_lt : 1 / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm9 : 9 ≤ m := Nat.le_floor (by linarith only [h3k_lt_inv, hk3_real])
    have hpow_m : (3 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ (1 / δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
    have hlin_m : (m : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ m := by
      have h6_exp := two_mul_pow_six_le_three_halves_pow_six_mul hm9
      have hpow_le : (3 / 2 : ℝ) ^ (6 * m) ≤ ((3 / 2 : ℝ) ^ m) ^ 6 := by
        rw [← pow_mul, mul_comm]
      have hm_real : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
      have hm1_le : (m : ℝ) + 1 ≤ (10 / 9 : ℝ) * (m : ℝ) := by linarith only [hm_real]
      have h6 : ((m : ℝ) + 1) ^ 6 ≤ 2 * (m : ℝ) ^ 6 := by
        calc ((m : ℝ) + 1) ^ 6 ≤ ((10 / 9 : ℝ) * (m : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by linarith only [hm_real]) hm1_le 6
          _ = (1000000 / 531441 : ℝ) * (m : ℝ) ^ 6 := by ring
          _ ≤ 2 * (m : ℝ) ^ 6 := by nlinarith [show 0 ≤ (m : ℝ) ^ 6 by positivity]
      have hpos_p : 0 ≤ (3 / 2 : ℝ) ^ m := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hpos_p
        (h6.trans (h6_exp.trans hpow_le))
    linarith only [hinv_lt, hlin_m, hpow_m]
  have hk_lt_A : k < A.card := by
    have hk_lt_32 : (k : ℝ) < (3 / 2 : ℝ) ^ (1 / δ) := by
      linarith only [hk3_real, h3k_lt_inv, hinv_lt_32]
    exact_mod_cast hk_lt_32.trans hpow_gt_A
  have hA_le_p : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  let d₀ : Fin (k - 1) → ZMod p := fun i ↦ ((i.val + 1 : ℕ) : ZMod p)
  have hd₀_inj : Function.Injective d₀ := by
    intro i j hij
    have hi : i.val + 1 < p := by omega
    have hj : j.val + 1 < p := by omega
    have hval := congr_arg ZMod.val hij
    simp only [d₀, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  have hd₀_ne : ∀ i : Fin (k - 1), d₀ i ≠ 0 := by
    intro i h0
    have hi : i.val + 1 < p := by omega
    have hval := congr_arg ZMod.val h0
    simp only [d₀, ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hval
    omega
  by_cases hδ_large : 1 / (6 * (k : ℝ)) ≤ δ
  · refine ⟨d₀, hd₀_inj, hd₀_ne, ?_⟩
    have hkd_ge : (1 / 6 : ℝ) ≤ (k : ℝ) * δ := by
      have : (k : ℝ) * (1 / (6 * (k : ℝ))) ≤ (k : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hδ_large hk_pos.le
      have heq : (k : ℝ) * (1 / (6 * (k : ℝ))) = 1 / 6 := by
        have : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
      linarith
    have hkd_lt : (k : ℝ) * δ < 1 / 3 := by
      have : (k : ℝ) * δ < (k : ℝ) * (1 / (3 * (k : ℝ))) :=
        mul_lt_mul_of_pos_left hδ1 hk_pos
      have heq : (k : ℝ) * (1 / (3 * (k : ℝ))) = 1 / 3 := by
        have : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
      linarith
    have hinv_gt3 : (3 : ℝ) < 1 / ((k : ℝ) * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlog_gt1 : 1 < Real.log (1 / ((k : ℝ) * δ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three
        _ < Real.log (1 / ((k : ℝ) * δ)) := Real.log_lt_log (by norm_num) hinv_gt3
    have hcoeff_gt1 : 1 < 3 * δ * (k : ℝ) ^ 2 := by
      have heq : (k : ℝ) / 2 = 3 * (1 / (6 * (k : ℝ))) * (k : ℝ) ^ 2 := by
        have : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
        ring
      calc (1 : ℝ) < (k : ℝ) / 2 := by linarith
        _ = 3 * (1 / (6 * (k : ℝ))) * (k : ℝ) ^ 2 := heq
        _ ≤ 3 * δ * (k : ℝ) ^ 2 := by gcongr
    have hrem_neg : 1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ)) < 0 := by nlinarith
    have hpre_pos : 0 < (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) := by
      have : 0 < K ^ (-((k - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hK_pos _
      positivity
    have hrhs_neg :
        (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) *
          (1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))) < 0 :=
      mul_neg_of_pos_of_neg hpre_pos hrem_neg
    have hlhs_nonneg : (0 : ℝ) ≤ (higherRepCount k A d₀ : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hδ_large
  have h6kd_lt1 : 6 * (k : ℝ) * δ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hδ_large
    linarith only [hδ_large]
  let l : ℕ := ⌊1 / (2 * δ * ((k : ℝ) - 1))⌋₊
  have hl_le : (l : ℝ) ≤ 1 / (2 * δ * ((k : ℝ) - 1)) := Nat.floor_le (by positivity)
  have hlt_l1 : 1 / (2 * δ * ((k : ℝ) - 1)) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have h6kd_gt1 : 1 < 1 / (6 * δ * (k : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [h6kd_lt1]
  have hgap : 1 / (2 * δ * ((k : ℝ) - 1)) - 1 / (3 * δ * (k : ℝ)) > 1 := by
    have hdiff :
        1 / (2 * δ * ((k : ℝ) - 1)) - 1 / (3 * δ * (k : ℝ)) =
          ((k : ℝ) + 2) / (6 * δ * (k : ℝ) * ((k : ℝ) - 1)) := by
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      field_simp
      ring
    rw [hdiff]
    have hge_6 : 1 / (6 * δ * (k : ℝ)) ≤ ((k : ℝ) + 2) / (6 * δ * (k : ℝ) * ((k : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hk3_real, hk_pos, hδ0]
    linarith only [h6kd_gt1, hge_6]
  have hl_gt_3dk : 1 / (3 * δ * (k : ℝ)) < (l : ℝ) := by linarith only [hlt_l1, hgap]
  have hl3 : 3 ≤ l := by
    have h2_lt : (2 : ℝ) < (l : ℝ) := by
      have : (2 : ℝ) < 1 / (3 * δ * (k : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith only [h6kd_lt1]
      linarith only [this, hl_gt_3dk]
    exact Nat.succ_le_of_lt (by exact_mod_cast h2_lt)
  have hl3_real : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
  have hl_lt_A : l ≤ A.card := by
    have hl_le_inv : (l : ℝ) ≤ 1 / δ := by
      have h1 : 1 / (2 * δ * ((k : ℝ) - 1)) ≤ 1 / δ := by
        apply one_div_le_one_div_of_le hδ0
        nlinarith only [hk3_real, hδ0]
      linarith only [hl_le, h1]
    exact_mod_cast (hl_le_inv.trans_lt (hinv_lt_32.trans hpow_gt_A)).le
  let D := A - A
  have hA_le_D : A.card ≤ D.card := by dsimp only [D]; omega
  have hD0 : (0 : ZMod p) ∈ D := by
    simpa [D] using Finset.sub_mem_sub hA.choose_spec hA.choose_spec
  have hDneg : -D = D := neg_sub A A
  have hcor1 := restrictedTupleCount_self_le hp5 hl3 hD0 hDneg (hl_lt_A.trans hA_le_D)
    (by dsimp only [D]; linarith only [hAA_p])
  exact exists_good_higherRepCount_gt hA_ge2 hk hl3 hδ0 h6kd_lt1 hK_pos hAA_K hK_lt
    hpow_gt_A hl_le hlt_l1 hcor1

/-- **Counterexample to Theorem 4 (`\label{t:extD}`) at $p = 2$ (`main.tex:180-188`):**
For $p = 2$, $A = \mathbb{Z}/2\mathbb{Z}$, $K = 1$, $\delta = 1/10$, and $k = 3$, all hypotheses of
Theorem 4 hold, yet there do not exist $k - 1 = 2$ pairwise distinct nonzero elements in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem counterexample_extD_prime_two :
    let p := 2
    let A : Finset (ZMod p) := Finset.univ
    let K : ℝ := 1
    let δ : ℝ := 1 / 10
    let k : ℕ := 3
    Nat.Prime p ∧
      A.Nonempty ∧
      3 ≤ k ∧
      0 < δ ∧
      δ < 1 / (3 * (k : ℝ)) ∧
      ((A - A).card : ℝ) ≤ min (K * (A.card : ℝ)) ((2 : ℝ) * ((p : ℝ) + 1) / 3) ∧
      K < (A.card : ℝ) ^ δ ∧
      ¬ ∃ d : Fin (k - 1) → ZMod p, Function.Injective d ∧ (∀ i : Fin (k - 1), d i ≠ 0) ∧
        (2 : ℝ) ^ (k - 1) * K ^ (-((k - 1 : ℕ) : ℝ)) * (A.card : ℝ) *
          (1 - 3 * δ * (k : ℝ) ^ 2 * Real.log (1 / ((k : ℝ) * δ))) <
          (higherRepCount k A d : ℝ) := by
  dsimp only
  refine ⟨Nat.prime_two, Finset.univ_nonempty, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hAA : ((Finset.univ : Finset (ZMod 2)) - Finset.univ).card = 2 := by decide
    have hA : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
    rw [hAA, hA]
    norm_num
  · have hA : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
    rw [hA]
    push_cast
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (1 / 10 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    exact hpow
  · rintro ⟨d, hinj, hne, _⟩
    have hd0 : d ⟨0, by omega⟩ = (1 : ZMod 2) := by
      have hne0 := hne ⟨0, by omega⟩
      generalize d ⟨0, by omega⟩ = x at hne0 ⊢
      fin_cases x
      · exact absurd rfl hne0
      · rfl
    have hd1 : d ⟨1, by omega⟩ = (1 : ZMod 2) := by
      have hne1 := hne ⟨1, by omega⟩
      generalize d ⟨1, by omega⟩ = x at hne1 ⊢
      fin_cases x
      · exact absurd rfl hne1
      · rfl
    have heq := hinj (hd0.trans hd1.symm)
    exact absurd (congr_arg Fin.val heq) (by decide)

end MultidimensionalPopularitySection

end Papers.arxiv_2210_09614
