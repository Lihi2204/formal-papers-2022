module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_12103.FirstMoment

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exact Second Moment Formula for Valid Orientations in $\mathcal{P}_{n, 9}$

This module derives the exact combinatorial sum for the second moment $\mathbb{E}[Y^2]$ of the
number of valid modulo-`5` orientations in $\mathcal{P}_{2m, 9}$ (Section 2, Equations `(2)`–`(5)`
of Delcourt–Huq–Prałat, `arXiv:2210.12103`):

1. **Feasible configuration vectors `IsFeasibleConfig m k` and `feasibleRegion m`**:
   $9$-tuples $\mathbf{k} = (k, k_{211}, k_{111}, k_{210}, k_{110}, k_{201}, k_{101}, k_{200},
   k_{100}) \in \mathbb{N}^9$ satisfying $k \le m$, $k_{211} + k_{111} \le k$,
   $k_{200} + k_{100} \le k$, $k_{210} + k_{110} \le m - k$, and $k_{201} + k_{101} \le m - k$
   (with $n = 2m$).
2. **Twelve-group vertex partition (`groupCounts m k`, Equation `(2)` )**:
   the $12$ group sizes $k_{211}, k_{111}, k_{011}, k_{200}, k_{100}, k_{000}, k_{210}, k_{110},
   k_{010}, k_{201}, k_{101}, k_{001}$ summing to $2m$, and the multinomial partition count
   `groupMultinomial m k`.
3. **Special-point assignment count (`spointsCount m k`, Equation `(3)` )**:
   $36^{k_{211}+k_{210}+k_{201}+k_{200}} \cdot 504^{k_{111}+k_{110}+k_{101}+k_{100}} \cdot
   756^{k_{011}+k_{010}+k_{001}+k_{000}}$.
4. **Paired half-edge counts (`inInCount m k` and `inOutCount m k`, Equations `(4)`–`(5)`)**:
   exact counts of `(in, in)`/`(out, out)` and `(in, out)`/`(out, in)` half-edges, proving
   `inInCount m k + inOutCount m k = 9 * m` and algebraic equivalence with Equations `(4)`–`(5)`.
5. **Exact second moment (`integral_sq_validOrientationCount_even`)**:
   $$\mathbb{E}[Y(2m)^2] = \frac{1}{M(18m)} \sum_{\mathbf{k} \in I(2m)}
     \mathrm{groupMultinomial}(m, \mathbf{k}) \cdot \mathrm{spointsCount}(m, \mathbf{k}) \cdot
     \mathrm{inInCount}(m, \mathbf{k})! \cdot \mathrm{inOutCount}(m, \mathbf{k})!.$$

## Main declarations

* `Papers.arxiv_2210_12103.IsFeasibleConfig`, `Papers.arxiv_2210_12103.feasibleRegion`.
* `Papers.arxiv_2210_12103.groupCounts`, `Papers.arxiv_2210_12103.groupMultinomial`,
  `Papers.arxiv_2210_12103.spointsCount`, `Papers.arxiv_2210_12103.inInCount`,
  `Papers.arxiv_2210_12103.inOutCount`.
* `Papers.arxiv_2210_12103.sum_sq_validOrientationCount_even`,
  `Papers.arxiv_2210_12103.integral_sq_validOrientationCount_even`,
  `Papers.arxiv_2210_12103.integral_sq_validOrientationCount_ge_term`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(2)` , `(3)` , `(4)` ,
`(5)` ).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped Nat

namespace Papers.arxiv_2210_12103

/-! ### 1. Feasible Vector Region $I(2m)$, Group Counts, and Paired Half-Edge Counts -/

/-- Feasibility predicate for `k : Fin 9 → ℕ` at half-order `m` (`n = 2 * m`), indexing
`(k, k_{211}, k_{111}, k_{210}, k_{110}, k_{201}, k_{101}, k_{200}, k_{100})`. -/
def IsFeasibleConfig (m : ℕ) (k : Fin 9 → ℕ) : Prop :=
  k 0 ≤ m ∧
    k 1 + k 2 ≤ k 0 ∧
    k 7 + k 8 ≤ k 0 ∧
    k 3 + k 4 ≤ m - k 0 ∧
    k 5 + k 6 ≤ m - k 0

/-- Definitional unfolding of `IsFeasibleConfig`. -/
lemma isFeasibleConfig_def (m : ℕ) (k : Fin 9 → ℕ) :
    IsFeasibleConfig m k =
      (k 0 ≤ m ∧ k 1 + k 2 ≤ k 0 ∧ k 7 + k 8 ≤ k 0 ∧
        k 3 + k 4 ≤ m - k 0 ∧ k 5 + k 6 ≤ m - k 0) :=
  rfl

instance instDecidableIsFeasibleConfig (m : ℕ) (k : Fin 9 → ℕ) :
    Decidable (IsFeasibleConfig m k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Finite set $I(2m) \subset \mathbb{N}^9$ of all feasible configuration vectors at `n = 2 * m`. -/
def feasibleRegion (m : ℕ) : Finset (Fin 9 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 9 ↦ Finset.range (m + 1)).filter (IsFeasibleConfig m)

/-- Membership in `feasibleRegion m` is equivalent to `IsFeasibleConfig m k`. -/
@[simp, grind =]
theorem mem_feasibleRegion {m : ℕ} {k : Fin 9 → ℕ} :
    k ∈ feasibleRegion m ↔ IsFeasibleConfig m k := by
  simp only [feasibleRegion, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk i
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  fin_cases i
  · change k 0 < m + 1; omega
  · change k 1 < m + 1; omega
  · change k 2 < m + 1; omega
  · change k 3 < m + 1; omega
  · change k 4 < m + 1; omega
  · change k 5 < m + 1; omega
  · change k 6 < m + 1; omega
  · change k 7 < m + 1; omega
  · change k 8 < m + 1; omega

/-- The $12$ vertex group counts `(k_{211}, k_{111}, k_{011}, k_{200}, k_{100}, k_{000},
k_{210}, k_{110}, k_{010}, k_{201}, k_{101}, k_{001})` corresponding to `k : Fin 9 → ℕ`. -/
def groupCounts (m : ℕ) (k : Fin 9 → ℕ) : Fin 12 → ℕ
  | 0 => k 1
  | 1 => k 2
  | 2 => k 0 - k 1 - k 2
  | 3 => k 7
  | 4 => k 8
  | 5 => k 0 - k 7 - k 8
  | 6 => k 3
  | 7 => k 4
  | 8 => m - k 0 - k 3 - k 4
  | 9 => k 5
  | 10 => k 6
  | 11 => m - k 0 - k 5 - k 6

/-- Componentwise evaluation of `groupCounts m k` on each of the `12` group indices. -/
lemma groupCounts_apply (m : ℕ) (k : Fin 9 → ℕ) :
    groupCounts m k 0 = k 1 ∧ groupCounts m k 1 = k 2 ∧
    groupCounts m k 2 = k 0 - k 1 - k 2 ∧ groupCounts m k 3 = k 7 ∧
    groupCounts m k 4 = k 8 ∧ groupCounts m k 5 = k 0 - k 7 - k 8 ∧
    groupCounts m k 6 = k 3 ∧ groupCounts m k 7 = k 4 ∧
    groupCounts m k 8 = m - k 0 - k 3 - k 4 ∧ groupCounts m k 9 = k 5 ∧
    groupCounts m k 10 = k 6 ∧ groupCounts m k 11 = m - k 0 - k 5 - k 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma prod_univ_twelve {M : Type*} [CommMonoid M] (f : Fin 12 → M) :
    ∏ i : Fin 12, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
  rfl

/-- The sum of all `12` vertex group counts equals `2 * m` for every feasible configuration `k`. -/
theorem sum_groupCounts_eq {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    ∑ j : Fin 12, groupCounts m k j = 2 * m := by
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  simp only [sum_univ_twelve, groupCounts]
  omega

/-- Multinomial coefficient `(2 * m)! / ∏ j : Fin 12, (groupCounts m k j)!` (Equation `(2)`). -/
def groupMultinomial (m : ℕ) (k : Fin 9 → ℕ) : ℕ :=
  Nat.multinomial Finset.univ (groupCounts m k)

/-- Exact factorial division formula for `groupMultinomial m k` when `IsFeasibleConfig m k`. -/
theorem groupMultinomial_mul_prod_factorial {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    groupMultinomial m k * (∏ j : Fin 12, (groupCounts m k j)!) = (2 * m)! := by
  rw [groupMultinomial, mul_comm, Nat.multinomial_spec, sum_groupCounts_eq hk]

/-- Special-point assignment count for configuration `k` (Equation `(3)`):
`36^(k_211+k_210+k_201+k_200) * 504^(k_111+k_110+k_101+k_100) * 756^(k_011+k_010+k_001+k_000)`. -/
def spointsCount (m : ℕ) (k : Fin 9 → ℕ) : ℕ :=
  36 ^ (k 1 + k 3 + k 5 + k 7) *
    504 ^ (k 2 + k 4 + k 6 + k 8) *
    756 ^ (groupCounts m k 2 + groupCounts m k 8 + groupCounts m k 11 + groupCounts m k 5)

/-- Definitional unfolding of `spointsCount`. -/
lemma spointsCount_def (m : ℕ) (k : Fin 9 → ℕ) :
    spointsCount m k =
      36 ^ (k 1 + k 3 + k 5 + k 7) *
        504 ^ (k 2 + k 4 + k 6 + k 8) *
        756 ^ (groupCounts m k 2 + groupCounts m k 8 + groupCounts m k 11 + groupCounts m k 5) :=
  rfl

/-- Number of `(in, in)` half-edges (equivalently `(out, out)` half-edges) for `k`
(Equation `(4)`). -/
def inInCount (m : ℕ) (k : Fin 9 → ℕ) : ℕ :=
  2 * k 1 + 7 * k 7 + k 2 + k 4 + k 6 + 6 * k 8 +
    5 * groupCounts m k 5 + 2 * groupCounts m k 8 + 2 * groupCounts m k 11

/-- Algebraic equivalence of `inInCount m k` with Equation `(4)`:
`2 k_{211} + 2 k_{200} + k_{111} - k_{110} - k_{101} + k_{100} + 4 m + k - 2 k_{210} - 2 k_{201}`.
-/
theorem inInCount_cast_int {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    (inInCount m k : ℤ) =
      2 * (k 1 : ℤ) + 2 * (k 7 : ℤ) + (k 2 : ℤ) - (k 4 : ℤ) - (k 6 : ℤ) + (k 8 : ℤ) +
        4 * (m : ℤ) + (k 0 : ℤ) - 2 * (k 3 : ℤ) - 2 * (k 5 : ℤ) := by
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  simp only [inInCount, groupCounts]
  omega

/-- For every feasible `k`, `inInCount m k ≤ 9 * m`. -/
theorem inInCount_le_nine_mul {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    inInCount m k ≤ 9 * m := by
  have h := inInCount_cast_int hk
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  omega

/-- Number of `(in, out)` half-edges (equivalently `(out, in)` half-edges) for `k`
(Equation `(5)`). -/
def inOutCount (m : ℕ) (k : Fin 9 → ℕ) : ℕ :=
  9 * m - inInCount m k

/-- Exact half-edge balance `inInCount m k + inOutCount m k = 9 * m`. -/
theorem inInCount_add_inOutCount {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    inInCount m k + inOutCount m k = 9 * m := by
  have hle := inInCount_le_nine_mul hk
  rw [inOutCount]
  omega

/-- Algebraic equivalence of `inOutCount m k` with Equation `(5)` (with `9m - 4m = 5m`):
`5 m - (2 k_{211} + 2 k_{200} + k_{111} - k_{110} - k_{101} + k_{100} + k - 2 k_{210} - 2 k_{201})`.
-/
theorem inOutCount_cast_int {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    (inOutCount m k : ℤ) =
      5 * (m : ℤ) - (2 * (k 1 : ℤ) + 2 * (k 7 : ℤ) + (k 2 : ℤ) - (k 4 : ℤ) - (k 6 : ℤ) +
        (k 8 : ℤ) + (k 0 : ℤ) - 2 * (k 3 : ℤ) - 2 * (k 5 : ℤ)) := by
  have hsum : (inInCount m k : ℤ) + (inOutCount m k : ℤ) = 9 * (m : ℤ) := by
    exact_mod_cast inInCount_add_inOutCount hk
  rw [inInCount_cast_int hk] at hsum
  omega

/-! ### 2. Twelve-Group Local Half-Edge Classification and Exact Second Moment -/

private lemma subtype_fun_heq {α β : Type*}
    {P : ∀ A : Finset α, ({x : α // x ∉ A} → β) → Prop}
    {A₁ A₂ : Finset α} (hA : A₁ = A₂)
    (g₁ : {g : {x : α // x ∉ A₁} → β // P A₁ g})
    (g₂ : {g : {x : α // x ∉ A₂} → β // P A₂ g})
    (hval : ∀ (x : α) (hx₁ : x ∉ A₁) (hx₂ : x ∉ A₂), g₁.1 ⟨x, hx₁⟩ = g₂.1 ⟨x, hx₂⟩) :
    HEq g₁ g₂ := by
  subst hA
  simp only [heq_eq_eq]
  exact Subtype.ext (funext fun x ↦ hval x.1 x.2 x.2)

/-- Number of functions `f : α → β` supported in `t` with exact fiber sizes `n b` for `b ∈ t`. -/
private lemma card_fun_fiber_eq_multinomial {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (t : Finset β) (n : β → ℕ) (hsum : ∑ b ∈ t, n b = Fintype.card α) :
    #(Finset.univ.filter fun f : α → β ↦
      (∀ x, f x ∈ t) ∧ ∀ b ∈ t, #{x : α | f x = b} = n b) =
    Nat.multinomial t n := by
  classical
  induction t using Finset.induction_on generalizing α with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hsum.symm
    have hcard1 : #(Finset.univ.filter fun f : α → β ↦
        (∀ x, f x ∈ (∅ : Finset β)) ∧ ∀ b ∈ (∅ : Finset β), #{x : α | f x = b} = n b) = 1 := by
      have huniv : (Finset.univ.filter fun f : α → β ↦
          (∀ x, f x ∈ (∅ : Finset β)) ∧ ∀ b ∈ (∅ : Finset β), #{x : α | f x = b} = n b) =
          Finset.univ := by
        ext f; simp
      rw [huniv, Finset.card_univ]
      exact Fintype.card_eq_one_iff.mpr ⟨isEmptyElim, fun g ↦ funext isEmptyElim⟩
    rw [hcard1]
    simp [Nat.multinomial]
  | @insert a t' ha ih =>
    rw [Finset.sum_insert ha] at hsum
    let lhsSet := (Finset.univ : Finset (α → β)).filter fun f ↦
      (∀ x, f x ∈ insert a t') ∧ ∀ b ∈ insert a t', #{x : α | f x = b} = n b
    let rhsType := Σ A : {A : Finset α // A ∈ Finset.univ.powersetCard (n a)},
      {g : {x : α // x ∉ A.1} → β //
        (∀ x, g x ∈ t') ∧ ∀ b ∈ t', #{x : {x : α // x ∉ A.1} | g x = b} = n b}
    have hbij : Fintype.card lhsSet = Fintype.card rhsType := by
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ ↦
            have hf_mem := Finset.mem_filter.mp hf
            let A : Finset α := Finset.univ.filter fun x ↦ f x = a
            have hA_mem : A ∈ Finset.univ.powersetCard (n a) :=
              Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, hf_mem.2.2 a (Finset.mem_insert_self _ _)⟩
            ⟨⟨A, hA_mem⟩,
              ⟨fun x ↦ f x.1,
               ⟨fun x ↦ by
                  rcases Finset.mem_insert.mp (hf_mem.2.1 x.1) with heq | hmem'
                  · exfalso
                    exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
                  · exact hmem',
                fun b hb ↦ by
                  have h1 : #{x : {x : α // x ∉ A} | f x.1 = b} = #{x : α | f x = b} := by
                    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
                    · intro x hx
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
                    · intro x₁ _ x₂ _ h; exact Subtype.ext h
                    · intro y hy
                      have hy_eq := (Finset.mem_filter.mp hy).2
                      have hy_notA : y ∉ A := by
                        intro hyA
                        have hya := (Finset.mem_filter.mp hyA).2
                        rw [hy_eq] at hya
                        exact ha (hya ▸ hb)
                      refine ⟨⟨y, hy_notA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq⟩, rfl⟩
                  rw [h1]
                  exact hf_mem.2.2 b (Finset.mem_insert_of_mem hb)⟩⟩⟩
          invFun := fun ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ ↦
            have hA_card : #A = n a := (Finset.mem_powersetCard.mp hA).2
            ⟨fun x ↦ if hxA : x ∈ A then a else g ⟨x, hxA⟩, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun x ↦ ?_, fun b hb ↦ ?_⟩⟩
              · by_cases hxA : x ∈ A
                · simp [hxA]
                · simp [hxA, hg.1]
              · rcases Finset.mem_insert.mp hb with rfl | hb'
                · have hfiltA :
                      (Finset.univ.filter fun x ↦
                        (if hxA : x ∈ A then b else g ⟨x, hxA⟩) = b) = A := by
                    ext x
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hxA : x ∈ A
                    · simp [hxA]
                    · simp only [hxA, ↓reduceDIte, iff_false]
                      intro hval
                      exact ha (hval ▸ hg.1 _)
                  rw [hfiltA, hA_card]
                · have hfiltb :
                      #{x : α | (if hxA : x ∈ A then a else g ⟨x, hxA⟩) = b} =
                      #{x : {x : α // x ∉ A} | g x = b} := by
                    refine Finset.card_bij
                      (fun x hx ↦ ⟨x, fun hxA ↦ by
                        have hval := (Finset.mem_filter.mp hx).2
                        simp only [hxA, ↓reduceDIte] at hval
                        exact ha (hval ▸ hb')⟩) ?_ ?_ ?_
                    · intro x hx
                      have hval := (Finset.mem_filter.mp hx).2
                      have hxA : x ∉ A := fun hxA ↦ by
                        simp only [hxA, ↓reduceDIte] at hval
                        exact ha (hval ▸ hb')
                      simp only [hxA, ↓reduceDIte] at hval
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
                    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
                    · intro y hy
                      have hy_eq := (Finset.mem_filter.mp hy).2
                      refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
                      simp [y.2, hy_eq]
                  rw [hfiltb, hg.2 b hb']⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun x ↦ by
            dsimp only
            by_cases hxA : x ∈ Finset.univ.filter fun x ↦ f x = a
            · simp only [hxA, ↓reduceDIte]
              exact (Finset.mem_filter.mp hxA).2.symm
            · simp [hxA]
          right_inv := fun ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ ↦ by
            have hA_eq :
                (Finset.univ.filter fun x ↦
                  (if hxA : x ∈ A then a else g ⟨x, hxA⟩) = a) = A := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hxA : x ∈ A
              · simp [hxA]
              · simp only [hxA, ↓reduceDIte, iff_false]
                intro hval
                exact ha (hval ▸ hg.1 _)
            refine Sigma.ext (Subtype.ext hA_eq) ?_
            refine subtype_fun_heq
              (P := fun B h ↦ (∀ x, h x ∈ t') ∧ ∀ b ∈ t', #{x : {x : α // x ∉ B} | h x = b} = n b)
              hA_eq _ _ fun x _ hx₂ ↦ ?_
            simp [hx₂] }
    rw [← Fintype.card_coe lhsSet, hbij, Fintype.card_sigma]
    have hfiber : ∀ A : {A : Finset α // A ∈ Finset.univ.powersetCard (n a)},
        Fintype.card {g : {x : α // x ∉ A.1} → β //
          (∀ x, g x ∈ t') ∧ ∀ b ∈ t', #{x : {x : α // x ∉ A.1} | g x = b} = n b} =
        Nat.multinomial t' n := by
      intro ⟨A, hA⟩
      have hA_card : #A = n a := (Finset.mem_powersetCard.mp hA).2
      have hcard_sub : ∑ b ∈ t', n b = Fintype.card {x : α // x ∉ A} := by
        rw [Fintype.card_subtype_compl (· ∈ A), Fintype.card_coe, hA_card]
        omega
      rw [Fintype.card_subtype, ih hcard_sub]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    rw [Nat.multinomial_insert ha, hsum]

/-- Target counts `(n_tt, n_ff, n_tf, n_ft)` of `(true, true)`, `(false, false)`, `(true, false)`,
and `(false, true)` half-edges at a vertex belonging to group `g : Fin 12`. -/
private def groupStateCounts : Fin 12 → ℕ × ℕ × ℕ × ℕ
  | 0 => (2, 7, 0, 0)
  | 1 => (1, 6, 1, 1)
  | 2 => (0, 5, 2, 2)
  | 3 => (7, 2, 0, 0)
  | 4 => (6, 1, 1, 1)
  | 5 => (5, 0, 2, 2)
  | 6 => (0, 0, 2, 7)
  | 7 => (1, 1, 1, 6)
  | 8 => (2, 2, 0, 5)
  | 9 => (0, 0, 7, 2)
  | 10 => (1, 1, 6, 1)
  | 11 => (2, 2, 5, 0)

/-- Number of local assignments `(Fin 9 → Bool × Bool)` matching `groupStateCounts g`:
`36` for `g ∈ {0, 3, 6, 9}`, `504` for `g ∈ {1, 4, 7, 10}`, and `756` for `g ∈ {2, 5, 8, 11}`. -/
private def groupLocalChoiceCount : Fin 12 → ℕ
  | 0 => 36
  | 1 => 504
  | 2 => 756
  | 3 => 36
  | 4 => 504
  | 5 => 756
  | 6 => 36
  | 7 => 504
  | 8 => 756
  | 9 => 36
  | 10 => 504
  | 11 => 756

/-- Encode a local pair of half-edge orientations `(b₁, b₂) : Bool × Bool` as `Fin 4`:
`0 = (true, true)`, `1 = (false, false)`, `2 = (true, false)`, `3 = (false, true)`. -/
private def stateToFin4 : Bool × Bool → Fin 4
  | (true, true) => 0
  | (false, false) => 1
  | (true, false) => 2
  | (false, true) => 3

private def fin4ToState : Fin 4 → Bool × Bool
  | 0 => (true, true)
  | 1 => (false, false)
  | 2 => (true, false)
  | 3 => (false, true)

private lemma fin4ToState_stateToFin4 (p : Bool × Bool) : fin4ToState (stateToFin4 p) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

private lemma stateToFin4_fin4ToState (s : Fin 4) : stateToFin4 (fin4ToState s) = s := by
  fin_cases s <;> rfl

/-- Target fiber count function `Fin 4 → ℕ` associated with `groupStateCounts g`. -/
private def groupTargetFin4 (g : Fin 12) : Fin 4 → ℕ
  | 0 => (groupStateCounts g).1
  | 1 => (groupStateCounts g).2.1
  | 2 => (groupStateCounts g).2.2.1
  | 3 => (groupStateCounts g).2.2.2

private lemma card_localFibers_eq_groupLocalChoiceCount (g : Fin 12) :
    #(Finset.univ.filter fun f : Fin 9 → Fin 4 ↦
      ∀ s : Fin 4, #{j : Fin 9 | f j = s} = groupTargetFin4 g s) =
    groupLocalChoiceCount g := by
  have hsum : ∑ s ∈ (Finset.univ : Finset (Fin 4)), groupTargetFin4 g s = Fintype.card (Fin 9) := by
    rw [Fintype.card_fin]
    fin_cases g <;> decide
  have hcard := card_fun_fiber_eq_multinomial
    (Finset.univ : Finset (Fin 4)) (groupTargetFin4 g) hsum
  have hfilt :
      (Finset.univ.filter fun f : Fin 9 → Fin 4 ↦
        ∀ s : Fin 4, #{j : Fin 9 | f j = s} = groupTargetFin4 g s) =
      (Finset.univ.filter fun f : Fin 9 → Fin 4 ↦
        (∀ x, f x ∈ (Finset.univ : Finset (Fin 4))) ∧
          ∀ b ∈ (Finset.univ : Finset (Fin 4)), #{x : Fin 9 | f x = b} = groupTargetFin4 g b) := by
    ext f; simp
  rw [hfilt]
  convert hcard
  fin_cases g <;> decide

private lemma sum_nineHalfEdge {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : NineHalfEdge (2 * m) → α) :
    ∑ x : NineHalfEdge (2 * m), f x = ∑ v : Fin (2 * m), ∑ j : Fin 9, f ⟨v, j⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Classify a vertex's local pair `(d₁, d₂) : (Fin 9 → Bool) × (Fin 9 → Bool)` into
`Option (Fin 12)`: returns `some g` iff `(d₁, d₂)` has `2` or `7` `true` entries in each
coordinate and matches the state counts of group `g`. -/
private def classifyLocalPair (d₁ d₂ : Fin 9 → Bool) : Option (Fin 12) :=
  let c0 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 0}
  let c1 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 1}
  let c2 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 2}
  let c3 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 3}
  let i1 := #{j : Fin 9 | d₁ j = true}
  let i2 := #{j : Fin 9 | d₂ j = true}
  if i1 = 2 ∧ i2 = 2 then
    if c0 = 2 then some 0 else if c0 = 1 then some 1 else some 2
  else if i1 = 7 ∧ i2 = 7 then
    if c1 = 2 then some 3 else if c1 = 1 then some 4 else some 5
  else if i1 = 2 ∧ i2 = 7 then
    if c2 = 2 then some 6 else if c2 = 1 then some 7 else some 8
  else if i1 = 7 ∧ i2 = 2 then
    if c3 = 2 then some 9 else if c3 = 1 then some 10 else some 11
  else
    none

private lemma classifyLocalPair_eq_some_iff_aux (d₁ d₂ : Fin 9 → Bool) :
    let c0 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 0}
    let c1 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 1}
    let c2 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 2}
    let c3 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 3}
    c0 + c1 + c2 + c3 = 9 ∧
      #{j : Fin 9 | d₁ j = true} = c0 + c2 ∧
      #{j : Fin 9 | d₂ j = true} = c0 + c3 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ j : Fin 9,
        (if stateToFin4 (d₁ j, d₂ j) = 0 then 1 else 0) +
        (if stateToFin4 (d₁ j, d₂ j) = 1 then 1 else 0) +
        (if stateToFin4 (d₁ j, d₂ j) = 2 then 1 else 0) +
        (if stateToFin4 (d₁ j, d₂ j) = 3 then 1 else 0) = 1 := by
      intro j; cases d₁ j <;> cases d₂ j <;> decide
    simp only [Finset.card_filter, ← Finset.sum_add_distrib, h1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · have h1 : ∀ j : Fin 9, (if d₁ j = true then 1 else 0) =
        (if stateToFin4 (d₁ j, d₂ j) = 0 then 1 else 0) +
        (if stateToFin4 (d₁ j, d₂ j) = 2 then 1 else 0) := by
      intro j; cases d₁ j <;> cases d₂ j <;> decide
    simp only [Finset.card_filter, ← Finset.sum_add_distrib, h1]
  · have h1 : ∀ j : Fin 9, (if d₂ j = true then 1 else 0) =
        (if stateToFin4 (d₁ j, d₂ j) = 0 then 1 else 0) +
        (if stateToFin4 (d₁ j, d₂ j) = 3 then 1 else 0) := by
      intro j; cases d₁ j <;> cases d₂ j <;> decide
    simp only [Finset.card_filter, ← Finset.sum_add_distrib, h1]

private lemma classifyLocalPair_eq_some_iff (d₁ d₂ : Fin 9 → Bool) (g : Fin 12) :
    classifyLocalPair d₁ d₂ = some g ↔
      ∀ s : Fin 4, #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = s} = groupTargetFin4 g s := by
  obtain ⟨hsum4, hi1, hi2⟩ := classifyLocalPair_eq_some_iff_aux d₁ d₂
  set c0 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 0}
  set c1 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 1}
  set c2 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 2}
  set c3 := #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = 3}
  change c0 + c1 + c2 + c3 = 9 at hsum4
  change #{j : Fin 9 | d₁ j = true} = c0 + c2 at hi1
  change #{j : Fin 9 | d₂ j = true} = c0 + c3 at hi2
  simp only [classifyLocalPair, hi1, hi2]
  change (if c0 + c2 = 2 ∧ c0 + c3 = 2 then
      if c0 = 2 then some 0 else if c0 = 1 then some 1 else some 2
    else if c0 + c2 = 7 ∧ c0 + c3 = 7 then
      if c1 = 2 then some 3 else if c1 = 1 then some 4 else some 5
    else if c0 + c2 = 2 ∧ c0 + c3 = 7 then
      if c2 = 2 then some 6 else if c2 = 1 then some 7 else some 8
    else if c0 + c2 = 7 ∧ c0 + c3 = 2 then
      if c3 = 2 then some 9 else if c3 = 1 then some 10 else some 11
    else
      none) = some g ↔ _
  have hmk : ∀ a b c d : ℕ, c0 = a → c1 = b → c2 = c → c3 = d →
      ∀ s : Fin 4, #{j : Fin 9 | stateToFin4 (d₁ j, d₂ j) = s} =
        match s with | 0 => a | 1 => b | 2 => c | 3 => d := by
    intro a b c d ha hb hc hd s
    fin_cases s <;> assumption
  constructor
  · intro h
    by_cases h22 : c0 + c2 = 2 ∧ c0 + c3 = 2
    · simp only [h22, and_self, ↓reduceIte] at h
      split_ifs at h with hc0_2 hc0_1 <;> injection h with hg <;> subst hg <;>
        · dsimp only [groupTargetFin4, groupStateCounts]
          exact hmk _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · simp only [h22, ↓reduceIte] at h
      by_cases h77 : c0 + c2 = 7 ∧ c0 + c3 = 7
      · simp only [h77, and_self, ↓reduceIte] at h
        split_ifs at h with hc1_2 hc1_1 <;> injection h with hg <;> subst hg <;>
          · dsimp only [groupTargetFin4, groupStateCounts]
            exact hmk _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      · simp only [h77, ↓reduceIte] at h
        by_cases h27 : c0 + c2 = 2 ∧ c0 + c3 = 7
        · simp only [h27, and_self, ↓reduceIte] at h
          split_ifs at h with hc2_2 hc2_1 <;> injection h with hg <;> subst hg <;>
            · dsimp only [groupTargetFin4, groupStateCounts]
              exact hmk _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        · simp only [h27, ↓reduceIte] at h
          by_cases h72 : c0 + c2 = 7 ∧ c0 + c3 = 2
          · simp only [h72, and_self, ↓reduceIte] at h
            split_ifs at h with hc3_2 hc3_1 <;> injection h with hg <;> subst hg <;>
              · dsimp only [groupTargetFin4, groupStateCounts]
                exact hmk _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          · simp [h72] at h
  · intro h
    have h0 : c0 = groupTargetFin4 g 0 := h 0
    have h1 : c1 = groupTargetFin4 g 1 := h 1
    have h2 : c2 = groupTargetFin4 g 2 := h 2
    have h3 : c3 = groupTargetFin4 g 3 := h 3
    rcases g with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hg⟩ <;>
      simp [groupTargetFin4, groupStateCounts, h0, h1, h2, h3] at *; omega

private lemma classifyLocalPair_isSome_iff (d₁ d₂ : Fin 9 → Bool) :
    (classifyLocalPair d₁ d₂).isSome ↔
      (#{j : Fin 9 | d₁ j = true} = 2 ∨ #{j : Fin 9 | d₁ j = true} = 7) ∧
      (#{j : Fin 9 | d₂ j = true} = 2 ∨ #{j : Fin 9 | d₂ j = true} = 7) := by
  simp only [classifyLocalPair]
  split_ifs <;> simp <;> omega

/-- Set of pairs `(dir₁, dir₂)` of half-edge orientations with local in-degrees in `{2, 7}` at
every vertex and total `true`-count `9 * m` in each coordinate. -/
private def validOrientPairSet (m : ℕ) :
    Finset ((NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) :=
  (Finset.univ : Finset ((NineHalfEdge (2 * m) → Bool) ×
      (NineHalfEdge (2 * m) → Bool))).filter fun p ↦
    (∀ v : Fin (2 * m),
      (classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩)).isSome) ∧
    #{x : NineHalfEdge (2 * m) | p.1 x = true} = 9 * m ∧
    #{x : NineHalfEdge (2 * m) | p.2 x = true} = 9 * m

/-- Number of vertices of `p` classified into group `g : Fin 12`. -/
private def pairGroupCount (m : ℕ)
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) (g : Fin 12) : ℕ :=
  #{v : Fin (2 * m) | classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g}

/-- The `9`-component configuration vector determined by a pair `p` of half-edge orientations. -/
private def pairConfigVec (m : ℕ)
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) : Fin 9 → ℕ := fun i ↦
  match i with
  | 0 => pairGroupCount m p 0 + pairGroupCount m p 1 + pairGroupCount m p 2
  | 1 => pairGroupCount m p 0
  | 2 => pairGroupCount m p 1
  | 3 => pairGroupCount m p 6
  | 4 => pairGroupCount m p 7
  | 5 => pairGroupCount m p 9
  | 6 => pairGroupCount m p 10
  | 7 => pairGroupCount m p 3
  | 8 => pairGroupCount m p 4

private lemma sum_pairGroupCount_eq {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (hcls : ∀ v : Fin (2 * m),
      (classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩)).isSome) :
    ∑ g : Fin 12, pairGroupCount m p g = 2 * m := by
  classical
  have h1 : ∀ v : Fin (2 * m),
      (∑ g : Fin 12,
        if classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g
        then 1 else 0) = 1 := by
    intro v
    obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp (hcls v)
    rw [Finset.sum_eq_single g₀]
    · rw [hg₀]; simp
    · intro g _ hne; rw [hg₀]; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  simp only [pairGroupCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [h1]
  simp

private lemma sum_pairGroupCount_mul_d1 {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (hcls : ∀ v : Fin (2 * m),
      (classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩)).isSome)
    (ht1 : #{x : NineHalfEdge (2 * m) | p.1 x = true} = 9 * m) :
    ∑ g : Fin 12, pairGroupCount m p g * (groupTargetFin4 g 0 + groupTargetFin4 g 2) = 9 * m := by
  classical
  rw [← ht1, Finset.card_filter, sum_nineHalfEdge]
  have hv_eq : ∀ v : Fin (2 * m),
      (∑ j : Fin 9, if p.1 ⟨v, j⟩ = true then 1 else 0) =
      ∑ g : Fin 12,
        (if classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g then 1
          else 0) *
          (groupTargetFin4 g 0 + groupTargetFin4 g 2) := by
    intro v
    obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp (hcls v)
    have hfib := (classifyLocalPair_eq_some_iff _ _ g₀).mp hg₀
    rw [Finset.sum_eq_single g₀]
    · rw [hg₀]
      simp only [↓reduceIte, one_mul, ← hfib 0, ← hfib 2, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases p.1 ⟨v, j⟩ <;> cases p.2 ⟨v, j⟩ <;> decide
    · intro g _ hne; rw [hg₀]; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  simp_rw [hv_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [pairGroupCount, Finset.card_filter, Finset.sum_mul]

private lemma sum_pairGroupCount_mul_d2 {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (hcls : ∀ v : Fin (2 * m),
      (classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩)).isSome)
    (ht2 : #{x : NineHalfEdge (2 * m) | p.2 x = true} = 9 * m) :
    ∑ g : Fin 12, pairGroupCount m p g * (groupTargetFin4 g 0 + groupTargetFin4 g 3) = 9 * m := by
  classical
  rw [← ht2, Finset.card_filter, sum_nineHalfEdge]
  have hv_eq : ∀ v : Fin (2 * m),
      (∑ j : Fin 9, if p.2 ⟨v, j⟩ = true then 1 else 0) =
      ∑ g : Fin 12,
        (if classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g then 1
          else 0) *
          (groupTargetFin4 g 0 + groupTargetFin4 g 3) := by
    intro v
    obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp (hcls v)
    have hfib := (classifyLocalPair_eq_some_iff _ _ g₀).mp hg₀
    rw [Finset.sum_eq_single g₀]
    · rw [hg₀]
      simp only [↓reduceIte, one_mul, ← hfib 0, ← hfib 3, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases p.1 ⟨v, j⟩ <;> cases p.2 ⟨v, j⟩ <;> decide
    · intro g _ hne; rw [hg₀]; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
  simp_rw [hv_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [pairGroupCount, Finset.card_filter, Finset.sum_mul]

private lemma pairGroupCount_eq_groupCounts {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    {k : Fin 9 → ℕ} (hp : p ∈ validOrientPairSet m)
    (hvec : pairConfigVec m p = k) (g : Fin 12) :
    pairGroupCount m p g = groupCounts m k g := by
  rcases (Finset.mem_filter.mp hp).2 with ⟨hcls, ht1, ht2⟩
  have hpart := sum_pairGroupCount_eq hcls
  have hsum_d1 := sum_pairGroupCount_mul_d1 hcls ht1
  have hsum_d2 := sum_pairGroupCount_mul_d2 hcls ht2
  simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts] at hpart hsum_d1 hsum_d2
  have hk0 : pairGroupCount m p 0 + pairGroupCount m p 1 + pairGroupCount m p 2 = k 0 :=
    congrFun hvec 0
  have hk1 : pairGroupCount m p 0 = k 1 := congrFun hvec 1
  have hk2 : pairGroupCount m p 1 = k 2 := congrFun hvec 2
  have hk3 : pairGroupCount m p 6 = k 3 := congrFun hvec 3
  have hk4 : pairGroupCount m p 7 = k 4 := congrFun hvec 4
  have hk5 : pairGroupCount m p 9 = k 5 := congrFun hvec 5
  have hk6 : pairGroupCount m p 10 = k 6 := congrFun hvec 6
  have hk7 : pairGroupCount m p 3 = k 7 := congrFun hvec 7
  have hk8 : pairGroupCount m p 4 = k 8 := congrFun hvec 8
  fin_cases g
  · change pairGroupCount m p 0 = groupCounts m k 0; simp only [groupCounts]; omega
  · change pairGroupCount m p 1 = groupCounts m k 1; simp only [groupCounts]; omega
  · change pairGroupCount m p 2 = groupCounts m k 2; simp only [groupCounts]; omega
  · change pairGroupCount m p 3 = groupCounts m k 3; simp only [groupCounts]; omega
  · change pairGroupCount m p 4 = groupCounts m k 4; simp only [groupCounts]; omega
  · change pairGroupCount m p 5 = groupCounts m k 5; simp only [groupCounts]; omega
  · change pairGroupCount m p 6 = groupCounts m k 6; simp only [groupCounts]; omega
  · change pairGroupCount m p 7 = groupCounts m k 7; simp only [groupCounts]; omega
  · change pairGroupCount m p 8 = groupCounts m k 8; simp only [groupCounts]; omega
  · change pairGroupCount m p 9 = groupCounts m k 9; simp only [groupCounts]; omega
  · change pairGroupCount m p 10 = groupCounts m k 10; simp only [groupCounts]; omega
  · change pairGroupCount m p 11 = groupCounts m k 11; simp only [groupCounts]; omega

private lemma pairConfigVec_mapsTo (m : ℕ) :
    Set.MapsTo (pairConfigVec m) (validOrientPairSet m : Set _)
      (feasibleRegion m : Set (Fin 9 → ℕ)) := by
  intro p hp
  rcases (Finset.mem_filter.mp hp).2 with ⟨hcls, ht1, ht2⟩
  rw [Finset.mem_coe, mem_feasibleRegion]
  have hpart := sum_pairGroupCount_eq hcls
  have hsum_d1 := sum_pairGroupCount_mul_d1 hcls ht1
  have hsum_d2 := sum_pairGroupCount_mul_d2 hcls ht2
  simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts] at hpart hsum_d1 hsum_d2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [pairConfigVec] <;> omega

private lemma sum_sq_validOrientationCount_eq_sum_pair (m : ℕ) :
    ∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
      (validOrientationCount (2 * m) σ) ^ 2 =
    ∑ p ∈ validOrientPairSet m,
      #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
        (∀ x, p.1 (σ x) = !p.1 x) ∧ (∀ x, p.2 (σ x) = !p.2 x)) := by
  classical
  let P := SimpleGraph.pairingFinset (NineHalfEdge (2 * m))
  have h1 : ∀ σ ∈ P, (validOrientationCount (2 * m) σ) ^ 2 =
      #((validOrientPairSet m).filter fun p ↦
        (∀ x, p.1 (σ x) = !p.1 x) ∧ (∀ x, p.2 (σ x) = !p.2 x)) := by
    intro σ hσ
    rw [sq, validOrientationCount_def, ← Finset.card_product]
    congr 1
    ext ⟨d₁, d₂⟩
    simp only [validOrientPairSet, Finset.mem_product, mem_validOrientationSet,
      isValidPairingOrientation_iff_inDegree_two_or_seven, Finset.mem_filter,
      Finset.mem_univ, true_and, classifyLocalPair_isSome_iff,
      SimpleGraph.pairingInDegree_def]
    constructor
    · rintro ⟨⟨hp1, hd1⟩, ⟨hp2, hd2⟩⟩
      have htot : ∀ d : NineHalfEdge (2 * m) → Bool,
          (∀ x, d (σ x) = !d x) → #{x : NineHalfEdge (2 * m) | d x = true} = 9 * m := by
        intro d hpd
        have hfalse : #{x : NineHalfEdge (2 * m) | d x = false} =
            #{x : NineHalfEdge (2 * m) | d x = true} := by
          refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simp [hpd x, hx]
          · intro x₁ _ x₂ _ heq; exact σ.injective heq
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              (SimpleGraph.mem_pairingFinset.mp hσ).apply_apply y⟩
            simp [hpd y, hy]
        have hun := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (NineHalfEdge (2 * m)))) (p := fun x ↦ d x = true)
        have hcard : #(Finset.univ : Finset (NineHalfEdge (2 * m))) = 18 * m := by
          rw [Finset.card_univ, card_nineHalfEdge]; ring
        have hneg : (Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ ¬ d x = true) =
            Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ d x = false := by
          ext x; cases d x <;> simp
        rw [hneg, hcard] at hun
        omega
      exact ⟨⟨fun v ↦ ⟨hd1 v, hd2 v⟩, htot d₁ hp1, htot d₂ hp2⟩, hp1, hp2⟩
    · rintro ⟨⟨hcls, _, _⟩, hp1, hp2⟩
      exact ⟨⟨hp1, fun v ↦ (hcls v).1⟩, ⟨hp2, fun v ↦ (hcls v).2⟩⟩
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

private abbrev StateSubtype (m : ℕ)
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) (s : Fin 4) :=
  {x : NineHalfEdge (2 * m) // stateToFin4 (p.1 x, p.2 x) = s}

private def fin4Cases {α : Type*} (s : Fin 4)
    (f0 : s = 0 → α) (f1 : s = 1 → α) (f2 : s = 2 → α) (f3 : s = 3 → α) : α :=
  match s with
  | ⟨0, _⟩ => f0 rfl
  | ⟨1, _⟩ => f1 rfl
  | ⟨2, _⟩ => f2 rfl
  | ⟨3, _⟩ => f3 rfl

private lemma fin4Cases_zero {α : Type*} {s : Fin 4} (h : s = 0)
    (f0 : s = 0 → α) (f1 : s = 1 → α) (f2 : s = 2 → α) (f3 : s = 3 → α) :
    fin4Cases s f0 f1 f2 f3 = f0 h := by
  subst h; rfl

private lemma fin4Cases_one {α : Type*} {s : Fin 4} (h : s = 1)
    (f0 : s = 0 → α) (f1 : s = 1 → α) (f2 : s = 2 → α) (f3 : s = 3 → α) :
    fin4Cases s f0 f1 f2 f3 = f1 h := by
  subst h; rfl

private lemma fin4Cases_two {α : Type*} {s : Fin 4} (h : s = 2)
    (f0 : s = 0 → α) (f1 : s = 1 → α) (f2 : s = 2 → α) (f3 : s = 3 → α) :
    fin4Cases s f0 f1 f2 f3 = f2 h := by
  subst h; rfl

private lemma fin4Cases_three {α : Type*} {s : Fin 4} (h : s = 3)
    (f0 : s = 0 → α) (f1 : s = 1 → α) (f2 : s = 2 → α) (f3 : s = 3 → α) :
    fin4Cases s f0 f1 f2 f3 = f3 h := by
  subst h; rfl

private def pairStateInv {m : ℕ}
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool))
    (e01 : StateSubtype m p 0 ≃ StateSubtype m p 1)
    (e23 : StateSubtype m p 2 ≃ StateSubtype m p 3)
    (x : NineHalfEdge (2 * m)) : NineHalfEdge (2 * m) :=
  fin4Cases (stateToFin4 (p.1 x, p.2 x))
    (fun h0 ↦ (e01 ⟨x, h0⟩).1)
    (fun h1 ↦ (e01.symm ⟨x, h1⟩).1)
    (fun h2 ↦ (e23 ⟨x, h2⟩).1)
    (fun h3 ↦ (e23.symm ⟨x, h3⟩).1)

private lemma pairStateInv_involutive {m : ℕ}
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool))
    (e01 : StateSubtype m p 0 ≃ StateSubtype m p 1)
    (e23 : StateSubtype m p 2 ≃ StateSubtype m p 3) :
    Function.Involutive (pairStateInv p e01 e23) := by
  intro x
  rcases h : stateToFin4 (p.1 x, p.2 x) with ⟨_ | _ | _ | _ | k', hlt⟩
  · have hx1 : pairStateInv p e01 e23 x = (e01 ⟨x, h⟩).1 := by
      dsimp only [pairStateInv]; rw [fin4Cases_zero h]
    rw [hx1]
    have h1 := (e01 ⟨x, h⟩).2
    dsimp only [pairStateInv]; rw [fin4Cases_one h1]
    exact congrArg Subtype.val (e01.symm_apply_apply ⟨x, h⟩)
  · have hx1 : pairStateInv p e01 e23 x = (e01.symm ⟨x, h⟩).1 := by
      dsimp only [pairStateInv]; rw [fin4Cases_one h]
    rw [hx1]
    have h0 := (e01.symm ⟨x, h⟩).2
    dsimp only [pairStateInv]; rw [fin4Cases_zero h0]
    exact congrArg Subtype.val (e01.apply_symm_apply ⟨x, h⟩)
  · have hx1 : pairStateInv p e01 e23 x = (e23 ⟨x, h⟩).1 := by
      dsimp only [pairStateInv]; rw [fin4Cases_two h]
    rw [hx1]
    have h3 := (e23 ⟨x, h⟩).2
    dsimp only [pairStateInv]; rw [fin4Cases_three h3]
    exact congrArg Subtype.val (e23.symm_apply_apply ⟨x, h⟩)
  · have hx1 : pairStateInv p e01 e23 x = (e23.symm ⟨x, h⟩).1 := by
      dsimp only [pairStateInv]; rw [fin4Cases_three h]
    rw [hx1]
    have h2 := (e23.symm ⟨x, h⟩).2
    dsimp only [pairStateInv]; rw [fin4Cases_two h2]
    exact congrArg Subtype.val (e23.apply_symm_apply ⟨x, h⟩)
  · omega

private lemma pairStateInv_ne_self {m : ℕ}
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool))
    (e01 : StateSubtype m p 0 ≃ StateSubtype m p 1)
    (e23 : StateSubtype m p 2 ≃ StateSubtype m p 3)
    (x : NineHalfEdge (2 * m)) :
    pairStateInv p e01 e23 x ≠ x := by
  rcases h : stateToFin4 (p.1 x, p.2 x) with ⟨_ | _ | _ | _ | k', hlt⟩
  · dsimp only [pairStateInv]; rw [fin4Cases_zero h]
    intro heq
    have h1 := (e01 ⟨x, h⟩).2
    rw [heq, h] at h1
    simp at h1
  · dsimp only [pairStateInv]; rw [fin4Cases_one h]
    intro heq
    have h0 := (e01.symm ⟨x, h⟩).2
    rw [heq, h] at h0
    simp at h0
  · dsimp only [pairStateInv]; rw [fin4Cases_two h]
    intro heq
    have h3 := (e23 ⟨x, h⟩).2
    rw [heq, h] at h3
    simp at h3
  · dsimp only [pairStateInv]; rw [fin4Cases_three h]
    intro heq
    have h2 := (e23.symm ⟨x, h⟩).2
    rw [heq, h] at h2
    simp at h2
  · omega

private lemma pairStateInv_flip {m : ℕ}
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool))
    (e01 : StateSubtype m p 0 ≃ StateSubtype m p 1)
    (e23 : StateSubtype m p 2 ≃ StateSubtype m p 3)
    (x : NineHalfEdge (2 * m)) :
    p.1 (pairStateInv p e01 e23 x) = !p.1 x ∧ p.2 (pairStateInv p e01 e23 x) = !p.2 x := by
  have hpx := (fin4ToState_stateToFin4 (p.1 x, p.2 x)).symm
  rcases h : stateToFin4 (p.1 x, p.2 x) with ⟨_ | _ | _ | _ | k', hlt⟩
  · dsimp only [pairStateInv]; rw [fin4Cases_zero h]
    have h1 := (e01 ⟨x, h⟩).2
    have hpy := (fin4ToState_stateToFin4 (p.1 (e01 ⟨x, h⟩).1, p.2 (e01 ⟨x, h⟩).1)).symm
    rw [h] at hpx; rw [h1] at hpy
    simp only [fin4ToState, Prod.mk.injEq] at hpx hpy
    simp [hpx.1, hpx.2, hpy.1, hpy.2]
  · dsimp only [pairStateInv]; rw [fin4Cases_one h]
    have h0 := (e01.symm ⟨x, h⟩).2
    have hpy := (fin4ToState_stateToFin4 (p.1 (e01.symm ⟨x, h⟩).1, p.2 (e01.symm ⟨x, h⟩).1)).symm
    rw [h] at hpx; rw [h0] at hpy
    simp only [fin4ToState, Prod.mk.injEq] at hpx hpy
    simp [hpx.1, hpx.2, hpy.1, hpy.2]
  · dsimp only [pairStateInv]; rw [fin4Cases_two h]
    have h3 := (e23 ⟨x, h⟩).2
    have hpy := (fin4ToState_stateToFin4 (p.1 (e23 ⟨x, h⟩).1, p.2 (e23 ⟨x, h⟩).1)).symm
    rw [h] at hpx; rw [h3] at hpy
    simp only [fin4ToState, Prod.mk.injEq] at hpx hpy
    simp [hpx.1, hpx.2, hpy.1, hpy.2]
  · dsimp only [pairStateInv]; rw [fin4Cases_three h]
    have h2 := (e23.symm ⟨x, h⟩).2
    have hpy := (fin4ToState_stateToFin4 (p.1 (e23.symm ⟨x, h⟩).1, p.2 (e23.symm ⟨x, h⟩).1)).symm
    rw [h] at hpx; rw [h2] at hpy
    simp only [fin4ToState, Prod.mk.injEq] at hpx hpy
    simp [hpx.1, hpx.2, hpy.1, hpy.2]
  · omega

private lemma card_stateSubtype_eq {m : ℕ} {k : Fin 9 → ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (hk : IsFeasibleConfig m k) (hp : p ∈ validOrientPairSet m)
    (hvec : pairConfigVec m p = k) :
    Fintype.card (StateSubtype m p 0) = inInCount m k ∧
    Fintype.card (StateSubtype m p 1) = inInCount m k ∧
    Fintype.card (StateSubtype m p 2) = inOutCount m k ∧
    Fintype.card (StateSubtype m p 3) = inOutCount m k := by
  classical
  have hcls := (Finset.mem_filter.mp hp).2.1
  have hcState_eq : ∀ s : Fin 4,
      Fintype.card (StateSubtype m p s) =
        ∑ g : Fin 12, groupCounts m k g * groupTargetFin4 g s := by
    intro s
    rw [Fintype.card_subtype, Finset.card_filter, sum_nineHalfEdge]
    have hv_eq : ∀ v : Fin (2 * m),
        (∑ j : Fin 9, if stateToFin4 (p.1 ⟨v, j⟩, p.2 ⟨v, j⟩) = s then 1 else 0) =
        ∑ g : Fin 12,
          (if classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g then 1
            else 0) *
            groupTargetFin4 g s := by
      intro v
      obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp (hcls v)
      have hfib := (classifyLocalPair_eq_some_iff _ _ g₀).mp hg₀
      rw [Finset.sum_eq_single g₀]
      · rw [hg₀]; simp only [↓reduceIte, one_mul, ← hfib s, Finset.card_filter]
      · intro g _ hne; rw [hg₀]; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
    simp_rw [hv_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← pairGroupCount_eq_groupCounts hp hvec g, pairGroupCount, Finset.card_filter,
      Finset.sum_mul]
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  have hc0 : Fintype.card (StateSubtype m p 0) = inInCount m k := by
    rw [hcState_eq 0]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, inInCount, groupCounts]
    omega
  have hc1 : Fintype.card (StateSubtype m p 1) = inInCount m k := by
    rw [hcState_eq 1]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, inInCount, groupCounts]
    omega
  have hc2 : Fintype.card (StateSubtype m p 2) = inOutCount m k := by
    rw [hcState_eq 2, inOutCount, ← hc0, hcState_eq 0]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, groupCounts]
    omega
  have hc3 : Fintype.card (StateSubtype m p 3) = inOutCount m k := by
    rw [hcState_eq 3, inOutCount, ← hc0, hcState_eq 0]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, groupCounts]
    omega
  exact ⟨hc0, hc1, hc2, hc3⟩

private def pairingFiberFinset (m : ℕ)
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) :
    Finset (NinePairing (2 * m)) :=
  (SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
    (∀ x, p.1 (σ x) = !p.1 x) ∧ (∀ x, p.2 (σ x) = !p.2 x)

private def pairingFiberToFun {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (u : pairingFiberFinset m p) :
    (StateSubtype m p 0 ≃ StateSubtype m p 1) × (StateSubtype m p 2 ≃ StateSubtype m p 3) :=
  have hσ := Finset.mem_filter.mp u.2
  have hinv := (SimpleGraph.mem_pairingFinset.mp hσ.1).apply_apply
  have hor1 := hσ.2.1
  have hor2 := hσ.2.2
  ({ toFun := fun x ↦ ⟨u.1 x.1, by
      have hpx := (fin4ToState_stateToFin4 (p.1 x.1, p.2 x.1)).symm
      rw [x.2] at hpx
      simp only [fin4ToState, Prod.mk.injEq] at hpx
      simp [stateToFin4, hor1 x.1, hor2 x.1, hpx.1, hpx.2]⟩
     invFun := fun y ↦ ⟨u.1 y.1, by
      have hpy := (fin4ToState_stateToFin4 (p.1 y.1, p.2 y.1)).symm
      rw [y.2] at hpy
      simp only [fin4ToState, Prod.mk.injEq] at hpy
      simp [stateToFin4, hor1 y.1, hor2 y.1, hpy.1, hpy.2]⟩
     left_inv := fun x ↦ Subtype.ext (hinv x.1)
     right_inv := fun y ↦ Subtype.ext (hinv y.1) },
   { toFun := fun x ↦ ⟨u.1 x.1, by
      have hpx := (fin4ToState_stateToFin4 (p.1 x.1, p.2 x.1)).symm
      rw [x.2] at hpx
      simp only [fin4ToState, Prod.mk.injEq] at hpx
      simp [stateToFin4, hor1 x.1, hor2 x.1, hpx.1, hpx.2]⟩
     invFun := fun y ↦ ⟨u.1 y.1, by
      have hpy := (fin4ToState_stateToFin4 (p.1 y.1, p.2 y.1)).symm
      rw [y.2] at hpy
      simp only [fin4ToState, Prod.mk.injEq] at hpy
      simp [stateToFin4, hor1 y.1, hor2 y.1, hpy.1, hpy.2]⟩
     left_inv := fun x ↦ Subtype.ext (hinv x.1)
     right_inv := fun y ↦ Subtype.ext (hinv y.1) })

private lemma pairingFiberInvFun_mem {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (e : (StateSubtype m p 0 ≃ StateSubtype m p 1) ×
      (StateSubtype m p 2 ≃ StateSubtype m p 3)) :
    ({ toFun := pairStateInv p e.1 e.2
       invFun := pairStateInv p e.1 e.2
       left_inv := pairStateInv_involutive p e.1 e.2
       right_inv := pairStateInv_involutive p e.1 e.2 } : NinePairing (2 * m)) ∈
      pairingFiberFinset m p := by
  rw [pairingFiberFinset, Finset.mem_filter, SimpleGraph.mem_pairingFinset]
  refine ⟨⟨pairStateInv_involutive p e.1 e.2, pairStateInv_ne_self p e.1 e.2⟩,
    fun x ↦ (pairStateInv_flip p e.1 e.2 x).1,
    fun x ↦ (pairStateInv_flip p e.1 e.2 x).2⟩

private def pairingFiberInvFun {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (e : (StateSubtype m p 0 ≃ StateSubtype m p 1) ×
      (StateSubtype m p 2 ≃ StateSubtype m p 3)) :
    pairingFiberFinset m p :=
  ⟨{ toFun := pairStateInv p e.1 e.2
     invFun := pairStateInv p e.1 e.2
     left_inv := pairStateInv_involutive p e.1 e.2
     right_inv := pairStateInv_involutive p e.1 e.2 }, pairingFiberInvFun_mem e⟩

private lemma pairingFiber_left_inv {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (u : pairingFiberFinset m p) :
    pairingFiberInvFun (pairingFiberToFun u) = u := by
  rcases u with ⟨σ, hσ⟩
  apply Subtype.ext
  refine Equiv.ext fun x ↦ ?_
  have h0 : (pairingFiberInvFun (pairingFiberToFun ⟨σ, hσ⟩)).1 x =
      pairStateInv p (pairingFiberToFun ⟨σ, hσ⟩).1 (pairingFiberToFun ⟨σ, hσ⟩).2 x := rfl
  rw [h0]
  rcases h : stateToFin4 (p.1 x, p.2 x) with ⟨_ | _ | _ | _ | k', hlt⟩
  · dsimp only [pairStateInv]; rw [fin4Cases_zero h]; rfl
  · dsimp only [pairStateInv]; rw [fin4Cases_one h]; rfl
  · dsimp only [pairStateInv]; rw [fin4Cases_two h]; rfl
  · dsimp only [pairStateInv]; rw [fin4Cases_three h]; rfl
  · omega

private lemma pairingFiber_right_inv {m : ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (e : (StateSubtype m p 0 ≃ StateSubtype m p 1) ×
      (StateSubtype m p 2 ≃ StateSubtype m p 3)) :
    pairingFiberToFun (pairingFiberInvFun e) = e := by
  rcases e with ⟨e01, e23⟩
  apply Prod.ext
  · refine Equiv.ext fun x ↦ Subtype.ext ?_
    have h0 : ((pairingFiberToFun (pairingFiberInvFun (e01, e23))).1 x).1 =
        pairStateInv p e01 e23 x.1 := rfl
    rw [h0]
    dsimp only [pairStateInv]
    rw [fin4Cases_zero x.2]
  · refine Equiv.ext fun x ↦ Subtype.ext ?_
    have h0 : ((pairingFiberToFun (pairingFiberInvFun (e01, e23))).2 x).1 =
        pairStateInv p e01 e23 x.1 := rfl
    rw [h0]
    dsimp only [pairStateInv]
    rw [fin4Cases_two x.2]

private lemma card_pairing_fiber {m : ℕ} {k : Fin 9 → ℕ}
    {p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)}
    (hk : IsFeasibleConfig m k) (hp : p ∈ validOrientPairSet m)
    (hvec : pairConfigVec m p = k) :
    #(pairingFiberFinset m p) = (inInCount m k)! * (inOutCount m k)! := by
  classical
  have hbij : Fintype.card (pairingFiberFinset m p) =
      Fintype.card ((StateSubtype m p 0 ≃ StateSubtype m p 1) ×
        (StateSubtype m p 2 ≃ StateSubtype m p 3)) :=
    Fintype.card_congr
      { toFun := pairingFiberToFun
        invFun := pairingFiberInvFun
        left_inv := pairingFiber_left_inv
        right_inv := pairingFiber_right_inv }
  obtain ⟨hc0, hc1, hc2, hc3⟩ := card_stateSubtype_eq hk hp hvec
  rw [← Fintype.card_coe (pairingFiberFinset m p), hbij, Fintype.card_prod]
  have heq01 :
      (StateSubtype m p 0 ≃ StateSubtype m p 1) ≃ Equiv.Perm (Fin (inInCount m k)) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hc0) (Fintype.equivFinOfCardEq hc1)
  have heq23 :
      (StateSubtype m p 2 ≃ StateSubtype m p 3) ≃ Equiv.Perm (Fin (inOutCount m k)) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hc2) (Fintype.equivFinOfCardEq hc3)
  rw [Fintype.card_congr heq01, Fintype.card_congr heq23, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]

private def pairGroupMap (m : ℕ)
    (p : (NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool))
    (v : Fin (2 * m)) : Fin 12 :=
  (classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩)).getD 0

private def validGroupMaps (m : ℕ) (k : Fin 9 → ℕ) : Finset (Fin (2 * m) → Fin 12) :=
  (Finset.univ : Finset (Fin (2 * m) → Fin 12)).filter fun psi ↦
    ∀ g : Fin 12, #{v : Fin (2 * m) | psi v = g} = groupCounts m k g

private def localStateChoiceSet (g : Fin 12) : Finset (Fin 9 → Fin 4) :=
  (Finset.univ : Finset (Fin 9 → Fin 4)).filter fun f ↦
    ∀ s : Fin 4, #{j : Fin 9 | f j = s} = groupTargetFin4 g s

private def validOrientPairGroupFiber (m : ℕ) (k : Fin 9 → ℕ) (psi : Fin (2 * m) → Fin 12) :
    Finset ((NineHalfEdge (2 * m) → Bool) × (NineHalfEdge (2 * m) → Bool)) :=
  ((validOrientPairSet m).filter fun p ↦ pairConfigVec m p = k).filter fun p ↦
    pairGroupMap m p = psi

private def validOrientPairGroupToFun {m : ℕ} {k : Fin 9 → ℕ} {psi : Fin (2 * m) → Fin 12}
    (u : validOrientPairGroupFiber m k psi) (v : Fin (2 * m)) :
    localStateChoiceSet (psi v) :=
  ⟨fun j ↦ stateToFin4 (u.1.1 ⟨v, j⟩, u.1.2 ⟨v, j⟩), by
    have hp1 := (Finset.mem_filter.mp u.2).1
    have hgrp : pairGroupMap m u.1 = psi := (Finset.mem_filter.mp u.2).2
    have hcls := ((Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2).1 v
    obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp hcls
    have hpsiv : psi v = g₀ := by
      have := congrFun hgrp v
      dsimp only [pairGroupMap] at this
      rw [hg₀, Option.getD_some] at this
      exact this.symm
    rw [localStateChoiceSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hpsiv]
    exact (classifyLocalPair_eq_some_iff _ _ g₀).mp hg₀⟩

private lemma validOrientPairGroupInvFun_mem {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k)
    {psi : Fin (2 * m) → Fin 12} (hpsi : psi ∈ validGroupMaps m k)
    (F : ∀ v : Fin (2 * m), localStateChoiceSet (psi v)) :
    (fun x : NineHalfEdge (2 * m) ↦ (fin4ToState ((F x.1).1 x.2)).1,
      fun x : NineHalfEdge (2 * m) ↦ (fin4ToState ((F x.1).1 x.2)).2) ∈
      validOrientPairGroupFiber m k psi := by
  classical
  have hpsi_cnt : ∀ g : Fin 12, #{v : Fin (2 * m) | psi v = g} = groupCounts m k g :=
    (Finset.mem_filter.mp hpsi).2
  have hcls : ∀ v : Fin (2 * m),
      classifyLocalPair (fun j ↦ (fin4ToState ((F v).1 j)).1)
        (fun j ↦ (fin4ToState ((F v).1 j)).2) = some (psi v) := by
    intro v
    rw [classifyLocalPair_eq_some_iff]
    intro s
    have hf := (Finset.mem_filter.mp (F v).2).2 s
    simpa [stateToFin4_fin4ToState] using hf
  have hvec_eq : pairConfigVec m (fun x ↦ (fin4ToState ((F x.1).1 x.2)).1,
      fun x ↦ (fin4ToState ((F x.1).1 x.2)).2) = k := by
    have hg_eq : ∀ g : Fin 12,
        pairGroupCount m (fun x ↦ (fin4ToState ((F x.1).1 x.2)).1,
          fun x ↦ (fin4ToState ((F x.1).1 x.2)).2) g = groupCounts m k g := by
      intro g
      simp only [pairGroupCount, hcls]
      simpa using hpsi_cnt g
    rcases hk with ⟨h0, h12, h78, h34, h56⟩
    ext i
    fin_cases i
    · change pairGroupCount m _ 0 + pairGroupCount m _ 1 + pairGroupCount m _ 2 = k 0
      simp only [hg_eq, groupCounts]; omega
    · change pairGroupCount m _ 0 = k 1
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 1 = k 2
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 6 = k 3
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 7 = k 4
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 9 = k 5
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 10 = k 6
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 3 = k 7
      simp only [hg_eq, groupCounts]
    · change pairGroupCount m _ 4 = k 8
      simp only [hg_eq, groupCounts]
  have hgrp_eq : pairGroupMap m (fun x ↦ (fin4ToState ((F x.1).1 x.2)).1,
      fun x ↦ (fin4ToState ((F x.1).1 x.2)).2) = psi := by
    ext v
    dsimp only [pairGroupMap]
    rw [hcls v, Option.getD_some]
  have htot1 : #{x : NineHalfEdge (2 * m) |
      (fin4ToState ((F x.1).1 x.2)).1 = true} = 9 * m := by
    rw [Finset.card_filter, sum_nineHalfEdge]
    have hv_eq : ∀ v : Fin (2 * m),
        (∑ j : Fin 9, if (fin4ToState ((F v).1 j)).1 = true then 1 else 0) =
        groupTargetFin4 (psi v) 0 + groupTargetFin4 (psi v) 2 := by
      intro v
      have hfib := (classifyLocalPair_eq_some_iff _ _ (psi v)).mp (hcls v)
      simp only [← hfib 0, ← hfib 2, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases (F v).1 j using Fin.cases with
      | zero => rfl
      | succ i => fin_cases i <;> rfl
    simp_rw [hv_eq]
    have hsum_g : ∑ v : Fin (2 * m),
        (groupTargetFin4 (psi v) 0 + groupTargetFin4 (psi v) 2) =
        ∑ g : Fin 12, groupCounts m k g *
          (groupTargetFin4 g 0 + groupTargetFin4 g 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := psi) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
        Finset.sum_const, smul_eq_mul, hpsi_cnt g]
    rw [hsum_g]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, groupCounts]
    rcases hk with ⟨h0, h12, h78, h34, h56⟩
    omega
  have htot2 : #{x : NineHalfEdge (2 * m) |
      (fin4ToState ((F x.1).1 x.2)).2 = true} = 9 * m := by
    rw [Finset.card_filter, sum_nineHalfEdge]
    have hv_eq : ∀ v : Fin (2 * m),
        (∑ j : Fin 9, if (fin4ToState ((F v).1 j)).2 = true then 1 else 0) =
        groupTargetFin4 (psi v) 0 + groupTargetFin4 (psi v) 3 := by
      intro v
      have hfib := (classifyLocalPair_eq_some_iff _ _ (psi v)).mp (hcls v)
      simp only [← hfib 0, ← hfib 3, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases (F v).1 j using Fin.cases with
      | zero => rfl
      | succ i => fin_cases i <;> rfl
    simp_rw [hv_eq]
    have hsum_g : ∑ v : Fin (2 * m),
        (groupTargetFin4 (psi v) 0 + groupTargetFin4 (psi v) 3) =
        ∑ g : Fin 12, groupCounts m k g *
          (groupTargetFin4 g 0 + groupTargetFin4 g 3) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := psi) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
        Finset.sum_const, smul_eq_mul, hpsi_cnt g]
    rw [hsum_g]
    simp only [sum_univ_twelve, groupTargetFin4, groupStateCounts, groupCounts]
    rcases hk with ⟨h0, h12, h78, h34, h56⟩
    omega
  rw [validOrientPairGroupFiber, Finset.mem_filter, Finset.mem_filter, validOrientPairSet,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact ⟨⟨⟨fun v ↦ by rw [hcls v]; rfl, htot1, htot2⟩, hvec_eq⟩, hgrp_eq⟩

private def validOrientPairGroupInvFun {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k)
    {psi : Fin (2 * m) → Fin 12} (hpsi : psi ∈ validGroupMaps m k)
    (F : ∀ v : Fin (2 * m), localStateChoiceSet (psi v)) :
    validOrientPairGroupFiber m k psi :=
  ⟨(fun x ↦ (fin4ToState ((F x.1).1 x.2)).1, fun x ↦ (fin4ToState ((F x.1).1 x.2)).2),
    validOrientPairGroupInvFun_mem hk hpsi F⟩

private lemma validOrientPairGroup_left_inv {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k)
    {psi : Fin (2 * m) → Fin 12} (hpsi : psi ∈ validGroupMaps m k)
    (u : validOrientPairGroupFiber m k psi) :
    validOrientPairGroupInvFun hk hpsi (validOrientPairGroupToFun u) = u := by
  rcases u with ⟨⟨d₁, d₂⟩, hu⟩
  apply Subtype.ext
  apply Prod.ext
  · funext ⟨v, j⟩
    exact congrArg Prod.fst (fin4ToState_stateToFin4 (d₁ ⟨v, j⟩, d₂ ⟨v, j⟩))
  · funext ⟨v, j⟩
    exact congrArg Prod.snd (fin4ToState_stateToFin4 (d₁ ⟨v, j⟩, d₂ ⟨v, j⟩))

private lemma validOrientPairGroup_right_inv {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k)
    {psi : Fin (2 * m) → Fin 12} (hpsi : psi ∈ validGroupMaps m k)
    (F : ∀ v : Fin (2 * m), localStateChoiceSet (psi v)) :
    validOrientPairGroupToFun (validOrientPairGroupInvFun hk hpsi F) = F := by
  funext v
  apply Subtype.ext
  funext j
  exact stateToFin4_fin4ToState ((F v).1 j)

private lemma card_validOrientPairGroupFiber {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k)
    {psi : Fin (2 * m) → Fin 12} (hpsi : psi ∈ validGroupMaps m k) :
    #(validOrientPairGroupFiber m k psi) = spointsCount m k := by
  classical
  have hpsi_cnt : ∀ g : Fin 12, #{v : Fin (2 * m) | psi v = g} = groupCounts m k g :=
    (Finset.mem_filter.mp hpsi).2
  have hbij_loc : Fintype.card (validOrientPairGroupFiber m k psi) =
      Fintype.card (∀ v : Fin (2 * m), localStateChoiceSet (psi v)) :=
    Fintype.card_congr
      { toFun := validOrientPairGroupToFun
        invFun := validOrientPairGroupInvFun hk hpsi
        left_inv := validOrientPairGroup_left_inv hk hpsi
        right_inv := validOrientPairGroup_right_inv hk hpsi }
  have hprod_v : ∀ v : Fin (2 * m),
      Fintype.card (localStateChoiceSet (psi v)) = groupLocalChoiceCount (psi v) := by
    intro v
    rw [Fintype.card_coe]
    exact card_localFibers_eq_groupLocalChoiceCount (psi v)
  rw [← Fintype.card_coe (validOrientPairGroupFiber m k psi), hbij_loc, Fintype.card_pi]
  simp_rw [hprod_v]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := psi) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hprod_g : ∀ g ∈ (Finset.univ : Finset (Fin 12)),
      (∏ v ∈ Finset.univ.filter fun v : Fin (2 * m) ↦ psi v = g, groupLocalChoiceCount (psi v)) =
      (groupLocalChoiceCount g) ^ (groupCounts m k g) := by
    intro g _
    rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
      Finset.prod_const, hpsi_cnt g]
  rw [Finset.prod_congr rfl hprod_g]
  simp only [prod_univ_twelve, groupLocalChoiceCount, spointsCount, groupCounts, pow_add]
  ring

private lemma card_validOrientPair_fiber {m : ℕ} {k : Fin 9 → ℕ} (hk : IsFeasibleConfig m k) :
    #((validOrientPairSet m).filter fun p ↦ pairConfigVec m p = k) =
      groupMultinomial m k * spointsCount m k := by
  have hmaps2 : Set.MapsTo (pairGroupMap m)
      (((validOrientPairSet m).filter fun p ↦ pairConfigVec m p = k) : Set _)
      (validGroupMaps m k : Set _) := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_vec := (Finset.mem_filter.mp hp).2
    have hcls := (Finset.mem_filter.mp hp_mem).2.1
    rw [Finset.mem_coe]
    simp only [validGroupMaps, Finset.mem_filter, Finset.mem_univ, true_and]
    intro g
    have heq_set : (Finset.univ.filter fun v : Fin (2 * m) ↦ pairGroupMap m p v = g) =
        Finset.univ.filter fun v : Fin (2 * m) ↦
          classifyLocalPair (fun j ↦ p.1 ⟨v, j⟩) (fun j ↦ p.2 ⟨v, j⟩) = some g := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp (hcls v)
      dsimp only [pairGroupMap]
      rw [hg₀, Option.getD_some]
      simp
    rw [heq_set]
    exact pairGroupCount_eq_groupCounts hp_mem hp_vec g
  rw [Finset.card_eq_sum_card_fiberwise hmaps2]
  refine (Finset.sum_congr rfl (g := fun _ ↦ spointsCount m k) fun psi hpsi ↦ ?_).trans ?_
  · have hset : (((validOrientPairSet m).filter fun p ↦ pairConfigVec m p = k).filter fun p ↦
        pairGroupMap m p = psi) = validOrientPairGroupFiber m k psi := by
      ext p; simp [validOrientPairGroupFiber]
    rw [hset]
    exact card_validOrientPairGroupFiber hk hpsi
  · rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hsum_k : ∑ g ∈ (Finset.univ : Finset (Fin 12)), groupCounts m k g =
        Fintype.card (Fin (2 * m)) := by
      rw [Fintype.card_fin]
      exact sum_groupCounts_eq hk
    rw [groupMultinomial, ← card_fun_fiber_eq_multinomial
      (Finset.univ : Finset (Fin 12)) (groupCounts m k) hsum_k]
    congr 1
    ext psi
    simp [validGroupMaps]

/-- Exact total count of triples `(σ, dir₁, dir₂)` where `σ ∈ pairingFinset (NineHalfEdge (2 * m))`
and `dir₁, dir₂ ∈ validOrientationSet (2 * m) σ`. -/
theorem sum_sq_validOrientationCount_even (m : ℕ) :
    ∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
      (validOrientationCount (2 * m) σ) ^ 2 =
    ∑ k ∈ feasibleRegion m,
      groupMultinomial m k * spointsCount m k * (inInCount m k)! * (inOutCount m k)! := by
  classical
  rw [sum_sq_validOrientationCount_eq_sum_pair,
    ← Finset.sum_fiberwise_of_maps_to fun p hp ↦ pairConfigVec_mapsTo m hp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_feas : IsFeasibleConfig m k := mem_feasibleRegion.mp hk
  have hpair_fib : ∀ p ∈ (validOrientPairSet m).filter fun p ↦ pairConfigVec m p = k,
      #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦
        (∀ x, p.1 (σ x) = !p.1 x) ∧ (∀ x, p.2 (σ x) = !p.2 x)) =
        (inInCount m k)! * (inOutCount m k)! := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_vec := (Finset.mem_filter.mp hp).2
    exact card_pairing_fiber hk_feas hp_mem hp_vec
  rw [Finset.sum_congr rfl hpair_fib, Finset.sum_const, smul_eq_mul,
    card_validOrientPair_fiber hk_feas]
  ring

/-- Exact second moment $\mathbb{E}[Y(2m)^2]$ under `nineConfigMeasure (2 * m)`. -/
theorem integral_sq_validOrientationCount_even (m : ℕ) :
    ∫ σ, ((validOrientationCount (2 * m) σ : ℝ) ^ 2) ∂(nineConfigMeasure (2 * m)) =
      (∑ k ∈ feasibleRegion m,
        (groupMultinomial m k : ℝ) * (spointsCount m k : ℝ) *
          ((inInCount m k)! : ℝ) * ((inOutCount m k)! : ℝ)) /
        (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) := by
  classical
  have hprob : MeasureTheory.IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
    isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
  rw [integral_fintype]
  swap; · exact MeasureTheory.Integrable.of_finite
  have hsmul : ∀ σ : NinePairing (2 * m),
      (nineConfigMeasure (2 * m)).real {σ} • ((validOrientationCount (2 * m) σ : ℝ) ^ 2) =
        if SimpleGraph.IsPairing σ then
          (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ)⁻¹ *
            ((validOrientationCount (2 * m) σ : ℝ) ^ 2)
        else 0 := by
    intro σ
    rw [Measure.real_def, nineConfigMeasure_def,
      SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure,
      SimpleGraph.uniformPairingMeasure_singleton, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hsmul, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun σ : NinePairing (2 * m) ↦ SimpleGraph.IsPairing σ) =
      SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) := by
    ext σ; simp [SimpleGraph.mem_pairingFinset]
  rw [hfilt, ← Finset.mul_sum]
  simp_rw [← Nat.cast_pow]
  rw [← Nat.cast_sum, sum_sq_validOrientationCount_even, div_eq_inv_mul]
  push_cast
  rfl

end Papers.arxiv_2210_12103
