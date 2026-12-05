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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_12103.Definitions

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum

/-!
# First Moment $\mathbb{E}[Y]$ of Valid Modulo-5 Orientations in $\mathcal{P}_{n, 9}$

This module establishes the exact first-moment formula and Stirling asymptotic for the number
$Y(n)$ of valid modulo-`5` orientations of a random pairing in $\mathcal{P}_{n, 9}$ (Section 2,
Equation `(1)` of Delcourt–Huq–Prałat, `arXiv:2210.12103`):

1. **Double-factorial identity**: `(2 * k - 1)‼ * k! * 2 ^ k = (2 * k)!` for every `k : ℕ`,
   expressing the total number of pairings $M(9n) = (9n - 1)‼$ as $(9n)! / ((9n/2)! \, 2^{9n/2})$.
2. **Exact pairing-orientation count**: for `n = 2 * m`, summing `validOrientationCount (2 * m) σ`
   over all `σ ∈ pairingFinset (NineHalfEdge (2 * m))` yields
   `(2 * m).choose m * 36 ^ (2 * m) * (9 * m)!` (and vanishes for odd `n`).
3. **Exact first moment $\mathbb{E}[Y]$ (`integral_validOrientationCount_even`)**:
   $$\mathbb{E}[Y] = \frac{\binom{n}{n/2} \binom{9}{2}^n (9n/2)!}{M(9n)}
     = \frac{n! \, 36^n \, ((9n/2)!)^2 \, 2^{9n/2}}{(n/2)!^2 \, (9n)!}.$$
4. **Stirling asymptotic (`tendsto_integral_validOrientationCount_div`)**:
   $$\frac{\mathbb{E}[Y(2m)]}{3 \cdot (81 / 8)^m} \xrightarrow[m \to \infty]{} 1.$$

## Main declarations

* `Papers.arxiv_2210_12103.doubleFactorial_mul_factorial_mul_two_pow`:
  `(2 * k - 1)‼ * k! * 2 ^ k = (2 * k)!`.
* `Papers.arxiv_2210_12103.sum_validOrientationCount_even`,
  `Papers.arxiv_2210_12103.sum_validOrientationCount_odd`.
* `Papers.arxiv_2210_12103.integral_validOrientationCount_even`,
  `Papers.arxiv_2210_12103.integral_validOrientationCount_odd`,
  `Papers.arxiv_2210_12103.integral_validOrientationCount_pos`.
* `Papers.arxiv_2210_12103.tendsto_integral_validOrientationCount_div`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equation `(1)`  and display `(2)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics Nat

namespace Papers.arxiv_2210_12103

/-! ### 1. Double-Factorial Identity for $M(2k)$ -/

/-- Exact factorial identity `(2 * k - 1)‼ * k! * 2 ^ k = (2 * k)!` for all `k : ℕ`. -/
theorem doubleFactorial_mul_factorial_mul_two_pow (k : ℕ) :
    (2 * k - 1)‼ * k ! * 2 ^ k = (2 * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
      have h2 : 2 * (k + 1 + 1) = (2 * k + 3) + 1 := by omega
      rw [h1, h2, Nat.doubleFactorial_add_two, Nat.factorial_succ (2 * k + 3),
        Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (k + 1), pow_succ]
      have hodd : (2 * k + 1) + 2 = 2 * k + 3 := by omega
      have heven : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hodd, ← heven]
      have hmul : (2 * k + 3 + 1) * ((2 * k + 3) * (2 * (k + 1))!) =
          (2 * k + 3) * (2 * (k + 1 + 1)) * (2 * (k + 1))! := by ring
      rw [hmul, ← ih]
      have heq_df : (1 + k * 2)‼ = (2 + k * 2 - 1)‼ := by congr 1; omega
      ring_nf at heq_df ⊢
      rw [heq_df]
      ring

/-- Cardinality of `pairingFinset (NineHalfEdge (2 * m))` satisfies
`#(pairingFinset (NineHalfEdge (2 * m))) * (9 * m)! * 2 ^ (9 * m) = (18 * m)!`. -/
theorem card_ninePairingFinset_mul_factorial (m : ℕ) :
    #(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) * (9 * m)! * 2 ^ (9 * m) = (18 * m)! := by
  have hcard : Fintype.card (NineHalfEdge (2 * m)) = 2 * (9 * m) := by
    rw [card_nineHalfEdge]
    ring
  rw [SimpleGraph.card_pairingFinset hcard]
  have h : (2 * (9 * m) - 1)‼ * (9 * m)! * 2 ^ (9 * m) = (2 * (9 * m))! :=
    doubleFactorial_mul_factorial_mul_two_pow (9 * m)
  convert h using 2; ring

/-! ### 2. Exact Counting of Pairs $(\sigma, \mathrm{dir})$ -/

/-- For odd `n`, no pairing in `NinePairing n` admits a valid modulo-`5` orientation. -/
theorem validOrientationCount_eq_zero_of_odd {n : ℕ} (hn : ¬ Even n) (σ : NinePairing n) :
    validOrientationCount n σ = 0 := by
  rw [validOrientationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro dir hdir
  rw [mem_validOrientationSet, isValidPairingOrientation_iff_inDegree_two_or_seven] at hdir
  rcases hdir with ⟨hpair, hdeg⟩
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun v ↦ SimpleGraph.pairingInDegree dir v = 2
  have hsum_true : (∑ x : NineHalfEdge n, if dir x = true then 1 else 0) + 5 * #A = 7 * n := by
    rw [Fintype.sum_sigma]
    have hv : ∀ v : Fin n,
        (∑ j : Fin (nineDeg n v), if dir ⟨v, j⟩ = true then 1 else 0) =
          if v ∈ A then 2 else 7 := by
      intro v
      have hcard : (∑ j : Fin (nineDeg n v), if dir ⟨v, j⟩ = true then 1 else 0) =
          SimpleGraph.pairingInDegree dir v := by
        rw [SimpleGraph.pairingInDegree_def, Finset.card_filter]
      rw [hcard]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdeg v with h2 | h7
      · simp [h2]
      · simp [h7]
    simp_rw [hv]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hun := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ A))
    have hfilt : #(Finset.univ.filter fun v : Fin n ↦ v ∈ A) = #A := by
      congr 1; ext v; simp
    simp only [Finset.card_univ, Fintype.card_fin, hfilt] at hun
    omega
  have hsum_false : ∑ x : NineHalfEdge n, (if dir x = false then 1 else 0) =
      ∑ x : NineHalfEdge n, (if dir x = true then 1 else 0) := by
    refine Fintype.sum_equiv σ _ _ fun x ↦ ?_
    have hx := hpair x
    cases hdx : dir x <;> simp [hx, hdx]
  have htot : (∑ x : NineHalfEdge n, (if dir x = true then 1 else 0)) +
      (∑ x : NineHalfEdge n, (if dir x = false then 1 else 0)) = 9 * n := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x : NineHalfEdge n,
        (if dir x = true then 1 else 0) + (if dir x = false then 1 else 0) = 1 := by
      intro x; cases dir x <;> simp
    simp only [h1, Finset.sum_const, Finset.card_univ, card_nineHalfEdge, smul_eq_mul]
    ring
  have heven : Even n := ⟨#A, by omega⟩
  exact hn heven

/-- Construct a pairing from an equivalence `e : {x // dir x = true} ≃ {x // dir x = false}`. -/
private def pairingOfHalfEdgeEquiv {α : Type*} {dir : α → Bool}
    (e : {x : α // dir x = true} ≃ {x : α // dir x = false}) : Equiv.Perm α where
  toFun x := if hx : dir x = true then (e ⟨x, hx⟩).1 else (e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).1
  invFun x := if hx : dir x = true then (e ⟨x, hx⟩).1 else (e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).1
  left_inv x := by
    dsimp only
    split_ifs with hx h1 h2
    · exact absurd (e ⟨x, hx⟩).2 (by simp [h1])
    · have hsub : (⟨(e ⟨x, hx⟩).1, Bool.not_eq_true _ ▸ h1⟩ : {y // dir y = false}) =
          e ⟨x, hx⟩ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    · have hsub : (⟨(e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).1, h2⟩ : {y // dir y = true}) =
          e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩ := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    · exact absurd (e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).2 (by simp [h2])
  right_inv x := by
    dsimp only
    split_ifs with hx h1 h2
    · exact absurd (e ⟨x, hx⟩).2 (by simp [h1])
    · have hsub : (⟨(e ⟨x, hx⟩).1, Bool.not_eq_true _ ▸ h1⟩ : {y // dir y = false}) =
          e ⟨x, hx⟩ := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    · have hsub : (⟨(e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).1, h2⟩ : {y // dir y = true}) =
          e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩ := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    · exact absurd (e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).2 (by simp [h2])

/-- For any `dir : α → Bool` with `# {x | dir x = true} = k` and `# {x | dir x = false} = k`,
there are `k!` pairings `σ` satisfying `IsPairingOrientation σ dir`. -/
private lemma card_pairingFinset_filter_isPairingOrientation {α : Type*} [Fintype α] [DecidableEq α]
    {dir : α → Bool} {k : ℕ}
    (ht : Fintype.card {x : α // dir x = true} = k)
    (hf : Fintype.card {x : α // dir x = false} = k) :
    #((SimpleGraph.pairingFinset α).filter (fun σ ↦ ∀ x : α, dir (σ x) = !dir x)) = k ! := by
  classical
  let S := (SimpleGraph.pairingFinset α).filter (fun σ ↦ ∀ x : α, dir (σ x) = !dir x)
  have hbij : Fintype.card S =
      Fintype.card ({x : α // dir x = true} ≃ {x : α // dir x = false}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦
          let hor := (Finset.mem_filter.mp hσ).2
          { toFun := fun x ↦ ⟨σ x.1, by simp [hor x.1, x.2]⟩
            invFun := fun y ↦ ⟨σ y.1, by simp [hor y.1, y.2]⟩
            left_inv := fun x ↦ Subtype.ext ((SimpleGraph.mem_pairingFinset.mp
              (Finset.mem_filter.mp hσ).1).apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext ((SimpleGraph.mem_pairingFinset.mp
              (Finset.mem_filter.mp hσ).1).apply_apply y.1) }
        invFun := fun e ↦ ⟨pairingOfHalfEdgeEquiv e, by
          rw [Finset.mem_filter, SimpleGraph.mem_pairingFinset]
          refine ⟨⟨fun x ↦ (pairingOfHalfEdgeEquiv e).left_inv x, fun x ↦ ?_⟩, fun x ↦ ?_⟩
          · dsimp only [pairingOfHalfEdgeEquiv, Equiv.coe_fn_mk]
            split_ifs with hx
            · intro heq
              have h2 := (e ⟨x, hx⟩).2
              rw [heq, hx] at h2
              exact Bool.noConfusion h2
            · intro heq
              have h2 := (e.symm ⟨x, Bool.not_eq_true _ ▸ hx⟩).2
              rw [heq] at h2
              exact hx h2
          · by_cases hx : dir x = true
            · simp [pairingOfHalfEdgeEquiv, hx, (e ⟨x, hx⟩).2]
            · have hfx : dir x = false := Bool.not_eq_true _ ▸ hx
              simp [pairingOfHalfEdgeEquiv, hx, (e.symm ⟨x, hfx⟩).2]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
          dsimp only [pairingOfHalfEdgeEquiv, Equiv.coe_fn_mk]
          split_ifs <;> rfl
        right_inv := fun e ↦ Equiv.ext fun x ↦ Subtype.ext <| by
          simp [pairingOfHalfEdgeEquiv, x.2] }
  rw [← Fintype.card_coe S, hbij]
  have heq : ({x : α // dir x = true} ≃ {x : α // dir x = false}) ≃
      Equiv.Perm (Fin k) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq ht) (Fintype.equivFinOfCardEq hf)
  rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]

/-- Exact number of maps `dir : NineHalfEdge (2 * m) → Bool` such that every vertex has
in-degree `2` or `7` and the total number of `true` half-edges is `9 * m`. -/
private lemma card_validDirSet (m : ℕ) :
    #(Finset.univ.filter fun dir : NineHalfEdge (2 * m) → Bool ↦
      (∀ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v = 2 ∨
        SimpleGraph.pairingInDegree dir v = 7) ∧
      #{x : NineHalfEdge (2 * m) | dir x = true} = 9 * m) =
    (2 * m).choose m * 36 ^ (2 * m) := by
  classical
  let D := Finset.univ.filter fun dir : NineHalfEdge (2 * m) → Bool ↦
    (∀ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v = 2 ∨
      SimpleGraph.pairingInDegree dir v = 7) ∧
    #{x : NineHalfEdge (2 * m) | dir x = true} = 9 * m
  let inVerts (dir : NineHalfEdge (2 * m) → Bool) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun v ↦ SimpleGraph.pairingInDegree dir v = 2
  have hmaps : Set.MapsTo inVerts (D : Set (NineHalfEdge (2 * m) → Bool))
      ((Finset.univ.powersetCard m : Finset (Finset (Fin (2 * m)))) : Set _) := by
    intro dir hdir
    obtain ⟨hdeg, htot⟩ := (Finset.mem_filter.mp hdir).2
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsum : #{x : NineHalfEdge (2 * m) | dir x = true} =
        ∑ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [SimpleGraph.pairingInDegree_def, Finset.card_filter]
    have hsum2 : (∑ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v) + 5 * #(inVerts dir) =
        14 * m := by
      have hv : ∀ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v =
          if v ∈ inVerts dir then 2 else 7 := by
        intro v
        simp only [inVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hdeg v with h2 | h7
        · simp [h2]
        · simp [h7]
      simp_rw [hv]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hun := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := (· ∈ inVerts dir))
      have hfilt : #(Finset.univ.filter fun v : Fin (2 * m) ↦ v ∈ inVerts dir) =
          #(inVerts dir) := by
        congr 1; ext v; simp
      simp only [Finset.card_univ, Fintype.card_fin, hfilt] at hun
      omega
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ Finset.univ.powersetCard m,
      #(D.filter fun dir ↦ inVerts dir = S) = 36 ^ (2 * m) := by
    intro S hS
    have hScard : #S = m := (Finset.mem_powersetCard.mp hS).2
    let fibSet := D.filter fun dir ↦ inVerts dir = S
    let choiceType := ∀ v : Fin (2 * m), Finset.powersetCard (if v ∈ S then 2 else 7)
      (Finset.univ : Finset (Fin (nineDeg (2 * m) v)))
    have hbij : Fintype.card fibSet = Fintype.card choiceType := by
      refine Fintype.card_congr
        { toFun := fun ⟨dir, hdir⟩ v ↦
            ⟨Finset.univ.filter fun j : Fin (nineDeg (2 * m) v) ↦ dir ⟨v, j⟩ = true, by
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              have hS_eq : inVerts dir = S := (Finset.mem_filter.mp hdir).2
              have hdeg := ((Finset.mem_filter.mp (Finset.mem_filter.mp hdir).1).2).1 v
              by_cases hv : v ∈ S
              · simp only [hv, ↓reduceIte, ← SimpleGraph.pairingInDegree_def]
                have hv' : v ∈ inVerts dir := by simp [hS_eq, hv]
                exact (Finset.mem_filter.mp hv').2
              · simp only [hv, ↓reduceIte, ← SimpleGraph.pairingInDegree_def]
                have hne2 : SimpleGraph.pairingInDegree dir v ≠ 2 := by
                  intro h2
                  apply hv
                  have hmem : v ∈ inVerts dir := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                  rwa [hS_eq] at hmem
                exact hdeg.resolve_left hne2⟩
          invFun := fun f ↦
            ⟨fun x ↦ decide (x.2 ∈ (f x.1).1), by
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              have hdeg : ∀ v : Fin (2 * m),
                  SimpleGraph.pairingInDegree (fun x : NineHalfEdge (2 * m) ↦
                    decide (x.2 ∈ (f x.1).1)) v = if v ∈ S then 2 else 7 := by
                intro v
                rw [SimpleGraph.pairingInDegree_def]
                have hfilt : (Finset.univ.filter fun j : Fin (nineDeg (2 * m) v) ↦
                    decide (j ∈ (f v).1) = true) = (f v).1 := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                rw [hfilt]
                exact (Finset.mem_powersetCard.mp (f v).2).2
              refine ⟨⟨fun v ↦ ?_, ?_⟩, ?_⟩
              · rw [hdeg v]; split_ifs <;> simp
              · rw [Finset.card_filter, Fintype.sum_sigma]
                have hv_sum : ∀ v : Fin (2 * m),
                    (∑ j : Fin (nineDeg (2 * m) v), if decide (j ∈ (f v).1) = true then 1 else 0) =
                      if v ∈ S then 2 else 7 := by
                  intro v
                  have h1 : (∑ j : Fin (nineDeg (2 * m) v),
                      if decide (j ∈ (f v).1) = true then 1 else 0) =
                      SimpleGraph.pairingInDegree
                        (fun x : NineHalfEdge (2 * m) ↦ decide (x.2 ∈ (f x.1).1)) v := by
                    rw [SimpleGraph.pairingInDegree_def, Finset.card_filter]
                  rw [h1, hdeg v]
                simp_rw [hv_sum]
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
                have hun := Finset.card_filter_add_card_filter_not
                  (s := Finset.univ) (p := (· ∈ S))
                have hS_filt : #(Finset.univ.filter fun v : Fin (2 * m) ↦ v ∈ S) = m := by
                  have : (Finset.univ.filter fun v : Fin (2 * m) ↦ v ∈ S) = S := by ext v; simp
                  rw [this, hScard]
                simp only [Finset.card_univ, Fintype.card_fin, hS_filt] at hun
                omega
              · ext v
                simp only [inVerts, Finset.mem_filter, Finset.mem_univ, true_and, hdeg v]
                split_ifs with hv <;> simp [hv]⟩
          left_inv := fun ⟨dir, _⟩ ↦ Subtype.ext <| funext fun ⟨v, j⟩ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases dir ⟨v, j⟩ <;> rfl
          right_inv := fun f ↦ funext fun v ↦ Subtype.ext <| by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] }
    rw [← Fintype.card_coe fibSet, hbij, Fintype.card_pi]
    have hterm : ∀ v : Fin (2 * m),
        Fintype.card (Finset.powersetCard (if v ∈ S then 2 else 7)
          (Finset.univ : Finset (Fin (nineDeg (2 * m) v)))) = 36 := by
      intro v
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      change Nat.choose 9 (if v ∈ S then 2 else 7) = 36
      split_ifs <;> decide
    simp_rw [hterm]
    simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact total number of valid modulo-`5` pairing orientations summed over all pairings in
$\mathcal{P}_{2m, 9}$. -/
theorem sum_validOrientationCount_even (m : ℕ) :
    ∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
      validOrientationCount (2 * m) σ =
    (2 * m).choose m * 36 ^ (2 * m) * (9 * m)! := by
  classical
  let P := SimpleGraph.pairingFinset (NineHalfEdge (2 * m))
  let D := Finset.univ.filter fun dir : NineHalfEdge (2 * m) → Bool ↦
    (∀ v : Fin (2 * m), SimpleGraph.pairingInDegree dir v = 2 ∨
      SimpleGraph.pairingInDegree dir v = 7) ∧
    #{x : NineHalfEdge (2 * m) | dir x = true} = 9 * m
  have hswap :
      ∑ σ ∈ P, validOrientationCount (2 * m) σ =
      ∑ dir ∈ D, #(P.filter fun σ ↦ ∀ x : NineHalfEdge (2 * m), dir (σ x) = !dir x) := by
    have h1 : ∀ σ ∈ P, validOrientationCount (2 * m) σ =
        #(D.filter fun dir ↦ ∀ x : NineHalfEdge (2 * m), dir (σ x) = !dir x) := by
      intro σ hσ
      rw [validOrientationCount_def]
      congr 1
      ext dir
      simp only [D, mem_validOrientationSet, isValidPairingOrientation_iff_inDegree_two_or_seven,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpair, hdeg⟩
        refine ⟨⟨hdeg, ?_⟩, hpair⟩
        have hsum_false : #{x : NineHalfEdge (2 * m) | dir x = false} =
            #{x : NineHalfEdge (2 * m) | dir x = true} := by
          refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simp [hpair x, hx]
          · intro x₁ _ x₂ _ heq
            exact σ.injective heq
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              (SimpleGraph.mem_pairingFinset.mp hσ).apply_apply y⟩
            simp [hpair y, hy]
        have htot : #{x : NineHalfEdge (2 * m) | dir x = true} +
            #{x : NineHalfEdge (2 * m) | dir x = false} = 18 * m := by
          have hun := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (NineHalfEdge (2 * m)))) (p := fun x ↦ dir x = true)
          have hcard : #(Finset.univ : Finset (NineHalfEdge (2 * m))) = 18 * m := by
            rw [Finset.card_univ, card_nineHalfEdge]
            ring
          have hneg : (Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ ¬ dir x = true) =
              Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ dir x = false := by
            ext x; cases dir x <;> simp
          rw [hneg, hcard] at hun
          exact hun
        omega
      · rintro ⟨⟨hdeg, _⟩, hpair⟩
        exact ⟨hpair, hdeg⟩
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ dir ∈ D,
      #(P.filter fun σ ↦ ∀ x : NineHalfEdge (2 * m), dir (σ x) = !dir x) = (9 * m)! := by
    intro dir hdir
    have ht : Fintype.card {x : NineHalfEdge (2 * m) // dir x = true} = 9 * m := by
      rw [Fintype.card_subtype]
      exact ((Finset.mem_filter.mp hdir).2).2
    have hf : Fintype.card {x : NineHalfEdge (2 * m) // dir x = false} = 9 * m := by
      rw [Fintype.card_subtype]
      have hun := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (NineHalfEdge (2 * m)))) (p := fun x ↦ dir x = true)
      have hcard : #(Finset.univ : Finset (NineHalfEdge (2 * m))) = 18 * m := by
        rw [Finset.card_univ, card_nineHalfEdge]
        ring
      have hneg : (Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ ¬ dir x = true) =
          Finset.univ.filter fun x : NineHalfEdge (2 * m) ↦ dir x = false := by
        ext x; cases dir x <;> simp
      rw [hneg, hcard] at hun
      have htrue := ((Finset.mem_filter.mp hdir).2).2
      omega
    exact card_pairingFinset_filter_isPairingOrientation ht hf
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_validDirSet]

/-! ### 3. Exact First Moment $\mathbb{E}[Y]$ and Stirling Asymptotic -/

/-- Exact expectation of `validOrientationCount (2 * m)` under `nineConfigMeasure (2 * m)`
(Equation `(1)` of the paper). -/
theorem integral_validOrientationCount_even (m : ℕ) :
    ∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m)) =
      ((2 * m)! : ℝ) * (36 : ℝ) ^ (2 * m) * ((9 * m)! : ℝ) ^ 2 * (2 : ℝ) ^ (9 * m) /
        (((m ! : ℝ) ^ 2) * ((18 * m)! : ℝ)) := by
  classical
  have hprob : IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
    isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
  rw [integral_fintype]
  swap
  · exact Integrable.of_finite
  have hsmul : ∀ σ : NinePairing (2 * m),
      (nineConfigMeasure (2 * m)).real {σ} • (validOrientationCount (2 * m) σ : ℝ) =
        if SimpleGraph.IsPairing σ then
          (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ)⁻¹ *
            (validOrientationCount (2 * m) σ : ℝ)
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
  rw [hfilt, ← Finset.mul_sum, ← Nat.cast_sum, sum_validOrientationCount_even]
  have hM_nat := card_ninePairingFinset_mul_factorial m
  have hM_pos : (0 : ℝ) < #(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) := by
    rw [Nat.cast_pos, Finset.card_pos]
    refine SimpleGraph.pairingFinset_nonempty_iff.mpr ?_
    rw [card_nineHalfEdge]
    exact ⟨9 * m, by ring⟩
  have hm_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h9m_pos : (0 : ℝ) < ((9 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (9 * m))
  have h18m_pos : (0 : ℝ) < ((18 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (18 * m))
  have hchoose : ((2 * m).choose m : ℝ) * (m ! : ℝ) ^ 2 = ((2 * m)! : ℝ) := by
    have hc : (2 * m).choose m * m ! * m ! = (2 * m)! := by
      simpa [show 2 * m - m = m by omega] using Nat.choose_mul_factorial_mul_factorial
        (show m ≤ 2 * m by omega)
    have hcR : ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
      exact_mod_cast hc
    linarith [show ((2 * m).choose m : ℝ) * (m ! : ℝ) ^ 2 =
      ((2 * m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) by ring]
  have hM_real : (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ) *
      ((9 * m)! : ℝ) * (2 : ℝ) ^ (9 * m) = ((18 * m)! : ℝ) := by
    exact_mod_cast hM_nat
  push_cast
  field_simp [hM_pos.ne', hm_pos.ne', h9m_pos.ne', h18m_pos.ne']
  rw [← hM_real, ← hchoose]
  ring

/-- For odd `n`, `∫ σ, validOrientationCount n σ ∂nineConfigMeasure n = 0`. -/
theorem integral_validOrientationCount_odd {n : ℕ} (hn : ¬ Even n) :
    ∫ σ, (validOrientationCount n σ : ℝ) ∂(nineConfigMeasure n) = 0 := by
  simp_rw [validOrientationCount_eq_zero_of_odd hn]
  simp

/-- For every `m : ℕ`, `0 < ∫ σ, validOrientationCount (2 * m) σ ∂nineConfigMeasure (2 * m)`. -/
theorem integral_validOrientationCount_pos (m : ℕ) :
    0 < ∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m)) := by
  rw [integral_validOrientationCount_even]
  positivity

private lemma stirling_firstMoment_ratio_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ((Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
        (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) * (36 : ℝ) ^ (2 * m) *
      ((Real.sqrt (2 * Real.pi * ((9 * m : ℕ) : ℝ)) *
        (((9 * m : ℕ) : ℝ) / Real.exp 1) ^ (9 * m)) ^ 2 * (2 : ℝ) ^ (9 * m))) /
    ((Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 *
      (Real.sqrt (2 * Real.pi * ((18 * m : ℕ) : ℝ)) *
        (((18 * m : ℕ) : ℝ) / Real.exp 1) ^ (18 * m))) /
    (3 * (81 / 8 : ℝ) ^ m) = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hsq2m : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * m) := by
    push_cast
    rw [show 2 * Real.pi * (2 * (m : ℝ)) = 2 * (2 * Real.pi * m) by ring,
      Real.sqrt_mul (by norm_num)]
  have hsq9m : (Real.sqrt (2 * Real.pi * ((9 * m : ℕ) : ℝ))) ^ 2 = 9 * (2 * Real.pi * m) := by
    push_cast
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq18m : Real.sqrt (2 * Real.pi * ((18 * m : ℕ) : ℝ)) =
      3 * Real.sqrt 2 * Real.sqrt (2 * Real.pi * m) := by
    push_cast
    rw [show 2 * Real.pi * (18 * (m : ℝ)) = 9 * (2 * (2 * Real.pi * m)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), hsq9]
    ring
  have hsqm : (Real.sqrt (2 * Real.pi * (m : ℝ))) ^ 2 = 2 * Real.pi * m :=
    Real.sq_sqrt (by positivity)
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (2 : ℝ) ^ (2 * m) * (m : ℝ) ^ (2 * m) / (Real.exp 1) ^ (2 * m) := by
    push_cast; rw [div_pow, mul_pow]
  have hpowm : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 =
      (m : ℝ) ^ (2 * m) / (Real.exp 1) ^ (2 * m) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm m 2]
  have hpow9m : ((((9 * m : ℕ) : ℝ) / Real.exp 1) ^ (9 * m)) ^ 2 =
      (9 : ℝ) ^ (18 * m) * (m : ℝ) ^ (18 * m) / (Real.exp 1) ^ (18 * m) := by
    push_cast
    rw [div_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  have hpow18m : (((18 * m : ℕ) : ℝ) / Real.exp 1) ^ (18 * m) =
      (9 : ℝ) ^ (18 * m) * (2 : ℝ) ^ (18 * m) * (m : ℝ) ^ (18 * m) / (Real.exp 1) ^ (18 * m) := by
    push_cast
    rw [show (18 : ℝ) * m = 9 * 2 * m by ring, div_pow, mul_pow, mul_pow]
  have hnum_pow : (2 : ℝ) ^ (2 * m) * (36 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (9 * m) =
      (2 : ℝ) ^ (18 * m) * (81 / 8 : ℝ) ^ m := by
    calc (2 : ℝ) ^ (2 * m) * (36 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (9 * m)
        = ((2 : ℝ) ^ 2) ^ m * ((36 : ℝ) ^ 2) ^ m * ((2 : ℝ) ^ 9) ^ m := by
          simp only [← pow_mul, Nat.mul_comm]
      _ = ((2 : ℝ) ^ 2 * (36 : ℝ) ^ 2 * (2 : ℝ) ^ 9) ^ m := by
          rw [← mul_pow, ← mul_pow]
      _ = ((2 : ℝ) ^ 18 * (81 / 8 : ℝ)) ^ m := by norm_num
      _ = (2 : ℝ) ^ (18 * m) * (81 / 8 : ℝ) ^ m := by
          rw [mul_pow, ← pow_mul]
  rw [mul_pow, mul_pow, hsq2m, hsq9m, hsq18m, hsqm, hpow2m, hpowm, hpow9m, hpow18m]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt (2 * Real.pi * m) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  field_simp [hsqrt2_ne, hsqrt_ne, hm_ne, hpi_ne, hexp_ne]
  calc (2 : ℝ) ^ (2 * m) * (36 : ℝ) ^ (2 * m) * 9 * (2 : ℝ) ^ (9 * m)
      = ((2 : ℝ) ^ (2 * m) * (36 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (9 * m)) * 9 := by ring
    _ = ((2 : ℝ) ^ (18 * m) * (81 / 8 : ℝ) ^ m) * 9 := by rw [hnum_pow]
    _ = 3 ^ 2 * (2 : ℝ) ^ (18 * m) * (81 / 8 : ℝ) ^ m := by ring

/-- **Stirling asymptotic for $\mathbb{E}[Y]$**:
$$\frac{\mathbb{E}[Y(2m)]}{3 \cdot (81 / 8)^m} \xrightarrow[m \to \infty]{} 1.$$ -/
theorem tendsto_integral_validOrientationCount_div :
    Tendsto
      (fun m : ℕ ↦
        (∫ σ, (validOrientationCount (2 * m) σ : ℝ) ∂(nineConfigMeasure (2 * m))) /
          (3 * (81 / 8 : ℝ) ^ m))
      atTop (𝓝 1) := by
  have hst := Stirling.factorial_isEquivalent_stirling
  have hst_nat : (fun k : ℕ ↦ (k ! : ℝ)) ~[atTop]
      (fun k : ℕ ↦ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      hst.comp_tendsto tendsto_natCast_atTop_atTop
  have hmul_atTop : ∀ c : ℕ, 1 ≤ c → Tendsto (fun m : ℕ ↦ c * m) atTop atTop :=
    fun c hc ↦ tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by nlinarith⟩
  have h2m := hst_nat.comp_tendsto (hmul_atTop 2 (by norm_num))
  have h9m := hst_nat.comp_tendsto (hmul_atTop 9 (by norm_num))
  have h18m := hst_nat.comp_tendsto (hmul_atTop 18 (by norm_num))
  have hm2 : (fun m : ℕ ↦ ((m ! : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦ (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2) :=
    hst_nat.pow 2
  have h9m2 : (fun m : ℕ ↦ (((9 * m)! : ℝ) ^ 2)) ~[atTop]
      (fun m : ℕ ↦
        (Real.sqrt (2 * Real.pi * ((9 * m : ℕ) : ℝ)) *
          (((9 * m : ℕ) : ℝ) / Real.exp 1) ^ (9 * m)) ^ 2) :=
    h9m.pow 2
  have hnum := (h2m.mul (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ (36 : ℝ) ^ (2 * m)))).mul
    (h9m2.mul (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ (2 : ℝ) ^ (9 * m))))
  have hden := hm2.mul h18m
  have hquot := hnum.div hden
  have hquot_div := hquot.div
    (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ 3 * (81 / 8 : ℝ) ^ m))
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hquot_div
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    rw [integral_validOrientationCount_even, stirling_firstMoment_ratio_eq_one hm]
    ring
  · filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
    have h9m_pos : (0 : ℝ) < (9 * m : ℕ) := Nat.cast_pos.mpr (by omega)
    have h18m_pos : (0 : ℝ) < (18 * m : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity

end Papers.arxiv_2210_12103
