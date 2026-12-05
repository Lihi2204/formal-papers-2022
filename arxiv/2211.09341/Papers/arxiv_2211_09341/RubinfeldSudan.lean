module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_09341.LineToGlobal

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rubinfeld–Sudan Robust Characterization of Low-Degree Polynomials

Unconditional Lean 4 proof (under standard Lean axioms) of the Rubinfeld–Sudan robust low-degree
characterization (`thm:RSu`, `main4.tex:471-477`):

1. **Lagrange self-correction engine** over any finite field $F$ (`selfCorrect`,
   `selfCorrect_disagree_prob_le`, `selfCorrect_dist_le`, `selfCorrect_lagrange_eq`): given any
   injective $(d + 1)$-tuple $\alpha : \mathrm{Fin}(d + 1) \to F^\times$ whose Lagrange
   interpolation test passes with probability $\ge 1 - \delta$ ($\delta \le \frac{1}{2(d+2)^2}$),
   the plurality self-corrector $g$ agrees with $f$ on at least a
   $1 - \frac{\delta}{1 - 2(d+1)\delta} \ge 1 - 2\delta$ fraction of $\mathbb{F}_q^m$, and
   satisfies the exact Lagrange interpolation identity for every tuple $\beta$ passing with
   probability $\ge 1 - \delta$.
2. **General finite-field Rubinfeld–Sudan theorem** (`rubinfeld_sudan_general`): applies to
   arbitrary finite fields $\mathbb{F}_q$ with $d < q - q / p$ whenever every $(d + 1)$-tuple
   $\beta$ of distinct nonzero field elements passes the test with probability $\ge 1 - \delta$.
3. **Prime-field Rubinfeld–Sudan theorem** (`rubinfeld_sudan_prime`): literal integer-step
   statement (`N_{y, h} = {y + i(h - y) | 0 ≤ i ≤ d + 1}`) over prime fields $\mathbb{F}_p$
   ($d + 1 < p$).
4. **Frobenius counterexample** (`rubinfeld_sudan_nonprime_counterexample`): over
   `GaloisField 3 2` ($q = 9, p = 3, d = 1$), $f(x) = x^3$ passes the integer-step test with
   probability $1$ ($\delta = 0$) yet has degree $3 > 1$, showing why prime field or general
   field-element steps are necessary.

## Main definitions

- `Papers.arxiv_2211_09341.lagrangeCoeffZero`: Lagrange interpolation weights at $0$.
- `Papers.arxiv_2211_09341.interpEval`: interpolated value $\sum_i c_i(\alpha) f(x + \alpha_i v)$.
- `Papers.arxiv_2211_09341.pluralityVal`: plurality vote of a function on a finite type.
- `Papers.arxiv_2211_09341.selfCorrect`: Rubinfeld–Sudan plurality self-corrected function.
- `Papers.arxiv_2211_09341.interpFailProb`: failure probability of the Lagrange test.

## Main results

- `Papers.arxiv_2211_09341.rubinfeld_sudan_general`
- `Papers.arxiv_2211_09341.rubinfeld_sudan_prime`
- `Papers.arxiv_2211_09341.rubinfeld_sudan_nonprime_counterexample`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset MvPolynomial Polynomial

/-! ### 1. Lagrange Interpolation at Zero -/

section LagrangeZero

variable {F : Type*} [Field F]

/-- Lagrange interpolation weight at `0` associated with node `α i` among nodes `α : Fin (d+1) → F`:
`c_i = ∏_{j ≠ i} (-α j) / (α i - α j)`. -/
noncomputable def lagrangeCoeffZero {d : ℕ} (α : Fin (d + 1) → F) (i : Fin (d + 1)) : F :=
  ∏ j ∈ Finset.univ.erase i, (-α j) / (α i - α j)

/-- For any injective `(d + 1)`-tuple `α : Fin (d + 1) → F` and any polynomial `p : F[X]` with
`p.natDegree ≤ d`, `p.eval 0 = ∑ i, lagrangeCoeffZero α i * p.eval (α i)`. -/
theorem eval_zero_eq_sum_lagrangeCoeffZero {d : ℕ} {α : Fin (d + 1) → F}
    (hα : Function.Injective α) {p : Polynomial F} (hp : p.natDegree ≤ d) :
    p.eval 0 = ∑ i : Fin (d + 1), lagrangeCoeffZero α i * p.eval (α i) := by
  classical
  let L : Fin (d + 1) → Polynomial F := fun i ↦
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))
  have hL_deg : ∀ i, (L i).natDegree ≤ d := fun i ↦ by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.univ.erase i,
          (Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      _ = d := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
  have hL_eval_self : ∀ i, (L i).eval (α i) = 1 := fun i ↦ by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : α i - α j ≠ 0 := sub_ne_zero.mpr fun h ↦
      (Finset.ne_of_mem_erase hj) (hα h).symm
    exact inv_mul_cancel₀ hne
  have hL_eval_ne : ∀ i k, k ≠ i → (L i).eval (α k) = 0 := fun i k hki ↦ by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
    simp
  have hL_eval_zero : ∀ i, (L i).eval 0 = lagrangeCoeffZero α i := fun i ↦ by
    simp only [L, lagrangeCoeffZero, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  let q : Polynomial F := ∑ i : Fin (d + 1), Polynomial.C (p.eval (α i)) * L i
  have hq_deg : q.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg i)
  have hq_eval : ∀ k : Fin (d + 1), q.eval (α k) = p.eval (α k) := fun k ↦ by
    dsimp only [q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single k]
    · rw [hL_eval_self, mul_one]
    · intro i _ hik; rw [hL_eval_ne i k hik.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hpq : p = q := by
    by_contra hne
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg : (p - q).natDegree ≤ d := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq_deg)
    have hroots : Finset.univ.image α ⊆ (p - q).roots.toFinset := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub,
        hq_eval, sub_self]
    have hcard_img : (Finset.univ.image α).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
    have hcard_le : (Finset.univ.image α).card ≤ (p - q).roots.card :=
      (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le _)
    have hroots_le : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
    omega
  rw [hpq]
  dsimp only [q]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hL_eval_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hq_eval i, mul_comm]

/-- Conversely, if `u : F → F` satisfies `u 0 = ∑ i, lagrangeCoeffZero α i * u (α i)`, then there
exists `p : F[X]` with `p.natDegree ≤ d` agreeing with `u` at `0` and all `α i`
(provided `α` is injective). -/
theorem exists_poly_agree_of_lagrangeCoeffZero {d : ℕ} {α : Fin (d + 1) → F}
    (hα : Function.Injective α) {u : F → F}
    (hu : u 0 = ∑ i : Fin (d + 1), lagrangeCoeffZero α i * u (α i)) :
    ∃ p : Polynomial F, p.natDegree ≤ d ∧ p.eval 0 = u 0 ∧ ∀ i, p.eval (α i) = u (α i) := by
  classical
  let L : Fin (d + 1) → Polynomial F := fun i ↦
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))
  let p : Polynomial F := ∑ i : Fin (d + 1), Polynomial.C (u (α i)) * L i
  have hp_deg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc
      ∑ j ∈ Finset.univ.erase i,
          (Polynomial.C ((α i - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ ↦
            (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_sub_le _ _).trans
                (max_le Polynomial.natDegree_X_le (by simp)))
      _ = d := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
  have hp_eval : ∀ k : Fin (d + 1), p.eval (α k) = u (α k) := fun k ↦ by
    dsimp only [p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, L,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have h1 : (∏ j ∈ Finset.univ.erase k, (α k - α j)⁻¹ * (α k - α j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦
          inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj) (hα h).symm)
      rw [h1, mul_one]
    · intro i _ hik
      have h0 : (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹ * (α k - α j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (by simp)
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hp0 : p.eval 0 = u 0 := by
    rw [eval_zero_eq_sum_lagrangeCoeffZero hα hp_deg, hu]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hp_eval]
  exact ⟨p, hp_deg, hp0, hp_eval⟩

end LagrangeZero

/-! ### 2. Plurality Voting and Collision Bound -/

section Plurality

/-- Plurality (most frequent) value of a function `φ : ι → α` on a nonempty finite codomain `α`. -/
noncomputable def pluralityVal {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (φ : ι → α) : α := by
  classical
  exact (Finset.exists_max_image Finset.univ (fun a : α ↦ #(Finset.univ.filter fun i ↦ φ i = a))
    Finset.univ_nonempty).choose

/-- `pluralityVal φ` achieves at least the frequency of every other element `a : α`. -/
theorem card_le_card_pluralityVal {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α] (φ : ι → α) (a : α) :
    #(Finset.univ.filter fun i ↦ φ i = a) ≤
      #(Finset.univ.filter fun i ↦ φ i = pluralityVal φ) := by
  unfold pluralityVal
  generalize_proofs h
  convert h.choose_spec.2 a (Finset.mem_univ a) using 1 <;>
    exact congrArg Finset.card (by ext i; simp only [Finset.mem_filter])

/-- **Collision-to-plurality inequality**:
`#{(i, j) | φ i = φ j} ≤ #ι * #{i | φ i = pluralityVal φ}`. -/
theorem card_collision_le_mul_card_pluralityVal {ι α : Type*} [Fintype ι] [Fintype α]
    [Nonempty α] [DecidableEq α] (φ : ι → α) :
    #(Finset.univ.filter fun p : ι × ι ↦ φ p.1 = φ p.2) ≤
      Fintype.card ι * #(Finset.univ.filter fun i ↦ φ i = pluralityVal φ) := by
  classical
  have hpart : #(Finset.univ.filter fun p : ι × ι ↦ φ p.1 = φ p.2) =
      ∑ a : α, (#(Finset.univ.filter fun i ↦ φ i = a)) ^ 2 := by
    have hsum : ∀ a : α, (#(Finset.univ.filter fun i ↦ φ i = a)) ^ 2 =
        #(Finset.univ.filter fun p : ι × ι ↦ φ p.1 = a ∧ φ p.2 = a) := fun a ↦ by
      rw [sq, ← Finset.card_product]
      congr 1; ext ⟨i, j⟩; simp
    simp_rw [hsum]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨φ i, rfl, h.symm⟩, fun ⟨a, h1, h2⟩ ↦ h1.trans h2.symm⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hab (hp1.1.symm.trans hp2.1)
  rw [hpart]
  have hsum_card : ∑ a : α, #(Finset.univ.filter fun i ↦ φ i = a) = Fintype.card ι := by
    rw [← Finset.card_biUnion]
    · rw [show (Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun i ↦ φ i = a) =
        Finset.univ from by ext i; simp, Finset.card_univ]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hab (hi1.symm.trans hi2)
  calc
    ∑ a : α, (#(Finset.univ.filter fun i ↦ φ i = a)) ^ 2
        ≤ ∑ a : α, #(Finset.univ.filter fun i ↦ φ i = a) *
            #(Finset.univ.filter fun i ↦ φ i = pluralityVal φ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ (card_le_card_pluralityVal φ a)
    _ = (∑ a : α, #(Finset.univ.filter fun i ↦ φ i = a)) *
          #(Finset.univ.filter fun i ↦ φ i = pluralityVal φ) := (Finset.sum_mul _ _ _).symm
    _ = Fintype.card ι * #(Finset.univ.filter fun i ↦ φ i = pluralityVal φ) := by rw [hsum_card]

end Plurality

/-! ### 3. Rubinfeld–Sudan Self-Correction Engine -/

section SelfCorrection

variable {F : Type*} [Field F] [Fintype F] {m d : ℕ}

/-- The interpolated value $\Phi_\alpha(x, v) = \sum_{i} c_i(\alpha) f(x + \alpha_i v)$ at point
`x` along direction `v`. -/
noncomputable def interpEval (f : (Fin m → F) → F) (α : Fin (d + 1) → F)
    (x v : Fin m → F) : F :=
  ∑ i : Fin (d + 1), lagrangeCoeffZero α i * f (x + α i • v)

omit [Fintype F] in
/-- Formula for `interpEval`. -/
theorem interpEval_eq (f : (Fin m → F) → F) (α : Fin (d + 1) → F) (x v : Fin m → F) :
    interpEval f α x v = ∑ i : Fin (d + 1), lagrangeCoeffZero α i * f (x + α i • v) := by
  rfl

/-- The Rubinfeld–Sudan plurality self-corrected function $g(x) = \mathrm{plurality}_v
\Phi_\alpha(x, v)$. -/
noncomputable def selfCorrect (f : (Fin m → F) → F) (α : Fin (d + 1) → F) (x : Fin m → F) : F :=
  pluralityVal (fun v : Fin m → F ↦ interpEval f α x v)

/-- Failure probability of the Lagrange interpolation test with step tuple `α`:
`Pr_{y, v}[f y ≠ interpEval f α y v]`. -/
noncomputable def interpFailProb (f : (Fin m → F) → F) (α : Fin (d + 1) → F) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      f p.1 ≠ interpEval f α p.1 p.2) : ℝ) /
    ((Fintype.card (Fin m → F) : ℝ) ^ 2)

/-- Formula for `interpFailProb`. -/
theorem interpFailProb_eq [DecidableEq F] (f : (Fin m → F) → F) (α : Fin (d + 1) → F) :
    interpFailProb f α =
      (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          f p.1 ≠ interpEval f α p.1 p.2) : ℝ) /
        ((Fintype.card (Fin m → F) : ℝ) ^ 2) := by
  classical
  unfold interpFailProb
  convert rfl

/-- For any fixed `x`, the affine bijection `(v₁, v₂) ↦ (x + c • v₁, v₂)` preserves the number of
test failures when `c ≠ 0`. -/
private lemma card_shift_fail_eq [DecidableEq F] (f : (Fin m → F) → F) (α : Fin (d + 1) → F)
    (x : Fin m → F) {c : F} (hc : c ≠ 0) :
    #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
        f (x + c • p.1) ≠ interpEval f α (x + c • p.1) p.2) =
      #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
        f p.1 ≠ interpEval f α p.1 p.2) := by
  let e : (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
    { toFun := fun p ↦ (x + c • p.1, p.2)
      invFun := fun p ↦ (c⁻¹ • (p.1 - x), p.2)
      left_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext (by simp [smul_smul, inv_mul_cancel₀ hc]) rfl
      right_inv := fun ⟨y, v₂⟩ ↦ Prod.ext (by simp [smul_smul, mul_inv_cancel₀ hc]) rfl }
  refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hp ⊢
    exact hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hq ⊢
    simpa [smul_smul, mul_inv_cancel₀ hc] using hq

/-- **Step 2 (Self-correction consistency)**: for every `x : Fin m → F`,
`Pr_v[selfCorrect f α x ≠ interpEval f α x v] ≤ 2 * (d + 1) * interpFailProb f α`. -/
theorem selfCorrect_disagree_prob_le [DecidableEq F] (f : (Fin m → F) → F) {α : Fin (d + 1) → F}
    (hα0 : ∀ i, α i ≠ 0) (x : Fin m → F) :
    (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x ≠ interpEval f α x v) : ℝ) / (Fintype.card (Fin m → F) : ℝ) ≤
      2 * (d + 1 : ℝ) * interpFailProb f α := by
  set M := Fintype.card (Fin m → F)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos
  let R : Fin (d + 1) → Finset ((Fin m → F) × (Fin m → F)) := fun i ↦
    Finset.univ.filter fun p ↦
      f (x + α i • p.1) ≠ interpEval f α (x + α i • p.1) p.2
  let C : Fin (d + 1) → Finset ((Fin m → F) × (Fin m → F)) := fun j ↦
    Finset.univ.filter fun p ↦
      f (x + α j • p.2) ≠ interpEval f α (x + α j • p.2) p.1
  have hsub : (Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      interpEval f α x p.1 ≠ interpEval f α x p.2) ⊆
      (Finset.univ.biUnion R) ∪ (Finset.univ.biUnion C) := by
    intro ⟨v₁, v₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists,
      R, C, Finset.mem_filter, not_not] at hnot
    obtain ⟨hR, hC⟩ := hnot
    apply hp
    calc
      interpEval f α x v₁
          = ∑ i : Fin (d + 1), lagrangeCoeffZero α i * f (x + α i • v₁) := rfl
      _ = ∑ i : Fin (d + 1), lagrangeCoeffZero α i *
            ∑ j : Fin (d + 1), lagrangeCoeffZero α j * f ((x + α i • v₁) + α j • v₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hR i]; rfl
      _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            lagrangeCoeffZero α i * (lagrangeCoeffZero α j * f ((x + α i • v₁) + α j • v₂)) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1),
            lagrangeCoeffZero α j * (lagrangeCoeffZero α i * f ((x + α j • v₂) + α i • v₁)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (x + α i • v₁) + α j • v₂ = (x + α j • v₂) + α i • v₁ by abel]
          ring
      _ = ∑ j : Fin (d + 1), lagrangeCoeffZero α j *
            interpEval f α (x + α j • v₂) v₁ := by
          simp_rw [← Finset.mul_sum]; rfl
      _ = ∑ j : Fin (d + 1), lagrangeCoeffZero α j * f (x + α j • v₂) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← hC j]
      _ = interpEval f α x v₂ := rfl
  set failCnt := #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
    f p.1 ≠ interpEval f α p.1 p.2)
  have hR_card : ∀ i, (R i).card = failCnt := fun i ↦ card_shift_fail_eq f α x (hα0 i)
  have hC_card : ∀ j, (C j).card = failCnt := fun j ↦ by
    have hswap : (C j).card = (R j).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq ↦ ⟨(q.2, q.1), ?_, rfl⟩)
      · simpa [R, C] using hp
      · simpa [R, C] using hq
    rw [hswap, hR_card j]
  have hcoll_fail : #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      interpEval f α x p.1 ≠ interpEval f α x p.2) ≤ 2 * (d + 1) * failCnt := by
    calc
      #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          interpEval f α x p.1 ≠ interpEval f α x p.2)
          ≤ ((Finset.univ.biUnion R) ∪ (Finset.univ.biUnion C)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.biUnion R).card + (Finset.univ.biUnion C).card := Finset.card_union_le _ _
      _ ≤ (∑ i : Fin (d + 1), (R i).card) + ∑ j : Fin (d + 1), (C j).card :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = (d + 1) * failCnt + (d + 1) * failCnt := by
          simp_rw [hR_card, hC_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = 2 * (d + 1) * failCnt := by ring
  have hplur : #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      interpEval f α x p.1 = interpEval f α x p.2) ≤
      M * #(Finset.univ.filter fun v : Fin m → F ↦ interpEval f α x v = selfCorrect f α x) :=
    card_collision_le_mul_card_pluralityVal (fun v : Fin m → F ↦ interpEval f α x v)
  have htot_pair : #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      interpEval f α x p.1 = interpEval f α x p.2) +
      #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
        interpEval f α x p.1 ≠ interpEval f α x p.2) = M * M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod]
  have htot_single : #(Finset.univ.filter fun v : Fin m → F ↦
      interpEval f α x v = selfCorrect f α x) +
      #(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x ≠ interpEval f α x v) = M := by
    have heq : (Finset.univ.filter fun v : Fin m → F ↦ selfCorrect f α x ≠ interpEval f α x v) =
        Finset.univ.filter fun v : Fin m → F ↦ ¬ (interpEval f α x v = selfCorrect f α x) := by
      ext v; simp [ne_comm]
    rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hnat : M * #(Finset.univ.filter fun v : Fin m → F ↦
      selfCorrect f α x ≠ interpEval f α x v) ≤ 2 * (d + 1) * failCnt := by
    have hmul : M * #(Finset.univ.filter fun v : Fin m → F ↦
        interpEval f α x v = selfCorrect f α x) +
        M * #(Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α x ≠ interpEval f α x v) = M * M := by
      rw [← mul_add, htot_single]
    omega
  have hreal : (M : ℝ) * (#(Finset.univ.filter fun v : Fin m → F ↦
      selfCorrect f α x ≠ interpEval f α x v) : ℝ) ≤
      2 * (d + 1 : ℝ) * (failCnt : ℝ) := by
    exact_mod_cast hnat
  have hfail_eq : interpFailProb f α = (failCnt : ℝ) / ((M : ℝ) ^ 2) := by
    unfold interpFailProb
    exact congrArg (fun k : ℕ ↦ (k : ℝ) / ((M : ℝ) ^ 2))
      (congrArg Finset.card (by ext p; simp))
  rw [hfail_eq, div_le_iff₀ hMpos]
  calc
    (#(Finset.univ.filter fun v : Fin m → F ↦ selfCorrect f α x ≠ interpEval f α x v) : ℝ)
        ≤ (2 * (d + 1 : ℝ) * (failCnt : ℝ)) / (M : ℝ) := by
          rw [le_div_iff₀ hMpos]; linarith
    _ = 2 * (d + 1 : ℝ) * ((failCnt : ℝ) / (M : ℝ) ^ 2) * (M : ℝ) := by
          field_simp

/-- **Step 3 (Sharp closeness bound)**: if `interpFailProb f α ≤ δ` and `2 * (d + 1) * δ < 1`,
then `Pr_x[f x ≠ selfCorrect f α x] ≤ δ / (1 - 2 * (d + 1) * δ)`. -/
theorem selfCorrect_dist_le [DecidableEq F] (f : (Fin m → F) → F) {α : Fin (d + 1) → F}
    (hα0 : ∀ i, α i ≠ 0) {δ : ℝ} (hδ : interpFailProb f α ≤ δ)
    (hsmall : 2 * (d + 1 : ℝ) * δ < 1) :
    (#(Finset.univ.filter fun x : Fin m → F ↦ f x ≠ selfCorrect f α x) : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) ≤
      δ / (1 - 2 * (d + 1 : ℝ) * δ) := by
  set M := Fintype.card (Fin m → F)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos
  let B := Finset.univ.filter fun x : Fin m → F ↦ f x ≠ selfCorrect f α x
  have hpoint : ∀ x ∈ B, (1 - 2 * (d + 1 : ℝ) * δ) * (M : ℝ) ≤
      (#(Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v) : ℝ) := by
    intro x hx
    have hne : f x ≠ selfCorrect f α x := (Finset.mem_filter.mp hx).2
    have hdis := selfCorrect_disagree_prob_le f hα0 x
    have hdis' : (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x ≠ interpEval f α x v) : ℝ) ≤ 2 * (d + 1 : ℝ) * δ * (M : ℝ) := by
      have h1 : (#(Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α x ≠ interpEval f α x v) : ℝ) / (M : ℝ) ≤ 2 * (d + 1 : ℝ) * δ :=
        hdis.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
      rwa [div_le_iff₀ hMpos] at h1
    have hsub : (Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x = interpEval f α x v) ⊆
        Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv ▸ hne
    have htot : #(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x = interpEval f α x v) +
        #(Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α x ≠ interpEval f α x v) = M := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have htotR : (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x = interpEval f α x v) : ℝ) +
        (#(Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α x ≠ interpEval f α x v) : ℝ) = (M : ℝ) := by exact_mod_cast htot
    have hle : (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x = interpEval f α x v) : ℝ) ≤
        (#(Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hsum_le : (B.card : ℝ) * ((1 - 2 * (d + 1 : ℝ) * δ) * (M : ℝ)) ≤
      (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          f p.1 ≠ interpEval f α p.1 p.2) : ℝ) := by
    calc
      (B.card : ℝ) * ((1 - 2 * (d + 1 : ℝ) * δ) * (M : ℝ))
          = ∑ _x ∈ B, ((1 - 2 * (d + 1 : ℝ) * δ) * (M : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, (#(Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v) : ℝ) :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ x : Fin m → F,
            (#(Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
            f p.1 ≠ interpEval f α p.1 p.2) : ℝ) := by
            have hnat : ∑ x : Fin m → F,
                #(Finset.univ.filter fun v : Fin m → F ↦ f x ≠ interpEval f α x v) =
                #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
                  f p.1 ≠ interpEval f α p.1 p.2) := by
              simp_rw [Finset.card_filter]
              rw [← Finset.sum_product']
              rfl
            exact_mod_cast hnat
  have hfail : (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
      f p.1 ≠ interpEval f α p.1 p.2) : ℝ) ≤ δ * (M : ℝ) ^ 2 := by
    have hfail_eq : interpFailProb f α =
        (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          f p.1 ≠ interpEval f α p.1 p.2) : ℝ) / ((M : ℝ) ^ 2) := by
      unfold interpFailProb
      exact congrArg (fun k : ℕ ↦ (k : ℝ) / ((M : ℝ) ^ 2))
        (congrArg Finset.card (by ext p; simp))
    rw [hfail_eq, div_le_iff₀ (sq_pos_of_pos hMpos)] at hδ
    exact hδ
  have hpos1 : 0 < 1 - 2 * (d + 1 : ℝ) * δ := by linarith
  rw [div_le_div_iff₀ hMpos hpos1]
  have hcomb : (B.card : ℝ) * (1 - 2 * (d + 1 : ℝ) * δ) * (M : ℝ) ≤ δ * (M : ℝ) * (M : ℝ) := by
    nlinarith
  nlinarith

/-- **Step 4 (Cross-tuple exact Lagrange identity)**: if `interpFailProb f α ≤ δ` and
`interpFailProb f β ≤ δ` with `δ ≤ 1 / (2 * (d + 2)^2)`, then `g := selfCorrect f α` satisfies the
exact Lagrange identity for `β` at *every* `(x, h) : (Fin m → F) × (Fin m → F)`:
`g x = ∑ i, lagrangeCoeffZero β i * g (x + β i • h)`. -/
theorem selfCorrect_lagrange_eq (f : (Fin m → F) → F)
    {α β : Fin (d + 1) → F} (hα0 : ∀ i, α i ≠ 0)
    {δ : ℝ} (hδα : interpFailProb f α ≤ δ) (hδβ : interpFailProb f β ≤ δ)
    (hδle : δ ≤ 1 / (2 * ((d + 2 : ℝ) ^ 2))) (x h : Fin m → F) :
    selfCorrect f α x =
      ∑ i : Fin (d + 1), lagrangeCoeffZero β i * selfCorrect f α (x + β i • h) := by
  classical
  set M := Fintype.card (Fin m → F)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos
  let A0 : Finset ((Fin m → F) × (Fin m → F)) :=
    Finset.univ.filter fun p ↦ selfCorrect f α x ≠ interpEval f α x p.1
  let A : Fin (d + 1) → Finset ((Fin m → F) × (Fin m → F)) := fun i ↦
    Finset.univ.filter fun p ↦
      selfCorrect f α (x + β i • h) ≠ interpEval f α (x + β i • h) (p.1 + β i • p.2)
  let B : Fin (d + 1) → Finset ((Fin m → F) × (Fin m → F)) := fun j ↦
    Finset.univ.filter fun p ↦
      f (x + α j • p.1) ≠ interpEval f β (x + α j • p.1) (h + α j • p.2)
  have hA0_card : (A0.card : ℝ) ≤ 2 * (d + 1 : ℝ) * δ * (M : ℝ) ^ 2 := by
    have hprod : A0.card = (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α x ≠ interpEval f α x v)) * M := by
      have hA0eq : A0 = (Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α x ≠ interpEval f α x v) ×ˢ Finset.univ := by
        ext ⟨v₁, v₂⟩; simp [A0]
      rw [hA0eq, Finset.card_product, Finset.card_univ]
    have hdis := (selfCorrect_disagree_prob_le f hα0 x).trans
      (mul_le_mul_of_nonneg_left hδα (by positivity))
    rw [div_le_iff₀ hMpos] at hdis
    rw [hprod, Nat.cast_mul]
    nlinarith
  have hA_card : ∀ i, ((A i).card : ℝ) ≤ 2 * (d + 1 : ℝ) * δ * (M : ℝ) ^ 2 := fun i ↦ by
    let e : (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
      { toFun := fun p ↦ (p.1 + β i • p.2, p.2)
        invFun := fun p ↦ (p.1 - β i • p.2, p.2)
        left_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext (add_sub_cancel_right v₁ _) rfl
        right_inv := fun ⟨w, v₂⟩ ↦ Prod.ext (sub_add_cancel w _) rfl }
    have heq : (A i).card = (#(Finset.univ.filter fun v : Fin m → F ↦
        selfCorrect f α (x + β i • h) ≠ interpEval f α (x + β i • h) v)) * M := by
      rw [show (#(Finset.univ.filter fun v : Fin m → F ↦
          selfCorrect f α (x + β i • h) ≠ interpEval f α (x + β i • h) v)) * M =
          ((Finset.univ.filter fun v : Fin m → F ↦
            selfCorrect f α (x + β i • h) ≠ interpEval f α (x + β i • h) v) ×ˢ
              (Finset.univ : Finset (Fin m → F))).card by
            rw [Finset.card_product, Finset.card_univ]]
      refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e] at hp ⊢
        exact ⟨hp, trivial⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e] at hq ⊢
        simpa [sub_add_cancel] using hq.1
    have hdis := (selfCorrect_disagree_prob_le f hα0 (x + β i • h)).trans
      (mul_le_mul_of_nonneg_left hδα (by positivity))
    rw [div_le_iff₀ hMpos] at hdis
    rw [heq, Nat.cast_mul]
    nlinarith
  have hB_card : ∀ j, ((B j).card : ℝ) ≤ δ * (M : ℝ) ^ 2 := fun j ↦ by
    let e : (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
      { toFun := fun p ↦ (x + α j • p.1, h + α j • p.2)
        invFun := fun p ↦ ((α j)⁻¹ • (p.1 - x), (α j)⁻¹ • (p.2 - h))
        left_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext (by simp [smul_smul, inv_mul_cancel₀ (hα0 j)])
          (by simp [smul_smul, inv_mul_cancel₀ (hα0 j)])
        right_inv := fun ⟨y, w⟩ ↦ Prod.ext (by simp [smul_smul, mul_inv_cancel₀ (hα0 j)])
          (by simp [smul_smul, mul_inv_cancel₀ (hα0 j)]) }
    have heq : (B j).card = #(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
        f p.1 ≠ interpEval f β p.1 p.2) := by
      refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, e] at hp ⊢
        exact hp
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, e] at hq ⊢
        simpa [smul_smul, mul_inv_cancel₀ (hα0 j)] using hq
    rw [heq]
    have hfail_eq : interpFailProb f β =
        (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          f p.1 ≠ interpEval f β p.1 p.2) : ℝ) / ((M : ℝ) ^ 2) := by
      unfold interpFailProb
      exact congrArg (fun k : ℕ ↦ (k : ℝ) / ((M : ℝ) ^ 2))
        (congrArg Finset.card (by ext p; simp))
    rw [hfail_eq, div_le_iff₀ (sq_pos_of_pos hMpos)] at hδβ
    exact hδβ
  let bad := A0 ∪ (Finset.univ.biUnion A) ∪ (Finset.univ.biUnion B)
  have hbad_lt : (bad.card : ℝ) < (M : ℝ) ^ 2 := by
    have hle1 : (bad.card : ℝ) ≤ (A0.card : ℝ) +
        (∑ i : Fin (d + 1), ((A i).card : ℝ)) + ∑ j : Fin (d + 1), ((B j).card : ℝ) := by
      have hnat : bad.card ≤ A0.card + (∑ i : Fin (d + 1), (A i).card) +
          ∑ j : Fin (d + 1), (B j).card := by
        calc
          bad.card ≤ (A0 ∪ Finset.univ.biUnion A).card + (Finset.univ.biUnion B).card :=
            Finset.card_union_le _ _
          _ ≤ A0.card + (Finset.univ.biUnion A).card + (Finset.univ.biUnion B).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ A0.card + (∑ i, (A i).card) + (∑ j, (B j).card) :=
            Nat.add_le_add (Nat.add_le_add_left Finset.card_biUnion_le _) Finset.card_biUnion_le
      exact_mod_cast hnat
    have hsumA : ∑ i : Fin (d + 1), ((A i).card : ℝ) ≤
        (d + 1 : ℝ) * (2 * (d + 1 : ℝ) * δ * (M : ℝ) ^ 2) := by
      calc
        ∑ i : Fin (d + 1), ((A i).card : ℝ)
            ≤ ∑ _i : Fin (d + 1), (2 * (d + 1 : ℝ) * δ * (M : ℝ) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hA_card i
        _ = (d + 1 : ℝ) * (2 * (d + 1 : ℝ) * δ * (M : ℝ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    have hsumB : ∑ j : Fin (d + 1), ((B j).card : ℝ) ≤ (d + 1 : ℝ) * (δ * (M : ℝ) ^ 2) := by
      calc
        ∑ j : Fin (d + 1), ((B j).card : ℝ)
            ≤ ∑ _j : Fin (d + 1), (δ * (M : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦ hB_card j
        _ = (d + 1 : ℝ) * (δ * (M : ℝ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    have hcoeff : ((d + 1 : ℝ) * (2 * (d + 2 : ℝ) + 1)) * δ < 1 := by
      have hpos_den : (0 : ℝ) < 2 * ((d + 2 : ℝ) ^ 2) := by positivity
      calc
        ((d + 1 : ℝ) * (2 * (d + 2 : ℝ) + 1)) * δ
            ≤ ((d + 1 : ℝ) * (2 * (d + 2 : ℝ) + 1)) * (1 / (2 * ((d + 2 : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hδle (by positivity)
        _ < 1 := by
              rw [mul_one_div, div_lt_one hpos_den]
              have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith
    have htot : (bad.card : ℝ) ≤ (((d + 1 : ℝ) * (2 * (d + 2 : ℝ) + 1)) * δ) * (M : ℝ) ^ 2 := by
      linarith
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
    nlinarith
  have hbad_lt_nat : bad.card < (Finset.univ : Finset ((Fin m → F) × (Fin m → F))).card := by
    rw [Finset.card_univ, Fintype.card_prod]
    have : (bad.card : ℝ) < ((M * M : ℕ) : ℝ) := by simpa [sq] using hbad_lt
    exact_mod_cast this
  obtain ⟨⟨v₁, v₂⟩, -, hnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  simp only [bad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
    not_exists, A0, A, B, Finset.mem_filter, not_not] at hnotbad
  obtain ⟨⟨h0, hA_ok⟩, hB_ok⟩ := hnotbad
  calc
    selfCorrect f α x
        = ∑ j : Fin (d + 1), lagrangeCoeffZero α j * f (x + α j • v₁) := h0
    _ = ∑ j : Fin (d + 1), lagrangeCoeffZero α j *
          ∑ i : Fin (d + 1), lagrangeCoeffZero β i *
            f ((x + α j • v₁) + β i • (h + α j • v₂)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hB_ok j]; rfl
    _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1),
          lagrangeCoeffZero α j * (lagrangeCoeffZero β i *
            f ((x + α j • v₁) + β i • (h + α j • v₂))) := by
          simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          lagrangeCoeffZero β i * (lagrangeCoeffZero α j *
            f ((x + β i • h) + α j • (v₁ + β i • v₂))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hpt : (x + α j • v₁) + β i • (h + α j • v₂) =
              (x + β i • h) + α j • (v₁ + β i • v₂) := by
            ext k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hpt]; ring
    _ = ∑ i : Fin (d + 1), lagrangeCoeffZero β i *
          interpEval f α (x + β i • h) (v₁ + β i • v₂) := by
          simp_rw [← Finset.mul_sum]; rfl
    _ = ∑ i : Fin (d + 1), lagrangeCoeffZero β i * selfCorrect f α (x + β i • h) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← hA_ok i]

/-- **General finite-field Rubinfeld–Sudan Theorem**: over *any* finite field `F` with
`d < q - q / char(F)` (and `d + 2 ≤ q`), if for *every* injective nonzero tuple
`β : Fin (d + 1) → F` we have `interpFailProb f β ≤ δ` with `δ ≤ 1 / (2 * (d + 2)^2)`,
then there exists `g ∈ Cslib.Code.reedMuller F m d` such that
`Pr_x[f x ≠ g x] ≤ δ / (1 - 2 * (d + 1) * δ) ≤ 2 * δ`. -/
theorem rubinfeld_sudan_general [DecidableEq F] {f : (Fin m → F) → F} {δ : ℝ}
    (hd : d < Fintype.card F - Fintype.card F / ringChar F)
    (hδle : δ ≤ 1 / (2 * ((d + 2 : ℝ) ^ 2)))
    (hpass : ∀ β : Fin (d + 1) → F, Function.Injective β → (∀ i, β i ≠ 0) →
      interpFailProb f β ≤ δ) :
    ∃ g : (Fin m → F) → F, g ∈ Cslib.Code.reedMuller F m d ∧
      (#(Finset.univ.filter fun x : Fin m → F ↦ f x ≠ g x) : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) ≤ δ / (1 - 2 * (d + 1 : ℝ) * δ) ∧
      (#(Finset.univ.filter fun x : Fin m → F ↦ f x ≠ g x) : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) ≤ 2 * δ := by
  have hq : d + 2 ≤ Fintype.card F := by
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have h2 : 1 ≤ Fintype.card F / ringChar F := by
      obtain ⟨r, -, hqr⟩ := FiniteField.card F (ringChar F)
      have hqr' : Fintype.card F = ringChar F ^ r.val := by
        simpa [Nat.card_eq_fintype_card] using hqr
      rw [hqr', show r.val = (r.val - 1) + 1 by have := r.pos; omega, pow_succ,
        Nat.mul_div_cancel _ hp.pos]
      exact Nat.one_le_pow _ _ hp.pos
    omega
  have hcard_nz : d + 1 ≤ (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_nz
  let eS : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let α : Fin (d + 1) → F := fun i ↦ (eS i).1
  have hα_inj : Function.Injective α := fun i j hij ↦ eS.injective (Subtype.ext hij)
  have hα0 : ∀ i, α i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (hSsub (eS i).2)).1
  have hδα : interpFailProb f α ≤ δ := hpass α hα_inj hα0
  let g := selfCorrect f α
  have hsmall : 2 * (d + 1 : ℝ) * δ < 1 := by
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpos : (0 : ℝ) < 2 * ((d + 2 : ℝ) ^ 2) := by positivity
    calc
      2 * (d + 1 : ℝ) * δ ≤ 2 * (d + 1 : ℝ) * (1 / (2 * ((d + 2 : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hδle (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one hpos]; nlinarith
  have hdist1 : (#(Finset.univ.filter fun x : Fin m → F ↦ f x ≠ g x) : ℝ) /
      (Fintype.card (Fin m → F) : ℝ) ≤ δ / (1 - 2 * (d + 1 : ℝ) * δ) :=
    selfCorrect_dist_le f hα0 hδα hsmall
  have hδnn : 0 ≤ δ := le_trans (by unfold interpFailProb; positivity) hδα
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 2 * (d + 1 : ℝ) * δ := by
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpos : (0 : ℝ) < 2 * ((d + 2 : ℝ) ^ 2) := by positivity
    have hle : 2 * (d + 1 : ℝ) * δ ≤ 1 / 2 := by
      calc
        2 * (d + 1 : ℝ) * δ ≤ 2 * (d + 1 : ℝ) * (1 / (2 * ((d + 2 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hδle (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    linarith
  have hdist2 : δ / (1 - 2 * (d + 1 : ℝ) * δ) ≤ 2 * δ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlines : ∀ x h : Fin m → F, ∃ u : Polynomial F, u.natDegree ≤ d ∧
      ∀ t : F, g (x + t • h) = u.eval t := by
    intro x h
    let u0 : F → F := fun t ↦ g (x + t • h)
    have hu0 : u0 0 = ∑ i : Fin (d + 1), lagrangeCoeffZero α i * u0 (α i) := by
      simpa [u0] using selfCorrect_lagrange_eq f hα0 hδα hδα hδle x h
    obtain ⟨u, hu_deg, -, hu_eval⟩ := exists_poly_agree_of_lagrangeCoeffZero hα_inj hu0
    refine ⟨u, hu_deg, fun t ↦ ?_⟩
    by_cases ht : ∃ i : Fin (d + 1), α i = t
    · obtain ⟨i, rfl⟩ := ht
      exact (hu_eval i).symm
    · push Not at ht
      let β : Fin (d + 1) → F := fun i ↦ α i - t
      have hβ_inj : Function.Injective β := fun i j hij ↦ hα_inj (sub_left_inj.mp hij)
      have hβ0 : ∀ i, β i ≠ 0 := fun i ↦ sub_ne_zero.mpr (ht i)
      have hδβ : interpFailProb f β ≤ δ := hpass β hβ_inj hβ0
      have hg_t := selfCorrect_lagrange_eq f hα0 hδα hδβ hδle (x + t • h) h
      have hu_t : u.eval t = ∑ i : Fin (d + 1), lagrangeCoeffZero β i * u.eval (α i) := by
        let uShift : Polynomial F := u.comp (Polynomial.X + Polynomial.C t)
        have hdeg_s : uShift.natDegree ≤ d := by
          refine Polynomial.natDegree_comp_le.trans ?_
          have h1 : (Polynomial.X + Polynomial.C t : Polynomial F).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_left _ h1).trans (by simpa using hu_deg)
        have hev := eval_zero_eq_sum_lagrangeCoeffZero hβ_inj hdeg_s
        simp only [uShift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, zero_add, β, sub_add_cancel] at hev
        exact hev
      dsimp only [g]
      rw [hg_t, hu_t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : (x + t • h) + (α i - t) • h = x + α i • h := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      change lagrangeCoeffZero β i * g ((x + t • h) + (α i - t) • h) =
        lagrangeCoeffZero β i * u.eval (α i)
      rw [hpt]
      exact congrArg (lagrangeCoeffZero β i * ·) (hu_eval i).symm
  exact ⟨g, mem_reedMuller_of_restrict_lines hd hlines, hdist1, hdist1.trans hdist2⟩

end SelfCorrection

/-! ### 4. Prime-Field Rubinfeld–Sudan Theorem and Non-Prime Counterexample -/

section PrimeFieldRS

variable {F : Type*} [Field F]

/-- Forward difference operator `Δ u(t) = u(t + 1) - u(t)` on `F[X]`. -/
private noncomputable def fwdDiff (u : Polynomial F) : Polynomial F :=
  u.comp (Polynomial.X + 1) - u

private lemma sum_comp_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial F) (q : Polynomial F) :
    (∑ k ∈ s, f k).comp q = ∑ k ∈ s, (f k).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

private lemma coeff_X_add_one_pow_sub (k j : ℕ) :
    ((Polynomial.X + 1 : Polynomial F) ^ k - Polynomial.X ^ k).coeff j =
      if j < k then (Nat.choose k j : F) else 0 := by
  rw [Polynomial.coeff_sub, add_comm, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_X_pow]
  by_cases hlt : j < k
  · have hne : j ≠ k := by omega
    simp only [hlt, hne, ↓reduceIte, sub_zero]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : j = k
    · subst heq; simp
    · simp only [heq, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.cast_zero,
        sub_zero]

private lemma natDegree_fwdDiff_le (u : Polynomial F) :
    (fwdDiff u).natDegree ≤ u.natDegree - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hu : u = ∑ k ∈ Finset.range (u.natDegree + 1), Polynomial.C (u.coeff k) * Polynomial.X ^ k :=
    u.as_sum_range_C_mul_X_pow
  have hcomp : fwdDiff u = ∑ k ∈ Finset.range (u.natDegree + 1),
      Polynomial.C (u.coeff k) * ((Polynomial.X + 1) ^ k - Polynomial.X ^ k) := by
    unfold fwdDiff
    conv_lhs => rw [hu]
    rw [sum_comp_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hcomp, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub]
  have hnot : ¬ j < k := by omega
  simp [hnot]

private lemma coeff_fwdDiff_pred (u : Polynomial F) (hpos : 1 ≤ u.natDegree) :
    (fwdDiff u).coeff (u.natDegree - 1) = (u.natDegree : F) * u.leadingCoeff := by
  have hu : u = ∑ k ∈ Finset.range (u.natDegree + 1), Polynomial.C (u.coeff k) * Polynomial.X ^ k :=
    u.as_sum_range_C_mul_X_pow
  have hcomp : fwdDiff u = ∑ k ∈ Finset.range (u.natDegree + 1),
      Polynomial.C (u.coeff k) * ((Polynomial.X + 1) ^ k - Polynomial.X ^ k) := by
    unfold fwdDiff
    conv_lhs => rw [hu]
    rw [sum_comp_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hcomp, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single u.natDegree]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub]
    have hlt : u.natDegree - 1 < u.natDegree := by omega
    simp only [hlt, ↓reduceIte]
    have hch : Nat.choose u.natDegree (u.natDegree - 1) = u.natDegree := by
      cases hn : u.natDegree with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [← Nat.choose_symm (by omega : m ≤ m + 1), show m + 1 - m = 1 by omega,
          Nat.choose_one_right]
    rw [hch, Polynomial.leadingCoeff, mul_comm]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_X_add_one_pow_sub]
    have hnot : ¬ u.natDegree - 1 < k := by omega
    simp [hnot]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma natDegree_fwdDiff_eq {p : ℕ} [CharP F p]
    {u : Polynomial F} (hpos : 1 ≤ u.natDegree) (hlt : u.natDegree < p) :
    (fwdDiff u).natDegree = u.natDegree - 1 := by
  have hle := natDegree_fwdDiff_le u
  have hne : (fwdDiff u).coeff (u.natDegree - 1) ≠ 0 := by
    rw [coeff_fwdDiff_pred u hpos]
    have hlead : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; simp [h0] at hpos)
    have hcast : (u.natDegree : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ u.natDegree := (CharP.cast_eq_zero_iff F p _).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    exact mul_ne_zero hcast hlead
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private lemma natDegree_fwdDiff_iter_eq {p : ℕ} [CharP F p] :
    ∀ (j : ℕ) (u : Polynomial F), u ≠ 0 → j ≤ u.natDegree → u.natDegree < p →
      ((fwdDiff (F := F))^[j] u).natDegree = u.natDegree - j ∧
      (fwdDiff (F := F))^[j] u ≠ 0 := by
  intro j
  induction j with
  | zero =>
    intro u hu _ _
    exact ⟨by simp, hu⟩
  | succ j ih =>
    intro u hu hj hlt
    rw [Function.iterate_succ_apply']
    obtain ⟨hdeg, hne⟩ := ih u hu (by omega) hlt
    have hpos : 1 ≤ ((fwdDiff (F := F))^[j] u).natDegree := by omega
    have hlt' : ((fwdDiff (F := F))^[j] u).natDegree < p := by omega
    refine ⟨?_, ?_⟩
    · rw [natDegree_fwdDiff_eq hpos hlt', hdeg]; omega
    · intro h0
      have hc := coeff_fwdDiff_pred ((fwdDiff (F := F))^[j] u) hpos
      rw [h0, Polynomial.coeff_zero] at hc
      have hlead : ((fwdDiff (F := F))^[j] u).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      have hcast : (((fwdDiff (F := F))^[j] u).natDegree : F) ≠ 0 := by
        intro hcz
        have hdvd : p ∣ ((fwdDiff (F := F))^[j] u).natDegree :=
          (CharP.cast_eq_zero_iff F p _).mp hcz
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      exact mul_ne_zero hcast hlead hc.symm

private lemma eval_fwdDiff_iter :
    ∀ (j : ℕ) (u : Polynomial F) (t : F),
      ((fwdDiff (F := F))^[j] u).eval t =
        ∑ k ∈ Finset.range (j + 1),
          (-1 : F) ^ (j - k) * (Nat.choose j k : F) * u.eval (t + (k : F)) := by
  intro j
  induction j with
  | zero =>
    intro u t; simp
  | succ j ih =>
    intro u t
    rw [Function.iterate_succ_apply', fwdDiff, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, ih u (t + 1), ih u t]
    have hL1 : ∑ k ∈ Finset.range (j + 1),
        (-1 : F) ^ (j - k) * (Nat.choose j k : F) * u.eval (t + 1 + (k : F)) =
        (∑ k ∈ Finset.range j,
          (-1 : F) ^ (j - k) * (Nat.choose j k : F) * u.eval (t + 1 + (k : F))) +
        u.eval (t + ((j + 1 : ℕ) : F)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
      congr 2; push_cast; ring
    have hL2 : ∑ k ∈ Finset.range (j + 1),
        (-1 : F) ^ (j - k) * (Nat.choose j k : F) * u.eval (t + (k : F)) =
        (∑ k ∈ Finset.range j,
          (-1 : F) ^ (j - (k + 1)) * (Nat.choose j (k + 1) : F) *
            u.eval (t + ((k + 1 : ℕ) : F))) +
        (-1 : F) ^ j * u.eval t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero]
    have hR : ∑ k ∈ Finset.range (j + 1 + 1),
        (-1 : F) ^ (j + 1 - k) * (Nat.choose (j + 1) k : F) * u.eval (t + (k : F)) =
        (∑ k ∈ Finset.range j,
          (-1 : F) ^ (j + 1 - (k + 1)) * (Nat.choose (j + 1) (k + 1) : F) *
            u.eval (t + ((k + 1 : ℕ) : F))) +
        u.eval (t + ((j + 1 : ℕ) : F)) + (-1 : F) ^ (j + 1) * u.eval t := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
        Nat.choose_zero_right, mul_one, Nat.cast_zero, add_zero]
    have hmid :
        (∑ k ∈ Finset.range j,
          (-1 : F) ^ (j - k) * (Nat.choose j k : F) * u.eval (t + 1 + (k : F))) -
        (∑ k ∈ Finset.range j,
          (-1 : F) ^ (j - (k + 1)) * (Nat.choose j (k + 1) : F) *
            u.eval (t + ((k + 1 : ℕ) : F))) =
        ∑ k ∈ Finset.range j,
          (-1 : F) ^ (j + 1 - (k + 1)) * (Nat.choose (j + 1) (k + 1) : F) *
            u.eval (t + ((k + 1 : ℕ) : F)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have harg : t + 1 + (k : F) = t + ((k + 1 : ℕ) : F) := by push_cast; ring
      have hch : (Nat.choose (j + 1) (k + 1) : F) =
          (Nat.choose j k : F) + (Nat.choose j (k + 1) : F) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [harg, hch]
      have hexp1 : j + 1 - (k + 1) = j - k := by omega
      have hexp2 : j - k = (j - (k + 1)) + 1 := by omega
      rw [hexp1, hexp2, pow_succ]
      ring
    rw [hL1, hL2, hR, pow_succ]
    linear_combination hmid

private lemma lagrangeCoeffZero_natSucc {d p : ℕ} [CharP F p] (hdp : d + 1 < p) :
    ∀ k : Fin (d + 1),
      lagrangeCoeffZero (fun i : Fin (d + 1) ↦ ((i.1 + 1 : ℕ) : F)) k =
        (-1 : F) ^ k.1 * (Nat.choose (d + 1) (k.1 + 1) : F) := by
  classical
  let α : Fin (d + 1) → F := fun i ↦ ((i.1 + 1 : ℕ) : F)
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    have hsub : ((i.1 + 1 : ℕ) : F) - ((j.1 + 1 : ℕ) : F) = 0 := sub_eq_zero.mpr hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcast : ((j.1 - i.1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega)]
        have : ((i.1 : F) + 1) - ((j.1 : F) + 1) = 0 := by simpa using hsub
        linear_combination -this
      have hdvd : p ∣ j.1 - i.1 := (CharP.cast_eq_zero_iff F p _).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · have hcast : ((i.1 - j.1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega)]
        have : ((i.1 : F) + 1) - ((j.1 : F) + 1) = 0 := by simpa using hsub
        linear_combination this
      have hdvd : p ∣ i.1 - j.1 := (CharP.cast_eq_zero_iff F p _).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  intro k
  let Lk : Polynomial F := ∏ j ∈ Finset.univ.erase k,
    Polynomial.C ((α k - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))
  have hLk_deg : Lk.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.univ.erase k,
          (Polynomial.C ((α k - α j)⁻¹) * (Polynomial.X - Polynomial.C (α j))).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := by
          refine Finset.sum_le_sum fun j _ ↦
            (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_sub_le _ _).trans
                (max_le Polynomial.natDegree_X_le (by simp)))
      _ = d := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
          omega
  have hLk_zero : Lk.eval 0 = lagrangeCoeffZero α k := by
    simp only [Lk, lagrangeCoeffZero, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hLk_eval : ∀ i : Fin (d + 1), Lk.eval (α i) = if i = k then 1 else 0 := fun i ↦ by
    simp only [Lk, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j hj ↦
        inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj) (hα_inj h).symm)
    · simp only [hik, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) (by simp)
  have hdiff0 : (fwdDiff (F := F))^[d + 1] Lk = 0 := by
    have hdeg_iter : ∀ j (P : Polynomial F), P.natDegree < j → (fwdDiff (F := F))^[j] P = 0 := by
      intro j
      induction j with
      | zero => intro P hP; omega
      | succ j ih =>
        intro P hP
        rw [Function.iterate_succ_apply]
        by_cases hP0 : P.natDegree = 0
        · have hconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
          have hf0 : fwdDiff P = 0 := by
            rw [hconst, fwdDiff, Polynomial.C_comp, sub_self]
          rw [hf0]
          have hiter0 : ∀ t, (fwdDiff (F := F))^[t] 0 = 0 := fun t ↦ by
            induction t with
            | zero => rfl
            | succ t iht =>
              rw [Function.iterate_succ_apply', iht, fwdDiff, Polynomial.zero_comp, sub_zero]
          exact hiter0 j
        · exact ih (fwdDiff P) (lt_of_le_of_lt (natDegree_fwdDiff_le P) (by omega))
    exact hdeg_iter (d + 1) Lk (by omega)
  have hev := eval_fwdDiff_iter (d + 1) Lk 0
  rw [hdiff0, Polynomial.eval_zero, Finset.sum_range_succ'] at hev
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, add_zero,
    zero_add] at hev
  have hsum_fin : (∑ i ∈ Finset.range (d + 1),
      (-1 : F) ^ (d + 1 - (i + 1)) * (Nat.choose (d + 1) (i + 1) : F) *
        Lk.eval ((i + 1 : ℕ) : F)) =
      ∑ i : Fin (d + 1),
        (-1 : F) ^ (d - i.1) * (Nat.choose (d + 1) (i.1 + 1) : F) * Lk.eval (α i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : d + 1 - (i.1 + 1) = d - i.1 := by omega
    rw [this]
  rw [hsum_fin] at hev
  have hsingle : (∑ i : Fin (d + 1),
      (-1 : F) ^ (d - i.1) * (Nat.choose (d + 1) (i.1 + 1) : F) * Lk.eval (α i)) =
      (-1 : F) ^ (d - k.1) * (Nat.choose (d + 1) (k.1 + 1) : F) := by
    rw [Finset.sum_eq_single k]
    · simp only [hLk_eval k, ↓reduceIte, mul_one]
    · intro i _ hik; simp only [hLk_eval i, hik, ↓reduceIte, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  rw [hsingle, hLk_zero] at hev
  have hmul : (-1 : F) ^ (d + 1) *
      ((-1 : F) ^ (d - k.1) * (Nat.choose (d + 1) (k.1 + 1) : F) +
        (-1 : F) ^ (d + 1) * lagrangeCoeffZero α k) = 0 := by
    rw [← hev, mul_zero]
  have hpow_even : (-1 : F) ^ (d + 1) * (-1 : F) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow_k : (-1 : F) ^ (d + 1) * (-1 : F) ^ (d - k.1) = -((-1 : F) ^ k.1) := by
    have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
    rw [← pow_add]
    have hsplit : (d + 1) + (d - k.1) = 2 * (d - k.1) + (k.1 + 1) := by omega
    rw [hsplit, pow_add, pow_mul, show (-1 : F) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_succ]
    ring
  have hexpand : (-1 : F) ^ (d + 1) * (-1 : F) ^ (d - k.1) * (Nat.choose (d + 1) (k.1 + 1) : F) +
      (-1 : F) ^ (d + 1) * (-1 : F) ^ (d + 1) * lagrangeCoeffZero α k = 0 := by
    linear_combination hmul
  rw [hpow_k, hpow_even, one_mul] at hexpand
  linear_combination hexpand

/-- **Prime-field Rubinfeld–Sudan Theorem** (Theorem `thm:RSu`, `main4.tex:471-477`):
over a prime finite field `F` (`(Fintype.card F).Prime`, `d + 1 < |F|`), if for at least a `1 - δ`
fraction of pairs `(y, h)` (`δ ≤ 1 / (2 * (d + 2)^2)`), the restriction of `f` to the `d + 2`
equally spaced points `y + i • (h - y)` (`0 ≤ i ≤ d + 1`) agrees with a univariate polynomial of
degree `≤ d`, then `f` is `2 * δ`-close to `Cslib.Code.reedMuller F m d`. -/
theorem rubinfeld_sudan_prime [Fintype F] [DecidableEq F] {m d : ℕ} {f : (Fin m → F) → F} {δ : ℝ}
    (hprime : (Fintype.card F).Prime) (hdp : d + 1 < Fintype.card F)
    (hδle : δ ≤ 1 / (2 * ((d + 2 : ℝ) ^ 2)))
    [DecidablePred fun p : (Fin m → F) × (Fin m → F) ↦
      ∃ u : Polynomial F, u.natDegree ≤ d ∧
        ∀ i : Fin (d + 2), u.eval (i.1 : F) = f (p.1 + (i.1 : F) • (p.2 - p.1))]
    (hpass : 1 - δ ≤
      (#(Finset.univ.filter fun p : (Fin m → F) × (Fin m → F) ↦
          ∃ u : Polynomial F, u.natDegree ≤ d ∧
            ∀ i : Fin (d + 2), u.eval (i.1 : F) = f (p.1 + (i.1 : F) • (p.2 - p.1))) : ℝ) /
        ((Fintype.card (Fin m → F) : ℝ) ^ 2)) :
    ∃ g : (Fin m → F) → F, g ∈ Cslib.Code.reedMuller F m d ∧
      (#(Finset.univ.filter fun x : Fin m → F ↦ f x ≠ g x) : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) ≤ 2 * δ := by
  classical
  set p := Fintype.card F
  have hchar : ringChar F = p := by
    obtain ⟨r, -, hqr⟩ := FiniteField.card F (ringChar F)
    have hp_char : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hqr' : p = (ringChar F) ^ r.val := by simpa [p, Nat.card_eq_fintype_card] using hqr
    have hdvd : ringChar F ∣ p := by
      rw [hqr']; exact dvd_pow_self _ (Nat.ne_of_gt r.pos)
    exact ((Nat.prime_dvd_prime_iff_eq hp_char hprime).mp hdvd)
  have : CharP F p := hchar ▸ ringChar.charP F
  let α : Fin (d + 1) → F := fun i ↦ ((i.1 + 1 : ℕ) : F)
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    have hsub : ((i.1 + 1 : ℕ) : F) - ((j.1 + 1 : ℕ) : F) = 0 := sub_eq_zero.mpr hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcast : ((j.1 - i.1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega)]
        have : ((i.1 : F) + 1) - ((j.1 : F) + 1) = 0 := by simpa using hsub
        linear_combination -this
      have hdvd : p ∣ j.1 - i.1 := (CharP.cast_eq_zero_iff F p _).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · have hcast : ((i.1 - j.1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega)]
        have : ((i.1 : F) + 1) - ((j.1 : F) + 1) = 0 := by simpa using hsub
        linear_combination this
      have hdvd : p ∣ i.1 - j.1 := (CharP.cast_eq_zero_iff F p _).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hα0 : ∀ i : Fin (d + 1), α i ≠ 0 := fun i h0 ↦ by
    have hdvd : p ∣ i.1 + 1 := (CharP.cast_eq_zero_iff F p _).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hδα : interpFailProb f α ≤ δ := by
    set M := Fintype.card (Fin m → F)
    have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    let e : (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
      { toFun := fun q ↦ (q.1, q.2 - q.1)
        invFun := fun q ↦ (q.1, q.1 + q.2)
        left_inv := fun ⟨y, h⟩ ↦ Prod.ext rfl (add_sub_cancel y h)
        right_inv := fun ⟨y, v⟩ ↦ Prod.ext rfl (add_sub_cancel_left y v) }
    have hcard_ok : #(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
        ∃ u : Polynomial F, u.natDegree ≤ d ∧
          ∀ i : Fin (d + 2), u.eval (i.1 : F) = f (q.1 + (i.1 : F) • (q.2 - q.1))) ≤
        #(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          f q.1 = interpEval f α q.1 q.2) := by
      refine Finset.card_le_card_of_injOn (fun q ↦ e q) ?_ (fun a _ b _ h ↦ e.injective h)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hq ⊢
      obtain ⟨u, hu_deg, hu_eval⟩ := hq
      have h0 := hu_eval ⟨0, by omega⟩
      simp only [Nat.cast_zero, zero_smul, add_zero] at h0
      change f q.1 = interpEval f α q.1 (q.2 - q.1)
      rw [← h0, eval_zero_eq_sum_lagrangeCoeffZero hα_inj hu_deg]
      unfold interpEval
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hu_eval ⟨i.1 + 1, by omega⟩
      exact congrArg (lagrangeCoeffZero α i * ·) hi
    have htot : #(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
        f q.1 = interpEval f α q.1 q.2) +
        #(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          f q.1 ≠ interpEval f α q.1 q.2) = M * M := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod]
    have htotR : (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
        f q.1 = interpEval f α q.1 q.2) : ℝ) +
        (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          f q.1 ≠ interpEval f α q.1 q.2) : ℝ) = (M : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast htot
    have hcard_okR : (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
        ∃ u : Polynomial F, u.natDegree ≤ d ∧
          ∀ i : Fin (d + 2), u.eval (i.1 : F) = f (q.1 + (i.1 : F) • (q.2 - q.1))) : ℝ) ≤
        (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          f q.1 = interpEval f α q.1 q.2) : ℝ) := by exact_mod_cast hcard_ok
    have hfail_eq : interpFailProb f α =
        (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          f q.1 ≠ interpEval f α q.1 q.2) : ℝ) / ((M : ℝ) ^ 2) := by
      unfold interpFailProb
      exact congrArg (fun k : ℕ ↦ (k : ℝ) / ((M : ℝ) ^ 2))
        (congrArg Finset.card (by ext q; simp))
    have hpass' : (1 - δ) * (M : ℝ) ^ 2 ≤
        (#(Finset.univ.filter fun q : (Fin m → F) × (Fin m → F) ↦
          ∃ u : Polynomial F, u.natDegree ≤ d ∧
            ∀ i : Fin (d + 2), u.eval (i.1 : F) = f (q.1 + (i.1 : F) • (q.2 - q.1))) : ℝ) := by
      rw [le_div_iff₀ hMpos] at hpass
      convert hpass using 3
    rw [hfail_eq, div_le_iff₀ hMpos]
    linarith
  let g := selfCorrect f α
  have hsmall : 2 * (d + 1 : ℝ) * δ < 1 := by
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpos : (0 : ℝ) < 2 * ((d + 2 : ℝ) ^ 2) := by positivity
    calc
      2 * (d + 1 : ℝ) * δ ≤ 2 * (d + 1 : ℝ) * (1 / (2 * ((d + 2 : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hδle (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one hpos]; nlinarith
  have hdist1 := selfCorrect_dist_le f hα0 hδα hsmall
  have hδnn : 0 ≤ δ := le_trans (by unfold interpFailProb; positivity) hδα
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 2 * (d + 1 : ℝ) * δ := by
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpos : (0 : ℝ) < 2 * ((d + 2 : ℝ) ^ 2) := by positivity
    have hle : 2 * (d + 1 : ℝ) * δ ≤ 1 / 2 := by
      calc
        2 * (d + 1 : ℝ) * δ ≤ 2 * (d + 1 : ℝ) * (1 / (2 * ((d + 2 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hδle (by positivity)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    linarith
  have hdist2 : δ / (1 - 2 * (d + 1 : ℝ) * δ) ≤ 2 * δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlines : ∀ x h : Fin m → F, ∃ u : Polynomial F, u.natDegree ≤ d ∧
      ∀ t : F, g (x + t • h) = u.eval t := by
    intro x h
    obtain ⟨U, hUred, hUeval⟩ :=
      exists_reduced_mvPolynomial (m := 1) (fun t : Fin 1 → F ↦ g (x + t 0 • h))
    let u : Polynomial F := U.restrictAffineLine (fun _ ↦ 0) (fun _ ↦ 1)
    have hu_eval : ∀ t : F, u.eval t = g (x + t • h) := fun t ↦ by
      rw [MvPolynomial.eval_restrictAffineLine, hUeval]
      simp
    have hu_deg_lt : u.natDegree < p := by
      have h1 :=
        MvPolynomial.natDegree_restrictAffineLine_le_sum_degreeOf U (fun _ ↦ 0) (fun _ ↦ 1)
      have hdeg0 : U.degreeOf (0 : Fin 1) < p := by
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hprime.pos]
        intro s hs; exact hUred s hs 0
      calc
        u.natDegree
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ (1 : F)) i) ≠ 0),
                U.degreeOf i := h1
        _ = U.degreeOf 0 := by simp
        _ < p := hdeg0
    have hdiff_eval : ∀ t : F, ((fwdDiff (F := F))^[d + 1] u).eval t = 0 := by
      intro t
      rw [eval_fwdDiff_iter, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero]
      have hgx := selfCorrect_lagrange_eq f hα0 hδα hδα hδle (x + t • h) h
      have hsum_eq : (∑ k ∈ Finset.range (d + 1),
          (-1 : F) ^ (d + 1 - (k + 1)) * (Nat.choose (d + 1) (k + 1) : F) *
            u.eval (t + ((k + 1 : ℕ) : F))) =
          (-1 : F) ^ d * ∑ i : Fin (d + 1), lagrangeCoeffZero α i * g ((x + t • h) + α i • h) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lagrangeCoeffZero_natSucc hdp i, hu_eval]
        have harg : x + (t + ((i.1 + 1 : ℕ) : F)) • h = (x + t • h) + α i • h := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]; ring
        rw [harg]
        have hexp : d + 1 - (i.1 + 1) = d - i.1 := by omega
        rw [hexp]
        have hsign : (-1 : F) ^ (d - i.1) = (-1 : F) ^ d * (-1 : F) ^ i.1 := by
          have hi : i.1 ≤ d := Nat.lt_succ_iff.mp i.2
          have h1 : (-1 : F) ^ d = (-1 : F) ^ (d - i.1) * (-1 : F) ^ i.1 := by
            rw [← pow_add, Nat.sub_add_cancel hi]
          have h2 : (-1 : F) ^ i.1 * (-1 : F) ^ i.1 = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            (-1 : F) ^ (d - i.1) = (-1 : F) ^ (d - i.1) * 1 := (mul_one _).symm
            _ = (-1 : F) ^ (d - i.1) * ((-1 : F) ^ i.1 * (-1 : F) ^ i.1) := by rw [h2]
            _ = ((-1 : F) ^ (d - i.1) * (-1 : F) ^ i.1) * (-1 : F) ^ i.1 := by ring
            _ = (-1 : F) ^ d * (-1 : F) ^ i.1 := by rw [← h1]
        rw [hsign]; ring
      rw [hsum_eq, ← hgx, hu_eval]
      change (-1 : F) ^ d * g (x + t • h) + (-1 : F) ^ (d + 1) * g (x + t • h) = 0
      rw [pow_succ]
      ring
    have hu_le : u.natDegree ≤ d := by
      by_contra! hgt
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      obtain ⟨hdeg_iter, hne_iter⟩ := natDegree_fwdDiff_iter_eq (d + 1) u hu_ne (by omega)
        hu_deg_lt
      have hroots : (Finset.univ : Finset F) ⊆ ((fwdDiff (F := F))^[d + 1] u).roots.toFinset := by
        intro t _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_iter, Polynomial.IsRoot]
        exact hdiff_eval t
      have hcard : p ≤ ((fwdDiff (F := F))^[d + 1] u).roots.card := by
        calc
          p = (Finset.univ : Finset F).card := (Finset.card_univ).symm
          _ ≤ ((fwdDiff (F := F))^[d + 1] u).roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ ((fwdDiff (F := F))^[d + 1] u).roots.card := Multiset.toFinset_card_le _
      have hle := Polynomial.card_roots' ((fwdDiff (F := F))^[d + 1] u)
      omega
    exact ⟨u, hu_le, fun t ↦ (hu_eval t).symm⟩
  have hd_lt : d < Fintype.card F - Fintype.card F / ringChar F := by
    rw [hchar, Nat.div_self hprime.pos]; omega
  exact ⟨g, mem_reedMuller_of_restrict_lines hd_lt hlines, hdist1.trans hdist2⟩

end PrimeFieldRS

/-- **Counterexample to literal integer-step `thm:RSu` (`main4.tex:471-477`) over non-prime finite
fields**: over `F = GaloisField 3 2` (`q = 9`, characteristic `p = 3 > d + 1` with `d = 1`), the
Frobenius function `f(x) = (x 0)^3` agrees on *every* neighborhood
`{y + i • (h - y) | 0 ≤ i ≤ 2}` with a degree-`≤ 1` polynomial (`δ = 0`), yet `f` does not belong
to `Cslib.Code.reedMuller F 1 1` (it is not `0`-close to any degree-`≤ 1` polynomial). -/
theorem rubinfeld_sudan_nonprime_counterexample :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let F := GaloisField 3 2
    ∃ f : (Fin 1 → F) → F,
      (∀ y h : Fin 1 → F, ∃ u : Polynomial F, u.natDegree ≤ 1 ∧
        ∀ i : Fin 3, u.eval (i.1 : F) = f (y + (i.1 : F) • (h - y))) ∧
      f ∉ Cslib.Code.reedMuller F 1 1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 2
  let _instF : Fintype F := Fintype.ofFinite F
  have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  let f : (Fin 1 → F) → F := fun x ↦ (x 0) ^ 3
  refine ⟨f, fun y h ↦ ?_, ?_⟩
  · let u : Polynomial F := Polynomial.C ((y 0) ^ 3) + Polynomial.C ((h 0 - y 0) ^ 3) * Polynomial.X
    have hu_deg : u.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    refine ⟨u, hu_deg, fun i ↦ ?_⟩
    simp only [u, f, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [add_pow_char, mul_pow]
    have hi3 : ((i.1 : F) ^ 3) = (i.1 : F) := by
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases hi with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · rw [h2]; push_cast
        have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
        linear_combination 2 * h3
    rw [hi3]; ring
  · intro hmem
    rw [Cslib.Code.mem_reedMuller] at hmem
    obtain ⟨P, hPdeg, hPeval⟩ := hmem
    let u : Polynomial F := P.restrictAffineLine (fun _ ↦ 0) (fun _ ↦ 1)
    have hu_deg : u.natDegree ≤ 1 :=
      (MvPolynomial.natDegree_restrictAffineLine_le P _ _).trans hPdeg
    have hu_eval : ∀ t : F, u.eval t = t ^ 3 := fun t ↦ by
      rw [MvPolynomial.eval_restrictAffineLine]
      have hfun : (fun _ : Fin 1 ↦ (0 : F)) + t • (fun _ : Fin 1 ↦ (1 : F)) = fun _ ↦ t := by
        ext; simp
      rw [hfun]
      simpa [f] using congrFun hPeval (fun _ ↦ t)
    have hne : (Polynomial.X ^ 3 - u : Polynomial F) ≠ 0 := by
      intro h0
      have heq : (Polynomial.X ^ 3 : Polynomial F) = u := sub_eq_zero.mp h0
      have hdeg3 : (Polynomial.X ^ 3 : Polynomial F).natDegree = 3 := Polynomial.natDegree_X_pow 3
      rw [heq] at hdeg3
      omega
    have hdeg3 : (Polynomial.X ^ 3 - u : Polynomial F).natDegree ≤ 3 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 3) (by omega))
    have hroots : (Finset.univ : Finset F) ⊆ (Polynomial.X ^ 3 - u).roots.toFinset := by
      intro t _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hu_eval, sub_self]
    have hcardF : Fintype.card F = 9 := by
      simpa [F, Nat.card_eq_fintype_card] using GaloisField.card 3 2 (by norm_num)
    have hcard : 9 ≤ (Polynomial.X ^ 3 - u).roots.card := by
      have h1 : 9 = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcardF]
      have h2 : (Finset.univ : Finset F).card ≤ (Polynomial.X ^ 3 - u).roots.toFinset.card :=
        Finset.card_le_card hroots
      have h3 : (Polynomial.X ^ 3 - u).roots.toFinset.card ≤ (Polynomial.X ^ 3 - u).roots.card :=
        Multiset.toFinset_card_le _
      omega
    have hle := Polynomial.card_roots' (Polynomial.X ^ 3 - u)
    omega

end Papers.arxiv_2211_09341
