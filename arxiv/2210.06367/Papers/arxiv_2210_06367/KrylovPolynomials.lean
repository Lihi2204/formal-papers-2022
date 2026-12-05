module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Adrien Taylor, Aymeric
   Dieuleveut, "Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method
   with Polyak step-sizes", arXiv:2210.06367 (v1), https://arxiv.org/abs/2210.06367. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06367.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Characterization of First-Order Methods and Krylov Subspaces

Formalization of Lemma and its Krylov-subspace characterizations
from Section 2.1 of `main.tex` (`arXiv:2210.06367v1`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06367.firstOrderSubspace_le_krylovSubspace`: inclusion of first-order
  gradient spans and iterate differences $x_t - x_0$ inside the order-$t$ Krylov subspace
  $\mathcal{K}_t(H, \nabla f(x_0))$.
- `Papers.arxiv_2210_06367.exists_polySeq_of_isFirstOrderIterateSeq`: forward direction of
  Lemma, constructing a stepwise-degree-bounded residual
  polynomial sequence $(P_t)_{t \in \mathbb{N}}$ with $x_t - x_\star = P_t(H)(x_0 - x_\star)$.
- `Papers.arxiv_2210_06367.isFirstOrderIterateSeq_of_exists_polySeq`: backward direction of
  Lemma, proving that any sequence represented by
  stepwise-degree-bounded residual polynomials is a first-order iterate sequence.
- `Papers.arxiv_2210_06367.isFirstOrderIterateSeq_iff_exists_polySeq`: full equivalence of
  Lemma (, Eq. `\eqref{eq:link_polynomial}`).
- `Papers.arxiv_2210_06367.firstOrderSubspace_eq_krylovSubspace_of_exact_natDegree`,
  `Papers.arxiv_2210_06367.mem_firstOrderSubspace_iff_exists_residualPoly`, and
  `Papers.arxiv_2210_06367.firstOrderSubspace_succ_eq_self_of_quadMinGrad_eq_zero`:
  equality between $\mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\}$ and
  $\mathcal{K}_{t+1}(H, \nabla f(x_0))$ when $\deg P_k = k$ for $k \le t$, residual-polynomial
  parameterization of $x_0 + \mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\}$, and
  stagnation at a stationary iterate $\nabla f(x_t) = 0$.

## Source correspondence

- Section 2.1, Eqs. (5)–(6) and
  Lemma, `main.tex` lines 248–268.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

section AlgebraicHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadMinGrad_eq_add_toEuclideanLin (H : Matrix ι ι ℝ)
    (xStar x₀ y : EuclideanSpace ℝ ι) :
    quadMinGrad H xStar y = quadMinGrad H xStar x₀ + H.toEuclideanLin (y - x₀) := by
  rw [quadMinGrad_def, quadMinGrad_def, ← map_add]
  congr 1
  abel

private lemma toEuclideanLin_aeval_apply (H : Matrix ι ι ℝ) (p : ℝ[X])
    (v : EuclideanSpace ℝ ι) :
    H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin p) v) =
      (Polynomial.aeval H.toEuclideanLin (X * p)) v := by
  rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp]

private lemma aeval_apply_quadMinGrad_zero (H : Matrix ι ι ℝ) (xStar x₀ : EuclideanSpace ℝ ι)
    (p : ℝ[X]) :
    (Polynomial.aeval H.toEuclideanLin p) (quadMinGrad H xStar x₀) =
      (Polynomial.aeval H.toEuclideanLin (X * p)) (x₀ - xStar) := by
  have hcomm : Polynomial.aeval H.toEuclideanLin p * H.toEuclideanLin =
      H.toEuclideanLin * Polynomial.aeval H.toEuclideanLin p := by
    calc Polynomial.aeval H.toEuclideanLin p * H.toEuclideanLin
        = Polynomial.aeval H.toEuclideanLin p * Polynomial.aeval H.toEuclideanLin X := by
          rw [Polynomial.aeval_X]
      _ = Polynomial.aeval H.toEuclideanLin (p * X) := (map_mul _ p X).symm
      _ = Polynomial.aeval H.toEuclideanLin (X * p) := by rw [mul_comm]
      _ = Polynomial.aeval H.toEuclideanLin X * Polynomial.aeval H.toEuclideanLin p :=
          map_mul _ X p
      _ = H.toEuclideanLin * Polynomial.aeval H.toEuclideanLin p := by
          rw [Polynomial.aeval_X]
  rw [quadMinGrad_def, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, toEuclideanLin_aeval_apply]

private lemma quadMinGrad_eq_aeval_X_mul (H : Matrix ι ι ℝ) (xStar x₀ y : EuclideanSpace ℝ ι)
    (p : ℝ[X]) (hy : y - xStar = (Polynomial.aeval H.toEuclideanLin p) (x₀ - xStar)) :
    quadMinGrad H xStar y = (Polynomial.aeval H.toEuclideanLin (X * p)) (x₀ - xStar) := by
  rw [quadMinGrad_def, hy, toEuclideanLin_aeval_apply]

private lemma eq_one_of_natDegree_eq_zero_of_eval_zero {p : ℝ[X]} (hdeg : p.natDegree = 0)
    (heval : p.eval 0 = 1) : p = 1 := by
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : p.coeff 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero] at heval
    exact heval
  rw [hpC, hc0, map_one]

private lemma degreeLE_eq_degreeLT_succ (n : ℕ) :
    Polynomial.degreeLE ℝ n = Polynomial.degreeLT ℝ (n + 1) := by
  ext p
  rw [Polynomial.mem_degreeLE, Polynomial.mem_degreeLT]
  cases hp : p.degree with
  | bot => simp
  | coe d =>
    exact ⟨fun h ↦ WithBot.coe_lt_coe.mpr (Nat.lt_succ_iff.mpr
        (WithBot.coe_le_coe (b := n).mp h)),
      fun h ↦ WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp
        (WithBot.coe_lt_coe (b := n + 1).mp h))⟩

private lemma natDegree_le_iff_mem_degreeLE {p : ℝ[X]} {n : ℕ} :
    p.natDegree ≤ n ↔ p ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE, Polynomial.natDegree_le_iff_degree_le]

private lemma span_poly_eq_degreeLE {P : ℕ → ℝ[X]} {t : ℕ} (h0 : (P 0).natDegree = 0)
    (heval0 : (P 0).eval 0 = 1)
    (hstep : ∀ s < t, (P (s + 1)).natDegree ≤
      1 + (Finset.range (s + 1)).sup (fun i ↦ (P i).natDegree)) :
    Submodule.span ℝ (Set.range fun i : Fin (t + 1) ↦ P i) =
      Polynomial.degreeLE ℝ (((Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) : ℕ)) := by
  induction t with
  | zero =>
    have hP0 : P 0 = 1 := eq_one_of_natDegree_eq_zero_of_eval_zero h0 heval0
    have hsup0 : (Finset.range 1).sup (fun i ↦ (P i).natDegree) = 0 := by
      simp [h0]
    simp only [Nat.zero_add, hsup0]
    have hrange : (Set.range fun i : Fin 1 ↦ P i) = {1} := by
      ext q
      simp only [Set.mem_range, Fin.exists_fin_one, Fin.val_zero, hP0, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hrange]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact natDegree_le_iff_mem_degreeLE.mp (by simp)
    · intro q hq
      have hq0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_le_iff_mem_degreeLE.mpr hq)
      have hqC : q = q.coeff 0 • (1 : ℝ[X]) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Algebra.smul_def, mul_one,
          Polynomial.algebraMap_eq, Polynomial.coeff_C_zero]
      rw [hqC]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))
  | succ t ih =>
    have ih' := ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)
    set d := (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree)
    have hd_succ : (Finset.range (t + 2)).sup (fun i ↦ (P i).natDegree) =
        max (P (t + 1)).natDegree d := by
      rw [Finset.range_add_one, Finset.sup_insert]
    have hrange : (Set.range fun i : Fin (t + 2) ↦ P i) =
        insert (P (t + 1)) (Set.range fun i : Fin (t + 1) ↦ P i) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · exact Or.inl rfl
        · intro j
          exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last (t + 1), rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    rw [hrange, Submodule.span_insert, ih']
    simp only [Nat.add_assoc, hd_succ]
    rcases le_or_gt (P (t + 1)).natDegree d with hle | hgt
    · rw [max_eq_right hle]
      exact sup_eq_right.mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (natDegree_le_iff_mem_degreeLE.mp hle))
    · have hstep_t : (P (t + 1)).natDegree ≤ d + 1 := by
        simpa [Nat.add_comm] using hstep t (Nat.lt_succ_self t)
      have hdeg_eq : (P (t + 1)).natDegree = d + 1 := Nat.le_antisymm hstep_t hgt
      rw [max_eq_left (le_of_lt hgt), hdeg_eq]
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          exact natDegree_le_iff_mem_degreeLE.mp (le_of_eq hdeg_eq)
        · intro q hq
          exact natDegree_le_iff_mem_degreeLE.mp
            ((natDegree_le_iff_mem_degreeLE.mpr hq).trans (Nat.le_succ d))
      · intro q hq
        have hq_deg : q.natDegree ≤ d + 1 := natDegree_le_iff_mem_degreeLE.mpr hq
        have hP_ne : P (t + 1) ≠ 0 := by
          intro hzero
          rw [hzero, Polynomial.natDegree_zero] at hdeg_eq
          exact Nat.succ_ne_zero d hdeg_eq.symm
        have hlc_ne : (P (t + 1)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        let c : ℝ := q.coeff (d + 1) / (P (t + 1)).leadingCoeff
        let r : ℝ[X] := q - c • P (t + 1)
        have hr_deg : r.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          simp only [r, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkd | hkd
          · subst hkd
            have hcoeff_P : (P (t + 1)).coeff (d + 1) = (P (t + 1)).leadingCoeff := by
              rw [← hdeg_eq, Polynomial.coeff_natDegree]
            rw [hcoeff_P]
            have hmul : c * (P (t + 1)).leadingCoeff = q.coeff (d + 1) :=
              div_mul_cancel₀ _ hlc_ne
            linarith
          · have hqk : q.coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg hkd)
            have hPk : (P (t + 1)).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_eq ▸ hkd)
            rw [hqk, hPk, mul_zero, sub_zero]
        have hr_mem : r ∈ Polynomial.degreeLE ℝ d := natDegree_le_iff_mem_degreeLE.mp hr_deg
        have hq_eq : q = c • P (t + 1) + r := by
          simp [r]
        rw [hq_eq]
        exact Submodule.add_mem_sup
          (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hr_mem

end AlgebraicHelpers

section KrylovAndPolynomialEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inclusion of the first-order gradient span and iterate differences $x_t - x_0$ inside the
order-$t$ Krylov subspace $\mathcal{K}_t(H, \nabla f(x_0))$ for any first-order iterate sequence. -/
theorem firstOrderSubspace_le_krylovSubspace {H : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsFirstOrderIterateSeq H xStar x) (t : ℕ) :
    firstOrderSubspace H xStar x t ≤
        Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar (x 0)) t ∧
      x t - x 0 ∈ Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar (x 0)) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      rw [firstOrderSubspace_zero, sub_self]
      exact ⟨bot_le, Submodule.zero_mem _⟩
    | succ t =>
      have hsub : firstOrderSubspace H xStar x (t + 1) ≤
          Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar (x 0)) (t + 1) := by
        rw [firstOrderSubspace_def, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [quadMinGrad_eq_add_toEuclideanLin H xStar (x 0) (x i)]
        refine Submodule.add_mem _
          (Module.End.mem_krylovSubspace_self (Nat.succ_pos t)) ?_
        have hxi : x i - x 0 ∈
            Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar (x 0)) i.1 :=
          (ih i.1 i.2).2
        rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hxi ⊢
        rcases hxi with ⟨p, hp, hpx⟩
        refine ⟨X * p, Polynomial.mem_degreeLT.mpr ?_, ?_⟩
        · have hp_deg : p.degree < (i.1 : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp
          calc (X * p).degree
              ≤ X.degree + p.degree := Polynomial.degree_mul_le X p
            _ ≤ 1 + p.degree := by
              gcongr
              exact Polynomial.degree_X_le
            _ < 1 + (i.1 : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hp_deg
            _ = ((i.1 + 1 : ℕ) : WithBot ℕ) := by
              rw [Nat.cast_add, Nat.cast_one, add_comm]
            _ ≤ ((t + 1 : ℕ) : WithBot ℕ) :=
              WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt i.2)
        · rw [← hpx, toEuclideanLin_aeval_apply]
      exact ⟨hsub, hsub ((isFirstOrderIterateSeq_def H xStar x).mp hx (t + 1))⟩

private noncomputable def polyPrefixRec (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (hx : IsFirstOrderIterateSeq H xStar x) :
    ∀ t : ℕ, { Q : Fin (t + 1) → ℝ[X] //
      (Q 0).natDegree = 0 ∧
      (∀ s : Fin t, (Q s.succ).natDegree ≤
        1 + (Finset.univ.filter fun i : Fin (t + 1) ↦ i.1 ≤ s.1).sup
          (fun i ↦ (Q i).natDegree)) ∧
      (∀ i : Fin (t + 1), (Q i).eval 0 = 1) ∧
      (∀ i : Fin (t + 1),
        x i - xStar = (Polynomial.aeval H.toEuclideanLin (Q i)) (x 0 - xStar)) }
  | 0 =>
    ⟨fun _ ↦ 1, Polynomial.natDegree_one, fun s ↦ Fin.elim0 s, fun _ ↦ Polynomial.eval_one,
      fun i ↦ by
        fin_cases i
        simp⟩
  | t + 1 =>
    let prev := polyPrefixRec H xStar x hx t
    let Q := prev.1
    have hcoeff : ∃ α : Fin (t + 1) → ℝ,
        ∑ i : Fin (t + 1), α i • quadMinGrad H xStar (x i) = x (t + 1) - x 0 := by
      have hmem : x (t + 1) - x 0 ∈ firstOrderSubspace H xStar x (t + 1) :=
        (isFirstOrderIterateSeq_def H xStar x).mp hx (t + 1)
      rw [firstOrderSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem
      exact hmem
    let α : Fin (t + 1) → ℝ := Classical.choose hcoeff
    let P_next : ℝ[X] := 1 + X * ∑ i : Fin (t + 1), C (α i) * Q i
    let Q' : Fin (t + 2) → ℝ[X] := Fin.lastCases P_next Q
    ⟨Q',
      by
        have h0 : Q' 0 = Q 0 := by
          change Fin.lastCases P_next Q (0 : Fin (t + 1)).castSucc = Q 0
          rw [Fin.lastCases_castSucc]
        rw [h0]
        exact prev.2.1,
      by
        intro s
        refine Fin.lastCases ?_ ?_ s
        · have hlast : Q' (Fin.last t).succ = P_next := by
            change Fin.lastCases P_next Q (Fin.last (t + 1)) = P_next
            rw [Fin.lastCases_last]
          rw [hlast]
          have hsum_deg : (∑ i : Fin (t + 1), C (α i) * Q i).natDegree ≤
              (Finset.univ.filter fun i : Fin (t + 2) ↦ i.1 ≤ (Fin.last t).1).sup
                (fun i ↦ (Q' i).natDegree) := by
            refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
            have hmul : (C (α i) * Q i).natDegree ≤ (Q i).natDegree := by
              calc (C (α i) * Q i).natDegree
                  ≤ (C (α i)).natDegree + (Q i).natDegree := Polynomial.natDegree_mul_le
                _ = 0 + (Q i).natDegree := by rw [Polynomial.natDegree_C]
                _ = (Q i).natDegree := zero_add _
            have hQi : (Q i).natDegree = (Q' i.castSucc).natDegree := by
              have hcast : Q' i.castSucc = Q i := by
                change Fin.lastCases P_next Q i.castSucc = Q i
                rw [Fin.lastCases_castSucc]
              exact congr_arg Polynomial.natDegree hcast.symm
            rw [hQi] at hmul
            refine hmul.trans (Finset.le_sup (f := fun j ↦ (Q' j).natDegree) ?_)
            simp [Nat.le_of_lt_succ i.2]
          calc P_next.natDegree
              ≤ max (1 : ℝ[X]).natDegree
                  (X * ∑ i : Fin (t + 1), C (α i) * Q i).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ = (X * ∑ i : Fin (t + 1), C (α i) * Q i).natDegree := by
              rw [Polynomial.natDegree_one, Nat.zero_max]
            _ ≤ X.natDegree + (∑ i : Fin (t + 1), C (α i) * Q i).natDegree :=
              Polynomial.natDegree_mul_le
            _ = 1 + (∑ i : Fin (t + 1), C (α i) * Q i).natDegree := by
              rw [Polynomial.natDegree_X]
            _ ≤ 1 + (Finset.univ.filter fun i : Fin (t + 2) ↦ i.1 ≤ (Fin.last t).1).sup
                  (fun i ↦ (Q' i).natDegree) :=
              Nat.add_le_add_left hsum_deg 1
        · intro r
          have hsucc : Q' r.castSucc.succ = Q r.succ := by
            change Fin.lastCases P_next Q r.succ.castSucc = Q r.succ
            rw [Fin.lastCases_castSucc]
          rw [hsucc]
          calc (Q r.succ).natDegree
              ≤ 1 + (Finset.univ.filter fun i : Fin (t + 1) ↦ i.1 ≤ r.1).sup
                  (fun i ↦ (Q i).natDegree) :=
                prev.2.2.1 r
            _ ≤ 1 + (Finset.univ.filter fun i : Fin (t + 2) ↦ i.1 ≤ r.castSucc.1).sup
                  (fun i ↦ (Q' i).natDegree) := by
              refine Nat.add_le_add_left (Finset.sup_le fun i hi ↦ ?_) 1
              have hQi : Q i = Q' i.castSucc := by
                change Q i = Fin.lastCases P_next Q i.castSucc
                rw [Fin.lastCases_castSucc]
              rw [hQi]
              refine Finset.le_sup (f := fun j ↦ (Q' j).natDegree) ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi,
      by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · have hlast : Q' (Fin.last (t + 1)) = P_next := by
            change Fin.lastCases P_next Q (Fin.last (t + 1)) = P_next
            rw [Fin.lastCases_last]
          rw [hlast]
          simp [P_next]
        · intro j
          have hcast : Q' j.castSucc = Q j := by
            change Fin.lastCases P_next Q j.castSucc = Q j
            rw [Fin.lastCases_castSucc]
          rw [hcast]
          exact prev.2.2.2.1 j,
      by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · have hlast : Q' (Fin.last (t + 1)) = P_next := by
            change Fin.lastCases P_next Q (Fin.last (t + 1)) = P_next
            rw [Fin.lastCases_last]
          rw [hlast]
          simp only [Fin.val_last, P_next, map_add, map_one, map_mul, map_sum,
            LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp]
          have hgrad_sum :
              (∑ j : Fin (t + 1),
                (Polynomial.aeval (R := ℝ) H.toEuclideanLin X)
                  ((Polynomial.aeval (R := ℝ) H.toEuclideanLin (C (α j)))
                    ((Polynomial.aeval (R := ℝ) H.toEuclideanLin (Q j)) (x 0 - xStar)))) =
                x (t + 1) - x 0 := by
            have hterm : ∀ j : Fin (t + 1),
                (Polynomial.aeval (R := ℝ) H.toEuclideanLin X)
                  ((Polynomial.aeval (R := ℝ) H.toEuclideanLin (C (α j)))
                    ((Polynomial.aeval (R := ℝ) H.toEuclideanLin (Q j)) (x 0 - xStar))) =
                  α j • quadMinGrad H xStar (x j) := by
              intro j
              rw [← Polynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply,
                map_smul, Polynomial.aeval_X, ← prev.2.2.2.2 j, quadMinGrad_def]
            simp_rw [hterm]
            exact Classical.choose_spec hcoeff
          rw [LinearMap.sum_apply, map_sum]
          simp_rw [mul_apply_eq_comp]
          rw [hgrad_sum]
          abel
        · intro j
          have hcast : Q' j.castSucc = Q j := by
            change Fin.lastCases P_next Q j.castSucc = Q j
            rw [Fin.lastCases_castSucc]
          rw [hcast]
          exact prev.2.2.2.2 j⟩

private lemma polyPrefixRec_agree {H : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsFirstOrderIterateSeq H xStar x) :
    ∀ (k t : ℕ) (ht : t ≤ k),
      (polyPrefixRec H xStar x hx k).1 ⟨t, Nat.lt_succ_of_le ht⟩ =
        (polyPrefixRec H xStar x hx t).1 (Fin.last t) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    rfl
  | succ k ih =>
    intro t ht
    rcases Nat.of_le_succ ht with hle | rfl
    · have hcast :
          (polyPrefixRec H xStar x hx (k + 1)).1 ⟨t, Nat.lt_succ_of_le ht⟩ =
            (polyPrefixRec H xStar x hx k).1 ⟨t, Nat.lt_succ_of_le hle⟩ := by
        change Fin.lastCases _ (polyPrefixRec H xStar x hx k).1
            (⟨t, Nat.lt_succ_of_le hle⟩ : Fin (k + 1)).castSucc =
          (polyPrefixRec H xStar x hx k).1 ⟨t, Nat.lt_succ_of_le hle⟩
        rw [Fin.lastCases_castSucc]
      exact hcast.trans (ih t hle)
    · rfl

/-- Forward direction of Lemma (, Eq. `\eqref{eq:link_polynomial}`):
every first-order iterate sequence satisfies $x_t - x_\star = P_t(H)(x_0 - x_\star)$ for a
stepwise-degree-bounded residual polynomial sequence $(P_t)_{t \in \mathbb{N}}$. -/
theorem exists_polySeq_of_isFirstOrderIterateSeq {H : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsFirstOrderIterateSeq H xStar x) :
    ∃ P : ℕ → ℝ[X], IsStepwiseResidualPolySeq P ∧
      ∀ t : ℕ, x t - xStar = (Polynomial.aeval H.toEuclideanLin (P t)) (x 0 - xStar) := by
  let P : ℕ → ℝ[X] := fun t ↦ (polyPrefixRec H xStar x hx t).1 (Fin.last t)
  refine ⟨P, (isStepwiseResidualPolySeq_def P).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (polyPrefixRec H xStar x hx 0).2.1
  · intro t
    have hstep := (polyPrefixRec H xStar x hx (t + 1)).2.2.1 (Fin.last t)
    have hP_succ : P (t + 1) = (polyPrefixRec H xStar x hx (t + 1)).1 (Fin.last t).succ := rfl
    rw [hP_succ]
    refine hstep.trans (Nat.add_le_add_left (Finset.sup_le fun i hi ↦ ?_) 1)
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and] at hi
    have hagree : (polyPrefixRec H xStar x hx (t + 1)).1 i = P i.1 := by
      have hi_eq : i = ⟨i.1, Nat.lt_succ_of_le (hi.trans (Nat.le_succ t))⟩ := rfl
      rw [hi_eq]
      exact polyPrefixRec_agree hx (t + 1) i.1 (hi.trans (Nat.le_succ t))
    rw [hagree]
    exact Finset.le_sup (f := fun j ↦ (P j).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro t
    exact (polyPrefixRec H xStar x hx t).2.2.2.1 (Fin.last t)
  · intro t
    exact (polyPrefixRec H xStar x hx t).2.2.2.2 (Fin.last t)

/-- Backward direction of Lemma: any sequence satisfying
$x_t - x_\star = P_t(H)(x_0 - x_\star)$ for a stepwise-degree-bounded residual polynomial sequence
$(P_t)_{t \in \mathbb{N}}$ is a first-order iterate sequence. -/
theorem isFirstOrderIterateSeq_of_exists_polySeq {H : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι}
    (h : ∃ P : ℕ → ℝ[X], IsStepwiseResidualPolySeq P ∧
      ∀ t : ℕ, x t - xStar = (Polynomial.aeval H.toEuclideanLin (P t)) (x 0 - xStar)) :
    IsFirstOrderIterateSeq H xStar x := by
  rcases h with ⟨P, hP_raw, hxP⟩
  have hP := (isStepwiseResidualPolySeq_def P).mp hP_raw
  rw [isFirstOrderIterateSeq_def]
  intro t
  cases t with
  | zero =>
    rw [firstOrderSubspace_zero, sub_self]
    exact Submodule.zero_mem _
  | succ t =>
    let d : ℕ := (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree)
    have hspan : Submodule.span ℝ (Set.range fun i : Fin (t + 1) ↦ P i) =
        Polynomial.degreeLE ℝ d :=
      span_poly_eq_degreeLE hP.1 (hP.2.2 0) fun s _ ↦ hP.2.1 s
    let Q : ℝ[X] := (P (t + 1) - 1).divX
    have hfac : X * Q = P (t + 1) - 1 := by
      have hc0 : (P (t + 1) - 1).coeff 0 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, hP.2.2 (t + 1),
          AddMonoidAlgebra.coeff_one_zero, sub_self]
      have hdiv := Polynomial.X_mul_divX_add (P (t + 1) - 1)
      rwa [hc0, map_zero, add_zero] at hdiv
    have hQ_mem : Q ∈ Polynomial.degreeLE ℝ d := by
      rw [Polynomial.mem_degreeLE]
      rcases eq_or_ne (P (t + 1) - 1) 0 with h0 | hne
      · simp [Q, h0]
      · have hlt := Polynomial.degree_divX_lt hne
        have hsub_nat : (P (t + 1) - 1).natDegree ≤ d + 1 := by
          calc (P (t + 1) - 1).natDegree
              ≤ max (P (t + 1)).natDegree (1 : ℝ[X]).natDegree := Polynomial.natDegree_sub_le _ _
            _ = (P (t + 1)).natDegree := by
              rw [Polynomial.natDegree_one, Nat.max_zero]
            _ ≤ 1 + d := hP.2.1 t
            _ = d + 1 := Nat.add_comm 1 d
        have hle : (P (t + 1) - 1).degree ≤ ((d + 1 : ℕ) : WithBot ℕ) :=
          Polynomial.natDegree_le_iff_degree_le.mp hsub_nat
        have hlt' : Q.degree < (d : WithBot ℕ) + 1 := by
          simpa [Q, Nat.cast_add_one] using lt_of_lt_of_le hlt hle
        cases hdq : Q.degree with
        | bot => simp
        | coe m =>
          rw [hdq, ← Nat.cast_add_one] at hlt'
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt'))
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hQ_mem
    rcases hQ_mem with ⟨α, hα⟩
    have hx_sub : x (t + 1) - x 0 =
        ∑ i : Fin (t + 1), α i • quadMinGrad H xStar (x i) := by
      have hsub_eq : x (t + 1) - x 0 =
          (Polynomial.aeval H.toEuclideanLin (P (t + 1) - 1)) (x 0 - xStar) := by
        rw [Polynomial.aeval_sub, Polynomial.aeval_one, LinearMap.sub_apply, one_apply_eq_self,
          ← hxP (t + 1)]
        abel
      rw [hsub_eq, ← hfac, ← hα, Finset.mul_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← mul_assoc, mul_comm X, mul_assoc, map_mul,
        AlgHom.commutes, mul_apply_eq_comp, Module.algebraMap_end_apply]
      congr 1
      exact (quadMinGrad_eq_aeval_X_mul H xStar (x 0) (x i) (P i) (hxP i)).symm
    rw [hx_sub, firstOrderSubspace_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Lemma (, Eq. `\eqref{eq:link_polynomial}`)**: iterates
$(x_t)_{t \in \mathbb{N}}$ satisfy $x_t \in x_0 + \mathrm{span}\{\nabla f(x_0), \ldots,
\nabla f(x_{t-1})\}$ for all $t \in \mathbb{N}$ if and only if there exists a sequence of
residual polynomials $(P_t)_{t \in \mathbb{N}}$ with $\deg P_0 = 0$,
$\deg P_{t+1} \le 1 + \max_{i \le t} \deg P_i$, $P_t(0) = 1$, and
$x_t - x_\star = P_t(H)(x_0 - x_\star)$ for all $t \in \mathbb{N}$. -/
theorem isFirstOrderIterateSeq_iff_exists_polySeq {H : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} :
    IsFirstOrderIterateSeq H xStar x ↔
      ∃ P : ℕ → ℝ[X], IsStepwiseResidualPolySeq P ∧
        ∀ t : ℕ, x t - xStar = (Polynomial.aeval H.toEuclideanLin (P t)) (x 0 - xStar) :=
  ⟨exists_polySeq_of_isFirstOrderIterateSeq, isFirstOrderIterateSeq_of_exists_polySeq⟩

/-- When the representing polynomials $(P_k)_{k \le t}$ have exact degree $\deg P_k = k$, the
gradient span $\mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\}$ coincides with the
order-$(t+1)$ Krylov subspace $\mathcal{K}_{t+1}(H, \nabla f(x_0))$. -/
theorem firstOrderSubspace_eq_krylovSubspace_of_exact_natDegree {H : Matrix ι ι ℝ}
    {xStar : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι} {P : ℕ → ℝ[X]} {t : ℕ}
    (hP : ∀ k ≤ t, (P k).natDegree = k ∧ (P k).eval 0 = 1 ∧
      x k - xStar = (Polynomial.aeval H.toEuclideanLin (P k)) (x 0 - xStar)) :
    firstOrderSubspace H xStar x (t + 1) =
      Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar (x 0)) (t + 1) := by
  have hsup : (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) = t := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i hi ↦ ?_
      have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [(hP i hit).1]
      exact hit
    · calc t = (P t).natDegree := (hP t (le_refl t)).1.symm
        _ ≤ (Finset.range (t + 1)).sup (fun i ↦ (P i).natDegree) :=
          Finset.le_sup (f := fun i ↦ (P i).natDegree)
            (Finset.mem_range.mpr (Nat.lt_succ_self t))
  have hspan : Submodule.span ℝ (Set.range fun i : Fin (t + 1) ↦ P i) =
      Polynomial.degreeLE ℝ t := by
    conv_rhs => rw [← hsup]
    refine span_poly_eq_degreeLE (t := t)
      (hP 0 (Nat.zero_le t)).1 (hP 0 (Nat.zero_le t)).2.1 fun s hs ↦ ?_
    have hs1 : s + 1 ≤ t := Nat.succ_le_of_lt hs
    rw [(hP (s + 1) hs1).1, Nat.add_comm 1]
    refine Nat.add_le_add_right ?_ 1
    calc s = (P s).natDegree := (hP s (le_of_lt hs)).1.symm
      _ ≤ (Finset.range (s + 1)).sup (fun i ↦ (P i).natDegree) :=
        Finset.le_sup (f := fun i ↦ (P i).natDegree)
          (Finset.mem_range.mpr (Nat.lt_succ_self s))
  rw [firstOrderSubspace_def, Module.End.krylovSubspace_eq_map_degreeLT,
    ← degreeLE_eq_degreeLT_succ, ← hspan, Submodule.map_span, ← Set.range_comp]
  congr 1
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  rw [Module.End.krylovEval_apply, quadMinGrad_def, (hP i.1 (Nat.lt_succ_iff.mp i.2)).2.2,
    toEuclideanLin_aeval_apply, aeval_apply_quadMinGrad_zero]

/-- Under the exact-degree condition $\deg P_k = k$ for $k \le t$, a point $y$ lies in the
affine subspace $x_0 + \mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\}$ if and only if
$y - x_\star = R(H)(x_0 - x_\star)$ for some residual polynomial
$R \in \mathcal{P}_{t+1}^{(1)}(\mathbb{R})$. -/
theorem mem_firstOrderSubspace_iff_exists_residualPoly {H : Matrix ι ι ℝ}
    {xStar : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι} {P : ℕ → ℝ[X]} {t : ℕ}
    (hP : ∀ k ≤ t, (P k).natDegree = k ∧ (P k).eval 0 = 1 ∧
      x k - xStar = (Polynomial.aeval H.toEuclideanLin (P k)) (x 0 - xStar))
    (y : EuclideanSpace ℝ ι) :
    y - x 0 ∈ firstOrderSubspace H xStar x (t + 1) ↔
      ∃ R ∈ Polynomial.residualPolySet ℝ (t + 1),
        y - xStar = (Polynomial.aeval H.toEuclideanLin R) (x 0 - xStar) := by
  rw [firstOrderSubspace_eq_krylovSubspace_of_exact_natDegree hP,
    Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  constructor
  · rintro ⟨Q, hQ, hyQ⟩
    refine ⟨1 - X * (-Q),
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨-Q, Submodule.neg_mem _ hQ, rfl⟩, ?_⟩
    rw [mul_neg, sub_neg_eq_add, Polynomial.aeval_add, Polynomial.aeval_one,
      LinearMap.add_apply, one_apply_eq_self, ← aeval_apply_quadMinGrad_zero, hyQ]
    abel
  · rintro ⟨R, hR, hyR⟩
    rcases Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hR with ⟨Q, hQ, rfl⟩
    refine ⟨-Q, Submodule.neg_mem _ hQ, ?_⟩
    rw [aeval_apply_quadMinGrad_zero, mul_neg, map_neg, LinearMap.neg_apply]
    rw [Polynomial.aeval_sub, Polynomial.aeval_one, LinearMap.sub_apply,
      one_apply_eq_self] at hyR
    calc -((Polynomial.aeval H.toEuclideanLin (X * Q)) (x 0 - xStar))
        = (y - xStar) - (x 0 - xStar) := by rw [hyR]; abel
      _ = y - x 0 := by abel

/-- If $\nabla f(x_t) = 0$, the first-order gradient span stagnates at step $t + 1$:
$\mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_t)\} =
\mathrm{span}\{\nabla f(x_0), \ldots, \nabla f(x_{t-1})\}$. -/
theorem firstOrderSubspace_succ_eq_self_of_quadMinGrad_eq_zero {H : Matrix ι ι ℝ}
    {xStar : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι} {t : ℕ}
    (ht : quadMinGrad H xStar (x t) = 0) :
    firstOrderSubspace H xStar x (t + 1) = firstOrderSubspace H xStar x t := by
  rw [firstOrderSubspace_def, firstOrderSubspace_def]
  have hrange : (Set.range fun i : Fin (t + 1) ↦ quadMinGrad H xStar (x i)) =
      insert (quadMinGrad H xStar (x t))
        (Set.range fun i : Fin t ↦ quadMinGrad H xStar (x i)) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact Or.inl rfl
      · intro j
        exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last t, rfl⟩
      · exact ⟨j.castSucc, rfl⟩
  rw [hrange, ht, Submodule.span_insert, Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq]

end KrylovAndPolynomialEquivalence

end Papers.arxiv_2210_06367
