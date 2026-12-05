module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Papers.arxiv_2203_13756.RolleZeros

/-!
# Hermite Interpolation Upper Bound for Functions with Convex Higher Derivatives

Formalizes under standard Lean axioms Lemma 3.1 of Borodachov (2023): given
$m \ge 1$, $\nu \in \{0, 1\}$, nodes $-1 \le t_0 < t_1 < \dots < t_m = 1$ (with $t_0 = -1$ if
$\nu = 0$ and $-1 < t_0$ if $\nu = 1$), and $g \in C([-1, 1])$ with $g^{(L)}$ convex on $(-1, 1)$
where $L = 2m - 2 + \nu$, there exists a unique Hermite interpolating polynomial
$q \in \mathbb{P}_{L+1}$ matching $g$ at $t_0, \dots, t_m$ and $g'$ at $t_1, \dots, t_{m-1}$ (and
at $t_0$ if $\nu = 1$), such that $q(t) \ge g(t)$ on $[-1, 1]$, with strict inequality off
$\{t_0, \dots, t_m\}$ whenever $g^{(L)}$ is strictly convex on $(-1, 1)$.

## Main declarations

* `Papers.arxiv_2203_13756.hermiteNodePoly`
* `Papers.arxiv_2203_13756.exists_hermiteInterp_poly`
* `Papers.arxiv_2203_13756.exists_hermiteInterp_ge`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Section 3, Lemma 3.1: `exists_hermiteInterp_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Polynomial Set

namespace Papers.arxiv_2203_13756

private lemma poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.aeval x := by
    ext x; simp [Polynomial.aeval_def]
  rw [h]
  exact (Polynomial.contDiff_aeval (𝕜 := ℝ) p ⊤).continuous

private lemma poly_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.aeval x := by
    ext x; simp [Polynomial.aeval_def]
  rw [h]
  exact Polynomial.contDiff_aeval (𝕜 := ℝ) p n

/-! ### 1. Hermite Nodal Polynomial and Existence of the Hermite Interpolant -/

/-- The nodal polynomial
$W(X) = (X - t_0)^{1 + \nu} (X - t_m) \prod_{j=1}^{m-1} (X - t_j)^2$
of degree $2m + \nu$ associated to nodes $t_0, \dots, t_m$ and $\nu \in \{0, 1\}$. -/
def hermiteNodePoly {m : ℕ} (ν : ℕ) (t : Fin (m + 1) → ℝ) : ℝ[X] :=
  (X - C (t 0)) ^ (1 + ν) * (X - C (t ⟨m, Nat.lt_succ_self m⟩)) *
    ∏ j : Fin (m - 1), (X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2

/-- Definitional unfolding of `hermiteNodePoly`. -/
theorem hermiteNodePoly_def {m : ℕ} (ν : ℕ) (t : Fin (m + 1) → ℝ) :
    hermiteNodePoly ν t =
      (X - C (t 0)) ^ (1 + ν) * (X - C (t ⟨m, Nat.lt_succ_self m⟩)) *
        ∏ j : Fin (m - 1), (X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2 := by
  rfl

/-- `hermiteNodePoly ν t` is monic. -/
theorem monic_hermiteNodePoly {m : ℕ} (ν : ℕ) (t : Fin (m + 1) → ℝ) :
    (hermiteNodePoly ν t).Monic := by
  rw [hermiteNodePoly_def]
  refine ((monic_X_sub_C _).pow _ |>.mul (monic_X_sub_C _)).mul ?_
  exact monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C _).pow 2

/-- For $m \ge 1$, `hermiteNodePoly ν t` has degree $2m + \nu$. -/
theorem natDegree_hermiteNodePoly {m : ℕ} (hm : 1 ≤ m) (ν : ℕ) (t : Fin (m + 1) → ℝ) :
    (hermiteNodePoly ν t).natDegree = 2 * m + ν := by
  rw [hermiteNodePoly_def]
  have h1 : ((X - C (t 0)) ^ (1 + ν) * (X - C (t ⟨m, Nat.lt_succ_self m⟩))).Monic :=
    ((monic_X_sub_C _).pow _).mul (monic_X_sub_C _)
  have h2 : (∏ j : Fin (m - 1), (X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C _).pow 2
  rw [Monic.natDegree_mul h1 h2,
    Monic.natDegree_mul ((monic_X_sub_C _).pow _) (monic_X_sub_C _),
    (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C,
    natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C _).pow 2]
  have hdeg_j : ∀ j : Fin (m - 1),
      ((X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2).natDegree = 2 := by
    intro j
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]
  rw [Finset.sum_congr rfl fun j _ ↦ hdeg_j j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- For $x \in [-1, 1] \setminus \{t_0, \dots, t_m\}$ with $t_m = 1$ and $t_0 = -1$ (if $\nu = 0$)
or $-1 < t_0$ (if $\nu = 1$), `hermiteNodePoly ν t` evaluates to a strictly negative number. -/
theorem eval_hermiteNodePoly_neg {m ν : ℕ} (hm : 1 ≤ m) (hν : ν ≤ 1)
    {t : Fin (m + 1) → ℝ} (ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1)
    (ht_first : (ν = 0 → t 0 = -1) ∧ (ν = 1 → -1 < t 0))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx_not : x ∉ range t) :
    (hermiteNodePoly ν t).eval x < 0 := by
  rw [hermiteNodePoly_def, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    eval_sub, eval_X, eval_C, eval_prod]
  have hx_ne : ∀ i : Fin (m + 1), x ≠ t i := fun i h ↦ hx_not ⟨i, h.symm⟩
  have hfirst_pos : 0 < (x - t 0) ^ (1 + ν) := by
    rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
    · have ht0 : t 0 = -1 := ht_first.1 rfl
      have hne0 : x ≠ t 0 := hx_ne 0
      rw [ht0] at hne0 ⊢
      exact pow_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hne0))) (1 + 0)
    · rw [show 1 + 1 = 2 by rfl]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hx_ne 0))
  have hlast_neg : x - t ⟨m, Nat.lt_succ_self m⟩ < 0 := by
    have hne_last : x ≠ t ⟨m, Nat.lt_succ_self m⟩ := hx_ne ⟨m, Nat.lt_succ_self m⟩
    rw [ht_last] at hne_last ⊢
    exact sub_neg.mpr (lt_of_le_of_ne hx.2 hne_last)
  have hprod_pos : 0 < ∏ j : Fin (m - 1), ((X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2).eval x := by
    refine Finset.prod_pos fun j _ ↦ ?_
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hx_ne ⟨j.1 + 1, by omega⟩))
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfirst_pos hlast_neg) hprod_pos

private lemma X_sub_C_sq_dvd_of_eval_eq_zero {p : ℝ[X]} {a : ℝ}
    (hp0 : p.eval a = 0) (hpd0 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp0
  have hd : (derivative ((X - C a) * q)).eval a = 0 := hpd0
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr hd
  exact ⟨r, by ring⟩

private lemma isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  calc
    C ((b - a)⁻¹) * (X - C a) + -C ((b - a)⁻¹) * (X - C b)
      = C ((b - a)⁻¹ * (b - a)) := by
        rw [map_mul, map_sub]
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

/-- Existence of the unique Hermite interpolating polynomial $q \in \mathbb{R}[X]$ with
$\deg q \le 2m - 1 + \nu$ matching arbitrary prescribed values and interior derivatives. -/
theorem exists_hermiteInterp_poly {m ν : ℕ} (hm : 1 ≤ m) (hν : ν ≤ 1)
    {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t)
    (v : Fin (m + 1) → ℝ) (dv : Fin (m - 1) → ℝ) (dv0 : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 * m - 1 + ν ∧
      (∀ i : Fin (m + 1), q.eval (t i) = v i) ∧
      (∀ j : Fin (m - 1), (derivative q).eval (t ⟨j.1 + 1, by omega⟩) = dv j) ∧
      (ν = 1 → (derivative q).eval (t 0) = dv0) := by
  let N := 2 * m + ν
  let Cod := (Fin (m + 1) → ℝ) × (Fin (m - 1) → ℝ) × (Fin ν → ℝ)
  let Φ : degreeLT ℝ N →ₗ[ℝ] Cod :=
    { toFun := fun p ↦
        (fun i ↦ p.1.eval (t i),
         fun j ↦ (derivative p.1).eval (t ⟨j.1 + 1, by omega⟩),
         fun _ ↦ (derivative p.1).eval (t 0))
      map_add' := fun p q ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun _ ↦ ?_))
        · simp; rfl
        · simp; rfl
        · simp; rfl
      map_smul' := fun c p ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun _ ↦ ?_))
        · simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, eval_mul, eval_C]; rfl
        · simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, derivative_C_mul,
            eval_mul, eval_C]; rfl
        · simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, derivative_C_mul,
            eval_mul, eval_C]; rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ h0
    have hv0 : ∀ i : Fin (m + 1), p.eval (t i) = 0 := fun i ↦ congrFun (congrArg Prod.fst h0) i
    have hdvj0 : ∀ j : Fin (m - 1), (derivative p).eval (t ⟨j.1 + 1, by omega⟩) = 0 :=
      fun j ↦ congrFun (congrArg (fun x : Cod ↦ x.2.1) h0) j
    have hdv0_zero : ν = 1 → (derivative p).eval (t 0) = 0 := fun hν1 ↦
      congrFun (congrArg (fun x : Cod ↦ x.2.2) h0) ⟨0, by omega⟩
    have hdvd_W : hermiteNodePoly ν t ∣ p := by
      have hcop : ∀ i j : Fin (m + 1), i ≠ j → IsCoprime (X - C (t i)) (X - C (t j)) :=
        fun i j hij ↦ isCoprime_X_sub_C_of_ne (ht_mono.injective.ne hij)
      have hdvd0 : (X - C (t 0)) ^ (1 + ν) ∣ p := by
        rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
        · simpa using dvd_iff_isRoot.mpr (hv0 0)
        · exact X_sub_C_sq_dvd_of_eval_eq_zero (hv0 0) (hdv0_zero rfl)
      have hdvd_last : (X - C (t ⟨m, Nat.lt_succ_self m⟩)) ∣ p :=
        dvd_iff_isRoot.mpr (hv0 ⟨m, Nat.lt_succ_self m⟩)
      have hcop0_last :
          IsCoprime ((X - C (t 0)) ^ (1 + ν)) (X - C (t ⟨m, Nat.lt_succ_self m⟩)) :=
        (hcop 0 ⟨m, Nat.lt_succ_self m⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).pow_left
      have hdvd0_last : (X - C (t 0)) ^ (1 + ν) * (X - C (t ⟨m, Nat.lt_succ_self m⟩)) ∣ p :=
        hcop0_last.mul_dvd hdvd0 hdvd_last
      have hdvd_prod : (∏ j : Fin (m - 1), (X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2) ∣ p := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a _ b _ hab
          refine (hcop ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ ?_).pow
          intro h
          apply hab
          ext
          have := congrArg Fin.val h
          dsimp at this
          omega
        · intro j _
          exact X_sub_C_sq_dvd_of_eval_eq_zero (hv0 ⟨j.1 + 1, by omega⟩) (hdvj0 j)
      have hcop_all : IsCoprime
          ((X - C (t 0)) ^ (1 + ν) * (X - C (t ⟨m, Nat.lt_succ_self m⟩)))
          (∏ j : Fin (m - 1), (X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2) := by
        refine IsCoprime.prod_right fun j _ ↦ IsCoprime.mul_left ?_ ?_
        · refine ((hcop 0 ⟨j.1 + 1, by omega⟩ ?_).pow_left).pow_right
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        · refine (hcop ⟨m, Nat.lt_succ_self m⟩ ⟨j.1 + 1, by omega⟩ ?_).pow_right
          intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hermiteNodePoly_def]
      exact hcop_all.mul_dvd hdvd0_last hdvd_prod
    by_cases hp_ne : p = 0
    · exact Subtype.ext hp_ne
    · exfalso
      have hdeg_le : (hermiteNodePoly ν t).natDegree ≤ p.natDegree :=
        natDegree_le_of_dvd hdvd_W hp_ne
      rw [natDegree_hermiteNodePoly hm ν t] at hdeg_le
      have hp_lt : p.natDegree < N := by
        rw [mem_degreeLT, degree_eq_natDegree hp_ne] at hp
        exact Nat.cast_lt.mp hp
      dsimp [N] at hp_lt
      omega
  have : FiniteDimensional ℝ (degreeLT ℝ N) := Module.Finite.equiv (degreeLTEquiv ℝ N).symm
  have hfinrank : Module.finrank ℝ (degreeLT ℝ N) = Module.finrank ℝ Cod := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv ℝ N)]
    dsimp [Cod, N]
    rw [Module.finrank_prod, Module.finrank_prod]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  obtain ⟨⟨q, hq⟩, hq_eq⟩ := hsurj (v, dv, fun _ ↦ dv0)
  refine ⟨q, ?_, fun i ↦ congrFun (congrArg Prod.fst hq_eq) i,
    fun j ↦ congrFun (congrArg (fun x : Cod ↦ x.2.1) hq_eq) j,
    fun hν1 ↦ congrFun (congrArg (fun x : Cod ↦ x.2.2) hq_eq) ⟨0, by omega⟩⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [mem_degreeLT, degree_eq_natDegree hq0] at hq
    have hlt : q.natDegree < N := Nat.cast_lt.mp hq
    dsimp [N] at hlt
    omega

/-! ### 2. Polynomial Iterated Derivatives of Nodal and Interpolating Polynomials -/

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u ↦ p.eval u) x = (derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : iteratedDeriv k (fun u ↦ p.eval u) = fun u ↦ (derivative^[k] p).eval u :=
      funext ih
    rw [heq, Polynomial.deriv]

private lemma iteratedDeriv_hermiteNodePoly {m : ℕ} (hm : 1 ≤ m) (ν : ℕ) (t : Fin (m + 1) → ℝ) :
    ∃ α β : ℝ, ∀ u : ℝ,
      iteratedDeriv (2 * m - 2 + ν) (fun x ↦ (hermiteNodePoly ν t).eval x) u =
        (((2 * m + ν).factorial / 2 : ℕ) : ℝ) * u ^ 2 + α * u + β := by
  let L := 2 * m - 2 + ν
  let W := hermiteNodePoly ν t
  have hW_monic : W.Monic := monic_hermiteNodePoly ν t
  have hW_deg : W.natDegree = L + 2 := by
    have h := natDegree_hermiteNodePoly hm ν t
    dsimp [W, L]
    omega
  let D := derivative^[L] W
  have hD_deg : D.natDegree ≤ 2 := (natDegree_iterate_derivative W L).trans (by omega)
  refine ⟨D.coeff 1, D.coeff 0, fun u ↦ ?_⟩
  rw [iteratedDeriv_poly_eval]
  change D.eval u = _
  rw [eval_eq_sum_range' (by omega : D.natDegree < 3), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hcoeff2 : D.coeff 2 = (((2 * m + ν).factorial / 2 : ℕ) : ℝ) := by
    dsimp [D]
    rw [coeff_iterate_derivative, show 2 + L = W.natDegree by omega,
      coeff_natDegree, hW_monic.leadingCoeff, nsmul_eq_mul, mul_one]
    have hdesc : (W.natDegree).descFactorial L = (2 * m + ν).factorial / 2 := by
      rw [hW_deg, Nat.descFactorial_eq_div (by omega), show L + 2 - L = 2 by omega,
        show L + 2 = 2 * m + ν by dsimp [L]; omega]
      rfl
    rw [hdesc]
  simp only [pow_zero, pow_one, mul_one, hcoeff2]
  ring

private lemma iteratedDeriv_le_linear {q : ℝ[X]} {L : ℕ} (hq : q.natDegree ≤ L + 1) :
    ∃ γ δ : ℝ, ∀ u : ℝ, iteratedDeriv L (fun x ↦ q.eval x) u = γ * u + δ := by
  let D := derivative^[L] q
  have hD_deg : D.natDegree ≤ 1 := (natDegree_iterate_derivative q L).trans (by omega)
  refine ⟨D.coeff 1, D.coeff 0, fun u ↦ ?_⟩
  rw [iteratedDeriv_poly_eval]
  change D.eval u = _
  rw [eval_eq_sum_range' (by omega : D.natDegree < 2), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, pow_one, mul_one]
  ring

private lemma eval_hermiteNodePoly_node {m ν : ℕ} (hm : 1 ≤ m) (t : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) : (hermiteNodePoly ν t).eval (t i) = 0 := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    rw [hermiteNodePoly_def, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      sub_self, zero_pow (by omega), zero_mul, zero_mul]
  · by_cases him : i.1 = m
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      subst hi_eq
      rw [hermiteNodePoly_def, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, mul_zero, zero_mul]
    · let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, hermiteNodePoly_def, eval_mul, eval_mul, eval_prod]
      have hmem_j :
          ((X - C (t ⟨j.1 + 1, by omega⟩)) ^ 2).eval (t ⟨j.1 + 1, by omega⟩) = 0 := by simp
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hmem_j, mul_zero]

private lemma derivative_hermiteNodePoly_eval_interior {m ν : ℕ} (t : Fin (m + 1) → ℝ) :
    (∀ j : Fin (m - 1),
      (derivative (hermiteNodePoly ν t)).eval (t ⟨j.1 + 1, by omega⟩) = 0) ∧
    (ν = 1 → (derivative (hermiteNodePoly ν t)).eval (t 0) = 0) := by
  constructor
  · intro j
    let a := t ⟨j.1 + 1, by omega⟩
    have hdvd : (X - C a) ^ 2 ∣ hermiteNodePoly ν t := by
      rw [hermiteNodePoly_def]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp [a]
  · intro hν1
    have hdvd : (X - C (t 0)) ^ 2 ∣ hermiteNodePoly ν t := by
      rw [hermiteNodePoly_def, hν1, show 1 + 1 = 2 by rfl]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp

/-! ### 3. Hermite Interpolation Upper Bound -/

private lemma hermite_base_case_L_zero {t : Fin 2 → ℝ}
    (ht0 : t 0 = -1) (ht1 : t 1 = 1)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) g) :
    ∃ q : ℝ[X], q.natDegree ≤ 1 ∧
      (∀ i : Fin 2, q.eval (t i) = g (t i)) ∧
      (∀ j : Fin (1 - 1), (derivative q).eval (t ⟨j.1 + 1, by omega⟩) =
        deriv g (t ⟨j.1 + 1, by omega⟩)) ∧
      ((0 : ℕ) = 1 → (derivative q).eval (t 0) = deriv g (t 0)) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, g x ≤ q.eval x) ∧
      (StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) g →
        ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ range t → g x < q.eval x) := by
  let q : ℝ[X] := C ((g (-1) + g 1) / 2) + C ((g 1 - g (-1)) / 2) * X
  have hq_eval : ∀ u : ℝ, q.eval u = ((1 - u) * g (-1) + (u + 1) * g 1) / 2 := by
    intro u; simp [q]; ring
  have hq_deg : q.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  obtain ⟨hchord_le, hchord_lt⟩ := convexOn_chord_majorant_Icc hg_cont hg_conv
  refine ⟨q, hq_deg, ?_, fun j ↦ Fin.elim0 j, fun h ↦ by omega,
    fun x hx ↦ by rw [hq_eval]; exact hchord_le x hx, ?_⟩
  · intro i
    fin_cases i
    · change q.eval (t 0) = g (t 0); rw [ht0, hq_eval]; ring
    · change q.eval (t 1) = g (t 1); rw [ht1, hq_eval]; ring
  · intro hsconv x hx hx_not
    have hxm1 : x ≠ -1 := fun h ↦ hx_not ⟨0, by rw [ht0, h]⟩
    have hx1 : x ≠ 1 := fun h ↦ hx_not ⟨1, by rw [ht1, h]⟩
    rw [hq_eval]
    exact hchord_lt hsconv x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩

/-- **Hermite Interpolation Upper Bound**:
Given $m \ge 1$, $\nu \in \{0, 1\}$, nodes $-1 \le t_0 < t_1 < \dots < t_m = 1$ with $t_0 = -1$
if $\nu = 0$ and $-1 < t_0$ if $\nu = 1$, and $g : \mathbb{R} \to \mathbb{R}$ continuous on
$[-1, 1]$ and $L$-times continuously differentiable on $(-1, 1)$ ($L = 2m - 2 + \nu$) with
$g^{(L)}$ convex on $(-1, 1)$, there exists a polynomial $q \in \mathbb{R}[X]$ of degree at most
$L + 1$ matching $g$ at all nodes $t_0, \dots, t_m$ and $g'$ at the interior nodes
$t_1, \dots, t_{m-1}$ (and at $t_0$ if $\nu = 1$), such that $q(t) \ge g(t)$ for all
$t \in [-1, 1]$, with strict inequality off $\{t_0, \dots, t_m\}$ whenever $g^{(L)}$ is strictly
convex on $(-1, 1)$. -/
theorem exists_hermiteInterp_ge {m ν : ℕ} (hm : 1 ≤ m) (hν : ν ≤ 1)
    {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t)
    (ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1)
    (ht_first : (ν = 0 → t 0 = -1) ∧ (ν = 1 → -1 < t 0))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_cd : ContDiffOn ℝ (2 * m - 2 + ν) g (Ioo (-1 : ℝ) 1))
    (hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv (2 * m - 2 + ν) g)) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 * m - 1 + ν ∧
      (∀ i : Fin (m + 1), q.eval (t i) = g (t i)) ∧
      (∀ j : Fin (m - 1), (derivative q).eval (t ⟨j.1 + 1, by omega⟩) =
        deriv g (t ⟨j.1 + 1, by omega⟩)) ∧
      (ν = 1 → (derivative q).eval (t 0) = deriv g (t 0)) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, g x ≤ q.eval x) ∧
      (StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv (2 * m - 2 + ν) g) →
        ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ range t → g x < q.eval x) := by
  by_cases hL0 : 2 * m - 2 + ν = 0
  · have hm1 : m = 1 := by omega
    have hν0 : ν = 0 := by omega
    subst hm1 hν0
    have hg_conv0 : ConvexOn ℝ (Ioo (-1 : ℝ) 1) g := by simpa [iteratedDeriv_zero] using hg_conv
    obtain ⟨q, hq_deg, hq_val, hq_d1, hq_d0, hq_le, hq_lt⟩ :=
      hermite_base_case_L_zero (ht_first.1 rfl) ht_last hg_cont hg_conv0
    refine ⟨q, hq_deg, hq_val, hq_d1, hq_d0, hq_le, fun hsconv x hx hx_not ↦ ?_⟩
    exact hq_lt (by simpa [iteratedDeriv_zero] using hsconv) x hx hx_not
  · let L := 2 * m - 2 + ν
    have hL_pos : 1 ≤ L := by dsimp [L]; omega
    obtain ⟨q, hq_deg, hq_val, hq_d1, hq_d0⟩ :=
      exists_hermiteInterp_poly hm hν ht_mono
        (fun i ↦ g (t i)) (fun j ↦ deriv g (t ⟨j.1 + 1, by omega⟩)) (deriv g (t 0))
    refine ⟨q, hq_deg, hq_val, hq_d1, hq_d0, ?_⟩
    have hpoint : ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ range t →
        g x ≤ q.eval x ∧
          (StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv L g) → g x < q.eval x) := by
      intro x hx hx_not
      let W := hermiteNodePoly ν t
      have hW_neg : W.eval x < 0 := eval_hermiteNodePoly_neg hm hν ht_last ht_first hx hx_not
      let b := (g x - q.eval x) / W.eval x
      let h : ℝ[X] := q + C b * W
      have hh_x : h.eval x = g x := by
        dsimp [h, b]
        simp only [eval_add, eval_mul, eval_C]
        rw [div_mul_cancel₀ _ hW_neg.ne]
        ring
      have hh_val : ∀ i : Fin (m + 1), h.eval (t i) = g (t i) := fun i ↦ by
        dsimp [h]; simp [hq_val i, W, eval_hermiteNodePoly_node hm t i]
      have hdW := derivative_hermiteNodePoly_eval_interior (ν := ν) t
      have hh_d1 : ∀ j : Fin (m - 1),
          (derivative h).eval (t ⟨j.1 + 1, by omega⟩) = deriv g (t ⟨j.1 + 1, by omega⟩) := by
        intro j
        dsimp [h, W]
        rw [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, hq_d1 j, hdW.1 j,
          mul_zero, add_zero]
      have hh_d0 : ν = 1 → (derivative h).eval (t 0) = deriv g (t 0) := fun hν1 ↦ by
        dsimp [h, W]
        rw [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, hq_d0 hν1, hdW.2 hν1,
          mul_zero, add_zero]
      let τ : ℝ → ℝ := fun u ↦ g u - h.eval u
      have hτ_cont : ContinuousOn τ (Icc (-1 : ℝ) 1) :=
        hg_cont.sub (poly_continuous h).continuousOn
      have hτ_cd : ContDiffOn ℝ (2 * m - 2 + ν) τ (Ioo (-1 : ℝ) 1) :=
        hg_cd.sub (poly_contDiff h _).contDiffOn
      have hL_ne : (2 * (m : WithTop ℕ∞) - 2 + ν) ≠ 0 := by
        have hcast : ((L : ℕ) : WithTop ℕ∞) = 2 * (m : WithTop ℕ∞) - 2 + ν := by
          rcases m with _ | m
          · omega
          · simp [L, Nat.mul_succ]; norm_cast
        rw [← hcast]
        exact_mod_cast (by dsimp [L]; omega : L ≠ 0)
      have hderiv_τ : ∀ v ∈ Ioo (-1 : ℝ) 1, deriv τ v = deriv g v - (derivative h).eval v := by
        intro v hv
        have hdiff_g : DifferentiableAt ℝ g v :=
          (hg_cd.differentiableOn hL_ne).differentiableAt (isOpen_Ioo.mem_nhds hv)
        change deriv (fun y ↦ g y - h.eval y) v = _
        rw [deriv_fun_sub hdiff_g h.differentiableAt, Polynomial.deriv]
      have ht_Ioo := hermite_interior_node_mem_Ioo hm hν ht_mono ht_last ht_first
      obtain ⟨a₀, b₀, c₀, ha₀_Ioo, _, hc₀_Ioo, ha₀b₀, hb₀c₀, ha₀_0, hb₀_0, hc₀_0⟩ :=
        exists_three_zeros_iteratedDeriv_of_hermite_zeros hm hν hL_pos ht_mono ht_last ht_first
          hx hx_not hτ_cont hτ_cd
          (by dsimp [τ]; linarith [hh_x])
          (fun i ↦ by dsimp [τ]; linarith [hh_val i])
          (fun j ↦ by rw [hderiv_τ _ (ht_Ioo.1 j)]; linarith [hh_d1 j])
          (fun hν1 ↦ by rw [hderiv_τ _ (ht_Ioo.2 hν1)]; linarith [hh_d0 hν1])
      obtain ⟨α, β, hW_id⟩ := iteratedDeriv_hermiteNodePoly hm ν t
      obtain ⟨γ, δ, hq_id⟩ :=
        iteratedDeriv_le_linear (L := L) (hq_deg.trans (by dsimp [L]; omega))
      let A := (((2 * m + ν).factorial / 2 : ℕ) : ℝ) * b
      let B := α * b + γ
      let C₀ := β * b + δ
      have hh_quad : ∀ u : ℝ,
          iteratedDeriv L (fun y ↦ h.eval y) u = A * u ^ 2 + B * u + C₀ := by
        intro u
        have hh_fn : (fun y : ℝ ↦ h.eval y) = fun y : ℝ ↦ q.eval y + b • W.eval y := by
          ext y; simp [h]
        have hadd := iteratedDeriv_fun_add (poly_contDiff q L).contDiffAt
          ((poly_contDiff W L).contDiffAt.const_smul b) (x := u)
        rw [hh_fn, hadd, iteratedDeriv_fun_const_smul_field, hW_id u, hq_id u]
        dsimp [A, B, C₀]
        ring
      have hg_quad : ∀ u ∈ Ioo (-1 : ℝ) 1, iteratedDeriv L τ u = 0 →
          iteratedDeriv L g u = A * u ^ 2 + B * u + C₀ := by
        intro u hu h0
        have hτ_fn : τ = g - (fun y : ℝ ↦ h.eval y) := rfl
        rw [hτ_fn, iteratedDeriv_sub
          (ContDiffOn.contDiffAt hg_cd (isOpen_Ioo.mem_nhds hu))
          (poly_contDiff h _).contDiffAt] at h0
        linarith [hh_quad u]
      have hb₀_Ioo : b₀ ∈ Ioo (-1 : ℝ) 1 := ⟨ha₀_Ioo.1.trans ha₀b₀, hb₀c₀.trans hc₀_Ioo.2⟩
      obtain ⟨hA_nonneg, hA_pos⟩ := three_point_convex_quadratic hg_conv ha₀_Ioo hc₀_Ioo
        ha₀b₀ hb₀c₀ (hg_quad a₀ ha₀_Ioo ha₀_0) (hg_quad b₀ hb₀_Ioo hb₀_0)
        (hg_quad c₀ hc₀_Ioo hc₀_0)
      have hfact_pos : (0 : ℝ) < (((2 * m + ν).factorial / 2 : ℕ) : ℝ) := by
        have h2 : 2 ≤ (2 * m + ν).factorial :=
          Nat.le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
        exact Nat.cast_pos.mpr (by omega)
      have hb_nonneg : 0 ≤ b := nonneg_of_mul_nonneg_right hA_nonneg hfact_pos
      refine ⟨?_, fun hsconv ↦ ?_⟩
      · have hmul : b * W.eval x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_nonneg hW_neg.le
        linarith [show g x = q.eval x + b * W.eval x by
          dsimp [b]; rw [div_mul_cancel₀ _ hW_neg.ne]; ring]
      · have hb_pos : 0 < b := pos_of_mul_pos_right (hA_pos hsconv) hfact_pos.le
        have hmul : b * W.eval x < 0 := mul_neg_of_pos_of_neg hb_pos hW_neg
        linarith [show g x = q.eval x + b * W.eval x by
          dsimp [b]; rw [div_mul_cancel₀ _ hW_neg.ne]; ring]
    refine ⟨fun x hx ↦ ?_, fun hsconv x hx hx_not ↦ (hpoint x hx hx_not).2 hsconv⟩
    by_cases hx_in : x ∈ range t
    · obtain ⟨i, rfl⟩ := hx_in
      rw [hq_val i]
    · exact (hpoint x hx hx_in).1

end Papers.arxiv_2203_13756

end
