module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2212_09269.FirstDerivative

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Algorithmic Reduction for Higher Time Derivatives of Tsallis and Shannon Entropy

Section 3 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis
entropy"* (`arXiv:2212.09269v1`): one-dimensional Faà di Bruno formula, log-derivative coordinates,
differential operators and general integration by parts, higher time-derivative reduction, and the
Xia–Yang positive semidefiniteness criterion.

## Main declarations

* `faaDiBruno_orderedFinpartition`, `faaDiBrunoPartitions`, `mem_faaDiBrunoPartitions`,
  `faaDiBruno_1d`
* `logDerivCoord`, `hasDerivAt_logDerivCoord`, `hasDerivAt_iteratedDeriv_heatSolution_two_mul`,
  `hasDerivAt_logDerivCoord_heatSolution_two_mul`
* `dtHatOp`, `ibpOp`, `ibpMonomial`, `integral_rpow_mul_ibpOp_eq_zero`,
  `integral_rpow_mul_ibpOp_ibpMonomial_eq_zero`
* `iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp`, `iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp`
* `posSemidef_tfae_xiaYang`

## Source correspondence (`arXiv:2212.09269v1`)

* `\thlabel{thm: Faa di Bruno's formula use to find general formula for S0}` (`main.tex:577-596`):
  `faaDiBruno_1d`.
* `\thlabel{lem: general formula for ibp in algorithm}` (`main.tex:730-750`) and Algorithm Steps
  (1)–(6) (`main.tex:798-913`): `integral_rpow_mul_ibpOp_ibpMonomial_eq_zero`,
  `iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp`, `iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp`.
* `\thlabel{thm: positive semi-definite <=>eigenvalues>=0}` (`main.tex:929-939`):
  `posSemidef_tfae_xiaYang`.

## Formalization Notes

For `α ∈ (0, 1)` and `α = 1`, integrability of `u^α P(ξ)` requires `HasAlphaHeatDecay α g`
(power moment for `0 < α < 1`, polylogarithmic moments for `α = 1`, automatic for `α > 1`); see
`README.md#formalization-notes`.
-/
@[expose] public section
namespace Papers.arxiv_2212_09269
open Filter MeasureTheory Real Set
open scoped ContDiff Matrix Topology
noncomputable section
section FaaDiBruno

/-- One-dimensional Faà di Bruno formula expressed as a sum over `OrderedFinpartition m`. -/
theorem faaDiBruno_orderedFinpartition {m : ℕ} {g f : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ (m : ℕ∞ω) g (f t)) (hf : ContDiffAt ℝ (m : ℕ∞ω) f t) :
    iteratedDeriv m (g ∘ f) t = ∑ c : OrderedFinpartition m,
      iteratedDeriv c.length g (f t) * ∏ j, iteratedDeriv (c.partSize j) f t :=
  iteratedDeriv_comp_eq_sum_orderedFinpartition hg hf le_rfl
/-- Multiplicity tuples `b : ℕ →₀ ℕ` supported in `Finset.Icc 1 m` with `∑ j, j * b j = m`. -/
def faaDiBrunoPartitions (m : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.univ.filter fun c : Fin m → Fin (m + 1) ↦ ∑ i, (i.1 + 1) * (c i).1 = m).image
    fun c ↦ ∑ i, Finsupp.single (i.1 + 1) (c i).1
private lemma sum_single_apply {m : ℕ} (c : Fin m → Fin (m + 1)) (j : ℕ) :
    (∑ i : Fin m, Finsupp.single (i.1 + 1) (c i).1) j =
      if h : 1 ≤ j ∧ j ≤ m then (c ⟨j - 1, by omega⟩).1 else 0 := by
  rw [Finsupp.finsetSum_apply]; split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hj.1]
    · exact fun i _ hne ↦ Finsupp.single_eq_of_ne (fun h ↦ hne (Fin.ext (by dsimp; omega)))
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by omega)
private lemma sum_Icc_eq_sum_fin {m : ℕ} (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i : Fin m, f (i.1 + 1) :=
  Finset.sum_bij (fun j hj ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ h ↦ by
      have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])
/-- Membership characterization for `faaDiBrunoPartitions m`. -/
@[simp] theorem mem_faaDiBrunoPartitions {m : ℕ} {b : ℕ →₀ ℕ} :
    b ∈ faaDiBrunoPartitions m ↔ b.support ⊆ Finset.Icc 1 m ∧ b.sum (· * ·) = m := by
  classical
  rw [faaDiBrunoPartitions, Finset.mem_image]; constructor
  · rintro ⟨c, hc, rfl⟩; rw [Finset.mem_filter] at hc
    have hsupp : (∑ i : Fin m, Finsupp.single (i.1 + 1) (c i).1).support ⊆ Finset.Icc 1 m := by
      intro j hj; rw [Finsupp.mem_support_iff, sum_single_apply] at hj
      split_ifs at hj with h
      · exact Finset.mem_Icc.mpr h
      · exact absurd rfl hj
    refine ⟨hsupp, ?_⟩
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), sum_Icc_eq_sum_fin]
    simpa [sum_single_apply] using hc.2
  · rintro ⟨hsupp, hsum⟩
    have hbd : ∀ i : Fin m, b (i.1 + 1) < m + 1 := fun i ↦ by
      by_cases hi : b (i.1 + 1) = 0
      · simp [hi]
      · have h1 : b (i.1 + 1) ≤ (i.1 + 1) * b (i.1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
        have h2 := Finset.single_le_sum (f := fun j ↦ j * b j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
        change _ ≤ b.sum (· * ·) at h2; omega
    refine ⟨fun i ↦ ⟨b (i.1 + 1), hbd i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), sum_Icc_eq_sum_fin] at hsum
    · ext j; rw [sum_single_apply]; split_ifs with hj
      · simp [Nat.sub_add_cancel hj.1]
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (Finset.mem_Icc.mp (hsupp h))).symm
private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {φ : ℝ → ℝ} {n k : ℕ} {x : ℝ}
    (hφ : ContDiffAt ℝ (n : ℕ∞ω) φ x) (hkn : k < n) :
    HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_eq_equiv_comp]
  exact (((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt).comp x
    (hφ.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hkn))).hasDerivAt
private lemma faaDiBruno_prod_factorial_ne_zero (b : ℕ →₀ ℕ) :
    (b.prod fun _ k ↦ (k.factorial : ℝ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
private lemma finsupp_sub_add_single {b : ℕ →₀ ℕ} {r : ℕ} (hbr : 1 ≤ b r) :
    (b - Finsupp.single r 1) + Finsupp.single r 1 = b := by
  ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply]; split_ifs with h <;> [(subst h; omega); rfl]
private lemma finsupp_sum_mul_add_single (u : ℕ →₀ ℕ) (r : ℕ) :
    (u + Finsupp.single r 1).sum (· * ·) = u.sum (· * ·) + r := by
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
    Finsupp.sum_single_index (by simp), mul_one]
private lemma mem_faaDiBrunoPartitions_of_ge {n : ℕ} {u : ℕ →₀ ℕ}
    (hge : ∀ k ∈ u.support, 1 ≤ k) (hsum : u.sum (· * ·) = n) : u ∈ faaDiBrunoPartitions n :=
  mem_faaDiBrunoPartitions.mpr ⟨fun k hk ↦ Finset.mem_Icc.mpr ⟨hge k hk,
    (Nat.le_mul_of_pos_right k (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))).trans
      ((Finset.single_le_sum (f := fun j ↦ j * u j) (fun _ _ ↦ Nat.zero_le _) hk).trans_eq hsum)⟩,
    hsum⟩
private lemma faaDiBruno_step_mem_zero {m : ℕ} {b : ℕ →₀ ℕ} (hb : b ∈ faaDiBrunoPartitions m) :
    b + Finsupp.single 1 1 ∈ faaDiBrunoPartitions (m + 1) := by
  rw [mem_faaDiBrunoPartitions] at hb
  refine mem_faaDiBrunoPartitions_of_ge (fun k hk ↦ ?_) (by rw [finsupp_sum_mul_add_single, hb.2])
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk1 | hk2
  · exact (Finset.mem_Icc.mp (hb.1 hk1)).1
  · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hk2); omega
private lemma faaDiBruno_replace_mem {n m r s : ℕ} {b : ℕ →₀ ℕ}
    (hb : b ∈ faaDiBrunoPartitions n) (hr : r ∈ b.support) (hs : 1 ≤ s) (heq : n + s = m + r) :
    b - Finsupp.single r 1 + Finsupp.single s 1 ∈ faaDiBrunoPartitions m := by
  rw [mem_faaDiBrunoPartitions] at hb
  have h1 := congrArg (fun u : ℕ →₀ ℕ ↦ u.sum (· * ·))
    (finsupp_sub_add_single (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)))
  rw [hb.2, finsupp_sum_mul_add_single] at h1
  refine mem_faaDiBrunoPartitions_of_ge (fun k hk ↦ ?_) (by rw [finsupp_sum_mul_add_single]; omega)
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk1 | hk2
  · exact (Finset.mem_Icc.mp (hb.1 (Finsupp.support_tsub hk1))).1
  · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hk2); omega
private lemma faaDiBruno_sub_one_mem {m : ℕ} {b' : ℕ →₀ ℕ}
    (hb' : b' ∈ faaDiBrunoPartitions (m + 1)) (h1 : 1 ∈ b'.support) :
    b' - Finsupp.single 1 1 ∈ faaDiBrunoPartitions m := by
  rw [mem_faaDiBrunoPartitions] at hb'
  have hsum := congrArg (fun u : ℕ →₀ ℕ ↦ u.sum (· * ·))
    (finsupp_sub_add_single (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1)))
  rw [hb'.2, finsupp_sum_mul_add_single] at hsum
  exact mem_faaDiBrunoPartitions_of_ge
    (fun k hk ↦ (Finset.mem_Icc.mp (hb'.1 (Finsupp.support_tsub hk))).1) (by omega)
private lemma finsupp_replace_cancel (b : ℕ →₀ ℕ) {r s : ℕ} (hbr : 1 ≤ b r) :
    b - Finsupp.single r 1 + Finsupp.single s 1 - Finsupp.single s 1 + Finsupp.single r 1 = b := by
  ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply]
  by_cases hr : r = k <;> by_cases hs : s = k <;> simp [hr, hs] <;> [subst hr; subst hr] <;> omega
private lemma finsupp_prod_eq_mul_erase {F : ℕ → ℕ → ℝ} (hF0 : ∀ k, F k 0 = 1)
    (v : ℕ →₀ ℕ) (i : ℕ) : v.prod F = F i (v i) * ∏ k ∈ v.support.erase i, F k (v k) := by
  by_cases hi : i ∈ v.support
  · exact (Finset.mul_prod_erase v.support (fun k ↦ F k (v k)) hi).symm
  · rw [Finsupp.notMem_support_iff.mp hi, hF0 i, one_mul, Finset.erase_eq_of_notMem hi]; rfl
private lemma finsupp_prod_single_add_factorial (u : ℕ →₀ ℕ) (i : ℕ) :
    (u + Finsupp.single i 1).prod (fun _ k ↦ (k.factorial : ℝ)) =
      ((u i + 1 : ℕ) : ℝ) * u.prod (fun _ k ↦ (k.factorial : ℝ)) := by
  rw [finsupp_prod_eq_mul_erase (fun _ ↦ by simp) (u + Finsupp.single i 1) i,
    finsupp_prod_eq_mul_erase (fun _ ↦ by simp) u i]
  have hrest : ∏ k ∈ (u + Finsupp.single i (1 : ℕ)).support.erase i,
      (((u + Finsupp.single i (1 : ℕ)) k).factorial : ℝ) =
      ∏ k ∈ u.support.erase i, ((u k).factorial : ℝ) := by
    rw [show (u + Finsupp.single i (1 : ℕ)).support.erase i = u.support.erase i by
      ext k; by_cases hki : k = i <;> simp [hki]]
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest, show ((u + Finsupp.single i (1 : ℕ)) : ℕ →₀ ℕ) i = u i + 1 by simp,
    Nat.factorial_succ, Nat.cast_mul]; ring
private lemma faaDiBruno_term_step_zero {m : ℕ} {g f : ℝ → ℝ} {t : ℝ} (b : ℕ →₀ ℕ) :
    let b' := b + Finsupp.single 1 1; let φ : ℕ → ℝ := fun j ↦ iteratedDeriv j f t / j.factorial
    ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
        (iteratedDeriv (b.sum (fun _ k ↦ k) + 1) g (f t) * φ 1) * (b.prod fun j k ↦ (φ j) ^ k) =
      ((1 : ℝ) * (b' 1 : ℝ)) * (((m.factorial : ℝ) / (b'.prod fun _ k ↦ (k.factorial : ℝ))) *
        iteratedDeriv (b'.sum fun _ k ↦ k) g (f t) * (b'.prod fun j k ↦ (φ j) ^ k)) := by
  intro b' φ
  rw [show b'.sum (fun _ k ↦ k) = b.sum (fun _ k ↦ k) + 1 by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl],
    show b'.prod (fun j k ↦ (φ j) ^ k) = φ 1 * b.prod (fun j k ↦ (φ j) ^ k) by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun j k ↦ (φ j) ^ k) (pow_zero _), pow_one, mul_comm],
    show b'.prod (fun _ k ↦ (k.factorial : ℝ)) =
      (b' 1 : ℝ) * b.prod (fun _ k ↦ (k.factorial : ℝ)) by
        simpa [b'] using finsupp_prod_single_add_factorial b 1]
  field_simp [faaDiBruno_prod_factorial_ne_zero b, faaDiBruno_prod_factorial_ne_zero b',
    (Nat.cast_ne_zero.mpr (by simp [b']) : (b' 1 : ℝ) ≠ 0)]
private lemma faaDiBruno_term_step_succ {m j : ℕ} {g f : ℝ → ℝ} {t : ℝ}
    {b : ℕ →₀ ℕ} (hj : j ∈ b.support) :
    let b' := b - Finsupp.single j 1 + Finsupp.single (j + 1) 1
    let φ : ℕ → ℝ := fun i ↦ iteratedDeriv i f t / (i.factorial : ℝ)
    ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
        iteratedDeriv (b.sum fun _ k ↦ k) g (f t) *
        ((∏ i ∈ b.support.erase j, (φ i) ^ (b i)) * ((b j : ℝ) * (φ j) ^ (b j - 1) *
          (iteratedDeriv (j + 1) f t / (j.factorial : ℝ)))) =
      ((j + 1 : ℝ) * (b' (j + 1) : ℝ)) *
        (((m.factorial : ℝ) / (b'.prod fun _ k ↦ (k.factorial : ℝ))) *
          iteratedDeriv (b'.sum fun _ k ↦ k) g (f t) * (b'.prod fun i k ↦ (φ i) ^ k)) := by
  intro b' φ; let u := b - Finsupp.single j 1
  have hbj : 1 ≤ b j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hb_eq : b = u + Finsupp.single j 1 := (finsupp_sub_add_single hbj).symm
  have hsum : b'.sum (fun _ k ↦ k) = b.sum (fun _ k ↦ k) := by
    rw [show b' = u + Finsupp.single (j + 1) 1 from rfl, hb_eq,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hu_prod : u.prod (fun i k ↦ (φ i) ^ k) =
      (∏ i ∈ b.support.erase j, (φ i) ^ (b i)) * (φ j) ^ (b j - 1) := by
    rw [finsupp_prod_eq_mul_erase (fun _ ↦ pow_zero _) u j, show u j = b j - 1 by simp [u],
      show u.support.erase j = b.support.erase j by ext k; by_cases h : k = j <;> simp [u, h],
      mul_comm]
    congr 1; exact Finset.prod_congr rfl fun k hk ↦ by simp [u, (Finset.mem_erase.mp hk).1]
  have hb'_prod : b'.prod (fun i k ↦ (φ i) ^ k) = u.prod (fun i k ↦ (φ i) ^ k) * φ (j + 1) := by
    change (u + Finsupp.single (j + 1) 1).prod (fun i k ↦ (φ i) ^ k) = _
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun i k ↦ (φ i) ^ k) (pow_zero _), pow_one]
  have hderiv_j1 : iteratedDeriv (j + 1) f t / (j.factorial : ℝ) = (j + 1 : ℝ) * φ (j + 1) := by
    dsimp only [φ]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
  have hdiv : (b j : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ)) =
      (b' (j + 1) : ℝ) / (b'.prod fun _ k ↦ (k.factorial : ℝ)) := by
    refine (div_eq_div_iff (faaDiBruno_prod_factorial_ne_zero b)
      (faaDiBruno_prod_factorial_ne_zero b')).mpr ?_
    have h1 := finsupp_prod_single_add_factorial u j
    have h2 := finsupp_prod_single_add_factorial u (j + 1)
    rw [← hb_eq, show u j + 1 = b j by simp [u]; omega] at h1
    rw [show u + Finsupp.single (j + 1) 1 = b' from rfl,
      show u (j + 1) + 1 = b' (j + 1) by simp [b', u]] at h2; rw [h1, h2]; ring
  rw [show (∏ i ∈ b.support.erase j, (φ i) ^ (b i)) * ((b j : ℝ) * (φ j) ^ (b j - 1) *
        (iteratedDeriv (j + 1) f t / (j.factorial : ℝ))) =
      (b j : ℝ) * (j + 1 : ℝ) * b'.prod fun i k ↦ (φ i) ^ k by
        rw [hderiv_j1, hb'_prod, hu_prod]; ring, hsum]
  linear_combination (j + 1 : ℝ) * (m.factorial : ℝ) *
    iteratedDeriv (b.sum fun _ k ↦ k) g (f t) * (b'.prod fun i k ↦ (φ i) ^ k) * hdiv
/-- **One-dimensional Faà di Bruno formula**: explicit multiplicity-tuple form of the `m`-th
derivative of `g ∘ f` at `t`. -/
theorem faaDiBruno_1d {m : ℕ} {g f : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ (m : ℕ∞ω) g (f t)) (hf : ContDiffAt ℝ (m : ℕ∞ω) f t) :
    iteratedDeriv m (g ∘ f) t =
      ∑ b ∈ faaDiBrunoPartitions m, ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
        iteratedDeriv (b.sum fun _ k ↦ k) g (f t) *
        (b.prod fun j k ↦ (iteratedDeriv j f t / (j.factorial : ℝ)) ^ k) := by
  classical
  induction m generalizing t with
  | zero =>
    have h0 : faaDiBrunoPartitions 0 = {0} := by
      ext b; simp only [mem_faaDiBrunoPartitions, Order.lt_one_iff, Finset.Icc_eq_empty_of_lt,
        Finset.subset_empty, Finsupp.support_eq_empty, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; simp
    simp [h0]
  | succ m ih =>
    have heq_ev : iteratedDeriv m (g ∘ f) =ᶠ[𝓝 t] fun s ↦ ∑ b ∈ faaDiBrunoPartitions m,
        ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
          iteratedDeriv (b.sum fun _ k ↦ k) g (f s) *
          (b.prod fun j k ↦ (iteratedDeriv j f s / (j.factorial : ℝ)) ^ k) := by
      filter_upwards [hf.continuousAt.eventually (hg.eventually (by simp)),
        hf.eventually (by simp)] with s hgs hfs
      exact ih (hgs.of_le (by exact_mod_cast Nat.le_succ m))
        (hfs.of_le (by exact_mod_cast Nat.le_succ m))
    rw [iteratedDeriv_succ, heq_ev.deriv_eq]
    let φ : ℝ → ℕ → ℝ := fun s j ↦ iteratedDeriv j f s / (j.factorial : ℝ)
    let term : (ℕ →₀ ℕ) → ℝ := fun b' ↦
      ((m.factorial : ℝ) / (b'.prod fun _ k ↦ (k.factorial : ℝ))) *
        iteratedDeriv (b'.sum fun _ k ↦ k) g (f t) * (b'.prod fun j k ↦ (φ t j) ^ k)
    let step : (ℕ →₀ ℕ) → ℕ → ℕ →₀ ℕ := fun b i ↦
      if i = 0 then b + Finsupp.single 1 1 else b - Finsupp.single i 1 + Finsupp.single (i + 1) 1
    let unstep : (ℕ →₀ ℕ) → ℕ → ℕ →₀ ℕ := fun b' r ↦
      if r = 1 then b' - Finsupp.single 1 1 else b' - Finsupp.single r 1 + Finsupp.single (r - 1) 1
    have hF_deriv : HasDerivAt (fun s ↦ ∑ b ∈ faaDiBrunoPartitions m,
        ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
          iteratedDeriv (b.sum fun _ k ↦ k) g (f s) * (b.prod fun j k ↦ (φ s j) ^ k))
        (∑ b ∈ faaDiBrunoPartitions m, ∑ i ∈ insert 0 b.support,
          ((i + 1 : ℝ) * ((step b i) (i + 1) : ℝ)) * term (step b i)) t := by
      refine HasDerivAt.fun_sum fun b hb ↦ ?_
      have hk_le : b.sum (fun _ k ↦ k) ≤ m := by
        rw [mem_faaDiBrunoPartitions] at hb
        exact (Finset.sum_le_sum fun j hj ↦
          Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp (hb.1 hj)).1).trans_eq hb.2
      have hf0 : HasDerivAt f (φ t 1) t := by
        simpa only [φ, iteratedDeriv_zero, Nat.factorial_one, Nat.cast_one, div_one] using
          hasDerivAt_iteratedDeriv_of_contDiffAt hf (Nat.zero_lt_succ m)
      have hG := (hasDerivAt_iteratedDeriv_of_contDiffAt hg (Nat.lt_succ_of_le hk_le)).comp t hf0
      have h0_nmem : (0 : ℕ) ∉ b.support := fun h ↦ by
        have := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hb).1 h); omega
      refine ((hG.const_mul ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ)))).mul
        (HasDerivAt.fun_finsetProd (𝕜 := ℝ) fun j hj ↦
          ((hasDerivAt_iteratedDeriv_of_contDiffAt hf (Nat.lt_succ_of_le
            (Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hb).1 hj)).2)).div_const
            (j.factorial : ℝ)).pow (b j))).congr_deriv ?_
      simp only [Pi.pow_apply, smul_eq_mul]
      rw [Finset.sum_insert h0_nmem]
      have hstep_succ : ∑ j ∈ b.support,
            ((j + 1 : ℝ) * ((step b j) (j + 1) : ℝ)) * term (step b j) =
          ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
            iteratedDeriv (b.sum fun _ k ↦ k) g (f t) *
            ∑ j ∈ b.support, (∏ i ∈ b.support.erase j, (φ t i) ^ (b i)) *
              ((b j : ℝ) * (φ t j) ^ (b j - 1) *
                (iteratedDeriv (j + 1) f t / (j.factorial : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by
          have := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hb).1 hj); omega
        simpa [step, term, φ, hj0] using
          (faaDiBruno_term_step_succ (m := m) (g := g) (f := f) (t := t) hj).symm
      dsimp only [Function.comp_apply]
      rw [show ((↑(0 : ℕ) + 1 : ℝ) * ((step b 0) (0 + 1) : ℝ)) * term (step b 0) =
          ((m.factorial : ℝ) / (b.prod fun _ k ↦ (k.factorial : ℝ))) *
            (iteratedDeriv (b.sum (fun _ k ↦ k) + 1) g (f t) * φ t 1) *
            (b.prod fun j k ↦ (φ t j) ^ k) by simpa [step, term, φ] using
              (faaDiBruno_term_step_zero (m := m) (g := g) (f := f) (t := t) b).symm,
        hstep_succ]; rfl
    have hbij : (∑ x ∈ (faaDiBrunoPartitions m).sigma (fun b ↦ insert 0 b.support),
          ((x.2 + 1 : ℝ) * ((step x.1 x.2) (x.2 + 1) : ℝ)) * term (step x.1 x.2)) =
        ∑ y ∈ (faaDiBrunoPartitions (m + 1)).sigma (fun b' ↦ b'.support),
          ((y.2 : ℝ) * (y.1 y.2 : ℝ)) * term y.1 := by
      refine Finset.sum_bij' (fun x _ ↦ ⟨step x.1 x.2, x.2 + 1⟩)
        (fun y _ ↦ ⟨unstep y.1 y.2, y.2 - 1⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ by simp)
      · rintro ⟨b, i⟩ hx; rw [Finset.mem_sigma, Finset.mem_insert] at hx; dsimp only at hx ⊢
        rcases hx with ⟨hb, rfl | hi⟩
        · exact Finset.mem_sigma.mpr ⟨faaDiBruno_step_mem_zero hb, by simp [step]⟩
        · have hi0 : i ≠ 0 := by
            have := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hb).1 hi); omega
          exact Finset.mem_sigma.mpr ⟨by simpa [step, hi0] using
            (@faaDiBruno_replace_mem m (m + 1) i (i + 1) b hb hi (by omega) (by omega)),
            by simp [step, hi0]⟩
      · rintro ⟨b', r⟩ hy; rw [Finset.mem_sigma] at hy; dsimp only at hy ⊢
        have hr_icc := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hy.1).1 hy.2)
        by_cases hr1 : r = 1
        · subst hr1; exact Finset.mem_sigma.mpr ⟨by simpa [unstep] using
            (faaDiBruno_sub_one_mem hy.1 hy.2), Finset.mem_insert.mpr (Or.inl rfl)⟩
        · exact Finset.mem_sigma.mpr ⟨by simpa [unstep, hr1] using
            (@faaDiBruno_replace_mem (m + 1) m r (r - 1) b' hy.1 hy.2 (by omega) (by omega)),
            Finset.mem_insert.mpr (Or.inr (by simp [unstep, hr1]))⟩
      · rintro ⟨b, i⟩ hx; rw [Finset.mem_sigma, Finset.mem_insert] at hx; dsimp only at hx ⊢
        rcases hx with ⟨hb, rfl | hi⟩
        · exact Sigma.ext (by ext k; by_cases hk : k = 1 <;> simp [step, unstep, hk]) (by simp)
        · have hi0 : i ≠ 0 := by
            have := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hb).1 hi); omega
          exact Sigma.ext (by simpa [step, unstep, hi0] using (@finsupp_replace_cancel b i (i + 1)
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))) (by simp)
      · rintro ⟨b', r⟩ hy; rw [Finset.mem_sigma] at hy; dsimp only at hy ⊢
        have hr_icc := Finset.mem_Icc.mp ((mem_faaDiBrunoPartitions.mp hy.1).1 hy.2)
        by_cases hr1 : r = 1
        · subst hr1
          refine Sigma.ext (Finsupp.ext fun k ↦ ?_) (by simp)
          by_cases hk : k = 1
          · subst hk
            have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy.2)
            simp [step, unstep]; omega
          · simp [step, unstep, hk]
        · have hr2 : r - 1 ≠ 0 := by omega
          exact Sigma.ext (by simpa [step, unstep, hr1, hr2, Nat.sub_add_cancel hr_icc.1] using
            (@finsupp_replace_cancel b' r (r - 1)
              (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy.2))))
            (by simp [Nat.sub_add_cancel hr_icc.1])
    rw [hF_deriv.deriv, Finset.sum_sigma', hbij,
      (Finset.sum_sigma' (faaDiBrunoPartitions (m + 1)) (fun b' ↦ b'.support)
        (fun b' r ↦ ((r : ℝ) * (b' r : ℝ)) * term b')).symm]
    refine Finset.sum_congr rfl fun b' hb' ↦ ?_
    rw [← Finset.sum_mul, (by exact_mod_cast (mem_faaDiBrunoPartitions.mp hb').2 :
      (∑ r ∈ b'.support, (r : ℝ) * (b' r : ℝ)) = ((m + 1 : ℕ) : ℝ))]
    dsimp only [term]; rw [Nat.factorial_succ, Nat.cast_mul]; ring

end FaaDiBruno

section LogDerivCoordinates

/-- Log-derivative coordinates `ξ_i(x) = (∂ₓ^i w)(x) / w(x)`. -/
def logDerivCoord (w : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := iteratedDeriv i w x / w x
/-- Unfolding lemma for `logDerivCoord`. -/
theorem logDerivCoord_def (w : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    logDerivCoord w i x = iteratedDeriv i w x / w x := rfl
/-- Evaluation lemma for `logDerivCoord`. -/
theorem logDerivCoord_apply (w : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    logDerivCoord w i x = iteratedDeriv i w x / w x := rfl
/-- At `i = 0`, `logDerivCoord w 0 x = 1` whenever `w x ≠ 0`. -/
@[simp] theorem logDerivCoord_zero {w : ℝ → ℝ} {x : ℝ} (hw : w x ≠ 0) :
    logDerivCoord w 0 x = 1 := by rw [logDerivCoord_def, iteratedDeriv_zero, div_self hw]
/-- Spatial derivative law: `(d/dx) ξ_i(x) = ξ_{i+1}(x) - ξ_1(x) ξ_i(x)`. -/
theorem hasDerivAt_logDerivCoord {w : ℝ → ℝ} {i : ℕ} {x : ℝ}
    (hw_cd : ContDiffAt ℝ ((i + 1 : ℕ) : ℕ∞ω) w x) (hwx : w x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ logDerivCoord w i y)
      (logDerivCoord w (i + 1) x - logDerivCoord w 1 x * logDerivCoord w i x) x := by
  have hi := hasDerivAt_iteratedDeriv_of_contDiffAt hw_cd (Nat.lt_succ_self i)
  have h0 : HasDerivAt w (iteratedDeriv 1 w x) x := by
    simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiffAt hw_cd (Nat.zero_lt_succ i)
  refine (hi.div h0 hwx).congr_deriv ?_
  rw [logDerivCoord_def, logDerivCoord_def, logDerivCoord_def]; field_simp [hwx]
/-- Rescaled time-derivative PDE: `∂_τ (∂_x^m u(2τ, x)) = ∂_x^{m+2} u(2τ, x)`. -/
theorem hasDerivAt_iteratedDeriv_heatSolution_two_mul {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y ∂volume, |g y| ≤ M)
    (m : ℕ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv m (heatSolution g (2 * s)) x)
      (iteratedDeriv (m + 2) (heatSolution g (2 * τ)) x) τ :=
  ((hasDerivAt_iteratedDeriv_heatSolution hg hM m (by positivity : 0 < 2 * τ) x).comp
    τ (by simpa using (hasDerivAt_id τ).const_mul 2)).congr_deriv (by ring)
/-- Rescaled time derivative of log-derivative coordinates:
`∂_τ ξ_i(2τ, x) = ξ_{i+2}(2τ, x) - ξ_2(2τ, x) ξ_i(2τ, x)`. -/
theorem hasDerivAt_logDerivCoord_heatSolution_two_mul {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y ∂volume, |g y| ≤ M)
    (i : ℕ) {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hu : heatSolution g (2 * τ) x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ logDerivCoord (heatSolution g (2 * s)) i x)
      (logDerivCoord (heatSolution g (2 * τ)) (i + 2) x -
        logDerivCoord (heatSolution g (2 * τ)) 2 x * logDerivCoord (heatSolution g (2 * τ)) i x)
      τ := by
  have hi := hasDerivAt_iteratedDeriv_heatSolution_two_mul hg hM i hτ x
  have h0 : HasDerivAt (fun s : ℝ ↦ heatSolution g (2 * s) x)
      (iteratedDeriv 2 (heatSolution g (2 * τ)) x) τ := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_heatSolution_two_mul hg hM 0 hτ x
  refine (hi.div h0 hu).congr_deriv ?_
  rw [logDerivCoord_def, logDerivCoord_def, logDerivCoord_def]; field_simp [hu]

end LogDerivCoordinates

section PolynomialOperatorsAndIBP

/-- Rescaled time-differentiation operator `(u^α P(ξ))_τ / u^α` for `u_τ = u_{xx}`. -/
def dtHatOp (α : ℝ) (P : MvPolynomial ℕ ℝ) : MvPolynomial ℕ ℝ :=
  MvPolynomial.C α * MvPolynomial.X 2 * P +
    ∑ i ∈ P.vars, (MvPolynomial.X (i + 2) - MvPolynomial.X 2 * MvPolynomial.X i) *
      MvPolynomial.pderiv i P
/-- Unfolding lemma for `dtHatOp`. -/
theorem dtHatOp_def (α : ℝ) (P : MvPolynomial ℕ ℝ) :
    dtHatOp α P = MvPolynomial.C α * MvPolynomial.X 2 * P +
      ∑ i ∈ P.vars, (MvPolynomial.X (i + 2) - MvPolynomial.X 2 * MvPolynomial.X i) *
        MvPolynomial.pderiv i P := rfl
/-- Spatial integration-by-parts operator `(u^α Q(ξ))_x / u^α`. -/
def ibpOp (α : ℝ) (Q : MvPolynomial ℕ ℝ) : MvPolynomial ℕ ℝ :=
  MvPolynomial.C α * MvPolynomial.X 1 * Q +
    ∑ i ∈ Q.vars, (MvPolynomial.X (i + 1) - MvPolynomial.X 1 * MvPolynomial.X i) *
      MvPolynomial.pderiv i Q
/-- Unfolding lemma for `ibpOp`. -/
theorem ibpOp_def (α : ℝ) (Q : MvPolynomial ℕ ℝ) :
    ibpOp α Q = MvPolynomial.C α * MvPolynomial.X 1 * Q +
      ∑ i ∈ Q.vars, (MvPolynomial.X (i + 1) - MvPolynomial.X 1 * MvPolynomial.X i) *
        MvPolynomial.pderiv i Q := rfl
/-- Monomial `∏ i : Fin m, X_{i+1}^{p i}` in log-derivative coordinates. -/
def ibpMonomial (m : ℕ) (p : Fin m → ℕ) : MvPolynomial ℕ ℝ :=
  ∏ i : Fin m, (MvPolynomial.X (i.1 + 1)) ^ (p i)
/-- Unfolding lemma for `ibpMonomial`. -/
theorem ibpMonomial_def (m : ℕ) (p : Fin m → ℕ) :
    ibpMonomial m p = ∏ i : Fin m, (MvPolynomial.X (i.1 + 1)) ^ (p i) := rfl
private lemma hasDerivAt_eval_mvPolynomial {ξ : ℝ → ℕ → ℝ} {ξ' : ℕ → ℝ} {t : ℝ}
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) (ξ' i) t) (P : MvPolynomial ℕ ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (ξ s) P)
      (∑ i ∈ P.vars, ξ' i * MvPolynomial.eval (ξ t) (MvPolynomial.pderiv i P)) t := by
  classical
  have hfun : (fun s ↦ MvPolynomial.eval (ξ s) P) =
      fun s ↦ ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, (ξ s i) ^ (d i) :=
    funext fun s ↦ MvPolynomial.eval_eq _ _
  rw [hfun]
  refine (HasDerivAt.fun_sum fun d _ ↦ HasDerivAt.const_mul _ (HasDerivAt.fun_finsetProd (𝕜 := ℝ)
    fun i _ ↦ (hξ i).pow (d i))).congr_deriv ?_
  simp only [Pi.pow_apply, smul_eq_mul]
  have hterm : ∀ d ∈ P.support,
      P.coeff d * ∑ i ∈ d.support, (∏ j ∈ d.support.erase i, (ξ t j) ^ (d j)) *
        ((d i : ℝ) * (ξ t i) ^ (d i - 1) * ξ' i) =
      ∑ i ∈ P.vars, ξ' i *
        MvPolynomial.eval (ξ t) (MvPolynomial.pderiv i (MvPolynomial.monomial d (P.coeff d))) := by
    intro d hd_mem
    rw [Finset.mul_sum, ← Finset.sum_subset (MvPolynomial.support_subset_vars_of_mem_support hd_mem)
      (fun i _ hi ↦ by simp [MvPolynomial.pderiv_monomial, Finsupp.notMem_support_iff.mp hi])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
    have hprod : (d - Finsupp.single i 1).prod (fun j k ↦ (ξ t j) ^ k) =
        (ξ t i) ^ (d i - 1) * ∏ j ∈ d.support.erase i, (ξ t j) ^ (d j) := by
      rw [Finsupp.prod_of_support_subset _ Finsupp.support_tsub _ (fun _ _ ↦ by simp),
        ← Finset.mul_prod_erase d.support _ hi]; congr 1
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      · exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, tsub_zero]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; conv_rhs => rw [P.as_sum, map_sum, MvPolynomial.eval_sum]
private lemma hasDerivAt_rpow_mul_eval_step {u : ℝ → ℝ} {ξ : ℝ → ℕ → ℝ} {α t : ℝ} (k : ℕ)
    (hut : 0 < u t) (hu : HasDerivAt u (u t * ξ t k) t)
    (hξ : ∀ i : ℕ, HasDerivAt (fun s ↦ ξ s i) (ξ t (i + k) - ξ t k * ξ t i) t)
    (P : MvPolynomial ℕ ℝ) :
    HasDerivAt (fun s ↦ (u s) ^ α * MvPolynomial.eval (ξ s) P)
      ((u t) ^ α * MvPolynomial.eval (ξ t) (MvPolynomial.C α * MvPolynomial.X k * P +
        ∑ i ∈ P.vars, (MvPolynomial.X (i + k) - MvPolynomial.X k * MvPolynomial.X i) *
          MvPolynomial.pderiv i P)) t := by
  have hrpow : HasDerivAt (fun s ↦ (u s) ^ α) ((u t) ^ α * (α * ξ t k)) t := by
    refine (hu.rpow_const (p := α) (Or.inl hut.ne')).congr_deriv ?_
    rw [show (u t) ^ (α - 1) = (u t) ^ α / u t from
      (eq_div_iff hut.ne').mpr (by rw [← Real.rpow_add_one hut.ne', sub_add_cancel])]
    field_simp [hut.ne']
  refine (hrpow.mul (hasDerivAt_eval_mvPolynomial hξ P)).congr_deriv ?_
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, MvPolynomial.eval_sum, map_sub]; ring
/-- Pointwise spatial derivative of `u(x)^α * Q(ξ(x))` equals `u(x)^α * (ibpOp α Q)(ξ(x))`. -/
theorem hasDerivAt_rpow_mul_eval_logDerivCoord {w : ℝ → ℝ} {α x : ℝ}
    (hw : ContDiffAt ℝ (⊤ : ℕ∞) w x) (hwx : 0 < w x) (Q : MvPolynomial ℕ ℝ) :
    HasDerivAt (fun y : ℝ ↦ (w y) ^ α * MvPolynomial.eval (fun i ↦ logDerivCoord w i y) Q)
      ((w x) ^ α * MvPolynomial.eval (fun i ↦ logDerivCoord w i x) (ibpOp α Q)) x := by
  have hw0 : HasDerivAt w (w x * logDerivCoord w 1 x) x := by
    have h := hasDerivAt_iteratedDeriv_of_contDiffAt (hw.of_le (by simp)) (by norm_num : 0 < 1)
    rw [iteratedDeriv_zero] at h
    exact h.congr_deriv (by rw [logDerivCoord_def, mul_div_cancel₀ _ hwx.ne'])
  have hξ : ∀ i : ℕ, HasDerivAt (fun y ↦ logDerivCoord w i y)
      (logDerivCoord w (i + 1) x - logDerivCoord w 1 x * logDerivCoord w i x) x := fun i ↦
    hasDerivAt_logDerivCoord (hw.of_le (by exact_mod_cast le_top)) hwx.ne'
  simpa only [ibpOp_def] using hasDerivAt_rpow_mul_eval_step 1 hwx hw0 hξ Q
private lemma eval_logDerivCoord_eq_sum (w : ℝ → ℝ) (x : ℝ) (P : MvPolynomial ℕ ℝ) :
    MvPolynomial.eval (fun i ↦ logDerivCoord w i x) P =
      ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, (iteratedDeriv i w x / w x) ^ (d i) := by
  rw [MvPolynomial.eval_eq]; simp only [logDerivCoord_def]
/-- Uniform `L¹` domination on `[t₀, t₁] ⊂ (0, ∞)` for `u^α * P(ξ)`. -/
theorem exists_integrable_bound_rpow_mul_eval_logDerivCoord {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁)
    (P : MvPolynomial ℕ ℝ) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧ ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
      |(heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) P| ≤ w x := by
  classical
  choose wd hwd_int hwd using fun d (_ : d ∈ P.support) ↦
    exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution hgc hM hg hα hdec ht₀ ht₀₁
      d.support d
  refine ⟨fun x ↦ ∑ d : P.support, |P.coeff d.1| * wd d.1 d.2 x,
    integrable_finsetSum _ fun d _ ↦ (hwd_int d.1 d.2).const_mul _, fun t ht x ↦ ?_⟩
  rw [eval_logDerivCoord_eq_sum, Finset.mul_sum]; simp_rw [mul_left_comm ((heatSolution g t x) ^ α)]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans ?_
  rw [← Finset.sum_attach P.support]
  exact Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hwd d.1 d.2 t ht x) (abs_nonneg _)
/-- Rescaled uniform `L¹` domination on `[τ₀, τ₁] ⊂ (0, ∞)` for `s ↦ u(2s, ·)^α P(ξ(2s, ·))`. -/
theorem exists_integrable_bound_rpow_mul_eval_logDerivCoord_two_mul {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (P : MvPolynomial ℕ ℝ) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧ ∀ s ∈ Icc τ₀ τ₁, ∀ x : ℝ,
      |(heatSolution g (2 * s) x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) P| ≤ w x :=
  let ⟨w, hi, hw⟩ := exists_integrable_bound_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec
    (by positivity : 0 < 2 * τ₀) (by linarith : 2 * τ₀ ≤ 2 * τ₁) P
  ⟨w, hi, fun s hs x ↦ hw (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x⟩
private lemma continuous_rpow_mul_eval_logDerivCoord {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    {t : ℝ} (ht : 0 < t) (P : MvPolynomial ℕ ℝ) :
    Continuous (fun x : ℝ ↦ (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) P) := by
  have hc0 : Continuous (heatSolution g t) :=
    (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
  have huc := contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht
  refine (hc0.rpow_const fun x ↦ Or.inl (pos_heatSolution hgc hg ht x).ne').mul ?_
  simp_rw [eval_logDerivCoord_eq_sum]
  exact continuous_finsetSum _ fun d _ ↦ continuous_const.mul <| continuous_finsetProd _ fun i _ ↦
    ((huc.continuous_iteratedDeriv i (by exact_mod_cast le_top)).div hc0
      fun x ↦ (pos_heatSolution hgc hg ht x).ne').pow (d i)
/-- Pointwise `L¹` integrability of `x ↦ u(t, x)^α * P(ξ(t, x))` for any `t > 0`. -/
theorem integrable_rpow_mul_eval_logDerivCoord {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) (P : MvPolynomial ℕ ℝ) :
    Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) P) volume := by
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_bound_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec
    ht le_rfl P
  exact hw_int.mono' (continuous_rpow_mul_eval_logDerivCoord hgc hM hg ht P).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hw t ⟨le_rfl, le_rfl⟩ x)
/-- Asymptotic vanishing as `|x| → ∞` of `u(t, x)^α * P(ξ(t, x))` for `α > 0`, `t > 0`. -/
theorem tendsto_rpow_mul_eval_logDerivCoord_cocompact {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) {t : ℝ} (ht : 0 < t) (P : MvPolynomial ℕ ℝ) :
    Tendsto (fun x : ℝ ↦ (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) P)
      (cocompact ℝ) (𝓝 0) := by
  rw [show (fun x : ℝ ↦ (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) P) =
      fun x : ℝ ↦ ∑ d ∈ P.support, P.coeff d * ((heatSolution g t x) ^ α * ∏ i ∈ d.support,
        (iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (d i)) by
    funext x; rw [eval_logDerivCoord_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring]
  simpa using tendsto_finsetSum P.support fun d _ ↦
    (tendsto_rpow_mul_prod_logDeriv_cocompact hgc hM hg hα ht d.support d).const_mul (P.coeff d)
/-- **General integration by parts identity**: `∫ u(t, x)^α * (ibpOp α Q)(ξ(t, x)) dx = 0`. -/
theorem integral_rpow_mul_ibpOp_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) (Q : MvPolynomial ℕ ℝ) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpOp α Q) = 0 := by
  have huc := contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht
  have hcoc := tendsto_rpow_mul_eval_logDerivCoord_cocompact hgc hM hg hα ht Q
  simpa using integral_of_hasDerivAt_of_tendsto
    (fun x ↦ hasDerivAt_rpow_mul_eval_logDerivCoord huc.contDiffAt (pos_heatSolution hgc hg ht x) Q)
    (integrable_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec ht (ibpOp α Q))
    (hcoc.mono_left ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_left))
    (hcoc.mono_left ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_right))
/-- Specialization of general integration by parts to monomials `ibpMonomial (2 * n - 1) p`. -/
theorem integral_rpow_mul_ibpOp_ibpMonomial_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (p : Fin (2 * n - 1) → ℕ) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
        (ibpOp α (ibpMonomial (2 * n - 1) p)) = 0 :=
  integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht _

end PolynomialOperatorsAndIBP

section EntropyTimeDerivatives

/-- Differentiation under the integral sign for rescaled moments:
`d/dτ ∫ u(2τ, x)^α P(ξ(2τ, x)) dx = ∫ u(2τ, x)^α (dtHatOp α P)(ξ(2τ, x)) dx`. -/
theorem hasDerivAt_integral_rpow_mul_eval_two_mul {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {τ : ℝ} (hτ : 0 < τ) (P : MvPolynomial ℕ ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, (heatSolution g (2 * s) x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) P)
      (∫ x : ℝ, (heatSolution g (2 * τ) x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * τ)) i x) (dtHatOp α P))
      τ := by
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_bound_rpow_mul_eval_logDerivCoord_two_mul hgc hM hg
    hα hdec (half_pos hτ) (by linarith : τ / 2 ≤ 2 * τ) (dtHatOp α P)
  have hF_meas : ∀ᶠ s in 𝓝 τ, AEStronglyMeasurable (fun x : ℝ ↦ (heatSolution g (2 * s) x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) P) volume :=
    Eventually.mono (Ioi_mem_nhds hτ) fun s (hs : 0 < s) ↦
      (continuous_rpow_mul_eval_logDerivCoord (α := α) hgc hM hg (by positivity)
        P).aestronglyMeasurable
  have hdiff_ae : ∀ᵐ x ∂volume, ∀ s ∈ Icc (τ / 2) (2 * τ),
      HasDerivAt (fun r : ℝ ↦ (heatSolution g (2 * r) x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * r)) i x) P)
        ((heatSolution g (2 * s) x) ^ α * MvPolynomial.eval
          (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) (dtHatOp α P)) s := by
    filter_upwards with x s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hu_pos := pos_heatSolution hgc hg (by positivity : 0 < 2 * s) x
    have hud : HasDerivAt (fun r ↦ heatSolution g (2 * r) x)
        (heatSolution g (2 * s) x * logDerivCoord (heatSolution g (2 * s)) 2 x) s := by
      simpa only [logDerivCoord_def, iteratedDeriv_zero, zero_add, mul_div_cancel₀ _ hu_pos.ne']
        using hasDerivAt_iteratedDeriv_heatSolution_two_mul hgc.aestronglyMeasurable
          (ae_of_all _ hM) 0 hs_pos x
    simpa only [dtHatOp_def] using hasDerivAt_rpow_mul_eval_step 2
      (u := fun r ↦ heatSolution g (2 * r) x)
      (ξ := fun r i ↦ logDerivCoord (heatSolution g (2 * r)) i x) hu_pos hud
      (fun i ↦ hasDerivAt_logDerivCoord_heatSolution_two_mul hgc.aestronglyMeasurable
        (ae_of_all _ hM) i hs_pos hu_pos.ne') P
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (mem_nhds_iff.mpr
    ⟨Ioo (τ / 2) (2 * τ), Ioo_subset_Icc_self, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩)
    hF_meas (integrable_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec (by positivity : 0 < 2 * τ) P)
    (continuous_rpow_mul_eval_logDerivCoord (α := α) hgc hM hg (by positivity : 0 < 2 * τ)
      (dtHatOp α P)).aestronglyMeasurable
    (ae_of_all _ fun x s hs ↦ by simpa [Real.norm_eq_abs] using hw s hs x) hw_int hdiff_ae).2
/-- Iterated rescaled time differentiation:
`d^k/dτ^k ∫ u(2τ, x)^α P(ξ(2τ, x)) dx = ∫ u(2τ, x)^α ((dtHatOp α)^[k] P)(ξ(2τ, x)) dx`. -/
theorem iteratedDeriv_integral_rpow_mul_eval_two_mul {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (P : MvPolynomial ℕ ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ ∫ x : ℝ, (heatSolution g (2 * s) x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) P) τ =
      ∫ x : ℝ, (heatSolution g (2 * τ) x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * τ)) i x)
          ((dtHatOp α)^[k] P) := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun s : ℝ ↦ ∫ x : ℝ, (heatSolution g (2 * s) x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) P) =ᶠ[𝓝 τ]
        fun s : ℝ ↦ ∫ x : ℝ, (heatSolution g (2 * s) x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x)
            ((dtHatOp α)^[k] P) :=
      Eventually.mono (Ioi_mem_nhds hτ) fun _ hs ↦ ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    exact (hasDerivAt_integral_rpow_mul_eval_two_mul hgc hM hg hα hdec hτ _).deriv
private lemma iteratedDeriv_comp_mul_left (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun s ↦ f (c * s)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun s ↦ f (c * s)) =
        fun s ↦ c ^ n * iteratedDeriv n f (c * s) from funext ih, deriv_const_mul_field,
      deriv_comp_mul_left c (iteratedDeriv n f) x, smul_eq_mul, pow_succ]; ring
private lemma integral_eval_eq_of_ibp {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t)
    {c : ℝ} {S Q R : MvPolynomial ℕ ℝ} (hS : MvPolynomial.C c * S + ibpOp α Q = R) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) R =
      c * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) S := by
  rw [show (fun x : ℝ ↦ (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) R) =
      fun x : ℝ ↦ c * ((heatSolution g t x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) S) +
        (heatSolution g t x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) (ibpOp α Q) by
      funext x; rw [← hS, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C]; ring,
    integral_add ((integrable_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec ht S).const_mul c)
      (integrable_rpow_mul_eval_logDerivCoord hgc hM hg hα hdec ht (ibpOp α Q)),
    integral_const_mul, integral_rpow_mul_ibpOp_eq_zero hgc hM hg hα hdec ht Q, add_zero]
/-- General `n`-th time derivative reduction for Tsallis differential entropy (`α ∈ (0, 1) ∪ (1, ∞)`
under `HasAlphaHeatDecay α g`). -/
theorem iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hdec : HasAlphaHeatDecay α g)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) {Sα Q : MvPolynomial ℕ ℝ}
    (hS : MvPolynomial.C ((-1 : ℝ) ^ n * α * (α - 1)) * Sα + ibpOp α Q = (dtHatOp α)^[n] 1) :
    iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      (-1 : ℝ) ^ (n + 1) * α / (2 : ℝ) ^ n *
        ∫ x : ℝ, (heatSolution g t x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) Sα := by
  have hscale := iteratedDeriv_comp_mul_left n 2
    (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) (t / 2)
  have hd_tau :
      iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g (2 * s))) (t / 2) =
      (-1 : ℝ) ^ (n + 1) * α * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) Sα := by
    rw [show (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g (2 * s))) =
        fun s : ℝ ↦ (α - 1)⁻¹ * (1 - ∫ x : ℝ, (heatSolution g (2 * s) x) ^ α *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g (2 * s)) i x) 1) by
        funext s; rw [tsallisDiffEntropy_of_ne_one hα₁]; simp,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_sub hn (1 : ℝ), iteratedDeriv_neg,
      iteratedDeriv_integral_rpow_mul_eval_two_mul hgc hM hg hα₀ hdec n (half_pos ht) 1,
      show 2 * (t / 2) = t by ring, integral_eval_eq_of_ibp hgc hM hg hα₀ hdec ht hS,
      pow_succ (-1 : ℝ) n]
    field_simp [sub_ne_zero.mpr hα₁]
  rw [show 2 * (t / 2) = t by ring, hd_tau] at hscale
  rw [show iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      ((2 : ℝ) ^ n * iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t) /
        (2 : ℝ) ^ n from (mul_div_cancel_left₀ _ (pow_ne_zero n two_ne_zero)).symm, ← hscale]
  ring
/-- General `n`-th time derivative reduction for Shannon differential entropy (`α = 1` under
`HasAlphaHeatDecay 1 g`). -/
theorem iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {S1 Q : MvPolynomial ℕ ℝ}
    (hS : MvPolynomial.C ((-1 : ℝ) ^ (n + 1)) * S1 + ibpOp 1 Q =
      (dtHatOp 1)^[n - 1] (MvPolynomial.X 1 ^ 2)) :
    iteratedDeriv n (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      (-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ n *
        ∫ x : ℝ, heatSolution g t x *
          MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x) S1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [add_tsub_cancel_right] at hS ⊢
  have hev : deriv (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : ℝ, heatSolution g s x *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g s) i x)
          (MvPolynomial.X 1 ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [(hasDerivAt_shannonDiffEntropy_heatSolution hgc hM hg hdec hs).deriv]
    congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [logDerivCoord_def, iteratedDeriv_one])
  have hscale := iteratedDeriv_comp_mul_left k 2 (fun s : ℝ ↦ ∫ x : ℝ, heatSolution g s x *
    MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g s) i x) (MvPolynomial.X 1 ^ 2)) (t / 2)
  have hd_tau := iteratedDeriv_integral_rpow_mul_eval_two_mul hgc hM hg one_pos hdec k
    (half_pos ht) (MvPolynomial.X 1 ^ 2)
  rw [show 2 * (t / 2) = t by ring,
    integral_eval_eq_of_ibp hgc hM hg one_pos hdec ht hS] at hd_tau
  simp only [Real.rpow_one] at hd_tau
  rw [show 2 * (t / 2) = t by ring, hd_tau] at hscale
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    show iteratedDeriv k (fun s : ℝ ↦ ∫ x : ℝ, heatSolution g s x * MvPolynomial.eval
      (fun i ↦ logDerivCoord (heatSolution g s) i x) (MvPolynomial.X 1 ^ 2)) t =
    ((-1 : ℝ) ^ (k + 1 + 1) * ∫ x : ℝ, heatSolution g t x * MvPolynomial.eval
      (fun i ↦ logDerivCoord (heatSolution g t) i x) S1) / (2 : ℝ) ^ k from
    (eq_div_iff (pow_ne_zero k two_ne_zero)).mpr (by rw [mul_comm, hscale]), pow_succ (2 : ℝ) k]
  ring
end EntropyTimeDerivatives
section XiaYangCriterion
/-- **Xia–Yang positive semidefiniteness criterion**: for any finite real symmetric matrix `M`,
positive semidefiniteness, nonnegativity of all roots of `M.charpoly`, Gram factorization
`M = V * Vᵀ`, and nonnegativity of all principal minors are pairwise equivalent. -/
theorem posSemidef_tfae_xiaYang {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    List.TFAE [M.PosSemidef, (∀ r ∈ M.charpoly.roots, 0 ≤ r),
      (∃ V : Matrix ι ι ℝ, M = V * Vᵀ), (∀ s : Finset ι, 0 ≤ M.principalMinor s)] := by
  have hMh : M.IsHermitian := by simpa [Matrix.isHermitian_iff_isSymm] using hM
  tfae_have 1 ↔ 2 := by
    rw [hMh.posSemidef_iff_eigenvalues_nonneg, hMh.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq, forall_exists_index, forall_apply_eq_imp_iff]; rfl
  tfae_have 1 ↔ 3 := by
    rw [Matrix.posSemidef_iff_eq_conjTranspose_mul_self]
    exact ⟨fun ⟨A, hA⟩ ↦ ⟨Aᴴ, by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA⟩,
      fun ⟨V, hV⟩ ↦ ⟨Vᵀ, by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV⟩⟩
  tfae_have 1 ↔ 4 := by
    let e := Fintype.equivFin ι
    let A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.submatrix e.symm e.symm
    have hAh : A.IsHermitian := by
      simpa [A, Matrix.isHermitian_iff_isSymm] using hM.submatrix e.symm
    have hpsd : M.PosSemidef ↔ A.PosSemidef := ⟨fun h ↦ h.submatrix e.symm,
      fun h ↦ by simpa [A, Matrix.submatrix_submatrix] using h.submatrix e⟩
    have hmin : (∀ s : Finset ι, 0 ≤ M.principalMinor s) ↔
        (∀ t : Finset (Fin (Fintype.card ι)), 0 ≤ A.principalMinor t) := by
      refine ⟨fun h t ↦ ?_, fun h s ↦ ?_⟩
      · have h1 := Matrix.principalMinor_submatrix M e.symm.toEmbedding t
        change A.principalMinor t = M.principalMinor (t.map e.symm.toEmbedding) at h1
        rw [h1]; exact h (t.map e.symm.toEmbedding)
      · have hM_eq : M = A.submatrix e.toEmbedding e.toEmbedding := by ext i j; simp [A]
        rw [hM_eq, Matrix.principalMinor_submatrix A e.toEmbedding s]
        exact h (s.map e.toEmbedding)
    rw [hpsd, hmin]; exact hAh.posSemidef_iff_principalMinor_nonneg
  tfae_finish
end XiaYangCriterion
end
end Papers.arxiv_2212_09269
