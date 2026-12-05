module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture",
arXiv:2203.06916, https://arxiv.org/abs/2203.06916 (DOI: 10.26117/2079-6641-2026-54-1-56-63).
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4, with formal counterexamples and positive refinements
for Conjectures 2.4-2.5; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Papers.arxiv_2203_06916.Defs

import PaperLib.Analysis.BanachAlgebra.ComplexStableRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# $C^*$-Algebraic Gauss--Lucas Theorem

Formalization of the $C^*$-algebraic Gauss--Lucas theorem from Section 2 of
K. Mahesh Krishna, *C*-algebraic Gauss-Lucas Theorem and C*-algebraic Sendov's Conjecture
(`SENDOV.tex`, `arXiv:2203.06916`):

1. **Invertible-shift set and critical-point set**: `Papers.arxiv_2203_06916.unitShiftSet`
   ($\mathcal{B}$), `Papers.arxiv_2203_06916.cstarCritSet` ($\mathcal{C}$), and the
   identification of $\mathcal{C}$ with formal derivative zeros under density of the unit group
   (`Papers.arxiv_2203_06916.mem_cstarCritSet_iff_eval_derivative`).
2. **Logarithmic derivative identity and star-weighted zero-sum equation**:
   `Papers.arxiv_2203_06916.ringInverse_prod_mul_derivative_eq_sum`,
   `Papers.arxiv_2203_06916.sum_ringInverse_sub_eq_zero`, and
   `Papers.arxiv_2203_06916.sum_ringInverse_mul_star_sub_eq_zero`.
3. **Strict positivity of the weight sum**: `Papers.arxiv_2203_06916.gaussLucasWeightSum`
   ($\omega_z$) and `Papers.arxiv_2203_06916.isStrictlyPositive_gaussLucasWeightSum`.
4. **$C^*$-algebraic Gauss--Lucas theorem and sharp boundary check**:
   `Papers.arxiv_2203_06916.cstar_gauss_lucas_weights`,
   `Papers.arxiv_2203_06916.cstar_gauss_lucas`, and
   `Papers.arxiv_2203_06916.not_isPosConvexComb_zero_of_nontrivial`.
5. **Intended-domain non-vacuity witnesses**:
   `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_complex` (on $\mathbb{C}$) and
   `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_continuousMap_unitInterval`
   (on $C([0, 1], \mathbb{C})$ with non-constant roots).

## Main declarations

* `Papers.arxiv_2203_06916.unitShiftSet`, `Papers.arxiv_2203_06916.unitShiftSet_def`,
  `Papers.arxiv_2203_06916.mem_unitShiftSet_iff`, `Papers.arxiv_2203_06916.cstarCritSet`,
  `Papers.arxiv_2203_06916.cstarCritSet_def`, `Papers.arxiv_2203_06916.mem_cstarCritSet_iff`,
  `Papers.arxiv_2203_06916.mem_cstarCritSet_iff_eval_derivative`.
* `Papers.arxiv_2203_06916.ringInverse_prod_mul_derivative_eq_sum`,
  `Papers.arxiv_2203_06916.sum_ringInverse_sub_eq_zero`,
  `Papers.arxiv_2203_06916.sum_ringInverse_mul_star_sub_eq_zero`.
* `Papers.arxiv_2203_06916.gaussLucasWeightSum`,
  `Papers.arxiv_2203_06916.gaussLucasWeightSum_def`,
  `Papers.arxiv_2203_06916.isStrictlyPositive_gaussLucasWeightSum`.
* `Papers.arxiv_2203_06916.cstar_gauss_lucas_weights`,
  `Papers.arxiv_2203_06916.cstar_gauss_lucas`,
  `Papers.arxiv_2203_06916.not_isPosConvexComb_zero_of_nontrivial`.
* `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_complex`,
  `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_continuousMap_unitInterval`.

## Source correspondence

* `SENDOV.tex`:
  - Section 2, Theorem 2.2 (C*-algebraic Gauss-Lucas Theorem, Equations (1)--(2)):
    `Papers.arxiv_2203_06916.unitShiftSet`, `Papers.arxiv_2203_06916.cstarCritSet`,
    `Papers.arxiv_2203_06916.ringInverse_prod_mul_derivative_eq_sum`,
    `Papers.arxiv_2203_06916.sum_ringInverse_sub_eq_zero`,
    `Papers.arxiv_2203_06916.sum_ringInverse_mul_star_sub_eq_zero`,
    `Papers.arxiv_2203_06916.gaussLucasWeightSum`,
    `Papers.arxiv_2203_06916.isStrictlyPositive_gaussLucasWeightSum`,
    `Papers.arxiv_2203_06916.cstar_gauss_lucas_weights`,
    `Papers.arxiv_2203_06916.cstar_gauss_lucas`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06916

/-! ### 1. Invertible-Shift Set $\mathcal{B}$ and Critical-Point Set $\mathcal{C}$ -/

section Sets

/-- The set $\mathcal{B} = \{z \in A : \forall j,\, z - a_j \in A^\times\}$ of elements whose
shifts by the tuple $a : \mathrm{Fin}\,n \to A$ are all invertible. -/
def unitShiftSet {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) : Set A :=
  {z : A | ∀ j : Fin n, IsUnit (z - a j)}

lemma unitShiftSet_def {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) :
    unitShiftSet a = {z : A | ∀ j : Fin n, IsUnit (z - a j)} :=
  rfl

@[simp, grind =]
lemma mem_unitShiftSet_iff {A : Type*} [Ring A] {n : ℕ} {a : Fin n → A} {z : A} :
    z ∈ unitShiftSet a ↔ ∀ j : Fin n, IsUnit (z - a j) :=
  Iff.rfl

/-- The set $\mathcal{C} = \{z \in A : p'(z) = 0\}$ of zeros of the $C^*$-algebraic derivative of
the polynomial evaluation map $w \mapsto p(w)$. -/
def cstarCritSet {A : Type*} [CommCStarAlgebra A] (p : Polynomial A) : Set A :=
  {z : A | cstarDeriv (fun w ↦ p.eval w) z = 0}

lemma cstarCritSet_def {A : Type*} [CommCStarAlgebra A] (p : Polynomial A) :
    cstarCritSet p = {z : A | cstarDeriv (fun w ↦ p.eval w) z = 0} :=
  rfl

@[simp, grind =]
lemma mem_cstarCritSet_iff {A : Type*} [CommCStarAlgebra A] {p : Polynomial A} {z : A} :
    z ∈ cstarCritSet p ↔ cstarDeriv (fun w ↦ p.eval w) z = 0 :=
  Iff.rfl

/-- When the unit group of $A$ is dense, membership in `cstarCritSet p` is equivalent to vanishing
of the formal derivative `p.derivative.eval z`. -/
theorem mem_cstarCritSet_iff_eval_derivative {A : Type*} [CommCStarAlgebra A]
    (hdense : Dense {u : A | IsUnit u}) {p : Polynomial A} {z : A} :
    z ∈ cstarCritSet p ↔ p.derivative.eval z = 0 := by
  rw [mem_cstarCritSet_iff, cstarDeriv_polynomial_eval hdense p z]

end Sets

/-! ### 2. Logarithmic Derivative Identity and Star-Weighted Zero-Sum Equation -/

section LogDeriv

/-- Logarithmic derivative identity for a split monic polynomial $p(X) = \prod_j (X - a_j)$ over
a commutative ring $A$: whenever every $z - a_j$ is invertible,
$p(z)^{-1} p'(z) = \sum_j (z - a_j)^{-1}$. -/
theorem ringInverse_prod_mul_derivative_eq_sum {A : Type*} [CommRing A] {n : ℕ} (a : Fin n → A)
    {z : A} (hz : z ∈ unitShiftSet a) :
    Ring.inverse ((∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).eval z) *
        (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).derivative.eval z =
      ∑ j : Fin n, Ring.inverse (z - a j) := by
  classical
  have hz' : ∀ j : Fin n, IsUnit (z - a j) := mem_unitShiftSet_iff.mp hz
  have hpeval :
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).eval z = ∏ j : Fin n, (z - a j) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hpunit : IsUnit (∏ j : Fin n, (z - a j)) :=
    IsUnit.prod_univ_iff.mpr hz'
  rw [hpeval, eval_derivative_prod_X_sub_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : ∏ i : Fin n, (z - a i) = (z - a j) * ∏ i ∈ Finset.univ.erase j, (z - a i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ z - a i) (Finset.mem_univ j)).symm
  have hcancel :
      (∏ i : Fin n, (z - a i)) * Ring.inverse (z - a j) =
        ∏ i ∈ Finset.univ.erase j, (z - a i) := by
    rw [hprod, mul_comm (z - a j), mul_assoc, Ring.mul_inverse_cancel (z - a j) (hz' j), mul_one]
  rw [← hcancel, ← mul_assoc, Ring.inverse_mul_cancel _ hpunit, one_mul]

/-- For a critical point $z \in \mathcal{B} \cap \mathcal{C}$ of $p(X) = \prod_j (X - a_j)$ in a
unital commutative $C^*$-algebra with dense unit group, $\sum_j (z - a_j)^{-1} = 0$. -/
theorem sum_ringInverse_sub_eq_zero {A : Type*} [CommCStarAlgebra A]
    (hdense : Dense {u : A | IsUnit u}) {n : ℕ} (a : Fin n → A) {z : A}
    (hz : z ∈ unitShiftSet a ∩ cstarCritSet (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)))) :
    ∑ j : Fin n, Ring.inverse (z - a j) = 0 := by
  have hcrit :
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).derivative.eval z = 0 :=
    (mem_cstarCritSet_iff_eval_derivative hdense).mp hz.2
  rw [← ringInverse_prod_mul_derivative_eq_sum a hz.1, hcrit, mul_zero]

/-- Star-weighted zero-sum identity at a critical point $z \in \mathcal{B} \cap \mathcal{C}$:
$\sum_j ((z - a_j)(z - a_j)^*)^{-1} (z - a_j)^* = 0$. -/
theorem sum_ringInverse_mul_star_sub_eq_zero {A : Type*} [CommCStarAlgebra A]
    (hdense : Dense {u : A | IsUnit u}) {n : ℕ} (a : Fin n → A) {z : A}
    (hz : z ∈ unitShiftSet a ∩ cstarCritSet (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)))) :
    ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j) = 0 := by
  rw [← sum_ringInverse_sub_eq_zero hdense a hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu : IsUnit (z - a j) := (mem_unitShiftSet_iff.mp hz.1) j
  have hsu : IsUnit (star (z - a j)) := hu.star
  have hmul : IsUnit ((z - a j) * star (z - a j)) := hu.mul hsu
  have hkey :
      (z - a j) * (Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j)) = 1 := by
    calc (z - a j) * (Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j))
        = Ring.inverse ((z - a j) * star (z - a j)) * ((z - a j) * star (z - a j)) := by ring
      _ = 1 := Ring.inverse_mul_cancel _ hmul
  calc Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j)
      = 1 * (Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j)) := (one_mul _).symm
    _ = (Ring.inverse (z - a j) * (z - a j)) *
          (Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j)) := by
        rw [Ring.inverse_mul_cancel _ hu]
    _ = Ring.inverse (z - a j) *
          ((z - a j) * (Ring.inverse ((z - a j) * star (z - a j)) * star (z - a j))) := by
        rw [mul_assoc]
    _ = Ring.inverse (z - a j) := by rw [hkey, mul_one]

end LogDeriv

/-! ### 3. Strict Positivity of the Gauss--Lucas Weight Sum $\omega_z$ -/

section WeightSum

/-- The Gauss--Lucas weight sum $\omega_z = \sum_{j=0}^{n-1} ((z - a_j)(z - a_j)^*)^{-1}$ in a
unital commutative $C^*$-algebra. -/
noncomputable def gaussLucasWeightSum {A : Type*} [CommCStarAlgebra A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j))

lemma gaussLucasWeightSum_def {A : Type*} [CommCStarAlgebra A] {n : ℕ}
    (a : Fin n → A) (z : A) :
    gaussLucasWeightSum a z = ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j)) :=
  rfl

private lemma isStrictlyPositive_ringInverse_mul_star {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} (hx : IsUnit x) :
    IsStrictlyPositive (Ring.inverse (x * star x)) := by
  have hsq : IsUnit (x * star x) := hx.mul hx.star
  obtain ⟨u, hu⟩ := hsq
  have hu_nonneg : (0 : A) ≤ (u : A) := by
    rw [hu]
    exact mul_star_self_nonneg x
  have hinv_nonneg : (0 : A) ≤ (↑u⁻¹ : A) := CFC.inv_nonneg_of_nonneg u hu_nonneg
  have hrinv : Ring.inverse (x * star x) = (↑u⁻¹ : A) := by
    rw [← hu]
    exact Ring.inverse_unit u
  rw [hrinv]
  exact u⁻¹.isUnit.isStrictlyPositive hinv_nonneg

/-- For $n \ge 1$ and $z \in \mathcal{B}$, the Gauss--Lucas weight sum $\omega_z$ is strictly
positive (positive and invertible). -/
theorem isStrictlyPositive_gaussLucasWeightSum {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (hn : 1 ≤ n) (a : Fin n → A) {z : A}
    (hz : z ∈ unitShiftSet a) : IsStrictlyPositive (gaussLucasWeightSum a z) := by
  have hterm : ∀ j : Fin n, IsStrictlyPositive (Ring.inverse ((z - a j) * star (z - a j))) :=
    fun j ↦ isStrictlyPositive_ringInverse_mul_star ((mem_unitShiftSet_iff.mp hz) j)
  let j₀ : Fin n := ⟨0, hn⟩
  have hle :
      Ring.inverse ((z - a j₀) * star (z - a j₀)) ≤ gaussLucasWeightSum a z := by
    rw [gaussLucasWeightSum_def]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ Ring.inverse ((z - a j) * star (z - a j)))
      (fun j _ ↦ (hterm j).nonneg) (Finset.mem_univ j₀)
  exact IsStrictlyPositive.of_le (hterm j₀) hle

end WeightSum

/-! ### 4. $C^*$-Algebraic Gauss--Lucas Theorem and Boundary Check -/

section GaussLucasTheorem

/-- Explicit positive weights for the $C^*$-algebraic Gauss--Lucas theorem: for $n \ge 1$ and
$z \in \mathcal{B} \cap \mathcal{C}$, the weights
$\omega_j = \omega_z^{-1} ((z - a_j)(z - a_j)^*)^{-1}$ are nonnegative, sum to $1$, and satisfy
$z = \sum_j \omega_j a_j$. -/
theorem cstar_gauss_lucas_weights {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hdense : Dense {u : A | IsUnit u}) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → A) {z : A}
    (hz : z ∈ unitShiftSet a ∩ cstarCritSet (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)))) :
    let ω : Fin n → A :=
      fun j ↦ Ring.inverse (gaussLucasWeightSum a z) *
        Ring.inverse ((z - a j) * star (z - a j))
    (∀ j, 0 ≤ ω j) ∧ z = ∑ j, ω j * a j ∧ ∑ j, ω j = 1 := by
  have hω_sp : IsStrictlyPositive (gaussLucasWeightSum a z) :=
    isStrictlyPositive_gaussLucasWeightSum hn a hz.1
  have hω_inv_nonneg : 0 ≤ Ring.inverse (gaussLucasWeightSum a z) := by
    obtain ⟨u, hu⟩ := hω_sp.isUnit
    have hu_nonneg : (0 : A) ≤ (u : A) := hu ▸ hω_sp.nonneg
    rw [← hu, Ring.inverse_unit u]
    exact CFC.inv_nonneg_of_nonneg u hu_nonneg
  have hterm_nonneg : ∀ j : Fin n, 0 ≤ Ring.inverse ((z - a j) * star (z - a j)) := fun j ↦
    (isStrictlyPositive_ringInverse_mul_star ((mem_unitShiftSet_iff.mp hz.1) j)).nonneg
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (Commute.all _ _).mul_nonneg hω_inv_nonneg (hterm_nonneg j)
  · have hstar_sum :
        ∑ j : Fin n, (z - a j) * Ring.inverse ((z - a j) * star (z - a j)) = 0 := by
      have h0 := congrArg star (sum_ringInverse_mul_star_sub_eq_zero hdense a hz)
      rw [star_zero, star_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, star_star, (IsSelfAdjoint.of_nonneg (hterm_nonneg j)).star_eq]
    have hsplit :
        gaussLucasWeightSum a z * z =
          ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j)) * a j := by
      have hdiff :
          gaussLucasWeightSum a z * z -
            ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j)) * a j = 0 := by
        rw [gaussLucasWeightSum_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
        rw [← hstar_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      exact sub_eq_zero.mp hdiff
    calc z
        = 1 * z := (one_mul z).symm
      _ = (Ring.inverse (gaussLucasWeightSum a z) * gaussLucasWeightSum a z) * z := by
          rw [Ring.inverse_mul_cancel _ hω_sp.isUnit]
      _ = Ring.inverse (gaussLucasWeightSum a z) * (gaussLucasWeightSum a z * z) := by
          rw [mul_assoc]
      _ = Ring.inverse (gaussLucasWeightSum a z) *
            ∑ j : Fin n, Ring.inverse ((z - a j) * star (z - a j)) * a j := by
          rw [hsplit]
      _ = ∑ j : Fin n,
            Ring.inverse (gaussLucasWeightSum a z) *
              Ring.inverse ((z - a j) * star (z - a j)) * a j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc]
  · rw [← Finset.mul_sum, ← gaussLucasWeightSum_def]
    exact Ring.inverse_mul_cancel _ hω_sp.isUnit

/-- **$C^*$-algebraic Gauss--Lucas Theorem**: in a unital commutative ordered $C^*$-algebra with
dense unit group, for every $n \ge 1$, every tuple $a : \mathrm{Fin}\,n \to A$, and every critical
point $z \in \mathcal{B} \cap \mathcal{C}$ of $p(X) = \prod_j (X - a_j)$, $z$ is a positive
$C^*$-convex combination of $a_0, \dots, a_{n-1}$. -/
theorem cstar_gauss_lucas {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hdense : Dense {u : A | IsUnit u}) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → A) {z : A}
    (hz : z ∈ unitShiftSet a ∩ cstarCritSet (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)))) :
    IsPosConvexComb a z := by
  rw [isPosConvexComb_iff]
  exact ⟨_, cstar_gauss_lucas_weights hdense hn a hz⟩

/-- Boundary check for the degree hypothesis $1 \le n$: in any nontrivial ordered ring, no element
is a positive $C^*$-convex combination of the empty tuple $a : \mathrm{Fin}\,0 \to A$. -/
theorem not_isPosConvexComb_zero_of_nontrivial {A : Type*} [Ring A] [PartialOrder A]
    [Nontrivial A] (a : Fin 0 → A) (z : A) : ¬ IsPosConvexComb a z := by
  rw [isPosConvexComb_iff]
  rintro ⟨_, _, _, hsum⟩
  rw [Fin.sum_univ_zero] at hsum
  exact zero_ne_one hsum

end GaussLucasTheorem

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

open scoped ComplexOrder

/-- Non-vacuity witness for `cstar_gauss_lucas` on $\mathbb{C}$: for $p(X) = (X + 1)(X - 1)$,
the unit group of $\mathbb{C}$ is dense, $0 \in \mathcal{B} \cap \mathcal{C}$, and
`IsPosConvexComb ![-1, 1] 0` follows directly from `cstar_gauss_lucas`. -/
theorem cstar_gauss_lucas_witness_complex :
    let a : Fin 2 → ℂ := ![-1, 1]
    Dense {u : ℂ | IsUnit u} ∧
      (0 : ℂ) ∈ unitShiftSet a ∩ cstarCritSet (∏ j : Fin 2, (Polynomial.X - Polynomial.C (a j))) ∧
      IsPosConvexComb a 0 := by
  have hdense : Dense {u : ℂ | IsUnit u} :=
    Ring.hasTopStableRankOne_iff.mp Ring.hasTopStableRankOne_complex
  let a : Fin 2 → ℂ := ![-1, 1]
  have hB : (0 : ℂ) ∈ unitShiftSet a := by
    rw [mem_unitShiftSet_iff]
    intro j
    fin_cases j <;> simp [a]
  have hC :
      (0 : ℂ) ∈ cstarCritSet (∏ j : Fin 2, (Polynomial.X - Polynomial.C (a j))) := by
    rw [mem_cstarCritSet_iff_eval_derivative hdense, eval_derivative_prod_X_sub_C]
    rw [Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1]
    simp [a]
  exact ⟨hdense, ⟨hB, hC⟩, cstar_gauss_lucas hdense (by decide) a ⟨hB, hC⟩⟩

/-- Non-vacuity witness for `cstar_gauss_lucas` on $C([0, 1], \mathbb{C})$ with non-constant roots
$a_0(t) = 1 + t$ and $a_1(t) = -(1 + t)$: the unit group of $C([0, 1], \mathbb{C})$ is norm-dense,
$0 \in \mathcal{B} \cap \mathcal{C}$, and `IsPosConvexComb a 0` follows from
`cstar_gauss_lucas`. -/
theorem cstar_gauss_lucas_witness_continuousMap_unitInterval :
    let f : C(unitInterval, ℂ) :=
      ⟨fun t ↦ (1 : ℂ) + (t : ℝ), by fun_prop⟩
    let a : Fin 2 → C(unitInterval, ℂ) := ![f, -f]
    Dense {u : C(unitInterval, ℂ) | IsUnit u} ∧
      (0 : C(unitInterval, ℂ)) ∈
        unitShiftSet a ∩ cstarCritSet (∏ j : Fin 2, (Polynomial.X - Polynomial.C (a j))) ∧
      IsPosConvexComb a 0 := by
  have hdense : Dense {u : C(unitInterval, ℂ) | IsUnit u} :=
    Ring.hasTopStableRankOne_iff.mp Ring.hasTopStableRankOne_continuousMap_unitInterval_complex
  let f : C(unitInterval, ℂ) := ⟨fun t ↦ (1 : ℂ) + (t : ℝ), by fun_prop⟩
  let a : Fin 2 → C(unitInterval, ℂ) := ![f, -f]
  have hf_unit : IsUnit f := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    intro t hzero
    have hre := congrArg Complex.re hzero
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    change (1 : ℝ) + (t : ℝ) = 0 at hre
    linarith
  have hB : (0 : C(unitInterval, ℂ)) ∈ unitShiftSet a := by
    rw [mem_unitShiftSet_iff]
    intro j
    fin_cases j
    · simpa [a] using hf_unit.neg
    · simpa [a] using hf_unit
  have hC :
      (0 : C(unitInterval, ℂ)) ∈
        cstarCritSet (∏ j : Fin 2, (Polynomial.X - Polynomial.C (a j))) := by
    rw [mem_cstarCritSet_iff_eval_derivative hdense, eval_derivative_prod_X_sub_C]
    rw [Fin.sum_univ_two]
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, he1]
    simp [a]
  exact ⟨hdense, ⟨hB, hC⟩, cstar_gauss_lucas hdense (by decide) a ⟨hB, hC⟩⟩

end Witnesses

end Papers.arxiv_2203_06916
