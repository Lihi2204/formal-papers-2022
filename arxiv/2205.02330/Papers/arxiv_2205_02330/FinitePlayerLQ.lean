module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear-Quadratic Finite-Player Hamiltonian and Repaired Riccati ODE System

This module formalizes Appendix A.1 of Angiuli,
Detering, Fouque, Laurière, and Lin (`arXiv:2205.02330v4`):

1. **Finite-player empirical means and group Hamiltonian**:
   empirical group and population means (`groupEmpMean`, `globalEmpMean`,
   `globalEmpMean_eq_avg_groupEmpMean`), single-player coordinate updates (`updatePlayer`), the
   group Hamiltonian (`finiteGroupHamiltonian`), exact pointwise control minimization
   (`isLeast_finiteGroupHamiltonian_coord`), exact spatial differentiation for arbitrary player
   coordinates (`hasDerivAt_finiteGroupHamiltonian_state_coord`,
   `neg_deriv_finiteGroupHamiltonian_coord_eq`), diagonal specialization yielding the adjoint
   BSDE drift (`hasDerivAt_finiteGroupHamiltonian_state`, `neg_deriv_finiteGroupHamiltonian_eq`),
   and the off-diagonal adjoint discrepancy witness (`paper_nondiag_adjoint_discrepancy`).
2. **Hyperbolic-tangent Riccati solution and repaired finite-player Riccati ODE system**:
   the closed-form hyperbolic-tangent Riccati solution (`riccatiTanh`, `hasDerivAt_riccatiTanh`),
   the repaired finite-player Riccati system (`finiteEta`, `finiteZeta`, `finitePsi`, `finiteXi`,
   `finitePhi`), exact ansatz drift matching (`finiteAnsatz_drift_eq_eqY`), orthogonal
   decomposition (`finiteAnsatz_eq_decomp`), large-$M$ convergence (`tendsto_finiteZeta_atTop`),
   and the explicit discrepancy theorem (`paper_ode1_discrepancy`) documenting the swapped
   right-hand sides in the source preprint's Riccati system.

## Main declarations

* `Papers.arxiv_2205_02330.groupEmpMean`, `Papers.arxiv_2205_02330.globalEmpMean`,
  `Papers.arxiv_2205_02330.globalEmpMean_eq_avg_groupEmpMean`,
  `Papers.arxiv_2205_02330.updatePlayer`,
  `Papers.arxiv_2205_02330.finiteGroupHamiltonian`,
  `Papers.arxiv_2205_02330.isLeast_finiteGroupHamiltonian_coord`,
  `Papers.arxiv_2205_02330.hasDerivAt_finiteGroupHamiltonian_state`,
  `Papers.arxiv_2205_02330.neg_deriv_finiteGroupHamiltonian_eq`,
  `Papers.arxiv_2205_02330.hasDerivAt_finiteGroupHamiltonian_state_coord`,
  `Papers.arxiv_2205_02330.neg_deriv_finiteGroupHamiltonian_coord_eq`,
  `Papers.arxiv_2205_02330.paper_nondiag_adjoint_discrepancy`
* `Papers.arxiv_2205_02330.riccatiTanh`, `Papers.arxiv_2205_02330.hasDerivAt_riccatiTanh`,
  `Papers.arxiv_2205_02330.finiteEta`, `Papers.arxiv_2205_02330.finiteZeta`,
  `Papers.arxiv_2205_02330.finitePsi`, `Papers.arxiv_2205_02330.finiteXi`,
  `Papers.arxiv_2205_02330.finitePhi`, `Papers.arxiv_2205_02330.hasDerivAt_finitePhi`,
  `Papers.arxiv_2205_02330.hasDerivAt_finiteXi`,
  `Papers.arxiv_2205_02330.hasDerivAt_finiteZeta`,
  `Papers.arxiv_2205_02330.finiteAnsatz_drift_eq_eqY`,
  `Papers.arxiv_2205_02330.paper_ode1_discrepancy`,
  `Papers.arxiv_2205_02330.tendsto_finiteZeta_atTop`,
  `Papers.arxiv_2205_02330.finiteAnsatz_eq_decomp`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v4`):
  * , , , :
    finite-player Hamiltonian, general and diagonal adjoint BSDE drifts, and repaired Riccati ODE
    system.

## Formalization notes

* In  (`main.tex`, lines 647–650), when
  differentiating $H^{m,n}$ with respect to $x^{m',n'}$ for the adjoint BSDE drift
  $-\partial_{x^{m',n'}} H^{m,n}$, the source preprint prints the Kronecker deltas
  $\delta_{\{m'=m, k=n'=n\}}$ and $\delta_{\{m'=m, n'=n\}}$ instead of
  $\delta_{\{m'=m, k=n'\}}$ and $\delta_{\{m'=m\}}$. Both expressions agree on the diagonal
  $(m', n') = (m, n)$ used in  (line 657), so the diagonal adjoint drift and
  subsequent Riccati analysis are unaffected, while off the diagonal when $m' = m$ and $n' \ne n$
  the printed expression omits the $c_2 \bar{\mu}^m$ term (as well as the $c_1$ indicator at
  $k = n'$). See `hasDerivAt_finiteGroupHamiltonian_state_coord`,
  `neg_deriv_finiteGroupHamiltonian_coord_eq`, and `paper_nondiag_adjoint_discrepancy`.
* In  (lines 700–712 of `arXiv:2205.02330v4`, equation ),
  matching the ansatz drift for $Y^{m,n}_t = \eta_t X^{m,n}_t + \phi_t \bar{\mu}_t + \xi_t
  \bar{\mu}^m_t$ against  yields $\phi'_t - \phi_t^2 - 2\phi_t(\eta_t + \xi_t) =
  c_1(1 - 1/M)$ and $\xi'_t - \xi_t^2 - 2\eta_t\xi_t = -c_2 + c_1/M$, hence
  $\zeta'_t - \zeta_t^2 = -c_2 - (1 - 1/M)c_1$ for $\zeta_t = \eta_t + \xi_t$. The source preprint
  prints the right-hand sides of the $\phi$ and $\xi$ equations swapped (and writes
  $\eta_t + \phi_t$ instead of $\eta_t + \xi_t$ on line 701), leading to
  $\zeta'_t - \zeta_t^2 = -c_1/M$ and the claim that $\zeta_t \to 0$ as $M \to \infty$; in fact
  $\zeta_t$ converges to $\mathrm{riccatiTanh}(c_1 + c_2, T, t) > 0$ for $t < T$. See
  `paper_ode1_discrepancy` and `tendsto_finiteZeta_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02330

open Filter Set Finset
open scoped Topology

/-! ### 1. Empirical Means and Finite-Player Group Hamiltonian -/

/-- Empirical mean $\bar{\mu}^m = \frac{1}{N} \sum_{n=1}^N x^{m,n}$ of group `m` in a
population of `M` groups of `N` players. -/
def groupEmpMean {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, x m n

/-- Definitional unfolding of `groupEmpMean`. -/
theorem groupEmpMean_def {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) :
    groupEmpMean x m = (1 / (N : ℝ)) * ∑ n : Fin N, x m n := by rfl

/-- Pointwise evaluation of `groupEmpMean`. -/
@[simp, grind =]
theorem groupEmpMean_apply {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) :
    groupEmpMean x m = (1 / (N : ℝ)) * ∑ n : Fin N, x m n := by rfl

/-- Global population empirical mean
$\bar{\mu} = \frac{1}{MN} \sum_{m=1}^M \sum_{n=1}^N x^{m,n}$. -/
def globalEmpMean {M N : ℕ} (x : Fin M → Fin N → ℝ) : ℝ :=
  (1 / ((M : ℝ) * (N : ℝ))) * ∑ m : Fin M, ∑ n : Fin N, x m n

/-- Definitional unfolding of `globalEmpMean`. -/
theorem globalEmpMean_def {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    globalEmpMean x = (1 / ((M : ℝ) * (N : ℝ))) * ∑ m : Fin M, ∑ n : Fin N, x m n := by rfl

/-- Pointwise evaluation of `globalEmpMean`. -/
@[simp, grind =]
theorem globalEmpMean_apply {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    globalEmpMean x = (1 / ((M : ℝ) * (N : ℝ))) * ∑ m : Fin M, ∑ n : Fin N, x m n := by rfl

/-- The global empirical mean equals the average of the group empirical means. -/
theorem globalEmpMean_eq_avg_groupEmpMean {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    globalEmpMean x = (1 / (M : ℝ)) * ∑ m : Fin M, groupEmpMean x m := by
  simp only [globalEmpMean_apply, groupEmpMean_apply, ← Finset.mul_sum]
  ring

/-- Single-player coordinate update of a state or control array `x : Fin M → Fin N → ℝ` at
player `(m, n)`. -/
def updatePlayer {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) (v : ℝ) :
    Fin M → Fin N → ℝ :=
  fun m' n' ↦ if m' = m ∧ n' = n then v else x m' n'

/-- Definitional unfolding of `updatePlayer`. -/
theorem updatePlayer_def {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) (v : ℝ) :
    updatePlayer x m n v = fun m' n' ↦ if m' = m ∧ n' = n then v else x m' n' := by rfl

/-- Pointwise evaluation of `updatePlayer`. -/
@[simp, grind =]
theorem updatePlayer_apply {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) (v : ℝ)
    (m' : Fin M) (n' : Fin N) :
    updatePlayer x m n v m' n' = if m' = m ∧ n' = n then v else x m' n' := by rfl

/-- Updating player `(m, n)` to its existing value leaves the array unchanged. -/
@[simp]
theorem updatePlayer_self {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    updatePlayer x m n (x m n) = x := by
  ext m' n'
  by_cases h : m' = m ∧ n' = n
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Group Hamiltonian $H^{m,n}$ for group `m` and player index `n` in the finite-player LQ game. -/
def finiteGroupHamiltonian {M N : ℕ} (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) : ℝ :=
  (∑ m' : Fin M, ∑ n' : Fin N, α m' n' * y m m' n n') +
    (∑ k : Fin N, (1 / 2) * (α m k) ^ 2) +
    (c₁ / 2) * (∑ k : Fin N, (globalEmpMean x - x m k) ^ 2) +
    (c₂ / 2) * (N : ℝ) * (groupEmpMean x m) ^ 2

/-- Definitional unfolding of `finiteGroupHamiltonian`. -/
theorem finiteGroupHamiltonian_def {M N : ℕ} (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    finiteGroupHamiltonian c₁ c₂ m n x α y =
      (∑ m' : Fin M, ∑ n' : Fin N, α m' n' * y m m' n n') +
        (∑ k : Fin N, (1 / 2) * (α m k) ^ 2) +
        (c₁ / 2) * (∑ k : Fin N, (globalEmpMean x - x m k) ^ 2) +
        (c₂ / 2) * (N : ℝ) * (groupEmpMean x m) ^ 2 := by rfl

/-- Pointwise evaluation of `finiteGroupHamiltonian`. -/
@[simp, grind =]
theorem finiteGroupHamiltonian_apply {M N : ℕ} (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    finiteGroupHamiltonian c₁ c₂ m n x α y =
      (∑ m' : Fin M, ∑ n' : Fin N, α m' n' * y m m' n n') +
        (∑ k : Fin N, (1 / 2) * (α m k) ^ 2) +
        (c₁ / 2) * (∑ k : Fin N, (globalEmpMean x - x m k) ^ 2) +
        (c₂ / 2) * (N : ℝ) * (groupEmpMean x m) ^ 2 := by rfl

private lemma sum_updatePlayer_row {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N)
    (v : ℝ) :
    (∑ k : Fin N, updatePlayer x m n v m k) = (∑ k : Fin N, x m k) + (v - x m n) := by
  have h1 : (∑ k : Fin N, updatePlayer x m n v m k) =
      updatePlayer x m n v m n + ∑ k ∈ Finset.univ.erase n, updatePlayer x m n v m k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ n)).symm
  have h2 : (∑ k : Fin N, x m k) = x m n + ∑ k ∈ Finset.univ.erase n, x m k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ n)).symm
  have h3 : ∑ k ∈ Finset.univ.erase n, updatePlayer x m n v m k =
      ∑ k ∈ Finset.univ.erase n, x m k :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [Finset.ne_of_mem_erase hk]
  rw [h1, h2, h3]; simp; ring

private lemma sum_updatePlayer_all {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N)
    (v : ℝ) :
    (∑ m' : Fin M, ∑ n' : Fin N, updatePlayer x m n v m' n') =
      (∑ m' : Fin M, ∑ n' : Fin N, x m' n') + (v - x m n) := by
  have h1 : (∑ m' : Fin M, ∑ n' : Fin N, updatePlayer x m n v m' n') =
      (∑ n' : Fin N, updatePlayer x m n v m n') +
        ∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, updatePlayer x m n v m' n' :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
  have h2 : (∑ m' : Fin M, ∑ n' : Fin N, x m' n') =
      (∑ n' : Fin N, x m n') + ∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, x m' n' :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
  have h3 : (∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, updatePlayer x m n v m' n') =
      ∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, x m' n' :=
    Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun n' _ ↦ by
      simp [Finset.ne_of_mem_erase hm']
  rw [h1, h2, h3, sum_updatePlayer_row]; ring

/-- Exact pointwise minimization of the finite-player group Hamiltonian in control coordinate
`α m n` occurs at `a = -y m m n n`. -/
theorem isLeast_finiteGroupHamiltonian_coord {M N : ℕ} (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    IsLeast
      (Set.range fun a : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n x (updatePlayer α m n a) y)
      (finiteGroupHamiltonian c₁ c₂ m n x (updatePlayer α m n (-y m m n n)) y) := by
  refine ⟨⟨-y m m n n, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hlin : (∑ m' : Fin M, ∑ n' : Fin N, updatePlayer α m n a m' n' * y m m' n n') -
      (∑ m' : Fin M, ∑ n' : Fin N, updatePlayer α m n (-y m m n n) m' n' * y m m' n n') =
      (a + y m m n n) * y m m n n := by
    have hsplit (v : ℝ) : (∑ m' : Fin M, ∑ n' : Fin N, updatePlayer α m n v m' n' * y m m' n n') =
        v * y m m n n +
          (∑ k ∈ Finset.univ.erase n, α m k * y m m n k) +
          (∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, α m' n' * y m m' n n') := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hrow : (∑ n' : Fin N, updatePlayer α m n v m n' * y m m n n') =
          v * y m m n n + ∑ k ∈ Finset.univ.erase n, α m k * y m m n k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
        simp only [updatePlayer_apply, and_self, ↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
      have hother :
          (∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, updatePlayer α m n v m' n' * y m m' n n') =
          ∑ m' ∈ Finset.univ.erase m, ∑ n' : Fin N, α m' n' * y m m' n n' :=
        Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun n' _ ↦ by
          simp [Finset.ne_of_mem_erase hm']
      rw [hrow, hother]
    rw [hsplit a, hsplit (-y m m n n)]; ring
  have hquad : (∑ k : Fin N, (1 / 2) * (updatePlayer α m n a m k) ^ 2) -
      (∑ k : Fin N, (1 / 2) * (updatePlayer α m n (-y m m n n) m k) ^ 2) =
      (1 / 2) * (a ^ 2 - (y m m n n) ^ 2) := by
    have hq (v : ℝ) : (∑ k : Fin N, (1 / 2) * (updatePlayer α m n v m k) ^ 2) =
        (1 / 2) * v ^ 2 + ∑ k ∈ Finset.univ.erase n, (1 / 2) * (α m k) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      simp only [updatePlayer_apply, and_self, ↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hq a, hq (-y m m n n)]; ring
  have hdiff : finiteGroupHamiltonian c₁ c₂ m n x (updatePlayer α m n a) y -
      finiteGroupHamiltonian c₁ c₂ m n x (updatePlayer α m n (-y m m n n)) y =
      (1 / 2) * (a + y m m n n) ^ 2 := by
    simp only [finiteGroupHamiltonian_apply]
    linarith [hlin, hquad]
  nlinarith [sq_nonneg (a + y m m n n)]

/-- Exact derivative of the group Hamiltonian with respect to player `(m, n)`'s state coordinate,
yielding the diagonal adjoint BSDE drift. -/
theorem hasDerivAt_finiteGroupHamiltonian_state {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N) (x α : Fin M → Fin N → ℝ)
    (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    HasDerivAt (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m n z) α y)
      (-(c₁ * ((1 - 1 / (M : ℝ)) * globalEmpMean x + (1 / (M : ℝ)) * groupEmpMean x m - x m n) -
        c₂ * groupEmpMean x m)) (x m n) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hd_group : HasDerivAt (fun z : ℝ ↦ groupEmpMean (updatePlayer x m n z) m)
      (1 / (N : ℝ)) (x m n) := by
    have heq : (fun z : ℝ ↦ groupEmpMean (updatePlayer x m n z) m) =
        fun z ↦ (1 / (N : ℝ)) * ((∑ k : Fin N, x m k) + (z - x m n)) := by
      ext z; simp only [groupEmpMean_apply, sum_updatePlayer_row]
    rw [heq]
    have h := (((hasDerivAt_id (x m n)).sub_const (x m n)).const_add
      (∑ k : Fin N, x m k)).const_mul (1 / (N : ℝ))
    simpa using h
  have hd_global : HasDerivAt (fun z : ℝ ↦ globalEmpMean (updatePlayer x m n z))
      (1 / ((M : ℝ) * (N : ℝ))) (x m n) := by
    have heq : (fun z : ℝ ↦ globalEmpMean (updatePlayer x m n z)) =
        fun z ↦ (1 / ((M : ℝ) * (N : ℝ))) *
          ((∑ m' : Fin M, ∑ n' : Fin N, x m' n') + (z - x m n)) := by
      ext z; simp only [globalEmpMean_apply, sum_updatePlayer_all]
    rw [heq]
    have h := (((hasDerivAt_id (x m n)).sub_const (x m n)).const_add
      (∑ m' : Fin M, ∑ n' : Fin N, x m' n')).const_mul (1 / ((M : ℝ) * (N : ℝ)))
    simpa using h
  have hd_coord (k : Fin N) : HasDerivAt (fun z : ℝ ↦ updatePlayer x m n z m k)
      (if k = n then (1 : ℝ) else 0) (x m n) := by
    by_cases hk : k = n
    · subst hk
      have heq : (fun z : ℝ ↦ updatePlayer x m k z m k) = id := by ext z; simp
      rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact hasDerivAt_id (x m k)
    · have heq : (fun z : ℝ ↦ updatePlayer x m n z m k) = fun _ ↦ x m k := by
        ext z; simp [hk]
      rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact hasDerivAt_const (x m n) (x m k)
  have hd_term (k : Fin N) :
      HasDerivAt (fun z : ℝ ↦ (globalEmpMean (updatePlayer x m n z) - updatePlayer x m n z m k) ^ 2)
        (2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0)) (x m n) := by
    have hsub : HasDerivAt
        (fun z : ℝ ↦ globalEmpMean (updatePlayer x m n z) - updatePlayer x m n z m k)
        (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0) (x m n) :=
      hd_global.sub (hd_coord k)
    have hsq := hsub.pow 2
    have hval : globalEmpMean (updatePlayer x m n (x m n)) - updatePlayer x m n (x m n) m k =
        globalEmpMean x - x m k := by rw [updatePlayer_self]
    refine hsq.congr_deriv ?_
    rw [hval]; ring
  have hd_sum :
      HasDerivAt (fun z : ℝ ↦
          ∑ k : Fin N, (globalEmpMean (updatePlayer x m n z) - updatePlayer x m n z m k) ^ 2)
        (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0)) (x m n) :=
    HasDerivAt.fun_sum fun k _ ↦ hd_term k
  have hd_c1 := hd_sum.const_mul (c₁ / 2)
  have hd_c2 :
      HasDerivAt (fun z : ℝ ↦ (c₂ / 2) * (N : ℝ) * (groupEmpMean (updatePlayer x m n z) m) ^ 2)
        ((c₂ / 2) * (N : ℝ) * (2 * groupEmpMean x m * (1 / (N : ℝ)))) (x m n) := by
    have hsq := (hd_group.pow 2).const_mul ((c₂ / 2) * (N : ℝ))
    refine hsq.congr_deriv ?_
    simp only [updatePlayer_self]; ring
  have hd_const := hasDerivAt_const (x m n)
    ((∑ m' : Fin M, ∑ n' : Fin N, α m' n' * y m m' n n') + ∑ k : Fin N, (1 / 2) * (α m k) ^ 2)
  have hd_all : HasDerivAt
      (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m n z) α y)
      (0 + c₁ / 2 * (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0)) +
        (c₂ / 2) * (N : ℝ) * (2 * groupEmpMean x m * (1 / (N : ℝ)))) (x m n) :=
    (hd_const.add hd_c1).add hd_c2
  refine hd_all.congr_deriv ?_
  have hsum_eval :
      (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
        (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0)) =
      2 * ((1 / (M : ℝ)) * globalEmpMean x - (1 / (M : ℝ)) * groupEmpMean x m -
        (globalEmpMean x - x m n)) := by
    have hexpand : ∀ k : Fin N,
        2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if k = n then (1 : ℝ) else 0) =
        (2 / ((M : ℝ) * (N : ℝ))) * globalEmpMean x -
          (2 / ((M : ℝ) * (N : ℝ))) * x m k -
          (if k = n then 2 * (globalEmpMean x - x m k) else 0) := fun k ↦ by
      split_ifs <;> ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have hgm : ∑ k : Fin N, x m k = (N : ℝ) * groupEmpMean x m := by
      simp only [groupEmpMean_apply]; field_simp [hN0]
    rw [hgm]
    field_simp [hM0, hN0]
  rw [zero_add, hsum_eval]
  field_simp [hM0, hN0]
  ring

/-- Negative spatial derivative of the finite-player group Hamiltonian at `x m n`, matching
the diagonal adjoint BSDE drift. -/
theorem neg_deriv_finiteGroupHamiltonian_eq {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N) (x α : Fin M → Fin N → ℝ)
    (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    -deriv (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m n z) α y) (x m n) =
      c₁ * ((1 - 1 / (M : ℝ)) * globalEmpMean x + (1 / (M : ℝ)) * groupEmpMean x m - x m n) -
        c₂ * groupEmpMean x m := by
  rw [(hasDerivAt_finiteGroupHamiltonian_state hM hN c₁ c₂ m n x α y).deriv, neg_neg]

/-- Exact spatial derivative of the finite-player group Hamiltonian $H^{m,n}$ with respect to an
arbitrary player's state coordinate $x^{m',n'}$: when $m' = m$, differentiating produces the
group-internal adjoint drift depending on $n'$ (including the $c_2 \bar{\mu}^m$ term); when
$m' \ne m$, only the global mean contributes. -/
theorem hasDerivAt_finiteGroupHamiltonian_state_coord {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N) (m' : Fin M) (n' : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    HasDerivAt (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m' n' z) α y)
      (if m' = m then
        -(c₁ * ((1 - 1 / (M : ℝ)) * globalEmpMean x + (1 / (M : ℝ)) * groupEmpMean x m -
            x m n') -
          c₂ * groupEmpMean x m)
      else
        c₁ * (1 / (M : ℝ)) * (globalEmpMean x - groupEmpMean x m))
      (x m' n') := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hd_group : HasDerivAt (fun z : ℝ ↦ groupEmpMean (updatePlayer x m' n' z) m)
      (if m' = m then 1 / (N : ℝ) else 0) (x m' n') := by
    by_cases hm : m' = m
    · subst hm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have heq : (fun z : ℝ ↦ groupEmpMean (updatePlayer x m' n' z) m') =
          fun z ↦ (1 / (N : ℝ)) * ((∑ k : Fin N, x m' k) + (z - x m' n')) := by
        ext z; simp only [groupEmpMean_apply, sum_updatePlayer_row]
      rw [heq]
      have h := (((hasDerivAt_id (x m' n')).sub_const (x m' n')).const_add
        (∑ k : Fin N, x m' k)).const_mul (1 / (N : ℝ))
      simpa using h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have heq : (fun z : ℝ ↦ groupEmpMean (updatePlayer x m' n' z) m) =
          fun _ ↦ groupEmpMean x m := by
        ext z
        simp only [groupEmpMean_apply]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : ¬(m = m' ∧ k = n') := fun ⟨h1, _⟩ ↦ hm h1.symm
        simp [hne]
      rw [heq]
      exact hasDerivAt_const (x m' n') (groupEmpMean x m)
  have hd_global : HasDerivAt (fun z : ℝ ↦ globalEmpMean (updatePlayer x m' n' z))
      (1 / ((M : ℝ) * (N : ℝ))) (x m' n') := by
    have heq : (fun z : ℝ ↦ globalEmpMean (updatePlayer x m' n' z)) =
        fun z ↦ (1 / ((M : ℝ) * (N : ℝ))) *
          ((∑ m'' : Fin M, ∑ n'' : Fin N, x m'' n'') + (z - x m' n')) := by
      ext z; simp only [globalEmpMean_apply, sum_updatePlayer_all]
    rw [heq]
    have h := (((hasDerivAt_id (x m' n')).sub_const (x m' n')).const_add
      (∑ m'' : Fin M, ∑ n'' : Fin N, x m'' n'')).const_mul (1 / ((M : ℝ) * (N : ℝ)))
    simpa using h
  have hd_coord (k : Fin N) : HasDerivAt (fun z : ℝ ↦ updatePlayer x m' n' z m k)
      (if m' = m ∧ k = n' then (1 : ℝ) else 0) (x m' n') := by
    by_cases hk : m' = m ∧ k = n'
    · rcases hk with ⟨rfl, rfl⟩
      have heq : (fun z : ℝ ↦ updatePlayer x m' k z m' k) = id := by ext z; simp
      rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
      exact hasDerivAt_id (x m' k)
    · have hne : ¬(m = m' ∧ k = n') := fun ⟨h1, h2⟩ ↦ hk ⟨h1.symm, h2⟩
      have heq : (fun z : ℝ ↦ updatePlayer x m' n' z m k) = fun _ ↦ x m k := by
        ext z; simp [hne]
      rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact hasDerivAt_const (x m' n') (x m k)
  have hd_term (k : Fin N) :
      HasDerivAt
        (fun z : ℝ ↦ (globalEmpMean (updatePlayer x m' n' z) - updatePlayer x m' n' z m k) ^ 2)
        (2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0)) (x m' n') := by
    have hsub : HasDerivAt
        (fun z : ℝ ↦ globalEmpMean (updatePlayer x m' n' z) - updatePlayer x m' n' z m k)
        (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0) (x m' n') :=
      hd_global.sub (hd_coord k)
    have hsq := hsub.pow 2
    have hval : globalEmpMean (updatePlayer x m' n' (x m' n')) -
        updatePlayer x m' n' (x m' n') m k = globalEmpMean x - x m k := by
      rw [updatePlayer_self]
    refine hsq.congr_deriv ?_
    rw [hval]; ring
  have hd_sum :
      HasDerivAt (fun z : ℝ ↦
          ∑ k : Fin N, (globalEmpMean (updatePlayer x m' n' z) - updatePlayer x m' n' z m k) ^ 2)
        (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0)) (x m' n') :=
    HasDerivAt.fun_sum fun k _ ↦ hd_term k
  have hd_c1 := hd_sum.const_mul (c₁ / 2)
  have hd_c2 :
      HasDerivAt (fun z : ℝ ↦ (c₂ / 2) * (N : ℝ) * (groupEmpMean (updatePlayer x m' n' z) m) ^ 2)
        ((c₂ / 2) * (N : ℝ) * (2 * groupEmpMean x m *
          (if m' = m then 1 / (N : ℝ) else 0))) (x m' n') := by
    have hsq := (hd_group.pow 2).const_mul ((c₂ / 2) * (N : ℝ))
    refine hsq.congr_deriv ?_
    simp only [updatePlayer_self]; ring
  have hd_const := hasDerivAt_const (x m' n')
    ((∑ m'' : Fin M, ∑ n'' : Fin N, α m'' n'' * y m m'' n n'') +
      ∑ k : Fin N, (1 / 2) * (α m k) ^ 2)
  have hd_all : HasDerivAt
      (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m' n' z) α y)
      (0 + c₁ / 2 * (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0)) +
        (c₂ / 2) * (N : ℝ) * (2 * groupEmpMean x m *
          (if m' = m then 1 / (N : ℝ) else 0))) (x m' n') :=
    (hd_const.add hd_c1).add hd_c2
  refine hd_all.congr_deriv ?_
  have hgm : ∑ k : Fin N, x m k = (N : ℝ) * groupEmpMean x m := by
    simp only [groupEmpMean_apply]; field_simp [hN0]
  by_cases hm : m' = m
  · subst hm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum_eval :
        (∑ k : Fin N, 2 * (globalEmpMean x - x m' k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if m' = m' ∧ k = n' then (1 : ℝ) else 0)) =
        2 * ((1 / (M : ℝ)) * globalEmpMean x - (1 / (M : ℝ)) * groupEmpMean x m' -
          (globalEmpMean x - x m' n')) := by
      have hexpand : ∀ k : Fin N,
          2 * (globalEmpMean x - x m' k) *
            (1 / ((M : ℝ) * (N : ℝ)) - if m' = m' ∧ k = n' then (1 : ℝ) else 0) =
          (2 / ((M : ℝ) * (N : ℝ))) * globalEmpMean x -
            (2 / ((M : ℝ) * (N : ℝ))) * x m' k -
            (if k = n' then 2 * (globalEmpMean x - x m' k) else 0) := fun k ↦ by
        by_cases hk : k = n'
        · subst hk; simp; ring
        · simp [hk]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hexpand k]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [hgm]
      field_simp [hM0, hN0]
    rw [zero_add, hsum_eval]
    field_simp [hM0, hN0]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hsum_eval :
        (∑ k : Fin N, 2 * (globalEmpMean x - x m k) *
          (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0)) =
        2 * (1 / (M : ℝ)) * (globalEmpMean x - groupEmpMean x m) := by
      have hexpand : ∀ k : Fin N,
          2 * (globalEmpMean x - x m k) *
            (1 / ((M : ℝ) * (N : ℝ)) - if m' = m ∧ k = n' then (1 : ℝ) else 0) =
          (2 / ((M : ℝ) * (N : ℝ))) * globalEmpMean x -
            (2 / ((M : ℝ) * (N : ℝ))) * x m k := fun k ↦ by
        have hfalse : ¬(m' = m ∧ k = n') := fun ⟨h1, _⟩ ↦ hm h1
        simp [hfalse]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hexpand k]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hgm]
      field_simp [hM0, hN0]
    rw [zero_add, hsum_eval]
    ring

/-- Negative spatial derivative of the finite-player group Hamiltonian $H^{m,n}$ with respect to
an arbitrary player's state coordinate $x^{m',n'}$, giving the exact adjoint BSDE drift. -/
theorem neg_deriv_finiteGroupHamiltonian_coord_eq {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    (c₁ c₂ : ℝ) (m : Fin M) (n : Fin N) (m' : Fin M) (n' : Fin N)
    (x α : Fin M → Fin N → ℝ) (y : Fin M → Fin M → Fin N → Fin N → ℝ) :
    -deriv (fun z : ℝ ↦ finiteGroupHamiltonian c₁ c₂ m n (updatePlayer x m' n' z) α y)
        (x m' n') =
      if m' = m then
        c₁ * ((1 - 1 / (M : ℝ)) * globalEmpMean x + (1 / (M : ℝ)) * groupEmpMean x m -
            x m n') -
          c₂ * groupEmpMean x m
      else
        c₁ * (1 / (M : ℝ)) * (groupEmpMean x m - globalEmpMean x) := by
  rw [(hasDerivAt_finiteGroupHamiltonian_state_coord hM hN c₁ c₂ m n m' n' x α y).deriv]
  split_ifs <;> ring

/-- Off-diagonal adjoint discrepancy witness (`main.tex`,
lines 648–650): at `M = 2, N = 2, m = 0, n = 0, m' = 0, n' = 1, c₁ = 1, c₂ = 1` with `x _ _ = 1`,
the true negative partial derivative `-∂_{x^{0,1}} H^{0,0}` equals `-1`, whereas the printed
formula using $\delta_{\{m'=m, k=n'=n\}}$ and $\delta_{\{m'=m, n'=n\}}$ evaluates to `0`. -/
theorem paper_nondiag_adjoint_discrepancy
    (α : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) :
    let x : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let m : Fin 2 := 0
    let n : Fin 2 := 0
    let m' : Fin 2 := 0
    let n' : Fin 2 := 1
    let printed : ℝ :=
      -((1 : ℝ) * ∑ k : Fin 2, (globalEmpMean x - x m k) *
          (1 / ((2 : ℝ) * 2) - if m' = m ∧ k = n' ∧ n' = n then (1 : ℝ) else 0) +
        (1 : ℝ) * 2 * groupEmpMean x m *
          ((1 / (2 : ℝ)) * if m' = m ∧ n' = n then (1 : ℝ) else 0))
    (-deriv (fun z : ℝ ↦ finiteGroupHamiltonian 1 1 m n (updatePlayer x m' n' z) α y)
        (x m' n') = -1) ∧
      printed = 0 ∧
      (-deriv (fun z : ℝ ↦ finiteGroupHamiltonian 1 1 m n (updatePlayer x m' n' z) α y)
          (x m' n') ≠ printed) := by
  intro x m n m' n' printed
  have hgm : groupEmpMean x m = 1 := by
    simp only [x, groupEmpMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hgl : globalEmpMean x = 1 := by
    simp only [globalEmpMean_apply, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have htrue :
      -deriv (fun z : ℝ ↦ finiteGroupHamiltonian 1 1 m n (updatePlayer x m' n' z) α y)
          (x m' n') = -1 := by
    rw [neg_deriv_finiteGroupHamiltonian_coord_eq (by decide) (by decide) 1 1 m n m' n' x α y]
    have hmm : m' = m := rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmm h, hgl, hgm]
    norm_num [x]
  have hprinted : printed = 0 := by
    dsimp only [printed]
    rw [hgl, hgm]
    simp only [x, sub_self, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    have hne : ¬(m' = m ∧ n' = n) := by decide
    simp [hne]
  exact ⟨htrue, hprinted, by rw [htrue, hprinted]; norm_num⟩

/-! ### 2. Hyperbolic-Tangent Riccati Solution and Repaired Finite-Player Riccati ODE System -/

/-- Closed-form hyperbolic-tangent solution of the scalar terminal Riccati ODE
$\eta'_t - \eta_t^2 = -c$ with $\eta_T = 0$:
$$\mathrm{riccatiTanh}(c, T, t) = \sqrt{c} \, \frac{e^{2\sqrt{c}(T - t)} - 1}
{e^{2\sqrt{c}(T - t)} + 1}.$$ -/
def riccatiTanh (c T t : ℝ) : ℝ :=
  Real.sqrt c * (Real.exp (2 * Real.sqrt c * (T - t)) - 1) /
    (Real.exp (2 * Real.sqrt c * (T - t)) + 1)

/-- Definitional unfolding of `riccatiTanh`. -/
theorem riccatiTanh_def (c T t : ℝ) :
    riccatiTanh c T t =
      Real.sqrt c * (Real.exp (2 * Real.sqrt c * (T - t)) - 1) /
        (Real.exp (2 * Real.sqrt c * (T - t)) + 1) := by rfl

/-- Pointwise evaluation of `riccatiTanh`. -/
@[simp, grind =]
theorem riccatiTanh_apply (c T t : ℝ) :
    riccatiTanh c T t =
      Real.sqrt c * (Real.exp (2 * Real.sqrt c * (T - t)) - 1) /
        (Real.exp (2 * Real.sqrt c * (T - t)) + 1) := by rfl

/-- Terminal condition `riccatiTanh c T T = 0`. -/
theorem riccatiTanh_terminal (c T : ℝ) : riccatiTanh c T T = 0 := by
  simp [riccatiTanh_apply]

/-- At `c = 0`, `riccatiTanh 0 T t = 0`. -/
theorem riccatiTanh_zero (T t : ℝ) : riccatiTanh 0 T t = 0 := by
  simp [riccatiTanh_apply]

/-- Equivalence between `riccatiTanh` and `√c * tanh (√c * (T - t))`. -/
theorem riccatiTanh_eq_sqrt_mul_tanh (c T t : ℝ) :
    riccatiTanh c T t = Real.sqrt c * Real.tanh (Real.sqrt c * (T - t)) := by
  set u := Real.sqrt c * (T - t)
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have hden2 : Real.exp (2 * u) + 1 ≠ 0 := by positivity
  have h2u : 2 * Real.sqrt c * (T - t) = 2 * u := by ring
  rw [riccatiTanh_apply, h2u, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hmul : (Real.exp u - Real.exp (-u)) / 2 / ((Real.exp u + Real.exp (-u)) / 2) =
      (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    have he1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [two_mul, Real.exp_add]
    have he2 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdiv : (Real.exp u - Real.exp (-u)) / 2 / ((Real.exp u + Real.exp (-u)) / 2) =
        (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) := by
      field_simp
    rw [hdiv, div_eq_div_iff hden hden2]
    calc (Real.exp u - Real.exp (-u)) * (Real.exp (2 * u) + 1)
        = (Real.exp u - Real.exp (-u)) * (Real.exp u * Real.exp u + 1) := by rw [he1]
      _ = Real.exp u * Real.exp u * Real.exp u - Real.exp u * (Real.exp u * Real.exp (-u)) +
            Real.exp u - Real.exp (-u) := by ring
      _ = Real.exp u * Real.exp u * Real.exp u - Real.exp u + Real.exp u - Real.exp (-u) := by
          rw [he2]; ring
      _ = Real.exp u * Real.exp u * Real.exp u + Real.exp u * Real.exp u * Real.exp (-u) -
            Real.exp u - Real.exp (-u) := by
          have : Real.exp u * Real.exp u * Real.exp (-u) = Real.exp u := by
            rw [mul_assoc, he2, mul_one]
          rw [this]; ring
      _ = (Real.exp u * Real.exp u - 1) * (Real.exp u + Real.exp (-u)) := by ring
      _ = (Real.exp (2 * u) - 1) * (Real.exp u + Real.exp (-u)) := by rw [he1]
  rw [hmul, mul_div_assoc]

/-- Nonnegativity of `riccatiTanh c T t` for `t ≤ T`. -/
theorem riccatiTanh_nonneg {c T t : ℝ} (ht : t ≤ T) :
    0 ≤ riccatiTanh c T t := by
  rw [riccatiTanh_apply]
  have hexp : 1 ≤ Real.exp (2 * Real.sqrt c * (T - t)) :=
    Real.one_le_exp (by nlinarith [Real.sqrt_nonneg c, sub_nonneg.mpr ht])
  have hden : 0 < Real.exp (2 * Real.sqrt c * (T - t)) + 1 := by positivity
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg c) (sub_nonneg.mpr hexp)) hden.le

/-- Strict positivity of `riccatiTanh c T t` for `0 < c` and `t < T`. -/
theorem riccatiTanh_pos {c T t : ℝ} (hc : 0 < c) (ht : t < T) :
    0 < riccatiTanh c T t := by
  rw [riccatiTanh_apply]
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hexp : 1 < Real.exp (2 * Real.sqrt c * (T - t)) :=
    Real.one_lt_exp_iff.mpr (by nlinarith [sub_pos.mpr ht])
  have hden : 0 < Real.exp (2 * Real.sqrt c * (T - t)) + 1 := by positivity
  exact div_pos (mul_pos hsq (sub_pos.mpr hexp)) hden

/-- Global uniform bound `|riccatiTanh c T t| ≤ √c` for all `t : ℝ`. -/
theorem abs_riccatiTanh_le_sqrt (c T t : ℝ) :
    |riccatiTanh c T t| ≤ Real.sqrt c := by
  rw [riccatiTanh_apply, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
  have hexp : 0 < Real.exp (2 * Real.sqrt c * (T - t)) := Real.exp_pos _
  have hden : 0 < Real.exp (2 * Real.sqrt c * (T - t)) + 1 := by linarith
  rw [abs_of_pos hden, div_le_iff₀ hden]
  have habs : |Real.exp (2 * Real.sqrt c * (T - t)) - 1| ≤
      Real.exp (2 * Real.sqrt c * (T - t)) + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg c)

/-- Continuity of `riccatiTanh c T` in time `t`. -/
theorem continuous_riccatiTanh (c T : ℝ) : Continuous (riccatiTanh c T) := by
  have hden : ∀ t : ℝ, Real.exp (2 * Real.sqrt c * (T - t)) + 1 ≠ 0 := fun _ ↦ by positivity
  have hexp : Continuous (fun t : ℝ ↦ Real.exp (2 * Real.sqrt c * (T - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  exact (continuous_const.mul (hexp.sub continuous_const)).div (hexp.add continuous_const) hden

private lemma continuous_riccatiTanh_param (T t : ℝ) :
    Continuous (fun c : ℝ ↦ riccatiTanh c T t) := by
  have hden : ∀ c : ℝ, Real.exp (2 * Real.sqrt c * (T - t)) + 1 ≠ 0 := fun _ ↦ by positivity
  have hexp : Continuous (fun c : ℝ ↦ Real.exp (2 * Real.sqrt c * (T - t))) :=
    Real.continuous_exp.comp ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)
  exact (Real.continuous_sqrt.mul (hexp.sub continuous_const)).div
    (hexp.add continuous_const) hden

/-- `riccatiTanh c T` solves the scalar Riccati ODE $\eta'_t - \eta_t^2 = -c$ for all `0 ≤ c`. -/
theorem hasDerivAt_riccatiTanh {c : ℝ} (hc : 0 ≤ c) (T t : ℝ) :
    HasDerivAt (riccatiTanh c T) ((riccatiTanh c T t) ^ 2 - c) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt c * (T - s)) (-(2 * Real.sqrt c)) t := by
    have h := ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (2 * Real.sqrt c)
    simpa using h
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * Real.sqrt c * (T - s)))
      (Real.exp (2 * Real.sqrt c * (T - t)) * (-(2 * Real.sqrt c))) t :=
    harg.exp
  have hnum := (hexp.sub_const 1).const_mul (Real.sqrt c)
  have hden := hexp.add_const 1
  have hden_ne : Real.exp (2 * Real.sqrt c * (T - t)) + 1 ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  refine hquot.congr_deriv ?_
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
  simp only [riccatiTanh_apply]
  field_simp [hden_ne]
  nlinarith [hsq]

/-- Finite-player Riccati coefficient $\eta_t = \mathrm{riccatiTanh}(c_1, T, t)$. -/
def finiteEta (c₁ T t : ℝ) : ℝ := riccatiTanh c₁ T t

/-- Definitional unfolding of `finiteEta`. -/
theorem finiteEta_def (c₁ T t : ℝ) : finiteEta c₁ T t = riccatiTanh c₁ T t := by rfl

/-- Pointwise evaluation of `finiteEta`. -/
@[simp, grind =]
theorem finiteEta_apply (c₁ T t : ℝ) : finiteEta c₁ T t = riccatiTanh c₁ T t := by rfl

/-- Repaired combined Riccati coefficient
$\zeta_t = \eta_t + \xi_t = \mathrm{riccatiTanh}(c_2 + (1 - 1/M) c_1, T, t)$. -/
def finiteZeta (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) : ℝ :=
  riccatiTanh (c₂ + (1 - 1 / (M : ℝ)) * c₁) T t

/-- Definitional unfolding of `finiteZeta`. -/
theorem finiteZeta_def (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finiteZeta c₁ c₂ M T t = riccatiTanh (c₂ + (1 - 1 / (M : ℝ)) * c₁) T t := by rfl

/-- Pointwise evaluation of `finiteZeta`. -/
@[simp, grind =]
theorem finiteZeta_apply (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finiteZeta c₁ c₂ M T t = riccatiTanh (c₂ + (1 - 1 / (M : ℝ)) * c₁) T t := by rfl

/-- Total-sum Riccati coefficient
$\psi_t = \eta_t + \phi_t + \xi_t = \mathrm{riccatiTanh}(c_2, T, t)$. -/
def finitePsi (c₂ T t : ℝ) : ℝ := riccatiTanh c₂ T t

/-- Definitional unfolding of `finitePsi`. -/
theorem finitePsi_def (c₂ T t : ℝ) : finitePsi c₂ T t = riccatiTanh c₂ T t := by rfl

/-- Pointwise evaluation of `finitePsi`. -/
@[simp, grind =]
theorem finitePsi_apply (c₂ T t : ℝ) : finitePsi c₂ T t = riccatiTanh c₂ T t := by rfl

/-- Repaired group-mean Riccati coefficient $\xi_t = \zeta_t - \eta_t$. -/
def finiteXi (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) : ℝ :=
  finiteZeta c₁ c₂ M T t - finiteEta c₁ T t

/-- Definitional unfolding of `finiteXi`. -/
theorem finiteXi_def (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finiteXi c₁ c₂ M T t = finiteZeta c₁ c₂ M T t - finiteEta c₁ T t := by rfl

/-- Pointwise evaluation of `finiteXi`. -/
@[simp, grind =]
theorem finiteXi_apply (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finiteXi c₁ c₂ M T t = finiteZeta c₁ c₂ M T t - finiteEta c₁ T t := by rfl

/-- Repaired global-mean Riccati coefficient $\phi_t = \psi_t - \zeta_t$. -/
def finitePhi (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) : ℝ :=
  finitePsi c₂ T t - finiteZeta c₁ c₂ M T t

/-- Definitional unfolding of `finitePhi`. -/
theorem finitePhi_def (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finitePhi c₁ c₂ M T t = finitePsi c₂ T t - finiteZeta c₁ c₂ M T t := by rfl

/-- Pointwise evaluation of `finitePhi`. -/
@[simp, grind =]
theorem finitePhi_apply (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finitePhi c₁ c₂ M T t = finitePsi c₂ T t - finiteZeta c₁ c₂ M T t := by rfl

/-- Terminal conditions at `t = T` for the repaired finite-player Riccati coefficients. -/
theorem finiteRiccati_terminal (c₁ c₂ : ℝ) (M : ℕ) (T : ℝ) :
    finiteEta c₁ T T = 0 ∧ finiteZeta c₁ c₂ M T T = 0 ∧ finitePsi c₂ T T = 0 ∧
      finiteXi c₁ c₂ M T T = 0 ∧ finitePhi c₁ c₂ M T T = 0 := by
  simp

/-- Derivative of `finiteEta`: $\eta'_t - \eta_t^2 = -c_1$. -/
theorem hasDerivAt_finiteEta {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (T t : ℝ) :
    HasDerivAt (finiteEta c₁ T) ((finiteEta c₁ T t) ^ 2 - c₁) t :=
  hasDerivAt_riccatiTanh hc₁ T t

/-- Derivative of `finiteZeta`: $\zeta'_t - \zeta_t^2 = -c_2 - (1 - 1/M) c_1$. -/
theorem hasDerivAt_finiteZeta {c₁ c₂ : ℝ} {M : ℕ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : 1 ≤ M) (T t : ℝ) :
    HasDerivAt (finiteZeta c₁ c₂ M T)
      ((finiteZeta c₁ c₂ M T t) ^ 2 - (c₂ + (1 - 1 / (M : ℝ)) * c₁)) t := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1m : 0 ≤ 1 - 1 / (M : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hM1 (by positivity))
  exact hasDerivAt_riccatiTanh (by positivity) T t

/-- Derivative of `finitePsi`: $\psi'_t - \psi_t^2 = -c_2$. -/
theorem hasDerivAt_finitePsi {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (T t : ℝ) :
    HasDerivAt (finitePsi c₂ T) ((finitePsi c₂ T t) ^ 2 - c₂) t :=
  hasDerivAt_riccatiTanh hc₂ T t

/-- Derivative of `finiteXi`: $\xi'_t - \xi_t^2 - 2\eta_t\xi_t = -c_2 + \frac{1}{M} c_1$. -/
theorem hasDerivAt_finiteXi {c₁ c₂ : ℝ} {M : ℕ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : 1 ≤ M) (T t : ℝ) :
    HasDerivAt (finiteXi c₁ c₂ M T)
      ((finiteXi c₁ c₂ M T t) ^ 2 + 2 * finiteEta c₁ T t * finiteXi c₁ c₂ M T t -
        c₂ + (1 / (M : ℝ)) * c₁) t := by
  have h := (hasDerivAt_finiteZeta hc₁ hc₂ hM T t).sub (hasDerivAt_finiteEta hc₁ T t)
  refine h.congr_deriv ?_
  simp only [finiteXi_apply]
  ring

/-- Derivative of `finitePhi`:
$\phi'_t - \phi_t^2 - 2\phi_t(\eta_t + \xi_t) = c_1 (1 - \frac{1}{M})$. -/
theorem hasDerivAt_finitePhi {c₁ c₂ : ℝ} {M : ℕ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : 1 ≤ M) (T t : ℝ) :
    HasDerivAt (finitePhi c₁ c₂ M T)
      ((finitePhi c₁ c₂ M T t) ^ 2 +
        2 * finitePhi c₁ c₂ M T t * (finiteEta c₁ T t + finiteXi c₁ c₂ M T t) +
        c₁ * (1 - 1 / (M : ℝ))) t := by
  have h := (hasDerivAt_finitePsi hc₂ T t).sub (hasDerivAt_finiteZeta hc₁ hc₂ hM T t)
  refine h.congr_deriv ?_
  simp only [finitePhi_apply, finiteXi_apply]
  ring

/-- The sum $\eta_t + \phi_t + \xi_t = \psi_t$ is independent of $M$ and solves
$\psi'_t - \psi_t^2 = -c_2$. -/
theorem finiteEta_add_finitePhi_add_finiteXi (c₁ c₂ : ℝ) (M : ℕ) (T t : ℝ) :
    finiteEta c₁ T t + finitePhi c₁ c₂ M T t + finiteXi c₁ c₂ M T t = finitePsi c₂ T t := by
  simp only [finitePhi_apply, finiteXi_apply]
  ring

/-- Exact ansatz drift matching: substituting the repaired Riccati solutions
`(\eta, \phi, \xi)` into the differentiated ansatz drift for
$Y^{m,n}_t = \eta_t X^{m,n}_t + \phi_t \bar{\mu}_t + \xi_t \bar{\mu}^m_t$ reproduces the exact
diagonal adjoint BSDE drift
$c_1((1 - 1/M)\bar{\mu} + (1/M)\bar{\mu}^m - X^{m,n}) - c_2\bar{\mu}^m$. -/
theorem finiteAnsatz_drift_eq_eqY {c₁ c₂ : ℝ} {M : ℕ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : 1 ≤ M) (T t x μbar μbarM : ℝ) :
    (deriv (finiteEta c₁ T) t - (finiteEta c₁ T t) ^ 2) * x +
      (deriv (finitePhi c₁ c₂ M T) t - (finitePhi c₁ c₂ M T t) ^ 2 -
        2 * finiteEta c₁ T t * finitePhi c₁ c₂ M T t -
        2 * finiteXi c₁ c₂ M T t * finitePhi c₁ c₂ M T t) * μbar +
      (deriv (finiteXi c₁ c₂ M T) t - (finiteXi c₁ c₂ M T t) ^ 2 -
        2 * finiteEta c₁ T t * finiteXi c₁ c₂ M T t) * μbarM =
    c₁ * ((1 - 1 / (M : ℝ)) * μbar + (1 / (M : ℝ)) * μbarM - x) - c₂ * μbarM := by
  rw [(hasDerivAt_finiteEta hc₁ T t).deriv,
    (hasDerivAt_finitePhi hc₁ hc₂ hM T t).deriv,
    (hasDerivAt_finiteXi hc₁ hc₂ hM T t).deriv]
  ring

/-- Orthogonal decomposition of the finite-player adjoint ansatz:
$\eta X^{m,n} + \phi \bar{\mu} + \xi \bar{\mu}^m
= \eta (X^{m,n} - \bar{\mu}^m) + \zeta (\bar{\mu}^m - \bar{\mu}) + \psi \bar{\mu}$. -/
theorem finiteAnsatz_eq_decomp (c₁ c₂ : ℝ) (M : ℕ) (T t x μbar μbarM : ℝ) :
    finiteEta c₁ T t * x + finitePhi c₁ c₂ M T t * μbar + finiteXi c₁ c₂ M T t * μbarM =
      finiteEta c₁ T t * (x - μbarM) + finiteZeta c₁ c₂ M T t * (μbarM - μbar) +
        finitePsi c₂ T t * μbar := by
  simp only [finitePhi_apply, finiteXi_apply]
  ring

/-- Whenever the group mean equals the population mean ($\bar{\mu}^m = \bar{\mu}$), the
finite-player adjoint ansatz coincides identically with the limiting MFCG adjoint
$-\eta^\infty (\bar{\mu} - X) + \phi^\infty \bar{\mu}$ for every `M`. -/
theorem finiteAnsatz_eq_limit_of_eq (c₁ c₂ : ℝ) (M : ℕ) (T t x μbar : ℝ) :
    finiteEta c₁ T t * x + finitePhi c₁ c₂ M T t * μbar + finiteXi c₁ c₂ M T t * μbar =
      -riccatiTanh c₁ T t * (μbar - x) + riccatiTanh c₂ T t * μbar := by
  rw [finiteAnsatz_eq_decomp]
  simp only [sub_self, mul_zero, add_zero, finiteEta_apply, finitePsi_apply]
  ring

/-- Large-group-count limit of the repaired coefficient $\zeta_t$: as $M \to \infty$,
`finiteZeta c₁ c₂ M T t` converges to `riccatiTanh (c₁ + c₂) T t`. -/
theorem tendsto_finiteZeta_atTop (c₁ c₂ T t : ℝ) :
    Tendsto (fun M : ℕ ↦ finiteZeta c₁ c₂ M T t) atTop (𝓝 (riccatiTanh (c₁ + c₂) T t)) := by
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have harg : Tendsto (fun M : ℕ ↦ c₂ + (1 - 1 / (M : ℝ)) * c₁) atTop (𝓝 (c₁ + c₂)) := by
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) - 1 / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun M : ℕ ↦ c₂ + (1 - 1 / (M : ℝ)) * c₁) atTop (𝓝 (c₂ + (1 - 0) * c₁)) :=
      tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
    simpa [sub_zero, one_mul, add_comm] using h2
  exact ((continuous_riccatiTanh_param T t).tendsto (c₁ + c₂)).comp harg

/-- Explicit discrepancy witness for the source preprint's printed finite-player Riccati system:
at `M = 2, c₁ = 1, c₂ = 1, T = 1`, (1) the printed $\phi$-ODE right-hand side `-c₂ + c₁/M = -1/2`
disagrees with the true $\bar{\mu}$ coefficient `c₁(1 - 1/M) = 1/2` of the diagonal adjoint BSDE
at `t = T` where $\eta_T = \phi_T = \xi_T = 0$; (2) the printed $\zeta$ solution
`riccatiTanh (c₁ / M) T 0` converges to `0` as `M → ∞`, whereas the repaired `finiteZeta 1 1 M 1 0`
converges to `riccatiTanh 2 1 0 > 0`. -/
theorem paper_ode1_discrepancy :
    (-(1 : ℝ) + (1 / (2 : ℕ)) * 1 ≠ (1 : ℝ) * (1 - 1 / (2 : ℕ))) ∧
    Tendsto (fun M : ℕ ↦ riccatiTanh ((1 / (M : ℝ)) * 1) 1 0) atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ ↦ finiteZeta 1 1 M 1 0) atTop (𝓝 (riccatiTanh 2 1 0)) ∧
    0 < riccatiTanh 2 1 0 := by
  refine ⟨by norm_num, ?_, ?_, riccatiTanh_pos (by norm_num) (by norm_num)⟩
  · have harg : Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) * (1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcomp := ((continuous_riccatiTanh_param 1 0).tendsto 0).comp harg
    rw [riccatiTanh_zero] at hcomp
    exact hcomp
  · simpa [show (1 : ℝ) + 1 = 2 by norm_num] using tendsto_finiteZeta_atTop 1 1 1 0

end Papers.arxiv_2205_02330

end
end
