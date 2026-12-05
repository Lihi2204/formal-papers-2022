module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Material surfaces in stochastic flows: integrals of motion and intermittency",
   arXiv:2212.10253 (v1), https://arxiv.org/abs/2212.10253, DOI:
   https://doi.org/10.1103/PhysRevE.107.L023101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.AsymptoticCumulant
public import Papers.arxiv_2212_10253.CartanEvolution
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Generalized Lyapunov Exponents, Isotropic Shift, and $d! - 1$ Universal Invariants

Formalizes Sections IV and V of Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2212.10253v1`), deriving
the $d! - 1$ universal stochastic conservation laws for Cartan $k$-form norms $s_k$ in statistically
isotropic incompressible flows and the $d - 1$ Zel'dovich-type cyclic invariants
$\langle s_k^{-d} \rangle = \mathrm{const}$.

## Main declarations

- `Papers.arxiv_2212_10253.gleFromAction`,
  `Papers.arxiv_2212_10253.gleFromAction_zero`,
  `Papers.arxiv_2212_10253.gleFromAction_ge_of_zero_min`:
  the generalized Lyapunov exponent $w_\xi(m) = \sup_a \bigl(\sum_{i=1}^d m_i a_i - J(a)\bigr)$ as
  the Fenchel-Legendre transform of the Cramér effective action $J$, vanishing at $m = 0$ and
  bounded below by $\sum_i m_i a_{0,i}$ at any zero minimum $J(a_0) = 0$.
- `Papers.arxiv_2212_10253.isotropicShiftVec`,
  `Papers.arxiv_2212_10253.sum_isotropicShiftVec_eq_zero`,
  `Papers.arxiv_2212_10253.isotropicShiftVec_sub_eq`:
  the isotropic shift vector $\eta_k = (d + 1)/2 - k$ (`k = 1, ..., d`, indexed in `Fin d` as
  `((d : ℝ) + 1) / 2 - ((k : ℝ) + 1)`), its zero-sum property, and the difference identity
  $\eta_{\pi(i)} - \eta_i = i - \pi(i)$.
- `Papers.arxiv_2212_10253.isotropicGle`,
  `Papers.arxiv_2212_10253.isotropicGle_zero`:
  the isotropic generalized Lyapunov exponent relation
  $w_\xi(m) = w_A(m + \eta) - w_A(\eta)$.
- `Papers.arxiv_2212_10253.permDiagExp`,
  `Papers.arxiv_2212_10253.permCartanExp`,
  `Papers.arxiv_2212_10253.permDiagExp_sub_succ_eq_permCartanExp`:
  the universal diagonal exponent tuple $m_i^*(\pi) = i - \pi(i)$ and the Cartan $k$-form exponent
  tuple $\alpha_k(\pi) = \pi(k+1) - \pi(k) - 1$ for $\pi \in S_d$.
- `Papers.arxiv_2212_10253.isotropicGle_permDiagExp_eq_zero`:
  vanishing of the generalized Lyapunov exponent $w_\xi(m^*(\pi)) = 0$ for every permutation
  $\pi \in S_d$ whenever $w_A$ is permutation-symmetric.
- `Papers.arxiv_2212_10253.cartan_monomial_of_permDiagExp`,
  `Papers.arxiv_2212_10253.cartan_monomial_of_permDiagExp_incompressible`,
  `Papers.arxiv_2212_10253.asymptotic_cartan_invariant_of_perm`:
  exact Cartan-norm monomial representation of $\prod_{i=1}^d D_i^{i - \pi(i)}$ and asymptotic
  conservation law $\lim_{t \to \infty} t^{-1} \log M_t(m^*(\pi)) = 0$.
- `Papers.arxiv_2212_10253.permCartanExp_one`,
  `Papers.arxiv_2212_10253.permCartanExp_injective`,
  `Papers.arxiv_2212_10253.card_nontrivial_permCartanExp`:
  injectivity of $\pi \mapsto \alpha(\pi)$ for $d \ge 1$ and the exact count of $d! - 1$ distinct
  non-trivial invariant exponent tuples.
- `Papers.arxiv_2212_10253.cyclicPerm`,
  `Papers.arxiv_2212_10253.cyclicPerm_cartanExp`,
  `Papers.arxiv_2212_10253.isotropicGle_cyclic_cartan_eq_zero`:
  cyclic shift permutations yielding the $d - 1$ Zel'dovich-type invariants
  $\langle s_k^{-d} \rangle = \mathrm{const}$.

## Source correspondence

- `PRE2022-ArXiV.tex` (`arXiv:2212.10253v1`), Sections IV–V:
  - Eq. `(12)` (lines 324–336): `gleFromAction`, `gleFromAction_zero`,
    `gleFromAction_ge_of_zero_min`.
  - Eq. `(main)` and Eq. `(eta)` (lines 342–355): `isotropicShiftVec`,
    `sum_isotropicShiftVec_eq_zero`, `isotropicShiftVec_sub_eq`, `isotropicGle`,
    `isotropicGle_zero`.
  - Eq. `(wxi)` and Eq. `(permut)` (lines 382–407): `permDiagExp`,
    `isotropicGle_permDiagExp_eq_zero`.
  - Eq. `(with-sd)` and Eq. `(result)` (lines 208, 408–413): `permCartanExp`,
    `permDiagExp_sub_succ_eq_permCartanExp`, `cartan_monomial_of_permDiagExp`,
    `cartan_monomial_of_permDiagExp_incompressible`, `asymptotic_cartan_invariant_of_perm`.
  - Lines 218, 415–417: `permCartanExp_one`, `permCartanExp_injective`,
    `card_nontrivial_permCartanExp`.
  - Eq. `(cyclic-inc)` (lines 225–228): `cyclicPerm`, `cyclicPerm_cartanExp`,
    `cartan_monomial_cyclic_incompressible`, `isotropicGle_cyclic_cartan_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_10253

open scoped BigOperators

/-! ### Generalized Lyapunov Exponent from the Cramér Action -/

/-- The generalized Lyapunov exponent $w_\xi(m) = \sup_{a \in \mathbb{R}^d} \bigl(\sum_{i=1}^d
m_i a_i - J(a)\bigr)$ defined as the real-valued Fenchel-Legendre transform of the Cramér
effective action $J$. -/
noncomputable def gleFromAction {d : ℕ} (J : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) : ℝ :=
  sSup (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a)

/-- Unapplied definitional equation for `Papers.arxiv_2212_10253.gleFromAction`. -/
theorem gleFromAction_def {d : ℕ} (J : (Fin d → ℝ) → ℝ) :
    gleFromAction J =
      fun m ↦ sSup (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a) :=
  rfl

/-- Applied definitional equation for `Papers.arxiv_2212_10253.gleFromAction`. -/
@[simp]
theorem gleFromAction_apply {d : ℕ} (J : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) :
    gleFromAction J m =
      sSup (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a) :=
  rfl

/-- Identification of `gleFromAction J m` with the real part of `TauCeti.fenchelConjugate` on
`Fin d → ℝ` whenever the objective is bounded above. -/
theorem gleFromAction_eq_toReal_fenchelConjugate {d : ℕ} (J : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ)
    (hbdd : BddAbove (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a)) :
    gleFromAction J m =
      (TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun a ↦ (J a : EReal)) m).toReal :=
  (ProbabilityTheory.toReal_fenchelConjugate_linear_eq_sSup J m hbdd).symm

/-- Normalization of the generalized Lyapunov exponent at `m = 0`: if the Cramér rate function `J`
is everywhere nonnegative and attains its minimum value `0` at some `a₀`, then
`gleFromAction J 0 = 0`. -/
theorem gleFromAction_zero {d : ℕ} {J : (Fin d → ℝ) → ℝ} (hJ_nonneg : ∀ a, 0 ≤ J a)
    {a₀ : Fin d → ℝ} (hJ0 : J a₀ = 0) :
    gleFromAction J 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, Left.neg_nonpos_iff]
    exact hJ_nonneg a
  · have hbdd : BddAbove (Set.range fun a : Fin d → ℝ ↦
        (∑ i : Fin d, (0 : Fin d → ℝ) i * a i) - J a) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, Left.neg_nonpos_iff]
      exact hJ_nonneg a
    calc
      (0 : ℝ) = (∑ i : Fin d, (0 : Fin d → ℝ) i * a₀ i) - J a₀ := by
        simp [hJ0]
      _ ≤ gleFromAction J 0 := le_csSup hbdd ⟨a₀, rfl⟩

/-- Lower bound on the generalized Lyapunov exponent from a zero minimum `J a₀ = 0` of a
nonnegative Cramér effective action `J`: $\sum_{i=1}^d m_i a_{0,i} \le w_\xi(m)$. -/
theorem gleFromAction_ge_of_zero_min {d : ℕ} {J : (Fin d → ℝ) → ℝ} (hJ_nonneg : ∀ a, 0 ≤ J a)
    {a₀ : Fin d → ℝ} (hJ0 : J a₀ = 0) (m : Fin d → ℝ)
    (hbdd : BddAbove (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a)) :
    ∑ i : Fin d, m i * a₀ i ≤ gleFromAction J m :=
  ProbabilityTheory.sSup_linear_sub_nonneg_of_zero_min hJ_nonneg hJ0 m hbdd

/-- When the Cramér effective action `J` is nonnegative and vanishes at `0`, the generalized
Lyapunov exponent `gleFromAction J m` is nonnegative for every `m` with bounded objective. -/
theorem gleFromAction_nonneg_of_zero {d : ℕ} {J : (Fin d → ℝ) → ℝ} (hJ_nonneg : ∀ a, 0 ≤ J a)
    (hJ0 : J 0 = 0) (m : Fin d → ℝ)
    (hbdd : BddAbove (Set.range fun a : Fin d → ℝ ↦ (∑ i : Fin d, m i * a i) - J a)) :
    0 ≤ gleFromAction J m :=
  ProbabilityTheory.sSup_linear_sub_nonneg_of_zero hJ_nonneg hJ0 m hbdd

/-! ### Isotropic Shift Vector and Isotropic Generalized Lyapunov Exponent -/

/-- The isotropic shift vector $\eta_k = \frac{d + 1}{2} - k$ (`k = 1, ..., d`, represented in
0-indexed coordinates `k : Fin d` as `((d : ℝ) + 1) / 2 - ((k : ℝ) + 1)`). -/
noncomputable def isotropicShiftVec (d : ℕ) (k : Fin d) : ℝ :=
  ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1)

/-- Unapplied definitional equation for `Papers.arxiv_2212_10253.isotropicShiftVec`. -/
theorem isotropicShiftVec_def (d : ℕ) :
    isotropicShiftVec d = fun k : Fin d ↦ ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1) :=
  rfl

/-- Applied definitional equation for `Papers.arxiv_2212_10253.isotropicShiftVec`. -/
@[simp]
theorem isotropicShiftVec_apply (d : ℕ) (k : Fin d) :
    isotropicShiftVec d k = ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1) :=
  rfl

/-- The components of the isotropic shift vector $\eta$ sum to zero:
$\sum_{k=1}^d \eta_k = 0$. -/
theorem sum_isotropicShiftVec_eq_zero (d : ℕ) :
    ∑ k : Fin d, isotropicShiftVec d k = 0 := by
  have hsum_nat : 2 * ∑ k : Fin d, k.val = d * (d - 1) := by
    have hfin : ∑ k : Fin d, k.val = ∑ k ∈ Finset.range d, k :=
      Fin.sum_univ_eq_sum_range id d
    rw [hfin, Nat.mul_comm]
    exact Finset.sum_range_id_mul_two d
  have hsum_real : 2 * ∑ k : Fin d, (k.val : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hcast : ((2 * ∑ k : Fin d, k.val : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hsum_nat
      push_cast [Nat.cast_sub hd] at hcast
      exact hcast
  simp only [isotropicShiftVec_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- Difference identity for the isotropic shift vector: for any permutation $\pi \in S_d$ and
coordinate $i$, $\eta_{\pi(i)} - \eta_i = i - \pi(i)$. -/
theorem isotropicShiftVec_sub_eq {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin d) :
    isotropicShiftVec d (π i) - isotropicShiftVec d i = (i : ℝ) - (π i : ℝ) := by
  simp only [isotropicShiftVec_apply]
  ring

/-- The isotropic generalized Lyapunov exponent relation
$w_\xi(m) = w_A(m + \eta) - w_A(\eta)$ expressing the generalized Lyapunov exponent of the
Iwasawa diagonal rates $\xi$ in terms of the diagonal cumulant-generating function $w_A$ of the
isotropic velocity gradient tensor $\mathbf{A}(t)$. -/
noncomputable def isotropicGle {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) : ℝ :=
  wA (m + isotropicShiftVec d) - wA (isotropicShiftVec d)

/-- Unapplied definitional equation for `Papers.arxiv_2212_10253.isotropicGle`. -/
theorem isotropicGle_def {d : ℕ} (wA : (Fin d → ℝ) → ℝ) :
    isotropicGle wA = fun m ↦ wA (m + isotropicShiftVec d) - wA (isotropicShiftVec d) :=
  rfl

/-- Applied definitional equation for `Papers.arxiv_2212_10253.isotropicGle`. -/
@[simp]
theorem isotropicGle_apply {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) :
    isotropicGle wA m = wA (m + isotropicShiftVec d) - wA (isotropicShiftVec d) :=
  rfl

/-- At `m = 0`, the isotropic generalized Lyapunov exponent vanishes identically:
$w_\xi(0) = 0$. -/
theorem isotropicGle_zero {d : ℕ} (wA : (Fin d → ℝ) → ℝ) :
    isotropicGle wA 0 = 0 := by
  simp [isotropicGle]

/-- If `wA` is convex on `Set.univ`, then `isotropicGle wA` is convex on `Set.univ`. -/
theorem convexOn_isotropicGle {d : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ wA) :
    ConvexOn ℝ Set.univ (isotropicGle wA) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  have hshift : (a • m₁ + b • m₂) + isotropicShiftVec d =
      a • (m₁ + isotropicShiftVec d) + b • (m₂ + isotropicShiftVec d) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * m₁ i + b * m₂ i + isotropicShiftVec d i
          = a * m₁ i + b * m₂ i + (a + b) * isotropicShiftVec d i := by rw [hab, one_mul]
      _ = a * (m₁ i + isotropicShiftVec d i) + b * (m₂ i + isotropicShiftVec d i) := by ring
  have hsub : isotropicShiftVec d =
      a • isotropicShiftVec d + b • isotropicShiftVec d := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      isotropicShiftVec d i = (a + b) * isotropicShiftVec d i := by rw [hab, one_mul]
      _ = a * isotropicShiftVec d i + b * isotropicShiftVec d i := by ring
  simp only [isotropicGle_apply, hshift]
  have hle := hconv.2 (Set.mem_univ (m₁ + isotropicShiftVec d))
    (Set.mem_univ (m₂ + isotropicShiftVec d)) ha hb hab
  simp only [smul_eq_mul] at hle
  calc
    wA (a • (m₁ + isotropicShiftVec d) + b • (m₂ + isotropicShiftVec d)) -
        wA (isotropicShiftVec d)
        ≤ (a * wA (m₁ + isotropicShiftVec d) + b * wA (m₂ + isotropicShiftVec d)) -
            (a + b) * wA (isotropicShiftVec d) := by
          rw [hab, one_mul]
          exact sub_le_sub_right hle _
    _ = a * (wA (m₁ + isotropicShiftVec d) - wA (isotropicShiftVec d)) +
          b * (wA (m₂ + isotropicShiftVec d) - wA (isotropicShiftVec d)) := by ring

/-! ### Universal Permutation Exponents and Vanishing of the Generalized Lyapunov Exponent -/

/-- The universal diagonal exponent tuple $m_i^*(\pi) = i - \pi(i)$ associated to a permutation
$\pi \in S_d$. -/
def permDiagExp {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin d) : ℤ :=
  (i : ℤ) - (π i : ℤ)

/-- Unapplied definitional equation for `Papers.arxiv_2212_10253.permDiagExp`. -/
theorem permDiagExp_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    permDiagExp π = fun i : Fin d ↦ (i : ℤ) - (π i : ℤ) :=
  rfl

/-- Applied definitional equation for `Papers.arxiv_2212_10253.permDiagExp`. -/
@[simp]
theorem permDiagExp_apply {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin d) :
    permDiagExp π i = (i : ℤ) - (π i : ℤ) :=
  rfl

/-- The Cartan $k$-form exponent tuple $\alpha_k(\pi) = \pi(k+1) - \pi(k) - 1$ for
$k \in \{0, \dots, d - 2\}$ associated to a permutation $\pi \in S_d$. -/
def permCartanExp {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin (d - 1)) : ℤ :=
  (π ⟨k.val + 1, by omega⟩ : ℤ) - (π ⟨k.val, by omega⟩ : ℤ) - 1

/-- Unapplied definitional equation for `Papers.arxiv_2212_10253.permCartanExp`. -/
theorem permCartanExp_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    permCartanExp π = fun k : Fin (d - 1) ↦
      (π ⟨k.val + 1, by omega⟩ : ℤ) - (π ⟨k.val, by omega⟩ : ℤ) - 1 :=
  rfl

/-- Applied definitional equation for `Papers.arxiv_2212_10253.permCartanExp`. -/
@[simp]
theorem permCartanExp_apply {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin (d - 1)) :
    permCartanExp π k =
      (π ⟨k.val + 1, by omega⟩ : ℤ) - (π ⟨k.val, by omega⟩ : ℤ) - 1 :=
  rfl

/-- Adjacent differences of the diagonal permutation exponents $m_k^*(\pi) - m_{k+1}^*(\pi)$
equal the Cartan $k$-form exponents $\alpha_k(\pi) = \pi(k+1) - \pi(k) - 1$. -/
theorem permDiagExp_sub_succ_eq_permCartanExp {d : ℕ} (π : Equiv.Perm (Fin d))
    (k : Fin (d - 1)) :
    permDiagExp π ⟨k.val, by omega⟩ - permDiagExp π ⟨k.val + 1, by omega⟩ =
      permCartanExp π k := by
  simp only [permDiagExp_apply, permCartanExp_apply]
  push_cast
  ring

/-- The diagonal permutation exponents always sum to zero:
$\sum_{i=1}^d m_i^*(\pi) = 0$. -/
theorem sum_permDiagExp_eq_zero {d : ℕ} (π : Equiv.Perm (Fin d)) :
    ∑ i : Fin d, permDiagExp π i = 0 := by
  simp only [permDiagExp_apply, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp π (fun i : Fin d ↦ (i : ℤ)), sub_self]

/-- Shifting the isotropic vector $\eta$ by the real-cast permutation exponent vector $m^*(\pi)$
permutes the coordinates of $\eta$ by $\pi$:
$m^*(\pi) + \eta = \eta \circ \pi$. -/
theorem permDiagExp_add_isotropicShiftVec {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (fun i : Fin d ↦ (permDiagExp π i : ℝ)) + isotropicShiftVec d =
      isotropicShiftVec d ∘ π := by
  ext i
  simp only [Pi.add_apply, Function.comp_apply, permDiagExp_apply, Int.cast_sub, Int.cast_natCast]
  have h := isotropicShiftVec_sub_eq π i
  linarith

/-- **Main Theorem 1** (universal vanishing of the generalized Lyapunov exponent): for any
permutation-symmetric diagonal cumulant-generating function $w_A$ and any permutation
$\pi \in S_d$, the generalized Lyapunov exponent vanishes at $m_i^*(\pi) = i - \pi(i)$:
$$w_\xi(m_1^*(\pi), \dots, m_d^*(\pi)) = 0.$$ -/
theorem isotropicGle_permDiagExp_eq_zero {d : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hSymm : ∀ (m : Fin d → ℝ) (π' : Equiv.Perm (Fin d)), wA (m ∘ π') = wA m)
    (π : Equiv.Perm (Fin d)) :
    isotropicGle wA (fun i ↦ (permDiagExp π i : ℝ)) = 0 := by
  rw [isotropicGle_apply, permDiagExp_add_isotropicShiftVec π, hSymm (isotropicShiftVec d) π,
    sub_self]

/-! ### Cartan Monomial Representation and Asymptotic Conservation Laws -/

/-- Exact Cartan-norm monomial decomposition of $\prod_{i=1}^d D_i^{i - \pi(i)}$ under an
Iwasawa decomposition $\mathbf{Q} = \mathbf{R}\mathbf{D}\mathbf{Z}$ (Eq. `(with-sd)`):
$$\prod_{i=1}^d D_i^{i - \pi(i)} =
  \left(\prod_{k=1}^{d-1} s_k^{\pi(k+1) - \pi(k) - 1}\right) s_d^{d - \pi(d)}.$$ -/
theorem cartan_monomial_of_permDiagExp {d : ℕ} [NeZero d]
    {Q R : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (π : Equiv.Perm (Fin d)) :
    (∏ i : Fin d, D i ^ (permDiagExp π i)) =
      (∏ k : Fin (d - 1),
        cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^ (permCartanExp π k)) *
      cartanFormNorm Q (le_refl d) ^
        ((d : ℤ) - 1 - (π ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ : ℤ)) := by
  rw [prod_iwasawaDiag_zpow_eq_cartanFormNorm hIwa (permDiagExp π)]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [permDiagExp_sub_succ_eq_permCartanExp π k]
  · congr 1
    simp only [permDiagExp_apply]
    have hd_pos : 1 ≤ d := NeZero.pos d
    rw [Nat.cast_sub hd_pos]
    push_cast
    ring

/-- Incompressible specialization ($\det \mathbf{Q} = 1$) of `cartan_monomial_of_permDiagExp`
(Eq. `(result)`): since $s_d = 1$,
$$\prod_{i=1}^d D_i^{i - \pi(i)} = \prod_{k=1}^{d-1} s_k^{\pi(k+1) - \pi(k) - 1}.$$ -/
theorem cartan_monomial_of_permDiagExp_incompressible {d : ℕ} [NeZero d]
    {Q R : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hQ : Q.det = 1)
    (π : Equiv.Perm (Fin d)) :
    (∏ i : Fin d, D i ^ (permDiagExp π i)) =
      ∏ k : Fin (d - 1),
        cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^ (permCartanExp π k) := by
  rw [cartan_monomial_of_permDiagExp hIwa π, cartanFormNorm_full_eq_one_of_det_eq_one hQ,
    one_zpow, mul_one]

/-- **Main Theorem 2** (asymptotic stochastic conservation law): if the exponential growth rate
$t^{-1} \log M_t(m^*(\pi))$ converges as $t \to \infty$ to $w_\xi(m^*(\pi))$ and $w_A$ is
permutation-symmetric, then the growth rate vanishes:
$$\lim_{t \to \infty} \frac{1}{t} \ln M_t(m^*(\pi)) = 0.$$ -/
theorem asymptotic_cartan_invariant_of_perm {d : ℕ}
    {moment : ℝ → (Fin d → ℝ) → ℝ} {wA : (Fin d → ℝ) → ℝ}
    (hSymm : ∀ (m : Fin d → ℝ) (π' : Equiv.Perm (Fin d)), wA (m ∘ π') = wA m)
    (π : Equiv.Perm (Fin d))
    (hLim : Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log (moment t (fun i ↦ (permDiagExp π i : ℝ))))
      Filter.atTop (nhds (isotropicGle wA (fun i ↦ (permDiagExp π i : ℝ))))) :
    Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log (moment t (fun i ↦ (permDiagExp π i : ℝ))))
      Filter.atTop (nhds 0) := by
  rwa [isotropicGle_permDiagExp_eq_zero hSymm π] at hLim

/-- Measure-theoretic incompressible Cartan-form conservation law: along an ensemble of
volume-preserving Iwasawa flows $\mathbf{Q}(t,\omega) = \mathbf{R}(t,\omega)\mathbf{D}(t,\omega)
\mathbf{Z}(t,\omega)$ with $\det \mathbf{Q}(t,\omega) = 1$, if the logarithmic growth rate of
$\mathbb{E}\bigl[\prod_{i=1}^d D_i(t)^{i - \pi(i)}\bigr]$ equals $w_\xi(m^*(\pi))$ and $w_A$ is
permutation-symmetric, then
$$\lim_{t \to \infty} \frac{1}{t}
  \ln \mathbb{E}\!\left[\prod_{k=1}^{d-1} s_k(t)^{\pi(k+1) - \pi(k) - 1}\right] = 0.$$ -/
theorem asymptotic_incompressible_cartan_invariant {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {Q R : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {D : ℝ → Ω → Fin d → ℝ}
    {Z : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hIwa : ∀ t ω, Matrix.IsIwasawaDecomposition (Q t ω) (R t ω) (D t ω) (Z t ω))
    (hDet : ∀ t ω, (Q t ω).det = 1)
    {wA : (Fin d → ℝ) → ℝ}
    (hSymm : ∀ (m : Fin d → ℝ) (π' : Equiv.Perm (Fin d)), wA (m ∘ π') = wA m)
    (π : Equiv.Perm (Fin d))
    (hLim : Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log (∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp π i) ∂μ))
      Filter.atTop (nhds (isotropicGle wA (fun i ↦ (permDiagExp π i : ℝ))))) :
    Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log
        (∫ ω, ∏ k : Fin (d - 1),
          cartanFormNorm (Q t ω) (by omega : k.val + 1 ≤ d) ^ (permCartanExp π k) ∂μ))
      Filter.atTop (nhds 0) := by
  have heq : (fun t ↦ t⁻¹ * Real.log
      (∫ ω, ∏ k : Fin (d - 1),
        cartanFormNorm (Q t ω) (by omega : k.val + 1 ≤ d) ^ (permCartanExp π k) ∂μ)) =
      fun t ↦ t⁻¹ * Real.log (∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp π i) ∂μ) := by
    ext t
    congr 2
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (cartan_monomial_of_permDiagExp_incompressible (hIwa t ω) (hDet t ω) π).symm
  rw [heq]
  exact asymptotic_cartan_invariant_of_perm
    (moment := fun t _ ↦ ∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp π i) ∂μ)
    hSymm π hLim

/-! ### Exact Count of $d! - 1$ Distinct Non-Trivial Invariants -/

/-- The identity permutation $\pi = \mathrm{id}$ yields the trivial zero Cartan exponent tuple
$\alpha(\mathrm{id}) = 0$ (corresponding to the trivial invariant $\langle 1 \rangle = 1$). -/
@[simp]
theorem permCartanExp_one {d : ℕ} :
    permCartanExp (1 : Equiv.Perm (Fin d)) = 0 := by
  ext k
  simp only [permCartanExp_apply, Equiv.Perm.coe_one, id_eq, Pi.zero_apply]
  push_cast
  ring

/-- For every $d \ge 1$, the map $\pi \mapsto \alpha(\pi)$ sending a permutation $\pi \in S_d$ to
its Cartan exponent tuple $(\pi(k+1) - \pi(k) - 1)_{k=1}^{d-1}$ is injective: distinct
permutations produce distinct Cartan monomials. -/
theorem permCartanExp_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (@permCartanExp d) := by
  intro π₁ π₂ hEq
  have hstep : ∀ k : ℕ, (hk : k + 1 < d) →
      (π₁ ⟨k + 1, hk⟩ : ℤ) - (π₁ ⟨k, by omega⟩ : ℤ) =
        (π₂ ⟨k + 1, hk⟩ : ℤ) - (π₂ ⟨k, by omega⟩ : ℤ) := by
    intro k hk
    have h := congrFun hEq ⟨k, by omega⟩
    simp only [permCartanExp_apply] at h
    linarith
  have hshift : ∀ j : ℕ, (hj : j < d) →
      (π₁ ⟨j, hj⟩ : ℤ) - (π₁ ⟨0, hd⟩ : ℤ) =
        (π₂ ⟨j, hj⟩ : ℤ) - (π₂ ⟨0, hd⟩ : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j hj
      linarith
  set c : ℤ := (π₁ ⟨0, hd⟩ : ℤ) - (π₂ ⟨0, hd⟩ : ℤ)
  have hpoint : ∀ i : Fin d, (π₁ i : ℤ) = (π₂ i : ℤ) + c := by
    intro i
    have h := hshift i.val i.isLt
    have hi : (⟨i.val, i.isLt⟩ : Fin d) = i := Fin.ext rfl
    rw [hi] at h
    dsimp only [c]
    linarith
  have hsum1 : ∑ i : Fin d, (π₁ i : ℤ) = ∑ i : Fin d, (i : ℤ) :=
    Equiv.sum_comp π₁ (fun i : Fin d ↦ (i : ℤ))
  have hsum2 : ∑ i : Fin d, (π₂ i : ℤ) = ∑ i : Fin d, (i : ℤ) :=
    Equiv.sum_comp π₂ (fun i : Fin d ↦ (i : ℤ))
  have hsum_eq : ∑ i : Fin d, (π₁ i : ℤ) = (∑ i : Fin d, (π₂ i : ℤ)) + (d : ℤ) * c := by
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : c = 0 := by
    have hmul : (d : ℤ) * c = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hd_ne
  ext i
  have hi := hpoint i
  rw [hc0, add_zero] at hi
  exact Nat.cast_injective hi

/-- For $d \ge 1$, a permutation $\pi \in S_d$ has zero Cartan exponent tuple if and only if
$\pi = \mathrm{id}$. -/
theorem permCartanExp_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (Fin d)) :
    permCartanExp π = 0 ↔ π = 1 :=
  ⟨fun h ↦ permCartanExp_injective hd (h.trans permCartanExp_one.symm),
    fun h ↦ h ▸ permCartanExp_one⟩

/-- The number of non-identity permutations in $S_d$ is $d! - 1$. -/
theorem card_erase_one_perm (d : ℕ) :
    (Finset.univ.erase (1 : Equiv.Perm (Fin d))).card = d.factorial - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- Exact count of universal invariants: for every $d \ge 1$, the $d! - 1$ non-identity
permutations $\pi \in S_d \setminus \{\mathrm{id}\}$ produce $d! - 1$ distinct non-trivial
Cartan exponent tuples $\alpha(\pi) \neq 0$. -/
theorem card_nontrivial_permCartanExp {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.univ.erase (1 : Equiv.Perm (Fin d))).image (@permCartanExp d)).card =
      d.factorial - 1 := by
  rw [Finset.card_image_of_injective _ (permCartanExp_injective hd), card_erase_one_perm d]

/-! ### Cyclic Permutations and $d - 1$ Zel'dovich-Type Integrals -/

/-- The cyclic shift permutation on `Fin d` sending `i` to `(i + r) mod d`. -/
def cyclicPerm (d : ℕ) (r : ℕ) : Equiv.Perm (Fin d) :=
  if hd : d = 0 then
    hd ▸ (1 : Equiv.Perm (Fin 0))
  else
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    { toFun := fun i ↦ ⟨(i.val + r) % d, Nat.mod_lt _ hd_pos⟩
      invFun := fun i ↦ ⟨(i.val + (d - r % d)) % d, Nat.mod_lt _ hd_pos⟩
      left_inv := fun i ↦ by
        ext
        dsimp only
        have hr : r % d < d := Nat.mod_lt r hd_pos
        have hmod : ((i.val + r) % d + (d - r % d)) % d =
            (i.val + r + (d - r % d)) % d := Nat.mod_add_mod _ _ _
        have hdecomp : i.val + r + (d - r % d) = i.val + d * (r / d + 1) := by
          calc
            i.val + r + (d - r % d)
                = i.val + (d * (r / d) + r % d) + (d - r % d) := by rw [Nat.div_add_mod]
            _ = i.val + d * (r / d + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [hmod, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i ↦ by
        ext
        dsimp only
        have hr : r % d < d := Nat.mod_lt r hd_pos
        have hmod : ((i.val + (d - r % d)) % d + r) % d =
            (i.val + (d - r % d) + r) % d := Nat.mod_add_mod _ _ _
        have hdecomp : i.val + (d - r % d) + r = i.val + d * (r / d + 1) := by
          calc
            i.val + (d - r % d) + r
                = i.val + (d - r % d) + (d * (r / d) + r % d) := by rw [Nat.div_add_mod]
            _ = i.val + d * (r / d + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [hmod, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] }

/-- Explicit value of the cyclic shift permutation `(cyclicPerm d r i).val = (i.val + r) % d`. -/
@[simp]
theorem cyclicPerm_val {d : ℕ} (r : ℕ) (i : Fin d) :
    (cyclicPerm d r i).val = (i.val + r) % d := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'
  simp [cyclicPerm, hd]

/-- Shifting by `0` gives the identity permutation. -/
@[simp]
theorem cyclicPerm_zero (d : ℕ) :
    cyclicPerm d 0 = 1 := by
  ext i
  simp [Nat.mod_eq_of_lt i.isLt]

/-- For each $k \in \{0, \dots, d - 2\}$, the cyclic shift by $r = d - (k + 1)$ produces the single
Cartan exponent $-d$ at index $k$ and $0$ at all other indices:
`permCartanExp (cyclicPerm d (d - (k.val + 1))) = Pi.single k (-(d : ℤ))` (Eq. `(cyclic-inc)`). -/
theorem cyclicPerm_cartanExp {d : ℕ} (k : Fin (d - 1)) :
    permCartanExp (cyclicPerm d (d - (k.val + 1))) = Pi.single k (-(d : ℤ)) := by
  ext j
  have hk_lt : k.val + 1 < d := by omega
  have hj_lt : j.val + 1 < d := by omega
  simp only [permCartanExp_apply, cyclicPerm_val]
  by_cases hjk : j = k
  · subst hjk
    rw [Pi.single_eq_same]
    have htop : j.val + 1 + (d - (j.val + 1)) = d := by omega
    have hbot : j.val + (d - (j.val + 1)) = d - 1 := by omega
    rw [htop, hbot, Nat.mod_self, Nat.mod_eq_of_lt (by omega : d - 1 < d), Nat.cast_zero,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  · rw [Pi.single_eq_of_ne hjk]
    have hval_ne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have htop_lt : j.val + 1 + (d - (k.val + 1)) < d := by omega
      have hbot_lt : j.val + (d - (k.val + 1)) < d := by omega
      rw [Nat.mod_eq_of_lt htop_lt, Nat.mod_eq_of_lt hbot_lt]
      push_cast
      ring
    · have htop_mod : (j.val + 1 + (d - (k.val + 1))) % d =
          j.val + 1 + (d - (k.val + 1)) - d := by
        calc
          (j.val + 1 + (d - (k.val + 1))) % d
              = ((j.val + 1 + (d - (k.val + 1)) - d) + d) % d := by
                congr 1; omega
          _ = j.val + 1 + (d - (k.val + 1)) - d := by
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hbot_mod : (j.val + (d - (k.val + 1))) % d =
          j.val + (d - (k.val + 1)) - d := by
        calc
          (j.val + (d - (k.val + 1))) % d
              = ((j.val + (d - (k.val + 1)) - d) + d) % d := by
                congr 1; omega
          _ = j.val + (d - (k.val + 1)) - d := by
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [htop_mod, hbot_mod, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

/-- Incompressible Cartan monomial identity for the cyclic permutation
$\pi_k(i) = (i + d - (k+1)) \bmod d$:
$$\prod_{i=1}^d D_i^{i - \pi_k(i)} = s_{k+1}^{-d}.$$ -/
theorem cartan_monomial_cyclic_incompressible {d : ℕ} [NeZero d]
    {Q R : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hQ : Q.det = 1)
    (k : Fin (d - 1)) :
    (∏ i : Fin d, D i ^ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i)) =
      cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^ (-(d : ℤ)) := by
  rw [cartan_monomial_of_permDiagExp_incompressible hIwa hQ, cyclicPerm_cartanExp k]
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk_not_mem
    exact absurd (Finset.mem_univ k) hk_not_mem

/-- Vanishing of the isotropic generalized Lyapunov exponent for each of the $d - 1$ cyclic
Zel'dovich-type invariants $\langle s_k^{-d} \rangle = \mathrm{const}$ ($k = 1, \dots, d - 1$). -/
theorem isotropicGle_cyclic_cartan_eq_zero {d : ℕ}
    {wA : (Fin d → ℝ) → ℝ}
    (hSymm : ∀ (m : Fin d → ℝ) (π : Equiv.Perm (Fin d)), wA (m ∘ π) = wA m)
    (k : Fin (d - 1)) :
    isotropicGle wA
      (fun i ↦ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i : ℝ)) = 0 :=
  isotropicGle_permDiagExp_eq_zero hSymm (cyclicPerm d (d - (k.val + 1)))

/-- Asymptotic conservation law for the $d - 1$ Zel'dovich-type cyclic invariants
$\lim_{t \to \infty} \frac{1}{t} \ln \mathbb{E}[s_k(t)^{-d}] = 0$ ($k = 1, \dots, d - 1$). -/
theorem asymptotic_cyclic_cartan_invariant {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {Q R : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {D : ℝ → Ω → Fin d → ℝ}
    {Z : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hIwa : ∀ t ω, Matrix.IsIwasawaDecomposition (Q t ω) (R t ω) (D t ω) (Z t ω))
    (hDet : ∀ t ω, (Q t ω).det = 1)
    {wA : (Fin d → ℝ) → ℝ}
    (hSymm : ∀ (m : Fin d → ℝ) (π : Equiv.Perm (Fin d)), wA (m ∘ π) = wA m)
    (k : Fin (d - 1))
    (hLim : Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log
        (∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i) ∂μ))
      Filter.atTop
      (nhds (isotropicGle wA (fun i ↦ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i : ℝ))))) :
    Filter.Tendsto
      (fun t ↦ t⁻¹ * Real.log
        (∫ ω, cartanFormNorm (Q t ω) (by omega : k.val + 1 ≤ d) ^ (-(d : ℤ)) ∂μ))
      Filter.atTop (nhds 0) := by
  have heq : (fun t ↦ t⁻¹ * Real.log
      (∫ ω, cartanFormNorm (Q t ω) (by omega : k.val + 1 ≤ d) ^ (-(d : ℤ)) ∂μ)) =
      fun t ↦ t⁻¹ * Real.log
        (∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i) ∂μ) := by
    ext t
    congr 2
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (cartan_monomial_cyclic_incompressible (hIwa t ω) (hDet t ω) k).symm
  rw [heq]
  exact asymptotic_cartan_invariant_of_perm
    (moment := fun t _ ↦
      ∫ ω, ∏ i : Fin d, D t ω i ^ (permDiagExp (cyclicPerm d (d - (k.val + 1))) i) ∂μ)
    hSymm (cyclicPerm d (d - (k.val + 1))) hLim

end Papers.arxiv_2212_10253
