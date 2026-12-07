module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.JetGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_05525.LinearDiag

/-!
# Power Perturbation Calculus, Diagonalizable Conjugacy, and Periodic Constraints

Formalizes Section 1 (`Theorem` on diagonalizable conjugacy, , and the complex
`Corollary`) and Section 5.1 ( through ) of
`main.tex` (`arXiv:2206.05525v2`) under standard Lean axioms.
All declarations live in `namespace Papers.arxiv_2206_05525`:

1. **Power perturbation calculus**: degree-`(k + 1)` recursive composition laws for iterates
   `substCompIter`, additive/truncation/self perturbation expansions (`(\ref{relationpps33})`), and
   periodicity criteria (`(\ref{iffppts56})`).
2. **Diagonalizable periodic conjugacy**: Hensel-style degree-by-degree inductive conjugacy to the
   linear Jacobian ( and Section 1 `Theorem`), implicit functional equation
   `ψ(φ(X)) = J(φ) · ψ(X)` and symmetric `2`-periodic case, plus the `ℂ` specialization
   (`Corollary`).
3. **Scalar-Jacobian periodicity characterization**: divisibility-split criterion
   (`(\ref{impfordbsum})`, `(\ref{iffppcs})`), inductive vanishing in `[pk + 2, pk + p]`, the
   reduced `(pk + 1)`-recurrence criterion, and empty-index separation
   (`not_orderOf_eq_of_isEmpty`).

## Main declarations (in `Papers.arxiv_2206_05525`)

- `homogCompFamily_succ_substCompIter`, `truncTotalFamily_substCompIter`,
  `homogCompFamily_succ_substCompIter_add`,
  `homogCompFamily_succ_substCompIter_of_truncTotalFamily_eq`,
  `homogCompFamily_succ_substCompIter_self`,
  `pow_eq_one_iff_homogCompFamily_truncTotalFamily`,
  `orderOf_eq_iff_homogCompFamily_truncTotalFamily`:
  power perturbation identities and periodicity criteria.
- `exists_mem_congruenceSubgroup_one_eq_conj_linearSection_of_isDiag`,
  `exists_conj_linearSection_of_isDiagonalizable`,
  `exists_conj_linearSection_of_orderOf_eq`,
  `exists_implicit_functional_eq_of_isDiagonalizable`,
  `exists_substComp_add_self_eq_zero_of_orderOf_two`,
  `exists_conj_linearSection_complex`:
  diagonalizable conjugacy, exact-order specialization, implicit functional equation, and `ℂ`
  specialization.
- `pow_eq_one_iff_homogCompFamily_dvd_and_not_dvd`, `homogCompFamily_add_pow_eq_zero_of_le`,
  `pow_eq_one_iff_homogCompFamily_mul_succ`, `orderOf_eq_iff_homogCompFamily_mul_succ`,
  `not_orderOf_eq_of_isEmpty`:
  scalar-Jacobian periodicity constraints and empty-index separation.

## Source correspondence

* `main.tex` (`arXiv:2206.05525v2`): Section 1 (`lines 91–97`,
  `101–104`) and Section 5.1 (, `(\ref{relationpps33})`, `(\ref{iffppts56})`,
  , `Remark` on implicit equations, `ℂ` `Corollary`, `(\ref{impfordbsum})`,
  `(\ref{iffppcs})`, , , ).

## Formalization notes

None. Note that `[Nonempty σ]` in `orderOf_eq_iff_homogCompFamily_mul_succ` reflects the standard
tacit dimension hypothesis `n ≥ 1`, while `not_orderOf_eq_of_isEmpty` is kept as a dimension
sharpness lemma.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

/-! ### Private family and scalar helpers -/

section SharedHelpers

private lemma sum_substComp_left {ι σ τ υ R : Type*} [CommRing R] [Finite τ]
    (s : Finset ι) (f : ι → σ → MvPowerSeries τ R) {g : τ → MvPowerSeries υ R}
    (hg : ∀ j, constantCoeff (g j) = 0) :
    substComp (∑ i ∈ s, f i) g = ∑ i ∈ s, substComp (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    funext j; rw [substComp_apply, Pi.zero_apply, Pi.zero_apply,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hg), map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_substComp _ _ hg, ih]

private lemma truncTotalFamily_of_isHomogeneous {σ τ R : Type*} [CommRing R] [Finite τ]
    {f : σ → MvPowerSeries τ R} {d m : ℕ} (hdm : d ≤ m) (hf : ∀ i, IsHomogeneous (f i) d) :
    truncTotalFamily m f = f := by
  funext i; ext e; rw [coeff_truncTotalFamily]
  split_ifs with he
  · rfl
  · exact (IsHomogeneous.coeff_eq_zero (hf i) (by omega)).symm

private lemma homogCompFamily_eq_of_isHomogeneous {σ τ R : Type*} [Semiring R]
    {f : σ → MvPowerSeries τ R} {d : ℕ} (hf : ∀ i, IsHomogeneous (f i) d) :
    homogCompFamily d f = f := by
  funext i; rw [homogCompFamily_apply]
  exact (isHomogeneous_iff_eq_homogeneousComponent.mp (hf i)).symm

private lemma homogCompFamily_of_isHomogeneous_ne {σ τ R : Type*} [Semiring R]
    {f : σ → MvPowerSeries τ R} {d n : ℕ} (hf : ∀ i, IsHomogeneous (f i) d) (hdn : d ≠ n) :
    homogCompFamily n f = 0 := by
  funext i; ext e; rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
  split_ifs with he
  · exact IsHomogeneous.coeff_eq_zero (hf i) (he ▸ hdn.symm)
  · rfl

private lemma isHomogeneous_smul_family {σ τ R : Type*} [CommRing R] (c : R)
    {f : σ → MvPowerSeries τ R} {d : ℕ} (hf : ∀ i, IsHomogeneous (f i) d) (i : σ) :
    IsHomogeneous ((c • f) i) d := fun {e} hα ↦ by
  rw [Pi.smul_apply, coeff_smul] at hα; exact hf i (right_ne_zero_of_mul hα)

private lemma smul_one_pow_matrix {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (ω : R) (k : ℕ) : (ω • (1 : Matrix σ σ R)) ^ k = ω ^ k • (1 : Matrix σ σ R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, mul_one, ← pow_succ]

end SharedHelpers

/-! ### Power perturbation identities and periodicity criterion -/

section PowerPerturbation

variable {σ R : Type*} [CommRing R]

private lemma homogCompFamily_substComp_truncTotalFamily [Finite σ]
    {f g : σ → MvPowerSeries σ R} (hg₀ : ∀ i, constantCoeff (g i) = 0) (n : ℕ) :
    homogCompFamily n (substComp f g) =
      homogCompFamily n (substComp (truncTotalFamily n f) g) := by
  have h1 := congrArg (homogCompFamily n) (truncTotalFamily_substComp_eq_truncTotalFamily f hg₀ n)
  have h2 := congrArg (homogCompFamily n)
    (truncTotalFamily_substComp_eq_truncTotalFamily (truncTotalFamily n f) hg₀ n)
  rw [truncTotalFamily_idem] at h2; rw [homogCompFamily_truncTotalFamily_of_le le_rfl] at h1 h2
  exact h1.trans h2.symm

/-- Recursive degree-`(k + 1)` formula for compositional iterates of a constant-free family:
`(φ^{m + 1})_{[k + 1]} = (φ^m)_{[k + 1]} ∘_subst φ_{[1]} + ((φ^m)_{\le k} ∘_subst φ)_{[k + 1]}`. -/
theorem homogCompFamily_succ_substCompIter [Finite σ] {φ : σ → MvPowerSeries σ R}
    (hφ₀ : ∀ i, constantCoeff (φ i) = 0) (k m : ℕ) :
    homogCompFamily (k + 1) (substCompIter φ (m + 1)) =
      substComp (homogCompFamily (k + 1) (substCompIter φ m)) (homogCompFamily 1 φ) +
        homogCompFamily (k + 1) (substComp (truncTotalFamily k (substCompIter φ m)) φ) := by
  rw [substCompIter_succ_right hφ₀ m, homogCompFamily_substComp_truncTotalFamily hφ₀ (k + 1),
    truncTotalFamily_eq_sum_homogCompFamily (k + 1), Finset.sum_range_succ,
    ← truncTotalFamily_eq_sum_homogCompFamily k, add_substComp _ _ hφ₀, homogCompFamily_add]
  have htail : homogCompFamily (k + 1)
        (substComp (homogCompFamily (k + 1) (substCompIter φ m)) φ) =
      substComp (homogCompFamily (k + 1) (substCompIter φ m)) (homogCompFamily 1 φ) := by
    rw [homogCompFamily_homogCompFamily_substComp _ hφ₀ (k + 1) (k + 1),
      show k + 1 + 1 - (k + 1) = 1 by omega, truncTotalFamily_eq_sum_homogCompFamily 1,
      Finset.sum_range_succ, Finset.sum_range_one, homogCompFamily_zero_eq_constFamily]
    have hconst : constFamily φ = 0 := by funext i; simp [hφ₀ i]
    rw [hconst, zero_add]
    exact homogCompFamily_eq_of_isHomogeneous
      (isHomogeneous_homogCompFamily_substComp_homogCompFamily_one (substCompIter φ m) φ (k + 1))
  rw [htail, add_comm]

/-- Truncating `substCompIter` at degree `k` depends only on the degree-`k` truncation of the
iterated constant-free family. -/
theorem truncTotalFamily_substCompIter [Finite σ] {φ ϕ : σ → MvPowerSeries σ R}
    (hφ₀ : ∀ i, constantCoeff (φ i) = 0) (hϕ₀ : ∀ i, constantCoeff (ϕ i) = 0) {k : ℕ}
    (htrunc : truncTotalFamily k ϕ = truncTotalFamily k φ) (m : ℕ) :
    truncTotalFamily k (substCompIter ϕ m) =
      truncTotalFamily k (substCompIter (truncTotalFamily k φ) m) := by
  have htr₀ : ∀ i, constantCoeff (truncTotalFamily k φ i) = 0 := fun i ↦ by
    rw [constantCoeff_truncTotalFamily, hφ₀ i]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [substCompIter_succ, substCompIter_succ,
      truncTotalFamily_substComp_eq_truncTotalFamily ϕ (constantCoeff_substCompIter hϕ₀ m) k,
      truncTotalFamily_substComp_eq_truncTotalFamily (truncTotalFamily k φ)
        (constantCoeff_substCompIter htr₀ m) k, htrunc, truncTotalFamily_idem, ih]

private lemma homogCompFamily_one_substCompIter [Fintype σ] [DecidableEq σ]
    {φ : σ → MvPowerSeries σ R} (hφ₀ : ∀ i, constantCoeff (φ i) = 0) (m : ℕ) :
    homogCompFamily 1 (substCompIter φ m) = linearFamily (originJacobian φ ^ m) := by
  funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily,
    originJacobian_substCompIter hφ₀ m]

/-- **Power perturbation identity (additive form)**: adding a degree-`(k + 1)` homogeneous
perturbation `u` to `truncTotalFamily k φ` shifts `(k + 1)`-st homogeneous component of the `m`-th
iterate by the linearized conjugation sum `∑ i < m, φ₁^i ∘ u ∘ φ₁^(m - 1 - i)`. -/
theorem homogCompFamily_succ_substCompIter_add [Fintype σ] [DecidableEq σ]
    {φ u : σ → MvPowerSeries σ R} (hφ₀ : ∀ i, constantCoeff (φ i) = 0) {k : ℕ} (hk : 1 ≤ k)
    (hu : ∀ i, IsHomogeneous (u i) (k + 1)) (m : ℕ) :
    homogCompFamily (k + 1) (substCompIter (truncTotalFamily k φ + u) m) =
      homogCompFamily (k + 1) (substCompIter (truncTotalFamily k φ) m) +
        ∑ i ∈ Finset.range m,
          substComp (linearFamily (originJacobian φ ^ i))
            (substComp u (linearFamily (originJacobian φ ^ (m - 1 - i)))) := by
  set ψ := truncTotalFamily k φ; set ϕ := ψ + u; set A := originJacobian φ
  have hψ₀ : ∀ i, constantCoeff (ψ i) = 0 := fun i ↦ by rw [constantCoeff_truncTotalFamily, hφ₀ i]
  have hu₀ : ∀ i, constantCoeff (u i) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact IsHomogeneous.coeff_eq_zero (hu i) (by simp)
  have hϕ₀ : ∀ i, constantCoeff (ϕ i) = 0 := fun i ↦ by simp [ϕ, hψ₀ i, hu₀ i]
  have hAψ : originJacobian ψ = A := originJacobian_truncTotalFamily hk φ
  have hAϕ : originJacobian ϕ = A := by
    ext i j; rw [originJacobian_eq_coeff_single]; dsimp only [ϕ]
    rw [Pi.add_apply, map_add, ← originJacobian_eq_coeff_single, hAψ,
      IsHomogeneous.coeff_eq_zero (hu i) (by simp; omega), add_zero]
  have hϕ_trunc : truncTotalFamily k ϕ = ψ := by
    rw [truncTotalFamily_add, truncTotalFamily_idem]
    have hu_trunc : truncTotalFamily k u = 0 := by
      funext i; ext d; rw [coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
      split_ifs with hd
      · exact IsHomogeneous.coeff_eq_zero (hu i) (by omega)
      · rfl
    rw [hu_trunc, add_zero]
  have hϕ1 : homogCompFamily 1 ϕ = linearFamily A := by
    funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily, hAϕ]
  have hψ1 : homogCompFamily 1 ψ = linearFamily A := by
    funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily, hAψ]
  have hϕ_succ : homogCompFamily (k + 1) ϕ = u := by
    dsimp only [ϕ]; rw [homogCompFamily_add, homogCompFamily_truncTotalFamily_of_lt
      (Nat.lt_succ_self k), zero_add, homogCompFamily_eq_of_isHomogeneous hu]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [substCompIter_succ_right hϕ₀ m,
      homogCompFamily_succ_substComp (constantCoeff_substCompIter hϕ₀ m) hϕ₀ hk,
      truncTotalFamily_substCompIter hφ₀ hϕ₀ hϕ_trunc m, hϕ_trunc,
      homogCompFamily_one_substCompIter hϕ₀ m, hAϕ, hϕ_succ, hϕ1, ih]
    have hlem := homogCompFamily_succ_substCompIter hψ₀ k m; rw [hψ1] at hlem
    have hdiff : homogCompFamily (k + 1) (substComp (truncTotalFamily k (substCompIter ψ m)) ψ) =
        homogCompFamily (k + 1) (substCompIter ψ (m + 1)) -
          substComp (homogCompFamily (k + 1) (substCompIter ψ m)) (linearFamily A) :=
      eq_sub_of_add_eq' hlem.symm
    rw [hdiff, add_substComp _ _ (constantCoeff_linearFamily A),
      sum_substComp_left _ _ (constantCoeff_linearFamily A)]
    have hsum_step : ∑ i ∈ Finset.range m,
          substComp (substComp (linearFamily (A ^ i))
            (substComp u (linearFamily (A ^ (m - 1 - i))))) (linearFamily A) =
        ∑ i ∈ Finset.range m,
          substComp (linearFamily (A ^ i))
            (substComp u (linearFamily (A ^ (m + 1 - 1 - i)))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [substComp_assoc (linearFamily (A ^ i))
          (fun j ↦ by rw [constantCoeff_substComp u (constantCoeff_linearFamily _), hu₀])
          (constantCoeff_linearFamily A),
        substComp_assoc u (constantCoeff_linearFamily _) (constantCoeff_linearFamily A),
        substComp_linearFamily_linearFamily, ← pow_succ,
        show m - 1 - i + 1 = m + 1 - 1 - i by omega]
    rw [hsum_step, Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero,
      linearFamily_one, substComp_X_right]; abel

/-- **Power perturbation identity (truncation-agreement form)**: for any constant-free `ϕ` agreeing
with `φ` through total degree `k ≥ 1`, `homogCompFamily (k + 1) (substCompIter ϕ m)` equals
`homogCompFamily (k + 1) (substCompIter (truncTotalFamily k φ) m)` plus the linearized conjugation
sum applied to `homogCompFamily (k + 1) ϕ`. -/
theorem homogCompFamily_succ_substCompIter_of_truncTotalFamily_eq [Fintype σ] [DecidableEq σ]
    {φ ϕ : σ → MvPowerSeries σ R} (hφ₀ : ∀ i, constantCoeff (φ i) = 0)
    (hϕ₀ : ∀ i, constantCoeff (ϕ i) = 0) {k : ℕ} (hk : 1 ≤ k)
    (htrunc : truncTotalFamily k ϕ = truncTotalFamily k φ) (m : ℕ) :
    homogCompFamily (k + 1) (substCompIter ϕ m) =
      homogCompFamily (k + 1) (substCompIter (truncTotalFamily k φ) m) +
        ∑ i ∈ Finset.range m,
          substComp (linearFamily (originJacobian φ ^ i))
            (substComp (homogCompFamily (k + 1) ϕ)
              (linearFamily (originJacobian φ ^ (m - 1 - i)))) := by
  have htrunc_iter := truncTotalFamily_substCompIter hϕ₀ hϕ₀
    (rfl : truncTotalFamily (k + 1) ϕ = _) m
  have hhom_eq := congrArg (homogCompFamily (k + 1)) htrunc_iter
  rw [homogCompFamily_truncTotalFamily_of_le le_rfl,
    homogCompFamily_truncTotalFamily_of_le le_rfl] at hhom_eq
  rw [hhom_eq, truncTotalFamily_eq_sum_homogCompFamily (k + 1), Finset.sum_range_succ,
    ← truncTotalFamily_eq_sum_homogCompFamily k, htrunc]
  exact homogCompFamily_succ_substCompIter_add hφ₀ hk
    (isHomogeneous_homogCompFamily (k + 1) ϕ) m

/-- Self-perturbation expansion at degree `k + 1` for any constant-free family `φ`. -/
theorem homogCompFamily_succ_substCompIter_self [Fintype σ] [DecidableEq σ]
    {φ : σ → MvPowerSeries σ R} (hφ₀ : ∀ i, constantCoeff (φ i) = 0) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) :
    homogCompFamily (k + 1) (substCompIter φ m) =
      homogCompFamily (k + 1) (substCompIter (truncTotalFamily k φ) m) +
        ∑ i ∈ Finset.range m,
          substComp (linearFamily (originJacobian φ ^ i))
            (substComp (homogCompFamily (k + 1) φ)
              (linearFamily (originJacobian φ ^ (m - 1 - i)))) :=
  homogCompFamily_succ_substCompIter_of_truncTotalFamily_eq hφ₀ hφ₀ hk rfl m

end PowerPerturbation

/-- Characterization of `φ ^ p = 1` in `CoordAuto σ R` when `(jacobianHom φ) ^ p = 1`. -/
theorem pow_eq_one_iff_homogCompFamily_truncTotalFamily {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ R} {p : ℕ} (hpJ : (jacobianHom φ) ^ p = 1) :
    φ ^ p = 1 ↔
      ∀ k : ℕ, 1 ≤ k →
        homogCompFamily (k + 1) (substCompIter (truncTotalFamily k (φ : σ → MvPowerSeries σ R)) p) +
          ∑ i ∈ Finset.range p,
            substComp (linearFamily (originJacobian (φ : σ → MvPowerSeries σ R) ^ i))
              (substComp (homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ R))
                (linearFamily (originJacobian (φ : σ → MvPowerSeries σ R) ^ (p - 1 - i)))) =
          0 := by
  constructor
  · intro hφp k hk
    rw [← homogCompFamily_succ_substCompIter_self φ.constantCoeff_apply hk p,
      ← coordAuto_coe_pow, hφp, coe_one]
    exact homogCompFamily_X_of_ne (by omega)
  · intro hall
    refine DFunLike.ext _ _ fun i ↦ ?_; ext d; rw [coordAuto_coe_pow, coe_one]
    have hdeg : ∀ n : ℕ,
        homogCompFamily n (substCompIter (φ : σ → MvPowerSeries σ R) p) =
          homogCompFamily n (X : σ → MvPowerSeries σ R) := fun n ↦ by
      rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
      · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
        rw [homogCompFamily_zero_eq_constFamily, homogCompFamily_zero_eq_constFamily]
        funext j; simp [constantCoeff_substCompIter φ.constantCoeff_apply p j]
      · funext j; rw [homogCompFamily_apply, homogCompFamily_apply,
          homogeneousComponent_one_eq_linearFamily,
          originJacobian_substCompIter φ.constantCoeff_apply p]
        have hpJ' : originJacobian (φ : σ → MvPowerSeries σ R) ^ p = 1 := by
          simpa [Units.ext_iff] using hpJ
        rw [hpJ', linearFamily_one, homogeneousComponent_one_X]
      · have h0 := hall (n - 1) (by omega)
        have hstep := homogCompFamily_succ_substCompIter_self φ.constantCoeff_apply
          (by omega : 1 ≤ n - 1) p
        rw [show n - 1 + 1 = n by omega] at h0 hstep
        rw [hstep, h0, (homogCompFamily_X_of_ne (by omega : n ≠ 1)).symm]
    have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) (hdeg d.degree)
    rw [coeff_homogCompFamily, coeff_homogCompFamily, ite_eq_left rfl, ite_eq_left rfl] at hc
    exact hc

/-- Characterization of `orderOf φ = p` in `CoordAuto σ R` when `orderOf (jacobianHom φ) = p`. -/
theorem orderOf_eq_iff_homogCompFamily_truncTotalFamily {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ R} {p : ℕ} (hpJ : orderOf (jacobianHom φ) = p) :
    orderOf φ = p ↔
      ∀ k : ℕ, 1 ≤ k →
        homogCompFamily (k + 1) (substCompIter (truncTotalFamily k (φ : σ → MvPowerSeries σ R)) p) +
          ∑ i ∈ Finset.range p,
            substComp (linearFamily (originJacobian (φ : σ → MvPowerSeries σ R) ^ i))
              (substComp (homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ R))
                (linearFamily (originJacobian (φ : σ → MvPowerSeries σ R) ^ (p - 1 - i)))) =
          0 := by
  have hpJpow : (jacobianHom φ) ^ p = 1 := by rw [← hpJ]; exact pow_orderOf_eq_one _
  rw [← pow_eq_one_iff_homogCompFamily_truncTotalFamily hpJpow]
  exact ⟨fun hord ↦ by rw [← hord]; exact pow_orderOf_eq_one φ,
    fun hφp ↦ Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hφp)
      (hpJ ▸ orderOf_map_dvd jacobianHom φ)⟩

/-! ### Diagonalizable periodic conjugacy and implicit equation -/

section DiagonalActionHelpers

private lemma finsuppProd_pow_fun {σ R : Type*} [CommRing R] (c : σ → R) (α : σ →₀ ℕ) (n : ℕ) :
    (α.prod fun j e ↦ (c j ^ n) ^ e) = (α.prod fun j e ↦ c j ^ e) ^ n := by
  dsimp only [Finsupp.prod]; simp_rw [← pow_mul, mul_comm n, pow_mul, Finset.prod_pow]

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

private lemma substComp_linearFamily_diagonal_left (c : σ → R) (f : σ → MvPowerSeries σ R) (i : σ) :
    substComp (linearFamily (Matrix.diagonal c)) f i = C (c i) * f i := by
  rw [substComp_linearFamily_left, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hji; rw [Matrix.diagonal_apply_ne _ hji.symm, map_zero, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma coeff_substComp_linearFamily_diagonal_left (c : σ → R)
    (f : σ → MvPowerSeries σ R) (i : σ) (α : σ →₀ ℕ) :
    coeff α (substComp (linearFamily (Matrix.diagonal c)) f i) = c i * coeff α (f i) := by
  rw [substComp_linearFamily_diagonal_left, coeff_C_mul]

private lemma finsuppProd_linearFamily_diagonal (c : σ → R) (d : σ →₀ ℕ) :
    (d.prod fun j k ↦ (linearFamily (Matrix.diagonal c) j) ^ k) =
      C (d.prod fun j k ↦ c j ^ k) * monomial d 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j k ↦ (linearFamily (Matrix.diagonal c) j) ^ k)
        (pow_zero _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j k ↦ c j ^ k) (pow_zero _),
      ih, linearFamily_diagonal, mul_pow, ← map_pow, X_pow_eq]
    calc C (c a ^ b) * monomial (Finsupp.single a b) 1 *
          (C (f.prod fun j k ↦ c j ^ k) * monomial f 1)
        = (C (c a ^ b) * C (f.prod fun j k ↦ c j ^ k)) *
            (monomial (Finsupp.single a b) 1 * monomial f 1) := by ring
      _ = C (c a ^ b * f.prod fun j k ↦ c j ^ k) * monomial (Finsupp.single a b + f) 1 := by
          rw [← map_mul, monomial_mul_monomial, one_mul]

private lemma coeff_substComp_linearFamily_diagonal_right (c : σ → R)
    (f : σ → MvPowerSeries σ R) (i : σ) (α : σ →₀ ℕ) :
    coeff α (substComp f (linearFamily (Matrix.diagonal c)) i) =
      coeff α (f i) * α.prod fun j k ↦ c j ^ k := by
  have hg : HasSubst (linearFamily (Matrix.diagonal c) : σ → MvPowerSeries σ R) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linearFamily _)
  rw [substComp_apply, coeff_subst hg]
  simp_rw [finsuppProd_linearFamily_diagonal, coeff_C_mul, coeff_monomial]
  rw [finsum_eq_single _ α]
  · simp [smul_eq_mul]
  · intro d hd; rw [ite_eq_right (fun h ↦ hd h.symm), mul_zero, smul_zero]

private lemma substComp_linearFamily_scalar_left (ω : R) (f : σ → MvPowerSeries σ R) :
    substComp (linearFamily (ω • (1 : Matrix σ σ R))) f = ω • f := by
  funext i
  have hdiag : ω • (1 : Matrix σ σ R) = Matrix.diagonal (fun _ ↦ ω) := by
    ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, substComp_linearFamily_diagonal_left, Pi.smul_apply, smul_eq_C_mul]

private lemma substComp_linearFamily_scalar_right (ω : R) {f : σ → MvPowerSeries σ R}
    {m : ℕ} (hf : ∀ i, IsHomogeneous (f i) m) :
    substComp f (linearFamily (ω • (1 : Matrix σ σ R))) = ω ^ m • f := by
  have hdiag : ω • (1 : Matrix σ σ R) = Matrix.diagonal (fun _ ↦ ω) := by
    ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hprod : ∀ α : σ →₀ ℕ, (α.prod fun _ k ↦ ω ^ k) = ω ^ α.degree := fun α ↦ by
    dsimp only [Finsupp.prod]; rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  funext i; ext α
  rw [hdiag, coeff_substComp_linearFamily_diagonal_right, hprod, Pi.smul_apply, coeff_smul]
  by_cases hα : α.degree = m
  · rw [hα, mul_comm]
  · rw [IsHomogeneous.coeff_eq_zero (hf i) hα, zero_mul, mul_zero]

private lemma coeff_substComp_linearFamily_diagonal_conj (d : σ → R)
    (r : σ → MvPowerSeries σ R) (m n : ℕ) (i : σ) (α : σ →₀ ℕ) :
    coeff α (substComp (linearFamily (Matrix.diagonal d ^ m))
        (substComp r (linearFamily (Matrix.diagonal d ^ n))) i) =
      d i ^ m * coeff α (r i) * (α.prod fun j e ↦ d j ^ e) ^ n := by
  rw [Matrix.diagonal_pow, Matrix.diagonal_pow, coeff_substComp_linearFamily_diagonal_left,
    coeff_substComp_linearFamily_diagonal_right, Pi.pow_apply]
  simp_rw [Pi.pow_apply]; rw [finsuppProd_pow_fun, mul_assoc]

end DiagonalActionHelpers

section PeriodicConjugacy

private lemma exists_homog_commutator_eq_of_isDiag {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {p : ℕ} (hp : (p : K) ≠ 0) {d : σ → K} (hd : ∀ i, d i ^ p = 1) {k : ℕ}
    {r : σ → MvPowerSeries σ K} (hr : ∀ i, IsHomogeneous (r i) (k + 1))
    (hR : ∑ m ∈ Finset.range p,
      substComp (linearFamily (Matrix.diagonal d ^ m))
        (substComp r (linearFamily (Matrix.diagonal d ^ (p - 1 - m)))) = 0) :
    ∃ u : σ → MvPowerSeries σ K, (∀ i, IsHomogeneous (u i) (k + 1)) ∧
      substComp (linearFamily (Matrix.diagonal d)) u -
        substComp u (linearFamily (Matrix.diagonal d)) = r := by
  classical
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
  set μ : (σ →₀ ℕ) → K := fun α ↦ α.prod fun j e ↦ d j ^ e
  have hμp : ∀ α, μ α ^ p = 1 := fun α ↦ by
    dsimp only [μ, Finsupp.prod]; rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ ↦ by rw [← pow_mul, mul_comm, pow_mul, hd j, one_pow]
  have hμne : ∀ α, μ α ≠ 0 := fun α h0 ↦ by
    have h1 := hμp α; rw [h0, zero_pow hp_pos.ne'] at h1; exact zero_ne_one h1
  have hvanish : ∀ (i : σ) (α : σ →₀ ℕ), d i = μ α → coeff α (r i) = 0 := by
    intro i α hdi
    have hc := congrArg (fun f : σ → MvPowerSeries σ K ↦ coeff α (f i)) hR
    rw [Pi.zero_apply, coeff_zero, Finset.sum_apply, map_sum] at hc
    have hsum : ∑ m ∈ Finset.range p, coeff α (substComp (linearFamily (Matrix.diagonal d ^ m))
          (substComp r (linearFamily (Matrix.diagonal d ^ (p - 1 - m)))) i) =
        (p : K) * μ α ^ (p - 1) * coeff α (r i) := by
      calc ∑ m ∈ Finset.range p, coeff α (substComp (linearFamily (Matrix.diagonal d ^ m))
            (substComp r (linearFamily (Matrix.diagonal d ^ (p - 1 - m)))) i)
          = ∑ m ∈ Finset.range p, d i ^ m * coeff α (r i) * μ α ^ (p - 1 - m) :=
            Finset.sum_congr rfl fun m _ ↦ coeff_substComp_linearFamily_diagonal_conj d r m _ i α
        _ = ∑ m ∈ Finset.range p, μ α ^ (p - 1) * coeff α (r i) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [Finset.mem_range] at hm
              rw [hdi, mul_right_comm, ← pow_add, show m + (p - 1 - m) = p - 1 by omega]
        _ = (p : K) * μ α ^ (p - 1) * coeff α (r i) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    rw [hsum] at hc
    exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero hp (pow_ne_zero _ (hμne α)))
  let u : σ → MvPowerSeries σ K := fun i α ↦
    if Finsupp.weight (fun _ ↦ 1) α = k + 1 ∧ d i ≠ μ α then coeff α (r i) / (d i - μ α) else 0
  refine ⟨u, fun i {α} hα ↦ ?_, ?_⟩
  · by_contra hdeg; apply hα
    change (if Finsupp.weight (fun _ ↦ 1) α = k + 1 ∧ d i ≠ μ α then
      coeff α (r i) / (d i - μ α) else 0) = 0
    exact ite_eq_right (fun h ↦ hdeg h.1)
  · funext i; ext α
    rw [Pi.sub_apply, map_sub, coeff_substComp_linearFamily_diagonal_left,
      coeff_substComp_linearFamily_diagonal_right, mul_comm (coeff α (u i)) (μ α), ← sub_mul]
    change (d i - μ α) * (if Finsupp.weight (fun _ ↦ 1) α = k + 1 ∧ d i ≠ μ α then
      coeff α (r i) / (d i - μ α) else 0) = coeff α (r i)
    by_cases hdeg : Finsupp.weight (fun _ ↦ 1) α = k + 1
    · by_cases hne : d i = μ α
      · simp [hdeg, hne, hvanish i α hne]
      · rw [ite_eq_left ⟨hdeg, hne⟩, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
    · rw [ite_eq_right (fun h ↦ hdeg h.1), mul_zero]
      exact (IsHomogeneous.coeff_eq_zero (hr i) (by
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hdeg)).symm

private lemma isFormalCoordAuto_X_add_homog {σ R : Type*} [CommRing R] [Finite σ]
    {u : σ → MvPowerSeries σ R} {m : ℕ} (hm : 2 ≤ m)
    (hu : ∀ i, IsHomogeneous (u i) m) :
    IsFormalCoordAuto ((X : σ → MvPowerSeries σ R) + u) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hcc : ∀ i, constantCoeff (((X : σ → MvPowerSeries σ R) + u) i) = 0 := fun i ↦ by
    rw [Pi.add_apply, map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply]
    exact IsHomogeneous.coeff_eq_zero (hu i) (by simp; omega)
  have hJ : originJacobian ((X : σ → MvPowerSeries σ R) + u) = 1 := by
    ext i j; rw [originJacobian_eq_coeff_single, Pi.add_apply, map_add,
      IsHomogeneous.coeff_eq_zero (hu i) (by simp; omega), add_zero,
      ← originJacobian_eq_coeff_single, originJacobian_X]
  exact isFormalCoordAuto_iff_isUnit_det.mpr ⟨hcc, by rw [hJ, Matrix.det_one]; exact isUnit_one⟩

private lemma truncTotalFamily_eq_zero_of_isHomogeneous_gt {σ R : Type*} [CommRing R] [Finite σ]
    {k m : ℕ} (hkm : k < m) {u : σ → MvPowerSeries σ R} (hu : ∀ i, IsHomogeneous (u i) m) :
    truncTotalFamily k u = 0 := by
  funext i; ext d; rw [coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
  split_ifs with hd
  · exact IsHomogeneous.coeff_eq_zero (hu i) (by omega)
  · rfl

private lemma truncTotalFamily_substComp_of_isHomogeneous {σ R : Type*} [CommRing R] [Finite σ]
    {u g : σ → MvPowerSeries σ R} {k : ℕ} (hu : ∀ i, IsHomogeneous (u i) (k + 1))
    (hg : ∀ j, constantCoeff (g j) = 0) : truncTotalFamily k (substComp u g) = 0 := by
  have hu_eq := homogCompFamily_eq_of_isHomogeneous hu
  rw [← hu_eq, truncTotalFamily_homogCompFamily_substComp u hg (k + 1) k, tsub_self]
  have hg0 : truncTotalFamily 0 g = 0 := funext fun j ↦ by
    ext d; rw [coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hd
    · have hd0 : d = 0 := Finsupp.support_eq_empty.mp
        (Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          have hpos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          have hle : d x ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
          omega)
      rw [hd0, coeff_zero_eq_constantCoeff, hg j]
    · rfl
  rw [hg0, hu_eq]; funext i; ext d; rw [coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
  split_ifs with hd
  · rw [substComp_apply, coeff_subst (hasSubst_of_constantCoeff_zero fun _ ↦ rfl)]
    refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ?_
    by_cases hα0 : α = 0
    · rw [hα0, IsHomogeneous.coeff_eq_zero (hu i) (by simp), zero_smul]
    · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα0
      have hprod : (α.prod fun x e ↦ (0 : σ → MvPowerSeries σ R) x ^ e) = 0 :=
        Finset.prod_eq_zero hj (zero_pow (Finsupp.mem_support_iff.mp hj))
      rw [hprod, coeff_zero, smul_zero]
  · rfl

private lemma homogCompFamily_succ_substComp_of_isHomogeneous {σ R : Type*} [CommRing R]
    [Finite σ] {u g : σ → MvPowerSeries σ R} {k : ℕ} (hu : ∀ i, IsHomogeneous (u i) (k + 1))
    (hg : ∀ j, constantCoeff (g j) = 0) :
    homogCompFamily (k + 1) (substComp u g) = substComp u (homogCompFamily 1 g) := by
  rw [← homogCompFamily_eq_of_isHomogeneous hu,
    homogCompFamily_homogCompFamily_substComp u hg (k + 1) (k + 1),
    show k + 1 + 1 - (k + 1) = 1 by omega, truncTotalFamily_eq_sum_homogCompFamily 1,
    Finset.sum_range_succ, Finset.sum_range_one, homogCompFamily_zero_eq_constFamily]
  have hconst : constFamily g = 0 := by funext j; simp [hg j]
  rw [hconst, zero_add]
  have hhom := isHomogeneous_homogCompFamily_substComp_homogCompFamily_one u g (k + 1)
  rw [homogCompFamily_eq_of_isHomogeneous hu] at hhom ⊢
  exact homogCompFamily_eq_of_isHomogeneous hhom

private lemma conj_step_of_isDiag {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {p : ℕ} (hp : (p : K) ≠ 0) {φ ψ : CoordAuto σ K}
    (hdiag : (jacobianHom φ : Matrix σ σ K).IsDiag) (hAp : (jacobianHom φ) ^ p = 1)
    {k : ℕ} (hk : 1 ≤ k) (hψ1 : ψ ∈ congruenceSubgroup σ K 1)
    (htrunc : truncTotalFamily k ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      truncTotalFamily k ((linearSection (jacobianHom φ) * ψ : CoordAuto σ K) :
        σ → MvPowerSeries σ K))
    (hφp : truncTotalFamily (k + 1) ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X) :
    ∃ δ : CoordAuto σ K, δ ∈ congruenceSubgroup σ K k ∧
      truncTotalFamily (k + 1) (((δ * ψ) * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
        truncTotalFamily (k + 1) ((linearSection (jacobianHom φ) * (δ * ψ) : CoordAuto σ K) :
          σ → MvPowerSeries σ K) := by
  set A := jacobianHom φ; set L : CoordAuto σ K := linearSection A
  set d : σ → K := fun i ↦ (A : Matrix σ σ K) i i
  have hAd : (A : Matrix σ σ K) = Matrix.diagonal d := hdiag.diagonal_diag.symm
  have hd : ∀ i, d i ^ p = 1 := fun i ↦ by
    have hpow : (1 : Matrix σ σ K) = Matrix.diagonal (fun j ↦ d j ^ p) := by
      calc (1 : Matrix σ σ K) = ((A ^ p : Matrix.GeneralLinearGroup σ K) : Matrix σ σ K) := by
            rw [hAp, Units.val_one]
        _ = (A : Matrix σ σ K) ^ p := Units.val_pow_eq_pow_val A p
        _ = Matrix.diagonal (fun j ↦ d j ^ p) := by rw [hAd, Matrix.diagonal_pow]; rfl
    simpa using (congrArg (fun M : Matrix σ σ K ↦ M i i) hpow).symm
  set χ : CoordAuto σ K := ψ * φ * ψ⁻¹
  have hχk : truncTotalFamily k (χ : σ → MvPowerSeries σ K) =
      truncTotalFamily k (L : σ → MvPowerSeries σ K) := by
    rw [← jetMk_eq_iff] at htrunc ⊢; dsimp only [χ]
    rw [map_mul (jetMk σ K k) (ψ * φ), htrunc, map_mul, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one]
  have hχp : homogCompFamily (k + 1) (substCompIter (χ : σ → MvPowerSeries σ K) p) = 0 := by
    have hjk : jetMk σ K (k + 1) (χ ^ p) = 1 := by
      have hconj : χ ^ p = ψ * φ ^ p * ψ⁻¹ := by simp [χ, conj_pow]
      have hφmk : jetMk σ K (k + 1) (φ ^ p) = 1 := by
        rwa [jetMk_eq_one_iff, mem_congruenceSubgroup_iff_of_pos (by omega)]
      rw [hconj, map_mul, map_mul, hφmk, mul_one, ← map_mul, mul_inv_cancel, map_one]
    rw [jetMk_eq_one_iff, mem_congruenceSubgroup_iff_of_pos (by omega)] at hjk
    rw [← coordAuto_coe_pow, ← homogCompFamily_truncTotalFamily_of_le le_rfl, hjk,
      homogCompFamily_X_of_ne (by omega)]
  have hLp : homogCompFamily (k + 1) (substCompIter (L : σ → MvPowerSeries σ K) p) = 0 := by
    rw [← coordAuto_coe_pow, show L ^ p = 1 from by simp [L, ← map_pow, hAp], coe_one]
    exact homogCompFamily_X_of_ne (by omega)
  have hpert := homogCompFamily_succ_substCompIter_of_truncTotalFamily_eq
    L.constantCoeff_apply χ.constantCoeff_apply hk hχk p
  have hL_trunc : truncTotalFamily k (L : σ → MvPowerSeries σ K) = L :=
    truncTotalFamily_of_isHomogeneous hk fun i ↦ by
      rw [linearSection_apply]; exact isHomogeneous_one_linearFamily _ i
  rw [hχp, hL_trunc, hLp, zero_add, linearSection_apply, originJacobian_linearFamily] at hpert
  have hR : ∑ m ∈ Finset.range p, substComp (linearFamily (Matrix.diagonal d ^ m))
        (substComp (homogCompFamily (k + 1) (χ : σ → MvPowerSeries σ K))
          (linearFamily (Matrix.diagonal d ^ (p - 1 - m)))) = 0 := by
    simpa [← hAd] using hpert.symm
  obtain ⟨u, hu, hu_eq⟩ := exists_homog_commutator_eq_of_isDiag hp hd
    (isHomogeneous_homogCompFamily (k + 1) (χ : σ → MvPowerSeries σ K)) hR
  have hu₀ : ∀ i, constantCoeff (u i) = 0 := fun i ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact IsHomogeneous.coeff_eq_zero (hu i) (by simp)
  let δ : CoordAuto σ K := ⟨X + u, isFormalCoordAuto_X_add_homog (by omega : 2 ≤ k + 1) hu⟩
  have hδk : δ ∈ congruenceSubgroup σ K k := by
    rw [mem_congruenceSubgroup_iff_of_pos hk]; change truncTotalFamily k (X + u) = X
    rw [truncTotalFamily_add, truncTotalFamily_X_of_pos hk,
      truncTotalFamily_eq_zero_of_isHomogeneous_gt (Nat.lt_succ_self k) hu, add_zero]
  refine ⟨δ, hδk, ?_⟩
  rw [truncTotalFamily_eq_sum_homogCompFamily (k + 1), Finset.sum_range_succ,
    ← truncTotalFamily_eq_sum_homogCompFamily k,
    truncTotalFamily_eq_sum_homogCompFamily (k + 1), Finset.sum_range_succ,
    ← truncTotalFamily_eq_sum_homogCompFamily k]
  have htrunc_step : truncTotalFamily k (((δ * ψ) * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      truncTotalFamily k ((L * (δ * ψ) : CoordAuto σ K) : σ → MvPowerSeries σ K) := by
    rw [← jetMk_eq_iff] at htrunc ⊢
    rw [map_mul (jetMk σ K k) (δ * ψ) φ, map_mul (jetMk σ K k) δ ψ, jetMk_eq_one_iff.mpr hδk,
      one_mul, ← map_mul, htrunc, map_mul (jetMk σ K k) L ψ, map_mul (jetMk σ K k) L (δ * ψ),
      map_mul (jetMk σ K k) δ ψ, jetMk_eq_one_iff.mpr hδk, one_mul]
  rw [htrunc_step]; congr 1
  have hL1 : homogCompFamily 1 (L : σ → MvPowerSeries σ K) = L :=
    homogCompFamily_eq_of_isHomogeneous fun i ↦ by
      rw [linearSection_apply]; exact isHomogeneous_one_linearFamily _ i
  have hLk1 : homogCompFamily (k + 1) (L : σ → MvPowerSeries σ K) = 0 :=
    homogCompFamily_of_isHomogeneous_ne (fun i ↦ by
      rw [linearSection_apply]; exact isHomogeneous_one_linearFamily _ i) (by omega)
  have hχ1 : homogCompFamily 1 (χ : σ → MvPowerSeries σ K) = L := by
    rw [← homogCompFamily_truncTotalFamily_of_le hk (χ : _), hχk,
      homogCompFamily_truncTotalFamily_of_le hk, hL1]
  have hψ1_hom : homogCompFamily 1 (ψ : σ → MvPowerSeries σ K) = X := by
    rw [← homogCompFamily_truncTotalFamily_of_le le_rfl (ψ : _),
      (mem_congruenceSubgroup_iff_of_pos le_rfl).mp hψ1, homogCompFamily_one_X]
  have hψφ_eq_χψ : ψ * φ = χ * ψ := by simp [χ, mul_assoc]
  have hχψ_succ : homogCompFamily (k + 1) ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      homogCompFamily (k + 1) ((L * ψ : CoordAuto σ K) : σ → MvPowerSeries σ K) +
        homogCompFamily (k + 1) (χ : σ → MvPowerSeries σ K) := by
    rw [hψφ_eq_χψ, coe_mul χ ψ, coe_mul L ψ,
      homogCompFamily_succ_substComp χ.constantCoeff_apply ψ.constantCoeff_apply hk,
      homogCompFamily_succ_substComp L.constantCoeff_apply ψ.constantCoeff_apply hk,
      hχk, hχ1, hL1, hLk1, hψ1_hom, substComp_X_right]
    have h0 : substComp (0 : σ → MvPowerSeries σ K) (X : σ → MvPowerSeries σ K) = 0 := by
      funext i; rw [substComp_apply, Pi.zero_apply, subst_self]; rfl
    rw [h0, add_zero]
  have hδψφ : homogCompFamily (k + 1) (((δ * ψ) * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      homogCompFamily (k + 1) ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) +
        substComp u (L : σ → MvPowerSeries σ K) := by
    rw [mul_assoc, coe_mul]
    change homogCompFamily (k + 1) (substComp (X + u) ((ψ * φ : CoordAuto σ K) : _)) = _
    rw [add_substComp _ _ (ψ * φ).constantCoeff_apply, X_substComp (ψ * φ).constantCoeff_apply,
      homogCompFamily_add, homogCompFamily_succ_substComp_of_isHomogeneous hu
        (ψ * φ).constantCoeff_apply]
    have hcomp1 : homogCompFamily 1 ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) = L := by
      funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily,
        originJacobian_coe, map_mul,
        (MonoidHom.mem_ker.mp (congruenceSubgroup_one σ K ▸ hψ1)), one_mul, linearSection_apply]
    rw [hcomp1]
  have hLδψ : homogCompFamily (k + 1) ((L * (δ * ψ) : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      homogCompFamily (k + 1) ((L * ψ : CoordAuto σ K) : σ → MvPowerSeries σ K) +
        substComp (L : σ → MvPowerSeries σ K) u := by
    rw [coe_mul, coe_mul]
    change homogCompFamily (k + 1) (substComp (L : _) (substComp (X + u) (ψ : _))) = _
    rw [add_substComp _ _ ψ.constantCoeff_apply, X_substComp ψ.constantCoeff_apply,
      linearSection_apply,
      isHomogeneous_one_substComp_add (isHomogeneous_one_linearFamily A.val),
      homogCompFamily_add, ← linearSection_apply A]; congr 1
    have huψ : homogCompFamily (k + 1) (substComp u (ψ : σ → MvPowerSeries σ K)) = u := by
      rw [homogCompFamily_succ_substComp_of_isHomogeneous hu ψ.constantCoeff_apply,
        hψ1_hom, substComp_X_right]
    have hu_g0 : ∀ i, constantCoeff (substComp u (ψ : σ → MvPowerSeries σ K) i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp u ψ.constantCoeff_apply, hu₀]
    rw [← hL1, homogCompFamily_homogCompFamily_substComp _ hu_g0 1 (k + 1),
      show k + 1 + 1 - 1 = k + 1 by omega, truncTotalFamily_eq_sum_homogCompFamily (k + 1),
      Finset.sum_range_succ, ← truncTotalFamily_eq_sum_homogCompFamily k,
      truncTotalFamily_substComp_of_isHomogeneous hu ψ.constantCoeff_apply, zero_add, huψ]
    have hhom := isHomogeneous_homogCompFamily_one_substComp_homogCompFamily
      (L : σ → MvPowerSeries σ K) u (k + 1)
    rw [hL1, homogCompFamily_eq_of_isHomogeneous hu] at hhom
    rw [hL1]; exact homogCompFamily_eq_of_isHomogeneous hhom
  rw [hδψφ, hLδψ, hχψ_succ]
  have hcomm_diff : substComp (L : σ → MvPowerSeries σ K) u -
      substComp u (L : σ → MvPowerSeries σ K) =
      homogCompFamily (k + 1) (χ : σ → MvPowerSeries σ K) := by simpa [L, hAd] using hu_eq
  rw [← hcomm_diff]; abel

private lemma exists_conj_truncTotalFamily_of_isDiag {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {p : ℕ} (hp : (p : K) ≠ 0) {φ : CoordAuto σ K}
    (hdiag : (jacobianHom φ : Matrix σ σ K).IsDiag) (hAp : (jacobianHom φ) ^ p = 1)
    {n : ℕ} (hn : 1 ≤ n)
    (hφp : truncTotalFamily n ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X) :
    ∃ ψ : CoordAuto σ K, ψ ∈ congruenceSubgroup σ K 1 ∧
      truncTotalFamily n ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
        truncTotalFamily n ((linearSection (jacobianHom φ) * ψ : CoordAuto σ K) :
          σ → MvPowerSeries σ K) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, (congruenceSubgroup σ K 1).one_mem, ?_⟩
    rw [one_mul, mul_one, ← jetMk_eq_iff, ← (jetGroupOneEquivGL σ K).injective.eq_iff,
      jetGroupOneEquivGL_apply, jetGroupOneEquivGL_apply, jacobianHom_linearSection]
  | succ k hk ih =>
    have hφpk : truncTotalFamily k ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
      rw [← truncTotalFamily_truncTotalFamily_of_le (Nat.le_succ k) ((φ ^ p : CoordAuto σ K) : _),
        hφp, truncTotalFamily_X_of_pos hk]
    obtain ⟨ψ, hψ1, hψk⟩ := ih hφpk
    obtain ⟨δ, hδk, hδψ⟩ := conj_step_of_isDiag hp hdiag hAp hk hψ1 hψk hφp
    exact ⟨δ * ψ, (congruenceSubgroup σ K 1).mul_mem
      (congruenceSubgroup_antitone σ K hk hδk) hψ1, hδψ⟩

/-- **Diagonalizable conjugacy (diagonal core)**: over any field `K`, if `φ : CoordAuto σ K`
satisfies `φ ^ p = 1` with `(p : K) ≠ 0` and has diagonal origin Jacobian, then `φ` is conjugate
via some `ψ ∈ K₁(σ, K)` to `linearSection (jacobianHom φ)`. -/
theorem exists_mem_congruenceSubgroup_one_eq_conj_linearSection_of_isDiag {σ K : Type*} [Field K]
    [Fintype σ] [DecidableEq σ] {φ : CoordAuto σ K} {p : ℕ} (hp : (p : K) ≠ 0) (hφp : φ ^ p = 1)
    (hdiag : (jacobianHom φ : Matrix σ σ K).IsDiag) :
    ∃ ψ : CoordAuto σ K, ψ ∈ congruenceSubgroup σ K 1 ∧
      φ = ψ⁻¹ * linearSection (jacobianHom φ) * ψ := by
  set L : CoordAuto σ K := linearSection (jacobianHom φ)
  have hAp : (jacobianHom φ) ^ p = 1 := by rw [← map_pow, hφp, map_one]
  let State (k : ℕ) := {ψ : CoordAuto σ K // ψ ∈ congruenceSubgroup σ K 1 ∧
    truncTotalFamily (k + 1) ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      truncTotalFamily (k + 1) ((L * ψ : CoordAuto σ K) : σ → MvPowerSeries σ K)}
  have hstep : ∀ (k : ℕ) (s : State k),
      {s' : State (k + 1) //
        truncTotalFamily (k + 1) (s'.1 : σ → MvPowerSeries σ K) =
          truncTotalFamily (k + 1) (s.1 : σ → MvPowerSeries σ K)} := by
    intro k s
    have hφpk : truncTotalFamily (k + 2) ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
      rw [hφp, coe_one, truncTotalFamily_X_of_pos (by omega)]
    have hδ := Classical.choose_spec
      (conj_step_of_isDiag hp hdiag hAp (by omega : 1 ≤ k + 1) s.2.1 s.2.2 hφpk)
    set δ := Classical.choose
      (conj_step_of_isDiag hp hdiag hAp (by omega : 1 ≤ k + 1) s.2.1 s.2.2 hφpk)
    refine ⟨⟨δ * s.1, (congruenceSubgroup σ K 1).mul_mem
      (congruenceSubgroup_antitone σ K (by omega : 1 ≤ k + 1) hδ.1) s.2.1, hδ.2⟩, ?_⟩
    rw [← jetMk_eq_iff, map_mul, jetMk_eq_one_iff.mpr hδ.1, one_mul]
  let S : (k : ℕ) → State k := Nat.rec
    ⟨1, (congruenceSubgroup σ K 1).one_mem, by
      change truncTotalFamily 1 ((1 * φ : CoordAuto σ K) : _) =
        truncTotalFamily 1 ((L * 1 : CoordAuto σ K) : _)
      rw [one_mul, mul_one, ← jetMk_eq_iff, ← (jetGroupOneEquivGL σ K).injective.eq_iff,
        jetGroupOneEquivGL_apply, jetGroupOneEquivGL_apply, jacobianHom_linearSection]⟩
    fun k s ↦ (hstep k s).1
  have hS_le : ∀ {m n : ℕ}, m ≤ n →
      truncTotalFamily (m + 1) ((S n).1 : σ → MvPowerSeries σ K) =
        truncTotalFamily (m + 1) ((S m).1 : σ → MvPowerSeries σ K) := by
    intro m n hmn; induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← truncTotalFamily_truncTotalFamily_of_le (by omega : m + 1 ≤ k + 1) ((S (k + 1)).1 : _),
        (hstep k (S k)).2,
        truncTotalFamily_truncTotalFamily_of_le (by omega : m + 1 ≤ k + 1) ((S k).1 : _), ih]
  let ψFun : σ → MvPowerSeries σ K := fun i d ↦
    coeff d (((S (d.degree - 1)).1 : σ → MvPowerSeries σ K) i)
  have hψ_trunc : ∀ k : ℕ, truncTotalFamily (k + 1) ψFun =
      truncTotalFamily (k + 1) ((S k).1 : σ → MvPowerSeries σ K) := by
    intro k; funext i; ext d; rw [coeff_truncTotalFamily, coeff_truncTotalFamily]
    split_ifs with hd
    · have hle := congrArg (fun f : σ → MvPowerSeries σ K ↦ coeff d (f i))
        (hS_le (by omega : d.degree - 1 ≤ k))
      rw [coeff_truncTotalFamily, coeff_truncTotalFamily,
        ite_eq_left (by omega : d.degree ≤ d.degree - 1 + 1),
        ite_eq_left (by omega : d.degree ≤ d.degree - 1 + 1)] at hle; exact hle.symm
    · rfl
  have hψ_cc : ∀ i, constantCoeff (ψFun i) = 0 := fun i ↦ by
    have h0 := congrArg (fun f : σ → MvPowerSeries σ K ↦ constantCoeff (f i)) (hψ_trunc 0)
    rwa [constantCoeff_truncTotalFamily, constantCoeff_truncTotalFamily,
      (S 0).1.constantCoeff_apply] at h0
  have hψ_J : originJacobian ψFun = 1 := by
    have h1 := originJacobian_truncTotalFamily (by omega : 1 ≤ 1) ψFun
    rw [hψ_trunc 0, originJacobian_truncTotalFamily (by omega : 1 ≤ 1)] at h1
    let φ0 : CoordAuto σ K := (S 0).1
    have hm : φ0 ∈ congruenceSubgroup σ K 1 := (S 0).2.1
    rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff] at hm
    change originJacobian (φ0 : σ → MvPowerSeries σ K) = originJacobian ψFun at h1
    rw [hm] at h1; exact h1.symm
  let ψ : CoordAuto σ K := ⟨ψFun, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hψ_cc, by rw [hψ_J, Matrix.det_one]; exact isUnit_one⟩⟩
  have hψ1 : ψ ∈ congruenceSubgroup σ K 1 := by
    rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]; exact hψ_J
  have hconj : ψ * φ = L * ψ := by
    refine DFunLike.ext _ _ fun i ↦ MvPowerSeries.ext fun d ↦ ?_
    have htrunc_deg : truncTotalFamily (d.degree + 1)
          ((ψ * φ : CoordAuto σ K) : σ → MvPowerSeries σ K) =
        truncTotalFamily (d.degree + 1) ((L * ψ : CoordAuto σ K) : σ → MvPowerSeries σ K) := by
      rw [coe_mul, coe_mul,
        truncTotalFamily_substComp_eq_truncTotalFamily _ φ.constantCoeff_apply (d.degree + 1),
        truncTotalFamily_substComp_eq_truncTotalFamily _ ψ.constantCoeff_apply (d.degree + 1),
        show (ψ : σ → MvPowerSeries σ K) = ψFun from rfl, hψ_trunc d.degree,
        ← truncTotalFamily_substComp_eq_truncTotalFamily _ φ.constantCoeff_apply (d.degree + 1),
        ← truncTotalFamily_substComp_eq_truncTotalFamily _ (S d.degree).1.constantCoeff_apply
          (d.degree + 1), ← coe_mul, ← coe_mul, (S d.degree).2.2]
    have hc := congrArg (fun f : σ → MvPowerSeries σ K ↦ coeff d (f i)) htrunc_deg
    rwa [coeff_truncTotalFamily, coeff_truncTotalFamily,
      ite_eq_left (by omega : d.degree ≤ d.degree + 1),
      ite_eq_left (by omega : d.degree ≤ d.degree + 1)] at hc
  refine ⟨ψ, hψ1, ?_⟩; rw [mul_assoc, ← hconj, inv_mul_cancel_left]

/-- **Diagonalizable conjugacy**: over any field `K`, if `φ : CoordAuto σ K` satisfies
`φ ^ p = 1` with `(p : K) ≠ 0` and `(jacobianHom φ : Matrix σ σ K)` is diagonalizable, then `φ` is
conjugate in `CoordAuto σ K` to `linearSection (jacobianHom φ)`. -/
theorem exists_conj_linearSection_of_isDiagonalizable {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ K} {p : ℕ} (hp : (p : K) ≠ 0) (hφp : φ ^ p = 1)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (jacobianHom φ : Matrix σ σ K)) :
    ∃ ψ : CoordAuto σ K, φ = ψ⁻¹ * linearSection (jacobianHom φ) * ψ := by
  obtain ⟨P, d, hP⟩ := (PaperLib.Matrix.isDiagonalizable_iff _).mp hdiag
  let φ' : CoordAuto σ K := linearSection P⁻¹ * φ * linearSection P
  have hφ'p : φ' ^ p = 1 := by
    have hconj : φ' = linearSection P⁻¹ * φ * (linearSection P⁻¹)⁻¹ := by simp [φ', map_inv]
    rw [hconj, conj_pow, hφp, mul_one, mul_inv_cancel]
  have hdiag' : (jacobianHom φ' : Matrix σ σ K).IsDiag := by
    have hJ' : (jacobianHom φ' : Matrix σ σ K) =
        (↑P⁻¹ : Matrix σ σ K) * (jacobianHom φ : Matrix σ σ K) * (P : Matrix σ σ K) := by
      simp [φ', map_mul, Matrix.mul_assoc]
    rw [hJ', hP]
    exact Matrix.isDiag_diagonal d
  obtain ⟨ψ₀, -, hψ₀⟩ :=
    exists_mem_congruenceSubgroup_one_eq_conj_linearSection_of_isDiag hp hφ'p hdiag'
  let ψ : CoordAuto σ K := linearSection P * ψ₀ * linearSection P⁻¹
  refine ⟨ψ, ?_⟩
  have h2 : linearSection P * linearSection P⁻¹ = (1 : CoordAuto σ K) := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hψ_inv : ψ⁻¹ = linearSection P * ψ₀⁻¹ * linearSection P⁻¹ := by
    simp [ψ, mul_inv_rev, mul_assoc, ← map_inv]
  have hL' : linearSection (jacobianHom φ') =
      linearSection P⁻¹ * linearSection (jacobianHom φ) * linearSection P := by
    simp [φ', map_mul]
  have h1 : linearSection P * (linearSection P⁻¹ * φ * linearSection P) *
      linearSection P⁻¹ = φ := by
    calc linearSection P * (linearSection P⁻¹ * φ * linearSection P) * linearSection P⁻¹
        = (linearSection P * linearSection P⁻¹) * φ * (linearSection P * linearSection P⁻¹) := by
          simp only [mul_assoc]
      _ = φ := by rw [h2, one_mul, mul_one]
  calc φ = linearSection P * (linearSection P⁻¹ * φ * linearSection P) * linearSection P⁻¹ :=
        h1.symm
    _ = linearSection P * (ψ₀⁻¹ * linearSection (jacobianHom φ') * ψ₀) * linearSection P⁻¹ := by
        change linearSection P * φ' * linearSection P⁻¹ = _
        conv_lhs => rw [hψ₀]
    _ = linearSection P * (ψ₀⁻¹ * (linearSection P⁻¹ * linearSection (jacobianHom φ) *
          linearSection P) * ψ₀) * linearSection P⁻¹ := by rw [hL']
    _ = (linearSection P * ψ₀⁻¹ * linearSection P⁻¹) * linearSection (jacobianHom φ) *
          (linearSection P * ψ₀ * linearSection P⁻¹) := by simp only [mul_assoc]
    _ = ψ⁻¹ * linearSection (jacobianHom φ) * ψ := by rw [← hψ_inv]

/-- Exact-order specialization of `exists_conj_linearSection_of_isDiagonalizable` matching
Section 1 Theorem and Theorem  (`orderOf φ = p`). -/
theorem exists_conj_linearSection_of_orderOf_eq {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ K} {p : ℕ} (hp : (p : K) ≠ 0) (hord : orderOf φ = p)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (jacobianHom φ : Matrix σ σ K)) :
    ∃ ψ : CoordAuto σ K, φ = ψ⁻¹ * linearSection (jacobianHom φ) * ψ :=
  exists_conj_linearSection_of_isDiagonalizable hp (hord ▸ pow_orderOf_eq_one φ) hdiag

/-- **Implicit functional equation**: any `φ : CoordAuto σ K` satisfying `φ ^ p = 1` with
diagonalizable origin Jacobian and `(p : K) ≠ 0` satisfies `ψ(φ(X)) = J(φ) · ψ(X)` for some
`ψ : CoordAuto σ K`. -/
theorem exists_implicit_functional_eq_of_isDiagonalizable {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {φ : CoordAuto σ K} {p : ℕ} (hp : (p : K) ≠ 0) (hφp : φ ^ p = 1)
    (hdiag : PaperLib.Matrix.IsDiagonalizable (jacobianHom φ : Matrix σ σ K)) :
    ∃ ψ : CoordAuto σ K,
      substComp (ψ : σ → MvPowerSeries σ K) (φ : σ → MvPowerSeries σ K) =
        substComp (linearFamily (jacobianHom φ : Matrix σ σ K)) (ψ : σ → MvPowerSeries σ K) := by
  obtain ⟨ψ, hψ⟩ := exists_conj_linearSection_of_isDiagonalizable hp hφp hdiag
  refine ⟨ψ, ?_⟩
  have hmul : ψ * φ = linearSection (jacobianHom φ) * ψ := by
    conv_lhs => rw [hψ]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  simpa [coe_mul] using congrArg (fun γ : CoordAuto σ K ↦ (γ : σ → MvPowerSeries σ K)) hmul

/-- **Symmetric `2`-periodic implicit equation**: when `(2 : K) ≠ 0`, `orderOf φ = 2`, and
`jacobianHom φ = -1`, there exists `ψ : CoordAuto σ K` such that `ψ(φ(X)) + ψ(X) = 0`. -/
theorem exists_substComp_add_self_eq_zero_of_orderOf_two {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] (h2 : (2 : K) ≠ 0) {φ : CoordAuto σ K} (hord : orderOf φ = 2)
    (hJ : (jacobianHom φ : Matrix σ σ K) = -1) :
    ∃ ψ : CoordAuto σ K,
      substComp (ψ : σ → MvPowerSeries σ K) (φ : σ → MvPowerSeries σ K) +
        (ψ : σ → MvPowerSeries σ K) = 0 := by
  have hφ2 : φ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one φ
  have hdiagM : (jacobianHom φ : Matrix σ σ K).IsDiag := fun i j hij ↦ by
    simp [hJ, Matrix.one_apply_ne hij]
  obtain ⟨ψ, hψ⟩ := exists_implicit_functional_eq_of_isDiagonalizable h2 hφ2
    (PaperLib.Matrix.IsDiag.isDiagonalizable hdiagM)
  refine ⟨ψ, ?_⟩
  have hneg : substComp (linearFamily (jacobianHom φ : Matrix σ σ K)) (ψ : σ → MvPowerSeries σ K) =
      -(ψ : σ → MvPowerSeries σ K) := by
    rw [hJ, show (-1 : Matrix σ σ K) = (-1 : K) • (1 : Matrix σ σ K) by ext; simp,
      substComp_linearFamily_scalar_left, neg_one_smul]
  rw [hψ, hneg, neg_add_cancel]

/-- **Complex periodic classification**: every finite-order automorphism `φ : CoordAuto σ ℂ` is
conjugate in `CoordAuto σ ℂ` to its linear part `linearSection (jacobianHom φ)`. -/
theorem exists_conj_linearSection_complex {σ : Type*} [Fintype σ] [DecidableEq σ]
    {φ : CoordAuto σ ℂ} (hfin : IsOfFinOrder φ) :
    ∃ ψ : CoordAuto σ ℂ, φ = ψ⁻¹ * linearSection (jacobianHom φ) * ψ := by
  obtain ⟨p, hp_pos, hφp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hAp : (jacobianHom φ : Matrix σ σ ℂ) ^ p = 1 := by
    have h := congrArg (fun g : Matrix.GeneralLinearGroup σ ℂ ↦ (g : Matrix σ σ ℂ))
      (by rw [← map_pow, hφp, map_one] : (jacobianHom φ) ^ p = 1)
    simpa using h
  exact exists_conj_linearSection_of_isDiagonalizable (Nat.cast_ne_zero.mpr hp_pos.ne') hφp
    (isDiagonalizable_of_pow_eq_one_complex hp_pos.ne' hAp)

end PeriodicConjugacy

/-! ### Scalar periodic characterization and empty-index sharpness -/

section ScalarPeriodic

private lemma geom_sum_inv_pow {K : Type*} [Field K] {ω : K} {p : ℕ}
    (hω : IsPrimitiveRoot ω p) (k : ℕ) :
    (ω⁻¹) ^ (k + 1) * ∑ i ∈ Finset.range p, ((ω⁻¹) ^ k) ^ i =
      if p ∣ k then (p : K) * ω⁻¹ else 0 := by
  have hωinv : IsPrimitiveRoot ω⁻¹ p := hω.inv
  split_ifs with hdvd
  · have hk1 : (ω⁻¹) ^ k = 1 := (hωinv.pow_eq_one_iff_dvd k).mpr hdvd
    rw [pow_succ', hk1, mul_one]; simp [mul_comm]
  · have hne1 : (ω⁻¹) ^ k ≠ 1 := mt (hωinv.pow_eq_one_iff_dvd k).mp hdvd
    have hpowp : ((ω⁻¹) ^ k) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωinv.pow_eq_one, one_pow]
    have hmul : (1 - (ω⁻¹) ^ k) * ∑ i ∈ Finset.range p, ((ω⁻¹) ^ k) ^ i = 0 := by
      rw [mul_neg_geom_sum, hpowp, sub_self]
    rw [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1.symm), mul_zero]

private lemma scalar_conj_sum_eq {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {p : ℕ} (hp : (p : K) ≠ 0) {ω : K} (hω : IsPrimitiveRoot ω p)
    {A : Matrix σ σ K} (hA : A = ω • (1 : Matrix σ σ K))
    {k : ℕ} {u : σ → MvPowerSeries σ K} (hu : ∀ i, IsHomogeneous (u i) (k + 1)) :
    ∑ i ∈ Finset.range p,
        substComp (linearFamily (A ^ i)) (substComp u (linearFamily (A ^ (p - 1 - i)))) =
      (if p ∣ k then (p : K) * ω⁻¹ else 0) • u := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
  have hω0 : ω ≠ 0 := hω.ne_zero hp_pos.ne'
  have hsum : ∑ i ∈ Finset.range p,
        substComp (linearFamily (A ^ i)) (substComp u (linearFamily (A ^ (p - 1 - i)))) =
      (∑ i ∈ Finset.range p, (ω⁻¹) ^ (k + 1) * ((ω⁻¹) ^ k) ^ i) • u := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [hA, smul_one_pow_matrix, smul_one_pow_matrix,
      substComp_linearFamily_scalar_right (ω ^ (p - 1 - i)) hu,
      substComp_linearFamily_scalar_left (ω ^ i), smul_smul]; congr 1
    have hpow_inv : ω ^ (p - 1 - i) = (ω⁻¹) ^ (i + 1) := by
      apply mul_right_cancel₀ (pow_ne_zero (i + 1) hω0)
      rw [← pow_add, show p - 1 - i + (i + 1) = p by omega, hω.pow_eq_one,
        ← mul_pow, inv_mul_cancel₀ hω0, one_pow]
    rw [hpow_inv, ← pow_mul]
    calc ω ^ i * (ω⁻¹) ^ ((i + 1) * (k + 1))
        = (ω⁻¹)⁻¹ ^ i * (ω⁻¹) ^ (i + (k + 1 + k * i)) := by
          rw [inv_inv, show (i + 1) * (k + 1) = i + (k + 1 + k * i) by ring]
      _ = ((ω⁻¹) ^ i)⁻¹ * (ω⁻¹) ^ i * (ω⁻¹) ^ (k + 1 + k * i) := by
          rw [inv_pow, pow_add (ω⁻¹) i, mul_assoc]
      _ = (ω⁻¹) ^ (k + 1) * ((ω⁻¹) ^ k) ^ i := by
          rw [inv_mul_cancel₀ (pow_ne_zero i (inv_ne_zero hω0)), one_mul, pow_add, pow_mul]
  rw [hsum, ← Finset.mul_sum, geom_sum_inv_pow hω k]

/-- **Divisibility-split periodicity criterion**: for `(p : K) ≠ 0`, `IsPrimitiveRoot ω p`, and
`jacobianHom φ = ω • 1`, `φ ^ p = 1` holds iff for all `k ≥ 1`,
`φ_{[k+1]} = -(ω / p) • ((φ_{\le k})^p)_{[k+1]}` when `p ∣ k` and
`((φ_{\le k})^p)_{[k+1]} = 0` when `¬ p ∣ k`. -/
theorem pow_eq_one_iff_homogCompFamily_dvd_and_not_dvd {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K} (hω : IsPrimitiveRoot ω p)
    {φ : CoordAuto σ K} (hJ : (jacobianHom φ : Matrix σ σ K) = ω • (1 : Matrix σ σ K)) :
    φ ^ p = 1 ↔
      ∀ k : ℕ, 1 ≤ k →
        (p ∣ k → homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ K) =
          -(ω / (p : K)) • homogCompFamily (k + 1)
            (substCompIter (truncTotalFamily k (φ : σ → MvPowerSeries σ K)) p)) ∧
        (¬ p ∣ k → homogCompFamily (k + 1)
          (substCompIter (truncTotalFamily k (φ : σ → MvPowerSeries σ K)) p) = 0) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
  have hω0 : ω ≠ 0 := hω.ne_zero hp_pos.ne'
  have hpJ : (jacobianHom φ) ^ p = 1 := by
    ext i j; change ((jacobianHom φ : Matrix σ σ K) ^ p) i j = (1 : Matrix σ σ K) i j
    rw [hJ, smul_one_pow_matrix, hω.pow_eq_one, one_smul]
  rw [pow_eq_one_iff_homogCompFamily_truncTotalFamily hpJ]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk_eq := h k hk
    rw [originJacobian_coe, scalar_conj_sum_eq hp hω hJ
        (isHomogeneous_homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ K))] at hk_eq
    refine ⟨fun hdvd ↦ ?_, fun hndvd ↦ ?_⟩
    · rw [ite_eq_left hdvd] at hk_eq
      have hmul := congrArg (fun v : σ → MvPowerSeries σ K ↦ (-(ω / (p : K))) • v)
        (eq_neg_of_add_eq_zero_right hk_eq)
      have hc : ω / (p : K) * ((p : K) * ω⁻¹) = 1 := by field_simp [hp, hω0]
      rwa [smul_neg, smul_smul, neg_mul, hc, neg_one_smul, neg_inj] at hmul
    · rwa [ite_eq_right hndvd, zero_smul, add_zero] at hk_eq
  · rw [originJacobian_coe, scalar_conj_sum_eq hp hω hJ
        (isHomogeneous_homogCompFamily (k + 1) (φ : σ → MvPowerSeries σ K))]
    by_cases hdvd : p ∣ k
    · rw [ite_eq_left hdvd, (h k hk).1 hdvd, smul_smul]
      have hc : (p : K) * ω⁻¹ * -(ω / (p : K)) = -1 := by field_simp [hp, hω0]
      rw [hc, neg_one_smul, add_neg_cancel]
    · rw [ite_eq_right hdvd, zero_smul, add_zero, (h k hk).2 hdvd]

private lemma homogCompFamily_add_pow_step {σ K : Type*} [Field K] [Finite σ] [DecidableEq σ]
    {p : ℕ} (hp_pos : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p) {k s : ℕ} (hs1 : 1 ≤ s)
    (hsp : s + 1 ≤ p) {ϕ : CoordAuto σ K}
    (hϕ_J : originJacobian (ϕ : σ → MvPowerSeries σ K) = ω • (1 : Matrix σ σ K))
    (hϕ_hi : homogCompFamily (p * k + s + 1) (ϕ : σ → MvPowerSeries σ K) = 0)
    (ih : truncTotalFamily (p * k + s) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X) :
    truncTotalFamily (p * k + (s + 1)) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
  have : Fintype σ := Fintype.ofFinite σ
  have hm : 1 ≤ p * k + s := by omega
  set m := p * k + s; set ψ : CoordAuto σ K := (ϕ ^ (p - 1))⁻¹
  have hω0 := hω.ne_zero hp_pos.ne'
  have hmul_eq : ϕ ^ (p - 1) * ϕ = ϕ ^ p := by rw [← pow_succ, Nat.sub_one_add_one hp_pos.ne']
  have hmul_comm : ϕ * ϕ ^ (p - 1) = ϕ ^ p := by rw [← pow_succ', Nat.sub_one_add_one hp_pos.ne']
  have hψ_trunc : truncTotalFamily m (ϕ : σ → MvPowerSeries σ K) =
      truncTotalFamily m (ψ : σ → MvPowerSeries σ K) :=
    truncTotalFamily_eq_inv m (by rw [hmul_eq, ih, coe_one, truncTotalFamily_X_of_pos hm])
  have hϕ1 : homogCompFamily 1 (ϕ : σ → MvPowerSeries σ K) =
      linearFamily (ω • (1 : Matrix σ σ K)) := by
    funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily, hϕ_J]
  have hψ1 : homogCompFamily 1 (ψ : σ → MvPowerSeries σ K) =
      linearFamily (ω • (1 : Matrix σ σ K)) := by
    rw [← homogCompFamily_truncTotalFamily_of_le hm (ψ : _), ← hψ_trunc,
      homogCompFamily_truncTotalFamily_of_le hm, hϕ1]
  have hpm1_1 : homogCompFamily 1 ((ϕ ^ (p - 1) : CoordAuto σ K) : σ → MvPowerSeries σ K) =
      linearFamily (ω ^ (p - 1) • (1 : Matrix σ σ K)) := by
    funext i; rw [homogCompFamily_apply, homogeneousComponent_one_eq_linearFamily,
      originJacobian_coe, map_pow, Units.val_pow_eq_pow_val, jacobianHom_apply, hϕ_J,
      smul_one_pow_matrix]
  have hright : homogCompFamily (m + 1) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) +
      ω ^ (p - 1) • homogCompFamily (m + 1) (ψ : σ → MvPowerSeries σ K) = 0 := by
    have h1 := homogCompFamily_succ_substComp
      (ϕ ^ (p - 1)).constantCoeff_apply ψ.constantCoeff_apply hm
    have h2 := homogCompFamily_succ_substComp
      (ϕ ^ (p - 1)).constantCoeff_apply ϕ.constantCoeff_apply hm
    have h1_0 : homogCompFamily (m + 1)
        (substComp ((ϕ ^ (p - 1) : CoordAuto σ K) : _) (ψ : _)) = 0 := by
      rw [← coe_mul, mul_inv_cancel, coe_one]; exact homogCompFamily_X_of_ne (by omega)
    rw [h1_0, ← hψ_trunc, hψ1, hpm1_1, substComp_linearFamily_scalar_left] at h1
    rw [← coe_mul, hmul_eq, hϕ_hi, hϕ1, hpm1_1, substComp_linearFamily_scalar_left,
      smul_zero, add_zero] at h2
    rw [h2, add_right_comm, ← h1]
  have hleft : homogCompFamily (m + 1) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) +
      (ω ^ (p - 1)) ^ (m + 1) • homogCompFamily (m + 1) (ψ : σ → MvPowerSeries σ K) = 0 := by
    have h1 := homogCompFamily_succ_substComp
      ψ.constantCoeff_apply (ϕ ^ (p - 1)).constantCoeff_apply hm
    have h2 := homogCompFamily_succ_substComp
      ϕ.constantCoeff_apply (ϕ ^ (p - 1)).constantCoeff_apply hm
    have h1_0 : homogCompFamily (m + 1)
        (substComp (ψ : _) ((ϕ ^ (p - 1) : CoordAuto σ K) : _)) = 0 := by
      rw [← coe_mul, inv_mul_cancel, coe_one]; exact homogCompFamily_X_of_ne (by omega)
    rw [h1_0, ← hψ_trunc, hψ1, hpm1_1, substComp_linearFamily_scalar_right (ω ^ (p - 1))
      (isHomogeneous_homogCompFamily (m + 1) (ψ : _))] at h1
    rw [← coe_mul, hmul_comm, hϕ_hi, hϕ1, hpm1_1] at h2
    have h0s : substComp (0 : σ → MvPowerSeries σ K)
        (linearFamily (ω ^ (p - 1) • (1 : Matrix σ σ K))) = 0 := by
      funext i; rw [substComp_apply, Pi.zero_apply, ← map_zero (C (R := K) (σ := σ)), subst_C,
        map_zero]
    rw [h0s, add_zero] at h2; rw [h2, ← h1]
  have hdiff_smul : (ω ^ (p - 1) - (ω ^ (p - 1)) ^ (m + 1)) •
      homogCompFamily (m + 1) (ψ : σ → MvPowerSeries σ K) = 0 := by
    rw [sub_smul]; have := congrArg₂ (· - ·) hright hleft; simpa using this
  have hcoeff_ne : ω ^ (p - 1) - (ω ^ (p - 1)) ^ (m + 1) ≠ 0 := by
    have hωinv : ω ^ (p - 1) = ω⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_one_add_one hp_pos.ne', hω.pow_eq_one]
    rw [hωinv, show m + 1 = p * k + (s + 1) by omega, pow_add, pow_mul, hω.inv.pow_eq_one,
      one_pow, one_mul, sub_ne_zero]
    intro heq
    have hpow_s : (ω⁻¹) ^ s = 1 := by
      have hmul := congrArg (· * ω) heq
      rw [inv_mul_cancel₀ hω0, pow_succ, mul_assoc, inv_mul_cancel₀ hω0, mul_one] at hmul
      exact hmul.symm
    exact hω.inv.pow_ne_one_of_pos_of_lt (by omega) (by omega : s < p) hpow_s
  have hψm1 : homogCompFamily (m + 1) (ψ : σ → MvPowerSeries σ K) = 0 := by
    by_contra hne
    have : ∃ i d, coeff d (homogCompFamily (m + 1) (ψ : σ → MvPowerSeries σ K) i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (funext fun i ↦ MvPowerSeries.ext fun d ↦ hall i d)
    obtain ⟨i, d, hid⟩ := this
    have hc := congrArg (fun f : σ → MvPowerSeries σ K ↦ coeff d (f i)) hdiff_smul
    rw [Pi.zero_apply, coeff_zero, Pi.smul_apply, coeff_smul, mul_eq_zero] at hc
    exact absurd (hc.resolve_left hcoeff_ne) hid
  rw [hψm1, smul_zero, add_zero] at hright
  rw [show p * k + (s + 1) = m + 1 by omega, truncTotalFamily_eq_sum_homogCompFamily (m + 1),
    Finset.sum_range_succ, ← truncTotalFamily_eq_sum_homogCompFamily m, ih, hright, add_zero]

/-- **Inductive vanishing in degree intervals `[pk + 2, pk + p]`**: if `φ` is `p`-periodic through
degree `pk` (`k ≥ 1`) with scalar Jacobian `ω • 1`, then replacing `φ_{pk+1}` by
`-(ω / p) • ((φ_{\le pk})^p)_{[pk+1]}` forces `(ϕ^p)_{[r]} = 0` for all `pk + 2 ≤ r ≤ pk + p`. -/
theorem homogCompFamily_add_pow_eq_zero_of_le {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {p : ℕ} (hp : (p : K) ≠ 0) {ω : K} (hω : IsPrimitiveRoot ω p)
    {k : ℕ} (hk : 1 ≤ k) {φ : CoordAuto σ K}
    (hJ : (jacobianHom φ : Matrix σ σ K) = ω • (1 : Matrix σ σ K))
    (hper : truncTotalFamily (p * k) ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X)
    {r : ℕ} (hr1 : p * k + 2 ≤ r) (hr2 : r ≤ p * k + p) :
    homogCompFamily r (substCompIter
      (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K) +
        -(ω / (p : K)) • homogCompFamily (p * k + 1)
          (substCompIter (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K)) p)) p) = 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
  have hω0 : ω ≠ 0 := hω.ne_zero hp_pos.ne'
  set u := -(ω / (p : K)) • homogCompFamily (p * k + 1)
    (substCompIter (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K)) p)
  have hu : ∀ i, IsHomogeneous (u i) (p * k + 1) :=
    isHomogeneous_smul_family _ (isHomogeneous_homogCompFamily (p * k + 1) _)
  set ϕFun := truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K) + u
  have hpk_pos : 1 ≤ p * k := Nat.mul_pos hp_pos hk
  have hϕ_trunc : truncTotalFamily (p * k) ϕFun = truncTotalFamily (p * k) (φ : _) := by
    rw [truncTotalFamily_add, truncTotalFamily_idem,
      truncTotalFamily_eq_zero_of_isHomogeneous_gt (Nat.lt_succ_self _) hu, add_zero]
  have hϕ_cc : ∀ i, constantCoeff (ϕFun i) = 0 := fun i ↦ by
    have hc := congrArg (fun f : σ → MvPowerSeries σ K ↦ constantCoeff (f i)) hϕ_trunc
    rwa [constantCoeff_truncTotalFamily, constantCoeff_truncTotalFamily,
      φ.constantCoeff_apply] at hc
  have hϕ_J : originJacobian ϕFun = ω • (1 : Matrix σ σ K) := by
    calc originJacobian ϕFun = originJacobian (truncTotalFamily (p * k) ϕFun) :=
          (originJacobian_truncTotalFamily hpk_pos ϕFun).symm
      _ = originJacobian (truncTotalFamily (p * k) (φ : _)) := by rw [hϕ_trunc]
      _ = ω • (1 : Matrix σ σ K) := by
          rw [originJacobian_truncTotalFamily hpk_pos, originJacobian_coe, hJ]
  let ϕ : CoordAuto σ K := ⟨ϕFun, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨hϕ_cc, by
      rw [hϕ_J, Matrix.det_smul, Matrix.det_one, mul_one]; exact (hω.isUnit hp_pos.ne').pow _⟩⟩
  have hϕ_hi : ∀ m : ℕ, p * k + 2 ≤ m → homogCompFamily m (ϕ : σ → MvPowerSeries σ K) = 0 := by
    intro m hm; change homogCompFamily m (truncTotalFamily (p * k) (φ : _) + u) = 0
    rw [homogCompFamily_add, homogCompFamily_truncTotalFamily_of_lt (by omega), zero_add]
    exact homogCompFamily_of_isHomogeneous_ne hu (by omega)
  have hϕp_pk1 : truncTotalFamily (p * k + 1)
      ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
    have hbase :
        truncTotalFamily (p * k) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
      rw [coordAuto_coe_pow]; change truncTotalFamily (p * k) (substCompIter ϕFun p) = X
      rw [truncTotalFamily_substCompIter φ.constantCoeff_apply hϕ_cc hϕ_trunc p,
        ← truncTotalFamily_substCompIter φ.constantCoeff_apply φ.constantCoeff_apply rfl p,
        ← coordAuto_coe_pow, hper]
    have hsucc :
        homogCompFamily (p * k + 1) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = 0 := by
      rw [coordAuto_coe_pow]; change homogCompFamily (p * k + 1) (substCompIter ϕFun p) = 0
      dsimp only [ϕFun]
      rw [homogCompFamily_succ_substCompIter_add φ.constantCoeff_apply hpk_pos hu p,
        originJacobian_coe, scalar_conj_sum_eq hp hω hJ hu, ite_eq_left (dvd_mul_right p k)]
      simp only [u, smul_smul]
      have hc : (p : K) * ω⁻¹ * -(ω / (p : K)) = -1 := by field_simp [hp, hω0]
      rw [hc, neg_one_smul, add_neg_cancel]
    rw [truncTotalFamily_eq_sum_homogCompFamily (p * k + 1), Finset.sum_range_succ,
      ← truncTotalFamily_eq_sum_homogCompFamily (p * k), hbase, hsucc, add_zero]
  have hstep_le : ∀ s : ℕ, 1 ≤ s → s ≤ p →
      truncTotalFamily (p * k + s) ((ϕ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
    intro s hs1 hsp; induction s, hs1 using Nat.le_induction with
    | base => exact hϕp_pk1
    | succ s hs1 ih =>
      exact homogCompFamily_add_pow_step hp_pos hω hs1 hsp hϕ_J (hϕ_hi _ (by omega)) (ih (by omega))
  have hr_eq := hstep_le (r - p * k) (by omega) (by omega)
  rw [show p * k + (r - p * k) = r by omega] at hr_eq
  have hc := congrArg (homogCompFamily r) hr_eq
  rw [homogCompFamily_truncTotalFamily_of_le le_rfl, coordAuto_coe_pow] at hc
  exact hc.trans (homogCompFamily_X_of_ne (by omega))

/-- **Reduced scalar-Jacobian characterization (power-`p` form)**: for `(p : K) ≠ 0`,
`IsPrimitiveRoot ω p`, and `jacobianHom φ = ω • 1`, `φ ^ p = 1` holds iff
`φ_{[pk+1]} = -(ω / p) • ((φ_{\le pk})^p)_{[pk+1]}` for all `k ≥ 1`. -/
theorem pow_eq_one_iff_homogCompFamily_mul_succ {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K} (hω : IsPrimitiveRoot ω p)
    {φ : CoordAuto σ K} (hJ : (jacobianHom φ : Matrix σ σ K) = ω • (1 : Matrix σ σ K)) :
    φ ^ p = 1 ↔
      ∀ k : ℕ, 1 ≤ k →
        homogCompFamily (p * k + 1) (φ : σ → MvPowerSeries σ K) =
          -(ω / (p : K)) • homogCompFamily (p * k + 1)
            (substCompIter (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K)) p) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
  refine ⟨fun hφp k hk ↦ ?_, fun hrec ↦ ?_⟩
  · exact ((pow_eq_one_iff_homogCompFamily_dvd_and_not_dvd hp hω hJ).mp hφp
      (p * k) (Nat.mul_pos hp_pos hk)).1 (dvd_mul_right p k)
  · have hAp : (jacobianHom φ) ^ p = 1 := by
      ext i j; change ((jacobianHom φ : Matrix σ σ K) ^ p) i j = (1 : Matrix σ σ K) i j
      rw [hJ, smul_one_pow_matrix, hω.pow_eq_one, one_smul]
    have hdiag : (jacobianHom φ : Matrix σ σ K).IsDiag := by
      rw [Matrix.IsDiag]; intro i j hij
      rw [hJ, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    have htrunc_all : ∀ n : ℕ, 1 ≤ n →
        truncTotalFamily n ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = X := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base =>
        rw [← truncTotalFamily_X_of_pos (R := K) (σ := σ) one_pos, ← coe_one, ← jetMk_eq_iff,
          ← (jetGroupOneEquivGL σ K).injective.eq_iff, jetGroupOneEquivGL_apply,
          jetGroupOneEquivGL_apply, map_pow, hAp, map_one]
      | succ n hn ih =>
        have hhom_zero : homogCompFamily (n + 1)
            ((φ ^ p : CoordAuto σ K) : σ → MvPowerSeries σ K) = 0 := by
          rw [coordAuto_coe_pow, homogCompFamily_succ_substCompIter_self φ.constantCoeff_apply hn p,
            originJacobian_coe, scalar_conj_sum_eq hp hω hJ
              (isHomogeneous_homogCompFamily (n + 1) (φ : _))]
          by_cases hdvd : p ∣ n
          · obtain ⟨k, rfl⟩ := hdvd
            have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
            rw [ite_eq_left (dvd_mul_right p k), hrec k hk, smul_smul]
            have hc : (p : K) * ω⁻¹ * -(ω / (p : K)) = -1 := by
              field_simp [hp, hω.ne_zero hp_pos.ne']
            rw [hc, neg_one_smul, add_neg_cancel]
          · rw [ite_eq_right hdvd, zero_smul, add_zero]
            obtain ⟨ψ, hψ1, hψn⟩ := exists_conj_truncTotalFamily_of_isDiag hp hdiag hAp hn ih
            let g : CoordAuto σ K := ψ⁻¹ * linearSection (jacobianHom φ) * ψ
            have hgp : g ^ p = 1 := by
              have hg' : g = ψ⁻¹ * linearSection (jacobianHom φ) * (ψ⁻¹)⁻¹ := by simp [g]
              rw [hg', conj_pow, ← map_pow, hAp, map_one, mul_one, mul_inv_cancel]
            have hgn : truncTotalFamily n (g : σ → MvPowerSeries σ K) =
                truncTotalFamily n (φ : σ → MvPowerSeries σ K) := by
              rw [← jetMk_eq_iff] at hψn ⊢; dsimp only [g]
              rw [map_mul, map_mul, mul_assoc, ← map_mul, ← hψn, map_mul, ← mul_assoc,
                map_inv, inv_mul_cancel, one_mul]
            have hpert := homogCompFamily_succ_substCompIter_of_truncTotalFamily_eq
              φ.constantCoeff_apply g.constantCoeff_apply hn hgn p
            rw [← coordAuto_coe_pow, hgp, coe_one, homogCompFamily_X_of_ne (by omega),
              originJacobian_coe, scalar_conj_sum_eq hp hω hJ
                (isHomogeneous_homogCompFamily (n + 1) (g : _)),
              ite_eq_right hdvd, zero_smul, add_zero] at hpert
            exact hpert.symm
        rw [truncTotalFamily_eq_sum_homogCompFamily (n + 1), Finset.sum_range_succ,
          ← truncTotalFamily_eq_sum_homogCompFamily n, ih, hhom_zero, add_zero]
    refine DFunLike.ext _ _ fun i ↦ MvPowerSeries.ext fun d ↦ ?_
    have hc := congrArg (fun f : σ → MvPowerSeries σ K ↦ coeff d (f i))
      (htrunc_all (max d.degree 1) (le_max_right _ _))
    rwa [coeff_truncTotalFamily, ite_eq_left (le_max_left _ _), ← coe_one] at hc

/-- **Reduced scalar-Jacobian characterization (exact-order form)**: when `[Nonempty σ]`,
`(p : K) ≠ 0`, `IsPrimitiveRoot ω p`, and `jacobianHom φ = ω • 1`, `orderOf φ = p` iff
`φ_{[pk+1]} = -(ω / p) • ((φ_{\le pk})^p)_{[pk+1]}` for all `k ≥ 1`. -/
theorem orderOf_eq_iff_homogCompFamily_mul_succ {σ K : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K} (hω : IsPrimitiveRoot ω p)
    {φ : CoordAuto σ K} (hJ : (jacobianHom φ : Matrix σ σ K) = ω • (1 : Matrix σ σ K)) :
    orderOf φ = p ↔
      ∀ k : ℕ, 1 ≤ k →
        homogCompFamily (p * k + 1) (φ : σ → MvPowerSeries σ K) =
          -(ω / (p : K)) • homogCompFamily (p * k + 1)
            (substCompIter (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K)) p) := by
  have hpJ : orderOf (jacobianHom φ) = p := by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hp (by simp [h0])
    refine (orderOf_eq_iff hp_pos).mpr ⟨?_, fun m hm hm0 ↦ ?_⟩
    · ext i j; change ((jacobianHom φ : Matrix σ σ K) ^ p) i j = (1 : Matrix σ σ K) i j
      rw [hJ, smul_one_pow_matrix, hω.pow_eq_one, one_smul]
    · intro hpow
      have hc := congrArg (fun g : Matrix.GeneralLinearGroup σ K ↦ (g : Matrix σ σ K) i₀ i₀) hpow
      change ((jacobianHom φ : Matrix σ σ K) ^ m) i₀ i₀ = (1 : Matrix σ σ K) i₀ i₀ at hc
      rw [hJ, smul_one_pow_matrix, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at hc; exact hω.pow_ne_one_of_pos_of_lt hm0.ne' hm hc
  rw [← pow_eq_one_iff_homogCompFamily_mul_succ hp hω hJ]
  exact ⟨fun hord ↦ by rw [← hord]; exact pow_orderOf_eq_one φ,
    fun hφp ↦ Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hφp)
      (hpJ ▸ orderOf_map_dvd jacobianHom φ)⟩

/-- **Empty-index separation**: when `[IsEmpty σ]` and `2 ≤ p`, every `φ : CoordAuto σ K`
vacuously satisfies `jacobianHom φ = ω • 1` and the `pk + 1` recurrence, yet `orderOf φ = 1 ≠ p`,
showing `[Nonempty σ]` is necessary in `orderOf_eq_iff_homogCompFamily_mul_succ`. -/
theorem not_orderOf_eq_of_isEmpty {σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    [IsEmpty σ] {p : ℕ} (hp2 : 2 ≤ p) (ω : K) (φ : CoordAuto σ K) :
    (jacobianHom φ : Matrix σ σ K) = ω • (1 : Matrix σ σ K) ∧
      (∀ k : ℕ, 1 ≤ k →
        homogCompFamily (p * k + 1) (φ : σ → MvPowerSeries σ K) =
          -(ω / (p : K)) • homogCompFamily (p * k + 1)
            (substCompIter (truncTotalFamily (p * k) (φ : σ → MvPowerSeries σ K)) p)) ∧
      orderOf φ ≠ p := by
  have h1 : φ = 1 := DFunLike.ext φ 1 fun i ↦ (IsEmpty.false i).elim
  refine ⟨Subsingleton.elim _ _, fun k _ ↦ Subsingleton.elim _ _, ?_⟩
  rw [h1, orderOf_one]; omega

end ScalarPeriodic

end Papers.arxiv_2206_05525
