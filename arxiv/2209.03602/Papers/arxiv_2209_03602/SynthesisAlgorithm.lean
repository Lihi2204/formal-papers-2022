module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03602.Handelman
public import Papers.arxiv_2209_03602.Putinar
public import Papers.arxiv_2209_03602.SumOfSquaresMatrix
public import Papers.arxiv_2209_03602.TransitionSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step 3 QP Reduction, Soundness (Theorem 8), and Semi-Completeness (Theorem 9)

This module formalizes Section 3.3 (`sec:algo:detail`, `main.tex:919-978`) and Section 3.4
(`sec:algo:proof`, `main.tex:980-1005`) of *Template-based Program Synthesis using Stellensätze*
(`arXiv:2209.03602`), together with a concrete non-vacuity witness for the running example of
Figures 1–2 (`main.tex:267-320`):

- **Bridge lemmas**: `affineFormOfPoly_toMvPolynomial`, degree-bounded SOS `IsSumSqDeg` linked
  to Cholesky–Gram QP encoding (`isSumSqDeg_iff_exists_cholesky_gram`), and Archimedeanity of
  linear box bounds (`isArchimedean_of_box_bounds`).
- **Step 3 QP certificates**: both literal (`Step3Literal`, matching `main.tex:928-971`) and
  repaired (`Step3Repaired`, fixing Step 3.(i) strictness and Step 3.(iii) Branch 3).
- **Theorem 8 (Soundness, `main.tex:985-990`)**: `algorithm_soundness_literal` and
  `algorithm_soundness_repaired` (unconditional, no boundedness or strong positivity needed).
- **Theorem 9 (Semi-Completeness, `main.tex:992-999`)**:
  - `step3_farkas_strict_counterexample`: disproof of literal Step 3.(i) (`main.tex:935`).
  - `semicompleteness_counterexample`: disproof of literal Theorem 9 (`main.tex:992-999`).
  - `semicompleteness_repaired`: sharp repair under cutsets, box boundedness `M > 0`, strong
    positivity, and regular closure `closure Φ_M.sat = Φ_M.closureSystem.sat` on satisfiable
    higher-degree constraints.
  - `semicompleteness_nonstrict_lhs`: unconditional semi-completeness when all LHS guards are
    non-strict (`≥ 0`).
- **Running Example (Figures 1–2, `main.tex:267-320`)**: `runningExamplePTS_isInductivelyValid`
  and `runningExamplePTS_isValid`.

## Main definitions

* `Papers.arxiv_2209_03602.IsSumSqDeg`: degree-bounded sum-of-squares predicate.
* `Papers.arxiv_2209_03602.Step3FarkasLiteral`, `Step3FarkasRepaired`, `Step3Handelman`,
  `Step3PutinarLiteral`, `Step3PutinarRepaired`, `Step3Literal`, `Step3Repaired`.
* `Papers.arxiv_2209_03602.runningExamplePTS`: concrete PTS of Figures 1–2.

## Main results

* `Papers.arxiv_2209_03602.isSumSqDeg_iff_exists_cholesky_gram`: equivalence of `IsSumSqDeg d`
  with Cholesky–Gram QP representation (Theorems 6–7).
* `Papers.arxiv_2209_03602.isArchimedean_of_box_bounds`: linear box bounds `-M ≤ xⱼ ≤ M`
  generate an Archimedean quadratic module.
* `Papers.arxiv_2209_03602.algorithm_soundness_literal`, `algorithm_soundness_repaired`:
  **Theorem 8** (Soundness).
* `Papers.arxiv_2209_03602.step3_farkas_strict_counterexample`,
  `semicompleteness_counterexample`: disproofs of literal Step 3.(i) and literal **Theorem 9**.
* `Papers.arxiv_2209_03602.semicompleteness_repaired`, `semicompleteness_nonstrict_lhs`:
  sharp repairs of **Theorem 9**.
* `Papers.arxiv_2209_03602.runningExamplePTS_isInductivelyValid`: non-vacuity witness for
  Figures 1–2.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial
open scoped Matrix

public section

/-! ### Part 1: Bridge Lemmas (Affine Forms, Degree-Bounded SOS, and Box Archimedianity) -/

section BridgeLemmas

/-- Extract an `AffineForm n` from any polynomial `p` of `totalDegree ≤ 1`. -/
@[expose] noncomputable def affineFormOfPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    AffineForm n where
  const := p.coeff 0
  coeff := fun j ↦ p.coeff (Finsupp.single j 1)

theorem affineFormOfPoly_toMvPolynomial {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.totalDegree ≤ 1) :
    (affineFormOfPoly p).toMvPolynomial = p := by
  ext α
  rw [AffineForm.toMvPolynomial_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hα0 : α = 0
  · subst hα0
    simp only [↓reduceIte, affineFormOfPoly]
    have hsum0 : ∑ j : Fin n, p.coeff (Finsupp.single j 1) *
        (if Finsupp.single j 1 = (0 : Fin n →₀ ℕ) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Finsupp.single j 1 ≠ (0 : Fin n →₀ ℕ) := by
        intro h; have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h; simp at this
      simp [hne]
    rw [hsum0, add_zero]
  · simp only [ite_eq_right (Ne.symm hα0), zero_add, affineFormOfPoly]
    by_cases hmem : α ∈ p.support
    · have hα_deg : α.sum (fun _ e ↦ e) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hmem) hdeg
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, α j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hα0 (Finsupp.ext hall)
      have hj₀_mem : j₀ ∈ α.support := Finsupp.mem_support_iff.2 hj₀
      have hj₀_le : α j₀ ≤ 1 := le_trans
        (Finset.single_le_sum (f := fun i ↦ α i) (fun _ _ ↦ Nat.zero_le _) hj₀_mem) hα_deg
      have hj₀_eq : α j₀ = 1 := by omega
      have hα_eq : α = Finsupp.single j₀ 1 := by
        ext j
        by_cases hjj : j = j₀
        · subst hjj; rw [Finsupp.single_eq_same, hj₀_eq]
        · rw [Finsupp.single_eq_of_ne hjj]
          by_contra hne
          have hj_mem : j ∈ α.support := Finsupp.mem_support_iff.2 hne
          have hsub : ({j₀, j} : Finset (Fin n)) ⊆ α.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ α i) hsub
          rw [Finset.sum_pair (Ne.symm hjj)] at hsum_le
          have : α j₀ + α j ≤ α.sum (fun _ e ↦ e) := hsum_le
          omega
      rw [hα_eq, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        have hsing : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := by
          intro h; have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) h
          simp [Finsupp.single_eq_of_ne hne] at this
        simp [hsing]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    · have hp0 : p.coeff α = 0 := MvPolynomial.notMem_support_iff.1 hmem
      rw [hp0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hs
      · rw [hs, hp0, zero_mul]
      · simp

/-- Degree-bounded sum of squares: `p = ∑ qᵢ²` with each `qᵢ` of total degree `≤ d`. -/
def IsSumSqDeg {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (q : Fin k → MvPolynomial (Fin n) ℝ),
    (∀ i, (q i).totalDegree ≤ d) ∧ p = ∑ i, (q i) ^ 2

theorem IsSumSqDeg.isSumSq {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : IsSumSqDeg d p) :
    IsSumSq p := by
  rcases h with ⟨k, q, _, rfl⟩
  exact IsSumSq.sum_sq Finset.univ q

theorem IsSumSqDeg.mono {n d₁ d₂ : ℕ} {p : MvPolynomial (Fin n) ℝ} (hd : d₁ ≤ d₂)
    (h : IsSumSqDeg d₁ p) : IsSumSqDeg d₂ p := by
  rcases h with ⟨k, q, hq, rfl⟩
  exact ⟨k, q, fun i ↦ le_trans (hq i) hd, rfl⟩

theorem isSumSq_iff_exists_isSumSqDeg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsSumSq p ↔ ∃ d : ℕ, IsSumSqDeg d p := by
  constructor
  · intro hp
    obtain ⟨k, q, rfl⟩ := (isSumSq_iff_exists_fin_sum_sq p).1 hp
    refine ⟨Finset.univ.sup (fun i : Fin k ↦ (q i).totalDegree), k, q, ?_, rfl⟩
    intro i
    exact Finset.le_sup (f := fun j : Fin k ↦ (q j).totalDegree) (Finset.mem_univ i)
  · rintro ⟨_, h⟩
    exact h.isSumSq

/-- Exact link between `IsSumSqDeg d` and Cholesky–Gram QP encoding (Theorems 6–7,
`main.tex:902-916`). -/
theorem isSumSqDeg_iff_exists_cholesky_gram {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSumSqDeg d p ↔
      ∃ L : Matrix (Fin (Nat.choose (n + d) d)) (Fin (Nat.choose (n + d) d)) ℝ,
        L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ p = gramPoly (monomialBasis n d) (L * Lᵀ) := by
  constructor
  · intro h
    have hp_sos : IsSumSq p := h.isSumSq
    have hp_deg : p.totalDegree ≤ 2 * d := by
      rcases h with ⟨k, q, hq, rfl⟩
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      calc ((q i) ^ 2).totalDegree = (q i * q i).totalDegree := by rw [sq]
        _ ≤ (q i).totalDegree + (q i).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ d + d := add_le_add (hq i) (hq i)
        _ = 2 * d := by ring
    exact (isSOS_iff_exists_cholesky_gram p hp_deg).1 hp_sos
  · rintro ⟨L, _, _, rfl⟩
    refine ⟨Nat.choose (n + d) d, fun k ↦ ∑ i, C (L i k) * monomialBasis n d i, ?_, ?_⟩
    · intro k
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      calc (C (L i k) * monomialBasis n d i).totalDegree
          ≤ (C (L i k)).totalDegree + (monomialBasis n d i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (monomialBasis n d i).totalDegree := by simp
        _ ≤ d := totalDegree_monomialBasis_le n d i
    · simp only [gramPoly_eq, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
        Finset.sum_mul]
      symm
      calc ∑ k, (∑ i, C (L i k) * monomialBasis n d i) ^ 2
          = ∑ k, ∑ i, ∑ j, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) := by
            apply Finset.sum_congr rfl; intro k _
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i, ∑ k, ∑ j, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, C (L i k) * C (L j k) * monomialBasis n d i *
              monomialBasis n d j := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            ring

private theorem isSumSq_sq' {n : ℕ} (a : MvPolynomial (Fin n) ℝ) : IsSumSq (a ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self a

/-- **Linear box bounds imply Archimedeanity**: if every variable `xⱼ` is bounded by `M + xⱼ ≥ 0`
and `M - xⱼ ≥ 0` (`M > 0`), then `n M² - ∑ xⱼ² ∈ QuadraticModule g` via the explicit identity
`M² - xⱼ² = (1/(2M))(xⱼ - M)²(M + xⱼ) + (1/(2M))(xⱼ + M)²(M - xⱼ)`. -/
theorem isArchimedean_of_box_bounds {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ} {M : ℝ}
    (hM : 0 < M)
    (hbox : ∀ j : Fin n,
      (∃ i₁ : Fin k, g i₁ = X j + C M) ∧ (∃ i₂ : Fin k, g i₂ = C M - X j)) :
    IsArchimedean g := by
  rw [isArchimedean_iff]
  refine ⟨(n : ℝ) * M ^ 2, ?_⟩
  have h1 : ∀ j : Fin n, C (M ^ 2) - (X j) ^ 2 ∈ QuadraticModule g := by
    intro j
    obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hbox j
    have hcoeff : 0 ≤ (2 * M)⁻¹ := by positivity
    have hid : C (M ^ 2) - (X j) ^ 2 =
        (C (2 * M)⁻¹ * (X j - C M) ^ 2) * g i₁ +
        (C (2 * M)⁻¹ * (X j + C M) ^ 2) * g i₂ := by
      rw [hi₁, hi₂]
      have hscale : C (2 * M)⁻¹ * (C (2 : ℝ) * C M) = (1 : MvPolynomial (Fin n) ℝ) := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      have h2M : (C (M ^ 2) : MvPolynomial (Fin n) ℝ) = C M * C M := by rw [sq, map_mul]
      have h2 : (2 : MvPolynomial (Fin n) ℝ) = C 2 := (map_ofNat C 2).symm
      calc C (M ^ 2) - (X j) ^ 2
          = 1 * (C (M ^ 2) - (X j) ^ 2) := (one_mul _).symm
        _ = (C (2 * M)⁻¹ * (C (2 : ℝ) * C M)) * (C (M ^ 2) - (X j) ^ 2) := by rw [hscale]
        _ = (C (2 * M)⁻¹ * (X j - C M) ^ 2) * (X j + C M) +
            (C (2 * M)⁻¹ * (X j + C M) ^ 2) * (C M - X j) := by
            rw [h2M, ← h2]; ring
    rw [hid]
    exact add_mem_quadraticModule
      (isSumSq_mul_mem_quadraticModule
        ((isSumSq_C_of_nonneg hcoeff).mul (isSumSq_sq' _)) (gen_mem_quadraticModule g i₁))
      (isSumSq_mul_mem_quadraticModule
        ((isSumSq_C_of_nonneg hcoeff).mul (isSumSq_sq' _)) (gen_mem_quadraticModule g i₂))
  have hsum : C ((n : ℝ) * M ^ 2) - ∑ j : Fin n, (X j) ^ 2 =
      ∑ j : Fin n, (C (M ^ 2) - (X j) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, map_mul, map_natCast]
  rw [hsum]
  have hsum_mem : ∀ (s : Finset (Fin n)) (F : Fin n → MvPolynomial (Fin n) ℝ),
      (∀ j ∈ s, F j ∈ QuadraticModule g) → ∑ j ∈ s, F j ∈ QuadraticModule g := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp [zero_mem_quadraticModule]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_quadraticModule (hF a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
  exact hsum_mem Finset.univ _ fun j _ ↦ h1 j

private theorem polyMonoidDeg_mono {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ polyMonoidDeg g d₁) :
    p ∈ polyMonoidDeg g d₂ := by
  rw [mem_polyMonoidDeg_iff] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 hd⟩

private theorem mem_polyMonoid_iff_exists_deg {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ polyMonoid g ↔ ∃ d : ℕ, p ∈ polyMonoidDeg g d := by
  constructor
  · intro hp
    exact ⟨p.totalDegree, (mem_polyMonoidDeg_iff g p.totalDegree p).2 ⟨hp, le_refl _⟩⟩
  · rintro ⟨d, hp⟩
    exact ((mem_polyMonoidDeg_iff g d p).1 hp).1

end BridgeLemmas

/-! ### Part 2: Step 3 Certificates and Theorem 8 (Soundness) -/

section Step3AndTheorem8

/-- **Literal Step 3.(i)** (`main.tex:930-940`): Farkas certificate with the paper's literal
strictness condition `∑_{⋈ᵢ = (>)} yᵢ > 0` (omitting `y₀`). -/
def Step3FarkasLiteral {n : ℕ} (c : StandardConstraint n) : Prop :=
  let Φ := c.lhsSystem
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    c.rhs.poly = C y₀ + ∑ i, C (y i) * (Φ i).poly ∧
    (c.rhs.op = .gt → 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ (Φ i).op = .gt), y i)) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (0 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly ∧
    0 < ∑ i ∈ Finset.univ.filter (fun i ↦ (Φ i).op = .gt), y i)

/-- **Repaired Step 3.(i)**: includes `y₀` in the strictness condition `y₀ + ∑_{⋈ᵢ = (>)} yᵢ > 0`,
matching Corollary 1 (`farkas_strict_entails_iff`). -/
def Step3FarkasRepaired {n : ℕ} (c : StandardConstraint n) : Prop :=
  let Φ := c.lhsSystem
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    c.rhs.poly = C y₀ + ∑ i, C (y i) * (Φ i).poly ∧
    (c.rhs.op = .gt → 0 < y₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ (Φ i).op = .gt), y i)) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (0 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly ∧
    0 < y₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ (Φ i).op = .gt), y i)

/-- **Step 3.(ii)** (`main.tex:943-952`): Handelman monoid certificate up to degree `d`, or
Farkas unsatisfiability of the affine LHS. -/
def Step3Handelman {n : ℕ} (d : ℕ) (c : StandardConstraint n) : Prop :=
  let Φ := c.lhsSystem
  (∃ (y₀ : ℝ) (u : ℕ) (y : Fin u → ℝ) (h : Fin u → MvPolynomial (Fin n) ℝ),
    0 ≤ y₀ ∧ (c.rhs.op = .gt → 0 < y₀) ∧ (∀ i, 0 ≤ y i) ∧
    (∀ i, h i ∈ polyMonoidDeg (fun j ↦ (Φ j).poly) d) ∧
    c.rhs.poly = C y₀ + ∑ i, C (y i) * h i) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly) ∨
  (∃ (y₀ : ℝ) (y : Fin c.lhs.length → ℝ),
    0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
    (0 : MvPolynomial (Fin n) ℝ) = C y₀ + ∑ i, C (y i) * (Φ i).poly ∧
    0 < y₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ (Φ i).op = .gt), y i)

/-- **Literal Step 3.(iii)** (`main.tex:956-971`): degree-`d` Putinar / literal Theorem 5
certificates. -/
def Step3PutinarLiteral {n : ℕ} (d : ℕ) (c : StandardConstraint n) : Prop :=
  let Φ := c.lhsSystem
  (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin c.lhs.length → MvPolynomial (Fin n) ℝ),
    0 ≤ y₀ ∧ (c.rhs.op = .gt → 0 < y₀) ∧ IsSumSqDeg d h₀ ∧ (∀ i, IsSumSqDeg d (h i)) ∧
    c.rhs.poly = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
  (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin c.lhs.length → MvPolynomial (Fin n) ℝ),
    0 < y₀ ∧ IsSumSqDeg d h₀ ∧ (∀ i, IsSumSqDeg d (h i)) ∧
    (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
  (∃ (j : Fin c.lhs.length) (α : ℕ) (h₀ : MvPolynomial (Fin (n + c.lhs.length)) ℝ)
      (h : Fin c.lhs.length → MvPolynomial (Fin (n + c.lhs.length)) ℝ),
    (Φ j).op = .gt ∧ 4 * α ≤ d ∧ IsSumSqDeg d h₀ ∧ (∀ i, (h i).totalDegree ≤ d) ∧
    (X (Fin.natAdd n j)) ^ (4 * α) = ∑ i, h i * slackPoly Φ i - h₀)

/-- **Repaired Step 3.(iii)**: replaces literal Branch 3 with the repaired product-slack
Real Nullstellensatz certificate (`unsat_criterion_repaired`). -/
def Step3PutinarRepaired {n : ℕ} (d : ℕ) (c : StandardConstraint n) : Prop :=
  let Φ := c.lhsSystem
  (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin c.lhs.length → MvPolynomial (Fin n) ℝ),
    0 ≤ y₀ ∧ (c.rhs.op = .gt → 0 < y₀) ∧ IsSumSqDeg d h₀ ∧ (∀ i, IsSumSqDeg d (h i)) ∧
    c.rhs.poly = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
  (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin c.lhs.length → MvPolynomial (Fin n) ℝ),
    0 < y₀ ∧ IsSumSqDeg d h₀ ∧ (∀ i, IsSumSqDeg d (h i)) ∧
    (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
  (∃ (α : ℕ) (h₀ : MvPolynomial (Fin (n + c.lhs.length)) ℝ)
      (h : Fin c.lhs.length → MvPolynomial (Fin (n + c.lhs.length)) ℝ),
    2 * α ≤ d ∧ IsSumSqDeg d h₀ ∧ (∀ i, (h i).totalDegree ≤ d) ∧
    (strictSlackProd Φ) ^ (2 * α) = ∑ i, h i * slackPoly Φ i - h₀)

/-- Predicate: every LHS inequality of `c` is affine (`totalDegree ≤ 1`). -/
def StandardConstraint.LhsAffine {n : ℕ} (c : StandardConstraint n) : Prop :=
  ∀ e ∈ c.lhs, e.poly.totalDegree ≤ 1

/-- **Literal Step 3 dispatch** (`main.tex:928-971`). -/
noncomputable def Step3Literal {n : ℕ} (d : ℕ) (c : StandardConstraint n) : Prop :=
  by classical exact
    if c.LhsAffine then
      if c.rhs.poly.totalDegree ≤ 1 then Step3FarkasLiteral c
      else Step3Handelman d c
    else Step3PutinarLiteral d c

/-- **Repaired Step 3 dispatch**: identical three-way dispatch using repaired Step 3.(i) and
repaired Step 3.(iii). -/
noncomputable def Step3Repaired {n : ℕ} (d : ℕ) (c : StandardConstraint n) : Prop :=
  by classical exact
    if c.LhsAffine then
      if c.rhs.poly.totalDegree ≤ 1 then Step3FarkasRepaired c
      else Step3Handelman d c
    else Step3PutinarRepaired d c

theorem Step3Repaired.mono {n d₁ d₂ : ℕ} {c : StandardConstraint n} (hd : d₁ ≤ d₂)
    (h : Step3Repaired d₁ c) : Step3Repaired d₂ c := by
  classical
  unfold Step3Repaired at h ⊢
  split_ifs at h ⊢
  · exact h
  · rcases h with ⟨y₀, u, y, hm, hy₀, hst, hy, hdeg, heq⟩ | h2 | h3
    · exact Or.inl ⟨y₀, u, y, hm, hy₀, hst, hy, fun i ↦ polyMonoidDeg_mono hd (hdeg i), heq⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rcases h with ⟨y₀, h₀, hs, hy₀, hst, hh₀, hhs, heq⟩ |
        ⟨y₀, h₀, hs, hy₀, hh₀, hhs, heq⟩ | ⟨α, h₀, hs, hα, hh₀, hdeg, heq⟩
    · exact Or.inl ⟨y₀, h₀, hs, hy₀, hst, hh₀.mono hd, fun i ↦ (hhs i).mono hd, heq⟩
    · exact Or.inr (Or.inl ⟨y₀, h₀, hs, hy₀, hh₀.mono hd, fun i ↦ (hhs i).mono hd, heq⟩)
    · exact Or.inr (Or.inr ⟨α, h₀, hs, le_trans hα hd, hh₀.mono hd,
        fun i ↦ le_trans (hdeg i) hd, heq⟩)

private theorem step3FarkasRepaired_sound {n : ℕ} {c : StandardConstraint n}
    (h : Step3FarkasRepaired c) : c.Holds := by
  rw [StandardConstraint.holds_iff_entails, PolySystem.entails_iff]
  intro x hx
  rw [PolySystem.mem_sat_iff] at hx
  rcases h with ⟨y₀, y, hy₀, hy, heq, hstrict⟩ | ⟨y₀, y, hy₀, hy, heq⟩ |
      ⟨y₀, y, hy₀, hy, heq, hstrict⟩
  · have hev := congrArg (eval x) heq
    simp only [map_add, eval_C, map_sum, map_mul] at hev
    have hterms : ∀ i, 0 ≤ y i * eval x (c.lhsSystem i).poly :=
      fun i ↦ mul_nonneg (hy i) (CmpOp.holds_nonneg (hx i))
    rw [PolyIneq.satisfies_iff, hev]
    cases hop : c.rhs.op with
    | ge => exact add_nonneg hy₀ (Finset.sum_nonneg fun i _ ↦ hterms i)
    | gt =>
      have hpos := hstrict hop
      by_cases hy0p : 0 < y₀
      · exact add_pos_of_pos_of_nonneg hy0p (Finset.sum_nonneg fun i _ ↦ hterms i)
      · have hsum_gt : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt), y i := by
          linarith
        obtain ⟨i, hi_mem, hyi⟩ : ∃ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt),
            0 < y i := by
          by_contra hall
          push Not at hall
          have hle : ∑ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt), y i ≤ 0 :=
            Finset.sum_nonpos fun i hi ↦ hall i hi
          linarith
        have hi_gt : (c.lhsSystem i).op = .gt := (Finset.mem_filter.1 hi_mem).2
        have hxi : 0 < eval x (c.lhsSystem i).poly := by
          have := hx i; simp only [hi_gt, CmpOp.holds_gt] at this; exact this
        have hsum_pos : 0 < ∑ k, y k * eval x (c.lhsSystem k).poly :=
          Finset.sum_pos' (fun k _ ↦ hterms k) ⟨i, Finset.mem_univ i, mul_pos hyi hxi⟩
        exact add_pos_of_nonneg_of_pos hy₀ hsum_pos
  · exfalso
    have hev := congrArg (eval x) heq
    simp only [map_neg, map_one, map_add, eval_C, map_sum, map_mul] at hev
    have hsum_nn : 0 ≤ ∑ i, y i * eval x (c.lhsSystem i).poly :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (CmpOp.holds_nonneg (hx i))
    linarith
  · exfalso
    have hev := congrArg (eval x) heq
    simp only [map_zero, map_add, eval_C, map_sum, map_mul] at hev
    have hterms : ∀ i, 0 ≤ y i * eval x (c.lhsSystem i).poly :=
      fun i ↦ mul_nonneg (hy i) (CmpOp.holds_nonneg (hx i))
    by_cases hy0p : 0 < y₀
    · have hsum_nn : 0 ≤ ∑ i, y i * eval x (c.lhsSystem i).poly :=
        Finset.sum_nonneg fun i _ ↦ hterms i
      linarith
    · have hsum_gt : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt), y i := by
        linarith
      obtain ⟨i, hi_mem, hyi⟩ : ∃ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt),
          0 < y i := by
        by_contra hall
        push Not at hall
        have hle : ∑ i ∈ Finset.univ.filter (fun i ↦ (c.lhsSystem i).op = .gt), y i ≤ 0 :=
          Finset.sum_nonpos fun i hi ↦ hall i hi
        linarith
      have hi_gt : (c.lhsSystem i).op = .gt := (Finset.mem_filter.1 hi_mem).2
      have hxi : 0 < eval x (c.lhsSystem i).poly := by
        have := hx i; simp only [hi_gt, CmpOp.holds_gt] at this; exact this
      have hsum_pos : 0 < ∑ k, y k * eval x (c.lhsSystem k).poly :=
        Finset.sum_pos' (fun k _ ↦ hterms k) ⟨i, Finset.mem_univ i, mul_pos hyi hxi⟩
      linarith

private theorem step3FarkasLiteral_sound {n : ℕ} {c : StandardConstraint n}
    (h : Step3FarkasLiteral c) : c.Holds := by
  apply step3FarkasRepaired_sound
  rcases h with ⟨y₀, y, hy₀, hy, heq, hstrict⟩ | h2 | ⟨y₀, y, hy₀, hy, heq, hstrict⟩
  · exact Or.inl ⟨y₀, y, hy₀, hy, heq, fun hop ↦ by linarith [hstrict hop]⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨y₀, y, hy₀, hy, heq, by linarith⟩)

private theorem step3Handelman_sound {n d : ℕ} {c : StandardConstraint n}
    (h : Step3Handelman d c) : c.Holds := by
  rcases h with ⟨y₀, u, y, hmon, hy₀, hstrict, hy, hh, heq⟩ | h2 | h3
  · rw [StandardConstraint.holds_iff_entails, PolySystem.entails_iff]
    intro x hx
    rw [PolySystem.mem_sat_iff] at hx
    have hev := congrArg (eval x) heq
    simp only [map_add, eval_C, map_sum, map_mul] at hev
    have hsum_nn : 0 ≤ ∑ i : Fin u, y i * eval x (hmon i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) <|
        eval_nonneg_of_mem_polyMonoid ((mem_polyMonoidDeg_iff _ d _).1 (hh i)).1
          fun j ↦ CmpOp.holds_nonneg (hx j)
    rw [PolyIneq.satisfies_iff, hev]
    cases hop : c.rhs.op with
    | ge => simp only [CmpOp.holds_ge]; linarith
    | gt => simp only [CmpOp.holds_gt]; linarith [hstrict hop]
  · exact step3FarkasRepaired_sound (Or.inr (Or.inl h2))
  · exact step3FarkasRepaired_sound (Or.inr (Or.inr h3))

private theorem step3PutinarLiteral_sound {n d : ℕ} {c : StandardConstraint n}
    (h : Step3PutinarLiteral d c) : c.Holds := by
  rw [StandardConstraint.holds_iff_entails, PolySystem.entails_iff]
  rcases h with ⟨y₀, h₀, hs, hy₀, hstrict, hh₀, hhs, heq⟩ |
      ⟨y₀, h₀, hs, hy₀, hh₀, hhs, heq⟩ | ⟨j, α, h₀, hs, hjgt, _, hh₀, _, heq⟩
  · intro x hx
    rw [PolySystem.mem_sat_iff] at hx
    have hev := congrArg (eval x) heq
    simp only [map_add, eval_C, map_sum, map_mul] at hev
    have h1 := eval_nonneg_of_isSumSq hh₀.isSumSq x
    have h2 : 0 ≤ ∑ i, eval x (hs i) * eval x (c.lhsSystem i).poly :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (eval_nonneg_of_isSumSq (hhs i).isSumSq x) (CmpOp.holds_nonneg (hx i))
    rw [PolyIneq.satisfies_iff, hev]
    cases hop : c.rhs.op with
    | ge => simp only [CmpOp.holds_ge]; linarith
    | gt => simp only [CmpOp.holds_gt]; linarith [hstrict hop]
  · intro x hx
    have hempty := unsat_criterion_sound c.lhsSystem
      (Or.inl ⟨y₀, h₀, hs, hy₀, hh₀.isSumSq, fun i ↦ (hhs i).isSumSq, heq⟩)
    rw [hempty] at hx; exact False.elim hx
  · intro x hx
    have hempty := unsat_criterion_sound c.lhsSystem
      (Or.inr ⟨j, α, h₀, hs, hjgt, hh₀.isSumSq, heq⟩)
    rw [hempty] at hx; exact False.elim hx

private theorem step3PutinarRepaired_sound {n d : ℕ} {c : StandardConstraint n}
    (h : Step3PutinarRepaired d c) : c.Holds := by
  rcases h with h1 | h2 | ⟨α, h₀, hs, _, hh₀, _, heq⟩
  · exact step3PutinarLiteral_sound (Or.inl h1)
  · exact step3PutinarLiteral_sound (Or.inr (Or.inl h2))
  · rw [StandardConstraint.holds_iff_entails, PolySystem.entails_iff]
    intro x hx
    have hempty := (unsat_criterion_repaired c.lhsSystem).2
      (Or.inr ⟨α, h₀, hs, hh₀.isSumSq, heq⟩)
    rw [hempty] at hx; exact False.elim hx

/-- Unconditional soundness of literal Step 3 on a single standard constraint (`main.tex:989`). -/
theorem step3Literal_sound {n d : ℕ} {c : StandardConstraint n}
    (h : Step3Literal d c) : c.Holds := by
  classical
  unfold Step3Literal at h
  split_ifs at h
  · exact step3FarkasLiteral_sound h
  · exact step3Handelman_sound h
  · exact step3PutinarLiteral_sound h

/-- Unconditional soundness of repaired Step 3 on a single standard constraint. -/
theorem step3Repaired_sound {n d : ℕ} {c : StandardConstraint n}
    (h : Step3Repaired d c) : c.Holds := by
  classical
  unfold Step3Repaired at h
  split_ifs at h
  · exact step3FarkasRepaired_sound h
  · exact step3Handelman_sound h
  · exact step3PutinarRepaired_sound h

/-- **Theorem 8 (Soundness, literal Step 3, `main.tex:985-990`)**: if a template valuation `tval`
satisfies the literal Step 3 QP certificates (for any degree bound `d`) on every non-empty basic
path standard constraint of `Γ.instantiate tval`, then `Γ.instantiate tval` is inductively valid
and hence valid. No boundedness or strong positivity assumption is required. -/
theorem algorithm_soundness_literal {n m d : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ)
    (hstep3 : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π, Step3Literal d c) :
    (Γ.instantiate tval).IsInductivelyValid ∧ (Γ.instantiate tval).IsValid := by
  have hind : (Γ.instantiate tval).IsInductivelyValid :=
    (step2_equiv_inductivelyValid_nonempty (Γ.instantiate tval)).2
      fun src dst π hbp hne c hc ↦ step3Literal_sound (hstep3 src dst π hbp hne c hc)
  exact ⟨hind, hind.isValid⟩

/-- **Theorem 8 (Soundness, repaired Step 3, `main.tex:985-990`)**: every concrete PTS synthesized
by the repaired Step 3 algorithm is inductively valid and hence valid. -/
theorem algorithm_soundness_repaired {n m d : ℕ} {L : Type} (Γ : SPTS n m L) (tval : Fin m → ℝ)
    (hstep3 : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π, Step3Repaired d c) :
    (Γ.instantiate tval).IsInductivelyValid ∧ (Γ.instantiate tval).IsValid := by
  have hind : (Γ.instantiate tval).IsInductivelyValid :=
    (step2_equiv_inductivelyValid_nonempty (Γ.instantiate tval)).2
      fun src dst π hbp hne c hc ↦ step3Repaired_sound (hstep3 src dst π hbp hne c hc)
  exact ⟨hind, hind.isValid⟩

end Step3AndTheorem8

/-! ### Part 3: Theorem 9 — Disproofs and Sharp Repairs -/

section Theorem9

/-- **Disproof of literal Step 3.(i) (`main.tex:935`)**: on the affine constraint
`{x ≥ 0, x + 2 ≥ 0, 2 - x ≥ 0} ⇒ x + 1 > 0`, the LHS is satisfiable and bounded, the RHS is
strongly positive (`≥ 1`), yet `Step3FarkasLiteral` fails because there are no strict inequalities
on the LHS, so `∑_{⋈ᵢ = (>)} yᵢ = 0` cannot be strictly positive. -/
theorem step3_farkas_strict_counterexample :
    ∃ c : StandardConstraint 1,
      c.LhsAffine ∧ c.rhs.poly.totalDegree ≤ 1 ∧
      c.lhsSystem.sat.Nonempty ∧
      StrongPos c.lhsSystem.sat c.rhs.poly ∧
      c.Holds ∧
      ¬ Step3FarkasLiteral c := by
  let c : StandardConstraint 1 :=
    ⟨[⟨X 0, .ge⟩, ⟨X 0 + C 2, .ge⟩, ⟨C 2 - X 0, .ge⟩], ⟨X 0 + 1, .gt⟩⟩
  have hX0_deg : (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hX0_deg
    · exact le_trans (totalDegree_add _ _) (max_le hX0_deg (by simp))
    · have hneg : (C 2 - X 0 : MvPolynomial (Fin 1) ℝ) = C 2 + C (-1) * X 0 := by
        rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
      rw [hneg]
      refine le_trans (totalDegree_add _ _) (max_le (by simp) ?_)
      calc (C (-1) * X 0 : MvPolynomial (Fin 1) ℝ).totalDegree
          ≤ (C (-1) : MvPolynomial (Fin 1) ℝ).totalDegree +
              (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree := totalDegree_mul _ _
        _ = 0 + (X 0 : MvPolynomial (Fin 1) ℝ).totalDegree := by rw [totalDegree_C]
        _ ≤ 1 := by omega
  · exact le_trans (totalDegree_add _ _) (max_le hX0_deg (by simp))
  · refine ⟨fun _ ↦ 0, ?_⟩
    rw [PolySystem.mem_sat_iff]
    intro i; fin_cases i <;> simp [c]
  · rw [strongPos_iff]
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [PolySystem.mem_sat_iff] at hx
    have h0 : 0 ≤ eval x (X 0) := hx 0
    simp only [c, eval_X, map_add, map_one] at h0 ⊢
    linarith
  · rw [StandardConstraint.holds_iff]
    intro x hx
    have h0 := hx ⟨X 0, .ge⟩ (by simp [c])
    rw [PolyIneq.satisfies_iff] at h0 ⊢
    simp only [c, CmpOp.holds_ge, CmpOp.holds_gt, eval_X, map_add, map_one] at h0 ⊢
    linarith
  · rintro (⟨y₀, y, _, _, _, hstrict⟩ | ⟨y₀, y, hy₀, hy, heq⟩ | ⟨y₀, y, _, _, _, hstrict⟩)
    · have hfilt :
          Finset.univ.filter (fun i : Fin c.lhs.length ↦ (c.lhsSystem i).op = .gt) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ ↦ ?_
        fin_cases i <;> (change CmpOp.ge ≠ CmpOp.gt; decide)
      have hpos := hstrict rfl
      rw [hfilt, Finset.sum_empty] at hpos
      linarith
    · have hev := congrArg (eval (fun _ : Fin 1 ↦ (0 : ℝ))) heq
      simp only [map_neg, map_one, map_add, eval_C, map_sum, map_mul] at hev
      have hsum_nn : 0 ≤ ∑ i : Fin c.lhs.length,
          y i * eval (fun _ : Fin 1 ↦ (0 : ℝ)) (c.lhsSystem i).poly :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) <| by
          fin_cases i
          · change 0 ≤ eval (fun _ : Fin 1 ↦ (0 : ℝ)) (X 0); simp
          · change 0 ≤ eval (fun _ : Fin 1 ↦ (0 : ℝ)) (X 0 + C 2); simp
          · change 0 ≤ eval (fun _ : Fin 1 ↦ (0 : ℝ)) (C 2 - X 0); simp
      linarith
    · have hfilt :
          Finset.univ.filter (fun i : Fin c.lhs.length ↦ (c.lhsSystem i).op = .gt) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ ↦ ?_
        fin_cases i <;> (change CmpOp.ge ≠ CmpOp.gt; decide)
      rw [hfilt, Finset.sum_empty] at hstrict
      linarith

/-- **Disproof of literal Theorem 9 (`thm:complete`, `main.tex:992-999`)**: there exists a
solvable SPTS `Γ` with a valid cutset (`Fin 2`, single transition `0 → 1`), boundedness constant
`M = 2`, and strongly positive postcondition `x - 1/2 ≫ 0` (margin `1/2`), such that for EVERY
degree bound `d : ℕ` and EVERY template valuation `tval`, `Step3Literal d` fails on the bounded
standard constraint of the non-empty basic path `0 → 1` (and the same holds for `Step3Repaired d`
since `x = 0` lies in `closureSystem.sat \ closure sat`). -/
theorem semicompleteness_counterexample :
    ∃ (Γ : SPTS 1 0 (Fin 2)) (M : ℝ),
      0 < M ∧
      (∀ tval, (Γ.instantiate tval).IsCutset) ∧
      Γ.IsSolvable ∧
      (∀ tval src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
        ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
          StrongPos (c.withBound M).lhsSystem.sat c.rhs.poly) ∧
      ¬ ∃ (d : ℕ) (tval : Fin 0 → ℝ),
        ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
          ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
            Step3Literal d (c.withBound M) := by
  let lift0 : ∀ {k : ℕ}, MvPolynomial (Fin k) ℝ → SymPoly k 0 :=
    fun p ↦ MvPolynomial.map C p
  have hinst0 : ∀ {k : ℕ} (tval : Fin 0 → ℝ) (p : MvPolynomial (Fin k) ℝ),
      SymPoly.instantiate tval (lift0 p) = p := fun tval p ↦ by
    simp only [SymPoly.instantiate_eq_map, lift0, MvPolynomial.map_map]
    have hcomp : (MvPolynomial.eval tval).comp (C : ℝ →+* MvPolynomial (Fin 0) ℝ) =
        RingHom.id ℝ := by ext r; simp
    rw [hcomp, MvPolynomial.map_id]
  let τ₀ : SymTransition 1 0 (Fin 2) :=
    ⟨0, 1, [[⟨lift0 ((X 0) ^ 2 * (X 0 - 1)), .gt⟩,
             ⟨lift0 (X 1 - X 0), .ge⟩,
             ⟨lift0 (X 0 - X 1), .ge⟩]]⟩
  let τ₀c : PTSTransition 1 (Fin 2) :=
    ⟨0, 1, [[⟨(X 0) ^ 2 * (X 0 - 1), .gt⟩,
             ⟨X 1 - X 0, .ge⟩,
             ⟨X 0 - X 1, .ge⟩]]⟩
  have hinst_ineq : ∀ {k : ℕ} (tval : Fin 0 → ℝ) (p : MvPolynomial (Fin k) ℝ) (op : CmpOp),
      SymIneq.instantiate tval ⟨lift0 p, op⟩ = ⟨p, op⟩ := fun tval p op ↦ by
    ext <;> simp [hinst0]
  have hτ₀_inst : ∀ tval : Fin 0 → ℝ, τ₀.instantiate tval = τ₀c := fun tval ↦ by
    apply PTSTransition.ext <;> simp [τ₀, τ₀c, hinst_ineq]
  let Γ : SPTS 1 0 (Fin 2) :=
    { loc₀ := 0
      locf := 1
      theta₀ := [[⟨lift0 (5 - (X 0) ^ 2), .ge⟩]]
      thetaf := [[⟨lift0 (X 0 - C (1 / 2)), .gt⟩]]
      transitions := [τ₀]
      cutset := Finset.univ
      inv := fun l ↦ if l = 0 then [[⟨lift0 (5 - (X 0) ^ 2), .ge⟩]]
                     else [[⟨lift0 (X 0 - C (1 / 2)), .gt⟩]]
      loc₀_mem_cutset := Finset.mem_univ _
      locf_mem_cutset := Finset.mem_univ _
      inv_loc₀ := rfl
      inv_locf := rfl }
  have hpaths : ∀ (tval : Fin 0 → ℝ) (src dst : Fin 2) (π : List (PTSTransition 1 (Fin 2))),
      (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
        src = 0 ∧ dst = 1 ∧ π = [τ₀c] := by
    intro tval src dst π hbp hne
    rcases (PTS.isBasicPath_iff _ _ _ _).1 hbp with ⟨_, _, hch, hno⟩
    cases π with
    | nil => exact False.elim (hne rfl)
    | cons τ rest =>
      rcases hch with ⟨hmem, hsrc, hrest⟩
      simp only [SPTS.instantiate_transitions, Γ, List.map_cons, List.map_nil, List.mem_singleton,
        hτ₀_inst] at hmem
      have hτeq : τ = τ₀c := hmem
      subst hτeq
      cases rest with
      | nil => exact ⟨hsrc.symm, hrest.symm, rfl⟩
      | cons τ₂ rest₂ =>
        exfalso; exact hno 1 (by simp [τ₀c]) (Finset.mem_univ 1)
  have hbp0 : ∀ tval : Fin 0 → ℝ, (Γ.instantiate tval).IsBasicPath 0 1 [τ₀c] := fun tval ↦ by
    rw [PTS.isBasicPath_iff]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, by simp⟩
    refine ⟨?_, rfl, rfl⟩
    simp [Γ, hτ₀_inst]
  -- Explicit description of the unique standard constraint on `[τ₀c]`.
  have hconstr : ∀ tval : Fin 0 → ℝ,
      basicPathConstraints (Γ.instantiate tval) 0 1 [τ₀c] =
        [⟨[PolyIneq.rename (stateVar (n := 1) (m := 1) 0) ⟨5 - (X 0) ^ 2, .ge⟩,
           PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨(X 0) ^ 2 * (X 0 - 1), .gt⟩,
           PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨X 1 - X 0, .ge⟩,
           PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨X 0 - X 1, .ge⟩],
          PolyIneq.rename (stateVar (n := 1) (m := 1) (Fin.last 1)) ⟨X 0 - C (1 / 2), .gt⟩⟩] := by
    intro tval
    rw [basicPathConstraints_singleton, dnfImpliesToStd_eq_flatMap, PolyDNF.and_eq,
      PolyDNF.rename_eq, PolyDNF.rename_eq, PolyDNF.rename_eq]
    simp [Γ, τ₀c, PolyCube.rename_eq, hinst_ineq]
  refine ⟨Γ, 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro tval
    rw [PTS.isCutset_iff]
    intro l π _ _; exact Or.inl (Finset.mem_univ l)
  · rw [SPTS.isSolvable_iff]
    refine ⟨Fin.elim0, ?_⟩
    rw [step2_equiv_inductivelyValid_nonempty]
    intro src dst π hbp hne
    rcases hpaths Fin.elim0 src dst π hbp hne with ⟨rfl, rfl, rfl⟩
    rw [basicPathConstraints_holds_iff]
    intro v v' _ hrel
    rcases hrel with ⟨w, hw, hnil⟩
    rw [PTS.pathRel_nil] at hnil; subst hnil
    simp only [τ₀c, PolyDNF.eval_cons, PolyDNF.eval_nil, or_false, PolyCube.eval_iff,
      List.mem_cons, List.not_mem_nil] at hw
    have hgt := hw _ (Or.inl rfl)
    have hge1 := hw _ (Or.inr (Or.inl rfl))
    have hge2 := hw _ (Or.inr (Or.inr rfl))
    simp only [PolyIneq.satisfies_iff, CmpOp.holds_gt, CmpOp.holds_ge, map_mul, map_pow, map_sub,
      eval_X, map_one] at hgt hge1 hge2
    have hv0 : Fin.append v w (0 : Fin (1 + 1)) = v 0 := rfl
    have hw0 : Fin.append v w (1 : Fin (1 + 1)) = w 0 := rfl
    rw [hv0] at hgt hge1 hge2; rw [hw0] at hge1 hge2
    have hv_gt1 : 1 < v 0 := by
      by_contra hle; push Not at hle
      have : (v 0) ^ 2 * (v 0 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    simp only [SPTS.instantiate_inv, Γ, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      SymDNF.instantiate_cons, SymDNF.instantiate_nil, List.map_cons, List.map_nil,
      PolyDNF.eval_cons, PolyDNF.eval_nil, or_false, PolyCube.eval_cons, PolyCube.eval_nil,
      and_true, PolyIneq.satisfies_iff, SymIneq.instantiate_poly, SymIneq.instantiate_op, hinst0,
      CmpOp.holds_gt, map_sub, eval_X, eval_C]
    linarith
  · intro tval src dst π hbp hne c hc
    rcases hpaths tval src dst π hbp hne with ⟨rfl, rfl, rfl⟩
    rw [hconstr tval, List.mem_singleton] at hc
    subst hc
    rw [strongPos_iff]
    refine ⟨1 / 2, by norm_num, fun X hX ↦ ?_⟩
    rw [PolySystem.mem_sat_iff] at hX
    have h1 := hX ⟨1, by simp [StandardConstraint.withBound_lhs]⟩
    have h2 := hX ⟨2, by simp [StandardConstraint.withBound_lhs]⟩
    have h3 := hX ⟨3, by simp [StandardConstraint.withBound_lhs]⟩
    rw [StandardConstraint.lhsSystem_apply] at h1 h2 h3
    simp only [StandardConstraint.withBound_lhs, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero, PolyIneq.rename_poly, PolyIneq.rename_op, CmpOp.holds_gt,
      CmpOp.holds_ge, eval_rename, map_mul, map_pow, map_sub, eval_X, map_one,
      Function.comp_apply] at h1 h2 h3
    have hs0 : stepVar (n := 1) (m := 1) 0 0 = 0 := rfl
    have hs1 : stepVar (n := 1) (m := 1) 0 1 = 1 := rfl
    have hl0 : stateVar (n := 1) (m := 1) (Fin.last 1) 0 = 1 := rfl
    rw [hs0] at h1 h2 h3; rw [hs1] at h2 h3
    have hX0_gt1 : 1 < X 0 := by
      by_contra hle; push Not at hle
      have : (X 0) ^ 2 * (X 0 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    simp only [PolyIneq.rename_poly, eval_rename, map_sub, eval_X, eval_C, Function.comp_apply, hl0]
    linarith
  · rintro ⟨d, tval, hstep⟩
    have hmem : ∀ c ∈ basicPathConstraints (Γ.instantiate tval) 0 1 [τ₀c],
        Step3Literal d (c.withBound 2) := hstep 0 1 [τ₀c] (hbp0 tval) (by simp)
    rw [hconstr tval] at hmem
    let c₀ : StandardConstraint ((1 + 1) * 1) :=
      ⟨[PolyIneq.rename (stateVar (n := 1) (m := 1) 0) ⟨5 - (X 0) ^ 2, .ge⟩,
        PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨(X 0) ^ 2 * (X 0 - 1), .gt⟩,
        PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨X 1 - X 0, .ge⟩,
        PolyIneq.rename (stepVar (n := 1) (m := 1) 0) ⟨X 0 - X 1, .ge⟩],
       PolyIneq.rename (stateVar (n := 1) (m := 1) (Fin.last 1)) ⟨X 0 - C (1 / 2), .gt⟩⟩
    have hc₀ : Step3Literal d (c₀.withBound 2) := hmem c₀ (List.mem_singleton.2 rfl)
    -- Show `¬ (c₀.withBound 2).LhsAffine` since `5 - (X 0)²` has totalDegree `2 > 1`.
    have hnot_aff : ¬ (c₀.withBound 2).LhsAffine := by
      intro haff
      have hdeg := haff (PolyIneq.rename (stateVar (n := 1) (m := 1) 0) ⟨5 - (X 0) ^ 2, .ge⟩)
        (by simp [c₀])
      have hmem_supp : Finsupp.single (0 : Fin ((1 + 1) * 1)) 2 ∈
          (PolyIneq.rename (stateVar (n := 1) (m := 1) 0) ⟨5 - (X 0) ^ 2, .ge⟩).poly.support := by
        rw [MvPolynomial.mem_support_iff]
        have heq : (PolyIneq.rename (stateVar (n := 1) (m := 1) 0) ⟨5 - (X 0) ^ 2, .ge⟩).poly =
            C 5 - (X (0 : Fin ((1 + 1) * 1))) ^ 2 := by
          simp [map_sub, map_ofNat, map_pow, rename_X]
          rfl
        rw [heq, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MvPolynomial.coeff_C, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne0 : (0 : Fin ((1 + 1) * 1) →₀ ℕ) ≠ Finsupp.single 0 2 := by
          intro h; have := congrArg (fun f : Fin ((1 + 1) * 1) →₀ ℕ ↦ f 0) h; simp at this
        simp [hne0]
      have hle2 := MvPolynomial.le_totalDegree hmem_supp
      simp only [Finsupp.sum_single_index] at hle2
      omega
    have hput : Step3PutinarLiteral d (c₀.withBound 2) := by
      classical
      unfold Step3Literal at hc₀
      simp only [hnot_aff, ↓reduceIte] at hc₀
      exact hc₀
    -- Show `(c₀.withBound 2).lhsSystem.sat` is nonempty at `X = ![3/2, 3/2]`.
    have hsat_ne : (c₀.withBound 2).lhsSystem.sat.Nonempty := by
      refine ⟨fun _ ↦ 3 / 2, ?_⟩
      rw [PolySystem.mem_sat_iff]
      intro i
      have hi_mem : (c₀.withBound 2).lhs[i.1] ∈ (c₀.withBound 2).lhs := List.getElem_mem i.2
      simp only [StandardConstraint.lhsSystem_apply, StandardConstraint.withBound_lhs, c₀,
        boundIneqs_eq_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_finRange, true_and] at hi_mem ⊢
      rcases hi_mem with (h | h | h | h) | ⟨j, h | h⟩
      · rw [h]; simp [map_ofNat]; norm_num
      · rw [h]; simp; norm_num
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp; norm_num
      · rw [h]; simp; norm_num
    rcases hput with ⟨y₀, h₀, hs, hy₀, hstrict, hh₀, hhs, heq⟩ |
        ⟨y₀, h₀, hs, hy₀, hh₀, hhs, heq⟩ | ⟨j, α, h₀, hs, hjgt, _, hh₀, _, heq⟩
    · -- Branch 1 fails when evaluated at `X = 0`, where every LHS polynomial is `≥ 0`.
      have h0_nn : ∀ i : Fin (c₀.withBound 2).lhs.length,
          0 ≤ eval (fun _ : Fin ((1 + 1) * 1) ↦ (0 : ℝ)) ((c₀.withBound 2).lhsSystem i).poly := by
        intro i
        have hi_mem : (c₀.withBound 2).lhs[i.1] ∈ (c₀.withBound 2).lhs := List.getElem_mem i.2
        simp only [StandardConstraint.lhsSystem_apply, StandardConstraint.withBound_lhs, c₀,
          boundIneqs_eq_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_finRange, true_and] at hi_mem ⊢
        rcases hi_mem with (h | h | h | h) | ⟨j, h | h⟩
        · rw [h]; simp [map_ofNat]
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
      have hev := congrArg (eval (fun _ : Fin ((1 + 1) * 1) ↦ (0 : ℝ))) heq
      have hrhs0 :
          eval (fun _ : Fin ((1 + 1) * 1) ↦ (0 : ℝ)) (c₀.withBound 2).rhs.poly = -(1 / 2) := by
        simp [c₀]
      rw [hrhs0] at hev
      simp only [map_add, eval_C, map_sum, map_mul] at hev
      have hy0_pos : 0 < y₀ := hstrict rfl
      have hh₀_nn := eval_nonneg_of_isSumSq hh₀.isSumSq (fun _ ↦ 0)
      have hsum_nn : 0 ≤ ∑ i, eval (fun _ ↦ 0) (hs i) *
          eval (fun _ ↦ 0) ((c₀.withBound 2).lhsSystem i).poly :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (eval_nonneg_of_isSumSq (hhs i).isSumSq (fun _ ↦ 0)) (h0_nn i)
      linarith
    · -- Branch 2 contradicts `hsat_ne`.
      have hempty := unsat_criterion_sound (c₀.withBound 2).lhsSystem
        (Or.inl ⟨y₀, h₀, hs, hy₀, hh₀.isSumSq, fun i ↦ (hhs i).isSumSq, heq⟩)
      rcases hsat_ne with ⟨x, hx⟩; rw [hempty] at hx; exact hx
    · -- Branch 3 contradicts `hsat_ne`.
      have hempty := unsat_criterion_sound (c₀.withBound 2).lhsSystem
        (Or.inr ⟨j, α, h₀, hs, hjgt, hh₀.isSumSq, heq⟩)
      rcases hsat_ne with ⟨x, hx⟩; rw [hempty] at hx; exact hx

/-- Single-constraint completeness of `Step3Repaired` on a bounded standard constraint
`c.withBound M` (`M > 0`). -/
theorem step3Repaired_complete_of_withBound {k : ℕ} (c : StandardConstraint k) {M : ℝ}
    (hM : 0 < M) (hholds : (c.withBound M).Holds)
    (hstrong : (c.withBound M).lhsSystem.sat.Nonempty →
      ¬ ((c.withBound M).LhsAffine ∧ c.rhs.poly.totalDegree ≤ 1) →
      StrongPos (c.withBound M).lhsSystem.sat c.rhs.poly)
    (hclos : (c.withBound M).lhsSystem.sat.Nonempty → ¬ (c.withBound M).LhsAffine →
      closure (c.withBound M).lhsSystem.sat = (c.withBound M).lhsSystem.closureSystem.sat) :
    ∃ d : ℕ, Step3Repaired d (c.withBound M) := by
  classical
  set cM := c.withBound M
  -- Helper: box bounds show `cM.lhsSystem.sat` is bounded and `QuadraticModule` is Archimedean.
  have hbox_mem : ∀ j : Fin k,
      (∃ i₁ : Fin cM.lhs.length, (cM.lhsSystem i₁).poly = X j + C M) ∧
      (∃ i₂ : Fin cM.lhs.length, (cM.lhsSystem i₂).poly = C M - X j) := by
    intro j
    have hm1 : (⟨X j + C M, .ge⟩ : PolyIneq k) ∈ cM.lhs := by
      apply List.mem_append_right
      simp only [boundIneqs_eq_flatMap, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons]
      exact ⟨j, Or.inl rfl⟩
    have hm2 : (⟨C M - X j, .ge⟩ : PolyIneq k) ∈ cM.lhs := by
      apply List.mem_append_right
      simp only [boundIneqs_eq_flatMap, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons]
      exact ⟨j, Or.inr (Or.inl rfl)⟩
    obtain ⟨i₁, hi₁, heq₁⟩ := List.mem_iff_getElem.1 hm1
    obtain ⟨i₂, hi₂, heq₂⟩ := List.mem_iff_getElem.1 hm2
    exact ⟨⟨⟨i₁, hi₁⟩, by simp [heq₁]⟩, ⟨⟨i₂, hi₂⟩, by simp [heq₂]⟩⟩
  have hbdd_sat : Bornology.IsBounded cM.lhsSystem.sat := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hM)]
    intro j
    rw [PolySystem.mem_sat_iff] at hx
    obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hbox_mem j
    have h1 := CmpOp.holds_nonneg (hx i₁)
    have h2 := CmpOp.holds_nonneg (hx i₂)
    rw [hi₁, map_add, eval_X, eval_C] at h1
    rw [hi₂, map_sub, eval_C, eval_X] at h2
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Helper: converting affine Farkas certificates into polynomial equalities.
  have hpoly_of_affine : ∀ (ΦA : Fin cM.lhs.length → AffineIneq k)
      (hΦA : ∀ i, (ΦA i).form.toMvPolynomial = (cM.lhsSystem i).poly)
      (a₀ : ℝ) (a : Fin k → ℝ) (y₀ : ℝ) (y : Fin cM.lhs.length → ℝ),
      a₀ = y₀ + ∑ i, y i * (ΦA i).form.const →
      (∀ j, a j = ∑ i, y i * (ΦA i).form.coeff j) →
      (AffineForm.mk a₀ a).toMvPolynomial =
        C y₀ + ∑ i, C (y i) * (cM.lhsSystem i).poly := by
    intro ΦA hΦA a₀ a y₀ y hc₀ hcj
    simp only [← hΦA, AffineForm.toMvPolynomial_eq, hc₀, hcj, map_add, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib, add_assoc]
    congr 1; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold Step3Repaired
  split_ifs with haff hrhs_aff
  · -- Case (i): affine LHS & affine RHS → Farkas (Corollary 1, `d = 0`).
    refine ⟨0, ?_⟩
    let ΦA : Fin cM.lhs.length → AffineIneq k :=
      fun i ↦ ⟨affineFormOfPoly (cM.lhsSystem i).poly, (cM.lhsSystem i).op⟩
    have hΦA_eq : ∀ i, (ΦA i).form.toMvPolynomial = (cM.lhsSystem i).poly := fun i ↦
      affineFormOfPoly_toMvPolynomial (haff _ (List.getElem_mem i.2))
    have hsys_eq : toPolySystem ΦA = cM.lhsSystem := by
      funext i
      rw [toPolySystem_apply]
      apply PolyIneq.ext
      · rw [AffineIneq.toPolyIneq_poly]; exact hΦA_eq i
      · rw [AffineIneq.toPolyIneq_op]
    by_cases hsat : cM.lhsSystem.sat.Nonempty
    · let ψA : AffineIneq k := ⟨affineFormOfPoly cM.rhs.poly, cM.rhs.op⟩
      have hψA_eq : ψA.toPolyIneq = cM.rhs := by
        apply PolyIneq.ext
        · rw [AffineIneq.toPolyIneq_poly]; exact affineFormOfPoly_toMvPolynomial hrhs_aff
        · rw [AffineIneq.toPolyIneq_op]
      have hent : (toPolySystem ΦA).Entails ψA.toPolyIneq := by
        rw [hsys_eq, hψA_eq]; exact (StandardConstraint.holds_iff_entails cM).1 hholds
      obtain ⟨y₀, y, hy₀, hy, hc₀, hcj, hst⟩ :=
        (farkas_strict_entails_iff ΦA (hsys_eq.symm ▸ hsat) ψA).1 hent
      refine Or.inl ⟨y₀, y, hy₀, hy, ?_, ?_⟩
      · have := hpoly_of_affine ΦA hΦA_eq ψA.form.const ψA.form.coeff y₀ y hc₀ hcj
        rw [← affineFormOfPoly_toMvPolynomial hrhs_aff]
        exact this
      · intro hop
        rcases hst hop with hy₀p | ⟨i, hiop, hyip⟩
        · have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
            Finset.sum_nonneg fun j _ ↦ hy j
          linarith
        · have hi_mem : i ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ i, hiop⟩
          have hsum_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
            Finset.sum_pos' (fun j _ ↦ hy j) ⟨i, hi_mem, hyip⟩
          linarith
    · rcases (farkas_strict_unsat_iff ΦA).1 (hsys_eq.symm ▸ hsat) with
          ⟨y₀, y, hy₀, hy, hc₀, hcj⟩ | ⟨y₀, y, hy₀, hy, hst, hc₀, hcj⟩
      · refine Or.inr (Or.inl ⟨y₀, y, hy₀, hy, ?_⟩)
        have h := hpoly_of_affine ΦA hΦA_eq (-1) (fun _ ↦ 0) y₀ y hc₀ hcj
        simpa [AffineForm.toMvPolynomial_eq] using h
      · refine Or.inr (Or.inr ⟨y₀, y, hy₀, hy, ?_, ?_⟩)
        · have h := hpoly_of_affine ΦA hΦA_eq 0 (fun _ ↦ 0) y₀ y hc₀ hcj
          simpa [AffineForm.toMvPolynomial_eq] using h
        · rcases hst with hy₀p | ⟨i, hiop, hyip⟩
          · have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
              Finset.sum_nonneg fun j _ ↦ hy j
            linarith
          · have hi_mem : i ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ i, hiop⟩
            have hsum_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
              Finset.sum_pos' (fun j _ ↦ hy j) ⟨i, hi_mem, hyip⟩
            linarith
  · -- Case (ii): affine LHS & non-affine RHS → Handelman (Corollary 2) or Farkas unsat.
    let ΦA : Fin cM.lhs.length → AffineIneq k :=
      fun i ↦ ⟨affineFormOfPoly (cM.lhsSystem i).poly, (cM.lhsSystem i).op⟩
    have hΦA_eq : ∀ i, (ΦA i).form.toMvPolynomial = (cM.lhsSystem i).poly := fun i ↦
      affineFormOfPoly_toMvPolynomial (haff _ (List.getElem_mem i.2))
    have hsys_eq : toPolySystem ΦA = cM.lhsSystem := by
      funext i
      rw [toPolySystem_apply]
      apply PolyIneq.ext
      · rw [AffineIneq.toPolyIneq_poly]; exact hΦA_eq i
      · rw [AffineIneq.toPolyIneq_op]
    by_cases hsat : cM.lhsSystem.sat.Nonempty
    · have hsp : StrongPos (toPolySystem ΦA).sat cM.rhs.poly := by
        rw [hsys_eq]; exact hstrong hsat (fun h ↦ hrhs_aff h.2)
      obtain ⟨y₀, u, y, hm, hy₀, hy, hmon, heq⟩ :=
        (handelman_strict_iff ΦA (hsys_eq.symm ▸ hsat) (hsys_eq.symm ▸ hbdd_sat) cM.rhs.poly).1 hsp
      have hmon' : ∀ i, hm i ∈ polyMonoid (fun j ↦ (cM.lhsSystem j).poly) := fun i ↦ by
        simpa [hΦA_eq] using hmon i
      choose deg hdeg using fun i ↦ (mem_polyMonoid_iff_exists_deg).1 (hmon' i)
      let d := Finset.univ.sup deg
      refine ⟨d, Or.inl ⟨y₀, u, y, hm, le_of_lt hy₀, fun _ ↦ hy₀, hy, fun i ↦ ?_, heq⟩⟩
      exact polyMonoidDeg_mono (Finset.le_sup (f := deg) (Finset.mem_univ i)) (hdeg i)
    · rcases (farkas_strict_unsat_iff ΦA).1 (hsys_eq.symm ▸ hsat) with
          ⟨y₀, y, hy₀, hy, hc₀, hcj⟩ | ⟨y₀, y, hy₀, hy, hst, hc₀, hcj⟩
      · refine ⟨0, Or.inr (Or.inl ⟨y₀, y, hy₀, hy, ?_⟩)⟩
        have h := hpoly_of_affine ΦA hΦA_eq (-1) (fun _ ↦ 0) y₀ y hc₀ hcj
        simpa [AffineForm.toMvPolynomial_eq] using h
      · refine ⟨0, Or.inr (Or.inr ⟨y₀, y, hy₀, hy, ?_, ?_⟩)⟩
        · have h := hpoly_of_affine ΦA hΦA_eq 0 (fun _ ↦ 0) y₀ y hc₀ hcj
          simpa [AffineForm.toMvPolynomial_eq] using h
        · rcases hst with hy₀p | ⟨i, hiop, hyip⟩
          · have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
              Finset.sum_nonneg fun j _ ↦ hy j
            linarith
          · have hi_mem : i ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ i, hiop⟩
            have hsum_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ (cM.lhsSystem j).op = .gt), y j :=
              Finset.sum_pos' (fun j _ ↦ hy j) ⟨i, hi_mem, hyip⟩
            linarith
  · -- Case (iii): non-affine LHS → Archimedean Putinar or Repaired Theorem 5.
    by_cases hsat : cM.lhsSystem.sat.Nonempty
    · have hsp : StrongPos cM.lhsSystem.sat cM.rhs.poly := hstrong hsat (fun h ↦ haff h.1)
      have hcl : closure cM.lhsSystem.sat = cM.lhsSystem.closureSystem.sat := hclos hsat haff
      rcases (strongPos_iff cM.lhsSystem.sat cM.rhs.poly).1 hsp with ⟨δ, hδ, hge⟩
      have hpos_clos : ∀ x : Fin k → ℝ, (∀ i, 0 ≤ eval x (cM.lhsSystem i).poly) →
          0 < eval x (cM.rhs.poly - C (δ / 2)) := by
        intro x hx
        have hx_clos : x ∈ closure cM.lhsSystem.sat := by
          rw [hcl, PolySystem.mem_closureSystem_sat_iff]; exact hx
        have hclosed_ge : IsClosed { y : Fin k → ℝ | δ ≤ eval y cM.rhs.poly } :=
          isClosed_le continuous_const (MvPolynomial.continuous_eval _)
        have hx_ge : δ ≤ eval x cM.rhs.poly :=
          closure_minimal (fun y hy ↦ hge y hy) hclosed_ge hx_clos
        simp only [map_sub, eval_C]; linarith
      have harch : IsArchimedean (fun i ↦ (cM.lhsSystem i).poly) :=
        isArchimedean_of_box_bounds hM hbox_mem
      have hmemQ := putinar_of_isArchimedean (fun i ↦ (cM.lhsSystem i).poly)
        (cM.rhs.poly - C (δ / 2)) harch hpos_clos
      obtain ⟨h₀, hs, hh₀, hhs, heq⟩ := (mem_quadraticModule_iff _ _).1 hmemQ
      obtain ⟨d₀, hd₀⟩ := isSumSq_iff_exists_isSumSqDeg.1 hh₀
      choose di hdi using fun i ↦ isSumSq_iff_exists_isSumSqDeg.1 (hhs i)
      let d := max d₀ (Finset.univ.sup di)
      refine ⟨d, Or.inl ⟨δ / 2, h₀, hs, by linarith, fun _ ↦ by linarith,
        hd₀.mono (le_max_left _ _),
        fun i ↦ (hdi i).mono (le_trans (Finset.le_sup (f := di) (Finset.mem_univ i))
          (le_max_right _ _)), ?_⟩⟩
      linear_combination heq
    · have hempty : cM.lhsSystem.sat = ∅ := Set.not_nonempty_iff_eq_empty.1 hsat
      obtain ⟨α, h₀, hs, hh₀, heq⟩ := (unsat_product_nullstellensatz_iff cM.lhsSystem).1 hempty
      obtain ⟨d₀, hd₀⟩ := isSumSq_iff_exists_isSumSqDeg.1 hh₀
      let d := max (2 * α) (max d₀ (Finset.univ.sup fun i ↦ (hs i).totalDegree))
      refine ⟨d, Or.inr (Or.inr ⟨α, h₀, hs, le_max_left _ _,
        hd₀.mono (le_trans (le_max_left _ _) (le_max_right _ _)),
        fun i ↦ le_trans (Finset.le_sup (f := fun j ↦ (hs j).totalDegree) (Finset.mem_univ i))
          (le_trans (le_max_right _ _) (le_max_right _ _)), heq⟩)⟩

/-- **Sharp Repair of Theorem 9 (Semi-Completeness, `main.tex:992-999`)**:
given a solvable SPTS `Γ` with solution `tval` whose concrete PTS `P = Γ.instantiate tval` has a
valid cutset on a finite location set `L`, a box bound `M > 0`, strong positivity on all
satisfiable non-affine bounded Step 2 constraints, and regular closure
`closure Φ_M.sat = Φ_M.closureSystem.sat` on all satisfiable higher-degree bounded Step 2
constraints, there exists a **single uniform degree bound `d : ℕ`** for which `tval` satisfies
`Step3Repaired d` on every bounded Step 2 constraint of every non-empty basic path. -/
theorem semicompleteness_repaired {n m : ℕ} {L : Type} [Finite L]
    (Γ : SPTS n m L) (tval : Fin m → ℝ) {M : ℝ} (hM : 0 < M)
    (hcut : (Γ.instantiate tval).IsCutset)
    (hsol : (Γ.instantiate tval).IsInductivelyValid)
    (hstrong : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        (c.withBound M).lhsSystem.sat.Nonempty →
        ¬ ((c.withBound M).LhsAffine ∧ c.rhs.poly.totalDegree ≤ 1) →
        StrongPos (c.withBound M).lhsSystem.sat c.rhs.poly)
    (hclos : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        (c.withBound M).lhsSystem.sat.Nonempty → ¬ (c.withBound M).LhsAffine →
        closure (c.withBound M).lhsSystem.sat = (c.withBound M).lhsSystem.closureSystem.sat) :
    ∃ d : ℕ, ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        Step3Repaired d (c.withBound M) := by
  classical
  set P := Γ.instantiate tval
  obtain ⟨B, hB⟩ := hcut.exists_list_basicPaths
  -- First obtain an individual degree bound for every constraint along every non-empty basic path.
  have hsingle : ∀ (bp : L × L × List (PTSTransition n L)),
      bp ∈ B → bp.2.2 ≠ [] →
      ∀ c ∈ basicPathConstraints P bp.1 bp.2.1 bp.2.2,
        ∃ d : ℕ, Step3Repaired d (c.withBound M) := by
    intro ⟨src, dst, π⟩ hmem hne c hc
    have hbp : P.IsBasicPath src dst π := (hB src dst π).2 hmem
    have hholds : c.Holds := (step2_equiv_inductivelyValid P).1 hsol src dst π hbp c hc
    have hholdsM : (c.withBound M).Holds := by
      rw [StandardConstraint.holds_withBound_iff]
      intro x _ hlhs
      exact (StandardConstraint.holds_iff c).1 hholds x hlhs
    exact step3Repaired_complete_of_withBound c hM hholdsM
      (hstrong src dst π hbp hne c hc) (hclos src dst π hbp hne c hc)
  -- Take a finite max over all constraints on a single list, then over all `bp ∈ B`.
  have hlist_max : ∀ {k : ℕ} (cs : List (StandardConstraint k)),
      (∀ c ∈ cs, ∃ d : ℕ, Step3Repaired d (c.withBound M)) →
      ∃ d : ℕ, ∀ c ∈ cs, Step3Repaired d (c.withBound M) := by
    intro k cs
    induction cs with
    | nil => intro _; exact ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons c rest ih =>
      intro hall
      obtain ⟨d₁, hd₁⟩ := hall c (List.mem_cons_self ..)
      obtain ⟨d₂, hd₂⟩ := ih fun c' hc' ↦ hall c' (List.mem_cons_of_mem _ hc')
      refine ⟨max d₁ d₂, fun c' hc' ↦ ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc''
      · exact hd₁.mono (le_max_left d₁ d₂)
      · exact (hd₂ c' hc'').mono (le_max_right d₁ d₂)
  have hpath_max : ∀ (bs : List (L × L × List (PTSTransition n L))),
      (∀ bp ∈ bs, bp.2.2 ≠ [] →
        ∃ d : ℕ, ∀ c ∈ basicPathConstraints P bp.1 bp.2.1 bp.2.2,
          Step3Repaired d (c.withBound M)) →
      ∃ d : ℕ, ∀ bp ∈ bs, bp.2.2 ≠ [] →
        ∀ c ∈ basicPathConstraints P bp.1 bp.2.1 bp.2.2,
          Step3Repaired d (c.withBound M) := by
    intro bs
    induction bs with
    | nil => intro _; exact ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons bp rest ih =>
      intro hall
      obtain ⟨d₂, hd₂⟩ := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
      by_cases hne : bp.2.2 ≠ []
      · obtain ⟨d₁, hd₁⟩ := hall bp (List.mem_cons_self ..) hne
        refine ⟨max d₁ d₂, fun x hx hxne c hc ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact (hd₁ c hc).mono (le_max_left d₁ d₂)
        · exact (hd₂ x hx' hxne c hc).mono (le_max_right d₁ d₂)
      · refine ⟨d₂, fun x hx hxne c hc ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact False.elim (hne hxne)
        · exact hd₂ x hx' hxne c hc
  obtain ⟨d, hd⟩ := hpath_max B fun bp hbp hne ↦
    hlist_max (basicPathConstraints P bp.1 bp.2.1 bp.2.2) (hsingle bp hbp hne)
  exact ⟨d, fun src dst π hbp hne c hc ↦ hd (src, dst, π) ((hB src dst π).1 hbp) hne c hc⟩

/-- **Unconditional Semi-Completeness for Non-Strict LHS Constraints**: whenever every bounded
basic-path constraint has only non-strict (`≥ 0`) LHS inequalities (as in all benchmark programs
with closed guards and invariants), regular closure `closure Φ_M.sat = Φ_M.closureSystem.sat`
holds automatically, so Theorem 9 holds without any closure side condition under `Step3Repaired`. -/
theorem semicompleteness_nonstrict_lhs {n m : ℕ} {L : Type} [Finite L]
    (Γ : SPTS n m L) (tval : Fin m → ℝ) {M : ℝ} (hM : 0 < M)
    (hcut : (Γ.instantiate tval).IsCutset)
    (hsol : (Γ.instantiate tval).IsInductivelyValid)
    (hge_lhs : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        ∀ e ∈ c.lhs, e.op = .ge)
    (hstrong : ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        (c.withBound M).lhsSystem.sat.Nonempty →
        ¬ ((c.withBound M).LhsAffine ∧ c.rhs.poly.totalDegree ≤ 1) →
        StrongPos (c.withBound M).lhsSystem.sat c.rhs.poly) :
    ∃ d : ℕ, ∀ src dst π, (Γ.instantiate tval).IsBasicPath src dst π → π ≠ [] →
      ∀ c ∈ basicPathConstraints (Γ.instantiate tval) src dst π,
        Step3Repaired d (c.withBound M) := by
  refine semicompleteness_repaired Γ tval hM hcut hsol hstrong ?_
  intro src dst π hbp hne c hc _ _
  have hall_ge : ∀ i : Fin (c.withBound M).lhs.length,
      ((c.withBound M).lhsSystem i).op = .ge := by
    intro i
    have hmem : (c.withBound M).lhsSystem i ∈ c.lhs ++ boundIneqs _ M := by
      rw [StandardConstraint.lhsSystem_apply, ← StandardConstraint.withBound_lhs (M := M)]
      exact List.getElem_mem i.2
    rcases List.mem_append.1 hmem with h1 | h2
    · exact hge_lhs src dst π hbp hne c hc _ h1
    · simp only [boundIneqs_eq_flatMap, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with ⟨j, h | h⟩ <;> rw [h]
  have hsat_eq : (c.withBound M).lhsSystem.sat = (c.withBound M).lhsSystem.closureSystem.sat := by
    ext x
    rw [PolySystem.mem_sat_iff, PolySystem.mem_closureSystem_sat_iff]
    refine forall_congr' fun i ↦ ?_
    rw [hall_ge i, CmpOp.holds_ge]
  have hclosed : IsClosed (c.withBound M).lhsSystem.closureSystem.sat := by
    have heq : (c.withBound M).lhsSystem.closureSystem.sat =
        ⋂ i, { x | 0 ≤ eval x ((c.withBound M).lhsSystem i).poly } := by
      ext x; simp only [PolySystem.mem_closureSystem_sat_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (MvPolynomial.continuous_eval _)
  rw [hsat_eq, hclosed.closure_eq]

end Theorem9

/-! ### Part 4: Non-Vacuity Witness — Running Example (Figures 1–2, `main.tex:267-320`) -/

section RunningExample

/-- The completed PTS of Figure 2 (`main.tex:298-319`, `fig:pts`) with program variables
`0 = i`, `1 = s`, `2 = n` and cutpoints `0 = init`, `1 = loop`, `2 = exit`:
- Precondition (`0`): `n ≥ 1`.
- Loop invariant (`1`): `s = i(i+1)/2 ∧ i ≤ n ∧ n ≥ 1`.
- Postcondition (`2`): `(n-1)n/2 ≤ s ≤ n(n+1)/2`.
- Transitions: init `0 → 1` (`i'=0, s'=0, n'=n`), loop body `1 → 1`
  (`i ≤ n-1, i'=i+1, s'=s+i+1, n'=n`), and loop exit `1 → 2` (`i > n-1, i'=i, s'=s, n'=n`). -/
@[expose] noncomputable def runningExamplePTS : PTS 3 (Fin 3) where
  loc₀ := 0
  locf := 2
  theta₀ := [[⟨X 2 - 1, .ge⟩]]
  thetaf := [[⟨X 1 - (X 2 - 1) * X 2 * C (1 / 2), .ge⟩,
              ⟨X 2 * (X 2 + 1) * C (1 / 2) - X 1, .ge⟩]]
  transitions :=
    [ ⟨0, 1, [[⟨X 3, .ge⟩, ⟨-X 3, .ge⟩, ⟨X 4, .ge⟩, ⟨-X 4, .ge⟩,
               ⟨X 5 - X 2, .ge⟩, ⟨X 2 - X 5, .ge⟩]]⟩,
      ⟨1, 1, [[⟨X 2 - 1 - X 0, .ge⟩,
               ⟨X 3 - (X 0 + 1), .ge⟩, ⟨X 0 + 1 - X 3, .ge⟩,
               ⟨X 4 - (X 1 + X 0 + 1), .ge⟩, ⟨X 1 + X 0 + 1 - X 4, .ge⟩,
               ⟨X 5 - X 2, .ge⟩, ⟨X 2 - X 5, .ge⟩]]⟩,
      ⟨1, 2, [[⟨X 0 - (X 2 - 1), .gt⟩,
               ⟨X 3 - X 0, .ge⟩, ⟨X 0 - X 3, .ge⟩,
               ⟨X 4 - X 1, .ge⟩, ⟨X 1 - X 4, .ge⟩,
               ⟨X 5 - X 2, .ge⟩, ⟨X 2 - X 5, .ge⟩]]⟩ ]
  cutset := Finset.univ
  inv := fun l ↦
    match l with
    | ⟨0, _⟩ => [[⟨X 2 - 1, .ge⟩]]
    | ⟨1, _⟩ => [[⟨X 1 - X 0 * (X 0 + 1) * C (1 / 2), .ge⟩,
                  ⟨X 0 * (X 0 + 1) * C (1 / 2) - X 1, .ge⟩,
                  ⟨X 2 - X 0, .ge⟩,
                  ⟨X 2 - 1, .ge⟩]]
    | ⟨2, _⟩ => [[⟨X 1 - (X 2 - 1) * X 2 * C (1 / 2), .ge⟩,
                  ⟨X 2 * (X 2 + 1) * C (1 / 2) - X 1, .ge⟩]]
  loc₀_mem_cutset := Finset.mem_univ _
  locf_mem_cutset := Finset.mem_univ _
  inv_loc₀ := rfl
  inv_locf := rfl

theorem runningExamplePTS_isCutset : runningExamplePTS.IsCutset := by
  rw [PTS.isCutset_iff]
  exact fun l _ _ _ ↦ Or.inl (Finset.mem_univ l)

/-- Non-vacuity witness: the completed running example PTS of Figures 1–2 is inductively valid
(hence valid by `PTS.IsInductivelyValid.isValid`). -/
theorem runningExamplePTS_isInductivelyValid :
    runningExamplePTS.IsInductivelyValid ∧ runningExamplePTS.IsValid := by
  have hind : runningExamplePTS.IsInductivelyValid := by
    rw [step2_equiv_inductivelyValid_nonempty]
    intro src dst π hbp hne
    rw [basicPathConstraints_holds_iff]
    rcases (PTS.isBasicPath_iff _ _ _ _).1 hbp with ⟨_, _, hch, hno⟩
    cases π with
    | nil => exact False.elim (hne rfl)
    | cons τ rest =>
      cases rest with
      | cons τ₂ rest₂ =>
        exfalso; exact hno τ.dst (by simp) (Finset.mem_univ _)
      | nil =>
        rcases hch with ⟨hmem, hsrc, hdst⟩
        intro v v' hv hrel
        rcases hrel with ⟨w, hw, hnil⟩
        rw [PTS.pathRel_nil] at hnil; subst hnil
        simp only [runningExamplePTS, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · -- Transition `0 → 1`: `i' = 0, s' = 0, n' = n`.
          subst hsrc; subst hdst
          simp only [runningExamplePTS, PolyDNF.eval_cons, PolyDNF.eval_nil, or_false,
            PolyCube.eval_iff, List.mem_cons, List.not_mem_nil] at hv hw ⊢
          have hn := hv _ rfl
          have hi1 := hw _ (Or.inl rfl)
          have hi2 := hw _ (Or.inr (Or.inl rfl))
          have hs1 := hw _ (Or.inr (Or.inr (Or.inl rfl)))
          have hs2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hn1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hn2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, map_neg, eval_X, map_one]
            at hn hi1 hi2 hs1 hs2 hn1 hn2
          have ha2 : Fin.append v w (2 : Fin (3 + 3)) = v 2 := rfl
          have ha3 : Fin.append v w (3 : Fin (3 + 3)) = w 0 := rfl
          have ha4 : Fin.append v w (4 : Fin (3 + 3)) = w 1 := rfl
          have ha5 : Fin.append v w (5 : Fin (3 + 3)) = w 2 := rfl
          rw [ha3] at hi1 hi2; rw [ha4] at hs1 hs2; rw [ha2, ha5] at hn1 hn2
          rintro e (rfl | rfl | rfl | rfl) <;>
            simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, map_mul, map_add, eval_X,
              eval_C, map_one] <;> nlinarith
        · -- Transition `1 → 1`: loop body `i ≤ n - 1, i' = i + 1, s' = s + i + 1, n' = n`.
          subst hsrc; subst hdst
          simp only [runningExamplePTS, PolyDNF.eval_cons, PolyDNF.eval_nil, or_false,
            PolyCube.eval_iff, List.mem_cons, List.not_mem_nil] at hv hw ⊢
          have hs_lo := hv _ (Or.inl rfl)
          have hs_hi := hv _ (Or.inr (Or.inl rfl))
          have hin := hv _ (Or.inr (Or.inr (Or.inl rfl)))
          have hn := hv _ (Or.inr (Or.inr (Or.inr rfl)))
          have hgrd := hw _ (Or.inl rfl)
          have hi1 := hw _ (Or.inr (Or.inl rfl))
          have hi2 := hw _ (Or.inr (Or.inr (Or.inl rfl)))
          have hs1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hs2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hn1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          have hn2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, map_mul, map_add, eval_X,
            eval_C, map_one] at hs_lo hs_hi hin hn hgrd hi1 hi2 hs1 hs2 hn1 hn2
          have ha0 : Fin.append v w (0 : Fin (3 + 3)) = v 0 := rfl
          have ha1 : Fin.append v w (1 : Fin (3 + 3)) = v 1 := rfl
          have ha2 : Fin.append v w (2 : Fin (3 + 3)) = v 2 := rfl
          have ha3 : Fin.append v w (3 : Fin (3 + 3)) = w 0 := rfl
          have ha4 : Fin.append v w (4 : Fin (3 + 3)) = w 1 := rfl
          have ha5 : Fin.append v w (5 : Fin (3 + 3)) = w 2 := rfl
          rw [ha0, ha2] at hgrd; rw [ha0, ha3] at hi1 hi2
          rw [ha0, ha1, ha4] at hs1 hs2; rw [ha2, ha5] at hn1 hn2
          rintro e (rfl | rfl | rfl | rfl) <;>
            simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, map_mul, map_add, eval_X,
              eval_C, map_one] <;> nlinarith
        · -- Transition `1 → 2`: loop exit `i > n - 1`, preserving `(i, s, n)`.
          subst hsrc; subst hdst
          simp only [runningExamplePTS, PolyDNF.eval_cons, PolyDNF.eval_nil, or_false,
            PolyCube.eval_iff, List.mem_cons, List.not_mem_nil] at hv hw ⊢
          have hs_lo := hv _ (Or.inl rfl)
          have hs_hi := hv _ (Or.inr (Or.inl rfl))
          have hin := hv _ (Or.inr (Or.inr (Or.inl rfl)))
          have hn := hv _ (Or.inr (Or.inr (Or.inr rfl)))
          have hgrd := hw _ (Or.inl rfl)
          have hi1 := hw _ (Or.inr (Or.inl rfl))
          have hi2 := hw _ (Or.inr (Or.inr (Or.inl rfl)))
          have hs1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hs2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hn1 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          have hn2 := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, CmpOp.holds_gt, map_sub, map_mul,
            map_add, eval_X, eval_C, map_one] at hs_lo hs_hi hin hn hgrd hi1 hi2 hs1 hs2 hn1 hn2
          have ha0 : Fin.append v w (0 : Fin (3 + 3)) = v 0 := rfl
          have ha1 : Fin.append v w (1 : Fin (3 + 3)) = v 1 := rfl
          have ha2 : Fin.append v w (2 : Fin (3 + 3)) = v 2 := rfl
          have ha3 : Fin.append v w (3 : Fin (3 + 3)) = w 0 := rfl
          have ha4 : Fin.append v w (4 : Fin (3 + 3)) = w 1 := rfl
          have ha5 : Fin.append v w (5 : Fin (3 + 3)) = w 2 := rfl
          rw [ha0, ha2] at hgrd; rw [ha0, ha3] at hi1 hi2
          rw [ha1, ha4] at hs1 hs2; rw [ha2, ha5] at hn1 hn2
          rintro e (rfl | rfl) <;>
            simp only [PolyIneq.satisfies_iff, CmpOp.holds_ge, map_sub, map_mul, map_add, eval_X,
              eval_C, map_one] <;> nlinarith
  exact ⟨hind, hind.isValid⟩

end RunningExample

end

end Papers.arxiv_2209_03602
