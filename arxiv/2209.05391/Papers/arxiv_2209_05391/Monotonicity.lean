module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.NoiseExpansion
public import Papers.arxiv_2209_05391.Graphs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Monotonicity, Local Derivatives, Cycle Counterexamples, and Space-Bound Optimality

Formalizes the monotonicity theory of `pOut`, single-axis monotonicity intervals, sharp
multivariate local monotonicity near zero, global non-monotonicity of `pOut` on cycle graphs,
and tight-space-bound optimality showing that doubly-stochastic averaging and depolarisation
processes worsen output acceptance.

## Main declarations

- `Papers.«arxiv-2209.05391».monotoneOn_binomTerm`,
  `Papers.«arxiv-2209.05391».pOut_monotoneOn_p₀`,
  `Papers.«arxiv-2209.05391».pOut_monotoneOn_pI`,
  `Papers.«arxiv-2209.05391».pOut_monotoneOn_pC`,
  `Papers.«arxiv-2209.05391».pOut_monotoneOn_pT`
- `Papers.«arxiv-2209.05391».exists_pos_monotone_quad_of_hasDerivAt_pos`,
  `Papers.«arxiv-2209.05391».pOut_deriv_zero_p₀`,
  `Papers.«arxiv-2209.05391».pOut_deriv_zero_pI`,
  `Papers.«arxiv-2209.05391».pOut_deriv_zero_pC`,
  `Papers.«arxiv-2209.05391».pOut_deriv_zero_pT`,
  `Papers.«arxiv-2209.05391».pOut_monotone_near_zero`
- `Papers.«arxiv-2209.05391».circuitPerm_graphCircuit_one_of_even_degree`,
  `Papers.«arxiv-2209.05391».pOut_cycleGraph_one`,
  `Papers.«arxiv-2209.05391».not_monotone_pOut_cycleGraph`
- `Papers.«arxiv-2209.05391».initDist_strictAnti_hammingNorm`,
  `Papers.«arxiv-2209.05391».acceptable_eq_hammingBall_of_tight_space_bound`,
  `Papers.«arxiv-2209.05391».acceptable_gt_unacceptable_of_tight_space_bound`,
  `Papers.«arxiv-2209.05391».IsDoublyStochastic`,
  `Papers.«arxiv-2209.05391».doublyStochastic_worsens_acceptance`,
  `Papers.«arxiv-2209.05391».evalNoisyOps_worsens_acceptance_of_tight_space_bound`,
  `Papers.«arxiv-2209.05391».pOut_ge_perfect_of_tight_space_bound_card_one`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 2.1 (`sec:existence`, line 275): optimality under tight space bound.
  - Section 4.1 (`sec:perfect-gates`, line 740): all-ones behavior of cycle-graph circuits.
  - Section 4.2 (`sec:monotonicity`, lines 845–863): cycle non-monotonicity, axis intervals,
    local multivariate monotonicity near zero, and depolarisation worsening under tight space
    bounds.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Axis monotonicity and sharp local multivariate monotonicity -/

private lemma sum_shift_eq {α β : Type*} [DecidableEq β] (S : Finset α) (φ : α → β)
    (hφ : Function.Injective φ) (S' : Finset β) (hsub : S.image φ ⊆ S')
    (F : β → ℝ) (hzero : ∀ f ∈ S', f ∉ S.image φ → F f = 0) :
    ∑ f ∈ S', F f = ∑ f ∈ S, F (φ f) := by
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h ↦ hφ h)]

private lemma errorBasisTerm_eq_zero_of_zero_pos {n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ} {p₀ pI pC pT : ℝ}
    (h : (p₀ = 0 ∧ f₀ ≠ 0) ∨ (pI = 0 ∧ f₁ ≠ 0) ∨ (pC = 0 ∧ f₂ ≠ 0) ∨ (pT = 0 ∧ f₃ ≠ 0)) :
    errorBasisTerm n g₁ g₂ g₃ f₀ f₁ f₂ f₃ p₀ pI pC pT = 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp [errorBasisTerm_def, zero_div, zero_pow h]

/-- Every 1-dimensional binomial term `p ↦ p^i * (1 - p)^(m - i)` with `1 ≤ i ≤ m` is
monotone nondecreasing on `[0, 1 / m]`. -/
theorem monotoneOn_binomTerm {i m : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    MonotoneOn (fun p : ℝ ↦ p ^ i * (1 - p) ^ (m - i)) (Set.Icc 0 (1 / (m : ℝ))) := by
  have hm1 : 1 ≤ m := le_trans hi1 him
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
    (f' := fun p ↦ (i : ℝ) * p ^ (i - 1) * (1 - p) ^ (m - i) +
      p ^ i * ((m - i : ℕ) * (1 - p) ^ (m - i - 1) * (-1))) ?_ ?_
  · intro p _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ i) ((i : ℝ) * p ^ (i - 1)) p := hasDerivAt_pow i p
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub (1 : ℝ)
    exact (h1.mul (hlin.fun_pow (m - i))).hasDerivWithinAt
  · intro p hp; rw [interior_Icc] at hp
    have hp0 : 0 ≤ p := hp.1.le
    have hp1 : p ≤ 1 := hp.2.le.trans (div_le_one_of_le₀ (by exact_mod_cast hm1) hmpos.le)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    by_cases heq : i = m
    · subst heq
      have h0 : (i : ℝ) * p ^ (i - 1) * (1 - p) ^ (i - i) +
          p ^ i * ((i - i : ℕ) * (1 - p) ^ (i - i - 1) * (-1)) =
          (i : ℝ) * p ^ (i - 1) := by simp
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)
    · have him' : i < m := lt_of_le_of_ne him heq
      have hsub : m - i = (m - i - 1) + 1 := by omega
      have hi_succ : i = (i - 1) + 1 := by omega
      have hfac : (i : ℝ) * p ^ (i - 1) * (1 - p) ^ (m - i) +
            p ^ i * ((m - i : ℕ) * (1 - p) ^ (m - i - 1) * (-1)) =
          p ^ (i - 1) * (1 - p) ^ (m - i - 1) * ((i : ℝ) - (m : ℝ) * p) := by
        rw [Nat.cast_sub him]
        calc (i : ℝ) * p ^ (i - 1) * (1 - p) ^ (m - i) +
              p ^ i * (((m : ℝ) - i) * (1 - p) ^ (m - i - 1) * (-1))
            = (i : ℝ) * p ^ (i - 1) * (1 - p) ^ (m - i - 1 + 1) +
                p ^ (i - 1 + 1) * (((m : ℝ) - i) * (1 - p) ^ (m - i - 1) * (-1)) := by
              rw [← hsub, ← hi_succ]
          _ = p ^ (i - 1) * (1 - p) ^ (m - i - 1) * ((i : ℝ) - (m : ℝ) * p) := by
              rw [pow_succ, pow_succ]; ring
      rw [hfac]
      refine mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p _)) ?_
      have hmp : (m : ℝ) * p ≤ 1 := (le_div_iff₀' hmpos).mp hp.2.le
      have hi1r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      linarith

private lemma monotoneOn_sum_Icc {m : ℕ} (a : ℕ → ℝ) (ha : ∀ i ∈ Finset.Icc 1 m, 0 ≤ a i)
    (d : ℝ) (hd : 0 < d) :
    MonotoneOn (fun p : ℝ ↦ ∑ i ∈ Finset.Icc 1 m, (a i / d ^ i) * (p ^ i * (1 - p) ^ (m - i)))
      (Set.Icc 0 (1 / (m : ℝ))) := by
  intro p hp q hq hpq
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (monotoneOn_binomTerm (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2 hp hq hpq) (div_nonneg (ha i hi) (pow_nonneg hd.le _))

private lemma monotoneOn_pOut_axis {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (m : ℕ) (d : ℝ) (hd : 0 < d) (eval4 : ℝ → ℝ × ℝ × ℝ × ℝ)
    (φ : ℕ → ℕ × ℕ × ℕ × ℕ) (hφ : Function.Injective φ)
    (hsub : ∀ k ∈ Finset.Icc 1 m, φ k ∈ errorIndexSet (Fintype.card ι)
      (countIdle ops) (countCNOT ops) (countToffoli ops))
    (hzero : ∀ t, ∀ f ∈ errorIndexSet (Fintype.card ι)
        (countIdle ops) (countCNOT ops) (countToffoli ops),
      f ∉ (Finset.Icc 1 m).image φ →
        basisOutCoeff K ops f * errorBasisTerm (Fintype.card ι) (countIdle ops)
          (countCNOT ops) (countToffoli ops) f.1 f.2.1 f.2.2.1 f.2.2.2
          (eval4 t).1 (eval4 t).2.1 (eval4 t).2.2.1 (eval4 t).2.2.2 = 0)
    (hterm : ∀ t k, errorBasisTerm (Fintype.card ι)
        (countIdle ops) (countCNOT ops) (countToffoli ops)
        (φ k).1 (φ k).2.1 (φ k).2.2.1 (φ k).2.2.2
        (eval4 t).1 (eval4 t).2.1 (eval4 t).2.2.1 (eval4 t).2.2.2 =
      (t / d) ^ k * (1 - t) ^ (m - k)) :
    MonotoneOn (fun t ↦ pOut K ops (eval4 t).1 (eval4 t).2.1 (eval4 t).2.2.1 (eval4 t).2.2.2)
      (Set.Icc 0 (1 / (m : ℝ))) := by
  have heq : (fun t ↦ pOut K ops (eval4 t).1 (eval4 t).2.1 (eval4 t).2.2.1 (eval4 t).2.2.2) =
      fun t ↦ ∑ k ∈ Finset.Icc 1 m,
        (basisOutCoeff K ops (φ k) / d ^ k) * (t ^ k * (1 - t) ^ (m - k)) := by
    ext t
    rw [pOut_basis_expansion, sum_shift_eq (Finset.Icc 1 m) φ hφ _
      (Finset.image_subset_iff.mpr hsub) _ (hzero t)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm t k, div_pow]; ring
  rw [heq]
  exact monotoneOn_sum_Icc (fun k ↦ basisOutCoeff K ops (φ k))
    (fun k _ ↦ basisOutCoeff_nonneg K ops (φ k)) d hd

/-- Axis monotonicity in preparation error rate: `p₀ ↦ pOut K ops p₀ 0 0 0` is
nondecreasing on `[0, 1 / |ι|]`. -/
theorem pOut_monotoneOn_p₀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    MonotoneOn (fun p₀ ↦ pOut K ops p₀ 0 0 0) (Set.Icc 0 (1 / (Fintype.card ι : ℝ))) := by
  have heq : (fun p₀ ↦ pOut K ops p₀ 0 0 0) = fun p₀ ↦
      ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (perfectCoeff K (opsPerm ops) i / (1 : ℝ) ^ i) *
          (p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i)) := by
    ext p₀; rw [pOut_perfect_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  rw [heq]
  exact monotoneOn_sum_Icc (perfectCoeff K (opsPerm ops))
    (fun i _ ↦ perfectCoeff_nonneg K (opsPerm ops) i) 1 zero_lt_one

/-- Axis monotonicity in idle depolarisation rate: `pI ↦ pOut K ops 0 pI 0 0` is
nondecreasing on `[0, 1 / countIdle ops]`. -/
theorem pOut_monotoneOn_pI {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    MonotoneOn (fun pI ↦ pOut K ops 0 pI 0 0) (Set.Icc 0 (1 / (countIdle ops : ℝ))) :=
  monotoneOn_pOut_axis K ops (countIdle ops) 2 (by norm_num) (fun t ↦ (0, t, 0, 0))
    (fun k ↦ (0, k, 0, 0)) (fun _ _ h ↦ by simpa using h)
    (fun k hk ↦ mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hk).2,
      Nat.zero_le _, Nat.zero_le _⟩)
    (fun _ ⟨a, b, c, d⟩ hmem hnot ↦ by
      rcases eq_or_ne a 0 with rfl | ha; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inl ⟨rfl, ha⟩), mul_zero]
      rcases eq_or_ne c 0 with rfl | hc; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))), mul_zero]
      rcases eq_or_ne d 0 with rfl | hd; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inr ⟨rfl, hd⟩))), mul_zero]
      rcases eq_or_ne b 0 with rfl | hb; · simp
      exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hb, (mem_errorIndexSet_iff.mp hmem).2.1⟩, rfl⟩) hnot)
    (fun _ _ ↦ by simp [errorBasisTerm_def])

/-- Axis monotonicity in CNOT depolarisation rate: `pC ↦ pOut K ops 0 0 pC 0` is
nondecreasing on `[0, 1 / countCNOT ops]`. -/
theorem pOut_monotoneOn_pC {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    MonotoneOn (fun pC ↦ pOut K ops 0 0 pC 0) (Set.Icc 0 (1 / (countCNOT ops : ℝ))) :=
  monotoneOn_pOut_axis K ops (countCNOT ops) 4 (by norm_num) (fun t ↦ (0, 0, t, 0))
    (fun k ↦ (0, 0, k, 0)) (fun _ _ h ↦ by simpa using h)
    (fun k hk ↦ mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, Nat.zero_le _,
      (Finset.mem_Icc.mp hk).2, Nat.zero_le _⟩)
    (fun _ ⟨a, b, c, d⟩ hmem hnot ↦ by
      rcases eq_or_ne a 0 with rfl | ha; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inl ⟨rfl, ha⟩), mul_zero]
      rcases eq_or_ne b 0 with rfl | hb; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inl ⟨rfl, hb⟩)), mul_zero]
      rcases eq_or_ne d 0 with rfl | hd; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inr ⟨rfl, hd⟩))), mul_zero]
      rcases eq_or_ne c 0 with rfl | hc; · simp
      exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hc, (mem_errorIndexSet_iff.mp hmem).2.2.1⟩, rfl⟩) hnot)
    (fun _ _ ↦ by simp [errorBasisTerm_def])

/-- Axis monotonicity in Toffoli depolarisation rate: `pT ↦ pOut K ops 0 0 0 pT` is
nondecreasing on `[0, 1 / countToffoli ops]`. -/
theorem pOut_monotoneOn_pT {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    MonotoneOn (fun pT ↦ pOut K ops 0 0 0 pT) (Set.Icc 0 (1 / (countToffoli ops : ℝ))) :=
  monotoneOn_pOut_axis K ops (countToffoli ops) 8 (by norm_num) (fun t ↦ (0, 0, 0, t))
    (fun k ↦ (0, 0, 0, k)) (fun _ _ h ↦ by simpa using h)
    (fun k hk ↦ mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      (Finset.mem_Icc.mp hk).2⟩)
    (fun _ ⟨a, b, c, d⟩ hmem hnot ↦ by
      rcases eq_or_ne a 0 with rfl | ha; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inl ⟨rfl, ha⟩), mul_zero]
      rcases eq_or_ne b 0 with rfl | hb; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inl ⟨rfl, hb⟩)), mul_zero]
      rcases eq_or_ne c 0 with rfl | hc; swap
      · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))), mul_zero]
      rcases eq_or_ne d 0 with rfl | hd; · simp
      exact absurd (Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hd, (mem_errorIndexSet_iff.mp hmem).2.2.2⟩, rfl⟩) hnot)
    (fun _ _ ↦ by simp [errorBasisTerm_def])

private lemma monotoneOn_Ico_of_hasDerivAt_pos {g g' : ℝ → ℝ} {δ : ℝ}
    (hg : ∀ t ∈ Set.Ico 0 δ, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Ico 0 δ, 0 < g' t) : MonotoneOn g (Set.Ico 0 δ) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hg' t (interior_subset ht)).le)

/-- Sharp multivariate local monotonicity theorem: if `f : ℝ → ℝ → ℝ → ℝ → ℝ` has
partial derivatives `d₁, d₂, d₃, d₄` on a neighborhood of `(0, 0, 0, 0)` that are
continuous at `(0, 0, 0, 0)` and strictly positive at `(0, 0, 0, 0)`, then there exists
`δ > 0` such that `f` is coordinatewise monotone increasing on `[0, δ)^4`. -/
theorem exists_pos_monotone_quad_of_hasDerivAt_pos
    {f d₁ d₂ d₃ d₄ : ℝ → ℝ → ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hd₁ : ∀ x₁ ∈ Set.Ico 0 ε, ∀ x₂ ∈ Set.Ico 0 ε, ∀ x₃ ∈ Set.Ico 0 ε,
      ∀ x₄ ∈ Set.Ico 0 ε, HasDerivAt (fun t ↦ f t x₂ x₃ x₄) (d₁ x₁ x₂ x₃ x₄) x₁)
    (hd₂ : ∀ x₁ ∈ Set.Ico 0 ε, ∀ x₂ ∈ Set.Ico 0 ε, ∀ x₃ ∈ Set.Ico 0 ε,
      ∀ x₄ ∈ Set.Ico 0 ε, HasDerivAt (fun t ↦ f x₁ t x₃ x₄) (d₂ x₁ x₂ x₃ x₄) x₂)
    (hd₃ : ∀ x₁ ∈ Set.Ico 0 ε, ∀ x₂ ∈ Set.Ico 0 ε, ∀ x₃ ∈ Set.Ico 0 ε,
      ∀ x₄ ∈ Set.Ico 0 ε, HasDerivAt (fun t ↦ f x₁ x₂ t x₄) (d₃ x₁ x₂ x₃ x₄) x₃)
    (hd₄ : ∀ x₁ ∈ Set.Ico 0 ε, ∀ x₂ ∈ Set.Ico 0 ε, ∀ x₃ ∈ Set.Ico 0 ε,
      ∀ x₄ ∈ Set.Ico 0 ε, HasDerivAt (fun t ↦ f x₁ x₂ x₃ t) (d₄ x₁ x₂ x₃ x₄) x₄)
    (hc₁ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ d₁ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0))
    (hc₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0))
    (hc₃ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ d₃ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0))
    (hc₄ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ d₄ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0))
    (hp₁ : 0 < d₁ 0 0 0 0) (hp₂ : 0 < d₂ 0 0 0 0)
    (hp₃ : 0 < d₃ 0 0 0 0) (hp₄ : 0 < d₄ 0 0 0 0) :
    ∃ δ > 0, δ ≤ ε ∧
      ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ,
        x₁ ∈ Set.Ico 0 δ → x₂ ∈ Set.Ico 0 δ → x₃ ∈ Set.Ico 0 δ → x₄ ∈ Set.Ico 0 δ →
        y₁ ∈ Set.Ico 0 δ → y₂ ∈ Set.Ico 0 δ → y₃ ∈ Set.Ico 0 δ → y₄ ∈ Set.Ico 0 δ →
        x₁ ≤ y₁ → x₂ ≤ y₂ → x₃ ≤ y₃ → x₄ ≤ y₄ →
        f x₁ x₂ x₃ x₄ ≤ f y₁ y₂ y₃ y₄ := by
  have hev : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in nhds (0, 0, 0, 0),
      0 < d₁ p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ 0 < d₂ p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      0 < d₃ p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ 0 < d₄ p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    (hc₁.eventually (isOpen_Ioi.mem_nhds hp₁)).and ((hc₂.eventually (isOpen_Ioi.mem_nhds hp₂)).and
      ((hc₃.eventually (isOpen_Ioi.mem_nhds hp₃)).and (hc₄.eventually (isOpen_Ioi.mem_nhds hp₄))))
  rw [Metric.eventually_nhds_iff] at hev; obtain ⟨r, hrpos, hr⟩ := hev
  refine ⟨min ε r, lt_min hε hrpos, min_le_left _ _, ?_⟩
  intro x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ h₁ h₂ h₃ h₄
  have hmem : ∀ a₁ a₂ a₃ a₄ : ℝ,
      a₁ ∈ Set.Ico 0 (min ε r) → a₂ ∈ Set.Ico 0 (min ε r) →
      a₃ ∈ Set.Ico 0 (min ε r) → a₄ ∈ Set.Ico 0 (min ε r) →
      a₁ ∈ Set.Ico 0 ε ∧ a₂ ∈ Set.Ico 0 ε ∧ a₃ ∈ Set.Ico 0 ε ∧ a₄ ∈ Set.Ico 0 ε ∧
      0 < d₁ a₁ a₂ a₃ a₄ ∧ 0 < d₂ a₁ a₂ a₃ a₄ ∧
      0 < d₃ a₁ a₂ a₃ a₄ ∧ 0 < d₄ a₁ a₂ a₃ a₄ := by
    intro a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄
    have hdist : dist (a₁, a₂, a₃, a₄) (0, 0, 0, 0) < r := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg ha₁.1, abs_of_nonneg ha₂.1,
        abs_of_nonneg ha₃.1, abs_of_nonneg ha₄.1]
      exact max_lt (ha₁.2.trans_le (min_le_right _ _)) (max_lt (ha₂.2.trans_le (min_le_right _ _))
        (max_lt (ha₃.2.trans_le (min_le_right _ _)) (ha₄.2.trans_le (min_le_right _ _))))
    exact ⟨⟨ha₁.1, ha₁.2.trans_le (min_le_left _ _)⟩, ⟨ha₂.1, ha₂.2.trans_le (min_le_left _ _)⟩,
      ⟨ha₃.1, ha₃.2.trans_le (min_le_left _ _)⟩, ⟨ha₄.1, ha₄.2.trans_le (min_le_left _ _)⟩,
      hr hdist⟩
  have hm₁ := monotoneOn_Ico_of_hasDerivAt_pos (δ := min ε r)
    (fun t ht ↦ let q := hmem t x₂ x₃ x₄ ht hx₂ hx₃ hx₄
      hd₁ t q.1 x₂ q.2.1 x₃ q.2.2.1 x₄ q.2.2.2.1)
    (fun t ht ↦ (hmem t x₂ x₃ x₄ ht hx₂ hx₃ hx₄).2.2.2.2.1) hx₁ hy₁ h₁
  have hm₂ := monotoneOn_Ico_of_hasDerivAt_pos (δ := min ε r)
    (fun t ht ↦ let q := hmem y₁ t x₃ x₄ hy₁ ht hx₃ hx₄
      hd₂ y₁ q.1 t q.2.1 x₃ q.2.2.1 x₄ q.2.2.2.1)
    (fun t ht ↦ (hmem y₁ t x₃ x₄ hy₁ ht hx₃ hx₄).2.2.2.2.2.1) hx₂ hy₂ h₂
  have hm₃ := monotoneOn_Ico_of_hasDerivAt_pos (δ := min ε r)
    (fun t ht ↦ let q := hmem y₁ y₂ t x₄ hy₁ hy₂ ht hx₄
      hd₃ y₁ q.1 y₂ q.2.1 t q.2.2.1 x₄ q.2.2.2.1)
    (fun t ht ↦ (hmem y₁ y₂ t x₄ hy₁ hy₂ ht hx₄).2.2.2.2.2.2.1) hx₃ hy₃ h₃
  have hm₄ := monotoneOn_Ico_of_hasDerivAt_pos (δ := min ε r)
    (fun t ht ↦ let q := hmem y₁ y₂ y₃ t hy₁ hy₂ hy₃ ht
      hd₄ y₁ q.1 y₂ q.2.1 y₃ q.2.2.1 t q.2.2.2.1)
    (fun t ht ↦ (hmem y₁ y₂ y₃ t hy₁ hy₂ hy₃ ht).2.2.2.2.2.2.2) hx₄ hy₄ h₄
  exact hm₁.trans (hm₂.trans (hm₃.trans hm₄))

private noncomputable def binomDeriv (m i : ℕ) (d p : ℝ) : ℝ :=
  ((i : ℝ) / d) * (p / d) ^ (i - 1) * (1 - p) ^ (m - i) -
    ((m - i : ℕ) : ℝ) * (p / d) ^ i * (1 - p) ^ (m - i - 1)

private lemma hasDerivAt_binomScaled (m i : ℕ) (d p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t / d) ^ i * (1 - t) ^ (m - i)) (binomDeriv m i d p) p := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / d) (1 / d) p := by
    simpa only [← div_eq_mul_inv, one_div] using hasDerivAt_mul_const (d⁻¹ : ℝ) (x := p)
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub (1 : ℝ)
  convert (hdiv.fun_pow i).mul (hlin.fun_pow (m - i)) using 1; dsimp [binomDeriv]; ring

private lemma continuous_binomDeriv (m i : ℕ) (d : ℝ) :
    Continuous (fun p ↦ binomDeriv m i d p) := by
  dsimp [binomDeriv]; fun_prop

private lemma binomDeriv_zero (m i : ℕ) (d : ℝ) :
    binomDeriv m i d 0 = if i = 0 then -(m : ℝ) else if i = 1 then 1 / d else 0 := by
  dsimp [binomDeriv]
  rcases i with _ | _ | i
  · simp
  · simp [pow_zero]
  · simp [zero_div, zero_pow (Nat.succ_ne_zero _)]

private noncomputable def errorBasisDerivTerm (axis : Fin 4)
    (n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ) (p₀ pI pC pT : ℝ) : ℝ :=
  match axis with
  | 0 => binomDeriv n f₀ 1 p₀ * ((pI / 2) ^ f₁ * (1 - pI) ^ (g₁ - f₁) *
      (pC / 4) ^ f₂ * (1 - pC) ^ (g₂ - f₂) * (pT / 8) ^ f₃ * (1 - pT) ^ (g₃ - f₃))
  | 1 => binomDeriv g₁ f₁ 2 pI * (p₀ ^ f₀ * (1 - p₀) ^ (n - f₀) *
      (pC / 4) ^ f₂ * (1 - pC) ^ (g₂ - f₂) * (pT / 8) ^ f₃ * (1 - pT) ^ (g₃ - f₃))
  | 2 => binomDeriv g₂ f₂ 4 pC * (p₀ ^ f₀ * (1 - p₀) ^ (n - f₀) *
      (pI / 2) ^ f₁ * (1 - pI) ^ (g₁ - f₁) * (pT / 8) ^ f₃ * (1 - pT) ^ (g₃ - f₃))
  | 3 => binomDeriv g₃ f₃ 8 pT * (p₀ ^ f₀ * (1 - p₀) ^ (n - f₀) *
      (pI / 2) ^ f₁ * (1 - pI) ^ (g₁ - f₁) * (pC / 4) ^ f₂ * (1 - pC) ^ (g₂ - f₂))

private noncomputable def pOutPartial {ι : Type*} [Fintype ι] [DecidableEq ι] (axis : Fin 4)
    (K : Finset ι) (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) : ℝ :=
  ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
    basisOutCoeff K ops f * errorBasisDerivTerm axis (Fintype.card ι)
      (countIdle ops) (countCNOT ops) (countToffoli ops) f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT

private lemma pOut_hasDerivAt_p₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    HasDerivAt (fun t ↦ pOut K ops t pI pC pT) (pOutPartial 0 K ops p₀ pI pC pT) p₀ := by
  have hfn : (fun t ↦ pOut K ops t pI pC pT) = fun t ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f * ((t / 1) ^ f.1 * (1 - t) ^ (Fintype.card ι - f.1) *
          ((pI / 2) ^ f.2.1 * (1 - pI) ^ (countIdle ops - f.2.1) * (pC / 4) ^ f.2.2.1 *
            (1 - pC) ^ (countCNOT ops - f.2.2.1) * (pT / 8) ^ f.2.2.2 *
            (1 - pT) ^ (countToffoli ops - f.2.2.2))) := by
    ext t; rw [pOut_basis_expansion]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [errorBasisTerm_def, div_one]; ring
  rw [hfn, pOutPartial]; dsimp [errorBasisDerivTerm]
  exact HasDerivAt.fun_sum fun f _ ↦
    ((hasDerivAt_binomScaled (Fintype.card ι) f.1 1 p₀).mul_const _).const_mul _

private lemma pOut_hasDerivAt_pI {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    HasDerivAt (fun t ↦ pOut K ops p₀ t pC pT) (pOutPartial 1 K ops p₀ pI pC pT) pI := by
  have hfn : (fun t ↦ pOut K ops p₀ t pC pT) = fun t ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f * ((t / 2) ^ f.2.1 * (1 - t) ^ (countIdle ops - f.2.1) *
          (p₀ ^ f.1 * (1 - p₀) ^ (Fintype.card ι - f.1) * (pC / 4) ^ f.2.2.1 *
            (1 - pC) ^ (countCNOT ops - f.2.2.1) * (pT / 8) ^ f.2.2.2 *
            (1 - pT) ^ (countToffoli ops - f.2.2.2))) := by
    ext t; rw [pOut_basis_expansion]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [errorBasisTerm_def]; ring
  rw [hfn, pOutPartial]; dsimp [errorBasisDerivTerm]
  exact HasDerivAt.fun_sum fun f _ ↦
    ((hasDerivAt_binomScaled (countIdle ops) f.2.1 2 pI).mul_const _).const_mul _

private lemma pOut_hasDerivAt_pC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    HasDerivAt (fun t ↦ pOut K ops p₀ pI t pT) (pOutPartial 2 K ops p₀ pI pC pT) pC := by
  have hfn : (fun t ↦ pOut K ops p₀ pI t pT) = fun t ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f * ((t / 4) ^ f.2.2.1 * (1 - t) ^ (countCNOT ops - f.2.2.1) *
          (p₀ ^ f.1 * (1 - p₀) ^ (Fintype.card ι - f.1) * (pI / 2) ^ f.2.1 *
            (1 - pI) ^ (countIdle ops - f.2.1) * (pT / 8) ^ f.2.2.2 *
            (1 - pT) ^ (countToffoli ops - f.2.2.2))) := by
    ext t; rw [pOut_basis_expansion]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [errorBasisTerm_def]; ring
  rw [hfn, pOutPartial]; dsimp [errorBasisDerivTerm]
  exact HasDerivAt.fun_sum fun f _ ↦
    ((hasDerivAt_binomScaled (countCNOT ops) f.2.2.1 4 pC).mul_const _).const_mul _

private lemma pOut_hasDerivAt_pT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    HasDerivAt (fun t ↦ pOut K ops p₀ pI pC t) (pOutPartial 3 K ops p₀ pI pC pT) pT := by
  have hfn : (fun t ↦ pOut K ops p₀ pI pC t) = fun t ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f * ((t / 8) ^ f.2.2.2 * (1 - t) ^ (countToffoli ops - f.2.2.2) *
          (p₀ ^ f.1 * (1 - p₀) ^ (Fintype.card ι - f.1) * (pI / 2) ^ f.2.1 *
            (1 - pI) ^ (countIdle ops - f.2.1) * (pC / 4) ^ f.2.2.1 *
            (1 - pC) ^ (countCNOT ops - f.2.2.1))) := by
    ext t; rw [pOut_basis_expansion]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [errorBasisTerm_def]; ring
  rw [hfn, pOutPartial]; dsimp [errorBasisDerivTerm]
  exact HasDerivAt.fun_sum fun f _ ↦
    ((hasDerivAt_binomScaled (countToffoli ops) f.2.2.2 8 pT).mul_const _).const_mul _

private lemma sum_binomDeriv_zero_single {S : Finset (ℕ × ℕ × ℕ × ℕ)}
    {c : ℕ × ℕ × ℕ × ℕ → ℝ} {idx r₁ r₂ r₃ : ℕ × ℕ × ℕ × ℕ → ℕ}
    {m : ℕ} {d : ℝ} {e₁ : ℕ × ℕ × ℕ × ℕ} (hm : ∀ f ∈ S, idx f ≤ m)
    (hc0 : ∀ f ∈ S, idx f = 0 → r₁ f = 0 → r₂ f = 0 → r₃ f = 0 → c f = 0)
    (he₁ : 1 ≤ m → e₁ ∈ S ∧ idx e₁ = 1 ∧ r₁ e₁ = 0 ∧ r₂ e₁ = 0 ∧ r₃ e₁ = 0)
    (huniq : ∀ f ∈ S, idx f = 1 → r₁ f = 0 → r₂ f = 0 → r₃ f = 0 → f = e₁) :
    (∑ f ∈ S, c f * (binomDeriv m (idx f) d 0 *
      ((0 : ℝ) ^ r₁ f * (0 : ℝ) ^ r₂ f * (0 : ℝ) ^ r₃ f))) =
      if 1 ≤ m then c e₁ / d else 0 := by
  by_cases hg : 1 ≤ m
  · obtain ⟨hemem, hid, hr1, hr2, hr3⟩ := he₁ hg
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h, Finset.sum_eq_single e₁]
    · simp [hid, hr1, hr2, hr3, binomDeriv_zero, div_eq_mul_inv]
    · intro f hf hne
      rcases eq_or_ne (r₁ f) 0 with hr1' | hr1'; swap; · simp [zero_pow hr1']
      rcases eq_or_ne (r₂ f) 0 with hr2' | hr2'; swap; · simp [zero_pow hr2']
      rcases eq_or_ne (r₃ f) 0 with hr3' | hr3'; swap; · simp [zero_pow hr3']
      rcases eq_or_ne (idx f) 0 with hi0 | hi0
      · simp [hc0 f hf hi0 hr1' hr2' hr3']
      · rcases eq_or_ne (idx f) 1 with hi1 | hi1
        · exact absurd (huniq f hf hi1 hr1' hr2' hr3') hne
        · simp [binomDeriv_zero, hi0, hi1]
    · exact fun hnot ↦ absurd hemem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hi0 : idx f = 0 := by have := hm f hf; omega
    rcases eq_or_ne (r₁ f) 0 with hr1' | hr1'; swap; · simp [zero_pow hr1']
    rcases eq_or_ne (r₂ f) 0 with hr2' | hr2'; swap; · simp [zero_pow hr2']
    rcases eq_or_ne (r₃ f) 0 with hr3' | hr3'; swap; · simp [zero_pow hr3']
    simp [hc0 f hf hi0 hr1' hr2' hr3']

/-- Exact first-order partial derivative of `pOut K ops` with respect to `p₀` at zero. -/
theorem pOut_deriv_zero_p₀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    deriv (fun t ↦ pOut K ops t 0 0 0) 0 =
      if 1 ≤ Fintype.card ι then basisOutCoeff K ops (1, 0, 0, 0) else 0 := by
  rw [(pOut_hasDerivAt_p₀ K ops 0 0 0 0).deriv, pOutPartial]
  simpa [errorBasisDerivTerm, div_one] using sum_binomDeriv_zero_single
    (S := errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    (c := basisOutCoeff K ops) (idx := Prod.fst) (r₁ := fun f ↦ f.2.1)
    (r₂ := fun f ↦ f.2.2.1) (r₃ := fun f ↦ f.2.2.2) (m := Fintype.card ι) (d := 1)
    (e₁ := (1, 0, 0, 0)) (fun _ hf ↦ (mem_errorIndexSet_iff.mp hf).1)
    (fun ⟨_, _, _, _⟩ _ ha hb hc hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; simp)
    (fun hm ↦ ⟨mem_errorIndexSet_iff.mpr ⟨hm, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl⟩)
    (fun ⟨_, _, _, _⟩ _ ha hb hc hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; rfl)

/-- Exact first-order partial derivative of `pOut K ops` with respect to `pI` at zero. -/
theorem pOut_deriv_zero_pI {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    deriv (fun t ↦ pOut K ops 0 t 0 0) 0 =
      if 1 ≤ countIdle ops then basisOutCoeff K ops (0, 1, 0, 0) / 2 else 0 := by
  rw [(pOut_hasDerivAt_pI K ops 0 0 0 0).deriv, pOutPartial]
  simpa [errorBasisDerivTerm] using sum_binomDeriv_zero_single
    (S := errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    (c := basisOutCoeff K ops) (idx := fun f ↦ f.2.1) (r₁ := Prod.fst)
    (r₂ := fun f ↦ f.2.2.1) (r₃ := fun f ↦ f.2.2.2) (m := countIdle ops) (d := 2)
    (e₁ := (0, 1, 0, 0)) (fun _ hf ↦ (mem_errorIndexSet_iff.mp hf).2.1)
    (fun ⟨_, _, _, _⟩ _ hb ha hc hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; simp)
    (fun hm ↦ ⟨mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, hm, Nat.zero_le _, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl⟩)
    (fun ⟨_, _, _, _⟩ _ hb ha hc hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; rfl)

/-- Exact first-order partial derivative of `pOut K ops` with respect to `pC` at zero. -/
theorem pOut_deriv_zero_pC {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    deriv (fun t ↦ pOut K ops 0 0 t 0) 0 =
      if 1 ≤ countCNOT ops then basisOutCoeff K ops (0, 0, 1, 0) / 4 else 0 := by
  rw [(pOut_hasDerivAt_pC K ops 0 0 0 0).deriv, pOutPartial]
  simpa [errorBasisDerivTerm] using sum_binomDeriv_zero_single
    (S := errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    (c := basisOutCoeff K ops) (idx := fun f ↦ f.2.2.1) (r₁ := Prod.fst)
    (r₂ := fun f ↦ f.2.1) (r₃ := fun f ↦ f.2.2.2) (m := countCNOT ops) (d := 4)
    (e₁ := (0, 0, 1, 0)) (fun _ hf ↦ (mem_errorIndexSet_iff.mp hf).2.2.1)
    (fun ⟨_, _, _, _⟩ _ hc ha hb hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; simp)
    (fun hm ↦ ⟨mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, Nat.zero_le _, hm, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl⟩)
    (fun ⟨_, _, _, _⟩ _ hc ha hb hd ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; rfl)

/-- Exact first-order partial derivative of `pOut K ops` with respect to `pT` at zero. -/
theorem pOut_deriv_zero_pT {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    deriv (fun t ↦ pOut K ops 0 0 0 t) 0 =
      if 1 ≤ countToffoli ops then basisOutCoeff K ops (0, 0, 0, 1) / 8 else 0 := by
  rw [(pOut_hasDerivAt_pT K ops 0 0 0 0).deriv, pOutPartial]
  simpa [errorBasisDerivTerm] using sum_binomDeriv_zero_single
    (S := errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    (c := basisOutCoeff K ops) (idx := fun f ↦ f.2.2.2) (r₁ := Prod.fst)
    (r₂ := fun f ↦ f.2.1) (r₃ := fun f ↦ f.2.2.1) (m := countToffoli ops) (d := 8)
    (e₁ := (0, 0, 0, 1)) (fun _ hf ↦ (mem_errorIndexSet_iff.mp hf).2.2.2)
    (fun ⟨_, _, _, _⟩ _ hd ha hb hc ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; simp)
    (fun hm ↦ ⟨mem_errorIndexSet_iff.mpr ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hm⟩,
      rfl, rfl, rfl, rfl⟩)
    (fun ⟨_, _, _, _⟩ _ hd ha hb hc ↦ by dsimp at ha hb hc hd; subst ha hb hc hd; rfl)

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    exact Continuous.add h1 h2

private lemma continuous_pOutPartial {ι : Type*} [Fintype ι] [DecidableEq ι] (axis : Fin 4)
    (K : Finset ι) (ops : List (NoisyOp ι)) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ pOutPartial axis K ops p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  dsimp [pOutPartial]
  refine continuous_sum_finset (X := ℝ × ℝ × ℝ × ℝ)
    (errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops))
    fun f _ ↦ ?_
  fin_cases axis <;> dsimp [errorBasisDerivTerm]
  · have hbd : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ binomDeriv (Fintype.card ι) f.1 1 p.1) :=
      (continuous_binomDeriv (Fintype.card ι) f.1 1).comp continuous_fst
    fun_prop
  · have hbd : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ binomDeriv (countIdle ops) f.2.1 2 p.2.1) :=
      (continuous_binomDeriv (countIdle ops) f.2.1 2).comp (continuous_fst.comp continuous_snd)
    fun_prop
  · have hbd :
        Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ binomDeriv (countCNOT ops) f.2.2.1 4 p.2.2.1) :=
      (continuous_binomDeriv (countCNOT ops) f.2.2.1 4).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    fun_prop
  · have hbd :
        Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ binomDeriv (countToffoli ops) f.2.2.2 8 p.2.2.2) :=
      (continuous_binomDeriv (countToffoli ops) f.2.2.2 8).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    fun_prop

/-- When all four partial derivatives of `pOut K ops` at `(0, 0, 0, 0)` are strictly positive,
`pOut K ops` is coordinatewise monotone increasing on `[0, δ)^4` for some `δ > 0`. -/
theorem pOut_monotone_near_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι))
    (hp₀ : 0 < deriv (fun t ↦ pOut K ops t 0 0 0) 0)
    (hpI : 0 < deriv (fun t ↦ pOut K ops 0 t 0 0) 0)
    (hpC : 0 < deriv (fun t ↦ pOut K ops 0 0 t 0) 0)
    (hpT : 0 < deriv (fun t ↦ pOut K ops 0 0 0 t) 0) :
    ∃ δ > 0,
      ∀ p₀ pI pC pT q₀ qI qC qT : ℝ,
        p₀ ∈ Set.Ico 0 δ → pI ∈ Set.Ico 0 δ → pC ∈ Set.Ico 0 δ → pT ∈ Set.Ico 0 δ →
        q₀ ∈ Set.Ico 0 δ → qI ∈ Set.Ico 0 δ → qC ∈ Set.Ico 0 δ → qT ∈ Set.Ico 0 δ →
        p₀ ≤ q₀ → pI ≤ qI → pC ≤ qC → pT ≤ qT →
        pOut K ops p₀ pI pC pT ≤ pOut K ops q₀ qI qC qT := by
  obtain ⟨δ, hδpos, _, hmono⟩ := exists_pos_monotone_quad_of_hasDerivAt_pos zero_lt_one
    (fun x₁ _ x₂ _ x₃ _ x₄ _ ↦ pOut_hasDerivAt_p₀ K ops x₁ x₂ x₃ x₄)
    (fun x₁ _ x₂ _ x₃ _ x₄ _ ↦ pOut_hasDerivAt_pI K ops x₁ x₂ x₃ x₄)
    (fun x₁ _ x₂ _ x₃ _ x₄ _ ↦ pOut_hasDerivAt_pC K ops x₁ x₂ x₃ x₄)
    (fun x₁ _ x₂ _ x₃ _ x₄ _ ↦ pOut_hasDerivAt_pT K ops x₁ x₂ x₃ x₄)
    (continuous_pOutPartial 0 K ops).continuousAt
    (continuous_pOutPartial 1 K ops).continuousAt
    (continuous_pOutPartial 2 K ops).continuousAt
    (continuous_pOutPartial 3 K ops).continuousAt
    (by rwa [← (pOut_hasDerivAt_p₀ K ops 0 0 0 0).deriv])
    (by rwa [← (pOut_hasDerivAt_pI K ops 0 0 0 0).deriv])
    (by rwa [← (pOut_hasDerivAt_pC K ops 0 0 0 0).deriv])
    (by rwa [← (pOut_hasDerivAt_pT K ops 0 0 0 0).deriv])
  exact ⟨δ, hδpos, hmono⟩

/-! ### Cycle-graph non-monotonicity -/

/-- For any finite simple graph `G`, the number of edges incident to `v` equals `G.degree v`. -/
theorem card_incEdges_eq_degree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (v : V) :
    (incEdges G v).card = G.degree v := by
  rw [SimpleGraph.degree]
  refine (Finset.card_bij
    (fun w hw ↦ ⟨s(v, w), (SimpleGraph.mem_edgeSet G).2
      ((G.mem_neighborFinset v w).1 hw)⟩)
    ?_ ?_ ?_).symm
  · intro w _
    exact (mem_incEdges_iff G).2 (Sym2.mem_mk_left v w)
  · intro w₁ _ w₂ hw₂ h
    have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨hvw₂, _⟩
    · rfl
    · exact absurd hvw₂ (G.ne_of_adj ((G.mem_neighborFinset v w₂).1 hw₂))
  · intro e he
    rw [mem_incEdges_iff] at he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 he
    have hadj : G.Adj v w := (SimpleGraph.mem_edgeSet G).1 (hw ▸ e.2)
    exact ⟨w, (G.mem_neighborFinset v w).2 hadj, Subtype.ext hw.symm⟩

/-- For any finite simple graph `G` whose vertices all have even degree, the graph purification
circuit maps the all-ones state `1` to `0` on every edge output qubit. -/
theorem circuitPerm_graphCircuit_one_of_even_degree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] [DecidableEq V] (heven : ∀ v : V, Even (G.degree v))
    (e : G.edgeSet) :
    circuitPerm (graphCircuit G) 1 (Sum.inr e) = 0 := by
  have hdet : ∀ v : V, circuitPerm (graphDetectGates G) 1 (Sum.inl v) = 1 := by
    intro v
    rw [circuitPerm_graphDetectGates_apply_inl]
    have hsum : (∑ _e ∈ incEdges G v, (1 : (V ⊕ G.edgeSet) → ZMod 2) (Sum.inr _e)) = 0 := by
      simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, card_incEdges_eq_degree]
      obtain ⟨m, hm⟩ := heven v
      rw [hm, Nat.cast_add]
      exact CharTwo.add_self_eq_zero _
    rw [hsum, Pi.one_apply, add_zero]
  rw [circuitPerm_graphCircuit_apply_inr_of_mk G 1 e (Sym2.mk_fst_out_snd_out e.1),
    hdet, hdet, Pi.one_apply]
  decide

/-- With noiseless gates (`pI = pC = pT = 0`), any operation sequence implementing the graph
circuit of an all-even-degree graph has `pOut = 0` at preparation error rate `p₀ = 1`. -/
theorem pOut_even_degree_graph_one_eq_zero {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] [DecidableEq V] (heven : ∀ v : V, Even (G.degree v))
    {ops : List (NoisyOp (V ⊕ G.edgeSet))}
    (hops : opsPerm ops = circuitPerm (graphCircuit G)) :
    pOut (edgeOutputs G) ops 1 0 0 0 = 0 := by
  rw [pOut_one_perfect, hops]
  have hw : outputErrorWeight (edgeOutputs G) (circuitPerm (graphCircuit G) 1) = 0 := by
    rw [outputErrorWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [mem_edgeOutputs_iff] at hq
    rcases hq with ⟨e, rfl⟩
    simp [circuitPerm_graphCircuit_one_of_even_degree G heven e]
  rw [hw, Nat.cast_zero, zero_div]

private lemma cycleGraph_edgeOutputs_nonempty {k : ℕ} (hk : 3 ≤ k) :
    (edgeOutputs (SimpleGraph.cycleGraph k)).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]; right; exact sub_zero 1
  exact ⟨Sum.inr ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).2 hadj⟩,
    sum_inr_mem_edgeOutputs _ _⟩

/-- For every cycle graph `C_k` (`k ≥ 3`), any implementation of `graphCircuit (cycleGraph k)`
has `pOut ... 1 0 0 0 = 0`. -/
theorem pOut_cycleGraph_one {k : ℕ} (hk : 3 ≤ k)
    {ops : List (NoisyOp (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet))}
    (hops : opsPerm ops = circuitPerm (graphCircuit (SimpleGraph.cycleGraph k))) :
    pOut (edgeOutputs (SimpleGraph.cycleGraph k)) ops 1 0 0 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact pOut_even_degree_graph_one_eq_zero (SimpleGraph.cycleGraph (m + 3))
    (fun v ↦ by rw [SimpleGraph.cycleGraph_degree_three_le]; exact ⟨1, rfl⟩) hops

/-- Global non-monotonicity of `pOut` in preparation error rate `p₀` on `[0, 1]` for any cycle
graph `C_k` (`k ≥ 3`): `pOut ... (1/2) 0 0 0 = 1/2 > 0 = pOut ... 1 0 0 0`. -/
theorem not_monotone_pOut_cycleGraph {k : ℕ} (hk : 3 ≤ k)
    {ops : List (NoisyOp (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet))}
    (hops : opsPerm ops = circuitPerm (graphCircuit (SimpleGraph.cycleGraph k))) :
    ¬ MonotoneOn (fun p₀ ↦ pOut (edgeOutputs (SimpleGraph.cycleGraph k)) ops p₀ 0 0 0)
      (Set.Icc 0 1) := by
  intro hmono
  have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  dsimp only at hle
  rw [pOut_half (cycleGraph_edgeOutputs_nonempty hk), pOut_cycleGraph_one hk hops] at hle
  norm_num at hle

/-- Specialization of `not_monotone_pOut_cycleGraph` to `(graphCircuit (cycleGraph k)).map
NoisyOp.gate`. -/
theorem not_monotone_pOut_cycleGraph_circuit {k : ℕ} (hk : 3 ≤ k) :
    ¬ MonotoneOn (fun p₀ ↦ pOut (edgeOutputs (SimpleGraph.cycleGraph k))
        ((graphCircuit (SimpleGraph.cycleGraph k)).map NoisyOp.gate) p₀ 0 0 0)
      (Set.Icc 0 1) :=
  not_monotone_pOut_cycleGraph hk (opsPerm_map_gate _)

/-! ### Tight space-bound optimality and depolarisation worsening -/

/-- For `p₀ ∈ (0, 1 / 2)`, `initDist p₀` is strictly antitone in Hamming weight. -/
theorem initDist_strictAnti_hammingNorm {ι : Type*} [Fintype ι] {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Ioo 0 (1 / 2)) {x y : ι → ZMod 2}
    (hxy : hammingNorm x < hammingNorm y) :
    initDist p₀ y < initDist p₀ x := by
  rw [initDist_apply, initDist_apply]
  have h0p : 0 < p₀ := hp₀.1
  have hp1 : p₀ < 1 - p₀ := by linarith [hp₀.2]
  have h1p : 0 < 1 - p₀ := lt_trans h0p hp1
  have hy_le : hammingNorm y ≤ Fintype.card ι := hammingNorm_le_card_fintype
  set d := hammingNorm y - hammingNorm x
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hxy
  have hy_eq : hammingNorm y = hammingNorm x + d := (Nat.add_sub_cancel' hxy.le).symm
  have hnx_eq : Fintype.card ι - hammingNorm x = (Fintype.card ι - hammingNorm y) + d := by
    omega
  have hfac : 0 < p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm y) :=
    mul_pos (pow_pos h0p _) (pow_pos h1p _)
  have hpow : p₀ ^ d < (1 - p₀) ^ d := pow_lt_pow_left₀ hp1 h0p.le hd_pos.ne'
  have hlhs : p₀ ^ hammingNorm y * (1 - p₀) ^ (Fintype.card ι - hammingNorm y) =
      (p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm y)) * p₀ ^ d := by
    rw [hy_eq, pow_add]; ring
  have hrhs : p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm x) =
      (p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm y)) * (1 - p₀) ^ d := by
    rw [hnx_eq, pow_add]; ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hpow hfac

/-- For `p₀ ∈ [0, 1 / 2]`, `initDist p₀` is antitone in Hamming weight. -/
theorem initDist_antitone_hammingNorm {ι : Type*} [Fintype ι] {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 (1 / 2)) {x y : ι → ZMod 2}
    (hxy : hammingNorm x ≤ hammingNorm y) :
    initDist p₀ y ≤ initDist p₀ x := by
  rcases eq_or_lt_of_le hp₀.1 with rfl | h0
  · rw [initDist_zero, initDist_zero]
    by_cases hy : y = 0
    · subst hy; have hxn : hammingNorm x = 0 := by simpa using hxy
      rw [hammingNorm_eq_zero] at hxn; simp [hxn]
    · simp only [hy, ↓reduceIte]; split_ifs <;> norm_num
  · rcases eq_or_lt_of_le hp₀.2 with rfl | h1
    · rw [initDist_half, initDist_half]
    · rcases eq_or_lt_of_le hxy with heq | hlt
      · rw [initDist_apply, initDist_apply, heq]
      · exact (initDist_strictAnti_hammingNorm ⟨h0, h1⟩ hlt).le

private lemma card_hammingBall {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) :
    (Finset.univ.filter fun x : ι → ZMod 2 ↦ hammingNorm x ≤ e).card =
      ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i := by
  have hsplit : Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x ≤ e) =
      (Finset.range (e + 1)).biUnion
        (fun i ↦ Finset.univ.filter fun x : ι → ZMod 2 ↦ hammingNorm x = i) := by
    ext x; simp
  rw [hsplit, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ card_filter_hammingNorm i
  · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hij (hxi.symm.trans hxj)

private lemma card_cleanOutputStates {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι) :
    (Finset.univ.filter fun y : ι → ZMod 2 ↦ ∀ i ∈ K, y i = 0).card =
      2 ^ (Fintype.card ι - K.card) := by
  classical
  let e : {y : ι → ZMod 2 // ∀ i ∈ K, y i = 0} ≃ ({i : ι // i ∉ K} → ZMod 2) :=
    { toFun := fun y ⟨i, _⟩ ↦ y.1 i
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ K then 0 else f ⟨i, hi⟩,
          fun i hi ↦ by simp [hi]⟩
      left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ K
        · simp [hi, y.2 i hi]
        · simp [hi])
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  have hsub : (Finset.univ.filter fun y : ι → ZMod 2 ↦ ∀ i ∈ K, y i = 0).card =
      Fintype.card {y : ι → ZMod 2 // ∀ i ∈ K, y i = 0} :=
    (Fintype.card_subtype _).symm
  rw [hsub, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Under an `(e, K)`-purification permutation `σ` satisfying the tight space bound
`∑ i ≤ e, n.choose i = 2^(n - k)`, the acceptable input states coincide exactly with the
Hamming ball of radius `e`. -/
theorem acceptable_eq_hammingBall_of_tight_space_bound {ι : Type*} [Fintype ι]
    {K : Finset ι} {e : ℕ} {σ : Equiv.Perm (ι → ZMod 2)}
    (hpur : IsPurificationPerm K e σ)
    (htight : ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i =
      2 ^ (Fintype.card ι - K.card))
    (x : ι → ZMod 2) :
    (∀ i ∈ K, σ x i = 0) ↔ hammingNorm x ≤ e := by
  classical
  let B : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ hammingNorm y ≤ e
  let A : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ ∀ i ∈ K, σ y i = 0
  let V₀ : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ ∀ i ∈ K, y i = 0
  have hsub : B ⊆ A := fun y hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A] at hy ⊢
    exact (isPurificationPerm_def K e σ).mp hpur y hy
  have hA_card : A.card = V₀.card := by
    have himg : A.image σ = V₀ := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A, V₀]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ ⟨σ.symm z, by simpa using hz, by simp⟩⟩
    rw [← himg, Finset.card_image_of_injective _ σ.injective]
  have hB_eq_A : B = A := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_hammingBall, hA_card, card_cleanOutputStates, htight])
  have hx : x ∈ A ↔ x ∈ B := by rw [hB_eq_A]
  simpa [A, B] using hx

/-- Under the tight space bound and `p₀ ∈ (0, 1 / 2)`, every acceptable input state has strictly
higher `initDist p₀` probability than every unacceptable input state. -/
theorem acceptable_gt_unacceptable_of_tight_space_bound {ι : Type*} [Fintype ι]
    {K : Finset ι} {e : ℕ} {σ : Equiv.Perm (ι → ZMod 2)}
    (hpur : IsPurificationPerm K e σ)
    (htight : ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i =
      2 ^ (Fintype.card ι - K.card))
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo 0 (1 / 2)) {x y : ι → ZMod 2}
    (hx : ∀ i ∈ K, σ x i = 0) (hy : ∃ i ∈ K, σ y i ≠ 0) :
    initDist p₀ y < initDist p₀ x := by
  have hx_le : hammingNorm x ≤ e :=
    (acceptable_eq_hammingBall_of_tight_space_bound hpur htight x).mp hx
  have hy_gt : e < hammingNorm y := by
    by_contra hle; push Not at hle
    obtain ⟨i, hiK, hine⟩ := hy
    exact hine ((isPurificationPerm_def K e σ).mp hpur y hle i hiK)
  exact initDist_strictAnti_hammingNorm hp₀ (lt_of_le_of_lt hx_le hy_gt)

/-- Non-strict variant of `acceptable_gt_unacceptable_of_tight_space_bound` for
`p₀ ∈ [0, 1 / 2]`. -/
theorem acceptable_ge_unacceptable_of_tight_space_bound {ι : Type*} [Fintype ι]
    {K : Finset ι} {e : ℕ} {σ : Equiv.Perm (ι → ZMod 2)}
    (hpur : IsPurificationPerm K e σ)
    (htight : ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i =
      2 ^ (Fintype.card ι - K.card))
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 (1 / 2)) {x y : ι → ZMod 2}
    (hx : ∀ i ∈ K, σ x i = 0) (hy : ∃ i ∈ K, σ y i ≠ 0) :
    initDist p₀ y ≤ initDist p₀ x := by
  have hx_le : hammingNorm x ≤ e :=
    (acceptable_eq_hammingBall_of_tight_space_bound hpur htight x).mp hx
  have hy_gt : e < hammingNorm y := by
    by_contra hle; push Not at hle
    obtain ⟨i, hiK, hine⟩ := hy
    exact hine ((isPurificationPerm_def K e σ).mp hpur y hle i hiK)
  exact initDist_antitone_hammingNorm hp₀ (le_of_lt (lt_of_le_of_lt hx_le hy_gt))

/-- A square kernel `P : α → α → ℝ` is doubly stochastic if its entries are nonnegative and
every row and column sums to `1`. -/
def IsDoublyStochastic {α : Type*} [Fintype α] (P : α → α → ℝ) : Prop :=
  (∀ u v, 0 ≤ P u v) ∧ (∀ u, ∑ v : α, P u v = 1) ∧ (∀ v, ∑ u : α, P u v = 1)

theorem isDoublyStochastic_def {α : Type*} [Fintype α] (P : α → α → ℝ) :
    IsDoublyStochastic P ↔
      (∀ u v, 0 ≤ P u v) ∧ (∀ u, ∑ v : α, P u v = 1) ∧ (∀ v, ∑ u : α, P u v = 1) := by rfl

private lemma isDoublyStochastic_comp {α : Type*} [Fintype α] {P₁ P₂ : α → α → ℝ}
    (h₁ : IsDoublyStochastic P₁) (h₂ : IsDoublyStochastic P₂) :
    IsDoublyStochastic (fun u w ↦ ∑ v : α, P₁ u v * P₂ v w) := by
  refine ⟨fun u w ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (h₁.1 u v) (h₂.1 v w),
    fun u ↦ ?_, fun w ↦ ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h₂.2.1, mul_one, h₁.2.1]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h₁.2.2, one_mul, h₂.2.2]

private noncomputable def depolarizeKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) (pG : ℝ) (σ : Equiv.Perm (ι → ZMod 2)) (u v : ι → ZMod 2) : ℝ :=
  (if v = σ.symm u then 1 - pG else 0) +
    if u + v ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) else 0

private lemma sum_addLeft_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ v : ι → ZMod 2, f (u + v) = ∑ w : ι → ZMod 2, f w :=
  Equiv.sum_comp (Equiv.addLeft u) f

private lemma sum_addRight_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ u : ι → ZMod 2, f (u + v) = ∑ w : ι → ZMod 2, f w :=
  Equiv.sum_comp (Equiv.addRight v) f

private lemma depolarizeStep_eq_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) (pG : ℝ) (σ : Equiv.Perm (ι → ZMod 2)) (μ : (ι → ZMod 2) → ℝ)
    (u : ι → ZMod 2) :
    depolarizeStep Q pG μ σ u = ∑ v : ι → ZMod 2, depolarizeKernel Q pG σ u v * μ v := by
  simp only [depolarizeStep_apply, depolarizeKernel, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  have hinj : ∀ v : ι → ZMod 2,
      (if u + v ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) * μ v else 0) =
      (if u + v ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) * μ (u + (u + v)) else 0) := by
    intro v
    have huv : u + (u + v) = v := by
      ext i; simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [huv]
  simp_rw [hinj]
  rw [sum_addLeft_eq_self u (fun w ↦ if w ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) * μ (u + w)
    else 0)]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

private lemma isDoublyStochastic_depolarizeKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) {pG : ℝ} (hpG : pG ∈ Set.Icc 0 1) (σ : Equiv.Perm (ι → ZMod 2)) :
    IsDoublyStochastic (depolarizeKernel Q pG σ) := by
  have h2pos : (0 : ℝ) < 2 ^ Q.card := by positivity
  refine ⟨fun u v ↦ add_nonneg
      (by split_ifs; exacts [sub_nonneg.mpr hpG.2, le_rfl])
      (by split_ifs; exacts [div_nonneg hpG.1 h2pos.le, le_rfl]),
    fun u ↦ ?_, fun v ↦ ?_⟩
  · simp only [depolarizeKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [sum_addLeft_eq_self u (fun w ↦ if w ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      card_suppSub, nsmul_eq_mul]
    push_cast; rw [mul_div_cancel₀ _ h2pos.ne']; ring
  · simp only [depolarizeKernel, Finset.sum_add_distrib, Equiv.eq_symm_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [sum_addRight_eq_self v (fun w ↦ if w ∈ suppSub Q then pG / (2 ^ Q.card : ℝ) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      card_suppSub, nsmul_eq_mul]
    push_cast; rw [mul_div_cancel₀ _ h2pos.ne']; ring

/-- Every noisy circuit execution `evalNoisyOps ops pI pC pT` with `pI, pC, pT ∈ [0, 1]` is
given by a doubly-stochastic transition kernel. -/
theorem exists_doublyStochastic_evalNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {pI pC pT : ℝ}
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    ∃ P : (ι → ZMod 2) → (ι → ZMod 2) → ℝ, IsDoublyStochastic P ∧
      ∀ (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2),
        evalNoisyOps ops pI pC pT μ x = ∑ y : ι → ZMod 2, P x y * μ y := by
  induction ops with
  | nil =>
    refine ⟨fun x y ↦ if y = x then 1 else 0,
      ⟨fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, fun x ↦ by simp,
       fun y ↦ by simp⟩,
      fun μ x ↦ by simp⟩
  | cons op ops ih =>
    obtain ⟨P_tail, hP_tail, heval⟩ := ih
    have hpG : op.errorProb pI pC pT ∈ Set.Icc 0 1 := by
      cases op with | idle _ => exact hpI | gate g => cases g <;> assumption
    let P_head := depolarizeKernel op.support (op.errorProb pI pC pT) op.perm
    have hP_head := isDoublyStochastic_depolarizeKernel op.support hpG op.perm
    refine ⟨fun x y ↦ ∑ z : ι → ZMod 2, P_tail x z * P_head z y,
      isDoublyStochastic_comp hP_tail hP_head, fun μ x ↦ ?_⟩
    rw [evalNoisyOps_cons, heval]
    have hstep : ∀ z, noisyOpStep op pI pC pT μ z = ∑ y : ι → ZMod 2, P_head z y * μ y :=
      fun z ↦ by rw [noisyOpStep_apply, depolarizeStep_eq_kernel]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- Any doubly-stochastic averaging operator cannot increase the probability mass on a subset `A`
on which the input distribution dominates every state outside `A`. -/
theorem doublyStochastic_worsens_acceptance {α : Type*} [Fintype α]
    (A : Finset α) {P : α → α → ℝ} (hP : IsDoublyStochastic P)
    {μ : α → ℝ} (hdom : ∀ a ∈ A, ∀ b ∉ A, μ b ≤ μ a) :
    ∑ u ∈ A, (∑ v : α, P u v * μ v) ≤ ∑ u ∈ A, μ u := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨hnonneg, hrow, hcol⟩ := hP
  set c : ℝ := A.inf' hA μ
  have hc_in : ∀ v ∈ A, c ≤ μ v := fun v hv ↦ Finset.inf'_le μ hv
  have hc_out : ∀ v ∉ A, μ v ≤ c := fun v hv ↦ Finset.le_inf' hA μ fun a ha ↦ hdom a ha v hv
  have hsplit_lhs : ∑ u ∈ A, (∑ v : α, P u v * μ v) =
      ∑ v ∈ A, (∑ u ∈ A, P u v) * μ v + ∑ v ∈ Aᶜ, (∑ u ∈ A, P u v) * μ v := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_add_sum_compl A]
  have hsplit_rhs : ∑ u ∈ A, μ u =
      ∑ v ∈ A, (∑ u ∈ A, P u v) * μ v + ∑ v ∈ A, (∑ u ∈ Aᶜ, P u v) * μ v := by
    have h1 : ∑ v ∈ A, μ v = ∑ v ∈ A, (∑ u : α, P u v) * μ v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hcol v, one_mul]
    have h2 : ∀ v : α, ∑ u : α, P u v = ∑ u ∈ A, P u v + ∑ u ∈ Aᶜ, P u v := fun v ↦ by
      rw [Finset.sum_add_sum_compl]
    simp_rw [h1, h2, add_mul, Finset.sum_add_distrib]
  have hle_out : ∑ v ∈ Aᶜ, (∑ u ∈ A, P u v) * μ v ≤
      ∑ v ∈ Aᶜ, (∑ u ∈ A, P u v) * c := by
    refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
      (hc_out v (Finset.mem_compl.mp hv)) (Finset.sum_nonneg fun u _ ↦ hnonneg u v)
  have hge_in : ∑ v ∈ A, (∑ u ∈ Aᶜ, P u v) * c ≤
      ∑ v ∈ A, (∑ u ∈ Aᶜ, P u v) * μ v := by
    refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
      (hc_in v hv) (Finset.sum_nonneg fun u _ ↦ hnonneg u v)
  have heq_cross : ∑ v ∈ Aᶜ, (∑ u ∈ A, P u v) * c = ∑ v ∈ A, (∑ u ∈ Aᶜ, P u v) * c := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 1
    rw [Finset.sum_comm]
    have hl : ∑ u ∈ A, ∑ v ∈ Aᶜ, P u v = (A.card : ℝ) - ∑ u ∈ A, ∑ v ∈ A, P u v := by
      have : ∀ u : α, ∑ v ∈ Aᶜ, P u v = 1 - ∑ v ∈ A, P u v := fun u ↦ by
        have := hrow u; rw [← Finset.sum_add_sum_compl A] at this; linarith
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hr : ∑ v ∈ A, ∑ u ∈ Aᶜ, P u v = (A.card : ℝ) - ∑ v ∈ A, ∑ u ∈ A, P u v := by
      have : ∀ v : α, ∑ u ∈ Aᶜ, P u v = 1 - ∑ u ∈ A, P u v := fun v ↦ by
        have := hcol v; rw [← Finset.sum_add_sum_compl A] at this; linarith
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hl, hr, Finset.sum_comm (s := A) (t := A)]
  linarith

/-- For any operation sequence `ops` realizing an `(e, K)`-purification permutation with tight
space bound `∑ i ≤ e, n.choose i = 2^(n - k)`, at `p₀ ∈ [0, 1/2]` and `pI, pC, pT ∈ [0, 1]`,
noisy execution cannot increase the clean-output acceptance probability compared to noiseless
execution. -/
theorem evalNoisyOps_worsens_acceptance_of_tight_space_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (e : ℕ) (ops : List (NoisyOp ι))
    (hpur : IsPurificationPerm K e (opsPerm ops))
    (htight : ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i =
      2 ^ (Fintype.card ι - K.card))
    {p₀ pI pC pT : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 (1 / 2))
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    ∑ y : ι → ZMod 2 with ∀ i ∈ K, y i = 0,
        evalNoisyOps ops pI pC pT (initDist p₀) y ≤
      ∑ y : ι → ZMod 2 with ∀ i ∈ K, y i = 0,
        evalNoisyOps ops 0 0 0 (initDist p₀) y := by
  classical
  obtain ⟨P, hP, heval⟩ := exists_doublyStochastic_evalNoisyOps ops hpI hpC hpT
  let M : (ι → ZMod 2) → (ι → ZMod 2) → ℝ := fun u v ↦ P u ((opsPerm ops).symm v)
  have hM : IsDoublyStochastic M := by
    refine ⟨fun u v ↦ hP.1 u _, fun u ↦ ?_, fun v ↦ hP.2.2 _⟩
    simpa [M] using (Equiv.sum_comp (opsPerm ops).symm (P u)).trans (hP.2.1 u)
  let V₀ : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ ∀ i ∈ K, y i = 0
  let ν₀ : (ι → ZMod 2) → ℝ := fun y ↦ initDist p₀ ((opsPerm ops).symm y)
  have hdom : ∀ a ∈ V₀, ∀ b ∉ V₀, ν₀ b ≤ ν₀ a := by
    intro a ha b hb
    simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    push Not at hb
    refine acceptable_ge_unacceptable_of_tight_space_bound hpur htight hp₀ ?_ ?_
    · simpa using ha
    · obtain ⟨i, hiK, hbi⟩ := hb
      exact ⟨i, hiK, by simpa using hbi⟩
  have hmain := doublyStochastic_worsens_acceptance V₀ hM hdom
  have hlhs : ∑ y ∈ V₀, evalNoisyOps ops pI pC pT (initDist p₀) y =
      ∑ u ∈ V₀, ∑ v : ι → ZMod 2, M u v * ν₀ v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [heval]
    exact (Equiv.sum_comp (opsPerm ops).symm (fun z ↦ P u z * initDist p₀ z)).symm
  have hrhs : ∑ y ∈ V₀, evalNoisyOps ops 0 0 0 (initDist p₀) y = ∑ u ∈ V₀, ν₀ u :=
    Finset.sum_congr rfl fun u _ ↦ evalNoisyOps_zero ops (initDist p₀) u
  have hV₀_eq : (Finset.univ.filter fun y : ι → ZMod 2 ↦ ∀ i ∈ K, y i = 0) = V₀ := by
    ext y; simp [V₀]
  rw [hV₀_eq, hlhs, hrhs]
  exact hmain

/-- When `K.card = 1` (single output qubit `k = 1`), any tight `(n, 1, e)` purification circuit
satisfies `pOut K ops p₀ 0 0 0 ≤ pOut K ops p₀ pI pC pT` for `p₀ ∈ [0, 1/2]` and
`pI, pC, pT ∈ [0, 1]`. -/
theorem pOut_ge_perfect_of_tight_space_bound_card_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Finset ι} (hK : K.card = 1) (e : ℕ) (ops : List (NoisyOp ι))
    (hpur : IsPurificationPerm K e (opsPerm ops))
    (htight : ∑ i ∈ Finset.range (e + 1), (Fintype.card ι).choose i =
      2 ^ (Fintype.card ι - K.card))
    {p₀ pI pC pT : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 (1 / 2))
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    pOut K ops p₀ 0 0 0 ≤ pOut K ops p₀ pI pC pT := by
  classical
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hK
  have hpOut_eq : ∀ (a b c : ℝ),
      pOut {q} ops p₀ a b c =
        1 - ∑ y : ι → ZMod 2 with ∀ i ∈ ({q} : Finset ι), y i = 0,
          evalNoisyOps ops a b c (initDist p₀) y := by
    intro a b c
    rw [pOut_def, Finset.card_singleton, Nat.cast_one, div_one]
    have hwt : ∀ y : ι → ZMod 2,
        evalNoisyOps ops a b c (initDist p₀) y * (outputErrorWeight {q} y : ℝ) =
          if y q = 0 then 0 else evalNoisyOps ops a b c (initDist p₀) y := fun y ↦ by
      rw [outputErrorWeight_def, Finset.card_filter]
      by_cases hyq : y q = 0 <;> simp [hyq]
    simp_rw [hwt]
    have htot := sum_evalNoisyOps_initDist ops p₀ a b c
    let V₀ : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ ∀ i ∈ ({q} : Finset ι), y i = 0
    have hsplit : ∑ y : ι → ZMod 2, evalNoisyOps ops a b c (initDist p₀) y =
        (∑ y ∈ V₀, evalNoisyOps ops a b c (initDist p₀) y) +
          ∑ y ∈ V₀ᶜ, evalNoisyOps ops a b c (initDist p₀) y := by
      rw [Finset.sum_add_sum_compl V₀]
    have hcompl :
        (∑ y : ι → ZMod 2,
          if y q = 0 then 0 else evalNoisyOps ops a b c (initDist p₀) y) =
        ∑ y ∈ V₀ᶜ, evalNoisyOps ops a b c (initDist p₀) y := by
      rw [← Finset.sum_add_sum_compl V₀]
      have hz : ∑ y ∈ V₀, (if y q = 0 then 0 else evalNoisyOps ops a b c (initDist p₀) y) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          simp only [V₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq,
            true_and] at hy
          simp [hy]
      have hc : ∑ y ∈ V₀ᶜ, (if y q = 0 then 0 else evalNoisyOps ops a b c (initDist p₀) y) =
          ∑ y ∈ V₀ᶜ, evalNoisyOps ops a b c (initDist p₀) y :=
        Finset.sum_congr rfl fun y hy ↦ by
          simp only [V₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_singleton, forall_eq, true_and] at hy
          simp [hy]
      rw [hz, zero_add, hc]
    have hV₀_eq :
        (Finset.univ.filter fun y : ι → ZMod 2 ↦ ∀ i ∈ ({q} : Finset ι), y i = 0) = V₀ := by
      ext y; simp [V₀]
    rw [hcompl, hV₀_eq]; linarith
  rw [hpOut_eq 0 0 0, hpOut_eq pI pC pT]
  linarith [evalNoisyOps_worsens_acceptance_of_tight_space_bound {q} e ops hpur htight hp₀ hpI hpC
    hpT]

end Papers.arxiv_2209_05391
