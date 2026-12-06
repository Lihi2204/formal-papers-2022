module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08851.LinearDirichlet

/-!
# Discrete Mittag-Leffler Step Recurrence and Section 3 Sharpness Witnesses

This module establishes the integer-argument step recurrence and continuity in the spectral
parameter for `Real.discreteDeltaML` together with two compiling counterexamples for the Section 3
hypotheses of Cabada, Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`,
`main.tex`) under standard Lean axioms:

1. **Integer-step recurrence**: `discreteDeltaML_succ_eq` expresses
   `e_{υ - μ, υ}(lam, n + 1)` recursively in terms of `e_{υ - μ, υ}(lam, 0), ...,
   e_{υ - μ, υ}(lam, n)` whenever `0 < υ`, `μ ≤ υ`, and `|lam| < 1`.
2. **Denominator-vanishing counterexample**: `exists_counterexample_implicitDirichlet_denom_zero`
   exhibits `υ = 19 / 10`, `μ = 1 / 10`, `b = 2`, and `α ∈ [-9 / 10, 0]` with `|α| < 1` and
   `e_{υ - μ, υ}(α, b + 2) = 0` for which every stated hypothesis of Corollary `\ref{Cor-1}` holds
   yet `\eqref{LDE NL}`--`\eqref{e-Dirichlet}` has no solution.
3. **Unshifted non-triviality counterexample**:
   `exists_counterexample_nontrivial_unshifted_f_zero` exhibits parameters and data satisfying all
   hypotheses of Theorem `\ref{KZ 1}`, Theorem `\ref{LS 1}`, and Corollary `\ref{Cor-1}` together
   with the unshifted condition `∃ t ∈ Finset.range (b + 2), f (t : ℝ) 0 ≠ 0`, while every solution
   vanishes identically on `dirichletDomain υ b`.

## Main declarations

* `discreteDeltaML_succ_eq`: step recurrence for `Real.discreteDeltaML (υ - μ) υ lam` at positive
  integer arguments.
* `exists_counterexample_implicitDirichlet_denom_zero`: counterexample showing that `|α| < 1` does
  not prevent `e_{υ - μ, υ}(α, b + 2) = 0` and unsolvability of the nonlinear Dirichlet problem.
* `exists_counterexample_nontrivial_unshifted_f_zero`: counterexample showing that unshifted
  `f(t, 0) ≠ 0` for `t ∈ {0, ..., b + 1}` does not force non-triviality of solutions on
  `dirichletDomain υ b`.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 1, Definition 7 (`main.tex:276--284`) and Section 2 Theorem (`main.tex:432--435`):
    `discreteDeltaML_succ_eq`.
  - Section 3 (Theorem `\ref{KZ 1}`, Theorem `\ref{LS 1}`, Corollary `\ref{Cor-1}`):
    `exists_counterexample_implicitDirichlet_denom_zero`,
    `exists_counterexample_nontrivial_unshifted_f_zero`.

## Formalization notes

* In Section 3 (`main.tex:480--484, 539--546, 564--568`, `arXiv:2212.08851v1`), Theorem
  `\ref{KZ 1}`, Theorem `\ref{LS 1}`, and Corollary `\ref{Cor-1}` omit `e_{υ - μ, υ}(α, b + 2) ≠ 0`
  (witnessed by `exists_counterexample_implicitDirichlet_denom_zero`).
* In Section 3 (`main.tex:483, 545, 567`, `arXiv:2212.08851v1`), Theorem `\ref{KZ 1}`, Theorem
  `\ref{LS 1}`, and Corollary `\ref{Cor-1}` state the non-triviality hypothesis with unshifted
  `f(t, 0) ≠ 0` for `t ∈ I` rather than `f(t + υ - 1, 0) ≠ 0` (witnessed by
  `exists_counterexample_nontrivial_unshifted_f_zero`).
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section DiscreteDeltaMLRecurrence

private lemma multichoose_succ (x : ℝ) (k : ℕ) :
    Ring.multichoose x (k + 1) = Ring.multichoose x k * (x + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x k
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x (k + 1)
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h0 h1
  rw [ascPochhammer_succ_eval, ← h0, Nat.factorial_succ, Nat.cast_mul] at h1
  have hfac : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : ((k + 1 : ℕ) : ℝ) * Ring.multichoose x (k + 1) =
      Ring.multichoose x k * (x + (k : ℝ)) := by
    apply mul_left_cancel₀ hfac
    linear_combination h1
  exact eq_div_of_mul_eq hk1 (by linarith)

/-- Step recurrence for `Real.discreteDeltaML (υ - μ) υ lam` at positive integer arguments
whenever `0 < υ`, `μ ≤ υ`, and `|lam| < 1`. -/
theorem discreteDeltaML_succ_eq {υ μ lam : ℝ} (hυ : 0 < υ) (hμυ : μ ≤ υ) (hlam : |lam| < 1)
    (n : ℕ) :
    Real.discreteDeltaML (υ - μ) υ lam ((n + 1 : ℕ) : ℝ) =
      -(1 - lam)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
          Real.discreteDeltaML (υ - μ) υ lam ((n - j : ℕ) : ℝ) := by
  have hrec := Real.sum_sub_mul_discreteDeltaML_eq hυ hμυ hlam (n + 1)
  have hne_n : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_n), show n + 1 + 1 = (n + 1) + 1 by rfl,
    Finset.sum_range_succ', Nat.sub_zero, Ring.multichoose_zero_right,
    Ring.multichoose_zero_right] at hrec
  have hsub : ∀ j ∈ Finset.range (n + 1), n + 1 - (j + 1) = n - j := fun _ _ ↦ by omega
  have hcongr : ∑ j ∈ Finset.range (n + 1),
      (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
        Real.discreteDeltaML (υ - μ) υ lam ((n + 1 - (j + 1) : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
          Real.discreteDeltaML (υ - μ) υ lam ((n - j : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hsub j hj]
  rw [hcongr] at hrec
  have h1lam : 1 - lam ≠ 0 := by
    have hlt := (abs_lt.mp hlam).2
    linarith
  have hmul : (1 - lam) * Real.discreteDeltaML (υ - μ) υ lam ((n + 1 : ℕ) : ℝ) =
      -(∑ j ∈ Finset.range (n + 1),
        (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
          Real.discreteDeltaML (υ - μ) υ lam ((n - j : ℕ) : ℝ)) := by
    linarith
  calc Real.discreteDeltaML (υ - μ) υ lam ((n + 1 : ℕ) : ℝ)
      = (1 - lam)⁻¹ * ((1 - lam) * Real.discreteDeltaML (υ - μ) υ lam ((n + 1 : ℕ) : ℝ)) := by
        rw [inv_mul_cancel_left₀ h1lam]
    _ = -(1 - lam)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
          Real.discreteDeltaML (υ - μ) υ lam ((n - j : ℕ) : ℝ) := by
        rw [hmul]
        ring

private lemma continuousOn_sum_finset {S : Finset ℕ} {s : Set ℝ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ j ∈ S, ContinuousOn (F j) s) :
    ContinuousOn (fun x : ℝ ↦ ∑ j ∈ S, F j x) s := by
  classical
  revert hF
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | @insert j S' hj ih =>
    intro hF
    have hcongr : (fun x : ℝ ↦ ∑ k ∈ insert j S', F k x) =
        fun x : ℝ ↦ F j x + ∑ k ∈ S', F k x := by
      ext x
      exact Finset.sum_insert hj
    rw [hcongr]
    exact (hF j (Finset.mem_insert_self j S')).add
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

private lemma continuousOn_discreteDeltaML_Icc {υ μ r : ℝ} (hυ : 0 < υ) (hμυ : μ ≤ υ)
    (hr : r < 1) :
    ∀ n : ℕ, ContinuousOn (fun lam : ℝ ↦ Real.discreteDeltaML (υ - μ) υ lam (n : ℝ))
      (Set.Icc (-r) r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlam_abs : ∀ lam ∈ Set.Icc (-r) r, |lam| < 1 := fun lam hlam ↦
      abs_lt.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    have h1lam_ne : ∀ lam ∈ Set.Icc (-r) r, (1 - lam) ≠ 0 := fun lam hlam ↦ by
      linarith [(abs_lt.mp (hlam_abs lam hlam)).2]
    have hinv_cont : ContinuousOn (fun lam : ℝ ↦ (1 - lam)⁻¹) (Set.Icc (-r) r) :=
      (continuousOn_const.sub continuousOn_id).inv₀ h1lam_ne
    cases n with
    | zero =>
      refine hinv_cont.congr fun lam hlam ↦ ?_
      rw [Nat.cast_zero, Real.discreteDeltaML_at_zero (sub_nonneg.mpr hμυ) hυ (hlam_abs lam hlam)]
    | succ m =>
      let g : ℝ → ℝ := fun lam ↦ -(1 - lam)⁻¹ * ∑ j ∈ Finset.range (m + 1),
        (Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1)) *
          Real.discreteDeltaML (υ - μ) υ lam ((m - j : ℕ) : ℝ)
      have hg_cont : ContinuousOn g (Set.Icc (-r) r) := by
        refine hinv_cont.neg.mul (continuousOn_sum_finset fun j hj ↦ ?_)
        have hjlt : j < m + 1 := Finset.mem_range.mp hj
        have hcoeff : ContinuousOn
            (fun lam : ℝ ↦ Ring.multichoose (-υ) (j + 1) - lam * Ring.multichoose (-μ) (j + 1))
            (Set.Icc (-r) r) :=
          continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
        exact hcoeff.mul (ih (m - j) (by omega))
      refine hg_cont.congr fun lam hlam ↦ ?_
      exact discreteDeltaML_succ_eq hυ hμυ (hlam_abs lam hlam) m

end DiscreteDeltaMLRecurrence

section SourceDiscrepancyWitnesses

open Topology

/-- For `υ = 19 / 10`, `μ = 1 / 10`, and `b = 2`, there exists `α` with `|α| < 1` and
`e_{υ - μ, υ}(α, b + 2) = 0` such that `f(s, r) = if s = 19 / 10 + 2 then 1 else 0`, `g ≡ 1`, and
`ψ ≡ 1` satisfy continuity, cobounded decay `f(t + υ - 1, r) / r → 0`, nonnegativity and
monotonicity of `ψ`, growth bound `|f(t + υ - 1, r)| ≤ g(t + υ - 1) ψ(|r|)`, divergence
`L / ψ L → +∞`, and `f(3 + υ - 1, 0) = 1 ≠ 0`, while `IsNonlinearImplicitDirichletSol υ μ α b f`
admits no solution. -/
theorem exists_counterexample_implicitDirichlet_denom_zero :
    let υ : ℝ := 19 / 10
    let μ : ℝ := 1 / 10
    let b : ℕ := 2
    let f : ℝ → ℝ → ℝ := fun s _ ↦ if s = υ + 2 then 1 else 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ := fun _ ↦ 1
    ∃ α : ℝ,
      1 < υ ∧ υ < 2 ∧ 0 < μ ∧ μ < 1 ∧ |α| < 1 ∧
      Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) = 0 ∧
      (∀ s ∈ interiorGrid υ b, Continuous (f s)) ∧
      (∀ t ∈ Finset.range (b + 2),
        Filter.Tendsto (fun r : ℝ ↦ f ((t : ℝ) + υ - 1) r / r)
          (Bornology.cobounded ℝ) (𝓝 (0 : ℝ))) ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) ∧ MonotoneOn ψ (Set.Ici (0 : ℝ)) ∧
      (∀ s ∈ dirichletDomain υ b, 0 ≤ g s) ∧
      (∀ t ∈ Finset.range (b + 2), ∀ r : ℝ,
        |f ((t : ℝ) + υ - 1) r| ≤ g ((t : ℝ) + υ - 1) * ψ |r|) ∧
      Filter.Tendsto (fun L : ℝ ↦ L / ψ L) Filter.atTop Filter.atTop ∧
      (∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) ∧
      ¬ ∃ y : ℝ → ℝ, IsNonlinearImplicitDirichletSol υ μ α b f y := by
  intro υ μ b f g ψ
  have hυ0 : 0 < υ := by norm_num [υ]
  have hυ1 : 1 < υ := by norm_num [υ]
  have hυ2 : υ < 2 := by norm_num [υ]
  have hμ0 : 0 < μ := by norm_num [μ]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hμυ : μ ≤ υ := by norm_num [μ, υ]
  have hmc1 : ∀ x : ℝ, Ring.multichoose x 1 = x := Ring.multichoose_one_right
  have hmc2 : ∀ x : ℝ, Ring.multichoose x 2 = x * (x + 1) / 2 := fun x ↦ by
    rw [multichoose_succ x 1, hmc1]
    norm_num
  have hmc3 : ∀ x : ℝ, Ring.multichoose x 3 = x * (x + 1) * (x + 2) / 6 := fun x ↦ by
    rw [multichoose_succ x 2, hmc2]
    ring
  have hmc4 : ∀ x : ℝ, Ring.multichoose x 4 = x * (x + 1) * (x + 2) * (x + 3) / 24 := fun x ↦ by
    rw [multichoose_succ x 3, hmc3]
    ring
  have eval4 : ∀ {lam : ℝ}, |lam| < 1 →
      Real.discreteDeltaML (υ - μ) υ lam 4 =
        let e0 := (1 - lam)⁻¹
        let e1 := -(1 - lam)⁻¹ * ((-υ - lam * -μ) * e0)
        let e2 := -(1 - lam)⁻¹ *
          ((-υ - lam * -μ) * e1 +
            (Ring.multichoose (-υ) 2 - lam * Ring.multichoose (-μ) 2) * e0)
        let e3 := -(1 - lam)⁻¹ *
          ((-υ - lam * -μ) * e2 +
            (Ring.multichoose (-υ) 2 - lam * Ring.multichoose (-μ) 2) * e1 +
            (Ring.multichoose (-υ) 3 - lam * Ring.multichoose (-μ) 3) * e0)
        (-(1 - lam)⁻¹ *
          ((-υ - lam * -μ) * e3 +
            (Ring.multichoose (-υ) 2 - lam * Ring.multichoose (-μ) 2) * e2 +
            (Ring.multichoose (-υ) 3 - lam * Ring.multichoose (-μ) 3) * e1 +
            (Ring.multichoose (-υ) 4 - lam * Ring.multichoose (-μ) 4) * e0)) := by
    intro lam hlam
    have he0 : Real.discreteDeltaML (υ - μ) υ lam 0 = (1 - lam)⁻¹ :=
      Real.discreteDeltaML_at_zero (sub_nonneg.mpr hμυ) hυ0 hlam
    have he1 : Real.discreteDeltaML (υ - μ) υ lam 1 =
        -(1 - lam)⁻¹ * ((-υ - lam * -μ) * (1 - lam)⁻¹) := by
      have h1 := discreteDeltaML_succ_eq hυ0 hμυ hlam 0
      rw [Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero,
        show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, hmc1, hmc1, he0] at h1
      exact h1
    have he2 : Real.discreteDeltaML (υ - μ) υ lam 2 =
        -(1 - lam)⁻¹ *
          ((-υ - lam * -μ) * (-(1 - lam)⁻¹ * ((-υ - lam * -μ) * (1 - lam)⁻¹)) +
            (Ring.multichoose (-υ) 2 - lam * Ring.multichoose (-μ) 2) * (1 - lam)⁻¹) := by
      have h2 := discreteDeltaML_succ_eq hυ0 hμυ hlam 1
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero,
        Nat.cast_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, show (1 + 1 : ℕ) = 2 by rfl,
        hmc1, hmc1, he1, he0] at h2
      exact h2
    have he3 : Real.discreteDeltaML (υ - μ) υ lam 3 =
        -(1 - lam)⁻¹ *
          ((-υ - lam * -μ) * Real.discreteDeltaML (υ - μ) υ lam 2 +
            (Ring.multichoose (-υ) 2 - lam * Ring.multichoose (-μ) 2) *
              (-(1 - lam)⁻¹ * ((-υ - lam * -μ) * (1 - lam)⁻¹)) +
            (Ring.multichoose (-υ) 3 - lam * Ring.multichoose (-μ) 3) * (1 - lam)⁻¹) := by
      have h3 := discreteDeltaML_succ_eq hυ0 hμυ hlam 2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
        Nat.sub_self, Nat.cast_zero, show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num,
        show (1 + 1 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl, hmc1, hmc1, he1, he0] at h3
      rw [h3]
    have h4 := discreteDeltaML_succ_eq hυ0 hμυ hlam 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero,
      show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.cast_one,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num, show (1 + 1 : ℕ) = 2 by rfl,
      show (2 + 1 : ℕ) = 3 by rfl, show (3 + 1 : ℕ) = 4 by rfl, hmc1, hmc1] at h4
    rw [h4, he3, he2, he1, he0]
  have hval_zero : Real.discreteDeltaML (υ - μ) υ 0 ((b + 2 : ℕ) : ℝ) = 350987 / 80000 := by
    rw [show ((b + 2 : ℕ) : ℝ) = 4 by norm_num [b], eval4 (by norm_num)]
    rw [hmc2, hmc2, hmc3, hmc3, hmc4, hmc4]
    norm_num [υ, μ]
  have hval_neg : Real.discreteDeltaML (υ - μ) υ (-9 / 10) ((b + 2 : ℕ) : ℝ) =
      -220167373 / 19808792000 := by
    rw [show ((b + 2 : ℕ) : ℝ) = 4 by norm_num [b], eval4 (by norm_num)]
    rw [hmc2, hmc2, hmc3, hmc3, hmc4, hmc4]
    norm_num [υ, μ]
  have hcont : ContinuousOn (fun lam : ℝ ↦ Real.discreteDeltaML (υ - μ) υ lam ((b + 2 : ℕ) : ℝ))
      (Set.Icc (-9 / 10 : ℝ) 0) := by
    have hr := continuousOn_discreteDeltaML_Icc (υ := υ) (μ := μ) (r := (9 / 10 : ℝ))
      hυ0 hμυ (by norm_num) (b + 2)
    have hsub : Set.Icc (-9 / 10 : ℝ) 0 ⊆ Set.Icc (-(9 / 10 : ℝ)) (9 / 10 : ℝ) :=
      Set.Icc_subset_Icc (by norm_num) (by norm_num)
    exact hr.mono hsub
  have h0_mem : (0 : ℝ) ∈ Set.Icc
      (Real.discreteDeltaML (υ - μ) υ (-9 / 10) ((b + 2 : ℕ) : ℝ))
      (Real.discreteDeltaML (υ - μ) υ 0 ((b + 2 : ℕ) : ℝ)) := by
    rw [hval_neg, hval_zero]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨α, hα_mem, hdenom0⟩ :=
    intermediate_value_Icc (by norm_num : (-9 / 10 : ℝ) ≤ 0) hcont h0_mem
  dsimp only at hdenom0
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
  have h1α : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  refine ⟨α, hυ1, hυ2, hμ0, hμ1, hα, hdenom0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    exact continuous_const
  · intro t ht
    have ht_lt : t < 4 := Finset.mem_range.mp ht
    interval_cases t
    · have hcongr : (fun r : ℝ ↦ f ((0 : ℕ) + υ - 1) r / r) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext r; dsimp only [f, υ]
        rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), zero_div]
      rw [hcongr]
      exact tendsto_const_nhds
    · have hcongr : (fun r : ℝ ↦ f ((1 : ℕ) + υ - 1) r / r) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext r; dsimp only [f, υ]
        rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), zero_div]
      rw [hcongr]
      exact tendsto_const_nhds
    · have hcongr : (fun r : ℝ ↦ f ((2 : ℕ) + υ - 1) r / r) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext r; dsimp only [f, υ]
        rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), zero_div]
      rw [hcongr]
      exact tendsto_const_nhds
    · have hcongr : (fun r : ℝ ↦ f ((3 : ℕ) + υ - 1) r / r) = fun r : ℝ ↦ (1 : ℝ) / r := by
        ext r; dsimp only [f, υ]
        rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; norm_num at h)]
      rw [hcongr, (Filter.hasBasis_cobounded_norm.tendsto_iff Metric.nhds_basis_ball)]
      intro ε hε
      refine ⟨ε⁻¹ + 1, trivial, fun r hr ↦ ?_⟩
      change ε⁻¹ + 1 ≤ ‖r‖ at hr
      rw [Real.norm_eq_abs] at hr
      have hr_pos : 0 < |r| := by linarith [inv_pos.mpr hε]
      have hlt : |r|⁻¹ < ε := (inv_lt_comm₀ hr_pos hε).mpr (by linarith)
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, one_div, abs_inv] using hlt
  · intro _ _
    norm_num [ψ]
  · intro _ _ _ _ _
    norm_num [ψ]
  · intro _ _
    norm_num [g]
  · intro t _ r
    dsimp only [f, g, ψ]
    split_ifs <;> norm_num
  · exact Filter.tendsto_id.congr fun L ↦ (div_one L).symm
  · refine ⟨3, by norm_num [b], ?_⟩
    dsimp only [f, υ]
    rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; norm_num at h)]
    norm_num
  · rintro ⟨y, hsol⟩
    rw [isNonlinearImplicitDirichletSol_iff] at hsol
    have hivp := linearImplicit_ivp_eq hυ1 hυ2 hμ0 hμ1 hα (b + 2)
      (h := fun s ↦ f s (y s)) hsol.1 (b + 3) (by omega)
    dsimp only at hivp
    have ht_eq : υ - 2 + ((b + 3 : ℕ) : ℝ) = υ + (b : ℝ) + 1 := by
      push_cast
      ring
    have harg : υ + (b : ℝ) + 1 - υ + 1 = ((b + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [ht_eq, hsol.2.1, hsol.2.2, mul_zero, zero_add, harg, hdenom0, mul_zero, zero_mul,
      zero_sub] at hivp
    have hray : raySum (υ - 1) (υ + (b : ℝ) + 1)
        (fun s ↦ Real.discreteDeltaML (υ - μ) υ α ((υ + (b : ℝ) + 1) - s - 1) * f s (y s)) =
        (1 - α)⁻¹ := by
      rw [show υ + (b : ℝ) + 1 = (υ - 1) + ((b + 2 : ℕ) : ℝ) by push_cast; ring,
        raySum_add_natCast, show b + 2 + 1 = 5 by norm_num [b]]
      have hterm : ∀ k ∈ Finset.range 5,
          Real.discreteDeltaML (υ - μ) υ α
            ((υ - 1) + ((b + 2 : ℕ) : ℝ) - ((υ - 1) + (k : ℝ)) - 1) *
            f ((υ - 1) + (k : ℝ)) (y ((υ - 1) + (k : ℝ))) =
          if k = 3 then (1 - α)⁻¹ else 0 := by
        intro k hk
        have hklt : k < 5 := Finset.mem_range.mp hk
        interval_cases k
        · dsimp only [f, υ, b]
          rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
        · dsimp only [f, υ, b]
          rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
        · dsimp only [f, υ, b]
          rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
        · dsimp only [f, υ, b]
          rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; norm_num at h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
            show (19 / 10 - 1 : ℝ) + ((2 + 2 : ℕ) : ℝ) -
              ((19 / 10 - 1) + ((3 : ℕ) : ℝ)) - 1 = 0 by norm_num]
          exact Real.discreteDeltaML_at_zero (sub_nonneg.mpr hμυ) hυ0 hα
        · dsimp only [f, υ, b]
          rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; norm_num at h), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    rw [hray] at hivp
    exact inv_ne_zero h1α (by linarith)

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 0`, `b = 0`, `f(s, r) = if s = 0 then 1 else 0`, `g ≡ 1`,
`ψ ≡ 1`, `m = 0`, and `L = 3`, all standing parameter, nonvanishing-denominator, continuity,
cobounded-slope, growth-bound, threshold, and sublinear-divergence hypotheses hold together with
the unshifted condition `∃ t ∈ Finset.range (b + 2), f (t : ℝ) 0 ≠ 0`, yet every solution `y` of
`IsNonlinearImplicitDirichletSol υ μ α b f y` vanishes identically on `dirichletDomain υ b`. -/
theorem exists_counterexample_nontrivial_unshifted_f_zero :
    let υ : ℝ := 3 / 2
    let μ : ℝ := 1 / 2
    let α : ℝ := 0
    let b : ℕ := 0
    let f : ℝ → ℝ → ℝ := fun s _ ↦ if s = 0 then 1 else 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ := fun _ ↦ 1
    let m : ℝ := 0
    let L : ℝ := 3
    1 < υ ∧ υ < 2 ∧ 0 < μ ∧ μ < 1 ∧ |α| < 1 ∧
      Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0 ∧
      (∀ s ∈ interiorGrid υ b, Continuous (f s)) ∧
      (∀ t ∈ Finset.range (b + 2),
        Filter.Tendsto (fun r : ℝ ↦ f ((t : ℝ) + υ - 1) r / r)
          (Bornology.cobounded ℝ) (𝓝 m)) ∧
      |m| < implicitDirichletBoundConst υ μ α b ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) ∧ MonotoneOn ψ (Set.Ici (0 : ℝ)) ∧
      (∀ s ∈ dirichletDomain υ b, 0 ≤ g s) ∧
      (∀ t ∈ Finset.range (b + 2), ∀ r : ℝ,
        |f ((t : ℝ) + υ - 1) r| ≤ g ((t : ℝ) + υ - 1) * ψ |r|) ∧
      0 < L ∧
      1 < L / (ψ L * (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
        (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|)) ∧
      Filter.Tendsto (fun R : ℝ ↦ R / ψ R) Filter.atTop Filter.atTop ∧
      (∃ t ∈ Finset.range (b + 2), f (t : ℝ) 0 ≠ 0) ∧
      (∀ y : ℝ → ℝ, IsNonlinearImplicitDirichletSol υ μ α b f y →
        ∀ t ∈ dirichletDomain υ b, y t = 0) := by
  intro υ μ α b f g ψ m L
  have hυ0 : 0 < υ := by norm_num [υ]
  have hυ1 : 1 < υ := by norm_num [υ]
  have hυ2 : υ < 2 := by norm_num [υ]
  have hμ0 : 0 < μ := by norm_num [μ]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hμυ : μ ≤ υ := by norm_num [μ, υ]
  have hα : |α| < 1 := by norm_num [α]
  have he0 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 0 = 1 := by
    rw [Real.discreteDeltaML_at_zero (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have he1 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 1 = 3 / 2 := by
    rw [Real.discreteDeltaML_at_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have he2 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 2 = 15 / 8 := by
    have hrec := discreteDeltaML_succ_eq (υ := (3 / 2 : ℝ)) (μ := (1 / 2 : ℝ)) (lam := 0)
      (by norm_num) (by norm_num) (by norm_num) 1
    have hmc1 : Ring.multichoose (-3 / 2 : ℝ) 1 = -3 / 2 := Ring.multichoose_one_right _
    have hmc2 : Ring.multichoose (-3 / 2 : ℝ) 2 = 3 / 8 := by
      rw [multichoose_succ (-3 / 2 : ℝ) 1, hmc1]
      norm_num
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero,
      Nat.cast_one, show (1 + 1 : ℕ) = 2 by rfl, show -(3 / 2 : ℝ) = -3 / 2 by norm_num,
      hmc1, hmc2, he0, he1] at hrec
    linarith
  have hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0 := by
    have hval : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) = 15 / 8 := by
      simpa [υ, μ, α, b, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num] using he2
    rw [hval]
    norm_num
  have hint : interiorGrid υ b = {1 / 2, 3 / 2} := by
    ext x
    rw [mem_interiorGrid_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      dsimp only [b, υ] at hi ⊢
      interval_cases i
      · left; norm_num
      · right; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by dsimp only [b]; omega, by dsimp only [υ]; norm_num⟩
      · exact ⟨1, by dsimp only [b]; omega, by dsimp only [υ]; norm_num⟩
  have hf_grid : ∀ s ∈ interiorGrid υ b, ∀ r : ℝ, f s r = 0 := by
    intro s hs r
    rw [hint] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;>
      · dsimp only [f]
        exact ite_eq_right_iff.mpr (by norm_num)
  have hf_shift : ∀ t ∈ Finset.range (b + 2), ∀ r : ℝ, f ((t : ℝ) + υ - 1) r = 0 := by
    intro t ht r
    exact hf_grid _ (mem_interiorGrid_iff.mpr ⟨t, Finset.mem_range.mp ht, by ring⟩) r
  have hrow_eq : (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|) =
      implicitDirichletGreenSum υ μ α b := by
    ext t
    rw [implicitDirichletGreenSum_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [g]
    ring
  have hmax_le : implicitDirichletMaxRowSum υ μ α b ≤ 2 := by
    rw [implicitDirichletMaxRowSum_def, Finset.sup'_le_iff]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_dirichletDomain_iff.mp ht
    rw [implicitDirichletGreenSum_def, hint, Finset.sum_pair (by norm_num)]
    dsimp only [b] at hi
    interval_cases i
    · have hs1 : (1 / 2 : ℝ) ∈ interiorGrid υ b := by rw [hint]; simp
      have hs2 : (3 / 2 : ℝ) ∈ interiorGrid υ b := by rw [hint]; simp
      rw [Nat.cast_zero, add_zero, implicitDirichletGreen_left_boundary υ μ α b hs1,
        implicitDirichletGreen_left_boundary υ μ α b hs2]
      norm_num
    · rw [Nat.cast_one, implicitDirichletGreen_def, implicitDirichletGreen_def]
      dsimp only [υ, μ, α, b]
      rw [Nat.cast_zero, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
        show (3 / 2 : ℝ) - 2 + 1 - 3 / 2 + 1 = 0 by norm_num,
        show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num,
        show (3 / 2 : ℝ) + (0 : ℝ) - 1 / 2 = 1 by norm_num,
        show (3 / 2 : ℝ) + (0 : ℝ) - 3 / 2 = 0 by norm_num,
        show (3 / 2 : ℝ) - 2 + 1 - 1 / 2 - 1 = -1 by norm_num,
        Real.discreteDeltaML_at_neg_one, he0, he1, he2]
      norm_num
    · rw [Nat.cast_ofNat, implicitDirichletGreen_def, implicitDirichletGreen_def]
      dsimp only [υ, μ, α, b]
      rw [Nat.cast_zero, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
        show (3 / 2 : ℝ) - 2 + 2 - 3 / 2 + 1 = 1 by norm_num,
        show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num,
        show (3 / 2 : ℝ) + (0 : ℝ) - 1 / 2 = 1 by norm_num,
        show (3 / 2 : ℝ) + (0 : ℝ) - 3 / 2 = 0 by norm_num,
        show (3 / 2 : ℝ) - 2 + 2 - 1 / 2 - 1 = 0 by norm_num,
        show (3 / 2 : ℝ) - 2 + 2 - 3 / 2 - 1 = -1 by norm_num,
        Real.discreteDeltaML_at_neg_one, he0, he1, he2]
      norm_num
    · have hs1 : (1 / 2 : ℝ) ∈ interiorGrid υ b := by rw [hint]; simp
      have hs2 : (3 / 2 : ℝ) ∈ interiorGrid υ b := by rw [hint]; simp
      have htop : υ - 2 + ((3 : ℕ) : ℝ) = υ + (b : ℝ) + 1 := by
        dsimp only [b]
        norm_num
      rw [htop, implicitDirichletGreen_right_boundary hdenom hs1,
        implicitDirichletGreen_right_boundary hdenom hs2]
      norm_num
  have hmax_pos : 0 < implicitDirichletMaxRowSum υ μ α b :=
    implicitDirichletMaxRowSum_pos hυ1 hμ0 hμ1 hα hdenom
  refine ⟨hυ1, hυ2, hμ0, hμ1, hα, hdenom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact continuous_const
  · intro t ht
    have hcongr : (fun r : ℝ ↦ f ((t : ℝ) + υ - 1) r / r) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext r
      rw [hf_shift t ht r, zero_div]
    rw [hcongr]
    exact tendsto_const_nhds
  · rw [show |m| = 0 by norm_num [m]]
    exact implicitDirichletBoundConst_pos hυ1 hμ0 hμ1 hα hdenom
  · intro _ _
    norm_num [ψ]
  · intro _ _ _ _ _
    norm_num [ψ]
  · intro _ _
    norm_num [g]
  · intro t ht r
    rw [hf_shift t ht r]
    norm_num [g, ψ]
  · norm_num [L]
  · rw [hrow_eq, ← implicitDirichletMaxRowSum_def]
    have hden_pos : 0 < ψ L * implicitDirichletMaxRowSum υ μ α b := by
      dsimp only [ψ]
      linarith
    refine (one_lt_div hden_pos).mpr ?_
    dsimp only [ψ, L]
    linarith
  · exact Filter.tendsto_id.congr fun R ↦ (div_one R).symm
  · refine ⟨0, by norm_num [b], ?_⟩
    dsimp only [f]
    norm_num
  · intro y hsol t ht
    rw [isNonlinearImplicitDirichletSol_def,
      isLinearImplicitDirichletSol_iff_eq_sum_green hυ1 hυ2 hμ0 hμ1 hα hdenom] at hsol
    rw [hsol t ht]
    exact Finset.sum_eq_zero fun s hs ↦ by rw [hf_grid s hs (y s), mul_zero]

end SourceDiscrepancyWitnesses

end Papers.arxiv_2212_08851
