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

public import Papers.arxiv_2212_08851.InitialValue

/-!
# Linear Implicit Fractional Dirichlet Problem and Green's Function Equivalence

This module completes Section 2 of Cabada, Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`,
`main.tex`) under standard Lean axioms, establishing boundary
elimination, Green's function equivalence, fixed-point correspondences, the unique solvability
criterion, and a formal witness for the upper-triangular sum sign in `\eqref{Main 11}`:

1. **Boundary elimination (`\eqref{B 1}`)**: `linearImplicit_boundary_B_eq` determines the initial
   slope combination `B = (1 - υ) y(υ - 2) + y(υ - 1)` of any homogeneous Dirichlet solution when
   `e_{υ - μ, υ}(α, b + 2) ≠ 0`.
2. **Green's function equivalence (`\eqref{Main 11}`, `\eqref{Greens}`)**: repaired split Green's
   sum identity `sum_interiorGrid_implicitDirichletGreen_mul_eq` (with `+` on `I_2`), direct
   solution verification `isLinearImplicitDirichletSol_green`, and the linear boundary-value-problem
   to Green's-sum equivalence `isLinearImplicitDirichletSol_iff_eq_sum_green`.
3. **Fixed-point bridges and unique solvability (Section 2 Theorem)**: equivalences of
   `IsNonlinearImplicitDirichletSol` and `IsLinearImplicitDirichletSol` with fixed points of
   `implicitDirichletOp` and `implicitDirichletLinearOp`, and the criterion
   `existsUnique_linearImplicitDirichletSol_iff` that the linear problem
   `\eqref{LDE 1}`--`\eqref{e-Dirichlet}` has a unique solution on `ImplicitDirichletSpace υ b`
   if and only if `e_{υ - μ, υ}(α, b + 2) ≠ 0`.
4. **Source sign witness (`\eqref{Main 11}`)**: `linearImplicitDirichletSol_split_minus_ne`
   demonstrates under all standing parameter hypotheses that subtracting rather than adding the
   upper-triangular sum in `\eqref{Main 11}` disagrees with the true Green's sum (`4 / 15 ≠ 4 / 3`).

## Main declarations

* `linearImplicit_boundary_B_eq`, `sum_interiorGrid_implicitDirichletGreen_mul_eq`,
  `isLinearImplicitDirichletSol_green`, `isLinearImplicitDirichletSol_iff_eq_sum_green`:
  boundary elimination formula, repaired triangular split of the Green's sum, and Green's function
  representation equivalence.
* `isNonlinearImplicitDirichletSol_iff_isFixedPt`,
  `isLinearImplicitDirichletSol_mul_iff_isFixedPt`,
  `existsUnique_linearImplicitDirichletSol_iff`: fixed-point operator characterizations and the
  unique-solvability criterion on `ImplicitDirichletSpace υ b`.
* `linearImplicitDirichletSol_split_minus_ne`: compiling witness for the sign discrepancy in
  `\eqref{Main 11}`.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 2 (`\eqref{B 1}`, `\eqref{Main 11}`, `\eqref{Greens}`, Section 2 Theorem):
    `linearImplicit_boundary_B_eq`, `sum_interiorGrid_implicitDirichletGreen_mul_eq`,
    `isLinearImplicitDirichletSol_green`, `isLinearImplicitDirichletSol_iff_eq_sum_green`,
    `existsUnique_linearImplicitDirichletSol_iff`, and `linearImplicitDirichletSol_split_minus_ne`.
  - Section 3 (`\eqref{LDE NL}`, `\eqref{F}`, `\eqref{LDE L 1}`, `\eqref{AA}`):
    `isNonlinearImplicitDirichletSol_iff_isFixedPt`,
    `isLinearImplicitDirichletSol_mul_iff_isFixedPt`.

## Formalization notes

* In `\eqref{Main 11}` (`main.tex:429`, `arXiv:2212.08851v1`), the split sum over
  `s ∈ [t + 1, υ + b]` is printed with a minus sign instead of `+` (witnessed by
  `linearImplicitDirichletSol_split_minus_ne`).
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section GreensEquivalenceAndSolvability

/-- Boundary elimination formula for a solution `y` of the linear implicit fractional Dirichlet
problem with nonvanishing denominator `e_{υ - μ, υ}(α, b + 2) ≠ 0`:
`(1 - υ) y(υ - 2) + y(υ - 1) = ((1 - α) e_{υ - μ, υ}(α, b + 2))⁻¹ ∑_{s ∈ interiorGrid υ b}
  e_{υ - μ, υ}(α, υ + b - s) h(s)`. -/
theorem linearImplicit_boundary_B_eq {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {h y : ℝ → ℝ} (hsol : IsLinearImplicitDirichletSol υ μ α b h y) :
    (1 - υ) * y (υ - 2) + y (υ - 1) =
      1 / ((1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ)) *
        ∑ s ∈ interiorGrid υ b,
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s := by
  rw [isLinearImplicitDirichletSol_iff] at hsol
  have hivp := linearImplicit_ivp_eq hυ1 hυ2 hμ0 hμ1 hα (b + 2) hsol.1 (b + 3) (by omega)
  dsimp only at hivp
  have ht_eq : υ - 2 + ((b + 3 : ℕ) : ℝ) = υ + (b : ℝ) + 1 := by
    push_cast
    ring
  have harg : υ + (b : ℝ) + 1 - υ + 1 = ((b + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [ht_eq, hsol.2.1, hsol.2.2, mul_zero, zero_add, harg] at hivp
  have hsum_eq :
      raySum (υ - 1) (υ + (b : ℝ) + 1)
          (fun s ↦ Real.discreteDeltaML (υ - μ) υ α ((υ + (b : ℝ) + 1) - s - 1) * h s) =
        ∑ s ∈ interiorGrid υ b,
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s := by
    rw [show υ + (b : ℝ) + 1 = (υ - 1) + ((b + 2 : ℕ) : ℝ) by push_cast; ring,
      raySum_add_natCast, Finset.sum_range_succ,
      show (υ - 1) + ((b + 2 : ℕ) : ℝ) - ((υ - 1) + ((b + 2 : ℕ) : ℝ)) - 1 = (-1 : ℝ) by ring,
      Real.discreteDeltaML_at_neg_one, zero_mul, add_zero, sum_interiorGrid_eq_raySum,
      show υ + (b : ℝ) = (υ - 1) + ((b + 1 : ℕ) : ℝ) by push_cast; ring, raySum_add_natCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hsum_eq] at hivp
  have h1α : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  have hden : (1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero h1α hdenom
  have hprod : (1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
      ((1 - υ) * 0 + y (υ - 1)) =
      ∑ s ∈ interiorGrid υ b,
        Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s := by
    linarith
  rw [hsol.2.1, ← hprod]
  field_simp [hden]

/-- Triangular decomposition of the Green's sum over `interiorGrid υ b` into the lower-triangular
range `s ≤ t` and the upper-triangular range `t + 1 ≤ s` (added with `+`). -/
theorem sum_interiorGrid_implicitDirichletGreen_mul_eq (υ μ α : ℝ) (b : ℕ)
    (h : ℝ → ℝ) (t : ℝ) (ht : t ∈ dirichletDomain υ b) :
    let G1 : ℝ → ℝ := fun s ↦
      Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) -
        Real.discreteDeltaML (υ - μ) υ α (t - s - 1)
    let G2 : ℝ → ℝ := fun s ↦
      Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s)
    (∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s) =
      (∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t), G1 s * h s) +
        (∑ s ∈ (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s), G2 s * h s) := by
  classical
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not (interiorGrid υ b) (fun s ↦ s ≤ t)
    (fun s ↦ implicitDirichletGreen υ μ α b t s * h s)]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs_int, hst⟩ := Finset.mem_filter.mp hs
    rw [implicitDirichletGreen_of_mem_greenLowerTri (mem_greenLowerTri_iff.mpr ⟨ht, hs_int, hst⟩)]
  · have hfilt : (interiorGrid υ b).filter (fun s ↦ ¬ s ≤ t) =
        (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s) := by
      ext s
      simp only [Finset.mem_filter, not_le]
      constructor
      · rintro ⟨hs_int, hlt⟩
        refine ⟨hs_int, ?_⟩
        rcases mem_greenLowerTri_or_greenUpperTri ht hs_int with hlo | hup
        · exact absurd (mem_greenLowerTri_iff.mp hlo).2.2 (not_le_of_gt hlt)
        · exact (mem_greenUpperTri_iff.mp hup).2.2
      · rintro ⟨hs_int, hle⟩
        exact ⟨hs_int, by linarith⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs_int, hle⟩ := Finset.mem_filter.mp hs
    rw [implicitDirichletGreen_of_mem_greenUpperTri (mem_greenUpperTri_iff.mpr ⟨ht, hs_int, hle⟩)]

private lemma sum_interiorGrid_green_eq_ivp_form {υ μ α : ℝ} {b : ℕ}
    (hα : |α| < 1) (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ dirichletDomain υ b) :
    (∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s) =
      (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) *
          (1 / ((1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ)) *
            ∑ s ∈ interiorGrid υ b,
              Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s) -
        raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s) := by
  have h1α : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  have hbase :
      (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) *
          (1 / ((1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ)) *
            ∑ s ∈ interiorGrid υ b,
              Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s) =
        ∑ s ∈ interiorGrid υ b,
          (Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
              Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
              Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s)) * h s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    field_simp [h1α, hdenom]
  have hray_eq :
      raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s) =
        ∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t),
          Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s := by
    obtain ⟨m, hm, rfl⟩ := mem_dirichletDomain_iff.mp ht
    cases m with
    | zero =>
      rw [Nat.cast_zero, add_zero, raySum_of_lt (by linarith)]
      have hemp : (interiorGrid υ b).filter (fun s ↦ s ≤ υ - 2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs
        rw [mem_interiorGrid_iff] at hs
        obtain ⟨j, _, rfl⟩ := hs
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      rw [hemp, Finset.sum_empty]
    | succ m =>
      have ht1 : υ - 2 + ((m + 1 : ℕ) : ℝ) = (υ - 1) + (m : ℝ) := by
        push_cast
        ring
      have hfilt : (interiorGrid υ b).filter (fun s ↦ s ≤ υ - 2 + ((m + 1 : ℕ) : ℝ)) =
          (Finset.range (min (m + 1) (b + 2))).image (fun j : ℕ ↦ υ - 1 + (j : ℝ)) := by
        ext s
        rw [Finset.mem_filter, mem_interiorGrid_iff, Finset.mem_image]
        simp only [Finset.mem_range]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hle⟩
          refine ⟨j, lt_min ?_ hj, rfl⟩
          have hj_le : (j : ℝ) ≤ (m : ℝ) := by
            push_cast at hle
            linarith
          exact Nat.lt_succ_iff.mpr (by exact_mod_cast hj_le)
        · rintro ⟨j, hj, rfl⟩
          have hj1 : j < m + 1 := (lt_min_iff.mp hj).1
          have hj2 : j < b + 2 := (lt_min_iff.mp hj).2
          refine ⟨⟨j, hj2, rfl⟩, ?_⟩
          have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp hj1)
          push_cast
          linarith
      have hinj : ∀ j₁ ∈ Finset.range (min (m + 1) (b + 2)),
          ∀ j₂ ∈ Finset.range (min (m + 1) (b + 2)),
          υ - 1 + (j₁ : ℝ) = υ - 1 + (j₂ : ℝ) → j₁ = j₂ := by
        intro j₁ _ j₂ _ heq
        exact_mod_cast (by linarith : (j₁ : ℝ) = j₂)
      rw [hfilt, Finset.sum_image hinj, ht1, raySum_add_natCast]
      have hm_le : m ≤ b + 2 := by omega
      rcases eq_or_lt_of_le hm_le with rfl | hmlt
      · rw [Nat.min_eq_right (by omega), Finset.sum_range_succ,
          show (υ - 1) + ((b + 2 : ℕ) : ℝ) - (υ - 1 + ((b + 2 : ℕ) : ℝ)) - 1 = (-1 : ℝ) by ring,
          Real.discreteDeltaML_at_neg_one, zero_mul, add_zero]
      · rw [Nat.min_eq_left (by omega)]
  rw [sum_interiorGrid_implicitDirichletGreen_mul_eq υ μ α b h t ht, hbase, hray_eq,
    ← Finset.sum_filter_add_sum_filter_not (interiorGrid υ b) (fun s ↦ s ≤ t)]
  have h1 : ∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t),
      (Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) -
        Real.discreteDeltaML (υ - μ) υ α (t - s - 1)) * h s =
      (∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t),
        Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s) -
      ∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t),
        Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∑ s ∈ (interiorGrid υ b).filter (fun s ↦ ¬ s ≤ t),
      Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
        Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
        Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s =
      ∑ s ∈ (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s),
        Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s := by
    have hfilt : (interiorGrid υ b).filter (fun s ↦ ¬ s ≤ t) =
        (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s) := by
      ext s
      simp only [Finset.mem_filter, not_le]
      constructor
      · rintro ⟨hs_int, hlt⟩
        refine ⟨hs_int, ?_⟩
        rcases mem_greenLowerTri_or_greenUpperTri ht hs_int with hlo | hup
        · exact absurd (mem_greenLowerTri_iff.mp hlo).2.2 (not_le_of_gt hlt)
        · exact (mem_greenUpperTri_iff.mp hup).2.2
      · rintro ⟨hs_int, hle⟩
        exact ⟨hs_int, by linarith⟩
    rw [hfilt]
  rw [h1, h2]
  ring

/-- The Green's sum `t ↦ ∑ s ∈ interiorGrid υ b, G(t, s) h(s)` solves the linear implicit
Dirichlet boundary value problem whenever `e_{υ - μ, υ}(α, b + 2) ≠ 0`. -/
theorem isLinearImplicitDirichletSol_green {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0) (h : ℝ → ℝ) :
    IsLinearImplicitDirichletSol υ μ α b h
      (fun t ↦ ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s) := by
  let B₀ : ℝ := 1 / ((1 - α) * Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ)) *
    ∑ s ∈ interiorGrid υ b, Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) * h s
  let w : ℝ → ℝ := fun t ↦
    (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B₀ -
      raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s)
  obtain ⟨_, _, hBpde⟩ := linearImplicit_basisB_eq hυ1 hυ2 hμ0 hμ1 hα B₀
  obtain ⟨_, _, hHpde⟩ := linearImplicit_basisH_eq hυ1 hυ2 hμ0 hμ1 hα h
  have hw_eq : ∀ t ∈ dirichletDomain υ b,
      w t = ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s :=
    fun t ht ↦ (sum_interiorGrid_green_eq_ivp_form hα hdenom h ht).symm
  have hw_sol : IsLinearImplicitDirichletSol υ μ α b h w := by
    rw [isLinearImplicitDirichletSol_iff]
    refine ⟨fun k _ ↦ ?_, ?_, ?_⟩
    · have hlin := linearImplicit_operator_add (α := α) hυ1 hυ2 hμ0 hμ1
        (fun t ↦ (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B₀)
        (fun t ↦ -raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s))
        k
      have hwfun : w = fun t ↦
          (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B₀ +
            (-raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s)) :=
        funext fun _ ↦ sub_eq_add_neg _ _
      rw [hwfun, hlin, hBpde k, hHpde k, zero_add]
    · rw [hw_eq _ (left_mem_dirichletDomain υ b)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [implicitDirichletGreen_left_boundary υ μ α b hs, zero_mul]
    · rw [hw_eq _ (right_mem_dirichletDomain υ b)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [implicitDirichletGreen_right_boundary hdenom hs, zero_mul]
  exact hw_sol.congr hυ1 hυ2 hμ0 hμ1 (fun _ _ ↦ rfl) hw_eq

/-- Green's function equivalence for the linear implicit fractional Dirichlet problem: when
`1 < υ < 2`, `0 < μ < 1`, `|α| < 1`, and `e_{υ - μ, υ}(α, b + 2) ≠ 0`, a function `y` solves
`IsLinearImplicitDirichletSol υ μ α b h y` if and only if
`y t = ∑ s ∈ interiorGrid υ b, G(t, s) h(s)` for every `t ∈ dirichletDomain υ b`. -/
theorem isLinearImplicitDirichletSol_iff_eq_sum_green {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    (h y : ℝ → ℝ) :
    IsLinearImplicitDirichletSol υ μ α b h y ↔
      ∀ t ∈ dirichletDomain υ b,
        y t = ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s := by
  constructor
  · intro hsol t ht
    have hsol' := (isLinearImplicitDirichletSol_iff _ _ _ _ _ _).mp hsol
    obtain ⟨m, hm, rfl⟩ := mem_dirichletDomain_iff.mp ht
    have hivp := linearImplicit_ivp_eq hυ1 hυ2 hμ0 hμ1 hα (b + 2) hsol'.1 m (by omega)
    dsimp only at hivp
    have hB := linearImplicit_boundary_B_eq hυ1 hυ2 hμ0 hμ1 hα hdenom hsol
    rw [hB, hsol'.2.1, mul_zero, zero_add] at hivp
    rw [hivp, sum_interiorGrid_green_eq_ivp_form hα hdenom h ht]
  · intro hy
    exact (isLinearImplicitDirichletSol_green hυ1 hυ2 hμ0 hμ1 hα hdenom h).congr
      hυ1 hυ2 hμ0 hμ1 (fun _ _ ↦ rfl) (fun t ht ↦ (hy t ht).symm)

/-- Fixed-point equivalence for the nonlinear implicit fractional Dirichlet problem:
`extendByZero υ b y` solves `IsNonlinearImplicitDirichletSol υ μ α b f` if and only if `y` is a
fixed point of `implicitDirichletOp υ μ α b f`. -/
theorem isNonlinearImplicitDirichletSol_iff_isFixedPt {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    (f : ℝ → ℝ → ℝ) (y : ImplicitDirichletSpace υ b) :
    IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y) ↔
      Function.IsFixedPt (implicitDirichletOp υ μ α b f) y := by
  rw [isNonlinearImplicitDirichletSol_def,
    isLinearImplicitDirichletSol_iff_eq_sum_green hυ1 hυ2 hμ0 hμ1 hα hdenom]
  constructor
  · intro h
    ext t
    have ht := h t.1 t.2
    rw [extendByZero_of_mem y t.2] at ht
    rw [implicitDirichletOp_def]
    exact ht.symm
  · intro hfix t ht
    have hpt := congrFun hfix ⟨t, ht⟩
    rw [implicitDirichletOp_def] at hpt
    rw [extendByZero_of_mem y ht]
    exact hpt.symm

/-- Fixed-point equivalence for the linear scalar-multiple problem: `extendByZero υ b y` solves
`IsLinearImplicitDirichletSol` with right-hand side `s ↦ m * extendByZero υ b y s` if and only if
`y` is a fixed point of `implicitDirichletLinearOp υ μ α m b`. -/
theorem isLinearImplicitDirichletSol_mul_iff_isFixedPt {υ μ α m : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    (y : ImplicitDirichletSpace υ b) :
    IsLinearImplicitDirichletSol υ μ α b (fun s ↦ m * extendByZero υ b y s) (extendByZero υ b y) ↔
      Function.IsFixedPt (implicitDirichletLinearOp υ μ α m b) y := by
  rw [isLinearImplicitDirichletSol_iff_eq_sum_green hυ1 hυ2 hμ0 hμ1 hα hdenom]
  constructor
  · intro h
    ext t
    have ht := h t.1 t.2
    rw [extendByZero_of_mem y t.2] at ht
    rw [implicitDirichletLinearOp_apply, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun s _ ↦ by ring).trans ht.symm
  · intro hfix t ht
    have hpt := congrFun hfix ⟨t, ht⟩
    rw [implicitDirichletLinearOp_apply, Finset.mul_sum] at hpt
    rw [extendByZero_of_mem y ht]
    exact hpt.symm.trans (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- Unique-solvability criterion for the linear implicit fractional Dirichlet problem: assuming
`1 < υ < 2`, `0 < μ < 1`, and `|α| < 1`, the problem admits a unique solution on
`ImplicitDirichletSpace υ b` if and only if `e_{υ - μ, υ}(α, b + 2) ≠ 0`. -/
theorem existsUnique_linearImplicitDirichletSol_iff {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (h : ℝ → ℝ) :
    (∃! y : ImplicitDirichletSpace υ b,
        IsLinearImplicitDirichletSol υ μ α b h (extendByZero υ b y)) ↔
      Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0 := by
  constructor
  · rintro ⟨y₁, hy₁, huniq⟩ hzero
    let zfun : ℝ → ℝ := fun t ↦ (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)
    let z : ImplicitDirichletSpace υ b := restrictToDirichlet υ b zfun
    have hz_sol : IsLinearImplicitDirichletSol υ μ α b (fun _ ↦ 0) (extendByZero υ b z) := by
      obtain ⟨hB0, _, hBpde⟩ := linearImplicit_basisB_eq hυ1 hυ2 hμ0 hμ1 hα 1
      have hB_sol : IsLinearImplicitDirichletSol υ μ α b (fun _ ↦ 0) zfun := by
        rw [isLinearImplicitDirichletSol_iff]
        refine ⟨fun k _ ↦ by simpa [zfun] using hBpde k, ?_, ?_⟩
        · simpa [zfun] using hB0
        · dsimp only [zfun]
          rw [show υ + (b : ℝ) + 1 - υ + 1 = ((b + 2 : ℕ) : ℝ) by push_cast; ring, hzero, mul_zero]
      exact hB_sol.congr hυ1 hυ2 hμ0 hμ1 (fun _ _ ↦ rfl) fun t ht ↦ by
        dsimp only [z]
        rw [extendByZero_of_mem _ ht, restrictToDirichlet_apply]
    have hsum_sol : IsLinearImplicitDirichletSol υ μ α b h (extendByZero υ b (y₁ + z)) := by
      have hy₁' := (isLinearImplicitDirichletSol_iff _ _ _ _ _ _).mp hy₁
      have hz' := (isLinearImplicitDirichletSol_iff _ _ _ _ _ _).mp hz_sol
      rw [isLinearImplicitDirichletSol_iff]
      refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
      · have hext : ∀ t ∈ dirichletDomain υ b,
            extendByZero υ b (y₁ + z) t = extendByZero υ b y₁ t + extendByZero υ b z t := by
          intro t ht
          simp [extendByZero_of_mem _ ht]
        have hcongr_k := linearImplicit_operator_congr (α := α) hυ1 hυ2 hμ0 hμ1 hext hk
        have hlin := linearImplicit_operator_add (α := α) hυ1 hυ2 hμ0 hμ1
          (extendByZero υ b y₁) (extendByZero υ b z) k
        rw [hcongr_k, hlin, hy₁'.1 k hk, hz'.1 k hk, add_zero]
      · rw [extendByZero_of_mem _ (left_mem_dirichletDomain υ b), Pi.add_apply,
          ← extendByZero_of_mem y₁ (left_mem_dirichletDomain υ b),
          ← extendByZero_of_mem z (left_mem_dirichletDomain υ b), hy₁'.2.1, hz'.2.1, add_zero]
      · rw [extendByZero_of_mem _ (right_mem_dirichletDomain υ b), Pi.add_apply,
          ← extendByZero_of_mem y₁ (right_mem_dirichletDomain υ b),
          ← extendByZero_of_mem z (right_mem_dirichletDomain υ b), hy₁'.2.2, hz'.2.2, add_zero]
    have hyz := huniq (y₁ + z) hsum_sol
    have hz_zero : z = 0 := add_eq_left.mp hyz
    have ht1 : υ - 1 ∈ dirichletDomain υ b :=
      mem_dirichletDomain_iff.mpr ⟨1, by omega, by push_cast; ring⟩
    have hz1 := congrFun hz_zero ⟨υ - 1, ht1⟩
    have h1α : 1 - α ≠ 0 := by
      have hlt := (abs_lt.mp hα).2
      linarith
    have hz_val : z ⟨υ - 1, ht1⟩ = 1 := by
      dsimp only [z, zfun]
      rw [restrictToDirichlet_apply, show (υ - 1) - υ + 1 = (0 : ℝ) by ring,
        Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα]
      field_simp [h1α]
    rw [hz_val, Pi.zero_apply] at hz1
    exact one_ne_zero hz1
  · intro hdenom
    let y₀ : ImplicitDirichletSpace υ b :=
      restrictToDirichlet υ b
        (fun t ↦ ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s)
    refine ⟨y₀, ?_, ?_⟩
    · exact (isLinearImplicitDirichletSol_iff_eq_sum_green hυ1 hυ2 hμ0 hμ1 hα hdenom h
        (extendByZero υ b y₀)).mpr fun t ht ↦ by
        dsimp only [y₀]
        rw [extendByZero_of_mem _ ht, restrictToDirichlet_apply]
    · intro y hy
      have hy_eq := (isLinearImplicitDirichletSol_iff_eq_sum_green hυ1 hυ2 hμ0 hμ1 hα hdenom h
        (extendByZero υ b y)).mp hy
      ext t
      have ht := hy_eq t.1 t.2
      rw [extendByZero_of_mem y t.2] at ht
      dsimp only [y₀]
      rw [restrictToDirichlet_apply, ht]

end GreensEquivalenceAndSolvability

section SourceDiscrepancyWitness

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 0`, `b = 0`, `h = 1`, and `t = 1 / 2`, all standing
parameter and domain hypotheses hold, `e_{υ - μ, υ}(α, b + 2) ≠ 0`, and the Green's sum equals
`4 / 3`, whereas subtracting instead of adding the upper-triangular sum over `t + 1 ≤ s` yields
`4 / 15 ≠ 4 / 3`. -/
theorem linearImplicitDirichletSol_split_minus_ne :
    let υ : ℝ := 3 / 2
    let μ : ℝ := 1 / 2
    let α : ℝ := 0
    let b : ℕ := 0
    let h : ℝ → ℝ := fun _ ↦ 1
    let t : ℝ := 1 / 2
    1 < υ ∧ υ < 2 ∧ 0 < μ ∧ μ < 1 ∧ |α| < 1 ∧ t ∈ dirichletDomain υ b ∧
      Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0 ∧
      (∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s * h s) = 4 / 3 ∧
      (∑ s ∈ (interiorGrid υ b).filter (fun s ↦ s ≤ t),
          (Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
              Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
              Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) -
            Real.discreteDeltaML (υ - μ) υ α (t - s - 1)) * h s) -
        (∑ s ∈ (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s),
          (Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
              Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
              Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s)) * h s) = 4 / 15 ∧
      (4 / 3 : ℝ) ≠ 4 / 15 := by
  intro υ μ α b h t
  have hG32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG52 : Real.Gamma (5 / 2 : ℝ) = 3 / 2 * Real.Gamma (3 / 2 : ℝ) := by
    have hrec := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hrec
    exact hrec
  have hG72 : Real.Gamma (7 / 2 : ℝ) = 5 / 2 * Real.Gamma (5 / 2 : ℝ) := by
    have hrec := Real.Gamma_add_one (by norm_num : (5 / 2 : ℝ) ≠ 0)
    rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at hrec
    exact hrec
  have he0 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 0 = 1 := by
    rw [Real.discreteDeltaML_at_zero (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have he1 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 1 = 3 / 2 := by
    rw [Real.discreteDeltaML_at_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have he2 : Real.discreteDeltaML 1 (3 / 2 : ℝ) 0 2 = 15 / 8 := by
    rw [Real.discreteDeltaML_zero_lam, Real.fallingPow_def]
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show (2 : ℝ) + 3 / 2 - 1 = 5 / 2 by norm_num,
      show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (7 / 2 : ℝ) - 1 / 2 = 3 by norm_num, hG72, hG52, hG3]
    field_simp [hG32]
    ring
  have ht : t ∈ dirichletDomain υ b :=
    mem_dirichletDomain_iff.mpr ⟨1, by omega, by norm_num [υ, t]⟩
  refine ⟨by norm_num [υ], by norm_num [υ], by norm_num [μ], by norm_num [μ], by norm_num [α],
    ht, ?_⟩
  have hsplit := sum_interiorGrid_implicitDirichletGreen_mul_eq υ μ α b h t ht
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
  have hf1 : (interiorGrid υ b).filter (fun s ↦ s ≤ t) = {1 / 2} := by
    rw [hint]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨rfl | rfl, hle⟩)
      · rfl
      · norm_num [t] at hle
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num [t]⟩
  have hf2 : (interiorGrid υ b).filter (fun s ↦ t + 1 ≤ s) = {3 / 2} := by
    rw [hint]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨rfl | rfl, hle⟩)
      · norm_num [t] at hle
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by norm_num [t]⟩
  have h12 : υ - μ = 1 := by norm_num [υ, μ]
  dsimp only [υ, μ, α, b, h, t] at he0 he1 he2 hsplit hf1 hf2 ⊢
  rw [hsplit, hf1, hf2]
  simp only [Finset.sum_singleton, Nat.cast_zero, Nat.cast_ofNat, zero_add]
  rw [h12, show (1 / 2 : ℝ) - 3 / 2 + 1 = 0 by norm_num,
    show (3 / 2 : ℝ) + (0 : ℝ) - 1 / 2 = 1 by norm_num,
    show (3 / 2 : ℝ) + (0 : ℝ) - 3 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) - 1 / 2 - 1 = -1 by norm_num,
    Real.discreteDeltaML_at_neg_one, he0, he1, he2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end SourceDiscrepancyWitness

end Papers.arxiv_2212_08851
