module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06763.PadicWelchBounds

import Mathlib.NumberTheory.Padics.Hensel

/-!
# p-adic Zauner Conjecture, Equiangular Lines, and Dimension-2 Refutations

Formalization of the `p`-adic questions and conjectures from Section 3 of K. Mahesh Krishna,
*"p-adic Welch Bounds and p-adic Zauner Conjecture"* (`arXiv:2209.06763v1`):

- Questions 3.1 and 3.2: existence of `p`-adic Welch equality sets (`IsPadicWelchEqualitySet`)
  and strong `p`-adic Welch equality sets (`IsStrongPadicWelchEqualitySet`) for `(p, d, n)`.
- Conjectures 3.3 and 3.4: `p`-adic Zauner conjecture (`PadicZaunerConjectureFor`,
  `PadicZaunerConjectureStrongFor`) under both the literal `|d^2|_p` specialization, the
  Welch-equality value `|d^2|_p^2 / |d|_p = |d|_p^3`, and any real target `γ`.
- Positive witnesses for Questions 3.1–3.2 in all positive dimensions (`n = d` standard basis
  for every `d > 0`, `d = 1` singleton, and `n = 4 > d = 2` for every odd prime `p`), plus
  `d = 1` witness for Conjectures 3.3–3.4.
- Unconditional refutation at `d = 2` for every prime `p` and every real target `γ : ℝ`: any `4`
  vectors in `ℚ_[p]^2` satisfying `⟨τ_j, τ_j⟩ = 1` and `∑ j, ⟨x, τ_j⟩ τ_j = b • x` must contain
  an orthogonal pair (`⟨τ_j, τ_k⟩ = 0` for some `j ≠ k`), ruling out `γ ≠ 0`; while `γ = 0`
  makes all `4` vectors linearly independent in dimension `2`. Thus both weak and strong forms of
  Conjectures 3.3 and 3.4 fail at `d = 2` for every prime `p` and every `γ : ℝ`.
- Question 3.7 (informal open problem): asks whether `p`-adic analogs of Theorem 3.6(i)–(iv)
  exist; no formal statement is asserted in the source.
- Question 3.8: the `p`-adic equiangular line configuration predicate
  `IsPadicEquiangularWith p a d n γ τ`, positive non-degenerate `d = 3` witness for all primes,
  and an unboundedness construction in `ℚ_[5]^3` showing arbitrarily large equiangular families
  of pairwise non-collinear unit-norm vectors exist (`a = 1, γ = 1`), resolving the `p`-adic
  Gerzon bound question negatively in general.

## Main declarations

- `Papers.arxiv_2209_06763.IsPadicWelchEqualitySet`,
  `Papers.arxiv_2209_06763.IsStrongPadicWelchEqualitySet`: Question 3.1 and 3.2 predicates.
- `Papers.arxiv_2209_06763.IsPadicZaunerFamily`,
  `Papers.arxiv_2209_06763.IsStrongPadicZaunerFamily`: `d^2`-vector `p`-adic Zauner families.
- `Papers.arxiv_2209_06763.PadicZaunerConjectureFor`,
  `Papers.arxiv_2209_06763.PadicZaunerConjectureStrongFor`: Conjectures 3.3 and 3.4.
- `Papers.arxiv_2209_06763.isStrongPadicWelchEqualitySet_basis`,
  `Papers.arxiv_2209_06763.isStrongPadicWelchEqualitySet_double_fin_two`,
  `Papers.arxiv_2209_06763.isStrongPadicWelchEqualitySet_one`,
  `Papers.arxiv_2209_06763.padicZaunerConjectureStrongFor_one`: positive witnesses.
- `Papers.arxiv_2209_06763.exists_padicInner_eq_zero_of_tight_fin_four`,
  `Papers.arxiv_2209_06763.not_padicZaunerConjectureFor_two`,
  `Papers.arxiv_2209_06763.not_padicZaunerConjectureStrongFor_two`,
  `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureFor`,
  `Papers.arxiv_2209_06763.not_forall_padicZaunerConjectureStrongFor`,
  `Papers.arxiv_2209_06763.not_forall_exists_padicZaunerConjectureFor`,
  `Papers.arxiv_2209_06763.not_forall_exists_padicZaunerConjectureStrongFor`: universal `d = 2`
  refutations across all primes `p` and all target values `γ : ℝ`.
- `Papers.arxiv_2209_06763.IsPadicEquiangularWith`,
  `Papers.arxiv_2209_06763.isPadicEquiangularWith_three_in_three`,
  `Papers.arxiv_2209_06763.exists_isPadicEquiangularWith_five`: Question 3.8 predicate,
  universal witness, and unboundedness construction over `ℚ_[5]`.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Question 3.1 (`P-ADIC_WELCH.tex:231-244`): `Papers.arxiv_2209_06763.IsPadicWelchEqualitySet`.
  - Question 3.2 (`P-ADIC_WELCH.tex:246-260`):
    `Papers.arxiv_2209_06763.IsStrongPadicWelchEqualitySet`.
  - Conjecture 3.3 (`P-ADIC_WELCH.tex:263-276`):
    `Papers.arxiv_2209_06763.PadicZaunerConjectureFor`, disproved at `d = 2` by
    `Papers.arxiv_2209_06763.not_padicZaunerConjectureFor_two`.
  - Conjecture 3.4 (`P-ADIC_WELCH.tex:278-293`):
    `Papers.arxiv_2209_06763.PadicZaunerConjectureStrongFor`, disproved at `d = 2` by
    `Papers.arxiv_2209_06763.not_padicZaunerConjectureStrongFor_two`.
  - Question 3.7 (`P-ADIC_WELCH.tex:327-335`): informal open problem on `p`-adic analogs of
    Theorem 3.6(i)–(iv).
  - Question 3.8 (`P-ADIC_WELCH.tex:337-344`): `Papers.arxiv_2209_06763.IsPadicEquiangularWith`
    and `Papers.arxiv_2209_06763.exists_isPadicEquiangularWith_five`.
-/

public section

namespace Papers.arxiv_2209_06763

section QuestionsAndConjectures

/-- Predicate for a weak `p`-adic Welch-equality configuration of `n` vectors in `ℚ_[p]^d`
(`0 < d`, `0 < n`): `(i) ⟨τ_j, τ_j⟩ = 1`, `(ii) ∑ j, ⟨x, τ_j⟩ τ_j = b • x` for some `b ∈ ℚ_[p]`,
and `(iii) max_{j ≠ k} { ‖n‖, ‖⟨τ_j, τ_k⟩‖^2 } = ‖n‖^2 / ‖d‖`. -/
@[expose]
def IsPadicWelchEqualitySet (p d n : ℕ) [Fact p.Prime] (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  0 < d ∧ 0 < n ∧
    (∀ j : Fin n, padicInner (τ j) (τ j) = 1) ∧
    (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p], (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) ∧
    maxDiagOffDiag ‖(n : ℚ_[p])‖ (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) =
      ‖(n : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖

theorem isPadicWelchEqualitySet_def (p d n : ℕ) [Fact p.Prime] (τ : Fin n → Fin d → ℚ_[p]) :
    IsPadicWelchEqualitySet p d n τ =
      (0 < d ∧ 0 < n ∧
        (∀ j : Fin n, padicInner (τ j) (τ j) = 1) ∧
        (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p], (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) ∧
        maxDiagOffDiag ‖(n : ℚ_[p])‖ (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) =
          ‖(n : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖) := rfl

@[grind =]
theorem isPadicWelchEqualitySet_iff (p d n : ℕ) [Fact p.Prime] (τ : Fin n → Fin d → ℚ_[p]) :
    IsPadicWelchEqualitySet p d n τ ↔
      0 < d ∧ 0 < n ∧
        (∀ j : Fin n, padicInner (τ j) (τ j) = 1) ∧
        (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p], (∑ j : Fin n, padicInner x (τ j) • τ j) = b • x) ∧
        maxDiagOffDiag ‖(n : ℚ_[p])‖ (fun j k ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) =
          ‖(n : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖ := Iff.rfl

/-- Strong `p`-adic Welch-equality configuration predicate: adds `‖τ_j‖ = 1` for all
`j : Fin n`. -/
@[expose] def IsStrongPadicWelchEqualitySet (p d n : ℕ) [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  IsPadicWelchEqualitySet p d n τ ∧ ∀ j : Fin n, ‖τ j‖ = 1

theorem isStrongPadicWelchEqualitySet_def (p d n : ℕ) [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p]) :
    IsStrongPadicWelchEqualitySet p d n τ =
      (IsPadicWelchEqualitySet p d n τ ∧ ∀ j : Fin n, ‖τ j‖ = 1) := rfl

@[grind =]
theorem isStrongPadicWelchEqualitySet_iff (p d n : ℕ) [Fact p.Prime]
    (τ : Fin n → Fin d → ℚ_[p]) :
    IsStrongPadicWelchEqualitySet p d n τ ↔
      IsPadicWelchEqualitySet p d n τ ∧ ∀ j : Fin n, ‖τ j‖ = 1 := Iff.rfl

/-- Family of `d^2` vectors in `ℚ_[p]^d` (`0 < d`) satisfying the three `p`-adic Zauner conditions
with target off-diagonal squared norm `γ`. (With `γ = ‖(d ^ 2 : ℚ_[p])‖`, this matches the literal
`n = d^2` substitution; with `γ = ‖(d ^ 2 : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖`, it matches Welch
equality.) -/
@[expose] def IsPadicZaunerFamily (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) : Prop :=
  0 < d ∧
    (∀ j : Fin (d ^ 2), padicInner (τ j) (τ j) = 1) ∧
    (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p],
      (∑ j : Fin (d ^ 2), padicInner x (τ j) • τ j) = b • x) ∧
    (∀ j k : Fin (d ^ 2), j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ)

theorem isPadicZaunerFamily_def (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) :
    IsPadicZaunerFamily p d γ τ =
      (0 < d ∧
        (∀ j : Fin (d ^ 2), padicInner (τ j) (τ j) = 1) ∧
        (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p],
          (∑ j : Fin (d ^ 2), padicInner x (τ j) • τ j) = b • x) ∧
        (∀ j k : Fin (d ^ 2), j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ)) := rfl

@[grind =]
theorem isPadicZaunerFamily_iff (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) :
    IsPadicZaunerFamily p d γ τ ↔
      0 < d ∧
        (∀ j : Fin (d ^ 2), padicInner (τ j) (τ j) = 1) ∧
        (∃ b : ℚ_[p], ∀ x : Fin d → ℚ_[p],
          (∑ j : Fin (d ^ 2), padicInner x (τ j) • τ j) = b • x) ∧
        (∀ j k : Fin (d ^ 2), j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ) := Iff.rfl

/-- Strong `p`-adic Zauner family: additionally requires `‖τ_j‖ = 1` for all `j : Fin (d^2)`. -/
@[expose] def IsStrongPadicZaunerFamily (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) : Prop :=
  IsPadicZaunerFamily p d γ τ ∧ ∀ j : Fin (d ^ 2), ‖τ j‖ = 1

theorem isStrongPadicZaunerFamily_def (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) :
    IsStrongPadicZaunerFamily p d γ τ =
      (IsPadicZaunerFamily p d γ τ ∧ ∀ j : Fin (d ^ 2), ‖τ j‖ = 1) := rfl

@[grind =]
theorem isStrongPadicZaunerFamily_iff (p d : ℕ) [Fact p.Prime] (γ : ℝ)
    (τ : Fin (d ^ 2) → Fin d → ℚ_[p]) :
    IsStrongPadicZaunerFamily p d γ τ ↔
      IsPadicZaunerFamily p d γ τ ∧ ∀ j : Fin (d ^ 2), ‖τ j‖ = 1 := Iff.rfl

/-- `p`-adic Zauner property at `(p, d, γ)`. -/
@[expose] def PadicZaunerConjectureFor (p d : ℕ) [Fact p.Prime] (γ : ℝ) : Prop :=
  ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsPadicZaunerFamily p d γ τ

theorem padicZaunerConjectureFor_def (p d : ℕ) [Fact p.Prime] (γ : ℝ) :
    PadicZaunerConjectureFor p d γ =
      ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsPadicZaunerFamily p d γ τ := rfl

@[simp, grind =]
theorem padicZaunerConjectureFor_iff (p d : ℕ) [Fact p.Prime] (γ : ℝ) :
    PadicZaunerConjectureFor p d γ ↔
      ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsPadicZaunerFamily p d γ τ := Iff.rfl

/-- Strong `p`-adic Zauner property at `(p, d, γ)`. -/
@[expose] def PadicZaunerConjectureStrongFor (p d : ℕ) [Fact p.Prime] (γ : ℝ) : Prop :=
  ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsStrongPadicZaunerFamily p d γ τ

theorem padicZaunerConjectureStrongFor_def (p d : ℕ) [Fact p.Prime] (γ : ℝ) :
    PadicZaunerConjectureStrongFor p d γ =
      ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsStrongPadicZaunerFamily p d γ τ := rfl

@[simp, grind =]
theorem padicZaunerConjectureStrongFor_iff (p d : ℕ) [Fact p.Prime] (γ : ℝ) :
    PadicZaunerConjectureStrongFor p d γ ↔
      ∃ τ : Fin (d ^ 2) → Fin d → ℚ_[p], IsStrongPadicZaunerFamily p d γ τ := Iff.rfl

/-- Predicate for a `p`-adic equiangular configuration of `n` vectors in `ℚ_[p]^d` (`0 < d`,
`0 < n`, `0 < γ`) with common self-pairing `a` and off-diagonal squared norm `γ`. -/
@[expose] def IsPadicEquiangularWith (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (d n : ℕ) (γ : ℝ)
    (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  0 < d ∧ 0 < n ∧ 0 < γ ∧ (∀ j : Fin n, padicInner (τ j) (τ j) = a) ∧
    (∀ j k : Fin n, j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ)

theorem isPadicEquiangularWith_def (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (d n : ℕ) (γ : ℝ)
    (τ : Fin n → Fin d → ℚ_[p]) :
    IsPadicEquiangularWith p a d n γ τ =
      (0 < d ∧ 0 < n ∧ 0 < γ ∧ (∀ j : Fin n, padicInner (τ j) (τ j) = a) ∧
        (∀ j k : Fin n, j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ)) := rfl

@[grind =]
theorem isPadicEquiangularWith_iff (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (d n : ℕ) (γ : ℝ)
    (τ : Fin n → Fin d → ℚ_[p]) :
    IsPadicEquiangularWith p a d n γ τ ↔
      0 < d ∧ 0 < n ∧ 0 < γ ∧ (∀ j : Fin n, padicInner (τ j) (τ j) = a) ∧
        (∀ j k : Fin n, j ≠ k → ‖padicInner (τ j) (τ k)‖ ^ 2 = γ) := Iff.rfl

end QuestionsAndConjectures

section WitnessesAndRefutations

/-- Positive witness in arbitrary positive dimension `0 < d` for every prime `p`: the standard
basis vectors `Pi.single j 1` in `ℚ_[p]^d` form a strong `p`-adic Welch equality set with
`n = d`. -/
theorem isStrongPadicWelchEqualitySet_basis (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    IsStrongPadicWelchEqualitySet p d d (fun j : Fin d ↦ Pi.single j (1 : ℚ_[p])) := by
  classical
  refine ⟨⟨hd, hd, fun j ↦ ?_, ⟨1, fun x ↦ ?_⟩, ?_⟩, fun j ↦ ?_⟩
  · rw [padicInner_def]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp
  · ext i
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, padicInner_def]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · have hdiag : maxDiagOffDiag (n := d) ‖(d : ℚ_[p])‖
        (fun j k : Fin d ↦ ‖padicInner (Pi.single j (1 : ℚ_[p])) (Pi.single k 1)‖ ^ 2) =
        ‖(d : ℚ_[p])‖ := by
      refine le_antisymm ?_ (le_maxDiagOffDiag_left _ _)
      refine Finset.max'_le _ _ _ fun r hr ↦ ?_
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
        have hzero : padicInner (Pi.single q.1 (1 : ℚ_[p])) (Pi.single q.2 1) = 0 := by
          rw [padicInner_def]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi1 : i = q.1
          · subst hi1
            simp [Pi.single_eq_of_ne hne]
          · simp [Pi.single_eq_of_ne hi1]
        dsimp only
        rw [hzero, norm_zero, zero_pow two_ne_zero]
        exact norm_nonneg _
    have hd_ne : ‖(d : ℚ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hd.ne')
    rw [hdiag, sq, mul_div_cancel_right₀ _ hd_ne]
  · rw [Pi.norm_def]
    have hsup :
        Finset.univ.sup (fun i : Fin d ↦ ‖(Pi.single j 1 : Fin d → ℚ_[p]) i‖₊) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      · exact (le_of_eq (by simp : (1 : NNReal) =
            ‖(Pi.single j 1 : Fin d → ℚ_[p]) j‖₊)).trans
          (Finset.le_sup (f := fun i : Fin d ↦ ‖(Pi.single j 1 : Fin d → ℚ_[p]) i‖₊)
            (Finset.mem_univ j))
    rw [hsup, NNReal.coe_one]

/-- Positive `n > d` non-degenerate witness for `p`-adic Welch equality sets: for every odd prime
`p ≠ 2`, repeating the standard basis of `ℚ_[p]^2` twice gives a `4`-vector strong `p`-adic
Welch equality set in dimension `2`. -/
theorem isStrongPadicWelchEqualitySet_double_fin_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsStrongPadicWelchEqualitySet p 2 4
      ![ ![1, 0], ![0, 1], ![1, 0], ![0, 1] ] := by
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    have hndvd : ¬ p ∣ 2 := fun h ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact (Fact.out : Nat.Prime p).ne_one h1
      · exact hp h2
    have hv : Padic.valuation (2 : ℚ_[p]) = 0 := by
      change Padic.valuation ((2 : ℕ) : ℚ_[p]) = 0
      rw [Padic.valuation_natCast]
      exact_mod_cast multiplicity_eq_zero_of_not_dvd hndvd
    rw [Padic.norm_eq_zpow_neg_valuation (by norm_num), hv, neg_zero, zpow_zero]
  have h4_norm : ‖(4 : ℚ_[p])‖ = 1 := by
    have h4eq : (4 : ℚ_[p]) = 2 * 2 := by norm_num
    rw [h4eq, norm_mul, h2_norm, one_mul]
  let τ : Fin 4 → Fin 2 → ℚ_[p] := ![ ![1, 0], ![0, 1], ![1, 0], ![0, 1] ]
  change IsStrongPadicWelchEqualitySet p 2 4 τ
  refine ⟨⟨by norm_num, by norm_num, fun j ↦ ?_, ⟨2, fun x ↦ ?_⟩, ?_⟩, fun j ↦ ?_⟩
  · fin_cases j <;> (rw [padicInner_def, Fin.sum_univ_two]; simp [τ])
  · have h0 : padicInner x (τ 0) = x 0 := by
      rw [padicInner_def, Fin.sum_univ_two]; simp [τ]
    have h1 : padicInner x (τ 1) = x 1 := by
      rw [padicInner_def, Fin.sum_univ_two]; simp [τ]
    have h2 : padicInner x (τ 2) = x 0 := by
      rw [padicInner_def, Fin.sum_univ_two]; simp [τ]
    have h3 : padicInner x (τ 3) = x 1 := by
      rw [padicInner_def, Fin.sum_univ_two]; simp [τ]
    ext i
    fin_cases i
    · rw [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, h1, h2, h3]
      simp only [τ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring
    · rw [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, h1, h2, h3]
      simp only [τ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one,
        Fin.isValue, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      ring
  · have hmax : maxDiagOffDiag (n := 4) ‖((4 : ℕ) : ℚ_[p])‖
        (fun j k : Fin 4 ↦ ‖padicInner (τ j) (τ k)‖ ^ 2) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact_mod_cast h4_norm.le
        · rcases Finset.mem_image.mp hr with ⟨⟨q1, q2⟩, -, rfl⟩
          dsimp only
          fin_cases q1 <;> fin_cases q2 <;>
            (rw [padicInner_def, Fin.sum_univ_two]; simp [τ])
      · exact_mod_cast (le_of_eq h4_norm.symm).trans (le_maxDiagOffDiag_left _ _)
    rw [hmax]
    push_cast
    rw [h4_norm, h2_norm]
    norm_num
  · rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun a : Fin 2 ↦ ‖τ j a‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
      · fin_cases j <;> fin_cases a <;> simp [τ]
      · fin_cases j
        · exact (le_of_eq (by dsimp [τ]; simp : (1 : NNReal) = ‖τ 0 0‖₊)).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 0 a‖₊) (Finset.mem_univ 0))
        · exact (le_of_eq (by dsimp [τ]; simp : (1 : NNReal) = ‖τ 1 1‖₊)).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 1 a‖₊) (Finset.mem_univ 1))
        · exact (le_of_eq (by dsimp [τ]; simp : (1 : NNReal) = ‖τ 2 0‖₊)).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 2 a‖₊) (Finset.mem_univ 0))
        · exact (le_of_eq (by dsimp [τ]; simp : (1 : NNReal) = ‖τ 3 1‖₊)).trans
            (Finset.le_sup (f := fun a : Fin 2 ↦ ‖τ 3 a‖₊) (Finset.mem_univ 1))
    rw [hsup, NNReal.coe_one]

/-- Positive witness at `d = 1` for every prime `p`: the singleton vector `(1) ∈ ℚ_[p]^1`
satisfies both the strong `p`-adic Welch-equality property and the strong `p`-adic Zauner
property for every `γ`. -/
theorem isStrongPadicWelchEqualitySet_one (p : ℕ) [Fact p.Prime] :
    IsStrongPadicWelchEqualitySet p 1 1 (fun _ _ ↦ (1 : ℚ_[p])) := by
  refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun _ ↦ ?_, ⟨1, fun x ↦ ?_⟩, ?_⟩, fun _ ↦ ?_⟩
  · rw [padicInner_def]
    simp
  · ext i
    fin_cases i
    simp [dotProduct]
  · simp [maxDiagOffDiag_def]
  · rw [Pi.norm_def]
    simp

/-- Positive `d = 1` strong `p`-adic Zauner witness for every prime `p` and every `γ`. -/
theorem padicZaunerConjectureStrongFor_one (p : ℕ) [Fact p.Prime] (γ : ℝ) :
    PadicZaunerConjectureStrongFor p 1 γ := by
  refine ⟨fun _ _ ↦ (1 : ℚ_[p]),
    ⟨Nat.zero_lt_one, fun _ ↦ ?_, ⟨1, fun x ↦ ?_⟩, fun j k hjk ↦ ?_⟩, fun _ ↦ ?_⟩
  · rw [padicInner_def]
    simp
  · ext i
    fin_cases i
    simp [dotProduct]
  · exact False.elim (hjk (Fin.ext (by omega)))
  · rw [Pi.norm_def]
    simp

/-- Key algebraic identity for any 4 vectors in `K^2` (`CharZero K`) satisfying
`⟨τ_j, τ_j⟩ = 1` and `∑ j, ⟨x, τ_j⟩ τ_j = b • x`: doubling the angles
`c_j = x_j^2 - y_j^2`, `s_j = 2 x_j y_j` gives four points on `x^2 + y^2 = 1` summing to `0`, whose
3-by-3 Gram determinant factorizes as `16 * ⟨τ₀, τ₁⟩^2 * ⟨τ₀, τ₂⟩^2 * ⟨τ₁, τ₂⟩^2 = 0`. -/
theorem exists_padicInner_eq_zero_of_tight_fin_four {K : Type*} [Field K] [CharZero K]
    (τ : Fin 4 → Fin 2 → K) (hdiag : ∀ j : Fin 4, padicInner (τ j) (τ j) = 1) {b : K}
    (hframe : ∀ x : Fin 2 → K, (∑ j : Fin 4, padicInner x (τ j) • τ j) = b • x) :
    ∃ j k : Fin 4, j ≠ k ∧ padicInner (τ j) (τ k) = 0 := by
  let x : Fin 4 → K := fun j ↦ τ j 0
  let y : Fin 4 → K := fun j ↦ τ j 1
  have hxy_unit : ∀ j : Fin 4, x j ^ 2 + y j ^ 2 = 1 := fun j ↦ by
    have hj := hdiag j
    rw [padicInner_def, Fin.sum_univ_two] at hj
    simpa [x, y, sq] using hj
  have hbasis0 : ![ (1 : K), 0 ] 0 = 1 ∧ ![ (1 : K), 0 ] 1 = 0 := by simp
  have hbasis1 : ![ (0 : K), 1 ] 0 = 0 ∧ ![ (0 : K), 1 ] 1 = 1 := by simp
  have hx0 := congrFun (hframe ![1, 0]) 0
  have hx1 := congrFun (hframe ![1, 0]) 1
  have hy1 := congrFun (hframe ![0, 1]) 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicInner_def, Fin.sum_univ_two,
    hbasis0.1, hbasis0.2, hbasis1.1, hbasis1.2, one_mul, zero_mul, add_zero, zero_add,
    mul_one] at hx0 hx1 hy1
  have hsum_x2 : ∑ j : Fin 4, x j ^ 2 = b := by
    simpa [x, sq] using hx0
  have hsum_xy : ∑ j : Fin 4, x j * y j = 0 := by
    simpa [x, y] using hx1
  have hsum_y2 : ∑ j : Fin 4, y j ^ 2 = b := by
    simpa [y, sq] using hy1
  let c : Fin 4 → K := fun j ↦ x j ^ 2 - y j ^ 2
  let s : Fin 4 → K := fun j ↦ 2 * x j * y j
  have hcs_unit : ∀ j : Fin 4, c j ^ 2 + s j ^ 2 = 1 := fun j ↦ by
    dsimp [c, s]
    linear_combination (x j ^ 2 + y j ^ 2 + 1) * hxy_unit j
  have hsum_c : c 0 + c 1 + c 2 + c 3 = 0 := by
    have hc : ∑ j : Fin 4, c j = 0 := by
      simp only [c, Finset.sum_sub_distrib, hsum_x2, hsum_y2, sub_self]
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hsum_s : s 0 + s 1 + s 2 + s 3 = 0 := by
    have hs : ∑ j : Fin 4, s j = 0 := by
      simp only [s]
      rw [show (∑ j : Fin 4, 2 * x j * y j) = 2 * ∑ j : Fin 4, x j * y j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hsum_xy, mul_zero]
    simpa [Fin.sum_univ_four, add_assoc] using hs
  let d01 : K := c 0 * c 1 + s 0 * s 1
  let d02 : K := c 0 * c 2 + s 0 * s 2
  let d12 : K := c 1 * c 2 + s 1 * s 2
  have hc3 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hsum_c
  have hs3 : s 3 = -(s 0 + s 1 + s 2) := by linear_combination hsum_s
  have hc3s3 := hcs_unit 3
  rw [hc3, hs3] at hc3s3
  have hsum_dots : d01 + d02 + d12 = -1 := by
    have h0 := hcs_unit 0
    have h1 := hcs_unit 1
    have h2 := hcs_unit 2
    dsimp [d01, d02, d12]
    linear_combination (hc3s3 - h0 - h1 - h2) / 2
  have hgram_zero : 1 - d12 ^ 2 - d01 ^ 2 - d02 ^ 2 + 2 * d01 * d02 * d12 = 0 := by
    have hpoly : (c 0 ^ 2 + s 0 ^ 2) * ((c 1 ^ 2 + s 1 ^ 2) * (c 2 ^ 2 + s 2 ^ 2) - d12 ^ 2) -
        d01 * (d01 * (c 2 ^ 2 + s 2 ^ 2) - d12 * d02) +
        d02 * (d01 * d12 - (c 1 ^ 2 + s 1 ^ 2) * d02) = 0 := by
      dsimp [d01, d02, d12]; ring
    have h0 := hcs_unit 0
    have h1 := hcs_unit 1
    have h2 := hcs_unit 2
    rw [h0, h1, h2] at hpoly
    linear_combination hpoly
  have hfact : 2 * (d01 + 1) * (d02 + 1) * (d12 + 1) = 0 := by
    have hd12 : d12 = -(d01 + d02 + 1) := by linear_combination hsum_dots
    rw [hd12] at hgram_zero ⊢
    rw [← hgram_zero]
    ring
  have hdouble : ∀ j k : Fin 4,
      (c j * c k + s j * s k) + 1 = 2 * padicInner (τ j) (τ k) ^ 2 := fun j k ↦ by
    have hjk : padicInner (τ j) (τ k) = x j * x k + y j * y k := by
      rw [padicInner_def, Fin.sum_univ_two]
    rw [hjk]
    dsimp [c, s]
    have hj := hxy_unit j
    have hk := hxy_unit k
    have hid : ((x j ^ 2 - y j ^ 2) * (x k ^ 2 - y k ^ 2) + 2 * x j * y j * (2 * x k * y k)) + 1 =
        2 * (x j * x k + y j * y k) ^ 2 - (x j ^ 2 + y j ^ 2) * (x k ^ 2 + y k ^ 2) + 1 := by
      ring
    rw [hid, hj, hk]
    ring
  have hprod : 16 * (padicInner (τ 0) (τ 1) ^ 2 *
      padicInner (τ 0) (τ 2) ^ 2 * padicInner (τ 1) (τ 2) ^ 2) = 0 := by
    have e01 := hdouble 0 1
    have e02 := hdouble 0 2
    have e12 := hdouble 1 2
    change d01 + 1 = 2 * padicInner (τ 0) (τ 1) ^ 2 at e01
    change d02 + 1 = 2 * padicInner (τ 0) (τ 2) ^ 2 at e02
    change d12 + 1 = 2 * padicInner (τ 1) (τ 2) ^ 2 at e12
    linear_combination hfact + (-2 * (d02 + 1) * (d12 + 1)) * e01 +
      (-4 * padicInner (τ 0) (τ 1) ^ 2 * (d12 + 1)) * e02 +
      (-8 * padicInner (τ 0) (τ 1) ^ 2 * padicInner (τ 0) (τ 2) ^ 2) * e12
  have h012 : padicInner (τ 0) (τ 1) = 0 ∨ padicInner (τ 0) (τ 2) = 0 ∨
      padicInner (τ 1) (τ 2) = 0 := by
    have h16 : (16 : K) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h16) with h12 | h23
    · rcases mul_eq_zero.mp h12 with h01 | h02
      · exact Or.inl (sq_eq_zero_iff.mp h01)
      · exact Or.inr (Or.inl (sq_eq_zero_iff.mp h02))
    · exact Or.inr (Or.inr (sq_eq_zero_iff.mp h23))
  rcases h012 with h01 | h02 | h12
  · exact ⟨0, 1, by decide, h01⟩
  · exact ⟨0, 2, by decide, h02⟩
  · exact ⟨1, 2, by decide, h12⟩

/-- **Unconditional refutation of the `p`-adic Zauner property at `d = 2`**: for every prime `p`
and every target value `γ : ℝ` (including `γ = 0`, `γ = ‖(4 : ℚ_[p])‖`, and
`γ = ‖(4 : ℚ_[p])‖ ^ 2 / ‖(2 : ℚ_[p])‖`), there is no `4`-vector `p`-adic Zauner family in
`ℚ_[p]^2` with off-diagonal squared norm `γ`. -/
theorem not_padicZaunerConjectureFor_two (p : ℕ) [Fact p.Prime] (γ : ℝ) :
    ¬ PadicZaunerConjectureFor p 2 γ := by
  rintro ⟨τ, _, hdiag, ⟨b, hframe⟩, hoff⟩
  by_cases hγ : γ = 0
  · have hoff_zero : ∀ j k : Fin (2 ^ 2), j ≠ k → padicInner (τ j) (τ k) = 0 := fun j k hjk ↦ by
      have hsq : ‖padicInner (τ j) (τ k)‖ ^ 2 = 0 := (hoff j k hjk).trans hγ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hli : LinearIndependent ℚ_[p] τ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hlin := congrArg (padicInnerLinear (τ k)) hg
      simp only [map_sum, map_smul, padicInnerLinear_apply, smul_eq_mul] at hlin
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hoff_zero j k hjk, mul_zero])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))] at hlin
      rw [hdiag k, mul_one] at hlin
      simpa using hlin
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Module.finrank_self, smul_eq_mul, mul_one] at hle
    omega
  · obtain ⟨j, k, hjk, hzero⟩ := exists_padicInner_eq_zero_of_tight_fin_four τ hdiag hframe
    have hsq : ‖padicInner (τ j) (τ k)‖ ^ 2 = γ := hoff j k hjk
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
    exact hγ hsq.symm

/-- **Unconditional refutation of the strong `p`-adic Zauner property at `d = 2`** for every
prime `p` and every `γ : ℝ`. -/
theorem not_padicZaunerConjectureStrongFor_two (p : ℕ) [Fact p.Prime] (γ : ℝ) :
    ¬ PadicZaunerConjectureStrongFor p 2 γ := by
  intro ⟨τ, hτ, _⟩
  exact not_padicZaunerConjectureFor_two p γ ⟨τ, hτ⟩

/-- Specialization of the `d = 2` refutation to `γ = ‖(2 ^ 2 : ℚ_[p])‖` (`n = d^2`). -/
theorem not_padicZaunerConjectureFor_two_norm_sq (p : ℕ) [Fact p.Prime] :
    ¬ PadicZaunerConjectureFor p 2 ‖((2 ^ 2 : ℕ) : ℚ_[p])‖ :=
  not_padicZaunerConjectureFor_two p _

/-- Specialization of the `d = 2` refutation to `γ = ‖(2 ^ 2 : ℚ_[p])‖^2 / ‖(2 : ℚ_[p])‖`
(the Welch equality value). -/
theorem not_padicZaunerConjectureFor_two_welch (p : ℕ) [Fact p.Prime] :
    ¬ PadicZaunerConjectureFor p 2
      (‖((2 ^ 2 : ℕ) : ℚ_[p])‖ ^ 2 / ‖((2 : ℕ) : ℚ_[p])‖) :=
  not_padicZaunerConjectureFor_two p _

/-- **Universal refutation of the weak `p`-adic Zauner conjecture**: for every prime `p` and
every target family `γ : ℕ → ℝ`, `PadicZaunerConjectureFor p d (γ d)` cannot hold for all
`d > 0`. -/
theorem not_forall_padicZaunerConjectureFor (p : ℕ) [Fact p.Prime] (γ : ℕ → ℝ) :
    ¬ ∀ d : ℕ, 0 < d → PadicZaunerConjectureFor p d (γ d) :=
  fun h ↦ not_padicZaunerConjectureFor_two p (γ 2) (h 2 (by omega))

/-- **Universal refutation of the strong `p`-adic Zauner conjecture**: for every prime `p` and
every target family `γ : ℕ → ℝ`, `PadicZaunerConjectureStrongFor p d (γ d)` cannot hold for all
`d > 0`. -/
theorem not_forall_padicZaunerConjectureStrongFor (p : ℕ) [Fact p.Prime] (γ : ℕ → ℝ) :
    ¬ ∀ d : ℕ, 0 < d → PadicZaunerConjectureStrongFor p d (γ d) :=
  fun h ↦ not_padicZaunerConjectureStrongFor_two p (γ 2) (h 2 (by omega))

/-- **Universal refutation of the weak `p`-adic Zauner conjecture (existential target)**: for
every prime `p`, even permitting an arbitrary dimension-dependent target `γ : ℝ`,
`∃ γ : ℝ, PadicZaunerConjectureFor p d γ` fails at `d = 2`. -/
theorem not_forall_exists_padicZaunerConjectureFor (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d → ∃ γ : ℝ, PadicZaunerConjectureFor p d γ :=
  fun h ↦ let ⟨γ, hγ⟩ := h 2 (by omega); not_padicZaunerConjectureFor_two p γ hγ

/-- **Universal refutation of the strong `p`-adic Zauner conjecture (existential target)**: for
every prime `p`, even permitting an arbitrary dimension-dependent target `γ : ℝ`,
`∃ γ : ℝ, PadicZaunerConjectureStrongFor p d γ` fails at `d = 2`. -/
theorem not_forall_exists_padicZaunerConjectureStrongFor (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d → ∃ γ : ℝ, PadicZaunerConjectureStrongFor p d γ :=
  fun h ↦ let ⟨γ, hγ⟩ := h 2 (by omega); not_padicZaunerConjectureStrongFor_two p γ hγ

/-- **Universal refutation of the weak `p`-adic Zauner conjecture (`n = d^2` specialization)** for
every prime `p`. -/
theorem not_forall_padicZaunerConjectureFor_norm_sq (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d → PadicZaunerConjectureFor p d ‖((d ^ 2 : ℕ) : ℚ_[p])‖ :=
  not_forall_padicZaunerConjectureFor p _

/-- **Universal refutation of the weak `p`-adic Zauner conjecture (Welch-equality
specialization)** for every prime `p`. -/
theorem not_forall_padicZaunerConjectureFor_welch (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d →
      PadicZaunerConjectureFor p d (‖((d ^ 2 : ℕ) : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖) :=
  not_forall_padicZaunerConjectureFor p _

/-- **Universal refutation of the strong `p`-adic Zauner conjecture (`n = d^2` specialization)**
for every prime `p`. -/
theorem not_forall_padicZaunerConjectureStrongFor_norm_sq (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d → PadicZaunerConjectureStrongFor p d ‖((d ^ 2 : ℕ) : ℚ_[p])‖ :=
  not_forall_padicZaunerConjectureStrongFor p _

/-- **Universal refutation of the strong `p`-adic Zauner conjecture (Welch-equality
specialization)** for every prime `p`. -/
theorem not_forall_padicZaunerConjectureStrongFor_welch (p : ℕ) [Fact p.Prime] :
    ¬ ∀ d : ℕ, 0 < d →
      PadicZaunerConjectureStrongFor p d (‖((d ^ 2 : ℕ) : ℚ_[p])‖ ^ 2 / ‖(d : ℚ_[p])‖) :=
  not_forall_padicZaunerConjectureStrongFor p _

/-- Positive non-degenerate witness for the `p`-adic equiangular line predicate: for every prime
`p`, the three vectors `(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)` in `ℚ_[p]^3` satisfy
`⟨τ_j, τ_j⟩ = 2` for all `j` and `‖⟨τ_j, τ_k⟩‖ ^ 2 = 1` for all `j ≠ k`. -/
theorem isPadicEquiangularWith_three_in_three (p : ℕ) [Fact p.Prime] :
    IsPadicEquiangularWith p 2 3 3 1 ![ ![1, 1, 0], ![1, 0, 1], ![0, 1, 1] ] := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j <;> (rw [padicInner_def, Fin.sum_univ_three]; simp; norm_num)
  · fin_cases j <;> fin_cases k <;>
      first | exact False.elim (hjk rfl) | (rw [padicInner_def, Fin.sum_univ_three]; simp)

/-- **Arbitrarily large `p`-adic equiangular families over `ℚ_[5]^3`**: for `p = 5` and every
`n > 0`, choosing `i ∈ ℤ_[5]` with `i^2 = -1` (by Hensel's lemma) yields `n` pairwise
non-collinear unit-norm vectors `τ j = (1, j, j • i) ∈ ℚ_[5]^3` with `⟨τ_j, τ_j⟩ = 1` and
`‖⟨τ_j, τ_k⟩‖^2 = 1` for all `j ≠ k`. In particular, no universal finite `p`-adic Gerzon bound
holds without additional constraints. -/
theorem exists_isPadicEquiangularWith_five {p : ℕ} [Fact p.Prime] (hp : p = 5) (n : ℕ)
    (hn : 0 < n) :
    ∃ τ : Fin n → Fin 3 → ℚ_[p],
      IsPadicEquiangularWith p 1 3 n 1 τ ∧
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
      (∀ j k : Fin n, j ≠ k → ∀ c : ℚ_[p], τ j ≠ c • τ k) := by
  subst hp
  have hz : ∃ z : ℤ_[5], z ^ 2 + 1 = 0 := by
    let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
    have hF : Polynomial.aeval (2 : ℤ_[5]) F = 5 := by simp [F]; norm_num
    have hF' : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F) = 4 := by
      simp [F]; norm_num
    have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
      rw [← PadicInt.norm_coe]
      exact_mod_cast Padic.norm_p (p := 5)
    have h4 : (4 / 5 : ℝ) ≤ ‖(4 : ℤ_[5])‖ := by
      have htri : ‖(1 : ℤ_[5])‖ ≤ ‖(5 : ℤ_[5])‖ + ‖(4 : ℤ_[5])‖ := by
        have h1 : (1 : ℤ_[5]) = 5 - 4 := by norm_num
        rw [h1]
        exact norm_sub_le (5 : ℤ_[5]) 4
      rw [norm_one, h5] at htri
      linarith
    have hnorm : ‖Polynomial.aeval (2 : ℤ_[5]) F‖ <
        ‖Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := by
      rw [hF, hF', h5]
      nlinarith
    obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
    exact ⟨z, by simpa [F] using hz⟩
  obtain ⟨z, hz⟩ := hz
  let i : ℚ_[5] := (z : ℚ_[5])
  have hi_sq : i ^ 2 + 1 = 0 := by
    have h := congrArg (PadicInt.Coe.ringHom (p := 5)) hz
    simpa [i] using h
  have hi_norm : ‖i‖ ≤ 1 := z.norm_le_one
  let τ : Fin n → Fin 3 → ℚ_[5] := fun j ↦ ![(1 : ℚ_[5]), (j.1 : ℚ_[5]), (j.1 : ℚ_[5]) * i]
  have hinner : ∀ j k : Fin n, padicInner (τ j) (τ k) = 1 := fun j k ↦ by
    rw [padicInner_def, Fin.sum_univ_three]
    dsimp [τ]
    have h1i : 1 + i ^ 2 = 0 := by linear_combination hi_sq
    calc (1 : ℚ_[5]) * 1 + (j.1 : ℚ_[5]) * (k.1 : ℚ_[5]) +
          ((j.1 : ℚ_[5]) * i) * ((k.1 : ℚ_[5]) * i)
        = 1 + (j.1 : ℚ_[5]) * (k.1 : ℚ_[5]) * (1 + i ^ 2) := by ring
      _ = 1 := by rw [h1i, mul_zero, add_zero]
  refine ⟨τ, ⟨by norm_num, hn, by norm_num, fun j ↦ hinner j j, fun j k _ ↦ by
    rw [hinner j k, norm_one, one_pow]⟩, fun j ↦ ?_, fun j k hjk c hcol ↦ ?_⟩
  · rw [Pi.norm_def]
    have hj_norm : ‖(j.1 : ℚ_[5])‖ ≤ 1 := by
      have h := (j.1 : ℤ_[5]).norm_le_one
      rw [← PadicInt.norm_coe] at h
      simpa using h
    have hji_norm : ‖(j.1 : ℚ_[5]) * i‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖(j.1 : ℚ_[5])‖ * ‖i‖ ≤ 1 * 1 := mul_le_mul hj_norm hi_norm (norm_nonneg i) zero_le_one
        _ = 1 := one_mul 1
    have hsup : Finset.univ.sup (fun a : Fin 3 ↦ ‖τ j a‖₊) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun a _ ↦ ?_
        fin_cases a
        · simp [τ]
        · exact_mod_cast hj_norm
        · exact_mod_cast hji_norm
      · exact (le_of_eq (by simp [τ] : (1 : NNReal) = ‖τ j 0‖₊)).trans
          (Finset.le_sup (f := fun a : Fin 3 ↦ ‖τ j a‖₊) (Finset.mem_univ (0 : Fin 3)))
    rw [hsup, NNReal.coe_one]
  · have h0 := congrFun hcol 0
    have h1 := congrFun hcol 1
    dsimp [τ] at h0 h1
    rw [mul_one] at h0
    have hc : c = 1 := h0.symm
    subst hc
    rw [one_mul] at h1
    exact hjk (Fin.ext (Nat.cast_injective h1))

end WitnessesAndRefutations

end Papers.arxiv_2209_06763
