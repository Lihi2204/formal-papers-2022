module

/- Source paper attribution (adapted work):
Kiko Kawamura and Tobey Mathis, "Delta-revolving sequences and self-similar sets in the plane",
arXiv:2208.08505v1 (https://arxiv.org/abs/2208.08505), Copyright (c) 2022 Kiko Kawamura and
Tobey Mathis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode; see Section 5 disclaimer of
warranties / provided without warranties). This Lean 4 formalization is an AI-generated
adaptation; the authors have not reviewed or endorsed this work (non-endorsement). -/
public import Papers.arxiv_2208_08505.RevolvingSequences

/-!
# Concrete Generalized, $\Delta$-Revolving, and $\Delta_0$-Revolving Sequence Examples

This module formalizes the concrete sequence examples and explicit digit-set calculation from
Sections 2 and 4 of Kawamura and Mathis (`arXiv:2208.08505v1`):

1. **Digit set for $\theta = \pi / 3$**:
   `Papers.arxiv_2208_08505.deltaThetaSet_pi_div_three_eq` computes
   $\Delta_{\pi/3} = \{0, 1, e^{i\pi/3}, e^{2\pi i/3}, e^{i\pi}, e^{4\pi i/3}, e^{5\pi i/3}\}$.
2. **Generalized revolving sequence witness**:
   `Papers.arxiv_2208_08505.example23Seq` and `Papers.arxiv_2208_08505.example23Seq_mem`
   verify that $(0, 1, e^{i\pi/3}, 0, e^{2\pi i/3}, 0, 0, e^{i\pi}, e^{4\pi i/3}, 0, \dots)$
   belongs to $W_{\pi/3}$.
3. **$\Delta$-revolving sequence witness**:
   `Papers.arxiv_2208_08505.example29Seq`, `Papers.arxiv_2208_08505.example29Seq_mem`, and
   `Papers.arxiv_2208_08505.example29Seq_mem_one` verify that
   $(1, e^{i\pi}, e^{i\pi}, e^{i(\pi + 2\pi/3)}, e^{i(\pi + 2\pi/3)}, e^{i(\pi + 2\pi/3)},
   e^{2\pi i/3}, \dots)$ belongs to $W^\Delta$ and $W_1^\Delta$ for $\Theta = (0, \pi, 2\pi/3)$.
4. **$\Delta_0$-revolving sequence witness**:
   `Papers.arxiv_2208_08505.deltaZeroGroup_example27Angles_eq`,
   `Papers.arxiv_2208_08505.example42Seq`, and `Papers.arxiv_2208_08505.example42Seq_mem`
   compute $\Delta_0(\Theta)$ and verify that
   $(1, e^{i\pi}, 0, e^{i(\pi + 2\pi/3)}, 0, 0, e^{2\pi i/3}, 0, \dots)$ belongs to
   $W^{\Delta_0}$ for $\Theta = (0, \pi, 2\pi/3)$.

## Main declarations

- `Papers.arxiv_2208_08505.deltaThetaSet_pi_div_three_eq`
- `Papers.arxiv_2208_08505.example23Seq`, `Papers.arxiv_2208_08505.example23Seq_def`,
  `Papers.arxiv_2208_08505.example23Seq_mem`
- `Papers.arxiv_2208_08505.example29Seq`, `Papers.arxiv_2208_08505.example29Seq_def`,
  `Papers.arxiv_2208_08505.example29Seq_mem`, `Papers.arxiv_2208_08505.example29Seq_mem_one`
- `Papers.arxiv_2208_08505.deltaZeroGroup_example27Angles_eq`
- `Papers.arxiv_2208_08505.example42Seq`, `Papers.arxiv_2208_08505.example42Seq_def`,
  `Papers.arxiv_2208_08505.example42Seq_mem`

## Source correspondence

- `8-16-2022-delta-revolving.tex`:
  - Section 2:
    - Example 2.3:
      `Papers.arxiv_2208_08505.deltaThetaSet_pi_div_three_eq`,
      `Papers.arxiv_2208_08505.example23Seq`,
      `Papers.arxiv_2208_08505.example23Seq_mem`.
    - Example 2.9:
      `Papers.arxiv_2208_08505.example29Seq`,
      `Papers.arxiv_2208_08505.example29Seq_mem`,
      `Papers.arxiv_2208_08505.example29Seq_mem_one`.
  - Section 4:
    - Example 4.2:
      `Papers.arxiv_2208_08505.deltaZeroGroup_example27Angles_eq`,
      `Papers.arxiv_2208_08505.example42Seq`,
      `Papers.arxiv_2208_08505.example42Seq_mem`.

## Formalization notes

- Sequences are $0$-indexed (`ℕ → ℂ`).
-/

public section

namespace Papers.arxiv_2208_08505

section DigitSetWitness

/-- Explicit 7-element enumeration of `deltaThetaSet (Real.pi / 3)`. -/
theorem deltaThetaSet_pi_div_three_eq :
    deltaThetaSet (Real.pi / 3) =
      {0, 1,
       Complex.exp ((Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((Real.pi : ℂ) * Complex.I),
       Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((5 * Real.pi / 3 : ℂ) * Complex.I)} := by
  ext z
  rw [mem_deltaThetaSet_iff, revolvingOrder_pi_div_three]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact .inl rfl
    · interval_cases k
      · exact .inr (.inl (by simp))
      · exact .inr (.inr (.inl (by push_cast; simp)))
      · exact .inr (.inr (.inr (.inl (by push_cast; congr 1; ring))))
      · exact .inr (.inr (.inr (.inr (.inl (by push_cast; congr 1; ring)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (by push_cast; congr 1; ring))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (by push_cast; congr 1; ring))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨0, by decide, by simp⟩
    · exact .inr ⟨1, by decide, by push_cast; simp⟩
    · exact .inr ⟨2, by decide, by push_cast; congr 1; ring⟩
    · exact .inr ⟨3, by decide, by push_cast; congr 1; ring⟩
    · exact .inr ⟨4, by decide, by push_cast; congr 1; ring⟩
    · exact .inr ⟨5, by decide, by push_cast; congr 1; ring⟩

end DigitSetWitness

section GeneralizedWitness

/-- The concrete generalized revolving sequence
`(0, 1, exp(iπ/3), 0, exp(2πi/3), 0, 0, exp(iπ), exp(4πi/3), 0, ...)` for `θ = π / 3`. -/
noncomputable def example23Seq (n : ℕ) : ℂ :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)
  | 3 => 0
  | 4 => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
  | 5 => 0
  | 6 => 0
  | 7 => Complex.exp ((Real.pi : ℂ) * Complex.I)
  | 8 => Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I)
  | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2208_08505.example23Seq`. -/
lemma example23Seq_def (n : ℕ) :
    example23Seq n =
      match n with
      | 0 => 0
      | 1 => 1
      | 2 => Complex.exp ((Real.pi / 3 : ℂ) * Complex.I)
      | 3 => 0
      | 4 => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
      | 5 => 0
      | 6 => 0
      | 7 => Complex.exp ((Real.pi : ℂ) * Complex.I)
      | 8 => Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I)
      | _ => 0 :=
  example23Seq.eq_def n

private lemma example23Seq_one : example23Seq 1 = 1 := rfl
private lemma example23Seq_two : example23Seq 2 = Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) :=
  rfl
private lemma example23Seq_four :
    example23Seq 4 = Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) := rfl
private lemma example23Seq_seven : example23Seq 7 = Complex.exp ((Real.pi : ℂ) * Complex.I) := rfl

private lemma lastNonzero_example23Seq_one : lastNonzero example23Seq 1 = 1 :=
  lastNonzero_eq_self (by simp [example23Seq_one])

private lemma lastNonzero_example23Seq_three : lastNonzero example23Seq 3 = 2 := by
  have h3 : example23Seq 3 = 0 := rfl
  have h2 : example23Seq 2 ≠ 0 := by
    rw [example23Seq_two]
    exact Complex.exp_ne_zero _
  rw [lastNonzero_succ_of_eq_zero h3, lastNonzero_eq_self h2]

private lemma lastNonzero_example23Seq_six : lastNonzero example23Seq 6 = 4 := by
  have h6 : example23Seq 6 = 0 := rfl
  have h5 : example23Seq 5 = 0 := rfl
  have h4 : example23Seq 4 ≠ 0 := by
    rw [example23Seq_four]
    exact Complex.exp_ne_zero _
  rw [lastNonzero_succ_of_eq_zero h6, lastNonzero_succ_of_eq_zero h5, lastNonzero_eq_self h4]

private lemma lastNonzero_example23Seq_seven : lastNonzero example23Seq 7 = 7 := by
  have h7 : example23Seq 7 ≠ 0 := by
    rw [example23Seq_seven]
    exact Complex.exp_ne_zero _
  exact lastNonzero_eq_self h7

/-- `example23Seq` belongs to `generalizedRevolvingSeqs (Real.pi / 3)`. -/
theorem example23Seq_mem : example23Seq ∈ generalizedRevolvingSeqs (Real.pi / 3) := by
  rw [mem_generalizedRevolvingSeqs_iff, isGeneralizedRevolvingSeq_iff]
  refine ⟨zero_mem_deltaThetaSet _, fun n ↦ ?_⟩
  have hord : 0 < revolvingOrder (Real.pi / 3) := by
    rw [revolvingOrder_pi_div_three]
    decide
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · refine ⟨fun _ ↦ one_mem_deltaThetaSet hord, ?_⟩
    rintro ⟨j, hj, hjne⟩
    rw [Nat.le_zero.mp hj] at hjne
    exact absurd rfl hjne
  · refine ⟨fun h0 ↦ absurd (h0 1 le_rfl) (by simp [example23Seq_one]), fun _ ↦ .inr ?_⟩
    rw [lastNonzero_example23Seq_one, example23Seq_one, one_mul, example23Seq_two]
    congr 1
    push_cast
    rfl
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inr ?_⟩
    rw [lastNonzero_example23Seq_three, example23Seq_two, ← Complex.exp_add]
    change Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) = _
    congr 1
    push_cast
    ring
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inr ?_⟩
    rw [lastNonzero_example23Seq_six, example23Seq_four, ← Complex.exp_add]
    change Complex.exp ((Real.pi : ℂ) * Complex.I) = _
    congr 1
    push_cast
    ring
  · refine ⟨fun h0 ↦ absurd (h0 1 (by decide)) (by simp [example23Seq_one]), fun _ ↦ .inr ?_⟩
    rw [lastNonzero_example23Seq_seven, example23Seq_seven, ← Complex.exp_add]
    change Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I) = _
    congr 1
    push_cast
    ring
  · refine ⟨fun h0 ↦ absurd (h0 1 (by omega)) (by simp [example23Seq_one]), fun _ ↦ .inl rfl⟩

end GeneralizedWitness

section DeltaWitness

/-- The concrete $\Delta$-revolving sequence `(1, exp(iπ), exp(iπ), exp(i(π+2π/3)),
exp(i(π+2π/3)), exp(i(π+2π/3)), exp(2πi/3), ...)` for `example27Angles`. -/
noncomputable def example29Seq (n : ℕ) : ℂ :=
  match n with
  | 0 => 1
  | 1 => Complex.exp ((Real.pi : ℂ) * Complex.I)
  | 2 => Complex.exp ((Real.pi : ℂ) * Complex.I)
  | 3 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
  | 4 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
  | 5 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
  | _ => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.example29Seq`. -/
lemma example29Seq_def (n : ℕ) :
    example29Seq n =
      match n with
      | 0 => 1
      | 1 => Complex.exp ((Real.pi : ℂ) * Complex.I)
      | 2 => Complex.exp ((Real.pi : ℂ) * Complex.I)
      | 3 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
      | 4 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
      | 5 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
      | _ => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) :=
  example29Seq.eq_def n

/-- `example29Seq` belongs to `deltaRevolvingSeqs example27Angles`. -/
theorem example29Seq_mem : example29Seq ∈ deltaRevolvingSeqs example27Angles := by
  rw [mem_deltaRevolvingSeqs_iff, isDeltaRevolvingSeq_iff]
  refine ⟨one_mem_revolvingGroup example27Angles, fun n ↦ ?_⟩
  rcases n with _ | _ | _ | _ | _ | _ | n
  · refine ⟨1, ?_⟩
    simp [example29Seq_def, example27Angles_def]
  · refine ⟨0, ?_⟩
    simp [example29Seq_def, example27Angles_def]
  · refine ⟨2, ?_⟩
    have h2 : example27Angles 2 = 2 * Real.pi / 3 := by
      rw [example27Angles_def]
      rfl
    rw [h2]
    change Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · refine ⟨0, ?_⟩
    simp [example29Seq_def, example27Angles_def]
  · refine ⟨0, ?_⟩
    simp [example29Seq_def, example27Angles_def]
  · refine ⟨1, ?_⟩
    simp only [example29Seq_def, example27Angles_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← Complex.exp_add]
    have hpi :
        ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I =
          (2 * Real.pi / 3 : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      ring
    rw [hpi, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · refine ⟨0, ?_⟩
    simp [example29Seq_def, example27Angles_def]

/-- `example29Seq` belongs to `deltaRevolvingSeqsOne example27Angles`. -/
theorem example29Seq_mem_one : example29Seq ∈ deltaRevolvingSeqsOne example27Angles :=
  mem_deltaRevolvingSeqsOne_iff.mpr ⟨mem_deltaRevolvingSeqs_iff.mp example29Seq_mem, rfl⟩

end DeltaWitness

section DeltaZeroWitness

/-- Explicit 7-element enumeration of `deltaZeroGroup example27Angles` from Example 4.2. -/
theorem deltaZeroGroup_example27Angles_eq :
    deltaZeroGroup example27Angles =
      {0, 1,
       Complex.exp ((Real.pi : ℂ) * Complex.I),
       Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((Real.pi + 4 * Real.pi / 3 : ℂ) * Complex.I)} := by
  rw [deltaZeroGroup_def, revolvingGroup_example27Angles_eq]

/-- The concrete $\Delta_0$-revolving sequence `(1, exp(iπ), 0, exp(i(π+2π/3)), 0, 0, exp(2πi/3),
...)` for `example27Angles`. -/
noncomputable def example42Seq (n : ℕ) : ℂ :=
  match n with
  | 0 => 1
  | 1 => Complex.exp ((Real.pi : ℂ) * Complex.I)
  | 2 => 0
  | 3 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
  | 4 => 0
  | 5 => 0
  | 6 => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
  | _ => 0

/-- Definitional unfolding of `Papers.arxiv_2208_08505.example42Seq`. -/
lemma example42Seq_def (n : ℕ) :
    example42Seq n =
      match n with
      | 0 => 1
      | 1 => Complex.exp ((Real.pi : ℂ) * Complex.I)
      | 2 => 0
      | 3 => Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I)
      | 4 => 0
      | 5 => 0
      | 6 => Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
      | _ => 0 :=
  example42Seq.eq_def n

private lemma example42Seq_zero : example42Seq 0 = 1 := rfl
private lemma example42Seq_one : example42Seq 1 = Complex.exp ((Real.pi : ℂ) * Complex.I) := rfl
private lemma example42Seq_three :
    example42Seq 3 = Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I) := rfl

private lemma lastNonzero_example42Seq_zero : lastNonzero example42Seq 0 = 0 :=
  lastNonzero_eq_self (by simp [example42Seq_zero])

private lemma lastNonzero_example42Seq_two : lastNonzero example42Seq 2 = 1 := by
  have h2 : example42Seq 2 = 0 := rfl
  have h1 : example42Seq 1 ≠ 0 := by
    rw [example42Seq_one]
    exact Complex.exp_ne_zero _
  rw [lastNonzero_succ_of_eq_zero h2, lastNonzero_eq_self h1]

private lemma lastNonzero_example42Seq_five : lastNonzero example42Seq 5 = 3 := by
  have h5 : example42Seq 5 = 0 := rfl
  have h4 : example42Seq 4 = 0 := rfl
  have h3 : example42Seq 3 ≠ 0 := by
    rw [example42Seq_three]
    exact Complex.exp_ne_zero _
  rw [lastNonzero_succ_of_eq_zero h5, lastNonzero_succ_of_eq_zero h4, lastNonzero_eq_self h3]

/-- `example42Seq` belongs to `deltaZeroRevolvingSeqs example27Angles`. -/
theorem example42Seq_mem : example42Seq ∈ deltaZeroRevolvingSeqs example27Angles := by
  rw [mem_deltaZeroRevolvingSeqs_iff, isDeltaZeroRevolvingSeq_iff]
  refine ⟨mem_deltaZeroGroup_of_mem_revolvingGroup (one_mem_revolvingGroup _), fun n ↦ ?_⟩
  rcases n with _ | _ | _ | _ | _ | _ | n
  · refine ⟨fun h0 ↦ absurd (h0 0 le_rfl) (by simp [example42Seq_zero]), fun _ ↦ .inr ?_⟩
    refine ⟨1, ?_, ?_⟩
    · rw [example27Angles_def]
      exact Real.pi_ne_zero
    · rw [lastNonzero_example42Seq_zero, example42Seq_zero, one_mul, example27Angles_def]
      rfl
  · refine ⟨fun h0 ↦ absurd (h0 0 (by decide)) (by simp [example42Seq_zero]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 0 (by decide)) (by simp [example42Seq_zero]), fun _ ↦ .inr ?_⟩
    refine ⟨2, ?_, ?_⟩
    · rw [example27Angles_def]
      change 2 * Real.pi / 3 ≠ 0
      positivity
    · rw [lastNonzero_example42Seq_two, example42Seq_one, example27Angles_def]
      change Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  · refine ⟨fun h0 ↦ absurd (h0 0 (by decide)) (by simp [example42Seq_zero]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 0 (by decide)) (by simp [example42Seq_zero]), fun _ ↦ .inl rfl⟩
  · refine ⟨fun h0 ↦ absurd (h0 0 (by decide)) (by simp [example42Seq_zero]), fun _ ↦ .inr ?_⟩
    refine ⟨1, ?_, ?_⟩
    · rw [example27Angles_def]
      exact Real.pi_ne_zero
    · rw [lastNonzero_example42Seq_five, example42Seq_three, example27Angles_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Complex.exp_add]
      change Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) = _
      have hpi :
          ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I =
            (2 * Real.pi / 3 : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        ring
      rw [hpi, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · refine ⟨fun h0 ↦ absurd (h0 0 (by omega)) (by simp [example42Seq_zero]), fun _ ↦ .inl rfl⟩

end DeltaZeroWitness

end Papers.arxiv_2208_08505
