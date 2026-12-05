module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.ShiftedAdditionWord
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Dimensional Discretized Rotation and Period Cells

This module formalizes Section 5 (`\ref{Four}`, lines 1027–1210) of Akiyama and Hichri,
*Periodic expansion of one by Salem numbers* (`arXiv:2206.06675`):
1. The four-dimensional discretized rotation `discretizedRotation4D` (`\ref{4SRS}`) on
   $\mathbb{Z}^4$ and the shifted-addition step `shiftedAdditionStep` (`\ref{ShiftedAddition}`) on
   $\mathbb{R}^4$.
2. Upper-triangular conjugacy via `upperTriangular4D`, explicit bijectivity of
   `discretizedRotation4D`, equivalence of eventual and pure periodicity, and equivalence of
   periodicity with orbit boundedness.
3. Unboundedness of the orbit of $(0, 0, 0, 0)$ on the diagonal $\alpha_1 = \alpha_2 \in
   \{-1, 0, 1\}$ via explicit periodic-times-linear closed forms.
4. Open Conjectures `\ref{4Conj}` (`DiscretizedRotation4DPeriodicConjecture`), `\ref{4ConjMeas}`
   (`DiscretizedRotation4DAlmostEverywhereConjecture`), and `\ref{c6}`
   (`SexticSalemParryDensityOneConjecture`) stated as `Prop` predicates.
5. The general-period period-cell theorem (`period_cell_satisfies_lemma_str2`, arbitrary $p \ge 5$)
   with its non-vacuous $p = 12$ witness inside $\mathcal{L}_1$ (`period_cell_witness_twelve_L1`).

## Main declarations

* `Papers.«arxiv-2206.06675».discretizedRotation4D`,
  `Papers.«arxiv-2206.06675».shiftedAdditionStep`: 4D discretized rotation and shifted addition.
* `Papers.«arxiv-2206.06675».upperTriangular4D_mulVec_discretizedRotation4D`,
  `Papers.«arxiv-2206.06675».discretizedRotation4D_bijective`,
  `Papers.«arxiv-2206.06675».periodic_iff_bounded_discretizedRotation4D`: conjugacy, bijectivity,
  and periodicity-boundedness equivalence.
* `Papers.«arxiv-2206.06675».not_bddAbove_orbit_zero_diagonal`: unboundedness of the origin orbit
  for $\alpha_1 = \alpha_2 \in \{-1, 0, 1\}$.
* `Papers.«arxiv-2206.06675».DiscretizedRotation4DPeriodicConjecture`,
  `Papers.«arxiv-2206.06675».DiscretizedRotation4DAlmostEverywhereConjecture`,
  `Papers.«arxiv-2206.06675».SexticSalemParryDensityOneConjecture`: open conjectures as `Prop`.
* `Papers.«arxiv-2206.06675».period_cell_satisfies_lemma_str2`,
  `Papers.«arxiv-2206.06675».period_cell_witness_twelve_L1`: general-period ($p \ge 5$)
  Lemma `\ref{Str2}` reduction and concrete $p = 12$ witness in $\mathcal{L}_1$.

## Source correspondence

* `SalemParryFRev.tex`: Section 5 (`\ref{Four}`, lines 1027–1210).
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

section FourDimensionalDiscretizedRotation

/-- The four-dimensional discretized rotation $T : \mathbb{Z}^4 \to \mathbb{Z}^4$ (`\ref{4SRS}`):
$(k_0, k_1, k_2, k_3) \mapsto
(k_1, k_2, k_3, -\lceil c_1 k_3 + c_2 k_2 + c_1 k_1 + k_0 - 1 \rceil)$. -/
noncomputable def discretizedRotation4D (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![k 1, k 2, k 3,
    -Int.ceil (c₁ * (k 3 : ℝ) + c₂ * (k 2 : ℝ) + c₁ * (k 1 : ℝ) + (k 0 : ℝ) - 1)]

@[simp]
theorem discretizedRotation4D_zero (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    discretizedRotation4D c₁ c₂ k 0 = k 1 := rfl

@[simp]
theorem discretizedRotation4D_one (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    discretizedRotation4D c₁ c₂ k 1 = k 2 := rfl

@[simp]
theorem discretizedRotation4D_two (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    discretizedRotation4D c₁ c₂ k 2 = k 3 := rfl

@[simp]
theorem discretizedRotation4D_three (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    discretizedRotation4D c₁ c₂ k 3 =
      -Int.ceil (c₁ * (k 3 : ℝ) + c₂ * (k 2 : ℝ) + c₁ * (k 1 : ℝ) + (k 0 : ℝ) - 1) := rfl

/-- The shifted-addition step (`\ref{ShiftedAddition}`, line 578) on $\mathbb{R}^4$:
$(t_1, t_2, t_3, t_4) \mapsto (t_2 + c_1 k, t_3 + c_2 k, t_4 + c_1 k, k)$ where
$k = -\lceil t_1 - 1 \rceil$. -/
noncomputable def shiftedAdditionStep (c₁ c₂ : ℝ) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let k := -Int.ceil (t 0 - 1)
  ![t 1 + c₁ * (k : ℝ), t 2 + c₂ * (k : ℝ), t 3 + c₁ * (k : ℝ), (k : ℝ)]

/-- Ceiling characterization of the step $k = -\lceil x - 1 \rceil \iff 0 < k + x \le 1$. -/
theorem neg_ceil_sub_one_eq_iff (x : ℝ) (k : ℤ) :
    -Int.ceil (x - 1) = k ↔ 0 < (k : ℝ) + x ∧ (k : ℝ) + x ≤ 1 := by
  have h1 : -Int.ceil (x - 1) = k ↔ Int.ceil (x - 1) = -k := neg_eq_iff_eq_neg
  rw [h1, Int.ceil_eq_iff, Int.cast_neg]
  constructor <;> (rintro ⟨hlo, hhi⟩; constructor <;> linarith)

/-- An integer sequence $(k_n)_{n \ge 0}$ satisfies the 4D shift radix recurrence
`(\ref{4SRS})` if $0 < k_{n+4} + c_1 k_{n+3} + c_2 k_{n+2} + c_1 k_{n+1} + k_n \le 1$
for all $n \in \mathbb{N}$. -/
def IsFourSRSSequence (c₁ c₂ : ℝ) (seq : ℕ → ℤ) : Prop :=
  ∀ n : ℕ,
    0 < (seq (n + 4) : ℝ) + c₁ * (seq (n + 3) : ℝ) + c₂ * (seq (n + 2) : ℝ) +
        c₁ * (seq (n + 1) : ℝ) + (seq n : ℝ) ∧
      (seq (n + 4) : ℝ) + c₁ * (seq (n + 3) : ℝ) + c₂ * (seq (n + 2) : ℝ) +
        c₁ * (seq (n + 1) : ℝ) + (seq n : ℝ) ≤ 1

/-- Equivalence between `IsFourSRSSequence` and one-step application of `discretizedRotation4D`. -/
theorem isFourSRSSequence_iff_step (c₁ c₂ : ℝ) (seq : ℕ → ℤ) :
    IsFourSRSSequence c₁ c₂ seq ↔
      ∀ n : ℕ, ![seq (n + 1), seq (n + 2), seq (n + 3), seq (n + 4)] =
        discretizedRotation4D c₁ c₂ ![seq n, seq (n + 1), seq (n + 2), seq (n + 3)] := by
  constructor
  · intro h n
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · dsimp [discretizedRotation4D]
      obtain ⟨hlo, hhi⟩ := h n
      exact ((neg_ceil_sub_one_eq_iff _ (seq (n + 4))).mpr ⟨by linarith, by linarith⟩).symm
  · intro h n
    have h3 := congrFun (h n) 3
    dsimp [discretizedRotation4D] at h3
    obtain ⟨hlo, hhi⟩ := (neg_ceil_sub_one_eq_iff _ (seq (n + 4))).mp h3.symm
    exact ⟨by linarith, by linarith⟩

/-- Equivalence between `IsFourSRSSequence` and iterates of `discretizedRotation4D`. -/
theorem isFourSRSSequence_iff_iterate (c₁ c₂ : ℝ) (seq : ℕ → ℤ) :
    IsFourSRSSequence c₁ c₂ seq ↔
      ∀ n : ℕ, ![seq n, seq (n + 1), seq (n + 2), seq (n + 3)] =
        (discretizedRotation4D c₁ c₂)^[n] ![seq 0, seq 1, seq 2, seq 3] := by
  rw [isFourSRSSequence_iff_step]
  constructor
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact h n
  · intro h n
    rw [h (n + 1), Function.iterate_succ_apply', ← h n]

end FourDimensionalDiscretizedRotation

section ConjugacyAndBijectivity

/-- The unitriangular $4 \times 4$ matrix conjugating `discretizedRotation4D` to
`shiftedAdditionStep` (lines 1031–1038). -/
def upperTriangular4D (c₁ c₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, c₁, c₂, c₁;
     0, 1, c₁, c₂;
     0, 0, 1, c₁;
     0, 0, 0, 1]

/-- Explicit inverse of `upperTriangular4D c₁ c₂`. -/
def upperTriangular4DInv (c₁ c₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -c₁, c₁ ^ 2 - c₂, -c₁ ^ 3 + 2 * c₁ * c₂ - c₁;
     0, 1, -c₁, c₁ ^ 2 - c₂;
     0, 0, 1, -c₁;
     0, 0, 0, 1]

/-- Right inverse identity for `upperTriangular4D`. -/
theorem upperTriangular4D_mul_inv (c₁ c₂ : ℝ) :
    upperTriangular4D c₁ c₂ * upperTriangular4DInv c₁ c₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangular4D, upperTriangular4DInv, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Left inverse identity for `upperTriangular4D`. -/
theorem upperTriangular4DInv_mul (c₁ c₂ : ℝ) :
    upperTriangular4DInv c₁ c₂ * upperTriangular4D c₁ c₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangular4D, upperTriangular4DInv, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Semiconjugacy relating `discretizedRotation4D` and `shiftedAdditionStep` via
`upperTriangular4D` (lines 1031–1051). -/
theorem upperTriangular4D_mulVec_discretizedRotation4D (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    (upperTriangular4D c₁ c₂).mulVec (fun i ↦ (discretizedRotation4D c₁ c₂ k i : ℝ)) =
      shiftedAdditionStep c₁ c₂ ((upperTriangular4D c₁ c₂).mulVec (fun i ↦ (k i : ℝ))) := by
  have hceil_arg :
      c₁ * (k 3 : ℝ) + c₂ * (k 2 : ℝ) + c₁ * (k 1 : ℝ) + (k 0 : ℝ) - 1 =
        (upperTriangular4D c₁ c₂).mulVec (fun i ↦ (k i : ℝ)) 0 - 1 := by
    simp [upperTriangular4D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  ext i
  fin_cases i <;>
    simp [upperTriangular4D, discretizedRotation4D, shiftedAdditionStep, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, hceil_arg]

/-- Iterated semiconjugacy between `discretizedRotation4D` and `shiftedAdditionStep`. -/
theorem upperTriangular4D_mulVec_iterate (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) (n : ℕ) :
    (upperTriangular4D c₁ c₂).mulVec
        (fun i ↦ ((discretizedRotation4D c₁ c₂)^[n] k i : ℝ)) =
      (shiftedAdditionStep c₁ c₂)^[n]
        ((upperTriangular4D c₁ c₂).mulVec (fun i ↦ (k i : ℝ))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      upperTriangular4D_mulVec_discretizedRotation4D, ih]

/-- Explicit conjugacy formula expressing `discretizedRotation4D` in terms of
`shiftedAdditionStep` and `upperTriangular4D`. -/
theorem discretizedRotation4D_conj_shiftedAdditionStep (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    (fun i ↦ (discretizedRotation4D c₁ c₂ k i : ℝ)) =
      (upperTriangular4DInv c₁ c₂).mulVec
        (shiftedAdditionStep c₁ c₂ ((upperTriangular4D c₁ c₂).mulVec (fun i ↦ (k i : ℝ)))) := by
  rw [← upperTriangular4D_mulVec_discretizedRotation4D, Matrix.mulVec_mulVec,
    upperTriangular4DInv_mul, Matrix.one_mulVec]

/-- Explicit inverse of `discretizedRotation4D c₁ c₂` on $\mathbb{Z}^4$. -/
noncomputable def discretizedRotation4DInv (c₁ c₂ : ℝ) (y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![-Int.ceil ((y 3 : ℝ) + c₁ * (y 2 : ℝ) + c₂ * (y 1 : ℝ) + c₁ * (y 0 : ℝ) - 1),
    y 0, y 1, y 2]

/-- Left inverse property of `discretizedRotation4DInv`. -/
theorem discretizedRotation4DInv_leftInverse (c₁ c₂ : ℝ) :
    Function.LeftInverse (discretizedRotation4DInv c₁ c₂) (discretizedRotation4D c₁ c₂) := by
  intro k; ext i; fin_cases i
  · dsimp [discretizedRotation4DInv, discretizedRotation4D]
    have h3 := (neg_ceil_sub_one_eq_iff _
      (-Int.ceil (c₁ * (k 3 : ℝ) + c₂ * (k 2 : ℝ) + c₁ * (k 1 : ℝ) + (k 0 : ℝ) - 1))).mp rfl
    push_cast at h3
    refine (neg_ceil_sub_one_eq_iff _ (k 0)).mpr ?_
    push_cast; constructor <;> linarith [h3.1, h3.2]
  · rfl
  · rfl
  · rfl

/-- Right inverse property of `discretizedRotation4DInv`. -/
theorem discretizedRotation4DInv_rightInverse (c₁ c₂ : ℝ) :
    Function.RightInverse (discretizedRotation4DInv c₁ c₂) (discretizedRotation4D c₁ c₂) := by
  intro y; ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · dsimp [discretizedRotation4DInv, discretizedRotation4D]
    have h0 := (neg_ceil_sub_one_eq_iff _
      (-Int.ceil ((y 3 : ℝ) + c₁ * (y 2 : ℝ) + c₂ * (y 1 : ℝ) + c₁ * (y 0 : ℝ) - 1))).mp rfl
    push_cast at h0
    refine (neg_ceil_sub_one_eq_iff _ (y 3)).mpr ?_
    push_cast; constructor <;> linarith [h0.1, h0.2]

/-- Bijectivity of `discretizedRotation4D c₁ c₂` on $\mathbb{Z}^4$ (line 1047). -/
theorem discretizedRotation4D_bijective (c₁ c₂ : ℝ) :
    Function.Bijective (discretizedRotation4D c₁ c₂) :=
  ⟨(discretizedRotation4DInv_leftInverse c₁ c₂).injective,
    (discretizedRotation4DInv_rightInverse c₁ c₂).surjective⟩

/-- By bijectivity, an orbit of `discretizedRotation4D` is eventually periodic if and only if it is
purely periodic (line 1052). -/
theorem eventuallyPeriodic_iff_purelyPeriodic_discretizedRotation4D
    (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    (∃ m p, IsEventuallyPeriodicWith (fun n ↦ (discretizedRotation4D c₁ c₂)^[n] k) m p) ↔
      (∃ p, IsEventuallyPeriodicWith (fun n ↦ (discretizedRotation4D c₁ c₂)^[n] k) 0 p) := by
  constructor
  · rintro ⟨m, p, hp, hper⟩
    refine ⟨p, hp, fun r ↦ ?_⟩
    have h1 : (discretizedRotation4D c₁ c₂)^[m] ((discretizedRotation4D c₁ c₂)^[r + p] k) =
        (discretizedRotation4D c₁ c₂)^[m] ((discretizedRotation4D c₁ c₂)^[r] k) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Nat.add_assoc]
      exact hper r
    simpa only [zero_add] using (discretizedRotation4D_bijective c₁ c₂).injective.iterate m h1
  · rintro ⟨p, hper⟩
    exact ⟨0, p, hper⟩

/-- An orbit of `discretizedRotation4D` is periodic if and only if it is bounded in $\mathbb{Z}^4$
(line 1052). -/
theorem periodic_iff_bounded_discretizedRotation4D (c₁ c₂ : ℝ) (k : Fin 4 → ℤ) :
    (∃ p, IsEventuallyPeriodicWith (fun n ↦ (discretizedRotation4D c₁ c₂)^[n] k) 0 p) ↔
      BddAbove (Set.range fun n : ℕ ↦ ‖(discretizedRotation4D c₁ c₂)^[n] k‖) := by
  let orb : ℕ → (Fin 4 → ℤ) := fun n ↦ (discretizedRotation4D c₁ c₂)^[n] k
  constructor
  · rintro ⟨p, hp, hper⟩
    have hsub : Set.range orb ⊆ ((Finset.range p).image orb : Set (Fin 4 → ℤ)) := by
      rintro _ ⟨n, rfl⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      refine ⟨n % p, Nat.mod_lt n hp, ?_⟩
      have hmul := @IsEventuallyPeriodicWith.add_mul _ orb 0 p ⟨hp, hper⟩ (n % p) (n / p)
      have heq : 0 + n % p + n / p * p = n := by
        rw [zero_add, Nat.mul_comm]; exact Nat.mod_add_div n p
      rw [heq, zero_add] at hmul; exact hmul.symm
    exact ((((Finset.range p).image orb).finite_toSet.subset hsub).image (fun x ↦ ‖x‖) |>.subset
      (by rintro _ ⟨n, rfl⟩; exact ⟨orb n, ⟨n, rfl⟩, rfl⟩)).bddAbove
  · rintro ⟨B, hB⟩
    obtain ⟨N, hN⟩ := exists_nat_ge B
    let box : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
    have hsub : Set.range orb ⊆ (box : Set (Fin 4 → ℤ)) := by
      rintro _ ⟨n, rfl⟩
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
      have habs : (Int.natAbs (orb n i) : ℝ) ≤ (N : ℝ) := by
        simpa [Int.norm_eq_abs] using (norm_le_pi_norm (orb n) i).trans ((hB ⟨n, rfl⟩).trans hN)
      have : Int.natAbs (orb n i) ≤ N := Nat.cast_le.mp habs
      omega
    have hnotinj : ¬ Function.Injective orb := fun hinj ↦
      (Set.infinite_range_of_injective hinj) (box.finite_toSet.subset hsub)
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    wlog hlt : i < j generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hij_ne.symm)
    refine ⟨j - i, by omega, fun r ↦ ?_⟩
    have hstep : (discretizedRotation4D c₁ c₂)^[i] (orb (j - i)) =
        (discretizedRotation4D c₁ c₂)^[i] k := by
      dsimp only [orb]
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact hij_eq.symm
    have hp0 : orb (j - i) = k :=
      (discretizedRotation4D_bijective c₁ c₂).injective.iterate i hstep
    dsimp only [orb] at hp0 ⊢; rw [zero_add, Function.iterate_add_apply, hp0]

end ConjugacyAndBijectivity

section DiagonalUnboundedOrbits

private lemma discretizedRotation4D_int_step (c₁ c₂ a b c d : ℤ) :
    discretizedRotation4D (c₁ : ℝ) (c₂ : ℝ) ![a, b, c, d] =
      ![b, c, d, 1 - c₁ * d - c₂ * c - c₁ * b - a] := by
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · dsimp [discretizedRotation4D]
    have hcast : (c₁ : ℝ) * (d : ℝ) + (c₂ : ℝ) * (c : ℝ) + (c₁ : ℝ) * (b : ℝ) + (a : ℝ) - 1 =
        ((c₁ * d + c₂ * c + c₁ * b + a - 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, Int.ceil_intCast]; ring

private lemma discretizedRotation4D_int_iterate_aux (c₁ c₂ : ℤ) (m : ℕ) (v : ℕ → Fin 4 → ℤ)
    (hv0 : v 0 = 0)
    (hvstep : ∀ q : ℕ, (discretizedRotation4D (c₁ : ℝ) (c₂ : ℝ))^[m] (v q) = v (q + 1)) (q : ℕ) :
    (discretizedRotation4D (c₁ : ℝ) (c₂ : ℝ))^[m * q] 0 = v q := by
  induction q with
  | zero => simp [hv0]
  | succ q ih =>
    rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply, ih, hvstep]

/-- Explicit closed form at multiples of $6$ for the orbit of $(0, 0, 0, 0)$ when
$\alpha_1 = \alpha_2 = -1$ ($c_1 = -2, c_2 = 3$). -/
theorem discretizedRotation4D_diag_neg_one_iterate (q : ℕ) :
    (discretizedRotation4D (-2) 3)^[6 * q] 0 =
      ![4 * (q : ℤ), 2 * (q : ℤ), -2 * (q : ℤ), -4 * (q : ℤ)] := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num]
  refine discretizedRotation4D_int_iterate_aux (-2) 3 6
    (fun q ↦ ![4 * (q : ℤ), 2 * (q : ℤ), -2 * (q : ℤ), -4 * (q : ℤ)])
    (by ext i; fin_cases i <;> rfl) (fun q ↦ ?_) q
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    discretizedRotation4D_int_step]
  ext i; fin_cases i <;> dsimp <;> ring

/-- Unboundedness of the origin orbit when $\alpha_1 = \alpha_2 = -1$ (line 1094). -/
theorem not_bddAbove_orbit_zero_diag_neg_one :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(discretizedRotation4D (-2) 3)^[n] 0‖) := by
  rintro ⟨B, hB⟩; obtain ⟨q, hq⟩ := exists_nat_gt B
  have h0 := (norm_le_pi_norm _ 0).trans (hB ⟨6 * q, rfl⟩)
  rw [discretizedRotation4D_diag_neg_one_iterate q] at h0
  simp only [Matrix.cons_val_zero, Int.norm_eq_abs, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast] at h0
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))] at h0; linarith

/-- Explicit closed form at multiples of $4$ for the orbit of $(0, 0, 0, 0)$ when
$\alpha_1 = \alpha_2 = 0$ ($c_1 = 0, c_2 = 2$). -/
theorem discretizedRotation4D_diag_zero_iterate (q : ℕ) :
    (discretizedRotation4D 0 2)^[4 * q] 0 = ![(q : ℤ), (q : ℤ), -(q : ℤ), -(q : ℤ)] := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num]
  refine discretizedRotation4D_int_iterate_aux 0 2 4
    (fun q ↦ ![(q : ℤ), (q : ℤ), -(q : ℤ), -(q : ℤ)])
    (by ext i; fin_cases i <;> rfl) (fun q ↦ ?_) q
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    discretizedRotation4D_int_step]
  ext i; fin_cases i <;> dsimp <;> ring

/-- Unboundedness of the origin orbit when $\alpha_1 = \alpha_2 = 0$ (line 1094). -/
theorem not_bddAbove_orbit_zero_diag_zero :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(discretizedRotation4D 0 2)^[n] 0‖) := by
  rintro ⟨B, hB⟩; obtain ⟨q, hq⟩ := exists_nat_gt B
  have h0 := (norm_le_pi_norm _ 0).trans (hB ⟨4 * q, rfl⟩)
  rw [discretizedRotation4D_diag_zero_iterate q] at h0
  simp only [Matrix.cons_val_zero, Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast] at h0; linarith

/-- Explicit closed form at multiples of $3$ for the orbit of $(0, 0, 0, 0)$ when
$\alpha_1 = \alpha_2 = 1$ ($c_1 = 2, c_2 = 3$). -/
theorem discretizedRotation4D_diag_one_iterate (q : ℕ) :
    (discretizedRotation4D 2 3)^[3 * q] 0 = ![0, (q : ℤ), -(q : ℤ), 0] := by
  rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num]
  refine discretizedRotation4D_int_iterate_aux 2 3 3
    (fun q ↦ ![0, (q : ℤ), -(q : ℤ), 0])
    (by ext i; fin_cases i <;> rfl) (fun q ↦ ?_) q
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    discretizedRotation4D_int_step]
  ext i; fin_cases i <;> dsimp <;> ring

/-- Unboundedness of the origin orbit when $\alpha_1 = \alpha_2 = 1$ (line 1094). -/
theorem not_bddAbove_orbit_zero_diag_one :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(discretizedRotation4D 2 3)^[n] 0‖) := by
  rintro ⟨B, hB⟩; obtain ⟨q, hq⟩ := exists_nat_gt B
  have h1 := (norm_le_pi_norm _ 1).trans (hB ⟨3 * q, rfl⟩)
  rw [discretizedRotation4D_diag_one_iterate q] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.norm_eq_abs,
    Int.cast_natCast, Nat.abs_cast] at h1; linarith

/-- Unboundedness of the origin orbit along the diagonal $\alpha_1 = \alpha_2 \in \{-1, 0, 1\}$
(line 1094). -/
theorem not_bddAbove_orbit_zero_diagonal {α : ℝ} (hα : α ∈ ({-1, 0, 1} : Set ℝ)) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(discretizedRotation4D (α + α) (α * α + 2))^[n] 0‖) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
  rcases hα with rfl | rfl | rfl
  · norm_num; exact not_bddAbove_orbit_zero_diag_neg_one
  · norm_num; exact not_bddAbove_orbit_zero_diag_zero
  · norm_num; exact not_bddAbove_orbit_zero_diag_one

end DiagonalUnboundedOrbits

section OpenConjectures

/-- Equivalence of the parameter domain $c_2 > 2|c_1| - 2$ and $c_2 - 2 < c_1^2 / 4 < 4$ with
$(\alpha_1, \alpha_2) \in (-2, 2)^2$, $\alpha_1 \ne \alpha_2$, $c_1 = \alpha_1 + \alpha_2$, and
$c_2 = \alpha_1 \alpha_2 + 2$ (line 1113). -/
theorem offDiagonalParameter_iff (c₁ c₂ : ℝ) :
    (2 * |c₁| - 2 < c₂ ∧ c₂ - 2 < c₁ ^ 2 / 4 ∧ c₁ ^ 2 / 4 < 4) ↔
      (∃ α₁ α₂ : ℝ, α₁ ∈ Set.Ioo (-2) 2 ∧ α₂ ∈ Set.Ioo (-2) 2 ∧ α₁ ≠ α₂ ∧
        c₁ = α₁ + α₂ ∧ c₂ = α₁ * α₂ + 2) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    let Δ : ℝ := c₁ ^ 2 - 4 * (c₂ - 2)
    have hΔ : 0 < Δ := by dsimp [Δ]; linarith
    let s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
    obtain ⟨hc1_lo, hc1_hi⟩ := abs_lt.mp (by linarith : |c₁| < (c₂ + 2) / 2)
    have hc1_4 : -4 < c₁ ∧ c₁ < 4 := by constructor <;> nlinarith
    have hprod_lo : 0 < ((c₁ - s) / 2 + 2) * ((c₁ + s) / 2 + 2) := by
      have : ((c₁ - s) / 2 + 2) * ((c₁ + s) / 2 + 2) = (c₁ ^ 2 - s ^ 2) / 4 + 2 * c₁ + 4 := by ring
      rw [this, hs_sq]; dsimp [Δ]; linarith
    have hprod_hi : 0 < (2 - (c₁ - s) / 2) * (2 - (c₁ + s) / 2) := by
      have : (2 - (c₁ - s) / 2) * (2 - (c₁ + s) / 2) = (c₁ ^ 2 - s ^ 2) / 4 - 2 * c₁ + 4 := by ring
      rw [this, hs_sq]; dsimp [Δ]; linarith
    refine ⟨(c₁ - s) / 2, (c₁ + s) / 2, Set.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩,
      Set.mem_Ioo.mpr ⟨by nlinarith, by nlinarith⟩, by linarith, by ring, ?_⟩
    have : (c₁ - s) / 2 * ((c₁ + s) / 2) + 2 = (c₁ ^ 2 - s ^ 2) / 4 + 2 := by ring
    rw [this, hs_sq]; dsimp [Δ]; ring
  · rintro ⟨α₁, α₂, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩, hne, rfl, rfl⟩
    refine ⟨?_, ?_, by nlinarith⟩
    · suffices h : |α₁ + α₂| < (α₁ * α₂ + 4) / 2 by linarith
      rw [abs_lt]; constructor <;> nlinarith
    · have : 0 < (α₁ - α₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith

/-- **Conjecture `\ref{4Conj}`** (`SalemParryFRev.tex`, lines 1106–1110):
If $c_2 > 2|c_1| - 2$ and $c_2 - 2 < c_1^2 / 4 < 4$ (equivalently $(\alpha_1, \alpha_2) \in
(-2, 2)^2$ with $\alpha_1 \ne \alpha_2$), then for any initial vector $(k_1, k_2, k_3, k_4) \in
\mathbb{Z}^4$, the orbit under `discretizedRotation4D c₁ c₂` is periodic. -/
def DiscretizedRotation4DPeriodicConjecture : Prop :=
  ∀ c₁ c₂ : ℝ, 2 * |c₁| - 2 < c₂ → c₂ - 2 < c₁ ^ 2 / 4 → c₁ ^ 2 / 4 < 4 →
    ∀ k₀ : Fin 4 → ℤ, ∃ p : ℕ,
      IsEventuallyPeriodicWith (fun n : ℕ ↦ (discretizedRotation4D c₁ c₂)^[n] k₀) 0 p

/-- **Conjecture `\ref{4ConjMeas}`** (`SalemParryFRev.tex`, lines 1124–1127):
Starting from $(k_{-4}, k_{-3}, k_{-2}, k_{-1}) = (0, 0, 0, 0)$, the sequence satisfying
`(\ref{4SRS})` is periodic for almost all $(\alpha_1, \alpha_2) \in (-2, 2)^2$ with respect to
two-dimensional Lebesgue measure. -/
def DiscretizedRotation4DAlmostEverywhereConjecture : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioo (-2 : ℝ) 2 ×ˢ Set.Ioo (-2 : ℝ) 2),
    ∃ per : ℕ, IsEventuallyPeriodicWith
      (fun n : ℕ ↦ (discretizedRotation4D (p.1 + p.2) (p.1 * p.2 + 2))^[n] 0) 0 per

/-- **Conjecture `\ref{c6}`** (`SalemParryFRev.tex`, lines 1199–1202):
$c(6) = 1$, i.e., for every sextic Salem number $\beta$, the set of positive integers $m$ for
which $d_{\beta^m}(1)$ is $(1, p)$-periodic for some $p \ge 1$ has natural density $1$. -/
def SexticSalemParryDensityOneConjecture : Prop :=
  ∀ β : ℝ, β.IsSalem → (minpoly ℤ β).natDegree = 6 →
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} 1

end OpenConjectures

section PeriodCellLemmaStr2

/-- Integer sequence $(k_j)_{j \ge -4}$ generated by the orbit of $(0, 0, 0, 0)$ under
`discretizedRotation4D c₁ c₂`, with $k_{-4} = k_{-3} = k_{-2} = k_{-1} = 0$. -/
noncomputable def zeroOrbitCoord (c₁ c₂ : ℝ) (j : ℤ) : ℤ :=
  if 0 ≤ j then ((discretizedRotation4D c₁ c₂)^[j.toNat + 1] 0) 3 else 0

@[simp]
theorem zeroOrbitCoord_of_neg (c₁ c₂ : ℝ) {j : ℤ} (hj : j < 0) :
    zeroOrbitCoord c₁ c₂ j = 0 := by simp [zeroOrbitCoord, not_le.mpr hj]

theorem zeroOrbitCoord_ofNat (c₁ c₂ : ℝ) (n : ℕ) :
    zeroOrbitCoord c₁ c₂ (n : ℤ) = ((discretizedRotation4D c₁ c₂)^[n + 1] 0) 3 := by
  simp [zeroOrbitCoord]

/-- At step $n \in \mathbb{N}$, the orbit state `(discretizedRotation4D c₁ c₂)^[n] 0` equals
`(k_{n-4}, k_{n-3}, k_{n-2}, k_{n-1})`. -/
theorem iterate_zero_eq_zeroOrbitCoord (c₁ c₂ : ℝ) (n : ℕ) :
    (discretizedRotation4D c₁ c₂)^[n] 0 =
      ![zeroOrbitCoord c₁ c₂ ((n : ℤ) - 4), zeroOrbitCoord c₁ c₂ ((n : ℤ) - 3),
        zeroOrbitCoord c₁ c₂ ((n : ℤ) - 2), zeroOrbitCoord c₁ c₂ ((n : ℤ) - 1)] := by
  induction n with
  | zero => ext i; fin_cases i <;> simp [zeroOrbitCoord_of_neg]
  | succ n ih =>
    rw [Function.iterate_succ_apply']; ext i; fin_cases i
    · dsimp [discretizedRotation4D]; rw [ih]; dsimp; congr 1; ring
    · dsimp [discretizedRotation4D]; rw [ih]; dsimp; congr 1; ring
    · dsimp [discretizedRotation4D]; rw [ih]; dsimp; congr 1; ring
    · dsimp [discretizedRotation4D]
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by omega, zeroOrbitCoord_ofNat,
        Function.iterate_succ_apply']; rfl

/-- Initial values $k_0 = 1$ and $k_1 = -\lceil c_1 - 1 \rceil$ (line 1149). -/
theorem zeroOrbitCoord_zero_one (c₁ c₂ : ℝ) :
    zeroOrbitCoord c₁ c₂ 0 = 1 ∧ zeroOrbitCoord c₁ c₂ 1 = -Int.ceil (c₁ - 1) := by
  have hceil_neg1 : Int.ceil (-1 : ℝ) = -1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hk0 : zeroOrbitCoord c₁ c₂ 0 = 1 := by
    rw [show (0 : ℤ) = (0 : ℕ) from rfl, zeroOrbitCoord_ofNat]
    simp [discretizedRotation4D, hceil_neg1]
  refine ⟨hk0, ?_⟩
  rw [show (1 : ℤ) = (1 : ℕ) from rfl, zeroOrbitCoord_ofNat, Function.iterate_succ_apply',
    iterate_zero_eq_zeroOrbitCoord]
  dsimp [discretizedRotation4D]; rw [hk0]; simp [zeroOrbitCoord_of_neg]

/-- The period-cell polynomial coefficient $g_n = k_{n-4} + c_1 k_{n-3} + c_2 k_{n-2} +
c_1 k_{n-1} + k_n$ (line 1145). -/
noncomputable def periodCellCoeff (c₁ c₂ : ℝ) (n : ℕ) : ℝ :=
  (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 4) : ℝ) +
    c₁ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 3) : ℝ) +
    c₂ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 2) : ℝ) +
    c₁ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 1) : ℝ) +
    (zeroOrbitCoord c₁ c₂ (n : ℤ) : ℝ)

/-- Boundary values $g_0 = 1$ and $g_1 = c_1 - \lceil c_1 - 1 \rceil$ (lines 1147–1150). -/
theorem periodCellCoeff_zero_one (c₁ c₂ : ℝ) :
    periodCellCoeff c₁ c₂ 0 = 1 ∧
      periodCellCoeff c₁ c₂ 1 = c₁ + (-Int.ceil (c₁ - 1) : ℤ) := by
  obtain ⟨hk0, hk1⟩ := zeroOrbitCoord_zero_one c₁ c₂
  exact ⟨by simp [periodCellCoeff, zeroOrbitCoord_of_neg, hk0],
    by simp [periodCellCoeff, zeroOrbitCoord_of_neg, hk0, hk1]⟩

/-- Every $g_n$ ($n \in \mathbb{N}$) lies in $(0, 1]$ (line 1152). -/
theorem periodCellCoeff_mem_Ioc (c₁ c₂ : ℝ) (n : ℕ) :
    0 < periodCellCoeff c₁ c₂ n ∧ periodCellCoeff c₁ c₂ n ≤ 1 := by
  have hk_rec : zeroOrbitCoord c₁ c₂ (n : ℤ) =
      -Int.ceil (c₁ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 1) : ℝ) +
        c₂ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 2) : ℝ) +
        c₁ * (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 3) : ℝ) +
        (zeroOrbitCoord c₁ c₂ ((n : ℤ) - 4) : ℝ) - 1) := by
    rw [zeroOrbitCoord_ofNat, Function.iterate_succ_apply', iterate_zero_eq_zeroOrbitCoord]; simp
  obtain ⟨hlo, hhi⟩ := (neg_ceil_sub_one_eq_iff _ (zeroOrbitCoord c₁ c₂ (n : ℤ))).mp hk_rec.symm
  dsimp only [periodCellCoeff]; constructor <;> linarith

/-- When the orbit of $(0, 0, 0, 0)$ returns to $0$ at step $p \ge 1$, we have $p \ge 5$,
$k_{p-4} = k_{p-3} = k_{p-2} = k_{p-1} = 0$, $k_{p-5} = 1$, $k_p = 1$, and $g_{p-1} = g_p = 1$. -/
theorem periodCellCoeff_period_eq_one {c₁ c₂ : ℝ} {p : ℕ} (hp1 : 1 ≤ p)
    (hper : (discretizedRotation4D c₁ c₂)^[p] 0 = 0) :
    5 ≤ p ∧
      zeroOrbitCoord c₁ c₂ ((p : ℤ) - 4) = 0 ∧
      zeroOrbitCoord c₁ c₂ ((p : ℤ) - 3) = 0 ∧
      zeroOrbitCoord c₁ c₂ ((p : ℤ) - 2) = 0 ∧
      zeroOrbitCoord c₁ c₂ ((p : ℤ) - 1) = 0 ∧
      zeroOrbitCoord c₁ c₂ ((p : ℤ) - 5) = 1 ∧
      zeroOrbitCoord c₁ c₂ (p : ℤ) = 1 ∧
      periodCellCoeff c₁ c₂ (p - 1) = 1 ∧
      periodCellCoeff c₁ c₂ p = 1 := by
  have hvec := iterate_zero_eq_zeroOrbitCoord c₁ c₂ p; rw [hper] at hvec
  have hk4 : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 4) = 0 := by simpa using (congrFun hvec 0).symm
  have hk3 : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 3) = 0 := by simpa using (congrFun hvec 1).symm
  have hk2 : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 2) = 0 := by simpa using (congrFun hvec 2).symm
  have hk1 : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 1) = 0 := by simpa using (congrFun hvec 3).symm
  have hk0 : zeroOrbitCoord c₁ c₂ 0 = 1 := (zeroOrbitCoord_zero_one c₁ c₂).1
  have hp5 : 5 ≤ p := by by_contra hlt; interval_cases p <;> simp_all
  have hgp1_eq : periodCellCoeff c₁ c₂ (p - 1) = (zeroOrbitCoord c₁ c₂ ((p : ℤ) - 5) : ℝ) := by
    dsimp only [periodCellCoeff]
    rw [show ((p - 1 : ℕ) : ℤ) - 4 = (p : ℤ) - 5 by omega,
      show ((p - 1 : ℕ) : ℤ) - 3 = (p : ℤ) - 4 by omega,
      show ((p - 1 : ℕ) : ℤ) - 2 = (p : ℤ) - 3 by omega,
      show ((p - 1 : ℕ) : ℤ) - 1 = (p : ℤ) - 2 by omega,
      show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega, hk4, hk3, hk2, hk1]; simp
  obtain ⟨hgp1_lo, hgp1_hi⟩ := periodCellCoeff_mem_Ioc c₁ c₂ (p - 1)
  rw [hgp1_eq] at hgp1_lo hgp1_hi
  have hk5 : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 5) = 1 := by
    have : (0 : ℤ) < zeroOrbitCoord c₁ c₂ ((p : ℤ) - 5) := by exact_mod_cast hgp1_lo
    have : zeroOrbitCoord c₁ c₂ ((p : ℤ) - 5) ≤ 1 := by exact_mod_cast hgp1_hi
    omega
  have hceil_neg1 : Int.ceil (-1 : ℝ) = -1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hkp : zeroOrbitCoord c₁ c₂ (p : ℤ) = 1 := by
    rw [zeroOrbitCoord_ofNat, Function.iterate_succ_apply', hper]
    simp [discretizedRotation4D, hceil_neg1]
  have hgp : periodCellCoeff c₁ c₂ p = 1 := by
    dsimp only [periodCellCoeff]; rw [hk4, hk3, hk2, hk1, hkp]; simp
  exact ⟨hp5, hk4, hk3, hk2, hk1, hk5, hkp, by rw [hgp1_eq, hk5, Int.cast_one], hgp⟩

/-- Ceiling inequality $\lceil x \rceil + \lceil y \rceil - \lceil x + y + 1 \rceil \in \{-1, 0\}$
for all $x, y \in \mathbb{R}$ (line 1181). -/
theorem ceil_add_ceil_sub_ceil_add_one_mem (x y : ℝ) :
    Int.ceil x + Int.ceil y - Int.ceil (x + y + 1) ∈ ({-1, 0} : Set ℤ) := by
  have hx_le := Int.le_ceil x; have hy_le := Int.le_ceil y
  have hx_lt : (Int.ceil x : ℝ) - 1 < x := (Int.ceil_eq_iff.mp rfl).1
  have hy_lt : (Int.ceil y : ℝ) - 1 < y := (Int.ceil_eq_iff.mp rfl).1
  have hceil_le : Int.ceil (x + y + 1) ≤ Int.ceil x + Int.ceil y + 1 := by
    rw [Int.ceil_le]; push_cast; linarith
  have hceil_ge : Int.ceil x + Int.ceil y ≤ Int.ceil (x + y + 1) := by
    have : Int.ceil x + Int.ceil y - 1 < Int.ceil (x + y + 1) :=
      Int.lt_ceil.mpr (by push_cast; linarith)
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Polynomial identity criterion (line 1151): $a + (\alpha_1 + \alpha_2) b +
(\alpha_1 \alpha_2 + 2) c + (\alpha_1 + \alpha_2) d + e = 1$ identically in $(\alpha_1, \alpha_2)$
if and only if $c = 0$, $b + d = 0$, and $a + e = 1$. -/
theorem fourSRS_poly_eq_one_iff (a b c d e : ℤ) :
    (∀ α₁ α₂ : ℝ,
      (a : ℝ) + (α₁ + α₂) * (b : ℝ) + (α₁ * α₂ + 2) * (c : ℝ) +
        (α₁ + α₂) * (d : ℝ) + (e : ℝ) = 1) ↔
      c = 0 ∧ b + d = 0 ∧ a + e = 1 := by
  constructor
  · intro h
    have h00 := h 0 0; have h10 := h 1 0; have h11 := h 1 1
    norm_num at h00 h10 h11
    have i00 : a + 2 * c + e = 1 := by
      exact_mod_cast (by push_cast; linarith : ((a + 2 * c + e : ℤ) : ℝ) = 1)
    have i10 : a + b + 2 * c + d + e = 1 := by
      exact_mod_cast (by push_cast; linarith : ((a + b + 2 * c + d + e : ℤ) : ℝ) = 1)
    have i11 : a + 2 * b + 3 * c + 2 * d + e = 1 := by
      exact_mod_cast (by push_cast; linarith : ((a + 2 * b + 3 * c + 2 * d + e : ℤ) : ℝ) = 1)
    omega
  · rintro ⟨hc, hbd, hae⟩ α₁ α₂
    have hbd_r : (b : ℝ) + (d : ℝ) = 0 := by exact_mod_cast hbd
    have hae_r : (a : ℝ) + (e : ℝ) = 1 := by exact_mod_cast hae
    rw [hc, Int.cast_zero, mul_zero, add_zero]
    linear_combination (α₁ + α₂) * hbd_r + hae_r

/-- Inequality at indices $i$ where $g_i = 1$ as a polynomial (lines 1160–1188):
$g_1 \le g_{i-1} + g_{i+1}$, and if $g_1 = g_{i-1} + g_{i+1}$ then $0 < g_1 - g_{i+1}$. -/
theorem periodCellCoeff_one_ineq (c₁ c₂ : ℝ) {i : ℕ} (hi1 : 1 ≤ i)
    (hk2 : zeroOrbitCoord c₁ c₂ ((i : ℤ) - 2) = 0)
    (hk31 : zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) + zeroOrbitCoord c₁ c₂ ((i : ℤ) - 1) = 0)
    (hk40 : zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) + zeroOrbitCoord c₁ c₂ (i : ℤ) = 1) :
    periodCellCoeff c₁ c₂ 1 ≤ periodCellCoeff c₁ c₂ (i - 1) + periodCellCoeff c₁ c₂ (i + 1) ∧
      (periodCellCoeff c₁ c₂ 1 = periodCellCoeff c₁ c₂ (i - 1) + periodCellCoeff c₁ c₂ (i + 1) →
        0 < periodCellCoeff c₁ c₂ 1 - periodCellCoeff c₁ c₂ (i + 1)) := by
  have hk1_eq : zeroOrbitCoord c₁ c₂ ((i : ℤ) - 1) = -zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) := by omega
  have hk0_eq : zeroOrbitCoord c₁ c₂ (i : ℤ) = 1 - zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) := by omega
  have hgm1 : periodCellCoeff c₁ c₂ (i - 1) =
      (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 5) : ℝ) +
        c₁ * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) : ℝ) +
        (c₂ - 1) * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) : ℝ) := by
    dsimp only [periodCellCoeff]
    rw [show ((i - 1 : ℕ) : ℤ) - 4 = (i : ℤ) - 5 by omega,
      show ((i - 1 : ℕ) : ℤ) - 3 = (i : ℤ) - 4 by omega,
      show ((i - 1 : ℕ) : ℤ) - 2 = (i : ℤ) - 3 by omega,
      show ((i - 1 : ℕ) : ℤ) - 1 = (i : ℤ) - 2 by omega,
      show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega, hk2, hk1_eq]; push_cast; ring
  have hgp1 : periodCellCoeff c₁ c₂ (i + 1) =
      (1 - c₂) * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) : ℝ) +
        c₁ * (1 - (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) : ℝ)) +
        (zeroOrbitCoord c₁ c₂ ((i : ℤ) + 1) : ℝ) := by
    dsimp only [periodCellCoeff]
    rw [show ((i + 1 : ℕ) : ℤ) - 4 = (i : ℤ) - 3 by omega,
      show ((i + 1 : ℕ) : ℤ) - 3 = (i : ℤ) - 2 by omega,
      show ((i + 1 : ℕ) : ℤ) - 2 = (i : ℤ) - 1 by omega,
      show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega,
      show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega, hk2, hk1_eq, hk0_eq]; push_cast; ring
  have hgm1_b := periodCellCoeff_mem_Ioc c₁ c₂ (i - 1); rw [hgm1] at hgm1_b
  have hgp1_b := periodCellCoeff_mem_Ioc c₁ c₂ (i + 1); rw [hgp1] at hgp1_b
  let x : ℝ := c₁ * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) : ℝ) +
    (c₂ - 1) * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) : ℝ) - 1
  let y : ℝ := (1 - c₂) * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) : ℝ) +
    c₁ * (1 - (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) : ℝ)) - 1
  have hkm5 : zeroOrbitCoord c₁ c₂ ((i : ℤ) - 5) = -Int.ceil x :=
    ((neg_ceil_sub_one_eq_iff _ _).mpr ⟨by linarith [hgm1_b.1], by linarith [hgm1_b.2]⟩).symm
  have hkp1 : zeroOrbitCoord c₁ c₂ ((i : ℤ) + 1) = -Int.ceil y :=
    ((neg_ceil_sub_one_eq_iff _ _).mpr ⟨by linarith [hgp1_b.1], by linarith [hgp1_b.2]⟩).symm
  have hceil_mem := ceil_add_ceil_sub_ceil_add_one_mem x y
  rw [show x + y + 1 = c₁ - 1 by dsimp [x, y]; ring] at hceil_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hceil_mem
  have hk_ineq : -Int.ceil (c₁ - 1) ≤
      zeroOrbitCoord c₁ c₂ ((i : ℤ) - 5) + zeroOrbitCoord c₁ c₂ ((i : ℤ) + 1) := by
    rw [hkm5, hkp1]; omega
  have hk_ineq_r : ((-Int.ceil (c₁ - 1) : ℤ) : ℝ) ≤
      (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 5) : ℝ) + (zeroOrbitCoord c₁ c₂ ((i : ℤ) + 1) : ℝ) := by
    exact_mod_cast hk_ineq
  have hg1 := (periodCellCoeff_zero_one c₁ c₂).2
  have hsum_g : periodCellCoeff c₁ c₂ (i - 1) + periodCellCoeff c₁ c₂ (i + 1) =
      c₁ + (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 5) : ℝ) + (zeroOrbitCoord c₁ c₂ ((i : ℤ) + 1) : ℝ) := by
    rw [hgm1, hgp1]; ring
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hgm1_pos : 0 < periodCellCoeff c₁ c₂ (i - 1) := (periodCellCoeff_mem_Ioc c₁ c₂ (i - 1)).1
  linarith

private lemma coeff_finset_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_X_mul_aux (P : ℝ[X]) (m : ℕ) :
    (X * P).coeff m = if 1 ≤ m then P.coeff (m - 1) else 0 := by cases m <;> simp

private lemma sum_Icc_ite_eq_zero {a b m : ℕ} (f : ℕ → ℝ) (hm : m ∉ Finset.Icc a b) :
    (∑ x ∈ Finset.Icc a b, if m = x then f x else 0) = 0 :=
  Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by subst h; exact (hm hx).elim

/-- Factorization identity for the period-cell polynomial:
$(X^2 + \alpha_1 X + 1)(X^2 + \alpha_2 X + 1)\sum_{j=0}^{p-5} k_j X^j =
X^{p-1} + 1 + \sum_{i=1}^{p-2} g_i X^i$. -/
theorem periodCellPoly_factor_eq {α₁ α₂ : ℝ} {p : ℕ} (hp1 : 1 ≤ p)
    (hper : (discretizedRotation4D (α₁ + α₂) (α₁ * α₂ + 2))^[p] 0 = 0) :
    let c₁ := α₁ + α₂
    let c₂ := α₁ * α₂ + 2
    (X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1) *
        (∑ j ∈ Finset.range (p - 4), C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j) =
      X ^ (p - 1) + 1 +
        ∑ i ∈ Finset.Icc 1 (p - 2), C (periodCellCoeff c₁ c₂ i) * X ^ i := by
  intro c₁ c₂
  obtain ⟨hp5, hk4, hk3, hk2, hk1, _, _, hgp1, _⟩ := periodCellCoeff_period_eq_one hp1 hper
  have hquad : (X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1) =
      X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + 1 := by
    dsimp only [c₁, c₂]; simp only [map_add, map_mul, map_ofNat]; ring
  rw [hquad]
  let R : ℝ[X] := ∑ j ∈ Finset.range (p - 4), C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j
  have hR_coeff : ∀ j : ℤ,
      (if 0 ≤ j ∧ j < (p : ℤ) - 4 then (zeroOrbitCoord c₁ c₂ j : ℝ) else 0) =
        if j < 0 then 0 else R.coeff j.toNat := by
    intro j
    by_cases hj0 : j < 0
    · simp [hj0, not_le.mpr hj0]
    · have hj_nonneg : 0 ≤ j := not_lt.mp hj0
      simp only [hj0, hj_nonneg, true_and, ↓reduceIte, R, coeff_finset_sum_aux, coeff_C_mul_X_pow]
      by_cases hj_hi : j < (p : ℤ) - 4
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj_hi).elim), Finset.sum_eq_single j.toNat]
        · have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg; simp [hj_eq]
        · intro m _ hm; exact ite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hj_hi h).elim)]; symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have := Finset.mem_range.mp hm; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hcoeff_prod : ∀ m : ℕ,
      ((X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + 1) * R).coeff m =
        if m ≤ p - 1 then periodCellCoeff c₁ c₂ m else 0 := by
    intro m
    rw [add_mul, add_mul, add_mul, add_mul, one_mul, coeff_add, coeff_add, coeff_add, coeff_add,
      coeff_X_pow_mul', mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', mul_assoc, coeff_C_mul, coeff_X_mul_aux]
    have hterm : ∀ d : ℕ, (if d ≤ m then R.coeff (m - d) else 0) =
        if (m : ℤ) - (d : ℤ) < (p : ℤ) - 4 then
          (zeroOrbitCoord c₁ c₂ ((m : ℤ) - (d : ℤ)) : ℝ) else 0 := by
      intro d; by_cases hdm : d ≤ m
      · have hr := hR_coeff ((m : ℤ) - (d : ℤ))
        have hnonneg : ¬ ((m : ℤ) - (d : ℤ) < 0) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnonneg h).elim),
          show ((m : ℤ) - (d : ℤ)).toNat = m - d by omega] at hr
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hdm).elim), ← hr]; simp [hdm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hdm h).elim), ite_eq_left_iff.mpr (fun h ↦ by omega),
          zeroOrbitCoord_of_neg _ _ (by omega), Int.cast_zero]
    have ht0 := hterm 0
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, sub_zero] at ht0
    rw [hterm 4, hterm 3, hterm 2, hterm 1, ht0]
    by_cases hm : m ≤ p - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
      have hpad : ∀ d : ℕ, d ≤ 4 →
          (if (m : ℤ) - (d : ℤ) < (p : ℤ) - 4 then
            (zeroOrbitCoord c₁ c₂ ((m : ℤ) - (d : ℤ)) : ℝ) else 0) =
          (zeroOrbitCoord c₁ c₂ ((m : ℤ) - (d : ℤ)) : ℝ) := by
        intro d hd; split_ifs with h
        · rfl
        · have : (m : ℤ) - (d : ℤ) = (p : ℤ) - 4 ∨ (m : ℤ) - (d : ℤ) = (p : ℤ) - 3 ∨
              (m : ℤ) - (d : ℤ) = (p : ℤ) - 2 ∨ (m : ℤ) - (d : ℤ) = (p : ℤ) - 1 := by omega
          rcases this with he | he | he | he
          · rw [he, hk4]; simp
          · rw [he, hk3]; simp
          · rw [he, hk2]; simp
          · rw [he, hk1]; simp
      have hp0 := hpad 0 (by omega); simp only [Nat.cast_zero, sub_zero] at hp0
      dsimp only [periodCellCoeff]
      rw [hpad 4 (by omega), hpad 3 (by omega), hpad 2 (by omega), hpad 1 (by omega), hp0]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
      simp [show ¬ ((m : ℤ) < (p : ℤ) - 4) by omega, show ¬ ((m : ℤ) - 1 < (p : ℤ) - 4) by omega,
        show ¬ ((m : ℤ) - 2 < (p : ℤ) - 4) by omega, show ¬ ((m : ℤ) - 3 < (p : ℤ) - 4) by omega,
        show ¬ ((m : ℤ) - 4 < (p : ℤ) - 4) by omega]
  ext m
  rw [hcoeff_prod m, coeff_add, coeff_add, coeff_X_pow, coeff_one, coeff_finset_sum_aux]
  simp only [coeff_C_mul_X_pow]
  by_cases hm0 : m = 0
  · subst hm0
    have hm_not : (0 : ℕ) ∉ Finset.Icc 1 (p - 2) := by simp
    simp [(periodCellCoeff_zero_one c₁ c₂).1,
      sum_Icc_ite_eq_zero (periodCellCoeff c₁ c₂) hm_not, show 0 ≠ p - 1 by omega]
  · by_cases hmp1 : m = p - 1
    · subst hmp1
      have hm_not : p - 1 ∉ Finset.Icc 1 (p - 2) := by simp; omega
      rw [hgp1]
      simp [sum_Icc_ite_eq_zero (periodCellCoeff c₁ c₂) hm_not, hm0]
    · by_cases hm_lt : m < p - 1
      · have hmem : m ∈ Finset.Icc 1 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ (hmp1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim), Finset.sum_eq_single m]
        · simp
        · intro x _ hx; exact ite_eq_right_iff.mpr fun h ↦ (hx h.symm).elim
        · intro hnot; exact (hnot hmem).elim
      · have hm_not : m ∉ Finset.Icc 1 (p - 2) := by simp; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ (hmp1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim),
          sum_Icc_ite_eq_zero (periodCellCoeff c₁ c₂) hm_not]
        ring

/-- Existence of thresholds $0 < u < v < 1$ from the period-cell inequalities (lines 1190–1193),
valid for any degree parameter $M \ge 2$ (`M = p - 1`). -/
theorem exists_uv_of_periodCellCoeff {M : ℕ} (hM : 2 ≤ M) {g : ℕ → ℝ}
    (hg_rng : ∀ i, 1 ≤ i → i ≤ M - 1 → 0 < g i ∧ g i ≤ 1)
    (hg_one : ∀ i, 1 ≤ i → i ≤ M - 1 → g i = 1 →
      g 1 < g (i - 1) + g (i + 1) ∨
        (g 1 = g (i - 1) + g (i + 1) ∧ 0 < g 1 - g (i + 1))) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ i, 1 ≤ i → i ≤ M - 1 →
        (u < g i ∧ g i < v) ∨
        (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
        (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1)) := by
  classical
  let I : Finset ℕ := Finset.Icc 1 (M - 1)
  let I_eq : Finset ℕ := I.filter (fun i ↦ g i = 1 ∧ g 1 = g (i - 1) + g (i + 1))
  let S_low : Finset ℝ := I.image g ∪ I_eq.image (fun i ↦ g 1 - g (i + 1))
  have h1_mem : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hSlow_ne : S_low.Nonempty :=
    ⟨g 1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1_mem)⟩
  let m_min : ℝ := S_low.min' hSlow_ne
  have hm_pos : 0 < m_min := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; exact (hg_rng i hi1 hi2).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨hiI, hgi1, heq⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiI
      rcases hg_one i hi1 hi2 hgi1 with hlt | ⟨_, hpos⟩
      · linarith
      · exact hpos
  have hm_le_1 : m_min ≤ 1 :=
    (Finset.min'_le S_low (g 1) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h1_mem))).trans (hg_rng 1 le_rfl (by omega)).2
  let u : ℝ := m_min / 2
  have hu_pos : 0 < u := half_pos hm_pos
  have hu_lt1 : u < 1 := by dsimp [u]; linarith
  let S_high : Finset ℝ := (I.filter (fun i ↦ g i ≠ 1)).image g
  let M_max : ℝ := if h : S_high.Nonempty then max u (S_high.max' h) else u
  have hM_ge_u : u ≤ M_max := by
    dsimp [M_max]; split_ifs with h
    · exact le_max_left _ _
    · exact le_rfl
  have hM_lt_1 : M_max < 1 := by
    dsimp [M_max]; split_ifs with h
    · refine max_lt hu_lt1 ((Finset.max'_lt_iff S_high h).mpr fun x hx ↦ ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hiI, hne1⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiI
      exact lt_of_le_of_ne (hg_rng i hi1 hi2).2 hne1
    · exact hu_lt1
  let v : ℝ := (1 + M_max) / 2
  refine ⟨u, v, hu_pos, by dsimp [v]; linarith, by dsimp [v]; linarith, fun i hi1 hi2 ↦ ?_⟩
  have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
  by_cases hgi1 : g i = 1
  · right; rcases hg_one i hi1 hi2 hgi1 with hlt | ⟨heq, _⟩
    · exact Or.inl ⟨hgi1, hlt⟩
    · refine Or.inr ⟨hgi1, heq, ?_⟩
      have hm_le : m_min ≤ g 1 - g (i + 1) := Finset.min'_le S_low _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiI, hgi1, heq⟩)))
      dsimp [u]; linarith
  · left
    have hm_le : m_min ≤ g i := Finset.min'_le S_low _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiI))
    have hmem_high : g i ∈ S_high := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiI, hgi1⟩)
    have hgi_le_M : g i ≤ M_max := by
      dsimp [M_max]; rw [dite_eq_left_of_eq_true (eq_true ⟨g i, hmem_high⟩)]
      exact le_trans (Finset.le_max' S_high _ hmem_high) (le_max_right _ _)
    exact ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩

/-- **Period-cell theorem (`SalemParryFRev.tex`, lines 1132–1194)**:
Whenever the orbit of $(0, 0, 0, 0)$ under `discretizedRotation4D c₁ c₂`
($c_1 = \alpha_1 + \alpha_2$, $c_2 = \alpha_1 \alpha_2 + 2$) returns to $0$ at any step $p \ge 1$
(which forces $p \ge 5$) and every index $1 \le i \le p - 2$ where $g_i = 1$ occurs as a polynomial
identity in $\mathbb{Z}[\alpha_1', \alpha_2']$ (line 1151), there exist $0 < u < v < 1$ satisfying
every inequality of general-degree Lemma `\ref{Str2}` (`lemma_str2_any_deg`), and for any such
thresholds $(u, v)$ and $\beta > \max\{2/u, 1/(1 - v)\}$, the factored polynomial yields
$(1, p)$-eventually-periodic $d_\beta(1)$ and `IsParryNumber β`. -/
theorem period_cell_satisfies_lemma_str2 {α₁ α₂ : ℝ} {p : ℕ} (hp1 : 1 ≤ p)
    (hper : (discretizedRotation4D (α₁ + α₂) (α₁ * α₂ + 2))^[p] 0 = 0)
    (hpoly1 : ∀ i, 1 ≤ i → i ≤ p - 2 →
      periodCellCoeff (α₁ + α₂) (α₁ * α₂ + 2) i = 1 →
      ∀ α₁' α₂' : ℝ,
        (zeroOrbitCoord (α₁ + α₂) (α₁ * α₂ + 2) ((i : ℤ) - 4) : ℝ) +
          (α₁' + α₂') * (zeroOrbitCoord (α₁ + α₂) (α₁ * α₂ + 2) ((i : ℤ) - 3) : ℝ) +
          (α₁' * α₂' + 2) * (zeroOrbitCoord (α₁ + α₂) (α₁ * α₂ + 2) ((i : ℤ) - 2) : ℝ) +
          (α₁' + α₂') * (zeroOrbitCoord (α₁ + α₂) (α₁ * α₂ + 2) ((i : ℤ) - 1) : ℝ) +
          (zeroOrbitCoord (α₁ + α₂) (α₁ * α₂ + 2) (i : ℤ) : ℝ) = 1) :
    let c₁ := α₁ + α₂
    let c₂ := α₁ * α₂ + 2
    let g := periodCellCoeff c₁ c₂
    5 ≤ p ∧ g 0 = 1 ∧ g (p - 1) = 1 ∧
      (∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
        ∀ i, 1 ≤ i → i ≤ p - 2 →
          (u < g i ∧ g i < v) ∨
          (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
          (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1))) ∧
      (∀ {u v : ℝ}, 0 < u → u < v → v < 1 →
        (∀ i, 1 ≤ i → i ≤ p - 2 →
          (u < g i ∧ g i < v) ∨
          (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
          (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1))) →
        ∀ {f : ℤ[X]} {β : ℝ},
          f.Monic → f.natDegree = p + 1 → f.coeff 0 = 1 →
          2 / u < β → 1 / (1 - v) < β →
          f.map (algebraMap ℤ ℝ) =
            (X - C β) * (X - C β⁻¹) *
              ((X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1) *
                (∑ j ∈ Finset.range (p - 4),
                  C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j)) →
          f.reverse = f ∧
            IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 p ∧
            (∃ q, q ∣ p ∧ 1 ≤ q ∧ IsMinimalPeriodic (betaExpansionOneDigit β) 1 q) ∧
            IsParryNumber β) := by
  intro c₁ c₂ g
  obtain ⟨hp5, _, _, _, _, _, _, hgp1, _⟩ := periodCellCoeff_period_eq_one hp1 hper
  have hg0 : g 0 = 1 := (periodCellCoeff_zero_one c₁ c₂).1
  have hgp_sub : g (p - 1) = 1 := hgp1
  have hg_one : ∀ i, 1 ≤ i → i ≤ p - 2 → g i = 1 →
      g 1 < g (i - 1) + g (i + 1) ∨
        (g 1 = g (i - 1) + g (i + 1) ∧ 0 < g 1 - g (i + 1)) := by
    intro i hi1 hi2 hgi1
    obtain ⟨hk2, hk31, hk40⟩ := (fourSRS_poly_eq_one_iff _ _ _ _ _).mp (hpoly1 i hi1 hi2 hgi1)
    obtain ⟨hle, hstrict⟩ := periodCellCoeff_one_ineq c₁ c₂ hi1 hk2 hk31 hk40
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hstrict heq⟩
  obtain ⟨u₀, v₀, hu₀, hu₀v₀, hv₀, hg_cond₀⟩ :=
    exists_uv_of_periodCellCoeff (M := p - 1) (by omega)
      (fun i _ _ ↦ periodCellCoeff_mem_Ioc c₁ c₂ i) hg_one
  refine ⟨hp5, hg0, hgp_sub, ⟨u₀, v₀, hu₀, hu₀v₀, hv₀, hg_cond₀⟩, ?_⟩
  intro u v hu huv hv hg_cond f β hf_mon hf_deg hf0 hβu hβv hfac
  have hfac_g := periodCellPoly_factor_eq (α₁ := α₁) (α₂ := α₂) hp1 hper
  dsimp only at hfac_g
  rw [hfac_g] at hfac
  have hres := lemma_str2_any_deg (M := p - 1) (by omega) hf_mon
    (by omega : f.natDegree = (p - 1) + 2) hf0 hu huv hv hβu hβv hg0 hgp_sub
    (by simpa only [show (p - 1) - 1 = p - 2 by omega] using hg_cond)
    (by simpa only [show (p - 1) - 1 = p - 2 by omega] using hfac)
  simpa only [show (p - 1) + 1 = p by omega] using hres

private lemma eval_cubic_real (a b c y : ℝ) :
    (X ^ 3 - C a * X ^ 2 - C b * X + C c).eval y = y ^ 3 - a * y ^ 2 - b * y + c := by
  simp [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

private lemma witness_L1_params :
    ∃ α₁ α₂ β : ℝ,
      (1 / 2 : ℝ) < α₁ ∧ α₁ < 9 / 16 ∧ (-3 / 8 : ℝ) < α₂ ∧ α₂ < -5 / 16 ∧ 94 < β ∧
        (X ^ 6 - 100 * X ^ 5 - 17 * X ^ 4 - 181 * X ^ 3 - 17 * X ^ 2 - 100 * X + 1 : ℤ[X]).map
            (algebraMap ℤ ℝ) =
          (X - C β) * (X - C β⁻¹) * ((X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1)) := by
  let Q : ℝ[X] := X ^ 3 - C 100 * X ^ 2 - C 20 * X + C 19
  have hQ_m1 : Q.eval (-9 / 16) < 0 := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  have hQ_m2 : 0 < Q.eval (-1 / 2) := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  have hQ_p1 : 0 < Q.eval (5 / 16) := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  have hQ_p2 : Q.eval (3 / 8) < 0 := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  have hQ_b1 : Q.eval 95 < 0 := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  have hQ_b2 : 0 < Q.eval 102 := by dsimp [Q]; rw [eval_cubic_real]; norm_num
  obtain ⟨y₁, hy₁_mem, hy₁_root⟩ :=
    intermediate_value_Icc (by norm_num : (-9 / 16 : ℝ) ≤ -1 / 2) Q.continuous.continuousOn
      ⟨hQ_m1.le, hQ_m2.le⟩
  obtain ⟨y₂, hy₂_mem, hy₂_root⟩ :=
    intermediate_value_Icc' (by norm_num : (5 / 16 : ℝ) ≤ 3 / 8) Q.continuous.continuousOn
      ⟨hQ_p2.le, hQ_p1.le⟩
  obtain ⟨γ, hγ_mem, hγ_root⟩ :=
    intermediate_value_Icc (by norm_num : (95 : ℝ) ≤ 102) Q.continuous.continuousOn
      ⟨hQ_b1.le, hQ_b2.le⟩
  dsimp only at hy₁_root hy₂_root hγ_root
  have hy₁_gt : -9 / 16 < y₁ :=
    lt_of_le_of_ne hy₁_mem.1 fun h ↦ by rw [h, hy₁_root] at hQ_m1; exact lt_irrefl _ hQ_m1
  have hy₁_lt : y₁ < -1 / 2 :=
    lt_of_le_of_ne hy₁_mem.2 fun h ↦ by rw [← h, hy₁_root] at hQ_m2; exact lt_irrefl _ hQ_m2
  have hy₂_gt : 5 / 16 < y₂ :=
    lt_of_le_of_ne hy₂_mem.1 fun h ↦ by rw [h, hy₂_root] at hQ_p1; exact lt_irrefl _ hQ_p1
  have hy₂_lt : y₂ < 3 / 8 :=
    lt_of_le_of_ne hy₂_mem.2 fun h ↦ by rw [← h, hy₂_root] at hQ_p2; exact lt_irrefl _ hQ_p2
  have hγ_gt : 95 < γ :=
    lt_of_le_of_ne hγ_mem.1 fun h ↦ by rw [h, hγ_root] at hQ_b1; exact lt_irrefl _ hQ_b1
  have hQ_mon : Q.Monic := by dsimp [Q]; monicity!
  have hQ_deg : Q.natDegree = 3 := by dsimp [Q]; compute_degree!
  obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hy₁_root
  have hQ₁_mon : Q₁.Monic := (monic_X_sub_C y₁).of_mul_monic_left (hQ₁ ▸ hQ_mon)
  have hQ₁_deg : Q₁.natDegree = 2 := by
    have := congrArg natDegree hQ₁
    rw [hQ_deg, (monic_X_sub_C y₁).natDegree_mul' hQ₁_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₁_y₂ : Q₁.IsRoot y₂ := by
    have h := congrArg (eval y₂) hQ₁
    rw [hy₂_root, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (by linarith only [hy₁_lt, hy₂_gt]))
  obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁_y₂
  have hQ₂_mon : Q₂.Monic := (monic_X_sub_C y₂).of_mul_monic_left (hQ₂ ▸ hQ₁_mon)
  have hQ₂_deg : Q₂.natDegree = 1 := by
    have := congrArg natDegree hQ₂
    rw [hQ₁_deg, (monic_X_sub_C y₂).natDegree_mul' hQ₂_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₂_γ : Q₂.IsRoot γ := by
    have h := congrArg (eval γ) (hQ₁.trans (by rw [hQ₂]))
    simp only [hγ_root, eval_mul, eval_sub, eval_X, eval_C] at h
    have h1 := (mul_eq_zero.mp h.symm).resolve_left
      (sub_ne_zero.mpr (by linarith only [hy₁_lt, hγ_gt]))
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (by linarith only [hy₂_lt, hγ_gt]))
  obtain ⟨Q₃, hQ₃⟩ := dvd_iff_isRoot.mpr hQ₂_γ
  have hQ₃_mon : Q₃.Monic := (monic_X_sub_C γ).of_mul_monic_left (hQ₃ ▸ hQ₂_mon)
  have hQ₃_deg : Q₃.natDegree = 0 := by
    have := congrArg natDegree hQ₃
    rw [hQ₂_deg, (monic_X_sub_C γ).natDegree_mul' hQ₃_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₃_one : Q₃ = 1 := by
    rw [eq_C_of_natDegree_eq_zero hQ₃_deg,
      show Q₃.coeff 0 = Q₃.leadingCoeff by rw [leadingCoeff, hQ₃_deg], hQ₃_mon, map_one]
  have hQ_fac : Q = (X - C y₁) * (X - C y₂) * (X - C γ) := by
    rw [hQ₁, hQ₂, hQ₃, hQ₃_one, mul_one]; ring
  let Q_exp : ℝ[X] :=
    X ^ 3 - C (y₁ + y₂ + γ) * X ^ 2 + C (y₁ * y₂ + y₂ * γ + γ * y₁) * X - C (y₁ * y₂ * γ)
  have hQ_eq : Q = Q_exp := by
    rw [hQ_fac]; dsimp [Q_exp]; simp only [map_add, map_mul]; ring
  have hsum1 : y₁ + y₂ + γ = 100 := by
    have hc2 := congrArg (·.coeff 2) hQ_eq
    dsimp [Q, Q_exp] at hc2
    simp only [coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ↓reduceIte] at hc2
    norm_num at hc2; linarith only [hc2]
  have hsum2 : y₁ * y₂ + y₂ * γ + γ * y₁ = -20 := by
    have hc1 := congrArg (·.coeff 1) hQ_eq
    dsimp [Q, Q_exp] at hc1
    simp only [coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ↓reduceIte] at hc1
    norm_num at hc1; linarith only [hc1]
  have hprod3 : y₁ * y₂ * γ = -19 := by
    have hc0 := congrArg (·.coeff 0) hQ_eq
    dsimp [Q, Q_exp] at hc0
    simp only [coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ↓reduceIte] at hc0
    norm_num at hc0; linarith only [hc0]
  let α₁ : ℝ := -y₁
  let α₂ : ℝ := -y₂
  let β : ℝ := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have hdisc : 0 < γ ^ 2 - 4 := by nlinarith only [hγ_gt]
  have hsq : Real.sqrt (γ ^ 2 - 4) ^ 2 = γ ^ 2 - 4 := Real.sq_sqrt hdisc.le
  have hsqrt_gt : 93 < Real.sqrt (γ ^ 2 - 4) := by
    nlinarith only [Real.sqrt_nonneg (γ ^ 2 - 4), hsq, hγ_gt]
  have hβ_gt94 : 94 < β := by dsimp [β]; linarith only [hγ_gt, hsqrt_gt]
  have hβ_pos : 0 < β := by linarith only [hβ_gt94]
  have hβ_quad : β ^ 2 - γ * β + 1 = 0 := by dsimp [β]; linear_combination hsq / 4
  have hβ_sum : β + β⁻¹ = γ := by
    have hmul := congrArg (· * β⁻¹) hβ_quad
    simp only [zero_mul, add_mul, sub_mul, one_mul, sq, mul_assoc,
      mul_inv_cancel₀ hβ_pos.ne'] at hmul
    linarith only [hmul]
  refine ⟨α₁, α₂, β, by dsimp [α₁]; linarith only [hy₁_lt], by dsimp [α₁]; linarith only [hy₁_gt],
    by dsimp [α₂]; linarith only [hy₂_lt], by dsimp [α₂]; linarith only [hy₂_gt], hβ_gt94, ?_⟩
  have hqβ : (X - C β) * (X - C β⁻¹) = X ^ 2 - C γ * X + 1 := by
    have h1 : (1 : ℝ[X]) = C (β * β⁻¹) := by rw [mul_inv_cancel₀ hβ_pos.ne', map_one]
    rw [h1, ← hβ_sum, map_add, map_mul]; ring
  have hexp :
      (X ^ 2 - C γ * X + 1) * ((X ^ 2 + (-C y₁) * X + 1) * (X ^ 2 + (-C y₂) * X + 1)) =
        X ^ 6 - C (y₁ + y₂ + γ) * X ^ 5 + C (y₁ * y₂ + y₂ * γ + γ * y₁ + 3) * X ^ 4 -
          C (y₁ * y₂ * γ + 2 * (y₁ + y₂ + γ)) * X ^ 3 +
          C (y₁ * y₂ + y₂ * γ + γ * y₁ + 3) * X ^ 2 - C (y₁ + y₂ + γ) * X + 1 := by
    simp only [map_add, map_mul, map_ofNat]; ring
  rw [hqβ, show C α₁ = -C y₁ from map_neg C y₁, show C α₂ = -C y₂ from map_neg C y₂, hexp,
    hsum1, hsum2, hprod3]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.C_ofNat]
  norm_num; simp only [Polynomial.C_ofNat]; ring

private lemma neg_ceil_eq_of_bounds (x : ℝ) (k : ℤ)
    (hlo : -((k : ℝ) + 1) < x) (hhi : x ≤ -(k : ℝ)) : -Int.ceil x = k := by
  rw [neg_eq_iff_eq_neg, Int.ceil_eq_iff, Int.cast_neg]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private lemma discretizedRotation4D_step_eq (c₁ c₂ : ℝ) (a b c d kn : ℤ)
    (h : -Int.ceil (c₁ * (d : ℝ) + c₂ * (c : ℝ) + c₁ * (b : ℝ) + (a : ℝ) - 1) = kn) :
    discretizedRotation4D c₁ c₂ ![a, b, c, d] = ![b, c, d, kn] := by
  ext i; fin_cases i <;> [rfl; rfl; rfl; exact h]

private lemma witness_L1_orbit {c₁ c₂ : ℝ} (hc₁_gt : (1 / 8 : ℝ) < c₁) (hc₁_lt : c₁ < 1 / 4)
    (hc₂_gt : (229 / 128 : ℝ) < c₂) (hc₂_lt : c₂ < 59 / 32) :
    (discretizedRotation4D c₁ c₂)^[12] 0 = 0 ∧
      zeroOrbitCoord c₁ c₂ 0 = 1 ∧ zeroOrbitCoord c₁ c₂ 1 = 0 ∧
      zeroOrbitCoord c₁ c₂ 2 = -1 ∧ zeroOrbitCoord c₁ c₂ 3 = 1 ∧
      zeroOrbitCoord c₁ c₂ 4 = 1 ∧ zeroOrbitCoord c₁ c₂ 5 = -1 ∧
      zeroOrbitCoord c₁ c₂ 6 = 0 ∧ zeroOrbitCoord c₁ c₂ 7 = 1 ∧
      zeroOrbitCoord c₁ c₂ 8 = 0 ∧ zeroOrbitCoord c₁ c₂ 9 = 0 ∧
      zeroOrbitCoord c₁ c₂ 10 = 0 := by
  let s1 : Fin 4 → ℤ := ![0, 0, 0, 1]
  let s2 : Fin 4 → ℤ := ![0, 0, 1, 0]
  let s3 : Fin 4 → ℤ := ![0, 1, 0, -1]
  let s4 : Fin 4 → ℤ := ![1, 0, -1, 1]
  let s5 : Fin 4 → ℤ := ![0, -1, 1, 1]
  let s6 : Fin 4 → ℤ := ![-1, 1, 1, -1]
  let s7 : Fin 4 → ℤ := ![1, 1, -1, 0]
  let s8 : Fin 4 → ℤ := ![1, -1, 0, 1]
  let s9 : Fin 4 → ℤ := ![-1, 0, 1, 0]
  let s10 : Fin 4 → ℤ := ![0, 1, 0, 0]
  let s11 : Fin 4 → ℤ := ![1, 0, 0, 0]
  have hs0 : discretizedRotation4D c₁ c₂ 0 = s1 := by
    rw [show (0 : Fin 4 → ℤ) = ![0, 0, 0, 0] from by ext i; fin_cases i <;> rfl]
    exact discretizedRotation4D_step_eq c₁ c₂ 0 0 0 0 1
      (neg_ceil_eq_of_bounds _ 1 (by norm_num) (by norm_num))
  have hs1 : discretizedRotation4D c₁ c₂ s1 = s2 :=
    discretizedRotation4D_step_eq c₁ c₂ 0 0 0 1 0
      (neg_ceil_eq_of_bounds _ 0 (by norm_num; linarith only [hc₁_gt])
        (by norm_num; linarith only [hc₁_lt]))
  have hs2 : discretizedRotation4D c₁ c₂ s2 = s3 :=
    discretizedRotation4D_step_eq c₁ c₂ 0 0 1 0 (-1)
      (neg_ceil_eq_of_bounds _ (-1) (by norm_num; linarith only [hc₂_gt])
        (by norm_num; linarith only [hc₂_lt]))
  have hs3 : discretizedRotation4D c₁ c₂ s3 = s4 :=
    discretizedRotation4D_step_eq c₁ c₂ 0 1 0 (-1) 1
      (neg_ceil_eq_of_bounds _ 1 (by ring_nf; norm_num) (by ring_nf; norm_num))
  have hs4 : discretizedRotation4D c₁ c₂ s4 = s5 :=
    discretizedRotation4D_step_eq c₁ c₂ 1 0 (-1) 1 1
      (neg_ceil_eq_of_bounds _ 1 (by norm_num; linarith only [hc₁_gt, hc₂_lt])
        (by norm_num; linarith only [hc₁_lt, hc₂_gt]))
  have hs5 : discretizedRotation4D c₁ c₂ s5 = s6 :=
    discretizedRotation4D_step_eq c₁ c₂ 0 (-1) 1 1 (-1)
      (neg_ceil_eq_of_bounds _ (-1) (by norm_num; linarith only [hc₂_gt])
        (by norm_num; linarith only [hc₂_lt]))
  have hs6 : discretizedRotation4D c₁ c₂ s6 = s7 :=
    discretizedRotation4D_step_eq c₁ c₂ (-1) 1 1 (-1) 0
      (neg_ceil_eq_of_bounds _ 0 (by norm_num; linarith only [hc₂_gt])
        (by norm_num; linarith only [hc₂_lt]))
  have hs7 : discretizedRotation4D c₁ c₂ s7 = s8 :=
    discretizedRotation4D_step_eq c₁ c₂ 1 1 (-1) 0 1
      (neg_ceil_eq_of_bounds _ 1 (by norm_num; linarith only [hc₁_gt, hc₂_lt])
        (by norm_num; linarith only [hc₁_lt, hc₂_gt]))
  have hs8 : discretizedRotation4D c₁ c₂ s8 = s9 :=
    discretizedRotation4D_step_eq c₁ c₂ 1 (-1) 0 1 0
      (neg_ceil_eq_of_bounds _ 0 (by ring_nf; norm_num) (by ring_nf; norm_num))
  have hs9 : discretizedRotation4D c₁ c₂ s9 = s10 :=
    discretizedRotation4D_step_eq c₁ c₂ (-1) 0 1 0 0
      (neg_ceil_eq_of_bounds _ 0 (by norm_num; linarith only [hc₂_gt])
        (by norm_num; linarith only [hc₂_lt]))
  have hs10 : discretizedRotation4D c₁ c₂ s10 = s11 :=
    discretizedRotation4D_step_eq c₁ c₂ 0 1 0 0 0
      (neg_ceil_eq_of_bounds _ 0 (by norm_num; linarith only [hc₁_gt])
        (by norm_num; linarith only [hc₁_lt]))
  have hs11 : discretizedRotation4D c₁ c₂ s11 = 0 := by
    rw [show (0 : Fin 4 → ℤ) = ![0, 0, 0, 0] from by ext i; fin_cases i <;> rfl]
    exact discretizedRotation4D_step_eq c₁ c₂ 1 0 0 0 0
      (neg_ceil_eq_of_bounds _ 0 (by norm_num) (by norm_num))
  have hit1 : (discretizedRotation4D c₁ c₂)^[1] 0 = s1 := hs0
  have hit2 : (discretizedRotation4D c₁ c₂)^[2] 0 = s2 := by
    rw [Function.iterate_succ_apply', hit1, hs1]
  have hit3 : (discretizedRotation4D c₁ c₂)^[3] 0 = s3 := by
    rw [Function.iterate_succ_apply', hit2, hs2]
  have hit4 : (discretizedRotation4D c₁ c₂)^[4] 0 = s4 := by
    rw [Function.iterate_succ_apply', hit3, hs3]
  have hit5 : (discretizedRotation4D c₁ c₂)^[5] 0 = s5 := by
    rw [Function.iterate_succ_apply', hit4, hs4]
  have hit6 : (discretizedRotation4D c₁ c₂)^[6] 0 = s6 := by
    rw [Function.iterate_succ_apply', hit5, hs5]
  have hit7 : (discretizedRotation4D c₁ c₂)^[7] 0 = s7 := by
    rw [Function.iterate_succ_apply', hit6, hs6]
  have hit8 : (discretizedRotation4D c₁ c₂)^[8] 0 = s8 := by
    rw [Function.iterate_succ_apply', hit7, hs7]
  have hit9 : (discretizedRotation4D c₁ c₂)^[9] 0 = s9 := by
    rw [Function.iterate_succ_apply', hit8, hs8]
  have hit10 : (discretizedRotation4D c₁ c₂)^[10] 0 = s10 := by
    rw [Function.iterate_succ_apply', hit9, hs9]
  have hit11 : (discretizedRotation4D c₁ c₂)^[11] 0 = s11 := by
    rw [Function.iterate_succ_apply', hit10, hs10]
  have hit12 : (discretizedRotation4D c₁ c₂)^[12] 0 = 0 := by
    rw [Function.iterate_succ_apply', hit11, hs11]
  refine ⟨hit12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : ℤ) = (0 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit1]; rfl
  · rw [show (1 : ℤ) = (1 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit2]; rfl
  · rw [show (2 : ℤ) = (2 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit3]; rfl
  · rw [show (3 : ℤ) = (3 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit4]; rfl
  · rw [show (4 : ℤ) = (4 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit5]; rfl
  · rw [show (5 : ℤ) = (5 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit6]; rfl
  · rw [show (6 : ℤ) = (6 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit7]; rfl
  · rw [show (7 : ℤ) = (7 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit8]; rfl
  · rw [show (8 : ℤ) = (8 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit9]; rfl
  · rw [show (9 : ℤ) = (9 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit10]; rfl
  · rw [show (10 : ℤ) = (10 : ℕ) from rfl, zeroOrbitCoord_ofNat, hit11]; rfl

/-- Concrete even-period ($p = 12$) non-vacuity witness for `period_cell_satisfies_lemma_str2`:
for the sextic trace roots $(\alpha_1, \alpha_2) \in (-2, 2)^2$ and dominant root $\beta > 94$
of $x^6 - 100 x^5 - 17 x^4 - 181 x^3 - 17 x^2 - 100 x + 1$ (inside $\mathcal{L}_1$), the origin
orbit returns to $0$ at step $p = 12$ with $g_3 = g_8 = 1$ satisfying the L1151 polynomial
identity (`fourSRS_poly_eq_one_iff`), and `period_cell_satisfies_lemma_str2` yields $(1, 12)$-
periodicity and `IsParryNumber β` for the degree-$13$ polynomial $f$. -/
theorem period_cell_witness_twelve_L1 :
    ∃ α₁ α₂ β : ℝ,
      α₁ ∈ Set.Ioo (-2 : ℝ) 2 ∧ α₂ ∈ Set.Ioo (-2 : ℝ) 2 ∧ α₁ ≠ α₂ ∧
        let c₁ := α₁ + α₂
        let c₂ := α₁ * α₂ + 2
        let R : ℤ[X] := X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1
        let P : ℤ[X] :=
          X ^ 6 - 100 * X ^ 5 - 17 * X ^ 4 - 181 * X ^ 3 - 17 * X ^ 2 - 100 * X + 1
        let f : ℤ[X] := R * P
        (discretizedRotation4D c₁ c₂)^[12] 0 = 0 ∧
        periodCellCoeff c₁ c₂ 3 = 1 ∧
        periodCellCoeff c₁ c₂ 8 = 1 ∧
        f.Monic ∧ f.natDegree = 13 ∧ f.coeff 0 = 1 ∧
        f.map (algebraMap ℤ ℝ) =
          (X - C β) * (X - C β⁻¹) *
            ((X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1) *
              (∑ j ∈ Finset.range (12 - 4),
                C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j)) ∧
        f.reverse = f ∧
        IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 12 ∧
        (∃ q, q ∣ 12 ∧ 1 ≤ q ∧ IsMinimalPeriodic (betaExpansionOneDigit β) 1 q) ∧
        IsParryNumber β := by
  obtain ⟨α₁, α₂, β, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hβ_gt94, hP_fac⟩ := witness_L1_params
  let c₁ : ℝ := α₁ + α₂
  let c₂ : ℝ := α₁ * α₂ + 2
  have hc₁_gt : (1 / 8 : ℝ) < c₁ := by dsimp [c₁]; linarith only [hα₁_gt, hα₂_gt]
  have hc₁_lt : c₁ < 1 / 4 := by dsimp [c₁]; linarith only [hα₁_lt, hα₂_lt]
  have hc₂_gt : (229 / 128 : ℝ) < c₂ := by
    dsimp [c₂]; nlinarith only [hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt]
  have hc₂_lt : c₂ < 59 / 32 := by
    dsimp [c₂]; nlinarith only [hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt]
  obtain ⟨hit12, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10⟩ :=
    witness_L1_orbit hc₁_gt hc₁_lt hc₂_gt hc₂_lt
  have hg1 : periodCellCoeff c₁ c₂ 1 = c₁ := by
    simp [periodCellCoeff, zeroOrbitCoord_of_neg, hk0, hk1]
  have hg2 : periodCellCoeff c₁ c₂ 2 = c₂ - 1 := by
    simp [periodCellCoeff, zeroOrbitCoord_of_neg, hk0, hk1, hk2]; ring
  have hg3 : periodCellCoeff c₁ c₂ 3 = 1 := by
    simp [periodCellCoeff, zeroOrbitCoord_of_neg, hk0, hk1, hk2, hk3]
  have hg4 : periodCellCoeff c₁ c₂ 4 = 2 + c₁ - c₂ := by
    simp [periodCellCoeff, hk0, hk1, hk2, hk3, hk4]; ring
  have hg5 : periodCellCoeff c₁ c₂ 5 = c₂ - 1 := by
    simp [periodCellCoeff, hk1, hk2, hk3, hk4, hk5]; ring
  have hg6 : periodCellCoeff c₁ c₂ 6 = c₂ - 1 := by
    simp [periodCellCoeff, hk2, hk3, hk4, hk5, hk6]; ring
  have hg7 : periodCellCoeff c₁ c₂ 7 = 2 + c₁ - c₂ := by
    simp [periodCellCoeff, hk3, hk4, hk5, hk6, hk7]; ring
  have hg8 : periodCellCoeff c₁ c₂ 8 = 1 := by
    simp [periodCellCoeff, hk4, hk5, hk6, hk7, hk8]
  have hg9 : periodCellCoeff c₁ c₂ 9 = c₂ - 1 := by
    simp [periodCellCoeff, hk5, hk6, hk7, hk8, hk9]; ring
  have hg10 : periodCellCoeff c₁ c₂ 10 = c₁ := by
    simp [periodCellCoeff, hk6, hk7, hk8, hk9, hk10]
  have hpoly1 : ∀ i, 1 ≤ i → i ≤ 12 - 2 → periodCellCoeff c₁ c₂ i = 1 →
      ∀ α₁' α₂' : ℝ,
        (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 4) : ℝ) +
          (α₁' + α₂') * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 3) : ℝ) +
          (α₁' * α₂' + 2) * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 2) : ℝ) +
          (α₁' + α₂') * (zeroOrbitCoord c₁ c₂ ((i : ℤ) - 1) : ℝ) +
          (zeroOrbitCoord c₁ c₂ (i : ℤ) : ℝ) = 1 := by
    intro i hi1 hi2 hgi α₁' α₂'
    interval_cases i
    · exact absurd hgi (by rw [hg1]; linarith only [hc₁_lt])
    · exact absurd hgi (by rw [hg2]; linarith only [hc₂_lt])
    · norm_num; rw [hk0, hk1, hk2, hk3]; norm_num
    · exact absurd hgi (by rw [hg4]; linarith only [hc₁_lt, hc₂_gt])
    · exact absurd hgi (by rw [hg5]; linarith only [hc₂_lt])
    · exact absurd hgi (by rw [hg6]; linarith only [hc₂_lt])
    · exact absurd hgi (by rw [hg7]; linarith only [hc₁_lt, hc₂_gt])
    · norm_num; rw [hk4, hk5, hk6, hk7, hk8]; norm_num; ring
    · exact absurd hgi (by rw [hg9]; linarith only [hc₂_lt])
    · exact absurd hgi (by rw [hg10]; linarith only [hc₁_lt])
  let R : ℤ[X] := X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1
  let P : ℤ[X] := X ^ 6 - 100 * X ^ 5 - 17 * X ^ 4 - 181 * X ^ 3 - 17 * X ^ 2 - 100 * X + 1
  let f : ℤ[X] := R * P
  have hR_mon : R.Monic := by dsimp [R]; monicity!
  have hP_mon : P.Monic := by dsimp [P]; monicity!
  have hR_deg : R.natDegree = 7 := by dsimp [R]; compute_degree!
  have hP_deg : P.natDegree = 6 := by dsimp [P]; compute_degree!
  have hf_mon : f.Monic := hR_mon.mul hP_mon
  have hf_deg : f.natDegree = 12 + 1 := by
    dsimp [f]; rw [hR_mon.natDegree_mul hP_mon, hR_deg, hP_deg]
  have hf0 : f.coeff 0 = 1 := by dsimp [f, R, P]; simp
  have hsum_R : (∑ j ∈ Finset.range (12 - 4), C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j) =
      R.map (algebraMap ℤ ℝ) := by
    rw [show 12 - 4 = 8 from rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7]
    dsimp [R]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Int.cast_one, Int.cast_zero, Int.cast_neg, map_one, map_zero, map_neg]
    ring
  have hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        ((X ^ 2 + C α₁ * X + 1) * (X ^ 2 + C α₂ * X + 1) *
          (∑ j ∈ Finset.range (12 - 4), C (zeroOrbitCoord c₁ c₂ (j : ℤ) : ℝ) * X ^ j)) := by
    dsimp only [f]
    rw [Polynomial.map_mul, hP_fac, hsum_R]; ring
  have hβu : 2 / (1 / 16 : ℝ) < β := by linarith only [hβ_gt94]
  have hβv : 1 / (1 - (7 / 8 : ℝ)) < β := by linarith only [hβ_gt94]
  have hstr := period_cell_satisfies_lemma_str2 (by norm_num : 1 ≤ 12) hit12 hpoly1
  have ⟨hrev, hev, hmin, hparry⟩ :=
    hstr.2.2.2.2 (u := 1 / 16) (v := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
      (fun i hi1 hi2 ↦ by
        interval_cases i
        · left; rw [hg1]; exact ⟨by linarith only [hc₁_gt], by linarith only [hc₁_lt]⟩
        · left; rw [hg2]; exact ⟨by linarith only [hc₂_gt], by linarith only [hc₂_lt]⟩
        · right; left; refine ⟨hg3, ?_⟩
          rw [hg1, hg2, hg4]; linarith only [hc₁_gt, hc₂_gt]
        · left; rw [hg4]
          exact ⟨by linarith only [hc₁_gt, hc₂_lt], by linarith only [hc₁_lt, hc₂_gt]⟩
        · left; rw [hg5]; exact ⟨by linarith only [hc₂_gt], by linarith only [hc₂_lt]⟩
        · left; rw [hg6]; exact ⟨by linarith only [hc₂_gt], by linarith only [hc₂_lt]⟩
        · left; rw [hg7]
          exact ⟨by linarith only [hc₁_gt, hc₂_lt], by linarith only [hc₁_lt, hc₂_gt]⟩
        · right; left; refine ⟨hg8, ?_⟩
          rw [hg1, hg7, hg9]; linarith only [hc₁_gt, hc₂_gt]
        · left; rw [hg9]; exact ⟨by linarith only [hc₂_gt], by linarith only [hc₂_lt]⟩
        · left; rw [hg10]; exact ⟨by linarith only [hc₁_gt], by linarith only [hc₁_lt]⟩)
      hf_mon hf_deg hf0 hβu hβv hfac
  exact ⟨α₁, α₂, β,
    Set.mem_Ioo.mpr ⟨by linarith only [hα₁_gt], by linarith only [hα₁_lt]⟩,
    Set.mem_Ioo.mpr ⟨by linarith only [hα₂_gt], by linarith only [hα₂_lt]⟩,
    by linarith only [hα₁_gt, hα₂_lt],
    hit12, hg3, hg8, hf_mon, hf_deg, hf0, hfac, hrev, hev, hmin, hparry⟩

end PeriodCellLemmaStr2

end Papers.arxiv_2206_06675
