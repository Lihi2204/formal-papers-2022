module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions and Finite-Time Identities for Pair Empirical Measures

This module defines discrete-time finite-state Markov chain trajectories, one- and two-point
time-averaged observables, pair empirical occupation measures, jump count matrices, tilted
matrices, finite-time trajectory moment generating functions, pair empirical rate functionals,
variational action functionals, and driven transition matrices, together with their finite-time
algebraic identities.

## Main declarations

* `Papers.arxiv_2201_00582.pathProb`: path probability of a trajectory `X : Fin (n + 1) → V`.
* `Papers.arxiv_2201_00582.observable`: one- and two-point time-averaged observable `C_n`.
* `Papers.arxiv_2201_00582.pairEmpirical`: pair empirical occupation measure `L_n^{(2)}`.
* `Papers.arxiv_2201_00582.jumpCount`: integer jump count matrix `T_n`.
* `Papers.arxiv_2201_00582.tiltedMatrix`: exponentially tilted matrix
  `(Π_s)_{ij} = Π_{ij} e^{s_{ij}}`.
* `Papers.arxiv_2201_00582.trajMGF`: finite-time moment generating function `Z_{N,n}(s)`.
* `Papers.arxiv_2201_00582.rateFunctional`: Markov pair empirical rate functional `H[ν]`.
* `Papers.arxiv_2201_00582.iidRateFunctional`: i.i.d. pair empirical rate functional
  `H_{i.i.d.}[ν]`.
* `Papers.arxiv_2201_00582.actionFunctional`: variational action / SCGF functional `λ_N[ν]`.
* `Papers.arxiv_2201_00582.drivenMatrix`: driven transition matrix `\tilde{Π}_{ij}`.
* `Papers.arxiv_2201_00582.observable_eq_sum_pairEmpirical`: contraction identity
  `C_n = ∑_{i,j} f(i,j) L_n^{(2)}(i,j)`.
* `Papers.arxiv_2201_00582.jumpCount_flow_conservation`: discrete flow conservation at every
  state.
* `Papers.arxiv_2201_00582.radon_nikodym_pairEmpirical`: finite-time exponential tilting identity.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`): `eq:Cost`, `eq:PairEmp`, `eq:ContrForm`,
  `eq:LevPair`, `eq:FinProofMarkov0`–`eq:nuT`, `eq:TiltMatr`, `eq:moment_trajectories`,
  `eq:FinAct`–`eq:l4`, and `eq:DrivenProcess` (lines 100–408).

## Formalization Notes

* In `Main_Combinatorial.tex:259-262` (path endpoint Kirchhoff deltas), the `+1` offsets in
  `δ_{∑_j t_{1j} + 1, ∑_j t_{j1}}` and `δ_{∑_j t_{Fj}, ∑_j t_{jF} + 1}` are swapped
  relative to the prose at line 257 (`∑_j t_{1j} = 1 + ∑_j t_{j1}` and
  `1 + ∑_j t_{Fj} = ∑_j t_{jF}`). Lemma `jumpCount_cycle_or_path` establishes the exact
  conservation identities.
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix ProbabilityTheory Real

@[expose] public section

section Trajectories

variable {V : Type*}

/-- Path probability `p₀(X₀) ∏_{ℓ=0}^{n-1} P(X_ℓ, X_{ℓ+1})` of a length-`n` discrete-time
trajectory `X : Fin (n + 1) → V` under initial distribution `p₀` and transition matrix `P`. -/
def pathProb (p₀ : V → ℝ) (P : Matrix V V ℝ) {n : ℕ} (X : Fin (n + 1) → V) : ℝ :=
  p₀ (X 0) * ∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ)

theorem pathProb_def (p₀ : V → ℝ) (P : Matrix V V ℝ) {n : ℕ} (X : Fin (n + 1) → V) :
    pathProb p₀ P X = p₀ (X 0) * ∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ) :=
  rfl

/-- One- and two-point time-averaged observable `C_n = n⁻¹ ∑_{ℓ=0}^{n-1} f(X_ℓ, X_{ℓ+1})`. -/
noncomputable def observable (f : V → V → ℝ) {n : ℕ} (X : Fin (n + 1) → V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ ℓ : Fin n, f (X ℓ.castSucc) (X ℓ.succ)

theorem observable_def (f : V → V → ℝ) {n : ℕ} (X : Fin (n + 1) → V) :
    observable f X = (n : ℝ)⁻¹ * ∑ ℓ : Fin n, f (X ℓ.castSucc) (X ℓ.succ) :=
  rfl

/-- Specialization of `observable` to a single-time observable `f i j = g i`. -/
theorem observable_of_state_fn (g : V → ℝ) {n : ℕ} (X : Fin (n + 1) → V) :
    observable (fun i _ ↦ g i) X = (n : ℝ)⁻¹ * ∑ ℓ : Fin n, g (X ℓ.castSucc) :=
  rfl

variable [DecidableEq V]

/-- Jump count matrix `T_n(X)_{ij} = #{ℓ < n | X_ℓ = i ∧ X_{ℓ+1} = j}` recording the integer
number of transitions from `i` to `j` along `X : Fin (n + 1) → V`. -/
def jumpCount {n : ℕ} (X : Fin (n + 1) → V) : Matrix V V ℕ :=
  Matrix.of fun i j ↦
    (Finset.univ.filter fun ℓ : Fin n ↦ X ℓ.castSucc = i ∧ X ℓ.succ = j).card

theorem jumpCount_def {n : ℕ} (X : Fin (n + 1) → V) :
    jumpCount X = Matrix.of fun i j ↦
      (Finset.univ.filter fun ℓ : Fin n ↦ X ℓ.castSucc = i ∧ X ℓ.succ = j).card :=
  rfl

@[simp]
theorem jumpCount_apply {n : ℕ} (X : Fin (n + 1) → V) (i j : V) :
    jumpCount X i j =
      (Finset.univ.filter fun ℓ : Fin n ↦ X ℓ.castSucc = i ∧ X ℓ.succ = j).card :=
  rfl

/-- Pair empirical occupation measure
`L_n^{(2)}(X)_{ij} = n⁻¹ ∑_{ℓ=0}^{n-1} δ_{X_ℓ,i} δ_{X_{ℓ+1},j}` for `n ≥ 1`. -/
noncomputable def pairEmpirical {n : ℕ} (X : Fin (n + 1) → V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (jumpCount X i j : ℝ) / (n : ℝ)

theorem pairEmpirical_def {n : ℕ} (X : Fin (n + 1) → V) :
    pairEmpirical X = Matrix.of fun i j ↦ (jumpCount X i j : ℝ) / (n : ℝ) :=
  rfl

@[simp]
theorem pairEmpirical_apply {n : ℕ} (X : Fin (n + 1) → V) (i j : V) :
    pairEmpirical X i j = (jumpCount X i j : ℝ) / (n : ℝ) :=
  rfl

/-- Scaling identity `L_n^{(2)}(X) = T_n(X) / n`. -/
theorem jumpCount_eq_nsmul_pairEmpirical {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → V) (i j : V) :
    (jumpCount X i j : ℝ) = (n : ℝ) * pairEmpirical X i j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [pairEmpirical_apply, mul_div_cancel₀ _ hn0]

variable [Fintype V]

/-- Row sum of `jumpCount X` at vertex `i` counts steps `ℓ < n` with `X_ℓ = i`. -/
theorem sum_row_jumpCount {n : ℕ} (X : Fin (n + 1) → V) (i : V) :
    ∑ j : V, jumpCount X i j = (Finset.univ.filter fun ℓ : Fin n ↦ X ℓ.castSucc = i).card := by
  simp only [jumpCount_apply]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ℓ
    simp
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2.symm.trans h2.2

/-- Column sum of `jumpCount X` at vertex `i` counts steps `ℓ < n` with `X_{ℓ+1} = i`. -/
theorem sum_col_jumpCount {n : ℕ} (X : Fin (n + 1) → V) (i : V) :
    ∑ j : V, jumpCount X j i = (Finset.univ.filter fun ℓ : Fin n ↦ X ℓ.succ = i).card := by
  simp only [jumpCount_apply]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ℓ
    simp
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1.symm.trans h2.1

/-- Total number of transitions in `jumpCount X` equals `n`. -/
theorem sum_jumpCount {n : ℕ} (X : Fin (n + 1) → V) :
    ∑ i : V, ∑ j : V, jumpCount X i j = n := by
  simp_rw [sum_row_jumpCount]
  rw [← Finset.card_biUnion]
  · have huniv :
        Finset.univ.biUnion (fun i : V ↦ Finset.univ.filter (fun ℓ : Fin n ↦ X ℓ.castSucc = i)) =
          Finset.univ := by
      ext ℓ
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.symm.trans h2

/-- Normalization of `pairEmpirical X` for `n ≥ 1`: `∑_{i,j} L_n^{(2)}(X)_{ij} = 1`. -/
theorem sum_pairEmpirical {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → V) :
    ∑ i : V, ∑ j : V, pairEmpirical X i j = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [pairEmpirical_apply, ← Finset.sum_div]
  have hsum : ((∑ i : V, ∑ j : V, jumpCount X i j : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_jumpCount X
  push_cast at hsum
  rw [hsum, div_self hn0]

/-- Contraction identity `C_n = ∑_{i,j} f(i,j) L_n^{(2)}(X)_{ij}` for `n ≥ 1`. -/
theorem observable_eq_sum_pairEmpirical (f : V → V → ℝ) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → V) :
    observable f X = ∑ i : V, ∑ j : V, f i j * pairEmpirical X i j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [observable_def]
  have hfiber : ∑ ℓ : Fin n, f (X ℓ.castSucc) (X ℓ.succ) =
      ∑ i : V, ∑ j : V, (jumpCount X i j : ℝ) * f i j := by
    have hsplit : ∑ ℓ : Fin n, f (X ℓ.castSucc) (X ℓ.succ) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (X ℓ.castSucc, X ℓ.succ) = p),
            f (X ℓ.castSucc) (X ℓ.succ) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext ℓ
        simp
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ hne ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.symm.trans h2
    rw [hsplit, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (X ℓ.castSucc, X ℓ.succ) = (i, j)),
        f (X ℓ.castSucc) (X ℓ.succ) =
        ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ X ℓ.castSucc = i ∧ X ℓ.succ = j), f i j := by
      refine Finset.sum_congr ?_ fun ℓ hℓ ↦ ?_
      · ext ℓ
        simp [Prod.mk.injEq]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        rw [hℓ.1, hℓ.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, jumpCount_apply]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairEmpirical_apply]
  ring

/-- Discrete Kirchhoff flow conservation at every vertex `i` along `X : Fin (n + 1) → V`:
`∑_j T_n(X)_{ij} + δ_{i, X_n} = ∑_j T_n(X)_{ji} + δ_{i, X_0}`. -/
theorem jumpCount_flow_conservation {n : ℕ} (X : Fin (n + 1) → V) (i : V) :
    (∑ j : V, jumpCount X i j) + (if X (Fin.last n) = i then 1 else 0) =
      (∑ j : V, jumpCount X j i) + (if X 0 = i then 1 else 0) := by
  rw [sum_row_jumpCount, sum_col_jumpCount]
  induction n with
  | zero =>
    simp
  | succ m ih =>
    let X' : Fin (m + 1) → V := fun k ↦ X k.castSucc
    have hrow : (Finset.univ.filter fun ℓ : Fin (m + 1) ↦ X ℓ.castSucc = i).card =
        (Finset.univ.filter fun ℓ : Fin m ↦ X' ℓ.castSucc = i).card +
          (if X (Fin.last m).castSucc = i then 1 else 0) := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, X']
    have hcol : (Finset.univ.filter fun ℓ : Fin (m + 1) ↦ X ℓ.succ = i).card =
        (Finset.univ.filter fun ℓ : Fin m ↦ X' ℓ.succ = i).card +
          (if X (Fin.last (m + 1)) = i then 1 else 0) := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, X', Fin.castSucc_succ,
        Fin.succ_last]
    have hih := ih X'
    have h0 : X' 0 = X 0 := rfl
    have hlast : X' (Fin.last m) = X (Fin.last m).castSucc := rfl
    rw [hrow, hcol, ← hlast, ← h0]
    omega

/-- Cycle-vs-path Kirchhoff dichotomy for any trajectory `X : Fin (n + 1) → V`:
either `X_n = X_0` and `jumpCount X` satisfies global balance `∑_j T_{ij} = ∑_j T_{ji}` everywhere
(with positive out-degree at `X_0` when `n > 0`), or `F = X_n ≠ X_0` with
`∑_j T_{X_0, j} = 1 + ∑_j T_{j, X_0}`, `1 + ∑_j T_{F, j} = ∑_j T_{j, F}`, and balance elsewhere. -/
theorem jumpCount_cycle_or_path {n : ℕ} (X : Fin (n + 1) → V) :
    (X (Fin.last n) = X 0 ∧ (∀ i : V, ∑ j : V, jumpCount X i j = ∑ j : V, jumpCount X j i) ∧
        (0 < n → 0 < ∑ j : V, jumpCount X (X 0) j)) ∨
      (X (Fin.last n) ≠ X 0 ∧
        (∑ j : V, jumpCount X (X 0) j = 1 + ∑ j : V, jumpCount X j (X 0)) ∧
        (1 + ∑ j : V, jumpCount X (X (Fin.last n)) j = ∑ j : V, jumpCount X j (X (Fin.last n))) ∧
        (∀ i : V, i ≠ X 0 → i ≠ X (Fin.last n) →
          ∑ j : V, jumpCount X i j = ∑ j : V, jumpCount X j i)) := by
  by_cases hcycle : X (Fin.last n) = X 0
  · left
    refine ⟨hcycle, fun i ↦ ?_, fun hn ↦ ?_⟩
    · have hfc := jumpCount_flow_conservation X i
      rw [hcycle] at hfc
      omega
    · rw [sum_row_jumpCount]
      refine Finset.card_pos.mpr ⟨⟨0, hn⟩, ?_⟩
      simp
  · right
    refine ⟨hcycle, ?_, ?_, fun i hi0 hif ↦ ?_⟩
    · have hfc := jumpCount_flow_conservation X (X 0)
      simp only [hcycle, ite_true, ite_false] at hfc
      omega
    · have hfc := jumpCount_flow_conservation X (X (Fin.last n))
      simp only [Ne.symm hcycle, ite_true, ite_false] at hfc
      omega
    · have hfc := jumpCount_flow_conservation X i
      simp only [Ne.symm hi0, Ne.symm hif, ite_false] at hfc
      omega

end Trajectories

section MGFAndTilting

variable {V : Type*}

/-- Exponentially tilted matrix `(P_s)_{ij} = P_{ij} exp(s_{ij})`. -/
noncomputable def tiltedMatrix (P s : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ P i j * Real.exp (s i j)

theorem tiltedMatrix_def (P s : Matrix V V ℝ) :
    tiltedMatrix P s = Matrix.of fun i j ↦ P i j * Real.exp (s i j) :=
  rfl

@[simp]
theorem tiltedMatrix_apply (P s : Matrix V V ℝ) (i j : V) :
    tiltedMatrix P s i j = P i j * Real.exp (s i j) :=
  rfl

variable [Fintype V]

/-- Finite-time moment generating function `Z_{N,n}(s)` of the pair empirical occupation measure
under initial distribution `p₀` and transition matrix `P`. -/
noncomputable def trajMGF (p₀ : V → ℝ) (P s : Matrix V V ℝ) (n : ℕ) : ℝ :=
  ∑ X : Fin (n + 1) → V,
    p₀ (X 0) * ∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ) * Real.exp (s (X ℓ.castSucc) (X ℓ.succ))

theorem trajMGF_def (p₀ : V → ℝ) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF p₀ P s n =
      ∑ X : Fin (n + 1) → V,
        p₀ (X 0) *
          ∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ) * Real.exp (s (X ℓ.castSucc) (X ℓ.succ)) :=
  rfl

/-- Equivalently, `trajMGF p₀ P s n = ∑ X, pathProb p₀ (tiltedMatrix P s) X`. -/
theorem trajMGF_eq_sum_pathProb_tilted (p₀ : V → ℝ) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF p₀ P s n = ∑ X : Fin (n + 1) → V, pathProb p₀ (tiltedMatrix P s) X :=
  rfl

/-- Pair empirical rate functional `H[ν] = ∑_{i,j} ν_{ij} log (ν_{ij} / ((∑_k ν_{ik}) P_{ij}))`. -/
noncomputable def rateFunctional (P ν : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * P i j))

theorem rateFunctional_def (P ν : Matrix V V ℝ) :
    rateFunctional P ν =
      ∑ i : V, ∑ j : V, ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * P i j)) :=
  rfl

/-- Independent-process pair empirical rate functional
`H_{i.i.d.}[ν] = ∑_{i,j} ν_{ij} log (ν_{ij} / ((∑_k ν_{ik}) ζ_j))`. -/
noncomputable def iidRateFunctional (ζ : V → ℝ) (ν : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * ζ j))

theorem iidRateFunctional_def (ζ : V → ℝ) (ν : Matrix V V ℝ) :
    iidRateFunctional ζ ν =
      ∑ i : V, ∑ j : V, ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * ζ j)) :=
  rfl

/-- Log-likelihood ratio identity along any trajectory `X` with positive transition weights:
`∑_{ℓ < n} (log P_{X_ℓ, X_{ℓ+1}} - log ζ_{X_{ℓ+1}}) =
  n ∑_{i,j} L_n^{(2)}(X)_{ij} (log P_{ij} - log ζ_j)`. -/
theorem path_log_likelihood_eq_pairEmpirical [DecidableEq V] (P : Matrix V V ℝ) (ζ : V → ℝ)
    {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → V) :
    ∑ ℓ : Fin n, (Real.log (P (X ℓ.castSucc) (X ℓ.succ)) - Real.log (ζ (X ℓ.succ))) =
      (n : ℝ) * ∑ i : V, ∑ j : V,
        pairEmpirical X i j * (Real.log (P i j) - Real.log (ζ j)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hobs := observable_eq_sum_pairEmpirical (fun i j ↦ Real.log (P i j) - Real.log (ζ j)) hn X
  rw [observable_def] at hobs
  calc ∑ ℓ : Fin n, (Real.log (P (X ℓ.castSucc) (X ℓ.succ)) - Real.log (ζ (X ℓ.succ)))
      = (n : ℝ) * ((n : ℝ)⁻¹ *
          ∑ ℓ : Fin n, (Real.log (P (X ℓ.castSucc) (X ℓ.succ)) - Real.log (ζ (X ℓ.succ)))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    _ = (n : ℝ) * ∑ i : V, ∑ j : V,
          pairEmpirical X i j * (Real.log (P i j) - Real.log (ζ j)) := by
        rw [hobs]
        refine congrArg ((n : ℝ) * ·)
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        ring

/-- Finite-time Radon–Nikodym exponential tilting identity relating Markov path probabilities
to i.i.d. path probabilities on the cylinder `{X | pairEmpirical X = ν}`. -/
theorem radon_nikodym_pairEmpirical [DecidableEq V] (p₀ ζ : V → ℝ) (P : Matrix V V ℝ)
    (hPpos : ∀ i j : V, 0 < P i j) (hζpos : ∀ i : V, 0 < ζ i)
    {n : ℕ} (hn : 0 < n) (ν : Matrix V V ℝ) :
    ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν), pathProb p₀ P X =
      ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν),
        (p₀ (X 0) / ζ (X 0)) *
          Real.exp ((n : ℝ) * ∑ i : V, ∑ j : V,
            pairEmpirical X i j * (Real.log (P i j) - Real.log (ζ j))) *
          pathProb ζ (Matrix.of fun _ j ↦ ζ j) X := by
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← path_log_likelihood_eq_pairEmpirical P ζ hn X, Real.exp_sum]
  have hprod : ∏ ℓ : Fin n, Real.exp (Real.log (P (X ℓ.castSucc) (X ℓ.succ)) -
      Real.log (ζ (X ℓ.succ))) =
      ∏ ℓ : Fin n, (P (X ℓ.castSucc) (X ℓ.succ) / ζ (X ℓ.succ)) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [Real.exp_sub, Real.exp_log (hPpos _ _), Real.exp_log (hζpos _)]
  rw [hprod, pathProb_def, pathProb_def]
  simp only [Matrix.of_apply]
  rw [Finset.prod_div_distrib]
  have hprod_ne : ∏ ℓ : Fin n, ζ (X ℓ.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ (hζpos _).ne'
  have hζX0 : ζ (X 0) ≠ 0 := (hζpos _).ne'
  field_simp [hζX0, hprod_ne]

/-- Decomposition `H[ν] = ∑_{i,j} ν_{ij} log (ζ_j / P_{ij}) + H_{i.i.d.}[ν]` under positive
densities `ν_{ij} > 0`, `P_{ij} > 0`, `ζ_j > 0`. -/
theorem rateFunctional_eq_tilted_add_iid (P : Matrix V V ℝ) (ζ : V → ℝ) (ν : Matrix V V ℝ)
    (hν : ∀ i j : V, 0 < ν i j) (hP : ∀ i j : V, 0 < P i j) (hζ : ∀ j : V, 0 < ζ j) :
    rateFunctional P ν =
      (∑ i : V, ∑ j : V, ν i j * Real.log (ζ j / P i j)) + iidRateFunctional ζ ν := by
  rw [rateFunctional_def, iidRateFunctional_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμ : 0 < ∑ k : V, ν i k :=
    Finset.sum_pos (fun k _ ↦ hν i k) ⟨j, Finset.mem_univ j⟩
  have h1 : 0 < ζ j / P i j := div_pos (hζ j) (hP i j)
  have h2 : 0 < ν i j / ((∑ k : V, ν i k) * ζ j) :=
    div_pos (hν i j) (mul_pos hμ (hζ j))
  rw [← mul_add, ← Real.log_mul h1.ne' h2.ne']
  congr 2
  have hζne : ζ j ≠ 0 := (hζ j).ne'
  have hPne : P i j ≠ 0 := (hP i j).ne'
  have hμne : (∑ k : V, ν i k) ≠ 0 := hμ.ne'
  field_simp [hζne, hPne, hμne]

/-- Geometric graph entropy term `λ₁[ν] = ∑_{i,j} ν_{ij} (log(∑_k ν_{ik}) - log(ν_{ij}))`. -/
noncomputable def actionGraphEntropy (ν : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j))

/-- Dynamical transition entropy term `λ₂[ν] = ∑_{i,j} log(P_{ij}) ν_{ij}`. -/
noncomputable def actionDynamicsEntropy (P ν : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, Real.log (P i j) * ν i j

/-- Tilting potential term `λ₃[ν] = ∑_{i,j} s_{ij} ν_{ij}`. -/
noncomputable def actionTilting (s ν : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, s i j * ν i j

/-- Constraint Lagrange-multiplier term
`λ₄[ν] = ε (∑_{i,j} ν_{ij} - 1) + ∑_i η_i (∑_j ν_{ij} - ∑_j ν_{ji})`. -/
noncomputable def actionConstraints (ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) : ℝ :=
  ε * ((∑ i : V, ∑ j : V, ν i j) - 1) + ∑ i : V, η i * ((∑ j : V, ν i j) - (∑ j : V, ν j i))

/-- Total variational action functional `λ_N[ν] = λ₁[ν] + λ₂[ν] + λ₃[ν] + λ₄[ν]`. -/
noncomputable def actionFunctional (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) : ℝ :=
  actionGraphEntropy ν + actionDynamicsEntropy P ν + actionTilting s ν +
    actionConstraints ν ε η

theorem actionFunctional_def (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) :
    actionFunctional P s ν ε η =
      actionGraphEntropy ν + actionDynamicsEntropy P ν + actionTilting s ν +
        actionConstraints ν ε η :=
  rfl

/-- Driven process transition matrix `\tilde{P}_{ij} = ν_{ij} / ∑_k ν_{ik}`. -/
noncomputable def drivenMatrix (ν : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ν i j / ∑ k : V, ν i k

theorem drivenMatrix_def (ν : Matrix V V ℝ) :
    drivenMatrix ν = Matrix.of fun i j ↦ ν i j / ∑ k : V, ν i k :=
  rfl

@[simp]
theorem drivenMatrix_apply (ν : Matrix V V ℝ) (i j : V) :
    drivenMatrix ν i j = ν i j / ∑ k : V, ν i k :=
  rfl

end MGFAndTilting

end

end Papers.arxiv_2201_00582
