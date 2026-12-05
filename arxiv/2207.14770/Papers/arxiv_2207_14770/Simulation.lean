module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_14770.SparseControl

/-!
# Three-Agent Networked Control Simulation Verification

Formalizes the numerical simulation benchmark in Section 6 (, equations
`\eqref{eq:measurements}`) of Eising and Cortés (`arXiv:2207.14770v1`, 2022-07-29):

1. **Three-agent system parameters and noise model**: `simAgentStateDim` (`n_i = 2`),
   `simAgentInputDim` (`m_i = 1`), `simStateMatrix` (`A_s`), `simInputMatrix` (`B`), and
   `simNoiseMatrix` (`W_- W_-ᵀ ≤ (1/20) I_6`).
2. **Displayed measurements (`\eqref{eq:measurements}`)**: `simXPlus`, `simXMinus`, `simUMinus`, and
   `simWMinus`, together with verification that `simWMinus` satisfies the energy-bound noise model
   (`simWMinus_satisfiesNoiseModel`), that `simStateMatrix` belongs to `consistentMatrices` for
   the displayed measurements (`simStateMatrix_mem_consistentMatrices`), and that `simStateMatrix`
   is open-loop unstable (`simStateMatrix_not_isSchurStable`).
3. **Centralized vs. sparse feedback gains**: `simGainDense` (`K_1`) and `simGainSparse`
   (`K_{21}`), verifying their exact block cardinalities (`blockCard_simGainDense = 9` and
   `blockCard_simGainSparse = 4`), closed-loop Schur stability of `A_s + B K_1` and `A_s + B K_{21}`
   (`simGainDense_isSchurStable`, `simGainSparse_isSchurStable`), and the `255` nonempty sparsity
   patterns with at most `4` blocks (`sim_nonzero_sparsity_patterns_count`).

## Main declarations

- `Papers.arxiv_2207_14770.simAgentStateDim`, `Papers.arxiv_2207_14770.simAgentInputDim`,
  `Papers.arxiv_2207_14770.simStateMatrix`, `Papers.arxiv_2207_14770.simInputMatrix`,
  `Papers.arxiv_2207_14770.simNoiseMatrix`
- `Papers.arxiv_2207_14770.simXPlus`, `Papers.arxiv_2207_14770.simXMinus`,
  `Papers.arxiv_2207_14770.simUMinus`, `Papers.arxiv_2207_14770.simWMinus`,
  `Papers.arxiv_2207_14770.simGainDense`, `Papers.arxiv_2207_14770.simGainSparse`
- `Papers.arxiv_2207_14770.simInputMatrix_eq_networkInputMatrix`,
  `Papers.arxiv_2207_14770.simWMinus_satisfiesNoiseModel`,
  `Papers.arxiv_2207_14770.simStateMatrix_mem_consistentMatrices`,
  `Papers.arxiv_2207_14770.simStateMatrix_not_isSchurStable`,
  `Papers.arxiv_2207_14770.blockCard_simGainDense`,
  `Papers.arxiv_2207_14770.blockCard_simGainSparse`,
  `Papers.arxiv_2207_14770.simGainDense_isSchurStable`,
  `Papers.arxiv_2207_14770.simGainSparse_isSchurStable`,
  `Papers.arxiv_2207_14770.sim_nonzero_sparsity_patterns_count`

## Source correspondence

Formalizes Section 6 (, `\eqref{eq:measurements}`) of `arXiv:2207.14770v1`
(`2022-07-29`).

## Formalization notes

In `\eqref{eq:measurements}`, entries are displayed to 5 significant digits, and the residual
`X_+ - A_s X_- - B U_-` still satisfies `W Wᵀ ≤ (1/20) I_6`, so `A_s ∈ Σ` holds verbatim.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14770

/-! ### System parameters, measurements, and candidate gains -/

section SimulationData

/-- Per-agent state dimensions `n_i = 2` for `i = 1, 2, 3` in Section 6. -/
abbrev simAgentStateDim : Fin 3 → ℕ := fun _ ↦ 2

/-- Per-agent input dimensions `m_i = 1` for `i = 1, 2, 3` in Section 6. -/
abbrev simAgentInputDim : Fin 3 → ℕ := fun _ ↦ 1

/-- Flat index type `(i : Fin 3) × Fin 2` for the `6`-dimensional global state. -/
abbrev SimStateIdx := (i : Fin 3) × Fin (simAgentStateDim i)

/-- Flat index type `(i : Fin 3) × Fin 1` for the `3`-dimensional global input. -/
abbrev SimInputIdx := (i : Fin 3) × Fin (simAgentInputDim i)

/-- Rational entries of the `6 × 6` open-loop state matrix `A_s` in Section 6. -/
def simStateRawQ : ℕ → ℕ → ℚ
  | 0, 0 => 3 / 5 | 0, 2 => 3 / 5
  | 1, 0 => 3 / 5 | 1, 1 => 3 / 5 | 1, 2 => 3 / 5 | 1, 3 => 3 / 5
  | 2, 4 => 3 / 5
  | 3, 4 => 3 / 5 | 3, 5 => 3 / 5
  | 4, 0 => 3 / 5 | 4, 4 => 3 / 5
  | 5, 0 => 3 / 5 | 5, 1 => 3 / 5 | 5, 4 => 3 / 5 | 5, 5 => 3 / 5
  | _, _ => 0

/-- Raw `6 × 6` entries of the true open-loop state matrix `A_s` in Section 6. -/
def simStateRaw (i j : Fin 6) : ℝ := (simStateRawQ i.val j.val : ℝ)

/-- True open-loop state matrix `A_s` in Section 6. -/
def simStateMatrix : Matrix SimStateIdx SimStateIdx ℝ :=
  Matrix.of fun r c ↦ simStateRaw (finSigmaFinEquiv r) (finSigmaFinEquiv c)

/-- Block-diagonal input matrix `B = blockdiag([1; 0], [1; 0], [1; 0])` in Section 6. -/
def simInputMatrix : Matrix SimStateIdx SimInputIdx ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 ∧ r.2 = 0 then 1 else 0

/-- Energy-bound noise matrix `Φ = noiseMatrix ((1/20) • 1) 0 (-1)` (`W_- W_-ᵀ ≤ (1/20) I_6`). -/
noncomputable def simNoiseMatrix : Matrix (SimStateIdx ⊕ Fin 10) (SimStateIdx ⊕ Fin 10) ℝ :=
  noiseMatrix ((1 / 20 : ℝ) • (1 : Matrix SimStateIdx SimStateIdx ℝ)) 0 (-1)

/-- Rational entries of the displayed `6 × 11` state trajectory matrix `X` in
`\eqref{eq:measurements}`. -/
def simXRawQ (i t : ℕ) : ℚ :=
  match i with
  | 0 => match t with
    | 0 => 75274 / 100000 | 1 => 12276 / 10000  | 2 => 15028 / 10000  | 3 => 14546 / 10000
    | 4 => 22505 / 10000  | 5 => 32402 / 10000  | 6 => 40554 / 10000  | 7 => 48123 / 10000
    | 8 => 50687 / 10000  | 9 => 58844 / 10000  | 10 => 73989 / 10000 | _ => 0
  | 1 => match t with
    | 0 => 48475 / 100000 | 1 => 16001 / 10000  | 2 => 20504 / 10000  | 3 => 3067 / 1000
    | 4 => 54602 / 10000  | 5 => 82031 / 10000  | 6 => 11736 / 1000   | 7 => 166432 / 10000
    | 8 => 222254 / 10000 | 9 => 283431 / 10000 | 10 => 365077 / 10000 | _ => 0
  | 2 => match t with
    | 0 => 62701 / 100000 | 1 => 28679 / 100000 | 2 => 56613 / 100000 | 3 => 19483 / 10000
    | 4 => 19467 / 10000  | 5 => 23218 / 10000  | 6 => 33144 / 10000  | 7 => 34338 / 10000
    | 8 => 37058 / 10000  | 9 => 50454 / 10000  | 10 => 50957 / 10000 | _ => 0
  | 3 => match t with
    | 0 => 80199 / 100000 | 1 => 30132 / 100000 | 2 => 99168 / 100000 | 3 => 26294 / 10000
    | 4 => 40138 / 10000  | 5 => 57936 / 10000  | 6 => 86326 / 10000  | 7 => 121519 / 10000
    | 8 => 162375 / 10000 | 9 => 215731 / 10000 | 10 => 27317 / 1000  | _ => 0
  | 4 => match t with
    | 0 => 11059 / 100000 | 1 => 60892 / 100000 | 2 => 16934 / 10000  | 3 => 19273 / 10000
    | 4 => 29284 / 10000  | 5 => 39676 / 10000  | 6 => 47534 / 10000  | 7 => 54348 / 10000
    | 8 => 68431 / 10000  | 9 => 75784 / 10000  | 10 => 86763 / 10000 | _ => 0
  | 5 => match t with
    | 0 => 39059 / 100000 | 1 => 10436 / 10000  | 2 => 26886 / 10000  | 3 => 47617 / 10000
    | 4 => 67268 / 10000  | 5 => 104199 / 10000 | 6 => 154993 / 10000 | 7 => 216268 / 10000
    | 8 => 291105 / 10000 | 9 => 379496 / 10000 | 10 => 478538 / 10000 | _ => 0
  | _ => 0

/-- Displayed `6 × 11` state trajectory matrix `X` in `\eqref{eq:measurements}`. -/
def simXRaw (i : Fin 6) (t : Fin 11) : ℝ := (simXRawQ i.val t.val : ℝ)

/-- Shifted state matrix `X_+ = [x(1) ... x(10)]` from `\eqref{eq:measurements}`. -/
def simXPlus : Matrix SimStateIdx (Fin 10) ℝ :=
  Matrix.of fun r t ↦ simXRaw (finSigmaFinEquiv r) t.succ

/-- Shifted state matrix `X_- = [x(0) ... x(9)]` from `\eqref{eq:measurements}`. -/
def simXMinus : Matrix SimStateIdx (Fin 10) ℝ :=
  Matrix.of fun r t ↦ simXRaw (finSigmaFinEquiv r) t.castSucc

/-- Rational entries of the displayed `3 × 10` input matrix `U_-` in `\eqref{eq:measurements}`. -/
def simURawQ (k t : ℕ) : ℚ :=
  match k with
  | 0 => match t with
    | 0 => 39914 / 100000 | 1 => 59328 / 100000 | 2 => 21324 / 100000 | 3 => 20845 / 100000
    | 4 => 72101 / 100000 | 5 => 71757 / 100000 | 6 => 39015 / 100000 | 7 => 12077 / 100000
    | 8 => 61899 / 100000 | 9 => 8402 / 10000   | _ => 0
  | 1 => match t with
    | 0 => 22042 / 100000 | 1 => 20061 / 100000 | 2 => 93207 / 100000 | 3 => 79012 / 100000
    | 4 => 56395 / 100000 | 5 => 93289 / 100000 | 6 => 58158 / 100000 | 7 => 4449 / 10000
    | 8 => 9393 / 10000   | 9 => 54806 / 100000 | _ => 0
  | 2 => match t with
    | 0 => 90819 / 1000000 | 1 => 59133 / 100000 | 2 => 87293 / 10000000 | 3 => 89861 / 100000
    | 4 => 85981 / 100000  | 5 => 42837 / 100000 | 6 => 14863 / 100000   | 7 => 69451 / 100000
    | 8 => 43057 / 100000  | 9 => 59851 / 100000 | _ => 0
  | _ => 0

/-- Displayed `3 × 10` input matrix `U_-` in `\eqref{eq:measurements}`. -/
def simURaw (k : Fin 3) (t : Fin 10) : ℝ := (simURawQ k.val t.val : ℝ)

/-- Input trajectory matrix `U_-` from `\eqref{eq:measurements}`. -/
def simUMinus : Matrix SimInputIdx (Fin 10) ℝ :=
  Matrix.of fun r t ↦ simURaw (finSigmaFinEquiv r) t

/-- Rational entries of the displayed `6 × 10` noise matrix `W_-` in `\eqref{eq:measurements}`. -/
def simWRawQ (i t : ℕ) : ℚ :=
  match i with
  | 0 => match t with
    | 0 => 56402 / 1000000000  | 1 => 85894 / 1000000000 | 2 => 78075 / 10000000000
    | 3 => 30536 / 1000000000  | 4 => 81527 / 1000000000 | 5 => 68118 / 1000000000
    | 6 => 19788 / 1000000000  | 7 => 30939 / 1000000000 | 8 => 66536 / 1000000000
    | 9 => 8844 / 100000000    | _ => 0
  | 1 => match t with
    | 0 => 21199 / 1000000000  | 1 => 93952 / 1000000000 | 2 => 38109 / 1000000000
    | 3 => 63732 / 1000000000  | 4 => 34066 / 1000000000 | 5 => 82892 / 1000000000
    | 6 => 67992 / 10000000000 | 7 => 74664 / 1000000000 | 8 => 63701 / 1000000000
    | 9 => 16617 / 1000000000  | _ => 0
  | 2 => match t with
    | 0 => 20618 / 10000000000 | 1 => 17608 / 1000000000  | 2 => 26612 / 1000000000
    | 3 => 25169 / 1000000000  | 4 => 81665 / 1000000000  | 5 => 99683 / 1000000000
    | 6 => 21282 / 1000000000  | 7 => 48493 / 100000000000 | 8 => 20266 / 1000000000
    | 9 => 57528 / 1000000000  | _ => 0
  | 3 => match t with
    | 0 => 61413 / 1000000000  | 1 => 1923 / 100000000   | 2 => 19338 / 1000000000
    | 3 => 42205 / 1000000000  | 4 => 42013 / 1000000000  | 5 => 11501 / 1000000000
    | 6 => 24711 / 1000000000  | 7 => 46404 / 1000000000  | 8 => 91496 / 1000000000
    | 9 => 25192 / 1000000000  | _ => 0
  | 4 => match t with
    | 0 => 10097 / 1000000000  | 1 => 13537 / 1000000000  | 2 => 88955 / 1000000000
    | 3 => 63512 / 1000000000  | 4 => 39169 / 1000000000  | 5 => 35093 / 1000000000
    | 6 => 91207 / 1000000000  | 7 => 34179 / 1000000000  | 8 => 69204 / 1000000000
    | 9 => 14824 / 1000000000  | _ => 0
  | 5 => match t with
    | 0 => 35514 / 1000000000  | 1 => 51728 / 1000000000  | 2 => 61431 / 1000000000
    | 3 => 50191 / 1000000000  | 4 => 33043 / 1000000000  | 5 => 84755 / 1000000000
    | 6 => 31911 / 1000000000  | 7 => 24342 / 1000000000  | 8 => 93888 / 1000000000
    | 9 => 53028 / 1000000000  | _ => 0
  | _ => 0

/-- Displayed `6 × 10` noise matrix `W_-` in `\eqref{eq:measurements}`. -/
def simWRaw (i : Fin 6) (t : Fin 10) : ℝ := (simWRawQ i.val t.val : ℝ)

/-- Noise trajectory matrix `W_-` from `\eqref{eq:measurements}`. -/
def simWMinus : Matrix SimStateIdx (Fin 10) ℝ :=
  Matrix.of fun r t ↦ simWRaw (finSigmaFinEquiv r) t

/-- Rational entries of the dense centralized feedback gain `K_1` reported in Section 6. -/
def simGainDenseRawQ : ℕ → ℕ → ℚ
  | 0, 0 => -71335 / 1000000 | 0, 1 => 53919 / 100000  | 0, 2 => -36814 / 100000
  | 0, 3 => 23887 / 100000   | 0, 4 => -72051 / 100000 | 0, 5 => -74332 / 100000
  | 1, 0 => 88392 / 1000000  | 1, 1 => 91179 / 1000000 | 1, 2 => -38196 / 100000
  | 1, 3 => -37764 / 100000  | 1, 4 => -64738 / 100000 | 1, 5 => -60889 / 1000000
  | 2, 0 => -76069 / 1000000 | 2, 1 => 54351 / 100000  | 2, 2 => 11392 / 100000
  | 2, 3 => 10647 / 100000   | 2, 4 => -12478 / 10000  | 2, 5 => -66924 / 100000
  | _, _ => 0

/-- Dense centralized feedback gain `K_1` reported in Section 6 (`9` nonzero blocks). -/
def simGainDenseRaw (k : Fin 3) (j : Fin 6) : ℝ := (simGainDenseRawQ k.val j.val : ℝ)

/-- Centralized feedback gain `K_1` as a partitioned `3 × 3`-block matrix. -/
def simGainDense : Matrix SimInputIdx SimStateIdx ℝ :=
  Matrix.of fun r c ↦ simGainDenseRaw (finSigmaFinEquiv r) (finSigmaFinEquiv c)

/-- Rational entries of the sparse distributed feedback gain `K_{21}` in Section 6. -/
def simGainSparseRawQ : ℕ → ℕ → ℚ
  | 1, 2 => -19134 / 100000
  | 1, 3 => -48629 / 1000000
  | 2, 0 => -94584 / 100000  | 2, 1 => -52014 / 1000000 | 2, 2 => -11946 / 100000
  | 2, 3 => 73348 / 1000000  | 2, 4 => -98268 / 100000  | 2, 5 => -14899 / 100000
  | _, _ => 0

/-- Sparse distributed feedback gain `K_{21}` after 21 iterations of Algorithm 1 (`4` nonzero
blocks). -/
def simGainSparseRaw (k : Fin 3) (j : Fin 6) : ℝ := (simGainSparseRawQ k.val j.val : ℝ)

/-- Sparse feedback gain `K_{21}` as a partitioned `3 × 3`-block matrix. -/
def simGainSparse : Matrix SimInputIdx SimStateIdx ℝ :=
  Matrix.of fun r c ↦ simGainSparseRaw (finSigmaFinEquiv r) (finSigmaFinEquiv c)

end SimulationData

/-! ### Verification of noise bounds, sparsity, and closed-loop stability -/

section SimulationTheorems

private lemma posSemidef_of_diag_dom_six
    {S : Matrix SimStateIdx SimStateIdx ℝ} (hS : S.IsSymm)
    (hdom : ∀ r : SimStateIdx,
      ∑ c ∈ Finset.univ.erase r, |S r c| ≤ S r r) :
    S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ ?_
  rw [star_trivial]
  have hdiag : x ⬝ᵥ S *ᵥ x =
      (∑ r : SimStateIdx, (S r r - ∑ c ∈ Finset.univ.erase r, |S r c|) * x r ^ 2) +
      (∑ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r,
        (|S r c| * x r ^ 2 + S r c * x r * x c)) := by
    simp only [dotProduct, mulVec]
    have hsplit : ∀ r : SimStateIdx,
        x r * (∑ c : SimStateIdx, S r c * x c) =
          S r r * x r ^ 2 + ∑ c ∈ Finset.univ.erase r, S r c * x r * x c := fun r ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun c _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    abel
  rw [hdiag]
  refine add_nonneg (Finset.sum_nonneg fun r _ ↦ ?_) ?_
  · exact mul_nonneg (sub_nonneg.mpr (hdom r)) (sq_nonneg _)
  · have hpair :
        (∑ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r, (|S r c| * x r ^ 2 + S r c * x r * x c)) =
          ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
            (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact (ite_eq_left (Finset.ne_of_mem_erase hc).symm).symm
    rw [hpair]
    have hswap :
        (∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.2 ^ 2 + S p.1 p.2 * x p.1 * x p.2) := by
      refine Finset.sum_equiv (Equiv.prodComm SimStateIdx SimStateIdx) ?_ ?_
      · intro p
        simp [ne_comm]
      · intro p _
        have hsym := hS.apply p.2 p.1
        dsimp [Equiv.prodComm]
        rw [hsym]
        ring
    have h2 :
        2 * (∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hnonneg2 :
        0 ≤ ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2) := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      rcases le_total 0 (S p.1 p.2) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        rw [show S p.1 p.2 * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2 =
            S p.1 p.2 * (x p.1 + x p.2) ^ 2 by ring]
        exact mul_nonneg hpos (sq_nonneg _)
      · rw [abs_of_nonpos hneg]
        rw [show -S p.1 p.2 * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2 =
            (-S p.1 p.2) * (x p.1 - x p.2) ^ 2 by ring]
        exact mul_nonneg (neg_nonneg.mpr hneg) (sq_nonneg _)
    linarith

private lemma posSemidef_of_diag_dom_six_rat
    {S : Matrix SimStateIdx SimStateIdx ℝ} (SQ : Fin 6 → Fin 6 → ℚ)
    (hcast : ∀ r c : SimStateIdx, S r c = (SQ (finSigmaFinEquiv r) (finSigmaFinEquiv c) : ℝ))
    (hsymQ : ∀ i j : Fin 6, SQ i j = SQ j i)
    (hdomQ : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |SQ i j| ≤ SQ i i) :
    S.PosSemidef := by
  refine posSemidef_of_diag_dom_six ?_ fun r ↦ ?_
  · ext r c
    rw [transpose_apply, hcast, hcast]
    exact congrArg Rat.cast (hsymQ _ _)
  · have hsum :
        ∑ c ∈ Finset.univ.erase r, |S r c| =
          ((∑ j ∈ Finset.univ.erase (finSigmaFinEquiv r),
              |SQ (finSigmaFinEquiv r) j| : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_bij (fun c _ ↦ finSigmaFinEquiv c) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_erase] at hc ⊢
        exact ⟨finSigmaFinEquiv.injective.ne hc.1, Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ h
        exact finSigmaFinEquiv.injective h
      · intro j hj
        rw [Finset.mem_erase] at hj
        refine ⟨finSigmaFinEquiv.symm j, ?_, Equiv.apply_symm_apply _ j⟩
        rw [Finset.mem_erase]
        refine ⟨fun h0 ↦ hj.1 ?_, Finset.mem_univ _⟩
        rw [← h0, Equiv.apply_symm_apply]
      · intro c _
        rw [hcast, Rat.cast_abs]
    rw [hsum, hcast]
    exact_mod_cast hdomQ (finSigmaFinEquiv r)

private lemma posDef_of_strict_diag_dom_six_rat
    {S : Matrix SimStateIdx SimStateIdx ℝ} (SQ : Fin 6 → Fin 6 → ℚ)
    (hcast : ∀ r c : SimStateIdx, S r c = (SQ (finSigmaFinEquiv r) (finSigmaFinEquiv c) : ℝ))
    (hsymQ : ∀ i j : Fin 6, SQ i j = SQ j i)
    (hdomQ : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |SQ i j| < SQ i i) :
    S.PosDef := by
  have hS : S.IsSymm := by
    ext r c
    rw [transpose_apply, hcast, hcast]
    exact congrArg Rat.cast (hsymQ _ _)
  have hdom : ∀ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r, |S r c| < S r r := by
    intro r
    have hsum :
        ∑ c ∈ Finset.univ.erase r, |S r c| =
          ((∑ j ∈ Finset.univ.erase (finSigmaFinEquiv r),
              |SQ (finSigmaFinEquiv r) j| : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_bij (fun c _ ↦ finSigmaFinEquiv c) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_erase] at hc ⊢
        exact ⟨finSigmaFinEquiv.injective.ne hc.1, Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ h
        exact finSigmaFinEquiv.injective h
      · intro j hj
        rw [Finset.mem_erase] at hj
        refine ⟨finSigmaFinEquiv.symm j, ?_, Equiv.apply_symm_apply _ j⟩
        rw [Finset.mem_erase]
        refine ⟨fun h0 ↦ hj.1 ?_, Finset.mem_univ _⟩
        rw [← h0, Equiv.apply_symm_apply]
      · intro c _
        rw [hcast, Rat.cast_abs]
    rw [hsum, hcast]
    exact_mod_cast hdomQ (finSigmaFinEquiv r)
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ ?_
  rw [star_trivial]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx
  have hdiag : x ⬝ᵥ S *ᵥ x =
      (∑ r : SimStateIdx, (S r r - ∑ c ∈ Finset.univ.erase r, |S r c|) * x r ^ 2) +
      (∑ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r,
        (|S r c| * x r ^ 2 + S r c * x r * x c)) := by
    simp only [dotProduct, mulVec]
    have hsplit : ∀ r : SimStateIdx,
        x r * (∑ c : SimStateIdx, S r c * x c) =
          S r r * x r ^ 2 + ∑ c ∈ Finset.univ.erase r, S r c * x r * x c := fun r ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun c _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    abel
  rw [hdiag]
  have h1 : 0 < ∑ r : SimStateIdx, (S r r - ∑ c ∈ Finset.univ.erase r, |S r c|) * x r ^ 2 :=
    Finset.sum_pos'
      (fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hdom r).le) (sq_nonneg _))
      ⟨r₀, Finset.mem_univ r₀, mul_pos (sub_pos.mpr (hdom r₀)) (sq_pos_of_ne_zero hr₀)⟩
  have h2 : 0 ≤ ∑ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r,
      (|S r c| * x r ^ 2 + S r c * x r * x c) := by
    have hpair :
        (∑ r : SimStateIdx, ∑ c ∈ Finset.univ.erase r, (|S r c| * x r ^ 2 + S r c * x r * x c)) =
          ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
            (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact (ite_eq_left (Finset.ne_of_mem_erase hc).symm).symm
    rw [hpair]
    have hswap :
        (∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.2 ^ 2 + S p.1 p.2 * x p.1 * x p.2) := by
      refine Finset.sum_equiv (Equiv.prodComm SimStateIdx SimStateIdx) ?_ ?_
      · intro p
        simp [ne_comm]
      · intro p _
        have hsym := hS.apply p.2 p.1
        dsimp [Equiv.prodComm]
        rw [hsym]
        ring
    have h2' :
        2 * (∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * x p.1 ^ 2 + S p.1 p.2 * x p.1 * x p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hnonneg2 :
        0 ≤ ∑ p ∈ Finset.univ.filter (fun p : SimStateIdx × SimStateIdx ↦ p.1 ≠ p.2),
          (|S p.1 p.2| * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2) := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      rcases le_total 0 (S p.1 p.2) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        rw [show S p.1 p.2 * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2 =
            S p.1 p.2 * (x p.1 + x p.2) ^ 2 by ring]
        exact mul_nonneg hpos (sq_nonneg _)
      · rw [abs_of_nonpos hneg]
        rw [show -S p.1 p.2 * (x p.1 ^ 2 + x p.2 ^ 2) + 2 * S p.1 p.2 * x p.1 * x p.2 =
            (-S p.1 p.2) * (x p.1 - x p.2) ^ 2 by ring]
        exact mul_nonneg (neg_nonneg.mpr hneg) (sq_nonneg _)
    linarith
  linarith

private lemma posDef_of_unitLowerTri_diag_six_rat
    {P : Matrix SimStateIdx SimStateIdx ℝ} (LQ : ℕ → ℕ → ℚ) (DQ : ℕ → ℚ)
    (hcast : ∀ r c : SimStateIdx,
      P r c = ((∑ k : Fin 6, LQ (finSigmaFinEquiv r).val k.val * DQ k.val *
        LQ (finSigmaFinEquiv c).val k.val : ℚ) : ℝ))
    (hL_diag : ∀ i : Fin 6, LQ i.val i.val = 1)
    (hL_upper : ∀ i j : Fin 6, i < j → LQ i.val j.val = 0)
    (hD_pos : ∀ k : Fin 6, 0 < DQ k.val) :
    P.PosDef := by
  have hP : P.IsSymm := by
    ext r c
    rw [transpose_apply, hcast, hcast]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hP) fun x hx ↦ ?_
  rw [star_trivial]
  let y : Fin 6 → ℝ := fun k ↦
    ∑ r : SimStateIdx, (LQ (finSigmaFinEquiv r).val k.val : ℝ) * x r
  have hquad : x ⬝ᵥ P *ᵥ x = ∑ k : Fin 6, (DQ k.val : ℝ) * (y k) ^ 2 := by
    calc x ⬝ᵥ P *ᵥ x
        = ∑ r : SimStateIdx, ∑ c : SimStateIdx, ∑ k : Fin 6,
            (DQ k.val : ℝ) * ((LQ (finSigmaFinEquiv r).val k.val : ℝ) * x r) *
              ((LQ (finSigmaFinEquiv c).val k.val : ℝ) * x c) := by
          simp only [dotProduct, mulVec, hcast, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin 6, ∑ r : SimStateIdx, ∑ c : SimStateIdx,
            (DQ k.val : ℝ) * ((LQ (finSigmaFinEquiv r).val k.val : ℝ) * x r) *
              ((LQ (finSigmaFinEquiv c).val k.val : ℝ) * x c) := by
          rw [Finset.sum_comm]
          have hswap1 :
              (∑ c : SimStateIdx, ∑ r : SimStateIdx, ∑ k : Fin 6,
                (DQ k.val : ℝ) * ((LQ (finSigmaFinEquiv r).val k.val : ℝ) * x r) *
                  ((LQ (finSigmaFinEquiv c).val k.val : ℝ) * x c)) =
              ∑ k : Fin 6, ∑ c : SimStateIdx, ∑ r : SimStateIdx,
                (DQ k.val : ℝ) * ((LQ (finSigmaFinEquiv r).val k.val : ℝ) * x r) *
                  ((LQ (finSigmaFinEquiv c).val k.val : ℝ) * x c) := by
            simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 6)))]
          rw [hswap1]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 6, (DQ k.val : ℝ) * (y k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [y, sq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
  rw [hquad]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ (DQ k.val : ℝ) * (y k) ^ 2 := fun k _ ↦
    mul_nonneg (by exact_mod_cast (hD_pos k).le) (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun heq ↦ hx ?_
  have hy0 : ∀ k : Fin 6, y k = 0 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq.symm
    intro k
    have hk := hzero k (Finset.mem_univ k)
    have hDk : (DQ k.val : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hD_pos k)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hDk)
  let z : Fin 6 → ℝ := fun i ↦ x (finSigmaFinEquiv.symm i)
  have hyz : ∀ k : Fin 6, ∑ i : Fin 6, (LQ i.val k.val : ℝ) * z i = 0 := by
    intro k
    rw [← hy0 k]
    symm
    exact (finSigmaFinEquiv (n := simAgentStateDim)).sum_comp
      (fun i : Fin 6 ↦ (LQ i.val k.val : ℝ) * z i)
  have hL0 : ∀ {i j : Fin 6}, i < j → (LQ i.val j.val : ℝ) = 0 := fun hij ↦ by
    exact_mod_cast hL_upper _ _ hij
  have hL1 : ∀ i : Fin 6, (LQ i.val i.val : ℝ) = 1 := fun i ↦ by
    exact_mod_cast hL_diag i
  have h0 := hyz 0
  have h1 := hyz 1
  have h2 := hyz 2
  have h3 := hyz 3
  have h4 := hyz 4
  have h5 := hyz 5
  simp only [Fin.sum_univ_six, hL1, one_mul,
    hL0 (by decide : (0 : Fin 6) < 1), hL0 (by decide : (0 : Fin 6) < 2),
    hL0 (by decide : (0 : Fin 6) < 3), hL0 (by decide : (0 : Fin 6) < 4),
    hL0 (by decide : (0 : Fin 6) < 5), hL0 (by decide : (1 : Fin 6) < 2),
    hL0 (by decide : (1 : Fin 6) < 3), hL0 (by decide : (1 : Fin 6) < 4),
    hL0 (by decide : (1 : Fin 6) < 5), hL0 (by decide : (2 : Fin 6) < 3),
    hL0 (by decide : (2 : Fin 6) < 4), hL0 (by decide : (2 : Fin 6) < 5),
    hL0 (by decide : (3 : Fin 6) < 4), hL0 (by decide : (3 : Fin 6) < 5),
    hL0 (by decide : (4 : Fin 6) < 5), zero_mul, zero_add] at h0 h1 h2 h3 h4 h5
  have hz5 : z 5 = 0 := h5
  have hz4 : z 4 = 0 := by rw [hz5, mul_zero, add_zero] at h4; exact h4
  have hz3 : z 3 = 0 := by rw [hz4, hz5, mul_zero, mul_zero, add_zero, add_zero] at h3; exact h3
  have hz2 : z 2 = 0 := by
    rw [hz3, hz4, hz5, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at h2; exact h2
  have hz1 : z 1 = 0 := by
    rw [hz2, hz3, hz4, hz5, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero,
      add_zero] at h1
    exact h1
  have hz0 : z 0 = 0 := by
    rw [hz1, hz2, hz3, hz4, hz5, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, add_zero,
      add_zero, add_zero, add_zero, add_zero] at h0
    exact h0
  ext r
  have hxz : x r = z (finSigmaFinEquiv r) := by simp [z]
  rw [hxz]
  rcases hidx : finSigmaFinEquiv r with ⟨v, hv⟩
  have hv6 : v < 6 := hv
  have hzr : z ⟨v, hv6⟩ = 0 := by
    interval_cases v <;> assumption
  exact hzr

private def simB6x3Q : ℕ → ℕ → ℚ
  | 0, 0 => 1 | 2, 1 => 1 | 4, 2 => 1 | _, _ => 0

private def simNoiseGramQ : Fin 6 → Fin 6 → ℚ :=
  fun i j ↦ (if i = j then 1 / 20 else 0) -
    ∑ t : Fin 10, simWRawQ i.val t.val * simWRawQ j.val t.val

private def simResidualQ : ℕ → ℕ → ℚ :=
  fun i t ↦
    simXRawQ i (t + 1) -
      (∑ j : Fin 6, simStateRawQ i j.val * simXRawQ j.val t) -
      (∑ k : Fin 3, simB6x3Q i k.val * simURawQ k.val t)

private def simResGramQ : Fin 6 → Fin 6 → ℚ :=
  fun i j ↦ (if i = j then 1 / 20 else 0) -
    ∑ t : Fin 10, simResidualQ i.val t.val * simResidualQ j.val t.val

private def simLyapDenseLQ : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 1, 0 => 9 / 10    | 1, 1 => 1
  | 2, 0 => 49 / 100  | 2, 1 => 1 / 4     | 2, 2 => 1
  | 3, 0 => 49 / 100  | 3, 1 => 1 / 4     | 3, 2 => 57 / 100 | 3, 3 => 1
  | 4, 0 => -9 / 25   | 4, 1 => -19 / 100 | 4, 2 => -7 / 20  | 4, 3 => -11 / 50 | 4, 4 => 1
  | 5, 0 => -19 / 50  | 5, 1 => -1 / 5    | 5, 2 => -7 / 20  | 5, 3 => -23 / 100 | 5, 4 => 33 / 50
  | 5, 5 => 1
  | _, _ => 0

private def simLyapDenseDQ : ℕ → ℚ
  | 0 => 9
  | 1 => 191 / 100
  | 2 => 229 / 100
  | 3 => 159 / 100
  | 4 => 71 / 25
  | 5 => 167 / 100
  | _ => 0

private def simLyapSparseLQ : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 1, 0 => 11 / 20  | 1, 1 => 1
  | 2, 0 => 71 / 100 | 2, 1 => 3 / 20  | 2, 2 => 1
  | 3, 0 => 9 / 25   | 3, 1 => 6 / 25  | 3, 2 => 21 / 100 | 3, 3 => 1
  | 4, 0 => 63 / 100 | 4, 1 => 4 / 25  | 4, 2 => 3 / 100  | 4, 3 => -3 / 50  | 4, 4 => 1
  | 5, 0 => 9 / 25   | 5, 1 => 23 / 100 | 5, 2 => -1 / 25 | 5, 3 => -3 / 100 | 5, 4 => 3 / 10
  | 5, 5 => 1
  | _, _ => 0

private def simLyapSparseDQ : ℕ → ℚ
  | 0 => 1813 / 100
  | 1 => 177 / 100
  | 2 => 93 / 50
  | 3 => 13 / 10
  | 4 => 291 / 100
  | 5 => 149 / 100
  | _ => 0

private def simClosedLoopQ (KQ : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  simStateRawQ i j + ∑ k : Fin 3, simB6x3Q i k.val * KQ k.val j

private def simSteinLDQ (KQ LQ : ℕ → ℕ → ℚ) (DQ : ℕ → ℚ) (i j : Fin 6) : ℚ :=
  (∑ k : Fin 6, LQ i.val k.val * DQ k.val * LQ j.val k.val) -
    ∑ k : Fin 6, DQ k.val *
      (∑ a : Fin 6, LQ a.val k.val * simClosedLoopQ KQ a.val i.val) *
      (∑ b : Fin 6, LQ b.val k.val * simClosedLoopQ KQ b.val j.val)

private lemma simInputMatrix_eq_cast_B6x3Q (r : SimStateIdx) (c : SimInputIdx) :
    simInputMatrix r c = (simB6x3Q (finSigmaFinEquiv r).val (finSigmaFinEquiv c).val : ℝ) := by
  dsimp [SimStateIdx, SimInputIdx, simAgentStateDim, simAgentInputDim] at r c
  fin_cases r <;> fin_cases c <;> simp [simInputMatrix, simB6x3Q]

private lemma simClosedLoop_eq_cast
    (K : Matrix SimInputIdx SimStateIdx ℝ) (KQ : ℕ → ℕ → ℚ)
    (hK : ∀ r c, K r c = (KQ (finSigmaFinEquiv r).val (finSigmaFinEquiv c).val : ℝ))
    (r c : SimStateIdx) :
    (simStateMatrix + simInputMatrix * K) r c =
      (simClosedLoopQ KQ (finSigmaFinEquiv r).val (finSigmaFinEquiv c).val : ℝ) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, simStateMatrix, simStateRaw,
    simClosedLoopQ, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, simInputMatrix_eq_cast_B6x3Q, hK]
  congr 1

private lemma simSteinLD_eq_cast
    (K : Matrix SimInputIdx SimStateIdx ℝ) (KQ : ℕ → ℕ → ℚ)
    (hK : ∀ r c, K r c = (KQ (finSigmaFinEquiv r).val (finSigmaFinEquiv c).val : ℝ))
    (P : Matrix SimStateIdx SimStateIdx ℝ) (LQ : ℕ → ℕ → ℚ) (DQ : ℕ → ℚ)
    (hP : ∀ r c, P r c = ((∑ k : Fin 6, LQ (finSigmaFinEquiv r).val k.val * DQ k.val *
      LQ (finSigmaFinEquiv c).val k.val : ℚ) : ℝ))
    (r c : SimStateIdx) :
    steinLinearMap (simStateMatrix + simInputMatrix * K) P r c =
      (simSteinLDQ KQ LQ DQ (finSigmaFinEquiv r) (finSigmaFinEquiv c) : ℝ) := by
  simp only [steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply,
    simSteinLDQ, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, hP]
  congr 1
  calc ∑ x : SimStateIdx,
        (∑ j : SimStateIdx,
          (simStateMatrix + simInputMatrix * K) j r *
            ∑ k : Fin 6, (LQ (finSigmaFinEquiv j).val k.val : ℝ) * (DQ k.val : ℝ) *
              (LQ (finSigmaFinEquiv x).val k.val : ℝ)) *
          (simStateMatrix + simInputMatrix * K) x c
      = ∑ k : Fin 6, (DQ k.val : ℝ) *
          (∑ j : SimStateIdx, (LQ (finSigmaFinEquiv j).val k.val : ℝ) *
            (simClosedLoopQ KQ (finSigmaFinEquiv j).val (finSigmaFinEquiv r).val : ℝ)) *
          (∑ x : SimStateIdx, (LQ (finSigmaFinEquiv x).val k.val : ℝ) *
            (simClosedLoopQ KQ (finSigmaFinEquiv x).val (finSigmaFinEquiv c).val : ℝ)) := by
        have hstep1 : ∀ x : SimStateIdx,
            (∑ j : SimStateIdx,
              (simStateMatrix + simInputMatrix * K) j r *
                ∑ k : Fin 6, (LQ (finSigmaFinEquiv j).val k.val : ℝ) * (DQ k.val : ℝ) *
                  (LQ (finSigmaFinEquiv x).val k.val : ℝ)) *
              (simStateMatrix + simInputMatrix * K) x c =
            ∑ k : Fin 6, (DQ k.val : ℝ) *
              (∑ j : SimStateIdx, (LQ (finSigmaFinEquiv j).val k.val : ℝ) *
                (simClosedLoopQ KQ (finSigmaFinEquiv j).val (finSigmaFinEquiv r).val : ℝ)) *
              ((LQ (finSigmaFinEquiv x).val k.val : ℝ) *
                (simClosedLoopQ KQ (finSigmaFinEquiv x).val (finSigmaFinEquiv c).val : ℝ)) := by
          intro x
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [simClosedLoop_eq_cast K KQ hK j r, simClosedLoop_eq_cast K KQ hK x c]
          ring
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.mul_sum]
    _ = ∑ k : Fin 6, (DQ k.val : ℝ) *
          (∑ a : Fin 6, (LQ a.val k.val : ℝ) *
            (simClosedLoopQ KQ a.val (finSigmaFinEquiv r).val : ℝ)) *
          (∑ b : Fin 6, (LQ b.val k.val : ℝ) *
            (simClosedLoopQ KQ b.val (finSigmaFinEquiv c).val : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have ha := (finSigmaFinEquiv (n := simAgentStateDim)).sum_comp
          (fun a : Fin 6 ↦ (LQ a.val k.val : ℝ) *
            (simClosedLoopQ KQ a.val (finSigmaFinEquiv r).val : ℝ))
        have hb := (finSigmaFinEquiv (n := simAgentStateDim)).sum_comp
          (fun b : Fin 6 ↦ (LQ b.val k.val : ℝ) *
            (simClosedLoopQ KQ b.val (finSigmaFinEquiv c).val : ℝ))
        rw [ha, hb]
        rfl

private lemma sum_erase_fin6 (i : Fin 6) (f : Fin 6 → ℚ) :
    ∑ j ∈ Finset.univ.erase i, f j =
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) - f i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_six, add_assoc, add_assoc,
    add_assoc, add_assoc]

private lemma sum_fin_three (f : Fin 3 → ℚ) :
    ∑ k : Fin 3, f k = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three, add_assoc]

private lemma sum_fin_six (f : Fin 6 → ℚ) :
    ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_six, add_assoc, add_assoc, add_assoc, add_assoc]

private lemma sum_fin_ten (f : Fin 10 → ℚ) :
    ∑ t : Fin 10, f t =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    add_assoc]
  rfl

private lemma fin6_val_three : (3 : Fin 6).val = 3 := rfl
private lemma fin6_val_four : (4 : Fin 6).val = 4 := rfl
private lemma fin6_val_five : (5 : Fin 6).val = 5 := rfl
private lemma fin10_val_three : (3 : Fin 10).val = 3 := rfl
private lemma fin10_val_four : (4 : Fin 10).val = 4 := rfl
private lemma fin10_val_five : (5 : Fin 10).val = 5 := rfl
private lemma fin10_val_six : (6 : Fin 10).val = 6 := rfl
private lemma fin10_val_seven : (7 : Fin 10).val = 7 := rfl
private lemma fin10_val_eight : (8 : Fin 10).val = 8 := rfl
private lemma fin10_val_nine : (9 : Fin 10).val = 9 := rfl

private lemma simNoiseGramQ_diag_dom_at (i : Fin 6)
    (h :
      let f := fun j : Fin 6 ↦
        |(if i = j then (1 / 20 : ℚ) else 0) -
          (simWRawQ i.val 0 * simWRawQ j.val 0 + simWRawQ i.val 1 * simWRawQ j.val 1 +
           simWRawQ i.val 2 * simWRawQ j.val 2 + simWRawQ i.val 3 * simWRawQ j.val 3 +
           simWRawQ i.val 4 * simWRawQ j.val 4 + simWRawQ i.val 5 * simWRawQ j.val 5 +
           simWRawQ i.val 6 * simWRawQ j.val 6 + simWRawQ i.val 7 * simWRawQ j.val 7 +
           simWRawQ i.val 8 * simWRawQ j.val 8 + simWRawQ i.val 9 * simWRawQ j.val 9)|
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) - f i ≤
        (1 / 20 : ℚ) -
          (simWRawQ i.val 0 * simWRawQ i.val 0 + simWRawQ i.val 1 * simWRawQ i.val 1 +
           simWRawQ i.val 2 * simWRawQ i.val 2 + simWRawQ i.val 3 * simWRawQ i.val 3 +
           simWRawQ i.val 4 * simWRawQ i.val 4 + simWRawQ i.val 5 * simWRawQ i.val 5 +
           simWRawQ i.val 6 * simWRawQ i.val 6 + simWRawQ i.val 7 * simWRawQ i.val 7 +
           simWRawQ i.val 8 * simWRawQ i.val 8 + simWRawQ i.val 9 * simWRawQ i.val 9)) :
    ∑ j ∈ Finset.univ.erase i, |simNoiseGramQ i j| ≤ simNoiseGramQ i i := by
  rw [sum_erase_fin6]
  simpa only [simNoiseGramQ, sum_fin_ten, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin6_val_three, fin6_val_four, fin6_val_five, fin10_val_three, fin10_val_four, fin10_val_five,
    fin10_val_six, fin10_val_seven, fin10_val_eight, fin10_val_nine, ↓reduceIte] using h

private lemma simNoiseGramQ_diag_dom_0 :
    ∑ j ∈ Finset.univ.erase (0 : Fin 6), |simNoiseGramQ 0 j| ≤ simNoiseGramQ 0 0 :=
  simNoiseGramQ_diag_dom_at 0 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom_1 :
    ∑ j ∈ Finset.univ.erase (1 : Fin 6), |simNoiseGramQ 1 j| ≤ simNoiseGramQ 1 1 :=
  simNoiseGramQ_diag_dom_at 1 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom_2 :
    ∑ j ∈ Finset.univ.erase (2 : Fin 6), |simNoiseGramQ 2 j| ≤ simNoiseGramQ 2 2 :=
  simNoiseGramQ_diag_dom_at 2 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom_3 :
    ∑ j ∈ Finset.univ.erase (3 : Fin 6), |simNoiseGramQ 3 j| ≤ simNoiseGramQ 3 3 :=
  simNoiseGramQ_diag_dom_at 3 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom_4 :
    ∑ j ∈ Finset.univ.erase (4 : Fin 6), |simNoiseGramQ 4 j| ≤ simNoiseGramQ 4 4 :=
  simNoiseGramQ_diag_dom_at 4 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom_5 :
    ∑ j ∈ Finset.univ.erase (5 : Fin 6), |simNoiseGramQ 5 j| ≤ simNoiseGramQ 5 5 :=
  simNoiseGramQ_diag_dom_at 5 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simWRawQ])

private lemma simNoiseGramQ_diag_dom (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i, |simNoiseGramQ i j| ≤ simNoiseGramQ i i := by
  fin_cases i
  · exact simNoiseGramQ_diag_dom_0
  · exact simNoiseGramQ_diag_dom_1
  · exact simNoiseGramQ_diag_dom_2
  · exact simNoiseGramQ_diag_dom_3
  · exact simNoiseGramQ_diag_dom_4
  · exact simNoiseGramQ_diag_dom_5

private def simResidualTabQ (i t : ℕ) : ℚ :=
  match i with
  | 0 => match t with
    | 0 => 61 / 100000     | 1 => 443 / 500000    | 2 => 1 / 500000      | 3 => 31 / 100000
    | 4 => 87 / 100000     | 5 => 63 / 100000     | 6 => 27 / 100000     | 7 => 27 / 100000
    | 8 => 71 / 100000     | 9 => 41 / 50000      | _ => 0
  | 1 => match t with
    | 0 => 103 / 500000    | 1 => 457 / 500000    | 2 => 197 / 500000    | 3 => 31 / 50000
    | 4 => 19 / 50000      | 5 => 39 / 50000      | 6 => 1 / 6250        | 7 => 17 / 25000
    | 8 => 33 / 50000      | 9 => 1 / 10000       | _ => 0
  | 2 => match t with
    | 0 => 1 / 62500       | 1 => 21 / 125000     | 2 => 19 / 100000     | 3 => 1 / 5000
    | 4 => 81 / 100000     | 5 => 19 / 20000      | 6 => 9 / 50000       | 7 => 1 / 50000
    | 8 => 3 / 12500       | 9 => 3 / 5000        | _ => 0
  | 3 => match t with
    | 0 => 153 / 250000    | 1 => 21 / 125000     | 2 => 1 / 5000        | 3 => 1 / 2500
    | 4 => 3 / 6250        | 5 => 1 / 10000       | 6 => 7 / 25000       | 7 => 27 / 50000
    | 8 => 47 / 50000      | 9 => 1 / 5000        | _ => 0
  | 4 => match t with
    | 0 => 103 / 1000000   | 1 => 79 / 500000     | 2 => 8507 / 10000000 | 3 => 13 / 20000
    | 4 => 9 / 20000       | 5 => 7 / 20000       | 6 => 89 / 100000     | 7 => 33 / 100000
    | 8 => 3 / 4000        | 9 => 11 / 100000     | _ => 0
  | 5 => match t with
    | 0 => 199 / 500000    | 1 => 117 / 250000    | 2 => 29 / 50000      | 3 => 11 / 25000
    | 4 => 9 / 25000       | 5 => 41 / 50000      | 6 => 17 / 50000      | 7 => 3 / 12500
    | 8 => 49 / 50000      | 9 => 1 / 2000        | _ => 0
  | _ => 0

private lemma simResidualQ_row0_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 0 t.val = simResidualTabQ 0 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row0_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 0 t.val = simResidualTabQ 0 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row1_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 1 t.val = simResidualTabQ 1 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row1_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 1 t.val = simResidualTabQ 1 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row2_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 2 t.val = simResidualTabQ 2 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row2_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 2 t.val = simResidualTabQ 2 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row3_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 3 t.val = simResidualTabQ 3 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row3_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 3 t.val = simResidualTabQ 3 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row4_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 4 t.val = simResidualTabQ 4 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row4_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 4 t.val = simResidualTabQ 4 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row5_lo (t : Fin 10) (ht : t.val < 5) :
    simResidualQ 5 t.val = simResidualTabQ 5 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_row5_hi (t : Fin 10) (ht : 5 ≤ t.val) :
    simResidualQ 5 t.val = simResidualTabQ 5 t.val := by
  fin_cases t <;> first | omega |
    (simp only [simResidualQ, simResidualTabQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simXRawQ, simStateRawQ, simB6x3Q, simURawQ])

private lemma simResidualQ_eq_tab (i : Fin 6) (t : Fin 10) :
    simResidualQ i.val t.val = simResidualTabQ i.val t.val := by
  by_cases ht : t.val < 5
  · fin_cases i
    · exact simResidualQ_row0_lo t ht
    · exact simResidualQ_row1_lo t ht
    · exact simResidualQ_row2_lo t ht
    · exact simResidualQ_row3_lo t ht
    · exact simResidualQ_row4_lo t ht
    · exact simResidualQ_row5_lo t ht
  · have ht' : 5 ≤ t.val := Nat.not_lt.mp ht
    fin_cases i
    · exact simResidualQ_row0_hi t ht'
    · exact simResidualQ_row1_hi t ht'
    · exact simResidualQ_row2_hi t ht'
    · exact simResidualQ_row3_hi t ht'
    · exact simResidualQ_row4_hi t ht'
    · exact simResidualQ_row5_hi t ht'

private lemma simResGramQ_diag_dom_at (i : Fin 6)
    (h :
      let f := fun j : Fin 6 ↦
        |(if i = j then (1 / 20 : ℚ) else 0) -
          (simResidualTabQ i.val 0 * simResidualTabQ j.val 0 +
           simResidualTabQ i.val 1 * simResidualTabQ j.val 1 +
           simResidualTabQ i.val 2 * simResidualTabQ j.val 2 +
           simResidualTabQ i.val 3 * simResidualTabQ j.val 3 +
           simResidualTabQ i.val 4 * simResidualTabQ j.val 4 +
           simResidualTabQ i.val 5 * simResidualTabQ j.val 5 +
           simResidualTabQ i.val 6 * simResidualTabQ j.val 6 +
           simResidualTabQ i.val 7 * simResidualTabQ j.val 7 +
           simResidualTabQ i.val 8 * simResidualTabQ j.val 8 +
           simResidualTabQ i.val 9 * simResidualTabQ j.val 9)|
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) - f i ≤
        (1 / 20 : ℚ) -
          (simResidualTabQ i.val 0 * simResidualTabQ i.val 0 +
           simResidualTabQ i.val 1 * simResidualTabQ i.val 1 +
           simResidualTabQ i.val 2 * simResidualTabQ i.val 2 +
           simResidualTabQ i.val 3 * simResidualTabQ i.val 3 +
           simResidualTabQ i.val 4 * simResidualTabQ i.val 4 +
           simResidualTabQ i.val 5 * simResidualTabQ i.val 5 +
           simResidualTabQ i.val 6 * simResidualTabQ i.val 6 +
           simResidualTabQ i.val 7 * simResidualTabQ i.val 7 +
           simResidualTabQ i.val 8 * simResidualTabQ i.val 8 +
           simResidualTabQ i.val 9 * simResidualTabQ i.val 9)) :
    ∑ j ∈ Finset.univ.erase i, |simResGramQ i j| ≤ simResGramQ i i := by
  rw [sum_erase_fin6]
  simp only [simResGramQ, sum_fin_ten, simResidualQ_eq_tab]
  simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four,
    fin6_val_five, fin10_val_three, fin10_val_four, fin10_val_five, fin10_val_six,
    fin10_val_seven, fin10_val_eight, fin10_val_nine, ↓reduceIte] using h

private lemma simResGramQ_diag_dom_0 :
    ∑ j ∈ Finset.univ.erase (0 : Fin 6), |simResGramQ 0 j| ≤ simResGramQ 0 0 :=
  simResGramQ_diag_dom_at 0 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom_1 :
    ∑ j ∈ Finset.univ.erase (1 : Fin 6), |simResGramQ 1 j| ≤ simResGramQ 1 1 :=
  simResGramQ_diag_dom_at 1 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom_2 :
    ∑ j ∈ Finset.univ.erase (2 : Fin 6), |simResGramQ 2 j| ≤ simResGramQ 2 2 :=
  simResGramQ_diag_dom_at 2 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom_3 :
    ∑ j ∈ Finset.univ.erase (3 : Fin 6), |simResGramQ 3 j| ≤ simResGramQ 3 3 :=
  simResGramQ_diag_dom_at 3 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom_4 :
    ∑ j ∈ Finset.univ.erase (4 : Fin 6), |simResGramQ 4 j| ≤ simResGramQ 4 4 :=
  simResGramQ_diag_dom_at 4 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom_5 :
    ∑ j ∈ Finset.univ.erase (5 : Fin 6), |simResGramQ 5 j| ≤ simResGramQ 5 5 :=
  simResGramQ_diag_dom_at 5 (by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three,
      fin6_val_four, fin6_val_five]
    norm_num [simResidualTabQ])

private lemma simResGramQ_diag_dom (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i, |simResGramQ i j| ≤ simResGramQ i i := by
  fin_cases i
  · exact simResGramQ_diag_dom_0
  · exact simResGramQ_diag_dom_1
  · exact simResGramQ_diag_dom_2
  · exact simResGramQ_diag_dom_3
  · exact simResGramQ_diag_dom_4
  · exact simResGramQ_diag_dom_5

private lemma simSteinDense_diag_dom_row (i : Fin 6)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i j| <
    simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i i := by
  rw [sum_erase_fin6]
  rcases hi with rfl | rfl | rfl <;>
    (simp only [simSteinLDQ, simClosedLoopQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simGainDenseRawQ, simLyapDenseLQ, simLyapDenseDQ, simStateRawQ, simB6x3Q])

private lemma simSteinDense_diag_dom_row' (i : Fin 6)
    (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i j| <
    simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i i := by
  rw [sum_erase_fin6]
  rcases hi with rfl | rfl | rfl <;>
    (simp only [simSteinLDQ, simClosedLoopQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simGainDenseRawQ, simLyapDenseLQ, simLyapDenseDQ, simStateRawQ, simB6x3Q])

private lemma simSteinDense_diag_dom (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i j| <
    simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ i i := by
  fin_cases i
  · exact simSteinDense_diag_dom_row 0 (Or.inl rfl)
  · exact simSteinDense_diag_dom_row 1 (Or.inr (Or.inl rfl))
  · exact simSteinDense_diag_dom_row 2 (Or.inr (Or.inr rfl))
  · exact simSteinDense_diag_dom_row' 3 (Or.inl rfl)
  · exact simSteinDense_diag_dom_row' 4 (Or.inr (Or.inl rfl))
  · exact simSteinDense_diag_dom_row' 5 (Or.inr (Or.inr rfl))

private lemma simSteinSparse_diag_dom_row (i : Fin 6)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i j| <
    simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i i := by
  rw [sum_erase_fin6]
  rcases hi with rfl | rfl | rfl <;>
    (simp only [simSteinLDQ, simClosedLoopQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simGainSparseRawQ, simLyapSparseLQ, simLyapSparseDQ, simStateRawQ, simB6x3Q])

private lemma simSteinSparse_diag_dom_row' (i : Fin 6)
    (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i j| <
    simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i i := by
  rw [sum_erase_fin6]
  rcases hi with rfl | rfl | rfl <;>
    (simp only [simSteinLDQ, simClosedLoopQ, sum_fin_six, sum_fin_three, Fin.isValue,
       Fin.val_zero, Fin.val_one, Fin.val_two, fin6_val_three, fin6_val_four, fin6_val_five]
     norm_num [simGainSparseRawQ, simLyapSparseLQ, simLyapSparseDQ, simStateRawQ, simB6x3Q])

private lemma simSteinSparse_diag_dom (i : Fin 6) :
    ∑ j ∈ Finset.univ.erase i,
      |simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i j| <
    simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ i i := by
  fin_cases i
  · exact simSteinSparse_diag_dom_row 0 (Or.inl rfl)
  · exact simSteinSparse_diag_dom_row 1 (Or.inr (Or.inl rfl))
  · exact simSteinSparse_diag_dom_row 2 (Or.inr (Or.inr rfl))
  · exact simSteinSparse_diag_dom_row' 3 (Or.inl rfl)
  · exact simSteinSparse_diag_dom_row' 4 (Or.inr (Or.inl rfl))
  · exact simSteinSparse_diag_dom_row' 5 (Or.inr (Or.inr rfl))

private lemma simNoiseGramQ_self (i : Fin 6) :
    simNoiseGramQ i i =
      (1 / 20 : ℚ) - ∑ t : Fin 10, simWRawQ i.val t.val * simWRawQ i.val t.val := by
  simp [simNoiseGramQ]

private lemma simNoiseGramQ_ne {i j : Fin 6} (h : i ≠ j) :
    simNoiseGramQ i j = - ∑ t : Fin 10, simWRawQ i.val t.val * simWRawQ j.val t.val := by
  simp [simNoiseGramQ, h]

private lemma simResGramQ_self (i : Fin 6) :
    simResGramQ i i =
      (1 / 20 : ℚ) - ∑ t : Fin 10, simResidualQ i.val t.val * simResidualQ i.val t.val := by
  simp [simResGramQ]

private lemma simResGramQ_ne {i j : Fin 6} (h : i ≠ j) :
    simResGramQ i j = - ∑ t : Fin 10, simResidualQ i.val t.val * simResidualQ j.val t.val := by
  simp [simResGramQ, h]

/-- `simInputMatrix` coincides with `networkInputMatrix` for the three local input matrices
`B_i = [1; 0]`. -/
theorem simInputMatrix_eq_networkInputMatrix :
    simInputMatrix =
      networkInputMatrix (fun _ : Fin 3 ↦ (Matrix.of fun a _ ↦ if a = 0 then (1 : ℝ) else 0)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp [simInputMatrix, networkInputMatrix_apply_eq]
  · simp [simInputMatrix, networkInputMatrix_apply_ne, hij]

/-- The displayed noise matrix `W_-` in `\eqref{eq:measurements}` satisfies
`W_- W_-ᵀ ≤ (1/20) I_6`. -/
theorem simWMinus_satisfiesNoiseModel :
    satisfiesNoiseModel simNoiseMatrix simWMinus := by
  dsimp [simNoiseMatrix]
  rw [← satisfiesNoiseModel_energyBound_iff, Matrix.le_iff]
  refine posSemidef_of_diag_dom_six_rat simNoiseGramQ (fun r c ↦ ?_)
    (fun i j ↦ by
      simp only [simNoiseGramQ, eq_comm]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
    simNoiseGramQ_diag_dom
  by_cases hrc : r = c
  · subst hrc
    let ir : Fin 6 := finSigmaFinEquiv r
    change ((1 / 20 : ℝ) • (1 : Matrix SimStateIdx SimStateIdx ℝ) - simWMinus * simWMinusᵀ) r r =
      (simNoiseGramQ ir ir : ℝ)
    rw [simNoiseGramQ_self]
    simp only [ir, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.of_apply, transpose_apply, smul_eq_mul, ↓reduceIte, mul_one, simWMinus, simWRaw,
      Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
    norm_num
  · have hne : (finSigmaFinEquiv r : Fin 6) ≠ (finSigmaFinEquiv c : Fin 6) :=
      finSigmaFinEquiv.injective.ne hrc
    let ir : Fin 6 := finSigmaFinEquiv r
    let ic : Fin 6 := finSigmaFinEquiv c
    change ((1 / 20 : ℝ) • (1 : Matrix SimStateIdx SimStateIdx ℝ) - simWMinus * simWMinusᵀ) r c =
      (simNoiseGramQ ir ic : ℝ)
    rw [simNoiseGramQ_ne hne]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.of_apply, transpose_apply, smul_eq_mul, hrc, ↓reduceIte, mul_zero, zero_sub,
      simWMinus, simWRaw, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul]

/-- The true state matrix `A_s` belongs to `consistentMatrices` for the displayed data
`(U_-, X_-, X_+)` of `\eqref{eq:measurements}` under `W Wᵀ ≤ (1/20) I_6`. -/
theorem simStateMatrix_mem_consistentMatrices :
    simStateMatrix ∈
      consistentMatrices simNoiseMatrix simInputMatrix simXPlus simXMinus simUMinus := by
  rw [mem_consistentMatrices_iff]
  dsimp [simNoiseMatrix]
  rw [← satisfiesNoiseModel_energyBound_iff, Matrix.le_iff]
  have hres : ∀ (r : SimStateIdx) (t : Fin 10),
      (simXPlus - simStateMatrix * simXMinus - simInputMatrix * simUMinus) r t =
        (simResidualQ (finSigmaFinEquiv r).val t.val : ℝ) := by
    intro r t
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, simXPlus, simXMinus, simXRaw,
      simStateMatrix, simStateRaw, simUMinus, simURaw, simResidualQ, Fin.val_succ,
      Fin.val_castSucc, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, simInputMatrix_eq_cast_B6x3Q]
    congr 1
  refine posSemidef_of_diag_dom_six_rat simResGramQ (fun r c ↦ ?_)
    (fun i j ↦ by
      simp only [simResGramQ, eq_comm]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
    simResGramQ_diag_dom
  by_cases hrc : r = c
  · subst hrc
    let ir : Fin 6 := finSigmaFinEquiv r
    change ((1 / 20 : ℝ) • (1 : Matrix SimStateIdx SimStateIdx ℝ) -
      (simXPlus - simStateMatrix * simXMinus - simInputMatrix * simUMinus) *
        (simXPlus - simStateMatrix * simXMinus - simInputMatrix * simUMinus)ᵀ) r r =
      (simResGramQ ir ir : ℝ)
    rw [simResGramQ_self]
    simp only [ir, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      transpose_apply, smul_eq_mul, ↓reduceIte, mul_one, hres, Rat.cast_sub, Rat.cast_sum,
      Rat.cast_mul]
    norm_num
  · have hne : (finSigmaFinEquiv r : Fin 6) ≠ (finSigmaFinEquiv c : Fin 6) :=
      finSigmaFinEquiv.injective.ne hrc
    let ir : Fin 6 := finSigmaFinEquiv r
    let ic : Fin 6 := finSigmaFinEquiv c
    change ((1 / 20 : ℝ) • (1 : Matrix SimStateIdx SimStateIdx ℝ) -
      (simXPlus - simStateMatrix * simXMinus - simInputMatrix * simUMinus) *
        (simXPlus - simStateMatrix * simXMinus - simInputMatrix * simUMinus)ᵀ) r c =
      (simResGramQ ir ic : ℝ)
    rw [simResGramQ_ne hne]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      transpose_apply, smul_eq_mul, hrc, ↓reduceIte, mul_zero, zero_sub, hres, Rat.cast_neg,
      Rat.cast_sum, Rat.cast_mul]

/-- The open-loop state matrix `A_s` in Section 6 is not Schur stable. -/
theorem simStateMatrix_not_isSchurStable : ¬ simStateMatrix.IsSchurStable := by
  intro hstab
  let v : SimStateIdx → ℝ := fun r ↦
    if r.2 ≠ 0 then 0 else if r.1 = 0 then 1 else if r.1 = 1 then 3 / 4 else 5 / 4
  have hrow0 : ∀ w : SimStateIdx → ℝ,
      (simStateMatrix *ᵥ w) ⟨0, 0⟩ = (3 / 5 : ℝ) * (w ⟨0, 0⟩ + w ⟨1, 0⟩) := by
    intro w
    have hA : ∀ c : SimStateIdx,
        simStateMatrix ⟨0, 0⟩ c = if c = ⟨0, 0⟩ ∨ c = ⟨1, 0⟩ then (3 / 5 : ℝ) else 0 := by
      intro c; fin_cases c <;> simp [simStateMatrix, simStateRaw, simStateRawQ]
    simp only [mulVec, dotProduct, hA, Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
    ring
  have hrow1 : ∀ w : SimStateIdx → ℝ,
      (simStateMatrix *ᵥ w) ⟨1, 0⟩ = (3 / 5 : ℝ) * w ⟨2, 0⟩ := by
    intro w
    have hA : ∀ c : SimStateIdx,
        simStateMatrix ⟨1, 0⟩ c = if c = ⟨2, 0⟩ then (3 / 5 : ℝ) else 0 := by
      intro c; fin_cases c <;> simp [simStateMatrix, simStateRaw, simStateRawQ]
    simp only [mulVec, dotProduct, hA, Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hrow2 : ∀ w : SimStateIdx → ℝ,
      (simStateMatrix *ᵥ w) ⟨2, 0⟩ = (3 / 5 : ℝ) * (w ⟨0, 0⟩ + w ⟨2, 0⟩) := by
    intro w
    have hA : ∀ c : SimStateIdx,
        simStateMatrix ⟨2, 0⟩ c = if c = ⟨0, 0⟩ ∨ c = ⟨2, 0⟩ then (3 / 5 : ℝ) else 0 := by
      intro c; fin_cases c <;> simp [simStateMatrix, simStateRaw, simStateRawQ]
    simp only [mulVec, dotProduct, hA, Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
    ring
  have hpow : ∀ t : ℕ,
      1 ≤ ((simStateMatrix ^ t) *ᵥ v) ⟨0, 0⟩ ∧
      (3 / 4 : ℝ) ≤ ((simStateMatrix ^ t) *ᵥ v) ⟨1, 0⟩ ∧
      (5 / 4 : ℝ) ≤ ((simStateMatrix ^ t) *ᵥ v) ⟨2, 0⟩ := by
    intro t
    induction t with
    | zero => simp [v]
    | succ t ih =>
      rw [pow_succ', ← mulVec_mulVec, hrow0, hrow1, hrow2]
      obtain ⟨h0, h1, h2⟩ := ih
      exact ⟨by linarith, by linarith, by linarith⟩
  have hlim : Filter.Tendsto (fun t : ℕ ↦ ((simStateMatrix ^ t) *ᵥ v) ⟨0, 0⟩)
      Filter.atTop (nhds 0) := by
    have hrow : ∀ c : SimStateIdx,
        Filter.Tendsto (fun t : ℕ ↦ (simStateMatrix ^ t) ⟨0, 0⟩ c) Filter.atTop (nhds 0) :=
      fun c ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hstab) ⟨0, 0⟩) c
    have hsum :
        Filter.Tendsto (fun t : ℕ ↦ ∑ c : SimStateIdx, (simStateMatrix ^ t) ⟨0, 0⟩ c * v c)
          Filter.atTop (nhds (∑ c : SimStateIdx, 0 * v c)) := by
      simp only [Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]
      exact (((((hrow ⟨0, 0⟩).mul_const _).add ((hrow ⟨0, 1⟩).mul_const _)).add
        (((hrow ⟨1, 0⟩).mul_const _).add ((hrow ⟨1, 1⟩).mul_const _))).add
        (((hrow ⟨2, 0⟩).mul_const _).add ((hrow ⟨2, 1⟩).mul_const _)))
    simpa [mulVec, dotProduct] using hsum
  have h1le0 := ge_of_tendsto hlim (Filter.Eventually.of_forall fun t ↦ (hpow t).1)
  norm_num at h1le0

/-- The dense centralized gain `K_1` has `9` nonzero blocks (`\bcard(K_1) = 9`). -/
theorem blockCard_simGainDense : blockCard simGainDense = 9 := by
  rw [blockCard_eq_card_blockSupportPattern]
  have hset : (Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦
      blockSupportPattern simGainDense ij.1 ij.2 = true) = Finset.univ := by
    refine Finset.ext fun ij ↦ ?_
    rcases ij with ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      blockSupportPattern_apply_eq_true_iff, ne_eq, sigmaBlock_eq_zero_iff, not_forall]
    fin_cases i <;> fin_cases j <;>
      exact ⟨0, 0, by simp [simGainDense, simGainDenseRaw, simGainDenseRawQ]⟩
  rw [hset]
  simp

/-- The sparse distributed gain `K_{21}` has `4` nonzero blocks (`\bcard(K_{21}) = 4`). -/
theorem blockCard_simGainSparse : blockCard simGainSparse = 4 := by
  rw [blockCard_eq_card_blockSupportPattern]
  have hset : (Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦
      blockSupportPattern simGainSparse ij.1 ij.2 = true) =
      {(1, 1), (2, 0), (2, 1), (2, 2)} := by
    refine Finset.ext fun ij ↦ ?_
    rcases ij with ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSupportPattern_apply_eq_true_iff,
      ne_eq, sigmaBlock_eq_zero_iff, not_forall, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;>
      simp [simGainSparse, simGainSparseRaw, simGainSparseRawQ, Fin.exists_fin_two, Fin.isValue]
  rw [hset]
  decide

/-- The centralized gain `K_1` renders the true system `A_s + B K_1` Schur stable. -/
theorem simGainDense_isSchurStable :
    (simStateMatrix + simInputMatrix * simGainDense).IsSchurStable := by
  let M := simStateMatrix + simInputMatrix * simGainDense
  let P : Matrix SimStateIdx SimStateIdx ℝ :=
    Matrix.of fun r c ↦ ((∑ k : Fin 6, simLyapDenseLQ (finSigmaFinEquiv r).val k.val *
      simLyapDenseDQ k.val * simLyapDenseLQ (finSigmaFinEquiv c).val k.val : ℚ) : ℝ)
  have hP : P.PosDef :=
    posDef_of_unitLowerTri_diag_six_rat simLyapDenseLQ simLyapDenseDQ
      (fun _ _ ↦ rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> rfl)
      (fun k ↦ by fin_cases k <;> norm_num [simLyapDenseDQ])
  have hQ : (steinLinearMap M P).PosDef :=
    posDef_of_strict_diag_dom_six_rat
      (simSteinLDQ simGainDenseRawQ simLyapDenseLQ simLyapDenseDQ)
      (simSteinLD_eq_cast simGainDense simGainDenseRawQ (fun _ _ ↦ rfl) P
        simLyapDenseLQ simLyapDenseDQ (fun _ _ ↦ rfl))
      (fun i j ↦ by
        simp only [simSteinLDQ]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · exact Finset.sum_congr rfl fun k _ ↦ by ring)
      simSteinDense_diag_dom
  exact isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, steinLinearMap M P, hP, hQ, rfl⟩

/-- The sparse gain `K_{21}` renders the true system `A_s + B K_{21}` Schur stable. -/
theorem simGainSparse_isSchurStable :
    (simStateMatrix + simInputMatrix * simGainSparse).IsSchurStable := by
  let M := simStateMatrix + simInputMatrix * simGainSparse
  let P : Matrix SimStateIdx SimStateIdx ℝ :=
    Matrix.of fun r c ↦ ((∑ k : Fin 6, simLyapSparseLQ (finSigmaFinEquiv r).val k.val *
      simLyapSparseDQ k.val * simLyapSparseLQ (finSigmaFinEquiv c).val k.val : ℚ) : ℝ)
  have hP : P.PosDef :=
    posDef_of_unitLowerTri_diag_six_rat simLyapSparseLQ simLyapSparseDQ
      (fun _ _ ↦ rfl)
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> rfl)
      (fun k ↦ by fin_cases k <;> norm_num [simLyapSparseDQ])
  have hQ : (steinLinearMap M P).PosDef :=
    posDef_of_strict_diag_dom_six_rat
      (simSteinLDQ simGainSparseRawQ simLyapSparseLQ simLyapSparseDQ)
      (simSteinLD_eq_cast simGainSparse simGainSparseRawQ (fun _ _ ↦ rfl) P
        simLyapSparseLQ simLyapSparseDQ (fun _ _ ↦ rfl))
      (fun i j ↦ by
        simp only [simSteinLDQ]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · exact Finset.sum_congr rfl fun k _ ↦ by ring)
      simSteinSparse_diag_dom
  exact isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, steinLinearMap M P, hP, hQ, rfl⟩

/-- Combinatorial count noted in Section 6: there are `255` nonempty `3 × 3` block sparsity
patterns with at most `4` nonzero blocks (`∑ s ∈ {1, 2, 3, 4}, choose 9 s = 255`). -/
theorem sim_nonzero_sparsity_patterns_count :
    ∑ s ∈ Finset.Icc 1 4, Nat.choose 9 s = 255 := by
  decide

end SimulationTheorems

end Papers.arxiv_2207_14770
