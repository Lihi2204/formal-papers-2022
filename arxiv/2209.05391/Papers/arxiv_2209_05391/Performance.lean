module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v3,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.NoiseExpansion
public import Papers.arxiv_2209_05391.Constructions
public import Papers.arxiv_2209_05391.Monotonicity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Circuit Performance, Table 1, Worst-Case Bound, Symmetry, and Lower Thresholds

Formalizes the performance analysis of post-selection-free qubit purification circuits under
standard Lean axioms:

1. **Post-selection vs `(3, 1, 1)` (`table:first-example`)**: models the two-qubit
   post-selection protocol (`cnot q[1] | q[0]; measure q[1]`), proves all four weight rows of
   Table 1 against `circuit311`, derives exact acceptance and conditional error rates, and
   compares yields and low-`p₀` error rates against `circuit311`.
2. **Worst-case leading error bound**: proves the `n.choose (e + 1) * p₀^(e + 1) + O(p₀^(e + 2))`
   upper bound for general `(n, k, e)` purification circuits with noiseless gates.
3. **Output-weight odd-symmetry and `p₀ = 1` endpoint**: generalizes `pOut_symm_half` to
   output-weight complementation on `K` (covering `circuit311`, `circuit511`, `circuit712`, and
   `circuit913`), and evaluates deterministic `p₀ = 1` outputs (`1` for composed `(3,1,1)`
   circuits and `3 / 4` for `circuit741Legible` / `circuit741Scheduled`).
4. **Lower threshold `θ` and discontinuity**: defines `lowerThreshold`, proves fixed-point
   membership via `pOut_half`, establishes discontinuity, and gives the explicit discontinuity
   witness on `circuit741Legible` with output-round idling.

## Main declarations

- `Papers.«arxiv-2209.05391».postSelAccept`, `Papers.«arxiv-2209.05391».postSelOutput`,
  `Papers.«arxiv-2209.05391».postSelAcceptProb`, `Papers.«arxiv-2209.05391».postSelErrProb`,
  `Papers.«arxiv-2209.05391».postSelCondErr`, `Papers.«arxiv-2209.05391».pOut_circuit311_perfect`
- `Papers.«arxiv-2209.05391».pOut_worstCase_bound`,
  `Papers.«arxiv-2209.05391».pOut_worstCase_O_bound`
- `Papers.«arxiv-2209.05391».pOut_symm_half_on`, `Papers.«arxiv-2209.05391».pOut_composed_311_one`,
  `Papers.«arxiv-2209.05391».pOut_circuit741_one`
- `Papers.«arxiv-2209.05391».lowerThreshold`,
  `Papers.«arxiv-2209.05391».not_continuousOn_lowerThreshold_of_gap`,
  `Papers.«arxiv-2209.05391».not_continuousOn_lowerThreshold_ops741WithIdle`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 1 (`lines 113–145`, `table:first-example`): post-selection vs `(3, 1, 1)`.
  - Section 2 (`line 207`): worst-case leading error bound.
  - Section 4 (`lines 736–743`): odd-symmetry about `p₀ = 1 / 2` and `p₀ = 1` endpoints.
  - Section 4.1 (`lines 812–842`): lower threshold `θ` and discontinuity on `(7, 4, 1)`.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Common finite-sum and bit-vector helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ a : ZMod 2, f a = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private def fun3Equiv : (Fin 3 → ZMod 2) ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fin3_eq_vec (x : Fin 3 → ZMod 2) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

private lemma hammingNorm_fin3 (a b c : ZMod 2) :
    hammingNorm ![a, b, c] =
      (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1) := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma sum_fin3_zmod2 (f : (Fin 3 → ZMod 2) → ℝ) :
    ∑ x : Fin 3 → ZMod 2, f x =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  rw [Fintype.sum_equiv fun3Equiv _ (fun p ↦ f ![p.1, p.2.1, p.2.2]) (fun x ↦ by
    congr 1; exact (fun3Equiv.left_inv x).symm)]
  simp only [Fintype.sum_prod_type, sum_zmod2]
  ring

private lemma initDist_fin3_values (p₀ : ℝ) :
    initDist p₀ ![0, 0, 0] = (1 - p₀) ^ 3 ∧
    initDist p₀ ![0, 0, 1] = p₀ * (1 - p₀) ^ 2 ∧
    initDist p₀ ![0, 1, 0] = p₀ * (1 - p₀) ^ 2 ∧
    initDist p₀ ![0, 1, 1] = p₀ ^ 2 * (1 - p₀) ∧
    initDist p₀ ![1, 0, 0] = p₀ * (1 - p₀) ^ 2 ∧
    initDist p₀ ![1, 0, 1] = p₀ ^ 2 * (1 - p₀) ∧
    initDist p₀ ![1, 1, 0] = p₀ ^ 2 * (1 - p₀) ∧
    initDist p₀ ![1, 1, 1] = p₀ ^ 3 := by
  have h1 : hammingNorm (![0, 0, 0] : Fin 3 → ZMod 2) = 0 := by decide
  have h2 : hammingNorm (![0, 0, 1] : Fin 3 → ZMod 2) = 1 := by decide
  have h3 : hammingNorm (![0, 1, 0] : Fin 3 → ZMod 2) = 1 := by decide
  have h4 : hammingNorm (![0, 1, 1] : Fin 3 → ZMod 2) = 2 := by decide
  have h5 : hammingNorm (![1, 0, 0] : Fin 3 → ZMod 2) = 1 := by decide
  have h6 : hammingNorm (![1, 0, 1] : Fin 3 → ZMod 2) = 2 := by decide
  have h7 : hammingNorm (![1, 1, 0] : Fin 3 → ZMod 2) = 2 := by decide
  have h8 : hammingNorm (![1, 1, 1] : Fin 3 → ZMod 2) = 3 := by decide
  simp only [initDist_apply, Fintype.card_fin, h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### Section 1: Post-selection vs `(3, 1, 1)` (`table:first-example`) -/

/-- Acceptance predicate of the 2-qubit post-selection protocol `cnot q[1] | q[0]; measure q[1]`
on `(e₀, e₁, e_m) : Fin 3 → ZMod 2`, where `e₀, e₁` are preparation errors and `e_m` is the
measurement error: accepted iff `e₀ + e₁ + e_m = 0`. -/
def postSelAccept (x : Fin 3 → ZMod 2) : Bool :=
  decide (x 0 + x 1 + x 2 = 0)

theorem postSelAccept_def :
    postSelAccept = fun x : Fin 3 → ZMod 2 ↦ decide (x 0 + x 1 + x 2 = 0) := by rfl

@[simp] theorem postSelAccept_apply (x : Fin 3 → ZMod 2) :
    postSelAccept x = decide (x 0 + x 1 + x 2 = 0) := by rfl

theorem postSelAccept_eq_true_iff (x : Fin 3 → ZMod 2) :
    postSelAccept x = true ↔ x 0 + x 1 + x 2 = 0 := by
  simp [postSelAccept]

/-- Output qubit state of the 2-qubit post-selection protocol (`q[0]`). -/
def postSelOutput (x : Fin 3 → ZMod 2) : ZMod 2 := x 0

theorem postSelOutput_def : postSelOutput = fun x : Fin 3 → ZMod 2 ↦ x 0 := by rfl

@[simp] theorem postSelOutput_apply (x : Fin 3 → ZMod 2) : postSelOutput x = x 0 := by rfl

/-- Acceptance probability of the 2-qubit post-selection protocol with independent preparation and
measurement error rate `p₀`. -/
noncomputable def postSelAcceptProb (p₀ : ℝ) : ℝ :=
  ∑ x : Fin 3 → ZMod 2 with postSelAccept x = true, initDist p₀ x

theorem postSelAcceptProb_def (p₀ : ℝ) :
    postSelAcceptProb p₀ =
      ∑ x : Fin 3 → ZMod 2 with postSelAccept x = true, initDist p₀ x := by rfl

/-- Joint probability that the 2-qubit post-selection protocol accepts and outputs `|1⟩`. -/
noncomputable def postSelErrProb (p₀ : ℝ) : ℝ :=
  ∑ x : Fin 3 → ZMod 2 with postSelAccept x = true ∧ postSelOutput x = 1, initDist p₀ x

theorem postSelErrProb_def (p₀ : ℝ) :
    postSelErrProb p₀ =
      ∑ x : Fin 3 → ZMod 2 with postSelAccept x = true ∧ postSelOutput x = 1,
        initDist p₀ x := by rfl

/-- Conditional output error probability given acceptance in the 2-qubit post-selection
protocol. -/
noncomputable def postSelCondErr (p₀ : ℝ) : ℝ :=
  postSelErrProb p₀ / postSelAcceptProb p₀

theorem postSelCondErr_def (p₀ : ℝ) :
    postSelCondErr p₀ = postSelErrProb p₀ / postSelAcceptProb p₀ := by rfl

/-- Row 0 of `table:first-example` (`hammingNorm x = 0`): post-selection accepts and outputs
`|0⟩`, and `circuit311` outputs `|0⟩`. -/
theorem table_first_example_row0 (x : Fin 3 → ZMod 2) (hx : hammingNorm x = 0) :
    postSelAccept x = true ∧ postSelOutput x = 0 ∧ circuitPerm circuit311 x 0 = 0 := by
  have hx0 : x = 0 := hammingNorm_eq_zero.mp hx
  subst hx0
  refine ⟨by decide, rfl, ?_⟩
  rw [circuitPerm_circuit311_apply]; decide

/-- Row 1 of `table:first-example` (`hammingNorm x = 1`): there are `3` weight-`1` triples,
post-selection rejects all of them, and `circuit311` outputs `|0⟩` on all of them. -/
theorem table_first_example_row1 :
    (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = 1).card = 3 ∧
      ∀ x : Fin 3 → ZMod 2, hammingNorm x = 1 →
        postSelAccept x = false ∧ circuitPerm circuit311 x 0 = 0 := by
  refine ⟨by rw [card_filter_hammingNorm]; decide, fun x hx ↦ ?_⟩
  have h1 : x = ![1, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 0, 1] := by
    rw [fin3_eq_vec x] at hx ⊢
    generalize x 0 = a at hx ⊢; generalize x 1 = b at hx ⊢; generalize x 2 = c at hx ⊢
    rw [hammingNorm_fin3] at hx
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      · dsimp at hx; first | exact absurd hx (by decide) | decide
  rcases h1 with rfl | rfl | rfl <;>
    exact ⟨by decide, by rw [circuitPerm_circuit311_apply]; decide⟩

/-- Row 2 of `table:first-example` (`hammingNorm x = 2`): post-selection accepts all `3`
weight-`2` triples (`1` clean giving conditional clean fraction `1 / 3` and `2` faulty giving
conditional error fraction `2 / 3`), while `circuit311` outputs `|1⟩` on all `3` weight-`2`
inputs. -/
theorem table_first_example_row2 :
    (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = 2).card = 3 ∧
      (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
        hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 0).card = 1 ∧
      (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
        hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 1).card = 2 ∧
      (((Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
          hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 0).card : ℝ) /
        (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = 2).card = 1 / 3) ∧
      (((Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
          hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 1).card : ℝ) /
        (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = 2).card = 2 / 3) ∧
      ∀ x : Fin 3 → ZMod 2, hammingNorm x = 2 →
        postSelAccept x = true ∧ circuitPerm circuit311 x 0 = 1 := by
  have hc_all : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = 2).card = 3 := by
    rw [card_filter_hammingNorm]; decide
  have hmem : ∀ x : Fin 3 → ZMod 2,
      hammingNorm x = 2 ↔ x = ![0, 1, 1] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] := by
    intro x; rw [fin3_eq_vec x]
    generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
    rw [hammingNorm_fin3]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hf0 : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
      hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 0) = {![0, 1, 1]} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hmem]
    constructor
    · rintro ⟨rfl | rfl | rfl, _, ho⟩ <;> first | rfl | exact absurd ho (by decide)
    · rintro rfl; exact ⟨Or.inl rfl, by decide, rfl⟩
  have hf1 : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
      hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 1) =
      {![1, 0, 1], ![1, 1, 0]} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hmem]
    constructor
    · rintro ⟨rfl | rfl | rfl, _, ho⟩
      · exact absurd ho (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide, rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), by decide, rfl⟩
  have hc0 : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
      hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 0).card = 1 := by
    rw [hf0, Finset.card_singleton]
  have hc1 : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
      hammingNorm x = 2 ∧ postSelAccept x = true ∧ postSelOutput x = 1).card = 2 := by
    rw [hf1, Finset.card_pair (by decide)]
  refine ⟨hc_all, hc0, hc1, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hc0, hc_all]; norm_num
  · rw [hc1, hc_all]; norm_num
  · rcases (hmem x).mp hx with rfl | rfl | rfl <;>
      exact ⟨by decide, by rw [circuitPerm_circuit311_apply]; decide⟩

/-- Row 3 of `table:first-example` (`hammingNorm x = 3`): post-selection rejects `(1, 1, 1)` and
`circuit311` outputs `|1⟩`. -/
theorem table_first_example_row3 (x : Fin 3 → ZMod 2) (hx : hammingNorm x = 3) :
    postSelAccept x = false ∧ circuitPerm circuit311 x 0 = 1 := by
  have hx1 : x = ![1, 1, 1] := by
    rw [fin3_eq_vec x] at hx ⊢
    generalize x 0 = a at hx ⊢; generalize x 1 = b at hx ⊢; generalize x 2 = c at hx ⊢
    rw [hammingNorm_fin3] at hx
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      · dsimp at hx; first | exact absurd hx (by decide) | decide
  subst hx1
  exact ⟨by decide, by rw [circuitPerm_circuit311_apply]; decide⟩

private lemma postSelAccept_fin3_values :
    postSelAccept ![0, 0, 0] = true ∧ postSelAccept ![0, 0, 1] = false ∧
    postSelAccept ![0, 1, 0] = false ∧ postSelAccept ![0, 1, 1] = true ∧
    postSelAccept ![1, 0, 0] = false ∧ postSelAccept ![1, 0, 1] = true ∧
    postSelAccept ![1, 1, 0] = true ∧ postSelAccept ![1, 1, 1] = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact acceptance probability of the 2-qubit post-selection protocol. -/
theorem postSelAcceptProb_eq (p₀ : ℝ) :
    postSelAcceptProb p₀ = (1 - p₀) ^ 3 + 3 * p₀ ^ 2 * (1 - p₀) := by
  rw [postSelAcceptProb_def, Finset.sum_filter, sum_fin3_zmod2]
  rcases postSelAccept_fin3_values with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases initDist_fin3_values p₀ with ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  rw [a1, a2, a3, a4, a5, a6, a7, a8, d1, d4, d6, d7]
  simp; ring

/-- Exact joint acceptance-and-error probability of the 2-qubit post-selection protocol. -/
theorem postSelErrProb_eq (p₀ : ℝ) :
    postSelErrProb p₀ = 2 * p₀ ^ 2 * (1 - p₀) := by
  rw [postSelErrProb_def, Finset.sum_filter, sum_fin3_zmod2]
  rcases postSelAccept_fin3_values with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases initDist_fin3_values p₀ with ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  rw [a1, a2, a3, a4, a5, a6, a7, a8]
  simp only [postSelOutput_apply, Matrix.cons_val_zero, Bool.false_eq_true, false_and, ↓reduceIte,
    true_and, zero_ne_one]
  rw [d6, d7]; ring

/-- Exact conditional output error probability of the 2-qubit post-selection protocol for
`p₀ < 1`. -/
theorem postSelCondErr_eq {p₀ : ℝ} (hp₀ : p₀ < 1) :
    postSelCondErr p₀ = 2 * p₀ ^ 2 / (1 - 2 * p₀ + 4 * p₀ ^ 2) := by
  rw [postSelCondErr_def, postSelErrProb_eq, postSelAcceptProb_eq]
  have h1p : 1 - p₀ ≠ 0 := sub_ne_zero.mpr hp₀.ne'
  have hq : 1 - 2 * p₀ + 4 * p₀ ^ 2 ≠ 0 := by nlinarith [sq_nonneg (1 - p₀), sq_nonneg p₀]
  have hfac : (1 - p₀) ^ 3 + 3 * p₀ ^ 2 * (1 - p₀) =
      (1 - p₀) * (1 - 2 * p₀ + 4 * p₀ ^ 2) := by ring
  rw [hfac]
  field_simp [h1p, hq]

/-- Noiseless output error probability of `circuit311` (explicit schedule):
`3 * p₀^2 - 2 * p₀^3`. -/
theorem pOut_circuit311_toNoisyOpsWith_perfect (p₀ : ℝ) :
    pOut {0} ((greedySchedule circuit311).toNoisyOpsWith [0, 1, 2]) p₀ 0 0 0 =
      3 * p₀ ^ 2 - 2 * p₀ ^ 3 := by
  rw [pOut_def, Finset.card_singleton, Nat.cast_one, div_one]
  simp_rw [evalNoisyOps_zero, opsPerm_toNoisyOpsWith, opsPerm_toNoisyOps,
    greedySchedule_toCircuit]
  have hcomp := Equiv.sum_comp (circuitPerm circuit311).symm
    (fun y ↦ initDist p₀ y * (outputErrorWeight {0} (circuitPerm circuit311 y) : ℝ))
  simp only [Equiv.apply_symm_apply] at hcomp
  rw [hcomp, sum_fin3_zmod2]
  have hwt : ∀ y : Fin 3 → ZMod 2,
      (outputErrorWeight {0} y : ℝ) = if y 0 = 0 then 0 else 1 := fun y ↦ by
    rw [outputErrorWeight_def, Finset.card_filter]; simp [Finset.sum_singleton]
  rcases circuit311_basis_states with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  rcases initDist_fin3_values p₀ with ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  simp_rw [hwt]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, d4, d6, d7, d8]
  simp only [Matrix.cons_val_zero, ↓reduceIte, one_ne_zero, mul_zero, mul_one, zero_add, add_zero]
  ring

/-- Noiseless output error probability of `(greedySchedule circuit311).toNoisyOps`. -/
theorem pOut_circuit311_perfect (p₀ : ℝ) :
    pOut {0} (greedySchedule circuit311).toNoisyOps p₀ 0 0 0 = 3 * p₀ ^ 2 - 2 * p₀ ^ 3 := by
  have hnd : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hmem : ∀ q : Fin 3, q ∈ ([0, 1, 2] : List (Fin 3)) := fun q ↦ by fin_cases q <;> decide
  rw [← pOut_toNoisyOpsWith hnd hmem]
  exact pOut_circuit311_toNoisyOpsWith_perfect p₀

/-- Yield comparison: for `0 < p₀ ≤ 1 / 2`, post-selection has acceptance probability strictly
less than `1`, whereas post-selection-free purification has unit total output mass. -/
theorem postSelAcceptProb_lt_one {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc 0 (1 / 2)) :
    postSelAcceptProb p₀ < 1 ∧
      ∑ x : Fin 3 → ZMod 2,
        evalNoisyOps (greedySchedule circuit311).toNoisyOps 0 0 0 (initDist p₀) x = 1 := by
  refine ⟨?_, sum_evalNoisyOps_initDist _ p₀ 0 0 0⟩
  rw [postSelAcceptProb_eq]
  have hdiff : 1 - ((1 - p₀) ^ 3 + 3 * p₀ ^ 2 * (1 - p₀)) =
      3 * p₀ * (1 - p₀) ^ 2 + p₀ ^ 3 := by ring
  have hpos : 0 < 3 * p₀ * (1 - p₀) ^ 2 + p₀ ^ 3 := by
    have h1p : 0 ≤ 1 - p₀ := by linarith [hp₀.2]
    nlinarith [hp₀.1, pow_pos hp₀.1 3, sq_nonneg (1 - p₀)]
  linarith

/-- For `0 < p₀ ≤ 1 / 8`, conditional post-selected error rate is strictly lower than the
noiseless `(3, 1, 1)` error rate `3 * p₀^2 - 2 * p₀^3`. -/
theorem postSelCondErr_lt_circuit311 {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc 0 (1 / 8)) :
    postSelCondErr p₀ < pOut {0} (greedySchedule circuit311).toNoisyOps p₀ 0 0 0 := by
  have hlt1 : p₀ < 1 := by linarith [hp₀.2]
  rw [postSelCondErr_eq hlt1, pOut_circuit311_perfect]
  have hq : 0 < 1 - 2 * p₀ + 4 * p₀ ^ 2 := by nlinarith [sq_nonneg (1 - p₀), sq_nonneg p₀]
  rw [div_lt_iff₀ hq]
  have hdiff : (3 * p₀ ^ 2 - 2 * p₀ ^ 3) * (1 - 2 * p₀ + 4 * p₀ ^ 2) - 2 * p₀ ^ 2 =
      p₀ ^ 2 * (1 - 2 * p₀) * (1 - 6 * p₀ + 4 * p₀ ^ 2) := by ring
  have hp2 : 0 < p₀ ^ 2 := sq_pos_of_pos hp₀.1
  have h12 : 0 < 1 - 2 * p₀ := by linarith [hp₀.2]
  have hq2 : 0 < 1 - 6 * p₀ + 4 * p₀ ^ 2 := by nlinarith [hp₀.1, hp₀.2, sq_nonneg p₀]
  have hpos : 0 < p₀ ^ 2 * (1 - 2 * p₀) * (1 - 6 * p₀ + 4 * p₀ ^ 2) :=
    mul_pos (mul_pos hp2 h12) hq2
  linarith

/-! ### Section 2: Worst-case leading error bound (`purification.tex:207`) -/

/-- Exact worst-case binomial-sum upper bound for any `(e, K)`-purification circuit with
noiseless gates (`p₀ ∈ [0, 1]`). -/
theorem pOut_worstCase_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) {e : ℕ} (hpur : IsPurificationPerm K e (opsPerm ops))
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) :
    pOut K ops p₀ 0 0 0 ≤
      ((Fintype.card ι).choose (e + 1) : ℝ) * p₀ ^ (e + 1) *
          (1 - p₀) ^ (Fintype.card ι - (e + 1)) +
        ∑ i ∈ Finset.Icc (e + 2) (Fintype.card ι),
          ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) := by
  rw [pOut_perfect_eq_sum_of_purification K ops hpur p₀]
  have hterm : ∀ i : ℕ,
      perfectCoeff K (opsPerm ops) i * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) ≤
        ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) := fun i ↦ by
    have hpow : 0 ≤ p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) :=
      mul_nonneg (pow_nonneg hp₀.1 _) (pow_nonneg (sub_nonneg.mpr hp₀.2) _)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (perfectCoeff_le_choose K (opsPerm ops) i)
      hpow
  have hle_sum : ∑ i ∈ Finset.Icc (e + 1) (Fintype.card ι),
        perfectCoeff K (opsPerm ops) i * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) ≤
      ∑ i ∈ Finset.Icc (e + 1) (Fintype.card ι),
        ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  refine hle_sum.trans_eq ?_
  by_cases hle : e + 1 ≤ Fintype.card ι
  · have hins : Finset.Icc (e + 1) (Fintype.card ι) =
        insert (e + 1) (Finset.Icc (e + 2) (Fintype.card ι)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : e + 1 ∉ Finset.Icc (e + 2) (Fintype.card ι) := by
      simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot]
  · have hlt : Fintype.card ι < e + 1 := Nat.lt_of_not_ge hle
    have h1 : Finset.Icc (e + 1) (Fintype.card ι) = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (e + 2) (Fintype.card ι) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Explicit `O(p₀^(e + 2))` worst-case bound for any `(e, K)`-purification circuit with
noiseless gates (`p₀ ∈ [0, 1]`). -/
theorem pOut_worstCase_O_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) {e : ℕ} (hpur : IsPurificationPerm K e (opsPerm ops))
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) :
    pOut K ops p₀ 0 0 0 ≤
      ((Fintype.card ι).choose (e + 1) : ℝ) * p₀ ^ (e + 1) +
        (2 ^ Fintype.card ι : ℝ) * p₀ ^ (e + 2) := by
  refine (pOut_worstCase_bound K ops hpur hp₀).trans ?_
  have h1p0 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀.2
  have h1p1 : 1 - p₀ ≤ 1 := by linarith [hp₀.1]
  have hlead : ((Fintype.card ι).choose (e + 1) : ℝ) * p₀ ^ (e + 1) *
        (1 - p₀) ^ (Fintype.card ι - (e + 1)) ≤
      ((Fintype.card ι).choose (e + 1) : ℝ) * p₀ ^ (e + 1) := by
    have hnonneg : 0 ≤ ((Fintype.card ι).choose (e + 1) : ℝ) * p₀ ^ (e + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀.1 _)
    simpa [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) hnonneg
  have htail_term : ∀ i ∈ Finset.Icc (e + 2) (Fintype.card ι),
      ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) ≤
        ((Fintype.card ι).choose i : ℝ) * p₀ ^ (e + 2) := fun i hi ↦ by
    have hi_ge : e + 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp_le : p₀ ^ i ≤ p₀ ^ (e + 2) := by
      have hpow : p₀ ^ (i - (e + 2)) ≤ 1 := pow_le_one₀ hp₀.1 hp₀.2
      calc p₀ ^ i = p₀ ^ (e + 2) * p₀ ^ (i - (e + 2)) := by
            rw [← pow_add, Nat.add_sub_cancel' hi_ge]
        _ ≤ p₀ ^ (e + 2) * 1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hp₀.1 _)
        _ = p₀ ^ (e + 2) := mul_one _
    have h1p_le : p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) ≤ p₀ ^ (e + 2) := by
      calc p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i)
          ≤ p₀ ^ i * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) (pow_nonneg hp₀.1 _)
        _ = p₀ ^ i := mul_one _
        _ ≤ p₀ ^ (e + 2) := hp_le
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1p_le (Nat.cast_nonneg _)
  have htail : ∑ i ∈ Finset.Icc (e + 2) (Fintype.card ι),
        ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) ≤
      (2 ^ Fintype.card ι : ℝ) * p₀ ^ (e + 2) := by
    calc ∑ i ∈ Finset.Icc (e + 2) (Fintype.card ι),
          ((Fintype.card ι).choose i : ℝ) * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i)
        ≤ ∑ i ∈ Finset.Icc (e + 2) (Fintype.card ι),
            ((Fintype.card ι).choose i : ℝ) * p₀ ^ (e + 2) :=
          Finset.sum_le_sum htail_term
      _ = (∑ i ∈ Finset.Icc (e + 2) (Fintype.card ι), ((Fintype.card ι).choose i : ℝ)) *
            p₀ ^ (e + 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ Finset.range (Fintype.card ι + 1), ((Fintype.card ι).choose i : ℝ)) *
            p₀ ^ (e + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀.1 _)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦
            Nat.cast_nonneg _)
          rw [Finset.mem_Icc] at hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)
      _ = (2 ^ Fintype.card ι : ℝ) * p₀ ^ (e + 2) := by
          norm_cast; rw [Nat.sum_range_choose]
  exact add_le_add hlead htail

/-! ### Section 3: Output-weight odd-symmetry (`purification.tex:736`) -/

/-- General odd-symmetry around `p₀ = 1 / 2` for noiseless gates: holds whenever bitwise input
complementation `x ↦ x + 1` complements the output error weight on `K`. -/
theorem pOut_symm_half_on {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι))
    (hsymm : ∀ x : ι → ZMod 2,
      (outputErrorWeight K (opsPerm ops (x + 1)) : ℝ) =
        (K.card : ℝ) - (outputErrorWeight K (opsPerm ops x) : ℝ))
    (p₀ : ℝ) :
    pOut K ops (1 - p₀) 0 0 0 = 1 - pOut K ops p₀ 0 0 0 := by
  have hcomp_one : ∀ (f : (ι → ZMod 2) → ℝ),
      (∑ x : ι → ZMod 2, f x) = ∑ x : ι → ZMod 2, f (x + 1) := fun f ↦
    (Equiv.sum_comp (Equiv.addRight (1 : ι → ZMod 2)) f).symm
  have hp_zero : ∀ q : ℝ, pOut K ops q 0 0 0 =
      (∑ y : ι → ZMod 2, initDist q y * (outputErrorWeight K (opsPerm ops y) : ℝ)) / K.card := by
    intro q; rw [pOut_def]; simp_rw [evalNoisyOps_zero]; congr 1
    rw [← Equiv.sum_comp (opsPerm ops).symm
      (fun y ↦ initDist q y * (outputErrorWeight K (opsPerm ops y) : ℝ))]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Equiv.apply_symm_apply]
  rw [hp_zero (1 - p₀), hp_zero p₀,
    hcomp_one (fun y ↦ initDist (1 - p₀) y * (outputErrorWeight K (opsPerm ops y) : ℝ))]
  have hterm : ∀ y : ι → ZMod 2,
      initDist (1 - p₀) (y + 1) * (outputErrorWeight K (opsPerm ops (y + 1)) : ℝ) =
        initDist p₀ y * (K.card : ℝ) -
          initDist p₀ y * (outputErrorWeight K (opsPerm ops y) : ℝ) := fun y ↦ by
    rw [initDist_one_sub, hsymm y, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_initDist_eq_one, one_mul]
  have hKpos : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hK).ne'
  field_simp [hKpos]

/-- Output-weight odd-symmetry derived from coordinatewise complementation on `K`. -/
theorem pOut_symm_half_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι))
    (hsymm : ∀ x : ι → ZMod 2, ∀ k ∈ K, opsPerm ops (x + 1) k = opsPerm ops x k + 1)
    (p₀ : ℝ) :
    pOut K ops (1 - p₀) 0 0 0 = 1 - pOut K ops p₀ 0 0 0 := by
  refine pOut_symm_half_on hK ops (fun x ↦ ?_) p₀
  rw [outputErrorWeight_def, outputErrorWeight_def]
  have hdisj : Disjoint (K.filter fun k ↦ opsPerm ops x k ≠ 0)
      (K.filter fun k ↦ opsPerm ops (x + 1) k ≠ 0) := by
    rw [Finset.disjoint_filter]; intro k hk h1 h2
    rw [hsymm x k hk] at h2
    rcases zmod2_cases (opsPerm ops x k) with hxk | hxk
    · exact h1 hxk
    · rw [hxk] at h2; exact h2 (by decide)
  have hunion : (K.filter fun k ↦ opsPerm ops x k ≠ 0) ∪
      (K.filter fun k ↦ opsPerm ops (x + 1) k ≠ 0) = K := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
    rw [hsymm x k hk]
    rcases zmod2_cases (opsPerm ops x k) with hxk | hxk
    · exact Or.inr ⟨hk, by rw [hxk]; decide⟩
    · exact Or.inl ⟨hk, by rw [hxk]; decide⟩
  have hnat : (K.filter fun k ↦ opsPerm ops x k ≠ 0).card +
      (K.filter fun k ↦ opsPerm ops (x + 1) k ≠ 0).card = K.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hreal : ((K.filter fun k ↦ opsPerm ops x k ≠ 0).card : ℝ) +
      ((K.filter fun k ↦ opsPerm ops (x + 1) k ≠ 0).card : ℝ) = (K.card : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma maj3_add_one (a b c : ZMod 2) :
    (a + 1) + ((b + 1) + (a + 1)) * ((c + 1) + (a + 1)) =
      a + (b + a) * (c + a) + 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Odd-symmetry about `p₀ = 1 / 2` for `circuit311`, `circuit511`, `circuit712`, and
`circuit913`. -/
theorem pOut_symm_half_composed_311 (p₀ : ℝ) :
    pOut {0} (greedySchedule circuit311).toNoisyOps (1 - p₀) 0 0 0 =
        1 - pOut {0} (greedySchedule circuit311).toNoisyOps p₀ 0 0 0 ∧
      pOut {0} (greedySchedule circuit511).toNoisyOps (1 - p₀) 0 0 0 =
        1 - pOut {0} (greedySchedule circuit511).toNoisyOps p₀ 0 0 0 ∧
      pOut {0} (greedySchedule circuit712).toNoisyOps (1 - p₀) 0 0 0 =
        1 - pOut {0} (greedySchedule circuit712).toNoisyOps p₀ 0 0 0 ∧
      pOut {0} (greedySchedule circuit913).toNoisyOps (1 - p₀) 0 0 0 =
        1 - pOut {0} (greedySchedule circuit913).toNoisyOps p₀ 0 0 0 := by
  have h311_perm : ∀ y : Fin 3 → ZMod 2,
      circuitPerm circuit311 (y + 1) 0 = circuitPerm circuit311 y 0 + 1 := fun y ↦ by
    simp only [circuitPerm_circuit311_apply, Matrix.cons_val_zero, Pi.add_apply, Pi.one_apply]
    exact maj3_add_one (y 0) (y 1) (y 2)
  have h311_coords : ∀ a b c : ZMod 2,
      circuitPerm circuit311 ![a + 1, b + 1, c + 1] 0 =
        circuitPerm circuit311 ![a, b, c] 0 + 1 := fun a b c ↦ by
    have ha : ![a + 1, b + 1, c + 1] = ![a, b, c] + 1 := by ext i; fin_cases i <;> rfl
    rw [ha]; exact h311_perm ![a, b, c]
  have h511_perm : ∀ x : Fin 5 → ZMod 2,
      circuitPerm circuit511 x 0 =
        circuitPerm circuit311 ![circuitPerm circuit311 ![x 0, x 1, x 2] 0, x 3, x 4] 0 := by
    intro x
    simp only [circuit511_def, circuitPerm_circuit311_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    simp [gatePerm_cnot_apply, gatePerm_toffoli_apply]
  have h712_perm : ∀ x : Fin 7 → ZMod 2,
      circuitPerm circuit712 x 0 =
        circuitPerm circuit311 ![circuitPerm circuit311 ![x 0, x 1, x 2] 0,
          circuitPerm circuit311 ![x 3, x 4, x 5] 0, x 6] 0 := by
    intro x
    simp only [circuit712_def, circuitPerm_circuit311_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    simp [gatePerm_cnot_apply, gatePerm_toffoli_apply]
  have h913_perm : ∀ x : Fin 9 → ZMod 2,
      circuitPerm circuit913 x 0 =
        circuitPerm circuit311 ![circuitPerm circuit311 ![x 0, x 1, x 2] 0,
          circuitPerm circuit311 ![x 3, x 4, x 5] 0,
          circuitPerm circuit311 ![x 6, x 7, x 8] 0] 0 := by
    intro x
    simp only [circuit913_def, circuitPerm_circuit311_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    simp [gatePerm_cnot_apply, gatePerm_toffoli_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine pOut_symm_half_of_mem ⟨0, Finset.mem_singleton_self 0⟩ _ (fun x k hk ↦ ?_) p₀
    rw [Finset.mem_singleton.mp hk, opsPerm_toNoisyOps, greedySchedule_toCircuit]
    exact h311_perm x
  · refine pOut_symm_half_of_mem ⟨0, Finset.mem_singleton_self 0⟩ _ (fun x k hk ↦ ?_) p₀
    rw [Finset.mem_singleton.mp hk, opsPerm_toNoisyOps, greedySchedule_toCircuit,
      h511_perm, h511_perm]
    simp only [Pi.add_apply, Pi.one_apply, h311_coords]
  · refine pOut_symm_half_of_mem ⟨0, Finset.mem_singleton_self 0⟩ _ (fun x k hk ↦ ?_) p₀
    rw [Finset.mem_singleton.mp hk, opsPerm_toNoisyOps, greedySchedule_toCircuit,
      h712_perm, h712_perm]
    simp only [Pi.add_apply, Pi.one_apply, h311_coords]
  · refine pOut_symm_half_of_mem ⟨0, Finset.mem_singleton_self 0⟩ _ (fun x k hk ↦ ?_) p₀
    rw [Finset.mem_singleton.mp hk, opsPerm_toNoisyOps, greedySchedule_toCircuit,
      h913_perm, h913_perm]
    simp only [Pi.add_apply, Pi.one_apply, h311_coords]

/-- At `p₀ = 1` with noiseless gates, `circuit311`, `circuit511`, `circuit712`, and `circuit913`
deterministically output `|1⟩` (`pOut = 1`). -/
theorem pOut_composed_311_one :
    pOut {0} (greedySchedule circuit311).toNoisyOps 1 0 0 0 = 1 ∧
      pOut {0} (greedySchedule circuit511).toNoisyOps 1 0 0 0 = 1 ∧
      pOut {0} (greedySchedule circuit712).toNoisyOps 1 0 0 0 = 1 ∧
      pOut {0} (greedySchedule circuit913).toNoisyOps 1 0 0 0 = 1 := by
  have h1 := pOut_symm_half_composed_311 0
  simp only [sub_zero, pOut_zero] at h1
  exact h1

/-- At `p₀ = 1` with noiseless gates, both `circuit741Legible` and `circuit741Scheduled`
deterministically output one `|0⟩` and three `|1⟩` states on `{0, 1, 2, 3}`, giving
`pOut = 3 / 4` (`purification.tex:742`). -/
theorem pOut_circuit741_one :
    pOut ({0, 1, 2, 3} : Finset (Fin 7)) (greedySchedule circuit741Legible).toNoisyOps 1 0 0 0 =
        3 / 4 ∧
      pOut ({0, 1, 2, 3} : Finset (Fin 7))
          (greedySchedule circuit741Scheduled).toNoisyOps 1 0 0 0 = 3 / 4 := by
  have hev : ∀ (circ : List (Gate (Fin 7))),
      pOut ({0, 1, 2, 3} : Finset (Fin 7)) (greedySchedule circ).toNoisyOps 1 0 0 0 =
        (outputErrorWeight ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circ 1) : ℝ) / 4 := by
    intro circ
    rw [pOut_one_perfect, opsPerm_toNoisyOps, greedySchedule_toCircuit]
    norm_num
  have hL : circuitPerm circuit741Legible 1 = ![1, 1, 1, 0, 0, 0, 0] := by
    ext i; simp only [circuit741Legible_def]; fin_cases i <;> decide
  have hS : circuitPerm circuit741Scheduled 1 = ![1, 1, 1, 0, 0, 0, 0] := by
    ext i; simp only [circuit741Scheduled_def]; fin_cases i <;> decide
  have hw : outputErrorWeight ({0, 1, 2, 3} : Finset (Fin 7)) ![1, 1, 1, 0, 0, 0, 0] = 3 := by
    rw [outputErrorWeight_def]; decide
  rw [hev, hev, hL, hS, hw]
  norm_num

/-! ### Section 4a: Lower threshold `θ` and discontinuity criterion (`purification.tex:812`) -/

/-- Lower threshold preparation error rate `θ(pI, pC, pT) := inf {p₀ ∈ [0, 1/2] | pOut = p₀}`
from `purification.tex:812`. -/
noncomputable def lowerThreshold {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) : ℝ :=
  sInf {p₀ ∈ Set.Icc 0 (1 / 2) | pOut K ops p₀ pI pC pT = p₀}

theorem lowerThreshold_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) :
    lowerThreshold K ops pI pC pT =
      sInf {p₀ ∈ Set.Icc 0 (1 / 2) | pOut K ops p₀ pI pC pT = p₀} := by rfl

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

/-- Continuity of `p₀ ↦ pOut K ops p₀ pI pC pT` on `ℝ`. -/
theorem continuous_pOut_p₀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) :
    Continuous (fun p₀ ↦ pOut K ops p₀ pI pC pT) := by
  have heq : (fun p₀ ↦ pOut K ops p₀ pI pC pT) = fun p₀ ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f *
          errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT :=
    funext fun p₀ ↦ pOut_basis_expansion K ops p₀ pI pC pT
  rw [heq]
  refine continuous_sum_finset _ fun f _ ↦ ?_
  simp only [errorBasisTerm_def]
  fun_prop

/-- Joint continuity of `pOut K ops` in `(p₀, pI, pC, pT)`. -/
theorem continuous_pOut {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ pOut K ops q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ pOut K ops q.1 q.2.1 q.2.2.1 q.2.2.2) = fun q ↦
      ∑ f ∈ errorIndexSet (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f *
          errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    funext fun q ↦ pOut_basis_expansion K ops q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [heq]
  refine continuous_sum_finset _ fun f _ ↦ ?_
  simp only [errorBasisTerm_def]
  fun_prop

/-- `pOut` stays in `[0, 1]` whenever all four error parameters lie in `[0, 1]`. -/
theorem pOut_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) {p₀ pI pC pT : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 1) (hpI : pI ∈ Set.Icc 0 1)
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    pOut K ops p₀ pI pC pT ∈ Set.Icc 0 1 := by
  rw [pOut_def]
  have hnonneg : 0 ≤ ∑ x : ι → ZMod 2,
      evalNoisyOps ops pI pC pT (initDist p₀) x * (outputErrorWeight K x : ℝ) :=
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg (evalNoisyOps_nonneg ops hpI hpC hpT (initDist_nonneg hp₀) x)
        (Nat.cast_nonneg _)
  refine ⟨div_nonneg hnonneg (Nat.cast_nonneg _), ?_⟩
  by_cases hK : K.card = 0
  · simp [hK]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
    calc ∑ x : ι → ZMod 2,
          evalNoisyOps ops pI pC pT (initDist p₀) x * (outputErrorWeight K x : ℝ)
        ≤ ∑ x : ι → ZMod 2, evalNoisyOps ops pI pC pT (initDist p₀) x * (K.card : ℝ) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (by exact_mod_cast outputErrorWeight_le_card K x)
              (evalNoisyOps_nonneg ops hpI hpC hpT (initDist_nonneg hp₀) x)
      _ = (∑ x : ι → ZMod 2, evalNoisyOps ops pI pC pT (initDist p₀) x) * (K.card : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (K.card : ℝ) := by rw [sum_evalNoisyOps_initDist, one_mul]

private lemma fixedPointSet_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι)) (pI pC pT : ℝ) :
    ({p₀ ∈ Set.Icc 0 (1 / 2) | pOut K ops p₀ pI pC pT = p₀} : Set ℝ).Nonempty :=
  ⟨1 / 2, ⟨by norm_num, le_rfl⟩, pOut_half hK ops pI pC pT⟩

private lemma fixedPointSet_isClosed {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) :
    IsClosed {p₀ ∈ Set.Icc 0 (1 / 2) | pOut K ops p₀ pI pC pT = p₀} := by
  have heq : {p₀ ∈ Set.Icc 0 (1 / 2) | pOut K ops p₀ pI pC pT = p₀} =
      Set.Icc 0 (1 / 2) ∩ {p₀ : ℝ | pOut K ops p₀ pI pC pT = p₀} := rfl
  rw [heq]
  exact isClosed_Icc.inter (isClosed_eq (continuous_pOut_p₀ K ops pI pC pT) continuous_id)

/-- When `K.Nonempty`, `lowerThreshold` attains the fixed-point equation `pOut = θ` and lies in
`[0, 1 / 2]`. -/
theorem lowerThreshold_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι)) (pI pC pT : ℝ) :
    lowerThreshold K ops pI pC pT ∈ Set.Icc 0 (1 / 2) ∧
      pOut K ops (lowerThreshold K ops pI pC pT) pI pC pT = lowerThreshold K ops pI pC pT :=
  (fixedPointSet_isClosed K ops pI pC pT).csInf_mem
    (fixedPointSet_nonempty hK ops pI pC pT) ⟨0, fun _ h ↦ h.1.1⟩

/-- `lowerThreshold` is at most any fixed point in `[0, 1 / 2]`. -/
theorem lowerThreshold_le {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) {p₀ pI pC pT : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 (1 / 2)) (hfix : pOut K ops p₀ pI pC pT = p₀) :
    lowerThreshold K ops pI pC pT ≤ p₀ :=
  csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hp₀, hfix⟩

/-- If `pOut K ops 0 pI pC pT > 0`, then no improvement occurs below `lowerThreshold`: every
`p₀ ∈ [0, θ)` satisfies `p₀ < pOut K ops p₀ pI pC pT`. -/
theorem lt_pOut_of_lt_lowerThreshold {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι)) {pI pC pT p₀ : ℝ}
    (h0 : 0 < pOut K ops 0 pI pC pT) (hp₀0 : 0 ≤ p₀)
    (hp₀_lt : p₀ < lowerThreshold K ops pI pC pT) :
    p₀ < pOut K ops p₀ pI pC pT := by
  have hmem := (lowerThreshold_mem hK ops pI pC pT).1
  have hp₀_half : p₀ ≤ 1 / 2 := hp₀_lt.le.trans hmem.2
  by_contra hle; push Not at hle
  have hcont : ContinuousOn (fun t ↦ pOut K ops t pI pC pT - t) (Set.Icc 0 p₀) :=
    ((continuous_pOut_p₀ K ops pI pC pT).sub continuous_id).continuousOn
  have hmem_ivt : (0 : ℝ) ∈ Set.Icc (pOut K ops p₀ pI pC pT - p₀)
      (pOut K ops 0 pI pC pT - 0) := ⟨sub_nonpos.mpr hle, by linarith⟩
  obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc' hp₀0 hcont hmem_ivt
  have hc_fix : pOut K ops c pI pC pT = c := sub_eq_zero.mp hceq
  have hle_c := lowerThreshold_le K ops ⟨hc.1, hc.2.trans hp₀_half⟩ hc_fix
  linarith [hc.2]

/-- General discontinuity criterion for `lowerThreshold`: if a continuous path `(pI, pC, pT)` on
`[a, b]` achieves `pOut ≤ p₀` at `a` for some `p₀ ≤ c < 1 / 2` (with `0 ≤ pOut(0)` at `a`),
stays strictly above `p` on `[c, 1 / 2)` throughout `[a, b]`, and stays strictly above `p` on
`[0, 1 / 2)` at `b`, then `lowerThreshold` is not continuous on `[a, b]`. -/
theorem not_continuousOn_lowerThreshold_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Finset ι} (hK : K.Nonempty) (ops : List (NoisyOp ι))
    {f : ℝ → ℝ × ℝ × ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : c < 1 / 2)
    (h0_nonneg : 0 ≤ pOut K ops 0 (f a).1 (f a).2.1 (f a).2.2)
    (h0_le : ∃ p₀ ∈ Set.Icc 0 c, pOut K ops p₀ (f a).1 (f a).2.1 (f a).2.2 ≤ p₀)
    (h1_gt : ∀ p ∈ Set.Ico 0 (1 / 2), p < pOut K ops p (f b).1 (f b).2.1 (f b).2.2)
    (hgap : ∀ t ∈ Set.Icc a b, ∀ p ∈ Set.Ico c (1 / 2),
      p < pOut K ops p (f t).1 (f t).2.1 (f t).2.2) :
    ¬ ContinuousOn (fun t ↦ lowerThreshold K ops (f t).1 (f t).2.1 (f t).2.2)
      (Set.Icc a b) := by
  intro hcont
  obtain ⟨p₀, hp₀, hp₀_le⟩ := h0_le
  have hθa_le : lowerThreshold K ops (f a).1 (f a).2.1 (f a).2.2 ≤ p₀ := by
    have hcont_p : ContinuousOn (fun p ↦ pOut K ops p (f a).1 (f a).2.1 (f a).2.2 - p)
        (Set.Icc 0 p₀) :=
      ((continuous_pOut_p₀ K ops _ _ _).sub continuous_id).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (pOut K ops p₀ (f a).1 (f a).2.1 (f a).2.2 - p₀)
        (pOut K ops 0 (f a).1 (f a).2.1 (f a).2.2 - 0) :=
      ⟨sub_nonpos.mpr hp₀_le, by linarith⟩
    obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' hp₀.1 hcont_p h0_mem
    have hr_le := lowerThreshold_le K ops ⟨hr.1, hr.2.trans (hp₀.2.trans hc.le)⟩
      (sub_eq_zero.mp hreq)
    exact hr_le.trans hr.2
  have hθb_eq : lowerThreshold K ops (f b).1 (f b).2.1 (f b).2.2 = 1 / 2 := by
    apply le_antisymm (lowerThreshold_mem hK ops _ _ _).1.2
    by_contra hlt; push Not at hlt
    have hm := lowerThreshold_mem hK ops (f b).1 (f b).2.1 (f b).2.2
    exact (h1_gt _ ⟨hm.1.1, hlt⟩).ne' hm.2
  have hmid : c ∈ Set.Icc (lowerThreshold K ops (f a).1 (f a).2.1 (f a).2.2)
      (lowerThreshold K ops (f b).1 (f b).2.1 (f b).2.2) :=
    ⟨hθa_le.trans hp₀.2, hθb_eq ▸ hc.le⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hab hcont hmid
  have hm := lowerThreshold_mem hK ops (f t).1 (f t).2.1 (f t).2.2
  have hlt := hgap t ht c ⟨le_rfl, hc⟩
  rw [← hteq] at hlt
  exact hlt.ne' hm.2

/-! ### Section 4b: Concrete `lowerThreshold` discontinuity on `(7, 4, 1)` -/

/-- `(7, 4, 1)` purification circuit `circuit741Legible` followed by idle rounds on output wires
`{0, 1, 2, 3}`. -/
def ops741WithIdle : List (NoisyOp (Fin 7)) :=
  circuit741Legible.map NoisyOp.gate ++ ([0, 1, 2, 3] : List (Fin 7)).map NoisyOp.idle

theorem ops741WithIdle_def :
    ops741WithIdle =
      circuit741Legible.map NoisyOp.gate ++
        ([0, 1, 2, 3] : List (Fin 7)).map NoisyOp.idle := by rfl

private lemma opsPerm_idle_list {ι : Type*} [DecidableEq ι] (qs : List ι) :
    opsPerm (qs.map NoisyOp.idle) = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

theorem ops741WithIdle_isPurification :
    IsPurificationPerm ({0, 1, 2, 3} : Finset (Fin 7)) 1 (opsPerm ops741WithIdle) := by
  rw [ops741WithIdle_def, opsPerm_append, opsPerm_idle_list, one_mul, opsPerm_map_gate]
  exact ((isNKEPurification_def _ _ _ _ _).mp circuit741Legible_isPurification).2

private lemma pOut_append_idles_of_no_idle {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (circ : List (Gate ι)) (L : List ι) (hnd : L.Nodup) (hset : L.toFinset = K)
    (p₀ pI : ℝ) :
    pOut K (circ.map NoisyOp.gate ++ L.map NoisyOp.idle) p₀ pI 0 0 =
      (1 - pI) * pOut K (circ.map NoisyOp.gate) p₀ 0 0 0 + pI / 2 := by
  have hgate_zero : ∀ (gs : List (Gate ι)) (μ : (ι → ZMod 2) → ℝ),
      evalNoisyOps (gs.map NoisyOp.gate) pI 0 0 μ =
        evalNoisyOps (gs.map NoisyOp.gate) 0 0 0 μ := by
    intro gs; induction gs with
    | nil => intro μ; simp only [List.map_nil, evalNoisyOps_nil]
    | cons g gs ih =>
      intro μ; simp only [List.map_cons, evalNoisyOps_cons]
      have hg : noisyOpStep (.gate g) pI 0 0 μ = noisyOpStep (.gate g) 0 0 0 μ := by
        cases g <;> simp [noisyOpStep_def]
      rw [hg, ih]
  have hwt_coord : ∀ (k : ι) (ν : (ι → ZMod 2) → ℝ) (q : ι),
      (∑ x : ι → ZMod 2, if x k ≠ 0 then noisyOpStep (.idle q) pI 0 0 ν x else 0) =
        if q = k then (1 - pI) * (∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0) +
          (pI / 2) * ∑ x : ι → ZMod 2, ν x
        else ∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0 := by
    intro k ν q
    have h1 : (1 : Equiv.Perm (ι → ZMod 2)).symm = 1 := rfl
    have hstep : ∀ x : ι → ZMod 2,
        noisyOpStep (.idle q) pI 0 0 ν x =
          (1 - pI / 2) * ν x + (pI / 2) * ν (x + Pi.single q 1) := fun x ↦ by
      rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_idle, NoisyOp.errorProb_idle,
        NoisyOp.perm_idle, h1]
      simp only [Equiv.Perm.one_apply, Finset.card_singleton, pow_one,
        sum_suppSub_singleton, add_zero]
      ring
    by_cases hqk : q = k
    · subst hqk; simp only [↓reduceIte]
      have hpart : (∑ x : ι → ZMod 2, if x q ≠ 0 then ν (x + Pi.single q 1) else 0) +
          (∑ x : ι → ZMod 2, if x q ≠ 0 then ν x else 0) = ∑ x : ι → ZMod 2, ν x := by
        have hcomp : ∑ x : ι → ZMod 2, (if x q ≠ 0 then ν (x + Pi.single q 1) else 0) =
            ∑ x : ι → ZMod 2, if x q = 0 then ν x else 0 := by
          rw [← Equiv.sum_comp (Equiv.addRight (Pi.single q (1 : ZMod 2)))
            (fun y ↦ if y q = 0 then ν y else 0)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
          rcases zmod2_cases (x q) with hxq | hxq <;>
            simp [hxq, show (1 + 1 : ZMod 2) = 0 by decide]
        rw [hcomp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : x q = 0 <;> simp [hx0]
      have hterm : ∀ x : ι → ZMod 2,
          (if x q ≠ 0 then noisyOpStep (.idle q) pI 0 0 ν x else 0) =
            (1 - pI / 2) * (if x q ≠ 0 then ν x else 0) +
              (pI / 2) * (if x q ≠ 0 then ν (x + Pi.single q 1) else 0) := fun x ↦ by
        split_ifs
        · exact hstep x
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpart' := congrArg (fun t : ℝ ↦ (pI / 2) * t) hpart
      linarith
    · simp only [hqk, ↓reduceIte]
      have hcomp : ∑ x : ι → ZMod 2, (if x k ≠ 0 then ν (x + Pi.single q 1) else 0) =
          ∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0 := by
        rw [← Equiv.sum_comp (Equiv.addRight (Pi.single q (1 : ZMod 2)))
          (fun y ↦ if y k ≠ 0 then ν y else 0)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Pi.single_eq_of_ne (Ne.symm hqk)]
      have hterm : ∀ x : ι → ZMod 2,
          (if x k ≠ 0 then noisyOpStep (.idle q) pI 0 0 ν x else 0) =
            (1 - pI / 2) * (if x k ≠ 0 then ν x else 0) +
              (pI / 2) * (if x k ≠ 0 then ν (x + Pi.single q 1) else 0) := fun x ↦ by
        split_ifs
        · exact hstep x
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcomp]
      ring
  have hfold : ∀ (M : List ι) (ν : (ι → ZMod 2) → ℝ), M.Nodup → (∑ x, ν x = 1) →
      ∀ k : ι,
        (∑ x : ι → ZMod 2,
          if x k ≠ 0 then evalNoisyOps (M.map NoisyOp.idle) pI 0 0 ν x else 0) =
        if k ∈ M then (1 - pI) * (∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0) + pI / 2
        else ∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0 := by
    intro M
    induction M with
    | nil => intro ν _ _ k; simp
    | cons q qs ih =>
      intro ν hnd' hsum k
      rw [List.nodup_cons] at hnd'
      simp only [List.map_cons, evalNoisyOps_cons]
      have hsum' : ∑ x : ι → ZMod 2, noisyOpStep (.idle q) pI 0 0 ν x = 1 := by
        rw [noisyOpStep_def, sum_depolarizeStep, hsum]
      rw [ih _ hnd'.2 hsum' k, hwt_coord k ν q]
      by_cases hkq : k = q
      · subst hkq; simp [hnd'.1, hsum]
      · simp [Ne.symm hkq, hkq]
  have hsum_wt : ∀ (ν : (ι → ZMod 2) → ℝ),
      (∑ x : ι → ZMod 2, ν x * (outputErrorWeight K x : ℝ)) =
        ∑ k ∈ K, ∑ x : ι → ZMod 2, if x k ≠ 0 then ν x else 0 := fun ν ↦ by
    have hwt : ∀ x : ι → ZMod 2,
        ν x * (outputErrorWeight K x : ℝ) = ∑ k ∈ K, if x k ≠ 0 then ν x else 0 := fun x ↦ by
      rw [outputErrorWeight_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hwt]; exact Finset.sum_comm
  rw [pOut_def, pOut_def, evalNoisyOps_append, hgate_zero, hsum_wt, hsum_wt]
  set μ₀ := evalNoisyOps (circ.map NoisyOp.gate) 0 0 0 (initDist p₀)
  have hsum_μ₀ : ∑ x : ι → ZMod 2, μ₀ x = 1 := by
    dsimp [μ₀]; exact sum_evalNoisyOps_initDist _ p₀ 0 0 0
  have hmemK : ∀ k ∈ K,
      (∑ x : ι → ZMod 2, if x k ≠ 0 then evalNoisyOps (L.map NoisyOp.idle) pI 0 0 μ₀ x else 0) =
        (1 - pI) * (∑ x : ι → ZMod 2, if x k ≠ 0 then μ₀ x else 0) + pI / 2 := by
    intro k hk
    rw [hfold L μ₀ hnd hsum_μ₀ k]
    have hkin : k ∈ L := List.mem_toFinset.mp (hset ▸ hk)
    simp [hkin]
  rw [Finset.sum_congr rfl hmemK, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  have hKc : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hK).ne'
  field_simp [hKc]

private def maskToVec7 (m : ℕ) : Fin 7 → ZMod 2 := fun i ↦ if m.testBit i.1 then 1 else 0

private def bitZMod2 (a : ZMod 2) : ℕ := if a = 0 then 0 else 1

private def vecToMask7 (x : Fin 7 → ZMod 2) : ℕ :=
  bitZMod2 (x 0) + 2 * (bitZMod2 (x 1) + 2 * (bitZMod2 (x 2) +
    2 * (bitZMod2 (x 3) + 2 * (bitZMod2 (x 4) + 2 * (bitZMod2 (x 5) + 2 * bitZMod2 (x 6))))))

private lemma bitZMod2_lt (a : ZMod 2) : bitZMod2 a < 2 := by
  dsimp [bitZMod2]; split_ifs <;> omega

private lemma vecToMask7_lt (x : Fin 7 → ZMod 2) : vecToMask7 x < 128 := by
  dsimp [vecToMask7]
  have h0 := bitZMod2_lt (x 0); have h1 := bitZMod2_lt (x 1)
  have h2 := bitZMod2_lt (x 2); have h3 := bitZMod2_lt (x 3)
  have h4 := bitZMod2_lt (x 4); have h5 := bitZMod2_lt (x 5)
  have h6 := bitZMod2_lt (x 6); omega

private lemma bitZMod2_maskToVec7 (m : ℕ) (i : Fin 7) :
    bitZMod2 (maskToVec7 m i) = if m.testBit i.1 then 1 else 0 := by
  dsimp [bitZMod2, maskToVec7]
  cases m.testBit i.1 <;> decide

private lemma testBit_zero_eq_mod (m : ℕ) : (if m.testBit 0 then 1 else 0) = m % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]

private lemma vecToMask7_maskToVec7 {m : ℕ} (hm : m < 128) : vecToMask7 (maskToVec7 m) = m := by
  dsimp [vecToMask7]
  rw [bitZMod2_maskToVec7 m 0, bitZMod2_maskToVec7 m 1, bitZMod2_maskToVec7 m 2,
    bitZMod2_maskToVec7 m 3, bitZMod2_maskToVec7 m 4, bitZMod2_maskToVec7 m 5,
    bitZMod2_maskToVec7 m 6]
  change (if m.testBit 0 then 1 else 0) + 2 * ((if m.testBit 1 then 1 else 0) +
    2 * ((if m.testBit 2 then 1 else 0) + 2 * ((if m.testBit 3 then 1 else 0) +
      2 * ((if m.testBit 4 then 1 else 0) + 2 * ((if m.testBit 5 then 1 else 0) +
        2 * (if m.testBit 6 then 1 else 0)))))) = m
  simp only [← Nat.testBit_div_two]
  rw [testBit_zero_eq_mod, testBit_zero_eq_mod, testBit_zero_eq_mod, testBit_zero_eq_mod,
    testBit_zero_eq_mod, testBit_zero_eq_mod, testBit_zero_eq_mod]
  omega

private lemma testBit_add_two_mul_zero {a b : ℕ} (ha : a < 2) :
    (a + 2 * b).testBit 0 = decide (a = 1) := by
  rw [Nat.testBit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma testBit_add_two_mul_succ {a b k : ℕ} (ha : a < 2) :
    (a + 2 * b).testBit (k + 1) = b.testBit k := by
  rw [← Nat.testBit_div_two, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, zero_add]

private lemma maskToVec7_vecToMask7 (x : Fin 7 → ZMod 2) : maskToVec7 (vecToMask7 x) = x := by
  ext i
  have hlt : ∀ j : Fin 7, bitZMod2 (x j) < 2 := fun j ↦ bitZMod2_lt (x j)
  have hbit : ∀ a : ZMod 2, (if bitZMod2 a = 1 then (1 : ZMod 2) else 0) = a := fun a ↦ by
    rcases zmod2_cases a with rfl | rfl <;> decide
  have hbit6 : ∀ a : ZMod 2, (if bitZMod2 a % 2 = 1 then (1 : ZMod 2) else 0) = a := fun a ↦ by
    rcases zmod2_cases a with rfl | rfl <;> decide
  dsimp [maskToVec7, vecToMask7]
  fin_cases i
  · simp [testBit_add_two_mul_zero (hlt 0), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_zero (hlt 1), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_succ (hlt 1),
      testBit_add_two_mul_zero (hlt 2), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_succ (hlt 1),
      testBit_add_two_mul_succ (hlt 2), testBit_add_two_mul_zero (hlt 3), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_succ (hlt 1),
      testBit_add_two_mul_succ (hlt 2), testBit_add_two_mul_succ (hlt 3),
      testBit_add_two_mul_zero (hlt 4), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_succ (hlt 1),
      testBit_add_two_mul_succ (hlt 2), testBit_add_two_mul_succ (hlt 3),
      testBit_add_two_mul_succ (hlt 4), testBit_add_two_mul_zero (hlt 5), hbit]
  · simp [testBit_add_two_mul_succ (hlt 0), testBit_add_two_mul_succ (hlt 1),
      testBit_add_two_mul_succ (hlt 2), testBit_add_two_mul_succ (hlt 3),
      testBit_add_two_mul_succ (hlt 4), testBit_add_two_mul_succ (hlt 5), Nat.testBit_zero, hbit6]

private def mask7Equiv : Fin 128 ≃ (Fin 7 → ZMod 2) where
  toFun m := maskToVec7 m.1
  invFun x := ⟨vecToMask7 x, vecToMask7_lt x⟩
  left_inv m := Fin.ext (vecToMask7_maskToVec7 m.2)
  right_inv x := maskToVec7_vecToMask7 x

private def stepMask7 (m : ℕ) : Gate (Fin 7) → ℕ
  | .cnot c t _ => if m.testBit c.1 then m ^^^ (1 <<< t.1) else m
  | .toffoli c₁ c₂ t _ _ _ =>
      if m.testBit c₁.1 && m.testBit c₂.1 then m ^^^ (1 <<< t.1) else m

private def runMask7 (circ : List (Gate (Fin 7))) (m : ℕ) : ℕ := circ.foldl stepMask7 m

private lemma maskToVec7_xor_shift (m t : ℕ) :
    maskToVec7 (m ^^^ (1 <<< t)) =
      fun i ↦ if i.1 = t then maskToVec7 m i + 1 else maskToVec7 m i := by
  ext i
  have htb : (1 <<< t).testBit i.1 = decide (t = i.1) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hi : i.1 = t
  · simp only [maskToVec7, Nat.testBit_xor, hi, ↓reduceIte]
    have htb' : (1 <<< t).testBit t = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; exact decide_eq_true rfl
    rw [htb']
    cases m.testBit t <;> decide
  · have hne : t ≠ i.1 := fun h ↦ hi h.symm
    simp only [maskToVec7, Nat.testBit_xor, hi, ↓reduceIte]
    rw [htb, decide_eq_false hne]
    cases m.testBit i.1 <;> simp

private lemma maskToVec7_stepMask7 (m : ℕ) (g : Gate (Fin 7)) :
    maskToVec7 (stepMask7 m g) = gatePerm g (maskToVec7 m) := by
  cases g with
  | cnot c t hct =>
    ext i; dsimp [stepMask7]
    by_cases hc : m.testBit c.1 = true
    · simp only [hc, ↓reduceIte, maskToVec7_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec7, hc]
      · simp [Fin.val_ne_of_ne hi, Function.update_of_ne hi]
    · have hcf : m.testBit c.1 = false := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp [maskToVec7, hcf]
      · simp [Function.update_of_ne hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    ext i; dsimp [stepMask7]
    by_cases hc : (m.testBit c₁.1 && m.testBit c₂.1) = true
    · obtain ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp hc
      simp only [hc, ↓reduceIte, maskToVec7_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec7, hc₁, hc₂]
      · simp [Fin.val_ne_of_ne hi, Function.update_of_ne hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp only [maskToVec7]
        cases h1 : m.testBit c₁.1 <;> cases h2 : m.testBit c₂.1 <;> simp_all
      · simp [Function.update_of_ne hi]

private lemma maskToVec7_runMask7 (circ : List (Gate (Fin 7))) (m : ℕ) :
    maskToVec7 (runMask7 circ m) = circuitPerm circ (maskToVec7 m) := by
  induction circ generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [runMask7, List.foldl_cons, circuitPerm_cons_apply]
    rw [← runMask7, ih, maskToVec7_stepMask7]

private def popCount7 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0)

private def outWeight4 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0)

private lemma maskToVec7_bit_ite (m : ℕ) (j : Fin 7) :
    (if maskToVec7 m j ≠ 0 then 1 else 0) = if m.testBit j.1 then 1 else 0 := by
  dsimp [maskToVec7]; by_cases h : m.testBit j.1 = true <;> simp [h]

private lemma hammingNorm_maskToVec7 (m : ℕ) : hammingNorm (maskToVec7 m) = popCount7 m := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_seven]
  rw [maskToVec7_bit_ite m 0, maskToVec7_bit_ite m 1, maskToVec7_bit_ite m 2,
    maskToVec7_bit_ite m 3, maskToVec7_bit_ite m 4, maskToVec7_bit_ite m 5,
    maskToVec7_bit_ite m 6]
  rfl

private lemma outputErrorWeight_maskToVec7 (m : ℕ) :
    outputErrorWeight ({0, 1, 2, 3} : Finset (Fin 7)) (maskToVec7 m) = outWeight4 m := by
  rw [outputErrorWeight_def, Finset.card_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [maskToVec7_bit_ite m 0, maskToVec7_bit_ite m 1, maskToVec7_bit_ite m 2,
    maskToVec7_bit_ite m 3]
  dsimp [outWeight4]; ring

private def sum16 (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  f k + f (k + 1) + f (k + 2) + f (k + 3) + f (k + 4) + f (k + 5) + f (k + 6) + f (k + 7) +
  f (k + 8) + f (k + 9) + f (k + 10) + f (k + 11) + f (k + 12) + f (k + 13) + f (k + 14) +
  f (k + 15)

private def sum128 (f : ℕ → ℕ) : ℕ :=
  sum16 f 0 + sum16 f 16 + sum16 f 32 + sum16 f 48 +
  sum16 f 64 + sum16 f 80 + sum16 f 96 + sum16 f 112

private lemma sum_range_16 (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range 16, f (k + i) = sum16 f k := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero, sum16]

private lemma sum_range_128_eq (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range 128, f m = sum128 f := by
  have hs : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 16), f m =
      (∑ m ∈ Finset.range n, f m) + sum16 f n := fun n ↦ by
    rw [Finset.sum_range_add, sum_range_16]
  rw [show (128 : ℕ) = 112 + 16 by rfl, hs 112,
    show (112 : ℕ) = 96 + 16 by rfl, hs 96,
    show (96 : ℕ) = 80 + 16 by rfl, hs 80,
    show (80 : ℕ) = 64 + 16 by rfl, hs 64,
    show (64 : ℕ) = 48 + 16 by rfl, hs 48,
    show (48 : ℕ) = 32 + 16 by rfl, hs 32,
    show (32 : ℕ) = 16 + 16 by rfl, hs 16,
    show (16 : ℕ) = 0 + 16 by rfl, hs 0,
    Finset.range_zero, Finset.sum_empty, zero_add]
  rfl

private lemma perfectCoeff_741_eq (i : ℕ) :
    perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) i =
      (sum128 (fun m ↦ if popCount7 m = i then
          outWeight4 (runMask7 circuit741Legible m) else 0) : ℝ) / 4 := by
  rw [perfectCoeff_def, Finset.sum_filter]
  have hcomp := Equiv.sum_comp mask7Equiv.symm (fun m : Fin 128 ↦
    if popCount7 m.1 = i then (outWeight4 (runMask7 circuit741Legible m.1) : ℝ) else 0)
  have heq_fun : ∀ x : Fin 7 → ZMod 2,
      (if popCount7 (mask7Equiv.symm x).1 = i then
        (outWeight4 (runMask7 circuit741Legible (mask7Equiv.symm x).1) : ℝ) else 0) =
      (if hammingNorm x = i then
        (outputErrorWeight ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible x) : ℝ)
      else 0) := fun x ↦ by
    have hx : maskToVec7 (mask7Equiv.symm x).1 = x := mask7Equiv.apply_symm_apply x
    rw [← hammingNorm_maskToVec7 (mask7Equiv.symm x).1, hx,
      ← outputErrorWeight_maskToVec7 (runMask7 circuit741Legible (mask7Equiv.symm x).1),
      maskToVec7_runMask7, hx]
  simp_rw [heq_fun] at hcomp
  rw [hcomp, Fin.sum_univ_eq_sum_range (fun m ↦
    if popCount7 m = i then (outWeight4 (runMask7 circuit741Legible m) : ℝ) else 0),
    ← sum_range_128_eq, Nat.cast_sum]
  norm_num

/-- Closed-form noiseless output error polynomial of `circuit741Legible`. -/
theorem pOut_circuit741Legible_perfect (p₀ : ℝ) :
    pOut ({0, 1, 2, 3} : Finset (Fin 7)) (circuit741Legible.map NoisyOp.gate) p₀ 0 0 0 =
      4 * p₀ ^ 6 - 14 * p₀ ^ 5 + 21 * p₀ ^ 4 - 17 * p₀ ^ 3 + 27 / 4 * p₀ ^ 2 := by
  rw [pOut_perfect_eq_sum_of_purification _ _ (by
      rw [opsPerm_map_gate]
      exact ((isNKEPurification_def _ _ _ _ _).mp circuit741Legible_isPurification).2) p₀]
  simp only [Fintype.card_fin, opsPerm_map_gate]
  rw [show Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc2 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 2 =
      27 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 27 by decide]; norm_num
  have hc3 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 3 =
      67 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 67 by decide]; norm_num
  have hc4 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 4 =
      82 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 82 by decide]; norm_num
  have hc5 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 5 =
      58 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 58 by decide]; norm_num
  have hc6 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 6 =
      19 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 19 by decide]; norm_num
  have hc7 : perfectCoeff ({0, 1, 2, 3} : Finset (Fin 7)) (circuitPerm circuit741Legible) 7 =
      3 / 4 := by rw [perfectCoeff_741_eq, show sum128 _ = 3 by decide]; norm_num
  rw [hc2, hc3, hc4, hc5, hc6, hc7]
  norm_num; ring

/-- Concrete discontinuity witness (`purification.tex:814, 842`): `lowerThreshold` for the
`(7, 4, 1)` circuit `ops741WithIdle` is not continuous in `pI` on `[0, 1]`. -/
theorem not_continuousOn_lowerThreshold_ops741WithIdle :
    ¬ ContinuousOn (fun pI ↦ lowerThreshold ({0, 1, 2, 3} : Finset (Fin 7)) ops741WithIdle pI 0 0)
      (Set.Icc 0 1) := by
  have hK : ({0, 1, 2, 3} : Finset (Fin 7)).Nonempty := ⟨0, by decide⟩
  have heq : ∀ p₀ pI : ℝ,
      pOut ({0, 1, 2, 3} : Finset (Fin 7)) ops741WithIdle p₀ pI 0 0 =
        (1 - pI) * (4 * p₀ ^ 6 - 14 * p₀ ^ 5 + 21 * p₀ ^ 4 - 17 * p₀ ^ 3 + 27 / 4 * p₀ ^ 2) +
          pI / 2 := fun p₀ pI ↦ by
    rw [ops741WithIdle_def, pOut_append_idles_of_no_idle hK _ _ (by decide) (by decide),
      pOut_circuit741Legible_perfect]
  refine not_continuousOn_lowerThreshold_of_gap hK ops741WithIdle
    (f := fun pI ↦ (pI, 0, 0)) zero_le_one (by norm_num : (2 / 5 : ℝ) < 1 / 2) ?_ ?_ ?_ ?_
  · rw [heq 0 0]; norm_num
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [heq (1 / 4) 0]; norm_num
  · intro p hp
    rw [heq p 1]
    linarith [hp.2]
  · intro t ht p hp
    rw [heq p t]
    have hp741 : p < 4 * p ^ 6 - 14 * p ^ 5 + 21 * p ^ 4 - 17 * p ^ 3 + 27 / 4 * p ^ 2 := by
      set u := 10 * (1 / 2 - p)
      set v := 10 * (p - 2 / 5)
      have hu : 0 < u := by dsimp [u]; linarith [hp.2]
      have hv : 0 ≤ v := by dsimp [v]; linarith [hp.1]
      have huv : u + v = 1 := by dsimp [u, v]; ring
      have hp_eq : p = 2 / 5 * u + 1 / 2 * v := by dsimp [u, v]; linarith
      have hbern : -(8 * p ^ 4 - 24 * p ^ 3 + 30 * p ^ 2 - 19 * p + 4) =
          82 * u ^ 4 / 625 + 243 * u ^ 3 * v / 250 + 51 * u ^ 2 * v ^ 2 / 25 +
            17 * u * v ^ 3 / 10 + v ^ 4 / 2 := by
        rw [hp_eq]
        calc -(8 * (2 / 5 * u + 1 / 2 * v) ^ 4 - 24 * (2 / 5 * u + 1 / 2 * v) ^ 3 +
              30 * (2 / 5 * u + 1 / 2 * v) ^ 2 - 19 * (2 / 5 * u + 1 / 2 * v) + 4)
            = -(8 * (2 / 5 * u + 1 / 2 * v) ^ 4 - 24 * (2 / 5 * u + 1 / 2 * v) ^ 3 * (u + v) +
                30 * (2 / 5 * u + 1 / 2 * v) ^ 2 * (u + v) ^ 2 -
                19 * (2 / 5 * u + 1 / 2 * v) * (u + v) ^ 3 + 4 * (u + v) ^ 4) := by
              rw [huv]; ring
          _ = 82 * u ^ 4 / 625 + 243 * u ^ 3 * v / 250 + 51 * u ^ 2 * v ^ 2 / 25 +
                17 * u * v ^ 3 / 10 + v ^ 4 / 2 := by ring
      have hpos_bern : 0 < -(8 * p ^ 4 - 24 * p ^ 3 + 30 * p ^ 2 - 19 * p + 4) := by
        rw [hbern]; positivity
      have hp_pos : 0 < p := by linarith [hp.1]
      have h12_pos : 0 < 1 - 2 * p := by linarith [hp.2]
      have hfac : 4 * p ^ 6 - 14 * p ^ 5 + 21 * p ^ 4 - 17 * p ^ 3 + 27 / 4 * p ^ 2 - p =
          p * (1 - 2 * p) * (-(8 * p ^ 4 - 24 * p ^ 3 + 30 * p ^ 2 - 19 * p + 4)) / 4 := by
        ring
      have hpos : 0 < p * (1 - 2 * p) *
          (-(8 * p ^ 4 - 24 * p ^ 3 + 30 * p ^ 2 - 19 * p + 4)) / 4 :=
        div_pos (mul_pos (mul_pos hp_pos h12_pos) hpos_bern) (by norm_num)
      linarith
    have hdiff : (1 - t) * (4 * p ^ 6 - 14 * p ^ 5 + 21 * p ^ 4 - 17 * p ^ 3 + 27 / 4 * p ^ 2) +
          t / 2 - p =
        (1 - t) * (4 * p ^ 6 - 14 * p ^ 5 + 21 * p ^ 4 - 17 * p ^ 3 + 27 / 4 * p ^ 2 - p) +
          t * (1 / 2 - p) := by ring
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · linarith [hp.2]
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      nlinarith [ht.1, hp.2]

theorem not_continuous_lowerThreshold_ops741WithIdle :
    ¬ Continuous
      (fun pI ↦ lowerThreshold ({0, 1, 2, 3} : Finset (Fin 7)) ops741WithIdle pI 0 0) :=
  fun hc ↦ not_continuousOn_lowerThreshold_ops741WithIdle hc.continuousOn

end Papers.arxiv_2209_05391
