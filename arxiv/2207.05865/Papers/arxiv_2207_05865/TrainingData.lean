module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.Gadgets
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Training Data and `odd-k`-Forrelation Parity Analysis

This module formalizes:
1. The even-`n` `4(n/2) - 1`-function SWAP–Hadamard padding (`main.tex:587-596`), proving exact
   `Φ`-preservation (`evenQubitOddKPad_phi`).
2. The complete analysis of the odd-`n`, even-`k` ancilla construction (`main.tex:584, 587, 597`):
   exact `1 / √2` attenuation (`ancillaOddKPad_phi`), a concrete `n = 3, k = 4` counterexample
   leaving `Π_+` (`oddN_evenK_ancilla_counterexample`), and structural impossibility via
   irrationality of `√2` (`forrelation_odd_n_even_k_ne_odd_k`).
3. Explicit positive (`|Φ(x⁺)⟩ = |0^n⟩`) and negative (`|Φ(x⁻_j)⟩ = |e_j⟩`) restricted
   `odd-k`-Forrelation training samples for all `n ≥ 3` and odd `k ≥ 3` (`main.tex:319-329`), plus
   the `3 × 3` multi-hot example (`main.tex:277`).

## Main definitions

* `pairwiseGadgetFuncs`, `pairwiseSwapUnitary`, `evenQubitOddKPad`: even-`n` pairwise gadget.
* `liftToAncilla`, `ancillaOddKPad`, `oddNEvenKCounterexample`: odd-`n` ancilla lift and witness.
* `posTrainingSample`, `basisBit`, `negTrainingSample`, `exampleMultiHot3x3`: training samples.

## Main results

* `evenQubitOddKPad_phi`: exact `Φ`-preservation for even `n = 2m` (`m ≥ 1`).
* `ancillaOddKPad_phi`, `oddN_evenK_ancilla_counterexample`,
  `forrelation_odd_n_even_k_ne_odd_k`: odd-`n`, even-`k` discrepancy and impossibility.
* `posTrainingSample_unitary_eq_one`, `posTrainingSample_featureState`,
  `posTrainingSample_mem_yes`, `negTrainingSample_featureState`, `negTrainingSample_mem_no`,
  `negTrainingSample_inner_eq_zero`.
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum Cslib.Complexity Finset Matrix

/-! ### Even-`n` SWAP–Hadamard gadget padding (`main.tex:587-596`) -/

/-- The `4m` pattern of gadget functions (`3` copies of `CZ_{2r, 2r+1}` followed by constant `+1`
per pair `r < m`) on `2m` qubits (`main.tex:587-596`). -/
def pairwiseGadgetFuncs (m : ℕ) : Fin (4 * m) → (Fin (2 * m) → Bool) → ℝ :=
  fun idx =>
    if idx.1 % 4 = 3 then
      fun _ => 1
    else
      monomialBoolFun (rowOfFinset
        {⟨2 * (idx.1 / 4), by omega⟩, ⟨2 * (idx.1 / 4) + 1, by omega⟩})

theorem pairwiseGadgetFuncs_isSignValued (m : ℕ) (idx : Fin (4 * m)) :
    IsSignValued (pairwiseGadgetFuncs m idx) := by
  unfold pairwiseGadgetFuncs
  split_ifs
  · exact isSignValued_const_one
  · exact monomialBoolFun_isSignValued _

/-- Product of pairwise `SWAP_{2j, 2j+1}` for `j < r` on `2m` qubits. -/
noncomputable def pairwiseSwapPrefix (m : ℕ) :
    (r : ℕ) → r ≤ m → unitaryGroup (Fin (2 * m) → Bool) ℂ
  | 0, _ => 1
  | r + 1, _ =>
      swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
        pairwiseSwapPrefix m r (by omega)

/-- Product of all `m` disjoint `SWAP_{2j, 2j+1}` gates on `2m` qubits. -/
noncomputable def pairwiseSwapUnitary (m : ℕ) : unitaryGroup (Fin (2 * m) → Bool) ℂ :=
  pairwiseSwapPrefix m m le_rfl

private noncomputable def swapHadamardPrefix (m : ℕ) :
    (r : ℕ) → r ≤ m → unitaryGroup (Fin (2 * m) → Bool) ℂ
  | 0, _ => 1
  | r + 1, _ =>
      swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
        singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
        singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩ *
        swapHadamardPrefix m r (by omega)

private noncomputable def hadamardPrefix (m : ℕ) :
    (r : ℕ) → r ≤ m → unitaryGroup (Fin (2 * m) → Bool) ℂ
  | 0, _ => 1
  | r + 1, _ =>
      singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
        singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩ *
        hadamardPrefix m r (by omega)

private theorem pairwiseSwapPrefix_comm_singleHadamard {m : ℕ} (r : ℕ) (hr : r ≤ m)
    (l : Fin (2 * m)) (hl : 2 * r ≤ l.1) :
    pairwiseSwapPrefix m r hr * singleHadamard (2 * m) l =
      singleHadamard (2 * m) l * pairwiseSwapPrefix m r hr := by
  induction r with
  | zero => simp [pairwiseSwapPrefix]
  | succ r ih =>
    simp only [pairwiseSwapPrefix, mul_assoc]
    have hli : l ≠ ⟨2 * r, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hlj : l ≠ ⟨2 * r + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [ih (by omega) (by omega), ← mul_assoc, swapUnitary_comm_singleHadamard hli hlj, mul_assoc]

private theorem swapHadamardPrefix_eq (m : ℕ) (r : ℕ) (hr : r ≤ m) :
    swapHadamardPrefix m r hr = pairwiseSwapPrefix m r hr * hadamardPrefix m r hr := by
  induction r with
  | zero => simp [swapHadamardPrefix, pairwiseSwapPrefix, hadamardPrefix]
  | succ r ih =>
    simp only [swapHadamardPrefix, pairwiseSwapPrefix, hadamardPrefix, ih (by omega)]
    have h1 :=
      pairwiseSwapPrefix_comm_singleHadamard (m := m) r (by omega) ⟨2 * r, by omega⟩ le_rfl
    have h2 :=
      pairwiseSwapPrefix_comm_singleHadamard (m := m) r (by omega) ⟨2 * r + 1, by omega⟩
        (Nat.le_succ (2 * r))
    calc
      swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
          singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
          singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩ *
          (pairwiseSwapPrefix m r (by omega) * hadamardPrefix m r (by omega))
          = swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
              (singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
                (singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩ *
                  pairwiseSwapPrefix m r (by omega))) *
              hadamardPrefix m r (by omega) := by simp [mul_assoc]
      _ = swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
            (singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
              (pairwiseSwapPrefix m r (by omega) *
                singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩)) *
            hadamardPrefix m r (by omega) := by rw [← h2]
      _ = swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
            ((singleHadamard (2 * m) ⟨2 * r, by omega⟩ * pairwiseSwapPrefix m r (by omega)) *
              singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩) *
            hadamardPrefix m r (by omega) := by simp [mul_assoc]
      _ = swapUnitary (2 * m) ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ *
            ((pairwiseSwapPrefix m r (by omega) * singleHadamard (2 * m) ⟨2 * r, by omega⟩) *
              singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩) *
            hadamardPrefix m r (by omega) := by rw [← h1]
      _ = _ := by simp [mul_assoc]

private theorem hadamardPrefix_eq_hadamardRange (m : ℕ) (r : ℕ) (hr : r ≤ m) :
    hadamardPrefix m r hr = hadamardRange (2 * m) (2 * r) (by omega) := by
  induction r with
  | zero => simp [hadamardPrefix, hadamardRange_zero]
  | succ r ih =>
    have hstep :
        hadamardRange (2 * m) (2 * (r + 1)) (by omega) =
          singleHadamard (2 * m) ⟨2 * r + 1, by omega⟩ *
            (singleHadamard (2 * m) ⟨2 * r, by omega⟩ *
              hadamardRange (2 * m) (2 * r) (by omega)) := by
      have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      change hadamardRange (2 * m) ((2 * r + 1) + 1) (by omega) = _
      rw [hadamardRange_succ, hadamardRange_succ]
    rw [hadamardPrefix, ih (by omega), hstep, ← mul_assoc,
      singleHadamard_comm (2 * m) (by intro h; simp [Fin.ext_iff] at h)]

private theorem star_pairwiseSwapPrefix_eval_zeroBits (m : ℕ) (r : ℕ) (hr : r ≤ m) :
    unitaryEquiv (star (pairwiseSwapPrefix m r hr)) (ket (zeroBits (2 * m))) =
      ket (zeroBits (2 * m)) := by
  induction r with
  | zero => simp [pairwiseSwapPrefix]
  | succ r ih =>
    rw [pairwiseSwapPrefix, star_mul, unitaryEquiv_mul, star_swapUnitary, swapUnitary_eval_ket,
      wireSwapPerm_zeroBits]
    exact ih (by omega)

private theorem forrelationUnitary_pairwiseGadget_prefix (m : ℕ) :
    ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m),
      forrelationUnitary (fun i : Fin (4 * r - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
          (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) =
        swapHadamardPrefix m r hrm
  | 0, hr1, _ => absurd hr1 (by omega)
  | 1, _, hrm => by
    have hcast :
        forrelationUnitary (fun i : Fin (4 * 1 - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
            (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) =
          forrelationUnitary (fun i : Fin 3 => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
            (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) :=
      forrelationUnitary_congr_len rfl _ _ _ _ (fun _ => rfl)
    rw [hcast, swapHadamardPrefix, swapHadamardPrefix, mul_one]
    rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
      forrelationUnitary_zero]
    have hd : ∀ (t : ℕ) (ht : t < 3),
        diagPhaseUnitary (pairwiseGadgetFuncs m ⟨t, by omega⟩)
          (pairwiseGadgetFuncs_isSignValued m ⟨t, by omega⟩) =
          diagCZ (2 * m) ⟨0, by omega⟩ ⟨1, by omega⟩ := fun t ht => by
      have hf : pairwiseGadgetFuncs m ⟨t, by omega⟩ =
          monomialBoolFun (rowOfFinset {⟨0, by omega⟩, ⟨1, by omega⟩}) := by
        have hmod : t % 4 ≠ 3 := by omega
        have hdiv : t / 4 = 0 := by omega
        simp [pairwiseGadgetFuncs, hmod, hdiv]
      rw [diagCZ_eq]
      congr 1
    change hadamardLayer (2 * m) * diagPhaseUnitary (pairwiseGadgetFuncs m ⟨2, by omega⟩) _ *
      (hadamardLayer (2 * m) * diagPhaseUnitary (pairwiseGadgetFuncs m ⟨1, by omega⟩) _ *
        (hadamardLayer (2 * m) * diagPhaseUnitary (pairwiseGadgetFuncs m ⟨0, by omega⟩) _ *
          hadamardLayer (2 * m))) = _
    rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega)]
    simpa [mul_assoc] using
      hadamard_cz_gadget_eq_swap_hadamard (n := 2 * m) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by intro h; simp [Fin.ext_iff] at h)
  | r + 2, _, hrm => by
    have ih := forrelationUnitary_pairwiseGadget_prefix m (r + 1) (by omega) (by omega)
    set a := 4 * (r + 1) - 1
    have hcast_eq :
        forrelationUnitary (fun i : Fin (4 * (r + 2) - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
            (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) =
          forrelationUnitary (fun i : Fin (a + 4) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
            (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) :=
      forrelationUnitary_congr_len (by omega) _ _ _ _ (fun _ => rfl)
    have hpeel :
        forrelationUnitary (fun i : Fin (a + 4) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
            (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) =
          hadamardLayer (2 * m) *
            diagPhaseUnitary (pairwiseGadgetFuncs m ⟨a + 3, by omega⟩)
              (pairwiseGadgetFuncs_isSignValued m ⟨a + 3, by omega⟩) *
            hadamardLayer (2 * m) *
            diagPhaseUnitary (pairwiseGadgetFuncs m ⟨a + 2, by omega⟩)
              (pairwiseGadgetFuncs_isSignValued m ⟨a + 2, by omega⟩) *
            hadamardLayer (2 * m) *
            diagPhaseUnitary (pairwiseGadgetFuncs m ⟨a + 1, by omega⟩)
              (pairwiseGadgetFuncs_isSignValued m ⟨a + 1, by omega⟩) *
            hadamardLayer (2 * m) *
            diagPhaseUnitary (pairwiseGadgetFuncs m ⟨a, by omega⟩)
              (pairwiseGadgetFuncs_isSignValued m ⟨a, by omega⟩) *
            forrelationUnitary (fun i : Fin a => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
              (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) := by
      rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
        forrelationUnitary_succ]
      simp only [mul_assoc]
      rfl
    rw [hcast_eq, hpeel, ih]
    have ha_mod : a % 4 = 3 := by omega
    have hd_sep : diagPhaseUnitary (pairwiseGadgetFuncs m ⟨a, by omega⟩)
        (pairwiseGadgetFuncs_isSignValued m ⟨a, by omega⟩) = 1 := by
      have hf : pairwiseGadgetFuncs m ⟨a, by omega⟩ = fun _ => 1 := by
        simp [pairwiseGadgetFuncs, ha_mod]
      rw [← diagPhaseUnitary_const_one (n := 2 * m)]
      congr 1
    have hd_cz : ∀ t : ℕ, (t = a + 1 ∨ t = a + 2 ∨ t = a + 3) → (ht : t < 4 * m) →
        diagPhaseUnitary (pairwiseGadgetFuncs m ⟨t, ht⟩)
          (pairwiseGadgetFuncs_isSignValued m ⟨t, ht⟩) =
          diagCZ (2 * m) ⟨2 * (r + 1), by omega⟩ ⟨2 * (r + 1) + 1, by omega⟩ := by
      intro t htmem ht
      have hmod : t % 4 ≠ 3 := by rcases htmem with rfl | rfl | rfl <;> omega
      have hdiv : t / 4 = r + 1 := by rcases htmem with rfl | rfl | rfl <;> omega
      have hf : pairwiseGadgetFuncs m ⟨t, ht⟩ =
          monomialBoolFun (rowOfFinset
            {⟨2 * (r + 1), by omega⟩, ⟨2 * (r + 1) + 1, by omega⟩}) := by
        simp [pairwiseGadgetFuncs, hmod, hdiv]
      rw [diagCZ_eq]
      congr 1
    rw [hd_sep, mul_one,
      hd_cz (a + 1) (Or.inl rfl) (by omega),
      hd_cz (a + 2) (Or.inr (Or.inl rfl)) (by omega),
      hd_cz (a + 3) (Or.inr (Or.inr rfl)) (by omega)]
    have hgad := hadamard_cz_gadget_eq_swap_hadamard (n := 2 * m)
      (i := ⟨2 * (r + 1), by omega⟩) (j := ⟨2 * (r + 1) + 1, by omega⟩)
      (by intro h; simp [Fin.ext_iff] at h)
    calc
      hadamardLayer (2 * m) *
          diagCZ (2 * m) ⟨2 * (r + 1), by omega⟩ ⟨2 * (r + 1) + 1, by omega⟩ *
          hadamardLayer (2 * m) *
          diagCZ (2 * m) ⟨2 * (r + 1), by omega⟩ ⟨2 * (r + 1) + 1, by omega⟩ *
          hadamardLayer (2 * m) *
          diagCZ (2 * m) ⟨2 * (r + 1), by omega⟩ ⟨2 * (r + 1) + 1, by omega⟩ *
          hadamardLayer (2 * m) * swapHadamardPrefix m (r + 1) (by omega)
          = (swapUnitary (2 * m) ⟨2 * (r + 1), by omega⟩ ⟨2 * (r + 1) + 1, by omega⟩ *
              singleHadamard (2 * m) ⟨2 * (r + 1), by omega⟩ *
              singleHadamard (2 * m) ⟨2 * (r + 1) + 1, by omega⟩) *
            swapHadamardPrefix m (r + 1) (by omega) := by rw [hgad]
      _ = swapHadamardPrefix m (r + 2) hrm := rfl

/-- The `4m - 1`-function pairwise SWAP–Hadamard gadget on `2m` qubits (`m ≥ 1`) produces
`pairwiseSwapUnitary m * H^{⊗ 2m}` (`main.tex:589-596`). -/
theorem forrelationUnitary_pairwiseGadget (m : ℕ) (hm : 1 ≤ m) :
    forrelationUnitary (fun i : Fin (4 * m - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
        (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩) =
      pairwiseSwapUnitary m * hadamardLayer (2 * m) := by
  rw [forrelationUnitary_pairwiseGadget_prefix m m hm le_rfl, swapHadamardPrefix_eq,
    hadamardPrefix_eq_hadamardRange, hadamardRange_eq_hadamardLayer, pairwiseSwapUnitary]

/-- The paper's even-`n` odd-`k` padding (`main.tex:587-596`): appends `4m - 1` gadget functions
to `fs` on `n = 2m` qubits (`m ≥ 1`). -/
def evenQubitOddKPad {m k : ℕ} (fs : Fin k → (Fin (2 * m) → Bool) → ℝ) :
    Fin (k + (4 * m - 1)) → (Fin (2 * m) → Bool) → ℝ :=
  appendFuncs fs (fun i : Fin (4 * m - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)

/-- **Exact `Φ`-preservation of the paper's gadget for even `n = 2m`** (`main.tex:587-596`):
appending `4m - 1` gadget functions produces `k + 4m - 1` (odd whenever `k` is even, and `≥ 3`
when `m ≥ 1`) with the **exact same** Forrelation value `Φ`. -/
theorem evenQubitOddKPad_phi {m k : ℕ} (hm : 1 ≤ m) (fs : Fin k → (Fin (2 * m) → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    forrelation (evenQubitOddKPad fs) = forrelation fs := by
  have hpad_sign :
      ∀ i : Fin (k + (4 * m - 1)), IsSignValued (evenQubitOddKPad fs i) :=
    appendFuncs_isSignValued hfs (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩)
  have hU :
      forrelationUnitary (evenQubitOddKPad fs) hpad_sign =
        pairwiseSwapUnitary m * forrelationUnitary fs hfs := by
    have hcongr :
        forrelationUnitary (evenQubitOddKPad fs) hpad_sign =
          forrelationUnitary
            (appendFuncs fs (fun i : Fin (4 * m - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩))
            (appendFuncs_isSignValued hfs
              (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩)) :=
      forrelationUnitary_congr_len rfl _ _ _ _ (fun _ => rfl)
    rw [hcongr,
      forrelationUnitary_append fs hfs
        (fun i : Fin (4 * m - 1) => pairwiseGadgetFuncs m ⟨i.1, by omega⟩)
        (fun i => pairwiseGadgetFuncs_isSignValued m ⟨i.1, by omega⟩),
      forrelationUnitary_pairwiseGadget m hm, mul_assoc (pairwiseSwapUnitary m),
      hadamardLayer_mul_self, mul_one]
  have hamp : (forrelation (evenQubitOddKPad fs) : ℂ) = (forrelation fs : ℂ) := by
    rw [← inner_zero_forrelationUnitary_zero (evenQubitOddKPad fs) hpad_sign,
      ← inner_zero_forrelationUnitary_zero fs hfs, hU, unitaryEquiv_mul]
    calc
      inner ℂ (ket (zeroBits (2 * m)))
          (unitaryEquiv (pairwiseSwapUnitary m)
            (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits (2 * m)))))
          = inner ℂ ((unitaryEquiv (pairwiseSwapUnitary m)).symm (ket (zeroBits (2 * m))))
              (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits (2 * m)))) := by
            rw [← (unitaryEquiv (pairwiseSwapUnitary m)).inner_map_map
              ((unitaryEquiv (pairwiseSwapUnitary m)).symm (ket (zeroBits (2 * m)))),
              LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℂ (unitaryEquiv (star (pairwiseSwapUnitary m)) (ket (zeroBits (2 * m))))
            (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits (2 * m)))) := by
            congr 1
            apply (unitaryEquiv (pairwiseSwapUnitary m)).injective
            have hmul_star : pairwiseSwapUnitary m * star (pairwiseSwapUnitary m) = 1 :=
              Subtype.ext (Unitary.mul_star_self_of_mem (pairwiseSwapUnitary m).2)
            rw [LinearIsometryEquiv.apply_symm_apply, ← unitaryEquiv_mul, hmul_star,
              unitaryEquiv_one]
      _ = inner ℂ (ket (zeroBits (2 * m)))
            (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits (2 * m)))) := by
            rw [pairwiseSwapUnitary, star_pairwiseSwapPrefix_eval_zeroBits]
  exact Complex.ofReal_injective hamp

/-! ### Discrepancy 2: Odd-`n`, even-`k` ancilla scaling `1 / √2` and impossibility -/

/-- Lift a Boolean function on `n` bits to `n + 1` bits by ignoring the ancilla bit `n`
(`main.tex:597`). -/
def liftToAncilla {n : ℕ} (f : (Fin n → Bool) → ℝ) : (Fin (n + 1) → Bool) → ℝ :=
  fun x => f (fun i => x i.castSucc)

theorem liftToAncilla_isSignValued {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsSignValued f) :
    IsSignValued (liftToAncilla f) :=
  hf.comp (fun x i => x i.castSucc)

/-- Lifting an `n`-qubit Forrelation instance to `n + 1` qubits by ignoring the ancilla bit
multiplies `Φ` by `1 / √2` whenever `k` is even (the ancilla undergoes `k + 1`, an odd number,
of Hadamard gates, ending in `|+⟩` rather than `|0⟩`). -/
theorem forrelation_liftToAncilla_of_even {n k : ℕ} (hk : Even k)
    (fs : Fin k → (Fin n → Bool) → ℝ) :
    forrelation (fun i => liftToAncilla (fs i)) = (Real.sqrt 2)⁻¹ * forrelation fs := by
  rw [forrelation_eq_inv_sqrt_two_pow, forrelation_eq_inv_sqrt_two_pow]
  let e : (Fin k → (Fin (n + 1) → Bool)) ≃ (Fin k → (Fin n → Bool)) × (Fin k → Bool) :=
    { toFun := fun x => (fun j i => x j i.castSucc, fun j => x j (Fin.last n))
      invFun := fun p j => Fin.snoc (α := fun _ => Bool) (p.1 j) (p.2 j)
      left_inv := fun x => by
        funext j i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp
        · simp
      right_inv := fun p => by
        ext j i
        · simp
        · simp }
  rw [Fintype.sum_equiv e _ (fun p =>
    (∏ j : Fin k, fs j (p.1 j)) *
      (∏ j : Fin (k - 1),
        (-1 : ℝ) ^ bitDot (p.1 ⟨j.1, by omega⟩) (p.1 ⟨j.1 + 1, by omega⟩)) *
      (∏ j : Fin (k - 1),
        (-1 : ℝ) ^ (if p.2 ⟨j.1, by omega⟩ && p.2 ⟨j.1 + 1, by omega⟩ then 1 else 0))) (fun x => by
    have hdot : ∀ u v : Fin (n + 1) → Bool,
        bitDot u v = bitDot (fun i : Fin n => u i.castSucc) (fun i : Fin n => v i.castSucc) +
          (if u (Fin.last n) && v (Fin.last n) then 1 else 0) := fun u v => by
      rw [bitDot_eq_sum, bitDot_eq_sum, Fin.sum_univ_castSucc]
    simp only [e, Equiv.coe_fn_mk, liftToAncilla]
    have hprod :
        (∏ j : Fin (k - 1),
            (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) =
          (∏ j : Fin (k - 1),
              (-1 : ℝ) ^ bitDot (fun i : Fin n => x ⟨j.1, by omega⟩ i.castSucc)
                (fun i : Fin n => x ⟨j.1 + 1, by omega⟩ i.castSucc)) *
            ∏ j : Fin (k - 1),
              (-1 : ℝ) ^ (if x ⟨j.1, by omega⟩ (Fin.last n) &&
                x ⟨j.1 + 1, by omega⟩ (Fin.last n) then 1 else 0) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [hdot, pow_add]
    rw [hprod]
    ring)]
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ x : Fin k → Fin n → Bool, ∑ a : Fin k → Bool,
          (∏ j : Fin k, fs j (x j)) *
            (∏ j : Fin (k - 1),
              (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
            ∏ j : Fin (k - 1),
              (-1 : ℝ) ^ (if a ⟨j.1, by omega⟩ && a ⟨j.1 + 1, by omega⟩ then 1 else 0)) =
        (∑ x : Fin k → Fin n → Bool,
            (∏ j : Fin k, fs j (x j)) *
              ∏ j : Fin (k - 1),
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
          ∑ a : Fin k → Bool,
            ∏ j : Fin (k - 1),
              (-1 : ℝ) ^ (if a ⟨j.1, by omega⟩ && a ⟨j.1 + 1, by omega⟩ then 1 else 0) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [hfactor]
  have h1q :
      (∑ a : Fin k → Bool,
          ∏ j : Fin (k - 1),
            (-1 : ℝ) ^ (if a ⟨j.1, by omega⟩ && a ⟨j.1 + 1, by omega⟩ then 1 else 0)) =
        (Real.sqrt 2) ^ k := by
    have h1' :
        (unitaryEquiv (if Even k then hadamardLayer 1 else 1) (ket (zeroBits 1))).ofLp
            (zeroBits 1) =
          (forrelation (fun (_ : Fin k) (_ : Fin 1 → Bool) => (1 : ℝ)) : ℂ) := by
      rw [← forrelationUnitary_const_ones 1 k]
      exact forrelationUnitary_apply_zero _ _
    rw [ite_eq_left hk] at h1'
    have hL :
        (unitaryEquiv (hadamardLayer 1) (ket (zeroBits 1))).ofLp (zeroBits 1) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (zeroBits 1)]
      · simp [hadamardMatrixN_apply, bitDot_eq_sum, zeroBits_apply]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (mem_univ _) h
    rw [hL] at h1'
    have hR : forrelation (fun (_ : Fin k) (_ : Fin 1 → Bool) => (1 : ℝ)) = (Real.sqrt 2)⁻¹ :=
      (Complex.ofReal_injective h1').symm
    rw [forrelation_eq_inv_sqrt_two_pow] at hR
    have hcast :
        (∑ x : Fin k → Fin 1 → Bool,
            (∏ _j : Fin k, (1 : ℝ)) *
              ∏ j : Fin (k - 1),
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) =
          ∑ a : Fin k → Bool,
            ∏ j : Fin (k - 1),
              (-1 : ℝ) ^ (if a ⟨j.1, by omega⟩ && a ⟨j.1 + 1, by omega⟩ then 1 else 0) := by
      let e1 : (Fin k → Fin 1 → Bool) ≃ (Fin k → Bool) :=
        Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.funUnique (Fin 1) Bool)
      refine Fintype.sum_equiv e1 _ _ fun x => ?_
      simp only [e1, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.funUnique_apply,
        Finset.prod_const_one, one_mul]
      refine prod_congr rfl fun j _ => ?_
      rw [bitDot_eq_sum, Fin.sum_univ_one]
      rfl
    rw [hcast, mul_one] at hR
    have hpos : (0 : ℝ) < (Real.sqrt 2) ^ (k + 1) := by positivity
    have hmul := congrArg (fun t => (Real.sqrt 2) ^ (k + 1) * t) hR
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hpos.ne', one_mul, pow_succ, mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one] at hmul
    exact hmul
  rw [h1q]
  have hpow :
      ((Real.sqrt 2)⁻¹) ^ ((k + 1) * (n + 1)) * (Real.sqrt 2) ^ k =
        (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) := by
    rw [mul_add, mul_one, pow_add, pow_succ]
    calc
      ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) * (((Real.sqrt 2)⁻¹) ^ k * (Real.sqrt 2)⁻¹) *
          (Real.sqrt 2) ^ k
          = (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
              (((Real.sqrt 2)⁻¹) ^ k * (Real.sqrt 2) ^ k) := by ring
      _ = (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) := by
        rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
  calc
    ((Real.sqrt 2)⁻¹) ^ ((k + 1) * (n + 1)) *
        ((∑ x : Fin k → Fin n → Bool,
            (∏ j : Fin k, fs j (x j)) *
              ∏ j : Fin (k - 1),
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
          (Real.sqrt 2) ^ k)
        = (((Real.sqrt 2)⁻¹) ^ ((k + 1) * (n + 1)) * (Real.sqrt 2) ^ k) *
            ∑ x : Fin k → Fin n → Bool,
              (∏ j : Fin k, fs j (x j)) *
                ∏ j : Fin (k - 1),
                  (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩) := by ring
    _ = _ := by rw [hpow, mul_assoc]

/-- The paper's ancilla + gadget construction (`main.tex:587-597`) applied to an instance on odd
`n = 2m - 1` qubits (`m ≥ 1`): lift to `2m` qubits and append `4m - 1` pairwise SWAP–Hadamard
gadget functions. -/
def ancillaOddKPad {m k : ℕ} (hm : 1 ≤ m)
    (fs : Fin k → (Fin (2 * m - 1) → Bool) → ℝ) :
    Fin (k + (4 * m - 1)) → (Fin (2 * m) → Bool) → ℝ :=
  evenQubitOddKPad (m := m) (fun i x =>
    fs i (fun j => x ⟨j.1, by omega⟩))

/-- **Exact `1 / √2` attenuation of the odd-`n` ancilla construction** (`main.tex:597`): for odd
`n = 2m - 1` (`m ≥ 1`) and even `k`, the paper's ancilla + gadget construction multiplies `Φ` by
`1 / √2` rather than preserving `Φ`. -/
theorem ancillaOddKPad_phi {m k : ℕ} (hm : 1 ≤ m) (hk : Even k)
    (fs : Fin k → (Fin (2 * m - 1) → Bool) → ℝ) (hfs : ∀ i, IsSignValued (fs i)) :
    forrelation (ancillaOddKPad hm fs) = (Real.sqrt 2)⁻¹ * forrelation fs := by
  unfold ancillaOddKPad
  rw [evenQubitOddKPad_phi hm _ (fun i => (hfs i).comp (fun x j => x ⟨j.1, by omega⟩))]
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  have hcast :
      forrelation (fun i (x : Fin (2 * m) → Bool) => fs i (fun j => x ⟨j.1, by omega⟩)) =
        forrelation (fun i => liftToAncilla (n := 2 * m - 1) (fs i)) := by
    let e : Fin (2 * m) ≃ Fin ((2 * m - 1) + 1) := finCongr h2m
    rw [forrelation_eq_inv_sqrt_two_pow, forrelation_eq_inv_sqrt_two_pow]
    have hmul : (k + 1) * (2 * m) = (k + 1) * ((2 * m - 1) + 1) := by rw [← h2m]
    rw [hmul]
    congr 1
    let eqv : (Fin k → (Fin (2 * m) → Bool)) ≃ (Fin k → (Fin ((2 * m - 1) + 1) → Bool)) :=
      Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.arrowCongr e (Equiv.refl Bool))
    refine Fintype.sum_equiv eqv _ _ fun x => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun j _ => ?_
      change fs j (fun r => x j ⟨r.1, by omega⟩) =
        fs j (fun r => (eqv x) j r.castSucc)
      congr 1
    · refine prod_congr rfl fun j _ => ?_
      congr 1
      rw [bitDot_eq_sum, bitDot_eq_sum]
      exact Fintype.sum_equiv e _ _ fun r => by
        simp [eqv, e]
  rw [hcast, forrelation_liftToAncilla_of_even hk fs]

/-- Bit table of `oddNEvenKCounterexample` (`[∅, {0,1,2}, {0,1}, {0,1}]`). -/
def oddNEvenKCounterexampleBits : Fin 4 → Fin 3 → Bool :=
  ![rowOfFinset (∅ : Finset (Fin 3)),
    rowOfFinset ({0, 1, 2} : Finset (Fin 3)),
    rowOfFinset ({0, 1} : Finset (Fin 3)),
    rowOfFinset ({0, 1} : Finset (Fin 3))]

/-- Concrete `n = 3` (odd), `k = 4` (even) valid restricted `k`-Forrelation instance
`[∅, {0,1,2}, {0,1}, {0,1}]` witnessing that the ancilla construction fails to preserve `Π_+`. -/
abbrev oddNEvenKCounterexample : MultiHotInstance :=
  ⟨3, 4, oddNEvenKCounterexampleBits⟩

/-- **Counterexample to exact `Φ`-preservation / `Π_+`-preservation of the odd-`n` ancilla
construction (`main.tex:587, 597`)**: `oddNEvenKCounterexample` is a valid restricted
`4`-Forrelation yes-instance on `n = 3` qubits (`Φ = 1 / √2 ≥ 3 / 5`), whereas `ancillaOddKPad`
maps it to `Φ' = 1 / 2 < 3 / 5`. -/
theorem oddN_evenK_ancilla_counterexample :
    oddNEvenKCounterexample ∈ explicitKForrelation.yes ∧
      oddNEvenKCounterexample.phi = (Real.sqrt 2)⁻¹ ∧
      forrelation (ancillaOddKPad (m := 2) (by omega) oddNEvenKCounterexample.funcs) = 1 / 2 ∧
      forrelation (ancillaOddKPad (m := 2) (by omega) oddNEvenKCounterexample.funcs) < 3 / 5 := by
  have hvalid : oddNEvenKCounterexample.IsValidRestricted := by
    rw [MultiHotInstance.isValidRestricted_iff]
    refine ⟨fun i => ?_, ⟨1, ?_⟩⟩
    · fin_cases i <;>
        simp [oddNEvenKCounterexampleBits, monomialSupport_rowOfFinset]
    · simp [oddNEvenKCounterexampleBits, monomialSupport_rowOfFinset]
  have hphi : oddNEvenKCounterexample.phi = (Real.sqrt 2)⁻¹ := by
    have hU :
        oddNEvenKCounterexample.unitary =
          (hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3) *
            diagCCZ 3 0 1 2 := by
      rw [MultiHotInstance.unitary_eq, forrelationUnitary_succ, forrelationUnitary_succ,
        forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_zero]
      have hd0 : diagPhaseUnitary (oddNEvenKCounterexample.funcs 0)
          (oddNEvenKCounterexample.funcs_isSignValued 0) = 1 := by
        rw [← diagPhaseUnitary_const_one (n := 3)]
        congr 1; funext x
        rw [MultiHotInstance.funcs_apply]
        exact monomialBoolFun_rowOfFinset_empty x
      have hd1 : diagPhaseUnitary (oddNEvenKCounterexample.funcs 1)
          (oddNEvenKCounterexample.funcs_isSignValued 1) = diagCCZ 3 0 1 2 := by
        rw [diagCCZ_eq]; congr 1; rw [MultiHotInstance.funcs_apply]; rfl
      have hd2 : diagPhaseUnitary (oddNEvenKCounterexample.funcs 2)
          (oddNEvenKCounterexample.funcs_isSignValued 2) = diagCZ 3 0 1 := by
        rw [diagCZ_eq]; congr 1; rw [MultiHotInstance.funcs_apply]; rfl
      have hd3 : diagPhaseUnitary (oddNEvenKCounterexample.funcs 3)
          (oddNEvenKCounterexample.funcs_isSignValued 3) = diagCZ 3 0 1 := by
        rw [diagCZ_eq]; congr 1; rw [MultiHotInstance.funcs_apply]; rfl
      change hadamardLayer 3 * diagPhaseUnitary (oddNEvenKCounterexample.funcs 3) _ *
        (hadamardLayer 3 * diagPhaseUnitary (oddNEvenKCounterexample.funcs 2) _ *
          (hadamardLayer 3 * diagPhaseUnitary (oddNEvenKCounterexample.funcs 1) _ *
            (hadamardLayer 3 * diagPhaseUnitary (oddNEvenKCounterexample.funcs 0) _ *
              hadamardLayer 3))) = _
      rw [hd0, hd1, hd2, hd3]
      calc
        hadamardLayer 3 * diagCZ 3 0 1 *
            (hadamardLayer 3 * diagCZ 3 0 1 *
              (hadamardLayer 3 * diagCCZ 3 0 1 2 * (hadamardLayer 3 * 1 * hadamardLayer 3)))
            = hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 * diagCZ 3 0 1 *
                hadamardLayer 3 * diagCCZ 3 0 1 2 * (hadamardLayer 3 * hadamardLayer 3) := by
              simp [mul_assoc]
        _ = _ := by rw [hadamardLayer_mul_self, mul_one]
    have hcz0 : unitaryEquiv (diagCCZ 3 0 1 2) (ket (zeroBits 3)) = ket (zeroBits 3) := by
      rw [diagCCZ_eval_ket]
      simp [zeroBits_apply]
    have hgad := hadamard_cz_gadget_eq_swap_hadamard (n := 3) (i := 0) (j := 1) (by decide)
    have hhalf :
        hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 =
          swapUnitary 3 0 1 * singleHadamard 3 0 * singleHadamard 3 1 * hadamardLayer 3 *
            diagCZ 3 0 1 := by
      have hmul := congrArg (fun u => u * hadamardLayer 3 * diagCZ 3 0 1) hgad
      calc
        hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3
            = (hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3 * diagCZ 3 0 1 *
                hadamardLayer 3 * diagCZ 3 0 1 * hadamardLayer 3) *
              hadamardLayer 3 * diagCZ 3 0 1 := by
              simp only [mul_assoc, hadamardLayer_mul_self, mul_one, diagCZ_mul_self]
        _ = _ := hmul
    have hcz2_0 : unitaryEquiv (diagCZ 3 0 1) (ket (zeroBits 3)) = ket (zeroBits 3) := by
      rw [diagCZ_eval_ket]
      simp [zeroBits_apply]
    have hamp := oddNEvenKCounterexample.featureState_apply_zero
    rw [MultiHotInstance.featureState_eq, hU, unitaryEquiv_mul, hcz0, hhalf,
      unitaryEquiv_mul, hcz2_0, mul_assoc (swapUnitary 3 0 1 * singleHadamard 3 0),
      mul_assoc (swapUnitary 3 0 1), unitaryEquiv_mul] at hamp
    have hsh2 : singleHadamard 3 0 * singleHadamard 3 1 * hadamardLayer 3 = singleHadamard 3 2 := by
      rw [← hadamardRange_eq_hadamardLayer 3, hadamardRange_succ, hadamardRange_succ,
        hadamardRange_succ, hadamardRange_zero, mul_one]
      change singleHadamard 3 0 * singleHadamard 3 1 *
        (singleHadamard 3 2 * (singleHadamard 3 1 * singleHadamard 3 0)) = singleHadamard 3 2
      rw [← mul_assoc (singleHadamard 3 2), singleHadamard_comm 3 (i := 2) (j := 1) (by decide),
        mul_assoc (singleHadamard 3 1), mul_assoc (singleHadamard 3 0),
        ← mul_assoc (singleHadamard 3 1) (singleHadamard 3 1), singleHadamard_mul_self, one_mul,
        singleHadamard_comm 3 (i := 2) (j := 0) (by decide), ← mul_assoc,
        singleHadamard_mul_self, one_mul]
    rw [← mul_assoc (singleHadamard 3 0), hsh2] at hamp
    have hsw :
        (unitaryEquiv (swapUnitary 3 0 1)
          (unitaryEquiv (singleHadamard 3 2) (ket (zeroBits 3)))).ofLp (zeroBits 3) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (zeroBits 3)]
      · simp [swapUnitary_apply, wireSwapPerm_zeroBits, unitaryEquiv_apply, Matrix.mulVec,
          dotProduct, singleHadamard_apply]
      · intro z _ hz
        have : zeroBits 3 ≠ wireSwapPerm (0 : Fin 3) 1 z := fun h => hz (by
          rw [← wireSwapPerm_involutive (0 : Fin 3) 1 z, ← h, wireSwapPerm_zeroBits])
        rw [swapUnitary_apply, ite_eq_right this, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [hsw] at hamp
    exact (Complex.ofReal_injective hamp).symm
  have hge : (3 : ℝ) / 5 ≤ (Real.sqrt 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    have hsq : Real.sqrt 2 ≤ (5 : ℝ) / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hpad :
      forrelation (ancillaOddKPad (m := 2) (by omega) oddNEvenKCounterexample.funcs) = 1 / 2 := by
    rw [ancillaOddKPad_phi (by omega) (by decide) _ oddNEvenKCounterexample.funcs_isSignValued,
      ← MultiHotInstance.phi_eq, hphi, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  refine ⟨mem_explicitKForrelation_yes.mpr ⟨hvalid, by rw [hphi]; exact hge⟩, hphi, hpad,
    by rw [hpad]; norm_num⟩

/-- **Structural impossibility of exact `Φ`-preservation from odd-`n`, even-`k` to any odd-`k'`
instance (`main.tex:584, 587`)**: whenever `n` is odd, `k` is even, and `Φ_{f₁, …, fₖ} ≠ 0`,
`Φ_{f₁, …, fₖ}` is irrational (a nonzero rational multiple of `√2`), whereas every odd-`k'`
Forrelation value on any number of qubits `N` is rational. -/
theorem forrelation_odd_n_even_k_ne_odd_k {n k : ℕ} (hn : Odd n) (hk : Even k)
    (fs : Fin k → (Fin n → Bool) → ℝ) (hfs : ∀ i, IsSignValued (fs i))
    (hne : forrelation fs ≠ 0) (N k' : ℕ) (hk' : Odd k')
    (gs : Fin k' → (Fin N → Bool) → ℝ) (hgs : ∀ i, IsSignValued (gs i)) :
    forrelation gs ≠ forrelation fs := by
  have hint : ∀ {m r : ℕ} (hs : Fin r → (Fin m → Bool) → ℝ), (∀ i, IsSignValued (hs i)) →
      ∃ z : ℤ,
        (∑ x : Fin r → (Fin m → Bool),
            (∏ j : Fin r, hs j (x j)) *
              ∏ j : Fin (r - 1),
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (z : ℝ) := by
    intro m r hs hhs
    have hterm : ∀ x : Fin r → (Fin m → Bool), ∃ z : ℤ,
        (∏ j : Fin r, hs j (x j)) *
          (∏ j : Fin (r - 1),
            (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (z : ℝ) := by
      intro x
      have hf_int : ∃ z₁ : ℤ, (∏ j : Fin r, hs j (x j)) = (z₁ : ℝ) := by
        refine ⟨∏ j : Fin r, if hs j (x j) = 1 then (1 : ℤ) else -1, ?_⟩
        push_cast
        refine prod_congr rfl fun j _ => ?_
        rcases (hhs j).eq_one_or_neg_one (x j) with h | h <;> simp [h]
      have hd_int : ∃ z₂ : ℤ,
          (∏ j : Fin (r - 1),
            (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = (z₂ : ℝ) := by
        refine ⟨∏ j : Fin (r - 1), (-1 : ℤ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
          ?_⟩
        push_cast; rfl
      obtain ⟨z₁, hz₁⟩ := hf_int
      obtain ⟨z₂, hz₂⟩ := hd_int
      exact ⟨z₁ * z₂, by rw [hz₁, hz₂]; push_cast; rfl⟩
    choose zf hzf using hterm
    refine ⟨∑ x, zf x, ?_⟩
    push_cast
    exact sum_congr rfl fun x _ => hzf x
  have hrat_gs : ∃ q : ℚ, (q : ℝ) = forrelation gs := by
    obtain ⟨z, hz⟩ := hint gs hgs
    obtain ⟨t, rfl⟩ := hk'
    rw [forrelation_eq_inv_sqrt_two_pow, hz]
    have heven : (2 * t + 1 + 1) * N = 2 * ((t + 1) * N) := by ring
    rw [heven, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
    refine ⟨(z : ℚ) / (2 : ℚ) ^ ((t + 1) * N), ?_⟩
    push_cast
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hirrat_fs : Irrational (forrelation fs) := by
    obtain ⟨z, hz⟩ := hint fs hfs
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hk
    have hodd : (k + 1) * n = 2 * (2 * a * b + a + b) + 1 := by
      rw [ha, hb]; ring
    have hform : forrelation fs =
        (((z : ℚ) / (2 : ℚ) ^ (2 * a * b + a + b + 1) : ℚ) : ℝ) * Real.sqrt 2 := by
      rw [forrelation_eq_inv_sqrt_two_pow, hz, hodd, pow_succ, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num)]
      push_cast
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : (2 : ℝ) ^ (2 * a * b + a + b) ≠ 0 := by positivity
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [h2ne, hsqrt_ne]
      rw [hsq]
      ring
    have hq_ne : ((z : ℚ) / (2 : ℚ) ^ (2 * a * b + a + b + 1) : ℚ) ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, zero_mul] at hform
      exact hne hform
    rw [hform]
    exact irrational_sqrt_two.ratCast_mul hq_ne
  intro heq
  obtain ⟨q, hq⟩ := hrat_gs
  exact hirrat_fs ⟨q, hq.trans heq⟩

/-! ### Explicit positive and negative training samples (`main.tex:319-329`) -/

/-- Bit table for `posTrainingSample` (`main.tex:319-324`). -/
def posTrainingBits (n k : ℕ) (hn : 3 ≤ n) : Fin k → Fin n → Bool :=
  fun i =>
    if i.1 = 0 ∨ i.1 = 2 then
      rowOfFinset {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    else
      zeroBits n

/-- **Positive training sample `x⁺`** (`main.tex:319-324`): for `n ≥ 3` and odd `k ≥ 3`, sets
`f₁(x) = f₃(x) = (-1)^{x₀ x₁ x₂}` and all other `fᵣ(x) = +1`. -/
abbrev posTrainingSample (n k : ℕ) (hn : 3 ≤ n) : MultiHotInstance :=
  ⟨n, k, posTrainingBits n k hn⟩

theorem posTrainingSample_isValidRestricted {n k : ℕ} (hn : 3 ≤ n) (hk3 : 3 ≤ k) :
    (posTrainingSample n k hn).IsValidRestricted := by
  have hcard3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  rw [MultiHotInstance.isValidRestricted_iff]
  refine ⟨fun i => ?_, ⟨(⟨0, by omega⟩ : Fin k), ?_⟩⟩
  · dsimp only [posTrainingBits]
    split_ifs
    · rw [monomialSupport_rowOfFinset, hcard3]
    · simp
  · simp [posTrainingBits, hcard3]

/-- **Identity equation (`main.tex:322`)**: for `n ≥ 3` and odd `k ≥ 3`, `U_{F(x⁺)} = I`. -/
theorem posTrainingSample_unitary_eq_one {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) :
    (posTrainingSample n k hn).unitary = 1 := by
  obtain ⟨t, ht⟩ := hk
  have ht1 : 1 ≤ t := by omega
  have hk_eq : k = 3 + 2 * (t - 1) := by omega
  let f3 : Fin 3 → (Fin n → Bool) → ℝ := fun i =>
    if i.1 = 0 ∨ i.1 = 2 then
      monomialBoolFun (rowOfFinset {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩})
    else fun _ => 1
  have hf3 : ∀ i, IsSignValued (f3 i) := fun i => by
    unfold f3
    split_ifs
    · exact monomialBoolFun_isSignValued _
    · exact isSignValued_const_one
  have hcast :
      (posTrainingSample n k hn).unitary =
        forrelationUnitary (appendFuncs f3 (fun (_ : Fin (2 * (t - 1))) (_ : Fin n → Bool) => 1))
          (appendFuncs_isSignValued hf3 (fun _ => isSignValued_const_one)) := by
    rw [MultiHotInstance.unitary_eq]
    refine forrelationUnitary_congr_len hk_eq _ _ _ _ fun i => ?_
    rw [MultiHotInstance.funcs_apply]
    dsimp only [posTrainingBits]
    by_cases hi3 : i.1 < 3
    · have heq : (⟨i.1, hk_eq ▸ i.isLt⟩ : Fin (3 + 2 * (t - 1))) =
          Fin.castAdd (2 * (t - 1)) ⟨i.1, hi3⟩ := rfl
      rw [heq, appendFuncs_left]
      dsimp only [f3]
      split_ifs
      · rfl
      · funext x; exact monomialBoolFun_zero x
    · have heq : (⟨i.1, hk_eq ▸ i.isLt⟩ : Fin (3 + 2 * (t - 1))) =
          Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ := by ext; simp; omega
      rw [heq, appendFuncs_right]
      have hnot : ¬(i.1 = 0 ∨ i.1 = 2) := by omega
      rw [ite_eq_right hnot]
      funext x; exact monomialBoolFun_zero x
  rw [hcast, forrelationUnitary_append f3 hf3 (fun (_ : Fin (2 * (t - 1))) (_ : Fin n → Bool) => 1)
    (fun _ => isSignValued_const_one), forrelationUnitary_const_ones n (2 * (t - 1)),
    ite_eq_left (even_two_mul _), hadamardLayer_mul_self, one_mul]
  rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
    forrelationUnitary_zero]
  have hd0 : diagPhaseUnitary (f3 0) (hf3 0) =
      diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [diagCCZ_eq]; congr 1
  have hd1 : diagPhaseUnitary (f3 1) (hf3 1) = 1 := by
    rw [← diagPhaseUnitary_const_one (n := n)]; congr 1
  have hd2 : diagPhaseUnitary (f3 2) (hf3 2) =
      diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [diagCCZ_eq]; congr 1
  change hadamardLayer n * diagPhaseUnitary (f3 2) (hf3 2) *
    (hadamardLayer n * diagPhaseUnitary (f3 1) (hf3 1) *
      (hadamardLayer n * diagPhaseUnitary (f3 0) (hf3 0) * hadamardLayer n)) = 1
  rw [hd0, hd1, hd2]
  simp only [mul_assoc, mul_one]
  have : hadamardLayer n * (diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ *
      (hadamardLayer n * (hadamardLayer n *
        (diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ * hadamardLayer n)))) = 1 := by
    rw [← mul_assoc (hadamardLayer n) (hadamardLayer n), hadamardLayer_mul_self, one_mul,
      ← mul_assoc (diagCCZ n _ _ _) (diagCCZ n _ _ _), diagCCZ_mul_self, one_mul,
      hadamardLayer_mul_self]
  exact this

theorem posTrainingSample_featureState {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) :
    (posTrainingSample n k hn).featureState = ket (zeroBits n) := by
  rw [MultiHotInstance.featureState_eq, posTrainingSample_unitary_eq_one hn hk hk3,
    unitaryEquiv_one]

theorem posTrainingSample_phi {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) :
    (posTrainingSample n k hn).phi = 1 := by
  have h := (posTrainingSample n k hn).featureState_apply_zero
  rw [posTrainingSample_featureState hn hk hk3, ket_apply, ite_eq_left rfl] at h
  exact Complex.ofReal_injective h.symm

theorem posTrainingSample_mem_yes {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) :
    posTrainingSample n k hn ∈ explicitOddKForrelation.yes :=
  mem_explicitOddKForrelation_yes.mpr
    ⟨posTrainingSample_isValidRestricted hn hk3, hk, hk3, by
      rw [posTrainingSample_phi hn hk hk3]; norm_num⟩

/-- Single-bit computational basis string `e_j` with `1` at qubit `j` and `0` elsewhere
(`|2^j⟩` in `main.tex:328`). -/
def basisBit (n : ℕ) (j : Fin n) : Fin n → Bool :=
  Function.update (zeroBits n) j true

theorem basisBit_apply {n : ℕ} (j r : Fin n) :
    basisBit n j r = if r = j then true else false := by
  simp [basisBit, zeroBits_apply, Function.update_apply]

theorem basisBit_ne_zeroBits {n : ℕ} (j : Fin n) : basisBit n j ≠ zeroBits n := by
  intro h
  have hj := congrFun h j
  simp [basisBit_apply, zeroBits_apply] at hj

theorem basisBit_injective (n : ℕ) : Function.Injective (basisBit n) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 := congrFun h j₁
  simp [basisBit_apply, hne] at h1

/-- Bit table for `negTrainingSample` (`main.tex:327-328`). -/
def negTrainingBits (n k : ℕ) (hn : 3 ≤ n) (j : Fin n) : Fin k → Fin n → Bool :=
  fun i =>
    if i.1 = 0 then
      rowOfFinset {j}
    else if i.1 = 1 then
      rowOfFinset {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    else
      zeroBits n

/-- **Negative training sample `x⁻_j`** (`main.tex:327-328`): for `n ≥ 3`, odd `k ≥ 3`, and qubit
index `j : Fin n`, sets `f₁(x) = (-1)^{x_j}`, `f₂(x) = (-1)^{x₀ x₁ x₂}`, and all `fᵣ(x) = +1` for
`r > 2`. -/
abbrev negTrainingSample (n k : ℕ) (hn : 3 ≤ n) (j : Fin n) : MultiHotInstance :=
  ⟨n, k, negTrainingBits n k hn j⟩

theorem negTrainingSample_isValidRestricted {n k : ℕ} (hn : 3 ≤ n) (hk3 : 3 ≤ k) (j : Fin n) :
    (negTrainingSample n k hn j).IsValidRestricted := by
  have hcard3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  rw [MultiHotInstance.isValidRestricted_iff]
  refine ⟨fun i => ?_, ⟨(⟨1, by omega⟩ : Fin k), ?_⟩⟩
  · dsimp only [negTrainingBits]
    split_ifs
    · rw [monomialSupport_rowOfFinset, card_singleton]; omega
    · rw [monomialSupport_rowOfFinset, hcard3]
    · simp
  · simp [negTrainingBits, hcard3]

/-- **Exact output state of the negative training sample** (`main.tex:328`):
`U_{F(x⁻_j)} |0^n⟩ = |e_j⟩ ≠ |0^n⟩`. -/
theorem negTrainingSample_featureState {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k)
    (j : Fin n) :
    (negTrainingSample n k hn j).featureState = ket (basisBit n j) := by
  obtain ⟨t, ht⟩ := hk
  have ht1 : 1 ≤ t := by omega
  have hk_eq : k = 2 + (2 * t - 1) := by omega
  let f2 : Fin 2 → (Fin n → Bool) → ℝ := fun i =>
    if i.1 = 0 then monomialBoolFun (rowOfFinset {j})
    else monomialBoolFun (rowOfFinset {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩})
  have hf2 : ∀ i, IsSignValued (f2 i) := fun i => by
    unfold f2; split_ifs <;> exact monomialBoolFun_isSignValued _
  have hcast :
      (negTrainingSample n k hn j).unitary =
        forrelationUnitary (appendFuncs f2 (fun (_ : Fin (2 * t - 1)) (_ : Fin n → Bool) => 1))
          (appendFuncs_isSignValued hf2 (fun _ => isSignValued_const_one)) := by
    rw [MultiHotInstance.unitary_eq]
    refine forrelationUnitary_congr_len hk_eq _ _ _ _ fun i => ?_
    rw [MultiHotInstance.funcs_apply]
    dsimp only [negTrainingBits]
    by_cases hi2 : i.1 < 2
    · have heq : (⟨i.1, hk_eq ▸ i.isLt⟩ : Fin (2 + (2 * t - 1))) =
          Fin.castAdd (2 * t - 1) ⟨i.1, hi2⟩ := rfl
      rw [heq, appendFuncs_left]
      dsimp only [f2]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · have h1 : i.1 = 1 := by omega
        simp [h1]
    · have heq : (⟨i.1, hk_eq ▸ i.isLt⟩ : Fin (2 + (2 * t - 1))) =
          Fin.natAdd 2 ⟨i.1 - 2, by omega⟩ := by ext; simp; omega
      rw [heq, appendFuncs_right]
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h1]
      funext x; exact monomialBoolFun_zero x
  have hodd : ¬Even (2 * t - 1) := by
    rintro ⟨r, hr⟩; omega
  rw [MultiHotInstance.featureState_eq, hcast,
    forrelationUnitary_append f2 hf2 (fun (_ : Fin (2 * t - 1)) (_ : Fin n → Bool) => 1)
      (fun _ => isSignValued_const_one),
    forrelationUnitary_const_ones n (2 * t - 1), ite_eq_right hodd, one_mul]
  rw [forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_zero]
  have hd0 : diagPhaseUnitary (f2 0) (hf2 0) = diagZ n j := by
    rw [diagZ_eq]; congr 1
  have hd1 : diagPhaseUnitary (f2 1) (hf2 1) =
      diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [diagCCZ_eq]; congr 1
  change unitaryEquiv (hadamardLayer n *
    (hadamardLayer n * diagPhaseUnitary (f2 1) (hf2 1) *
      (hadamardLayer n * diagPhaseUnitary (f2 0) (hf2 0) * hadamardLayer n))) (ket (zeroBits n)) = _
  rw [hd0, hd1]
  have hsimp :
      hadamardLayer n *
          (hadamardLayer n * diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ *
            (hadamardLayer n * diagZ n j * hadamardLayer n)) =
        diagCCZ n ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ * pauliXUnitary n j := by
    rw [hadamardLayer_mul_diagZ_mul_hadamardLayer, ← mul_assoc, ← mul_assoc,
      hadamardLayer_mul_self, one_mul]
  rw [hsimp, unitaryEquiv_mul, pauliXUnitary_eval_ket]
  have hupd : Function.update (zeroBits n) j (!zeroBits n j) = basisBit n j := by
    funext r
    simp [basisBit_apply, zeroBits_apply, Function.update_apply]
  rw [hupd, diagCCZ_eval_ket]
  have hnot : ¬(basisBit n j ⟨0, by omega⟩ && basisBit n j ⟨1, by omega⟩ &&
      basisBit n j ⟨2, by omega⟩) = true := by
    intro h
    simp only [Bool.and_eq_true, basisBit_apply] at h
    rcases h with ⟨⟨h0, h1⟩, _⟩
    split_ifs at h0 with heq0
    split_ifs at h1 with heq1
    have : (0 : ℕ) = 1 := congrArg Fin.val (heq0.trans heq1.symm)
    omega
  simp [hnot]

theorem negTrainingSample_phi {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) (j : Fin n) :
    (negTrainingSample n k hn j).phi = 0 := by
  have h := (negTrainingSample n k hn j).featureState_apply_zero
  rw [negTrainingSample_featureState hn hk hk3 j, ket_apply,
    ite_eq_right (basisBit_ne_zeroBits j).symm] at h
  exact Complex.ofReal_injective h.symm

theorem negTrainingSample_mem_no {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) (j : Fin n) :
    negTrainingSample n k hn j ∈ explicitOddKForrelation.no :=
  mem_explicitOddKForrelation_no.mpr
    ⟨negTrainingSample_isValidRestricted hn hk3 j, hk, hk3, by
      rw [negTrainingSample_phi hn hk hk3 j]; norm_num⟩

theorem negTrainingSample_inner_eq_zero {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    inner ℂ (negTrainingSample n k hn j₁).featureState
      (negTrainingSample n k hn j₂).featureState = 0 := by
  rw [negTrainingSample_featureState hn hk hk3 j₁, negTrainingSample_featureState hn hk hk3 j₂,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_eq_single (basisBit n j₂)]
  · have hne' : basisBit n j₂ ≠ basisBit n j₁ := fun h => hne (basisBit_injective n h).symm
    simp [hne']
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (mem_univ _) h

/-! ### Multi-hot encoding example (`main.tex:277`) -/

/-- Bit table for `exampleMultiHot3x3` (`main.tex:277`). -/
def exampleMultiHot3x3Bits : Fin 3 → Fin 3 → Bool :=
  ![rowOfFinset ({0, 2} : Finset (Fin 3)),
    zeroBits 3,
    rowOfFinset ({1} : Finset (Fin 3))]

/-- The paper's `n = 3, k = 3` multi-hot example (`main.tex:277`): `f₁(x) = (-1)^{x₁ x₃}`,
`f₂(x) = +1`, `f₃(x) = (-1)^{x₂}` encoded as `(1, 0, 1, 0, 0, 0, 0, 1, 0)ᵀ`. -/
abbrev exampleMultiHot3x3 : MultiHotInstance :=
  ⟨3, 3, exampleMultiHot3x3Bits⟩

theorem exampleMultiHot3x3_flatBits :
    exampleMultiHot3x3.flatBits = [true, false, true, false, false, false, false, true, false] := by
  rw [MultiHotInstance.flatBits_eq]
  simp [exampleMultiHot3x3Bits, rowOfFinset_apply, zeroBits_apply, List.finRange]

end Papers.arxiv_2207_05865
