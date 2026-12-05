module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.SparseOraclePrep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Sparse Hermitian Block-Encoding over 1- and 2-Qubit Gates

This module constructs a controlled block-encoding circuit `ctrlSparseBlockEncode` for any
`s`-sparse `2^m × 2^m` Hermitian matrix `H` given via `SparseAccess H s b scale` (Definition 1,
`main.tex:125-128`). Using exactly `4` oracle queries (`O_F`, `O_M`, `O_M`, `O_F⁻¹`) and at most
`9 * m + 24 * b + 71` elementary 1- and 2-qubit gates on `m + 3 * b + 10` clean ancillas, the
circuit acts as the identity when the control qubit `clk` is `|0⟩`, and implements the exact
block-encoding `⟨y, 0 | U | x, 0⟩ = (-i / α) H̃_{y, x}` when `clk` is `|1⟩`, where
`H̃ = sa.approxMatrix` is the `b`-bit rounded Hermitian matrix and
`α = blockAlpha m s b scale ≤ 8 s scale`.

## Main definitions

* `Papers.arxiv_2212_13969.sparseMidCircuit`: middle controlled bit-selection and sign/phase
  gadget (`20 * b + 67` elementary gates, `0` queries).
* `Papers.arxiv_2212_13969.ctrlSwapRegCircuit`: controlled register SWAP between `sys` and `col`
  (`7 * m` elementary gates, `0` queries).
* `Papers.arxiv_2212_13969.ctrlSparseBlockEncode`: controlled sparse block-encoding oracle
  circuit using `4` oracle queries and `≤ 9 * m + 24 * b + 71` elementary gates.

## Main results

* `Papers.arxiv_2212_13969.queryCount_ctrlSparseBlockEncode`: exact query count `4`.
* `Papers.arxiv_2212_13969.gateCount_ctrlSparseBlockEncode_le`: gate count
  `≤ 9 * m + 24 * b + 71`.
* `Papers.arxiv_2212_13969.ctrlSparseBlockEncode_eval_clk_false`: acts as the identity when
  `clk = false` and ancillas are initialized to `|0⟩`.
* `Papers.arxiv_2212_13969.ctrlSparseBlockEncode_block_clk_true`: exact block matrix element
  `(-i / α) * sa.approxMatrix (y ∘ sys) (x ∘ sys)` when `clk = true`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Middle controlled bit-selection, sign/phase gadget, and controlled SWAP -/

/-- Middle controlled bit-selection and sign/phase circuit (`0` queries, `20 * b + 67` gates):
acts as the identity when `clk = false` and `tmpCtrl = false`; when `clk = true`, `pow = |e_q⟩`,
and `flag = tmpRe = tmpIm = tmpCtrl = false`, multiplies by the exact phase of
`(-i) * star(entry(c, sign))` and sets `flag := !magnitude_bit(c, q)`. -/
noncomputable def sparseMidCircuit {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) : OracleCircuit oracles N :=
  let lookupRe : OracleCircuit oracles N :=
    bitLookupLoop reg 1 (by omega) reg.tmpRe
      reg.pow_ne_tmpRe reg.val_ne_tmpRe (b + 1) le_rfl
  let lookupIm : OracleCircuit oracles N :=
    bitLookupLoop reg (b + 3) (by omega) reg.tmpIm
      reg.pow_ne_tmpIm reg.val_ne_tmpIm (b + 1) le_rfl
  let flagUpdate : OracleCircuit oracles N :=
    elem2 Gate.cnot reg.clk reg.flag reg.clk_ne_flag ++
    elem1 Gate.not reg.cbit ++
    toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
      reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
    toffoliCircuit reg.tmpCtrl reg.tmpRe reg.flag
      reg.tmpRe_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpRe.symm ++
    toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
      reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
    elem1 Gate.not reg.cbit ++
    toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
      reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
    toffoliCircuit reg.tmpCtrl reg.tmpIm reg.flag
      reg.tmpIm_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpIm.symm ++
    toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
      reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl
  let phaseGates : OracleCircuit oracles N :=
    elem1 (gatePhase (-Real.pi / 2)) reg.clk ++
    elem2 (Gate.controlled (gatePhase (-Real.pi / 2))) reg.clk reg.cbit reg.clk_ne_cbit ++
    elem1 Gate.not reg.cbit ++
    ccGateCircuit (gatePhase (Real.pi / 2)) reg.clk reg.cbit (reg.val ⟨0, by omega⟩)
      reg.clk_ne_cbit (reg.clk_ne_val _) (reg.val_ne_cbit _).symm ++
    elem1 Gate.not reg.cbit ++
    ccGateCircuit (gatePhase (Real.pi / 2)) reg.clk reg.cbit (reg.val ⟨b + 2, by omega⟩)
      reg.clk_ne_cbit (reg.clk_ne_val _) (reg.val_ne_cbit _).symm
  lookupRe ++ lookupIm ++ flagUpdate ++ lookupIm ++ lookupRe ++ phaseGates

@[simp]
theorem queryCount_sparseMid {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (sparseMidCircuit (oracles := oracles) reg) = 0 := by
  simp [sparseMidCircuit, queryCount_bitLookupLoop]

theorem gateCount_sparseMid {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (sparseMidCircuit (oracles := oracles) reg) = 20 * b + 67 := by
  simp only [sparseMidCircuit, OracleCircuit.gateCount_append, gateCount_bitLookupLoop,
    gateCount_elem1, gateCount_elem2, gateCount_toffoliCircuit, gateCount_ccGateCircuit]
  omega

/-- Helper: `gatePhase θ` acts diagonally on a basis state `|x⟩`. -/
private theorem elem1_gatePhase_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (θ : ℝ) (w : Fin n) (x : Fin n → Bool) :
    OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase θ) w) (ket x) =
      (if x w then Complex.exp (Complex.I * (θ : ℂ)) else 1) • ket x := by
  rw [elem1_eval_ket]
  cases hxw : x w
  · have hupd : Function.update x w false = x := Function.update_eq_self_iff.mpr hxw.symm
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [gatePhase_apply, hupd, hne]
  · have hupd : Function.update x w true = x := Function.update_eq_self_iff.mpr hxw.symm
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [gatePhase_apply, hupd, hne]

/-- Helper: `gatePhase (π/2) * gatePhase (π/2) = gatePhase π` acts as `-1` on `|1⟩`. -/
private theorem gatePhase_half_pi_sq :
    gatePhase (Real.pi / 2) * gatePhase (Real.pi / 2) = gatePhase Real.pi := by
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, gatePhase_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hyx : y = x
  · subst hyx
    cases hy0 : y 0
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp [hyx]

/-- When `clk = false` and `tmpCtrl = false`, `sparseMidCircuit` acts as the identity. -/
theorem sparseMidCircuit_eval_clk_false {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (x : Fin N → Bool)
    (hclk : x reg.clk = false) (hctrl : x reg.tmpCtrl = false) :
    OracleCircuit.eval (sparseMidCircuit (oracles := oracles) reg) (ket x) = ket x := by
  unfold sparseMidCircuit
  simp only [OracleCircuit.eval_append]
  set LRe := bitLookupLoop (oracles := oracles) reg 1 (by omega) reg.tmpRe
    reg.pow_ne_tmpRe reg.val_ne_tmpRe (b + 1) le_rfl
  set LIm := bitLookupLoop (oracles := oracles) reg (b + 3) (by omega) reg.tmpIm
    reg.pow_ne_tmpIm reg.val_ne_tmpIm (b + 1) le_rfl
  obtain ⟨y, hy_eq, hy_clk, hy_ctrl⟩ : ∃ y : Fin N → Bool,
      OracleCircuit.eval LIm (OracleCircuit.eval LRe (ket x)) = ket y ∧
      y reg.clk = false ∧ y reg.tmpCtrl = false := by
    dsimp only [LRe, LIm]
    rw [bitLookupLoop_eval_ket, bitLookupLoop_eval_ket]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [Function.update_of_ne reg.clk_ne_tmpIm, Function.update_of_ne reg.clk_ne_tmpRe, hclk]
    · rw [Function.update_of_ne reg.tmpIm_ne_tmpCtrl.symm,
        Function.update_of_ne reg.tmpRe_ne_tmpCtrl.symm, hctrl]
  have hflag_id :
      OracleCircuit.eval (elem2 (oracles := oracles) Gate.cnot reg.clk reg.flag reg.clk_ne_flag ++
        elem1 Gate.not reg.cbit ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        toffoliCircuit reg.tmpCtrl reg.tmpRe reg.flag
          reg.tmpRe_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpRe.symm ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        elem1 Gate.not reg.cbit ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        toffoliCircuit reg.tmpCtrl reg.tmpIm reg.flag
          reg.tmpIm_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpIm.symm ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl)
        (ket y) = ket y := by
    have hclk1 : Function.update y reg.cbit (!y reg.cbit) reg.clk = false := by
      rw [Function.update_of_ne reg.clk_ne_cbit, hy_clk]
    have hctrl1 : Function.update y reg.cbit (!y reg.cbit) reg.tmpCtrl = false := by
      rw [Function.update_of_ne reg.cbit_ne_tmpCtrl.symm, hy_ctrl]
    have hupd_ctrl0 : Function.update y reg.tmpCtrl false = y :=
      Function.update_eq_self_iff.mpr hy_ctrl.symm
    have hupd_ctrl1 : Function.update (Function.update y reg.cbit (!y reg.cbit)) reg.tmpCtrl false =
        Function.update y reg.cbit (!y reg.cbit) :=
      Function.update_eq_self_iff.mpr hctrl1.symm
    simp only [OracleCircuit.eval_append, elem2_cnot_eval_ket, elem1_not_eval_ket,
      toffoliCircuit_eval_ket, hy_clk, hy_ctrl, hclk1, hctrl1, Bool.false_and, Bool.xor_false,
      hupd_ctrl0, hupd_ctrl1, Function.update_eq_self, Function.update_self, Bool.not_not,
      Function.update_idem]
  have hundo : OracleCircuit.eval LRe (OracleCircuit.eval LIm (ket y)) = ket x := by
    rw [← hy_eq]
    dsimp only [LRe, LIm]
    have hre := bitLookupLoop_eval_ket (oracles := oracles) reg 1 (by omega) reg.tmpRe
      reg.pow_ne_tmpRe reg.val_ne_tmpRe x (b + 1) le_rfl
    rw [hre, bitLookupLoop_twice_eval_ket, ← hre, bitLookupLoop_twice_eval_ket]
  have hphase_id :
      OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase (-Real.pi / 2)) reg.clk ++
        elem2 (Gate.controlled (gatePhase (-Real.pi / 2))) reg.clk reg.cbit reg.clk_ne_cbit ++
        elem1 Gate.not reg.cbit ++
        ccGateCircuit (gatePhase (Real.pi / 2)) reg.clk reg.cbit (reg.val ⟨0, by omega⟩)
          reg.clk_ne_cbit (reg.clk_ne_val _) (reg.val_ne_cbit _).symm ++
        elem1 Gate.not reg.cbit ++
        ccGateCircuit (gatePhase (Real.pi / 2)) reg.clk reg.cbit (reg.val ⟨b + 2, by omega⟩)
          reg.clk_ne_cbit (reg.clk_ne_val _) (reg.val_ne_cbit _).symm)
        (ket x) = ket x := by
    have hclk2 : Function.update x reg.cbit (!x reg.cbit) reg.clk = false := by
      rw [Function.update_of_ne reg.clk_ne_cbit, hclk]
    simp only [OracleCircuit.eval_append, elem1_gatePhase_eval_ket, elem2_controlled_eval_ket,
      elem1_not_eval_ket, ccGateCircuit_eval_ket, hclk, hclk2, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, one_smul, Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self]
  rw [hy_eq]
  have h1 := hflag_id
  simp only [OracleCircuit.eval_append] at h1
  rw [h1, hundo]
  have h2 := hphase_id
  simp only [OracleCircuit.eval_append] at h2
  exact h2

/-- Phase factor `(-i) * star(sign_c * i^c)` applied by `sparseMidCircuit` when `clk = true`. -/
noncomputable def entrySignPhase (cbit signRe signIm : Bool) : ℂ :=
  if cbit then (if signIm then 1 else -1)
  else (if signRe then Complex.I else -Complex.I)

/-- When `clk = true`, `pow = |e_{q₀}⟩`, and `flag = tmpRe = tmpIm = tmpCtrl = false`,
`sparseMidCircuit` applies `entrySignPhase` and flips `flag` to `!magBit(c, q₀)`. -/
theorem sparseMidCircuit_eval_clk_true {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (x : Fin N → Bool) (q₀ : Fin (b + 1))
    (hclk : x reg.clk = true)
    (hpow : ∀ q : Fin (b + 1), x (reg.pow q) = decide (q = q₀))
    (hflag : x reg.flag = false) (htRe : x reg.tmpRe = false)
    (htIm : x reg.tmpIm = false) (htCtrl : x reg.tmpCtrl = false) :
    let v : Fin (2 * (b + 2)) → Bool := x ∘ reg.val
    let magBit : Bool :=
      if x reg.cbit then v ⟨q₀.val + 1 + (b + 2), by omega⟩ else v ⟨q₀.val + 1, by omega⟩
    OracleCircuit.eval (sparseMidCircuit (oracles := oracles) reg) (ket x) =
      entrySignPhase (x reg.cbit) (v ⟨0, by omega⟩) (v ⟨b + 2, by omega⟩) •
        ket (Function.update x reg.flag (!magBit)) := by
  intro v magBit
  unfold sparseMidCircuit
  simp only [OracleCircuit.eval_append]
  set bRe := x (reg.val ⟨1 + q₀.val, by omega⟩)
  set bIm := x (reg.val ⟨(b + 3) + q₀.val, by omega⟩)
  rw [bitLookupLoop_eval_oneHot reg 1 (by omega) reg.tmpRe _ _ x q₀ hpow, htRe, Bool.false_xor]
  set y1 := Function.update x reg.tmpRe bRe
  have hpow1 : ∀ q : Fin (b + 1), y1 (reg.pow q) = decide (q = q₀) := by
    intro q; dsimp only [y1]; rw [Function.update_of_ne (reg.pow_ne_tmpRe q), hpow q]
  rw [bitLookupLoop_eval_oneHot reg (b + 3) (by omega) reg.tmpIm _ _ y1 q₀ hpow1]
  have hy1_im : y1 reg.tmpIm = false := by
    dsimp only [y1]; rw [Function.update_of_ne reg.tmpRe_ne_tmpIm.symm, htIm]
  have hy1_val : y1 (reg.val ⟨b + 3 + q₀.val, by omega⟩) = bIm := by
    dsimp only [y1]; rw [Function.update_of_ne (reg.val_ne_tmpRe _)]
  rw [hy1_im, hy1_val, Bool.false_xor]
  set y2 := Function.update y1 reg.tmpIm bIm
  have hne_clk_flag : reg.clk ≠ reg.flag := reg.clk_ne_flag
  have hne_clk_cbit : reg.clk ≠ reg.cbit := reg.clk_ne_cbit
  have hne_clk_ctrl : reg.clk ≠ reg.tmpCtrl := reg.clk_ne_tmpCtrl
  have hne_clk_re : reg.clk ≠ reg.tmpRe := reg.clk_ne_tmpRe
  have hne_clk_im : reg.clk ≠ reg.tmpIm := reg.clk_ne_tmpIm
  have hne_cbit_flag : reg.cbit ≠ reg.flag := reg.cbit_ne_flag
  have hne_cbit_ctrl : reg.cbit ≠ reg.tmpCtrl := reg.cbit_ne_tmpCtrl
  have hne_cbit_re : reg.cbit ≠ reg.tmpRe := reg.cbit_ne_tmpRe
  have hne_cbit_im : reg.cbit ≠ reg.tmpIm := reg.cbit_ne_tmpIm
  have hne_ctrl_flag : reg.tmpCtrl ≠ reg.flag := reg.flag_ne_tmpCtrl.symm
  have hne_ctrl_re : reg.tmpCtrl ≠ reg.tmpRe := reg.tmpRe_ne_tmpCtrl.symm
  have hne_ctrl_im : reg.tmpCtrl ≠ reg.tmpIm := reg.tmpIm_ne_tmpCtrl.symm
  have hne_re_flag : reg.tmpRe ≠ reg.flag := reg.flag_ne_tmpRe.symm
  have hne_im_flag : reg.tmpIm ≠ reg.flag := reg.flag_ne_tmpIm.symm
  have hne_re_im : reg.tmpRe ≠ reg.tmpIm := reg.tmpRe_ne_tmpIm
  have hy2_clk : y2 reg.clk = true := by
    simp [y2, y1, Function.update_of_ne hne_clk_im, Function.update_of_ne hne_clk_re, hclk]
  have hy2_flag : y2 reg.flag = false := by
    simp [y2, y1, Function.update_of_ne hne_im_flag.symm,
      Function.update_of_ne hne_re_flag.symm, hflag]
  have hy2_cbit : y2 reg.cbit = x reg.cbit := by
    simp [y2, y1, Function.update_of_ne hne_cbit_im, Function.update_of_ne hne_cbit_re]
  have hy2_ctrl : y2 reg.tmpCtrl = false := by
    simp [y2, y1, Function.update_of_ne hne_ctrl_im, Function.update_of_ne hne_ctrl_re, htCtrl]
  have hy2_re : y2 reg.tmpRe = bRe := by
    simp [y2, y1, Function.update_of_ne hne_re_im]
  have hy2_im : y2 reg.tmpIm = bIm := by simp [y2]
  have hmag_eq : (if x reg.cbit then bIm else bRe) = magBit := by
    simp only [magBit, bIm, bRe, v, Function.comp_apply]
    congr 1
    · congr 1; congr 1; ext; simp; omega
    · congr 1; congr 1; ext; simp; omega
  have hflag_step :
      OracleCircuit.eval (elem2 (oracles := oracles) Gate.cnot reg.clk reg.flag reg.clk_ne_flag ++
        elem1 Gate.not reg.cbit ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        toffoliCircuit reg.tmpCtrl reg.tmpRe reg.flag
          reg.tmpRe_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpRe.symm ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        elem1 Gate.not reg.cbit ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl ++
        toffoliCircuit reg.tmpCtrl reg.tmpIm reg.flag
          reg.tmpIm_ne_tmpCtrl.symm reg.flag_ne_tmpCtrl.symm reg.flag_ne_tmpIm.symm ++
        toffoliCircuit reg.clk reg.cbit reg.tmpCtrl
          reg.clk_ne_cbit reg.clk_ne_tmpCtrl reg.cbit_ne_tmpCtrl)
        (ket y2) = ket (Function.update y2 reg.flag (!magBit)) := by
    simp only [OracleCircuit.eval_append, elem2_cnot_eval_ket, elem1_not_eval_ket,
      toffoliCircuit_eval_ket]
    congr 1
    ext w
    simp only [Function.update_apply, hy2_clk, hy2_flag, hy2_cbit, hy2_ctrl, hy2_re, hy2_im,
      hne_clk_flag, hne_clk_cbit, hne_clk_ctrl, hne_cbit_flag, hne_cbit_ctrl, hne_ctrl_flag,
      hne_re_flag, hne_im_flag, hne_cbit_flag.symm, hne_cbit_ctrl.symm, hne_ctrl_flag.symm,
      hne_cbit_re.symm, hne_cbit_im.symm, hne_ctrl_re.symm, hne_ctrl_im.symm,
      ↓reduceIte, Bool.false_xor, Bool.true_and, Bool.not_not, ← hmag_eq]
    by_cases hw_ctrl : w = reg.tmpCtrl
    · subst hw_ctrl
      simp only [hne_ctrl_flag, hy2_ctrl, ↓reduceIte]
      cases x reg.cbit <;> simp
    · by_cases hw_flag : w = reg.flag
      · subst hw_flag
        simp only [hw_ctrl, ↓reduceIte]
        cases x reg.cbit <;> cases bRe <;> cases bIm <;> rfl
      · by_cases hw_cbit : w = reg.cbit
        · subst hw_cbit
          simp [hw_ctrl, hw_flag, hy2_cbit]
        · simp [hw_ctrl, hw_flag, hw_cbit]
  have hf1 := hflag_step
  simp only [OracleCircuit.eval_append] at hf1
  rw [hf1]
  set y3 := Function.update y2 reg.flag (!magBit)
  have hpow3 : ∀ q : Fin (b + 1), y3 (reg.pow q) = decide (q = q₀) := by
    intro q
    simp [y3, y2, y1, Function.update_of_ne (reg.pow_ne_flag q),
      Function.update_of_ne (reg.pow_ne_tmpIm q), Function.update_of_ne (reg.pow_ne_tmpRe q),
      hpow q]
  rw [bitLookupLoop_eval_oneHot reg (b + 3) (by omega) reg.tmpIm _ _ y3 q₀ hpow3]
  have hy3_im : y3 reg.tmpIm = bIm := by
    simp [y3, Function.update_of_ne hne_im_flag, hy2_im]
  have hy3_valIm : y3 (reg.val ⟨b + 3 + q₀.val, by omega⟩) = bIm := by
    simp [y3, y2, y1, Function.update_of_ne (reg.val_ne_flag _),
      Function.update_of_ne (reg.val_ne_tmpIm _), Function.update_of_ne (reg.val_ne_tmpRe _), bIm]
  rw [hy3_im, hy3_valIm, Bool.xor_self]
  set y4 := Function.update y3 reg.tmpIm false
  have hpow4 : ∀ q : Fin (b + 1), y4 (reg.pow q) = decide (q = q₀) := by
    intro q
    dsimp only [y4]; rw [Function.update_of_ne (reg.pow_ne_tmpIm q), hpow3 q]
  rw [bitLookupLoop_eval_oneHot reg 1 (by omega) reg.tmpRe _ _ y4 q₀ hpow4]
  have hy4_re : y4 reg.tmpRe = bRe := by
    simp [y4, y3, Function.update_of_ne hne_re_im, Function.update_of_ne hne_re_flag, hy2_re]
  have hy4_valRe : y4 (reg.val ⟨1 + q₀.val, by omega⟩) = bRe := by
    simp [y4, y3, y2, y1, Function.update_of_ne (reg.val_ne_tmpIm _),
      Function.update_of_ne (reg.val_ne_flag _), Function.update_of_ne (reg.val_ne_tmpRe _), bRe]
  rw [hy4_re, hy4_valRe, Bool.xor_self]
  have hy5_eq : Function.update y4 reg.tmpRe false = Function.update x reg.flag (!magBit) := by
    ext w
    by_cases hw_re : w = reg.tmpRe
    · subst hw_re; simp [Function.update_of_ne hne_re_flag, htRe]
    · by_cases hw_im : w = reg.tmpIm
      · subst hw_im; simp [y4, hw_re, Function.update_of_ne hne_im_flag, htIm]
      · by_cases hw_f : w = reg.flag
        · subst hw_f; simp [y4, y3, hw_re, hw_im]
        · simp [y4, y3, y2, y1, hw_re, hw_im, hw_f]
  rw [hy5_eq]
  set z := Function.update x reg.flag (!magBit)
  have hz_clk : z reg.clk = true := by
    dsimp only [z]; rw [Function.update_of_ne hne_clk_flag, hclk]
  have hz_cbit : z reg.cbit = x reg.cbit := by
    dsimp only [z]; rw [Function.update_of_ne hne_cbit_flag]
  have hz_v0 : z (reg.val ⟨0, by omega⟩) = v ⟨0, by omega⟩ := by
    dsimp only [z]; rw [Function.update_of_ne (reg.val_ne_flag _)]; rfl
  have hz_vb : z (reg.val ⟨b + 2, by omega⟩) = v ⟨b + 2, by omega⟩ := by
    dsimp only [z]; rw [Function.update_of_ne (reg.val_ne_flag _)]; rfl
  have hexp_neg_half : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have h1 : Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [elem1_gatePhase_eval_ket, hz_clk]
  simp only [↓reduceIte, hexp_neg_half, map_smul]
  rw [elem2_controlled_eval_ket, hz_clk]
  simp only [↓reduceIte]
  rw [elem1_gatePhase_eval_ket, hz_cbit, hexp_neg_half, map_smul, map_smul, elem1_not_eval_ket,
    map_smul, map_smul, ccGateCircuit_eval_ket, gatePhase_half_pi_sq]
  have hzc_clk : Function.update z reg.cbit (!z reg.cbit) reg.clk = true := by
    rw [Function.update_of_ne hne_clk_cbit, hz_clk]
  have hzc_cbit : Function.update z reg.cbit (!z reg.cbit) reg.cbit = !x reg.cbit := by
    rw [Function.update_self, hz_cbit]
  have hzc_v0 : Function.update z reg.cbit (!z reg.cbit) (reg.val ⟨0, by omega⟩) =
      v ⟨0, by omega⟩ := by
    rw [Function.update_of_ne (reg.val_ne_cbit _), hz_v0]
  rw [hzc_clk, hzc_cbit, Bool.true_and]
  have hphase_re : (if (!x reg.cbit) = true then
      OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase Real.pi) (reg.val ⟨0, by omega⟩))
        (ket (Function.update z reg.cbit (!z reg.cbit)))
      else ket (Function.update z reg.cbit (!z reg.cbit))) =
      (if (!x reg.cbit) && v ⟨0, by omega⟩ then (-1 : ℂ) else 1) •
        ket (Function.update z reg.cbit (!z reg.cbit)) := by
    rcases Bool.eq_false_or_eq_true (x reg.cbit) with hc | hc
    · rw [hc]; simp
    · rw [hc]
      simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
      rw [elem1_gatePhase_eval_ket, hzc_v0, hexp_pi]
  rw [hphase_re, map_smul, map_smul, elem1_not_eval_ket]
  have hundo_cbit : Function.update (Function.update z reg.cbit (!z reg.cbit)) reg.cbit
      (!(Function.update z reg.cbit (!z reg.cbit) reg.cbit)) = z := by
    simp [Function.update_self, Function.update_idem]
  rw [hundo_cbit, ccGateCircuit_eval_ket, gatePhase_half_pi_sq, hz_clk, hz_cbit, Bool.true_and]
  have hphase_im : (if x reg.cbit = true then
      OracleCircuit.eval
        (elem1 (oracles := oracles) (gatePhase Real.pi) (reg.val ⟨b + 2, by omega⟩)) (ket z)
      else ket z) =
      (if x reg.cbit && v ⟨b + 2, by omega⟩ then (-1 : ℂ) else 1) • ket z := by
    rcases Bool.eq_false_or_eq_true (x reg.cbit) with hc | hc
    · rw [hc]
      simp only [Bool.true_and, ↓reduceIte]
      rw [elem1_gatePhase_eval_ket, hz_vb, hexp_pi]
    · rw [hc]; simp
  rw [hphase_im, smul_smul, smul_smul, smul_smul]
  congr 1
  unfold entrySignPhase
  cases x reg.cbit <;> cases v ⟨0, by omega⟩ <;> cases v ⟨b + 2, by omega⟩ <;> simp

/-- Controlled SWAP of registers `sys` and `col` controlled on `clk` (`0` queries,
`7 * m` gates). -/
noncomputable def ctrlSwapRegAux {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) : (s : ℕ) → s ≤ m → OracleCircuit oracles N
  | 0, _ => []
  | s' + 1, hs =>
    ctrlSwapRegAux reg s' (by omega) ++
    cswapCircuit reg.clk (reg.sys ⟨s', hs⟩) (reg.col ⟨s', hs⟩)
      (reg.clk_ne_sys _) (reg.clk_ne_col _) (reg.sys_ne_col _ _)

/-- Full controlled SWAP circuit between `sys` and `col` (`7 * m` elementary gates, `0` queries). -/
noncomputable def ctrlSwapRegCircuit {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) : OracleCircuit oracles N :=
  ctrlSwapRegAux reg m le_rfl

theorem queryCount_ctrlSwapRegAux {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    ∀ (s : ℕ) (hs : s ≤ m),
      OracleCircuit.queryCount (ctrlSwapRegAux (oracles := oracles) reg s hs) = 0
  | 0, _ => by simp [ctrlSwapRegAux]
  | s' + 1, hs => by
    simp [ctrlSwapRegAux, queryCount_ctrlSwapRegAux reg s' (by omega)]

theorem gateCount_ctrlSwapRegAux {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    ∀ (s : ℕ) (hs : s ≤ m),
      OracleCircuit.gateCount (ctrlSwapRegAux (oracles := oracles) reg s hs) = 7 * s
  | 0, _ => by simp [ctrlSwapRegAux]
  | s' + 1, hs => by
    simp only [ctrlSwapRegAux, OracleCircuit.gateCount_append, gateCount_cswapCircuit,
      gateCount_ctrlSwapRegAux reg s' (by omega)]
    omega

@[simp]
theorem queryCount_ctrlSwapReg {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (ctrlSwapRegCircuit (oracles := oracles) reg) = 0 :=
  queryCount_ctrlSwapRegAux reg m le_rfl

@[simp]
theorem gateCount_ctrlSwapReg {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (ctrlSwapRegCircuit (oracles := oracles) reg) = 7 * m :=
  gateCount_ctrlSwapRegAux reg m le_rfl

theorem ctrlSwapRegCircuit_eval_clk_false {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (x : Fin N → Bool) (hclk : x reg.clk = false) :
    OracleCircuit.eval (ctrlSwapRegCircuit (oracles := oracles) reg) (ket x) = ket x := by
  have haux : ∀ (s : ℕ) (hs : s ≤ m),
      OracleCircuit.eval (ctrlSwapRegAux (oracles := oracles) reg s hs) (ket x) = ket x := by
    intro s
    induction s with
    | zero => intro _; simp [ctrlSwapRegAux]
    | succ s' ih =>
      intro hs
      simp only [ctrlSwapRegAux, OracleCircuit.eval_append]
      rw [ih (by omega), cswapCircuit_eval_ket, hclk]
      rfl
  exact haux m le_rfl

theorem ctrlSwapRegCircuit_eval_clk_true {oracles : Set (Σ k, Gate k)} {m b N : ℕ}
    (reg : SparseReg m b N) (x : Fin N → Bool) (hclk : x reg.clk = true) :
    OracleCircuit.eval (ctrlSwapRegCircuit (oracles := oracles) reg) (ket x) =
      ket (setWires (setWires x reg.sys (x ∘ reg.col)) reg.col (x ∘ reg.sys)) := by
  have haux : ∀ (s : ℕ) (hs : s ≤ m),
      OracleCircuit.eval (ctrlSwapRegAux (oracles := oracles) reg s hs) (ket x) =
        ket (fun w ↦
          if h1 : ∃ i : Fin m, i.val < s ∧ reg.sys i = w then x (reg.col h1.choose)
          else if h2 : ∃ i : Fin m, i.val < s ∧ reg.col i = w then x (reg.sys h2.choose)
          else x w) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp [ctrlSwapRegAux]
    | succ s' ih =>
      intro hs
      simp only [ctrlSwapRegAux, OracleCircuit.eval_append]
      rw [ih (by omega)]
      set y : Fin N → Bool := fun w ↦
        if h1 : ∃ i : Fin m, i.val < s' ∧ reg.sys i = w then x (reg.col h1.choose)
        else if h2 : ∃ i : Fin m, i.val < s' ∧ reg.col i = w then x (reg.sys h2.choose)
        else x w
      rw [cswapCircuit_eval_ket]
      have hy_clk : y reg.clk = true := by
        have h1 : ¬ ∃ i : Fin m, i.val < s' ∧ reg.sys i = reg.clk :=
          fun ⟨i, _, hi⟩ ↦ reg.clk_ne_sys i hi.symm
        have h2 : ¬ ∃ i : Fin m, i.val < s' ∧ reg.col i = reg.clk :=
          fun ⟨i, _, hi⟩ ↦ reg.clk_ne_col i hi.symm
        simp [y, h1, h2, hclk]
      have hy_sys : y (reg.sys ⟨s', hs⟩) = x (reg.sys ⟨s', hs⟩) := by
        have h2 : ¬ ∃ i : Fin m, i.val < s' ∧ reg.col i = reg.sys ⟨s', hs⟩ :=
          fun ⟨i, _, hi⟩ ↦ reg.sys_ne_col _ _ hi.symm
        simp [y, h2]
      have hy_col : y (reg.col ⟨s', hs⟩) = x (reg.col ⟨s', hs⟩) := by
        have h1 : ¬ ∃ i : Fin m, i.val < s' ∧ reg.sys i = reg.col ⟨s', hs⟩ :=
          fun ⟨i, _, hi⟩ ↦ reg.sys_ne_col _ _ hi
        simp [y, h1]
      rw [hy_clk, hy_sys, hy_col]
      simp only [↓reduceIte]
      congr 1
      ext w
      by_cases hw1 : w = reg.col ⟨s', hs⟩
      · subst hw1
        rw [Function.update_self]
        have h1 : ¬ ∃ i : Fin m, i.val < s' + 1 ∧ reg.sys i = reg.col ⟨s', hs⟩ :=
          fun ⟨i, _, hi⟩ ↦ reg.sys_ne_col i ⟨s', hs⟩ hi
        have h2 : ∃ i : Fin m, i.val < s' + 1 ∧ reg.col i = reg.col ⟨s', hs⟩ :=
          ⟨⟨s', hs⟩, by dsimp; omega, rfl⟩
        have hch : h2.choose = ⟨s', hs⟩ := reg.col.injective h2.choose_spec.2
        simp only [eq_false h1, eq_true h2, ↓reduceDIte, hch]
      · rw [Function.update_of_ne hw1]
        by_cases hw2 : w = reg.sys ⟨s', hs⟩
        · subst hw2
          rw [Function.update_self]
          have h1 : ∃ i : Fin m, i.val < s' + 1 ∧ reg.sys i = reg.sys ⟨s', hs⟩ :=
            ⟨⟨s', hs⟩, by dsimp; omega, rfl⟩
          have hch : h1.choose = ⟨s', hs⟩ := reg.sys.injective h1.choose_spec.2
          simp only [eq_true h1, ↓reduceDIte, hch]
        · rw [Function.update_of_ne hw2]
          have hiff1 : (∃ i : Fin m, i.val < s' + 1 ∧ reg.sys i = w) ↔
              (∃ i : Fin m, i.val < s' ∧ reg.sys i = w) := by
            constructor
            · rintro ⟨i, hi, heq⟩
              refine ⟨i, ?_, heq⟩
              by_contra hge
              have : i = ⟨s', hs⟩ := Fin.ext (by dsimp; omega)
              rw [this] at heq; exact hw2 heq.symm
            · rintro ⟨i, hi, heq⟩; exact ⟨i, by omega, heq⟩
          have hiff2 : (∃ i : Fin m, i.val < s' + 1 ∧ reg.col i = w) ↔
              (∃ i : Fin m, i.val < s' ∧ reg.col i = w) := by
            constructor
            · rintro ⟨i, hi, heq⟩
              refine ⟨i, ?_, heq⟩
              by_contra hge
              have : i = ⟨s', hs⟩ := Fin.ext (by dsimp; omega)
              rw [this] at heq; exact hw1 heq.symm
            · rintro ⟨i, hi, heq⟩; exact ⟨i, by omega, heq⟩
          by_cases e1 : ∃ i : Fin m, i.val < s' ∧ reg.sys i = w
          · have e1' := hiff1.mpr e1
            have hch : e1'.choose = e1.choose :=
              reg.sys.injective (e1'.choose_spec.2.trans e1.choose_spec.2.symm)
            simp only [y, eq_true e1, eq_true e1', ↓reduceDIte, hch]
          · have ne1' : ¬ ∃ i : Fin m, i.val < s' + 1 ∧ reg.sys i = w := fun h ↦ e1 (hiff1.mp h)
            by_cases e2 : ∃ i : Fin m, i.val < s' ∧ reg.col i = w
            · have e2' := hiff2.mpr e2
              have hch : e2'.choose = e2.choose :=
                reg.col.injective (e2'.choose_spec.2.trans e2.choose_spec.2.symm)
              simp only [y, eq_false e1, eq_false ne1', eq_true e2, eq_true e2', ↓reduceDIte, hch]
            · have ne2' : ¬ ∃ i : Fin m, i.val < s' + 1 ∧ reg.col i = w := fun h ↦ e2 (hiff2.mp h)
              simp only [y, eq_false e1, eq_false ne1', eq_false e2, eq_false ne2', ↓reduceDIte]
  rw [ctrlSwapRegCircuit, haux m le_rfl]
  congr 1
  ext w
  simp only [Fin.isLt, true_and]
  by_cases hsys : ∃ i : Fin m, reg.sys i = w
  · obtain ⟨i, rfl⟩ := hsys
    have h1 : ∃ j : Fin m, reg.sys j = reg.sys i := ⟨i, rfl⟩
    have hch : h1.choose = i := reg.sys.injective h1.choose_spec
    rw [setWires_apply_of_not_mem _ reg.col _ (fun j hj ↦ reg.sys_ne_col i j hj.symm),
      setWires_apply_emb]
    simp only [eq_true h1, ↓reduceDIte, hch, Function.comp_apply]
  · by_cases hcol : ∃ i : Fin m, reg.col i = w
    · obtain ⟨i, rfl⟩ := hcol
      have h1 : ¬ ∃ j : Fin m, reg.sys j = reg.col i := fun ⟨j, hj⟩ ↦ reg.sys_ne_col j i hj
      have h2 : ∃ j : Fin m, reg.col j = reg.col i := ⟨i, rfl⟩
      have hch : h2.choose = i := reg.col.injective h2.choose_spec
      rw [setWires_apply_emb]
      simp only [eq_false h1, eq_true h2, ↓reduceDIte, hch, Function.comp_apply]
    · rw [setWires_apply_of_not_mem _ reg.col _ (fun j hj ↦ hcol ⟨j, hj⟩),
        setWires_apply_of_not_mem _ reg.sys _ (fun j hj ↦ hsys ⟨j, hj⟩)]
      simp only [eq_false hsys, eq_false hcol, ↓reduceDIte]

/-! ### Full controlled sparse block-encoding circuit `ctrlSparseBlockEncode` -/

/-- **Controlled sparse Hermitian block-encoding circuit**:
`Prep ++ O_F ++ O_M ++ Mid ++ O_M ++ ctrlSwap ++ O_F⁻¹ ++ Prep†`
using `4` oracle queries (`O_F, O_M, O_M, O_F⁻¹`) and at most `9 * m + 24 * b + 71` elementary
1- and 2-qubit gates. -/
noncomputable def ctrlSparseBlockEncode {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) : OracleCircuit (OracleCircuit.sparseOracles sa) N :=
  let prep := sparsePrepCircuit (oracles := OracleCircuit.sparseOracles sa) (s := s) reg
  prep ++
  oracleFStep sa reg ++
  oracleMStep sa reg ++
  sparseMidCircuit reg ++
  oracleMStep sa reg ++
  ctrlSwapRegCircuit reg ++
  oracleFInvStep sa reg ++
  OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa) prep

theorem queryCount_ctrlSparseBlockEncode {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.queryCount (ctrlSparseBlockEncode sa reg) = 4 := by
  simp [ctrlSparseBlockEncode]

theorem gateCount_ctrlSparseBlockEncode_le {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) :
    OracleCircuit.gateCount (ctrlSparseBlockEncode sa reg) ≤ 9 * m + 24 * b + 71 := by
  simp only [ctrlSparseBlockEncode, OracleCircuit.gateCount_append, OracleCircuit.gateCount_inv,
    gateCount_sparseMid, gateCount_ctrlSwapReg, gateCount_oracleFStep, gateCount_oracleFInvStep,
    gateCount_oracleMStep]
  have hp := gateCount_sparsePrep_le (oracles := OracleCircuit.sparseOracles sa) (s := s) reg
  omega

/-- **Identity on the `clk = false` subspace**: when `clk = false` and ancillas are zeroed,
`ctrlSparseBlockEncode` leaves `|x⟩` completely unchanged. -/
theorem ctrlSparseBlockEncode_eval_clk_false {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x : Fin N → Bool)
    (hclk : x reg.clk = false) (hanc : ∀ i, x (reg.anc i) = false) :
    OracleCircuit.eval (ctrlSparseBlockEncode sa reg) (ket x) = ket x := by
  unfold ctrlSparseBlockEncode
  simp only [OracleCircuit.eval_append]
  set prep := sparsePrepCircuit (oracles := OracleCircuit.sparseOracles sa) (s := s) reg
  have hmid_swap : ∀ v : Qubits N,
      (∀ z : Fin N → Bool, v.ofLp z ≠ 0 → z reg.clk = false ∧ z reg.tmpCtrl = false) →
      OracleCircuit.eval (ctrlSwapRegCircuit (oracles := OracleCircuit.sparseOracles sa) reg)
        (OracleCircuit.eval (oracleMStep sa reg)
          (OracleCircuit.eval (sparseMidCircuit (oracles := OracleCircuit.sparseOracles sa) reg)
            (OracleCircuit.eval (oracleMStep sa reg) v))) = v := by
    intro v hv
    rw [← sum_smul_ket v, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h0 : v.ofLp z = 0
    · simp [h0]
    · obtain ⟨hz_clk, hz_ctrl⟩ := hv z h0
      rw [map_smul, map_smul, map_smul, map_smul]
      congr 1
      have hM_pres :
          (setWires z reg.val ((z ∘ reg.val) + sa.entryBits (z ∘ reg.sys) (z ∘ reg.col)))
            reg.clk = false ∧
          (setWires z reg.val ((z ∘ reg.val) + sa.entryBits (z ∘ reg.sys) (z ∘ reg.col)))
            reg.tmpCtrl = false := by
        constructor
        · rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_val i).symm), hz_clk]
        · rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ reg.val_ne_tmpCtrl i), hz_ctrl]
      rw [oracleMStep_eval_ket, sparseMidCircuit_eval_clk_false reg _ hM_pres.1 hM_pres.2,
        ← oracleMStep_eval_ket, oracleMStep_cancel, ctrlSwapRegCircuit_eval_clk_false reg z hz_clk]
  have hsupp : ∀ z : Fin N → Bool,
      (OracleCircuit.eval (oracleFStep sa reg) (OracleCircuit.eval prep (ket x))).ofLp z ≠ 0 →
      z reg.clk = false ∧ z reg.tmpCtrl = false := by
    intro z hz
    rw [sparsePrepCircuit_eval_ket reg x hanc, map_smul, map_sum] at hz
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul] at hz
    by_contra hnot
    apply hz
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [map_smul, oracleFStep_eval_ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    set base := oneHotState reg.pow (Function.update (setWires x reg.col l) reg.cbit c) q
    have hne : z ≠ setWires base reg.col (sa.colIndex (base ∘ reg.sys) (base ∘ reg.col)) := by
      intro heq
      apply hnot
      rw [heq]
      constructor
      · rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_col i).symm)]
        dsimp only [base]
        rw [oneHotState_eq, setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_pow i).symm),
          Function.update_of_ne reg.clk_ne_cbit,
          setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_col i).symm), hclk]
      · rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ reg.col_ne_tmpCtrl i)]
        dsimp only [base]
        rw [oneHotState_eq, setWires_apply_of_not_mem _ _ _ (fun i ↦ reg.pow_ne_tmpCtrl i),
          Function.update_of_ne reg.cbit_ne_tmpCtrl.symm,
          setWires_apply_of_not_mem _ _ _ (fun i ↦ reg.col_ne_tmpCtrl i)]
        exact hanc _
    simp [hne]
  rw [hmid_swap _ hsupp, oracleFInv_cancel, oracleCircuit_inv_cancel]

/-- **Exact block-encoding matrix element on the `clk = true` subspace (with external-wire
orthogonality)**: for any basis states `x, y` with `x reg.clk = true` and zeroed ancillas,
`⟨y | U | x⟩ = (-i / blockAlpha m s b scale) * sa.approxMatrix (y ∘ sys) (x ∘ sys)` if `y` agrees
with `x` on every wire outside `(sys, anc)` (including `clk`), and `0` otherwise. -/
theorem ctrlSparseBlockEncode_block_clk_true_ite {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x y : Fin N → Bool)
    (hclk_x : x reg.clk = true)
    (hanc_x : ∀ i, x (reg.anc i) = false) (hanc_y : ∀ i, y (reg.anc i) = false) :
    inner ℂ (ket y) (OracleCircuit.eval (ctrlSparseBlockEncode sa reg) (ket x)) =
      if ∀ w, (∀ i, reg.sys i ≠ w) → (∀ i, reg.anc i ≠ w) → y w = x w then
        (-Complex.I / (blockAlpha m s b scale : ℂ)) * sa.approxMatrix (y ∘ reg.sys) (x ∘ reg.sys)
      else 0 := by
  set prep := sparsePrepCircuit (oracles := OracleCircuit.sparseOracles sa) (s := s) reg
  set O_F := oracleFStep sa reg
  set O_Fi := oracleFInvStep sa reg
  set O_M := oracleMStep sa reg
  set Mid := sparseMidCircuit (oracles := OracleCircuit.sparseOracles sa) reg
  set CSwap := ctrlSwapRegCircuit (oracles := OracleCircuit.sparseOracles sa) reg
  have hmove : inner ℂ (ket y) (OracleCircuit.eval (ctrlSparseBlockEncode sa reg) (ket x)) =
      inner ℂ (OracleCircuit.eval O_F (OracleCircuit.eval prep (ket y)))
        (OracleCircuit.eval CSwap (OracleCircuit.eval O_M (OracleCircuit.eval Mid
          (OracleCircuit.eval O_M
            (OracleCircuit.eval O_F (OracleCircuit.eval prep (ket x))))))) := by
    unfold ctrlSparseBlockEncode
    simp only [OracleCircuit.eval_append]
    rw [← (OracleCircuit.eval prep).inner_map_map]
    dsimp only [prep, O_F, O_Fi, O_M, Mid, CSwap]
    have hprep_inv : ∀ ψ : Qubits N,
        OracleCircuit.eval
          (sparsePrepCircuit (oracles := OracleCircuit.sparseOracles sa) (s := s) reg)
          (OracleCircuit.eval
            (OracleCircuit.inv (OracleCircuit.sparseOracles_inv_closed sa)
              (sparsePrepCircuit (oracles := OracleCircuit.sparseOracles sa) (s := s) reg)) ψ) =
          ψ := fun ψ ↦ by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    rw [hprep_inv, ← (OracleCircuit.eval (oracleFStep sa reg)).inner_map_map,
      oracleF_oracleFInv_cancel]
  rw [hmove]
  set r := sparsityBits m s
  set S_l := Finset.univ.filter (fun l : Fin m → Bool ↦ ∀ i : Fin m, r ≤ i.val → l i = false)
  set j := x ∘ reg.sys
  set j' := y ∘ reg.sys
  have hbra : OracleCircuit.eval O_F (OracleCircuit.eval prep (ket y)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1) •
        ∑ l' ∈ S_l, ∑ c' : Bool, ∑ q' : Fin (b + 1),
          ((Real.sqrt (dyadicWeights b q') : ℝ) : ℂ) •
            ket (oneHotState reg.pow
              (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q') := by
    rw [sparsePrepCircuit_eval_ket reg y hanc_y, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [map_smul, oracleFStep_eval_ket]
    congr 1; congr 1
    have hsys : oneHotState reg.pow (Function.update (setWires y reg.col l') reg.cbit c') q' ∘
        reg.sys = j' := by
      ext i
      rw [Function.comp_apply, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q ↦ (reg.sys_ne_pow i q).symm),
        Function.update_of_ne (reg.sys_ne_cbit i),
        setWires_apply_of_not_mem _ _ _ (fun k ↦ (reg.sys_ne_col i k).symm)]
      rfl
    have hcol : oneHotState reg.pow (Function.update (setWires y reg.col l') reg.cbit c') q' ∘
        reg.col = l' := by
      ext i
      rw [Function.comp_apply, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q ↦ (reg.col_ne_pow i q).symm),
        Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
    rw [hsys, hcol]
    ext w
    by_cases hw_col : ∃ i : Fin m, reg.col i = w
    · obtain ⟨i, rfl⟩ := hw_col
      rw [setWires_apply_emb, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q ↦ (reg.col_ne_pow i q).symm),
        Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
    · rw [setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
      by_cases hw_pow : ∃ i : Fin (b + 1), reg.pow i = w
      · obtain ⟨i, rfl⟩ := hw_pow
        simp [oneHotState_eq, setWires_apply_emb]
      · simp only [oneHotState_eq,
          setWires_apply_of_not_mem _ reg.pow _ (fun i hi ↦ hw_pow ⟨i, hi⟩)]
        by_cases hw_c : w = reg.cbit
        · subst hw_c; simp
        · simp [Function.update_of_ne hw_c,
            setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
  have hket : OracleCircuit.eval CSwap (OracleCircuit.eval O_M (OracleCircuit.eval Mid
      (OracleCircuit.eval O_M (OracleCircuit.eval O_F (OracleCircuit.eval prep (ket x)))))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1) •
        ∑ l ∈ S_l, ∑ c : Bool, ∑ q : Fin (b + 1),
          (((Real.sqrt (dyadicWeights b q) : ℝ) : ℂ) *
            entrySignPhase c (sa.entryBits j (sa.colIndex j l) ⟨0, by omega⟩)
              (sa.entryBits j (sa.colIndex j l) ⟨b + 2, by omega⟩)) •
            ket (Function.update
              (oneHotState reg.pow
                (Function.update
                  (setWires (setWires x reg.sys (sa.colIndex j l)) reg.col j) reg.cbit c) q)
              reg.flag
              (!(if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
                 else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩))) := by
    rw [sparsePrepCircuit_eval_ket reg x hanc_x]
    simp only [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_smul]
    congr 1
    set k := sa.colIndex j l
    set z0 := oneHotState reg.pow (Function.update (setWires x reg.col l) reg.cbit c) q
    have hOF : OracleCircuit.eval O_F (ket z0) =
        ket (oneHotState reg.pow (Function.update (setWires x reg.col k) reg.cbit c) q) := by
      rw [oracleFStep_eval_ket]
      have hsys : z0 ∘ reg.sys = j := by
        ext i
        rw [Function.comp_apply]
        dsimp only [z0]
        rw [oneHotState_eq,
          setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.sys_ne_pow i q').symm),
          Function.update_of_ne (reg.sys_ne_cbit i),
          setWires_apply_of_not_mem _ _ _ (fun i' ↦ (reg.sys_ne_col i i').symm)]
        rfl
      have hcol : z0 ∘ reg.col = l := by
        ext i
        rw [Function.comp_apply]
        dsimp only [z0]
        rw [oneHotState_eq,
          setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
          Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
      rw [hsys, hcol]
      congr 1; ext w
      by_cases hw_col : ∃ i : Fin m, reg.col i = w
      · obtain ⟨i, rfl⟩ := hw_col
        rw [setWires_apply_emb, oneHotState_eq,
          setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
          Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
      · rw [setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
        by_cases hw_pow : ∃ i : Fin (b + 1), reg.pow i = w
        · obtain ⟨i, rfl⟩ := hw_pow; simp [z0, oneHotState_eq, setWires_apply_emb]
        · simp only [z0, oneHotState_eq,
            setWires_apply_of_not_mem _ reg.pow _ (fun i hi ↦ hw_pow ⟨i, hi⟩)]
          by_cases hw_c : w = reg.cbit
          · subst hw_c; simp
          · simp [Function.update_of_ne hw_c,
              setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
    rw [hOF]
    set z1 := oneHotState reg.pow (Function.update (setWires x reg.col k) reg.cbit c) q
    have hz1_sys : z1 ∘ reg.sys = j := by
      ext i
      rw [Function.comp_apply]
      dsimp only [z1]
      rw [oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.sys_ne_pow i q').symm),
        Function.update_of_ne (reg.sys_ne_cbit i),
        setWires_apply_of_not_mem _ _ _ (fun i' ↦ (reg.sys_ne_col i i').symm)]
      rfl
    have hz1_col : z1 ∘ reg.col = k := by
      ext i
      rw [Function.comp_apply]
      dsimp only [z1]
      rw [oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
        Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
    have hz1_val : z1 ∘ reg.val = fun _ ↦ false := by
      ext i
      rw [Function.comp_apply]
      dsimp only [z1]
      rw [oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q' ↦ reg.pow_ne_val q' i),
        Function.update_of_ne (reg.val_ne_cbit i),
        setWires_apply_of_not_mem _ _ _ (fun i' ↦ reg.col_ne_val i' i)]
      exact hanc_x _
    rw [oracleMStep_eval_ket, hz1_sys, hz1_col, hz1_val]
    have hadd0 : (fun _ : Fin (2 * (b + 2)) ↦ false) + sa.entryBits j k = sa.entryBits j k := by
      ext i; simp only [Pi.add_apply]; cases sa.entryBits j k i <;> rfl
    rw [hadd0]
    set z2 := setWires z1 reg.val (sa.entryBits j k)
    have hz2_clk : z2 reg.clk = true := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_val i).symm), oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.clk_ne_pow q').symm),
        Function.update_of_ne reg.clk_ne_cbit,
        setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_col i).symm), hclk_x]
    have hz2_pow : ∀ q' : Fin (b + 1), z2 (reg.pow q') = decide (q' = q) := by
      intro q'
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.pow_ne_val q' i).symm),
        oneHotState_eq, setWires_apply_emb]
    have hz2_flag : z2 reg.flag = false := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ reg.val_ne_flag, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ reg.pow_ne_flag,
        Function.update_of_ne reg.cbit_ne_flag.symm,
        setWires_apply_of_not_mem _ _ _ reg.col_ne_flag]
      exact hanc_x _
    have hz2_tRe : z2 reg.tmpRe = false := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ reg.val_ne_tmpRe, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ reg.pow_ne_tmpRe,
        Function.update_of_ne reg.cbit_ne_tmpRe.symm,
        setWires_apply_of_not_mem _ _ _ reg.col_ne_tmpRe]
      exact hanc_x _
    have hz2_tIm : z2 reg.tmpIm = false := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ reg.val_ne_tmpIm, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ reg.pow_ne_tmpIm,
        Function.update_of_ne reg.cbit_ne_tmpIm.symm,
        setWires_apply_of_not_mem _ _ _ reg.col_ne_tmpIm]
      exact hanc_x _
    have hz2_tCtrl : z2 reg.tmpCtrl = false := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ reg.val_ne_tmpCtrl, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ reg.pow_ne_tmpCtrl,
        Function.update_of_ne reg.cbit_ne_tmpCtrl.symm,
        setWires_apply_of_not_mem _ _ _ reg.col_ne_tmpCtrl]
      exact hanc_x _
    have hz2_cbit : z2 reg.cbit = c := by
      dsimp only [z2, z1]
      rw [setWires_apply_of_not_mem _ _ _ reg.val_ne_cbit, oneHotState_eq,
        setWires_apply_of_not_mem _ _ _ reg.pow_ne_cbit, Function.update_self]
    have hz2_val : z2 ∘ reg.val = sa.entryBits j k := setWires_comp_self z1 reg.val _
    rw [sparseMidCircuit_eval_clk_true reg z2 q hz2_clk hz2_pow hz2_flag hz2_tRe hz2_tIm hz2_tCtrl,
      hz2_cbit, hz2_val, map_smul, map_smul]
    congr 1
    set fbit := !(if c then sa.entryBits j k ⟨q.val + 1 + (b + 2), by omega⟩
      else sa.entryBits j k ⟨q.val + 1, by omega⟩)
    rw [oracleMStep_eval_ket]
    have hz3_sys : Function.update z2 reg.flag fbit ∘ reg.sys = j := by
      ext i
      rw [Function.comp_apply, Function.update_of_ne (reg.sys_ne_flag i)]
      dsimp only [z2]
      rw [setWires_apply_of_not_mem _ _ _ (fun j' ↦ (reg.sys_ne_val i j').symm)]
      exact congrFun hz1_sys i
    have hz3_col : Function.update z2 reg.flag fbit ∘ reg.col = k := by
      ext i
      rw [Function.comp_apply, Function.update_of_ne (reg.col_ne_flag i)]
      dsimp only [z2]
      rw [setWires_apply_of_not_mem _ _ _ (fun j' ↦ (reg.col_ne_val i j').symm)]
      exact congrFun hz1_col i
    have hz3_val : Function.update z2 reg.flag fbit ∘ reg.val = sa.entryBits j k := by
      ext i
      rw [Function.comp_apply, Function.update_of_ne (reg.val_ne_flag i)]
      dsimp only [z2]
      rw [setWires_apply_emb]
    rw [hz3_sys, hz3_col, hz3_val]
    have hself_xor : sa.entryBits j k + sa.entryBits j k = fun _ ↦ false := by
      ext i; simp only [Pi.add_apply]; cases sa.entryBits j k i <;> rfl
    rw [hself_xor]
    have hz4_eq : setWires (Function.update z2 reg.flag fbit) reg.val (fun _ ↦ false) =
        Function.update z1 reg.flag fbit := by
      ext w
      by_cases hw_v : ∃ i : Fin (2 * (b + 2)), reg.val i = w
      · obtain ⟨i, rfl⟩ := hw_v
        rw [setWires_apply_emb, Function.update_of_ne (reg.val_ne_flag i)]
        exact (congrFun hz1_val i).symm
      · rw [setWires_apply_of_not_mem _ reg.val _ (fun i hi ↦ hw_v ⟨i, hi⟩)]
        by_cases hw_f : w = reg.flag
        · subst hw_f; simp
        · rw [Function.update_of_ne hw_f, Function.update_of_ne hw_f]
          dsimp only [z2]
          rw [setWires_apply_of_not_mem _ reg.val _ (fun i hi ↦ hw_v ⟨i, hi⟩)]
    rw [hz4_eq]
    have hz4_clk : Function.update z1 reg.flag fbit reg.clk = true := by
      rw [Function.update_of_ne reg.clk_ne_flag]
      dsimp only [z1]
      rw [oneHotState_eq, setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.clk_ne_pow q').symm),
        Function.update_of_ne reg.clk_ne_cbit,
        setWires_apply_of_not_mem _ _ _ (fun i ↦ (reg.clk_ne_col i).symm), hclk_x]
    rw [ctrlSwapRegCircuit_eval_clk_true reg _ hz4_clk]
    congr 1
    have hz4_sys : Function.update z1 reg.flag fbit ∘ reg.sys = j := by
      ext i; rw [Function.comp_apply, Function.update_of_ne (reg.sys_ne_flag i)]
      exact congrFun hz1_sys i
    have hz4_col : Function.update z1 reg.flag fbit ∘ reg.col = k := by
      ext i; rw [Function.comp_apply, Function.update_of_ne (reg.col_ne_flag i)]
      exact congrFun hz1_col i
    rw [hz4_sys, hz4_col]
    ext w
    by_cases hw_f : w = reg.flag
    · subst hw_f
      rw [setWires_apply_of_not_mem _ reg.col _ reg.col_ne_flag,
        setWires_apply_of_not_mem _ reg.sys _ reg.sys_ne_flag,
        Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hw_f]
      by_cases hw_col : ∃ i : Fin m, reg.col i = w
      · obtain ⟨i, rfl⟩ := hw_col
        rw [setWires_apply_emb, oneHotState_eq,
          setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
          Function.update_of_ne (reg.col_ne_cbit i), setWires_apply_emb]
      · rw [setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
        by_cases hw_sys : ∃ i : Fin m, reg.sys i = w
        · obtain ⟨i, rfl⟩ := hw_sys
          rw [setWires_apply_emb, oneHotState_eq,
            setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.sys_ne_pow i q').symm),
            Function.update_of_ne (reg.sys_ne_cbit i),
            setWires_apply_of_not_mem _ _ _ (fun i' ↦ (reg.sys_ne_col i i').symm),
            setWires_apply_emb]
        · rw [setWires_apply_of_not_mem _ reg.sys _ (fun i hi ↦ hw_sys ⟨i, hi⟩),
            Function.update_of_ne hw_f]
          by_cases hw_pow : ∃ i : Fin (b + 1), reg.pow i = w
          · obtain ⟨i, rfl⟩ := hw_pow; simp [z1, oneHotState_eq, setWires_apply_emb]
          · simp only [z1, oneHotState_eq,
              setWires_apply_of_not_mem _ reg.pow _ (fun i hi ↦ hw_pow ⟨i, hi⟩)]
            by_cases hw_c : w = reg.cbit
            · subst hw_c; simp
            · simp [Function.update_of_ne hw_c,
                setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩),
                setWires_apply_of_not_mem _ reg.sys _ (fun i hi ↦ hw_sys ⟨i, hi⟩)]
  rw [hbra, hket, inner_smul_left, inner_smul_right]
  have hsqrt_sq : (starRingEnd ℂ) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (r + 1)) = (((2 : ℝ) ^ r * 2 : ℝ) : ℂ)⁻¹ := by
    rw [map_pow, Complex.conj_ofReal, ← pow_add]
    have hpow : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ ((r + 1) + (r + 1)) =
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) ^ (r + 1) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul]
      congr 2; omega
    rw [hpow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, inv_pow,
      pow_succ]
    push_cast; rfl
  rw [← mul_assoc, hsqrt_sq]
  by_cases hext : ∀ w, (∀ i, reg.sys i ≠ w) → (∀ i, reg.anc i ≠ w) → y w = x w
  swap
  · simp only [eq_false hext, ↓reduceIte]
    push Not at hext
    obtain ⟨w₀, hw_sys, hw_anc, hne_w⟩ := hext
    have hket_zero : ∀ (l' : Fin m → Bool) (c' : Bool) (q' : Fin (b + 1))
        (l : Fin m → Bool) (c : Bool) (q : Fin (b + 1)),
        inner ℂ
          (ket (oneHotState reg.pow
            (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q'))
          (ket (Function.update
            (oneHotState reg.pow
              (Function.update (setWires (setWires x reg.sys (sa.colIndex j l)) reg.col j)
                reg.cbit c) q)
            reg.flag
            (!(if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
               else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩)))) = 0 := by
      intro l' c' q' l c q
      have hne_ket :
          oneHotState reg.pow
            (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q' ≠
          Function.update
            (oneHotState reg.pow
              (Function.update (setWires (setWires x reg.sys (sa.colIndex j l)) reg.col j)
                reg.cbit c) q)
            reg.flag
            (!(if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
               else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩)) := by
        intro heq
        have hw := congrFun heq w₀
        have hw_f : w₀ ≠ reg.flag := (hw_anc _).symm
        have hw_c : w₀ ≠ reg.cbit := (hw_anc _).symm
        have hw_pow : ∀ i : Fin (b + 1), reg.pow i ≠ w₀ := fun i ↦ hw_anc _
        have hw_col : ∀ i : Fin m, reg.col i ≠ w₀ := fun i ↦ hw_anc _
        rw [oneHotState_eq, setWires_apply_of_not_mem _ reg.pow _ hw_pow,
          Function.update_of_ne hw_c, setWires_apply_of_not_mem _ reg.col _ hw_col,
          Function.update_of_ne hw_f, oneHotState_eq,
          setWires_apply_of_not_mem _ reg.pow _ hw_pow, Function.update_of_ne hw_c,
          setWires_apply_of_not_mem _ reg.col _ hw_col,
          setWires_apply_of_not_mem _ reg.sys _ hw_sys] at hw
        exact hne_w hw
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = oneHotState reg.pow
          (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q'
      · subst hz; simp [ket_apply, hne_ket]
      · simp [ket_apply, hz]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hket_zero, mul_zero,
      Finset.sum_const_zero]
  simp only [eq_true hext, ↓reduceIte]
  have hket_inner : ∀ (l' : Fin m → Bool) (c' : Bool) (q' : Fin (b + 1))
      (l : Fin m → Bool) (c : Bool) (q : Fin (b + 1)),
      inner ℂ
        (ket (oneHotState reg.pow
          (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q'))
        (ket (Function.update
          (oneHotState reg.pow
            (Function.update (setWires (setWires x reg.sys (sa.colIndex j l)) reg.col j)
              reg.cbit c) q)
          reg.flag
          (!(if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
             else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩)))) =
      if sa.colIndex j l = j' ∧ sa.colIndex j' l' = j ∧ c = c' ∧ q = q' ∧
         (if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
          else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩) = true
      then (1 : ℂ) else 0 := by
    intro l' c' q' l c q
    have hket_eq : ∀ a b : Fin N → Bool,
        inner ℂ (ket a) (ket b) = if a = b then (1 : ℂ) else 0 := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b]
      · simp [ket_apply, eq_comm]
      · intro z _ hzb; simp [ket_apply, hzb]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hket_eq]
    set lhs := oneHotState reg.pow
      (Function.update (setWires y reg.col (sa.colIndex j' l')) reg.cbit c') q'
    set mag := if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
      else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩
    set rhs := Function.update
      (oneHotState reg.pow
        (Function.update (setWires (setWires x reg.sys (sa.colIndex j l)) reg.col j)
          reg.cbit c) q)
      reg.flag (!mag)
    have hiff : lhs = rhs ↔
        sa.colIndex j l = j' ∧ sa.colIndex j' l' = j ∧ c = c' ∧ q = q' ∧ mag = true := by
      constructor
      · intro heq
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · ext i
          have h := congrFun heq (reg.sys i)
          dsimp only [lhs, rhs] at h
          rw [oneHotState_eq, oneHotState_eq,
            Function.update_of_ne (reg.sys_ne_flag i),
            setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.sys_ne_pow i q').symm),
            setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.sys_ne_pow i q').symm),
            Function.update_of_ne (reg.sys_ne_cbit i),
            Function.update_of_ne (reg.sys_ne_cbit i),
            setWires_apply_of_not_mem _ _ _ (fun i' ↦ (reg.sys_ne_col i i').symm),
            setWires_apply_of_not_mem _ _ _ (fun i' ↦ (reg.sys_ne_col i i').symm),
            setWires_apply_emb] at h
          exact h.symm
        · ext i
          have h := congrFun heq (reg.col i)
          dsimp only [lhs, rhs] at h
          rw [oneHotState_eq, oneHotState_eq,
            Function.update_of_ne (reg.col_ne_flag i),
            setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
            setWires_apply_of_not_mem _ _ _ (fun q' ↦ (reg.col_ne_pow i q').symm),
            Function.update_of_ne (reg.col_ne_cbit i),
            Function.update_of_ne (reg.col_ne_cbit i),
            setWires_apply_emb, setWires_apply_emb] at h
          exact h
        · have h := congrFun heq reg.cbit
          dsimp only [lhs, rhs] at h
          rw [oneHotState_eq, oneHotState_eq,
            Function.update_of_ne reg.cbit_ne_flag,
            setWires_apply_of_not_mem _ _ _ reg.pow_ne_cbit,
            setWires_apply_of_not_mem _ _ _ reg.pow_ne_cbit,
            Function.update_self, Function.update_self] at h
          exact h.symm
        · have h := congrFun heq (reg.pow q)
          dsimp only [lhs, rhs] at h
          rw [oneHotState_eq, oneHotState_eq,
            Function.update_of_ne (reg.pow_ne_flag q),
            setWires_apply_emb, setWires_apply_emb] at h
          simpa using h.symm
        · have h := congrFun heq reg.flag
          have hl_f : lhs reg.flag = false := by
            dsimp only [lhs]
            rw [oneHotState_eq,
              setWires_apply_of_not_mem _ _ _ reg.pow_ne_flag,
              Function.update_of_ne reg.cbit_ne_flag.symm,
              setWires_apply_of_not_mem _ _ _ reg.col_ne_flag]
            exact hanc_y _
          rw [hl_f] at h
          simp only [rhs, Function.update_self] at h
          rcases Bool.eq_false_or_eq_true mag with hm | hm
          · exact hm
          · rw [hm] at h; simp at h
      · rintro ⟨h1, h2, rfl, rfl, hmag⟩
        ext w
        by_cases hw_f : w = reg.flag
        · subst hw_f
          dsimp only [lhs, rhs]
          rw [oneHotState_eq,
            setWires_apply_of_not_mem _ _ _ reg.pow_ne_flag,
            Function.update_of_ne reg.cbit_ne_flag.symm,
            setWires_apply_of_not_mem _ _ _ reg.col_ne_flag,
            Function.update_self, hmag, Bool.not_true]
          exact hanc_y _
        · dsimp only [lhs, rhs]
          rw [Function.update_of_ne hw_f]
          by_cases hw_pow : ∃ i : Fin (b + 1), reg.pow i = w
          · obtain ⟨i, rfl⟩ := hw_pow; simp [oneHotState_eq, setWires_apply_emb]
          · simp only [oneHotState_eq,
              setWires_apply_of_not_mem _ reg.pow _ (fun i hi ↦ hw_pow ⟨i, hi⟩)]
            by_cases hw_c : w = reg.cbit
            · subst hw_c; simp
            · rw [Function.update_of_ne hw_c, Function.update_of_ne hw_c]
              by_cases hw_col : ∃ i : Fin m, reg.col i = w
              · obtain ⟨i, rfl⟩ := hw_col
                rw [setWires_apply_emb, setWires_apply_emb, h2]
              · rw [setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩),
                  setWires_apply_of_not_mem _ reg.col _ (fun i hi ↦ hw_col ⟨i, hi⟩)]
                by_cases hw_sys : ∃ i : Fin m, reg.sys i = w
                · obtain ⟨i, rfl⟩ := hw_sys
                  rw [setWires_apply_emb, h1]; rfl
                · rw [setWires_apply_of_not_mem _ reg.sys _ (fun i hi ↦ hw_sys ⟨i, hi⟩)]
                  by_cases hw_anc : ∃ i, reg.anc i = w
                  · obtain ⟨i, rfl⟩ := hw_anc; rw [hanc_y i, hanc_x i]
                  · exact hext w (fun i hi ↦ hw_sys ⟨i, hi⟩) (fun i hi ↦ hw_anc ⟨i, hi⟩)
    simp only [hiff]
  simp only [sum_inner, inner_smul_left]
  simp only [inner_sum, inner_smul_right, hket_inner]
  conv_lhs => arg 2; simp only [Finset.mul_sum]
  by_cases hH0 : H j j' = 0
  · have hH0' : H j' j = 0 := by
      have h1 : H j' j = star (H j j') := by
        have := congrFun (congrFun sa.isHermitian.eq j') j
        simpa [conjTranspose_apply] using this.symm
      rw [h1, hH0, star_zero]
    rw [sa.approxMatrix_eq_zero_of_eq_zero hH0', mul_zero]
    have hzero : (∑ l' ∈ S_l, ∑ c' : Bool, ∑ q' : Fin (b + 1),
        ∑ l ∈ S_l, ∑ c : Bool, ∑ q : Fin (b + 1),
          (starRingEnd ℂ) (((Real.sqrt (dyadicWeights b q') : ℝ) : ℂ)) *
          ((((Real.sqrt (dyadicWeights b q) : ℝ) : ℂ) *
            entrySignPhase c (sa.entryBits j (sa.colIndex j l) ⟨0, by omega⟩)
              (sa.entryBits j (sa.colIndex j l) ⟨b + 2, by omega⟩)) *
          (if sa.colIndex j l = j' ∧ sa.colIndex j' l' = j ∧ c = c' ∧ q = q' ∧
              (if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
               else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩) = true
           then (1 : ℂ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun c' _ ↦
        Finset.sum_eq_zero fun q' _ ↦ Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hcond : ¬ (sa.colIndex j l = j' ∧ sa.colIndex j' l' = j ∧ c = c' ∧ q = q' ∧
          (if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
           else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩) = true) := by
        rintro ⟨hcol, _, _, _, hmag⟩
        rw [hcol, sa.entryBits_zero j j' hH0] at hmag
        cases c <;> simp at hmag
      simp only [eq_false hcond, ↓reduceIte, mul_zero]
    rw [hzero, mul_zero]
  · have hH0' : H j' j ≠ 0 := by
      have h1 : H j' j = star (H j j') := by
        have := congrFun (congrFun sa.isHermitian.eq j') j
        simpa [conjTranspose_apply] using this.symm
      rw [h1]; exact star_ne_zero.mpr hH0
    obtain ⟨l₀, hl₀_lt, hl₀_eq⟩ := sa.covers_nonzero j j' hH0
    obtain ⟨l'₀, hl'₀_lt, hl'₀_eq⟩ := sa.covers_nonzero j' j hH0'
    have hl₀_mem : l₀ ∈ S_l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i hi ↦ bitstring_high_bits_false_of_lt_s hl₀_lt i hi⟩
    have hl'₀_mem : l'₀ ∈ S_l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i hi ↦ bitstring_high_bits_false_of_lt_s hl'₀_lt i hi⟩
    rw [Finset.sum_eq_single l'₀]
    · have hcollapse : (∑ c' : Bool, ∑ q' : Fin (b + 1),
          ∑ l ∈ S_l, ∑ c : Bool, ∑ q : Fin (b + 1),
            (starRingEnd ℂ) (((Real.sqrt (dyadicWeights b q') : ℝ) : ℂ)) *
            ((((Real.sqrt (dyadicWeights b q) : ℝ) : ℂ) *
              entrySignPhase c (sa.entryBits j (sa.colIndex j l) ⟨0, by omega⟩)
                (sa.entryBits j (sa.colIndex j l) ⟨b + 2, by omega⟩)) *
            (if sa.colIndex j l = j' ∧ sa.colIndex j' l'₀ = j ∧ c = c' ∧ q = q' ∧
                (if c then sa.entryBits j (sa.colIndex j l) ⟨q.val + 1 + (b + 2), by omega⟩
                 else sa.entryBits j (sa.colIndex j l) ⟨q.val + 1, by omega⟩) = true
             then (1 : ℂ) else 0))) =
          ∑ c' : Bool, ∑ q' : Fin (b + 1),
            ((dyadicWeights b q' : ℝ) : ℂ) *
              entrySignPhase c' (sa.entryBits j j' ⟨0, by omega⟩)
                (sa.entryBits j j' ⟨b + 2, by omega⟩) *
              (if (if c' then sa.entryBits j j' ⟨q'.val + 1 + (b + 2), by omega⟩
                   else sa.entryBits j j' ⟨q'.val + 1, by omega⟩) = true then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.sum_eq_single l₀]
        · rw [Finset.sum_eq_single c']
          · rw [Finset.sum_eq_single q']
            · simp only [hl₀_eq, hl'₀_eq, true_and, Complex.conj_ofReal]
              rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (dyadicWeights_nonneg b q')]
            · intro q _ hq; simp [hq]
            · intro h; exact absurd (Finset.mem_univ q') h
          · intro c _ hc; exact Finset.sum_eq_zero fun q _ ↦ by simp [hc]
          · intro h; exact absurd (Finset.mem_univ c') h
        · intro l _ hl
          have hne : sa.colIndex j l ≠ j' := fun h ↦
            hl ((sa.colIndex j).injective (h.trans hl₀_eq.symm))
          exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hne]
        · intro h; exact absurd hl₀_mem h
      rw [hcollapse, Fintype.sum_bool]
      set v := sa.entryBits j j'
      have hre_sum : (∑ q' : Fin (b + 1),
          ((dyadicWeights b q' : ℝ) : ℂ) *
            entrySignPhase false (v ⟨0, by omega⟩) (v ⟨b + 2, by omega⟩) *
            (if v ⟨q'.val + 1, by omega⟩ = true then (1 : ℂ) else 0)) =
          ((dyadicWeightSum b : ℝ) : ℂ)⁻¹ * (-Complex.I) *
            ((decodeUnitReal b (fun i : Fin (b + 2) ↦ v ⟨i.val, by omega⟩) : ℝ) : ℂ) := by
        simp_rw [decodeUnitReal_apply, dyadicWeights_apply]
        unfold entrySignPhase
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        have h0 : (⟨(0 : Fin (b + 2)).val, by omega⟩ : Fin (2 * (b + 2))) = 0 := Fin.ext rfl
        have h0' : (⟨0, by omega⟩ : Fin (2 * (b + 2))) = 0 := Fin.ext rfl
        have hq : (⟨q'.succ.val, by omega⟩ : Fin (2 * (b + 2))) = ⟨q'.val + 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [h0, h0', hq]
        cases v 0 <;> cases v ⟨q'.val + 1, by omega⟩ <;> simp [div_eq_inv_mul] <;> ring
      have him_sum : (∑ q' : Fin (b + 1),
          ((dyadicWeights b q' : ℝ) : ℂ) *
            entrySignPhase true (v ⟨0, by omega⟩) (v ⟨b + 2, by omega⟩) *
            (if v ⟨q'.val + 1 + (b + 2), by omega⟩ = true then (1 : ℂ) else 0)) =
          ((dyadicWeightSum b : ℝ) : ℂ)⁻¹ * (-1 : ℂ) *
            ((decodeUnitReal b (fun i : Fin (b + 2) ↦ v ⟨i.val + (b + 2), by omega⟩) : ℝ) : ℂ) := by
        simp_rw [decodeUnitReal_apply, dyadicWeights_apply]
        unfold entrySignPhase
        simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        have h0 : (⟨(0 : Fin (b + 2)).val + (b + 2), by omega⟩ : Fin (2 * (b + 2))) =
            ⟨b + 2, by omega⟩ := Fin.ext (by simp)
        have hq : (⟨q'.succ.val + (b + 2), by omega⟩ : Fin (2 * (b + 2))) =
            ⟨q'.val + 1 + (b + 2), by omega⟩ := Fin.ext (by simp)
        rw [h0, hq]
        cases v ⟨b + 2, by omega⟩ <;> cases v ⟨q'.val + 1 + (b + 2), by omega⟩ <;>
          simp [div_eq_inv_mul]
      simp only [Bool.false_eq_true, ↓reduceIte, hre_sum, him_sum]
      have hstar : decodeUnitComplex b (sa.entryBits j' j) =
          ((decodeUnitReal b (fun i : Fin (b + 2) ↦ v ⟨i.val, by omega⟩) : ℝ) : ℂ) -
            Complex.I *
              ((decodeUnitReal b (fun i : Fin (b + 2) ↦
                v ⟨i.val + (b + 2), by omega⟩) : ℝ) : ℂ) := by
        rw [sa.entryBits_hermitian j j', decodeUnitComplex_apply]
        simp only [v, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [SparseAccess.approxMatrix_apply, blockAlpha_eq, hstar]
      set a := ((decodeUnitReal b (fun i : Fin (b + 2) ↦ v ⟨i.val, by omega⟩) : ℝ) : ℂ)
      set c := ((decodeUnitReal b (fun i : Fin (b + 2) ↦ v ⟨i.val + (b + 2), by omega⟩) : ℝ) : ℂ)
      have hsc : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt sa.scale_pos)
      have hW : ((dyadicWeightSum b : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (dyadicWeightSum_pos b))
      have h2 : (((2 : ℝ) ^ r * 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      dsimp only [r] at h2 ⊢
      push_cast
      field_simp [hsc, hW, h2]
      ring_nf
      rw [Complex.I_sq]
      ring
    · intro l' _ hl'
      have hne : sa.colIndex j' l' ≠ j := fun h ↦
        hl' ((sa.colIndex j').injective (h.trans hl'₀_eq.symm))
      exact Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun q' _ ↦
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun q _ ↦ by simp [hne]
    · intro h; exact absurd hl'₀_mem h

/-- **Exact block-encoding matrix element on the `clk = true` subspace**:
for any basis states `x, y` with `clk = true`, zeroed ancillas, and identical bits outside
`(sys, anc)`,
`⟨y | U | x⟩ = (-i / blockAlpha m s b scale) * sa.approxMatrix (y ∘ sys) (x ∘ sys)`. -/
theorem ctrlSparseBlockEncode_block_clk_true {m s b N : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (reg : SparseReg m b N) (x y : Fin N → Bool)
    (hclk_x : x reg.clk = true)
    (hanc_x : ∀ i, x (reg.anc i) = false) (hanc_y : ∀ i, y (reg.anc i) = false)
    (hext : ∀ w, (∀ i, reg.sys i ≠ w) → (∀ i, reg.anc i ≠ w) → y w = x w) :
    inner ℂ (ket y) (OracleCircuit.eval (ctrlSparseBlockEncode sa reg) (ket x)) =
      (-Complex.I / (blockAlpha m s b scale : ℂ)) *
        sa.approxMatrix (y ∘ reg.sys) (x ∘ reg.sys) := by
  rw [ctrlSparseBlockEncode_block_clk_true_ite sa reg x y hclk_x hanc_x hanc_y]
  simp only [eq_true hext, ↓reduceIte]

end Papers.arxiv_2212_13969
