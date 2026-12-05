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

public import Papers.arxiv_2212_13969.AmplitudeAmplification
public import Papers.arxiv_2212_13969.TensorCircuits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit-Level Brassard–Høyer–Mosca–Tapp (BHMT) Amplitude Amplification

This module constructs an explicit `OracleCircuit` realization of the Brassard–Høyer–Mosca–Tapp
amplitude amplification iterate `Q = -A S_0 A† S_win` (Appendix B of `arXiv:2212.13969`,
`main.tex:272`) using `reflectPatternCircuit` from `AmplitudeAmplification.lean`.

Applying BHMT directly to the actual state-preparation circuit `A_circ` amplifies the exact good
component `P_good (A_circ |0^N⟩)` with success probability `≥ 1 / 2` in `O(1 / ‖target‖)` rounds
and **zero** `k`-fold amplification of the simulation/discretization error.

## Main definitions

* `Papers.arxiv_2212_13969.patternProj`: orthogonal projector onto computational basis states
  matching a bit pattern `pat` on wires `ctrl`.
* `Papers.arxiv_2212_13969.bhmtStepCircuit`: one Grover/BHMT iterate `-A S_0 A† S_win` on
  `N + (N + 1)` qubits.
* `Papers.arxiv_2212_13969.bhmtAmplifyCircuit`: `k`-round BHMT amplification circuit
  `Q^k A` on `N + (N + 1)` qubits.

## Main results

* `Papers.arxiv_2212_13969.bhmtAmplifyCircuit_eval`: exact algebraic action of
  `bhmtAmplifyCircuit` on `|0^{N + (N + 1)}⟩`.
* `Papers.arxiv_2212_13969.bhmt_amplify_postselect`: master post-selection theorem boosting
  success probability to `≥ 1 / 2` with post-selected trace/state error `≤ 2 δ / ‖target‖`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum

/-! ### Orthogonal pattern projector on a subset of wires -/

/-- Orthogonal projection onto the subspace of computational basis states `x` satisfying
`∀ i, x (ctrl i) = pat i`. -/
noncomputable def patternProj {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool) :
    Qubits N →L[ℂ] Qubits N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦
        WithLp.toLp 2 fun x ↦ if ∀ i, x (ctrl i) = pat i then ψ.ofLp x else 0
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext x; dsimp only
        by_cases h : ∀ i, x (ctrl i) = pat i <;> simp [h]
      map_smul' := fun c ψ ↦ by
        ext x; dsimp only
        by_cases h : ∀ i, x (ctrl i) = pat i <;> simp [h] }

theorem patternProj_apply {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) (x : Fin N → Bool) :
    (patternProj ctrl pat ψ).ofLp x = if ∀ i, x (ctrl i) = pat i then ψ.ofLp x else 0 := by
  rfl

theorem patternProj_ket {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (x : Fin N → Bool) :
    patternProj ctrl pat (ket x) = if ∀ i, x (ctrl i) = pat i then ket x else 0 := by
  ext y
  rw [patternProj_apply]
  by_cases hx : ∀ i, x (ctrl i) = pat i
  · simp only [eq_true hx, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [ket_apply, hyx]
  · simp only [eq_false hx, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [ket_apply, hyx]

theorem patternProj_idempotent {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) :
    patternProj ctrl pat (patternProj ctrl pat ψ) = patternProj ctrl pat ψ := by
  ext x; simp only [patternProj_apply]; split_ifs <;> rfl

theorem patternProj_sub_self {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) :
    patternProj ctrl pat (ψ - patternProj ctrl pat ψ) = 0 := by
  rw [map_sub, patternProj_idempotent, sub_self]

theorem inner_patternProj_sub {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) :
    inner ℂ (patternProj ctrl pat ψ) (ψ - patternProj ctrl pat ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h : ∀ i, x (ctrl i) = pat i <;>
    simp [patternProj_apply, h]

theorem norm_sq_patternProj_add {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) :
    ‖patternProj ctrl pat ψ‖ ^ 2 + ‖ψ - patternProj ctrl pat ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, patternProj_apply]
  split_ifs <;> simp

theorem norm_patternProj_le {N k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) :
    ‖patternProj ctrl pat ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖patternProj ctrl pat ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have := norm_sq_patternProj_add ctrl pat ψ
    nlinarith [sq_nonneg ‖ψ - patternProj ctrl pat ψ‖]
  nlinarith [norm_nonneg (patternProj ctrl pat ψ), norm_nonneg ψ]

theorem patternProj_castAdd_tensorQubits {N M k : ℕ} (ctrl : Fin k → Fin N) (pat : Fin k → Bool)
    (ψ : Qubits N) (φ : Qubits M) :
    patternProj (fun i ↦ Fin.castAdd M (ctrl i)) pat (tensorQubits ψ φ) =
      tensorQubits (patternProj ctrl pat ψ) φ := by
  ext z
  rw [patternProj_apply, tensorQubits_ofLp, tensorQubits_ofLp, patternProj_apply]
  have hiff : (∀ i, z (Fin.castAdd M (ctrl i)) = pat i) ↔
      (∀ i, (splitBitsEquiv N M z).1 (ctrl i) = pat i) := by
    constructor <;> intro h i <;> simpa [splitBitsEquiv_fst_apply] using h i
  by_cases h : ∀ i, z (Fin.castAdd M (ctrl i)) = pat i
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
  · simp only [eq_false h, eq_false (fun h' ↦ h (hiff.mpr h')), ↓reduceIte, zero_mul]

/-! ### Explicit circuit-level BHMT iterate `Q = -A S_0 A† S_win` -/

private def bhmtWinCtrl {N k_win : ℕ} (winCtrl : Fin (k_win + 1) → Fin N) :
    Fin (k_win + 1) → Fin (N + (N + 1)) :=
  fun i ↦ Fin.castAdd (N + 1) (winCtrl i)

private def bhmtWinAnc {N k_win : ℕ} (hk : k_win + 1 ≤ N) :
    Fin (k_win + 1) → Fin (N + (N + 1)) :=
  fun i ↦ ⟨N + i.val, by omega⟩

private def bhmtZeroCtrl {N : ℕ} (hN : 1 ≤ N) :
    Fin ((N - 1) + 1) → Fin (N + (N + 1)) :=
  fun i ↦ ⟨i.val, by omega⟩

private def bhmtZeroAnc {N : ℕ} (hN : 1 ≤ N) :
    Fin ((N - 1) + 1) → Fin (N + (N + 1)) :=
  fun i ↦ ⟨N + i.val, by omega⟩

private def bhmtTgtWire (N : ℕ) : Fin (N + (N + 1)) :=
  ⟨N + N, by omega⟩

private theorem bhmtWin_disj {N k_win : ℕ} (hk : k_win + 1 ≤ N)
    (winCtrl : Fin (k_win + 1) → Fin N) :
    ∀ i j, bhmtWinCtrl winCtrl i ≠ bhmtWinAnc (N := N) hk j := by
  intro i j h
  have := congrArg Fin.val h
  simp only [bhmtWinCtrl, bhmtWinAnc, Fin.val_castAdd] at this
  omega

private theorem bhmtWinAnc_inj {N k_win : ℕ} (hk : k_win + 1 ≤ N) :
    Function.Injective (bhmtWinAnc (N := N) hk) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [bhmtWinAnc] at this
  exact Fin.ext (by omega)

private theorem bhmtTgt_ne_winAnc {N k_win : ℕ} (hk : k_win + 1 ≤ N) :
    ∀ j, bhmtTgtWire N ≠ bhmtWinAnc (N := N) hk j := by
  intro j h
  have := congrArg Fin.val h
  simp only [bhmtTgtWire, bhmtWinAnc] at this
  omega

private theorem bhmtTgt_ne_winCtrl {N k_win : ℕ} (winCtrl : Fin (k_win + 1) → Fin N) :
    ∀ i, bhmtTgtWire N ≠ bhmtWinCtrl winCtrl i := by
  intro i h
  have := congrArg Fin.val h
  simp only [bhmtTgtWire, bhmtWinCtrl, Fin.val_castAdd] at this
  omega

private theorem bhmtZero_disj {N : ℕ} (hN : 1 ≤ N) :
    ∀ i j, bhmtZeroCtrl hN i ≠ bhmtZeroAnc hN j := by
  intro i j h
  have := congrArg Fin.val h
  simp only [bhmtZeroCtrl, bhmtZeroAnc] at this
  omega

private theorem bhmtZeroAnc_inj {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (bhmtZeroAnc hN) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [bhmtZeroAnc] at this
  exact Fin.ext (by omega)

private theorem bhmtZeroCtrl_inj {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (bhmtZeroCtrl hN) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [bhmtZeroCtrl] at this
  exact Fin.ext (by omega)

private theorem bhmtTgt_ne_zeroAnc {N : ℕ} (hN : 1 ≤ N) :
    ∀ j, bhmtTgtWire N ≠ bhmtZeroAnc hN j := by
  intro j h
  have := congrArg Fin.val h
  simp only [bhmtTgtWire, bhmtZeroAnc] at this
  omega

private theorem bhmtTgt_ne_zeroCtrl {N : ℕ} (hN : 1 ≤ N) :
    ∀ i, bhmtTgtWire N ≠ bhmtZeroCtrl hN i := by
  intro i h
  have := congrArg Fin.val h
  simp only [bhmtTgtWire, bhmtZeroCtrl] at this
  omega

/-- One explicit BHMT amplitude-amplification iterate `Q = -A S_0 A† S_win` on `N + (N + 1)`
qubits (where the trailing `N + 1` ancillas start and end in `|0^{N+1}⟩`). -/
noncomputable def bhmtStepCircuit {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    OracleCircuit oracles (N + (N + 1)) :=
  let A_lift : OracleCircuit oracles (N + (N + 1)) :=
    OracleCircuit.mapWires (Fin.castAddEmb (N + 1)) A_circ
  let S_win : OracleCircuit oracles (N + (N + 1)) :=
    reflectPatternCircuit (bhmtWinCtrl winCtrl) (bhmtWinAnc hk) (bhmtTgtWire N) winPat
      (bhmtWin_disj hk winCtrl) (bhmtWinAnc_inj hk) (bhmtTgt_ne_winAnc hk)
  let S_0 : OracleCircuit oracles (N + (N + 1)) :=
    reflectPatternCircuit (bhmtZeroCtrl hN) (bhmtZeroAnc hN) (bhmtTgtWire N) (fun _ ↦ false)
      (bhmtZero_disj hN) (bhmtZeroAnc_inj hN) (bhmtTgt_ne_zeroAnc hN)
  S_win ++ OracleCircuit.inv hInv A_lift ++ S_0 ++ A_lift ++
    elem1 (gateGlobalPhase Real.pi) (bhmtTgtWire N)

theorem queryCount_bhmtStepCircuit {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    OracleCircuit.queryCount (bhmtStepCircuit hInv hN hk A_circ winCtrl winPat) =
      2 * OracleCircuit.queryCount A_circ := by
  simp only [bhmtStepCircuit, OracleCircuit.queryCount_append, OracleCircuit.queryCount_inv,
    OracleCircuit.queryCount_mapWires, queryCount_reflectPatternCircuit, queryCount_elem1]
  omega

theorem gateCount_bhmtStepCircuit_le {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    OracleCircuit.gateCount (bhmtStepCircuit hInv hN hk A_circ winCtrl winPat) ≤
      2 * OracleCircuit.gateCount A_circ + 12 * k_win + 12 * N + 11 := by
  simp only [bhmtStepCircuit, OracleCircuit.gateCount_append, OracleCircuit.gateCount_inv,
    OracleCircuit.gateCount_mapWires, gateCount_elem1]
  have h1 := gateCount_reflectPatternCircuit_le (oracles := oracles)
    (bhmtWinCtrl winCtrl) (bhmtWinAnc hk) (bhmtTgtWire N) winPat
    (bhmtWin_disj hk winCtrl) (bhmtWinAnc_inj hk) (bhmtTgt_ne_winAnc hk)
  have h2 := gateCount_reflectPatternCircuit_le (oracles := oracles)
    (bhmtZeroCtrl hN) (bhmtZeroAnc hN) (bhmtTgtWire N) (fun _ ↦ false)
    (bhmtZero_disj hN) (bhmtZeroAnc_inj hN) (bhmtTgt_ne_zeroAnc hN)
  omega

/-- Explicit BHMT iterate map `v ↦ -( (I - 2 |ψ⟩⟨ψ|) (I - 2 P) v )`. -/
noncomputable def bhmtStepMap {N : ℕ} (ψ : Qubits N) (P : Qubits N →L[ℂ] Qubits N)
    (v : Qubits N) : Qubits N :=
  let u := v - (2 : ℂ) • P v
  (-(u - (2 : ℂ) • (inner ℂ ψ u • ψ)))

/-- Exact 2D rotation theorem for `bhmtStepMap` (BHMT 2002, Appendix B `main.tex:272`). -/
theorem bhmtStepMap_rotation {N : ℕ} (P : Qubits N →L[ℂ] Qubits N) (g b : Qubits N) (θ : ℝ)
    (hg : ‖g‖ = 1) (hb : ‖b‖ = 1) (hgb : inner ℂ g b = 0)
    (hPg : P g = g) (hPb : P b = 0) :
    let ψ : Qubits N := (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b
    ∀ k : ℕ, (bhmtStepMap ψ P)^[k] ψ =
      (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • g +
      (Real.cos ((2 * k + 1 : ℝ) * θ) : ℂ) • b := by
  intro ψ k
  have hbg : inner ℂ b g = 0 := by rw [← inner_conj_symm, hgb, map_zero]
  have hgg : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
  have hbb : inner ℂ b b = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; norm_num
  have hstep : ∀ φ : ℝ,
      bhmtStepMap ψ P ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b) =
        (Real.sin (φ + 2 * θ) : ℂ) • g + (Real.cos (φ + 2 * θ) : ℂ) • b := by
    intro φ
    have hrefP : ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b) -
        (2 : ℂ) • P ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b) =
        (-(Real.sin φ : ℂ)) • g + (Real.cos φ : ℂ) • b := by
      simp only [map_add, map_smul, hPg, hPb, smul_zero, add_zero]
      module
    have hinner : inner ℂ ψ ((-(Real.sin φ : ℂ)) • g + (Real.cos φ : ℂ) • b) =
        (Real.cos (φ + θ) : ℂ) := by
      simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hgg, hbb, hgb, hbg, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
      rw [Real.cos_add]; push_cast; ring
    dsimp only [bhmtStepMap]
    rw [hrefP, hinner]
    have hsin : (Real.sin (φ + 2 * θ) : ℂ) =
        (Real.sin φ : ℂ) + 2 * (Real.cos (φ + θ) : ℂ) * (Real.sin θ : ℂ) := by
      have hr : Real.sin (φ + 2 * θ) = Real.sin φ + 2 * Real.cos (φ + θ) * Real.sin θ := by
        have hsub := Real.sin_sub (φ + θ) θ
        simp only [add_sub_cancel_right] at hsub
        rw [show φ + 2 * θ = (φ + θ) + θ by ring, Real.sin_add, hsub]; ring
      exact_mod_cast hr
    have hcos : (Real.cos (φ + 2 * θ) : ℂ) =
        -(Real.cos φ : ℂ) + 2 * (Real.cos (φ + θ) : ℂ) * (Real.cos θ : ℂ) := by
      have hr : Real.cos (φ + 2 * θ) = -Real.cos φ + 2 * Real.cos (φ + θ) * Real.cos θ := by
        have hsub := Real.cos_sub (φ + θ) θ
        simp only [add_sub_cancel_right] at hsub
        rw [show φ + 2 * θ = (φ + θ) + θ by ring, Real.cos_add, hsub]; ring
      exact_mod_cast hr
    rw [hsin, hcos]
    simp only [ψ, smul_add, smul_smul, neg_sub]
    module
  induction k with
  | zero => simp [ψ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hstep]
    have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- Exact action of `bhmtStepCircuit` on `v ⊗ |0^{N+1}⟩`: equals
`(bhmtStepMap (A_circ |0^N⟩) (patternProj winCtrl winPat) v) ⊗ |0^{N+1}⟩`. -/
theorem bhmtStepCircuit_eval {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (hwin_inj : Function.Injective winCtrl)
    (winPat : Fin (k_win + 1) → Bool) (v : Qubits N) :
    OracleCircuit.eval (bhmtStepCircuit hInv hN hk A_circ winCtrl winPat)
        (tensorQubits v (ket (zeroBits (N + 1)))) =
      tensorQubits
        (bhmtStepMap (OracleCircuit.eval A_circ (ket (zeroBits N)))
          (patternProj winCtrl winPat) v)
        (ket (zeroBits (N + 1))) := by
  set A_lift : OracleCircuit oracles (N + (N + 1)) :=
    OracleCircuit.mapWires (Fin.castAddEmb (N + 1)) A_circ
  set S_win : OracleCircuit oracles (N + (N + 1)) :=
    reflectPatternCircuit (bhmtWinCtrl winCtrl) (bhmtWinAnc hk) (bhmtTgtWire N) winPat
      (bhmtWin_disj hk winCtrl) (bhmtWinAnc_inj hk) (bhmtTgt_ne_winAnc hk)
  set S_0 : OracleCircuit oracles (N + (N + 1)) :=
    reflectPatternCircuit (bhmtZeroCtrl hN) (bhmtZeroAnc hN) (bhmtTgtWire N) (fun _ ↦ false)
      (bhmtZero_disj hN) (bhmtZeroAnc_inj hN) (bhmtTgt_ne_zeroAnc hN)
  have hSwin_eval : ∀ w : Qubits N,
      OracleCircuit.eval S_win (tensorQubits w (ket (zeroBits (N + 1)))) =
        tensorQubits (w - (2 : ℂ) • patternProj winCtrl winPat w) (ket (zeroBits (N + 1))) := by
    intro w
    rw [← sum_smul_ket w, tensorQubits_sum_left, map_sum]
    have hwin_lift_inj : Function.Injective (bhmtWinCtrl winCtrl) := by
      intro i j h
      exact hwin_inj (Fin.castAdd_injective N (N + 1) h)
    have hstep : ∀ x : Fin N → Bool,
        OracleCircuit.eval S_win (tensorQubits (ket x) (ket (zeroBits (N + 1)))) =
          tensorQubits (ket x - (2 : ℂ) • patternProj winCtrl winPat (ket x))
            (ket (zeroBits (N + 1))) := by
      intro x
      rw [tensorQubits_ket]
      have hclean : ∀ j : Fin (k_win + 1),
          (splitBitsEquiv N (N + 1)).symm (x, zeroBits (N + 1)) (bhmtWinAnc hk j) = false := by
        intro j
        have hidx : bhmtWinAnc hk j = Fin.natAdd N ⟨j.val, by omega⟩ :=
          Fin.ext (by simp [bhmtWinAnc])
        rw [hidx, splitBitsEquiv_symm_natAdd, zeroBits_apply]
      rw [reflectPatternCircuit_eval_ket (bhmtWinCtrl winCtrl) hwin_lift_inj (bhmtWinAnc hk)
        (bhmtTgtWire N) winPat (bhmtWin_disj hk winCtrl) (bhmtWinAnc_inj hk)
        (bhmtTgt_ne_winAnc hk) (bhmtTgt_ne_winCtrl winCtrl) _ hclean]
      have hiff : (∀ i, (splitBitsEquiv N (N + 1)).symm (x, zeroBits (N + 1))
          (bhmtWinCtrl winCtrl i) = winPat i) ↔ (∀ i, x (winCtrl i) = winPat i) := by
        constructor <;> intro h i <;>
          simpa [bhmtWinCtrl, splitBitsEquiv_symm_castAdd] using h i
      rw [patternProj_ket]
      by_cases hx : ∀ i, x (winCtrl i) = winPat i
      · simp only [eq_true (hiff.mpr hx), eq_true hx, ↓reduceIte]
        rw [← tensorQubits_ket, ← tensorQubits_smul_left]
        congr 1; module
      · simp only [eq_false (fun h ↦ hx (hiff.mp h)), eq_false hx, ↓reduceIte,
          smul_zero, sub_zero, tensorQubits_ket]
    have hrhs : (∑ x : Fin N → Bool, w.ofLp x • ket x) -
        (2 : ℂ) • patternProj winCtrl winPat (∑ x : Fin N → Bool, w.ofLp x • ket x) =
        ∑ x : Fin N → Bool, w.ofLp x • (ket x - (2 : ℂ) • patternProj winCtrl winPat (ket x)) := by
      simp only [map_sum, map_smul, Finset.smul_sum, smul_sub, smul_comm (2 : ℂ),
        Finset.sum_sub_distrib]
    rw [hrhs, tensorQubits_sum_left]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorQubits_smul_left, map_smul, hstep x, tensorQubits_smul_left]
  have hS0_eval : ∀ w : Qubits N,
      OracleCircuit.eval S_0 (tensorQubits w (ket (zeroBits (N + 1)))) =
        tensorQubits (w - (2 : ℂ) • (inner ℂ (ket (zeroBits N)) w • ket (zeroBits N)))
          (ket (zeroBits (N + 1))) := by
    intro w
    rw [← sum_smul_ket w, tensorQubits_sum_left, map_sum]
    have hstep : ∀ x : Fin N → Bool,
        OracleCircuit.eval S_0 (tensorQubits (ket x) (ket (zeroBits (N + 1)))) =
          tensorQubits (ket x - (2 : ℂ) • (inner ℂ (ket (zeroBits N)) (ket x) • ket (zeroBits N)))
            (ket (zeroBits (N + 1))) := by
      intro x
      rw [tensorQubits_ket]
      have hclean : ∀ j : Fin ((N - 1) + 1),
          (splitBitsEquiv N (N + 1)).symm (x, zeroBits (N + 1)) (bhmtZeroAnc hN j) = false := by
        intro j
        have hidx : bhmtZeroAnc hN j = Fin.natAdd N ⟨j.val, by omega⟩ :=
          Fin.ext (by simp [bhmtZeroAnc])
        rw [hidx, splitBitsEquiv_symm_natAdd, zeroBits_apply]
      rw [reflectPatternCircuit_eval_ket (bhmtZeroCtrl hN) (bhmtZeroCtrl_inj hN) (bhmtZeroAnc hN)
        (bhmtTgtWire N) (fun _ ↦ false) (bhmtZero_disj hN) (bhmtZeroAnc_inj hN)
        (bhmtTgt_ne_zeroAnc hN) (bhmtTgt_ne_zeroCtrl hN) _ hclean]
      have hiff : (∀ i : Fin ((N - 1) + 1),
          (splitBitsEquiv N (N + 1)).symm (x, zeroBits (N + 1)) (bhmtZeroCtrl hN i) = false) ↔
          x = zeroBits N := by
        constructor
        · intro h; ext j
          have hj := h ⟨j.val, by omega⟩
          have hidx : bhmtZeroCtrl hN ⟨j.val, by omega⟩ = Fin.castAdd (N + 1) j :=
            Fin.ext (by simp [bhmtZeroCtrl])
          rw [hidx, splitBitsEquiv_symm_castAdd] at hj
          rw [zeroBits_apply]; exact hj
        · rintro rfl i
          have hidx : bhmtZeroCtrl hN i = Fin.castAdd (N + 1) ⟨i.val, by omega⟩ :=
            Fin.ext (by simp [bhmtZeroCtrl])
          rw [hidx, splitBitsEquiv_symm_castAdd, zeroBits_apply]
      rw [ket_inner_ket_eq]
      by_cases hx : x = zeroBits N
      · subst hx
        simp only [eq_true (hiff.mpr rfl), ↓reduceIte, one_smul]
        rw [← tensorQubits_ket, ← tensorQubits_smul_left]
        congr 1; module
      · have hne : zeroBits N ≠ x := Ne.symm hx
        simp only [eq_false (fun h ↦ hx (hiff.mp h)), eq_false hne, ↓reduceIte, zero_smul,
          smul_zero, sub_zero, tensorQubits_ket]
    have hrhs : (∑ x : Fin N → Bool, w.ofLp x • ket x) -
        (2 : ℂ) • (inner ℂ (ket (zeroBits N)) (∑ x : Fin N → Bool, w.ofLp x • ket x) •
          ket (zeroBits N)) =
        ∑ x : Fin N → Bool,
          w.ofLp x • (ket x -
            (2 : ℂ) • (inner ℂ (ket (zeroBits N)) (ket x) • ket (zeroBits N))) := by
      simp only [inner_sum, inner_smul_right, Finset.sum_smul, smul_smul, Finset.smul_sum,
        smul_sub, Finset.sum_sub_distrib]
      refine congrArg (fun z ↦ (∑ x : Fin N → Bool, w.ofLp x • ket x) - z)
        (Finset.sum_congr rfl fun x _ ↦ ?_)
      congr 1; ring
    rw [hrhs, tensorQubits_sum_left]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorQubits_smul_left, map_smul, hstep x, tensorQubits_smul_left]
  have hAinv_eval : ∀ w : Qubits N,
      OracleCircuit.eval (OracleCircuit.inv hInv A_lift)
          (tensorQubits w (ket (zeroBits (N + 1)))) =
        tensorQubits (OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w)
          (ket (zeroBits (N + 1))) := by
    intro w
    apply (OracleCircuit.eval A_lift).injective
    have hL : OracleCircuit.eval A_lift
        (OracleCircuit.eval (OracleCircuit.inv hInv A_lift)
          (tensorQubits w (ket (zeroBits (N + 1))))) =
        tensorQubits w (ket (zeroBits (N + 1))) := by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    have hR : OracleCircuit.eval A_lift
        (tensorQubits (OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w)
          (ket (zeroBits (N + 1)))) =
        tensorQubits w (ket (zeroBits (N + 1))) := by
      rw [eval_mapWires_castAddEmb]
      congr 1
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    exact hL.trans hR.symm
  have hneg_eval : ∀ w : Qubits N,
      OracleCircuit.eval (elem1 (oracles := oracles) (gateGlobalPhase Real.pi) (bhmtTgtWire N))
          (tensorQubits w (ket (zeroBits (N + 1)))) =
        tensorQubits (-w) (ket (zeroBits (N + 1))) := by
    intro w
    have hmap : elem1 (oracles := oracles) (gateGlobalPhase Real.pi) (bhmtTgtWire N) =
        OracleCircuit.mapWires (Fin.natAddEmb N)
          (elem1 (oracles := oracles) (gateGlobalPhase Real.pi) ⟨N, by omega⟩) := by
      rw [elem1_mapWires]; exact congrArg _ (Fin.ext (by simp [bhmtTgtWire]))
    rw [hmap, eval_mapWires_natAddEmb, elem1_eval_ket]
    have hupd : Function.update (zeroBits (N + 1)) ⟨N, by omega⟩ false = zeroBits (N + 1) :=
      Function.update_eq_self_iff.mpr (by simp [zeroBits_apply])
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [zeroBits_apply, gateGlobalPhase_apply, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I, hupd, hne, ↓reduceIte, zero_smul, add_zero]
    rw [tensorQubits_smul_right, ← tensorQubits_smul_left]
    congr 1; simp
  have hconj_reflect : ∀ w : Qubits N,
      OracleCircuit.eval A_circ
          ((OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w) -
            (2 : ℂ) • (inner ℂ (ket (zeroBits N))
              (OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w) • ket (zeroBits N))) =
        w - (2 : ℂ) • (inner ℂ (OracleCircuit.eval A_circ (ket (zeroBits N))) w •
          OracleCircuit.eval A_circ (ket (zeroBits N))) := by
    intro w
    have hAAinv : OracleCircuit.eval A_circ (OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w) =
        w := by
      rw [← OracleCircuit.eval_append, OracleCircuit.eval_eq_unitaryEquiv_matrix,
        OracleCircuit.matrix_append, OracleCircuit.matrix_inv, mul_inv_cancel, unitaryEquiv_one]
    have hinner : inner ℂ (ket (zeroBits N))
          (OracleCircuit.eval (OracleCircuit.inv hInv A_circ) w) =
        inner ℂ (OracleCircuit.eval A_circ (ket (zeroBits N))) w := by
      rw [← (OracleCircuit.eval A_circ).inner_map_map, hAAinv]
    simp only [map_sub, map_smul, hAAinv, hinner]
  simp only [bhmtStepCircuit, OracleCircuit.eval_append]
  rw [hSwin_eval v, hAinv_eval, hS0_eval, eval_mapWires_castAddEmb, hconj_reflect, hneg_eval]
  rfl

/-- `k`-round circuit-level BHMT amplitude amplification: `A_lift ++ Q ++ ... ++ Q`. -/
noncomputable def bhmtAmplifyCircuit {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    ℕ → OracleCircuit oracles (N + (N + 1))
  | 0 => OracleCircuit.mapWires (Fin.castAddEmb (N + 1)) A_circ
  | k' + 1 =>
    bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k' ++
      bhmtStepCircuit hInv hN hk A_circ winCtrl winPat

theorem queryCount_bhmtAmplifyCircuit {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    ∀ k : ℕ,
      OracleCircuit.queryCount (bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k) =
        (2 * k + 1) * OracleCircuit.queryCount A_circ
  | 0 => by simp [bhmtAmplifyCircuit]
  | k' + 1 => by
    simp only [bhmtAmplifyCircuit, OracleCircuit.queryCount_append,
      queryCount_bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k',
      queryCount_bhmtStepCircuit]
    ring

theorem gateCount_bhmtAmplifyCircuit_le {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (winPat : Fin (k_win + 1) → Bool) :
    ∀ k : ℕ,
      OracleCircuit.gateCount (bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k) ≤
        (2 * k + 1) * OracleCircuit.gateCount A_circ + k * (12 * k_win + 12 * N + 11)
  | 0 => by simp [bhmtAmplifyCircuit]
  | k' + 1 => by
    simp only [bhmtAmplifyCircuit, OracleCircuit.gateCount_append]
    have h1 := gateCount_bhmtAmplifyCircuit_le hInv hN hk A_circ winCtrl winPat k'
    have h2 := gateCount_bhmtStepCircuit_le hInv hN hk A_circ winCtrl winPat
    nlinarith

theorem bhmtAmplifyCircuit_eval {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (hwin_inj : Function.Injective winCtrl)
    (winPat : Fin (k_win + 1) → Bool) :
    ∀ k : ℕ,
      OracleCircuit.eval (bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k)
          (ket (zeroBits (N + (N + 1)))) =
        tensorQubits
          ((bhmtStepMap (OracleCircuit.eval A_circ (ket (zeroBits N)))
            (patternProj winCtrl winPat))^[k]
            (OracleCircuit.eval A_circ (ket (zeroBits N))))
          (ket (zeroBits (N + 1)))
  | 0 => by
    have h0 : ket (zeroBits (N + (N + 1))) =
        tensorQubits (ket (zeroBits N)) (ket (zeroBits (N + 1))) := by
      rw [tensorQubits_ket]
      congr 1; ext i
      by_cases hi : i.val < N
      · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply, zeroBits_apply]
      · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply, zeroBits_apply]
    rw [h0, bhmtAmplifyCircuit, eval_mapWires_castAddEmb]
    rfl
  | k' + 1 => by
    simp only [bhmtAmplifyCircuit, OracleCircuit.eval_append,
      bhmtAmplifyCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat k',
      bhmtStepCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat,
      Function.iterate_succ_apply']

/-! ### Master BHMT post-selection theorem (zero `k`-fold error blowup) -/

/-- **Master BHMT amplitude-amplification and post-selection theorem**:
Given any `N`-qubit state-preparation circuit `A_circ` (`1 ≤ N`), an injective `(k_win + 1)`-wire
post-selection pattern `(winCtrl, winPat)` (`k_win + 1 ≤ N`), and a nonzero ideal good target
`target : Qubits N` such that `‖P_good (A_circ |0^N⟩) - target‖ ≤ δ ≤ ‖target‖ / 2`, there exists
a round count `k ≤ π / (2 ‖target‖)` such that `C_amp = bhmtAmplifyCircuit ... k` satisfies:
1. `queryCount C_amp = (2 k + 1) * queryCount A_circ`,
2. `gateCount C_amp ≤ (2 k + 1) * gateCount A_circ + k * (12 k_win + 12 N + 11)`,
3. success probability `‖P_full Ψ_out‖² ≥ 1 / 2` when measuring `(winCtrl, winPat)`, and
4. normalized post-selected state within `2 δ / ‖target‖` of `(|target⟩ / ‖target‖) ⊗ |0^{N+1}⟩`. -/
theorem bhmt_amplify_postselect {oracles : Set (Σ d, Gate d)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ d, Gate d) ∈ oracles)
    {N k_win : ℕ} (hN : 1 ≤ N) (hk : k_win + 1 ≤ N)
    (A_circ : OracleCircuit oracles N)
    (winCtrl : Fin (k_win + 1) → Fin N) (hwin_inj : Function.Injective winCtrl)
    (winPat : Fin (k_win + 1) → Bool)
    (target : Qubits N) (htarget : target ≠ 0) {δ : ℝ}
    (herr : ‖patternProj winCtrl winPat (OracleCircuit.eval A_circ (ket (zeroBits N))) -
      target‖ ≤ δ)
    (hδ_half : δ ≤ ‖target‖ / 2) :
    ∃ (k : ℕ),
      (k : ℝ) ≤ Real.pi / (2 * ‖target‖) ∧
      let C_amp := bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k
      let Ψ_out := OracleCircuit.eval C_amp (ket (zeroBits (N + (N + 1))))
      let P_full := patternProj (fun i ↦ Fin.castAdd (N + 1) (winCtrl i)) winPat
      OracleCircuit.queryCount C_amp = (2 * k + 1) * OracleCircuit.queryCount A_circ ∧
      OracleCircuit.gateCount C_amp ≤
        (2 * k + 1) * OracleCircuit.gateCount A_circ + k * (12 * k_win + 12 * N + 11) ∧
      (1 / 2 : ℝ) ≤ ‖P_full Ψ_out‖ ^ 2 ∧
      ‖((‖P_full Ψ_out‖⁻¹ : ℝ) : ℂ) • P_full Ψ_out -
        tensorQubits (((‖target‖⁻¹ : ℝ) : ℂ) • target) (ket (zeroBits (N + 1)))‖ ≤
        2 * δ / ‖target‖ := by
  set ψ := OracleCircuit.eval A_circ (ket (zeroBits N))
  set P := patternProj winCtrl winPat
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp only [ψ]; rw [LinearIsometryEquiv.norm_map, norm_ket]
  have ht_pos : 0 < ‖target‖ := norm_pos_iff.mpr htarget
  have hPψ_ge : ‖target‖ / 2 ≤ ‖P ψ‖ := by
    have htri := norm_sub_norm_le target (P ψ)
    have hsym : ‖target - P ψ‖ = ‖P ψ - target‖ := norm_sub_rev target (P ψ)
    linarith
  have hPψ_pos : 0 < ‖P ψ‖ := lt_of_lt_of_le (by positivity) hPψ_ge
  have hPψ_ne : P ψ ≠ 0 := norm_pos_iff.mp hPψ_pos
  have hPψ_le1 : ‖P ψ‖ ≤ 1 := by
    calc ‖P ψ‖ ≤ ‖ψ‖ := norm_patternProj_le winCtrl winPat ψ
      _ = 1 := hψ_norm
  set g : Qubits N := (((‖P ψ‖⁻¹ : ℝ) : ℂ)) • P ψ
  have hg_norm : ‖g‖ = 1 := by
    dsimp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hPψ_pos.le),
      inv_mul_cancel₀ hPψ_pos.ne']
  have hPg : P g = g := by
    dsimp only [g, P]; rw [map_smul, patternProj_idempotent]
  have hdist_g : ‖g - (((‖target‖⁻¹ : ℝ) : ℂ)) • target‖ ≤ 2 * δ / ‖target‖ := by
    have h2 : ‖target - P ψ‖ = ‖P ψ - target‖ := norm_sub_rev target (P ψ)
    calc
      ‖g - (((‖target‖⁻¹ : ℝ) : ℂ)) • target‖
          = ‖(((‖target‖⁻¹ : ℝ) : ℂ)) • target - (((‖P ψ‖⁻¹ : ℝ) : ℂ)) • P ψ‖ := by
            rw [norm_sub_rev]
      _ ≤ 2 * ‖target - P ψ‖ / ‖target‖ := norm_normalize_sub_le htarget hPψ_ne
      _ = 2 * ‖P ψ - target‖ / ‖target‖ := by rw [h2]
      _ ≤ 2 * δ / ‖target‖ := by gcongr
  by_cases hbad : ψ - P ψ = 0
  · -- Already 100% in the good subspace: `k = 0` rounds suffice!
    have hPψ_eq : P ψ = ψ := (sub_eq_zero.mp hbad).symm
    have hPψ_one : ‖P ψ‖ = 1 := by rw [hPψ_eq, hψ_norm]
    refine ⟨0, by simp only [CharP.cast_eq_zero]; positivity,
      queryCount_bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat 0,
      gateCount_bhmtAmplifyCircuit_le hInv hN hk A_circ winCtrl winPat 0, ?_, ?_⟩
    · simp only [bhmtAmplifyCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat 0,
        Function.iterate_zero_apply, patternProj_castAdd_tensorQubits]
      change (1 / 2 : ℝ) ≤ ‖tensorQubits (P ψ) (ket (zeroBits (N + 1)))‖ ^ 2
      rw [norm_tensorQubits, norm_ket, mul_one, hPψ_one]
      norm_num
    · simp only [bhmtAmplifyCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat 0,
        Function.iterate_zero_apply, patternProj_castAdd_tensorQubits]
      change ‖(((‖tensorQubits (P ψ) (ket (zeroBits (N + 1)))‖⁻¹ : ℝ) : ℂ)) •
          tensorQubits (P ψ) (ket (zeroBits (N + 1))) -
          tensorQubits (((‖target‖⁻¹ : ℝ) : ℂ) • target) (ket (zeroBits (N + 1)))‖ ≤
          2 * δ / ‖target‖
      rw [norm_tensorQubits, norm_ket, mul_one, ← tensorQubits_smul_left, ← tensorQubits_sub_left,
        norm_tensorQubits, norm_ket, mul_one]
      exact hdist_g
  · -- Genuine 2D rotation in `span {g, b}` via `amplitude_amplification_rotation` & `_boost`
    have hbad_pos : 0 < ‖ψ - P ψ‖ := norm_pos_iff.mpr hbad
    set b : Qubits N := (((‖ψ - P ψ‖⁻¹ : ℝ) : ℂ)) • (ψ - P ψ)
    have hb_norm : ‖b‖ = 1 := by
      dsimp only [b]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbad_pos.le),
        inv_mul_cancel₀ hbad_pos.ne']
    have hPb : P b = 0 := by
      dsimp only [b, P]; rw [map_smul, patternProj_sub_self, smul_zero]
    have hgb : inner ℂ g b = 0 := by
      dsimp only [g, b]
      rw [inner_smul_left, inner_smul_right, inner_patternProj_sub, mul_zero, mul_zero]
    set a : ℝ := ‖P ψ‖ ^ 2
    have ha0 : 0 < a := sq_pos_of_pos hPψ_pos
    have ha1 : a ≤ 1 := by nlinarith
    set θ : ℝ := Real.arcsin (Real.sqrt a)
    have hsqrt_a : Real.sqrt a = ‖P ψ‖ := Real.sqrt_sq hPψ_pos.le
    have hsin_θ : Real.sin θ = ‖P ψ‖ := by
      dsimp only [θ]; rw [hsqrt_a, Real.sin_arcsin (by linarith) hPψ_le1]
    have hcos_θ : Real.cos θ = ‖ψ - P ψ‖ := by
      have hsq : Real.cos θ ^ 2 = ‖ψ - P ψ‖ ^ 2 := by
        have hpyth := norm_sq_patternProj_add winCtrl winPat ψ
        rw [hψ_norm, one_pow] at hpyth
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [hsin_θ] at hsc
        linarith
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      nlinarith
    have hψ_decomp : ψ = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b := by
      dsimp only [g, b]
      rw [hsin_θ, hcos_θ, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hPψ_pos.ne', mul_inv_cancel₀ hbad_pos.ne', Complex.ofReal_one,
        one_smul, one_smul]
      abel
    obtain ⟨k, hk_le, hsin_pos, hsin_sq⟩ := amplitude_amplification_boost ha0 ha1
    have hrot := bhmtStepMap_rotation P g b θ hg_norm hb_norm hgb hPg hPb k
    have hiter : (bhmtStepMap ψ P)^[k] ψ =
        (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • g +
        (Real.cos ((2 * k + 1 : ℝ) * θ) : ℂ) • b := by
      rw [hψ_decomp]; exact hrot
    have hPiter : P ((bhmtStepMap ψ P)^[k] ψ) = (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • g := by
      rw [hiter, map_add, map_smul, hPg, map_smul, hPb, smul_zero, add_zero]
    have hnorm_Piter : ‖P ((bhmtStepMap ψ P)^[k] ψ)‖ = Real.sin ((2 * k + 1 : ℝ) * θ) := by
      rw [hPiter, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le, hg_norm, mul_one]
    have hk_target : (k : ℝ) ≤ Real.pi / (2 * ‖target‖) := by
      rw [hsqrt_a] at hk_le
      calc
        (k : ℝ) ≤ Real.pi / (4 * ‖P ψ‖) := hk_le
        _ ≤ Real.pi / (4 * (‖target‖ / 2)) :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        _ = Real.pi / (2 * ‖target‖) := by ring
    refine ⟨k, hk_target,
      queryCount_bhmtAmplifyCircuit hInv hN hk A_circ winCtrl winPat k,
      gateCount_bhmtAmplifyCircuit_le hInv hN hk A_circ winCtrl winPat k, ?_, ?_⟩
    · simp only [bhmtAmplifyCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat k,
        patternProj_castAdd_tensorQubits]
      change (1 / 2 : ℝ) ≤ ‖tensorQubits (P ((bhmtStepMap ψ P)^[k] ψ)) (ket (zeroBits (N + 1)))‖ ^ 2
      rw [norm_tensorQubits, norm_ket, mul_one, hnorm_Piter]
      exact hsin_sq
    · simp only [bhmtAmplifyCircuit_eval hInv hN hk A_circ winCtrl hwin_inj winPat k,
        patternProj_castAdd_tensorQubits]
      change ‖(((‖tensorQubits (P ((bhmtStepMap ψ P)^[k] ψ))
            (ket (zeroBits (N + 1)))‖⁻¹ : ℝ) : ℂ)) •
          tensorQubits (P ((bhmtStepMap ψ P)^[k] ψ)) (ket (zeroBits (N + 1))) -
          tensorQubits (((‖target‖⁻¹ : ℝ) : ℂ) • target) (ket (zeroBits (N + 1)))‖ ≤
          2 * δ / ‖target‖
      rw [norm_tensorQubits, norm_ket, mul_one, hnorm_Piter, hPiter, ← tensorQubits_smul_left,
        smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hsin_pos.ne', Complex.ofReal_one,
        one_smul, ← tensorQubits_sub_left, norm_tensorQubits, norm_ket, mul_one]
      exact hdist_g

end Papers.arxiv_2212_13969
