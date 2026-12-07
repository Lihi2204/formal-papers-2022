module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162v1,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.FastForwarding

import Mathlib.Tactic.Ring

/-!
# Five-Register Fast-Forwarding Circuit Gates (`U_{qfs}`)

This module formalizes the 5-register Hilbert space `QFSReg V τ r`, the flag basis states
`qfsState` (`|ψ⟩|ω_k⟩`), the involutive multi-controlled NOT gates `X_4`, `ccX_{2,4}`, and
`ccX_{234, γ_i}`, the single-step fast-forwarding unitary `qfsStepUnitary` (`U_{qfs}`,
`main.tex:216, 543`), and the composed Algorithm 2 circuit `alg2RangeUnitary` / `alg2Unitary`.

## Main definitions

- `QFSReg`: 5-register index space `((V × V) × ZMod (2 ^ τ)) × (Bool × (Fin r → Bool))`.
- `qfsFlag`, `qfsState`: flag strings `1^k 0^{r-k}` and states `|ψ⟩|v₀⟩|0^τ⟩|0⟩|1^k 0^{r-k}⟩`.
- `involUnitary`, `gateX4`, `gateCCX24`, `gateCCX234`, `liftQFF`: unitary circuit primitives.
- `qfsStepUnitary`, `alg2RangeUnitary`, `alg2Unitary`: single-step and multi-step `U_{qfs}`
  circuits (`main.tex:216, 519–521`).
- `alg2ControlledCalls`, `alg2Ancillas`: controlled-`W` query and ancilla counts.
- `projGammaTrue`: orthogonal projection `|1⟩⟨1|_{γ_i}` on qubit `i` of `Reg₅`.

## Main results

- `qfsStepUnitary_apply_fixed`: exact flag increment `U_{qfs}(s, t, τ, k) (|ψ⟩|ω_k⟩) = |ψ⟩|ω_{k+1}⟩`
  for `1`-eigenvectors of `W(P(s))` (`main.tex:533`).
- `projGammaTrue_comm_alg2RangeUnitary`: commutation of `|1⟩⟨1|_{γ_i}` with subsequent steps
  `U_{qfs}(s_j)` (`j > i`, `main.tex:541`).
- `norm_projGammaTrue_qfsStepUnitary_qfsState`: exact reduction of step-`k` leakage to
  `‖Π_{v₀ 0} U_{qff}(W(s), t, τ) (|η⟩|v₀⟩|0^τ⟩)‖` (`main.tex:542–547`).
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

section QFSGates

variable {V : Type*}

/-- Five-register index space `Reg₁ × Reg₂ × Reg₃ × Reg₄ × Reg₅` of Algorithm 2
(`main.tex:217, 514`): `((V × V) × ZMod (2 ^ τ)) × (Bool × (Fin r → Bool))`. -/
abbrev QFSReg (V : Type*) (τ r : ℕ) :=
  ((V × V) × ZMod (2 ^ τ)) × (Bool × (Fin r → Bool))

/-- Ancilla flag string `1^k 0^{r-k}` in `Reg₅ = Fin r → Bool` (`main.tex:532`). -/
def qfsFlag (r k : ℕ) : Fin r → Bool :=
  fun j ↦ decide (j.1 < k)

/-- Flipping coordinate `k` of `qfsFlag r k` produces `qfsFlag r (k + 1)`. -/
theorem update_qfsFlag_succ (r k : ℕ) (hk : k < r) :
    Function.update (qfsFlag r k) ⟨k, hk⟩ (!(qfsFlag r k ⟨k, hk⟩)) = qfsFlag r (k + 1) := by
  ext j
  unfold qfsFlag
  by_cases hjk : j = ⟨k, hk⟩
  · subst hjk; simp
  · rw [Function.update_of_ne hjk]
    have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
    by_cases hlt : j.1 < k
    · have hlt' : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hge : ¬(j.1 < k + 1) := by omega
      simp [hlt, hge]

/-- Flipping coordinate `k` of `γ` equals `qfsFlag r k` iff `γ = qfsFlag r (k + 1)`. -/
private theorem update_qfsFlag_iff (r k : ℕ) (hk : k < r) (γ : Fin r → Bool) :
    Function.update γ ⟨k, hk⟩ (!(γ ⟨k, hk⟩)) = qfsFlag r k ↔ γ = qfsFlag r (k + 1) := by
  constructor
  · intro hupd
    have hstep :=
      congrArg (fun f : Fin r → Bool ↦ Function.update f ⟨k, hk⟩ (!(f ⟨k, hk⟩))) hupd
    rw [update_qfsFlag_succ r k hk] at hstep
    rw [← hstep]
    ext j
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]
  · intro hγ
    rw [hγ]
    ext j
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [qfsFlag]
    · rw [Function.update_of_ne hjk]
      have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
      unfold qfsFlag
      by_cases hlt : j.1 < k
      · have hlt' : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hge : ¬(j.1 < k + 1) := by omega
        simp [hlt, hge]

/-- Five-register product state `|ψ⟩ ⊗ |ω_k⟩ = |ψ⟩|v₀⟩|0^τ⟩|0⟩|1^k 0^{r-k}⟩`
(`main.tex:532`). -/
noncomputable def qfsState [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (ψ : EuclideanSpace ℂ V) : EuclideanSpace ℂ (QFSReg V τ r) :=
  prodState
    (prodState (prodState ψ (ket v₀)) (ket (0 : ZMod (2 ^ τ))))
    (prodState (ket false) (ket (qfsFlag r k)))

/-- Coordinate formula for `qfsState`. -/
@[simp]
theorem qfsState_apply [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (ψ : EuclideanSpace ℂ V) (p : QFSReg V τ r) :
    (qfsState v₀ τ r k ψ).ofLp p =
      ψ.ofLp p.1.1.1 * (ket v₀).ofLp p.1.1.2 * (ket (0 : ZMod (2 ^ τ))).ofLp p.1.2 *
        ((ket false).ofLp p.2.1 * (ket (qfsFlag r k)).ofLp p.2.2) := by
  simp only [qfsState, prodState_apply]

/-- `qfsState` is additive in the first-register vector `ψ`. -/
theorem qfsState_add [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (ψ φ : EuclideanSpace ℂ V) :
    qfsState v₀ τ r k (ψ + φ) = qfsState v₀ τ r k ψ + qfsState v₀ τ r k φ := by
  ext p
  simp only [qfsState_apply, PiLp.add_apply]
  ring

/-- `qfsState` is `ℂ`-homogeneous in the first-register vector `ψ`. -/
theorem qfsState_smul [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (c : ℂ) (ψ : EuclideanSpace ℂ V) :
    qfsState v₀ τ r k (c • ψ) = c • qfsState v₀ τ r k ψ := by
  ext p
  simp only [qfsState_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `qfsState` preserves inner products in `Reg₁`. -/
theorem inner_qfsState [Fintype V] [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (φ ψ : EuclideanSpace ℂ V) :
    inner ℂ (qfsState v₀ τ r k φ) (qfsState v₀ τ r k ψ) = inner ℂ φ ψ := by
  unfold qfsState
  rw [inner_prodState, inner_prodState, inner_prodState, inner_prodState,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, norm_ket, norm_ket, norm_ket, norm_ket]
  simp

/-- `qfsState` preserves norms. -/
theorem norm_qfsState [Fintype V] [DecidableEq V] (v₀ : V) (τ r k : ℕ)
    (ψ : EuclideanSpace ℂ V) :
    ‖qfsState v₀ τ r k ψ‖ = ‖ψ‖ := by
  unfold qfsState
  rw [norm_prodState, norm_prodState, norm_prodState, norm_prodState, norm_ket, norm_ket,
    norm_ket, norm_ket]
  ring

/-- Permutation unitary matrix associated with any involution `σ : ι → ι` (`σ (σ p) = p`). -/
noncomputable def involUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ι) (hσ : ∀ p, σ (σ p) = p) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun p q ↦ if σ p = q then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ x : ι,
        (if σ p = x then (1 : ℂ) else 0) * star (if σ q = x then (1 : ℂ) else 0) =
          if x = σ p then (if σ q = σ p then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = σ p
      · subst hx
        by_cases hqp : σ q = σ p <;> simp [hqp]
      · simp [hx, Ne.symm hx]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : σ q ≠ σ p := fun h ↦ hpq (by rw [← hσ p, ← hσ q, h])
      simp [hpq, hne]⟩

/-- Action of `involUnitary σ hσ` on any state `Ψ`: `(U Ψ)(p) = Ψ(σ p)`. -/
theorem applyMatrix_involUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ι) (hσ : ∀ p, σ (σ p) = p) (Ψ : EuclideanSpace ℂ ι) (p : ι) :
    (applyMatrix (involUnitary σ hσ : Matrix ι ι ℂ) Ψ).ofLp p = Ψ.ofLp (σ p) := by
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have ht : ∀ q : ι,
      (involUnitary σ hσ : Matrix ι ι ℂ) p q * Ψ.ofLp q = if q = σ p then Ψ.ofLp q else 0 := by
    intro q
    change (if σ p = q then (1 : ℂ) else 0) * Ψ.ofLp q = _
    by_cases hq : q = σ p
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  simp_rw [ht]
  rw [Finset.sum_ite_eq']
  simp

/-- Involution for `X_4`: flips `Reg₄`. -/
private def swapReg4Map (τ r : ℕ) : QFSReg V τ r → QFSReg V τ r :=
  fun ⟨a, ⟨b, γ⟩⟩ ↦ ⟨a, ⟨!b, γ⟩⟩

private theorem swapReg4Map_invol (τ r : ℕ) (p : QFSReg V τ r) :
    swapReg4Map τ r (swapReg4Map τ r p) = p := by
  rcases p with ⟨a, ⟨b, γ⟩⟩
  simp [swapReg4Map]

/-- Pauli-`X` gate on `Reg₄`: `X_4` (`main.tex:216`). -/
noncomputable def gateX4 [Fintype V] [DecidableEq V] (τ r : ℕ) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  involUnitary (swapReg4Map τ r) (swapReg4Map_invol τ r)

/-- Involution for `ccX_{2,4}`: flips `Reg₄` when `Reg₂ = v₀`. -/
private def ccX24Map [DecidableEq V] (v₀ : V) (τ r : ℕ) : QFSReg V τ r → QFSReg V τ r :=
  fun ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩ ↦ ⟨⟨⟨x, y⟩, c⟩, ⟨if y = v₀ then !b else b, γ⟩⟩

private theorem ccX24Map_invol [DecidableEq V] (v₀ : V) (τ r : ℕ) (p : QFSReg V τ r) :
    ccX24Map v₀ τ r (ccX24Map v₀ τ r p) = p := by
  rcases p with ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  by_cases hy : y = v₀ <;> simp [ccX24Map, hy]

/-- Zero-controlled NOT gate `ccX_{2,4}`: flips `Reg₄` when `Reg₂ = |v₀⟩` (`main.tex:216–217`). -/
noncomputable def gateCCX24 [Fintype V] [DecidableEq V] (v₀ : V) (τ r : ℕ) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  involUnitary (ccX24Map v₀ τ r) (ccX24Map_invol v₀ τ r)

/-- Involution for `ccX_{234, γ_i}`: flips bit `i` of `Reg₅` when `Reg₂ = v₀ ∧ Reg₃ = 0 ∧ Reg₄ = 0`.
-/
private def ccX234Map [DecidableEq V] (v₀ : V) (τ r : ℕ) (i : Fin r) :
    QFSReg V τ r → QFSReg V τ r :=
  fun ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩ ↦
    ⟨⟨⟨x, y⟩, c⟩,
      ⟨b, if y = v₀ ∧ c = 0 ∧ b = false then Function.update γ i (!(γ i)) else γ⟩⟩

private theorem ccX234Map_invol [DecidableEq V] (v₀ : V) (τ r : ℕ) (i : Fin r)
    (p : QFSReg V τ r) : ccX234Map v₀ τ r i (ccX234Map v₀ τ r i p) = p := by
  rcases p with ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  by_cases h : y = v₀ ∧ c = 0 ∧ b = false
  · simp only [ccX234Map, h, ↓reduceIte, Function.update_self, Bool.not_not, Prod.mk.injEq,
      true_and]
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  · simp [ccX234Map, h]

/-- Zero-controlled NOT gate `ccX_{234, γ_i}`: flips qubit `i` of `Reg₅` when
`Reg₂ = |v₀⟩`, `Reg₃ = |0^τ⟩`, and `Reg₄ = |0⟩` (`main.tex:216–217, 537`). -/
noncomputable def gateCCX234 [Fintype V] [DecidableEq V] (v₀ : V) (τ r : ℕ) (i : Fin r) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  involUnitary (ccX234Map v₀ τ r i) (ccX234Map_invol v₀ τ r i)

/-- Lift a unitary on `Reg₁ × Reg₂ × Reg₃` to `QFSReg V τ r` as `U ⊗ I_{45}`. -/
noncomputable def liftQFF [Fintype V] [DecidableEq V] {τ : ℕ} (r : ℕ)
    (U : Matrix.unitaryGroup ((V × V) × ZMod (2 ^ τ)) ℂ) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  kroneckerUnitary U (1 : Matrix.unitaryGroup (Bool × (Fin r → Bool)) ℂ)

/-- Inverse of `liftQFF r U` equals `liftQFF r U⁻¹`. -/
theorem liftQFF_inv [Fintype V] [DecidableEq V] {τ : ℕ} (r : ℕ)
    (U : Matrix.unitaryGroup ((V × V) × ZMod (2 ^ τ)) ℂ) :
    (liftQFF r U)⁻¹ = liftQFF r U⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [Submonoid.coe_mul, OneMemClass.coe_one]
  ext ⟨a, y⟩ ⟨a', y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have ht : ∀ z : (V × V) × ZMod (2 ^ τ), ∑ w : Bool × (Fin r → Bool),
      (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (a, y) (z, w) *
        (liftQFF r U⁻¹ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (z, w) (a', y') =
      if y = y' then
        (U : Matrix _ _ ℂ) a z * ((U⁻¹ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) z a'
      else 0 := by
    intro z
    have hw : ∀ w : Bool × (Fin r → Bool),
        (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (a, y) (z, w) *
          (liftQFF r U⁻¹ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (z, w) (a', y') =
        if w = y then (if y = y' then
          (U : Matrix _ _ ℂ) a z * ((U⁻¹ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) z a'
        else 0) else 0 := by
      intro w
      rw [liftQFF, liftQFF, kroneckerUnitary_apply, kroneckerUnitary_apply, OneMemClass.coe_one,
        Matrix.one_apply, Matrix.one_apply]
      by_cases hwy : w = y
      · subst hwy
        by_cases hyy' : w = y' <;> simp [hyy']
      · simp [hwy, Ne.symm hwy]
    simp_rw [hw]
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [ht]
  by_cases hyy' : y = y'
  · subst hyy'
    simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
    have hmul := congrFun (congrFun (congrArg Subtype.val (mul_inv_cancel U)) a) a'
    rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply] at hmul
    exact hmul
  · simp [hyy']

/-- Single-step Algorithm 2 unitary `U_{qfs}(W(s), t, τ)` targeting flag bit `i : Fin r`
(`main.tex:216, 543`):
`ccX_{2,4} · X_4 · (U_{qff}† ⊗ I) · ccX_{234, γ_i} · (U_{qff} ⊗ I) · X_4 · ccX_{2,4}`. -/
noncomputable def qfsStepUnitary [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) (s : Set.Icc (0 : ℝ) 1) (t τ r : ℕ) (i : Fin r) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  let U := liftQFF r (qffUnitary (walkOperator (interpolatedChain P {g} s) v₀) t τ)
  gateCCX24 v₀ τ r * gateX4 τ r * U⁻¹ * gateCCX234 v₀ τ r i * U * gateX4 τ r * gateCCX24 v₀ τ r

/-- Partial composition `U_{qfs}(s_{b-1}) ⋯ U_{qfs}(s_a)` for `a ≤ b ≤ r`. -/
noncomputable def alg2RangeUnitary [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ : ℕ)
    (a b : ℕ) (_hab : a ≤ b) (hb : b ≤ r) : Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  if hlt : a < b then
    qfsStepUnitary P g v₀ (s ⟨b - 1, by omega⟩) t τ r ⟨b - 1, by omega⟩ *
      alg2RangeUnitary P g v₀ s t τ a (b - 1) (by omega) (by omega)
  else
    1
termination_by b - a

/-- Full `r`-step Algorithm 2 unitary `U_{qfs}(s_r) ⋯ U_{qfs}(s_1)` (`main.tex:519–521`). -/
noncomputable def alg2Unitary [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ : ℕ) :
    Matrix.unitaryGroup (QFSReg V τ r) ℂ :=
  alg2RangeUnitary P g v₀ s t τ 0 r (Nat.zero_le r) le_rfl

/-- Unfolding formula for `alg2Unitary`. -/
theorem alg2Unitary_eq [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ : ℕ) :
    alg2Unitary P g v₀ s t τ = alg2RangeUnitary P g v₀ s t τ 0 r (Nat.zero_le r) le_rfl := by
  rfl

/-- Total controlled-`W` calls invoked by `alg2Unitary` (`2` calls to `U_{qff}`/`U_{qff}†` per
step across `r` steps, each using `2^τ - 1` controlled-`W` queries; `main.tex:216, 493, 504`). -/
def alg2ControlledCalls (r τ : ℕ) : ℕ :=
  2 * r * qffControlledCalls τ

/-- Unfolding formula for `alg2ControlledCalls`. -/
theorem alg2ControlledCalls_eq (r τ : ℕ) :
    alg2ControlledCalls r τ = 2 * r * qffControlledCalls τ := by
  rfl

/-- Total ancilla qubits in `Reg₃, Reg₄, Reg₅` used by `alg2Unitary`: `τ + 1 + r`
(`main.tex:217, 504, 514`). -/
def alg2Ancillas (r τ : ℕ) : ℕ :=
  qffAncillas τ + 1 + r

/-- Unfolding formula for `alg2Ancillas`. -/
theorem alg2Ancillas_eq (r τ : ℕ) :
    alg2Ancillas r τ = qffAncillas τ + 1 + r := by
  rfl

/-- Orthogonal projection `|1⟩⟨1|_{γ_i}` onto `Reg₅(i) = true` (`main.tex:540`). -/
noncomputable def projGammaTrue {τ r : ℕ} (i : Fin r)
    (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) : EuclideanSpace ℂ (QFSReg V τ r) :=
  WithLp.toLp 2 fun p ↦ if p.2.2 i = true then Ψ.ofLp p else 0

/-- Coordinate formula for `projGammaTrue`. -/
@[simp]
theorem projGammaTrue_apply {τ r : ℕ} (i : Fin r)
    (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) (p : QFSReg V τ r) :
    (projGammaTrue i Ψ).ofLp p = if p.2.2 i = true then Ψ.ofLp p else 0 := by
  rfl

/-- `projGammaTrue i` is self-adjoint. -/
theorem inner_projGammaTrue_left [Fintype V] {τ r : ℕ} (i : Fin r)
    (Φ Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    inner ℂ (projGammaTrue i Φ) Ψ = inner ℂ Φ (projGammaTrue i Ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2.2 i = true <;> simp [projGammaTrue_apply, hp]

/-- `projGammaTrue i` fixes `qfsState v₀ τ r r ψ` for every `i : Fin r`. -/
theorem projGammaTrue_qfsState_full [DecidableEq V] (v₀ : V) (τ r : ℕ) (i : Fin r)
    (ψ : EuclideanSpace ℂ V) :
    projGammaTrue i (qfsState v₀ τ r r ψ) = qfsState v₀ τ r r ψ := by
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [projGammaTrue_apply]
  by_cases hγ : γ i = true
  · simp [hγ]
  · simp only [hγ]
    have hne : γ ≠ qfsFlag r r := by
      intro heq
      apply hγ
      rw [heq]
      simp [qfsFlag, i.2]
    simp [qfsState_apply, ket_apply, hne]

/-- Empty range `alg2RangeUnitary a a = 1`. -/
theorem alg2RangeUnitary_self [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ a : ℕ)
    (ha : a ≤ r) :
    alg2RangeUnitary P g v₀ s t τ a a le_rfl ha = 1 := by
  rw [alg2RangeUnitary]
  simp

/-- Right-step unfolding of `alg2RangeUnitary`. -/
theorem alg2RangeUnitary_succ_right [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ a b : ℕ)
    (hab : a ≤ b) (hb : b + 1 ≤ r) :
    alg2RangeUnitary P g v₀ s t τ a (b + 1) (by omega) hb =
      qfsStepUnitary P g v₀ (s ⟨b, hb⟩) t τ r ⟨b, hb⟩ *
        alg2RangeUnitary P g v₀ s t τ a b hab (by omega) := by
  conv_lhs => rw [alg2RangeUnitary]
  have hlt : a < b + 1 := by omega
  simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel]

/-- Left-step unfolding: `U(a, b) = U(a + 1, b) * U_{qfs}(s_a)` for `a < b`. -/
theorem alg2RangeUnitary_split_left [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ a b : ℕ)
    (hab : a < b) (hb : b ≤ r) :
    alg2RangeUnitary P g v₀ s t τ a b hab.le hb =
      alg2RangeUnitary P g v₀ s t τ (a + 1) b hab hb *
        qfsStepUnitary P g v₀ (s ⟨a, by omega⟩) t τ r ⟨a, by omega⟩ := by
  have hgen : ∀ d b (hab : a < b) (hb : b ≤ r), b - (a + 1) = d →
      alg2RangeUnitary P g v₀ s t τ a b hab.le hb =
        alg2RangeUnitary P g v₀ s t τ (a + 1) b hab hb *
          qfsStepUnitary P g v₀ (s ⟨a, by omega⟩) t τ r ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro b hab hb hd
      have hba : b = a + 1 := by omega
      subst hba
      rw [alg2RangeUnitary_self, one_mul,
        alg2RangeUnitary_succ_right P g v₀ s t τ a a le_rfl hb, alg2RangeUnitary_self, mul_one]
    | succ d ih =>
      intro b hab hb hd
      have hb_pos : 1 ≤ b := by omega
      have hbm : b = (b - 1) + 1 := by omega
      have hlt' : a < b - 1 := by omega
      have hle' : b - 1 ≤ r := by omega
      have hprev := ih (b - 1) hlt' hle' (by omega)
      conv_lhs => rw [alg2RangeUnitary]
      simp only [hab, ↓reduceDIte]
      conv_rhs =>
        arg 1
        rw [alg2RangeUnitary]
      have hlt2 : a + 1 < b := by omega
      simp only [hlt2, ↓reduceDIte]
      rw [hprev, mul_assoc]
  exact hgen (b - (a + 1)) b hab hb rfl

/-- `X_4 * ccX_{2,4}` acts as the identity on any `qfsState` (since `Reg₂ = v₀`). -/
theorem applyMatrix_gateX4_gateCCX24_qfsState [Fintype V] [DecidableEq V]
    (v₀ : V) (τ r k : ℕ) (ψ : EuclideanSpace ℂ V) :
    applyMatrix ((gateX4 (V := V) τ r * gateCCX24 v₀ τ r : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k ψ) =
      qfsState v₀ τ r k ψ := by
  rw [Submonoid.coe_mul, applyMatrix_mul]
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [gateX4, applyMatrix_involUnitary, gateCCX24, applyMatrix_involUnitary]
  by_cases hy : y = v₀
  · subst hy
    simp [swapReg4Map, ccX24Map]
  · simp [swapReg4Map, ccX24Map, qfsState_apply, ket_apply, hy]

/-- `ccX_{2,4} * X_4` acts as the identity on any `qfsState` (since `Reg₂ = v₀`). -/
theorem applyMatrix_gateCCX24_gateX4_qfsState [Fintype V] [DecidableEq V]
    (v₀ : V) (τ r k : ℕ) (ψ : EuclideanSpace ℂ V) :
    applyMatrix ((gateCCX24 v₀ τ r * gateX4 (V := V) τ r : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k ψ) =
      qfsState v₀ τ r k ψ := by
  rw [Submonoid.coe_mul, applyMatrix_mul]
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [gateCCX24, applyMatrix_involUnitary, gateX4, applyMatrix_involUnitary]
  by_cases hy : y = v₀
  · subst hy
    simp [swapReg4Map, ccX24Map]
  · simp [swapReg4Map, ccX24Map, qfsState_apply, ket_apply, hy]

/-- `ccX_{234, γ_k}` advances `qfsState v₀ τ r k ψ` to `qfsState v₀ τ r (k + 1) ψ`. -/
theorem applyMatrix_gateCCX234_qfsState [Fintype V] [DecidableEq V]
    (v₀ : V) (τ r k : ℕ) (hk : k < r) (ψ : EuclideanSpace ℂ V) :
    applyMatrix (gateCCX234 v₀ τ r ⟨k, hk⟩ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (qfsState v₀ τ r k ψ) =
      qfsState v₀ τ r (k + 1) ψ := by
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [gateCCX234, applyMatrix_involUnitary]
  dsimp only [ccX234Map]
  by_cases h : y = v₀ ∧ c = 0 ∧ b = false
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, qfsState_apply, ket_apply, mul_one, one_mul]
    have hiff := update_qfsFlag_iff r k hk γ
    by_cases hγ : γ = qfsFlag r (k + 1)
    · have h1 := hiff.mpr hγ
      rw [h1, hγ]
      simp
    · have h1 : Function.update γ ⟨k, hk⟩ (!(γ ⟨k, hk⟩)) ≠ qfsFlag r k := mt hiff.mp hγ
      simp [hγ, h1]
  · simp only [h, ↓reduceIte, qfsState_apply, ket_apply]
    push Not at h
    by_cases hy : y = v₀
    · by_cases hc : c = 0
      · have hb : b ≠ false := h hy hc
        simp [hb]
      · simp [hc]
    · simp [hy]

/-- **Fixed-state preservation**: if `W(P(s)) (|ψ⟩|v₀⟩) = |ψ⟩|v₀⟩`, then
`U_{qfs}(s, t, τ, k) (|ψ⟩|ω_k⟩) = |ψ⟩|ω_{k+1}⟩` (`main.tex:533`). -/
theorem qfsStepUnitary_apply_fixed [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) (s : Set.Icc (0 : ℝ) 1) (t τ r k : ℕ) (hk : k < r)
    {ψ : EuclideanSpace ℂ V}
    (hfix : applyMatrix (walkOperator (interpolatedChain P {g} s) v₀ :
        Matrix (V × V) (V × V) ℂ) (prodState ψ (ket v₀)) = prodState ψ (ket v₀)) :
    applyMatrix (qfsStepUnitary P g v₀ s t τ r ⟨k, hk⟩ :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k ψ) =
      qfsState v₀ τ r (k + 1) ψ := by
  set U0 := qffUnitary (walkOperator (interpolatedChain P {g} s) v₀) t τ
  set U := liftQFF r U0
  have hU0_fix :
      applyMatrix (U0 : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
        (prodState (prodState ψ (ket v₀)) (ket 0)) =
        prodState (prodState ψ (ket v₀)) (ket 0) :=
    qffUnitary_apply_fixed (walkOperator (interpolatedChain P {g} s) v₀) t τ hfix
  have hU_fix : ∀ m : ℕ,
      applyMatrix (U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r m ψ) =
        qfsState v₀ τ r m ψ := by
    intro m
    dsimp only [U, liftQFF, qfsState]
    rw [applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one, applyMatrix_one, hU0_fix]
  have hUinv_fix : ∀ m : ℕ,
      applyMatrix ((U⁻¹ : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r m ψ) =
        qfsState v₀ τ r m ψ := by
    intro m
    calc applyMatrix ((U⁻¹ : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
            Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r m ψ)
        = applyMatrix ((U⁻¹ : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
            Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (applyMatrix (U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r m ψ)) := by
          rw [hU_fix m]
      _ = applyMatrix ((U⁻¹ * U : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
            Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r m ψ) := by
          rw [Submonoid.coe_mul, applyMatrix_mul]
      _ = qfsState v₀ τ r m ψ := by
          rw [inv_mul_cancel, OneMemClass.coe_one, applyMatrix_one]
  dsimp only [qfsStepUnitary]
  have hassoc :
      gateCCX24 v₀ τ r * gateX4 τ r * U⁻¹ * gateCCX234 v₀ τ r ⟨k, hk⟩ * U * gateX4 τ r *
          gateCCX24 v₀ τ r =
        (gateCCX24 v₀ τ r * gateX4 τ r) *
          (U⁻¹ * (gateCCX234 v₀ τ r ⟨k, hk⟩ * (U * (gateX4 τ r * gateCCX24 v₀ τ r)))) := by
    simp only [mul_assoc]
  change applyMatrix ((gateCCX24 v₀ τ r * gateX4 τ r * U⁻¹ * gateCCX234 v₀ τ r ⟨k, hk⟩ *
      U * gateX4 τ r * gateCCX24 v₀ τ r : Matrix.unitaryGroup (QFSReg V τ r) ℂ) :
      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k ψ) = _
  rw [hassoc, Submonoid.coe_mul, applyMatrix_mul, Submonoid.coe_mul, applyMatrix_mul,
    Submonoid.coe_mul, applyMatrix_mul, Submonoid.coe_mul, applyMatrix_mul,
    Submonoid.coe_mul, applyMatrix_mul,
    applyMatrix_gateX4_gateCCX24_qfsState, hU_fix k, applyMatrix_gateCCX234_qfsState,
    hUinv_fix (k + 1), ← applyMatrix_mul, ← Submonoid.coe_mul,
    applyMatrix_gateCCX24_gateX4_qfsState]

/-- Commutation helpers for `projGammaTrue i` against all gates that do not flip bit `i`. -/
private theorem projGammaTrue_comm_gateX4 [Fintype V] [DecidableEq V] {τ r : ℕ}
    (i : Fin r) (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (gateX4 (V := V) τ r :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (gateX4 (V := V) τ r : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (projGammaTrue i Ψ) := by
  ext ⟨a, ⟨b, γ⟩⟩
  rw [projGammaTrue_apply, gateX4, applyMatrix_involUnitary, applyMatrix_involUnitary,
    projGammaTrue_apply]
  rfl

private theorem projGammaTrue_comm_gateCCX24 [Fintype V] [DecidableEq V] {τ r : ℕ}
    (v₀ : V) (i : Fin r) (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (gateCCX24 v₀ τ r : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (gateCCX24 v₀ τ r : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (projGammaTrue i Ψ) := by
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [projGammaTrue_apply, gateCCX24, applyMatrix_involUnitary, applyMatrix_involUnitary,
    projGammaTrue_apply]
  rfl

private theorem projGammaTrue_comm_gateCCX234_of_ne [Fintype V] [DecidableEq V] {τ r : ℕ}
    (v₀ : V) {i j : Fin r} (hne : i ≠ j) (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (gateCCX234 v₀ τ r j :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (gateCCX234 v₀ τ r j : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (projGammaTrue i Ψ) := by
  ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
  rw [projGammaTrue_apply, gateCCX234, applyMatrix_involUnitary, applyMatrix_involUnitary,
    projGammaTrue_apply]
  dsimp only [ccX234Map]
  by_cases h : y = v₀ ∧ c = 0 ∧ b = false
  · simp [h, Function.update_of_ne hne]
  · simp [h]

private theorem projGammaTrue_comm_liftQFF [Fintype V] [DecidableEq V] {τ r : ℕ}
    (i : Fin r) (U : Matrix.unitaryGroup ((V × V) × ZMod (2 ^ τ)) ℂ)
    (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (projGammaTrue i Ψ) := by
  ext ⟨a, ⟨b, γ⟩⟩
  have hrow : ∀ (Φ : EuclideanSpace ℂ (QFSReg V τ r)),
      (applyMatrix (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Φ).ofLp (a, (b, γ)) =
        ∑ a' : (V × V) × ZMod (2 ^ τ),
          (U : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ) a a' *
            Φ.ofLp (a', (b, γ)) := by
    intro Φ
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    have ht : ∀ y' : Bool × (Fin r → Bool),
        (liftQFF r U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (a, (b, γ)) (a', y') *
            Φ.ofLp (a', y') =
          if y' = (b, γ) then
            (U : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ) a a' *
              Φ.ofLp (a', (b, γ))
          else 0 := by
      intro y'
      rw [liftQFF, kroneckerUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hy : y' = (b, γ)
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    simp
  rw [projGammaTrue_apply, hrow Ψ, hrow (projGammaTrue i Ψ)]
  by_cases hγ : γ i = true
  · simp only [hγ, ↓reduceIte]
    refine Finset.sum_congr rfl fun a' _ ↦ by simp [projGammaTrue_apply, hγ]
  · simp only [hγ]
    symm
    refine Finset.sum_eq_zero fun a' _ ↦ by simp [projGammaTrue_apply, hγ]

/-- `projGammaTrue i` commutes with `qfsStepUnitary ... j` whenever `i ≠ j` (`main.tex:541`). -/
theorem projGammaTrue_comm_qfsStepUnitary [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) (s : Set.Icc (0 : ℝ) 1) (t τ r : ℕ)
    {i j : Fin r} (hne : i ≠ j) (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (qfsStepUnitary P g v₀ s t τ r j :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (qfsStepUnitary P g v₀ s t τ r j :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (projGammaTrue i Ψ) := by
  set U0 := qffUnitary (walkOperator (interpolatedChain P {g} s) v₀) t τ
  dsimp only [qfsStepUnitary]
  change projGammaTrue i (applyMatrix ((gateCCX24 v₀ τ r * gateX4 τ r * (liftQFF r U0)⁻¹ *
      gateCCX234 v₀ τ r j * liftQFF r U0 * gateX4 τ r * gateCCX24 v₀ τ r :
      Matrix.unitaryGroup (QFSReg V τ r) ℂ) : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) = _
  rw [liftQFF_inv]
  simp only [Submonoid.coe_mul, applyMatrix_mul]
  rw [projGammaTrue_comm_gateCCX24, projGammaTrue_comm_gateX4, projGammaTrue_comm_liftQFF,
    projGammaTrue_comm_gateCCX234_of_ne v₀ hne, projGammaTrue_comm_liftQFF,
    projGammaTrue_comm_gateX4, projGammaTrue_comm_gateCCX24]

/-- `projGammaTrue i` commutes with `alg2RangeUnitary ... a b` whenever `i.1 < a`
(`main.tex:541`). -/
theorem projGammaTrue_comm_alg2RangeUnitary [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) {r : ℕ} (s : Fin r → Set.Icc (0 : ℝ) 1) (t τ a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ r) {i : Fin r} (hi : i.1 < a)
    (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    projGammaTrue i (applyMatrix (alg2RangeUnitary P g v₀ s t τ a b hab hb :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
      applyMatrix (alg2RangeUnitary P g v₀ s t τ a b hab hb :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (projGammaTrue i Ψ) := by
  have hgen : ∀ d b (hab : a ≤ b) (hb : b ≤ r), b - a = d →
      projGammaTrue i (applyMatrix (alg2RangeUnitary P g v₀ s t τ a b hab hb :
          Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) Ψ) =
        applyMatrix (alg2RangeUnitary P g v₀ s t τ a b hab hb :
          Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (projGammaTrue i Ψ) := by
    intro d
    induction d with
    | zero =>
      intro b hab hb hd
      have hba : b = a := by omega
      subst hba
      rw [alg2RangeUnitary_self, OneMemClass.coe_one, applyMatrix_one, applyMatrix_one]
    | succ d ih =>
      intro b hab hb hd
      have hlt : a < b := by omega
      have hne : i ≠ ⟨b - 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      conv_lhs =>
        arg 2
        rw [alg2RangeUnitary]
      conv_rhs =>
        rw [alg2RangeUnitary]
      simp only [hlt, ↓reduceDIte, Submonoid.coe_mul, applyMatrix_mul]
      rw [projGammaTrue_comm_qfsStepUnitary P g v₀ _ t τ r hne,
        ih (b - 1) (by omega) (by omega) (by omega)]
  exact hgen (b - a) b hab hb rfl

/-- **Key single-step error reduction** (`main.tex:542–547`):
`‖|1⟩⟨1|_{γ_k} U_{qfs}(s, t, τ, k) (|η⟩|ω_k⟩)‖ = ‖Π_{v₀ 0} U_{qff}(W(s), t, τ) (|η⟩|v₀⟩|0^τ⟩)‖`.
-/
theorem norm_projGammaTrue_qfsStepUnitary_qfsState [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (g v₀ : V) (s : Set.Icc (0 : ℝ) 1) (t τ r k : ℕ) (hk : k < r)
    (η : EuclideanSpace ℂ V) :
    ‖projGammaTrue ⟨k, hk⟩
        (applyMatrix (qfsStepUnitary P g v₀ s t τ r ⟨k, hk⟩ :
          Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k η))‖ =
      ‖projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator (interpolatedChain P {g} s) v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState η (ket v₀)) (ket 0)))‖ := by
  set U0 := qffUnitary (walkOperator (interpolatedChain P {g} s) v₀) t τ
  set U := liftQFF r U0
  let Φ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ)) :=
    applyMatrix (U0 : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
      (prodState (prodState η (ket v₀)) (ket 0))
  have hpost :
      projGammaTrue ⟨k, hk⟩
          (applyMatrix (gateCCX234 v₀ τ r ⟨k, hk⟩ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (prodState Φ (prodState (ket false) (ket (qfsFlag r k))))) =
        prodState (projInitAncillaZero v₀ Φ) (prodState (ket false) (ket (qfsFlag r (k + 1)))) := by
    ext ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩
    simp only [projGammaTrue_apply, gateCCX234, applyMatrix_involUnitary, prodState_apply,
      projInitAncillaZero_apply, ket_apply, ccX234Map]
    by_cases hcond : y = v₀ ∧ c = 0 ∧ b = false
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, one_mul]
      have hiff := update_qfsFlag_iff r k hk γ
      by_cases hγ : γ = qfsFlag r (k + 1)
      · have htrue : γ ⟨k, hk⟩ = true := by rw [hγ]; simp [qfsFlag]
        have hupd := hiff.mpr hγ
        rw [hupd, htrue, hγ]
        simp
      · have hupd : Function.update γ ⟨k, hk⟩ (!(γ ⟨k, hk⟩)) ≠ qfsFlag r k := mt hiff.mp hγ
        by_cases htrue : γ ⟨k, hk⟩ = true
        · have hite : (if Function.update γ ⟨k, hk⟩ (!(γ ⟨k, hk⟩)) = qfsFlag r k
              then (1 : ℂ) else 0) = 0 := by simp [hupd]
          rw [hite]
          simp [htrue, hγ]
        · simp [htrue, hγ]
    · simp only [hcond, ↓reduceIte]
      have hnot_both : ¬(γ ⟨k, hk⟩ = true ∧ γ = qfsFlag r k) := by
        rintro ⟨htrue, rfl⟩
        simp [qfsFlag] at htrue
      have hzero_lhs :
          (if γ ⟨k, hk⟩ = true then
              Φ.ofLp ((x, y), c) *
                ((if b = false then (1 : ℂ) else 0) * (if γ = qfsFlag r k then 1 else 0))
            else 0) = 0 := by
        by_cases htrue : γ ⟨k, hk⟩ = true
        · have hne : γ ≠ qfsFlag r k := fun heq ↦ hnot_both ⟨htrue, heq⟩
          simp [htrue, hne]
        · simp [htrue]
      have hzero_rhs :
          (if y = v₀ ∧ c = 0 then Φ.ofLp ((x, y), c) else 0) *
            ((if b = false then (1 : ℂ) else 0) *
              (if γ = qfsFlag r (k + 1) then 1 else 0)) = 0 := by
        by_cases hyc : y = v₀ ∧ c = 0
        · have hb : b ≠ false := fun hb0 ↦ hcond ⟨hyc.1, hyc.2, hb0⟩
          simp [hb]
        · simp [hyc]
      rw [hzero_lhs, hzero_rhs]
  dsimp only [qfsStepUnitary]
  have hassoc :
      gateCCX24 v₀ τ r * gateX4 τ r * U⁻¹ * gateCCX234 v₀ τ r ⟨k, hk⟩ * U * gateX4 τ r *
          gateCCX24 v₀ τ r =
        gateCCX24 v₀ τ r * (gateX4 τ r * (U⁻¹ * (gateCCX234 v₀ τ r ⟨k, hk⟩ *
          (U * (gateX4 τ r * gateCCX24 v₀ τ r))))) := by
    simp only [mul_assoc]
  change ‖projGammaTrue ⟨k, hk⟩ (applyMatrix ((gateCCX24 v₀ τ r * gateX4 τ r * U⁻¹ *
      gateCCX234 v₀ τ r ⟨k, hk⟩ * U * gateX4 τ r * gateCCX24 v₀ τ r :
      Matrix.unitaryGroup (QFSReg V τ r) ℂ) : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
      (qfsState v₀ τ r k η))‖ = ‖projInitAncillaZero v₀ Φ‖
  rw [hassoc, Submonoid.coe_mul, applyMatrix_mul, Submonoid.coe_mul, applyMatrix_mul,
    Submonoid.coe_mul, applyMatrix_mul, Submonoid.coe_mul, applyMatrix_mul,
    Submonoid.coe_mul, applyMatrix_mul, applyMatrix_gateX4_gateCCX24_qfsState]
  have hU_apply :
      applyMatrix (U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k η) =
        prodState Φ (prodState (ket false) (ket (qfsFlag r k))) := by
    dsimp only [U, liftQFF, qfsState, Φ]
    rw [applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one, applyMatrix_one]
  rw [hU_apply, show U⁻¹ = liftQFF r U0⁻¹ from liftQFF_inv r U0, projGammaTrue_comm_gateCCX24,
    projGammaTrue_comm_gateX4, projGammaTrue_comm_liftQFF,
    norm_applyMatrix_unitary, norm_applyMatrix_unitary, norm_applyMatrix_unitary, hpost,
    norm_prodState, norm_prodState, norm_ket, norm_ket, mul_one, mul_one]

end QFSGates

end

end Papers.arxiv_2209_04162
