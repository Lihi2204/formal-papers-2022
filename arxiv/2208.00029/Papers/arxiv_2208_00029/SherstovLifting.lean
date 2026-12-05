module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.SherstovDual
public import Papers.arxiv_2208_00029.QuantumRepeat
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov's entanglement-assisted quantum `Ver`-lifting theorem

This module proves the entanglement-assisted quantum half of Sherstov's generalized pattern-matrix
lifting theorem for the 2-bit versatile gadget `Ver : ℤ/4ℤ × ℤ/4ℤ → {0, 1}` (Sherstov 2011,
Section 12; used in Lemma 7 of `collision.tex:265-270`) unconditionally under standard Lean axioms.

Combining Kremer's decomposition for `QuantumProtocol`, Schmidt decomposition of the arbitrary prior
entangled state `|φ₀⟩` via `Matrix.IsHermitian.eigenvectorBasis`, the Frobenius trace-norm bound,
the `Ver`-lifted dual matrix spectral norm bound (`verDualMatrix_l2_opNorm_sq_le`), and `repeatRun`
amplification (`QuantumProtocol.ecomplexity_one_sixth_le_one_third`) yields
`partialApproxDegree (1 / 3) f ≤ 128 * (Q*_{1/3}(f ∘ Ver) + 1) + 7`.

## Main results

* `Papers.arxiv_2208_00029.sherstov_ver_quantum_lifting`: entanglement-assisted quantum
  `Ver`-lifting theorem.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Entanglement-assisted quantum `Ver`-lifting (Kremer + Schmidt) -/

/-- Kremer decomposition of a `QuantumProtocol` after `k ≤ P.qubits` rounds:
`P.stateAt x y k hk` is a sum over `m : BitString k` of local operators `A m c x ⊗ B m c y` acting
on `P.init`, with Alice/Bob Gram sums `2^kB • 1` and `2^kA • 1` (`kA + kB = k`). -/
private theorem kremer_decomposition {X Y Z : Type*} [Fintype Z] (P : QuantumProtocol X Y Z)
    (k : ℕ) (hk : k ≤ P.qubits) :
    ∃ (kA kB : ℕ) (A : BitString k → Bool → X → Matrix P.HA P.HA ℂ)
      (B : BitString k → Bool → Y → Matrix P.HB P.HB ℂ),
      kA + kB = k ∧
      (∀ x y a b c,
        (P.stateAt x y k hk).ofLp (a, b, c) =
          ∑ m : BitString k, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
            A m c x a a₀ * B m c y b b₀ * P.init.ofLp (a₀, b₀)) ∧
      (∀ x, ∑ m : BitString k, ∑ c : Bool, (A m c x)ᴴ * A m c x = ((2 ^ kB : ℕ) : ℂ) • 1) ∧
      (∀ y, ∑ m : BitString k, ∑ c : Bool, (B m c y)ᴴ * B m c y = ((2 ^ kA : ℕ) : ℂ) • 1) := by
  induction k with
  | zero =>
    refine ⟨0, 0,
      (fun _ c _ => if c = false then 1 else 0),
      (fun _ c _ => if c = false then 1 else 0),
      rfl, ?_, ?_, ?_⟩
    · intro x y a b c
      rw [QuantumProtocol.stateAt_zero, QuantumProtocol.initState_ofLp]
      have huniq : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext m; simp [funext_iff]
      rw [huniq, Finset.sum_singleton]
      by_cases hc : c = false
      · subst hc
        simp only [↓reduceIte, Matrix.one_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b₀ _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a₀ _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hc]
    · intro x
      have huniq : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext m; simp [funext_iff]
      rw [huniq, Finset.sum_singleton, Fintype.sum_bool]
      simp
    · intro y
      have huniq : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext m; simp [funext_iff]
      rw [huniq, Finset.sum_singleton, Fintype.sum_bool]
      simp
  | succ k ih =>
    obtain ⟨kA, kB, A, B, hsum_k, hstate, hgramA, hgramB⟩ := ih (Nat.le_of_succ_le hk)
    let eCons : (Bool × BitString k) ≃ BitString (k + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun m => (m 0, Fin.tail m)
        left_inv := fun ⟨c, m⟩ => by simp [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun m => Fin.cons_self_tail m }
    by_cases hsp : P.speaker ⟨k, hk⟩ = false
    · let Ublk (x : X) (c' c : Bool) : Matrix P.HA P.HA ℂ :=
        fun a a' => P.aliceU ⟨k, hk⟩ x (a, c') (a', c)
      let A' : BitString (k + 1) → Bool → X → Matrix P.HA P.HA ℂ :=
        fun m c' x => Ublk x c' (m 0) * A (Fin.tail m) (m 0) x
      let B' : BitString (k + 1) → Bool → Y → Matrix P.HB P.HB ℂ :=
        fun m _ y => B (Fin.tail m) (m 0) y
      refine ⟨kA + 1, kB, A', B', by omega, ?_, ?_, ?_⟩
      · intro x y a b c'
        simp only [QuantumProtocol.stateAt_succ, hsp, ↓reduceIte, applyAlice_ofLp]
        simp_rw [hstate x y]
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlhs : ∑ a' : P.HA, P.aliceU ⟨k, hk⟩ x (a, c') (a', c) *
            ∑ m : BitString k, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
              A m c x a' a₀ * B m c y b b₀ * P.init.ofLp (a₀, b₀) =
          ∑ m : BitString k, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
            (Ublk x c' c * A m c x) a a₀ * B m c y b b₀ * P.init.ofLp (a₀, b₀) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₀ _ => ?_
          rw [Matrix.mul_apply]
          simp only [Ublk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => by ring
        rw [hlhs]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [A', B', eCons]
      · intro x
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hstep : ∀ c : Bool, ∀ m : BitString k,
            ∑ c' : Bool, (A' (Fin.cons c m) c' x)ᴴ * A' (Fin.cons c m) c' x =
              (A m c x)ᴴ * A m c x := by
          intro c m
          have hUsum : ∑ c' : Bool, (Ublk x c' c)ᴴ * Ublk x c' c = 1 := by
            have hUU := (Matrix.mem_unitaryGroup_iff').mp (P.aliceU_unitary ⟨k, hk⟩ x)
            rw [Matrix.star_eq_conjTranspose] at hUU
            ext a₁ a₂
            have hEntry := congrFun (congrFun hUU (a₁, c)) (a₂, c)
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, and_true] at hEntry ⊢
            dsimp only [Ublk]
            rw [Finset.sum_comm]
            exact hEntry
          have hfact : ∀ c' : Bool,
              (A' (Fin.cons c m) c' x)ᴴ * A' (Fin.cons c m) c' x =
                (A m c x)ᴴ * ((Ublk x c' c)ᴴ * Ublk x c' c) * A m c x := fun c' => by
            simp only [A', Fin.cons_zero, Fin.tail_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          simp_rw [hfact, ← Finset.sum_mul, ← Finset.mul_sum, hUsum, Matrix.mul_one]
        simp_rw [eCons, Equiv.coe_fn_mk, hstep]
        rw [Finset.sum_comm]
        exact hgramA x
      · intro y
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hstep : ∀ c : Bool, ∀ m : BitString k,
            ∑ c' : Bool, (B' (Fin.cons c m) c' y)ᴴ * B' (Fin.cons c m) c' y =
              (2 : ℂ) • ((B m c y)ᴴ * B m c y) := fun c m => by
          simp only [B', Fin.cons_zero, Fin.tail_cons, Fintype.sum_bool, two_smul]
        simp_rw [eCons, Equiv.coe_fn_mk, hstep, ← Finset.smul_sum]
        rw [Finset.sum_comm, hgramB y, smul_smul]
        congr 1
        push_cast
        rw [pow_succ']
    · let Vblk (y : Y) (c' c : Bool) : Matrix P.HB P.HB ℂ :=
        fun b b' => P.bobU ⟨k, hk⟩ y (b, c') (b', c)
      let A' : BitString (k + 1) → Bool → X → Matrix P.HA P.HA ℂ :=
        fun m _ x => A (Fin.tail m) (m 0) x
      let B' : BitString (k + 1) → Bool → Y → Matrix P.HB P.HB ℂ :=
        fun m c' y => Vblk y c' (m 0) * B (Fin.tail m) (m 0) y
      refine ⟨kA, kB + 1, A', B', by omega, ?_, ?_, ?_⟩
      · intro x y a b c'
        simp only [QuantumProtocol.stateAt_succ, eq_false hsp, ↓reduceIte, applyBob_ofLp]
        simp_rw [hstate x y]
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlhs : ∑ b' : P.HB, P.bobU ⟨k, hk⟩ y (b, c') (b', c) *
            ∑ m : BitString k, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
              A m c x a a₀ * B m c y b' b₀ * P.init.ofLp (a₀, b₀) =
          ∑ m : BitString k, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
            A m c x a a₀ * (Vblk y c' c * B m c y) b b₀ * P.init.ofLp (a₀, b₀) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₀ _ => ?_
          rw [Matrix.mul_apply]
          simp only [Vblk, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => by ring
        rw [hlhs]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [A', B', eCons]
      · intro x
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hstep : ∀ c : Bool, ∀ m : BitString k,
            ∑ c' : Bool, (A' (Fin.cons c m) c' x)ᴴ * A' (Fin.cons c m) c' x =
              (2 : ℂ) • ((A m c x)ᴴ * A m c x) := fun c m => by
          simp only [A', Fin.cons_zero, Fin.tail_cons, Fintype.sum_bool, two_smul]
        simp_rw [eCons, Equiv.coe_fn_mk, hstep, ← Finset.smul_sum]
        rw [Finset.sum_comm, hgramA x, smul_smul]
        congr 1
        push_cast
        rw [pow_succ']
      · intro y
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hstep : ∀ c : Bool, ∀ m : BitString k,
            ∑ c' : Bool, (B' (Fin.cons c m) c' y)ᴴ * B' (Fin.cons c m) c' y =
              (B m c y)ᴴ * B m c y := by
          intro c m
          have hVsum : ∑ c' : Bool, (Vblk y c' c)ᴴ * Vblk y c' c = 1 := by
            have hVV := (Matrix.mem_unitaryGroup_iff').mp (P.bobU_unitary ⟨k, hk⟩ y)
            rw [Matrix.star_eq_conjTranspose] at hVV
            ext b₁ b₂
            have hEntry := congrFun (congrFun hVV (b₁, c)) (b₂, c)
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, and_true] at hEntry ⊢
            dsimp only [Vblk]
            rw [Finset.sum_comm]
            exact hEntry
          have hfact : ∀ c' : Bool,
              (B' (Fin.cons c m) c' y)ᴴ * B' (Fin.cons c m) c' y =
                (B m c y)ᴴ * ((Vblk y c' c)ᴴ * Vblk y c' c) * B m c y := fun c' => by
            simp only [B', Fin.cons_zero, Fin.tail_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          simp_rw [hfact, ← Finset.sum_mul, ← Finset.mul_sum, hVsum, Matrix.mul_one]
        simp_rw [eCons, Equiv.coe_fn_mk, hstep]
        rw [Finset.sum_comm]
        exact hgramB y

/-- Schmidt decomposition of a unit vector `φ ∈ ℂ^(HA × HB)` via
`Matrix.IsHermitian.eigenvectorBasis` on `Φᴴ Φ`: produces nonnegative weights `λ : HB → ℝ` summing
to `1` and sub-orthonormal / orthonormal families `u : HB → (HA → ℂ)`, `v : HB → (HB → ℂ)` with
`φ (a, b) = ∑ j, √(λ j) * u j a * v j b`. -/
private theorem schmidt_decomposition {HA HB : Type*} [Fintype HA] [Fintype HB]
    [DecidableEq HB] (φ : EuclideanSpace ℂ (HA × HB)) (hφ : ‖φ‖ = 1) :
    ∃ (lam : HB → ℝ) (u : HB → HA → ℂ) (v : HB → HB → ℂ),
      (∀ j, 0 ≤ lam j) ∧
      (∑ j : HB, lam j = 1) ∧
      (∀ a b, φ.ofLp (a, b) = ∑ j : HB, (Real.sqrt (lam j) : ℂ) * u j a * v j b) ∧
      (∀ j₁ j₂, ∑ a : HA, star (u j₁ a) * u j₂ a = if j₁ = j₂ ∧ lam j₁ ≠ 0 then 1 else 0) ∧
      (∀ j₁ j₂, ∑ b : HB, star (v j₁ b) * v j₂ b = if j₁ = j₂ then 1 else 0) := by
  let Φ : Matrix HA HB ℂ := fun a b => φ.ofLp (a, b)
  let H : Matrix HB HB ℂ := Φᴴ * Φ
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Φ
  have hH : H.IsHermitian := hH_psd.isHermitian
  let lam : HB → ℝ := hH.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j => hH_psd.eigenvalues_nonneg j
  have hlam_sum : ∑ j : HB, lam j = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have htr_norm : H.trace = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [H, Matrix.trace, Matrix.diag, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
      dsimp only [Φ]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [htr_norm, hφ, one_pow, Complex.ofReal_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  let eb := hH.eigenvectorBasis
  let v : HB → HB → ℂ := fun j b => star ((eb j).ofLp b)
  let u : HB → HA → ℂ := fun j a =>
    if lam j = 0 then 0 else ((Real.sqrt (lam j) : ℂ)⁻¹) * (Φ *ᵥ (eb j).ofLp) a
  have hv_orth : ∀ j₁ j₂ : HB, ∑ b : HB, star (v j₁ b) * v j₂ b = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have ho := orthonormal_iff_ite.mp eb.orthonormal j₂ j₁
    simp only [PiLp.inner_apply, RCLike.inner_apply] at ho
    have heq : ∑ b : HB, star (v j₁ b) * v j₂ b =
        ∑ b : HB, (eb j₁).ofLp b * (starRingEnd ℂ) ((eb j₂).ofLp b) := by
      refine Finset.sum_congr rfl fun b _ => by simp [v]
    rw [heq, ho]
    by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
  have hPhi_inner : ∀ j₁ j₂ : HB,
      ∑ a : HA, star ((Φ *ᵥ (eb j₁).ofLp) a) * (Φ *ᵥ (eb j₂).ofLp) a =
        if j₁ = j₂ then (lam j₁ : ℂ) else 0 := by
    intro j₁ j₂
    have heig : H *ᵥ (eb j₂).ofLp = (lam j₂ : ℂ) • (eb j₂).ofLp :=
      hH.mulVec_eigenvectorBasis j₂
    have hlhs : ∑ a : HA, star ((Φ *ᵥ (eb j₁).ofLp) a) * (Φ *ᵥ (eb j₂).ofLp) a =
        star (eb j₁).ofLp ⬝ᵥ (H *ᵥ (eb j₂).ofLp) := by
      have hL : ∑ a : HA, star ((Φ *ᵥ (eb j₁).ofLp) a) * (Φ *ᵥ (eb j₂).ofLp) a =
          ∑ a : HA, ∑ b₁ : HB, ∑ b₂ : HB,
            star ((eb j₁).ofLp b₁) * (star (Φ a b₁) * Φ a b₂) * (eb j₂).ofLp b₂ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.mulVec, dotProduct, star_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by rw [star_mul']; ring
      have hR : star (eb j₁).ofLp ⬝ᵥ (H *ᵥ (eb j₂).ofLp) =
          ∑ b₁ : HB, ∑ b₂ : HB, ∑ a : HA,
            star ((eb j₁).ofLp b₁) * (star (Φ a b₁) * Φ a b₂) * (eb j₂).ofLp b₂ := by
        simp only [H, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
    rw [hlhs, heig, dotProduct_smul, smul_eq_mul]
    have ho := orthonormal_iff_ite.mp eb.orthonormal j₁ j₂
    simp only [PiLp.inner_apply, RCLike.inner_apply] at ho
    have hdot : star (eb j₁).ofLp ⬝ᵥ (eb j₂).ofLp = if j₁ = j₂ then 1 else 0 := by
      simpa [dotProduct, Pi.star_apply, Complex.star_def, mul_comm] using ho
    rw [hdot]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h]
  have hu_orth : ∀ j₁ j₂ : HB,
      ∑ a : HA, star (u j₁ a) * u j₂ a = if j₁ = j₂ ∧ lam j₁ ≠ 0 then 1 else 0 := by
    intro j₁ j₂
    by_cases h1 : lam j₁ = 0
    · simp [u, h1]
    · by_cases h2 : lam j₂ = 0
      · simp only [u, h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        by_cases heq : j₁ = j₂
        · subst heq; exact absurd h2 h1
        · simp [heq]
      · simp only [u, h1, h2, ↓reduceIte]
        have hpull : ∑ a : HA, star (((Real.sqrt (lam j₁) : ℂ)⁻¹) * (Φ *ᵥ (eb j₁).ofLp) a) *
              (((Real.sqrt (lam j₂) : ℂ)⁻¹) * (Φ *ᵥ (eb j₂).ofLp) a) =
            star ((Real.sqrt (lam j₁) : ℂ)⁻¹) * ((Real.sqrt (lam j₂) : ℂ)⁻¹) *
              ∑ a : HA, star ((Φ *ᵥ (eb j₁).ofLp) a) * (Φ *ᵥ (eb j₂).ofLp) a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [star_mul']; ring
        rw [hpull, hPhi_inner]
        by_cases heq : j₁ = j₂
        · subst heq
          simp only [↓reduceIte, h1, ne_eq, not_false_eq_true, and_self]
          have hpos : 0 < lam j₁ := lt_of_le_of_ne (hlam_nn j₁) (Ne.symm h1)
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h1)]
        · simp [heq]
  have hdecomp : ∀ a b, φ.ofLp (a, b) = ∑ j : HB, (Real.sqrt (lam j) : ℂ) * u j a * v j b := by
    intro a b
    have hcoeff : ∀ j : HB, (Real.sqrt (lam j) : ℂ) * u j a = (Φ *ᵥ (eb j).ofLp) a := by
      intro j
      by_cases hj : lam j = 0
      · have h0 := hPhi_inner j j
        simp only [↓reduceIte, hj, Complex.ofReal_zero] at h0
        have hsum_norm : ∑ a' : HA, ‖(Φ *ᵥ (eb j).ofLp) a'‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re h0
          simp only [Complex.re_sum, Complex.zero_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        have ha0 : (Φ *ᵥ (eb j).ofLp) a = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => sq_nonneg _)).mp hsum_norm a
            (Finset.mem_univ a)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        simp [u, hj, ha0]
      · simp only [u, hj, ↓reduceIte]
        have hpos : 0 < Real.sqrt (lam j) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam_nn j) (Ne.symm hj))
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
    simp_rw [hcoeff]
    have hres : ∀ b' : HB, ∑ j : HB, (eb j).ofLp b' * v j b = if b' = b then 1 else 0 := by
      intro b'
      have hrepr := eb.sum_repr' (EuclideanSpace.single b (1 : ℂ))
      have hcoord := congrArg (fun x : EuclideanSpace ℂ HB => x.ofLp b') hrepr
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.single] at hcoord
      have hterm : ∀ j : HB, inner ℂ (eb j) (EuclideanSpace.single b (1 : ℂ)) * (eb j).ofLp b' =
          (eb j).ofLp b' * v j b := by
        intro j
        rw [EuclideanSpace.inner_single_right]
        simp [v, mul_comm]
      simp_rw [hterm] at hcoord
      rw [hcoord]
      by_cases h : b' = b <;> simp [h]
    calc φ.ofLp (a, b) = ∑ b' : HB, Φ a b' * (if b' = b then 1 else 0) := by simp [Φ]
      _ = ∑ b' : HB, Φ a b' * ∑ j : HB, (eb j).ofLp b' * v j b := by simp_rw [hres]
      _ = ∑ j : HB, (Φ *ᵥ (eb j).ofLp) a * v j b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
  exact ⟨lam, u, v, hlam_nn, hlam_sum, hdecomp, hu_orth, hv_orth⟩

/-- Frobenius trace bound for a family of matrices `M : K → Matrix α β ℂ` with
`∑ k, (M k)ᴴ * M k ⪯ C • 1` and a diagonal-like `PosSemidef` matrix `Λ` with `(Λ * Λ).trace = 1`:
`∑ k₁ k₂, ∑ j₁ j₂, √(lam j₁) √(lam j₂) ‖⟨M k₁ w j₁, M k₂ w j₂⟩‖² ≤ |K| * C²`. -/
private theorem frobenius_family_bound {K α β γ : Type*} [Fintype K] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (M : K → Matrix α β ℂ) (lam : γ → ℝ) (w : γ → β → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : γ, lam j = 1)
    (hw_orth : ∀ j₁ j₂, ∑ b : β, star (w j₁ b) * w j₂ b =
      if j₁ = j₂ ∧ lam j₁ ≠ 0 then 1 else 0)
    (hgram : ((C : ℂ) • (1 : Matrix β β ℂ) - ∑ k : K, (M k)ᴴ * M k).PosSemidef) :
    ∑ k₁ : K, ∑ k₂ : K, ∑ j₁ : γ, ∑ j₂ : γ,
      Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
        ‖∑ a : α, star ((M k₁ *ᵥ w j₁) a) * (M k₂ *ᵥ w j₂) a‖ ^ 2 ≤
      (Fintype.card K : ℝ) * C ^ 2 := by
  classical
  let Λ : Matrix β β ℂ := fun b₁ b₂ =>
    ∑ j : γ, (Real.sqrt (lam j) : ℂ) * w j b₁ * star (w j b₂)
  have hΛ_herm : Λ.IsHermitian := by
    ext b₁ b₂
    rw [Matrix.conjTranspose_apply]
    simp only [Λ, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
    ring
  have hΛ_psd : Λ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hΛ_herm, fun x => ?_⟩
    have heq : star x ⬝ᵥ (Λ *ᵥ x) =
        ∑ j : γ, ((Real.sqrt (lam j) : ℂ) *
          ((‖∑ b : β, star (w j b) * x b‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Λ, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      have hswap : ∑ b₁ : β, ∑ b₂ : β, ∑ j : γ,
            star (x b₁) * ((Real.sqrt (lam j) : ℂ) * w j b₁ * star (w j b₂) * x b₂) =
          ∑ j : γ, (Real.sqrt (lam j) : ℂ) *
            ((∑ b₁ : β, star (x b₁) * w j b₁) * (∑ b₂ : β, star (w j b₂) * x b₂)) := by
        have h1 : ∀ b₁, ∑ b₂ : β, ∑ j : γ,
              star (x b₁) * ((Real.sqrt (lam j) : ℂ) * w j b₁ * star (w j b₂) * x b₂) =
            ∑ j : γ, ∑ b₂ : β,
              star (x b₁) * ((Real.sqrt (lam j) : ℂ) * w j b₁ * star (w j b₂) * x b₂) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hconj : ∑ b₁ : β, star (x b₁) * w j b₁ = star (∑ b₂ : β, star (w j b₂) * x b₂) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun b _ => by rw [star_mul', star_star, mul_comm]
      rw [hconj, mul_comm]
      change (∑ b : β, star (w j b) * x b) * starRingEnd ℂ (∑ b : β, star (w j b) * x b) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq]
    refine Finset.sum_nonneg fun j _ => ?_
    have h1 : (0 : ℂ) ≤ (Real.sqrt (lam j) : ℂ) := by
      simp [Complex.nonneg_iff, Real.sqrt_nonneg]
    have h2 : (0 : ℂ) ≤ ((‖∑ b : β, star (w j b) * x b‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.nonneg_iff]
    simpa using mul_nonneg h1 h2
  have hΛsq_tr : (Λ * Λ).trace = 1 := by
    have hΛsq : Λ * Λ = fun b₁ b₂ => ∑ j : γ, (lam j : ℂ) * w j b₁ * star (w j b₂) := by
      ext b₁ b₂
      rw [Matrix.mul_apply]
      simp only [Λ, Finset.sum_mul, Finset.mul_sum]
      have h1 : ∀ j₁ : γ,
          ∑ b : β, ∑ j₂ : γ,
            ((Real.sqrt (lam j₁) : ℂ) * w j₁ b₁ * star (w j₁ b)) *
            ((Real.sqrt (lam j₂) : ℂ) * w j₂ b * star (w j₂ b₂)) =
          (lam j₁ : ℂ) * w j₁ b₁ * star (w j₁ b₂) := by
        intro j₁
        rw [Finset.sum_comm]
        have hinner : ∀ j₂ : γ,
            ∑ b : β, ((Real.sqrt (lam j₁) : ℂ) * w j₁ b₁ * star (w j₁ b)) *
              ((Real.sqrt (lam j₂) : ℂ) * w j₂ b * star (w j₂ b₂)) =
            (Real.sqrt (lam j₁) : ℂ) * (Real.sqrt (lam j₂) : ℂ) * w j₁ b₁ * star (w j₂ b₂) *
              ∑ b : β, star (w j₁ b) * w j₂ b := fun j₂ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hinner, hw_orth]
        rw [Finset.sum_eq_single j₁]
        · by_cases hj : lam j₁ = 0
          · simp [hj]
          · simp only [hj, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn j₁)]
        · intro j₂ _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hswap_inner : ∀ b : β,
          ∑ j₂ : γ, ∑ j₁ : γ,
            ((Real.sqrt (lam j₁) : ℂ) * w j₁ b₁ * star (w j₁ b)) *
            ((Real.sqrt (lam j₂) : ℂ) * w j₂ b * star (w j₂ b₂)) =
          ∑ j₁ : γ, ∑ j₂ : γ,
            ((Real.sqrt (lam j₁) : ℂ) * w j₁ b₁ * star (w j₁ b)) *
            ((Real.sqrt (lam j₂) : ℂ) * w j₂ b * star (w j₂ b₂)) := fun _ => Finset.sum_comm
      simp_rw [hswap_inner]
      rw [Finset.sum_comm]
      simp_rw [h1]
    rw [hΛsq]
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_comm]
    have htr_j : ∀ j : γ,
        ∑ b : β, (lam j : ℂ) * w j b * star (w j b) = (lam j : ℂ) := by
      intro j
      have hpull : ∑ b : β, (lam j : ℂ) * w j b * star (w j b) =
          (lam j : ℂ) * ∑ b : β, star (w j b) * w j b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hpull, hw_orth j j]
      by_cases hj : lam j = 0 <;> simp [hj]
    simp_rw [htr_j, ← Complex.ofReal_sum, hlam_sum, Complex.ofReal_one]
  let W (k : K) : Matrix α α ℂ := M k * Λ * (M k)ᴴ
  have hpair : ∀ k₁ k₂ : K,
      ((∑ j₁ : γ, ∑ j₂ : γ,
        Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
          ‖∑ a : α, star ((M k₁ *ᵥ w j₁) a) * (M k₂ *ᵥ w j₂) a‖ ^ 2 : ℝ) : ℂ) =
      (W k₁ * W k₂).trace := by
    intro k₁ k₂
    have hW_entry : ∀ k : K, ∀ a₁ a₂ : α,
        W k a₁ a₂ =
          ∑ j : γ, (Real.sqrt (lam j) : ℂ) * (M k *ᵥ w j) a₁ * star ((M k *ᵥ w j) a₂) := by
      intro k a₁ a₂
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [Λ, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      have h1 : ∀ b₂ : β,
          ∑ b₁ : β, ∑ j : γ,
            M k a₁ b₁ * ((Real.sqrt (lam j) : ℂ) * w j b₁ * star (w j b₂)) *
            star (M k a₂ b₂) =
          ∑ j : γ, ∑ b₁ : β,
            (Real.sqrt (lam j) : ℂ) * (M k a₁ b₁ * w j b₁) * star (M k a₂ b₂ * w j b₂) :=
        fun b₂ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b₁ _ => by
            rw [star_mul']; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => (Finset.mul_sum _ _ _).symm
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [hW_entry]
    push_cast
    have hrew : ∑ a₁ : α, ∑ a₂ : α,
          (∑ j₁ : γ, (Real.sqrt (lam j₁) : ℂ) * (M k₁ *ᵥ w j₁) a₁ * star ((M k₁ *ᵥ w j₁) a₂)) *
          (∑ j₂ : γ, (Real.sqrt (lam j₂) : ℂ) * (M k₂ *ᵥ w j₂) a₂ * star ((M k₂ *ᵥ w j₂) a₁)) =
        ∑ j₁ : γ, ∑ j₂ : γ, (Real.sqrt (lam j₁) : ℂ) * (Real.sqrt (lam j₂) : ℂ) *
          ((∑ a₁ : α, (M k₁ *ᵥ w j₁) a₁ * star ((M k₂ *ᵥ w j₂) a₁)) *
           (∑ a₂ : α, star ((M k₁ *ᵥ w j₁) a₂) * (M k₂ *ᵥ w j₂) a₂)) := by
      have h1 : ∀ a₁ a₂ : α,
          (∑ j₁ : γ, (Real.sqrt (lam j₁) : ℂ) * (M k₁ *ᵥ w j₁) a₁ * star ((M k₁ *ᵥ w j₁) a₂)) *
          (∑ j₂ : γ, (Real.sqrt (lam j₂) : ℂ) * (M k₂ *ᵥ w j₂) a₂ * star ((M k₂ *ᵥ w j₂) a₁)) =
          ∑ j₁ : γ, ∑ j₂ : γ,
            (Real.sqrt (lam j₁) : ℂ) * (Real.sqrt (lam j₂) : ℂ) *
            ((M k₁ *ᵥ w j₁) a₁ * star ((M k₂ *ᵥ w j₂) a₁)) *
            (star ((M k₁ *ᵥ w j₁) a₂) * (M k₂ *ᵥ w j₂) a₂) := fun a₁ a₂ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      simp_rw [h1]
      have hswap1 : ∀ a₁ : α,
          ∑ a₂ : α, ∑ j₁ : γ, ∑ j₂ : γ,
            (Real.sqrt (lam j₁) : ℂ) * (Real.sqrt (lam j₂) : ℂ) *
            ((M k₁ *ᵥ w j₁) a₁ * star ((M k₂ *ᵥ w j₂) a₁)) *
            (star ((M k₁ *ᵥ w j₁) a₂) * (M k₂ *ᵥ w j₂) a₂) =
          ∑ j₁ : γ, ∑ j₂ : γ, ∑ a₂ : α,
            (Real.sqrt (lam j₁) : ℂ) * (Real.sqrt (lam j₂) : ℂ) *
            ((M k₁ *ᵥ w j₁) a₁ * star ((M k₂ *ᵥ w j₂) a₁)) *
            (star ((M k₁ *ᵥ w j₁) a₂) * (M k₂ *ᵥ w j₂) a₂) := fun a₁ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hrew]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    congr 1
    have hconj : ∑ a₁ : α, (M k₁ *ᵥ w j₁) a₁ * star ((M k₂ *ᵥ w j₂) a₁) =
        star (∑ a₂ : α, star ((M k₁ *ᵥ w j₁) a₂) * (M k₂ *ᵥ w j₂) a₂) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [star_mul', star_star]
    rw [hconj, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hsum_tr : ((∑ k₁ : K, ∑ k₂ : K, ∑ j₁ : γ, ∑ j₂ : γ,
      Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
        ‖∑ a : α, star ((M k₁ *ᵥ w j₁) a) * (M k₂ *ᵥ w j₂) a‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k : K, W k) * (∑ k : K, W k)).trace := by
    have hcast : ((∑ k₁ : K, ∑ k₂ : K, ∑ j₁ : γ, ∑ j₂ : γ,
          Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
            ‖∑ a : α, star ((M k₁ *ᵥ w j₁) a) * (M k₂ *ᵥ w j₂) a‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ : K, ∑ k₂ : K, ((∑ j₁ : γ, ∑ j₂ : γ,
          Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
            ‖∑ a : α, star ((M k₁ *ᵥ w j₁) a) * (M k₂ *ᵥ w j₂) a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Complex.ofReal_sum _ _
    rw [hcast]
    simp_rw [hpair]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
  have hW_herm : ∀ k : K, (W k).IsHermitian := fun k => by
    simp only [W, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hΛ_herm.eq, Matrix.mul_assoc]
  have hcs_frob : ((∑ k : K, W k) * (∑ k : K, W k)).trace.re ≤
      (Fintype.card K : ℝ) * ∑ k : K, (W k * W k).trace.re := by
    have hfrob_eq : ∀ H₀ : Matrix α α ℂ, H₀.IsHermitian →
        (H₀ * H₀).trace.re = ∑ a₁ : α, ∑ a₂ : α, ‖H₀ a₁ a₂‖ ^ 2 := fun H₀ hH₀ => by
      have hc : (H₀ * H₀).trace = ∑ a₁ : α, ∑ a₂ : α, ((‖H₀ a₁ a₂‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        have hswap : H₀ a₂ a₁ = star (H₀ a₁ a₂) := by
          have := congrFun (congrFun hH₀.eq a₂) a₁
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hswap, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hc
      simpa only [Complex.re_sum, Complex.ofReal_re] using hre
    have hsum_herm : (∑ k : K, W k).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => (hW_herm k).eq
    rw [hfrob_eq _ hsum_herm]
    simp_rw [fun k => hfrob_eq (W k) (hW_herm k)]
    have hpre : (Fintype.card K : ℝ) * ∑ k : K, ∑ a₁ : α, ∑ a₂ : α, ‖W k a₁ a₂‖ ^ 2 =
        ∑ a₁ : α, ∑ a₂ : α, (Fintype.card K : ℝ) * ∑ k : K, ‖W k a₁ a₂‖ ^ 2 := by
      have hstep : ∑ k : K, ∑ a₁ : α, ∑ a₂ : α, ‖W k a₁ a₂‖ ^ 2 =
          ∑ a₁ : α, ∑ a₂ : α, ∑ k : K, ‖W k a₁ a₂‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      rw [hstep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.mul_sum _ _ _
    rw [hpre]
    refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
    simp only [Matrix.sum_apply]
    calc ‖∑ k : K, W k a₁ a₂‖ ^ 2
        ≤ (∑ k : K, ‖W k a₁ a₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ k : K, (1 : ℝ) * ‖W k a₁ a₂‖) ^ 2 := by simp
      _ ≤ (∑ _k : K, (1 : ℝ) ^ 2) * (∑ k : K, ‖W k a₁ a₂‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (Fintype.card K : ℝ) * ∑ k : K, ‖W k a₁ a₂‖ ^ 2 := by simp
  have hsingle : ∀ k : K, (W k * W k).trace.re ≤ C * ((M k)ᴴ * M k * (Λ * Λ)).trace.re := by
    intro k
    have hdiff_psd : ((C : ℂ) • (1 : Matrix β β ℂ) - (M k)ᴴ * M k).PosSemidef := by
      have hrest_psd : (∑ k' ∈ Finset.univ.erase k, (M k')ᴴ * M k').PosSemidef :=
        QuantumProtocol.posSemidef_sum fun k' _ => Matrix.posSemidef_conjTranspose_mul_self (M k')
      have heq : (C : ℂ) • (1 : Matrix β β ℂ) - (M k)ᴴ * M k =
          ((C : ℂ) • (1 : Matrix β β ℂ) - ∑ k' : K, (M k')ᴴ * M k') +
            ∑ k' ∈ Finset.univ.erase k, (M k')ᴴ * M k' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        abel
      rw [heq]
      exact hgram.add hrest_psd
    have hsand_psd : (Λ * ((M k)ᴴ * M k) * Λ).PosSemidef := by
      have heq : Λ * ((M k)ᴴ * M k) * Λ = (M k * Λ)ᴴ * (M k * Λ) := by
        simp [Matrix.conjTranspose_mul, hΛ_herm.eq, Matrix.mul_assoc]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self (M k * Λ)
    have hnonneg := (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hsand_psd)).1
    have htr1 : (((M k)ᴴ * M k) * (Λ * ((M k)ᴴ * M k) * Λ)).trace = (W k * W k).trace := by
      calc (((M k)ᴴ * M k) * (Λ * ((M k)ᴴ * M k) * Λ)).trace
          = ((M k)ᴴ * (M k * Λ * (M k)ᴴ * M k * Λ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((M k * Λ * (M k)ᴴ * M k * Λ) * (M k)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (W k * W k).trace := by simp only [W, Matrix.mul_assoc]
    have htr2 : (((C : ℂ) • (1 : Matrix β β ℂ)) * (Λ * ((M k)ᴴ * M k) * Λ)).trace =
        (C : ℂ) * ((M k)ᴴ * M k * (Λ * Λ)).trace := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_assoc Λ, Matrix.trace_mul_comm Λ]
      simp only [Matrix.mul_assoc]
    rw [sub_mul, Matrix.trace_sub, htr1, htr2, Complex.sub_re] at hnonneg
    have hreC : ((C : ℂ) * ((M k)ᴴ * M k * (Λ * Λ)).trace).re =
        C * ((M k)ᴴ * M k * (Λ * Λ)).trace.re := by simp
    rw [hreC] at hnonneg
    linarith
  have hsum_single : ∑ k : K, (W k * W k).trace.re ≤ C ^ 2 := by
    have hΛsq_psd : (Λ * Λ).PosSemidef := by
      have heq : Λ * Λ = Λᴴ * Λ := by rw [hΛ_herm.eq]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self Λ
    have htot := (Complex.nonneg_iff.mp (hgram.trace_mul_nonneg hΛsq_psd)).1
    rw [sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, hΛsq_tr, mul_one, Finset.sum_mul, Matrix.trace_sum, Complex.sub_re,
      Complex.ofReal_re, Complex.re_sum] at htot
    calc ∑ k : K, (W k * W k).trace.re
        ≤ ∑ k : K, C * ((M k)ᴴ * M k * (Λ * Λ)).trace.re :=
          Finset.sum_le_sum fun k _ => hsingle k
      _ = C * ∑ k : K, ((M k)ᴴ * M k * (Λ * Λ)).trace.re := by rw [← Finset.mul_sum]
      _ ≤ C * C := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = C ^ 2 := by ring
  have hre_main := congrArg Complex.re hsum_tr
  rw [Complex.ofReal_re] at hre_main
  rw [hre_main]
  exact hcs_frob.trans (mul_le_mul_of_nonneg_left hsum_single (Nat.cast_nonneg _))

/-- Correlation bound for a single outcome probability `P.outProb x y z₀` of a `q`-qubit
entanglement-assisted quantum protocol against any real matrix `Ψ`:
`|∑ x y, Ψ x y * P.outProb x y z₀| ≤ 2 ^ (2 * q + 1) * ‖Ψ‖ * √(|X| * |Y|)`. -/
private theorem abs_sum_quantum_outProb_le {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] (Ψ : Matrix X Y ℝ) (P : QuantumProtocol X Y Z) (z₀ : Z) :
    |∑ x : X, ∑ y : Y, Ψ x y * P.outProb x y z₀| ≤
      (2 : ℝ) ^ (2 * P.qubits + 1) *
        (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by
  classical
  let q := P.qubits
  obtain ⟨kA, kB, A, B, hsum_k, hstate, hgramA, hgramB⟩ := kremer_decomposition P q le_rfl
  obtain ⟨lam, u, v, hlam_nn, hlam_sum, hschmidt, hu_orth, hv_orth⟩ :=
    schmidt_decomposition P.init P.init_norm
  have hR_ex : ∀ y : Y, ∃ R : Matrix (P.HB × Bool) (P.HB × Bool) ℂ, P.meas y z₀ = Rᴴ * R :=
    fun y => by
      obtain ⟨R, hR⟩ :=
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.meas_posSemidef y z₀).nonneg
      exact ⟨R, by simpa [Matrix.star_eq_conjTranspose] using hR⟩
  obtain ⟨R, hR⟩ : ∃ R : Y → Matrix (P.HB × Bool) (P.HB × Bool) ℂ,
      ∀ y, P.meas y z₀ = (R y)ᴴ * R y :=
    ⟨fun y => Classical.choose (hR_ex y), fun y => Classical.choose_spec (hR_ex y)⟩
  let Rf (y : Y) (bc₁ bc₂ : P.HB × Bool) : ℂ := R y bc₁ bc₂
  let K := BitString q × Bool
  let AK (k : K) (x : X) : Matrix P.HA P.HA ℂ := A k.1 k.2 x
  let BK (k : K) (y : Y) : Matrix (P.HB × Bool) P.HB ℂ :=
    fun bc b₀ => ∑ b' : P.HB, Rf y bc (b', k.2) * B k.1 k.2 y b' b₀
  let Idx := (K × P.HB) × (K × P.HB)
  let α (x : X) (p : Idx) : ℂ :=
    ((Real.sqrt (Real.sqrt (lam p.1.2) * Real.sqrt (lam p.2.2))) : ℂ) *
      ∑ a : P.HA, star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a
  let β (y : Y) (p : Idx) : ℂ :=
    ((Real.sqrt (Real.sqrt (lam p.1.2) * Real.sqrt (lam p.2.2))) : ℂ) *
      ∑ bc : P.HB × Bool, star ((BK p.1.1 y *ᵥ v p.1.2) bc) * (BK p.2.1 y *ᵥ v p.2.2) bc
  have hfac : ∀ x y, P.outProb x y z₀ = (∑ p : Idx, α x p * β y p).re := by
    intro x y
    have hψR : ∀ a : P.HA, ∀ bc : P.HB × Bool,
        ∑ bc' : P.HB × Bool, Rf y bc bc' * (P.finalState x y).ofLp (a, bc'.1, bc'.2) =
          ∑ k : K, ∑ j : P.HB, (Real.sqrt (lam j) : ℂ) *
            (AK k x *ᵥ u j) a * (BK k y *ᵥ v j) bc := by
      intro a bc
      rw [Fintype.sum_prod_type]
      simp only [QuantumProtocol.finalState_eq_stateAt]
      change ∑ b' : P.HB, ∑ c' : Bool,
          Rf y bc (b', c') * (P.stateAt x y q le_rfl).ofLp (a, b', c') = _
      simp_rw [hstate x y]
      have hsch : ∀ m c' a' b',
          ∑ a₀ : P.HA, ∑ b₀ : P.HB, A m c' x a' a₀ * B m c' y b' b₀ * P.init.ofLp (a₀, b₀) =
          ∑ j : P.HB,
            (Real.sqrt (lam j) : ℂ) * (A m c' x *ᵥ u j) a' * (B m c' y *ᵥ v j) b' := by
        intro m c' a' b'
        simp_rw [hschmidt, Finset.mul_sum]
        have h1 : ∀ a₀, ∑ b₀ : P.HB, ∑ j : P.HB,
              A m c' x a' a₀ * B m c' y b' b₀ * ((Real.sqrt (lam j) : ℂ) * u j a₀ * v j b₀) =
            ∑ j : P.HB, ∑ b₀ : P.HB,
              A m c' x a' a₀ * B m c' y b' b₀ * ((Real.sqrt (lam j) : ℂ) * u j a₀ * v j b₀) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₀ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₀ _ => by ring
      have hsub : ∀ b' c',
          ∑ m : BitString q, ∑ a₀ : P.HA, ∑ b₀ : P.HB,
            A m c' x a a₀ * B m c' y b' b₀ * P.init.ofLp (a₀, b₀) =
          ∑ m : BitString q, ∑ j : P.HB,
            (Real.sqrt (lam j) : ℂ) * (A m c' x *ᵥ u j) a * (B m c' y *ᵥ v j) b' :=
        fun b' c' => Finset.sum_congr rfl fun m _ => hsch m c' a b'
      simp_rw [hsub, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ c' : Bool,
          ∑ b' : P.HB, ∑ m : BitString q, ∑ j : P.HB,
            Rf y bc (b', c') *
              ((Real.sqrt (lam j) : ℂ) * (A m c' x *ᵥ u j) a * (B m c' y *ᵥ v j) b') =
          ∑ m : BitString q, ∑ j : P.HB,
            (Real.sqrt (lam j) : ℂ) * (AK (m, c') x *ᵥ u j) a * (BK (m, c') y *ᵥ v j) bc := by
        intro c'
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [AK, BK, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun a₀ _ => by ring
      simp_rw [h2]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [QuantumProtocol.outProb_eq_re_sum]
    congr 1
    have hmeas : ∑ a : P.HA, ∑ bc₁ : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
          star ((P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) * P.meas y z₀ bc₁ bc₂ *
            (P.finalState x y).ofLp (a, bc₂.1, bc₂.2) =
        ∑ a : P.HA, ∑ bc : P.HB × Bool,
          star (∑ bc₁ : P.HB × Bool, Rf y bc bc₁ * (P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
            (∑ bc₂ : P.HB × Bool, Rf y bc bc₂ * (P.finalState x y).ofLp (a, bc₂.1, bc₂.2)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ bc₁ bc₂ : P.HB × Bool,
          star ((P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) * P.meas y z₀ bc₁ bc₂ *
              (P.finalState x y).ofLp (a, bc₂.1, bc₂.2) =
          ∑ bc : P.HB × Bool,
            star (Rf y bc bc₁ * (P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
              (Rf y bc bc₂ * (P.finalState x y).ofLp (a, bc₂.1, bc₂.2)) := by
        intro bc₁ bc₂
        rw [hR y, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [Matrix.conjTranspose_apply, star_mul']
        change star ((P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) * (star (Rf y bc bc₁) *
          Rf y bc bc₂) * (P.finalState x y).ofLp (a, bc₂.1, bc₂.2) = _
        ring
      simp_rw [hterm]
      have h1 : ∀ bc₁ : P.HB × Bool,
          ∑ bc₂ : P.HB × Bool, ∑ bc : P.HB × Bool,
            star (Rf y bc bc₁ * (P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
              (Rf y bc bc₂ * (P.finalState x y).ofLp (a, bc₂.1, bc₂.2)) =
          ∑ bc : P.HB × Bool, ∑ bc₂ : P.HB × Bool,
            star (Rf y bc bc₁ * (P.finalState x y).ofLp (a, bc₁.1, bc₁.2)) *
              (Rf y bc bc₂ * (P.finalState x y).ofLp (a, bc₂.1, bc₂.2)) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun bc₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmeas]
    simp_rw [hψR]
    have hstep : ∀ a : P.HA, ∀ bc : P.HB × Bool,
        star (∑ k₁ : K, ∑ j₁ : P.HB, (Real.sqrt (lam j₁) : ℂ) * (AK k₁ x *ᵥ u j₁) a *
            (BK k₁ y *ᵥ v j₁) bc) *
          (∑ k₂ : K, ∑ j₂ : P.HB, (Real.sqrt (lam j₂) : ℂ) * (AK k₂ x *ᵥ u j₂) a *
            (BK k₂ y *ᵥ v j₂) bc) =
        ∑ p : Idx, (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) *
          (star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a) *
          (star ((BK p.1.1 y *ᵥ v p.1.2) bc) * (BK p.2.1 y *ᵥ v p.2.2) bc) := by
      intro a bc
      simp only [Idx, Fintype.sum_prod_type, star_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hstep]
    have hswap_bc : ∀ a : P.HA,
        ∑ bc : P.HB × Bool, ∑ p : Idx,
          (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) *
            (star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a) *
            (star ((BK p.1.1 y *ᵥ v p.1.2) bc) * (BK p.2.1 y *ᵥ v p.2.2) bc) =
        ∑ p : Idx, ∑ bc : P.HB × Bool,
          (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) *
            (star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a) *
            (star ((BK p.1.1 y *ᵥ v p.1.2) bc) * (BK p.2.1 y *ᵥ v p.2.2) bc) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap_bc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [α, β]
    have hsq : ((Real.sqrt (Real.sqrt (lam p.1.2) * Real.sqrt (lam p.2.2))) : ℂ) *
        ((Real.sqrt (Real.sqrt (lam p.1.2) * Real.sqrt (lam p.2.2))) : ℂ) =
        (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)), Complex.ofReal_mul]
    calc ∑ a : P.HA, ∑ bc : P.HB × Bool,
            (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) *
              (star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a) *
              (star ((BK p.1.1 y *ᵥ v p.1.2) bc) * (BK p.2.1 y *ᵥ v p.2.2) bc)
        = (Real.sqrt (lam p.1.2) : ℂ) * (Real.sqrt (lam p.2.2) : ℂ) *
            ((∑ a : P.HA, star ((AK p.1.1 x *ᵥ u p.1.2) a) * (AK p.2.1 x *ᵥ u p.2.2) a) *
             (∑ bc : P.HB × Bool, star ((BK p.1.1 y *ᵥ v p.1.2) bc) *
               (BK p.2.1 y *ᵥ v p.2.2) bc)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bc _ => by ring
      _ = _ := by rw [← hsq]; ring
  have hKcard : (Fintype.card K : ℝ) = (2 : ℝ) ^ (q + 1) := by
    rw [Fintype.card_prod, BitString.card, Fintype.card_bool]
    push_cast
    rw [pow_succ]
  have hα_norm : ∀ x : X, ∑ p : Idx, ‖α x p‖ ^ 2 ≤ (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kB) ^ 2 := by
    intro x
    have heq : ∑ p : Idx, ‖α x p‖ ^ 2 =
        ∑ k₁ : K, ∑ k₂ : K, ∑ j₁ : P.HB, ∑ j₂ : P.HB,
          Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
            ‖∑ a : P.HA, star ((AK k₁ x *ᵥ u j₁) a) * (AK k₂ x *ᵥ u j₂) a‖ ^ 2 := by
      simp only [Idx, Fintype.sum_prod_type, α, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
    rw [heq, ← hKcard]
    have hgramA' : ((((2 : ℝ) ^ kB : ℝ) : ℂ) • (1 : Matrix P.HA P.HA ℂ) -
        ∑ k : K, (AK k x)ᴴ * AK k x).PosSemidef := by
      have hsum : ∑ k : K, (AK k x)ᴴ * AK k x = ((2 ^ kB : ℕ) : ℂ) • 1 := by
        simpa only [K, Fintype.sum_prod_type] using hgramA x
      rw [hsum]
      have hcast : ((((2 : ℝ) ^ kB : ℝ) : ℂ)) = ((2 ^ kB : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, sub_self]
      exact Matrix.PosSemidef.zero
    exact frobenius_family_bound (fun k => AK k x) lam u ((2 : ℝ) ^ kB) (by positivity)
      hlam_nn hlam_sum hu_orth hgramA'
  have hβ_norm : ∀ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2 ≤ (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kA) ^ 2 := by
    intro y
    let v' : P.HB → P.HB → ℂ := fun j b => if lam j = 0 then 0 else v j b
    have heq : ∑ p : Idx, ‖β y p‖ ^ 2 =
        ∑ k₁ : K, ∑ k₂ : K, ∑ j₁ : P.HB, ∑ j₂ : P.HB,
          Real.sqrt (lam j₁) * Real.sqrt (lam j₂) *
            ‖∑ bc : P.HB × Bool, star ((BK k₁ y *ᵥ v' j₁) bc) * (BK k₂ y *ᵥ v' j₂) bc‖ ^ 2 := by
      simp only [Idx, Fintype.sum_prod_type, β, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases hj1 : lam j₁ = 0
      · simp [hj1]
      · by_cases hj2 : lam j₂ = 0
        · simp [hj2]
        · simp [v', hj1, hj2]
    rw [heq, ← hKcard]
    have hv'_orth : ∀ j₁ j₂ : P.HB,
        ∑ b : P.HB, star (v' j₁ b) * v' j₂ b = if j₁ = j₂ ∧ lam j₁ ≠ 0 then 1 else 0 := by
      intro j₁ j₂
      by_cases h1 : lam j₁ = 0
      · simp [v', h1]
      · by_cases h2 : lam j₂ = 0
        · simp only [v', h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          by_cases heq' : j₁ = j₂
          · subst heq'; exact absurd h2 h1
          · simp [heq']
        · simp only [v', h1, h2, ↓reduceIte]
          rw [hv_orth j₁ j₂]
          by_cases heq' : j₁ = j₂
          · subst heq'; simp [h1]
          · simp [heq']
    have hgramB' : ((((2 : ℝ) ^ kA : ℝ) : ℂ) • (1 : Matrix P.HB P.HB ℂ) -
        ∑ k : K, (BK k y)ᴴ * BK k y).PosSemidef := by
      have hdiff_k : ∀ k : K,
          ((B k.1 k.2 y)ᴴ * B k.1 k.2 y - (BK k y)ᴴ * BK k y).PosSemidef := by
        intro k
        have hcomp_psd : (1 - P.meas y z₀).PosSemidef := by
          have heq1 : (1 : Matrix (P.HB × Bool) (P.HB × Bool) ℂ) - P.meas y z₀ =
              ∑ z ∈ Finset.univ.erase z₀, P.meas y z := by
            rw [← P.meas_sum_eq_one y, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
            abel
          rw [heq1]
          exact QuantumProtocol.posSemidef_sum fun z _ => P.meas_posSemidef y z
        let Lift : Matrix (P.HB × Bool) P.HB ℂ := fun bc b₀ =>
          if bc.2 = k.2 then B k.1 k.2 y bc.1 b₀ else 0
        have hBK_eq : BK k y = R y * Lift := by
          ext bc b₀
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [BK, Lift, Rf, Fintype.sum_bool]
          cases hk2 : k.2 <;> simp
        have hL_gram : Liftᴴ * Lift = (B k.1 k.2 y)ᴴ * B k.1 k.2 y := by
          ext b₁ b₂
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
          dsimp only [Lift]
          cases hk2 : k.2 <;> simp
        have hBK_gram : (BK k y)ᴴ * BK k y = Liftᴴ * P.meas y z₀ * Lift := by
          rw [hBK_eq, Matrix.conjTranspose_mul, hR y, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc (R y)ᴴ]
        have hsand : (B k.1 k.2 y)ᴴ * B k.1 k.2 y - (BK k y)ᴴ * BK k y =
            Liftᴴ * (1 - P.meas y z₀) * Lift := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL_gram, hBK_gram]
        rw [hsand]
        exact hcomp_psd.conjTranspose_mul_mul_same Lift
      have hsum_eq : ((((2 : ℝ) ^ kA : ℝ) : ℂ) • (1 : Matrix P.HB P.HB ℂ) -
          ∑ k : K, (BK k y)ᴴ * BK k y) =
          ∑ k : K, ((B k.1 k.2 y)ᴴ * B k.1 k.2 y - (BK k y)ᴴ * BK k y) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        have hcast : ((((2 : ℝ) ^ kA : ℝ) : ℂ)) = ((2 ^ kA : ℕ) : ℂ) := by push_cast; rfl
        rw [hcast, ← hgramB y]
        simp only [K, Fintype.sum_prod_type]
      rw [hsum_eq]
      exact QuantumProtocol.posSemidef_sum fun k _ => hdiff_k k
    exact frobenius_family_bound (fun k => BK k y) lam v' ((2 : ℝ) ^ kA) (by positivity)
      hlam_nn hlam_sum hv'_orth hgramB'
  have hbound : |∑ x : X, ∑ y : Y, Ψ x y * P.outProb x y z₀| ≤
      ‖Ψ‖ * Real.sqrt (∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2) *
        Real.sqrt (∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2) := by
    simp_rw [hfac]
    have hsplit : ∑ x : X, ∑ y : Y, Ψ x y * (∑ p : Idx, α x p * β y p).re =
        ∑ p : Idx, ((∑ x : X, ∑ y : Y, (α x p).re * Ψ x y * (β y p).re) +
          (∑ x : X, ∑ y : Y, (-(α x p).im) * Ψ x y * (β y p).im)) := by
      have hterm : ∀ x y, Ψ x y * (∑ p : Idx, α x p * β y p).re =
          ∑ p : Idx, ((α x p).re * Ψ x y * (β y p).re + (-(α x p).im) * Ψ x y * (β y p).im) :=
        fun x y => by
          rw [Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by simp [Complex.mul_re]; ring
      simp_rw [hterm]
      have h1 : ∀ x : X, ∑ y : Y, ∑ p : Idx,
            ((α x p).re * Ψ x y * (β y p).re + (-(α x p).im) * Ψ x y * (β y p).im) =
          ∑ p : Idx, ∑ y : Y,
            ((α x p).re * Ψ x y * (β y p).re + (-(α x p).im) * Ψ x y * (β y p).im) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by
        simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    let fA : Idx × Bool → ℝ := fun q =>
      if q.2 = false then Real.sqrt (∑ x : X, (α x q.1).re ^ 2)
      else Real.sqrt (∑ x : X, (-(α x q.1).im) ^ 2)
    let fB : Idx × Bool → ℝ := fun q =>
      if q.2 = false then Real.sqrt (∑ y : Y, (β y q.1).re ^ 2)
      else Real.sqrt (∑ y : Y, (β y q.1).im ^ 2)
    have hstep1 : |∑ p : Idx, ((∑ x : X, ∑ y : Y, (α x p).re * Ψ x y * (β y p).re) +
          (∑ x : X, ∑ y : Y, (-(α x p).im) * Ψ x y * (β y p).im))| ≤
        ‖Ψ‖ * ∑ q : Idx × Bool, fA q * fB q := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fintype.sum_prod_type (f := fun q : Idx × Bool => fA q * fB q), Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Fintype.sum_bool]
      simp only [fA, fB, ↓reduceIte, Bool.true_eq_false]
      have hre := Matrix.abs_sum_mul_le_l2_opNorm Ψ (fun x => (α x p).re) (fun y => (β y p).re)
      have him := Matrix.abs_sum_mul_le_l2_opNorm Ψ (fun x => -(α x p).im) (fun y => (β y p).im)
      refine (abs_add_le _ _).trans ?_
      linarith
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Idx × Bool)) fA fB
    have hsqA : ∑ q : Idx × Bool, fA q ^ 2 = ∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fA, ↓reduceIte, Bool.true_eq_false,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have : ∑ p : Idx, ((∑ x : X, (-(α x p).im) ^ 2) + ∑ x : X, (α x p).re ^ 2) =
          ∑ x : X, ∑ p : Idx, ((α x p).re ^ 2 + (α x p).im ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by ring
      rw [this]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsqB : ∑ q : Idx × Bool, fB q ^ 2 = ∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fB, ↓reduceIte, Bool.true_eq_false,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have : ∑ p : Idx, ((∑ y : Y, (β y p).im ^ 2) + ∑ y : Y, (β y p).re ^ 2) =
          ∑ y : Y, ∑ p : Idx, ((β y p).re ^ 2 + (β y p).im ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => by ring
      rw [this]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc |∑ p : Idx, ((∑ x : X, ∑ y : Y, (α x p).re * Ψ x y * (β y p).re) +
            (∑ x : X, ∑ y : Y, (-(α x p).im) * Ψ x y * (β y p).im))|
        ≤ ‖Ψ‖ * ∑ q : Idx × Bool, fA q * fB q := hstep1
      _ ≤ ‖Ψ‖ * (Real.sqrt (∑ q : Idx × Bool, fA q ^ 2) *
            Real.sqrt (∑ q : Idx × Bool, fB q ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ = ‖Ψ‖ * Real.sqrt (∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2) *
            Real.sqrt (∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2) := by
          rw [hsqA, hsqB, mul_assoc]
  have hsumA : ∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2 ≤
      (Fintype.card X : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kB) ^ 2) := by
    calc ∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2
        ≤ ∑ _x : X, ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kB) ^ 2) :=
          Finset.sum_le_sum fun x _ => hα_norm x
      _ = (Fintype.card X : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kB) ^ 2) := by simp
  have hsumB : ∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2 ≤
      (Fintype.card Y : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kA) ^ 2) := by
    calc ∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2
        ≤ ∑ _y : Y, ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kA) ^ 2) :=
          Finset.sum_le_sum fun y _ => hβ_norm y
      _ = (Fintype.card Y : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kA) ^ 2) := by simp
  refine hbound.trans ?_
  have hsqrtA : Real.sqrt (∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2) ≤
      Real.sqrt (Fintype.card X) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kB) := by
    calc Real.sqrt (∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card X : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kB) ^ 2)) :=
          Real.sqrt_le_sqrt hsumA
      _ = Real.sqrt (Fintype.card X) *
            (Real.sqrt ((2 : ℝ) ^ (q + 1)) * Real.sqrt (((2 : ℝ) ^ kB) ^ 2)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (Fintype.card X) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kB) := by
          rw [Real.sqrt_sq (by positivity)]
  have hsqrtB : Real.sqrt (∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2) ≤
      Real.sqrt (Fintype.card Y) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kA) := by
    calc Real.sqrt (∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ kA) ^ 2)) :=
          Real.sqrt_le_sqrt hsumB
      _ = Real.sqrt (Fintype.card Y) *
            (Real.sqrt ((2 : ℝ) ^ (q + 1)) * Real.sqrt (((2 : ℝ) ^ kA) ^ 2)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (Fintype.card Y) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kA) := by
          rw [Real.sqrt_sq (by positivity)]
  calc ‖Ψ‖ * Real.sqrt (∑ x : X, ∑ p : Idx, ‖α x p‖ ^ 2) *
          Real.sqrt (∑ y : Y, ∑ p : Idx, ‖β y p‖ ^ 2)
      ≤ ‖Ψ‖ * (Real.sqrt (Fintype.card X) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kB)) *
          (Real.sqrt (Fintype.card Y) * (Real.sqrt ((2 : ℝ) ^ (q + 1)) * (2 : ℝ) ^ kA)) := by
        gcongr
    _ = (Real.sqrt ((2 : ℝ) ^ (q + 1)) * Real.sqrt ((2 : ℝ) ^ (q + 1)) *
          ((2 : ℝ) ^ kA * (2 : ℝ) ^ kB)) *
          (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by ring
    _ = (2 : ℝ) ^ (2 * q + 1) *
          (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by
        rw [Real.mul_self_sqrt (by positivity), ← pow_add, hsum_k, ← pow_add]
        congr 2
        omega

/-- Quantum lower bound at error `1 / 6`: any `q`-qubit entanglement-assisted quantum protocol
solving `f ∘ Ver` with error at most `1 / 6` satisfies
`partialApproxDegree (1 / 3) f ≤ 4 * q + 7`. -/
private theorem partialApproxDegree_le_of_quantum_one_sixth {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Option Bool} {P : QuantumProtocol (ι → ZMod 4) (ι → ZMod 4) Bool}
    (hP : P.Solves (1 / 6) (partialRel (partialCompose f ver))) :
    partialApproxDegree (1 / 3) f ≤ 4 * P.qubits + 7 := by
  classical
  have := Fintype.ofFinite ι
  let d := partialApproxDegree (1 / 3) f
  by_cases hd0 : d = 0
  · omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  obtain ⟨ψ, hnorm, horth, hcorr⟩ := exists_dual_poly_of_le_partialApproxDegree hd1 le_rfl
  let M := Fintype.card ι
  let Ψ := verDualMatrix ψ
  let B : (ι → ZMod 4) → (ι → ZMod 4) → ℝ := fun x y => P.outProb x y false - P.outProb x y true
  have hB1 : ∀ x y, |B x y| ≤ 1 := fun x y => P.abs_bias_le_one x y
  have hBprom : ∀ x y b, f (verVec x y) = some b → (2 : ℝ) / 3 ≤ BitString.signVal b * B x y := by
    intro x y b hfz
    have h := P.signVal_mul_bias_ge hP (x := x) (y := y) (b := b) hfz
    linarith
  let g : (ι → Bool) → ℝ := fun z =>
    ((8 : ℝ) ^ M)⁻¹ * ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, if verVec x y = z then B x y else 0
  have hfib_size : ∀ z : ι → Bool,
      ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, (if verVec x y = z then (1 : ℝ) else 0) =
        (8 : ℝ) ^ M := by
    intro z
    have h := sum_verVec_eq (fun w : ι → Bool => if w = z then (1 : ℝ) else 0)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h
    exact h
  have hg1 : ∀ z, |g z| ≤ 1 := by
    intro z
    simp only [g, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((8 : ℝ) ^ M)⁻¹)]
    calc ((8 : ℝ) ^ M)⁻¹ * |∑ x, ∑ y, if verVec x y = z then B x y else 0|
        ≤ ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, |if verVec x y = z then B x y else 0| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then (1 : ℝ) else 0 := by
          gcongr with x _ y _
          split_ifs
          · exact hB1 x y
          · simp
      _ = 1 := by rw [hfib_size z, inv_mul_cancel₀ (by positivity)]
  have hgprom : ∀ z b, f z = some b → (2 : ℝ) / 3 ≤ BitString.signVal b * g z := by
    intro z b hfz
    simp only [g]
    have hpull : BitString.signVal b * (((8 : ℝ) ^ M)⁻¹ *
          ∑ x, ∑ y, if verVec x y = z then B x y else 0) =
        ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then BitString.signVal b * B x y else 0 := by
      rw [← mul_assoc, mul_comm (BitString.signVal b), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hpull]
    have hle : ∑ x, ∑ y, (if verVec x y = z then (2 : ℝ) / 3 else 0) ≤
        ∑ x, ∑ y, (if verVec x y = z then BitString.signVal b * B x y else 0) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with hv
      · exact hBprom x y b (hv.symm ▸ hfz)
      · exact le_rfl
    have hconst : ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4,
        (if verVec x y = z then (2 : ℝ) / 3 else 0) = ((2 : ℝ) / 3) * (8 : ℝ) ^ M := by
      have : ∀ x y, (if verVec x y = z then (2 : ℝ) / 3 else 0) =
          ((2 : ℝ) / 3) * (if verVec x y = z then (1 : ℝ) else 0) := fun x y => by
        split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum, hfib_size z]
    calc (2 : ℝ) / 3 = ((8 : ℝ) ^ M)⁻¹ * (((2 : ℝ) / 3) * (8 : ℝ) ^ M) := by field_simp
      _ = ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, (if verVec x y = z then (2 : ℝ) / 3 else 0) := by rw [hconst]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hlb : (1 : ℝ) / 3 < ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y := by
    have heq : ∑ z : ι → Bool, ψ z * g z =
        ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y := by
      simp only [g, Ψ, verDualMatrix_apply]
      have h1 : ∀ z, ψ z * (((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then B x y else 0) =
          ∑ x, ∑ y, if verVec x y = z then ((8 : ℝ) ^ M)⁻¹ * ψ z * B x y else 0 := by
        intro z
        rw [← mul_assoc, mul_comm (ψ z), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by simp [M]
    rw [← heq]
    exact hcorr g hg1 hgprom
  have hcard4 : Real.sqrt (Fintype.card (ι → ZMod 4)) * Real.sqrt (Fintype.card (ι → ZMod 4)) =
      (4 : ℝ) ^ M := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Fintype.card_fun, ZMod.card]
    push_cast
    rfl
  have hub : |∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y| ≤
      (2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M) := by
    have hsplit : ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y =
        (∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * P.outProb x y false) -
        (∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * P.outProb x y true) := by
      simp only [B, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have h0 := abs_sum_quantum_outProb_le Ψ P false
    have h1 := abs_sum_quantum_outProb_le Ψ P true
    have hmul : ‖Ψ‖ * Real.sqrt (Fintype.card (ι → ZMod 4)) *
        Real.sqrt (Fintype.card (ι → ZMod 4)) = ‖Ψ‖ * (4 : ℝ) ^ M := by
      rw [mul_assoc, hcard4]
    rw [hmul] at h0 h1
    calc |(∑ x, ∑ y, Ψ x y * P.outProb x y false) - (∑ x, ∑ y, Ψ x y * P.outProb x y true)|
        ≤ |∑ x, ∑ y, Ψ x y * P.outProb x y false| + |∑ x, ∑ y, Ψ x y * P.outProb x y true| :=
          abs_sub _ _
      _ ≤ (2 : ℝ) ^ (2 * P.qubits + 1) * (‖Ψ‖ * (4 : ℝ) ^ M) +
          (2 : ℝ) ^ (2 * P.qubits + 1) * (‖Ψ‖ * (4 : ℝ) ^ M) := add_le_add h0 h1
      _ = (2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M) := by
          rw [show 2 * P.qubits + 2 = (2 * P.qubits + 1) + 1 by omega, pow_succ]; ring
  have hsq : ((1 : ℝ) / 3) ^ 2 * (2 : ℝ) ^ d <
      ((2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 * (2 : ℝ) ^ d := by
    have hlt : (1 : ℝ) / 3 < (2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M) :=
      lt_of_lt_of_le hlb ((le_abs_self _).trans hub)
    have hsq1 : ((1 : ℝ) / 3) ^ 2 <
        ((2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    exact mul_lt_mul_of_pos_right hsq1 (by positivity)
  have hspec := verDualMatrix_l2_opNorm_sq_le hnorm horth
  have h2d_lt : (2 : ℝ) ^ d < 9 * (2 : ℝ) ^ (4 * P.qubits + 4) := by
    have hrhs : ((2 : ℝ) ^ (2 * P.qubits + 2) * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 * (2 : ℝ) ^ d ≤
        (2 : ℝ) ^ (4 * P.qubits + 4) := by
      have hpow : ((2 : ℝ) ^ (2 * P.qubits + 2)) ^ 2 = (2 : ℝ) ^ (4 * P.qubits + 4) := by
        rw [← pow_mul]; congr 1; omega
      rw [mul_pow, hpow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hspec (by positivity)).trans_eq (mul_one _)
    linarith
  have h2d_nat : 2 ^ d < 2 ^ (4 * P.qubits + 8) := by
    have hreal : ((2 ^ d : ℕ) : ℝ) < ((2 ^ (4 * P.qubits + 8) : ℕ) : ℝ) := by
      push_cast
      rw [show 4 * P.qubits + 8 = (4 * P.qubits + 4) + 4 by omega, pow_add]
      have : (9 : ℝ) < 2 ^ 4 := by norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (4 * P.qubits + 4)]
    exact_mod_cast hreal
  have hlt_exp : d < 4 * P.qubits + 8 := (Nat.pow_lt_pow_iff_right one_lt_two).mp h2d_nat
  omega

/-- **Sherstov's entanglement-assisted quantum `Ver`-lifting theorem** (`collision.tex:265-270`,
Sherstov 2011 §12): for any partial Boolean function `f : (ι → Bool) → Option Bool`,
`partialApproxDegree (1 / 3) f ≤ 128 * (Q*_{1/3}(f ∘ Ver) + 1) + 7`. -/
theorem sherstov_ver_quantum_lifting {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Option Bool) :
    (partialApproxDegree (1 / 3) f : ℕ∞) ≤
      128 * (QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose f ver)) + 1) + 7 := by
  classical
  have h16 : (partialApproxDegree (1 / 3) f : ℕ∞) ≤
      4 * QuantumProtocol.ecomplexity (1 / 6) (partialRel (partialCompose f ver)) + 7 := by
    by_cases htop : QuantumProtocol.ecomplexity (1 / 6) (partialRel (partialCompose f ver)) = ⊤
    · rw [htop]
      have hmul : (4 : ℕ∞) * ⊤ + 7 = ⊤ := by simp
      rw [hmul]
      exact le_top
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨P, hP, hPq⟩ := QuantumProtocol.ecomplexity_le_iff.mp hq.ge
    have hbd := partialApproxDegree_le_of_quantum_one_sixth hP
    rw [← hq]
    have hle : partialApproxDegree (1 / 3) f ≤ 4 * q + 7 := by omega
    calc (partialApproxDegree (1 / 3) f : ℕ∞) ≤ ((4 * q + 7 : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
      _ = 4 * (q : ℕ∞) + 7 := by push_cast; rfl
  refine h16.trans ?_
  calc 4 * QuantumProtocol.ecomplexity (1 / 6) (partialRel (partialCompose f ver)) + 7
      ≤ 4 * (32 * (QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose f ver)) + 1)) +
          7 := by
        gcongr
        exact QuantumProtocol.ecomplexity_one_sixth_le_one_third
    _ = 128 * (QuantumProtocol.ecomplexity (1 / 3) (partialRel (partialCompose f ver)) + 1) +
        7 := by
        rw [← mul_assoc]; norm_num

end Papers.arxiv_2208_00029
