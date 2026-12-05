module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Callison, Dan E. Browne, "Improved
   maximum-likelihood quantum amplitude estimation", arXiv:2209.03321,
   https://arxiv.org/abs/2209.03321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Estimation Setup and Grover Iteration

Formalizes Sections 2.1, 2.2, and 2.5 (`main.tex:92-180, 261-294`) of Callison and Browne,
*Improved maximum-likelihood quantum amplitude estimation* (`arXiv:2209.03321`).

## Main definitions

* `Papers.arxiv_2209_03321.zeroState`: the `n`-qubit all-zero reference state `|0⟩^{⊗ n}` in
  `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2209_03321.goodOracle`: the phase oracle `Ô` acting as `+1` on good basis states
  `G` and `-1` on bad basis states `Gᶜ` (`main.tex:97-102`).
* `Papers.arxiv_2209_03321.preparedState`, `targetAmplitude`, `amplitudeAngle`: the prepared
  state `|A⟩ = Â |0⟩^{⊗ n}`, good-state probability `a = sin² θ_a`, and angle
  `θ_a = arcsin √a ∈ [0, π/2]` (`main.tex:106-109, 136-137`).
* `Papers.arxiv_2209_03321.groverIterator`: the Grover-like iterator
  `Q̂ = Â (I - 2 |0⟩⟨0|) Â† Ô` (`main.tex:131`, `eq:groverQ`).
* `Papers.arxiv_2209_03321.goodProb` and `goodProbAmp`: the depth-`d` good-state probability
  `p_d(θ) = sin²((2d + 1) θ)` (`main.tex:291`, `eq:goodstateprob`, `main.tex:812`).
* `Papers.arxiv_2209_03321.RelativePrecision`, `AdditivePrecision`, `conventionalQAECalls`:
  precision criteria (`main.tex:114, 120`) and conventional QAE call count (`main.tex:175-176`).

## Main results

* `Papers.arxiv_2209_03321.groverIterator_eigenvectorPlus` and
  `groverIterator_eigenvectorMinus`: `Q̂` has eigenvalues `e^{± 2 i θ_a}` on orthonormal
  eigenvectors spanning `span {|A_G⟩, |A_B⟩}` (`main.tex:134-139`).
* `Papers.arxiv_2209_03321.groverIterator_pow_apply`: exact action
  `Q̂^d |A⟩ = sin((2d + 1) θ_a) |A_G⟩ + cos((2d + 1) θ_a) |A_B⟩` (repairing the typographical
  second `sin` in `main.tex:284`, `eq:Qdj_action`; see `grover_action_literal_sin_sin_false`).
* `Papers.arxiv_2209_03321.measureProb_groverIterator_pow`: measuring `Q̂^d |A⟩` yields a good
  state with probability `sin²((2d + 1) θ_a)` for every `a ∈ [0, 1]` (`eq:goodstateprob`).
* `Papers.arxiv_2209_03321.conventionalQAECalls_eq`: `1 + 2 ∑_{j < q} 2^j = 2 · 2^q - 1`
  (`main.tex:175-176`).
-/

public section

namespace Papers.arxiv_2209_03321

open Cslib.Quantum Finset Real

/-! ### Precision notions and conventional QAE call count -/

/-- Relative precision requirement `a (1 - ε) ≤ ã ≤ a (1 + ε)` (`main.tex:114`). -/
def RelativePrecision (a aHat ε : ℝ) : Prop :=
  a * (1 - ε) ≤ aHat ∧ aHat ≤ a * (1 + ε)

/-- Additive precision requirement `a - ε ≤ ã ≤ a + ε` (`main.tex:120`). -/
def AdditivePrecision (a aHat ε : ℝ) : Prop :=
  a - ε ≤ aHat ∧ aHat ≤ a + ε

/-- Characterization of relative precision in terms of `|ã - a|`. -/
theorem relativePrecision_iff_abs {a aHat ε : ℝ} :
    RelativePrecision a aHat ε ↔ |aHat - a| ≤ a * ε := by
  rw [RelativePrecision, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Characterization of additive precision in terms of `|ã - a|`. -/
theorem additivePrecision_iff_abs {a aHat ε : ℝ} :
    AdditivePrecision a aHat ε ↔ |aHat - a| ≤ ε := by
  rw [AdditivePrecision, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Number of calls to `Â` in conventional QAE with `q` control qubits (`main.tex:175`). -/
def conventionalQAECalls (q : ℕ) : ℕ :=
  1 + 2 * ∑ j ∈ Finset.range q, 2 ^ j

/-- Closed form `1 + 2 ∑_{j=0}^{q-1} 2^j = 2 · 2^q - 1` (`main.tex:176`). -/
theorem conventionalQAECalls_eq (q : ℕ) :
    conventionalQAECalls q = 2 * 2 ^ q - 1 := by
  unfold conventionalQAECalls
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    have hpos : 1 ≤ 2 * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
      omega
    omega

/-- Angle folding `sin²(min(θ, π - θ)) = sin²(θ)` used in conventional QAE (`main.tex:165`). -/
theorem sin_sq_min_pi_sub (θ : ℝ) :
    Real.sin (min θ (π - θ)) ^ 2 = Real.sin θ ^ 2 := by
  rcases le_total θ (π - θ) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Real.sin_pi_sub]

/-- `θ ↦ sin² θ` is `1`-Lipschitz, translating an angle error `|θ_ã - θ_a| ≤ Δ` into an amplitude
error `|ã - a| ≤ Δ` (`main.tex:161-168`). -/
theorem abs_sin_sq_sub_sin_sq_le (θ₁ θ₂ : ℝ) :
    |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| ≤ |θ₁ - θ₂| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (Real.sin (2 * x)) x := by
    intro x
    have h : HasDerivAt (fun t : ℝ => Real.sin t * Real.sin t)
        (Real.cos x * Real.sin x + Real.sin x * Real.cos x) x :=
      (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
    have hsq : (fun t : ℝ => Real.sin t ^ 2) = fun t : ℝ => Real.sin t * Real.sin t := by
      funext t; ring
    rw [hsq]
    convert h using 1
    rw [Real.sin_two_mul]
    ring
  have hbound : ∀ x : ℝ, ‖Real.sin (2 * x)‖ ≤ (1 : ℝ) := fun x => by
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one (2 * x)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => Real.sin t ^ 2) (f' := fun t : ℝ => Real.sin (2 * t))
    (s := Set.univ) (C := 1)
    (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [Real.norm_eq_abs] using hlip

/-! ### Quantum state space, oracle, and Grover iteration -/

/-- The all-zero `n`-qubit basis state `|0⟩^{⊗ n}` (`main.tex:104`). -/
noncomputable def zeroState (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n => false)

/-- The all-zero state has unit norm. -/
@[simp]
theorem norm_zeroState (n : ℕ) : ‖zeroState n‖ = 1 :=
  norm_ket _

/-- The reflection `I - 2 |0⟩⟨0|` on `n` qubits, flipping the phase of `|0⟩^{⊗ n}` (`main.tex:131`).
-/
noncomputable def zeroReflection (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun j => if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j
  invFun ψ := WithLp.toLp 2 fun j => if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j
  map_add' ψ φ := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv ψ := by
    ext j
    change (if j = (fun _ => false) then
      -(if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)
      else (if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)) = ψ.ofLp j
    split_ifs <;> simp
  right_inv ψ := by
    ext j
    change (if j = (fun _ => false) then
      -(if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)
      else (if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)) = ψ.ofLp j
    split_ifs <;> simp
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (fun j : Fin n → Bool =>
        if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun j : Fin n → Bool =>
        if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j‖ ^ 2 = ‖ψ.ofLp j‖ ^ 2
      split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun j : Fin n → Bool =>
      if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j))]

/-- Coordinate action of `zeroReflection`. -/
@[simp]
theorem zeroReflection_apply (n : ℕ) (ψ : Qubits n) (j : Fin n → Bool) :
    (zeroReflection n ψ).ofLp j = if j = (fun _ => false) then -ψ.ofLp j else ψ.ofLp j := by
  rfl

/-- Operator form `(I - 2 |0⟩⟨0|) ψ = ψ - 2 ⟨0|ψ⟩ |0⟩` (`main.tex:131`). -/
theorem zeroReflection_eq_sub_two_inner (n : ℕ) (ψ : Qubits n) :
    zeroReflection n ψ = ψ - (2 * inner ℂ (zeroState n) ψ) • zeroState n := by
  have hinner : inner ℂ (zeroState n) ψ = ψ.ofLp (fun _ => false) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [zeroState, Pi.star_apply, ket_apply, RCLike.star_def]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hinner]
  ext j
  simp only [zeroReflection_apply, zeroState, PiLp.sub_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  split_ifs with hj
  · subst hj; ring
  · ring

/-- The QAE phase oracle `Ô` acting as `+1` on `G` and `-1` on `Gᶜ` (`main.tex:97-102`). -/
noncomputable def goodOracle {n : ℕ} (G : Finset (Fin n → Bool)) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun j => if j ∈ G then ψ.ofLp j else -ψ.ofLp j
  invFun ψ := WithLp.toLp 2 fun j => if j ∈ G then ψ.ofLp j else -ψ.ofLp j
  map_add' ψ φ := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv ψ := by
    ext j
    change (if j ∈ G then (if j ∈ G then ψ.ofLp j else -ψ.ofLp j)
      else -(if j ∈ G then ψ.ofLp j else -ψ.ofLp j)) = ψ.ofLp j
    split_ifs <;> simp
  right_inv ψ := by
    ext j
    change (if j ∈ G then (if j ∈ G then ψ.ofLp j else -ψ.ofLp j)
      else -(if j ∈ G then ψ.ofLp j else -ψ.ofLp j)) = ψ.ofLp j
    split_ifs <;> simp
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (fun j : Fin n → Bool =>
        if j ∈ G then ψ.ofLp j else -ψ.ofLp j)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun j : Fin n → Bool =>
        if j ∈ G then ψ.ofLp j else -ψ.ofLp j)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖if j ∈ G then ψ.ofLp j else -ψ.ofLp j‖ ^ 2 = ‖ψ.ofLp j‖ ^ 2
      split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun j : Fin n → Bool =>
      if j ∈ G then ψ.ofLp j else -ψ.ofLp j))]

/-- Coordinate action of `goodOracle`. -/
@[simp]
theorem goodOracle_apply {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) (j : Fin n → Bool) :
    (goodOracle G ψ).ofLp j = if j ∈ G then ψ.ofLp j else -ψ.ofLp j := by
  rfl

/-- Action of `Ô` on a computational basis state `|j⟩` (`main.tex:97-102`). -/
theorem goodOracle_ket {n : ℕ} (G : Finset (Fin n → Bool)) (j : Fin n → Bool) :
    goodOracle G (ket j) = if j ∈ G then ket j else -ket j := by
  ext k
  by_cases hj : j ∈ G
  · simp only [hj, ↓reduceIte, goodOracle_apply, ket_apply]
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [hkj]
  · simp only [hj, ↓reduceIte, goodOracle_apply, PiLp.neg_apply, ket_apply]
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [hkj]

/-- The state `|A⟩ = Â |0⟩^{⊗ n}` prepared by unitary algorithm `Â` (`main.tex:106`). -/
noncomputable def preparedState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n) : Qubits n :=
  A (zeroState n)

/-- The prepared state `|A⟩` has unit norm. -/
@[simp]
theorem norm_preparedState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n) :
    ‖preparedState A‖ = 1 := by
  rw [preparedState, A.norm_map, norm_zeroState]

/-- The target amplitude (good-state probability) `a = ∑_{j ∈ G} |⟨j|A⟩|²` (`main.tex:107-109`). -/
noncomputable def targetAmplitude {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : ℝ :=
  measureProb (preparedState A) G

/-- The target amplitude is nonnegative. -/
theorem targetAmplitude_nonneg {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : 0 ≤ targetAmplitude A G :=
  measureProb_nonneg _ _

/-- The target amplitude is at most `1`. -/
theorem targetAmplitude_le_one {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : targetAmplitude A G ≤ 1 := by
  calc targetAmplitude A G
      ≤ measureProb (preparedState A) Finset.univ := measureProb_le_measureProb_univ _ _
    _ = ‖preparedState A‖ ^ 2 := measureProb_univ _
    _ = 1 := by rw [norm_preparedState, one_pow]

/-- The angle `θ_a = arcsin √a ∈ [0, π/2]` satisfying `sin² θ_a = a` (`main.tex:136-137`). -/
noncomputable def amplitudeAngle (a : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt a)

/-- Formula for `amplitudeAngle`. -/
theorem amplitudeAngle_eq (a : ℝ) : amplitudeAngle a = Real.arcsin (Real.sqrt a) := by
  rfl

/-- The amplitude angle is nonnegative. -/
theorem amplitudeAngle_nonneg (a : ℝ) : 0 ≤ amplitudeAngle a :=
  Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a)

/-- The amplitude angle is at most `π / 2`. -/
theorem amplitudeAngle_le_pi_div_two (a : ℝ) : amplitudeAngle a ≤ π / 2 :=
  Real.arcsin_le_pi_div_two _

/-- Sine of the amplitude angle: `sin θ_a = √a` for `a ≤ 1`. -/
theorem sin_amplitudeAngle {a : ℝ} (ha1 : a ≤ 1) :
    Real.sin (amplitudeAngle a) = Real.sqrt a :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha1)

/-- Cosine of the amplitude angle: `cos θ_a = √(1 - a)` for `0 ≤ a`. -/
theorem cos_amplitudeAngle {a : ℝ} (ha0 : 0 ≤ a) :
    Real.cos (amplitudeAngle a) = Real.sqrt (1 - a) := by
  rw [amplitudeAngle, Real.cos_arcsin, Real.sq_sqrt ha0]

/-- Defining relation `sin² θ_a = a` for `a ∈ [0, 1]` (`main.tex:136`). -/
theorem sin_sq_amplitudeAngle {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.sin (amplitudeAngle a) ^ 2 = a := by
  rw [sin_amplitudeAngle ha1, Real.sq_sqrt ha0]

/-- Complementary identity `cos² θ_a = 1 - a` for `a ∈ [0, 1]`. -/
theorem cos_sq_amplitudeAngle {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.cos (amplitudeAngle a) ^ 2 = 1 - a := by
  rw [cos_amplitudeAngle ha0, Real.sq_sqrt (by linarith)]

/-- Inversion `θ_{sin² θ} = θ` on `[0, π/2]`. -/
theorem amplitudeAngle_sin_sq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π / 2) :
    amplitudeAngle (Real.sin θ ^ 2) = θ := by
  rw [amplitudeAngle, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)),
    Real.arcsin_sin (by linarith) hpi]

/-- Orthogonal projection of a state onto the subspace spanned by `G`. -/
noncomputable def goodProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 fun j => if j ∈ G then ψ.ofLp j else 0

/-- Orthogonal projection of a state onto the subspace spanned by `Gᶜ`. -/
noncomputable def badProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 fun j => if j ∈ G then 0 else ψ.ofLp j

/-- Coordinate evaluation of `goodProjection`. -/
@[simp]
theorem goodProjection_apply {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n)
    (j : Fin n → Bool) :
    (goodProjection G ψ).ofLp j = if j ∈ G then ψ.ofLp j else 0 := by
  rfl

/-- Coordinate evaluation of `badProjection`. -/
@[simp]
theorem badProjection_apply {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n)
    (j : Fin n → Bool) :
    (badProjection G ψ).ofLp j = if j ∈ G then 0 else ψ.ofLp j := by
  rfl

/-- Good and bad projections sum to the original state. -/
theorem goodProjection_add_badProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    goodProjection G ψ + badProjection G ψ = ψ := by
  ext j
  simp only [PiLp.add_apply, goodProjection_apply, badProjection_apply]
  split_ifs <;> simp

/-- Squared norm of the good projection equals `measureProb ψ G`. -/
theorem norm_sq_goodProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    ‖goodProjection G ψ‖ ^ 2 = measureProb ψ G := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ G), ‖(goodProjection G ψ).ofLp x‖ ^ 2 =
      ∑ x ∈ G, ‖ψ.ofLp x‖ ^ 2 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
  have h2 : ∑ x ∈ Finset.univ.filter (· ∉ G), ‖(goodProjection G ψ).ofLp x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  rw [h1, h2, add_zero]

/-- Squared norm of the bad projection equals `‖ψ‖² - measureProb ψ G`. -/
theorem norm_sq_badProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    ‖badProjection G ψ‖ ^ 2 = ‖ψ‖ ^ 2 - measureProb ψ G := by
  rw [← measureProb_compl, EuclideanSpace.norm_sq_eq, measureProb]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ G), ‖(badProjection G ψ).ofLp x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  have h2 : ∑ x ∈ Finset.univ.filter (· ∉ G), ‖(badProjection G ψ).ofLp x‖ ^ 2 =
      ∑ x ∈ Gᶜ, ‖ψ.ofLp x‖ ^ 2 := by
    have hfilt : Finset.univ.filter (· ∉ G) = Gᶜ := by ext x; simp
    rw [hfilt]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]
  rw [h1, h2, zero_add]

/-- Good and bad projections are orthogonal. -/
theorem inner_goodProjection_badProjection {n : ℕ} (G : Finset (Fin n → Bool)) (ψ φ : Qubits n) :
    inner ℂ (goodProjection G ψ) (badProjection G φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Pi.star_apply, goodProjection_apply, badProjection_apply]
  split_ifs <;> simp

/-- Normalized good component `|A_G⟩ = (1/√a) P_G |A⟩` (`main.tex:107-109`). -/
noncomputable def goodState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : Qubits n :=
  (((Real.sqrt (targetAmplitude A G))⁻¹ : ℝ) : ℂ) • goodProjection G (preparedState A)

/-- Normalized bad component `|A_B⟩ = (1/√(1 - a)) P_B |A⟩` (`main.tex:107-109`). -/
noncomputable def badState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : Qubits n :=
  (((Real.sqrt (1 - targetAmplitude A G))⁻¹ : ℝ) : ℂ) • badProjection G (preparedState A)

/-- The good state `|A_G⟩` has unit norm when `a > 0`. -/
theorem norm_goodState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n) (G : Finset (Fin n → Bool))
    (ha : 0 < targetAmplitude A G) : ‖goodState A G‖ = 1 := by
  have hsq : ‖goodState A G‖ ^ 2 = 1 := by
    rw [goodState, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt ha.le, norm_sq_goodProjection, ← targetAmplitude]
    field_simp
  nlinarith [norm_nonneg (goodState A G)]

/-- The bad state `|A_B⟩` has unit norm when `a < 1`. -/
theorem norm_badState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n) (G : Finset (Fin n → Bool))
    (ha : targetAmplitude A G < 1) : ‖badState A G‖ = 1 := by
  have h1a : 0 < 1 - targetAmplitude A G := sub_pos.mpr ha
  have hsq : ‖badState A G‖ ^ 2 = 1 := by
    rw [badState, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt h1a.le, norm_sq_badProjection, norm_preparedState, one_pow, ← targetAmplitude]
    field_simp
  nlinarith [norm_nonneg (badState A G)]

/-- `|A_G⟩` and `|A_B⟩` are orthogonal. -/
theorem inner_goodState_badState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : inner ℂ (goodState A G) (badState A G) = 0 := by
  rw [goodState, badState, inner_smul_left, inner_smul_right, inner_goodProjection_badProjection,
    mul_zero, mul_zero]

/-- `|A_B⟩` and `|A_G⟩` are orthogonal. -/
theorem inner_badState_goodState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : inner ℂ (badState A G) (goodState A G) = 0 := by
  rw [← inner_conj_symm, inner_goodState_badState, map_zero]

/-- The oracle fixes `|A_G⟩`. -/
theorem goodOracle_goodState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : goodOracle G (goodState A G) = goodState A G := by
  ext j
  simp only [goodOracle_apply, goodState, PiLp.smul_apply, goodProjection_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The oracle negates `|A_B⟩`. -/
theorem goodOracle_badState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : goodOracle G (badState A G) = -badState A G := by
  ext j
  simp only [goodOracle_apply, badState, PiLp.neg_apply, PiLp.smul_apply, badProjection_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Decomposition `|A⟩ = √a |A_G⟩ + √(1 - a) |A_B⟩` (`main.tex:107`). -/
theorem preparedState_eq_sqrt_add {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    preparedState A =
      ((Real.sqrt (targetAmplitude A G) : ℝ) : ℂ) • goodState A G +
      ((Real.sqrt (1 - targetAmplitude A G) : ℝ) : ℂ) • badState A G := by
  have hs0 : Real.sqrt (targetAmplitude A G) ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hs1 : Real.sqrt (1 - targetAmplitude A G) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ha1)).ne'
  rw [goodState, badState, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hs0, mul_inv_cancel₀ hs1, Complex.ofReal_one, one_smul, one_smul,
    goodProjection_add_badProjection]

/-- Trigonometric decomposition `|A⟩ = sin(θ_a) |A_G⟩ + cos(θ_a) |A_B⟩` (`main.tex:280`,
correcting the second ket label from `|A_G⟩` to `|A_B⟩`). -/
theorem preparedState_eq_sin_add_cos {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    preparedState A =
      ((Real.sin (amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • goodState A G +
      ((Real.cos (amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • badState A G := by
  rw [sin_amplitudeAngle ha1.le, cos_amplitudeAngle ha0.le]
  exact preparedState_eq_sqrt_add A G ha0 ha1

/-- The Grover-like iteration operator `Q̂ = Â (I - 2 |0⟩⟨0|) Â† Ô` (`main.tex:131`,
`eq:groverQ`). -/
noncomputable def groverIterator {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  (goodOracle G).trans (A.symm.trans ((zeroReflection n).trans A))

/-- Explicit composition formula for `groverIterator`. -/
theorem groverIterator_apply {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    groverIterator A G ψ = A (zeroReflection n (A.symm (goodOracle G ψ))) := by
  rfl

/-- Operator form `Q̂ ψ = Ô ψ - 2 ⟨A | Ô ψ⟩ |A⟩` (`main.tex:131`). -/
theorem groverIterator_eq_sub_two_inner {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    groverIterator A G ψ =
      goodOracle G ψ - (2 * inner ℂ (preparedState A) (goodOracle G ψ)) • preparedState A := by
  rw [groverIterator_apply, zeroReflection_eq_sub_two_inner, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  have hinner : inner ℂ (zeroState n) (A.symm (goodOracle G ψ)) =
      inner ℂ (preparedState A) (goodOracle G ψ) := by
    rw [preparedState, ← A.inner_map_map (zeroState n) (A.symm (goodOracle G ψ)),
      LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, preparedState]

/-- Action of `Q̂` on `|A_G⟩`: `Q̂ |A_G⟩ = cos(2θ_a) |A_G⟩ - sin(2θ_a) |A_B⟩`. -/
theorem groverIterator_goodState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    groverIterator A G (goodState A G) =
      ((Real.cos (2 * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • goodState A G -
      ((Real.sin (2 * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • badState A G := by
  set θ := amplitudeAngle (targetAmplitude A G)
  have hinner : inner ℂ (preparedState A) (goodState A G) = (Real.sin θ : ℂ) := by
    rw [preparedState_eq_sin_add_cos A G ha0 ha1, inner_add_left, inner_smul_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, norm_goodState A G ha0, inner_badState_goodState, mul_zero,
      add_zero, Complex.conj_ofReal]
    norm_num
    rfl
  rw [groverIterator_eq_sub_two_inner, goodOracle_goodState, hinner]
  conv_lhs => rw [preparedState_eq_sin_add_cos A G ha0 ha1]
  have hcos : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    rw [Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq θ
    exact_mod_cast (show Real.cos θ ^ 2 - Real.sin θ ^ 2 = 1 - 2 * Real.sin θ ^ 2 by linarith)
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    rw [Real.sin_two_mul]
    exact_mod_cast (rfl : 2 * Real.sin θ * Real.cos θ = 2 * Real.sin θ * Real.cos θ)
  rw [hcos, hsin]
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Action of `Q̂` on `|A_B⟩`: `Q̂ |A_B⟩ = sin(2θ_a) |A_G⟩ + cos(2θ_a) |A_B⟩`. -/
theorem groverIterator_badState {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    groverIterator A G (badState A G) =
      ((Real.sin (2 * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • goodState A G +
      ((Real.cos (2 * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • badState A G := by
  set θ := amplitudeAngle (targetAmplitude A G)
  have hinner : inner ℂ (preparedState A) (badState A G) = (Real.cos θ : ℂ) := by
    rw [preparedState_eq_sin_add_cos A G ha0 ha1, inner_add_left, inner_smul_left, inner_smul_left,
      inner_goodState_badState, mul_zero, zero_add, inner_self_eq_norm_sq_to_K,
      norm_badState A G ha1, Complex.conj_ofReal]
    norm_num
    rfl
  rw [groverIterator_eq_sub_two_inner, goodOracle_badState, inner_neg_right, hinner]
  conv_lhs => rw [preparedState_eq_sin_add_cos A G ha0 ha1]
  have hcos : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
    rw [Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq θ
    exact_mod_cast (show Real.cos θ ^ 2 - Real.sin θ ^ 2 = 2 * Real.cos θ ^ 2 - 1 by linarith)
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    rw [Real.sin_two_mul]
    exact_mod_cast (rfl : 2 * Real.sin θ * Real.cos θ = 2 * Real.sin θ * Real.cos θ)
  rw [hcos, hsin]
  ext j
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Normalized eigenvector `|λ_+⟩ = (1/√2)(|A_G⟩ + i |A_B⟩)` of `Q̂` (`main.tex:134-139`). -/
noncomputable def groverEigenvectorPlus {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (goodState A G + Complex.I • badState A G)

/-- Normalized eigenvector `|λ_-⟩ = (1/√2)(|A_G⟩ - i |A_B⟩)` of `Q̂` (`main.tex:134-139`). -/
noncomputable def groverEigenvectorMinus {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (goodState A G - Complex.I • badState A G)

/-- Eigenvalue equation `Q̂ |λ_+⟩ = e^{2 i θ_a} |λ_+⟩` (`main.tex:134`). -/
theorem groverIterator_eigenvectorPlus {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    groverIterator A G (groverEigenvectorPlus A G) =
      Complex.exp (2 * Complex.I * (amplitudeAngle (targetAmplitude A G) : ℂ)) •
        groverEigenvectorPlus A G := by
  set θ := amplitudeAngle (targetAmplitude A G)
  have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [show (2 * Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [groverEigenvectorPlus, map_smul, map_add, map_smul, groverIterator_goodState A G ha0 ha1,
    groverIterator_badState A G ha0 ha1, hexp]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination
    -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sin (2 * θ) : ℂ) * (badState A G).ofLp j) *
      Complex.I_sq

/-- Eigenvalue equation `Q̂ |λ_-⟩ = e^{-2 i θ_a} |λ_-⟩` (`main.tex:134`). -/
theorem groverIterator_eigenvectorMinus {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    groverIterator A G (groverEigenvectorMinus A G) =
      Complex.exp (-(2 * Complex.I * (amplitudeAngle (targetAmplitude A G) : ℂ))) •
        groverEigenvectorMinus A G := by
  set θ := amplitudeAngle (targetAmplitude A G)
  have hexp : Complex.exp (-(2 * Complex.I * (θ : ℂ))) =
      (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [show -(2 * Complex.I * (θ : ℂ)) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [groverEigenvectorMinus, map_smul, map_sub, map_smul, groverIterator_goodState A G ha0 ha1,
    groverIterator_badState A G ha0 ha1, hexp]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination
    -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sin (2 * θ) : ℂ) * (badState A G).ofLp j) *
      Complex.I_sq

/-- The eigenvectors `|λ_+⟩` and `|λ_-⟩` are orthonormal (`main.tex:139`). -/
theorem groverEigenvectors_orthonormal {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1) :
    ‖groverEigenvectorPlus A G‖ = 1 ∧ ‖groverEigenvectorMinus A G‖ = 1 ∧
      inner ℂ (groverEigenvectorPlus A G) (groverEigenvectorMinus A G) = 0 := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc_sq : c * c = 1 / 2 := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hgn : inner ℂ (goodState A G) (goodState A G) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_goodState A G ha0]; simp
  have hbn : inner ℂ (badState A G) (badState A G) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_badState A G ha1]; simp
  have hgp : inner ℂ (groverEigenvectorPlus A G) (groverEigenvectorPlus A G) = 1 := by
    simp only [groverEigenvectorPlus, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, hgn, hbn, inner_goodState_badState, inner_badState_goodState,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination 2 * hc_sq - c * c * Complex.I_sq
  have hgm : inner ℂ (groverEigenvectorMinus A G) (groverEigenvectorMinus A G) = 1 := by
    simp only [groverEigenvectorMinus, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, hgn, hbn, inner_goodState_badState, inner_badState_goodState,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination 2 * hc_sq - c * c * Complex.I_sq
  have hpm : inner ℂ (groverEigenvectorPlus A G) (groverEigenvectorMinus A G) = 0 := by
    simp only [groverEigenvectorPlus, groverEigenvectorMinus, inner_smul_left, inner_smul_right,
      inner_add_left, inner_sub_right, hgn, hbn, inner_goodState_badState, inner_badState_goodState,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination c * c * Complex.I_sq
  refine ⟨?_, ?_, hpm⟩
  · have h : (‖groverEigenvectorPlus A G‖ ^ 2 : ℂ) = 1 := by
      have h1 := @inner_self_eq_norm_sq_to_K ℂ (Qubits n) _ _ _ (groverEigenvectorPlus A G)
      rw [hgp] at h1
      simpa using h1.symm
    have h' : ‖groverEigenvectorPlus A G‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (groverEigenvectorPlus A G)]
  · have h : (‖groverEigenvectorMinus A G‖ ^ 2 : ℂ) = 1 := by
      have h1 := @inner_self_eq_norm_sq_to_K ℂ (Qubits n) _ _ _ (groverEigenvectorMinus A G)
      rw [hgm] at h1
      simpa using h1.symm
    have h' : ‖groverEigenvectorMinus A G‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (groverEigenvectorMinus A G)]

/-- The eigenvectors `|λ_±⟩` span the same subspace as `{|A_G⟩, |A_B⟩}` (`main.tex:139`). -/
theorem span_groverEigenvectors_eq {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) :
    Submodule.span ℂ ({groverEigenvectorPlus A G, groverEigenvectorMinus A G} : Set (Qubits n)) =
      Submodule.span ℂ ({goodState A G, badState A G} : Set (Qubits n)) := by
  have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have hr : Real.sqrt 2 / 2 * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
    rw [hr]
    push_cast; ring
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · have hG : goodState A G =
          (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • groverEigenvectorPlus A G +
          (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • groverEigenvectorMinus A G := by
        simp only [groverEigenvectorPlus, groverEigenvectorMinus]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -2 * (goodState A G).ofLp j * hs2
      rw [hG]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have hB : badState A G =
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • groverEigenvectorPlus A G +
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • groverEigenvectorMinus A G := by
        simp only [groverEigenvectorPlus, groverEigenvectorMinus]
        ext j
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination
          2 * Complex.I ^ 2 * (badState A G).ofLp j * hs2 + (badState A G).ofLp j * Complex.I_sq
      rw [hB]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Action of `d` Grover iterations on `|A⟩`:
`Q̂^d |A⟩ = sin((2d + 1) θ_a) |A_G⟩ + cos((2d + 1) θ_a) |A_B⟩` (`main.tex:283-284`,
repairing the second `sin` to `cos`). -/
theorem groverIterator_pow_apply {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (ha0 : 0 < targetAmplitude A G) (ha1 : targetAmplitude A G < 1)
    (d : ℕ) :
    (groverIterator A G)^[d] (preparedState A) =
      ((Real.sin ((2 * d + 1) * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • goodState A G +
      ((Real.cos ((2 * d + 1) * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) • badState A G := by
  set θ := amplitudeAngle (targetAmplitude A G)
  induction d with
  | zero =>
    simpa [θ] using preparedState_eq_sin_add_cos A G ha0 ha1
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, map_smul,
      groverIterator_goodState A G ha0 ha1, groverIterator_badState A G ha0 ha1]
    have harg : (2 * ((d + 1 : ℕ) : ℝ) + 1) * θ = (2 * d + 1) * θ + 2 * θ := by
      push_cast; ring
    rw [harg, Real.sin_add, Real.cos_add]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- The depth-`d` good-state probability `p_d(θ) = sin²((2d + 1) θ)` (`main.tex:291`,
`eq:goodstateprob`). -/
noncomputable def goodProb (d : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((2 * d + 1) * θ) ^ 2

/-- Formula for `goodProb`. -/
theorem goodProb_eq (d : ℕ) (θ : ℝ) : goodProb d θ = Real.sin ((2 * (d : ℝ) + 1) * θ) ^ 2 := by
  rfl

/-- The depth-`d` good-state probability as a function of amplitude `a`:
`p_d(a) = sin²((2d + 1) arcsin √a)` (`main.tex:812`). -/
noncomputable def goodProbAmp (d : ℕ) (a : ℝ) : ℝ :=
  goodProb d (amplitudeAngle a)

/-- Formula expressing `goodProbAmp` in terms of `goodProb` and `amplitudeAngle`. -/
theorem goodProbAmp_eq (d : ℕ) (a : ℝ) : goodProbAmp d a = goodProb d (amplitudeAngle a) := by
  rfl

/-- The good-state probability is nonnegative. -/
theorem goodProb_nonneg (d : ℕ) (θ : ℝ) : 0 ≤ goodProb d θ :=
  sq_nonneg _

/-- The good-state probability is at most `1`. -/
theorem goodProb_le_one (d : ℕ) (θ : ℝ) : goodProb d θ ≤ 1 := by
  rw [goodProb]
  exact Real.sin_sq_le_one _

/-- Complementary bad-state probability `1 - p_d(θ) = cos²((2d + 1) θ)`. -/
theorem one_sub_goodProb (d : ℕ) (θ : ℝ) :
    1 - goodProb d θ = Real.cos ((2 * d + 1) * θ) ^ 2 := by
  rw [goodProb, Real.cos_sq']

/-- Amplitude-parameterized good-state probability is nonnegative. -/
theorem goodProbAmp_nonneg (d : ℕ) (a : ℝ) : 0 ≤ goodProbAmp d a :=
  goodProb_nonneg _ _

/-- Amplitude-parameterized good-state probability is at most `1`. -/
theorem goodProbAmp_le_one (d : ℕ) (a : ℝ) : goodProbAmp d a ≤ 1 :=
  goodProb_le_one _ _

/-- Amplitude-parameterized bad-state probability `1 - p_d(a) = cos²((2d + 1) arcsin √a)`. -/
theorem one_sub_goodProbAmp (d : ℕ) (a : ℝ) :
    1 - goodProbAmp d a = Real.cos ((2 * d + 1) * amplitudeAngle a) ^ 2 :=
  one_sub_goodProb _ _

/-- Depth-`0` probability `p_0(θ) = sin² θ`. -/
@[simp]
theorem goodProb_zero_depth (θ : ℝ) : goodProb 0 θ = Real.sin θ ^ 2 := by
  simp [goodProb]

/-- Depth-`0` amplitude probability `p_0(a) = a` on `[0, 1]`. -/
theorem goodProbAmp_zero_depth {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    goodProbAmp 0 a = a := by
  rw [goodProbAmp, goodProb_zero_depth, sin_sq_amplitudeAngle ha0 ha1]

/-- Measuring `Q̂^d |A⟩` in the computational basis yields a good state in `G` with probability
`p_d(θ_a) = sin²((2d + 1) θ_a)` for every target amplitude `a ∈ [0, 1]` (`main.tex:291`,
`eq:goodstateprob`). -/
theorem measureProb_groverIterator_pow {n : ℕ} (A : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (G : Finset (Fin n → Bool)) (d : ℕ) :
    measureProb ((groverIterator A G)^[d] (preparedState A)) G =
      goodProb d (amplitudeAngle (targetAmplitude A G)) := by
  have ha0 : 0 ≤ targetAmplitude A G := targetAmplitude_nonneg A G
  have ha1 : targetAmplitude A G ≤ 1 := targetAmplitude_le_one A G
  rcases eq_or_lt_of_le ha0 with hzero | hpos
  · -- Boundary case `a = 0`: `|A⟩` has zero good projection, so `Q̂ |A⟩ = |A⟩`.
    have hA_good : ∀ j ∈ G, (preparedState A).ofLp j = 0 := fun j hj =>
      ofLp_eq_zero_of_measureProb_eq_zero hzero.symm hj
    have hO : goodOracle G (preparedState A) = -preparedState A := by
      ext j
      simp only [goodOracle_apply, PiLp.neg_apply]
      split_ifs with hj
      · simp [hA_good j hj]
      · rfl
    have hQ : groverIterator A G (preparedState A) = preparedState A := by
      rw [groverIterator_eq_sub_two_inner, hO, inner_neg_right, inner_self_eq_norm_sq_to_K,
        norm_preparedState]
      ext j
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    have hQd : (groverIterator A G)^[d] (preparedState A) = preparedState A := by
      induction d with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply', ih, hQ]
    rw [hQd, ← targetAmplitude, ← hzero, goodProb, amplitudeAngle, Real.sqrt_zero, Real.arcsin_zero,
      mul_zero, Real.sin_zero, zero_pow two_ne_zero]
  · rcases eq_or_lt_of_le ha1 with hone | hlt1
    · -- Boundary case `a = 1`: `|A⟩` has zero bad projection, so `Q̂^d |A⟩ = (-1)^d |A⟩`.
      have hA_bad : ∀ j ∉ G, (preparedState A).ofLp j = 0 := fun j hj =>
        ofLp_eq_zero_of_measureProb_eq_one (norm_preparedState A) hone hj
      have hO : goodOracle G (preparedState A) = preparedState A := by
        ext j
        simp only [goodOracle_apply]
        split_ifs with hj
        · rfl
        · simp [hA_bad j hj]
      have hQ : groverIterator A G (preparedState A) = -preparedState A := by
        rw [groverIterator_eq_sub_two_inner, hO, inner_self_eq_norm_sq_to_K, norm_preparedState]
        ext j
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast; ring
      have hQd : (groverIterator A G)^[d] (preparedState A) = ((-1 : ℂ) ^ d) • preparedState A := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Function.iterate_succ_apply', ih, map_smul, hQ, smul_neg, pow_succ]
          ext j
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      rw [hQd, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul,
        ← targetAmplitude, hone, goodProb, amplitudeAngle, Real.sqrt_one, Real.arcsin_one]
      have harg : (2 * (d : ℝ) + 1) * (π / 2) = (d : ℝ) * π + π / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul,
        neg_one_sq, one_pow]
    · -- Interior case `0 < a < 1`.
      rw [groverIterator_pow_apply A G hpos hlt1 d, goodProb]
      set s := Real.sin ((2 * d + 1) * amplitudeAngle (targetAmplitude A G))
      set c := Real.cos ((2 * d + 1) * amplitudeAngle (targetAmplitude A G))
      have hcoord : ∀ j ∈ G,
          ((s : ℂ) • goodState A G + (c : ℂ) • badState A G).ofLp j =
            (s : ℂ) * (goodState A G).ofLp j := fun j hj => by
        simp [badState, badProjection_apply, hj]
      rw [measureProb, Finset.sum_congr rfl fun j hj => by rw [hcoord j hj]]
      have hsum : ∑ j ∈ G, ‖(s : ℂ) * (goodState A G).ofLp j‖ ^ 2 =
          s ^ 2 * measureProb (goodState A G) G := by
        rw [measureProb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hgoodProb : measureProb (goodState A G) G = 1 := by
        have hbad : ∀ j ∉ G, (goodState A G).ofLp j = 0 := fun j hj => by
          simp [goodState, goodProjection_apply, hj]
        have huniv : measureProb (goodState A G) Finset.univ = 1 := by
          rw [measureProb_univ, norm_goodState A G hpos, one_pow]
        rw [← huniv, measureProb, measureProb]
        refine Finset.sum_subset (Finset.subset_univ G) fun j _ hj => ?_
        simp [hbad j hj]
      rw [hsum, hgoodProb, mul_one]

/-! ### Non-degenerate `1`-qubit witness and source-note counterexample (`main.tex:284`) -/

/-- A concrete `1`-qubit unitary rotation preparing `|A⟩ = (1/2) |1⟩ + (√3/2) |0⟩` with target
amplitude `a = 1/4` (`θ_a = π/6`). -/
noncomputable def witnessUnitary : Qubits 1 ≃ₗᵢ[ℂ] Qubits 1 where
  toFun ψ := WithLp.toLp 2 fun j =>
    if j 0 then ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)
    else ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
        ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)
  invFun ψ := WithLp.toLp 2 fun j =>
    if j 0 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) -
        ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)
    else ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) +
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)
  map_add' ψ φ := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv ψ := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext j
    cases hj : j 0
    · have hj' : j = fun _ => false := by funext i; fin_cases i; exact hj
      subst hj'
      change ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)) +
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
          ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)) = ψ.ofLp (fun _ => false)
      push_cast
      linear_combination (1 / 4 : ℂ) * ψ.ofLp (fun _ => false) * h3
    · have hj' : j = fun _ => true := by funext i; fin_cases i; exact hj
      subst hj'
      change ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)) -
        ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
          ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)) = ψ.ofLp (fun _ => true)
      push_cast
      linear_combination (1 / 4 : ℂ) * ψ.ofLp (fun _ => true) * h3
  right_inv ψ := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext j
    cases hj : j 0
    · have hj' : j = fun _ => false := by funext i; fin_cases i; exact hj
      subst hj'
      change ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) +
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)) -
        ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) -
          ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)) = ψ.ofLp (fun _ => false)
      push_cast
      linear_combination (1 / 4 : ℂ) * ψ.ofLp (fun _ => false) * h3
    · have hj' : j = fun _ => true := by funext i; fin_cases i; exact hj
      subst hj'
      change ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) +
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)) +
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true) -
          ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false)) = ψ.ofLp (fun _ => true)
      push_cast
      linear_combination (1 / 4 : ℂ) * ψ.ofLp (fun _ => true) * h3
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (fun j : Fin 1 → Bool =>
        if j 0 then ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)
        else ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
            ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true))‖ = ‖ψ‖
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hf : f 0
      · left; funext i; fin_cases i; exact hf
      · right; funext i; fin_cases i; exact hf
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
      Bool.false_ne_true (congrFun h 0)
    have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsq : ‖WithLp.toLp 2 (fun j : Fin 1 → Bool =>
        if j 0 then ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)
        else ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
            ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, huniv,
        Finset.sum_pair hne, Finset.sum_pair hne]
      change ‖((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
            ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)‖ ^ 2 +
          ‖((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)‖ ^ 2 =
        ‖ψ.ofLp (fun _ => false)‖ ^ 2 + ‖ψ.ofLp (fun _ => true)‖ ^ 2
      simp only [hnorm_sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero]
      linear_combination
        (1 / 4 * (ψ.ofLp (fun _ => false)).re ^ 2 + 1 / 4 * (ψ.ofLp (fun _ => false)).im ^ 2 +
          1 / 4 * (ψ.ofLp (fun _ => true)).re ^ 2 + 1 / 4 * (ψ.ofLp (fun _ => true)).im ^ 2) * h3
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun j : Fin 1 → Bool =>
        if j 0 then ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)
        else ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => false) -
            ((1 / 2 : ℝ) : ℂ) * ψ.ofLp (fun _ => true)))]

/-- The `1`-qubit good-state subset `{|1⟩}`. -/
def witnessGoodSet : Finset (Fin 1 → Bool) :=
  {fun _ => true}

/-- Unconditional non-degenerate witness: `witnessUnitary` on `witnessGoodSet` has interior
amplitude `a = 1/4 ∈ (0, 1)` and angle `θ_a = π/6`. -/
theorem witnessUnitary_targetAmplitude :
    targetAmplitude witnessUnitary witnessGoodSet = 1 / 4 ∧
      amplitudeAngle (targetAmplitude witnessUnitary witnessGoodSet) = π / 6 := by
  have ha : targetAmplitude witnessUnitary witnessGoodSet = 1 / 4 := by
    rw [targetAmplitude, witnessGoodSet, measureProb, Finset.sum_singleton]
    have hval : (preparedState witnessUnitary).ofLp (fun _ => true) = ((1 / 2 : ℝ) : ℂ) := by
      change ((1 / 2 : ℝ) : ℂ) * (ket (fun _ : Fin 1 => false)).ofLp (fun _ => false) +
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (ket (fun _ : Fin 1 => false)).ofLp (fun _ => true) =
        ((1 / 2 : ℝ) : ℂ)
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h =>
        Bool.false_ne_true (congrFun h 0).symm
      simp [ket_apply, hne]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨ha, ?_⟩
  rw [ha, amplitudeAngle]
  have hsqrt : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, ← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Formalization note counterexample (`main.tex:284`, `eq:Qdj_action`): the literal printed RHS
`sin((2d + 1) θ_a) |A_G⟩ + sin((2d + 1) θ_a) |A_B⟩` (with a typographical second `sin` instead of
`cos`) is not equal to `Q̂^d |A⟩` in general; at `d = 0` on the `1`-qubit witness (`a = 1/4`,
`θ_a = π/6`), `Q̂^0 |A⟩ = |A⟩` has norm `1` while the literal `sin + sin` vector has norm² `1/2`. -/
theorem grover_action_literal_sin_sin_false :
    ∃ (n : ℕ) (A : Qubits n ≃ₗᵢ[ℂ] Qubits n) (G : Finset (Fin n → Bool)) (d : ℕ),
      0 < targetAmplitude A G ∧ targetAmplitude A G < 1 ∧
      (groverIterator A G)^[d] (preparedState A) ≠
        ((Real.sin ((2 * d + 1) * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) •
          goodState A G +
        ((Real.sin ((2 * d + 1) * amplitudeAngle (targetAmplitude A G)) : ℝ) : ℂ) •
          badState A G := by
  refine ⟨1, witnessUnitary, witnessGoodSet, 0, ?_, ?_, ?_⟩
  · rw [witnessUnitary_targetAmplitude.1]; norm_num
  · rw [witnessUnitary_targetAmplitude.1]; norm_num
  · intro heq
    have ha0 : 0 < targetAmplitude witnessUnitary witnessGoodSet := by
      rw [witnessUnitary_targetAmplitude.1]; norm_num
    have ha1 : targetAmplitude witnessUnitary witnessGoodSet < 1 := by
      rw [witnessUnitary_targetAmplitude.1]; norm_num
    have hθ : amplitudeAngle (targetAmplitude witnessUnitary witnessGoodSet) = π / 6 :=
      witnessUnitary_targetAmplitude.2
    have hnorm_lhs : ‖(groverIterator witnessUnitary witnessGoodSet)^[0]
        (preparedState witnessUnitary)‖ ^ 2 = 1 := by
      simp [norm_preparedState]
    have hinner_rhs : inner ℂ
        (((1 / 2 : ℝ) : ℂ) • goodState witnessUnitary witnessGoodSet +
          ((1 / 2 : ℝ) : ℂ) • badState witnessUnitary witnessGoodSet)
        (((1 / 2 : ℝ) : ℂ) • goodState witnessUnitary witnessGoodSet +
          ((1 / 2 : ℝ) : ℂ) • badState witnessUnitary witnessGoodSet) = (1 / 2 : ℂ) := by
      have hgn : inner ℂ (goodState witnessUnitary witnessGoodSet)
          (goodState witnessUnitary witnessGoodSet) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_goodState _ _ ha0]; simp
      have hbn : inner ℂ (badState witnessUnitary witnessGoodSet)
          (badState witnessUnitary witnessGoodSet) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_badState _ _ ha1]; simp
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hgn, hbn,
        inner_goodState_badState, inner_badState_goodState, Complex.conj_ofReal]
      norm_num
    have hnorm_rhs :
        ‖((Real.sin ((2 * (0 : ℕ) + 1) *
            amplitudeAngle (targetAmplitude witnessUnitary witnessGoodSet)) : ℝ) : ℂ) •
            goodState witnessUnitary witnessGoodSet +
          ((Real.sin ((2 * (0 : ℕ) + 1) *
            amplitudeAngle (targetAmplitude witnessUnitary witnessGoodSet)) : ℝ) : ℂ) •
            badState witnessUnitary witnessGoodSet‖ ^ 2 = 1 / 2 := by
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hθ, Real.sin_pi_div_six]
      have hc : (‖((1 / 2 : ℝ) : ℂ) • goodState witnessUnitary witnessGoodSet +
          ((1 / 2 : ℝ) : ℂ) • badState witnessUnitary witnessGoodSet‖ ^ 2 : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
        have h1 := @inner_self_eq_norm_sq_to_K ℂ (Qubits 1) _ _ _
          (((1 / 2 : ℝ) : ℂ) • goodState witnessUnitary witnessGoodSet +
            ((1 / 2 : ℝ) : ℂ) • badState witnessUnitary witnessGoodSet)
        rw [hinner_rhs] at h1
        simpa using h1.symm
      exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_pow] using hc)
    rw [heq, hnorm_rhs] at hnorm_lhs
    norm_num at hnorm_lhs

end Papers.arxiv_2209_03321
