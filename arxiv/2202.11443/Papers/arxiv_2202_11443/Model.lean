module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11443.Oracles
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Quantum-Classical Query Algorithms and Dominant Pure Components

Formalizes Section 3.3 (`main.tex:265-286`) and Section 4 (`main.tex:291-336`) of Ansis Rosmanis,
"Hybrid Quantum-Classical Search Algorithms" (`arXiv:2202.11443`):

* Register spaces `RegBasis n ℓ = Fin n × (Fin ℓ → Bool)` of dimension `n · 2^ℓ` (index register
  plus `ℓ`-qubit workspace register).
* Lifted classical, pseudo-classical, and quantum oracles acting on `RegBasis n ℓ`.
* The `HybridAlgorithm` model specifying the query schedule `(T_c, T_q)`, initial pure state `ψ^0`,
  input-independent unitaries `U_1, ..., U_τ`, and final projective measurement `{Π_a : a ∈ 𝒜}`.
* Execution semantics under both classical (`𝒪_x`) and pseudo-classical (`𝒫_x`) oracles.
* Dominant pure components `ψ_κ^t` (`main.tex:324-336`), proving that on `x^(0)` the state remains
  pure (`ρ_0^t = |ψ_0^t⟩⟨ψ_0^t|`) with `‖ψ_0^t‖ = 1`, while on every input `x` we have
  `ρ_x^t ⪰ |ψ_x^t⟩⟨ψ_x^t|` and `‖ψ_x^t‖ ≤ 1`.
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-- Computational basis of the memory with index register `Fin n` and `ℓ`-qubit workspace register
(`main.tex:268, 275`), of cardinality `n · 2^ℓ`. -/
abbrev RegBasis (n ℓ : ℕ) : Type :=
  Fin n × (Fin ℓ → Bool)

/-! ### Lifted oracles and orthogonal projectors on `RegBasis n ℓ` -/

/-- Lifted classical Kraus operator `O_{x,i} ⊗ I_{2^ℓ}`, appending the new target qubit at the end
of the workspace register (`main.tex:171, 268`). -/
def liftedClassicalKraus {n ℓ : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Matrix (RegBasis n (ℓ + 1)) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = i ∧ q.1 = i ∧ p.2 = Fin.snoc q.2 (x i) then 1 else 0

/-- Coordinate formula for `liftedClassicalKraus`. -/
theorem liftedClassicalKraus_apply {n ℓ : ℕ} (x : Fin n → Bool) (i : Fin n)
    (p : RegBasis n (ℓ + 1)) (q : RegBasis n ℓ) :
    liftedClassicalKraus x i p q =
      if p.1 = i ∧ q.1 = i ∧ p.2 = Fin.snoc q.2 (x i) then 1 else 0 := by
  rfl

/-- Lifted classical oracle super-operator acting on `RegBasis n ℓ` and expanding the workspace
register by one qubit (`main.tex:169, 268`). -/
def liftedClassicalOracle {n ℓ : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    Matrix (RegBasis n (ℓ + 1)) (RegBasis n (ℓ + 1)) ℂ :=
  ∑ i : Fin n, liftedClassicalKraus x i * ρ * (liftedClassicalKraus x i)ᴴ

/-- Kraus expansion of `liftedClassicalOracle`. -/
theorem liftedClassicalOracle_eq {n ℓ : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    liftedClassicalOracle x ρ =
      ∑ i : Fin n, liftedClassicalKraus x i * ρ * (liftedClassicalKraus x i)ᴴ := by
  rfl

/-- Lifted pseudo-classical Kraus operator `P_{x,b} ⊗ I_{2^ℓ}`, appending the target qubit in state
`|b⟩` at the end of the workspace register (`main.tex:177, 268`). -/
def liftedPseudoClassicalKraus {n ℓ : ℕ} (x : Fin n → Bool) (b : Bool) :
    Matrix (RegBasis n (ℓ + 1)) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ x q.1 = b ∧ p.2 = Fin.snoc q.2 b then 1 else 0

/-- Coordinate formula for `liftedPseudoClassicalKraus`. -/
theorem liftedPseudoClassicalKraus_apply {n ℓ : ℕ} (x : Fin n → Bool) (b : Bool)
    (p : RegBasis n (ℓ + 1)) (q : RegBasis n ℓ) :
    liftedPseudoClassicalKraus x b p q =
      if p.1 = q.1 ∧ x q.1 = b ∧ p.2 = Fin.snoc q.2 b then 1 else 0 := by
  rfl

/-- Lifted pseudo-classical oracle super-operator acting on `RegBasis n ℓ` and expanding the
workspace register by one qubit (`main.tex:175, 268`). -/
def liftedPseudoClassicalOracle {n ℓ : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    Matrix (RegBasis n (ℓ + 1)) (RegBasis n (ℓ + 1)) ℂ :=
  ∑ b : Bool, liftedPseudoClassicalKraus x b * ρ * (liftedPseudoClassicalKraus x b)ᴴ

/-- Kraus expansion of `liftedPseudoClassicalOracle`. -/
theorem liftedPseudoClassicalOracle_eq {n ℓ : ℕ} (x : Fin n → Bool)
    (ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    liftedPseudoClassicalOracle x ρ =
      ∑ b : Bool, liftedPseudoClassicalKraus x b * ρ * (liftedPseudoClassicalKraus x b)ᴴ := by
  rfl

/-- Lifted quantum oracle matrix `Q_x` acting on the index register and designated workspace qubit
`q : Fin ℓ` (`main.tex:183, 268`). -/
def liftedQuantumOracleMatrix {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ) :
    Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p r ↦
    if p.1 = r.1 ∧ p.2 = Function.update r.2 q (xor (r.2 q) (x r.1)) then 1 else 0

/-- Coordinate formula for `liftedQuantumOracleMatrix`. -/
theorem liftedQuantumOracleMatrix_apply {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ)
    (p r : RegBasis n ℓ) :
    liftedQuantumOracleMatrix x q p r =
      if p.1 = r.1 ∧ p.2 = Function.update r.2 q (xor (r.2 q) (x r.1)) then 1 else 0 := by
  rfl

/-- Lifted quantum oracle super-operator `σ ↦ Q_x σ Q_x` (`main.tex:181, 268`). -/
def liftedQuantumOracle {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ)
    (σ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  liftedQuantumOracleMatrix x q * σ * liftedQuantumOracleMatrix x q

/-- Formula for `liftedQuantumOracle`. -/
theorem liftedQuantumOracle_eq {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ)
    (σ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ) :
    liftedQuantumOracle x q σ =
      liftedQuantumOracleMatrix x q * σ * liftedQuantumOracleMatrix x q := by
  rfl

/-- Orthogonal projector `|k⟩⟨k| ⊗ I_{2^ℓ}` onto index `k` (`main.tex:410, 657`). -/
def indexProj {n ℓ : ℕ} (k : Fin n) : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p r ↦ if p.1 = k ∧ r.1 = k ∧ p.2 = r.2 then 1 else 0

/-- Coordinate formula for `indexProj`. -/
theorem indexProj_apply {n ℓ : ℕ} (k : Fin n) (p r : RegBasis n ℓ) :
    indexProj k p r = if p.1 = k ∧ r.1 = k ∧ p.2 = r.2 then 1 else 0 := by
  rfl

/-- Orthogonal projector `|k⟩⟨k| ⊗ |e_-⟩⟨e_-|_q ⊗ I_{rest}` onto index `k` and phase state `e_-`
in target qubit `q` (`main.tex:410, 657`). -/
noncomputable def liftedQuantumProj {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ :=
  Matrix.of fun p r ↦
    if p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m) then
      if p.2 q = r.2 q then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
    else 0

/-- Coordinate formula for `liftedQuantumProj`. -/
theorem liftedQuantumProj_apply {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) (p r : RegBasis n ℓ) :
    liftedQuantumProj k q p r =
      if p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m) then
        if p.2 q = r.2 q then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      else 0 := by
  rfl

/-! ### Algebraic properties of lifted oracles and projectors -/

private theorem init_snoc_bool {ℓ : ℕ} (w : Fin ℓ → Bool) (b : Bool) :
    Fin.init (Fin.snoc (α := fun _ ↦ Bool) w b) = w :=
  Fin.init_snoc (α := fun _ ↦ Bool) b w

private theorem snoc_last_bool {ℓ : ℕ} (w : Fin ℓ → Bool) (b : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) w b (Fin.last ℓ) = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b w

private theorem update_xor_invol {ℓ : ℕ} (w : Fin ℓ → Bool) (q : Fin ℓ) (b : Bool) :
    Function.update (Function.update w q (xor (w q) b)) q
      (xor (Function.update w q (xor (w q) b) q) b) = w := by
  ext m
  by_cases hm : m = q
  · subst hm
    simp only [Function.update_self]
    cases w m <;> cases b <;> rfl
  · simp [Function.update_of_ne hm]

private theorem eq_update_xor_iff {ℓ : ℕ} (w u : Fin ℓ → Bool) (q : Fin ℓ) (b : Bool) :
    w = Function.update u q (xor (u q) b) ↔ u = Function.update w q (xor (w q) b) := by
  constructor <;> intro h <;> rw [h, update_xor_invol]

/-- Kraus completeness of the lifted classical oracle. -/
theorem sum_conjTranspose_mul_liftedClassicalKraus {n ℓ : ℕ} (x : Fin n → Bool) :
    ∑ i : Fin n, (liftedClassicalKraus (ℓ := ℓ) x i)ᴴ * liftedClassicalKraus x i = 1 := by
  ext p r
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, liftedClassicalKraus_apply,
    Matrix.one_apply]
  have hterm : ∀ i : Fin n,
      ∑ s : RegBasis n (ℓ + 1),
        star (if s.1 = i ∧ p.1 = i ∧ s.2 = Fin.snoc p.2 (x i) then (1 : ℂ) else 0) *
          (if s.1 = i ∧ r.1 = i ∧ s.2 = Fin.snoc r.2 (x i) then 1 else 0) =
      if p.1 = i ∧ r.1 = i ∧ p.2 = r.2 then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single (i, Fin.snoc p.2 (x i))]
    · by_cases hp : p.1 = i
      · by_cases hr : r.1 = i
        · by_cases hpr : p.2 = r.2
          · simp [hp, hr, hpr]
          · have hsnoc : Fin.snoc (α := fun _ ↦ Bool) p.2 (x i) ≠ Fin.snoc r.2 (x i) := by
              intro h
              have hi := congrArg Fin.init h
              rw [init_snoc_bool, init_snoc_bool] at hi
              exact hpr hi
            simp [hp, hr, hpr, hsnoc]
        · simp [hp, hr]
      · simp [hp]
    · intro s _ hs
      by_cases h1 : s.1 = i ∧ p.1 = i ∧ s.2 = Fin.snoc p.2 (x i)
      · exact absurd (Prod.ext h1.1 h1.2.2) hs
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  rw [Finset.sum_eq_single p.1]
  · by_cases hpr : p = r
    · subst hpr; simp
    · simp only [hpr, ↓reduceIte, true_and]
      have hnot : ¬(r.1 = p.1 ∧ p.2 = r.2) := fun hc ↦ hpr (Prod.ext hc.1.symm hc.2)
      simp [hnot]
  · intro i _ hi; simp [Ne.symm hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Kraus completeness of the lifted pseudo-classical oracle. -/
theorem sum_conjTranspose_mul_liftedPseudoClassicalKraus {n ℓ : ℕ} (x : Fin n → Bool) :
    ∑ b : Bool, (liftedPseudoClassicalKraus (ℓ := ℓ) x b)ᴴ *
      liftedPseudoClassicalKraus x b = 1 := by
  ext p r
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    liftedPseudoClassicalKraus_apply, Matrix.one_apply]
  have hterm : ∀ b : Bool,
      ∑ s : RegBasis n (ℓ + 1),
        star (if s.1 = p.1 ∧ x p.1 = b ∧ s.2 = Fin.snoc p.2 b then (1 : ℂ) else 0) *
          (if s.1 = r.1 ∧ x r.1 = b ∧ s.2 = Fin.snoc r.2 b then 1 else 0) =
      if p = r ∧ x p.1 = b then 1 else 0 := by
    intro b
    rw [Finset.sum_eq_single (p.1, Fin.snoc p.2 b)]
    · by_cases hpr : p = r
      · subst hpr
        by_cases hx : x p.1 = b <;> simp [hx]
      · have hnot : ¬(p.1 = r.1 ∧ x r.1 = b ∧
            Fin.snoc (α := fun _ ↦ Bool) p.2 b = Fin.snoc r.2 b) := by
          rintro ⟨h1, _, h2⟩
          have hi := congrArg Fin.init h2
          rw [init_snoc_bool, init_snoc_bool] at hi
          exact hpr (Prod.ext h1 hi)
        have hnot2 : ¬(p = r ∧ x p.1 = b) := fun hc ↦ hpr hc.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
        simp
    · intro s _ hs
      by_cases h1 : s.1 = p.1 ∧ x p.1 = b ∧ s.2 = Fin.snoc p.2 b
      · exact absurd (Prod.ext h1.1 h1.2.2) hs
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  rw [Finset.sum_eq_single (x p.1)]
  · by_cases hpr : p = r <;> simp [hpr]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The lifted classical oracle preserves density matrices. -/
theorem isDensityMatrix_liftedClassicalOracle {n ℓ : ℕ} (x : Fin n → Bool)
    {ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (liftedClassicalOracle x ρ) :=
  isDensityMatrix_kraus Finset.univ (liftedClassicalKraus x)
    (sum_conjTranspose_mul_liftedClassicalKraus x) hρ

/-- The lifted pseudo-classical oracle preserves density matrices. -/
theorem isDensityMatrix_liftedPseudoClassicalOracle {n ℓ : ℕ} (x : Fin n → Bool)
    {ρ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (liftedPseudoClassicalOracle x ρ) :=
  isDensityMatrix_kraus Finset.univ (liftedPseudoClassicalKraus x)
    (sum_conjTranspose_mul_liftedPseudoClassicalKraus x) hρ

/-- `liftedQuantumOracleMatrix x q` is Hermitian. -/
theorem liftedQuantumOracleMatrix_isHermitian {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ) :
    (liftedQuantumOracleMatrix x q).IsHermitian := by
  ext p r
  simp only [conjTranspose_apply, liftedQuantumOracleMatrix_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2
    refine ⟨h1.1.symm, ?_⟩
    have := (eq_update_xor_iff r.2 p.2 q (x p.1)).mp h1.2
    rwa [← h1.1] at this
  · exfalso; apply h1
    refine ⟨h2.1.symm, ?_⟩
    have := (eq_update_xor_iff p.2 r.2 q (x r.1)).mp h2.2
    rwa [← h2.1] at this
  · simp

/-- `liftedQuantumOracleMatrix x q` is an involution. -/
theorem liftedQuantumOracleMatrix_mul_self {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ) :
    liftedQuantumOracleMatrix x q * liftedQuantumOracleMatrix x q = 1 := by
  ext p r
  simp only [Matrix.mul_apply, liftedQuantumOracleMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p.1, Function.update p.2 q (xor (p.2 q) (x p.1)))]
  · have h1 : p.1 = p.1 ∧ p.2 = Function.update (Function.update p.2 q (xor (p.2 q) (x p.1))) q
        (xor (Function.update p.2 q (xor (p.2 q) (x p.1)) q) (x p.1)) :=
      ⟨rfl, (update_xor_invol p.2 q (x p.1)).symm⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
    split_ifs with h2 hpr hpr
    · rfl
    · exfalso; apply hpr
      have h3 : p.2 = r.2 := by
        have h2' := h2.2
        rw [← h2.1] at h2'
        have := congrArg (fun f ↦ Function.update f q (xor (f q) (x p.1))) h2'
        simpa only [update_xor_invol] using this
      exact Prod.ext h2.1 h3
    · exfalso; subst hpr; exact h2 ⟨rfl, rfl⟩
    · rfl
  · intro s _ hs
    by_cases h1 : p.1 = s.1 ∧ p.2 = Function.update s.2 q (xor (s.2 q) (x s.1))
    · exfalso; apply hs
      have h1' : p.2 = Function.update s.2 q (xor (s.2 q) (x p.1)) := by
        rw [h1.1]; exact h1.2
      have h2 : s.2 = Function.update p.2 q (xor (p.2 q) (x p.1)) :=
        (eq_update_xor_iff p.2 s.2 q (x p.1)).mp h1'
      exact Prod.ext h1.1.symm h2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `liftedQuantumOracleMatrix x q` is unitary. -/
theorem liftedQuantumOracleMatrix_mem_unitaryGroup {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ) :
    liftedQuantumOracleMatrix x q ∈ unitaryGroup (RegBasis n ℓ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, (liftedQuantumOracleMatrix_isHermitian x q).eq] using
    liftedQuantumOracleMatrix_mul_self x q

/-- The lifted quantum oracle preserves density matrices. -/
theorem isDensityMatrix_liftedQuantumOracle {n ℓ : ℕ} (x : Fin n → Bool) (q : Fin ℓ)
    {σ : Matrix (RegBasis n ℓ) (RegBasis n ℓ) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (liftedQuantumOracle x q σ) := by
  unfold liftedQuantumOracle
  rw [← (liftedQuantumOracleMatrix_isHermitian x q).eq]
  simpa only [(liftedQuantumOracleMatrix_isHermitian x q).eq] using
    hσ.conj_unitary (liftedQuantumOracleMatrix_mem_unitaryGroup x q)

/-- `liftedPseudoClassicalKraus (zeroInput n) true = 0`. -/
theorem liftedPseudoClassicalKraus_zero_true (n ℓ : ℕ) :
    liftedPseudoClassicalKraus (ℓ := ℓ) (zeroInput n) true = 0 := by
  ext p q; simp [liftedPseudoClassicalKraus_apply, zeroInput_apply]

/-- `liftedPseudoClassicalKraus (zeroInput n) false` is an isometry (`P_{0,0}ᴴ P_{0,0} = I`). -/
theorem liftedPseudoClassicalKraus_zero_isometry (n ℓ : ℕ) :
    (liftedPseudoClassicalKraus (ℓ := ℓ) (zeroInput n) false)ᴴ *
      liftedPseudoClassicalKraus (ℓ := ℓ) (zeroInput n) false = 1 := by
  have h := sum_conjTranspose_mul_liftedPseudoClassicalKraus (ℓ := ℓ) (zeroInput n)
  rw [Fintype.sum_bool, liftedPseudoClassicalKraus_zero_true] at h
  simpa only [conjTranspose_zero, Matrix.zero_mul, zero_add] using h

/-- `liftedQuantumOracleMatrix (zeroInput n) q = 1`. -/
theorem liftedQuantumOracleMatrix_zero (n ℓ : ℕ) (q : Fin ℓ) :
    liftedQuantumOracleMatrix (zeroInput n) q = 1 := by
  ext p r
  simp only [liftedQuantumOracleMatrix_apply, zeroInput_apply, Bool.xor_false,
    Function.update_eq_self, Matrix.one_apply, Prod.ext_iff]

/-- Action of `liftedPseudoClassicalKraus x b` on a vector `ψ`. -/
theorem liftedPseudoClassicalKraus_toEuclideanLin_apply {n ℓ : ℕ} (x : Fin n → Bool) (b : Bool)
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) (p : RegBasis n (ℓ + 1)) :
    ((liftedPseudoClassicalKraus x b).toEuclideanLin ψ).ofLp p =
      if x p.1 = b ∧ p.2 (Fin.last ℓ) = b then ψ.ofLp (p.1, Fin.init p.2) else 0 := by
  change ((liftedPseudoClassicalKraus x b) *ᵥ ψ.ofLp) p = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (p.1, Fin.init p.2)]
  · simp only [liftedPseudoClassicalKraus_apply, true_and]
    split_ifs with h1 h2 h2
    · exact one_mul _
    · exfalso; apply h2
      have hlast := congrArg (fun f ↦ f (Fin.last ℓ)) h1.2
      rw [snoc_last_bool] at hlast
      exact ⟨h1.1, hlast⟩
    · exfalso; apply h1
      exact ⟨h2.1, by rw [← h2.2, Fin.snoc_init_self]⟩
    · exact zero_mul _
  · intro q _ hq
    simp only [liftedPseudoClassicalKraus_apply]
    by_cases h : p.1 = q.1 ∧ x q.1 = b ∧ p.2 = Fin.snoc q.2 b
    · have hinit := congrArg Fin.init h.2.2
      rw [init_snoc_bool] at hinit
      exact absurd (Prod.ext h.1.symm hinit.symm) hq
    · simp only [h, ↓reduceIte, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- General inner-product identity for an isometry `V` (`Vᴴ * V = 1`). -/
theorem inner_isometry_toEuclideanLin {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    {V : Matrix ι' ι ℂ} (hV : Vᴴ * V = 1) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (V.toEuclideanLin ψ) (V.toEuclideanLin φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm, dotProduct_comm φ.ofLp]
  change star (V *ᵥ ψ.ofLp) ⬝ᵥ (V *ᵥ φ.ofLp) = star ψ.ofLp ⬝ᵥ φ.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]

/-- General norm preservation for an isometry `V` (`Vᴴ * V = 1`). -/
theorem norm_isometry_toEuclideanLin {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    {V : Matrix ι' ι ℂ} (hV : Vᴴ * V = 1) (ψ : EuclideanSpace ℂ ι) :
    ‖V.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hsq : ‖V.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hre := congrArg Complex.re (inner_isometry_toEuclideanLin hV ψ ψ)
    have h1 : ‖V.toEuclideanLin ψ‖ ^ 2 = (inner ℂ (V.toEuclideanLin ψ) (V.toEuclideanLin ψ)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (V.toEuclideanLin ψ)
    have h2 : ‖ψ‖ ^ 2 = (inner ℂ ψ ψ).re := norm_sq_eq_re_inner (𝕜 := ℂ) ψ
    linarith
  nlinarith [norm_nonneg (V.toEuclideanLin ψ), norm_nonneg ψ]

/-- `liftedPseudoClassicalKraus (zeroInput n) false` preserves vector norms. -/
theorem norm_liftedPseudoClassicalKraus_zero {n ℓ : ℕ}
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ‖(liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin ψ‖ = ‖ψ‖ :=
  norm_isometry_toEuclideanLin (liftedPseudoClassicalKraus_zero_isometry n ℓ) ψ

/-- `liftedPseudoClassicalKraus (zeroInput n) false` preserves inner products. -/
theorem inner_liftedPseudoClassicalKraus_zero {n ℓ : ℕ}
    (ψ φ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    inner ℂ ((liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin ψ)
      ((liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin φ) =
    inner ℂ ψ φ :=
  inner_isometry_toEuclideanLin (liftedPseudoClassicalKraus_zero_isometry n ℓ) ψ φ

/-- `liftedPseudoClassicalKraus x b` is norm non-increasing. -/
theorem norm_liftedPseudoClassicalKraus_le {n ℓ : ℕ} (x : Fin n → Bool) (b : Bool)
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ‖(liftedPseudoClassicalKraus x b).toEuclideanLin ψ‖ ≤ ‖ψ‖ := by
  have hsq :
      ‖(liftedPseudoClassicalKraus x b).toEuclideanLin ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ p : RegBasis n (ℓ + 1),
          ‖((liftedPseudoClassicalKraus x b).toEuclideanLin ψ).ofLp p‖ ^ 2 =
        ∑ q : RegBasis n ℓ, if x q.1 = b then ‖ψ.ofLp q‖ ^ 2 else 0 := by
      let e : RegBasis n ℓ × Bool ≃ RegBasis n (ℓ + 1) :=
        { toFun := fun ⟨q, c⟩ ↦ (q.1, Fin.snoc q.2 c)
          invFun := fun p ↦ ((p.1, Fin.init p.2), p.2 (Fin.last ℓ))
          left_inv := fun ⟨q, c⟩ ↦ by
            ext
            · rfl
            · exact congrFun (init_snoc_bool q.2 c) _
            · exact snoc_last_bool q.2 c
          right_inv := fun p ↦ by
            ext
            · rfl
            · exact congrFun (Fin.snoc_init_self p.2) _ }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp only [e, Equiv.coe_fn_mk, liftedPseudoClassicalKraus_toEuclideanLin_apply,
          snoc_last_bool, init_snoc_bool, and_true]
        split_ifs <;> simp
      · intro c _ hc
        simp [e, liftedPseudoClassicalKraus_toEuclideanLin_apply, hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    split_ifs <;> [exact le_rfl; positivity]
  nlinarith [norm_nonneg ((liftedPseudoClassicalKraus x b).toEuclideanLin ψ), norm_nonneg ψ]

/-- Unitary matrices preserve Euclidean norms. -/
theorem norm_unitary_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖U.toEuclideanLin ψ‖ = ‖ψ‖ :=
  norm_isometry_toEuclideanLin
    (by simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU) ψ

/-- Unitary matrices preserve Euclidean inner products. -/
theorem inner_unitary_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (U.toEuclideanLin ψ) (U.toEuclideanLin φ) = inner ℂ ψ φ :=
  inner_isometry_toEuclideanLin
    (by simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU) ψ φ

/-! ### Projector properties (`indexProj` and `liftedQuantumProj`) -/

/-- `indexProj k` is Hermitian. -/
theorem indexProj_isHermitian {n ℓ : ℕ} (k : Fin n) :
    (indexProj (ℓ := ℓ) k).IsHermitian := by
  ext p r
  simp only [conjTranspose_apply, indexProj_apply]
  by_cases h : p.1 = k ∧ r.1 = k ∧ p.2 = r.2
  · simp [h.1, h.2.1, h.2.2]
  · have h' : ¬(r.1 = k ∧ p.1 = k ∧ r.2 = p.2) := fun hc ↦ h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
    simp [h, h']

/-- `indexProj k` is idempotent. -/
theorem indexProj_mul_self {n ℓ : ℕ} (k : Fin n) :
    indexProj (ℓ := ℓ) k * indexProj k = indexProj k := by
  ext p r
  simp only [Matrix.mul_apply, indexProj_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h1 : p.1 = k
    · by_cases h2 : r.1 = k ∧ p.2 = r.2 <;> simp [h1, h2]
    · simp [h1]
  · intro s _ hs
    by_cases h : p.1 = k ∧ s.1 = k ∧ p.2 = s.2
    · exact absurd (Prod.ext (h.1.trans h.2.1.symm) h.2.2).symm hs
    · simp [h]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `∑_k indexProj k = 1`. -/
theorem sum_indexProj (n ℓ : ℕ) :
    ∑ k : Fin n, indexProj (ℓ := ℓ) k = 1 := by
  ext p r
  simp only [Matrix.sum_apply, indexProj_apply, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single p.1]
  · by_cases h : p.1 = r.1 ∧ p.2 = r.2
    · simp [h.1, h.2]
    · have h' : ¬(r.1 = p.1 ∧ p.2 = r.2) := fun hc ↦ h ⟨hc.1.symm, hc.2⟩
      simp [h, h']
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Action of `indexProj k` on a state vector. -/
theorem indexProj_toEuclideanLin_apply {n ℓ : ℕ} (k : Fin n)
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) (p : RegBasis n ℓ) :
    ((indexProj k).toEuclideanLin ψ).ofLp p = if p.1 = k then ψ.ofLp p else 0 := by
  change (indexProj k *ᵥ ψ.ofLp) p = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
  · simp only [indexProj_apply]
    by_cases h : p.1 = k <;> simp [h]
  · intro r _ hr
    simp only [indexProj_apply]
    by_cases h : p.1 = k ∧ r.1 = k ∧ p.2 = r.2
    · exact absurd (Prod.ext (h.1.trans h.2.1.symm) h.2.2).symm hr
    · simp [h]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `P_{k,0} = P_{0,0} (I - Π_k)` (`main.tex:419, 679`). -/
theorem liftedPseudoClassicalKraus_marked_eq {n ℓ : ℕ} (k : Fin n) :
    liftedPseudoClassicalKraus (ℓ := ℓ) (marked k) false =
      liftedPseudoClassicalKraus (zeroInput n) false * (1 - indexProj k) := by
  ext p r
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, indexProj_apply,
    liftedPseudoClassicalKraus_apply, marked, zeroInput_apply, decide_eq_false_iff_not]
  rw [Finset.sum_eq_single r]
  · by_cases h1 : p.1 = r.1
    · by_cases h2 : r.1 = k <;> by_cases h3 : p.2 = Fin.snoc r.2 false <;> simp [h1, h2, h3]
    · simp [h1]
  · intro s _ hs
    have hnot : ¬(s = r) := hs
    have hnot2 : ¬(s.1 = k ∧ r.1 = k ∧ s.2 = r.2) := fun hc ↦
      hs (Prod.ext (hc.1.trans hc.2.1.symm) hc.2.2)
    simp [hnot, hnot2]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `liftedQuantumProj k q` is Hermitian. -/
theorem liftedQuantumProj_isHermitian {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    (liftedQuantumProj k q).IsHermitian := by
  ext p r
  simp only [conjTranspose_apply, liftedQuantumProj_apply]
  by_cases h : p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m)
  · have h' : r.1 = k ∧ p.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → r.2 m = p.2 m) :=
      ⟨h.2.1, h.1, fun m hm ↦ (h.2.2 m hm).symm⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    by_cases hq : p.2 q = r.2 q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq.symm),
        ite_eq_left_of_eq_true _ _ (eq_true hq)]
      norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hq)),
        ite_eq_right_of_eq_false _ _ (eq_false hq)]
      norm_num
  · have h' : ¬(r.1 = k ∧ p.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → r.2 m = p.2 m)) :=
      fun hc ↦ h ⟨hc.2.1, hc.1, fun m hm ↦ (hc.2.2 m hm).symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

/-- `liftedQuantumProj k q` is idempotent. -/
theorem liftedQuantumProj_mul_self {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    liftedQuantumProj k q * liftedQuantumProj k q = liftedQuantumProj k q := by
  ext p r
  simp only [Matrix.mul_apply, liftedQuantumProj_apply]
  by_cases h : p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    let s0 : RegBasis n ℓ := (k, Function.update p.2 q false)
    let s1 : RegBasis n ℓ := (k, Function.update p.2 q true)
    have hne : s0 ≠ s1 := by
      intro heq
      have hq := congrArg (fun x : RegBasis n ℓ ↦ x.2 q) heq
      simp [s0, s1] at hq
    have hsupp : ∀ s : RegBasis n ℓ, s ∉ ({s0, s1} : Finset (RegBasis n ℓ)) →
        (if p.1 = k ∧ s.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = s.2 m) then
            if p.2 q = s.2 q then (1 / 2 : ℂ) else -(1 / 2 : ℂ) else 0) *
          (if s.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → s.2 m = r.2 m) then
            if s.2 q = r.2 q then (1 / 2 : ℂ) else -(1 / 2 : ℂ) else 0) = 0 := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      by_cases hcond : p.1 = k ∧ s.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = s.2 m)
      · cases hsq : s.2 q
        · exfalso; apply hs.1
          apply Prod.ext hcond.2.1
          ext m
          by_cases hm : m = q
          · subst hm; simp [s0, hsq]
          · simp [s0, Function.update_of_ne hm, (hcond.2.2 m hm).symm]
        · exfalso; apply hs.2
          apply Prod.ext hcond.2.1
          ext m
          by_cases hm : m = q
          · subst hm; simp [s1, hsq]
          · simp [s1, Function.update_of_ne hm, (hcond.2.2 m hm).symm]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ {s0, s1}) (fun s _ hs ↦ hsupp s hs),
      Finset.sum_pair hne]
    have hs0_1 : p.1 = k ∧ s0.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = s0.2 m) :=
      ⟨h.1, rfl, fun m hm ↦ by simp [s0, Function.update_of_ne hm]⟩
    have hs0_2 : s0.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → s0.2 m = r.2 m) :=
      ⟨rfl, h.2.1, fun m hm ↦ by simp [s0, Function.update_of_ne hm, h.2.2 m hm]⟩
    have hs1_1 : p.1 = k ∧ s1.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = s1.2 m) :=
      ⟨h.1, rfl, fun m hm ↦ by simp [s1, Function.update_of_ne hm]⟩
    have hs1_2 : s1.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → s1.2 m = r.2 m) :=
      ⟨rfl, h.2.1, fun m hm ↦ by simp [s1, Function.update_of_ne hm, h.2.2 m hm]⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs0_1), ite_eq_left_of_eq_true _ _ (eq_true hs0_2),
      ite_eq_left_of_eq_true _ _ (eq_true hs1_1), ite_eq_left_of_eq_true _ _ (eq_true hs1_2)]
    simp only [s0, s1, Function.update_self]
    cases p.2 q <;> cases r.2 q <;> norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : p.1 = k ∧ s.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = s.2 m)
    · by_cases h2 : s.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → s.2 m = r.2 m)
      · exact absurd ⟨h1.1, h2.2.1, fun m hm ↦ (h1.2.2 m hm).trans (h2.2.2 m hm)⟩ h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

/-- `Q_k = I - 2 Π_k` for the quantum oracle on input `x^(k)` (`main.tex:437, 722`). -/
theorem liftedQuantumOracleMatrix_marked_eq {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    liftedQuantumOracleMatrix (marked k) q = 1 - (2 : ℂ) • liftedQuantumProj k q := by
  ext p r
  simp only [liftedQuantumOracleMatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, liftedQuantumProj_apply, marked]
  by_cases h1 : p.1 = r.1
  · by_cases hk : r.1 = k
    · have hp1 : p.1 = k := h1.trans hk
      have hdec : decide (r.1 = k) = true := decide_eq_true hk
      simp only [hdec]
      by_cases hother : ∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m
      · have hproj : p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m) :=
          ⟨hp1, hk, hother⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hproj)]
        by_cases hq : p.2 q = r.2 q
        · have hp2 : p.2 = r.2 := by
            ext m; by_cases hm : m = q; · subst hm; exact hq
            · exact hother m hm
          have hpr : p = r := Prod.ext h1 hp2
          have hne_upd : ¬(p.1 = r.1 ∧ p.2 = Function.update r.2 q (xor (r.2 q) true)) := by
            rintro ⟨_, hc⟩
            have hqv := congrArg (fun f ↦ f q) hc
            simp only [Function.update_self, hq] at hqv
            cases r.2 q <;> simp at hqv
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_upd),
            ite_eq_left_of_eq_true _ _ (eq_true hpr), ite_eq_left_of_eq_true _ _ (eq_true hq)]
          norm_num
        · have hpr : p ≠ r := fun hc ↦ hq (congrArg (fun x : RegBasis n ℓ ↦ x.2 q) hc)
          have heq_upd : p.1 = r.1 ∧ p.2 = Function.update r.2 q (xor (r.2 q) true) := by
            refine ⟨h1, ?_⟩
            ext m
            by_cases hm : m = q
            · subst hm; simp only [Function.update_self]
              revert hq; cases p.2 m <;> cases r.2 m <;> decide
            · simp [Function.update_of_ne hm, hother m hm]
          rw [ite_eq_left_of_eq_true _ _ (eq_true heq_upd),
            ite_eq_right_of_eq_false _ _ (eq_false hpr), ite_eq_right_of_eq_false _ _ (eq_false hq)]
          norm_num
      · have hproj : ¬(p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m)) :=
          fun hc ↦ hother hc.2.2
        have hpr : p ≠ r := fun hc ↦ hother fun m _ ↦ congrArg (fun x : RegBasis n ℓ ↦ x.2 m) hc
        have hne_upd : ¬(p.1 = r.1 ∧ p.2 = Function.update r.2 q (xor (r.2 q) true)) := by
          rintro ⟨_, hc⟩
          apply hother
          intro m hm
          have hmv := congrArg (fun f ↦ f m) hc
          simpa [Function.update_of_ne hm] using hmv
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_upd),
          ite_eq_right_of_eq_false _ _ (eq_false hpr),
          ite_eq_right_of_eq_false _ _ (eq_false hproj)]
        norm_num
    · have hproj : ¬(p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m)) :=
        fun hc ↦ hk hc.2.1
      have hdec : decide (r.1 = k) = false := decide_eq_false hk
      simp only [hdec, Bool.xor_false, Function.update_eq_self]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hproj)]
      simp only [mul_zero, sub_zero, Prod.ext_iff]
  · have hpr : p ≠ r := fun hc ↦ h1 (congrArg Prod.fst hc)
    have hproj : ¬(p.1 = k ∧ r.1 = k ∧ (∀ m : Fin ℓ, m ≠ q → p.2 m = r.2 m)) :=
      fun hc ↦ h1 (hc.1.trans hc.2.1.symm)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpr), ite_eq_right_of_eq_false _ _ (eq_false hproj)]
    simp only [h1, false_and, ↓reduceIte, mul_zero, sub_zero]

/-- `liftedQuantumProj k q` factors through `indexProj k`. -/
theorem indexProj_mul_liftedQuantumProj {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    indexProj k * liftedQuantumProj k q = liftedQuantumProj k q := by
  ext p r
  simp only [Matrix.mul_apply, indexProj_apply, liftedQuantumProj_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : p.1 = k <;> simp [h]
  · intro s _ hs
    by_cases h : p.1 = k ∧ s.1 = k ∧ p.2 = s.2
    · exact absurd (Prod.ext (h.1.trans h.2.1.symm) h.2.2).symm hs
    · simp [h]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `liftedQuantumProj k q * indexProj k = liftedQuantumProj k q`. -/
theorem liftedQuantumProj_mul_indexProj {n ℓ : ℕ} (k : Fin n) (q : Fin ℓ) :
    liftedQuantumProj k q * indexProj k = liftedQuantumProj k q := by
  have h := congrArg Matrix.conjTranspose (indexProj_mul_liftedQuantumProj k q)
  simpa only [Matrix.conjTranspose_mul, (indexProj_isHermitian k).eq,
    (liftedQuantumProj_isHermitian k q).eq] using h

/-- For any orthogonal projector `P` (`Pᴴ = P`, `P * P = P`), `‖P ψ‖^2 + ‖(1 - P) ψ‖^2 = ‖ψ‖^2`. -/
theorem norm_sq_proj_add_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) (ψ : EuclideanSpace ℂ ι) :
    ‖P.toEuclideanLin ψ‖ ^ 2 + ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hsum : P.toEuclideanLin ψ + ((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ = ψ := by
    ext i
    change (P *ᵥ ψ.ofLp) i + ((1 - P) *ᵥ ψ.ofLp) i = ψ.ofLp i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp
  have horth : inner ℂ (P.toEuclideanLin ψ) (((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ) = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm]
    change star (P *ᵥ ψ.ofLp) ⬝ᵥ ((1 - P) *ᵥ ψ.ofLp) = 0
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq,
      Matrix.mul_sub, Matrix.mul_one, hP, sub_self, Matrix.vecMul_zero, zero_dotProduct]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (P.toEuclideanLin ψ) (((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ) horth
  rw [hsum] at h
  linarith

/-- For any orthogonal projector `P`, `‖P ψ‖ ≤ ‖ψ‖`. -/
theorem norm_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) (ψ : EuclideanSpace ℂ ι) :
    ‖P.toEuclideanLin ψ‖ ≤ ‖ψ‖ := by
  have h := norm_sq_proj_add_compl hH hP ψ
  have hnonneg : 0 ≤ ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ‖ ^ 2 := sq_nonneg _
  have hsq : ‖P.toEuclideanLin ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (P.toEuclideanLin ψ), norm_nonneg ψ]

/-- `∑_k ‖indexProj k ψ‖^2 = ‖ψ‖^2` (`main.tex:412, 658`). -/
theorem sum_norm_sq_indexProj {n ℓ : ℕ} (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ∑ k : Fin n, ‖(indexProj k).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, indexProj_toEuclideanLin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `∑_k ‖liftedQuantumProj k q ψ‖^2 ≤ ‖ψ‖^2` (`main.tex:412, 658`). -/
theorem sum_norm_sq_liftedQuantumProj_le {n ℓ : ℕ} (q : Fin ℓ)
    (ψ : EuclideanSpace ℂ (RegBasis n ℓ)) :
    ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  rw [← sum_norm_sq_indexProj ψ]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hfac :
      (liftedQuantumProj k q).toEuclideanLin ψ =
        (liftedQuantumProj k q).toEuclideanLin ((indexProj k).toEuclideanLin ψ) := by
    ext p
    change (liftedQuantumProj k q *ᵥ ψ.ofLp) p =
      (liftedQuantumProj k q *ᵥ (indexProj k *ᵥ ψ.ofLp)) p
    rw [Matrix.mulVec_mulVec, liftedQuantumProj_mul_indexProj]
  rw [hfac]
  have hle := norm_proj_le (liftedQuantumProj_isHermitian k q)
    (liftedQuantumProj_mul_self k q) ((indexProj k).toEuclideanLin ψ)
  nlinarith [norm_nonneg ((liftedQuantumProj k q).toEuclideanLin ((indexProj k).toEuclideanLin ψ)),
    norm_nonneg ((indexProj k).toEuclideanLin ψ)]

/-! ### Hybrid Quantum-Classical Query Algorithm Model (Section 3.3) -/

/-- Number of classical (or pseudo-classical) queries among the first `t` steps of a schedule
`isClassical : Fin τ → Bool` (`|T_c ∩ {1, ..., t}|`, `main.tex:277`). -/
def classicalCountBefore {τ : ℕ} (isClassical : Fin τ → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true).card

/-- `classicalCountBefore` is `0` before any queries are made. -/
theorem classicalCountBefore_zero {τ : ℕ} (isClassical : Fin τ → Bool) :
    classicalCountBefore isClassical 0 = 0 := by
  simp [classicalCountBefore]

/-- Step recurrence for `classicalCountBefore`. -/
theorem classicalCountBefore_succ {τ : ℕ} (isClassical : Fin τ → Bool) (t : ℕ) (ht : t < τ) :
    classicalCountBefore isClassical (t + 1) =
      classicalCountBefore isClassical t + if isClassical ⟨t, ht⟩ = true then 1 else 0 := by
  unfold classicalCountBefore
  have hsplit :
      (Finset.univ.filter fun s : Fin τ ↦ s.val < t + 1 ∧ isClassical s = true) =
      (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true) ∪
        (if isClassical ⟨t, ht⟩ = true then {⟨t, ht⟩} else ∅) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hst : s.val = t
    · have hs : s = ⟨t, ht⟩ := Fin.ext hst
      subst hs
      split_ifs with hc <;> simp [hc]
    · have hlt : s.val < t + 1 ↔ s.val < t := by omega
      have hne : s ≠ ⟨t, ht⟩ := fun hc ↦ hst (congrArg Fin.val hc)
      split_ifs <;> simp [hlt, hne]
  rw [hsplit]
  split_ifs with hc
  · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right]
    simp
  · simp

/-- `classicalCountBefore` is monotone in the time index `t`. -/
theorem classicalCountBefore_mono {τ : ℕ} (isClassical : Fin τ → Bool) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    classicalCountBefore isClassical t₁ ≤ classicalCountBefore isClassical t₂ := by
  unfold classicalCountBefore
  refine Finset.card_le_card fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨lt_of_lt_of_le hs.1 h, hs.2⟩

/-- At most `t` classical queries can occur among the first `t` steps. -/
theorem classicalCountBefore_le {τ : ℕ} (isClassical : Fin τ → Bool) (t : ℕ) :
    classicalCountBefore isClassical t ≤ t := by
  unfold classicalCountBefore
  calc
    (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true).card
        ≤ (Finset.univ.filter fun s : Fin τ ↦ s.val < t).card := by
            refine Finset.card_le_card fun s hs ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact hs.1
    _ ≤ (Finset.range t).card := by
            refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
            · intro s hs
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              exact Finset.mem_range.mpr hs
            · intro s₁ _ s₂ _ h; exact Fin.ext h
    _ = t := Finset.card_range t

/-- A hybrid quantum-classical query algorithm (`main.tex:265-286`) over inputs of length `n` with
finite answer set `𝒜`. The same structure runs with either the classical oracle `𝒪_x` or the
pseudo-classical oracle `𝒫_x` at the steps `t ∈ T_c`. -/
structure HybridAlgorithm (n : ℕ) (𝒜 : Type*) [Fintype 𝒜] where
  /-- Total number of oracle queries `τ = τ_c + τ_q`. -/
  numQueries : ℕ
  /-- Query schedule: `true` if step `t` is in `T_c` (classical/pseudo-classical), `false` if in
  `T_q` (quantum). -/
  isClassical : Fin numQueries → Bool
  /-- Initial number of workspace qubits `ℓ_0`. -/
  initQubits : ℕ
  /-- Designated target workspace qubit for each quantum query `t ∈ T_q`. -/
  targetQubit :
    (t : Fin numQueries) → isClassical t = false →
      Fin (initQubits + classicalCountBefore isClassical t.val)
  /-- Input-independent initial pure state `ψ^0` (`main.tex:275`). -/
  initState : EuclideanSpace ℂ (RegBasis n initQubits)
  /-- `ψ^0` is a unit vector. -/
  norm_initState : ‖initState‖ = 1
  /-- Input-independent unitary `U_t` applied after the `t`-th oracle call (`main.tex:278`). -/
  unitary :
    (t : Fin numQueries) →
      Matrix (RegBasis n (initQubits + classicalCountBefore isClassical (t.val + 1)))
        (RegBasis n (initQubits + classicalCountBefore isClassical (t.val + 1))) ℂ
  /-- Each `U_t` is unitary. -/
  unitary_mem : ∀ t, unitary t ∈ unitaryGroup _ ℂ
  /-- Final measurement `{Π_a : a ∈ 𝒜}` (`main.tex:280`). -/
  finalMeas :
    POVM 𝒜 (RegBasis n (initQubits + classicalCountBefore isClassical numQueries))
  /-- Each final measurement effect `Π_a` is an orthogonal projector (`Π_a * Π_a = Π_a`). -/
  finalMeas_projective : finalMeas.toMeasurement.IsProjective

namespace HybridAlgorithm

variable {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]

/-- Number of workspace qubits `ℓ_t = ℓ_0 + |T_c ∩ {1, ..., t}|` after `t` queries
(`main.tex:278`). -/
abbrev numQubits (alg : HybridAlgorithm n 𝒜) (t : ℕ) : ℕ :=
  alg.initQubits + classicalCountBefore alg.isClassical t

/-- Set `T_c` of classical/pseudo-classical query steps (`main.tex:274`). -/
def classicalSteps (alg : HybridAlgorithm n 𝒜) : Finset (Fin alg.numQueries) :=
  Finset.univ.filter fun t ↦ alg.isClassical t = true

/-- Set `T_q` of quantum query steps (`main.tex:274`). -/
def quantumSteps (alg : HybridAlgorithm n 𝒜) : Finset (Fin alg.numQueries) :=
  Finset.univ.filter fun t ↦ alg.isClassical t = false

/-- Total number of classical/pseudo-classical queries `τ_c = |T_c|` (`main.tex:274`). -/
def numClassical (alg : HybridAlgorithm n 𝒜) : ℕ :=
  alg.classicalSteps.card

/-- Total number of quantum queries `τ_q = |T_q|` (`main.tex:274`). -/
def numQuantum (alg : HybridAlgorithm n 𝒜) : ℕ :=
  alg.quantumSteps.card

/-- Formula for `numClassical`. -/
theorem numClassical_eq (alg : HybridAlgorithm n 𝒜) :
    alg.numClassical = (Finset.univ.filter fun t : Fin alg.numQueries ↦
      alg.isClassical t = true).card := by
  rfl

/-- Formula for `numQuantum`. -/
theorem numQuantum_eq (alg : HybridAlgorithm n 𝒜) :
    alg.numQuantum = (Finset.univ.filter fun t : Fin alg.numQueries ↦
      alg.isClassical t = false).card := by
  rfl

/-- `τ_c + τ_q = τ` (`main.tex:274`). -/
theorem numClassical_add_numQuantum (alg : HybridAlgorithm n 𝒜) :
    alg.numClassical + alg.numQuantum = alg.numQueries := by
  unfold numClassical numQuantum classicalSteps quantumSteps
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin alg.numQueries ↦ alg.isClassical t = true)
      (Finset.univ.filter fun t : Fin alg.numQueries ↦ alg.isClassical t = false) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; simp [h1] at h2
  have hunion :
      (Finset.univ.filter fun t : Fin alg.numQueries ↦ alg.isClassical t = true) ∪
      (Finset.univ.filter fun t : Fin alg.numQueries ↦ alg.isClassical t = false) =
      Finset.univ := by
    ext t; simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Total classical count equals `numClassical`. -/
theorem classicalCountBefore_numQueries (alg : HybridAlgorithm n 𝒜) :
    classicalCountBefore alg.isClassical alg.numQueries = alg.numClassical := by
  unfold classicalCountBefore numClassical classicalSteps
  congr 1
  ext t
  simp

/-- Initial workspace qubit count is `initQubits`. -/
theorem numQubits_zero (alg : HybridAlgorithm n 𝒜) : alg.numQubits 0 = alg.initQubits := by
  simp [classicalCountBefore_zero]

/-- A classical/pseudo-classical query increases the workspace size by `1`. -/
theorem numQubits_succ_of_classical (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t < alg.numQueries)
    (hc : alg.isClassical ⟨t, ht⟩ = true) :
    alg.numQubits (t + 1) = alg.numQubits t + 1 := by
  simp [classicalCountBefore_succ alg.isClassical t ht, hc, Nat.add_assoc]

/-- A quantum query leaves the workspace size unchanged. -/
theorem numQubits_succ_of_quantum (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t < alg.numQueries)
    (hq : alg.isClassical ⟨t, ht⟩ = false) :
    alg.numQubits (t + 1) = alg.numQubits t := by
  simp [classicalCountBefore_succ alg.isClassical t ht, hq]

/-! ### Stepwise execution (classical and pseudo-classical) -/

/-- Reindexing transport of a density matrix along an equality of workspace qubit counts. -/
def castMatrix {n a b : ℕ} (h : a = b)
    (ρ : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    Matrix (RegBasis n b) (RegBasis n b) ℂ :=
  h ▸ ρ

/-- Reindexing transport of a state vector along an equality of workspace qubit counts. -/
def castState {n a b : ℕ} (h : a = b) (ψ : EuclideanSpace ℂ (RegBasis n a)) :
    EuclideanSpace ℂ (RegBasis n b) :=
  h ▸ ψ

/-- Single step of the hybrid algorithm using either the classical oracle (`usePseudo = false`) or
the pseudo-classical oracle (`usePseudo = true`) at `t ∈ T_c`, followed by unitary `U_t`. -/
def stepState (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool) (x : Fin n → Bool)
    (t : ℕ) (ht : t < alg.numQueries)
    (ρ : Matrix (RegBasis n (alg.numQubits t)) (RegBasis n (alg.numQubits t)) ℂ) :
    Matrix (RegBasis n (alg.numQubits (t + 1))) (RegBasis n (alg.numQubits (t + 1))) ℂ :=
  let U := alg.unitary ⟨t, ht⟩
  let postOracle :
      Matrix (RegBasis n (alg.numQubits (t + 1))) (RegBasis n (alg.numQubits (t + 1))) ℂ :=
    match hc : alg.isClassical ⟨t, ht⟩ with
    | true =>
        castMatrix (alg.numQubits_succ_of_classical t ht hc).symm
          (if usePseudo then liftedPseudoClassicalOracle x ρ else liftedClassicalOracle x ρ)
    | false =>
        castMatrix (alg.numQubits_succ_of_quantum t ht hc).symm
          (liftedQuantumOracle x (alg.targetQubit ⟨t, ht⟩ hc) ρ)
  U * postOracle * Uᴴ

/-- Density matrix after `t` steps of the algorithm (`t ≤ alg.numQueries`). -/
noncomputable def runState (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool) (x : Fin n → Bool) :
    (t : ℕ) → t ≤ alg.numQueries →
      Matrix (RegBasis n (alg.numQubits t)) (RegBasis n (alg.numQubits t)) ℂ
  | 0, _ => castMatrix alg.numQubits_zero.symm (pureState alg.initState)
  | t + 1, ht =>
      alg.stepState usePseudo x t (Nat.lt_of_succ_le ht)
        (alg.runState usePseudo x t (Nat.le_of_succ_le ht))

/-- Final density matrix when executed with the classical oracle `𝒪_x` (`main.tex:283`). -/
noncomputable def finalStateClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    Matrix (RegBasis n (alg.numQubits alg.numQueries))
      (RegBasis n (alg.numQubits alg.numQueries)) ℂ :=
  alg.runState false x alg.numQueries le_rfl

/-- Final density matrix when executed with the pseudo-classical oracle `𝒫_x` (`main.tex:294`). -/
noncomputable def finalStatePseudoClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    Matrix (RegBasis n (alg.numQubits alg.numQueries))
      (RegBasis n (alg.numQubits alg.numQueries)) ℂ :=
  alg.runState true x alg.numQueries le_rfl

/-- Probability of outputting answer `a` on input `x` with classical oracle `𝒪_x`. -/
noncomputable def outputProbClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) (a : 𝒜) : ℝ :=
  alg.finalMeas.densityProb (alg.finalStateClassical x) a

/-- Probability of outputting answer `a` on input `x` with pseudo-classical oracle `𝒫_x`. -/
noncomputable def outputProbPseudoClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool)
    (a : 𝒜) : ℝ :=
  alg.finalMeas.densityProb (alg.finalStatePseudoClassical x) a

/-- Reindexing along `a = b` preserves density matrices. -/
theorem isDensityMatrix_castMatrix {n a b : ℕ} (h : a = b)
    {ρ : Matrix (RegBasis n a) (RegBasis n a) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (castMatrix h ρ) := by
  subst h; exact hρ

/-- `runState` always produces a valid density matrix. -/
theorem isDensityMatrix_runState (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ alg.numQueries) :
    IsDensityMatrix (alg.runState usePseudo x t ht) := by
  induction t with
  | zero =>
      exact isDensityMatrix_castMatrix _ (isDensityMatrix_pureState alg.norm_initState)
  | succ t ih =>
      unfold runState stepState
      have hprev := ih (Nat.le_of_succ_le ht)
      apply IsDensityMatrix.conj_unitary _ (alg.unitary_mem ⟨t, Nat.lt_of_succ_le ht⟩)
      split
      · rename_i hc
        apply isDensityMatrix_castMatrix
        split_ifs
        · exact isDensityMatrix_liftedPseudoClassicalOracle x hprev
        · exact isDensityMatrix_liftedClassicalOracle x hprev
      · rename_i hc
        apply isDensityMatrix_castMatrix
        exact isDensityMatrix_liftedQuantumOracle x (alg.targetQubit ⟨t, _⟩ hc) hprev

/-- The final state under classical oracles is a valid density matrix. -/
theorem isDensityMatrix_finalStateClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    IsDensityMatrix (alg.finalStateClassical x) :=
  alg.isDensityMatrix_runState false x alg.numQueries le_rfl

/-- The final state under pseudo-classical oracles is a valid density matrix. -/
theorem isDensityMatrix_finalStatePseudoClassical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    IsDensityMatrix (alg.finalStatePseudoClassical x) :=
  alg.isDensityMatrix_runState true x alg.numQueries le_rfl

/-! ### Dominant pure components `ψ_κ^t` (`main.tex:324-336`) -/

/-- Dominant pure component `ψ_x^t` corresponding to the branch where every pseudo-classical
oracle call outputs `0` (`main.tex:329`). -/
noncomputable def domPure (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    (t : ℕ) → t ≤ alg.numQueries → EuclideanSpace ℂ (RegBasis n (alg.numQubits t))
  | 0, _ => castState alg.numQubits_zero.symm alg.initState
  | t + 1, ht =>
      let ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
      let prev := alg.domPure x t (Nat.le_of_succ_le ht)
      let U := alg.unitary ⟨t, ht'⟩
      let postOracle : EuclideanSpace ℂ (RegBasis n (alg.numQubits (t + 1))) :=
        match hc : alg.isClassical ⟨t, ht'⟩ with
        | true =>
            castState (alg.numQubits_succ_of_classical t ht' hc).symm
              ((liftedPseudoClassicalKraus x false).toEuclideanLin prev)
        | false =>
            castState (alg.numQubits_succ_of_quantum t ht' hc).symm
              ((liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, ht'⟩ hc)).toEuclideanLin prev)
      U.toEuclideanLin postOracle

/-- Dominant pure state `ψ_0^t` on the all-zeros input `x^(0)` (`main.tex:329`). -/
noncomputable def psiZero (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    EuclideanSpace ℂ (RegBasis n (alg.numQubits t)) :=
  alg.domPure (zeroInput n) t ht

/-- Dominant pure component `ψ_k^t` on the weight-1 input `x^(k)` (`main.tex:329`). -/
noncomputable def psiMarked (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : EuclideanSpace ℂ (RegBasis n (alg.numQubits t)) :=
  alg.domPure (marked k) t ht

/-- `castState` preserves norms. -/
theorem norm_castState {n a b : ℕ} (h : a = b) (ψ : EuclideanSpace ℂ (RegBasis n a)) :
    ‖castState h ψ‖ = ‖ψ‖ := by
  subst h; rfl

/-- `castState` preserves inner products. -/
theorem inner_castState {n a b : ℕ} (h : a = b) (ψ φ : EuclideanSpace ℂ (RegBasis n a)) :
    inner ℂ (castState h ψ) (castState h φ) = inner ℂ ψ φ := by
  subst h; rfl

/-- `castState` commutes with subtraction. -/
theorem castState_sub {n a b : ℕ} (h : a = b) (ψ φ : EuclideanSpace ℂ (RegBasis n a)) :
    castState h (ψ - φ) = castState h ψ - castState h φ := by
  subst h; rfl

private theorem pureState_castState {n a b : ℕ} (h : a = b)
    (ψ : EuclideanSpace ℂ (RegBasis n a)) :
    pureState (castState h ψ) = castMatrix h (pureState ψ) := by
  subst h; rfl

private theorem posSemidef_castMatrix {n a b : ℕ} (h : a = b)
    {M : Matrix (RegBasis n a) (RegBasis n a) ℂ} (hM : M.PosSemidef) :
    (castMatrix h M).PosSemidef := by
  subst h; exact hM

private theorem castMatrix_sub {n a b : ℕ} (h : a = b)
    (A B : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    castMatrix h (A - B) = castMatrix h A - castMatrix h B := by
  subst h; rfl

/-- `ψ_0^t` always has unit norm (`main.tex:331`). -/
theorem norm_psiZero (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    ‖alg.psiZero t ht‖ = 1 := by
  unfold psiZero
  induction t with
  | zero =>
      rw [domPure, norm_castState, alg.norm_initState]
  | succ t ih =>
      unfold domPure
      dsimp only
      rw [norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, Nat.lt_of_succ_le ht⟩)]
      split
      · rename_i hc
        rw [norm_castState, norm_liftedPseudoClassicalKraus_zero, ih (Nat.le_of_succ_le ht)]
      · rename_i hc
        rw [norm_castState,
          norm_unitary_toEuclideanLin (liftedQuantumOracleMatrix_mem_unitaryGroup _ _),
          ih (Nat.le_of_succ_le ht)]

/-- `‖ψ_x^t‖ ≤ 1` for every input `x` and step `t` (`main.tex:331`). -/
theorem norm_domPure_le_one (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ alg.numQueries) :
    ‖alg.domPure x t ht‖ ≤ 1 := by
  induction t with
  | zero =>
      rw [domPure, norm_castState, alg.norm_initState]
  | succ t ih =>
      unfold domPure
      dsimp only
      rw [norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, Nat.lt_of_succ_le ht⟩)]
      split
      · rename_i hc
        rw [norm_castState]
        exact (norm_liftedPseudoClassicalKraus_le x false _).trans (ih (Nat.le_of_succ_le ht))
      · rename_i hc
        rw [norm_castState,
          norm_unitary_toEuclideanLin (liftedQuantumOracleMatrix_mem_unitaryGroup _ _)]
        exact ih (Nat.le_of_succ_le ht)

/-- `‖ψ_k^t‖ ≤ 1` (`main.tex:331`). -/
theorem norm_psiMarked_le_one (alg : HybridAlgorithm n 𝒜) (k : Fin n)
    (t : ℕ) (ht : t ≤ alg.numQueries) :
    ‖alg.psiMarked k t ht‖ ≤ 1 :=
  alg.norm_domPure_le_one (marked k) t ht

/-- On input `x^(0)`, the pseudo-classical execution remains pure:
`ρ_0^t = |ψ_0^t⟩⟨ψ_0^t|` (`main.tex:331`). -/
theorem runState_pseudoClassical_zero (alg : HybridAlgorithm n 𝒜) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    alg.runState true (zeroInput n) t ht = pureState (alg.psiZero t ht) := by
  unfold psiZero
  induction t with
  | zero =>
      simp only [runState, domPure, pureState_castState]
  | succ t ih =>
      unfold runState stepState domPure
      dsimp only
      rw [ih (Nat.le_of_succ_le ht)]
      rw [← densityConj_apply, ← densityConj_pureState]
      congr 1
      split
      · rename_i hc
        rw [pureState_castState]
        congr 1
        simp only [↓reduceIte, liftedPseudoClassicalOracle, Fintype.sum_bool,
          liftedPseudoClassicalKraus_zero_true, Matrix.zero_mul, zero_add]
        simpa only [densityConj_apply] using
          densityConj_pureState (liftedPseudoClassicalKraus (zeroInput n) false)
            (alg.domPure (zeroInput n) t (Nat.le_of_succ_le ht))
      · rename_i hc
        rw [pureState_castState]
        congr 1
        unfold liftedQuantumOracle
        have hH := (liftedQuantumOracleMatrix_isHermitian (zeroInput n)
          (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc)).eq
        rw [← hH]
        simpa only [densityConj_apply, hH] using
          densityConj_pureState (liftedQuantumOracleMatrix (zeroInput n)
            (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc))
            (alg.domPure (zeroInput n) t (Nat.le_of_succ_le ht))

/-- On any input `x`, the pseudo-classical density matrix dominates its dominant pure component in
the Loewner order: `ρ_x^t - |ψ_x^t⟩⟨ψ_x^t| ⪰ 0` (`main.tex:331, 384`). -/
theorem posSemidef_runState_pseudoClassical_sub_pureState (alg : HybridAlgorithm n 𝒜)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ alg.numQueries) :
    (alg.runState true x t ht - pureState (alg.domPure x t ht)).PosSemidef := by
  induction t with
  | zero =>
      simp only [runState, domPure, pureState_castState, sub_self]
      exact Matrix.PosSemidef.zero
  | succ t ih =>
      unfold runState stepState domPure
      dsimp only
      have hprev := ih (Nat.le_of_succ_le ht)
      have hprev_psd : (alg.runState true x t (Nat.le_of_succ_le ht)).PosSemidef :=
        (alg.isDensityMatrix_runState true x t (Nat.le_of_succ_le ht)).posSemidef
      rw [← densityConj_pureState, densityConj_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
      apply Matrix.PosSemidef.mul_mul_conjTranspose_same
      split
      · rename_i hc
        rw [pureState_castState, ← castMatrix_sub]
        apply posSemidef_castMatrix
        simp only [↓reduceIte, liftedPseudoClassicalOracle, Fintype.sum_bool]
        have hpure :
            pureState ((liftedPseudoClassicalKraus x false).toEuclideanLin
              (alg.domPure x t (Nat.le_of_succ_le ht))) =
            liftedPseudoClassicalKraus x false *
              pureState (alg.domPure x t (Nat.le_of_succ_le ht)) *
              (liftedPseudoClassicalKraus x false)ᴴ := by
          simpa only [densityConj_apply] using
            (densityConj_pureState (liftedPseudoClassicalKraus x false)
              (alg.domPure x t (Nat.le_of_succ_le ht))).symm
        rw [hpure]
        have hrew :
            liftedPseudoClassicalKraus x true * alg.runState true x t (Nat.le_of_succ_le ht) *
              (liftedPseudoClassicalKraus x true)ᴴ +
            liftedPseudoClassicalKraus x false * alg.runState true x t (Nat.le_of_succ_le ht) *
              (liftedPseudoClassicalKraus x false)ᴴ -
            liftedPseudoClassicalKraus x false *
              pureState (alg.domPure x t (Nat.le_of_succ_le ht)) *
              (liftedPseudoClassicalKraus x false)ᴴ =
            liftedPseudoClassicalKraus x true * alg.runState true x t (Nat.le_of_succ_le ht) *
              (liftedPseudoClassicalKraus x true)ᴴ +
            liftedPseudoClassicalKraus x false *
              (alg.runState true x t (Nat.le_of_succ_le ht) -
                pureState (alg.domPure x t (Nat.le_of_succ_le ht))) *
              (liftedPseudoClassicalKraus x false)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_assoc]
        rw [hrew]
        exact (hprev_psd.mul_mul_conjTranspose_same _).add
          (hprev.mul_mul_conjTranspose_same _)
      · rename_i hc
        rw [pureState_castState, ← castMatrix_sub]
        apply posSemidef_castMatrix
        unfold liftedQuantumOracle
        have hH := (liftedQuantumOracleMatrix_isHermitian x
          (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc)).eq
        have hpure :
            pureState ((liftedQuantumOracleMatrix x
              (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc)).toEuclideanLin
              (alg.domPure x t (Nat.le_of_succ_le ht))) =
            liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc) *
              pureState (alg.domPure x t (Nat.le_of_succ_le ht)) *
              (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc))ᴴ := by
          simpa only [densityConj_apply] using
            (densityConj_pureState
              (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc))
              (alg.domPure x t (Nat.le_of_succ_le ht))).symm
        rw [hpure, hH, ← Matrix.sub_mul, ← Matrix.mul_sub]
        simpa only [hH] using hprev.mul_mul_conjTranspose_same
          (liftedQuantumOracleMatrix x (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hc))

/-- Helper for rewriting `domPure` at step `t + 1` when `t ∈ T_c`. -/
theorem domPure_succ_classical (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hc : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = true) :
    alg.domPure x (t + 1) ht =
      (alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩).toEuclideanLin
        (castState (alg.numQubits_succ_of_classical t (Nat.lt_of_succ_le ht) hc).symm
          ((liftedPseudoClassicalKraus x false).toEuclideanLin
            (alg.domPure x t (Nat.le_of_succ_le ht)))) := by
  rw [domPure]
  dsimp only
  split
  · rfl
  · rename_i hq; simp [hc] at hq

/-- Helper for rewriting `domPure` at step `t + 1` when `t ∈ T_q`. -/
theorem domPure_succ_quantum (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hq : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = false) :
    alg.domPure x (t + 1) ht =
      (alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩).toEuclideanLin
        (castState (alg.numQubits_succ_of_quantum t (Nat.lt_of_succ_le ht) hq).symm
          ((liftedQuantumOracleMatrix x
            (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hq)).toEuclideanLin
            (alg.domPure x t (Nat.le_of_succ_le ht)))) := by
  rw [domPure]
  dsimp only
  split
  · rename_i hc; simp [hq] at hc
  · rfl

/-- `psiZero` equals `domPure (zeroInput n)`. -/
theorem psiZero_eq_domPure (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    alg.psiZero t ht = alg.domPure (zeroInput n) t ht := by
  rfl

/-- `psiMarked` equals `domPure (marked k)`. -/
theorem psiMarked_eq_domPure (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    alg.psiMarked k t ht = alg.domPure (marked k) t ht := by
  rfl

/-- At `t = 0`, `psiMarked k 0 = psiZero 0`. -/
theorem psiMarked_zero_eq_psiZero (alg : HybridAlgorithm n 𝒜) (k : Fin n) :
    alg.psiMarked k 0 (Nat.zero_le _) = alg.psiZero 0 (Nat.zero_le _) := by
  rfl

/-- `runState` at step `0`. -/
theorem runState_zero (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool) (x : Fin n → Bool)
    (ht : 0 ≤ alg.numQueries) :
    alg.runState usePseudo x 0 ht =
      castMatrix alg.numQubits_zero.symm (pureState alg.initState) := by
  rfl

/-- `runState` at step `t + 1` when `t ∈ T_c`. -/
theorem runState_succ_classical (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool) (x : Fin n → Bool)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hc : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = true) :
    alg.runState usePseudo x (t + 1) ht =
      alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩ *
        castMatrix (alg.numQubits_succ_of_classical t (Nat.lt_of_succ_le ht) hc).symm
          (if usePseudo then
            liftedPseudoClassicalOracle x (alg.runState usePseudo x t (Nat.le_of_succ_le ht))
          else
            liftedClassicalOracle x (alg.runState usePseudo x t (Nat.le_of_succ_le ht))) *
        (alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩)ᴴ := by
  rw [runState, stepState]
  dsimp only
  split
  · rfl
  · rename_i hq; simp [hc] at hq

/-- `runState` at step `t + 1` when `t ∈ T_q`. -/
theorem runState_succ_quantum (alg : HybridAlgorithm n 𝒜) (usePseudo : Bool) (x : Fin n → Bool)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hq : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = false) :
    alg.runState usePseudo x (t + 1) ht =
      alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩ *
        castMatrix (alg.numQubits_succ_of_quantum t (Nat.lt_of_succ_le ht) hq).symm
          (liftedQuantumOracle x (alg.targetQubit ⟨t, Nat.lt_of_succ_le ht⟩ hq)
            (alg.runState usePseudo x t (Nat.le_of_succ_le ht))) *
        (alg.unitary ⟨t, Nat.lt_of_succ_le ht⟩)ᴴ := by
  rw [runState, stepState]
  dsimp only
  split
  · rename_i hc; simp [hq] at hc
  · rfl

/-- `finalStateClassical` equals `runState false x alg.numQueries`. -/
theorem finalStateClassical_eq (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    alg.finalStateClassical x = alg.runState false x alg.numQueries le_rfl := by
  rfl

/-- `finalStatePseudoClassical` equals `runState true x alg.numQueries`. -/
theorem finalStatePseudoClassical_eq (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) :
    alg.finalStatePseudoClassical x = alg.runState true x alg.numQueries le_rfl := by
  rfl

/-- `outputProbClassical` equals `finalMeas.densityProb (finalStateClassical x)`. -/
theorem outputProbClassical_eq (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) (a : 𝒜) :
    alg.outputProbClassical x a = alg.finalMeas.densityProb (alg.finalStateClassical x) a := by
  rfl

/-- `outputProbPseudoClassical` equals `finalMeas.densityProb (finalStatePseudoClassical x)`. -/
theorem outputProbPseudoClassical_eq (alg : HybridAlgorithm n 𝒜) (x : Fin n → Bool) (a : 𝒜) :
    alg.outputProbPseudoClassical x a =
      alg.finalMeas.densityProb (alg.finalStatePseudoClassical x) a := by
  rfl

/-- `castMatrix` along `rfl` is the identity. -/
theorem castMatrix_rfl {n a : ℕ} (M : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    castMatrix (rfl : a = a) M = M := by
  rfl

/-- Composition of `castMatrix`. -/
theorem castMatrix_trans {n a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (M : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    castMatrix h2 (castMatrix h1 M) = castMatrix (h1.trans h2) M := by
  subst h1; subst h2; rfl

/-- `castMatrix` preserves multiplication. -/
theorem castMatrix_mul {n a b : ℕ} (h : a = b)
    (A B : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    castMatrix h (A * B) = castMatrix h A * castMatrix h B := by
  subst h; rfl

/-- `castMatrix` preserves conjugate transpose. -/
theorem castMatrix_conjTranspose {n a b : ℕ} (h : a = b)
    (A : Matrix (RegBasis n a) (RegBasis n a) ℂ) :
    castMatrix h Aᴴ = (castMatrix h A)ᴴ := by
  subst h; rfl

end HybridAlgorithm

end Papers.arxiv_2202_11443
