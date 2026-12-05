module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.MacWilliams

import Mathlib.Tactic.Ring

/-!
# Bell Projector, Two-Leg Insertion, and Operator Tensor Contraction

Formalizes the maximally entangled Bell state `|β⟩`, its rank-one projector `|β⟩⟨β|`, two-leg
splicing and lifting `B ⊗_{j,k} A`, and the Bell-state operator contraction `∧^{j,k}` from
Section 7 (`\label{section:networks}`, lines 894–905) of ChunJun Cao and Brad Lackey, *Quantum
weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms:

* **Bell state and projector**: `bellKet`, `bellKet_normSq`, `bellProj`, `bellProj_apply_eq_ite`,
  `isHermitian_bellProj`, `bellProj_trace`, `bellProj_mul_bellProj`,
  `trace_bellProj_mul_kronecker_conjTranspose`, `trace_bellProj_mul_kronecker`,
  `trace_bellProj_mul_bellProj_mul_conjTranspose`.
* **Two-leg splicing and operator lifting**: `twoLegsInsert`, `twoLegsInsertEquiv`,
  `twoLegsLift`, `multiOp_twoLegsInsert`, `multiOp_four_trace_twoLegsInsert`.
* **Bell-state leg contraction (`L896–905`)**: `wedgeKet`, `wedgeOp`, Hermiticity and rank-one
  reduction (`wedgeOp_rankOne_eq`), and the implicit partial-trace identity `trace_mul_wedgeOp`.

## Main declarations

* `Papers.«arxiv-2211.02756».bellKet`, `Papers.«arxiv-2211.02756».bellProj`,
  `Papers.«arxiv-2211.02756».trace_bellProj_mul_kronecker_conjTranspose`,
  `Papers.«arxiv-2211.02756».trace_bellProj_mul_bellProj_mul_conjTranspose`.
* `Papers.«arxiv-2211.02756».twoLegsInsert`, `Papers.«arxiv-2211.02756».twoLegsInsertEquiv`,
  `Papers.«arxiv-2211.02756».twoLegsLift`, `Papers.«arxiv-2211.02756».multiOp_twoLegsInsert`,
  `Papers.«arxiv-2211.02756».multiOp_four_trace_twoLegsInsert`.
* `Papers.«arxiv-2211.02756».wedgeKet`, `Papers.«arxiv-2211.02756».wedgeOp`,
  `Papers.«arxiv-2211.02756».wedgeOp_rankOne_eq`, `Papers.«arxiv-2211.02756».trace_mul_wedgeOp`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 7 (`\label{section:networks}`), lines 894–905.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Bell state, Bell projector, two-leg lift, and Bell contractions -/

section BellAndWedge

/-- Maximally entangled Bell ket `|β⟩ = (|α|)^{-1/2} ∑_{a : α} |a, a⟩` on `α × α`. -/
def bellKet (α : Type*) [Fintype α] [DecidableEq α] : (α × α) → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ else 0

/-- Definitional expansion of `bellKet`. -/
theorem bellKet_def (α : Type*) [Fintype α] [DecidableEq α] :
    bellKet α = fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ else 0 := by
  rfl

@[simp, grind =]
theorem bellKet_apply (α : Type*) [Fintype α] [DecidableEq α] (p : α × α) :
    bellKet α p = if p.1 = p.2 then ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ else 0 := by
  rfl

private lemma star_inv_sqrt_nat (q : ℕ) :
    star (((Real.sqrt q : ℂ))⁻¹) = ((Real.sqrt q : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

private lemma inv_sqrt_mul_star_inv_sqrt (q : ℕ) :
    ((Real.sqrt q : ℂ))⁻¹ * star (((Real.sqrt q : ℂ))⁻¹) = (q : ℂ)⁻¹ := by
  rw [star_inv_sqrt_nat, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]

/-- Normalization of `bellKet`: `∑ p, star (bellKet α p) * bellKet α p = 1` when `α` is
nonempty. -/
theorem bellKet_normSq (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    ∑ p : α × α, star (bellKet α p) * bellKet α p = 1 := by
  have hne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [bellKet_apply]
  have hrow (a : α) :
      (∑ b : α,
        star (if a = b then ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ else 0) *
          (if a = b then ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ else 0)) =
        (Fintype.card α : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [↓reduceIte]
    rw [mul_comm, inv_sqrt_mul_star_inv_sqrt]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- Rank-one Bell projector `|β⟩⟨β|` on `α × α`. -/
def bellProj (α : Type*) [Fintype α] [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q ↦ bellKet α p * star (bellKet α q)

/-- Definitional expansion of `bellProj`. -/
theorem bellProj_def (α : Type*) [Fintype α] [DecidableEq α] :
    bellProj α = Matrix.of fun p q ↦ bellKet α p * star (bellKet α q) := by
  rfl

@[simp, grind =]
theorem bellProj_apply (α : Type*) [Fintype α] [DecidableEq α] (p q : α × α) :
    bellProj α p q = bellKet α p * star (bellKet α q) := by
  rfl

/-- Explicit entrywise formula `bellProj α p q = if p.1 = p.2 ∧ q.1 = q.2 then |α|⁻¹ else 0`. -/
theorem bellProj_apply_eq_ite (α : Type*) [Fintype α] [DecidableEq α] (p q : α × α) :
    bellProj α p q = if p.1 = p.2 ∧ q.1 = q.2 then (Fintype.card α : ℂ)⁻¹ else 0 := by
  rw [bellProj_apply, bellKet_apply, bellKet_apply]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
  · simp only [hp, hq, ↓reduceIte, and_self]
    exact inv_sqrt_mul_star_inv_sqrt (Fintype.card α)
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- `bellProj α` is Hermitian. -/
theorem isHermitian_bellProj (α : Type*) [Fintype α] [DecidableEq α] :
    (bellProj α).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, bellProj_apply_eq_ite]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]

@[simp]
theorem bellProj_conjTranspose (α : Type*) [Fintype α] [DecidableEq α] :
    (bellProj α)ᴴ = bellProj α :=
  isHermitian_bellProj α

/-- Trace of the normalized Bell projector equals `1`. -/
@[simp]
theorem bellProj_trace (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (bellProj α).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, bellProj_apply]
  simpa [mul_comm] using bellKet_normSq α

/-- Idempotence of the normalized Bell projector: `|β⟩⟨β| * |β⟩⟨β| = |β⟩⟨β|`. -/
@[simp]
theorem bellProj_mul_bellProj (α : Type*) [Fintype α] [DecidableEq α] :
    bellProj α * bellProj α = bellProj α := by
  ext p q
  let : Nonempty α := ⟨p.1⟩
  simp only [Matrix.mul_apply, bellProj_apply]
  calc ∑ r : α × α, (bellKet α p * star (bellKet α r)) * (bellKet α r * star (bellKet α q))
      = (bellKet α p * star (bellKet α q)) * ∑ r : α × α, star (bellKet α r) * bellKet α r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = bellKet α p * star (bellKet α q) := by rw [bellKet_normSq α, mul_one]

/-- Trace of `bellProj α * (A ⊗ₖ B)ᴴ` equals `|α|⁻¹ * Tr(A.map star * Bᴴ)`. -/
theorem trace_bellProj_mul_kronecker_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    (bellProj α * (A ⊗ₖ B)ᴴ).trace = (Fintype.card α : ℂ)⁻¹ * (A.map star * Bᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellProj_apply_eq_ite]
  rw [Fintype.sum_prod_type]
  have hterm (j₁ : α) :
      (∑ j₂ : α, ∑ q : α × α,
        (if j₁ = j₂ ∧ q.1 = q.2 then (Fintype.card α : ℂ)⁻¹ else 0) * (A ⊗ₖ B)ᴴ q (j₁, j₂)) =
        ∑ k : α, (Fintype.card α : ℂ)⁻¹ * (A.map star j₁ k * Bᴴ k j₁) := by
    rw [Finset.sum_eq_single j₁
      (fun j₂ _ hj ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j₁) hj), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k
      (fun k₂ _ hk ↦ by simp [hk.symm]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, true_and, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.map_apply, star_mul']
  simp_rw [hterm, Finset.mul_sum]

/-- Trace of `bellProj α * (A ⊗ₖ B)` equals `|α|⁻¹ * Tr(Aᵀ * B)`. -/
theorem trace_bellProj_mul_kronecker {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) :
    (bellProj α * (A ⊗ₖ B)).trace = (Fintype.card α : ℂ)⁻¹ * (Aᵀ * B).trace := by
  have h := trace_bellProj_mul_kronecker_conjTranspose Aᴴ Bᴴ
  have hA : Aᴴ.map star = Aᵀ := by ext i j; simp
  have hB : Bᴴᴴ = B := Matrix.conjTranspose_conjTranspose B
  have hk : (Aᴴ ⊗ₖ Bᴴ)ᴴ = A ⊗ₖ B := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.conjTranspose_apply, star_mul']
  rw [hk, hA, hB] at h
  exact h

private lemma trace_bellProj_mul_matrix {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix (α × α) (α × α) ℂ) :
    (bellProj α * X).trace =
      ∑ q : α × α, ∑ r : α × α, star (bellKet α q) * X q r * bellKet α r := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Rank-one factorization of `Tr(|β⟩⟨β| X |β⟩⟨β| Yᴴ) = Tr(|β⟩⟨β| X) * Tr(|β⟩⟨β| Yᴴ)`. -/
theorem trace_bellProj_mul_bellProj_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Matrix (α × α) (α × α) ℂ) :
    (bellProj α * X * bellProj α * Yᴴ).trace =
      (bellProj α * X).trace * (bellProj α * Yᴴ).trace := by
  rw [trace_bellProj_mul_matrix X, trace_bellProj_mul_matrix Yᴴ, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bellProj_apply]
  have hterm (p s : α × α) :
      ((∑ r : α × α, (∑ q : α × α, (bellKet α p * star (bellKet α q)) * X q r) *
          (bellKet α r * star (bellKet α s))) * Yᴴ s p) =
        ∑ r : α × α, ∑ q : α × α,
          (star (bellKet α q) * X q r * bellKet α r) *
            (star (bellKet α s) * Yᴴ s p * bellKet α p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; arg 2; ext r; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Two-leg splice inserting `a` at `j` and `b` at `k` into `x : {s : σ // s ≠ j ∧ s ≠ k} → γ`. -/
def twoLegsInsert {σ γ : Type*} [DecidableEq σ] (j k : σ) (a b : γ)
    (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) : σ → γ :=
  fun s ↦ if hj : s = j then a else if hk : s = k then b else x ⟨s, hj, hk⟩

/-- Definitional expansion of `twoLegsInsert`. -/
theorem twoLegsInsert_def {σ γ : Type*} [DecidableEq σ] (j k : σ) (a b : γ)
    (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) :
    twoLegsInsert j k a b x =
      fun s ↦ if hj : s = j then a else if hk : s = k then b else x ⟨s, hj, hk⟩ := by
  rfl

@[simp, grind =]
theorem twoLegsInsert_fst {σ γ : Type*} [DecidableEq σ] (j k : σ) (a b : γ)
    (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) :
    twoLegsInsert j k a b x j = a := by
  simp [twoLegsInsert_def]

@[simp, grind =]
theorem twoLegsInsert_snd {σ γ : Type*} [DecidableEq σ] {j k : σ} (hjk : j ≠ k) (a b : γ)
    (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) :
    twoLegsInsert j k a b x k = b := by
  simp [twoLegsInsert_def, hjk.symm]

@[simp, grind =]
theorem twoLegsInsert_of_ne {σ γ : Type*} [DecidableEq σ] (j k : σ) {s : σ}
    (hs : s ≠ j ∧ s ≠ k) (a b : γ) (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) :
    twoLegsInsert j k a b x s = x ⟨s, hs⟩ := by
  simp [twoLegsInsert_def, hs.1, hs.2]

theorem twoLegsInsert_restrict {σ γ : Type*} [DecidableEq σ] (j k : σ) (a b : γ)
    (x : {s : σ // s ≠ j ∧ s ≠ k} → γ) :
    (fun s : {s : σ // s ≠ j ∧ s ≠ k} ↦ twoLegsInsert j k a b x s.1) = x :=
  funext fun s ↦ twoLegsInsert_of_ne j k s.2 a b x

/-- Canonical bijection `((γ × γ) × ({s : σ // s ≠ j ∧ s ≠ k} → γ)) ≃ (σ → γ)` for `j ≠ k`. -/
def twoLegsInsertEquiv {σ γ : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k) :
    ((γ × γ) × ({s : σ // s ≠ j ∧ s ≠ k} → γ)) ≃ (σ → γ) where
  toFun p := twoLegsInsert j k p.1.1 p.1.2 p.2
  invFun v := ((v j, v k), fun s ↦ v s.1)
  left_inv p := Prod.ext
    (Prod.ext (twoLegsInsert_fst j k p.1.1 p.1.2 p.2)
      (twoLegsInsert_snd hjk p.1.1 p.1.2 p.2))
    (twoLegsInsert_restrict j k p.1.1 p.1.2 p.2)
  right_inv v := by
    ext s
    by_cases hj : s = j
    · subst hj; simp
    · by_cases hk : s = k
      · subst hk; simp [hjk]
      · simp [hj, hk]

@[simp]
theorem twoLegsInsertEquiv_apply {σ γ : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (p : (γ × γ) × ({s : σ // s ≠ j ∧ s ≠ k} → γ)) :
    twoLegsInsertEquiv j k hjk p = twoLegsInsert j k p.1.1 p.1.2 p.2 := by
  rfl

@[simp]
theorem twoLegsInsertEquiv_symm_apply {σ γ : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (v : σ → γ) :
    (twoLegsInsertEquiv j k hjk).symm v = ((v j, v k), fun s ↦ v s.1) := by
  rfl

/-- Lifting an operator `B` on `(j, k)` and `A` on `{s // s ≠ j ∧ s ≠ k}` into `Matrix (σ → α)
(σ → α) ℂ` (`B ⊗_{j,k} A` in Section 7, line 904). -/
def twoLegsLift {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    Matrix (σ → α) (σ → α) ℂ :=
  (B ⊗ₖ A).reindex (twoLegsInsertEquiv j k hjk) (twoLegsInsertEquiv j k hjk)

/-- Definitional expansion of `twoLegsLift`. -/
theorem twoLegsLift_def {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    twoLegsLift j k hjk B A =
      (B ⊗ₖ A).reindex (twoLegsInsertEquiv j k hjk) (twoLegsInsertEquiv j k hjk) := by
  rfl

@[simp]
theorem twoLegsLift_apply {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ)
    (x y : σ → α) :
    twoLegsLift j k hjk B A x y =
      B (x j, x k) (y j, y k) * A (fun s ↦ x s.1) (fun s ↦ y s.1) := by
  rfl

/-- Evaluating `twoLegsLift` on `twoLegsInsert` arguments splits cleanly into `B` and `A`. -/
theorem twoLegsLift_twoLegsInsert {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ)
    (a₁ a₂ b₁ b₂ : α) (x' y' : {s : σ // s ≠ j ∧ s ≠ k} → α) :
    twoLegsLift j k hjk B A (twoLegsInsert j k a₁ a₂ x') (twoLegsInsert j k b₁ b₂ y') =
      B (a₁, a₂) (b₁, b₂) * A x' y' := by
  simp [twoLegsLift_apply, hjk, twoLegsInsert_restrict]

/-- Additivity of `twoLegsLift` in its first matrix argument. -/
theorem twoLegsLift_add_left {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B₁ B₂ : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    twoLegsLift j k hjk (B₁ + B₂) A = twoLegsLift j k hjk B₁ A + twoLegsLift j k hjk B₂ A := by
  ext x y; simp [twoLegsLift_apply, add_mul]

/-- Scalar compatibility of `twoLegsLift` in its first matrix argument. -/
theorem twoLegsLift_smul_left {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k) (c : ℂ)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    twoLegsLift j k hjk (c • B) A = c • twoLegsLift j k hjk B A := by
  ext x y; simp [twoLegsLift_apply, mul_assoc]

/-- Summation compatibility of `twoLegsLift` in its first matrix argument. -/
theorem twoLegsLift_sum_left {σ α τ : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (s : Finset τ) (B : τ → Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    twoLegsLift j k hjk (∑ t ∈ s, B t) A = ∑ t ∈ s, twoLegsLift j k hjk (B t) A := by
  ext x y; simp [twoLegsLift_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Conjugate transpose commutes with `twoLegsLift`. -/
theorem twoLegsLift_conjTranspose {σ α : Type*} [DecidableEq σ] (j k : σ) (hjk : j ≠ k)
    (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    (twoLegsLift j k hjk B A)ᴴ = twoLegsLift j k hjk Bᴴ Aᴴ := by
  ext x y; simp [twoLegsLift_apply, star_mul']

/-- Multiplication distributes across `twoLegsLift`. -/
theorem twoLegsLift_mul {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (j k : σ) (hjk : j ≠ k) (B₁ B₂ : Matrix (α × α) (α × α) ℂ)
    (A₁ A₂ : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    twoLegsLift j k hjk B₁ A₁ * twoLegsLift j k hjk B₂ A₂ =
      twoLegsLift j k hjk (B₁ * B₂) (A₁ * A₂) := by
  ext x y
  simp only [Matrix.mul_apply, twoLegsLift_apply]
  rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp only [twoLegsInsertEquiv_apply, twoLegsInsert_fst, twoLegsInsert_snd hjk,
    twoLegsInsert_restrict]
  have hsplit (p : α × α) (z : {s : σ // s ≠ j ∧ s ≠ k} → α) :
      (B₁ (x j, x k) p * A₁ (fun s ↦ x s.1) z) * (B₂ p (y j, y k) * A₂ z (fun s ↦ y s.1)) =
        (B₁ (x j, x k) p * B₂ p (y j, y k)) * (A₁ (fun s ↦ x s.1) z * A₂ z (fun s ↦ y s.1)) := by
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Trace of `twoLegsLift j k hjk B A` factors as `B.trace * A.trace`. -/
theorem twoLegsLift_trace {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (j k : σ) (hjk : j ≠ k) (B : Matrix (α × α) (α × α) ℂ)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ) :
    (twoLegsLift j k hjk B A).trace = B.trace * A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [twoLegsInsertEquiv_apply, twoLegsLift_twoLegsInsert]
  rw [Finset.sum_mul_sum]

/-- Multi-site operator product at `twoLegsInsert j k e₁ e₂ v` equals `twoLegsLift` of
`op e₁ ⊗ₖ op e₂` and `multiOp op v`. -/
theorem multiOp_twoLegsInsert {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    (op : ι → Matrix α α ℂ) {j k : σ} (hjk : j ≠ k) (e₁ e₂ : ι)
    (v : {s : σ // s ≠ j ∧ s ≠ k} → ι) :
    multiOp op (twoLegsInsert j k e₁ e₂ v) =
      twoLegsLift j k hjk (op e₁ ⊗ₖ op e₂) (multiOp op v) := by
  ext x y
  simp only [multiOp_apply, twoLegsLift_apply, Matrix.kronecker_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  simp only [twoLegsInsert_fst, twoLegsInsert_snd hjk, mul_assoc]
  congr 2
  refine Finset.prod_bij
    (fun s hs ↦
      ⟨s, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2.2, Finset.mem_erase.mpr ⟨s.2.1, Finset.mem_univ _⟩⟩,
      rfl⟩)
    (fun s hs ↦ by
      rw [twoLegsInsert_of_ne j k
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1⟩])

/-- Factorization of a four-fold `multiOp` trace along `twoLegsInsert j k`. -/
theorem multiOp_four_trace_twoLegsInsert {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (op : ι → Matrix α α ℂ) {j k : σ} (hjk : j ≠ k) (g₁ g₂ a₁ a₂ g'₁ g'₂ a'₁ a'₂ : ι)
    (f0 e0 f1 e1 : {s : σ // s ≠ j ∧ s ≠ k} → ι) :
    ((multiOp op (twoLegsInsert j k g₁ g₂ f0))ᴴ *
        multiOp op (twoLegsInsert j k a₁ a₂ e0) *
        multiOp op (twoLegsInsert j k g'₁ g'₂ f1) *
        (multiOp op (twoLegsInsert j k a'₁ a'₂ e1))ᴴ).trace =
      ((op g₁ ⊗ₖ op g₂)ᴴ * (op a₁ ⊗ₖ op a₂) *
          (op g'₁ ⊗ₖ op g'₂) * (op a'₁ ⊗ₖ op a'₂)ᴴ).trace *
        ((multiOp op f0)ᴴ * multiOp op e0 * multiOp op f1 * (multiOp op e1)ᴴ).trace := by
  rw [multiOp_twoLegsInsert op hjk g₁ g₂ f0, multiOp_twoLegsInsert op hjk a₁ a₂ e0,
    multiOp_twoLegsInsert op hjk g'₁ g'₂ f1, multiOp_twoLegsInsert op hjk a'₁ a'₂ e1,
    twoLegsLift_conjTranspose, twoLegsLift_conjTranspose, twoLegsLift_mul, twoLegsLift_mul,
    twoLegsLift_mul, twoLegsLift_trace]

/-- Bell-state leg contraction `∧^{j,k} |ψ⟩ = (⟨β|_{j,k} ⊗ I) |ψ⟩` (`L896–901`). -/
def wedgeKet {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (ψ : (σ → α) → ℂ) : ({s : σ // s ≠ j ∧ s ≠ k} → α) → ℂ :=
  fun x ↦ ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ * ∑ a : α, ψ (twoLegsInsert j k a a x)

/-- Definitional expansion of `wedgeKet`. -/
theorem wedgeKet_def {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (ψ : (σ → α) → ℂ) :
    wedgeKet j k ψ =
      fun x ↦ ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ * ∑ a : α, ψ (twoLegsInsert j k a a x) := by
  rfl

@[simp]
theorem wedgeKet_apply {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (ψ : (σ → α) → ℂ) (x : {s : σ // s ≠ j ∧ s ≠ k} → α) :
    wedgeKet j k ψ x =
      ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ * ∑ a : α, ψ (twoLegsInsert j k a a x) := by
  rfl

/-- Operator Bell contraction `∧^{j,k} M` on `{s : σ // s ≠ j ∧ s ≠ k} → α`, obtained by
partially tracing `(|β⟩⟨β| ⊗_{j,k} I) M` (`L903–905`). -/
def wedgeOp {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (M : Matrix (σ → α) (σ → α) ℂ) :
    Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ :=
  Matrix.of fun x y ↦
    (Fintype.card α : ℂ)⁻¹ *
      ∑ a : α, ∑ b : α, M (twoLegsInsert j k a a x) (twoLegsInsert j k b b y)

/-- Definitional expansion of `wedgeOp`. -/
theorem wedgeOp_def {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (M : Matrix (σ → α) (σ → α) ℂ) :
    wedgeOp j k M = Matrix.of fun x y ↦
      (Fintype.card α : ℂ)⁻¹ *
        ∑ a : α, ∑ b : α, M (twoLegsInsert j k a a x) (twoLegsInsert j k b b y) := by
  rfl

@[simp]
theorem wedgeOp_apply {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (M : Matrix (σ → α) (σ → α) ℂ) (x y : {s : σ // s ≠ j ∧ s ≠ k} → α) :
    wedgeOp j k M x y =
      (Fintype.card α : ℂ)⁻¹ *
        ∑ a : α, ∑ b : α, M (twoLegsInsert j k a a x) (twoLegsInsert j k b b y) := by
  rfl

/-- Additivity of `wedgeOp`. -/
theorem wedgeOp_add {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    wedgeOp j k (M₁ + M₂) = wedgeOp j k M₁ + wedgeOp j k M₂ := by
  ext x y; simp [wedgeOp_apply, Finset.sum_add_distrib, mul_add]

/-- Scalar compatibility of `wedgeOp`. -/
theorem wedgeOp_smul {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (c : ℂ) (M : Matrix (σ → α) (σ → α) ℂ) :
    wedgeOp j k (c • M) = c • wedgeOp j k M := by
  ext x y; simp only [wedgeOp_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Conjugate transpose commutes with `wedgeOp`. -/
theorem wedgeOp_conjTranspose {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (M : Matrix (σ → α) (σ → α) ℂ) :
    (wedgeOp j k M)ᴴ = wedgeOp j k Mᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, wedgeOp_apply, star_mul', star_inv₀, star_natCast,
    star_sum]
  rw [Finset.sum_comm]

/-- `wedgeOp j k` preserves Hermiticity (`L903`). -/
theorem isHermitian_wedgeOp {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) {M : Matrix (σ → α) (σ → α) ℂ} (hM : M.IsHermitian) :
    (wedgeOp j k M).IsHermitian := by
  change (wedgeOp j k M)ᴴ = wedgeOp j k M
  rw [wedgeOp_conjTranspose, hM]

/-- Bell contraction of a rank-one projector `|ψ⟩⟨ψ|` equals `|∧^{j,k} ψ⟩⟨∧^{j,k} ψ|`
(`L900–904`). -/
theorem wedgeOp_rankOne_eq {σ α : Type*} [DecidableEq σ] [Fintype α]
    (j k : σ) (ψ : (σ → α) → ℂ) :
    wedgeOp j k (Matrix.of fun x y ↦ ψ x * star (ψ y)) =
      Matrix.of fun x y ↦ wedgeKet j k ψ x * star (wedgeKet j k ψ y) := by
  ext x y
  simp only [wedgeOp_apply, Matrix.of_apply, wedgeKet_apply, star_mul', star_sum,
    star_inv_sqrt_nat]
  calc (Fintype.card α : ℂ)⁻¹ *
        ∑ a : α, ∑ b : α, ψ (twoLegsInsert j k a a x) * star (ψ (twoLegsInsert j k b b y))
      = (((Real.sqrt (Fintype.card α) : ℂ))⁻¹ *
          star (((Real.sqrt (Fintype.card α) : ℂ))⁻¹)) *
        ((∑ a : α, ψ (twoLegsInsert j k a a x)) *
          (∑ b : α, star (ψ (twoLegsInsert j k b b y)))) := by
        rw [inv_sqrt_mul_star_inv_sqrt, Finset.sum_mul_sum]
    _ = ((Real.sqrt (Fintype.card α) : ℂ))⁻¹ * (∑ a : α, ψ (twoLegsInsert j k a a x)) *
          (((Real.sqrt (Fintype.card α) : ℂ))⁻¹ *
            ∑ b : α, star (ψ (twoLegsInsert j k b b y))) := by
        rw [star_inv_sqrt_nat]; ring

/-- Implicit defining equation (`L904–905`) for `wedgeOp`:
`Tr(A * ∧^{j,k} M) = Tr((|β⟩⟨β| ⊗_{j,k} A) * M)` for every `A` and `M` with `j ≠ k`. -/
theorem trace_mul_wedgeOp {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (j k : σ) (hjk : j ≠ k)
    (A : Matrix ({s : σ // s ≠ j ∧ s ≠ k} → α) ({s : σ // s ≠ j ∧ s ≠ k} → α) ℂ)
    (M : Matrix (σ → α) (σ → α) ℂ) :
    (A * wedgeOp j k M).trace = (twoLegsLift j k hjk (bellProj α) A * M).trace := by
  symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, wedgeOp_apply]
  rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext p; arg 2; ext x
    rw [← Fintype.sum_equiv (twoLegsInsertEquiv j k hjk) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp only [twoLegsInsertEquiv_apply, twoLegsLift_twoLegsInsert, bellProj_apply_eq_ite]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; intro x
    arg 2; intro p; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; intro x; rw [Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hreduce :
      (∑ b₁ : α, ∑ b₂ : α, ∑ a₁ : α, ∑ a₂ : α,
        (if b₁ = b₂ ∧ a₁ = a₂ then (Fintype.card α : ℂ)⁻¹ else 0) * A x y *
          M (twoLegsInsert j k a₁ a₂ y) (twoLegsInsert j k b₁ b₂ x)) =
        ∑ b : α, ∑ a : α, (Fintype.card α : ℂ)⁻¹ * A x y *
          M (twoLegsInsert j k a a y) (twoLegsInsert j k b b x) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b
      (fun b₂ _ hb ↦ Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ by
        simp [hb.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun a₂ _ ha ↦ by simp [ha.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp
  rw [hreduce, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Trace of `wedgeOp j k M` equals `Tr((|β⟩⟨β| ⊗_{j,k} 1) * M)`. -/
theorem trace_wedgeOp {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (j k : σ) (hjk : j ≠ k) (M : Matrix (σ → α) (σ → α) ℂ) :
    (wedgeOp j k M).trace = (twoLegsLift j k hjk (bellProj α) 1 * M).trace := by
  simpa using trace_mul_wedgeOp j k hjk 1 M

end BellAndWedge

end Papers.arxiv_2211_02756
