module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16439.Defs
public import PaperLib.Combinatorics.HadamardMatrix.CrnkovicRegular

/-!
# Regular Hadamard Matrices, Bush-Type Constructions, and Kronecker Products

This module formalizes Section 3.2 (lines 332–374) of Shi et al., "Self-dual Hadamard bent
sequences" (`arXiv:2203.16439v1`), on top of `Papers.arxiv_2203_16439.Defs` and
`PaperLib.Combinatorics.HadamardMatrix.CrnkovicRegular`:

1. **Proposition 4 (`propFour_*`)**: For every regular Hadamard matrix `H` of order `4 * u ^ 2`
   and positive line sum `σ = 2 * u`, the all-ones vector is a self-dual bent sequence for `H`,
   whereas for negative line sum `σ = -2 * u` (`u > 0`) it is bent but not self-dual.
2. **Corollary 2 (`coroTwo_*`)**: Applying Crnković's regular Hadamard construction when `p` and
   `2 * p - 1` are prime powers with `p % 4 = 3` produces regular Hadamard matrices and self-dual
   bent sequences of length `4 * p ^ 2`, including lengths `36` (`p = 3`) and `196` (`p = 7`).
3. **Proposition 5 (`propFive_*`)**: Any Bush-type Hadamard matrix of order `4 * u ^ 2` admits
   the `2 ^ (2 * u)` block-constant sign vectors `(±j, ..., ±j)` as self-dual bent sequences,
   giving `2 ^ (2 * u) ≤ Nat.card (selfDualBentSet H)`.
4. **Conjecture 1 (`conjectureOne_of_kharaghani`, `selfDualBentConjecture_iff_even_isSquare`)**:
   Equivalence between `Matrix.SelfDualBentConjecture` and existence of a self-dual bent
   sequence for every even perfect square order `v > 0`, and implication from
   `Matrix.KharaghaniBushConjecture`.
5. **Proposition 6 & Kronecker constructions (`vecKronecker`, `propSix_*`)**: Self-dual bent
   closure under Kronecker product and unconditional existence of self-dual Hadamard bent
   sequences at orders `4`, `16`, `36`, `64 = 4 * 16`, `144 = 4 * 36`, and `196`.

## Verification

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Kronecker Matrix

section PropositionFour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Proposition 4**: If `H` is a regular real Hadamard matrix with line sum `2 * u`, then the
all-ones vector `fun _ ↦ 1` is a self-dual bent sequence for `H`. -/
theorem propFour_regularHadamard_const_one_selfDualBent {H : Matrix n n ℝ} {u : ℕ}
    (hH : H.IsRegularHadamard (2 * (u : ℝ))) :
    H.IsSelfDualBentSeq (fun _ : n ↦ 1) :=
  hH.isSelfDualBentSeq_const_one_two_mul

/-- **Proposition 4 (explicit order `4 * u ^ 2`)**: A regular real Hadamard matrix of order
`4 * u ^ 2` and line sum `2 * u` has `fun _ ↦ 1` as a self-dual bent sequence. -/
theorem propFour_regularHadamard_const_one_selfDualBent_of_card {u : ℕ}
    (hcard : Fintype.card n = 4 * u ^ 2) {H : Matrix n n ℝ}
    (hH : H.IsRegularHadamard (2 * (u : ℝ))) :
    H.IsSelfDualBentSeq (fun _ : n ↦ 1) := by
  rw [Matrix.isSelfDualBentSeq_iff_mulVec]
  refine ⟨hH.isHadamard, Discrepancy.isSignVector_const_one n, ?_⟩
  rw [hH.mulVec_const_one, hcard]
  push_cast
  rw [show (4 : ℝ) * (u : ℝ) ^ 2 = (2 * (u : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Membership formulation of Proposition 4: `(fun _ : n ↦ (1 : ℝ)) ∈ selfDualBentSet H`. -/
theorem propFour_const_one_mem_selfDualBentSet {H : Matrix n n ℝ} {u : ℕ}
    (hH : H.IsRegularHadamard (2 * (u : ℝ))) :
    (fun _ : n ↦ (1 : ℝ)) ∈ selfDualBentSet H :=
  mem_selfDualBentSet.mpr (propFour_regularHadamard_const_one_selfDualBent hH)

/-- If `H` is a regular real Hadamard matrix with negative line sum `-2 * u`, the all-ones vector
is still a bent sequence for `H`. -/
theorem propFour_regularHadamard_neg_lineSum_isBent_const_one {H : Matrix n n ℝ} {u : ℕ}
    (hH : H.IsRegularHadamard (-2 * (u : ℝ))) :
    H.IsBentSeq (fun _ : n ↦ 1) :=
  hH.isBentSeq_const_one

/-- Sharpness of the positive-line-sum hypothesis in Proposition 4: for `u > 0` and nonempty
`n`, a regular Hadamard matrix with line sum `-2 * u` does not admit `fun _ ↦ 1` as a self-dual
bent sequence. -/
theorem propFour_regularHadamard_neg_lineSum_not_selfDualBent_const_one [Nonempty n]
    {H : Matrix n n ℝ} {u : ℕ} (hu : 0 < u) (hH : H.IsRegularHadamard (-2 * (u : ℝ))) :
    ¬ H.IsSelfDualBentSeq (fun _ : n ↦ 1) := by
  intro hsd
  have hcard_sq : (Fintype.card n : ℝ) = (-2 * (u : ℝ)) ^ 2 := hH.card_eq_sq
  have hsqrt : Real.sqrt (Fintype.card n : ℝ) = 2 * (u : ℝ) := by
    rw [hcard_sq, show (-2 * (u : ℝ)) ^ 2 = (2 * (u : ℝ)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hmv := congrFun ((Matrix.isSelfDualBentSeq_iff_mulVec.mp hsd).2.2) i₀
  rw [hH.mulVec_const_one, hsqrt] at hmv
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hmv
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  linarith

end PropositionFour

section CorollaryTwo

/-- **Crnković family self-dual bent sequence**: for finite fields `Fp` and `Fq` with
`|Fp| % 4 = 3` and `|Fq| = 2 * |Fp| - 1`, the all-ones vector is a self-dual bent sequence for
`Matrix.crnkovicHadamard Fp Fq`. -/
theorem coroTwo_crnkovicHadamard_selfDualBent_const_one (Fp Fq : Type*)
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    (Matrix.crnkovicHadamard Fp Fq).IsSelfDualBentSeq (fun _ ↦ 1) :=
  propFour_regularHadamard_const_one_selfDualBent
    (Matrix.isRegularHadamard_crnkovicHadamard Fp Fq hp hq)

/-- **Corollary 2**: If `p` and `2 * p - 1` are prime powers with `p % 4 = 3`, there exist a
regular Hadamard matrix `H` of order `4 * p ^ 2` with line sum `2 * p` and a self-dual bent
sequence `X` for `H`. -/
theorem coroTwo_exists_selfDualBent_four_mul_sq {p : ℕ}
    (hp_pp : IsPrimePow p) (hq_pp : IsPrimePow (2 * p - 1)) (hp_mod : p % 4 = 3) :
    ∃ (H : Matrix (Fin (4 * p ^ 2)) (Fin (4 * p ^ 2)) ℝ) (X : Fin (4 * p ^ 2) → ℝ),
      H.IsRegularHadamard (2 * (p : ℝ)) ∧ H.IsSelfDualBentSeq X := by
  obtain ⟨H, hH⟩ := Matrix.exists_isRegularHadamard_four_mul_sq_of_isPrimePow hp_pp hq_pp hp_mod
  exact ⟨H, fun _ ↦ 1, hH, propFour_regularHadamard_const_one_selfDualBent hH⟩

/-- **Corollary 2 (existential form)**: If `p` and `2 * p - 1` are prime powers with `p % 4 = 3`,
there exists a self-dual Hadamard bent sequence of length `4 * p ^ 2`. -/
theorem coroTwo_exists_selfDualBentSeq_four_mul_sq {p : ℕ}
    (hp_pp : IsPrimePow p) (hq_pp : IsPrimePow (2 * p - 1)) (hp_mod : p % 4 = 3) :
    ∃ (H : Matrix (Fin (4 * p ^ 2)) (Fin (4 * p ^ 2)) ℝ) (X : Fin (4 * p ^ 2) → ℝ),
      H.IsSelfDualBentSeq X := by
  obtain ⟨H, X, _, hsd⟩ := coroTwo_exists_selfDualBent_four_mul_sq hp_pp hq_pp hp_mod
  exact ⟨H, X, hsd⟩

/-- **Corollary 2 (`p = 3`, length `36`)**: There exists a self-dual Hadamard bent sequence of
length `36`. -/
theorem coroTwo_exists_selfDualBent_thirtySix :
    ∃ (H : Matrix (Fin 36) (Fin 36) ℝ) (X : Fin 36 → ℝ), H.IsSelfDualBentSeq X := by
  have hp3 : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have hq5 : IsPrimePow (2 * 3 - 1) := Nat.prime_five.isPrimePow
  simpa [show 4 * 3 ^ 2 = 36 by decide] using
    coroTwo_exists_selfDualBentSeq_four_mul_sq hp3 hq5 rfl

/-- **Corollary 2 (`p = 7`, length `196`)**: There exists a self-dual Hadamard bent sequence of
length `196`. -/
theorem coroTwo_exists_selfDualBent_oneHundredNinetySix :
    ∃ (H : Matrix (Fin 196) (Fin 196) ℝ) (X : Fin 196 → ℝ), H.IsSelfDualBentSeq X := by
  have hp7 : IsPrimePow 7 := (by decide : Nat.Prime 7).isPrimePow
  have hq13 : IsPrimePow (2 * 7 - 1) := (by decide : Nat.Prime 13).isPrimePow
  simpa [show 4 * 7 ^ 2 = 196 by decide] using
    coroTwo_exists_selfDualBentSeq_four_mul_sq hp7 hq13 rfl

end CorollaryTwo

section PropositionFive

/-- **Proposition 5 (block-constant family)**: If `H` is a Bush-type Hadamard matrix of order
`4 * u ^ 2` and `ε : Fin (2 * u) → ℝ` is any `±1` sign vector, then `(i, r) ↦ ε i` is a
self-dual bent sequence for `H`. -/
theorem propFive_bushType_blockConst_selfDualBent {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) (ε : Fin (2 * u) → ℝ) (hε : Discrepancy.IsSignVector ε) :
    H.IsSelfDualBentSeq (fun p : Fin (2 * u) × Fin (2 * u) ↦ ε p.1) :=
  hH.isSelfDualBentSeq_blockConst ε hε

/-- Set-membership form of Proposition 5: every block-constant sign vector `(i, r) ↦ ε i` lies
in `selfDualBentSet H`. -/
theorem propFive_bushType_blockConst_mem_selfDualBentSet {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) (ε : Fin (2 * u) → ℝ) (hε : Discrepancy.IsSignVector ε) :
    (fun p : Fin (2 * u) × Fin (2 * u) ↦ ε p.1) ∈ selfDualBentSet H :=
  mem_selfDualBentSet.mpr (propFive_bushType_blockConst_selfDualBent hH ε hε)

/-- **Proposition 5 (subtype cardinality bound)**: Every Bush-type Hadamard matrix of order
`4 * u ^ 2` has at least `2 ^ (2 * u)` self-dual bent sequences. -/
theorem propFive_bushType_card_selfDualBent_subtype {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) :
    2 ^ (2 * u) ≤ Nat.card {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} :=
  hH.two_pow_le_card_selfDualBentSeq

/-- **Proposition 5 (`selfDualBentSet` cardinality bound)**: Every Bush-type Hadamard matrix of
order `4 * u ^ 2` satisfies `2 ^ (2 * u) ≤ Nat.card (selfDualBentSet H)`. -/
theorem propFive_bushType_card_selfDualBent {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) :
    2 ^ (2 * u) ≤ Nat.card (selfDualBentSet H) := by
  have heq : {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} ≃
      selfDualBentSet H :=
    ⟨fun X ↦ ⟨X.1, mem_selfDualBentSet.mpr X.2⟩,
     fun X ↦ ⟨X.1, mem_selfDualBentSet.mp X.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr heq]
  exact hH.two_pow_le_card_selfDualBentSeq

/-- **Proposition 5 (reindexed to `Fin (4 * u ^ 2)`)**: Reindexing a Bush-type Hadamard matrix
to `Fin (4 * u ^ 2)` preserves the `2 ^ (2 * u)` lower bound on self-dual bent sequences. -/
theorem propFive_bushType_fin_card_selfDualBent {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) :
    let e : Fin (2 * u) × Fin (2 * u) ≃ Fin (4 * u ^ 2) :=
      (@finProdFinEquiv (2 * u) (2 * u)).trans
        (finCongr (by ring : 2 * u * (2 * u) = 4 * u ^ 2))
    2 ^ (2 * u) ≤ Nat.card (selfDualBentSet (Matrix.reindex e e H)) := by
  intro e
  let φ : {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} →
      (selfDualBentSet (Matrix.reindex e e H)) :=
    fun X ↦ ⟨X.1 ∘ e.symm, mem_selfDualBentSet.mpr (X.2.reindex e)⟩
  have hinj : Function.Injective φ := fun X Y hXY ↦ Subtype.ext <| funext fun p ↦ by
    have hp := congrFun (congrArg (fun Z : selfDualBentSet (Matrix.reindex e e H) ↦ Z.1) hXY)
      (e p)
    simpa [φ] using hp
  have hfin : Finite (selfDualBentSet (Matrix.reindex e e H)) := by
    have hfin_sv := Discrepancy.finite_signVec (n := Fin (4 * u ^ 2))
    exact Finite.of_injective
      (fun X : selfDualBentSet (Matrix.reindex e e H) ↦
        (⟨X.1, (mem_selfDualBentSet.mp X.2).isSignVector⟩ :
          Discrepancy.SignVec (Fin (4 * u ^ 2))))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Discrepancy.SignVec _ ↦ p.1) h)
  exact (propFive_bushType_card_selfDualBent_subtype hH).trans
    (Nat.card_le_card_of_injective φ hinj)

end PropositionFive

section ConjectureOne

private lemma empty_fin_zero_selfDualBent :
    ∃ (H : Matrix (Fin 0) (Fin 0) ℝ) (X : Fin 0 → ℝ), H.IsSelfDualBentSeq X := by
  refine ⟨Matrix.of (fun i _ ↦ i.elim0), fun _ ↦ 1, ?_⟩
  rw [Matrix.isSelfDualBentSeq_iff_mulVec]
  refine ⟨⟨fun i _ ↦ i.elim0, ?_, ?_⟩, Discrepancy.isSignVector_const_one _, ?_⟩
  · ext i _; exact i.elim0
  · ext i _; exact i.elim0
  · ext i; exact i.elim0

/-- **Conjecture 1 equivalence (positive orders)**: `Matrix.SelfDualBentConjecture` holds if and
only if for every positive even perfect square `v`, there exist a Hadamard matrix `H` of order
`v` and a self-dual bent sequence `X` for `H`. -/
theorem selfDualBentConjecture_iff_even_isSquare :
    Matrix.SelfDualBentConjecture ↔
      ∀ v : ℕ, 0 < v → Even v → IsSquare v →
        ∃ (H : Matrix (Fin v) (Fin v) ℝ) (X : Fin v → ℝ), H.IsSelfDualBentSeq X := by
  rw [Matrix.selfDualBentConjecture_iff]
  constructor
  · intro h v hvpos hveven ⟨r, hr⟩
    have hr2 : v = r ^ 2 := by simpa [sq] using hr
    have h2 : 2 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      (hr2 ▸ even_iff_two_dvd.mp hveven)
    obtain ⟨u, rfl⟩ := h2
    have hu : 0 < u := by
      by_contra hu0
      have : u = 0 := Nat.eq_zero_of_not_pos hu0
      subst this
      omega
    have hv : v = 4 * u ^ 2 := by rw [hr2]; ring
    subst hv
    exact h u hu
  · intro h u hu
    exact h (4 * u ^ 2) (by positivity) ⟨2 * u ^ 2, by ring⟩ ⟨2 * u, by ring⟩

/-- **Conjecture 1 equivalence (all even squares)**: `Matrix.SelfDualBentConjecture` is also
equivalent to existence at all even perfect squares `v : ℕ` (the `v = 0` case holds vacuously). -/
theorem selfDualBentConjecture_iff_even_isSquare_all :
    Matrix.SelfDualBentConjecture ↔
      ∀ v : ℕ, Even v → IsSquare v →
        ∃ (H : Matrix (Fin v) (Fin v) ℝ) (X : Fin v → ℝ), H.IsSelfDualBentSeq X := by
  rw [selfDualBentConjecture_iff_even_isSquare]
  refine ⟨fun h v heven hsq ↦ ?_, fun h v _ heven hsq ↦ h v heven hsq⟩
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · exact empty_fin_zero_selfDualBent
  · exact h v hvpos heven hsq

/-- **Kharaghani conjecture implies Conjecture 1**: `Matrix.KharaghaniBushConjecture` implies
`Matrix.SelfDualBentConjecture`. -/
theorem conjectureOne_of_kharaghani :
    Matrix.KharaghaniBushConjecture → Matrix.SelfDualBentConjecture :=
  Matrix.selfDualBentConjecture_of_kharaghaniBushConjecture

/-- **Kharaghani conjecture implies even-square self-dual bent existence**: explicit form of
Conjecture 1 conditional on `Matrix.KharaghaniBushConjecture`. -/
theorem conjectureOne_even_isSquare_of_kharaghani (hKB : Matrix.KharaghaniBushConjecture) :
    ∀ v : ℕ, 0 < v → Even v → IsSquare v →
      ∃ (H : Matrix (Fin v) (Fin v) ℝ) (X : Fin v → ℝ), H.IsSelfDualBentSeq X :=
  selfDualBentConjecture_iff_even_isSquare.mp (conjectureOne_of_kharaghani hKB)

end ConjectureOne

section PropositionSixAndKronecker

/-- The Kronecker product `X ⊗ Y` of two real sequences `X : m → ℝ` and `Y : n → ℝ`, given by
`(i, j) ↦ X i * Y j`. -/
def vecKronecker {m n : Type*} (X : m → ℝ) (Y : n → ℝ) : m × n → ℝ :=
  fun p ↦ X p.1 * Y p.2

/-- Definitional unfolding of `vecKronecker`. -/
theorem vecKronecker_def {m n : Type*} (X : m → ℝ) (Y : n → ℝ) :
    vecKronecker X Y = fun p ↦ X p.1 * Y p.2 := by
  rfl

/-- Coordinatewise evaluation of `vecKronecker`. -/
@[simp, grind =]
theorem vecKronecker_apply {m n : Type*} (X : m → ℝ) (Y : n → ℝ) (i : m) (j : n) :
    vecKronecker X Y (i, j) = X i * Y j := by
  rfl

/-- The Kronecker product of two sign vectors is a sign vector. -/
theorem isSignVector_vecKronecker {m n : Type*} {X : m → ℝ} {Y : n → ℝ}
    (hX : Discrepancy.IsSignVector X) (hY : Discrepancy.IsSignVector Y) :
    Discrepancy.IsSignVector (vecKronecker X Y) :=
  (hX.comp Prod.fst).mul (hY.comp Prod.snd)

/-- **Proposition 6**: If `X` and `Y` are self-dual bent sequences for `U` and `V` respectively,
then `vecKronecker X Y` is a self-dual bent sequence for `U ⊗ₖ V`. -/
theorem propSix_kronecker_selfDualBent {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    {X : m → ℝ} {Y : n → ℝ} (hU : U.IsSelfDualBentSeq X) (hV : V.IsSelfDualBentSeq Y) :
    (U ⊗ₖ V).IsSelfDualBentSeq (vecKronecker X Y) :=
  Matrix.isSelfDualBentSeq_kronecker hU hV

/-- Set-membership form of Proposition 6. -/
theorem propSix_kronecker_mem_selfDualBentSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    {X : m → ℝ} {Y : n → ℝ} (hU : U.IsSelfDualBentSeq X) (hV : V.IsSelfDualBentSeq Y) :
    vecKronecker X Y ∈ selfDualBentSet (U ⊗ₖ V) :=
  mem_selfDualBentSet.mpr (propSix_kronecker_selfDualBent hU hV)

/-- **Proposition 6 (reindexed to `Fin (v * w)`)**: Reindexing `U ⊗ₖ V` and `vecKronecker X Y`
along `finProdFinEquiv : Fin v × Fin w ≃ Fin (v * w)` produces a self-dual bent sequence of
length `v * w`. -/
theorem propSix_kronecker_fin_selfDualBent {v w : ℕ}
    {U : Matrix (Fin v) (Fin v) ℝ} {V : Matrix (Fin w) (Fin w) ℝ}
    {X : Fin v → ℝ} {Y : Fin w → ℝ}
    (hU : U.IsSelfDualBentSeq X) (hV : V.IsSelfDualBentSeq Y) :
    ((U ⊗ₖ V).reindex finProdFinEquiv finProdFinEquiv).IsSelfDualBentSeq
      (vecKronecker X Y ∘ finProdFinEquiv.symm) :=
  (propSix_kronecker_selfDualBent hU hV).reindex finProdFinEquiv

/-- Existential closure under products: if self-dual Hadamard bent sequences exist in lengths `v`
and `w`, then one exists in length `v * w`. -/
theorem propSix_exists_selfDualBent_mul {v w : ℕ}
    (hv : ∃ (U : Matrix (Fin v) (Fin v) ℝ) (X : Fin v → ℝ), U.IsSelfDualBentSeq X)
    (hw : ∃ (V : Matrix (Fin w) (Fin w) ℝ) (Y : Fin w → ℝ), V.IsSelfDualBentSeq Y) :
    ∃ (H : Matrix (Fin (v * w)) (Fin (v * w)) ℝ) (Z : Fin (v * w) → ℝ),
      H.IsSelfDualBentSeq Z := by
  obtain ⟨U, X, hU⟩ := hv
  obtain ⟨V, Y, hV⟩ := hw
  exact ⟨(U ⊗ₖ V).reindex finProdFinEquiv finProdFinEquiv,
    vecKronecker X Y ∘ finProdFinEquiv.symm, propSix_kronecker_fin_selfDualBent hU hV⟩

/-- Unconditional existence of a self-dual Hadamard bent sequence of length `4`. -/
theorem exists_selfDualBent_four :
    ∃ (H : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ), H.IsSelfDualBentSeq X :=
  ⟨Matrix.hadamardFourRegular, fun _ ↦ 1, Matrix.isSelfDualBentSeq_hadamardFourRegular_const_one⟩

/-- Unconditional existence of a self-dual Hadamard bent sequence of length `16`. -/
theorem exists_selfDualBent_sixteen :
    ∃ (H : Matrix (Fin 16) (Fin 16) ℝ) (X : Fin 16 → ℝ), H.IsSelfDualBentSeq X :=
  ⟨Matrix.hadamardSixteenRegular, fun _ ↦ 1,
    Matrix.isSelfDualBentSeq_hadamardSixteenRegular_const_one⟩

/-- Unconditional existence of a self-dual Hadamard bent sequence of length `64 = 4 * 16`. -/
theorem exists_selfDualBent_sixtyFour :
    ∃ (H : Matrix (Fin 64) (Fin 64) ℝ) (X : Fin 64 → ℝ), H.IsSelfDualBentSeq X :=
  propSix_exists_selfDualBent_mul exists_selfDualBent_four exists_selfDualBent_sixteen

/-- Unconditional existence of a self-dual Hadamard bent sequence of length `144 = 4 * 36`. -/
theorem exists_selfDualBent_oneHundredFortyFour :
    ∃ (H : Matrix (Fin 144) (Fin 144) ℝ) (X : Fin 144 → ℝ), H.IsSelfDualBentSeq X :=
  propSix_exists_selfDualBent_mul exists_selfDualBent_four coroTwo_exists_selfDualBent_thirtySix

/-- Summary of unconditionally verified small even-square orders `{4, 16, 36, 64, 144, 196}` in
Section 3.2. -/
theorem exists_selfDualBent_verified_orders :
    ∀ v ∈ ({4, 16, 36, 64, 144, 196} : Finset ℕ),
      ∃ (H : Matrix (Fin v) (Fin v) ℝ) (X : Fin v → ℝ), H.IsSelfDualBentSeq X := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_selfDualBent_four
  · exact exists_selfDualBent_sixteen
  · exact coroTwo_exists_selfDualBent_thirtySix
  · exact exists_selfDualBent_sixtyFour
  · exact exists_selfDualBent_oneHundredFortyFour
  · exact coroTwo_exists_selfDualBent_oneHundredNinetySix

end PropositionSixAndKronecker

end Papers.arxiv_2203_16439
