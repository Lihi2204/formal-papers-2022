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

public import Papers.arxiv_2202_11443.SubconstantSuccess
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses and Single-Query Grover Benchmark

Constructs concrete, non-degenerate instances of `HybridAlgorithm` on `n = 2` (and arbitrary
`n ≥ 1` for the single-query Grover step) to verify joint non-vacuity of the hypotheses of
Theorems 1, 2, and 3 (`finding_query_lower_bound_*`, `finding_success_prob_le_*`,
`detection_query_lower_bound_*`) and to check the Section 5.2 Grover-step calculation
(`main.tex:469-473`).

## Main definitions

* `Papers.arxiv_2202_11443.hybridTwoQueryAlg`: a genuinely hybrid algorithm on `n = 2` with
  `τ_c = 1` classical (or pseudo-classical) query and `τ_q = 1` quantum query that reads both
  oracle bits `x 0` and `x 1` deterministically into its two workspace qubits.
* `Papers.arxiv_2202_11443.groverOneStepAlg`: a 1-quantum-query algorithm on `n ≥ 1` items
  starting from the uniform superposition `(1 / √n) ∑_i |i⟩|−⟩` (`main.tex:469-473`).

## Main results

* `Papers.arxiv_2202_11443.exists_hybrid_detection_witness`: non-degenerate joint-hypothesis
  witness (`n = 2`, `τ_c = 1`, `τ_q = 1`, `ε = 0`) for Theorem 3 (both pseudo-classical and
  classical models).
* `Papers.arxiv_2202_11443.exists_hybrid_finding_witness`: non-degenerate joint-hypothesis
  witness (`n = 2`, `τ_c = 1`, `τ_q = 1`, `ε = 0`, `p = 1`) for Theorems 1 and 2 (both
  pseudo-classical and classical models).
* `Papers.arxiv_2202_11443.progH_groverOneStepAlg`: exact evaluation `H_k^{(1)} = 4 / n` and
  `H^{(1)} = 4 / n` for all `n ≥ 1` (`main.tex:469-473`).
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Helper projective computational-basis POVM -/

/-- Projective computational-basis POVM induced by a labeling `f : ι → 𝒜`. -/
private def basisPOVM {ι 𝒜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒜] [DecidableEq 𝒜]
    (f : ι → 𝒜) : POVM 𝒜 ι where
  effect a := Matrix.diagonal fun p : ι ↦ if f p = a then (1 : ℂ) else 0
  posSemidef a := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro p
    split_ifs <;> simp
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [hpq]

private theorem basisPOVM_projective {ι 𝒜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype 𝒜] [DecidableEq 𝒜] (f : ι → 𝒜) :
    (basisPOVM f).toMeasurement.IsProjective := by
  intro a
  change Matrix.diagonal (fun p : ι ↦ if f p = a then (1 : ℂ) else 0) *
      Matrix.diagonal (fun p : ι ↦ if f p = a then (1 : ℂ) else 0) =
    Matrix.diagonal (fun p : ι ↦ if f p = a then (1 : ℂ) else 0)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext p
  split_ifs <;> simp

private theorem basisPOVM_densityProb_ket {ι 𝒜 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype 𝒜] [DecidableEq 𝒜] (f : ι → 𝒜) (p : ι) (a : 𝒜) :
    (basisPOVM f).densityProb (pureState (ket p)) a = if f p = a then 1 else 0 := by
  rw [POVM.densityProb_pureState]
  have hof := congrArg Complex.re ((basisPOVM f).ofReal_prob (ket p) a)
  rw [Complex.ofReal_re] at hof
  rw [hof]
  change (star (ket p).ofLp ⬝ᵥ
    (Matrix.diagonal (fun r : ι ↦ if f r = a then (1 : ℂ) else 0) *ᵥ (ket p).ofLp)).re = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, ket_apply]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte, star_one, one_mul, mul_one]
    split_ifs <;> simp
  · intro r _ hr
    simp [hr]
  · intro hm; exact absurd (Finset.mem_univ p) hm

/-! ### Non-degenerate `n = 2`, `τ_c = 1`, `τ_q = 1` hybrid algorithm -/

/-- Unitary on `RegBasis 2 2` that flips the 2-element index register (`0 ↔ 1`). -/
private def idxSwap2 : Matrix (RegBasis 2 2) (RegBasis 2 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = Fin.rev q.1 ∧ p.2 = q.2 then 1 else 0

private theorem idxSwap2_mem_unitaryGroup : idxSwap2 ∈ unitaryGroup (RegBasis 2 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, idxSwap2,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev p.1, p.2)]
  · by_cases hpq : p = q
    · subst hpq; simp [Fin.rev_rev]
    · simp only [Fin.rev_rev, hpq, ↓reduceIte]
      have hne : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1.symm h2.symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), star_zero, mul_zero]
  · intro r _ hr
    have hnot : ¬(p.1 = Fin.rev r.1 ∧ p.2 = r.2) := by
      rintro ⟨h1, h2⟩
      apply hr
      apply Prod.ext
      · rw [h1, Fin.rev_rev]
      · exact h2.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def twoQuerySchedule : Fin 2 → Bool := fun t ↦ t.val == 0

private theorem twoQuery_cc0 : classicalCountBefore twoQuerySchedule 0 = 0 :=
  classicalCountBefore_zero twoQuerySchedule

private theorem twoQuery_cc1 : classicalCountBefore twoQuerySchedule 1 = 1 := by
  rw [classicalCountBefore_succ twoQuerySchedule 0 (by omega), classicalCountBefore_zero]
  simp [twoQuerySchedule]

private theorem twoQuery_cc2 : classicalCountBefore twoQuerySchedule 2 = 1 := by
  rw [classicalCountBefore_succ twoQuerySchedule 1 (by omega), twoQuery_cc1]
  simp [twoQuerySchedule]

private def reindexPOVM2 {𝒜 : Type*} [Fintype 𝒜] {a b : ℕ} (h : a = b)
    (M : POVM 𝒜 (RegBasis 2 a)) : POVM 𝒜 (RegBasis 2 b) :=
  h ▸ M

private theorem reindexPOVM2_projective {𝒜 : Type*} [Fintype 𝒜] {a b : ℕ} (h : a = b)
    (M : POVM 𝒜 (RegBasis 2 a)) (hM : M.toMeasurement.IsProjective) :
    (reindexPOVM2 h M).toMeasurement.IsProjective := by
  subst h; exact hM

private theorem castMatrix_idxSwap2_mem {b : ℕ} (h : 2 = b) :
    HybridAlgorithm.castMatrix h idxSwap2 ∈ unitaryGroup (RegBasis 2 b) ℂ := by
  subst h
  simpa only [HybridAlgorithm.castMatrix_rfl] using idxSwap2_mem_unitaryGroup

/-- A genuinely hybrid algorithm on `n = 2` items with `τ_c = 1` classical (or pseudo-classical)
query (step 0, querying index `0`) and `τ_q = 1` quantum query (step 1, querying index `1`),
parameterized by its final projective computational-basis measurement `f`. -/
noncomputable def hybridTwoQueryAlg {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (f : RegBasis 2 2 → 𝒜) : HybridAlgorithm 2 𝒜 where
  numQueries := 2
  isClassical := twoQuerySchedule
  initQubits := 1
  targetQubit t hq :=
    ⟨0, by
      have : t.val = 1 := by
        fin_cases t
        · simp [twoQuerySchedule] at hq
        · rfl
      rw [this, twoQuery_cc1]
      omega⟩
  initState := ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)
  norm_initState := norm_ket _
  unitary t :=
    if ht : t.val = 0 then
      HybridAlgorithm.castMatrix (by rw [ht, twoQuery_cc1]) idxSwap2
    else
      1
  unitary_mem t := by
    split_ifs with ht
    · exact castMatrix_idxSwap2_mem (by rw [ht, twoQuery_cc1])
    · exact one_mem _
  finalMeas :=
    reindexPOVM2 (show 2 = 1 + classicalCountBefore twoQuerySchedule 2 by rw [twoQuery_cc2])
      (basisPOVM f)
  finalMeas_projective :=
    reindexPOVM2_projective _ (basisPOVM f) (basisPOVM_projective f)

/-- `hybridTwoQueryAlg` makes exactly `1` classical/pseudo-classical query. -/
theorem hybridTwoQueryAlg_numClassical {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (f : RegBasis 2 2 → 𝒜) : (hybridTwoQueryAlg f).numClassical = 1 := by
  rw [(hybridTwoQueryAlg f).numClassical_eq]
  change (Finset.univ.filter fun t : Fin 2 ↦ twoQuerySchedule t = true).card = 1
  decide

/-- `hybridTwoQueryAlg` makes exactly `1` quantum query. -/
theorem hybridTwoQueryAlg_numQuantum {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (f : RegBasis 2 2 → 𝒜) : (hybridTwoQueryAlg f).numQuantum = 1 := by
  have hsum := (hybridTwoQueryAlg f).numClassical_add_numQuantum
  rw [hybridTwoQueryAlg_numClassical f] at hsum
  change 1 + (hybridTwoQueryAlg f).numQuantum = 2 at hsum
  omega

/-- Step 0 action on `|0, 0⟩`: both `𝒪_x` and `𝒫_x` map `|0, 0⟩⟨0, 0|` to
`|0, [false, x 0]⟩⟨0, [false, x 0]|`. -/
private theorem step0_ket_eq (usePseudo : Bool) (x : Fin 2 → Bool) :
    (if usePseudo = true then
      liftedPseudoClassicalOracle x (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)))
    else
      liftedClassicalOracle x (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)))) =
    pureState (ket ((0 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))) := by
  set p0 : RegBasis 2 1 := (0, fun _ ↦ false)
  set p1 : RegBasis 2 2 := (0, Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))
  cases usePseudo
  · -- Classical oracle `𝒪_x`
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [liftedClassicalOracle_eq]
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      liftedClassicalKraus_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.sum_eq_single p0]
      · rw [Finset.sum_eq_single p0]
        · have hp_iff :
              (p.1 = 0 ∧ p0.1 = 0 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) p0.2 (x 0)) ↔ p = p1 := by
            constructor
            · rintro ⟨h1, _, h2⟩; exact Prod.ext h1 h2
            · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          have hq_iff :
              (q.1 = 0 ∧ p0.1 = 0 ∧ q.2 = Fin.snoc (α := fun _ ↦ Bool) p0.2 (x 0)) ↔ q = p1 := by
            constructor
            · rintro ⟨h1, _, h2⟩; exact Prod.ext h1 h2
            · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          simp only [hp_iff, hq_iff, ↓reduceIte, star_one, mul_one]
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs
        have h0 : ∑ r : RegBasis 2 1,
            (if p.1 = 0 ∧ r.1 = 0 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x 0) then
              (1 : ℂ) else 0) *
              ((if r = p0 then (1 : ℂ) else 0) * star (if s = p0 then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hs]
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : ∑ r : RegBasis 2 1,
          (if p.1 = i ∧ r.1 = i ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x i) then
            (1 : ℂ) else 0) *
            ((if r = p0 then (1 : ℂ) else 0) * star (if s = p0 then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r = p0
        · subst hr; simp [p0, Ne.symm hi]
        · simp [hr]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · -- Pseudo-classical oracle `𝒫_x`
    simp only [↓reduceIte]
    rw [liftedPseudoClassicalOracle_eq]
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      liftedPseudoClassicalKraus_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (x 0)]
    · rw [Finset.sum_eq_single p0]
      · rw [Finset.sum_eq_single p0]
        · have hp_iff :
              (p.1 = p0.1 ∧ x p0.1 = x 0 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) p0.2 (x 0)) ↔
                p = p1 := by
            constructor
            · rintro ⟨h1, _, h2⟩; exact Prod.ext h1 h2
            · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          have hq_iff :
              (q.1 = p0.1 ∧ x p0.1 = x 0 ∧ q.2 = Fin.snoc (α := fun _ ↦ Bool) p0.2 (x 0)) ↔
                q = p1 := by
            constructor
            · rintro ⟨h1, _, h2⟩; exact Prod.ext h1 h2
            · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
          simp only [hp_iff, hq_iff, ↓reduceIte, star_one, mul_one]
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs
        have h0 : ∑ r : RegBasis 2 1,
            (if p.1 = r.1 ∧ x r.1 = x 0 ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 (x 0) then
              (1 : ℂ) else 0) *
              ((if r = p0 then (1 : ℂ) else 0) * star (if s = p0 then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hs]
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : ∑ r : RegBasis 2 1,
          (if p.1 = r.1 ∧ x r.1 = b ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) r.2 b then
            (1 : ℂ) else 0) *
            ((if r = p0 then (1 : ℂ) else 0) * star (if s = p0 then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r = p0
        · subst hr; simp [p0, Ne.symm hb]
        · simp [hr]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The exact final basis state of `hybridTwoQueryAlg` on input `x : Fin 2 → Bool`. -/
private def twoQueryFinalBasis (x : Fin 2 → Bool) : RegBasis 2 2 :=
  ((1 : Fin 2), Function.update (Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))
    (0 : Fin 2) (x 1))

private theorem twoQueryFinalBasis_bit0 (x : Fin 2 → Bool) :
    (twoQueryFinalBasis x).2 (0 : Fin 2) = x 1 := by
  simp [twoQueryFinalBasis]

private theorem twoQueryFinalBasis_bit1 (x : Fin 2 → Bool) :
    (twoQueryFinalBasis x).2 (1 : Fin 2) = x 0 := by
  simp only [twoQueryFinalBasis, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact Fin.snoc_last (α := fun _ ↦ Bool) (x 0) (fun _ : Fin 1 ↦ false)

/-- Exact final state of `hybridTwoQueryAlg` under either classical (`false`) or pseudo-classical
(`true`) execution. -/
private theorem hybridTwoQueryAlg_runState_two {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (f : RegBasis 2 2 → 𝒜) (usePseudo : Bool) (x : Fin 2 → Bool) :
    HybridAlgorithm.castMatrix
        (show (hybridTwoQueryAlg f).numQubits 2 = 2 by
          change 1 + classicalCountBefore twoQuerySchedule 2 = 2; rw [twoQuery_cc2])
        ((hybridTwoQueryAlg f).runState usePseudo x 2 le_rfl) =
      pureState (ket (twoQueryFinalBasis x)) := by
  set alg := hybridTwoQueryAlg f
  have hnq : alg.numQueries = 2 := rfl
  have hq0 : alg.numQubits 0 = 1 := alg.numQubits_zero
  have hq1 : alg.numQubits 1 = 2 := by
    change 1 + classicalCountBefore twoQuerySchedule 1 = 2
    rw [twoQuery_cc1]
  have hq2 : alg.numQubits 2 = 2 := by
    change 1 + classicalCountBefore twoQuerySchedule 2 = 2
    rw [twoQuery_cc2]
  -- Step 0: initial state is `|0, [false]⟩`.
  have h0 : HybridAlgorithm.castMatrix hq0 (alg.runState usePseudo x 0 (by omega)) =
      pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)) := by
    rw [alg.runState_zero usePseudo x (by omega), HybridAlgorithm.castMatrix_trans]
    dsimp only [alg, hybridTwoQueryAlg]
    exact HybridAlgorithm.castMatrix_rfl _
  -- Step 1: after classical/pseudo-classical oracle + `idxSwap2`, state is `|1, [false, x 0]⟩`.
  set q1 : RegBasis 2 2 :=
    ((1 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))
  have hswap_ket :
      idxSwap2.toEuclideanLin
          (ket ((0 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))) =
        ket q1 := by
    ext p
    change (idxSwap2 *ᵥ
      (ket ((0 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))).ofLp) p =
      (ket q1).ofLp p
    simp only [Matrix.mulVec, dotProduct, idxSwap2, Matrix.of_apply, ket_apply]
    rw [Finset.sum_eq_single
      ((0 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0))]
    · have hrev0 : Fin.rev (0 : Fin 2) = (1 : Fin 2) := by decide
      have hp_iff :
          (p.1 = (1 : Fin 2) ∧ p.2 = Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0)) ↔
            p = q1 := by
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
        · intro h; subst h; exact ⟨rfl, rfl⟩
      simp only [hrev0, hp_iff, ↓reduceIte, mul_one]
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h1 : HybridAlgorithm.castMatrix hq1 (alg.runState usePseudo x 1 (by omega)) =
      pureState (ket q1) := by
    have hc0 : alg.isClassical ⟨0, by omega⟩ = true := rfl
    have h0' : alg.runState usePseudo x 0 (by omega) =
        HybridAlgorithm.castMatrix hq0.symm
          (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false))) := by
      rw [← h0, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
    rw [alg.runState_succ_classical usePseudo x 0 (by omega) hc0, h0']
    have hcast_step :
        ∀ (a b : ℕ) (ha : a = 1) (hb : b = 2) (hab : b = a + 1),
          HybridAlgorithm.castMatrix hb
              (HybridAlgorithm.castMatrix hb.symm idxSwap2 *
                HybridAlgorithm.castMatrix hab.symm
                  (if usePseudo = true then
                    liftedPseudoClassicalOracle x
                      (HybridAlgorithm.castMatrix ha.symm
                        (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false))))
                  else
                    liftedClassicalOracle x
                      (HybridAlgorithm.castMatrix ha.symm
                        (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false))))) *
                (HybridAlgorithm.castMatrix hb.symm idxSwap2)ᴴ) =
            idxSwap2 *
              (if usePseudo = true then
                liftedPseudoClassicalOracle x (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)))
              else
                liftedClassicalOracle x (pureState (ket ((0 : Fin 2), fun _ : Fin 1 ↦ false)))) *
              idxSwap2ᴴ := by
      intro a b ha hb hab
      subst ha; subst hb
      simp only [HybridAlgorithm.castMatrix_rfl]
    have hunit0 : alg.unitary ⟨0, by omega⟩ = HybridAlgorithm.castMatrix hq1.symm idxSwap2 := by
      simp [alg, hybridTwoQueryAlg]
    rw [hunit0, hcast_step _ _ hq0 hq1 (alg.numQubits_succ_of_classical 0 (by omega) hc0),
      step0_ket_eq usePseudo x]
    have hconj := densityConj_pureState idxSwap2
      (ket ((0 : Fin 2), Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ false) (x 0)))
    rw [densityConj_apply, hswap_ket] at hconj
    exact hconj
  -- Step 2: after quantum oracle on qubit `0` and `U_1 = 1`, state is `|1, [x 1, x 0]⟩`.
  have hQ_ket :
      (liftedQuantumOracleMatrix x (0 : Fin 2)).toEuclideanLin (ket q1) =
        ket (twoQueryFinalBasis x) := by
    ext p
    change (liftedQuantumOracleMatrix x (0 : Fin 2) *ᵥ (ket q1).ofLp) p =
      (ket (twoQueryFinalBasis x)).ofLp p
    simp only [Matrix.mulVec, dotProduct, liftedQuantumOracleMatrix_apply, ket_apply]
    rw [Finset.sum_eq_single q1]
    · have hbit0 : q1.2 (0 : Fin 2) = false := by
        simp only [q1]
        have h0lt : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
        rw [h0lt, Fin.snoc_castSucc (α := fun _ ↦ Bool)]
      have hupd : Function.update q1.2 (0 : Fin 2) (xor (q1.2 (0 : Fin 2)) (x q1.1)) =
          (twoQueryFinalBasis x).2 := by
        rw [hbit0, Bool.false_xor]; rfl
      have hp_iff : (p.1 = q1.1 ∧ p.2 = (twoQueryFinalBasis x).2) ↔ p = twoQueryFinalBasis x := by
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
        · intro h; subst h; exact ⟨rfl, rfl⟩
      rw [hupd]
      simp only [hp_iff, ↓reduceIte, mul_one]
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hc1 : alg.isClassical ⟨1, by omega⟩ = false := rfl
  have h1' : alg.runState usePseudo x 1 (by omega) =
      HybridAlgorithm.castMatrix hq1.symm (pureState (ket q1)) := by
    rw [← h1, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
  rw [alg.runState_succ_quantum usePseudo x 1 (by omega) hc1, h1']
  have hunit1 : alg.unitary ⟨1, by omega⟩ = 1 := by
    dsimp only [alg, hybridTwoQueryAlg]; simp only [Nat.one_ne_zero, ↓reduceDIte]; rfl
  rw [hunit1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    HybridAlgorithm.castMatrix_trans]
  have htq : alg.targetQubit ⟨1, by omega⟩ hc1 = ⟨0, by change 0 < alg.numQubits 1; omega⟩ := rfl
  rw [htq]
  have hcast_q :
      ∀ (a : ℕ) (ha : a = 2),
        HybridAlgorithm.castMatrix ha
            (liftedQuantumOracle x ⟨0, by omega⟩ (HybridAlgorithm.castMatrix ha.symm
              (pureState (ket q1)))) =
          liftedQuantumOracle x (0 : Fin 2) (pureState (ket q1)) := by
    intro a ha; subst ha; simp only [HybridAlgorithm.castMatrix_rfl]; rfl
  rw [hcast_q _ hq1, liftedQuantumOracle_eq]
  have hconj := densityConj_pureState (liftedQuantumOracleMatrix x (0 : Fin 2)) (ket q1)
  rw [densityConj_apply, (liftedQuantumOracleMatrix_isHermitian x (0 : Fin 2)).eq, hQ_ket] at hconj
  exact hconj

/-- Exact output probabilities of `hybridTwoQueryAlg` under both classical and pseudo-classical
execution. -/
private theorem hybridTwoQueryAlg_outputProb {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (f : RegBasis 2 2 → 𝒜) (x : Fin 2 → Bool) (a : 𝒜) :
    (hybridTwoQueryAlg f).outputProbPseudoClassical x a =
        (if f (twoQueryFinalBasis x) = a then 1 else 0) ∧
    (hybridTwoQueryAlg f).outputProbClassical x a =
        (if f (twoQueryFinalBasis x) = a then 1 else 0) := by
  have hboth : ∀ usePseudo : Bool,
      ((hybridTwoQueryAlg f).finalMeas.densityProb
        ((hybridTwoQueryAlg f).runState usePseudo x 2 le_rfl) a) =
      if f (twoQueryFinalBasis x) = a then 1 else 0 := by
    intro usePseudo
    have hst := hybridTwoQueryAlg_runState_two f usePseudo x
    have hq2 : (hybridTwoQueryAlg f).numQubits 2 = 2 := by
      change 1 + classicalCountBefore twoQuerySchedule 2 = 2; rw [twoQuery_cc2]
    have hst' : (hybridTwoQueryAlg f).runState usePseudo x 2 le_rfl =
        HybridAlgorithm.castMatrix hq2.symm (pureState (ket (twoQueryFinalBasis x))) := by
      rw [← hst, HybridAlgorithm.castMatrix_trans, HybridAlgorithm.castMatrix_rfl]
    rw [hst']
    have hmeas : ∀ (b : ℕ) (hb : 2 = b) (ρ : Matrix (RegBasis 2 2) (RegBasis 2 2) ℂ),
        (reindexPOVM2 hb (basisPOVM f)).densityProb (HybridAlgorithm.castMatrix hb ρ) a =
          (basisPOVM f).densityProb ρ a := by
      intro b hb ρ; subst hb; simp only [HybridAlgorithm.castMatrix_rfl, reindexPOVM2]
    change (reindexPOVM2 hq2.symm (basisPOVM f)).densityProb
      (HybridAlgorithm.castMatrix hq2.symm (pureState (ket (twoQueryFinalBasis x)))) a = _
    rw [hmeas _ hq2.symm, basisPOVM_densityProb_ket]
  constructor
  · rw [(hybridTwoQueryAlg f).outputProbPseudoClassical_eq,
      (hybridTwoQueryAlg f).finalStatePseudoClassical_eq]
    exact hboth true
  · rw [(hybridTwoQueryAlg f).outputProbClassical_eq,
      (hybridTwoQueryAlg f).finalStateClassical_eq]
    exact hboth false

/-- **Non-vacuity witness for Theorem 3 (Detection)**: there exists a non-degenerate hybrid
algorithm on `n = 2` items with `τ_c = 1` and `τ_q = 1` that solves the detection problem with
`ε = 0` (exact probability `1`) under both pseudo-classical and classical oracles. -/
theorem exists_hybrid_detection_witness :
    ∃ alg : HybridAlgorithm 2 Bool,
      alg.numClassical = 1 ∧
      alg.numQuantum = 1 ∧
      1 - (0 : ℝ) ≤ alg.outputProbPseudoClassical (zeroInput 2) false ∧
      (∀ k : Fin 2, 1 - (0 : ℝ) ≤ alg.outputProbPseudoClassical (marked k) true) ∧
      1 - (0 : ℝ) ≤ alg.outputProbClassical (zeroInput 2) false ∧
      (∀ k : Fin 2, 1 - (0 : ℝ) ≤ alg.outputProbClassical (marked k) true) := by
  let f : RegBasis 2 2 → Bool := fun p ↦ p.2 (0 : Fin 2) || p.2 (1 : Fin 2)
  refine ⟨hybridTwoQueryAlg f, hybridTwoQueryAlg_numClassical f,
    hybridTwoQueryAlg_numQuantum f, ?_, ?_, ?_, ?_⟩
  · have h := (hybridTwoQueryAlg_outputProb f (zeroInput 2) false).1
    have hf : f (twoQueryFinalBasis (zeroInput 2)) = false := by
      simp [f, twoQueryFinalBasis_bit0, twoQueryFinalBasis_bit1, zeroInput_apply]
    rw [h, hf]; norm_num
  · intro k
    have h := (hybridTwoQueryAlg_outputProb f (marked k) true).1
    have hf : f (twoQueryFinalBasis (marked k)) = true := by
      simp only [f, twoQueryFinalBasis_bit0, twoQueryFinalBasis_bit1, marked]
      fin_cases k <;> decide
    rw [h, hf]; norm_num
  · have h := (hybridTwoQueryAlg_outputProb f (zeroInput 2) false).2
    have hf : f (twoQueryFinalBasis (zeroInput 2)) = false := by
      simp [f, twoQueryFinalBasis_bit0, twoQueryFinalBasis_bit1, zeroInput_apply]
    rw [h, hf]; norm_num
  · intro k
    have h := (hybridTwoQueryAlg_outputProb f (marked k) true).2
    have hf : f (twoQueryFinalBasis (marked k)) = true := by
      simp only [f, twoQueryFinalBasis_bit0, twoQueryFinalBasis_bit1, marked]
      fin_cases k <;> decide
    rw [h, hf]; norm_num

/-- **Non-vacuity witness for Theorems 1 and 2 (Finding)**: there exists a non-degenerate hybrid
algorithm on `n = 2` items with `τ_c = 1` and `τ_q = 1` that solves the finding problem with
`ε = 0` (`p = 1`) under both pseudo-classical and classical oracles. -/
theorem exists_hybrid_finding_witness :
    ∃ alg : HybridAlgorithm 2 (Fin 2),
      alg.numClassical = 1 ∧
      alg.numQuantum = 1 ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ alg.outputProbPseudoClassical (marked k) k) ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ alg.outputProbClassical (marked k) k) := by
  let f : RegBasis 2 2 → Fin 2 := fun p ↦ if p.2 (1 : Fin 2) then (0 : Fin 2) else (1 : Fin 2)
  refine ⟨hybridTwoQueryAlg f, hybridTwoQueryAlg_numClassical f,
    hybridTwoQueryAlg_numQuantum f, ?_, ?_⟩
  · intro k
    have h := (hybridTwoQueryAlg_outputProb f (marked k) k).1
    have hf : f (twoQueryFinalBasis (marked k)) = k := by
      simp only [f, twoQueryFinalBasis_bit1, marked]
      fin_cases k <;> decide
    rw [h, hf]; norm_num
  · intro k
    have h := (hybridTwoQueryAlg_outputProb f (marked k) k).2
    have hf : f (twoQueryFinalBasis (marked k)) = k := by
      simp only [f, twoQueryFinalBasis_bit1, marked]
      fin_cases k <;> decide
    rw [h, hf]; norm_num

/-! ### Section 5.2 single-Grover-step calculation (`main.tex:469-473`) -/

/-- The uniform-index, `|−⟩`-target state `(1 / √n) ∑_i |i⟩|−⟩` on `RegBasis n 1`. -/
private noncomputable def uniformMinusState (n : ℕ) : EuclideanSpace ℂ (RegBasis n 1) :=
  WithLp.toLp 2 fun p ↦
    ((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℂ) * if p.2 (0 : Fin 1) then (-1 : ℂ) else 1

private theorem norm_uniformMinusState {n : ℕ} (hn : 0 < n) :
    ‖uniformMinusState n‖ = 1 := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsq : ‖uniformMinusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ p : RegBasis n 1,
        ‖(uniformMinusState n).ofLp p‖ ^ 2 = (2 * (n : ℝ))⁻¹ := by
      intro p
      simp only [uniformMinusState, norm_mul]
      have hsign : ‖if p.2 (0 : Fin 1) then (-1 : ℂ) else 1‖ = 1 := by
        split_ifs <;> simp
      rw [hsign, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2n_pos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, nsmul_eq_mul]
    push_cast
    rw [mul_comm (n : ℝ) 2, mul_inv_cancel₀ h2n_pos.ne']
  nlinarith [norm_nonneg (uniformMinusState n)]

/-- A 1-quantum-query algorithm on `n ≥ 1` items starting from `(1 / √n) ∑_i |i⟩|−⟩`
(`main.tex:469-473`). -/
noncomputable def groverOneStepAlg (n : ℕ) (hn : 0 < n) : HybridAlgorithm n Bool where
  numQueries := 1
  isClassical := fun _ ↦ false
  initQubits := 1
  targetQubit _ _ := ⟨0, by omega⟩
  initState := uniformMinusState n
  norm_initState := norm_uniformMinusState hn
  unitary _ := 1
  unitary_mem _ := one_mem _
  finalMeas := basisPOVM (𝒜 := Bool) (fun _ ↦ false)
  finalMeas_projective := basisPOVM_projective (𝒜 := Bool) (fun _ ↦ false)

/-- `groverOneStepAlg` performs exactly `1` query. -/
theorem groverOneStepAlg_numQueries {n : ℕ} (hn : 0 < n) :
    (groverOneStepAlg n hn).numQueries = 1 := by
  rfl

/-- Section 5.2 single-Grover-step evaluation (`main.tex:469-473`): starting from
`(1 / √n) ∑_i |i⟩|−⟩`, a single quantum query gives `H_k^{(1)} = 4 / n` for every `k : Fin n`,
and hence `H^{(1)} = 4 / n`. -/
theorem progH_groverOneStepAlg {n : ℕ} (hn : 0 < n) :
    (∀ k : Fin n,
      progHk (groverOneStepAlg n hn) k 1 (by rw [groverOneStepAlg_numQueries]) = 4 / (n : ℝ)) ∧
    progH (groverOneStepAlg n hn) 1 (by rw [groverOneStepAlg_numQueries]) = 4 / (n : ℝ) := by
  set alg := groverOneStepAlg n hn
  have hnq : alg.numQueries = 1 := groverOneStepAlg_numQueries hn
  have h1le : 1 ≤ alg.numQueries := by rw [hnq]
  have hcc0 : classicalCountBefore alg.isClassical 0 = 0 := classicalCountBefore_zero _
  have hcc1 : classicalCountBefore alg.isClassical 1 = 0 := by
    rw [classicalCountBefore_succ alg.isClassical 0 (by omega), hcc0]; simp [alg, groverOneStepAlg]
  have hq0 : alg.numQubits 0 = 1 := alg.numQubits_zero
  have hq1 : alg.numQubits 1 = 1 := by
    change 1 + classicalCountBefore alg.isClassical 1 = 1; rw [hcc1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hk_eq : ∀ k : Fin n, progHk (groverOneStepAlg n hn) k 1 h1le = 4 / (n : ℝ) := by
    intro k
    have hq_flag : alg.isClassical ⟨0, by omega⟩ = false := rfl
    have hstep_norm :
        progHk alg k 1 h1le =
          ‖((1 - (2 : ℂ) • liftedQuantumProj k (alg.targetQubit ⟨0, by omega⟩ hq_flag)) :
              Matrix _ _ ℂ).toEuclideanLin (alg.psiZero 0 (by omega)) -
            alg.psiZero 0 (by omega)‖ ^ 2 := by
      rw [progHk_eq, alg.psiMarked_eq_domPure, alg.psiZero_eq_domPure,
        alg.domPure_succ_quantum (marked k) 0 h1le hq_flag,
        alg.domPure_succ_quantum (zeroInput n) 0 h1le hq_flag,
        ← map_sub, norm_unitary_toEuclideanLin (alg.unitary_mem ⟨0, by omega⟩),
        ← HybridAlgorithm.castState_sub, HybridAlgorithm.norm_castState,
        liftedQuantumOracleMatrix_zero, liftedQuantumOracleMatrix_marked_eq,
        ← alg.psiMarked_eq_domPure, ← alg.psiZero_eq_domPure, alg.psiMarked_zero_eq_psiZero]
      have h1_act : (1 : Matrix _ _ ℂ).toEuclideanLin (alg.psiZero 0 (by omega)) =
          alg.psiZero 0 (by omega) := by
        ext p
        change ((1 : Matrix _ _ ℂ) *ᵥ (alg.psiZero 0 (by omega)).ofLp) p =
          (alg.psiZero 0 (by omega)).ofLp p
        rw [Matrix.one_mulVec]
      rw [h1_act]
    change progHk alg k 1 h1le = 4 / (n : ℝ)
    rw [hstep_norm]
    -- Relate `‖(1 - 2 P) ψ - ψ‖^2 = 4 * Re Tr(P |ψ⟩⟨ψ|)` using `|ψ_0^0⟩⟨ψ_0^0| = cast (|u⟩⟨u|)`.
    have hproj_norm_sq :
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
          (hH : P.IsHermitian) (hP : P * P = P) (ψ : EuclideanSpace ℂ ι),
          ‖((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψ - ψ‖ ^ 2 =
            4 * (P * pureState ψ).trace.re := by
      intro ι _ _ P hH hP ψ
      have hsub : ((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψ - ψ =
          (-2 : ℂ) • P.toEuclideanLin ψ := by
        ext p
        change (((1 - (2 : ℂ) • P) *ᵥ ψ.ofLp) p - ψ.ofLp p) = (-2 : ℂ) * (P *ᵥ ψ.ofLp) p
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, norm_smul, norm_neg, Complex.norm_ofNat, mul_pow]
      have htr : (P * pureState ψ).trace = ((‖P.toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : (P * pureState ψ).trace = inner ℂ ψ (P.toEuclideanLin ψ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change ∑ r : ι, P p r * (ψ.ofLp r * star (ψ.ofLp p)) =
            (P *ᵥ ψ.ofLp) p * star (ψ.ofLp p)
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        have h2 : inner ℂ ψ (P.toEuclideanLin ψ) =
            inner ℂ (P.toEuclideanLin ψ) (P.toEuclideanLin ψ) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct]
          rw [dotProduct_comm, dotProduct_comm (P.toEuclideanLin ψ).ofLp]
          change star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp) = star (P *ᵥ ψ.ofLp) ⬝ᵥ (P *ᵥ ψ.ofLp)
          symm
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP,
            Matrix.dotProduct_mulVec]
        rw [h1, h2, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      rw [htr, Complex.ofReal_re]
      ring
    rw [hproj_norm_sq (liftedQuantumProj_isHermitian _ _) (liftedQuantumProj_mul_self _ _),
      ← alg.runState_pseudoClassical_zero 0 (by omega),
      alg.runState_zero true (zeroInput n) (by omega)]
    have htr_cast :
        ∀ (a : ℕ) (ha : 1 = a) (h0 : 0 < a),
          4 * (liftedQuantumProj (ℓ := a) k ⟨0, h0⟩ *
              HybridAlgorithm.castMatrix ha (pureState (uniformMinusState n))).trace.re =
            ‖((1 - (2 : ℂ) • liftedQuantumProj k (0 : Fin 1)) :
                Matrix (RegBasis n 1) (RegBasis n 1) ℂ).toEuclideanLin (uniformMinusState n) -
              uniformMinusState n‖ ^ 2 := by
      intro a ha h0
      subst ha
      rw [HybridAlgorithm.castMatrix_rfl]
      exact (hproj_norm_sq (liftedQuantumProj_isHermitian k (0 : Fin 1))
        (liftedQuantumProj_mul_self k (0 : Fin 1)) (uniformMinusState n)).symm
    have hcast_lhs :
        4 * (liftedQuantumProj k (alg.targetQubit ⟨0, by omega⟩ hq_flag) *
            HybridAlgorithm.castMatrix alg.numQubits_zero.symm (pureState alg.initState)).trace.re =
          4 * (liftedQuantumProj (ℓ := alg.numQubits 0) k ⟨0, by omega⟩ *
            HybridAlgorithm.castMatrix hq0.symm (pureState (uniformMinusState n))).trace.re := rfl
    rw [hcast_lhs, htr_cast _ hq0.symm (by omega)]
    rw [EuclideanSpace.norm_sq_eq]
    have hentry : ∀ p : RegBasis n 1,
        (((1 - (2 : ℂ) • liftedQuantumProj k (0 : Fin 1)) :
              Matrix (RegBasis n 1) (RegBasis n 1) ℂ).toEuclideanLin (uniformMinusState n) -
            uniformMinusState n).ofLp p =
          if p.1 = k then (-2 : ℂ) * (uniformMinusState n).ofLp p else 0 := by
      intro p
      change (((1 - (2 : ℂ) • liftedQuantumProj k (0 : Fin 1)) *ᵥ (uniformMinusState n).ofLp) p -
          (uniformMinusState n).ofLp p) = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left]
      -- Compute `(liftedQuantumProj k 0 *ᵥ uniformMinusState n) p`.
      have hproj :
          (liftedQuantumProj k (0 : Fin 1) *ᵥ (uniformMinusState n).ofLp) p =
            if p.1 = k then (uniformMinusState n).ofLp p else 0 := by
        simp only [Matrix.mulVec, dotProduct, liftedQuantumProj_apply]
        by_cases hpk : p.1 = k
        · simp only [hpk, true_and, ↓reduceIte]
          set pflip : RegBasis n 1 := (k, fun _ ↦ !(p.2 (0 : Fin 1)))
          have hpair : ∀ q : RegBasis n 1, q ≠ p → q ≠ pflip →
              (if q.1 = k ∧ ∀ r : Fin 1, r ≠ 0 → p.2 r = q.2 r then
                if p.2 0 = q.2 0 then (1 / 2 : ℂ) else -(1 / 2) else 0) *
              (uniformMinusState n).ofLp q = 0 := by
            intro q hqp hqf
            have hne : q.1 ≠ k := by
              intro hqk
              by_cases hb : q.2 (0 : Fin 1) = p.2 (0 : Fin 1)
              · apply hqp; apply Prod.ext (hqk.trans hpk.symm)
                ext r; fin_cases r; exact hb
              · apply hqf; apply Prod.ext hqk
                ext r; fin_cases r
                cases h1 : q.2 0 <;> cases h2 : p.2 0 <;> simp_all [pflip]
            simp [hne]
          have hne_pf : p ≠ pflip := by
            intro h
            have := congrArg (fun r : RegBasis n 1 ↦ r.2 (0 : Fin 1)) h
            cases h1 : p.2 0 <;> simp [pflip, h1] at this
          rw [Finset.sum_eq_add p pflip hne_pf (fun q _ h ↦ hpair q h.1 h.2)
            (fun hm ↦ absurd (Finset.mem_univ _) hm) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          have hp1 : p.1 = k ∧ ∀ r : Fin 1, r ≠ 0 → p.2 r = p.2 r := ⟨hpk, fun _ _ ↦ rfl⟩
          have hpf1 : pflip.1 = k ∧ ∀ r : Fin 1, r ≠ 0 → p.2 r = pflip.2 r :=
            ⟨rfl, fun r hr ↦ by fin_cases r; exact absurd rfl hr⟩
          have hbit_ne : p.2 (0 : Fin 1) ≠ pflip.2 (0 : Fin 1) := by
            cases h1 : p.2 0 <;> simp [pflip, h1]
          have hinv_sign : (uniformMinusState n).ofLp pflip = -(uniformMinusState n).ofLp p := by
            simp only [uniformMinusState, pflip]
            cases h1 : p.2 0 <;> simp
          rw [ite_eq_left_of_eq_true _ _ (eq_true hp1),
            ite_eq_left_of_eq_true _ _ (eq_true hpf1), hinv_sign]
          simp only [hbit_ne, ↓reduceIte]
          ring
        · simp only [hpk, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hproj]
      split_ifs <;> ring
    simp_rw [hentry]
    have hterm : ∀ p : RegBasis n 1,
        ‖if p.1 = k then (-2 : ℂ) * (uniformMinusState n).ofLp p else 0‖ ^ 2 =
          if p.1 = k then 2 / (n : ℝ) else 0 := by
      intro p
      split_ifs with hpk
      · simp only [uniformMinusState, norm_mul, norm_neg, Complex.norm_ofNat]
        have hsign : ‖if p.2 (0 : Fin 1) then (-1 : ℂ) else 1‖ = 1 := by
          split_ifs <;> simp
        rw [hsign, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt h2n_pos.le]
        field_simp [hn_pos.ne']
      · simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, pow_one, nsmul_eq_mul]
      ring
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨hk_eq, ?_⟩
  rw [progH_eq]
  simp_rw [hk_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn_pos.ne']

end Papers.arxiv_2202_11443
