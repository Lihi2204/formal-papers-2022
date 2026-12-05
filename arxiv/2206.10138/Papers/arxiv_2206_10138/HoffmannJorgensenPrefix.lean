module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.RandomWalk
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Prefix Walk Maxima, Restarted Subwalks, and Order Statistics

This module isolates the deterministic and distributional prefix machinery used to prove the
Hoffmann–Jørgensen maximal tail inequalities on `TauCeti.PosDefMatrix m` in Section 3 of
Bagyan and Richards (`arXiv:2206.10138`), proved under standard Lean axioms:

* Restarted subwalk factorization and independence (`prob_inter_restarted_eq_mul`).
* Prefix running maxima `walkMaxPrefix`, subset step sums `maxSubsetStepSum`, and the
  order-statistics sum `topOrderStatSum` (`TauCeti.orderStatistic`).
* First-passage decomposition `firstPassage` and `psi` prefix tail functional.
* Core recursion inequalities `psi_step_one` and `psi_step_two`.

## Source correspondence

* `main.tex`, Section 3,
  lines 352–370 (order-statistics strengthening of Theorem 3.1).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-! ### Explicit measurable orthogonal associativity factor -/

private def assocOrthMat (A B : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ :=
  (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
    (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
    (posDefSqrt (coneConv A B) : Matrix (Fin m) (Fin m) ℝ)⁻¹

private theorem assocOrthMat_mem_orthogonalGroup (A B : TauCeti.PosDefMatrix m) :
    assocOrthMat A B ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  let S := posDefSqrt (coneConv A B)
  let Sinv : Matrix (Fin m) (Fin m) ℝ := (S : Matrix (Fin m) (Fin m) ℝ)⁻¹
  have hdetS : IsUnit (S : Matrix (Fin m) (Fin m) ℝ).det := IsUnit.mk0 _ S.2.det_pos.ne'
  have hSinv_mul : Sinv * (S : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hdetS
  have hmul_Sinv : (S : Matrix (Fin m) (Fin m) ℝ) * Sinv = 1 :=
    Matrix.mul_nonsing_inv _ hdetS
  have hSinvT : Sinvᵀ = Sinv := by
    have h1 : Sinvᵀ * (S : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      have := congrArg Matrix.transpose hmul_Sinv
      rw [Matrix.transpose_mul, transpose_coe S, Matrix.transpose_one] at this
      exact this
    calc
      Sinvᵀ = Sinvᵀ * ((S : Matrix (Fin m) (Fin m) ℝ) * Sinv) := by rw [hmul_Sinv, Matrix.mul_one]
      _ = Sinv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hmid : (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
      ((posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ)) *
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) =
      (S : Matrix (Fin m) (Fin m) ℝ) * (S : Matrix (Fin m) (Fin m) ℝ) := by
    rw [posDefSqrt_mul_self B, ← coe_coneConv A B, ← posDefSqrt_mul_self (coneConv A B)]
  calc
    (assocOrthMat A B)ᵀ * assocOrthMat A B
      = Sinv * ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
          ((posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ)) *
          (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) * Sinv := by
        simp only [assocOrthMat, S, Sinv, Matrix.transpose_mul, hSinvT, transpose_coe,
          Matrix.mul_assoc]
    _ = (Sinv * (S : Matrix (Fin m) (Fin m) ℝ)) *
          ((S : Matrix (Fin m) (Fin m) ℝ) * Sinv) := by
        rw [hmid]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSinv_mul, hmul_Sinv, Matrix.mul_one]

private def assocOrth (A B : TauCeti.PosDefMatrix m) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨assocOrthMat A B, assocOrthMat_mem_orthogonalGroup A B⟩

private theorem measurable_assocOrth :
    Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦ assocOrth p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  have hB : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      posDefVal (posDefSqrt p.2)) :=
    measurable_posDefVal.comp (measurable_posDefSqrt.comp measurable_snd)
  have hA : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      posDefVal (posDefSqrt p.1)) :=
    measurable_posDefVal.comp (measurable_posDefSqrt.comp measurable_fst)
  have hAB : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      (posDefVal (posDefSqrt (coneConv p.1 p.2)))⁻¹) :=
    (measurable_posDefVal.comp (measurable_posDefSqrt.comp measurable_coneConv)).inv
  exact (hB.mul hA).mul hAB

private theorem coneConv_coneConv_eq_assocOrth (A B C : TauCeti.PosDefMatrix m) :
    coneConv (coneConv A B) C = coneConv A (coneConv B (orthConj (assocOrth A B) C)) := by
  apply posDefMatrix_ext
  let S := posDefSqrt (coneConv A B)
  let K : Matrix (Fin m) (Fin m) ℝ := assocOrthMat A B
  have hdetS : IsUnit (S : Matrix (Fin m) (Fin m) ℝ).det := IsUnit.mk0 _ S.2.det_pos.ne'
  have hKS : K * (S : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) * (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [K, S, assocOrthMat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetS,
      Matrix.mul_one]
  have hSKT : (S : Matrix (Fin m) (Fin m) ℝ) * Kᵀ =
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) * (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) := by
    have := congrArg Matrix.transpose hKS
    simpa only [Matrix.transpose_mul, transpose_coe] using this
  have hKTK : Kᵀ * K = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp (assocOrthMat_mem_orthogonalGroup A B)
  calc
    (coneConv (coneConv A B) C : Matrix (Fin m) (Fin m) ℝ)
      = ((S : Matrix (Fin m) (Fin m) ℝ) * (Kᵀ * K)) * (C : Matrix (Fin m) (Fin m) ℝ) *
          ((Kᵀ * K) * (S : Matrix (Fin m) (Fin m) ℝ)) := by
        simp only [S, coe_coneConv, hKTK, Matrix.mul_one, Matrix.one_mul]
    _ = ((S : Matrix (Fin m) (Fin m) ℝ) * Kᵀ) * K * (C : Matrix (Fin m) (Fin m) ℝ) *
          Kᵀ * (K * (S : Matrix (Fin m) (Fin m) ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
          (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ)) * K * (C : Matrix (Fin m) (Fin m) ℝ) *
          Kᵀ * ((posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) := by
        rw [hSKT, hKS]
    _ = (coneConv A (coneConv B (orthConj (assocOrth A B) C)) : Matrix (Fin m) (Fin m) ℝ) := by
        simp only [assocOrth, K, coe_coneConv, coe_orthConj, Matrix.mul_assoc]

private theorem measurable_orthConj_uncurry :
    Measurable (fun p : Matrix.orthogonalGroup (Fin m) ℝ × TauCeti.PosDefMatrix m ↦
      orthConj p.1 p.2) := by
  refine Continuous.measurable ?_
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  simp_rw [coe_orthConj]
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_posDefVal.comp continuous_snd)).mul
    (continuous_subtype_val.comp continuous_fst).matrix_transpose

private theorem measurable_assocOrth_apply {α : Type*} [MeasurableSpace α]
    {f g : α → TauCeti.PosDefMatrix m} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ assocOrth (f a) (g a)) := by
  change Measurable ((fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
    assocOrth p.1 p.2) ∘ fun a ↦ (f a, g a))
  exact measurable_assocOrth.comp (hf.prodMk hg)

private theorem measurable_orthConj_apply {α : Type*} [MeasurableSpace α]
    {k : α → Matrix.orthogonalGroup (Fin m) ℝ} {f : α → TauCeti.PosDefMatrix m}
    (hk : Measurable k) (hf : Measurable f) :
    Measurable (fun a ↦ orthConj (k a) (f a)) := by
  change Measurable ((fun p : Matrix.orthogonalGroup (Fin m) ℝ × TauCeti.PosDefMatrix m ↦
    orthConj p.1 p.2) ∘ fun a ↦ (k a, f a))
  exact measurable_orthConj_uncurry.comp (hk.prodMk hf)

/-! ### Restarted walk after a cut index `s` and joint law invariance -/

private def restartedPair (X : ℕ → TauCeti.PosDefMatrix m) (s : ℕ) :
    ℕ → TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m
  | 0 => (X (s + 1), X (s + 1))
  | u + 1 =>
    let prev := restartedPair X s u
    let step := orthConj (assocOrth (partialConeProd X s) prev.2) (X (s + 1 + (u + 1)))
    (step, coneConv prev.2 step)

/-- Restarted step `restartedStep X s u` at offset `u` after prefix cut index `s`. -/
def restartedStep (X : ℕ → TauCeti.PosDefMatrix m) (s u : ℕ) : TauCeti.PosDefMatrix m :=
  (restartedPair X s u).1

private theorem restartedPair_snd (X : ℕ → TauCeti.PosDefMatrix m) (s : ℕ) :
    ∀ u : ℕ, (restartedPair X s u).2 = partialConeProd (restartedStep X s) u
  | 0 => by simp [restartedPair, restartedStep, partialConeProd_zero]
  | u + 1 => by
    rw [partialConeProd_succ, ← restartedPair_snd X s u]
    rfl

private theorem restartedStep_zero (X : ℕ → TauCeti.PosDefMatrix m) (s : ℕ) :
    restartedStep X s 0 = X (s + 1) :=
  rfl

private theorem restartedStep_succ (X : ℕ → TauCeti.PosDefMatrix m) (s u : ℕ) :
    restartedStep X s (u + 1) =
      orthConj (assocOrth (partialConeProd X s) (partialConeProd (restartedStep X s) u))
        (X (s + 1 + (u + 1))) := by
  change orthConj (assocOrth (partialConeProd X s) (restartedPair X s u).2)
      (X (s + 1 + (u + 1))) = _
  rw [restartedPair_snd]

private theorem partialConeProd_restartedStep (X : ℕ → TauCeti.PosDefMatrix m) (s : ℕ) :
    ∀ u : ℕ,
      partialConeProd X (s + 1 + u) =
        coneConv (partialConeProd X s) (partialConeProd (restartedStep X s) u)
  | 0 => by simp [restartedStep_zero]
  | u + 1 => by
    have hidx : s + 1 + (u + 1) = (s + 1 + u) + 1 := by omega
    rw [hidx, partialConeProd_succ, partialConeProd_restartedStep X s u,
      coneConv_coneConv_eq_assocOrth, ← hidx, ← restartedStep_succ, ← partialConeProd_succ]

private theorem riemannianDist_restartedStep (X : ℕ → TauCeti.PosDefMatrix m) (s : ℕ) :
    ∀ u : ℕ,
      riemannianDist (posDefOne m) (restartedStep X s u) =
        riemannianDist (posDefOne m) (X (s + 1 + u))
  | 0 => rfl
  | u + 1 => by
    rw [restartedStep_succ]
    calc
      riemannianDist (posDefOne m)
          (orthConj (assocOrth (partialConeProd X s) (partialConeProd (restartedStep X s) u))
            (X (s + 1 + (u + 1))))
        = riemannianDist
            (orthConj (assocOrth (partialConeProd X s) (partialConeProd (restartedStep X s) u))
              (posDefOne m))
            (orthConj (assocOrth (partialConeProd X s) (partialConeProd (restartedStep X s) u))
              (X (s + 1 + (u + 1)))) := by
          rw [orthConj_posDefOne]
      _ = riemannianDist (posDefOne m) (X (s + 1 + (u + 1))) :=
          riemannianDist_orthConj _ _ _

/-- Twisting an independent orthogonally invariant random matrix `W` by a measurable random
orthogonal matrix `κ (Z ω)` preserves the joint law of `(Z, W)`. -/
private theorem identDistrib_prod_orthConj_of_indepFun {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → α} {W : Ω → TauCeti.PosDefMatrix m}
    {κ : α → Matrix.orthogonalGroup (Fin m) ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (hκ : Measurable κ)
    (hind : IndepFun Z W P) (hinv : IsOrthogonallyInvariant P W) :
    IdentDistrib (fun ω ↦ (Z ω, orthConj (κ (Z ω)) (W ω))) (fun ω ↦ (Z ω, W ω)) P P := by
  let Φ : α × TauCeti.PosDefMatrix m → α × TauCeti.PosDefMatrix m :=
    fun p ↦ (p.1, orthConj (κ p.1) p.2)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk
      (measurable_orthConj_uncurry.comp ((hκ.comp measurable_fst).prodMk measurable_snd))
  refine ⟨(hΦ.comp (hZ.prodMk hW)).aemeasurable, (hZ.prodMk hW).aemeasurable, ?_⟩
  let μZ : Measure α := P.map Z
  let μW : Measure (TauCeti.PosDefMatrix m) := P.map W
  have hprod : P.map (fun ω ↦ (Z ω, W ω)) = μZ.prod μW :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).mp hind
  have hmapΦ : P.map (fun ω ↦ (Z ω, orthConj (κ (Z ω)) (W ω))) = (μZ.prod μW).map Φ := by
    rw [← hprod, Measure.map_map hΦ (hZ.prodMk hW)]
    rfl
  rw [hmapΦ, hprod]
  ext S hS
  rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS), Measure.prod_apply hS]
  refine lintegral_congr fun z ↦ ?_
  have hpre : Prod.mk z ⁻¹' (Φ ⁻¹' S) = orthConj (κ z) ⁻¹' (Prod.mk z ⁻¹' S) := by
    ext w
    rfl
  rw [hpre, ← Measure.map_apply (measurable_orthConj (κ z)) (measurable_prodMk_left hS),
    map_orthConj_eq_of_isOrthogonallyInvariant hinv (κ z)]

private def snocTuple {β : Type*} {r : ℕ} (tup : Fin r → β) (x : β) (i : Fin (r + 1)) : β :=
  if h : i.val < r then tup ⟨i.val, h⟩ else x

private theorem measurable_snocTuple {β : Type*} [MeasurableSpace β] (r : ℕ) :
    Measurable (fun p : (Fin r → β) × β ↦ snocTuple p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  by_cases h : i.val < r
  · simp only [snocTuple, h, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i.val, h⟩ : Fin r)).comp measurable_fst
  · simp only [snocTuple, h, ↓reduceDIte]
    exact measurable_snd

private theorem indepFun_prefixTuple_next {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (M : ℕ) :
    IndepFun (fun ω (j : Fin M) ↦ X j.val ω) (X M) P := by
  have hdisj : Disjoint (Finset.range M) {M} := by simp
  have hf := hindep.indepFun_finset (Finset.range M) {M} hdisj hX
  let g1 : (∀ i : Finset.range M, TauCeti.PosDefMatrix m) → (Fin M → TauCeti.PosDefMatrix m) :=
    fun f j ↦ f (⟨j.val, Finset.mem_range.mpr j.isLt⟩ : Finset.range M)
  let g2 : (∀ i : ({M} : Finset ℕ), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ f (⟨M, Finset.mem_singleton_self M⟩ : ({M} : Finset ℕ))
  have hg1 : Measurable g1 := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hg2 : Measurable g2 := measurable_pi_apply _
  exact hf.comp hg1 hg2

/-- Finite-tuple representation of `u ↦ restartedStep X s u` for `u : Fin r`. -/
def restartedTupleFn (s : ℕ) :
    ∀ r : ℕ, (Fin (s + 1 + r) → TauCeti.PosDefMatrix m) → (Fin r → TauCeti.PosDefMatrix m)
  | 0 => fun _ u ↦ u.elim0
  | r + 1 => fun f ↦
    let init : Fin r → TauCeti.PosDefMatrix m :=
      restartedTupleFn s r (fun j : Fin (s + 1 + r) ↦ f ⟨j.val, by omega⟩)
    let last : TauCeti.PosDefMatrix m :=
      match r, init with
      | 0, _ => f ⟨s + 1, by omega⟩
      | _ + 1, init' =>
        orthConj (assocOrth (coneConvProd (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩))
          (coneConvProd init')) (f ⟨s + 1 + r, by omega⟩)
    snocTuple init last

theorem measurable_restartedTupleFn (s : ℕ) (r : ℕ) :
    Measurable (restartedTupleFn (m := m) s r) := by
  induction r with
  | zero => exact measurable_pi_iff.mpr fun u ↦ u.elim0
  | succ r ih =>
    let D := Fin (s + 1 + (r + 1)) → TauCeti.PosDefMatrix m
    have hinit : Measurable (fun f : D ↦
        restartedTupleFn s r (fun j : Fin (s + 1 + r) ↦ f ⟨j.val, by omega⟩)) :=
      ih.comp (measurable_pi_iff.mpr fun (j : Fin (s + 1 + r)) ↦
        measurable_pi_apply (⟨j.val, by omega⟩ : Fin (s + 1 + (r + 1))))
    rcases r with _ | r'
    · exact (measurable_snocTuple 0).comp
        (hinit.prodMk (measurable_pi_apply (⟨s + 1, by omega⟩ : Fin (s + 1 + 1))))
    · have hpref : Measurable (fun f : D ↦
          fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩) :=
        measurable_pi_iff.mpr fun (i : Fin (s + 1)) ↦
          measurable_pi_apply (⟨i.val, by omega⟩ : Fin (s + 1 + (r' + 2)))
      have hc1 : Measurable
          (coneConvProd : (Fin (s + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
        measurable_coneConvProd
      have hc2 : Measurable
          (coneConvProd : (Fin (r' + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
        measurable_coneConvProd
      have hκ : Measurable (fun f : D ↦
          assocOrth (coneConvProd (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩))
            (coneConvProd (restartedTupleFn s (r' + 1)
              (fun j : Fin (s + 1 + (r' + 1)) ↦ f ⟨j.val, by omega⟩)))) :=
        measurable_assocOrth_apply (hc1.comp hpref) (hc2.comp hinit)
      have hlast : Measurable (fun f : D ↦
          orthConj
            (assocOrth (coneConvProd (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩))
              (coneConvProd (restartedTupleFn s (r' + 1)
                (fun j : Fin (s + 1 + (r' + 1)) ↦ f ⟨j.val, by omega⟩))))
            (f ⟨s + 1 + (r' + 1), by omega⟩)) :=
        measurable_orthConj_apply hκ
          (measurable_pi_apply (⟨s + 1 + (r' + 1), by omega⟩ : Fin (s + 1 + (r' + 2))))
      exact (measurable_snocTuple (r' + 1)).comp (hinit.prodMk hlast)

theorem restartedTupleFn_eq (s : ℕ) (r : ℕ) (X : ℕ → TauCeti.PosDefMatrix m) :
    restartedTupleFn s r (fun j : Fin (s + 1 + r) ↦ X j.val) =
      fun u : Fin r ↦ restartedStep X s u.val := by
  induction r with
  | zero => exact funext fun u ↦ u.elim0
  | succ r ih =>
    rcases r with _ | r'
    · funext u
      have hu : u.val = 0 := by omega
      simp only [restartedTupleFn, snocTuple, Nat.not_lt_zero, ↓reduceDIte, hu, restartedStep_zero]
    · funext u
      change snocTuple (restartedTupleFn s (r' + 1) (fun j : Fin (s + 1 + (r' + 1)) ↦ X j.val))
        (orthConj (assocOrth (coneConvProd (fun i : Fin (s + 1) ↦ X i.val))
          (coneConvProd (restartedTupleFn s (r' + 1) (fun j : Fin (s + 1 + (r' + 1)) ↦ X j.val))))
          (X (s + 1 + (r' + 1)))) u = restartedStep X s u.val
      rw [ih]
      simp only [snocTuple]
      split_ifs with hu
      · rfl
      · have hu_eq : u.val = r' + 1 := by omega
        rw [hu_eq, restartedStep_succ, ← partialConeProd_eq_coneConvProd,
          ← partialConeProd_eq_coneConvProd]

private theorem identDistrib_prefix_restartedTuple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k)) (s r : ℕ) :
    IdentDistrib
      (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
        fun u : Fin r ↦ restartedStep (fun k ↦ X k ω) s u.val))
      (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
        fun u : Fin r ↦ X (s + 1 + u.val) ω)) P P := by
  induction r with
  | zero =>
    have hZ : Measurable (fun ω (i : Fin (s + 1)) ↦ X i.val ω) :=
      measurable_pi_iff.mpr fun i ↦ hX i.val
    have heq :
        (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
          fun u : Fin 0 ↦ restartedStep (fun k ↦ X k ω) s u.val)) =
        (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
          fun u : Fin 0 ↦ X (s + 1 + u.val) ω)) := by
      funext ω
      congr 1
      funext u
      exact u.elim0
    rw [heq]
    exact IdentDistrib.refl (hZ.prodMk (measurable_pi_iff.mpr fun u ↦ u.elim0)).aemeasurable
  | succ r ih =>
    rcases r with _ | r'
    · have hZ : Measurable (fun ω (i : Fin (s + 1)) ↦ X i.val ω) :=
        measurable_pi_iff.mpr fun i ↦ hX i.val
      have hU : Measurable (fun ω (u : Fin 1) ↦ X (s + 1 + u.val) ω) :=
        measurable_pi_iff.mpr fun _ ↦ hX _
      have heq :
          (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
            fun u : Fin 1 ↦ restartedStep (fun k ↦ X k ω) s u.val)) =
          (fun ω ↦ (fun i : Fin (s + 1) ↦ X i.val ω,
            fun u : Fin 1 ↦ X (s + 1 + u.val) ω)) := by
        funext ω
        congr 1
        funext u
        have hu : u.val = 0 := by omega
        rw [hu, restartedStep_zero, Nat.add_zero]
      rw [heq]
      exact IdentDistrib.refl (hZ.prodMk hU).aemeasurable
    · let r := r' + 1
      let Z₀ : Ω → (Fin (s + 1) → TauCeti.PosDefMatrix m) := fun ω i ↦ X i.val ω
      let Rt : Ω → (Fin r → TauCeti.PosDefMatrix m) :=
        fun ω u ↦ restartedStep (fun k ↦ X k ω) s u.val
      let Ut : Ω → (Fin r → TauCeti.PosDefMatrix m) := fun ω u ↦ X (s + 1 + u.val) ω
      let W : Ω → TauCeti.PosDefMatrix m := X (s + 1 + r)
      have hM_meas : Measurable (fun ω (j : Fin (s + 1 + r)) ↦ X j.val ω) :=
        measurable_pi_iff.mpr fun j ↦ hX j.val
      have hind_M : IndepFun (fun ω (j : Fin (s + 1 + r)) ↦ X j.val ω) W P :=
        indepFun_prefixTuple_next hX hindep (s + 1 + r)
      have hZ₀_meas : Measurable Z₀ := measurable_pi_iff.mpr fun i ↦ hX i.val
      have hRt_eq : Rt = restartedTupleFn s r ∘ (fun ω (j : Fin (s + 1 + r)) ↦ X j.val ω) :=
        funext fun ω ↦ (restartedTupleFn_eq s r (fun k ↦ X k ω)).symm
      have hRt_meas : Measurable Rt := by
        rw [hRt_eq]
        exact (measurable_restartedTupleFn s r).comp hM_meas
      have hUt_meas : Measurable Ut := measurable_pi_iff.mpr fun _ ↦ hX _
      have hind_ZR : IndepFun (fun ω ↦ (Z₀ ω, Rt ω)) W P := by
        have hg : Measurable (fun (f : Fin (s + 1 + r) → TauCeti.PosDefMatrix m) ↦
            (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩, restartedTupleFn s r f)) :=
          (measurable_pi_iff.mpr fun (i : Fin (s + 1)) ↦
            measurable_pi_apply (⟨i.val, by omega⟩ : Fin (s + 1 + r))).prodMk
            (measurable_restartedTupleFn s r)
        have hcomp := hind_M.comp hg measurable_id
        have heq1 : ((fun (f : Fin (s + 1 + r) → TauCeti.PosDefMatrix m) ↦
              (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩, restartedTupleFn s r f)) ∘
            fun ω (j : Fin (s + 1 + r)) ↦ X j.val ω) = fun ω ↦ (Z₀ ω, Rt ω) := by
          funext ω
          simp only [Function.comp_apply, Z₀, hRt_eq]
        have heq2 : (id ∘ W) = W := rfl
        rwa [heq1, heq2] at hcomp
      have hind_ZU : IndepFun (fun ω ↦ (Z₀ ω, Ut ω)) W P := by
        have hg : Measurable (fun (f : Fin (s + 1 + r) → TauCeti.PosDefMatrix m) ↦
            (fun i : Fin (s + 1) ↦ f ⟨i.val, by omega⟩,
              fun u : Fin r ↦ f ⟨s + 1 + u.val, by omega⟩)) :=
          (measurable_pi_iff.mpr fun (i : Fin (s + 1)) ↦
            measurable_pi_apply (⟨i.val, by omega⟩ : Fin (s + 1 + r))).prodMk
            (measurable_pi_iff.mpr fun (u : Fin r) ↦
              measurable_pi_apply (⟨s + 1 + u.val, by omega⟩ : Fin (s + 1 + r)))
        exact hind_M.comp hg measurable_id
      let κ : (Fin (s + 1) → TauCeti.PosDefMatrix m) × (Fin r → TauCeti.PosDefMatrix m) →
          Matrix.orthogonalGroup (Fin m) ℝ :=
        fun p ↦ assocOrth (coneConvProd p.1) (coneConvProd p.2)
      have hc1 : Measurable
          (coneConvProd : (Fin (s + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
        measurable_coneConvProd
      have hc2 : Measurable
          (coneConvProd : (Fin r → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
        measurable_coneConvProd
      have hκ_meas : Measurable κ :=
        measurable_assocOrth_apply (hc1.comp measurable_fst) (hc2.comp measurable_snd)
      have step1 : IdentDistrib
          (fun ω ↦ ((Z₀ ω, Rt ω), orthConj (κ (Z₀ ω, Rt ω)) (W ω)))
          (fun ω ↦ ((Z₀ ω, Rt ω), W ω)) P P :=
        identDistrib_prod_orthConj_of_indepFun (hZ₀_meas.prodMk hRt_meas) (hX _) hκ_meas
          hind_ZR (hinv _)
      have step2 : IdentDistrib
          (fun ω ↦ ((Z₀ ω, Rt ω), W ω))
          (fun ω ↦ ((Z₀ ω, Ut ω), W ω)) P P := by
        refine ⟨((hZ₀_meas.prodMk hRt_meas).prodMk (hX _)).aemeasurable,
          ((hZ₀_meas.prodMk hUt_meas).prodMk (hX _)).aemeasurable, ?_⟩
        have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
          (hZ₀_meas.prodMk hRt_meas).aemeasurable (hX _).aemeasurable).mp hind_ZR
        have hm2 := (indepFun_iff_map_prod_eq_prod_map_map
          (hZ₀_meas.prodMk hUt_meas).aemeasurable (hX _).aemeasurable).mp hind_ZU
        rw [hm1, hm2, ih.map_eq]
      let pack : ((Fin (s + 1) → TauCeti.PosDefMatrix m) × (Fin r → TauCeti.PosDefMatrix m)) ×
          TauCeti.PosDefMatrix m →
          (Fin (s + 1) → TauCeti.PosDefMatrix m) × (Fin (r + 1) → TauCeti.PosDefMatrix m) :=
        fun p ↦ (p.1.1, snocTuple p.1.2 p.2)
      have hpack : Measurable pack :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocTuple r).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hcomp := (step1.trans step2).comp hpack
      have hL : (pack ∘ fun ω ↦ ((Z₀ ω, Rt ω), orthConj (κ (Z₀ ω, Rt ω)) (W ω))) =
          fun ω ↦ (Z₀ ω, fun u : Fin (r + 1) ↦ restartedStep (fun k ↦ X k ω) s u.val) := by
        funext ω
        simp only [Function.comp_apply, pack]
        congr 1
        funext u
        simp only [snocTuple]
        split_ifs with hu
        · rfl
        · have hu_eq : u.val = r' + 1 := by omega
          rw [hu_eq, restartedStep_succ]
          simp only [κ, Z₀, Rt, W, r, partialConeProd_eq_coneConvProd]
      have hR : (pack ∘ fun ω ↦ ((Z₀ ω, Ut ω), W ω)) =
          fun ω ↦ (Z₀ ω, fun u : Fin (r + 1) ↦ X (s + 1 + u.val) ω) := by
        funext ω
        simp only [Function.comp_apply, pack]
        congr 1
        funext u
        simp only [snocTuple]
        split_ifs with hu
        · rfl
        · have hu_eq : u.val = r := by omega
          simp [hu_eq, W]
      rwa [hL, hR] at hcomp

private theorem identDistrib_shiftedTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (s : ℕ) :
    ∀ r : ℕ,
      IdentDistrib (fun ω (u : Fin r) ↦ X (s + 1 + u.val) ω)
        (fun ω (u : Fin r) ↦ X u.val ω) P P
  | 0 => by
    have heq : (fun ω (u : Fin 0) ↦ X (s + 1 + u.val) ω) =
        (fun ω (u : Fin 0) ↦ X u.val ω) :=
      funext fun _ ↦ funext fun u ↦ u.elim0
    rw [heq]
    exact IdentDistrib.refl (measurable_pi_iff.mpr fun u ↦ u.elim0).aemeasurable
  | r + 1 => by
    have ih := identDistrib_shiftedTuple hX hindep hident s r
    let Ut : Ω → (Fin r → TauCeti.PosDefMatrix m) := fun ω u ↦ X (s + 1 + u.val) ω
    let Xt : Ω → (Fin r → TauCeti.PosDefMatrix m) := fun ω u ↦ X u.val ω
    have hUt_meas : Measurable Ut := measurable_pi_iff.mpr fun _ ↦ hX _
    have hXt_meas : Measurable Xt := measurable_pi_iff.mpr fun _ ↦ hX _
    have hind_U : IndepFun Ut (X (s + 1 + r)) P := by
      have hf := indepFun_prefixTuple_next hX hindep (s + 1 + r)
      exact hf.comp
        (measurable_pi_iff.mpr fun (u : Fin r) ↦
          measurable_pi_apply (⟨s + 1 + u.val, by omega⟩ : Fin (s + 1 + r)))
        measurable_id
    have hind_X : IndepFun Xt (X r) P := indepFun_prefixTuple_next hX hindep r
    have hlast : IdentDistrib (X (s + 1 + r)) (X r) P P :=
      (hident (s + 1 + r)).trans (hident r).symm
    have hpair : IdentDistrib (fun ω ↦ (Ut ω, X (s + 1 + r) ω))
        (fun ω ↦ (Xt ω, X r ω)) P P := by
      refine ⟨(hUt_meas.prodMk (hX _)).aemeasurable, (hXt_meas.prodMk (hX _)).aemeasurable, ?_⟩
      have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
        hUt_meas.aemeasurable (hX _).aemeasurable).mp hind_U
      have hm2 := (indepFun_iff_map_prod_eq_prod_map_map
        hXt_meas.aemeasurable (hX _).aemeasurable).mp hind_X
      rw [hm1, hm2, ih.map_eq, hlast.map_eq]
    have hcomp := hpair.comp (measurable_snocTuple r)
    have hL : (fun p : (Fin r → TauCeti.PosDefMatrix m) × TauCeti.PosDefMatrix m ↦
          snocTuple p.1 p.2) ∘ (fun ω ↦ (Ut ω, X (s + 1 + r) ω)) =
        fun ω (u : Fin (r + 1)) ↦ X (s + 1 + u.val) ω := by
      funext ω u
      simp only [Function.comp_apply, snocTuple]
      split_ifs with hu
      · rfl
      · have hu_eq : u.val = r := by omega
        simp [hu_eq]
    have hR : (fun p : (Fin r → TauCeti.PosDefMatrix m) × TauCeti.PosDefMatrix m ↦
          snocTuple p.1 p.2) ∘ (fun ω ↦ (Xt ω, X r ω)) =
        fun ω (u : Fin (r + 1)) ↦ X u.val ω := by
      funext ω u
      simp only [Function.comp_apply, snocTuple]
      split_ifs with hu
      · rfl
      · have hu_eq : u.val = r := by omega
        simp [hu_eq]
    rwa [hL, hR] at hcomp

theorem prob_inter_restarted_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k)) (s r : ℕ)
    {S₁ : Set (Fin (s + 1) → TauCeti.PosDefMatrix m)} (hS₁ : MeasurableSet S₁)
    {S₂ : Set (Fin r → TauCeti.PosDefMatrix m)} (hS₂ : MeasurableSet S₂) :
    P.real (((fun ω (i : Fin (s + 1)) ↦ X i.val ω) ⁻¹' S₁) ∩
        ((fun ω (u : Fin r) ↦ restartedStep (fun k ↦ X k ω) s u.val) ⁻¹' S₂)) =
      P.real ((fun ω (i : Fin (s + 1)) ↦ X i.val ω) ⁻¹' S₁) *
        P.real ((fun ω (u : Fin r) ↦ X u.val ω) ⁻¹' S₂) := by
  let Z₀ : Ω → (Fin (s + 1) → TauCeti.PosDefMatrix m) := fun ω i ↦ X i.val ω
  let Rt : Ω → (Fin r → TauCeti.PosDefMatrix m) :=
    fun ω u ↦ restartedStep (fun k ↦ X k ω) s u.val
  let Ut : Ω → (Fin r → TauCeti.PosDefMatrix m) := fun ω u ↦ X (s + 1 + u.val) ω
  let Xt : Ω → (Fin r → TauCeti.PosDefMatrix m) := fun ω u ↦ X u.val ω
  have hid_pair := identDistrib_prefix_restartedTuple hX hindep hinv s r
  have hid_shift := identDistrib_shiftedTuple hX hindep hident s r
  have hind_ZU : IndepFun Z₀ Ut P := by
    let idx1 : Finset ℕ := Finset.range (s + 1)
    let idx2 : Finset ℕ := (Finset.range r).image (fun u ↦ s + 1 + u)
    have hdisj : Disjoint idx1 idx2 := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_range] at ha
      rcases Finset.mem_image.mp hb with ⟨u, _, rfl⟩
      omega
    have hf := hindep.indepFun_finset idx1 idx2 hdisj hX
    exact hf.comp
      (measurable_pi_iff.mpr fun (i : Fin (s + 1)) ↦
        measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : idx1))
      (measurable_pi_iff.mpr fun (u : Fin r) ↦
        measurable_pi_apply (⟨s + 1 + u.val,
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr u.isLt)⟩ : idx2))
  have hinter : P ((Z₀ ⁻¹' S₁) ∩ (Rt ⁻¹' S₂)) = P (Z₀ ⁻¹' S₁) * P (Xt ⁻¹' S₂) := by
    have heq1 : (Z₀ ⁻¹' S₁) ∩ (Rt ⁻¹' S₂) = (fun ω ↦ (Z₀ ω, Rt ω)) ⁻¹' (S₁ ×ˢ S₂) := rfl
    have heq2 : (Z₀ ⁻¹' S₁) ∩ (Ut ⁻¹' S₂) = (fun ω ↦ (Z₀ ω, Ut ω)) ⁻¹' (S₁ ×ˢ S₂) := rfl
    rw [heq1, hid_pair.measure_mem_eq (hS₁.prod hS₂), ← heq2,
      hind_ZU.measure_inter_preimage_eq_mul _ _ hS₁ hS₂,
      hid_shift.measure_mem_eq hS₂]
  change (P ((Z₀ ⁻¹' S₁) ∩ (Rt ⁻¹' S₂))).toReal =
    (P (Z₀ ⁻¹' S₁)).toReal * (P (Xt ⁻¹' S₂)).toReal
  rw [hinter, ENNReal.toReal_mul]

/-! ### Prefix running walk maxima, subset step sums, and order statistics -/

/-- Running Riemannian walk maximum over a finite tuple `T : Fin k → 𝒫_m` (including `I_m`). -/
def tupleWalkMax {k : ℕ} (T : Fin k → TauCeti.PosDefMatrix m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (k + 1) ↦
    riemannianDist (posDefOne m) (coneConvProd (fun i : Fin j.val ↦ T ⟨i.val, by omega⟩))

theorem measurable_tupleWalkMax (k : ℕ) :
    Measurable (tupleWalkMax : (Fin k → TauCeti.PosDefMatrix m) → ℝ) := by
  have hm : Measurable (Finset.sup' (Finset.univ : Finset (Fin (k + 1))) Finset.univ_nonempty
      (fun (j : Fin (k + 1)) (T : Fin k → TauCeti.PosDefMatrix m) ↦
        riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin j.val ↦ T ⟨i.val, by omega⟩)))) := by
    refine Finset.measurable_sup' Finset.univ_nonempty fun j _ ↦ ?_
    have hc : Measurable
        (coneConvProd : (Fin j.val → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
      measurable_coneConvProd
    exact measurable_riemannianDist.comp
      (measurable_const.prodMk
        (hc.comp
          (measurable_pi_iff.mpr fun (i : Fin j.val) ↦
            measurable_pi_apply (⟨i.val, by omega⟩ : Fin k))))
  have heq : Finset.sup' (Finset.univ : Finset (Fin (k + 1))) Finset.univ_nonempty
      (fun (j : Fin (k + 1)) (T : Fin k → TauCeti.PosDefMatrix m) ↦
        riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin j.val ↦ T ⟨i.val, by omega⟩))) = tupleWalkMax := by
    funext T
    simp only [tupleWalkMax, Finset.sup'_apply]
  rwa [heq] at hm

/-- Prefix running walk maximum `walkMaxPrefix X k` over the first `k` steps of `X`. -/
def walkMaxPrefix (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) : ℝ :=
  tupleWalkMax (fun i : Fin k ↦ X i.val)

theorem walkMaxPrefix_def (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) :
    walkMaxPrefix X k = tupleWalkMax (fun i : Fin k ↦ X i.val) := by
  unfold walkMaxPrefix; rfl

theorem walkMaxPrefix_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) :
    0 ≤ walkMaxPrefix X k := by
  have h0 := Finset.le_sup'
    (fun j : Fin (k + 1) ↦ riemannianDist (posDefOne m)
      (coneConvProd (fun i : Fin j.val ↦ X i.val)))
    (Finset.mem_univ (0 : Fin (k + 1)))
  change riemannianDist (posDefOne m) (coneConvProd (fun i : Fin 0 ↦ X i.val)) ≤
    walkMaxPrefix X k at h0
  rwa [coneConvProd_zero, riemannianDist_self] at h0

theorem walkMaxPrefix_le_of_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ j < k, riemannianDist (posDefOne m) (partialConeProd X j) ≤ B) :
    walkMaxPrefix X k ≤ B := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun idx _ ↦ ?_
  rcases idx with ⟨_ | j, hlt⟩
  · change riemannianDist (posDefOne m) (coneConvProd (fun i : Fin 0 ↦ X i.val)) ≤ B
    rw [coneConvProd_zero, riemannianDist_self]
    exact hB
  · change riemannianDist (posDefOne m) (coneConvProd (fun i : Fin (j + 1) ↦ X i.val)) ≤ B
    rw [← partialConeProd_eq_coneConvProd]
    exact h j (Nat.lt_of_succ_lt_succ hlt)

private theorem walkMaxPrefix_zero (X : ℕ → TauCeti.PosDefMatrix m) :
    walkMaxPrefix X 0 = 0 :=
  le_antisymm
    (walkMaxPrefix_le_of_nonneg X 0 le_rfl fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
    (walkMaxPrefix_nonneg X 0)

theorem riemannianDist_le_walkMaxPrefix (X : ℕ → TauCeti.PosDefMatrix m) {j k : ℕ}
    (hjk : j < k) :
    riemannianDist (posDefOne m) (partialConeProd X j) ≤ walkMaxPrefix X k := by
  have hmem := Finset.mem_univ (⟨j + 1, Nat.succ_lt_succ hjk⟩ : Fin (k + 1))
  have hle := Finset.le_sup'
    (fun idx : Fin (k + 1) ↦ riemannianDist (posDefOne m)
      (coneConvProd (fun i : Fin idx.val ↦ X i.val))) hmem
  change riemannianDist (posDefOne m) (coneConvProd (fun i : Fin (j + 1) ↦ X i.val)) ≤
    walkMaxPrefix X k at hle
  rwa [← partialConeProd_eq_coneConvProd] at hle

theorem lt_walkMaxPrefix_iff_of_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) {c : ℝ}
    (hc : 0 ≤ c) :
    c < walkMaxPrefix X k ↔
      ∃ j < k, c < riemannianDist (posDefOne m) (partialConeProd X j) := by
  constructor
  · intro hlt
    by_contra! hle
    exact not_le_of_gt hlt (walkMaxPrefix_le_of_nonneg X k hc hle)
  · rintro ⟨j, hjk, hj⟩
    exact hj.trans_le (riemannianDist_le_walkMaxPrefix X hjk)

theorem walkMaxPrefix_succ_eq_maxWalkDist (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    walkMaxPrefix X (n + 1) = maxWalkDist X n := by
  apply le_antisymm
  · refine walkMaxPrefix_le_of_nonneg X (n + 1) (maxWalkDist_nonneg X n) fun j hj ↦ ?_
    exact riemannianDist_partialConeProd_le_maxWalkDist X (Nat.le_of_lt_succ hj)
  · rw [maxWalkDist_eq_sup']
    refine Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ ?_
    exact riemannianDist_le_walkMaxPrefix X (Finset.mem_range.mp hj)

theorem subsetPowersetFilter_nonempty (k q : ℕ) :
    ((Finset.univ : Finset (Fin k)).powerset.filter fun A ↦ A.card ≤ q).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Nat.zero_le q⟩⟩

/-- Maximum sum of at most `q` step distances `d_R(I_m, T_i)` over a finite tuple
`T : Fin k → 𝒫_m`. -/
def tupleSubsetStepSum {k : ℕ} (T : Fin k → TauCeti.PosDefMatrix m) (q : ℕ) : ℝ :=
  Finset.sup' ((Finset.univ : Finset (Fin k)).powerset.filter fun A ↦ A.card ≤ q)
    (subsetPowersetFilter_nonempty k q)
    (fun A ↦ ∑ i ∈ A, riemannianDist (posDefOne m) (T i))

theorem tupleSubsetStepSum_def {k : ℕ} (T : Fin k → TauCeti.PosDefMatrix m) (q : ℕ) :
    tupleSubsetStepSum T q =
      Finset.sup' ((Finset.univ : Finset (Fin k)).powerset.filter fun A ↦ A.card ≤ q)
        (subsetPowersetFilter_nonempty k q)
        (fun A ↦ ∑ i ∈ A, riemannianDist (posDefOne m) (T i)) := by
  unfold tupleSubsetStepSum; rfl

theorem measurable_tupleSubsetStepSum (k q : ℕ) :
    Measurable (fun T : Fin k → TauCeti.PosDefMatrix m ↦ tupleSubsetStepSum T q) := by
  have hsum : ∀ A : Finset (Fin k),
      Measurable (fun T : Fin k → TauCeti.PosDefMatrix m ↦
        ∑ i ∈ A, riemannianDist (posDefOne m) (T i)) := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact measurable_const
    | insert a B ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (measurable_riemannianDist.comp
        (measurable_const.prodMk (measurable_pi_apply a))).add ih
  have hm : Measurable (Finset.sup'
      ((Finset.univ : Finset (Fin (k))).powerset.filter fun A ↦ A.card ≤ q)
      (subsetPowersetFilter_nonempty k q)
      (fun (A : Finset (Fin k)) (T : Fin k → TauCeti.PosDefMatrix m) ↦
        ∑ i ∈ A, riemannianDist (posDefOne m) (T i))) :=
    Finset.measurable_sup' (subsetPowersetFilter_nonempty k q) fun A _ ↦ hsum A
  have heq : Finset.sup'
      ((Finset.univ : Finset (Fin k)).powerset.filter fun A ↦ A.card ≤ q)
      (subsetPowersetFilter_nonempty k q)
      (fun (A : Finset (Fin k)) (T : Fin k → TauCeti.PosDefMatrix m) ↦
        ∑ i ∈ A, riemannianDist (posDefOne m) (T i)) =
      fun T ↦ tupleSubsetStepSum T q := by
    funext T
    simp only [tupleSubsetStepSum, Finset.sup'_apply]
  rwa [heq] at hm

/-- Maximum sum of at most `q` step distances among the first `k` steps of `X`. -/
def maxSubsetStepSum (X : ℕ → TauCeti.PosDefMatrix m) (k q : ℕ) : ℝ :=
  tupleSubsetStepSum (fun i : Fin k ↦ X i.val) q

theorem maxSubsetStepSum_def (X : ℕ → TauCeti.PosDefMatrix m) (k q : ℕ) :
    maxSubsetStepSum X k q = tupleSubsetStepSum (fun i : Fin k ↦ X i.val) q := by
  unfold maxSubsetStepSum; rfl

theorem maxSubsetStepSum_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (k q : ℕ) :
    0 ≤ maxSubsetStepSum X k q := by
  have hmem : (∅ : Finset (Fin k)) ∈
      (Finset.univ : Finset (Fin k)).powerset.filter (fun A ↦ A.card ≤ q) :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Nat.zero_le q⟩
  have hle := Finset.le_sup'
    (fun A : Finset (Fin k) ↦ ∑ i ∈ A, riemannianDist (posDefOne m) (X i.val)) hmem
  change (∑ i ∈ (∅ : Finset (Fin k)), riemannianDist (posDefOne m) (X i.val)) ≤
    maxSubsetStepSum X k q at hle
  rwa [Finset.sum_empty] at hle

theorem maxSubsetStepSum_zero_right (X : ℕ → TauCeti.PosDefMatrix m) (k : ℕ) :
    maxSubsetStepSum X k 0 = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le (subsetPowersetFilter_nonempty k 0)
      (fun A : Finset (Fin k) ↦ ∑ i ∈ A, riemannianDist (posDefOne m) (X i.val)) fun A hA ↦ ?_
    have h0 : A = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hA).2)
    rw [h0, Finset.sum_empty]
  · exact maxSubsetStepSum_nonneg X k 0

private theorem maxSubsetStepSum_zero_left (X : ℕ → TauCeti.PosDefMatrix m) (q : ℕ) :
    maxSubsetStepSum X 0 q = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le (subsetPowersetFilter_nonempty 0 q)
      (fun A : Finset (Fin 0) ↦ ∑ i ∈ A, riemannianDist (posDefOne m) (X i.val)) fun A _ ↦ ?_
    have h0 : A = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0
    rw [h0, Finset.sum_empty]
  · exact maxSubsetStepSum_nonneg X 0 q

/-- Sum of the `r` largest Riemannian step distances among `X 0, …, X n`, expressed via
`TauCeti.orderStatistic`. -/
def topOrderStatSum (X : ℕ → TauCeti.PosDefMatrix m) (n r : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ n + 1 - r ≤ j.val),
    TauCeti.orderStatistic j (fun i : Fin (n + 1) ↦ riemannianDist (posDefOne m) (X i.val))

theorem topOrderStatSum_def (X : ℕ → TauCeti.PosDefMatrix m) (n r : ℕ) :
    topOrderStatSum X n r =
      ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ n + 1 - r ≤ j.val),
        TauCeti.orderStatistic j
          (fun i : Fin (n + 1) ↦ riemannianDist (posDefOne m) (X i.val)) := by
  unfold topOrderStatSum
  rfl

@[simp]
theorem topOrderStatSum_zero (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    topOrderStatSum X n 0 = 0 := by
  rw [topOrderStatSum_def]
  have hempty : ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun j : Fin (n + 1) ↦ n + 1 - 0 ≤ j.val)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.sum_empty]

theorem topOrderStatSum_eq_maxSubsetStepSum (X : ℕ → TauCeti.PosDefMatrix m)
    {n r : ℕ} (hr : r ≤ n + 1) :
    topOrderStatSum X n r = maxSubsetStepSum X (n + 1) r := by
  let N := n + 1
  let y : Fin N → ℝ := fun i ↦ riemannianDist (posDefOne m) (X i.val)
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ riemannianDist_nonneg _ _
  let σ := Tuple.sort y
  let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ N - r ≤ j.val
  have hT_card : T.card = r := by
    let Tc : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < N - r
    have hcomp : (Tᶜ : Finset (Fin N)) = Tc := by
      ext j
      simp only [T, Tc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hcard_c : Tc.card = N - r := by
      rw [← Finset.card_range (N - r)]
      refine Finset.card_bij (s := Tc) (t := Finset.range (N - r))
        (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) ?_
      intro b hb
      have hblt : b < N - r := Finset.mem_range.mp hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
    have htot := Finset.card_add_card_compl T
    rw [Fintype.card_fin, hcomp, hcard_c] at htot
    omega
  apply le_antisymm
  · let A₀ : Finset (Fin N) := T.image σ
    have hA₀_card : A₀.card ≤ r := by
      rw [Finset.card_image_of_injective T σ.injective, hT_card]
    have hA₀_mem : A₀ ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun A ↦ A.card ≤ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA₀_card⟩
    have hsum : ∑ i ∈ A₀, y i = topOrderStatSum X n r := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, topOrderStatSum_def]
      simp only [TauCeti.orderStatistic_def, T, σ, y, N]
    rw [← hsum]
    exact Finset.le_sup' (fun A : Finset (Fin N) ↦ ∑ i ∈ A, y i) hA₀_mem
  · refine Finset.sup'_le (subsetPowersetFilter_nonempty N r)
      (fun A : Finset (Fin N) ↦ ∑ i ∈ A, y i) fun A hA ↦ ?_
    let B : Finset (Fin N) := A.image σ.symm
    have hB_card : B.card ≤ r := by
      rw [Finset.card_image_of_injective A σ.symm.injective]
      exact (Finset.mem_filter.mp hA).2
    have hB_sum : ∑ i ∈ A, y i = ∑ j ∈ B, y (σ j) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ σ.symm.injective h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [σ]
    have hdiff_le : ∑ j ∈ B \ T, y (σ j) ≤ ∑ j ∈ T \ B, y (σ j) := by
      by_cases hne : (B \ T).Nonempty
      · let M := (B \ T).sup' hne (fun j ↦ y (σ j))
        obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ :=
          Finset.exists_mem_eq_sup' hne (fun j ↦ y (σ j))
        have hM_nonneg : 0 ≤ M := by
          change 0 ≤ (B \ T).sup' hne (fun j ↦ y (σ j))
          rw [hb₀_eq]
          exact hy_nonneg (σ b₀)
        have hcard_diff : (B \ T).card ≤ (T \ B).card := by
          have h1 := Finset.card_inter_add_card_sdiff B T
          have h2 := Finset.card_inter_add_card_sdiff T B
          rw [Finset.inter_comm T B, hT_card] at h2
          omega
        have hupper : ∑ j ∈ B \ T, y (σ j) ≤ ((B \ T).card : ℝ) * M := by
          calc
            ∑ j ∈ B \ T, y (σ j)
              ≤ ∑ _j ∈ B \ T, M :=
                Finset.sum_le_sum fun j hj ↦ Finset.le_sup' (fun k ↦ y (σ k)) hj
            _ = ((B \ T).card : ℝ) * M := by simp
        have hlower : ((T \ B).card : ℝ) * M ≤ ∑ j ∈ T \ B, y (σ j) := by
          calc
            ((T \ B).card : ℝ) * M
              = ∑ _j ∈ T \ B, M := by simp
            _ ≤ ∑ j ∈ T \ B, y (σ j) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              change (B \ T).sup' hne (fun j ↦ y (σ j)) ≤ y (σ t)
              rw [hb₀_eq]
              have hb₀_lt : b₀.val < N - r := by
                have hnot := (Finset.mem_sdiff.mp hb₀_mem).2
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                exact hnot
              have ht_ge : N - r ≤ t.val :=
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
              exact Tuple.monotone_sort y (Fin.le_def.mpr (by omega))
        have hmid : ((B \ T).card : ℝ) * M ≤ ((T \ B).card : ℝ) * M :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hM_nonneg
        exact (hupper.trans hmid).trans hlower
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Finset.sum_nonneg fun j _ ↦ hy_nonneg (σ j)
    have hBT : ∑ j ∈ B, y (σ j) ≤ ∑ j ∈ T, y (σ j) := by
      have h1 : ∑ j ∈ B, y (σ j) = ∑ j ∈ B \ T, y (σ j) + ∑ j ∈ B ∩ T, y (σ j) := by
        conv_lhs => rw [← Finset.sdiff_union_inter B T]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter B T)
      have h2 : ∑ j ∈ T, y (σ j) = ∑ j ∈ T \ B, y (σ j) + ∑ j ∈ T ∩ B, y (σ j) := by
        conv_lhs => rw [← Finset.sdiff_union_inter T B]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter T B)
      rw [h1, h2, Finset.inter_comm T B]
      linarith
    change ∑ i ∈ A, y i ≤ topOrderStatSum X n r
    rw [hB_sum, topOrderStatSum_def]
    exact hBT.trans_eq (by simp only [TauCeti.orderStatistic_def, T, σ, y, N])

theorem topOrderStatSum_le_mul_maxStepDist (X : ℕ → TauCeti.PosDefMatrix m) (n r : ℕ) :
    topOrderStatSum X n r ≤ (r : ℝ) * maxStepDist X n := by
  let T : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦ n + 1 - r ≤ j.val
  have hT_card : T.card ≤ r := by
    have hinj : ∀ j₁ ∈ T, ∀ j₂ ∈ T,
        j₁.val - (n + 1 - r) = j₂.val - (n + 1 - r) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    have hmaps : ∀ j ∈ T, j.val - (n + 1 - r) ∈ Finset.range r := by
      intro j hj
      have h1 := (Finset.mem_filter.mp hj).2
      have h2 := j.isLt
      exact Finset.mem_range.mpr (by omega)
    calc
      T.card ≤ (Finset.range r).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = r := Finset.card_range r
  calc
    topOrderStatSum X n r
      ≤ ∑ _j ∈ T, maxStepDist X n := by
        rw [topOrderStatSum_def]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [TauCeti.orderStatistic_def]
        exact riemannianDist_le_maxStepDist X (Nat.le_of_lt_succ (Tuple.sort _ j).isLt)
    _ = (T.card : ℝ) * maxStepDist X n := by simp
    _ ≤ (r : ℝ) * maxStepDist X n :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT_card) (maxStepDist_nonneg X n)

/-! ### Prefix tail functional `ψ`, first-passage events, and core recursion inequalities -/

/-- Event in `(Fin k → 𝒫_m)` where `tupleWalkMax T - tupleSubsetStepSum T q > W`. -/
def tuplePsiSet (k q : ℕ) (W : ℝ) : Set (Fin k → TauCeti.PosDefMatrix m) :=
  {T | W < tupleWalkMax T - tupleSubsetStepSum T q}

theorem tuplePsiSet_def (k q : ℕ) (W : ℝ) :
    tuplePsiSet (m := m) k q W = {T | W < tupleWalkMax T - tupleSubsetStepSum T q} := by
  unfold tuplePsiSet; rfl

@[simp]
theorem mem_tuplePsiSet_iff (k q : ℕ) (W : ℝ) (T : Fin k → TauCeti.PosDefMatrix m) :
    T ∈ tuplePsiSet k q W ↔ W < tupleWalkMax T - tupleSubsetStepSum T q := by
  unfold tuplePsiSet; rfl

theorem measurableSet_tuplePsiSet (k q : ℕ) (W : ℝ) :
    MeasurableSet (tuplePsiSet (m := m) k q W) :=
  measurableSet_lt measurable_const
    ((measurable_tupleWalkMax k).sub (measurable_tupleSubsetStepSum k q))

/-- Tail probability functional `ψ(k, q, W) = P(walkMaxPrefix X k - maxSubsetStepSum X k q > W)`. -/
def psi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) (W : ℝ) : ℝ :=
  P.real {ω | W < walkMaxPrefix (fun i ↦ X i ω) k - maxSubsetStepSum (fun i ↦ X i ω) k q}

theorem psi_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) (W : ℝ) :
    psi P X k q W =
      P.real {ω | W < walkMaxPrefix (fun i ↦ X i ω) k - maxSubsetStepSum (fun i ↦ X i ω) k q} := by
  unfold psi; rfl

theorem psi_eq_prob_tuplePsiSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) (W : ℝ) :
    psi P X k q W =
      P.real ((fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' tuplePsiSet k q W) := by
  simp only [psi_def, tuplePsiSet_def, Set.preimage_ofPred_eq, walkMaxPrefix_def,
    maxSubsetStepSum_def]

theorem psi_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) (W : ℝ) : 0 ≤ psi P X k q W :=
  MeasureTheory.measureReal_nonneg

private theorem psi_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) (W : ℝ) :
    psi P X k q W ≤ 1 :=
  MeasureTheory.measureReal_le_one

theorem psi_antitone_W {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : ℕ → Ω → TauCeti.PosDefMatrix m) (k q : ℕ) {W₁ W₂ : ℝ}
    (hW : W₁ ≤ W₂) : psi P X k q W₂ ≤ psi P X k q W₁ := by
  refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact lt_of_le_of_lt hW hω

theorem psi_zero_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (q : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    psi P X 0 q W = 0 := by
  have hempty : {ω | W < walkMaxPrefix (fun i ↦ X i ω) 0 -
      maxSubsetStepSum (fun i ↦ X i ω) 0 q} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, walkMaxPrefix_zero, maxSubsetStepSum_zero_left, sub_zero,
      Set.mem_empty_iff_false, iff_false, not_lt]
    exact hW
  rw [psi, hempty, measureReal_empty]

theorem psi_succ_zero_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (n : ℕ) (t : ℝ) :
    psi P X (n + 1) 0 t = P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} := by
  simp only [psi, walkMaxPrefix_succ_eq_maxWalkDist, maxSubsetStepSum_zero_right, sub_zero]

/-- Tuple-space first-passage event at step `s` above threshold `t`. -/
def tupleFirstPassage (s : ℕ) (t : ℝ) : Set (Fin (s + 1) → TauCeti.PosDefMatrix m) :=
  {T | (∀ j : Fin s,
      riemannianDist (posDefOne m) (coneConvProd (fun i : Fin (j.val + 1) ↦ T ⟨i.val, by omega⟩))
        ≤ t) ∧
    t < riemannianDist (posDefOne m) (coneConvProd T)}

theorem measurableSet_tupleFirstPassage (s : ℕ) (t : ℝ) :
    MeasurableSet (tupleFirstPassage (m := m) s t) := by
  have h1 : MeasurableSet
      (⋂ j : Fin s, {T : Fin (s + 1) → TauCeti.PosDefMatrix m |
        riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin (j.val + 1) ↦ T ⟨i.val, by omega⟩)) ≤ t}) := by
    refine MeasurableSet.iInter fun j ↦ ?_
    have hc : Measurable
        (coneConvProd : (Fin (j.val + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
      measurable_coneConvProd
    exact measurableSet_le
      (measurable_riemannianDist.comp
        (measurable_const.prodMk
          (hc.comp (measurable_pi_iff.mpr fun (i : Fin (j.val + 1)) ↦
            measurable_pi_apply (⟨i.val, by omega⟩ : Fin (s + 1))))))
      measurable_const
  have hcS : Measurable
      (coneConvProd : (Fin (s + 1) → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m) :=
    measurable_coneConvProd
  have h2 : MeasurableSet
      {T : Fin (s + 1) → TauCeti.PosDefMatrix m |
        t < riemannianDist (posDefOne m) (coneConvProd T)} :=
    measurableSet_lt measurable_const (measurable_riemannianDist.comp (measurable_const.prodMk hcS))
  have heq : tupleFirstPassage (m := m) s t =
      (⋂ j : Fin s, {T : Fin (s + 1) → TauCeti.PosDefMatrix m |
        riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin (j.val + 1) ↦ T ⟨i.val, by omega⟩)) ≤ t}) ∩
      {T : Fin (s + 1) → TauCeti.PosDefMatrix m |
        t < riemannianDist (posDefOne m) (coneConvProd T)} := by
    ext T
    simp [tupleFirstPassage]
  rw [heq]
  exact h1.inter h2

/-- First-passage event that the walk first exceeds threshold `t` at step `s`. -/
def firstPassage {Ω : Type*} (X : ℕ → Ω → TauCeti.PosDefMatrix m)
    (t : ℝ) (s : ℕ) : Set Ω :=
  {ω | (∀ j < s, riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) j) ≤ t) ∧
    t < riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) s)}

theorem firstPassage_def {Ω : Type*} (X : ℕ → Ω → TauCeti.PosDefMatrix m)
    (t : ℝ) (s : ℕ) :
    firstPassage X t s =
      {ω | (∀ j < s, riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) j) ≤ t) ∧
        t < riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) s)} := by
  unfold firstPassage; rfl

@[simp]
theorem mem_firstPassage_iff {Ω : Type*} (X : ℕ → Ω → TauCeti.PosDefMatrix m)
    (t : ℝ) (s : ℕ) (ω : Ω) :
    ω ∈ firstPassage X t s ↔
      (∀ j < s, riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) j) ≤ t) ∧
        t < riemannianDist (posDefOne m) (partialConeProd (fun i ↦ X i ω) s) := by
  unfold firstPassage; rfl

theorem firstPassage_eq_preimage {Ω : Type*} (X : ℕ → Ω → TauCeti.PosDefMatrix m)
    (t : ℝ) (s : ℕ) :
    firstPassage X t s = (fun ω (i : Fin (s + 1)) ↦ X i.val ω) ⁻¹' tupleFirstPassage s t := by
  ext ω
  simp only [firstPassage, tupleFirstPassage, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · have heq : coneConvProd (fun i : Fin (j.val + 1) ↦ X i.val ω) =
          partialConeProd (fun i ↦ X i ω) j.val :=
        (partialConeProd_eq_coneConvProd (fun i ↦ X i ω) j.val).symm
      change riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin (j.val + 1) ↦ X i.val ω)) ≤ t
      rw [heq]
      exact h1 j.val j.isLt
    · have heq : coneConvProd (fun i : Fin (s + 1) ↦ X i.val ω) =
          partialConeProd (fun i ↦ X i ω) s :=
        (partialConeProd_eq_coneConvProd (fun i ↦ X i ω) s).symm
      rw [heq]
      exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h1j := h1 ⟨j, hj⟩
      have heq : coneConvProd (fun i : Fin (j + 1) ↦ X i.val ω) =
          partialConeProd (fun i ↦ X i ω) j :=
        (partialConeProd_eq_coneConvProd (fun i ↦ X i ω) j).symm
      change riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin (j + 1) ↦ X i.val ω)) ≤ t at h1j
      rwa [heq] at h1j
    · have heq : coneConvProd (fun i : Fin (s + 1) ↦ X i.val ω) =
          partialConeProd (fun i ↦ X i ω) s :=
        (partialConeProd_eq_coneConvProd (fun i ↦ X i ω) s).symm
      change t < riemannianDist (posDefOne m)
          (coneConvProd (fun i : Fin (s + 1) ↦ X i.val ω)) at h2
      rwa [heq] at h2

theorem measurableSet_firstPassage {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (t : ℝ) (s : ℕ) :
    MeasurableSet (firstPassage X t s) := by
  rw [firstPassage_eq_preimage]
  exact (measurableSet_tupleFirstPassage s t).preimage
    (measurable_pi_iff.mpr fun i ↦ hX i.val)

theorem firstPassage_pairwiseDisjoint {Ω : Type*}
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (t : ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (firstPassage X t) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h1.2 (not_lt.mpr (h2.1 s₁ hlt))
  · exact absurd h2.2 (not_lt.mpr (h1.1 s₂ hlt))

theorem exists_firstPassage_of_lt_walkMaxPrefix (X : ℕ → TauCeti.PosDefMatrix m)
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : t < walkMaxPrefix X k) :
    ∃ s < k,
      (∀ j < s, riemannianDist (posDefOne m) (partialConeProd X j) ≤ t) ∧
      t < riemannianDist (posDefOne m) (partialConeProd X s) := by
  classical
  have hex : ∃ s, t < riemannianDist (posDefOne m) (partialConeProd X s) ∧ s < k := by
    obtain ⟨j, hjk, hj⟩ := (lt_walkMaxPrefix_iff_of_nonneg X k ht).mp h
    exact ⟨j, hj, hjk⟩
  let s := Nat.find hex
  have hs_spec := Nat.find_spec hex
  refine ⟨s, hs_spec.2, fun j hj ↦ ?_, hs_spec.1⟩
  by_contra! hgt
  exact Nat.find_min hex hj ⟨hgt, hj.trans hs_spec.2⟩

theorem exists_firstPassage_Ico_of_prefix_le (X : ℕ → TauCeti.PosDefMatrix m)
    {r k : ℕ} {t : ℝ} (hpref : ∀ j < r, riemannianDist (posDefOne m) (partialConeProd X j) ≤ t)
    (hex : ∃ j, r ≤ j ∧ j < k ∧ t < riemannianDist (posDefOne m) (partialConeProd X j)) :
    ∃ s ∈ Finset.Ico r k,
      (∀ j < s, riemannianDist (posDefOne m) (partialConeProd X j) ≤ t) ∧
      t < riemannianDist (posDefOne m) (partialConeProd X s) := by
  classical
  have hex' : ∃ s, t < riemannianDist (posDefOne m) (partialConeProd X s) ∧ r ≤ s ∧ s < k := by
    rcases hex with ⟨j, hrj, hjk, hjt⟩
    exact ⟨j, hjt, hrj, hjk⟩
  let s := Nat.find hex'
  have hs := Nat.find_spec hex'
  refine ⟨s, Finset.mem_Ico.mpr ⟨hs.2.1, hs.2.2⟩, fun j hj ↦ ?_, hs.1⟩
  by_cases hjr : j < r
  · exact hpref j hjr
  · by_contra! hgt
    exact Nat.find_min hex' hj ⟨hgt, Nat.le_of_not_lt hjr, hj.trans hs.2.2⟩

theorem sum_prob_firstPassage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s ∈ Finset.range k, P.real (firstPassage X t s) =
      P.real {ω | t < walkMaxPrefix (fun i ↦ X i ω) k} := by
  have hunion : (⋃ s ∈ Finset.range k, firstPassage X t s) =
      {ω | t < walkMaxPrefix (fun i ↦ X i ω) k} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hsk, _, hs⟩
      exact hs.trans_le (riemannianDist_le_walkMaxPrefix _ hsk)
    · intro hlt
      exact exists_firstPassage_of_lt_walkMaxPrefix (fun i ↦ X i ω) ht hlt
  rw [← hunion, MeasureTheory.measureReal_biUnion_finset]
  · exact fun s₁ _ s₂ _ hne ↦ firstPassage_pairwiseDisjoint X t trivial trivial hne
  · exact fun s _ ↦ measurableSet_firstPassage hX t s

theorem sum_prob_firstPassage_Ico_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k))
    (r k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s ∈ Finset.Ico r k, P.real (firstPassage X t s) ≤
      P.real {ω | t < walkMaxPrefix (fun i ↦ X i ω) k} := by
  calc
    ∑ s ∈ Finset.Ico r k, P.real (firstPassage X t s)
      ≤ ∑ s ∈ Finset.range k, P.real (firstPassage X t s) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
          (fun _ _ _ ↦ MeasureTheory.measureReal_nonneg)
    _ = P.real {ω | t < walkMaxPrefix (fun i ↦ X i ω) k} := sum_prob_firstPassage_eq hX k ht

theorem riemannianDist_partialConeProd_le_prev_add (X : ℕ → TauCeti.PosDefMatrix m)
    {s : ℕ} {t : ℝ}
    (hprev : ∀ j < s, riemannianDist (posDefOne m) (partialConeProd X j) ≤ t) (ht : 0 ≤ t) :
    riemannianDist (posDefOne m) (partialConeProd X s) ≤
      t + riemannianDist (posDefOne m) (X s) := by
  rcases s with _ | s'
  · rw [partialConeProd_zero]
    linarith
  · rw [partialConeProd_succ]
    calc
      riemannianDist (posDefOne m) (coneConv (partialConeProd X s') (X (s' + 1)))
        ≤ riemannianDist (posDefOne m) (partialConeProd X s') +
            riemannianDist (partialConeProd X s') (coneConv (partialConeProd X s') (X (s' + 1))) :=
          riemannianDist_triangle _ _ _
      _ = riemannianDist (posDefOne m) (partialConeProd X s') +
            riemannianDist (posDefOne m) (X (s' + 1)) := by
          have h1 : partialConeProd X s' = coneConv (partialConeProd X s') (posDefOne m) :=
            (coneConv_posDefOne_right _).symm
          conv_lhs => rhs; lhs; rw [h1]
          rw [riemannianDist_coneConv_left]
      _ ≤ t + riemannianDist (posDefOne m) (X (s' + 1)) :=
          add_le_add_left (hprev s' (Nat.lt_succ_self s')) _

theorem riemannianDist_partialConeProd_add_le (X : ℕ → TauCeti.PosDefMatrix m)
    (s u : ℕ) :
    riemannianDist (posDefOne m) (partialConeProd X (s + 1 + u)) ≤
      riemannianDist (posDefOne m) (partialConeProd X s) +
        riemannianDist (posDefOne m) (partialConeProd (restartedStep X s) u) := by
  rw [partialConeProd_restartedStep X s u]
  calc
    riemannianDist (posDefOne m)
        (coneConv (partialConeProd X s) (partialConeProd (restartedStep X s) u))
      ≤ riemannianDist (posDefOne m) (partialConeProd X s) +
          riemannianDist (partialConeProd X s)
            (coneConv (partialConeProd X s) (partialConeProd (restartedStep X s) u)) :=
        riemannianDist_triangle _ _ _
    _ = riemannianDist (posDefOne m) (partialConeProd X s) +
          riemannianDist (posDefOne m) (partialConeProd (restartedStep X s) u) := by
        have h1 : partialConeProd X s = coneConv (partialConeProd X s) (posDefOne m) :=
          (coneConv_posDefOne_right _).symm
        conv_lhs => rhs; lhs; rw [h1]
        rw [riemannianDist_coneConv_left]

theorem riemannianDist_restarted_le_add (X : ℕ → TauCeti.PosDefMatrix m)
    (r' u : ℕ) :
    riemannianDist (posDefOne m) (partialConeProd (restartedStep X r') u) ≤
      riemannianDist (posDefOne m) (partialConeProd X r') +
        riemannianDist (posDefOne m) (partialConeProd X (r' + 1 + u)) := by
  have h : riemannianDist (posDefOne m) (partialConeProd (restartedStep X r') u) =
      riemannianDist (partialConeProd X r') (partialConeProd X (r' + 1 + u)) := by
    rw [partialConeProd_restartedStep X r' u]
    have h1 : partialConeProd X r' = coneConv (partialConeProd X r') (posDefOne m) :=
      (coneConv_posDefOne_right _).symm
    conv_rhs => lhs; rw [h1]
    exact (riemannianDist_coneConv_left _ _ _).symm
  rw [h]
  calc
    riemannianDist (partialConeProd X r') (partialConeProd X (r' + 1 + u))
      ≤ riemannianDist (partialConeProd X r') (posDefOne m) +
          riemannianDist (posDefOne m) (partialConeProd X (r' + 1 + u)) :=
        riemannianDist_triangle _ _ _
    _ = riemannianDist (posDefOne m) (partialConeProd X r') +
          riemannianDist (posDefOne m) (partialConeProd X (r' + 1 + u)) := by
        rw [riemannianDist_comm (partialConeProd X r') (posDefOne m)]

theorem step_add_maxSubsetStepSum_restarted_le (X : ℕ → TauCeti.PosDefMatrix m)
    {s k q : ℕ} (hsk : s < k) (hq : 1 ≤ q) :
    riemannianDist (posDefOne m) (X s) +
        maxSubsetStepSum (restartedStep X s) (k - 1 - s) (q - 1) ≤
      maxSubsetStepSum X k q := by
  refine add_le_of_le_sub_left ?_
  refine Finset.sup'_le (subsetPowersetFilter_nonempty (k - 1 - s) (q - 1))
    (fun A : Finset (Fin (k - 1 - s)) ↦
      ∑ u ∈ A, riemannianDist (posDefOne m) (restartedStep X s u.val)) fun A hA ↦ ?_
  have hA_card : A.card ≤ q - 1 := (Finset.mem_filter.mp hA).2
  let f : Fin (k - 1 - s) → Fin k := fun u ↦ ⟨s + 1 + u.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hu
    exact Fin.ext (by
      have := congrArg Fin.val hu
      simp only [f] at this
      omega)
  let sFin : Fin k := ⟨s, hsk⟩
  have hs_not_mem : sFin ∉ A.image f := by
    rw [Finset.mem_image]
    rintro ⟨u, _, hu⟩
    have := congrArg Fin.val hu
    simp only [f, sFin] at this
    omega
  let B : Finset (Fin k) := insert sFin (A.image f)
  have hB_card : B.card ≤ q := by
    rw [Finset.card_insert_of_notMem hs_not_mem, Finset.card_image_of_injective A hf_inj]
    omega
  have hB_mem : B ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun C ↦ C.card ≤ q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hB_card⟩
  have hsum_B : ∑ i ∈ B, riemannianDist (posDefOne m) (X i.val) =
      riemannianDist (posDefOne m) (X s) +
        ∑ u ∈ A, riemannianDist (posDefOne m) (restartedStep X s u.val) := by
    rw [Finset.sum_insert hs_not_mem, Finset.sum_image fun u₁ _ u₂ _ h ↦ hf_inj h]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (riemannianDist_restartedStep X s u.val).symm
  have hB_le : ∑ i ∈ B, riemannianDist (posDefOne m) (X i.val) ≤ maxSubsetStepSum X k q :=
    Finset.le_sup' (fun C : Finset (Fin k) ↦ ∑ i ∈ C, riemannianDist (posDefOne m) (X i.val))
      hB_mem
  linarith

theorem maxSubsetStepSum_restarted_add_step_le (X : ℕ → TauCeti.PosDefMatrix m)
    {r' s k q : ℕ} (hrs : r' + 1 ≤ s) (hsk : s < k) (hq : 1 ≤ q) :
    riemannianDist (posDefOne m) (X s) +
        maxSubsetStepSum (restartedStep X s) (k - 1 - s) (q - 1) ≤
      maxSubsetStepSum (restartedStep X r') (k - (r' + 1)) q := by
  refine add_le_of_le_sub_left ?_
  refine Finset.sup'_le (subsetPowersetFilter_nonempty (k - 1 - s) (q - 1))
    (fun A : Finset (Fin (k - 1 - s)) ↦
      ∑ u ∈ A, riemannianDist (posDefOne m) (restartedStep X s u.val)) fun A hA ↦ ?_
  have hA_card : A.card ≤ q - 1 := (Finset.mem_filter.mp hA).2
  let shift : ℕ := s - (r' + 1)
  let sFin : Fin (k - (r' + 1)) := ⟨shift, by omega⟩
  let f : Fin (k - 1 - s) → Fin (k - (r' + 1)) := fun u ↦ ⟨shift + 1 + u.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hu
    exact Fin.ext (by
      have := congrArg Fin.val hu
      simp only [f] at this
      omega)
  have hs_not_mem : sFin ∉ A.image f := by
    rw [Finset.mem_image]
    rintro ⟨u, _, hu⟩
    have := congrArg Fin.val hu
    simp only [f, sFin] at this
    omega
  let B : Finset (Fin (k - (r' + 1))) := insert sFin (A.image f)
  have hB_card : B.card ≤ q := by
    rw [Finset.card_insert_of_notMem hs_not_mem, Finset.card_image_of_injective A hf_inj]
    omega
  have hB_mem : B ∈ (Finset.univ : Finset (Fin (k - (r' + 1)))).powerset.filter
      (fun C ↦ C.card ≤ q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hB_card⟩
  have hs_dist : riemannianDist (posDefOne m) (restartedStep X r' shift) =
      riemannianDist (posDefOne m) (X s) := by
    rw [riemannianDist_restartedStep]
    have hidx : r' + 1 + shift = s := by omega
    rw [hidx]
  have hsum_B : ∑ i ∈ B, riemannianDist (posDefOne m) (restartedStep X r' i.val) =
      riemannianDist (posDefOne m) (X s) +
        ∑ u ∈ A, riemannianDist (posDefOne m) (restartedStep X s u.val) := by
    rw [Finset.sum_insert hs_not_mem, Finset.sum_image fun u₁ _ u₂ _ h ↦ hf_inj h, hs_dist]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [riemannianDist_restartedStep, riemannianDist_restartedStep]
    have hidx : r' + 1 + (shift + 1 + u.val) = s + 1 + u.val := by omega
    rw [hidx]
  have hB_le : ∑ i ∈ B, riemannianDist (posDefOne m) (restartedStep X r' i.val) ≤
      maxSubsetStepSum (restartedStep X r') (k - (r' + 1)) q :=
    Finset.le_sup'
      (fun C : Finset (Fin (k - (r' + 1))) ↦
        ∑ i ∈ C, riemannianDist (posDefOne m) (restartedStep X r' i.val))
      hB_mem
  linarith

end Papers.arxiv_2206_10138
