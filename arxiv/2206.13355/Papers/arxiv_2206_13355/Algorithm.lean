module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Sang T. Truong, Jeffrey
   Uhlmann, "A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint
   for Recommendation System", arXiv:2206.13355 (v2), https://arxiv.org/abs/2206.13355v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13355.Defs

/-!
# Algorithms: Learning Latent Invariance (LLI) and Tensor Completion (TCA / MCA)

Formalization of Algorithm 1 (`LLI`), Algorithm 2 (`TCA`), and the
2D special case `MCA`, together with exact step invariants, subtensor zero-mean projection,
quadratic energy dissipation, fixed-point characterization, and padded inverse-scaling identity.

## Main declarations

- `LLIState`: log-space state `(logVals, logScale, count, variance)` of Algorithm 1.
- `lliSubtensorStep`, `lliSweep`, `lliIter`, `lliOutput`: single subtensor projection update,
  full subtensor sweep, `n`-step iteration, and exponential output extraction.
- `lliSubtensorStep_invariant`, `lliSubtensorStep_sum_zero`, `lliSubtensorStep_energy_drop`,
  `lliSubtensorStep_energy_le_variance`, `lliSweep_energy_le`, `lliIter_terminates`:
  log-affine invariant, exact subtensor centering, orthogonal energy descent, and finite
  termination below any positive variance threshold.
- `lliSweep_var_eq_zero_iff_isLLISolution`: fixed-point equivalence between vanishing sweep
  variance and `IsLLISolution`.
- `tcaOfScaling`, `mcaOfScaling`: tensor completion from an LLI scaling vector.
- `tcaOfScaling_eq_inv_scale_padded`: equivalence `TCA(A, k) = Z_k^{(-1)} *_k A'_{padded}`.

## Source correspondence

- `LLIState`, `lliInit`, `lliSubtensorStep`, `lliSweep`, `lliIter`, `lliOutput`,
  `lliIter_terminates`: `main.tex` Section 3.2, Algorithm 1.
- `tcaOfScaling`, `mcaOfScaling`: `main.tex` Section 3.2,
  Algorithm 2 (`main.tex:184–202`) and Eq. (8) (`main.tex:205–207`).
- `tcaOfScaling_eq_inv_scale_padded`: `main.tex` Section 3.3.2,
  `main.tex:298` and Eq. (19) (`main.tex:300–302`).

## Source notes

None in this module; division by `|A^{obs}[p]|` in `lliResidual` is guarded so empty observed
subtensors yield step `0`.
-/

namespace Papers.arxiv_2206_13355

public section

/-- State of the iterative Learning Latent Invariance (LLI) algorithm in log space. -/
@[ext]
structure LLIState {D : ℕ} (I : Fin D → ℕ) (k : ℕ) : Type where
  /-- Current log-space tensor entries on observed positions. -/
  logVals : RTensor I
  /-- Current log-space latent scaling vector indexed by `k`-dimensional subtensors. -/
  logScale : SubtensorIdx I k → ℝ
  /-- Completed sweep counter. -/
  count : ℕ
  /-- Accumulated squared step residual `v` during the current sweep. -/
  variance : ℝ

/-- Initial log-space state for Algorithm 1 (`LLI`). -/
noncomputable def lliInit {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ) : LLIState I k where
  logVals := fun i ↦ if i ∈ obsIndices A then Real.log (A i) else 0
  logScale := fun _ ↦ 0
  count := 0
  variance := 0

theorem lliInit_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ) :
    lliInit A k =
      { logVals := fun i ↦ if i ∈ obsIndices A then Real.log (A i) else 0
        logScale := fun _ ↦ 0
        count := 0
        variance := 0 } := by
  rfl

theorem lliInit_logVals_apply {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (i : (d : Fin D) → Fin (I d)) :
    (lliInit A k).logVals i = if i ∈ obsIndices A then Real.log (A i) else 0 := by
  rfl

@[simp]
theorem lliInit_logScale_apply {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (p : SubtensorIdx I k) :
    (lliInit A k).logScale p = 0 := by rfl

/-- Mean-centering step `ρ_p = - |A^{obs}[p]|⁻¹ ∑_{i ∈ A^{obs}[p]} a[i]` on subtensor `p`. -/
noncomputable def lliResidual {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) (st : LLIState I k) : ℝ :=
  -(∑ i ∈ subtensorObsIndices A p, st.logVals i) / ((subtensorObsIndices A p).card : ℝ)

theorem lliResidual_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) (st : LLIState I k) :
    lliResidual A p st =
      -(∑ i ∈ subtensorObsIndices A p, st.logVals i) / ((subtensorObsIndices A p).card : ℝ) :=
  by rfl

/-- Single subtensor update step in Step 1 of Algorithm 1 (`LLI`). -/
noncomputable def lliSubtensorStep {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) (st : LLIState I k) : LLIState I k :=
  let ρ := lliResidual A p st
  { logVals := fun i ↦ by
      classical exact if i ∈ subtensorObsIndices A p then st.logVals i + ρ else st.logVals i
    logScale := fun q ↦ if q = p then st.logScale q + ρ else st.logScale q
    count := st.count
    variance := st.variance + ρ ^ 2 }

theorem lliSubtensorStep_logVals_apply {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) (st : LLIState I k)
    (i : (d : Fin D) → Fin (I d)) :
    (lliSubtensorStep A p st).logVals i =
      by classical
         exact if i ∈ subtensorObsIndices A p then
           st.logVals i + lliResidual A p st
         else st.logVals i := by rfl

theorem lliSubtensorStep_logScale_apply {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p q : SubtensorIdx I k) (st : LLIState I k) :
    (lliSubtensorStep A p st).logScale q =
      if q = p then st.logScale q + lliResidual A p st else st.logScale q := by rfl

@[simp]
theorem lliSubtensorStep_variance {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) (st : LLIState I k) :
    (lliSubtensorStep A p st).variance = st.variance + (lliResidual A p st) ^ 2 := by rfl

/-- Log-affine consistency invariant `a[i] = log(A[i]) + ∑_{q : i ∈ A[q]} z[q]` on `A^{obs}`. -/
def IsLogAffineState {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (st : LLIState I k) : Prop :=
  ∀ i ∈ obsIndices A, st.logVals i = logLatentShift st.logScale (fun j ↦ Real.log (A j)) i

theorem isLogAffineState_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (st : LLIState I k) :
    IsLogAffineState A k st =
      ∀ i ∈ obsIndices A, st.logVals i = logLatentShift st.logScale (fun j ↦ Real.log (A j)) i :=
  by rfl

theorem isLogAffineState_lliInit {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ) :
    IsLogAffineState A k (lliInit A k) := by
  intro i hi
  simp [lliInit_logVals_apply, hi]

theorem IsLogAffineState.subtensorStep {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {st : LLIState I k} (h : IsLogAffineState A k st) (p : SubtensorIdx I k) :
    IsLogAffineState A k (lliSubtensorStep A p st) := by
  classical
  intro i hi
  rw [lliSubtensorStep_logVals_apply, logLatentShift_apply]
  have hsum : (∑ q ∈ containingSubtensors k i, (lliSubtensorStep A p st).logScale q) =
      (∑ q ∈ containingSubtensors k i, st.logScale q) +
        if p ∈ containingSubtensors k i then lliResidual A p st else 0 := by
    have hsplit :
        (∑ q ∈ containingSubtensors k i, (lliSubtensorStep A p st).logScale q) =
          ∑ q ∈ containingSubtensors k i,
            (st.logScale q + if q = p then lliResidual A p st else 0) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [lliSubtensorStep_logScale_apply]
      split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [hsum]
  by_cases hp : memSubtensor i p
  · have hip : i ∈ subtensorObsIndices A p := mem_subtensorObsIndices.mpr ⟨hi, hp⟩
    have hpc : p ∈ containingSubtensors k i := mem_containingSubtensors.mpr hp
    simp only [hip, hpc, ↓reduceIte]
    have hi0 := h i hi
    rw [logLatentShift_apply] at hi0
    linarith
  · have hip : i ∉ subtensorObsIndices A p := by
      simp only [mem_subtensorObsIndices, hp, and_false, not_false_eq_true]
    have hpc : p ∉ containingSubtensors k i := by
      simp only [mem_containingSubtensors, hp, not_false_eq_true]
    simp only [hip, hpc, ↓reduceIte, add_zero]
    simpa [logLatentShift_apply] using h i hi

/-- After `lliSubtensorStep A p`, the observed log entries in subtensor `p` sum to `0`. -/
theorem lliSubtensorStep_sum_zero {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {p : SubtensorIdx I k} (hne : (subtensorObsIndices A p).Nonempty) (st : LLIState I k) :
    ∑ i ∈ subtensorObsIndices A p, (lliSubtensorStep A p st).logVals i = 0 := by
  classical
  have hcard : ((subtensorObsIndices A p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  calc
    (∑ i ∈ subtensorObsIndices A p, (lliSubtensorStep A p st).logVals i)
      = ∑ i ∈ subtensorObsIndices A p, (st.logVals i + lliResidual A p st) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [lliSubtensorStep_logVals_apply, hi]
    _ = (∑ i ∈ subtensorObsIndices A p, st.logVals i) +
          ((subtensorObsIndices A p).card : ℝ) * lliResidual A p st := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = 0 := by
          rw [lliResidual_def]
          field_simp [hcard]
          ring

/-- Orthogonal energy drop: each subtensor projection decreases `∑_{i ∈ A^{obs}} a[i]^2` by
`|A^{obs}[p]| * ρ_p^2`. -/
theorem lliSubtensorStep_energy_drop {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    (p : SubtensorIdx I k) (st : LLIState I k) :
    (∑ i ∈ obsIndices A, (lliSubtensorStep A p st).logVals i ^ 2) +
      ((subtensorObsIndices A p).card : ℝ) * (lliResidual A p st) ^ 2 =
      ∑ i ∈ obsIndices A, st.logVals i ^ 2 := by
  classical
  set ρ := lliResidual A p st
  have hdiff : (∑ i ∈ obsIndices A, ((lliSubtensorStep A p st).logVals i ^ 2 - st.logVals i ^ 2)) =
      ∑ i ∈ subtensorObsIndices A p, (2 * ρ * st.logVals i + ρ ^ 2) := by
    have hsub : subtensorObsIndices A p = (obsIndices A).filter fun i ↦ memSubtensor i p := by
      rw [subtensorObsIndices_def]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lliSubtensorStep_logVals_apply]
    by_cases hip : i ∈ subtensorObsIndices A p
    · have hm : memSubtensor i p := (mem_subtensorObsIndices.mp hip).2
      simp only [hip, hm, ↓reduceIte]
      ring
    · have hnot : ¬ memSubtensor i p := fun hm ↦ hip (mem_subtensorObsIndices.mpr ⟨hi, hm⟩)
      simp only [hip, ↓reduceIte, hnot, sub_self]
  have hcancel : (∑ i ∈ subtensorObsIndices A p, (2 * ρ * st.logVals i + ρ ^ 2)) +
      ((subtensorObsIndices A p).card : ℝ) * ρ ^ 2 = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    by_cases hne : (subtensorObsIndices A p).Nonempty
    · have hcard : ((subtensorObsIndices A p).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
      have hρ : ((subtensorObsIndices A p).card : ℝ) * ρ =
          -(∑ i ∈ subtensorObsIndices A p, st.logVals i) := by
        dsimp [ρ]
        rw [lliResidual_def]
        field_simp [hcard]
      calc
        2 * ρ * (∑ i ∈ subtensorObsIndices A p, st.logVals i) +
            ((subtensorObsIndices A p).card : ℝ) * ρ ^ 2 +
            ((subtensorObsIndices A p).card : ℝ) * ρ ^ 2
          = 2 * ρ * ((∑ i ∈ subtensorObsIndices A p, st.logVals i) +
              ((subtensorObsIndices A p).card : ℝ) * ρ) := by ring
        _ = 0 := by rw [hρ]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hsum_sub :
      (∑ i ∈ obsIndices A, ((lliSubtensorStep A p st).logVals i ^ 2 - st.logVals i ^ 2)) =
        (∑ i ∈ obsIndices A, (lliSubtensorStep A p st).logVals i ^ 2) -
          ∑ i ∈ obsIndices A, st.logVals i ^ 2 :=
    Finset.sum_sub_distrib _ _
  linarith

/-- One full sweep over a list of subtensors in Step 1 of Algorithm 1 (`LLI`). -/
noncomputable def lliSweep {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (order : List (SubtensorIdx I k)) (st : LLIState I k) : LLIState I k :=
  let st' := order.foldl (fun s p ↦ lliSubtensorStep A p s) { st with variance := 0 }
  { st' with count := st.count + 1 }

theorem lliSweep_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (order : List (SubtensorIdx I k)) (st : LLIState I k) :
    lliSweep A order st =
      let st' := order.foldl (fun s p ↦ lliSubtensorStep A p s) { st with variance := 0 }
      { st' with count := st.count + 1 } := by
  rfl

/-- `n` sweeps of Algorithm 1 (`LLI`) starting from `lliInit A k`. -/
noncomputable def lliIter {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) : ℕ → LLIState I k
  | 0 => lliInit A k
  | n + 1 => lliSweep A order (lliIter A k order n)

@[simp]
theorem lliIter_zero {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) :
    lliIter A k order 0 = lliInit A k := by
  rfl

@[simp]
theorem lliIter_succ {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) (n : ℕ) :
    lliIter A k order (n + 1) = lliSweep A order (lliIter A k order n) := by
  rfl

/-- Exponential output extraction `(A', Z_k)` of Algorithm 1 (`LLI`). -/
noncomputable def lliOutput {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (st : LLIState I k) : RTensor I × (SubtensorIdx I k → ℝ) :=
  (fun i ↦ if i ∈ obsIndices A then Real.exp (st.logVals i) else 0,
   fun p ↦ Real.exp (st.logScale p))

theorem lliOutput_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (st : LLIState I k) :
    lliOutput A st =
      (fun i ↦ if i ∈ obsIndices A then Real.exp (st.logVals i) else 0,
       fun p ↦ Real.exp (st.logScale p)) := by rfl

private theorem foldl_isLogAffineState {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    (order : List (SubtensorIdx I k)) {st : LLIState I k} (h : IsLogAffineState A k st) :
    IsLogAffineState A k (order.foldl (fun s p ↦ lliSubtensorStep A p s) st) := by
  induction order generalizing st with
  | nil => exact h
  | cons p ps ih => exact ih (h.subtensorStep p)

theorem IsLogAffineState.sweep {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {st : LLIState I k} (h : IsLogAffineState A k st) (order : List (SubtensorIdx I k)) :
    IsLogAffineState A k (lliSweep A order st) :=
  foldl_isLogAffineState order h

theorem isLogAffineState_lliIter {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) (n : ℕ) :
    IsLogAffineState A k (lliIter A k order n) := by
  induction n with
  | zero => exact isLogAffineState_lliInit A k
  | succ n ih => exact ih.sweep order

private theorem foldl_variance_ge {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    (l : List (SubtensorIdx I k)) (s : LLIState I k) :
    s.variance ≤ (l.foldl (fun acc q ↦ lliSubtensorStep A q acc) s).variance := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    have h1 : s.variance ≤ (lliSubtensorStep A q s).variance := by
      rw [lliSubtensorStep_variance]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact h1.trans (ih (lliSubtensorStep A q s))

private theorem lliSubtensorStep_eq_of_residual_eq_zero {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {k : ℕ} (p : SubtensorIdx I k) (st : LLIState I k)
    (hρ : lliResidual A p st = 0) :
    lliSubtensorStep A p st = st := by
  ext i
  · simp [lliSubtensorStep_logVals_apply, hρ]
  · simp [lliSubtensorStep_logScale_apply, hρ]
  · rfl
  · simp [lliSubtensorStep_variance, hρ]

private theorem foldl_variance_eq_zero_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    (order : List (SubtensorIdx I k)) (st : LLIState I k) (hv : st.variance = 0) :
    (order.foldl (fun s p ↦ lliSubtensorStep A p s) st).variance = 0 ↔
      ∀ p ∈ order, lliResidual A p st = 0 := by
  induction order generalizing st with
  | nil => simp [hv]
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro hfold
      have hge := foldl_variance_ge (A := A) ps (lliSubtensorStep A p st)
      have hle : (lliSubtensorStep A p st).variance ≤ 0 := by linarith
      rw [lliSubtensorStep_variance, hv, zero_add] at hle
      have hρ0 : lliResidual A p st = 0 := by nlinarith [sq_nonneg (lliResidual A p st)]
      rw [lliSubtensorStep_eq_of_residual_eq_zero p st hρ0] at hfold
      exact ⟨hρ0, (ih st hv).mp hfold⟩
    · rintro ⟨hρ0, hrest⟩
      rw [lliSubtensorStep_eq_of_residual_eq_zero p st hρ0]
      exact (ih st hv).mpr hrest

/-- Vanishing sweep variance on a complete subtensor order characterizes exact LLI equilibrium. -/
theorem lliSweep_var_eq_zero_iff_isLLISolution {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) {k : ℕ}
    {order : List (SubtensorIdx I k)} (hcover : ∀ p : SubtensorIdx I k, p ∈ order)
    {st : LLIState I k} (hst : IsLogAffineState A k st) :
    (lliSweep A order st).variance = 0 ↔
      IsLLISolution A k (lliOutput A st).1 (lliOutput A st).2 := by
  have hvar : (lliSweep A order st).variance = 0 ↔ ∀ p ∈ order, lliResidual A p st = 0 :=
    foldl_variance_eq_zero_iff order { st with variance := 0 } rfl
  rw [hvar, isLLISolution_iff]
  have hscale : (lliOutput A st).1 = latentScale (lliOutput A st).2 A := by
    ext i
    dsimp [lliOutput]
    by_cases hi : i ∈ obsIndices A
    · simp only [hi, ↓reduceIte]
      rw [hst i hi, exp_logLatentShift_eq_latentScale hA st.logScale hi]
    · simp only [hi, ↓reduceIte]
      have hAi : A i = 0 := by simpa using hi
      simp [hAi]
  refine ⟨fun hres ↦ ⟨hscale, fun p ↦ Real.exp_pos _, fun p ↦ ?_⟩, fun hsol p hp ↦ ?_⟩
  · have hρ0 := hres p (hcover p)
    by_cases hne : (subtensorObsIndices A p).Nonempty
    · have hcard : ((subtensorObsIndices A p).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
      rw [lliResidual_def, div_eq_zero_iff, neg_eq_zero] at hρ0
      have hsum0 : ∑ i ∈ subtensorObsIndices A p, st.logVals i = 0 := hρ0.resolve_right hcard
      calc
        ∏ i ∈ subtensorObsIndices A p, (lliOutput A st).1 i
          = ∏ i ∈ subtensorObsIndices A p, Real.exp (st.logVals i) := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hiobs : i ∈ obsIndices A := (mem_subtensorObsIndices.mp hi).1
              simp only [lliOutput, hiobs, ↓reduceIte]
        _ = Real.exp (∑ i ∈ subtensorObsIndices A p, st.logVals i) := (Real.exp_sum _ _).symm
        _ = 1 := by simp [hsum0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · by_cases hne : (subtensorObsIndices A p).Nonempty
    · have hprod1 := hsol.2.2 p
      have hexp1 : Real.exp (∑ i ∈ subtensorObsIndices A p, st.logVals i) = 1 := by
        rw [Real.exp_sum]
        convert hprod1 using 2 with i hi
        have hiobs : i ∈ obsIndices A := (mem_subtensorObsIndices.mp hi).1
        simp only [lliOutput, hiobs, ↓reduceIte]
      have hsum0 : ∑ i ∈ subtensorObsIndices A p, st.logVals i = 0 := by
        have hlog := congr_arg Real.log hexp1
        simpa [Real.log_exp, Real.log_one] using hlog
      simp [lliResidual_def, hsum0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [lliResidual_def, hne]

/-- Each subtensor projection decreases the quadratic log-entry energy by at least the squared
step residual `ρ_p^2`. -/
theorem lliSubtensorStep_energy_le_variance {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) {k : ℕ}
    (p : SubtensorIdx I k) (st : LLIState I k) :
    (∑ i ∈ obsIndices A, (lliSubtensorStep A p st).logVals i ^ 2) +
      (lliResidual A p st) ^ 2 ≤ ∑ i ∈ obsIndices A, st.logVals i ^ 2 := by
  have hdrop := lliSubtensorStep_energy_drop (A := A) p st
  by_cases hne : (subtensorObsIndices A p).Nonempty
  · have hcard : (1 : ℝ) ≤ ((subtensorObsIndices A p).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr hne
    have hsq : (lliResidual A p st) ^ 2 ≤
        ((subtensorObsIndices A p).card : ℝ) * (lliResidual A p st) ^ 2 := by
      nlinarith [sq_nonneg (lliResidual A p st)]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hρ : lliResidual A p st = 0 := by simp [lliResidual_def, hne]
    simp only [hρ, zero_pow two_ne_zero, mul_zero, add_zero] at hdrop ⊢
    exact le_of_eq hdrop

private theorem foldl_energy_le {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    (order : List (SubtensorIdx I k)) (st : LLIState I k) :
    (∑ i ∈ obsIndices A,
        (order.foldl (fun s p ↦ lliSubtensorStep A p s) st).logVals i ^ 2) +
      (order.foldl (fun s p ↦ lliSubtensorStep A p s) st).variance ≤
      (∑ i ∈ obsIndices A, st.logVals i ^ 2) + st.variance := by
  induction order generalizing st with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hstep := lliSubtensorStep_energy_le_variance A p st
    have hih := ih (lliSubtensorStep A p st)
    rw [lliSubtensorStep_variance] at hih
    linarith

/-- One full sweep decreases the quadratic log-entry energy by at least the accumulated sweep
variance. -/
theorem lliSweep_energy_le {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) {k : ℕ}
    (order : List (SubtensorIdx I k)) (st : LLIState I k) :
    (∑ i ∈ obsIndices A, (lliSweep A order st).logVals i ^ 2) +
      (lliSweep A order st).variance ≤ ∑ i ∈ obsIndices A, st.logVals i ^ 2 := by
  have h := foldl_energy_le (A := A) order { st with variance := 0 }
  simpa [lliSweep] using h

/-- The accumulated sweep variance of every iterate of the LLI loop is nonnegative. -/
theorem lliIter_variance_nonneg {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) (n : ℕ) :
    0 ≤ (lliIter A k order n).variance := by
  cases n with
  | zero => exact le_rfl
  | succ m =>
    simpa [lliIter, lliSweep] using
      foldl_variance_ge (A := A) order { lliIter A k order m with variance := 0 }

/-- The sum of sweep variances over the first `N` sweeps is bounded above by the initial
quadratic log-entry energy. -/
theorem lliIter_variance_sum_le {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) (N : ℕ) :
    (∑ m ∈ Finset.range N, (lliIter A k order (m + 1)).variance) ≤
      ∑ i ∈ obsIndices A, (lliInit A k).logVals i ^ 2 := by
  have htelescope :
      (∑ i ∈ obsIndices A, (lliIter A k order N).logVals i ^ 2) +
        (∑ m ∈ Finset.range N, (lliIter A k order (m + 1)).variance) ≤
        ∑ i ∈ obsIndices A, (lliInit A k).logVals i ^ 2 := by
    induction N with
    | zero => simp [lliIter]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := lliSweep_energy_le A order (lliIter A k order n)
      change (∑ i ∈ obsIndices A, (lliIter A k order (n + 1)).logVals i ^ 2) +
        (lliIter A k order (n + 1)).variance ≤
        ∑ i ∈ obsIndices A, (lliIter A k order n).logVals i ^ 2 at hstep
      linarith
  have hnonneg : 0 ≤ ∑ i ∈ obsIndices A, (lliIter A k order N).logVals i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- For every positive stopping threshold `ε > 0`, the LLI sweep variance eventually falls
strictly below `ε`. -/
theorem lliIter_terminates {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (order : List (SubtensorIdx I k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (lliIter A k order (N + 1)).variance < ε := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i ∈ obsIndices A, (lliInit A k).logVals i ^ 2) / ε)
  have hmul : ∑ i ∈ obsIndices A, (lliInit A k).logVals i ^ 2 < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hN
  have hlower : (N : ℝ) * ε ≤ ∑ m ∈ Finset.range N, (lliIter A k order (m + 1)).variance := by
    calc
      (N : ℝ) * ε = ∑ _m ∈ Finset.range N, ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, (lliIter A k order (m + 1)).variance :=
        Finset.sum_le_sum fun m _ ↦ h m
  have hupper := lliIter_variance_sum_le A k order N
  linarith

/-- Tensor completion `TCA(A, k)` formed from an LLI scaling vector `Z_k` (Algorithm 2):
observed entries equal `A[i]` and unobserved entries equal
`∏_{p : i ∈ A[p]} Z_k[p]⁻¹`. -/
noncomputable def tcaOfScaling {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (Z : SubtensorIdx I k → ℝ) : RTensor I :=
  fun i ↦ if i ∈ obsIndices A then A i else ∏ p ∈ containingSubtensors k i, (Z p)⁻¹

theorem tcaOfScaling_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (Z : SubtensorIdx I k → ℝ) :
    tcaOfScaling A k Z =
      fun i ↦ if i ∈ obsIndices A then A i else ∏ p ∈ containingSubtensors k i, (Z p)⁻¹ := by rfl

@[simp]
theorem tcaOfScaling_apply_of_mem_obsIndices {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {k : ℕ} (Z : SubtensorIdx I k → ℝ)
    {i : (d : Fin D) → Fin (I d)} (hi : i ∈ obsIndices A) :
    tcaOfScaling A k Z i = A i := by
  rw [congrFun (tcaOfScaling_def A k Z) i]; simp [hi]

@[simp]
theorem tcaOfScaling_apply_of_mem_unobsIndices {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {k : ℕ} (Z : SubtensorIdx I k → ℝ)
    {i : (d : Fin D) → Fin (I d)} (hi : i ∈ unobsIndices A) :
    tcaOfScaling A k Z i = ∏ p ∈ containingSubtensors k i, (Z p)⁻¹ := by
  have hnot : i ∉ obsIndices A := not_mem_obsIndices_iff_mem_unobsIndices.mpr hi
  rw [congrFun (tcaOfScaling_def A k Z) i]; simp [hnot]

/-- Matrix completion `MCA(A) ≡ TCA(A, 1)` for `2`-dimensional tensors (`D = 2`). -/
noncomputable def mcaOfScaling {I : Fin 2 → ℕ} (A : RTensor I)
    (Z : SubtensorIdx I 1 → ℝ) : RTensor I :=
  tcaOfScaling A 1 Z

theorem mcaOfScaling_def {I : Fin 2 → ℕ} (A : RTensor I)
    (Z : SubtensorIdx I 1 → ℝ) :
    mcaOfScaling A Z = tcaOfScaling A 1 Z := by rfl

/-- Padded-unity identity from the proof of Unit Consistency (`main.tex:298`, Eq. (19)): if
`A'_{pad}` agrees with `Z_k *_k A` on `A^{obs}` and equals `1` on `A^{unobs}`, then
`tcaOfScaling A k Z_k = Z_k^{(-1)} *_k A'_{pad}`. -/
theorem tcaOfScaling_eq_inv_scale_padded {D : ℕ} {I : Fin D → ℕ}
    (A : RTensor I) (k : ℕ) {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, Z p ≠ 0) :
    tcaOfScaling A k Z =
      latentScale (fun p ↦ (Z p)⁻¹)
        (fun i ↦ if i ∈ obsIndices A then latentScale Z A i else 1) := by
  ext i
  by_cases hi : i ∈ obsIndices A
  · simp only [tcaOfScaling_apply_of_mem_obsIndices Z hi, latentScale_apply, hi, ↓reduceIte]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    have hprod1 : (∏ p ∈ containingSubtensors k i, (Z p)⁻¹ * Z p) = 1 :=
      Finset.prod_eq_one fun p _ ↦ inv_mul_cancel₀ (hZ p)
    rw [hprod1, one_mul]
  · have hunobs : i ∈ unobsIndices A := not_mem_obsIndices_iff_mem_unobsIndices.mp hi
    simp only [tcaOfScaling_apply_of_mem_unobsIndices Z hunobs, latentScale_apply, hi,
      ↓reduceIte, mul_one]

end

end Papers.arxiv_2206_13355
