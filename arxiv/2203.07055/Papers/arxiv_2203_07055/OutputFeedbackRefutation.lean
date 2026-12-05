module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.OutputFeedbackBlockStep
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity of Output-Feedback Standing Hypotheses and Theorem 2 Refutations

Formalizes Section 4 / Theorem 2 (, Subsection 4.1) standing-hypothesis non-vacuity
and two refutations for Klöppelt, Berberich, Allgöwer, and Müller (`arXiv:2203.07055v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `IsFeasibleOFRepaired`, `feasibleSetOFRepaired`: `+ w̃_max`-repaired output-feedback OCP.
- `theorem2_of_literal_output_box_false`: literal  violates `y₀ ∈ 𝕐`.
- `of_standing_hypotheses_nonvacuous`: joint non-vacuity of all Theorem 2 standing hypotheses.
- `theorem2_of_repaired_recursive_feasibility_false`: repaired OCP becomes infeasible at `t = n`.

## Source correspondence
(`arXiv:2203.07055v1`), Subsection 4.1.

## Source notes

Documents two source counterexamples in Subsection 4.1: (1) omission of `+ w̃_max` in
 (`theorem2_of_literal_output_box_false`), and (2) failure of recursive
feasibility at `t = n` when `L = 2n` even with `+ w̃_max` restored
(`theorem2_of_repaired_recursive_feasibility_false`).
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix

/-! ### 1. `+ w̃_max`-repaired output-feedback OCP feasibility -/

/-- Repaired feasibility predicate for the output-feedback OCP (–
), identical to `IsFeasibleOF` except adding `+ wTildeMax` to the
`k = 0, ..., L - dim - 1` tightened output constraint . -/
def IsFeasibleOFRepaired {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar wTildeMax uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ) (xi_t : ExtIdx dim m p → ℝ)
    (z : DecisionOF m p L dim (N + 1 - (L + dim))) : Prop :=
  (∀ (k : Fin (L + dim)) (r : m),
    (Matrix.colBlockHankel nu_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, r) = z.2.2.1 k r) ∧
  (∀ (k : Fin (L + dim)) (s : p),
    (Matrix.colBlockHankel y_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, s) =
      z.2.2.2 k s + z.2.1 k s) ∧
  (∀ k : Fin dim,
    z.2.2.1 ⟨k.1, by omega⟩ = nuPast k ∧ z.2.2.2 ⟨k.1, by omega⟩ = yPast k) ∧
  (∀ k : Fin dim, z.2.2.1 (Fin.natAdd L k) = 0 ∧ z.2.2.2 (Fin.natAdd L k) = 0) ∧
  (∀ k : Fin (L - dim),
    kTilBar * (etaA ^ k.1) * ‖xi_t‖ +
      kTilBar * (∑ i : Fin k.1,
        (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
      ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
      kTilBar * disturbanceBoundOF etaA wTildeMax k.1 ≤ uMax) ∧
  (∀ k : Fin (L - dim),
    etaC * (etaA ^ k.1) * ‖xi_t‖ +
      etaC * (∑ i : Fin k.1,
        (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
      etaD * ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
      etaC * disturbanceBoundOF etaA wTildeMax k.1 + wTildeMax ≤ yMax)

/-- Feasible set of `DecisionOF` tuples for the `+ wTildeMax`-repaired output-feedback OCP. -/
def feasibleSetOFRepaired {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar wTildeMax uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ) (xi_t : ExtIdx dim m p → ℝ) :
    Set (DecisionOF m p L dim (N + 1 - (L + dim))) :=
  {z | IsFeasibleOFRepaired nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
    nuPast yPast xi_t z}

/-- Optimal value of the `+ wTildeMax`-repaired output-feedback OCP. -/
noncomputable def optimalValueOFRepaired {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ) : ℝ :=
  sInf (objectiveOF Q R lamAlpha lamSigma wTildeMax ''
    feasibleSetOFRepaired nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
      nuPast yPast xi_t)

private lemma optimalValueOFRepaired_le_of_feasible {m p : Type*} [Fintype m] [Fintype p]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {lamAlpha lamSigma wTildeMax : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hla : 0 ≤ lamAlpha) (hls : 0 ≤ lamSigma) (hw : 0 < wTildeMax)
    {nu_d : ℕ → m → ℝ} {y_d : ℕ → p → ℝ} {N L dim : ℕ}
    {etaA etaB etaC etaD kTilBar uMax yMax : ℝ} {nuPast : Fin dim → m → ℝ}
    {yPast : Fin dim → p → ℝ} {xi_t : ExtIdx dim m p → ℝ} {z₀ : DecisionOF m p L dim _}
    (hz₀ : IsFeasibleOFRepaired nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
      nuPast yPast xi_t z₀) :
    optimalValueOFRepaired Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD
      kTilBar uMax yMax nuPast yPast xi_t ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z₀ :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact objectiveOF_nonneg hQ hR hla hls hw z⟩
    ⟨z₀, hz₀, rfl⟩

/-! ### 2. Shared helpers for minimal 1-state companion systems -/

private def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
private def vec1 (c : ℝ) : Fin 1 → ℝ := fun _ ↦ c
private def compA1 (a b : ℝ) : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ :=
  extCompanionA (fun _ : Fin 1 ↦ mat1 (-a)) (fun _ : Fin 1 ↦ mat1 b)
private def compB1 : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (Fin 1) ℝ :=
  extCompanionB (0 : Matrix (Fin 1) (Fin 1) ℝ)
private def compC1 (a b : ℝ) : Matrix (Fin 1) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ :=
  extCompanionC (fun _ : Fin 1 ↦ mat1 (-a)) (fun _ : Fin 1 ↦ mat1 b)
private def compE1 : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (Fin 1) ℝ := extCompanionE
private def impulseNu : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 4 then 1 else 0
private def compXiD (a b : ℝ) : ℕ → ExtIdx 1 (Fin 1) (Fin 1) → ℝ :=
  Matrix.controlTrajectory (compA1 a b) compB1 0 impulseNu
private def compYD (a b : ℝ) : ℕ → Fin 1 → ℝ :=
  Matrix.seqLtiOutput (compC1 a b) 0 (compXiD a b) impulseNu
private lemma card_ext1 : Fintype.card (ExtIdx 1 (Fin 1) (Fin 1)) = 2 := by decide

private lemma preStab_compA1 (a b : ℝ) :
    preStabMatrixOF (extCompanionA (fun _ : Fin 1 ↦ Matrix.of fun _ _ ↦ -a)
      (fun _ : Fin 1 ↦ Matrix.of fun _ _ ↦ b))
      (extCompanionB (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = compA1 a b := by
  rw [preStabMatrixOF_def, Matrix.mul_zero, add_zero]; rfl
private lemma preStab_compC1 (a b : ℝ) :
    preStabOutputMatrixOF (extCompanionC (fun _ : Fin 1 ↦ Matrix.of fun _ _ ↦ -a)
      (fun _ : Fin 1 ↦ Matrix.of fun _ _ ↦ b))
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 = compC1 a b := by
  rw [preStabOutputMatrixOF_def, Matrix.zero_mul, add_zero]; rfl
private lemma compB1_eq : extCompanionB (0 : Matrix (Fin 1) (Fin 1) ℝ) = compB1 := rfl
private lemma compE1_eq :
    (extCompanionE : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (Fin 1) ℝ) = compE1 := rfl
private lemma impulseNu_eq : (fun k _ ↦ if k = 4 then (1 : ℝ) else 0) = impulseNu := rfl
private lemma compXiD_eq (a b : ℝ) :
    Matrix.controlTrajectory (compA1 a b) compB1 0 impulseNu = compXiD a b := rfl
private lemma compYD_eq (a b : ℝ) :
    Matrix.seqLtiOutput (compC1 a b) 0 (compXiD a b) impulseNu = compYD a b := rfl

private lemma norm_vec1 (c : ℝ) : ‖vec1 c‖ = |c| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun _ ↦ by simp [vec1])
    (by simpa [vec1] using norm_le_pi_norm (vec1 c) 0)

private lemma norm_ext1 (u y : ℝ) :
    ‖assembleExtState (fun _ : Fin 1 ↦ vec1 u) (fun _ : Fin 1 ↦ vec1 y)‖ = max |u| |y| := by
  let xi := assembleExtState (fun _ : Fin 1 ↦ vec1 u) (fun _ : Fin 1 ↦ vec1 y)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg u))).mpr ?_)
    (max_le ?_ ?_)
  · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp [assembleExtState_def, vec1]
  · simpa [xi, assembleExtState_def, vec1] using norm_le_pi_norm xi (.inl (0, 0))
  · simpa [xi, assembleExtState_def, vec1] using norm_le_pi_norm xi (.inr (0, 0))

private lemma norm_ge_of_inr {xi : ExtIdx 1 (Fin 1) (Fin 1) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : xi (Sum.inr (0, 0)) = c) : c ≤ ‖xi‖ := by
  have h1 := norm_le_pi_norm xi (Sum.inr (0, 0))
  rwa [h, Real.norm_eq_abs, abs_of_nonneg hc] at h1

private lemma compA1_entries (a b : ℝ) :
    compA1 a b (.inl (0, 0)) (.inl (0, 0)) = 0 ∧ compA1 a b (.inl (0, 0)) (.inr (0, 0)) = 0 ∧
    compA1 a b (.inr (0, 0)) (.inl (0, 0)) = b ∧ compA1 a b (.inr (0, 0)) (.inr (0, 0)) = a := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · change (if (0 : Fin 1).1 + 1 = (0 : Fin 1).1 ∧ (0 : Fin 1) = 0 then (1 : ℝ) else 0) = 0; simp
  · change (if (0 : Fin 1).1 + 1 = 1 then b else 0) = b; simp
  · change (if (0 : Fin 1).1 + 1 < 1 then
      if (0 : Fin 1).1 + 1 = (0 : Fin 1).1 ∧ (0 : Fin 1) = 0 then (1 : ℝ) else 0
      else -mat1 (-a) 0 0) = a; simp [mat1]
private lemma compB1_entries : compB1 (.inl (0, 0)) 0 = 1 ∧ compB1 (.inr (0, 0)) 0 = 0 := by
  refine ⟨?_, ?_⟩
  · change (if (0 : Fin 1).1 + 1 = 1 ∧ (0 : Fin 1) = 0 then (1 : ℝ) else 0) = 1; simp
  · change (if (0 : Fin 1).1 + 1 = 1 then (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 else 0) = 0; simp
private lemma compC1_entries (a b : ℝ) :
    compC1 a b 0 (.inl (0, 0)) = b ∧ compC1 a b 0 (.inr (0, 0)) = a :=
  ⟨rfl, by change -mat1 (-a) 0 0 = a; simp [mat1]⟩
private lemma compE1_entry : compE1 (.inr (0, 0)) 0 = 1 := by
  change (if (0 : Fin 1).1 + 1 = 1 ∧ (0 : Fin 1) = 0 then (1 : ℝ) else 0) = 1; simp

private lemma compA1_mulVec_inl (a b : ℝ) (xi : ExtIdx 1 (Fin 1) (Fin 1) → ℝ) :
    (compA1 a b *ᵥ xi) (.inl (0, 0)) = 0 := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, compA1_entries]
private lemma compA1_mulVec_inr (a b : ℝ) (xi : ExtIdx 1 (Fin 1) (Fin 1) → ℝ) :
    (compA1 a b *ᵥ xi) (.inr (0, 0)) = b * xi (.inl (0, 0)) + a * xi (.inr (0, 0)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, compA1_entries]
private lemma compB1_mulVec_inl (u : Fin 1 → ℝ) : (compB1 *ᵥ u) (.inl (0, 0)) = u 0 := by
  simp [mulVec, dotProduct, compB1_entries]
private lemma compB1_mulVec_inr (u : Fin 1 → ℝ) : (compB1 *ᵥ u) (.inr (0, 0)) = 0 := by
  simp [mulVec, dotProduct, compB1_entries]
private lemma compC1_mulVec (a b : ℝ) (xi : ExtIdx 1 (Fin 1) (Fin 1) → ℝ) :
    (compC1 a b *ᵥ xi) 0 = b * xi (.inl (0, 0)) + a * xi (.inr (0, 0)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, compC1_entries]
private lemma compE1_mulVec_inr (w : Fin 1 → ℝ) : (compE1 *ᵥ w) (.inr (0, 0)) = w 0 := by
  simp [mulVec, dotProduct, compE1_entry]

private lemma maxRowL1Norm_compC1 (a b : ℝ) : Matrix.maxRowL1Norm (compC1 a b) = |b| + |a| :=
  le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨by positivity, fun s ↦ by
    rw [Fin.eq_zero s]
    simp [Matrix.rowL1Norm_def, Fintype.sum_sum_type, Fintype.sum_prod_type, compC1_entries]⟩)
    (le_trans (by
      simp [Matrix.rowL1Norm_def, Fintype.sum_sum_type, Fintype.sum_prod_type, compC1_entries])
      (Matrix.rowL1Norm_le_maxRowL1Norm (compC1 a b) 0))

private lemma maxRowL1Norm_zero_local {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Matrix.maxRowL1Norm (0 : Matrix ι κ ℝ) = 0 :=
  le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨le_rfl, fun _ ↦ by
    simp [Matrix.rowL1Norm_def]⟩) (Matrix.maxRowL1Norm_nonneg _)

private lemma isControllable_fin1 (a b : ℝ) (hb : b ≠ 0) :
    Matrix.IsControllable (mat1 a) (mat1 b) := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
  rw [show x = (x 0 / b) • (mat1 b *ᵥ vec1 1) by
    ext i; rw [Fin.eq_zero i]; simp [mat1, vec1, mulVec, dotProduct]; field_simp]
  exact Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule _ _ _)

private lemma isObservable_fin1 (a : ℝ) : Matrix.IsObservable (mat1 a) (mat1 1) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx; ext i; rw [Fin.eq_zero i]
  simpa [mat1, mulVec, dotProduct] using congrFun (hx 0) 0

private lemma isControllable_comp1 (a b : ℝ) (hb : b ≠ 0) :
    Matrix.IsControllable (compA1 a b) compB1 := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro xi _
  let v1 := compB1 *ᵥ vec1 1; let v2 := (compA1 a b ^ 1 * compB1) *ᵥ vec1 1
  have hv2 : v2 = compA1 a b *ᵥ v1 := by simp [v1, v2, Matrix.mulVec_mulVec]
  have hv1l : v1 (.inl (0, 0)) = 1 := by simp [v1, compB1_mulVec_inl, vec1]
  have hv1r : v1 (.inr (0, 0)) = 0 := by simp [v1, compB1_mulVec_inr]
  have hv2l : v2 (.inl (0, 0)) = 0 := hv2 ▸ compA1_mulVec_inl _ _ _
  have hv2r : v2 (.inr (0, 0)) = b := by rw [hv2, compA1_mulVec_inr, hv1l, hv1r]; ring
  rw [show xi = xi (.inl (0, 0)) • v1 + (xi (.inr (0, 0)) / b) • v2 by
    ext (⟨i, r⟩ | ⟨i, s⟩) <;>
      [rw [Fin.eq_zero i, Fin.eq_zero r]; rw [Fin.eq_zero i, Fin.eq_zero s]]
    · simp [hv1l, hv2l]
    · simp [hv1r, hv2r]; field_simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule _ _ _))
    (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _))

private lemma impulseNu_pe5 : Matrix.IsColPersistentlyExciting impulseNu 5 5 := by
  rw [Matrix.isColPersistentlyExciting_iff_mulVec_surjective]; intro v
  refine ⟨fun j ↦ v (⟨4 - j.1, by omega⟩, 0), ?_⟩
  ext ⟨i, r⟩; rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply,
    Finset.sum_eq_single (⟨4 - i.1, by omega⟩ : Fin 5)]
  · simp [impulseNu, show i.1 + (4 - i.1) = 4 by omega, show 4 - (4 - i.1) = i.1 by omega]
  · intro j _ hj; simp [impulseNu, show i.1 + j.1 ≠ 4 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma impulseNu_pe4 : Matrix.IsColPersistentlyExciting impulseNu 4 6 :=
  impulseNu_pe5.mono_totalLength (by omega) (by omega) (by omega)

private lemma compXiD_zero_of_le_four (a b : ℝ) : ∀ k ≤ 4, compXiD a b k = 0 := fun k hk ↦ by
  induction k with
  | zero => simp [compXiD]
  | succ k ih =>
    rw [compXiD, Matrix.controlTrajectory_succ]
    have hnu : impulseNu k = 0 := by ext r; simp [impulseNu, show k ≠ 4 by omega]
    change compA1 a b *ᵥ compXiD a b k + compB1 *ᵥ impulseNu k = 0
    rw [ih (by omega), hnu, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

private lemma compXiD_succ (a b : ℝ) (k : ℕ) :
    compXiD a b (k + 1) (.inl (0, 0)) = impulseNu k 0 ∧
    compXiD a b (k + 1) (.inr (0, 0)) =
      b * compXiD a b k (.inl (0, 0)) + a * compXiD a b k (.inr (0, 0)) := by
  simp [compXiD, Matrix.controlTrajectory_succ, compA1_mulVec_inl, compA1_mulVec_inr,
    compB1_mulVec_inl, compB1_mulVec_inr]

private lemma compYD_vals (a b : ℝ) :
    compYD a b 3 0 = 0 ∧ compYD a b 4 0 = 0 ∧
    compYD a b 5 0 = b ∧ compYD a b 6 0 = a * b ∧ compYD a b 7 0 = a * (a * b) := by
  have h4 := compXiD_zero_of_le_four a b 4 le_rfl
  obtain ⟨h5l, h5r⟩ := compXiD_succ a b 4; obtain ⟨h6l, h6r⟩ := compXiD_succ a b 5
  obtain ⟨h7l, h7r⟩ := compXiD_succ a b 6
  simp only [h4, Pi.zero_apply, mul_zero, add_zero, impulseNu, ↓reduceIte] at h5l h5r
  simp only [h5l, h5r, impulseNu, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte] at h6l h6r
  simp only [h6l, h6r, impulseNu, show (6 : ℕ) ≠ 4 by omega, ↓reduceIte] at h7l h7r
  exact ⟨by simp [compYD, compXiD_zero_of_le_four a b 3 (by omega)], by simp [compYD, h4],
    by simp [compYD, compC1_mulVec, h5l, h5r], by simp [compYD, compC1_mulVec, h6l, h6r],
    by simp [compYD, compC1_mulVec, h7l, h7r]⟩

private lemma isDisturbedExtTrajectory_comp (a b : ℝ) (N : ℕ) :
    IsDisturbedExtTrajectory (compA1 a b) compB1 (compC1 a b) 0 compE1
      (compXiD a b) impulseNu (compYD a b) 0 N :=
  ⟨fun k _ ↦ by simp [compXiD, Matrix.controlTrajectory_succ], fun k _ ↦ by simp [compYD]⟩

private lemma isDiffOpTrajectory_comp (a b : ℝ) (N : ℕ) :
    IsDiffOpTrajectory 1 (fun _ : Fin 1 ↦ mat1 (-a)) (fun _ : Fin 1 ↦ mat1 b) 0
      impulseNu (compYD a b) 0 N := fun k hk _ ↦ by
  rcases k with _ | r; · omega
  ext s; rw [Fin.eq_zero s]; obtain ⟨h1, h2⟩ := compXiD_succ a b r
  have hstep := (extCompanion_step_eq (fun _ : Fin 1 ↦ mat1 (-a)) (fun _ : Fin 1 ↦ mat1 b) 0
    (fun j ↦ impulseNu (r + 1 - 1 + j.1)) (fun j ↦ compYD a b (r + 1 - 1 + j.1))
    (impulseNu (r + 1)) 0).2
  have hyd : compYD a b (r + 1) 0 = b * impulseNu r 0 + a * compYD a b r 0 := by
    simp only [compYD, Matrix.seqLtiOutput_def, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply,
      add_zero, compC1_mulVec, h1, h2]
  simp only [Pi.zero_apply]; rw [← hstep, hyd]
  change _ = (compC1 a b *ᵥ assembleExtState (fun j ↦ impulseNu (r + 1 - 1 + j.1))
    (fun j ↦ compYD a b (r + 1 - 1 + j.1)) +
    (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ impulseNu (r + 1) + 0) 0
  simp [compC1_mulVec, assembleExtState_def]

private lemma comp_cPe_pos (a b : ℝ) (hb : b ≠ 0) :
    0 < cPeConstant impulseNu (compXiD a b) 3 9 :=
  cPeConstant_pos_of_pe (isControllable_comp1 a b hb) (by rw [card_ext1]; omega) (by omega)
    (by rw [card_ext1]; omega) (fun k _ ↦ Matrix.controlTrajectory_succ _ _ _ _ k)
    (by rw [card_ext1]; exact impulseNu_pe5)

private def diagExt1 (d1 d2 : ℝ) :
    Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ d1) (fun _ ↦ 0))
    (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ d2)) i j
private lemma diagExt1_two : diagExt1 2 2 = 2 • (1 : Matrix _ _ ℝ) := by
  ext (⟨i, r⟩ | ⟨i, s⟩) (⟨j, r'⟩ | ⟨j, s'⟩) <;>
    [rw [Fin.eq_zero i, Fin.eq_zero r, Fin.eq_zero j, Fin.eq_zero r']; skip; skip;
     rw [Fin.eq_zero i, Fin.eq_zero s, Fin.eq_zero j, Fin.eq_zero s']] <;> simp [diagExt1]
private lemma diagExt1_quad (d1 d2 : ℝ) (v : ExtIdx 1 (Fin 1) (Fin 1) → ℝ) :
    v ⬝ᵥ (diagExt1 d1 d2 *ᵥ v) = d1 * v (.inl (0, 0)) ^ 2 + d2 * v (.inr (0, 0)) ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
    diagExt1, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]; ring
private lemma diagExt1_posDef {d1 d2 : ℝ} (h1 : 0 < d1) (h2 : 0 < d2) :
    (diagExt1 d1 d2).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext (⟨i, r⟩ | ⟨i, s⟩) (⟨j, r'⟩ | ⟨j, s'⟩) <;> simp [diagExt1], fun x hx ↦ ?_⟩
  set u := x (.inl (0, 0)); set y := x (.inr (0, 0))
  have hxy : u ≠ 0 ∨ y ≠ 0 := by_contra fun h ↦ hx <| by
    push Not at h; ext (⟨i, r⟩ | ⟨i, s⟩)
    · rw [Fin.eq_zero i, Fin.eq_zero r]; exact h.1
    · rw [Fin.eq_zero i, Fin.eq_zero s]; exact h.2
  rw [show star x ⬝ᵥ (diagExt1 d1 d2 *ᵥ x) = d1 * u ^ 2 + d2 * y ^ 2 by
    simpa [star_trivial] using diagExt1_quad d1 d2 x]
  rcases hxy with h | h <;> positivity [sq_pos_iff.mpr h]
private lemma diagExt1_lyap {a b d1 d2 : ℝ}
    (h : ∀ u y : ℝ, u ^ 2 + y ^ 2 + d2 * (b * u + a * y) ^ 2 ≤ d1 * u ^ 2 + d2 * y ^ 2) :
    IsIossLyapMatrixOF (compA1 a b) (diagExt1 d1 d2) := fun xi ↦ by
  set u := xi (.inl (0, 0)); set y := xi (.inr (0, 0))
  have h1 : (∑ idx : ExtIdx 1 (Fin 1) (Fin 1), (xi idx) ^ 2) = u ^ 2 + y ^ 2 := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, u, y]
  rw [h1, diagExt1_quad, diagExt1_quad, compA1_mulVec_inl, compA1_mulVec_inr]
  linarith only [h u y, show d1 * 0 ^ 2 = 0 by ring]

private lemma optimalValueOF_le_of_feasible {m p : Type*} [Fintype m] [Fintype p]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {lamAlpha lamSigma wTildeMax : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hla : 0 ≤ lamAlpha) (hls : 0 ≤ lamSigma) (hw : 0 < wTildeMax)
    {nu_d : ℕ → m → ℝ} {y_d : ℕ → p → ℝ} {N L dim : ℕ}
    {etaA etaB etaC etaD kTilBar uMax yMax : ℝ} {nuPast : Fin dim → m → ℝ}
    {yPast : Fin dim → p → ℝ} {xi_t : ExtIdx dim m p → ℝ} {z₀ : DecisionOF m p L dim _}
    (hz₀ : IsFeasibleOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
      nuPast yPast xi_t z₀) :
    optimalValueOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD kTilBar
      uMax yMax nuPast yPast xi_t ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z₀ :=
  csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact objectiveOF_nonneg hQ hR hla hls hw z⟩
    ⟨z₀, hz₀, rfl⟩

private lemma wTildeMax_bounds {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let w := min a (min b (min c d))
    0 < w ∧ w ≤ min b c ∧ w ≤ a ∧ w ≤ d :=
  ⟨lt_min ha (lt_min hb (lt_min hc hd)), le_min (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
    min_le_left _ _, le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩

/-! ### 3. Disproof A: literal  violates `y₀ ∈ 𝕐` -/

private noncomputable def refA_alpha0 : Fin 7 → ℝ := fun j ↦
  match j.1 with | 3 => -(1 / 2) | 4 => 8 / 3 | 5 => 32 / 3 | _ => 0
private noncomputable def refA_nuBar0 : Fin 3 → Fin 1 → ℝ := fun k _ ↦
  match k.1 with | 0 => 8 / 3 | 1 => -(1 / 2) | _ => 0
private noncomputable def refA_yBar0 : Fin 3 → Fin 1 → ℝ := fun k _ ↦
  match k.1 with | 0 => 8 / 3 | 1 => 1 | _ => 0

private lemma refA_hankel_nu (k : Fin 3) (r : Fin 1) :
    (Matrix.colBlockHankel impulseNu 3 7 *ᵥ refA_alpha0) (k, r) = refA_nuBar0 k r := by
  rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply, Fin.sum_univ_seven]
  fin_cases k <;> simp [impulseNu, refA_alpha0, refA_nuBar0]

private lemma refA_hankel_y (k : Fin 3) (s : Fin 1) :
    (Matrix.colBlockHankel (compYD (1 / 8) (1 / 4)) 3 7 *ᵥ refA_alpha0) (k, s) =
      refA_yBar0 k s + (0 : Fin 3 → Fin 1 → ℝ) k s := by
  rw [Fin.eq_zero s, Matrix.colBlockHankel_mulVec_apply, Fin.sum_univ_seven]
  obtain ⟨h3, h4, h5, h6, h7⟩ := compYD_vals (1 / 8) (1 / 4)
  fin_cases k <;> simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero,
    refA_alpha0, mul_zero, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod, mul_neg, zero_add,
    Nat.mod_succ, refA_yBar0, Pi.zero_apply, h3, h4, h5, h6, h7] <;> norm_num

private lemma refA_feasible_z0 (wTildeMax : ℝ) :
    let uPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 8 / 3
    let yPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 8 / 3
    IsFeasibleOF impulseNu (compYD (1 / 8) (1 / 4)) 9 2 1
      (Matrix.maxRowL1Norm (compA1 (1 / 8) (1 / 4))) (Matrix.maxRowL1Norm compB1)
      (Matrix.maxRowL1Norm (compC1 (1 / 8) (1 / 4)))
      (Matrix.maxRowL1Norm (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.maxRowL1Norm (0 : Matrix (Fin 1) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ))
      wTildeMax 10 1 uPast₀ yPast₀ (assembleExtState uPast₀ yPast₀)
      (refA_alpha0, 0, refA_nuBar0, refA_yBar0) := by
  refine ⟨refA_hankel_nu, refA_hankel_y, fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩,
    fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩, fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k
  · simp only [maxRowL1Norm_zero_local, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, add_zero, zero_add, disturbanceBoundOF_zero]
    change ‖vec1 (-(1 / 2))‖ ≤ 10; rw [norm_vec1]; norm_num
  · have hxi0 : ‖assembleExtState (fun _ _ : Fin 1 ↦ (8 / 3 : ℝ))
        (fun _ _ : Fin 1 ↦ 8 / 3)‖ = 8 / 3 := by
      change ‖assembleExtState (fun _ : Fin 1 ↦ vec1 (8 / 3)) (fun _ ↦ vec1 (8 / 3))‖ = 8 / 3
      rw [norm_ext1]; norm_num
    simp only [maxRowL1Norm_compC1, maxRowL1Norm_zero_local, pow_zero, mul_one,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, zero_mul,
      disturbanceBoundOF_zero, hxi0]; norm_num

/-- **Refutation A of Theorem 2**: on a minimal controllable/observable 1-state
system (`A = 1/8`, `B = 1/4`, `C = 1`, `D = 0`, `L = 2`, `N = 9`, `P_W = 2 I`) with PE impulse
data, for all `γ > 0`, `V_ROA ≥ 3 + 29 γ`, `λ_α, λ_σ, w̄_max, c̄_{pe} > 0` and
`w̃_max = min (1/4) (min w̄_max (min (c̄_{pe}/c_{pe}) (1/(1 + 122 λ_α))))`, there exist valid
initial windows with `V₀ ≤ V_ROA` and `‖w̃_t‖_∞ ≤ w̃_max` such that every optimal literal solution
`zStar` yields `y₀ = 1 + w̃_max ∉ 𝕐` (violating ). -/
theorem theorem2_of_literal_output_box_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 8 : ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ACoeff : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ -(1 / 8 : ℝ)
    let BCoeff : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    let KTilde : Matrix (Fin 1) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ := 0
    let BTilde := extCompanionB D
    let ATildeK := preStabMatrixOF (extCompanionA ACoeff BCoeff) BTilde KTilde
    let CTildeK := preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde
    let ETilde : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (Fin 1) ℝ := extCompanionE
    let P_W : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ := 2 • 1
    let etaA := Matrix.maxRowL1Norm ATildeK
    let etaB := Matrix.maxRowL1Norm BTilde
    let etaC := Matrix.maxRowL1Norm CTildeK
    let etaD := Matrix.maxRowL1Norm D
    let kTilBar := Matrix.maxRowL1Norm KTilde
    let uMax : ℝ := 10; let yMax : ℝ := 1; let L : ℕ := 2; let N : ℕ := 9
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 4 then 1 else 0
    let xi_d : ℕ → ExtIdx 1 (Fin 1) (Fin 1) → ℝ :=
      Matrix.controlTrajectory ATildeK BTilde 0 nu_d
    let y_d : ℕ → Fin 1 → ℝ := Matrix.seqLtiOutput CTildeK D xi_d nu_d
    let cPe := cPeConstant nu_d xi_d (L + 1) N
    Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ Matrix.IsControllable ATildeK BTilde ∧
    P_W.PosDef ∧ IsIossLyapMatrixOF ATildeK P_W ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 2 * 1) (N + 1 - (L + 2 * 1)) ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 3 * 1) (N + 1 - (L + 3 * 1)) ∧
    IsDisturbedExtTrajectory ATildeK BTilde CTildeK D ETilde xi_d nu_d y_d 0 N ∧
    IsDiffOpTrajectory 1 ACoeff BCoeff D nu_d y_d 0 N ∧ 0 < cPe ∧
    ∀ (gamma V_ROA lamAlpha lamSigma wBar cPeBar : ℝ),
      0 < gamma → 3 + 29 * gamma ≤ V_ROA →
      0 < lamAlpha → 0 < lamSigma → 0 < wBar → 0 < cPeBar →
      let wTildeMax := min (1 / 4) (min wBar (min (cPeBar / cPe) (1 / (1 + 122 * lamAlpha))))
      0 < wTildeMax ∧ wTildeMax ≤ min wBar (cPeBar / cPe) ∧
      ∃ (uPast₀ : Fin 1 → Fin 1 → ℝ) (yPast₀ : Fin 1 → Fin 1 → ℝ) (wTilde : ℕ → Fin 1 → ℝ),
        let xi₀ := assembleExtState uPast₀ yPast₀
        (∀ t : ℕ, inDisturbanceBox wTildeMax (wTilde t)) ∧
        (∃ z₀, IsFeasibleOF nu_d y_d N L 1 etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
          uPast₀ yPast₀ xi₀ z₀) ∧
        (∃ zStar, IsOptimalOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
          etaA etaB etaC etaD kTilBar uMax yMax uPast₀ yPast₀ xi₀ zStar) ∧
        compositeLyapWeightedOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
          etaA etaB etaC etaD kTilBar uMax yMax gamma P_W uPast₀ yPast₀ xi₀ ≤ V_ROA ∧
        (∀ zStar, IsOptimalOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
          etaA etaB etaC etaD kTilBar uMax yMax uPast₀ yPast₀ xi₀ zStar →
          ¬ inOutputBox yMax
            (CTildeK *ᵥ xi₀ + D *ᵥ zStar.2.2.1 ⟨1 + 0, by omega⟩ + wTilde 0)) := by
  dsimp only
  rw [preStab_compA1, preStab_compC1, compB1_eq, compE1_eq, impulseNu_eq, compXiD_eq, compYD_eq]
  have hcPe_pos := comp_cPe_pos (1 / 8) (1 / 4) (by norm_num)
  have hPW_lyap : IsIossLyapMatrixOF (compA1 (1 / 8) (1 / 4)) (2 • 1) := diagExt1_two ▸
    diagExt1_lyap fun u y ↦ by nlinarith [sq_nonneg (u - 2 * y), sq_nonneg u, sq_nonneg y]
  refine ⟨isControllable_fin1 (1 / 8) (1 / 4) (by norm_num), isObservable_fin1 (1 / 8),
    isControllable_comp1 (1 / 8) (1 / 4) (by norm_num), Matrix.PosDef.one.smul (by norm_num),
    hPW_lyap, impulseNu_pe4, impulseNu_pe5, isDisturbedExtTrajectory_comp (1 / 8) (1 / 4) 9,
    isDiffOpTrajectory_comp (1 / 8) (1 / 4) 9, hcPe_pos, ?_⟩
  intro gamma V_ROA lamAlpha lamSigma wBar cPeBar hgamma hV hla hls hwBar hcPeBar
  set cPe := cPeConstant impulseNu (compXiD (1 / 8) (1 / 4)) (2 + 1) 9
  set wTildeMax := min (1 / 4 : ℝ) (min wBar (min (cPeBar / cPe) (1 / (1 + 122 * lamAlpha))))
  obtain ⟨hwMax_pos, hwMax_le_pair, _, hwMax_le_lam⟩ := wTildeMax_bounds (a := (1 / 4 : ℝ))
    (c := cPeBar / cPe) (d := 1 / (1 + 122 * lamAlpha)) (by norm_num) hwBar
    (div_pos hcPeBar hcPe_pos) (by positivity)
  refine ⟨hwMax_pos, hwMax_le_pair, ?_⟩
  let uPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 8 / 3
  let yPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 8 / 3
  let wTilde : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then wTildeMax else 0
  let z₀ : DecisionOF (Fin 1) (Fin 1) 2 1 7 := (refA_alpha0, 0, refA_nuBar0, refA_yBar0)
  have hz₀ := refA_feasible_z0 wTildeMax
  refine ⟨uPast₀, yPast₀, wTilde, fun t ↦ ?_, ⟨z₀, hz₀⟩,
    exists_optimal_of Matrix.PosDef.one Matrix.PosDef.one hla hls hwMax_pos _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ ⟨z₀, hz₀⟩, ?_, ?_⟩
  · rw [inDisturbanceBox_iff]; change ‖vec1 (if t = 0 then wTildeMax else 0)‖ ≤ wTildeMax
    rw [norm_vec1]; split_ifs
    · rw [abs_of_pos hwMax_pos]
    · rw [abs_zero]; exact hwMax_pos.le
  · have hJ_le := optimalValueOF_le_of_feasible Matrix.PosDef.one Matrix.PosDef.one hla.le hls.le
      hwMax_pos hz₀
    have hobj : objectiveOF (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 lamAlpha lamSigma wTildeMax z₀ =
        5 / 4 + lamAlpha * wTildeMax * (4361 / 36) := by
      simp only [objectiveOF_def, stageCostOF_def, z₀, refA_nuBar0, refA_yBar0, refA_alpha0,
        Fin.sum_univ_two, Fin.sum_univ_seven, dotProduct, Matrix.one_mulVec, Fin.sum_univ_one,
        Pi.zero_apply, mul_zero, add_zero]; norm_num
    have hlam : lamAlpha * wTildeMax * (4361 / 36) ≤ 1 := by
      calc lamAlpha * wTildeMax * (4361 / 36) ≤ lamAlpha * (1 / (1 + 122 * lamAlpha)) * 122 := by
            gcongr; norm_num
        _ = (122 * lamAlpha) / (1 + 122 * lamAlpha) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hW : iossLyapWeightedOF (2 • (1 : Matrix _ _ ℝ)) (assembleExtState uPast₀ yPast₀) =
        256 / 9 := by
      rw [iossLyapWeightedOF_def, ← diagExt1_two, diagExt1_quad]
      simp only [assembleExtState_def, Sum.elim_inl, Sum.elim_inr, uPast₀, yPast₀]; norm_num
    rw [compositeLyapWeightedOF_def, hW]; nlinarith only [hJ_le, hobj, hlam, hgamma, hV]
  · intro zStar _ hbox; rw [inOutputBox_iff] at hbox
    set y₀ := compC1 (1 / 8) (1 / 4) *ᵥ assembleExtState uPast₀ yPast₀ +
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ zStar.2.2.1 ⟨1 + 0, by omega⟩ + wTilde 0
    have hy0 : y₀ 0 = 1 + wTildeMax := by
      simp only [y₀, Pi.add_apply, Matrix.zero_mulVec, add_zero, compC1_mulVec,
        assembleExtState_def, Sum.elim_inl, Sum.elim_inr, uPast₀, yPast₀, wTilde, ↓reduceIte]
      norm_num
    have h1 := norm_le_pi_norm y₀ 0
    rw [Real.norm_eq_abs, hy0, abs_of_pos (by linarith only [hwMax_pos])] at h1
    linarith only [hbox, h1, hwMax_pos]

/-! ### 4. Standing-hypothesis non-vacuity (`Fin 2`) and Disproof B (repaired scheme) -/

private def compA2 : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (ExtIdx 2 (Fin 1) (Fin 1)) ℝ :=
  extCompanionA 0 (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
private def compB2 : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (Fin 1) ℝ :=
  extCompanionB (0 : Matrix (Fin 1) (Fin 1) ℝ)
private def compC2 : Matrix (Fin 1) (ExtIdx 2 (Fin 1) (Fin 1)) ℝ :=
  extCompanionC 0 (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
private def compE2 : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (Fin 1) ℝ := extCompanionE
private def impulseNu2 : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 9 then 1 else 0
private def compXiD2 : ℕ → ExtIdx 2 (Fin 1) (Fin 1) → ℝ :=
  Matrix.controlTrajectory compA2 compB2 0 impulseNu2
private def compYD2 : ℕ → Fin 1 → ℝ :=
  Matrix.seqLtiOutput compC2 0 compXiD2 impulseNu2

private lemma comp2_step (xi : ExtIdx 2 (Fin 1) (Fin 1) → ℝ) (u : Fin 1 → ℝ) :
    (compA2 *ᵥ xi + compB2 *ᵥ u) (.inl (⟨0, by decide⟩, 0)) = xi (.inl (⟨1, by decide⟩, 0)) ∧
    (compA2 *ᵥ xi + compB2 *ᵥ u) (.inl (⟨1, by decide⟩, 0)) = u 0 ∧
    (compA2 *ᵥ xi + compB2 *ᵥ u) (.inr (⟨0, by decide⟩, 0)) = xi (.inr (⟨1, by decide⟩, 0)) ∧
    (compA2 *ᵥ xi + compB2 *ᵥ u) (.inr (⟨1, by decide⟩, 0)) =
      2 * xi (.inl (⟨0, by decide⟩, 0)) ∧
    (compC2 *ᵥ xi) 0 = 2 * xi (.inl (⟨0, by decide⟩, 0)) := by
  have hxi : assembleExtState (extStateInputs xi) (extStateOutputs xi) = xi := by
    ext (⟨k, r⟩ | ⟨k, s⟩) <;> rfl
  have hstep := extCompanion_step_eq 0
    (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (extStateInputs xi) (extStateOutputs xi) u 0
  simp only [hxi, Matrix.mulVec_zero, add_zero] at hstep
  have hy : diffOpOutputStep 2 0
      (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (extStateInputs xi) (extStateOutputs xi) u 0 0 =
      2 * xi (.inl (⟨0, by decide⟩, 0)) := by
    rw [diffOpOutputStep_def, extStateInputs_def]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congr_fun hstep.1 (.inl (⟨0, by decide⟩, 0))
  · exact congr_fun hstep.1 (.inl (⟨1, by decide⟩, 0))
  · exact congr_fun hstep.1 (.inr (⟨0, by decide⟩, 0))
  · have h := congr_fun hstep.1 (.inr (⟨1, by decide⟩, 0))
    rw [assembleExtState_def] at h
    simp only [Sum.elim_inr, show ¬ ((⟨1, by decide⟩ : Fin 2).1 + 1 < 2) by decide,
      ↓reduceDIte] at h
    rw [hy] at h; exact h
  · have h := congr_fun hstep.2 0
    simp only [Matrix.zero_mulVec, add_zero] at h; rw [hy] at h; exact h

private lemma isControllable_comp2 : Matrix.IsControllable compA2 compB2 := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro xi _
  let v0 : ExtIdx 2 (Fin 1) (Fin 1) → ℝ := compB2 *ᵥ vec1 1
  let v1 : ExtIdx 2 (Fin 1) (Fin 1) → ℝ := (compA2 ^ 1 * compB2) *ᵥ vec1 1
  let v2 : ExtIdx 2 (Fin 1) (Fin 1) → ℝ := (compA2 ^ 2 * compB2) *ᵥ vec1 1
  let v3 : ExtIdx 2 (Fin 1) (Fin 1) → ℝ := (compA2 ^ 3 * compB2) *ᵥ vec1 1
  have hv0 : v0 = compB2 *ᵥ vec1 1 := rfl
  have hv1 : v1 = compA2 *ᵥ v0 := by simp [v0, v1, Matrix.mulVec_mulVec]
  have hv2 : v2 = compA2 *ᵥ v1 := by
    simp [v1, v2, pow_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hv3 : v3 = compA2 *ᵥ v2 := by
    simp [v2, v3, pow_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hv0e := comp2_step 0 (vec1 1)
  simp only [Matrix.mulVec_zero, zero_add, ← hv0] at hv0e
  have hv1e := comp2_step v0 0
  simp only [Matrix.mulVec_zero, add_zero, ← hv1] at hv1e
  have hv2e := comp2_step v1 0
  simp only [Matrix.mulVec_zero, add_zero, ← hv2] at hv2e
  have hv3e := comp2_step v2 0
  simp only [Matrix.mulVec_zero, add_zero, ← hv3] at hv3e
  have h0eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  simp only [Pi.zero_apply, mul_zero, h0eq, h1eq] at hv0e hv1e hv2e hv3e
  have hdecomp : xi = xi (.inl (1, 0)) • v0 +
      xi (.inl (0, 0)) • v1 + (xi (.inr (1, 0)) / 2) • v2 +
      (xi (.inr (0, 0)) / 2) • v3 := by
    ext x
    rcases x with ⟨k, r⟩ | ⟨k, s⟩
    · rw [Fin.eq_zero r]; fin_cases k
      · simp [hv0e.1, hv1e.1, hv2e.1, hv3e.1, hv0e.2.1, hv1e.2.1, hv2e.2.1, vec1]
      · simp [hv0e.2.1, hv1e.2.1, hv2e.2.1, hv3e.2.1, vec1]
    · rw [Fin.eq_zero s]; fin_cases k
      · simp [hv0e.2.2.1, hv1e.2.2.1, hv2e.2.2.1, hv3e.2.2.1,
          hv0e.2.2.2.1, hv1e.2.2.2.1, hv2e.2.2.2.1, hv0e.1, hv1e.1, hv0e.2.1, vec1]
      · simp [hv0e.2.2.2.1, hv1e.2.2.2.1, hv2e.2.2.2.1, hv3e.2.2.2.1,
          hv0e.1, hv1e.1, hv2e.1, hv0e.2.1, hv1e.2.1, vec1]
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule _ _ _))
    (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _)))
    (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 2 _)))
    (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 3 _))

private lemma impulseNu2_pe10 : Matrix.IsColPersistentlyExciting impulseNu2 10 10 := by
  rw [Matrix.isColPersistentlyExciting_iff_mulVec_surjective]; intro y
  refine ⟨fun j ↦ y (⟨9 - j.1, by omega⟩, 0), ?_⟩
  ext ⟨i, r⟩; rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply,
    Finset.sum_eq_single (⟨9 - i.1, by omega⟩ : Fin 10)]
  · simp [impulseNu2, show i.1 + (9 - i.1) = 9 by omega, show 9 - (9 - i.1) = i.1 by omega]
  · intro j _ hj; simp [impulseNu2, show i.1 + j.1 ≠ 9 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Joint non-vacuity of ALL Section 4 / Theorem 2 standing hypotheses**:
on the controllable/observable 2-state shift system (`n = 2`, `ν = 2`, `A = shiftMatrixFinTwo`,
`B = singleInputFinTwo`, `C = [2, 0]`, `D = 0`, `K̃ = 0`, `L = 4`, `N = 19`,
`P_W = diag(18, 20, 2, 4)`), `(A, B)` and `(Ã_K, B̃)` are controllable, `(A, C)` is observable,
`P_W, Q, R ≻ 0` with `Ã_Kᵀ P_W Ã_K + I ≤ P_W`, `nu_d` is PE of orders `8` and `10`, `0 < c_{pe}`,
and `(xi_d, y_d)` are exact companion/difference-operator trajectories. -/
theorem of_standing_hypotheses_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.shiftMatrixFinTwo
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ i ↦ if i = 0 then (2 : ℝ) else 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ACoeff : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let BCoeff : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0
    let BTilde := extCompanionB D
    let ATildeK := preStabMatrixOF (extCompanionA ACoeff BCoeff) BTilde 0
    let CTildeK := preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D 0
    let ETilde : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (Fin 1) ℝ := extCompanionE
    let P_W : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (ExtIdx 2 (Fin 1) (Fin 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then
        Sum.elim (fun p ↦ if p.1.1 = 0 then (18 : ℝ) else 20)
          (fun q ↦ if q.1.1 = 0 then (2 : ℝ) else 4) i else 0
    let uMax : ℝ := 10; let yMax : ℝ := 1; let L : ℕ := 4; let N : ℕ := 19
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 9 then 1 else 0
    let xi_d := Matrix.controlTrajectory ATildeK BTilde 0 nu_d
    let y_d := Matrix.seqLtiOutput CTildeK D xi_d nu_d
    Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ Matrix.IsControllable ATildeK BTilde ∧
    P_W.PosDef ∧ IsIossLyapMatrixOF ATildeK P_W ∧ Q.PosDef ∧ R.PosDef ∧
    0 < uMax ∧ 0 < yMax ∧
    2 * Fintype.card (Fin 2) ≤ L ∧ L + 3 * Fintype.card (Fin 2) ≤ N ∧
    Matrix.IsColPersistentlyExciting nu_d
      (L + 2 * Fintype.card (Fin 2)) (N + 1 - (L + 2 * Fintype.card (Fin 2))) ∧
    Matrix.IsColPersistentlyExciting nu_d
      (L + 3 * Fintype.card (Fin 2)) (N + 1 - (L + 3 * Fintype.card (Fin 2))) ∧
    IsDisturbedExtTrajectory ATildeK BTilde CTildeK D ETilde xi_d nu_d y_d 0 N ∧
    IsDiffOpTrajectory 2 ACoeff BCoeff D nu_d y_d 0 N ∧ 0 < cPeConstant nu_d xi_d (L + 1) N := by
  dsimp only
  let P_W : Matrix (ExtIdx 2 (Fin 1) (Fin 1)) (ExtIdx 2 (Fin 1) (Fin 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then
      Sum.elim (fun p ↦ if p.1.1 = 0 then (18 : ℝ) else 20)
        (fun q ↦ if q.1.1 = 0 then (2 : ℝ) else 4) i else 0
  have hAT : preStabMatrixOF (extCompanionA 0
      (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0))
      (extCompanionB (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = compA2 := by
    rw [preStabMatrixOF_def, Matrix.mul_zero, add_zero]; rfl
  have hCT : preStabOutputMatrixOF (extCompanionC 0
      (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0))
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 = compC2 := by
    rw [preStabOutputMatrixOF_def, Matrix.zero_mul, add_zero]; rfl
  rw [hAT, hCT]
  change Matrix.IsControllable Matrix.shiftMatrixFinTwo Matrix.singleInputFinTwo ∧
    Matrix.IsObservable Matrix.shiftMatrixFinTwo
      (Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then (2 : ℝ) else 0) ∧
    Matrix.IsControllable compA2 compB2 ∧ P_W.PosDef ∧ IsIossLyapMatrixOF compA2 P_W ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (0 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧ 2 * 2 ≤ 4 ∧ 4 + 3 * 2 ≤ 19 ∧
    Matrix.IsColPersistentlyExciting impulseNu2 8 12 ∧
    Matrix.IsColPersistentlyExciting impulseNu2 10 10 ∧
    IsDisturbedExtTrajectory compA2 compB2 compC2 0 compE2 compXiD2 impulseNu2 compYD2 0 19 ∧
    IsDiffOpTrajectory 2 0
      (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
      0 impulseNu2 compYD2 0 19 ∧ 0 < cPeConstant impulseNu2 compXiD2 5 19
  have hquad : ∀ v : ExtIdx 2 (Fin 1) (Fin 1) → ℝ,
      v ⬝ᵥ (P_W *ᵥ v) =
        18 * v (.inl (0, 0)) ^ 2 + 20 * v (.inl (1, 0)) ^ 2 +
        2 * v (.inr (0, 0)) ^ 2 + 4 * v (.inr (1, 0)) ^ 2 := by
    intro v
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, P_W, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, ↓reduceIte,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.reduceEq, false_and, and_self,
      reduceCtorEq, zero_mul, add_zero, zero_add]
    ring
  have hobs : Matrix.IsObservable Matrix.shiftMatrixFinTwo
      (Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then (2 : ℝ) else 0) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
    have h0 := congr_fun (hx 0) 0
    have h1 := congr_fun (hx 1) 0
    simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.mul_apply, Matrix.shiftMatrixFinTwo_apply] at h0 h1
    norm_num at h0 h1
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hPW : P_W.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, P_W,
        Matrix.of_apply, star_trivial]; split_ifs with h1 h2 <;> simp_all, fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ (P_W *ᵥ x) = x ⬝ᵥ (P_W *ᵥ x) by simp [star_trivial], hquad]
    by_contra hle; push Not at hle
    have hu0 : x (.inl (0, 0)) = 0 := by
      nlinarith [sq_nonneg (x (.inl (1, 0))), sq_nonneg (x (.inr (0, 0))),
        sq_nonneg (x (.inr (1, 0)))]
    have hu1 : x (.inl (1, 0)) = 0 := by
      nlinarith [sq_nonneg (x (.inl (0, 0))), sq_nonneg (x (.inr (0, 0))),
        sq_nonneg (x (.inr (1, 0)))]
    have hy0 : x (.inr (0, 0)) = 0 := by
      nlinarith [sq_nonneg (x (.inl (0, 0))), sq_nonneg (x (.inl (1, 0))),
        sq_nonneg (x (.inr (1, 0)))]
    have hy1 : x (.inr (1, 0)) = 0 := by
      nlinarith [sq_nonneg (x (.inl (0, 0))), sq_nonneg (x (.inl (1, 0))),
        sq_nonneg (x (.inr (0, 0)))]
    exact hx <| by
      ext y; rcases y with ⟨k, r⟩ | ⟨k, s⟩
      · rw [Fin.eq_zero r]; fin_cases k
        · exact hu0
        · exact hu1
      · rw [Fin.eq_zero s]; fin_cases k
        · exact hy0
        · exact hy1
  have hLyap : IsIossLyapMatrixOF compA2 P_W := by
    intro xi; rw [hquad, hquad]
    have hstep := comp2_step xi 0
    simp only [Matrix.mulVec_zero, add_zero, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, Pi.zero_apply] at hstep
    rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1]
    have hxi_sq : (∑ idx : ExtIdx 2 (Fin 1) (Fin 1), xi idx ^ 2) =
        xi (.inl (0, 0)) ^ 2 + xi (.inl (1, 0)) ^ 2 +
        xi (.inr (0, 0)) ^ 2 + xi (.inr (1, 0)) ^ 2 := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      ring
    rw [hxi_sq]
    nlinarith [sq_nonneg (xi (.inl (0, 0))), sq_nonneg (xi (.inl (1, 0))),
      sq_nonneg (xi (.inr (0, 0))), sq_nonneg (xi (.inr (1, 0)))]
  have hdiff : IsDiffOpTrajectory 2 0
      (fun k : Fin 2 ↦ if k.1 = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else 0)
      0 impulseNu2 compYD2 0 19 := by
    intro k hk _
    rcases k with _ | _ | r
    · omega
    · omega
    ext s; rw [Fin.eq_zero s]
    have h1 := (comp2_step (compXiD2 (r + 2)) (impulseNu2 (r + 2))).2.2.2.2
    have h2 := (comp2_step (compXiD2 (r + 1)) (impulseNu2 (r + 1))).1
    have h3 := (comp2_step (compXiD2 r) (impulseNu2 r)).2.1
    have hx2 : compXiD2 (r + 2) = compA2 *ᵥ compXiD2 (r + 1) + compB2 *ᵥ impulseNu2 (r + 1) :=
      Matrix.controlTrajectory_succ _ _ _ _ (r + 1)
    have hx1 : compXiD2 (r + 1) = compA2 *ᵥ compXiD2 r + compB2 *ᵥ impulseNu2 r :=
      Matrix.controlTrajectory_succ _ _ _ _ r
    have hyd : compYD2 (r + 2) 0 = 2 * impulseNu2 r 0 := by
      simp only [compYD2, Matrix.seqLtiOutput_def, Pi.add_apply, Matrix.zero_mulVec,
        Pi.zero_apply, add_zero]
      rw [h1, hx2, h2, hx1, h3]
    rw [diffOpOutputStep_def]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply,
      Matrix.zero_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, ↓reduceIte, Nat.one_ne_zero,
      neg_zero, zero_add, add_zero, show r + 1 + 1 - 2 = r by omega]
    exact hyd
  refine ⟨Matrix.isControllable_shiftMatrixFinTwo, hobs, isControllable_comp2, hPW, hLyap,
    Matrix.PosDef.one, Matrix.PosDef.one, by norm_num, by norm_num, by decide, by decide,
    impulseNu2_pe10.mono_totalLength (by decide) (by decide) (by decide), impulseNu2_pe10,
    ⟨fun k _ ↦ by simp [compXiD2, Matrix.controlTrajectory_succ], fun k _ ↦ by simp [compYD2]⟩,
    hdiff, cPeConstant_pos_of_pe isControllable_comp2 (by decide) (by decide) (by decide)
      (fun k _ ↦ Matrix.controlTrajectory_succ _ _ _ _ k)
      (impulseNu2_pe10.mono_totalLength (by decide) (by decide) (by decide))⟩

private lemma refB_PW_eq :
    (Matrix.of fun i j : ExtIdx 1 (Fin 1) (Fin 1) ↦
      Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ (30 : ℝ)) (fun _ ↦ 0))
        (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 4)) i j) = diagExt1 30 4 := rfl

private noncomputable def refB_alpha0 (s : ℝ) : Fin 7 → ℝ := fun j ↦
  match j.1 with | 3 => -(s / 2) | 4 => s | _ => 0
private noncomputable def refB_nuBar0 (s : ℝ) : Fin 3 → Fin 1 → ℝ := fun k _ ↦
  match k.1 with | 0 => s | 1 => -(s / 2) | _ => 0
private noncomputable def refB_yBar0 (s : ℝ) : Fin 3 → Fin 1 → ℝ := fun k _ ↦
  match k.1 with | 1 => 2 * s | _ => 0

private lemma refB_hankel_nu (s : ℝ) (k : Fin 3) (r : Fin 1) :
    (Matrix.colBlockHankel impulseNu 3 7 *ᵥ refB_alpha0 s) (k, r) = refB_nuBar0 s k r := by
  rw [Fin.eq_zero r, Matrix.colBlockHankel_mulVec_apply, Fin.sum_univ_seven]
  fin_cases k <;> simp [impulseNu, refB_alpha0, refB_nuBar0]

private lemma refB_hankel_y (s : ℝ) (k : Fin 3) (q : Fin 1) :
    (Matrix.colBlockHankel (compYD (1 / 2) 2) 3 7 *ᵥ refB_alpha0 s) (k, q) =
      refB_yBar0 s k q + (0 : Fin 3 → Fin 1 → ℝ) k q := by
  rw [Fin.eq_zero q, Matrix.colBlockHankel_mulVec_apply, Fin.sum_univ_seven]
  obtain ⟨h3, h4, h5, h6, _⟩ := compYD_vals (1 / 2) 2
  fin_cases k <;> simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero,
    refB_alpha0, mul_zero, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod, mul_neg, zero_add,
    Nat.mod_succ, refB_yBar0, Pi.zero_apply, h3, h4, h5, h6] <;> ring

private lemma refB_feasible_z0 {etaA etaB etaC etaD kTilBar wTildeMax : ℝ}
    (hetaC : 5 / 2 ≤ etaC) (hetaD_ub : etaD ≤ etaC / 2) (hkTil_ub : kTilBar ≤ 12 * etaC)
    (hw_pos : 0 < wTildeMax) (hw_ub : wTildeMax ≤ 1 / 16) :
    let s := (3 / 4 : ℝ) / etaC
    let uPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ s
    let z₀ : DecisionOF (Fin 1) (Fin 1) 2 1 7 := (refB_alpha0 s, 0, refB_nuBar0 s, refB_yBar0 s)
    IsFeasibleOFRepaired impulseNu (compYD (1 / 2) 2) 9 2 1 etaA etaB etaC etaD kTilBar wTildeMax
      10 1 uPast₀ 0 (assembleExtState uPast₀ 0) z₀ ∧
    IsFeasibleOF impulseNu (compYD (1 / 2) 2) 9 2 1 etaA etaB etaC etaD kTilBar wTildeMax
      10 1 uPast₀ 0 (assembleExtState uPast₀ 0) z₀ := by
  dsimp only; set s := (3 / 4 : ℝ) / etaC
  have hetaC_pos : 0 < etaC := by linarith
  have hs_pos : 0 < s := div_pos (by norm_num) hetaC_pos
  have hs_le : s ≤ 3 / 10 := (div_le_iff₀ hetaC_pos).mpr (by linarith)
  have hs_mul : etaC * s = 3 / 4 := mul_div_cancel₀ (3 / 4 : ℝ) hetaC_pos.ne'
  have hxi0 : ‖assembleExtState (fun _ _ : Fin 1 ↦ s) (0 : Fin 1 → Fin 1 → ℝ)‖ = s := by
    change ‖assembleExtState (fun _ : Fin 1 ↦ vec1 s) (fun _ ↦ vec1 0)‖ = s
    rw [norm_ext1, abs_zero, abs_of_pos hs_pos, max_eq_left hs_pos.le]
  have hnu1 : ‖refB_nuBar0 s ⟨1, by omega⟩‖ = s / 2 := by
    change ‖vec1 (-(s / 2))‖ = s / 2; rw [norm_vec1, abs_neg, abs_of_pos (by linarith)]
  have hrep : IsFeasibleOFRepaired impulseNu (compYD (1 / 2) 2) 9 2 1 etaA etaB etaC etaD
      kTilBar wTildeMax 10 1 (fun _ _ ↦ s) 0 (assembleExtState (fun _ _ ↦ s) 0)
      (refB_alpha0 s, 0, refB_nuBar0 s, refB_yBar0 s) := by
    refine ⟨refB_hankel_nu s, refB_hankel_y s, fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩,
      fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩, fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
      simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
        disturbanceBoundOF_zero, hxi0, hnu1] <;>
      [nlinarith only [hkTil_ub, hs_pos, hs_mul, hs_le];
       nlinarith only [hs_mul, hetaD_ub, hs_pos, hw_ub]]
  exact ⟨hrep, hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1,
    fun k ↦ by linarith only [hrep.2.2.2.2.2 k, hw_pos]⟩

private lemma refB_infeasible_of_norm_ge {etaA etaB etaC etaD kTilBar wTildeMax : ℝ}
    (hetaC : 0 < etaC) (hetaD : 0 ≤ etaD) (hw : 0 ≤ wTildeMax)
    {nuPast : Fin 1 → Fin 1 → ℝ} {yPast : Fin 1 → Fin 1 → ℝ}
    {xi₁ : ExtIdx 1 (Fin 1) (Fin 1) → ℝ} (hnorm : (3 / 2 : ℝ) / etaC ≤ ‖xi₁‖) :
    feasibleSetOF impulseNu (compYD (1 / 2) 2) 9 2 1
      etaA etaB etaC etaD kTilBar wTildeMax 10 1 nuPast yPast xi₁ = ∅ ∧
    feasibleSetOFRepaired impulseNu (compYD (1 / 2) 2) 9 2 1
      etaA etaB etaC etaD kTilBar wTildeMax 10 1 nuPast yPast xi₁ = ∅ := by
  have hcontr : ∀ {z}, IsFeasibleOF impulseNu (compYD (1 / 2) 2) 9 2 1
      etaA etaB etaC etaD kTilBar wTildeMax 10 1 nuPast yPast xi₁ z → False := fun {z} hz ↦ by
    have hoc := hz.2.2.2.2.2 ⟨0, by omega⟩
    simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
      disturbanceBoundOF_zero] at hoc
    have hD_nn : 0 ≤ etaD * ‖z.2.2.1 ⟨1 + 0, by omega⟩‖ := mul_nonneg hetaD (norm_nonneg _)
    have h32 : 3 / 2 ≤ etaC * ‖xi₁‖ := by
      simpa [mul_div_cancel₀ (3 / 2 : ℝ) hetaC.ne'] using mul_le_mul_of_nonneg_left hnorm hetaC.le
    linarith only [hoc, hD_nn, h32]
  exact ⟨Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hcontr hz,
    Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hcontr ⟨hz.1, hz.2.1, hz.2.2.1,
      hz.2.2.2.1, hz.2.2.2.2.1, fun k ↦ by linarith only [hz.2.2.2.2.2 k, hw]⟩⟩

/-- **Refutation B of Theorem 2 — recursive infeasibility of the `+ w̃_max`-
repaired OCP**: on the minimal 1-state controllable/observable system
`(A = 1/2, B = 2, C = 1, D = 0, K̃ = 0, L = 2, N = 9, P_W = diag(30, 4))`,
under all standing hypotheses of Subsection 4.1 (`IsControllable A B`, `IsObservable A C`,
`IsControllable Ã_K B̃`, `P_W ≻ 0`, `IsIossLyapMatrixOF Ã_K P_W`, `Q ≻ 0`, `R ≻ 0`, PE of orders
`L + 2 dim` and `L + 3 dim`, exact companion/difference-operator data trajectories, `0 < c_{pe}`),
for any valid tightening constants (`η_A ≥ ‖Ã_K‖_∞`, `η_B ≥ ‖B̃‖_∞`, `η_C ≥ ‖C̃_K‖_∞`,
`0 ≤ η_D ≤ η_C / 2`, `0 ≤ k̄ ≤ 12 η_C`), `γ > 0`, `V_ROA ≥ 2 + 3 γ`,
`λ_α, λ_σ, w̄_max, c̄_{pe} > 0`, and
`w̃_max = min (1/16) (min w̄_max (min (c̄_{pe}/c_{pe}) (1/(1 + λ_α))))` with `w̃ ≡ 0`, there exist
initial windows feasible in both `feasibleSetOF` and `feasibleSetOFRepaired` with `V₀ ≤ V_ROA`
(both for the literal and `+ w̃_max`-repaired OCP objectives), yet at `t = 1 = dim` BOTH feasible
sets at `ξ₁` are empty and no `IsClosedLoopRunOF` exists. -/
theorem theorem2_of_repaired_recursive_feasibility_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let ACoeff : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ -(1 / 2 : ℝ)
    let BCoeff : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (2 : ℝ)
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let KTilde : Matrix (Fin 1) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ := 0
    let ATildeK := preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde
    let BTilde := extCompanionB D
    let CTildeK := preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde
    let ETilde : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (Fin 1) ℝ := extCompanionE
    let P_W : Matrix (ExtIdx 1 (Fin 1) (Fin 1)) (ExtIdx 1 (Fin 1) (Fin 1)) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ (30 : ℝ)) (fun _ ↦ 0))
        (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 4)) i j
    let uMax : ℝ := 10; let yMax : ℝ := 1; let L : ℕ := 2; let N : ℕ := 9
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 4 then 1 else 0
    let xi_d : ℕ → ExtIdx 1 (Fin 1) (Fin 1) → ℝ :=
      Matrix.controlTrajectory ATildeK BTilde 0 nu_d
    let y_d : ℕ → Fin 1 → ℝ := Matrix.seqLtiOutput CTildeK D xi_d nu_d
    let cPe := cPeConstant nu_d xi_d (L + 1) N
    Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧ Matrix.IsControllable ATildeK BTilde ∧
    P_W.PosDef ∧ IsIossLyapMatrixOF ATildeK P_W ∧ Q.PosDef ∧ R.PosDef ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 2 * 1) (N + 1 - (L + 2 * 1)) ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 3 * 1) (N + 1 - (L + 3 * 1)) ∧
    IsDisturbedExtTrajectory ATildeK BTilde CTildeK D ETilde xi_d nu_d y_d 0 N ∧
    IsDiffOpTrajectory 1 ACoeff BCoeff D nu_d y_d 0 N ∧ 0 < cPe ∧
    ∀ (etaA etaB etaC etaD kTilBar : ℝ),
      Matrix.maxRowL1Norm ATildeK ≤ etaA → Matrix.maxRowL1Norm BTilde ≤ etaB →
      Matrix.maxRowL1Norm CTildeK ≤ etaC → 0 ≤ etaD → etaD ≤ etaC / 2 →
      0 ≤ kTilBar → kTilBar ≤ 12 * etaC →
      ∀ (gamma V_ROA lamAlpha lamSigma wBar cPeBar : ℝ),
        0 < gamma → 2 + 3 * gamma ≤ V_ROA →
        0 < lamAlpha → 0 < lamSigma → 0 < wBar → 0 < cPeBar →
        let wTildeMax := min (1 / 16) (min wBar (min (cPeBar / cPe) (1 / (1 + lamAlpha))))
        0 < wTildeMax ∧ wTildeMax ≤ min wBar (cPeBar / cPe) ∧
        ∃ (uPast₀ : Fin 1 → Fin 1 → ℝ) (yPast₀ : Fin 1 → Fin 1 → ℝ) (wTilde : ℕ → Fin 1 → ℝ),
          let xi₀ := assembleExtState uPast₀ yPast₀
          (∀ t : ℕ, inDisturbanceBox wTildeMax (wTilde t)) ∧
          (∃ z₀,
            IsFeasibleOF nu_d y_d N L 1 etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
              uPast₀ yPast₀ xi₀ z₀ ∧
            IsFeasibleOFRepaired nu_d y_d N L 1 etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
              uPast₀ yPast₀ xi₀ z₀) ∧
          (∃ zStar, IsOptimalOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
            etaA etaB etaC etaD kTilBar uMax yMax uPast₀ yPast₀ xi₀ zStar) ∧
          compositeLyapWeightedOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
            etaA etaB etaC etaD kTilBar uMax yMax gamma P_W uPast₀ yPast₀ xi₀ ≤ V_ROA ∧
          optimalValueOFRepaired Q R lamAlpha lamSigma wTildeMax nu_d y_d N L 1
            etaA etaB etaC etaD kTilBar uMax yMax uPast₀ yPast₀ xi₀ +
            gamma * iossLyapWeightedOF P_W xi₀ ≤ V_ROA ∧
          (∀ zStar : DecisionOF (Fin 1) (Fin 1) L 1 (N + 1 - (L + 1)),
            let y₀ := CTildeK *ᵥ xi₀ + D *ᵥ zStar.2.2.1 ⟨1 + 0, by omega⟩ + wTilde 0
            let nuPast₁ : Fin 1 → Fin 1 → ℝ := fun _ ↦ zStar.2.2.1 ⟨1 + 0, by omega⟩
            let yPast₁ : Fin 1 → Fin 1 → ℝ := fun _ ↦ y₀
            let xi₁ := assembleExtState nuPast₁ yPast₁
            feasibleSetOF nu_d y_d N L 1 etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
              nuPast₁ yPast₁ xi₁ = ∅ ∧
            feasibleSetOFRepaired nu_d y_d N L 1 etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
              nuPast₁ yPast₁ xi₁ = ∅) ∧
          ¬ ∃ (xi : ℕ → ExtIdx 1 (Fin 1) (Fin 1) → ℝ) (y : ℕ → Fin 1 → ℝ)
              (z : ℕ → DecisionOF (Fin 1) (Fin 1) L 1 (N + 1 - (L + 1))),
              IsClosedLoopRunOF ATildeK BTilde CTildeK D ETilde Q R lamAlpha lamSigma wTildeMax
                nu_d y_d N L (by omega : 0 < 1) (by omega : 1 ≤ L)
                etaA etaB etaC etaD kTilBar uMax yMax uPast₀ yPast₀ wTilde xi y z := by
  dsimp only
  rw [preStab_compA1, preStab_compC1, compB1_eq, compE1_eq, refB_PW_eq, impulseNu_eq, compXiD_eq,
    compYD_eq]
  have hcPe_pos := comp_cPe_pos (1 / 2) 2 (by norm_num)
  have hPW_pos : (diagExt1 30 4).PosDef := diagExt1_posDef (by norm_num) (by norm_num)
  have hPW_lyap : IsIossLyapMatrixOF (compA1 (1 / 2) 2) (diagExt1 30 4) :=
    diagExt1_lyap fun u y ↦ by
      have h1 : 0 ≤ 13 * u ^ 2 - 8 * u * y + 2 * y ^ 2 := by
        nlinarith [sq_nonneg (2 * u - 2 * y), sq_nonneg (3 * u), sq_nonneg y]
      linarith only [h1]
  refine ⟨isControllable_fin1 (1 / 2) 2 (by norm_num), isObservable_fin1 (1 / 2),
    isControllable_comp1 (1 / 2) 2 (by norm_num), hPW_pos, hPW_lyap, Matrix.PosDef.one,
    Matrix.PosDef.one, impulseNu_pe4, impulseNu_pe5, isDisturbedExtTrajectory_comp (1 / 2) 2 9,
    isDiffOpTrajectory_comp (1 / 2) 2 9, hcPe_pos, ?_⟩
  intro etaA etaB etaC etaD kTilBar _ _ hetaC hetaD hetaD_ub _ hkTil_ub
    gamma V_ROA lamAlpha lamSigma wBar cPeBar hgamma hV hla hls hwBar hcPeBar
  rw [maxRowL1Norm_compC1] at hetaC; norm_num at hetaC
  have hetaC_pos : 0 < etaC := by linarith only [hetaC]
  set cPe := cPeConstant impulseNu (compXiD (1 / 2) 2) (2 + 1) 9
  set wTildeMax := min (1 / 16 : ℝ) (min wBar (min (cPeBar / cPe) (1 / (1 + lamAlpha))))
  obtain ⟨hwMax_pos, hwMax_le_pair, hwMax_le_16, hwMax_le_lam⟩ :=
    wTildeMax_bounds (a := (1 / 16 : ℝ)) (c := cPeBar / cPe) (d := 1 / (1 + lamAlpha))
      (by norm_num) hwBar (div_pos hcPeBar hcPe_pos) (by positivity)
  refine ⟨hwMax_pos, hwMax_le_pair, ?_⟩
  set s := (3 / 4 : ℝ) / etaC
  have hs_pos : 0 < s := div_pos (by norm_num) hetaC_pos
  have hs_le : s ≤ 3 / 10 := (div_le_iff₀ hetaC_pos).mpr (by linarith)
  let uPast₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ s; let yPast₀ : Fin 1 → Fin 1 → ℝ := 0
  let wTilde : ℕ → Fin 1 → ℝ := 0
  have hfeas_z0 := refB_feasible_z0 (etaA := etaA) (etaB := etaB) hetaC hetaD_ub hkTil_ub
    hwMax_pos hwMax_le_16
  dsimp only at hfeas_z0
  let z₀ : DecisionOF (Fin 1) (Fin 1) 2 1 7 := (refB_alpha0 s, 0, refB_nuBar0 s, refB_yBar0 s)
  have hobj : objectiveOF (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 lamAlpha lamSigma wTildeMax z₀ =
      (17 / 4) * s ^ 2 + lamAlpha * wTildeMax * ((5 / 4) * s ^ 2) := by
    simp only [objectiveOF_def, stageCostOF_def, z₀, refB_nuBar0, refB_yBar0, refB_alpha0,
      Fin.sum_univ_two, Fin.sum_univ_seven, dotProduct, Matrix.one_mulVec, Fin.sum_univ_one,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.reduceAdd,
      Nat.reduceMod, Nat.mod_succ, Pi.zero_apply, mul_zero, add_zero]; ring
  have hs_sq_le : s ^ 2 ≤ 9 / 100 := by nlinarith only [hs_pos, hs_le]
  have hlam : lamAlpha * wTildeMax ≤ 1 := by
    calc lamAlpha * wTildeMax ≤ lamAlpha * (1 / (1 + lamAlpha)) := by gcongr
      _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
  have hW : iossLyapWeightedOF (diagExt1 30 4) (assembleExtState uPast₀ yPast₀) =
      30 * s ^ 2 := by
    rw [iossLyapWeightedOF_def, diagExt1_quad]
    simp only [assembleExtState_def, Sum.elim_inl, Sum.elim_inr, uPast₀, yPast₀, Pi.zero_apply]
    ring
  refine ⟨uPast₀, yPast₀, wTilde, fun _ ↦ by
      rw [inDisturbanceBox_iff]; simp only [wTilde, Pi.zero_apply, norm_zero]; exact hwMax_pos.le,
    ⟨z₀, hfeas_z0.2, hfeas_z0.1⟩, exists_optimal_of Matrix.PosDef.one Matrix.PosDef.one hla hls
      hwMax_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨z₀, hfeas_z0.2⟩, ?_, ?_, ?_, ?_⟩
  · have hJ_le := optimalValueOF_le_of_feasible Matrix.PosDef.one Matrix.PosDef.one hla.le hls.le
      hwMax_pos hfeas_z0.2
    rw [compositeLyapWeightedOF_def]
    nlinarith only [hJ_le, hobj, mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg s),
      hs_sq_le, hW, hgamma, hV]
  · have hJ_rep := optimalValueOFRepaired_le_of_feasible Matrix.PosDef.one Matrix.PosDef.one hla.le
      hls.le hwMax_pos hfeas_z0.1
    nlinarith only [hJ_rep, hobj, mul_nonneg (sub_nonneg.mpr hlam) (sq_nonneg s),
      hs_sq_le, hW, hgamma, hV]
  · intro zStar
    set y₀ := compC1 (1 / 2) 2 *ᵥ assembleExtState uPast₀ yPast₀ +
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ zStar.2.2.1 ⟨1 + 0, by omega⟩ + wTilde 0
    have hnorm : (3 / 2 : ℝ) / etaC ≤
        ‖assembleExtState (fun _ : Fin 1 ↦ zStar.2.2.1 ⟨1 + 0, by omega⟩) (fun _ ↦ y₀)‖ :=
      norm_ge_of_inr (div_pos (by norm_num) hetaC_pos).le (by
        simp only [y₀, Matrix.zero_mulVec, add_zero, wTilde, Pi.zero_apply, compC1_mulVec,
          assembleExtState_def, Sum.elim_inl, Sum.elim_inr, uPast₀, yPast₀]; ring)
    exact refB_infeasible_of_norm_ge hetaC_pos hetaD hwMax_pos.le hnorm
  · rintro ⟨xi, y, z, hrun⟩
    have hxi1 : xi 1 = compA1 (1 / 2) 2 *ᵥ assembleExtState uPast₀ yPast₀ +
        compB1 *ᵥ (z 0).2.2.1 ⟨1 + 0, by omega⟩ + compE1 *ᵥ wTilde 0 := by
      simpa [hrun.1] using hrun.2.2.2.1 0
    have hnorm : (3 / 2 : ℝ) / etaC ≤ ‖xi 1‖ := norm_ge_of_inr
      (div_pos (by norm_num) hetaC_pos).le (by rw [hxi1]; simp only [Pi.add_apply,
        compA1_mulVec_inr, compB1_mulVec_inr, compE1_mulVec_inr, assembleExtState_def,
        Sum.elim_inl, Sum.elim_inr, uPast₀, yPast₀, wTilde, Pi.zero_apply, add_zero]; ring)
    have hopt1 := (hrun.2.2.1 1).1; rw [one_mul] at hopt1
    exact (Set.eq_empty_iff_forall_notMem.mp (refB_infeasible_of_norm_ge hetaC_pos hetaD
      hwMax_pos.le hnorm (nuPast := pastInputAtOF (by omega) uPast₀ z 1)
      (yPast := pastOutputAtOF yPast₀ y 1)).1) (z 1) hopt1

end Papers.arxiv_2203_07055
