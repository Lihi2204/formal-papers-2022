module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2211_14595.OffsetFree

import Mathlib.Data.Finsupp.Defs
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Compiling Counterexamples for Source Statement Discrepancies

Formal verification and explicit counterexamples on genuine carriers for the source statement
discrepancies in `main.tex` (`arXiv:2211.14595v1`), documented
in `README.md#formalization-notes`:

1. **Definition 1 (`\label{def:Wassertein_metric}`, Eq. `\eqref{eq:wasserstein_metric}`,
   line 211)**:
   `Papers.arxiv_2211_14595.unrootedWassersteinCost`,
   `Papers.arxiv_2211_14595.unrootedWassersteinCost_dirac`,
   `Papers.arxiv_2211_14595.erratum_wasserstein_missing_inv_p_triangle` — omitting the outer
   `1 / p` exponent violates the triangle inequality for `p = 2` on Dirac measures at
   `0, 1, 2 ∈ ℝ` (`4 > 1 + 1`).
2. **Eq. `\eqref{eq:approx_prob}` (lines 299 and 305) & Eq. `\eqref{eq:offset-tracking-DRMPC}`
   (line 1093)**:
   `Papers.arxiv_2211_14595.IsUnrepairedApproxStateConstraint`,
   `Papers.arxiv_2211_14595.erratum_approxProb_duplicate_delta` — adding a duplicate `+ δ_k`
   to `z_{i|k} + e_{i|k}` disagrees with `\eqref{eq:tube_form}` and Theorem 1
   `\eqref{eq:seq_lin_MPC}` whenever `δ_k ≠ 0` (illustrated on `f(x, u) = x^2` at `x_k = 1`).
3. **Theorem 1 (`\label{th:exact_reform}`, Eq. `\eqref{eq:seq_lin_MPC}`, line 459), Eq.
   `\eqref{eq:seq_lin_MPC_new}` (line 604), and Eq. `\eqref{eq:offset_lin_MPC}` (line 1104)**:
   `Papers.arxiv_2211_14595.printedConicObj`,
   `Papers.arxiv_2211_14595.erratum_seqLinMpc_objective_mismatch` — starting the stage sum
   at `i = 1` (dropping `z_0^T Q z_0 + v_0^T R v_0`) and writing `Q` instead of `Q_f` at step
   `N` alters the objective value and reverses the strict ordering between feasible trajectories
   (`v_0 ≠ 0` vs `v_0 = 0`).
4. **Theorem 1 (line 502) & Section 4.3 (lines 585--589 and 625--629)**:
   `Papers.arxiv_2211_14595.IsUnrepairedTightenedDualFeasible`,
   `Papers.arxiv_2211_14595.erratum_stackedF_and_du_blocks` — indexing `(λ_j, s_{jl})` per
   constraint row `j` in lines 625--629 makes `\eqref{eq:seq_lin_MPC_new}` strictly weaker than
   `\eqref{eq:new_state_constraints}` (collapsing to per-constraint `\eqref{eq:seq_lin_MPC}`),
   alongside the block-column/stacking dimension mismatches in line 502 (`D_u`) and lines
   585--589 (`\tilde{F}`).

## Main declarations

- `Papers.arxiv_2211_14595.unrootedWassersteinCost`,
  `Papers.arxiv_2211_14595.unrootedWassersteinCost_dirac`,
  `Papers.arxiv_2211_14595.erratum_wasserstein_missing_inv_p_triangle`
- `Papers.arxiv_2211_14595.IsUnrepairedApproxStateConstraint`,
  `Papers.arxiv_2211_14595.erratum_approxProb_duplicate_delta`
- `Papers.arxiv_2211_14595.printedConicObj`,
  `Papers.arxiv_2211_14595.erratum_seqLinMpc_objective_mismatch`
- `Papers.arxiv_2211_14595.IsUnrepairedTightenedDualFeasible`,
  `Papers.arxiv_2211_14595.erratum_stackedF_and_du_blocks`

## Source correspondence

- `main.tex` (`arXiv:2211.14595v1`): lines 211, 299, 305, 459,
  502, 514, 585--589, 604, 625--629, 1093, 1104.

## Formalization Notes

All declarations in this module formally prove the counterexamples summarized above.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open MeasureTheory
open scoped ENNReal Matrix

/-! ### 1. Definition 1 (`\eqref{eq:wasserstein_metric}`, line 211): Missing `1 / p` Exponent -/

section WassersteinExponentErratum

/-- Un-rooted optimal transport cost functional literally printed in Definition 1
(`\eqref{eq:wasserstein_metric}`, line 211):
`inf_Π ∫_{ℝ^2} |x_1 - x_2|^p Π(dx_1, dx_2)` without the outer `1 / p` exponent. -/
def unrootedWassersteinCost (p : ℕ) (μ ν : Measure ℝ) : ℝ :=
  sInf { c : ℝ | ∃ π : Measure (ℝ × ℝ),
    IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      c = ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂π }

/-- Definitional equality for `Papers.arxiv_2211_14595.unrootedWassersteinCost`. -/
theorem unrootedWassersteinCost_def (p : ℕ) (μ ν : Measure ℝ) :
    unrootedWassersteinCost p μ ν =
      sInf { c : ℝ | ∃ π : Measure (ℝ × ℝ),
        IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
          c = ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂π } := rfl

private lemma coupling_dirac_integral_eq (p : ℕ) (a b : ℝ) (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] (hfst : π.fst = Measure.dirac a)
    (hsnd : π.snd = Measure.dirac b) :
    (∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂π) = |a - b| ^ p := by
  have h1 : π (({a}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Set.prod_univ, ← Measure.map_apply measurable_fst (measurableSet_singleton a).compl]
    change π.fst ({a}ᶜ : Set ℝ) = 0
    rw [hfst, Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    simp
  have h2 : π ((Set.univ : Set ℝ) ×ˢ ({b}ᶜ : Set ℝ)) = 0 := by
    rw [Set.univ_prod, ← Measure.map_apply measurable_snd (measurableSet_singleton b).compl]
    change π.snd ({b}ᶜ : Set ℝ) = 0
    rw [hsnd, Measure.dirac_apply' _ (measurableSet_singleton b).compl]
    simp
  have hsub : ({(a, b)}ᶜ : Set (ℝ × ℝ)) ⊆
      (({a}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ ({b}ᶜ : Set ℝ)) := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_and] at hxy
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, and_true, true_and]
    by_cases hxa : x = a
    · exact Or.inr (hxy hxa)
    · exact Or.inl hxa
  have hcompl : π ({(a, b)}ᶜ : Set (ℝ × ℝ)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      π ({(a, b)}ᶜ : Set (ℝ × ℝ))
          ≤ π ((({a}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
              ((Set.univ : Set ℝ) ×ˢ ({b}ᶜ : Set ℝ))) :=
        measure_mono hsub
      _ ≤ π (({a}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) +
            π ((Set.univ : Set ℝ) ×ˢ ({b}ᶜ : Set ℝ)) :=
        measure_union_le _ _
      _ = 0 := by rw [h1, h2, add_zero]
  have hae : ∀ᵐ z ∂π, |z.1 - z.2| ^ p = |a - b| ^ p := by
    have hmem : ∀ᵐ z ∂π, z ∈ ({(a, b)} : Set (ℝ × ℝ)) := by
      rw [ae_iff]
      exact hcompl
    filter_upwards [hmem] with z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Exact value `unrootedWassersteinCost p (Measure.dirac a) (Measure.dirac b) = |a - b| ^ p`
for Dirac measures on `ℝ`. -/
theorem unrootedWassersteinCost_dirac (p : ℕ) (a b : ℝ) :
    unrootedWassersteinCost p (Measure.dirac a) (Measure.dirac b) = |a - b| ^ p := by
  rw [unrootedWassersteinCost_def]
  have hprod : IsProbabilityMeasure ((Measure.dirac a).prod (Measure.dirac b)) :=
    inferInstance
  have hmem : |a - b| ^ p ∈ { c : ℝ | ∃ π : Measure (ℝ × ℝ),
      IsProbabilityMeasure π ∧ π.fst = Measure.dirac a ∧ π.snd = Measure.dirac b ∧
        c = ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂π } :=
    ⟨(Measure.dirac a).prod (Measure.dirac b), hprod, Measure.fst_prod, Measure.snd_prod,
      (coupling_dirac_integral_eq p a b ((Measure.dirac a).prod (Measure.dirac b))
        Measure.fst_prod Measure.snd_prod).symm⟩
  refine le_antisymm (csInf_le ⟨|a - b| ^ p, ?_⟩ hmem) (le_csInf ⟨|a - b| ^ p, hmem⟩ ?_)
  · rintro c ⟨π, hprob, hfst, hsnd, rfl⟩
    exact le_of_eq (coupling_dirac_integral_eq p a b π hfst hsnd).symm
  · rintro c ⟨π, hprob, hfst, hsnd, rfl⟩
    exact le_of_eq (coupling_dirac_integral_eq p a b π hfst hsnd).symm

/-- **Counterexample to Definition 1 (`\label{def:Wassertein_metric}`, line 211)**:
for `p = 2` on `ℝ`, omitting the outer `1 / p` exponent in `\eqref{eq:wasserstein_metric}` gives
`d_w(δ_0, δ_2) = 4 > 2 = d_w(δ_0, δ_1) + d_w(δ_1, δ_2)`, violating the triangle inequality. -/
theorem erratum_wasserstein_missing_inv_p_triangle :
    unrootedWassersteinCost 2 (Measure.dirac 0) (Measure.dirac 1) +
        unrootedWassersteinCost 2 (Measure.dirac 1) (Measure.dirac 2) <
      unrootedWassersteinCost 2 (Measure.dirac 0) (Measure.dirac 2) := by
  rw [unrootedWassersteinCost_dirac, unrootedWassersteinCost_dirac,
    unrootedWassersteinCost_dirac]
  norm_num

end WassersteinExponentErratum

/-! ### 2. Eq. `\eqref{eq:approx_prob}` (lines 299, 305): Duplicate `+ δ_k` Term -/

section DuplicateDeltaErratum

/-- Unrepaired distributionally robust state constraint literally printed in
`\eqref{eq:approx_prob}` (line 305) and `\eqref{eq:offset-tracking-DRMPC}` (line 1093), which adds
a duplicate `+ δ` to `z_{i|k} + e_{i|k}` despite `\eqref{eq:tube_form}` already incorporating `δ`
into `z_{i|k}`. -/
def IsUnrepairedApproxStateConstraint {N nx nu nw nh Nk nF nFN : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) : Prop :=
  let Acl := A + B * K
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
  (∀ (i : Fin N) (j : Fin nF),
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        ((F j) ⬝ᵥ (z (i.1 + 1) +
          errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) (i.1 + 1) + δ) - f j) ∂P
      BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ∧
    (∀ j : Fin nFN,
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        ((FN j) ⬝ᵥ (z N +
          errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) N + δ) - fN j) ∂P
      BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0)

/-- **Counterexample to Eq. `\eqref{eq:approx_prob}` (lines 299 and 305)**:
for the 1D nonlinear plant `f(x, u) = x^2` linearized at `(x_k, u_{k-1}) = (1, 0)` (where
`A_k = 2, B_k = 0, δ_k = -1 ≠ 0`, `z_0 = 1`, `z_1 = 2 · 1 - 1 = 1`), zero disturbance, `ε = 0`,
and state bound `x_1 ≤ 1 / 2`, the unrepaired duplicate-`+ δ_k` constraint
`IsUnrepairedApproxStateConstraint` holds (`1 + 0 - 1 = 0 ≤ 1 / 2`), whereas both the repaired
stochastic formulation `IsApproxTubeDrmpcFeasible` and Theorem 1's conic program
`IsConicTubeDrmpcFeasible` are infeasible (`1 > 1 / 2`). -/
theorem erratum_approxProb_duplicate_delta :
    ∃ (hN : (0 : ℕ) < 1)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (δ xk : Fin 1 → ℝ) (Hw : Matrix (Fin 2) (Fin 1) ℝ) (hw : Fin 2 → ℝ)
      (ξHat : Fin 1 → Fin 1 × Fin 1 → ℝ)
      (F : Matrix (Fin 0) (Fin 1) ℝ) (f : Fin 0 → ℝ)
      (FN : Matrix (Fin 1) (Fin 1) ℝ) (fN : Fin 1 → ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ)
      (z v : ℕ → Fin 1 → ℝ),
      let plant : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ i ↦ (x i) ^ 2
      (∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw) ∧
      A = succLinStateMatrix plant xk 0 ∧
      B = succLinInputMatrix plant xk 0 ∧
      δ = succLinError plant xk 0 ∧
      δ ≠ 0 ∧
      z 0 = xk ∧
      z 1 = A *ᵥ z 0 + B *ᵥ v 0 + δ ∧
      IsUnrepairedApproxStateConstraint A B D K δ Hw hw ξHat 0 F f FN fN z ∧
      ¬ IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat 0 F f FN fN G g z v ∧
      ¬ IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat 0 F f FN fN G g z v := by
  have hN : (0 : ℕ) < 1 := Nat.zero_lt_one
  let plant : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ i ↦ (x i) ^ 2
  let xk : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := succLinStateMatrix plant xk 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := succLinInputMatrix plant xk 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let δ : Fin 1 → ℝ := succLinError plant xk 0
  let Hw : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else -1
  let hw : Fin 2 → ℝ := fun _ ↦ 1
  let ξHat : Fin 1 → Fin 1 × Fin 1 → ℝ := fun _ _ ↦ 0
  have hξ : ∀ l : Fin 1, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw := by
    intro l
    rw [mem_horizonDisturbanceSupport_iff]
    rintro ⟨t, r⟩
    fin_cases l; fin_cases t; fin_cases r <;>
      (simp only [horizonPolyMatrix_apply, horizonPolyRhs_apply, Hw, hw, ξHat, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue]
       norm_num)
  let F : Matrix (Fin 0) (Fin 1) ℝ := ![]
  let f : Fin 0 → ℝ := Fin.elim0
  let FN : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let fN : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let g : Fin 1 → ℝ := fun _ ↦ 1
  let z : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let v : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hA_val : succLinStateMatrix plant xk 0 = Matrix.of fun _ _ ↦ 2 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [succLinStateMatrix_apply]
    have hp :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
        (x := xk)).pow 2
    change fderiv ℝ (fun x : Fin 1 → ℝ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 x) ^ 2) xk
      (Pi.single 0 1) = 2
    rw [hp.fderiv]
    simp [xk]
  have hB_val : succLinInputMatrix plant xk 0 = 0 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [plant]
  have hδ_val : δ = fun _ ↦ -1 := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [δ, succLinError_apply]
    rw [hA_val, hB_val]
    simp [plant, xk, Matrix.mulVec, dotProduct]
    norm_num
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [hδ_val] at h00
    norm_num at h00
  have hz1 : z 1 = A *ᵥ z 0 + B *ᵥ v 0 + δ := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change z 1 0 = (succLinStateMatrix plant xk 0 *ᵥ z 0 +
      succLinInputMatrix plant xk 0 *ᵥ v 0 + δ) 0
    rw [hA_val, hB_val, hδ_val]
    simp [z, Matrix.mulVec, dotProduct]
    norm_num
  have hUnrep : IsUnrepairedApproxStateConstraint A B D K δ Hw hw ξHat 0 F f FN fN z := by
    dsimp only [IsUnrepairedApproxStateConstraint]
    refine ⟨fun _ j ↦ Fin.elim0 j, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hD0 : ∀ (ξ : PiLp 1 (fun _ : Fin 1 × Fin 1 ↦ ℝ)) (k : ℕ),
        errorTubeState (A + B * K) D (stepDisturbance (WithLp.ofLp ξ)) k = 0 := by
      intro ξ k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [errorTubeState_succ, ih]
        simp [D]
    have hval : ∀ ξ : PiLp 1 (fun _ : Fin 1 × Fin 1 ↦ ℝ),
        ((FN 0) ⬝ᵥ (z 1 +
          errorTubeState (A + B * K) D (stepDisturbance (WithLp.ofLp ξ)) 1 + δ) - fN 0) =
        -(1 / 2 : ℝ) := by
      intro ξ
      rw [hD0 ξ 1, hδ_val]
      simp [FN, fN, z, dotProduct]
    have hP0 :
        wassersteinAmbiguitySet (WithLp.linearEquiv 1 ℝ (Fin 1 × Fin 1 → ℝ))
          Hw hw ξHat (uniformSampleWeights 1) 0 =
        {empiricalDisturbanceMeasure (WithLp.linearEquiv 1 ℝ (Fin 1 × Fin 1 → ℝ))
          ξHat (uniformSampleWeights 1)} :=
      wassersteinAmbiguitySet_zero_eq_singleton
        (WithLp.linearEquiv 1 ℝ (Fin 1 × Fin 1 → ℝ)) Hw hw hξ
        (isWeightVec_uniformSampleWeights 1)
    have himg :
        ((fun P : Measure (PiLp 1 (fun _ : Fin 1 × Fin 1 ↦ ℝ)) ↦ ∫ ξ,
          ((FN 0) ⬝ᵥ (z 1 +
            errorTubeState (A + B * K) D (stepDisturbance (WithLp.ofLp ξ)) 1 + δ) - fN 0) ∂P) ''
          wassersteinAmbiguitySet (WithLp.linearEquiv 1 ℝ (Fin 1 × Fin 1 → ℝ))
            Hw hw ξHat (uniformSampleWeights 1) 0) =
        {-(1 / 2 : ℝ)} := by
      rw [hP0, Set.image_singleton]
      congr 1
      simp_rw [hval]
      have : IsProbabilityMeasure
          (empiricalDisturbanceMeasure (WithLp.linearEquiv 1 ℝ (Fin 1 × Fin 1 → ℝ))
            ξHat (uniformSampleWeights 1)) :=
        isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_uniformSampleWeights 1)
      rw [integral_const, probReal_univ, one_smul]
    rw [himg]
    refine ⟨bddAbove_singleton, ?_⟩
    rw [csSup_singleton]
    norm_num
  have hNotConic : ¬ IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat 0 F f FN fN G g z v := by
    rintro ⟨_, _, _, _, hterm⟩
    obtain ⟨lam, s, γ, hlam, hsum, hcon⟩ := hterm 0
    obtain ⟨hγ0, hslack, _⟩ := hcon 0
    have hdot : 0 ≤ γ 0 ⬝ᵥ (horizonPolyRhs 1 hw - horizonPolyMatrix 1 Hw *ᵥ ξHat 0) :=
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg (hγ0 q) (sub_nonneg.mpr (hξ 0 q))
    have hsam :
        ((FN 0) ⬝ᵥ (z 1 +
          disturbanceStateConvBlock 1 (A + B * K) D ⟨1, Nat.lt_succ_self 1⟩ *ᵥ ξHat 0) - fN 0) =
        1 / 2 := by
      simp [FN, fN, z, D, ξHat, Matrix.mulVec, dotProduct]
      norm_num
    rw [hsam] at hslack
    simp only [Fin.sum_univ_one] at hsum
    linarith [hlam, hdot]
  have hNotApprox : ¬ IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat 0 F f FN fN G g z v := by
    intro hApp
    exact hNotConic
      ((exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ le_rfl F f FN fN G g z v).mp
        hApp)
  exact ⟨hN, A, B, D, K, δ, xk, Hw, hw, ξHat, F, f, FN, fN, G, g, z, v,
    hξ, rfl, rfl, rfl, hδ_ne, rfl, hz1, hUnrep, hNotApprox, hNotConic⟩

end DuplicateDeltaErratum

/-! ### 3. Theorem 1 (`\eqref{eq:seq_lin_MPC}`, line 459): Stage-0 Omission & Terminal `Q` -/

section ObjectiveMismatchErratum

/-- Printed deterministic objective in `\eqref{eq:seq_lin_MPC}` (line 459),
`\eqref{eq:seq_lin_MPC_new}` (line 604), and `\eqref{eq:offset_lin_MPC}` (line 1104):
sums from `i = 1` to `N - 1` (omitting `z_0^T Q z_0 + v_0^T R v_0`) and uses `Q` instead of
`Q_f` at step `N`. -/
def printedConicObj (N : ℕ) {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ i : Fin (N - 1), (quadForm Q (z (i.1 + 1)) + quadForm R (v (i.1 + 1)))) +
    quadForm Q (z N)

/-- Definitional equality for `Papers.arxiv_2211_14595.printedConicObj`. -/
theorem printedConicObj_def (N : ℕ) {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    printedConicObj N Q R z v =
      (∑ i : Fin (N - 1), (quadForm Q (z (i.1 + 1)) + quadForm R (v (i.1 + 1)))) +
        quadForm Q (z N) := rfl

private lemma posDef_of_diag {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i : Fin n, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal d, fun x hx ↦ ?_⟩
  have hxne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext h)
  obtain ⟨i₀, hi₀⟩ := hxne
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hterm : ∀ i : Fin n, (x.sum fun j xj ↦ star (x i) * Matrix.diagonal d i j * xj) =
      d i * (x i * x i) := by
    intro i
    rw [Finsupp.sum_fintype _ _ (fun j ↦ by by_cases hj : j = i <;> simp [hj]),
      Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, star_trivial]
      ring
    · intro j _ hj
      simp [Matrix.diagonal_apply_ne d hj.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hterm]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hd i)) (mul_self_nonneg (x i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (mul_self_pos.mpr hi₀)⟩

/-- **Counterexample to Eq. `\eqref{eq:seq_lin_MPC}` (line 459) and Eq. `\eqref{eq:seq_lin_MPC_new}`
(line 604)**: on a 1D `N = 2` system with positive-definite `Q = [[1]]`, `R = [[1]]`, and
`Q_f = [[2]]`, starting the stage sum at `i = 1` (dropping `v_0^T R v_0`) and replacing `Q_f` by `Q`
both changes the objective value (`printedConicObj 2 Q R z₁ v₁ ≠ tubeConicDetObj 2 Q R Qf z₁ v₁`)
and reverses the strict preference between two trajectories (`tubeConicDetObj 2 Q R Qf z₂ v₂ <
tubeConicDetObj 2 Q R Qf z₁ v₁` whereas `printedConicObj 2 Q R z₁ v₁ < printedConicObj 2 Q R z₂
v₂`). -/
theorem erratum_seqLinMpc_objective_mismatch :
    ∃ (Q Qf : Matrix (Fin 1) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (z₁ v₁ z₂ v₂ : ℕ → Fin 1 → ℝ),
      Q.PosDef ∧ R.PosDef ∧ Qf.PosDef ∧
      printedConicObj 2 Q R z₁ v₁ ≠ tubeConicDetObj 2 Q R Qf z₁ v₁ ∧
      tubeConicDetObj 2 Q R Qf z₂ v₂ < tubeConicDetObj 2 Q R Qf z₁ v₁ ∧
      printedConicObj 2 Q R z₁ v₁ < printedConicObj 2 Q R z₂ v₂ := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ 1
  let Qf : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ 2
  let z₁ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let v₁ : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 2 else 0
  let z₂ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let v₂ : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 0 else 1
  have hQ : Q.PosDef := by
    refine posDef_of_diag _ fun i ↦ ?_
    fin_cases i
    norm_num
  have hR : R.PosDef := by
    refine posDef_of_diag _ fun i ↦ ?_
    fin_cases i
    norm_num
  have hQf : Qf.PosDef := by
    refine posDef_of_diag _ fun i ↦ ?_
    fin_cases i
    norm_num
  have hp1 : printedConicObj 2 Q R z₁ v₁ = 2 := by
    simp [printedConicObj_def, quadForm_apply, Q, R, z₁, v₁, Matrix.mulVec, dotProduct]
    norm_num
  have hp2 : printedConicObj 2 Q R z₂ v₂ = 3 := by
    simp [printedConicObj_def, quadForm_apply, Q, R, z₂, v₂, Matrix.mulVec, dotProduct]
    norm_num
  have ht1 : tubeConicDetObj 2 Q R Qf z₁ v₁ = 8 := by
    simp [tubeConicDetObj_apply, quadForm_apply, Q, R, Qf, z₁, v₁, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct]
    norm_num
  have ht2 : tubeConicDetObj 2 Q R Qf z₂ v₂ = 5 := by
    simp [tubeConicDetObj_apply, quadForm_apply, Q, R, Qf, z₂, v₂, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨Q, Qf, R, z₁, v₁, z₂, v₂, hQ, hR, hQf, ?_, ?_, ?_⟩
  · rw [hp1, ht1]; norm_num
  · rw [ht1, ht2]; norm_num
  · rw [hp1, hp2]; norm_num

end ObjectiveMismatchErratum

/-! ### 4. Section 4.3 (lines 585--589 and 625--629): Row-Indexed Dual `(λ_j, s_{jl})` -/

section TightenedDualIndexingErratum

/-- Unrepaired tightened-constraint dual feasibility literally printed in Section 4.3
(`\eqref{eq:seq_lin_MPC_new}`, lines 625--629), which indexes `(λ_j, s_{jl})` per stacked state row
`j : TightenedStateIdx N nF nFN` rather than using a single shared scalar `λ` and per-sample
epigraph variables `s_l`. -/
def IsUnrepairedTightenedDualFeasible {N nx nu nw nh Nk nF nFN : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) : Prop :=
  let Acl := A + B * K
  ∀ q : TightenedStateIdx N nF nFN,
    ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
      0 ≤ lam ∧
      lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
      ∀ l : Fin Nk,
        0 ≤ γ l ∧
        ((stackedHorizonStateMatrix N F FN *ᵥ
            stackedHorizonStateVec N
              (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (ξHat l)) k)) -
          stackedHorizonStateRhs (N := N) f fN) q +
          γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l -
          tightenedStateDualVec N Acl D F FN q)‖ ≤ lam

/-- **Counterexample to Section 4.3 (`\eqref{eq:seq_lin_MPC_new}`, lines 625--629)**:
on the concrete 1D system of `tightened_strict_gap_witness` (`N = 1, nF = 0, nFN = 2, Nk = 2,
ε = 1 / 2`), indexing `(λ_j, s_{jl})` by row `j` in lines 625--629 makes the dual inequalities
**satisfiable** (`IsUnrepairedTightenedDualFeasible` holds because each row chooses its own
`s_{jl}`), whereas the true tightened problem `\eqref{eq:new_state_constraints}`
(`IsTightenedConicDrmpcFeasible` / `IsTightenedTubeDrmpcFeasible`) is **infeasible**. -/
theorem erratum_stackedF_and_du_blocks :
    ∃ (hkne : (Finset.univ : Finset (TightenedStateIdx 1 0 2)).Nonempty)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (δ xk : Fin 1 → ℝ) (Hw : Matrix (Fin 2) (Fin 1) ℝ) (hw : Fin 2 → ℝ)
      (ξHat : Fin 2 → Fin 1 × Fin 1 → ℝ)
      (F : Matrix (Fin 0) (Fin 1) ℝ) (f : Fin 0 → ℝ)
      (FN : Matrix (Fin 2) (Fin 1) ℝ) (fN : Fin 2 → ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ)
      (z v : ℕ → Fin 1 → ℝ),
      (∀ l : Fin 2, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw) ∧
      IsUnrepairedTightenedDualFeasible A B D K Hw hw ξHat (1 / 2) F f FN fN z ∧
      ¬ IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat (1 / 2) F f FN fN G g z v ∧
      ¬ IsTightenedTubeDrmpcFeasible hkne A B D K δ xk Hw hw ξHat (1 / 2)
        F f FN fN G g z v := by
  have hN : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hkne : (Finset.univ : Finset (TightenedStateIdx 1 0 2)).Nonempty :=
    ⟨Sum.inr 0, Finset.mem_univ _⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let δ : Fin 1 → ℝ := 0
  let xk : Fin 1 → ℝ := 0
  let Hw : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else -1
  let hw : Fin 2 → ℝ := fun _ ↦ 2
  let ξHat : Fin 2 → Fin 1 × Fin 1 → ℝ := fun l _ ↦ if l.1 = 0 then -1 else 1
  have hξ : ∀ l : Fin 2, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw := by
    intro l
    rw [mem_horizonDisturbanceSupport_iff]
    rintro ⟨t, r⟩
    fin_cases l <;> fin_cases t <;> fin_cases r <;>
      (simp only [horizonPolyMatrix_apply, horizonPolyRhs_apply, Hw, hw, ξHat, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue]
       norm_num)
  let F : Matrix (Fin 0) (Fin 1) ℝ := ![]
  let f : Fin 0 → ℝ := Fin.elim0
  let FN : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 2 else -2
  let fN : Fin 2 → ℝ := fun _ ↦ 11 / 10
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let g : Fin 1 → ℝ := fun _ ↦ 1
  let z : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let v : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hUnrep :
      IsUnrepairedTightenedDualFeasible A B D K Hw hw ξHat (1 / 2) F f FN fN z := by
    rintro (⟨i, _⟩ | j)
    · exact Fin.elim0 i
    · fin_cases j
      · refine ⟨2, fun l : Fin 2 ↦ if l.1 = 0 then -(31 : ℝ) / 10 else 9 / 10,
          fun _ _ ↦ 0, by norm_num, ?_, fun l ↦ ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue]
          norm_num
        · refine ⟨le_rfl, ?_, ?_⟩
          · rw [stackedHorizonStateMatrix_mulVec_sub_apply hN]
            fin_cases l <;>
              (simp [FN, fN, z, D, A, ξHat, Matrix.mulVec, dotProduct]
               norm_num)
          · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
            rintro ⟨t, r⟩
            fin_cases t; fin_cases r
            rw [tightenedStateDualVec_inr]
            simp [FN, D, A, Matrix.mulVec, dotProduct]
      · refine ⟨2, fun l : Fin 2 ↦ if l.1 = 0 then (9 : ℝ) / 10 else -(31 : ℝ) / 10,
          fun _ _ ↦ 0, by norm_num, ?_, fun l ↦ ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue]
          norm_num
        · refine ⟨le_rfl, ?_, ?_⟩
          · rw [stackedHorizonStateMatrix_mulVec_sub_apply hN]
            fin_cases l <;>
              (simp [FN, fN, z, D, A, ξHat, Matrix.mulVec, dotProduct]
               norm_num)
          · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
            rintro ⟨t, r⟩
            fin_cases t; fin_cases r
            rw [tightenedStateDualVec_inr]
            simp [FN, D, A, Matrix.mulVec, dotProduct]
  have hNotTight :
      ¬ IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat (1 / 2) F f FN fN G g z v := by
    rintro ⟨_, _, _, lam, s, γ, hlam, hsum, hcon⟩
    have h0 := (hcon 0 (Sum.inr 1)).2.1
    have h1 := (hcon 1 (Sum.inr 0)).2.1
    have hdot0 : 0 ≤ γ 0 (Sum.inr 1) ⬝ᵥ
        (horizonPolyRhs 1 hw - horizonPolyMatrix 1 Hw *ᵥ ξHat 0) :=
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg ((hcon 0 (Sum.inr 1)).1 q) (sub_nonneg.mpr (hξ 0 q))
    have hdot1 : 0 ≤ γ 1 (Sum.inr 0) ⬝ᵥ
        (horizonPolyRhs 1 hw - horizonPolyMatrix 1 Hw *ᵥ ξHat 1) :=
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg ((hcon 1 (Sum.inr 0)).1 q) (sub_nonneg.mpr (hξ 1 q))
    rw [stackedHorizonStateMatrix_mulVec_sub_apply hN] at h0 h1
    dsimp only at h0 h1
    have h0val : (FN 1) ⬝ᵥ
        (z 1 + errorTubeState (A + B * K) D (stepDisturbance (ξHat 0)) 1) - fN 1 = 9 / 10 := by
      simp [FN, fN, z, D, ξHat, Matrix.mulVec, dotProduct]
      norm_num
    have h1val : (FN 0) ⬝ᵥ
        (z 1 + errorTubeState (A + B * K) D (stepDisturbance (ξHat 1)) 1) - fN 0 = 9 / 10 := by
      simp [FN, fN, z, D, ξHat, Matrix.mulVec, dotProduct]
      norm_num
    rw [h0val] at h0
    rw [h1val] at h1
    simp only [Fin.sum_univ_two, Fin.isValue] at hsum
    linarith [hlam, hdot0, hdot1]
  have hε : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hNotTightTube :
      ¬ IsTightenedTubeDrmpcFeasible hkne A B D K δ xk Hw hw ξHat (1 / 2)
        F f FN fN G g z v := by
    intro ht
    exact hNotTight
      ((tightened_conic_reformulation_feasible_iff hN hkne A B D K δ xk Hw hw hξ hε
        F f FN fN G g z v).mp ht)
  exact ⟨hkne, A, B, D, K, δ, xk, Hw, hw, ξHat, F, f, FN, fN, G, g, z, v,
    hξ, hUnrep, hNotTight, hNotTightTube⟩

end TightenedDualIndexingErratum

end Papers.arxiv_2211_14595
