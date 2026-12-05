module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Submodular Minimization, Polyhedral Error Bounds, Threshold Rounding, and Examples

Submodular minimization, polyhedral error bounds, threshold rounding, and benchmark problem
analysis for McMeel and Parpas (`arXiv:2207.02078v1`):

1. **Chain convex combination, $\phi$-rounding, and exactness**: `lovaszExtension` on `[0, 1]^E`
   as a convex combination of `f (chainPrefix σ k)` (`chainWeight`), $\phi$-rounding for
   $\varepsilon$-minimizers (`phi_rounding_eps_opt`), exactness of the Lovász relaxation, and a
   counterexample showing that maximizing `f (thresholdSet x φ)` fails.
2. **Local and polyhedral error bounds, Lovász epigraph**: `HasLocalErrorBound`, Hoffman-based
   `exists_polyhedral_error_bound`, its `L²(π)` lift (`l2_error_bound_of_pointwise_polyhedral`),
   the polyhedral epigraph and linear error bound of `lovaszExtension` over `[0, 1]^n`, and the
   weighted piecewise-constant truncation corollary (`truncatedLovaszObj`).
3. **Threshold rounding at `1 - ε`**: `mem_minimizer_of_threshold_rounding` under iterate
   closeness `|x e - x* e| ≤ ε` (`ε < 1 / 2`), alongside sharpness counterexamples for
   function-value closeness, `ε > 1 / 2`, and non-optimality of `{e | 1 - ε < x e}` itself.
4. **Experimental benchmarks**: the asymmetric piecewise quadratic `quadRSGObj` (sharp `φ = 1 / 2`
   bound + disproof of the linear `√(4 / L)` bound) and the 4-vertex path min-cut `pathCutFn`
   (submodularity, exact Lovász extension formula, and completeSpace minimizer classification).

## Main declarations

* `Papers.arxiv_2207_02078.chainWeight`, `Papers.arxiv_2207_02078.thresholdSet`,
  `Papers.arxiv_2207_02078.lovaszExtension_eq_sum_chainWeight`,
  `Papers.arxiv_2207_02078.exists_thresholdSet_le_lovaszExtension`,
  `Papers.arxiv_2207_02078.phi_rounding_eps_opt`,
  `Papers.arxiv_2207_02078.lovaszExtension_ge_min_setFn`,
  `Papers.arxiv_2207_02078.isMinOn_lovaszExtension_indicator_of_isMin`,
  `Papers.arxiv_2207_02078.not_max_phi_rounding_eps_opt`.
* `Papers.arxiv_2207_02078.HasLocalErrorBound`,
  `Papers.arxiv_2207_02078.HasLocalErrorBound.infDist_le_pow`,
  `Papers.arxiv_2207_02078.exists_polyhedral_error_bound`,
  `Papers.arxiv_2207_02078.hasLocalErrorBound_of_polyhedral`,
  `Papers.arxiv_2207_02078.l2_error_bound_of_pointwise_polyhedral`,
  `Papers.arxiv_2207_02078.lovaszExtension_eq_sup'_greedyVec`,
  `Papers.arxiv_2207_02078.unitCube`, `Papers.arxiv_2207_02078.lovaszMinVal`,
  `Papers.arxiv_2207_02078.lovaszOptSet`, `Papers.arxiv_2207_02078.truncatedLovaszObj`,
  `Papers.arxiv_2207_02078.isConvexPolyhedron_epigraph_lovaszExtension`,
  `Papers.arxiv_2207_02078.exists_lovaszExtension_error_bound`,
  `Papers.arxiv_2207_02078.isConvexPolyhedron_epigraph_truncated_lovaszExtension`,
  `Papers.arxiv_2207_02078.exists_truncated_lovaszExtension_error_bound`.
* `Papers.arxiv_2207_02078.mem_minimizer_of_threshold_rounding`,
  `Papers.arxiv_2207_02078.not_mem_minimizer_of_funcVal_eps_threshold_rounding`,
  `Papers.arxiv_2207_02078.exists_threshold_set_not_minimizer`.
* `Papers.arxiv_2207_02078.quadRSGObj`, `Papers.arxiv_2207_02078.quadRSGObj_nonneg`,
  `Papers.arxiv_2207_02078.quadRSGObj_eq_zero_iff`,
  `Papers.arxiv_2207_02078.quadRSGObj_error_bound`,
  `Papers.arxiv_2207_02078.quadRSGObj_sqrt_error_bound`,
  `Papers.arxiv_2207_02078.not_quadRSGObj_linear_bound`,
  `Papers.arxiv_2207_02078.l2_quadRSGObj_error_bound`,
  `Papers.arxiv_2207_02078.not_l2_quadRSGObj_linear_bound`.
* `Papers.arxiv_2207_02078.pathCutFn`, `Papers.arxiv_2207_02078.isSubmodular_pathCutFn`,
  `Papers.arxiv_2207_02078.lovaszExtension_pathCutFn_eq`,
  `Papers.arxiv_2207_02078.isMinOn_pathLovasz_iff`,
  `Papers.arxiv_2207_02078.isMinOn_lovaszExtension_pathCutFn_iff`,
  `Papers.arxiv_2207_02078.pathOptCurve`,
  `Papers.arxiv_2207_02078.stronglyMeasurable_pathOptCurve`.

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):

* Section 2.1 (lines 199–228): `chainWeight`, `lovaszExtension_eq_sum_chainWeight`, `thresholdSet`,
  `exists_thresholdSet_le_lovaszExtension`, `phi_rounding_eps_opt`, `lovaszExtension_ge_min_setFn`,
  `isMinOn_lovaszExtension_indicator_of_isMin`, `not_max_phi_rounding_eps_opt`.
* Section 5 (`\label{defn::localerrorbound}`, lines 441–474): `HasLocalErrorBound`,
  `HasLocalErrorBound.infDist_le_pow`, `exists_polyhedral_error_bound`,
  `hasLocalErrorBound_of_polyhedral`, `l2_error_bound_of_pointwise_polyhedral`,
  `lovaszExtension_eq_sup'_greedyVec`, `isConvexPolyhedron_epigraph_lovaszExtension`,
  `exists_lovaszExtension_error_bound`, `isConvexPolyhedron_epigraph_truncated_lovaszExtension`,
  `exists_truncated_lovaszExtension_error_bound`.
* Section 5.1 (lines 476–490): `mem_minimizer_of_threshold_rounding`,
  `not_mem_minimizer_of_funcVal_eps_threshold_rounding`, `exists_threshold_set_not_minimizer`.
* Section 6.1 (`\label{eqn::QuadraticRSG}`, lines 576–598): `quadRSGObj`, `quadRSGObj_nonneg`,
  `quadRSGObj_eq_zero_iff`, `quadRSGObj_error_bound`, `quadRSGObj_sqrt_error_bound`,
  `not_quadRSGObj_linear_bound`, `l2_quadRSGObj_error_bound`, `not_l2_quadRSGObj_linear_bound`.
* Section 6.2 (`\label{exmp::IntroConvex}`, lines 611–648): `pathCutFn`,
  `isSubmodular_pathCutFn`, `lovaszExtension_pathCutFn_eq`, `isMinOn_pathLovasz_iff`,
  `isMinOn_lovaszExtension_pathCutFn_iff`, `pathOptCurve`, `stronglyMeasurable_pathOptCurve`.

## Formalization Notes

* Section 2.1 (line 225): $\phi$-rounding requires minimizing rather than maximizing $f(X_\phi)$
  over $\phi \in [0, 1]$ (`phi_rounding_eps_opt` vs `not_max_phi_rounding_eps_opt`).
* Section 5.1 (lines 485–487): threshold rounding at $1 - \varepsilon$ requires iterate closeness
  with $\varepsilon < 1 / 2$ rather than function-value closeness alone
  (`mem_minimizer_of_threshold_rounding` vs `not_mem_minimizer_of_funcVal_eps_threshold_rounding`).
* Section 6.1 (line 596): `quadRSGObj` satisfies a Hölder (`φ = 1 / 2`) bound with constant
  `√(4 / min μ L)` (`quadRSGObj_sqrt_error_bound`, `l2_quadRSGObj_error_bound`), whereas the
  linear `√(4 / L)` bound fails at `μ = 1, L = 50` (`not_quadRSGObj_linear_bound`,
  `not_l2_quadRSGObj_linear_bound`).
* Section 6.2 (line 626): at `θ = 2`, the minimizer set of `pathCutFn`'s Lovász extension on
  `[0, 1]^2` is the full segment `{(t, 1) | t ∈ [0, 1]}` (`isMinOn_pathLovasz_iff`).
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2207_02078

/-! ### Section 2.1: Chain convex combination, $\phi$-rounding, and exactness -/

section ChainWeights

variable {E : Type*}

/-- Convex-combination weights along `σ : Fin n ≃ E` for `x : E → ℝ` in `[0, 1]^E`:
`λ₀ = 1 - x (σ 0)`, `λ_j = x (σ (j - 1)) - x (σ j)` (`1 ≤ j < n`), and `λ_n = x (σ (n - 1))`. -/
def chainWeight {n : ℕ} (σ : Fin n ≃ E) (x : E → ℝ) (k : Fin (n + 1)) : ℝ :=
  if hn : n = 0 then 1
  else
    have hm : 0 < n := Nat.pos_of_ne_zero hn
    if k.val = 0 then 1 - x (σ ⟨0, hm⟩)
    else if hlt : k.val < n then
      x (σ ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩) - x (σ ⟨k.val, hlt⟩)
    else x (σ ⟨n - 1, Nat.sub_lt hm zero_lt_one⟩)

/-- Definitional formula for `chainWeight`. -/
theorem chainWeight_def {n : ℕ} (σ : Fin n ≃ E) (x : E → ℝ) (k : Fin (n + 1)) :
    chainWeight σ x k =
      if hn : n = 0 then 1
      else
        have hm : 0 < n := Nat.pos_of_ne_zero hn
        if k.val = 0 then 1 - x (σ ⟨0, hm⟩)
        else if hlt : k.val < n then
          x (σ ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩) - x (σ ⟨k.val, hlt⟩)
        else x (σ ⟨n - 1, Nat.sub_lt hm zero_lt_one⟩) := rfl

@[simp, grind =] theorem chainWeight_zero {m : ℕ} (σ : Fin (m + 1) ≃ E) (x : E → ℝ) :
    chainWeight σ x 0 = 1 - x (σ 0) := by simp [chainWeight_def]

@[simp, grind =]
theorem chainWeight_castSucc_succ {m : ℕ} (σ : Fin (m + 1) ≃ E) (x : E → ℝ) (j : Fin m) :
    chainWeight σ x j.castSucc.succ = x (σ j.castSucc) - x (σ j.succ) := by
  rw [chainWeight_def, dite_eq_right (Nat.succ_ne_zero m), Fin.val_succ, Fin.val_castSucc]
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero j.val), dite_eq_left (Nat.succ_lt_succ j.isLt)]; rfl

@[simp, grind =] theorem chainWeight_last {m : ℕ} (σ : Fin (m + 1) ≃ E) (x : E → ℝ) :
    chainWeight σ x (Fin.last (m + 1)) = x (σ (Fin.last m)) := by
  rw [chainWeight_def, dite_eq_right (Nat.succ_ne_zero m), Fin.val_last]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero m), dite_eq_right (lt_irrefl (m + 1))]; rfl

/-- When `x ∈ [0, 1]^E` and `x ∘ σ` is antitone, every chain weight is nonnegative. -/
theorem chainWeight_nonneg {n : ℕ} {σ : Fin n ≃ E} {x : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hσ : Antitone (x ∘ σ)) (k : Fin (n + 1)) :
    0 ≤ chainWeight σ x k := by
  cases n with
  | zero => simp [chainWeight_def]
  | succ m =>
    refine Fin.cases (by rw [chainWeight_zero]; linarith [(hx (σ 0)).2]) (fun i ↦ ?_) k
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, chainWeight_last]
      exact (hx (σ (Fin.last m))).1
    · rw [chainWeight_castSucc_succ]; exact sub_nonneg.mpr (hσ (Fin.castSucc_le_succ j))

private lemma sum_sub_fin_succ {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (a j.castSucc - a j.succ) = a 0 - a (Fin.last m) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ j : Fin d, (a j.castSucc.castSucc - a j.succ.castSucc) =
        a 0 - a (Fin.last d).castSucc := by simpa using ih (fun k ↦ a k.castSucc)
    have hconv : ∑ j : Fin d, (a j.castSucc.castSucc - a j.castSucc.succ) =
        ∑ j : Fin d, (a j.castSucc.castSucc - a j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
    rw [hconv, hstep, show (Fin.last d).succ = Fin.last (d + 1) from rfl]; ring

/-- The chain weights always sum to `1`. -/
theorem sum_chainWeight {n : ℕ} (σ : Fin n ≃ E) (x : E → ℝ) :
    ∑ k : Fin (n + 1), chainWeight σ x k = 1 := by
  cases n with
  | zero => simp [chainWeight_def]
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, chainWeight_zero,
      show (Fin.last m).succ = Fin.last (m + 1) from rfl, chainWeight_last]
    simp_rw [chainWeight_castSucc_succ]; rw [sum_sub_fin_succ (fun i ↦ x (σ i))]; ring

/-- Every coordinate `x e` equals the `chainWeight` convex combination of `chainPrefix σ k`
indicators. -/
theorem eq_sum_chainWeight_indicator [DecidableEq E] {n : ℕ} (σ : Fin n ≃ E) (x : E → ℝ)
    (e : E) :
    x e = ∑ k : Fin (n + 1), chainWeight σ x k * (if e ∈ chainPrefix σ k then (1 : ℝ) else 0) := by
  have : Fintype E := Fintype.ofEquiv (Fin n) σ
  cases n with
  | zero => exact (σ.symm e).elim0
  | succ m =>
    let ind : E → ℝ := fun e' ↦ if e' = e then 1 else 0
    have hlhs : x e = ∑ e' : E, x e' * ind e' := by simp [ind]
    rw [hlhs, sum_mul_eq_sum_sub_mul_chainPrefix σ x ind, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [chainPrefix_zero, Finset.notMem_empty, ↓reduceIte, mul_zero, zero_add,
      chainWeight_castSucc_succ, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
      chainWeight_last, chainPrefix_last, Finset.mem_univ, mul_one]
    have hind (S : Finset E) : ∑ e' ∈ S, ind e' = if e ∈ S then (1 : ℝ) else 0 := by simp [ind]
    simp only [hind, Finset.mem_univ, ↓reduceIte, mul_one]

end ChainWeights

section ChainConvexCombination

variable {E : Type*} [Fintype E]

/-- **Chain convex-combination representation of `lovaszExtension`**: for `f ∅ = 0` and antitone
`x ∘ σ`, `lovaszExtension f x = ∑ k : Fin (n + 1), chainWeight σ x k * f (chainPrefix σ k)`. -/
theorem lovaszExtension_eq_sum_chainWeight {n : ℕ} {f : Finset E → ℝ} (h0 : f ∅ = 0)
    {x : E → ℝ} {σ : Fin n ≃ E} (hσ : Antitone (x ∘ σ)) :
    lovaszExtension f x = ∑ k : Fin (n + 1), chainWeight σ x k * f (chainPrefix σ k) := by
  classical
  rw [lovaszExtension_eq_sum_greedyVec f hσ]
  cases n with
  | zero => have : IsEmpty E := σ.symm.isEmpty; simp [h0]
  | succ m =>
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ x (greedyVec f σ), Fin.sum_univ_succ,
      Fin.sum_univ_castSucc, chainPrefix_zero, h0, mul_zero, zero_add,
      show (Fin.last m).succ = Fin.last (m + 1) from rfl, chainWeight_last, chainPrefix_last,
      sum_greedyVec_univ_of_map_empty h0 σ]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [chainWeight_castSucc_succ, sum_greedyVec_chainPrefix_of_map_empty h0 σ]

/-- The superlevel threshold set `X_φ = {e | φ ≤ x e}` used in $\phi$-rounding. -/
noncomputable def thresholdSet (x : E → ℝ) (φ : ℝ) : Finset E := by
  classical exact Finset.univ.filter fun e ↦ φ ≤ x e

/-- Definitional formula for `thresholdSet`. -/
theorem thresholdSet_def (x : E → ℝ) (φ : ℝ) [DecidablePred fun e ↦ φ ≤ x e] :
    thresholdSet x φ = Finset.univ.filter (fun e ↦ φ ≤ x e) := by
  dsimp only [thresholdSet]; congr

@[simp, grind =] theorem mem_thresholdSet_iff {x : E → ℝ} {φ : ℝ} {e : E} :
    e ∈ thresholdSet x φ ↔ φ ≤ x e := by
  classical rw [thresholdSet_def, Finset.mem_filter]; simp

/-- Every positively weighted `chainPrefix σ k` equals `thresholdSet x φ` for some `φ ∈ [0, 1]`. -/
theorem exists_thresholdSet_eq_chainPrefix_of_pos {n : ℕ} {σ : Fin n ≃ E} {x : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hσ : Antitone (x ∘ σ)) {k : Fin (n + 1)}
    (hk : 0 < chainWeight σ x k) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, thresholdSet x φ = chainPrefix σ k := by
  cases n with
  | zero =>
    have : IsEmpty E := σ.symm.isEmpty
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ext e; exact isEmptyElim e⟩
  | succ m =>
    refine Fin.cases ?_ (fun i ↦ ?_) k hk
    · intro hpos; rw [chainWeight_zero] at hpos
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; ext e
      simp only [mem_thresholdSet_iff, chainPrefix_zero, Finset.notMem_empty, iff_false, not_le]
      linarith [show x e ≤ x (σ 0) by simpa using hσ (Fin.zero_le (σ.symm e))]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro _; refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; ext e; simp [(hx e).1]
      · intro hpos; rw [chainWeight_castSucc_succ] at hpos
        refine ⟨x (σ j.castSucc), hx (σ j.castSucc), ?_⟩; ext e
        rw [mem_thresholdSet_iff, mem_chainPrefix_iff, Fin.val_succ, Fin.val_castSucc,
          Nat.lt_succ_iff]
        refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
        · by_contra hnot
          have hge' : j.succ ≤ σ.symm e :=
            Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_le hnot))
          linarith [show x e ≤ x (σ j.succ) by simpa using hσ hge', sub_pos.mp hpos]
        · have hle' : σ.symm e ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by simpa using hle)
          simpa using hσ hle'

/-- **$\phi$-rounding inequality**: for any `f ∅ = 0` and `x ∈ [0, 1]^E`, there exists
`φ ∈ [0, 1]` such that `f (thresholdSet x φ) ≤ lovaszExtension f x`. -/
theorem exists_thresholdSet_le_lovaszExtension {f : Finset E → ℝ} (h0 : f ∅ = 0) {x : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, f (thresholdSet x φ) ≤ lovaszExtension f x := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  let P : Finset (Fin (Fintype.card E + 1)) := Finset.univ.filter fun k ↦ 0 < chainWeight σ x k
  have h0_of_notMem : ∀ k, k ∉ P → chainWeight σ x k = 0 := fun k hkP ↦
    le_antisymm (not_lt.mp fun hpos ↦ hkP (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩))
      (chainWeight_nonneg hx hσ k)
  have hP_ne : P.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ k, chainWeight σ x k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ h0_of_notMem k (by simp [hemp])
    linarith [sum_chainWeight σ x]
  obtain ⟨k₀, hk₀P, hk₀min⟩ := Finset.exists_min_image P (fun k ↦ f (chainPrefix σ k)) hP_ne
  obtain ⟨φ, hφ, hset⟩ :=
    exists_thresholdSet_eq_chainPrefix_of_pos hx hσ (Finset.mem_filter.mp hk₀P).2
  refine ⟨φ, hφ, ?_⟩
  rw [hset, lovaszExtension_eq_sum_chainWeight h0 hσ, ← Finset.sum_subset (Finset.subset_univ P)
    (fun k _ hkP ↦ by simp [h0_of_notMem k hkP])]
  have hsumP : ∑ k ∈ P, chainWeight σ x k = 1 := by
    rw [← sum_chainWeight σ x]
    exact Finset.sum_subset (Finset.subset_univ P) fun k _ hkP ↦ h0_of_notMem k hkP
  calc
    f (chainPrefix σ k₀) = ∑ k ∈ P, chainWeight σ x k * f (chainPrefix σ k₀) := by
      rw [← Finset.sum_mul, hsumP, one_mul]
    _ ≤ ∑ k ∈ P, chainWeight σ x k * f (chainPrefix σ k) :=
      Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hk₀min k hk) (Finset.mem_filter.mp hk).2.le

/-- **$\phi$-rounding procedure for $\varepsilon$-minimizers**: if `x ∈ [0, 1]^E` satisfies
`∀ S, lovaszExtension f x ≤ f S + ε` (`f ∅ = 0`), then some `φ ∈ [0, 1]` yields
`∀ S, f (thresholdSet x φ) ≤ f S + ε`. -/
theorem phi_rounding_eps_opt {f : Finset E → ℝ} (h0 : f ∅ = 0) {x : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hopt : ∀ S : Finset E, lovaszExtension f x ≤ f S + ε) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, ∀ S : Finset E, f (thresholdSet x φ) ≤ f S + ε := by
  obtain ⟨φ, hφ, hle⟩ := exists_thresholdSet_le_lovaszExtension h0 hx
  exact ⟨φ, hφ, fun S ↦ hle.trans (hopt S)⟩

/-- **Exactness lower bound**: for `f ∅ = 0`, any global minimizer `S*` of `f` bounds
`lovaszExtension f x` from below for every `x ∈ [0, 1]^E`. -/
theorem lovaszExtension_ge_min_setFn {f : Finset E → ℝ} (h0 : f ∅ = 0) {x : E → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) {SStar : Finset E} (hmin : ∀ S : Finset E, f SStar ≤ f S) :
    f SStar ≤ lovaszExtension f x := by
  obtain ⟨φ, -, hle⟩ := exists_thresholdSet_le_lovaszExtension h0 hx
  exact (hmin (thresholdSet x φ)).trans hle

/-- **Exactness of the Lovász relaxation**: for `f ∅ = 0`, `S*` minimizes `f` if and only if its
`{0, 1}`-indicator minimizes `lovaszExtension f` on `[0, 1]^E`. -/
theorem isMinOn_lovaszExtension_indicator_of_isMin [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (SStar : Finset E) :
    (∀ S : Finset E, f SStar ≤ f S) ↔
      IsMinOn (lovaszExtension f) {x : E → ℝ | ∀ e, x e ∈ Set.Icc (0 : ℝ) 1}
        (fun e ↦ if e ∈ SStar then 1 else 0) := by
  refine ⟨fun hmin x hx ↦ ?_, fun hmin S ↦ ?_⟩
  · rw [lovaszExtension_indicator_of_map_empty h0 SStar]
    exact lovaszExtension_ge_min_setFn h0 hx hmin
  · have hmem : (fun e ↦ if e ∈ S then (1 : ℝ) else 0) ∈
        {x : E → ℝ | ∀ e, x e ∈ Set.Icc (0 : ℝ) 1} := fun e ↦ by by_cases he : e ∈ S <;> simp [he]
    have hle : lovaszExtension f (fun e ↦ if e ∈ SStar then 1 else 0) ≤
        lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) := hmin hmem
    rwa [lovaszExtension_indicator_of_map_empty h0 SStar,
      lovaszExtension_indicator_of_map_empty h0 S] at hle

/-- **Counterexample to maximum $\phi$-rounding**: maximizing `f (thresholdSet x* φ)` over
`φ ∈ [0, 1]` fails to produce a minimizer of `f` even at an exact minimizer `x*` of
`lovaszExtension f`. -/
theorem not_max_phi_rounding_eps_opt :
    ∃ (f : Finset (Fin 1) → ℝ) (xStar : Fin 1 → ℝ),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧ (∀ e, xStar e ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Fin 1 → ℝ, (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) →
        lovaszExtension f xStar ≤ lovaszExtension f x) ∧
      ∃ φ₀ ∈ Set.Icc (0 : ℝ) 1,
        (∀ φ ∈ Set.Icc (0 : ℝ) 1, f (thresholdSet xStar φ) ≤ f (thresholdSet xStar φ₀)) ∧
        ¬ (∀ S : Finset (Fin 1), f (thresholdSet xStar φ₀) ≤ f S) := by
  let f : Finset (Fin 1) → ℝ := fun S ↦ if (0 : Fin 1) ∈ S then 1 else 0
  let xStar : Fin 1 → ℝ := fun _ ↦ 0
  have h0 : f ∅ = 0 := by simp [f]
  have hsub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T
    by_cases hS : (0 : Fin 1) ∈ S <;> by_cases hT : (0 : Fin 1) ∈ T <;> simp [f, hS, hT]
  have hminS : ∀ S : Finset (Fin 1), f ∅ ≤ f S := fun S ↦ by
    by_cases hS : (0 : Fin 1) ∈ S <;> simp [f, hS]
  have hminX : ∀ x : Fin 1 → ℝ, (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) →
      lovaszExtension f xStar ≤ lovaszExtension f x := by
    have hind : xStar = fun e ↦ if e ∈ (∅ : Finset (Fin 1)) then (1 : ℝ) else 0 := by
      ext e; simp [xStar]
    exact hind ▸ (isMinOn_lovaszExtension_indicator_of_isMin h0 ∅).mp hminS
  have hset0 : thresholdSet xStar 0 = {0} := by ext e; fin_cases e; simp [xStar]
  refine ⟨f, xStar, h0, hsub, fun _ ↦ ⟨le_rfl, zero_le_one⟩, hminX, 0, ⟨le_rfl, zero_le_one⟩,
    fun φ _ ↦ ?_, fun hopt ↦ ?_⟩
  · rw [hset0]; by_cases hmem : (0 : Fin 1) ∈ thresholdSet xStar φ <;> simp [f, hmem]
  · have hle := hopt ∅; rw [hset0] at hle; norm_num [f] at hle

end ChainConvexCombination

/-! ### Section 5: Local error bounds, polyhedral error bounds, and Lovász epigraphs -/

section LocalAndPolyhedralErrorBound

/-- A real-valued objective `F : H → ℝ` on `Ω ⊆ H` in a normed additive commutative group `H`
admits a **local error bound** with tolerance `ε`, constant `c > 0`, and exponent `φ ∈ (0, 1]` if
every `w ∈ Ω` with `F w - sInf (F '' Ω) ≤ ε` satisfies
`Metric.infDist w {x ∈ Ω | F x = sInf (F '' Ω)} ≤ c * (F w - sInf (F '' Ω)) ^ φ`. -/
def HasLocalErrorBound {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (Ω : Set H) (ε c φ : ℝ) : Prop :=
  0 < c ∧ 0 < φ ∧ φ ≤ 1 ∧
    ∀ w ∈ Ω, F w - sInf (F '' Ω) ≤ ε →
      Metric.infDist w {x ∈ Ω | F x = sInf (F '' Ω)} ≤ c * (F w - sInf (F '' Ω)) ^ φ

/-- Definitional formula for `HasLocalErrorBound`. -/
theorem hasLocalErrorBound_def {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (Ω : Set H) (ε c φ : ℝ) :
    HasLocalErrorBound F Ω ε c φ =
      (0 < c ∧ 0 < φ ∧ φ ≤ 1 ∧
        ∀ w ∈ Ω, F w - sInf (F '' Ω) ≤ ε →
          Metric.infDist w {x ∈ Ω | F x = sInf (F '' Ω)} ≤ c * (F w - sInf (F '' Ω)) ^ φ) := rfl

@[simp, grind =]
theorem hasLocalErrorBound_iff {H : Type*} [NormedAddCommGroup H]
    {F : H → ℝ} {Ω : Set H} {ε c φ : ℝ} :
    HasLocalErrorBound F Ω ε c φ ↔
      0 < c ∧ 0 < φ ∧ φ ≤ 1 ∧
        ∀ w ∈ Ω, F w - sInf (F '' Ω) ≤ ε →
          Metric.infDist w {x ∈ Ω | F x = sInf (F '' Ω)} ≤ c * (F w - sInf (F '' Ω)) ^ φ :=
  Iff.rfl

/-- A local error bound yields the uniform sublevel distance bound `c * ε ^ φ`. -/
theorem HasLocalErrorBound.infDist_le_pow {H : Type*} [NormedAddCommGroup H]
    {F : H → ℝ} {Ω : Set H} {ε c φ : ℝ}
    (h : HasLocalErrorBound F Ω ε c φ) (hbdd : BddBelow (F '' Ω)) {w : H} (hw : w ∈ Ω)
    (hgap : F w - sInf (F '' Ω) ≤ ε) :
    Metric.infDist w {x ∈ Ω | F x = sInf (F '' Ω)} ≤ c * ε ^ φ := by
  have hnonneg : 0 ≤ F w - sInf (F '' Ω) := sub_nonneg.mpr (csInf_le hbdd ⟨w, hw, rfl⟩)
  exact (h.2.2.2 w hw hgap).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hgap h.2.1.le) h.1.le)

/-- **Polyhedral error bound** (via Hoffman's error bound): if the epigraph of `f` over `Ω` in
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` is a `TauCeti.IsConvexPolyhedron` and
`ΩStar = {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y}` is nonempty with minimum value `fStar`, then there exists
`κ > 0` such that `Metric.infDist w ΩStar ≤ (f w - fStar) / κ` for all `w ∈ Ω`. -/
theorem exists_polyhedral_error_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar : ℝ}
    (hepi : TauCeti.IsConvexPolyhedron
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) |
        (WithLp.ofLp z).1 ∈ Ω ∧ f (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2})
    (hne : ({x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y}).Nonempty)
    (hfStar : ∀ x ∈ Ω, (∀ y ∈ Ω, f x ≤ f y) → f x = fStar) :
    ∃ κ > 0, ∀ w ∈ Ω,
      Metric.infDist w {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y} ≤ (f w - fStar) / κ := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let P : Set E := {z : E | (WithLp.ofLp z).1 ∈ Ω ∧ f (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2}
  let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let A : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    eqv.toContinuousLinearMap
  obtain ⟨xStar, hxStarΩ, hxStarMin⟩ := hne
  have hfxStar : f xStar = fStar := hfStar xStar hxStarΩ hxStarMin
  have hSne : ({z ∈ P | A z = fStar}).Nonempty :=
    ⟨WithLp.toLp 2 (xStar, fStar), ⟨hxStarΩ, by simp [hfxStar]⟩, rfl⟩
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hepi A fStar hSne
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun w hwΩ ↦ ?_⟩
  let z : E := WithLp.toLp 2 (w, f w)
  let S : Set E := {z ∈ P | A z = fStar}
  have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hepi A fStar
  let p : E := GameTheory.hilbertProjection S hSne hS_poly.isClosed.isComplete hS_poly.convex z
  have hpS : p ∈ S :=
    GameTheory.hilbertProjection_mem S hSne hS_poly.isClosed.isComplete hS_poly.convex z
  have hp2 : (WithLp.ofLp p).2 = fStar := hpS.2
  have hpOpt : (WithLp.ofLp p).1 ∈ {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y} :=
    ⟨hpS.1.1, fun y hyΩ ↦ (hp2 ▸ hpS.1.2).trans (hfxStar ▸ hxStarMin y hyΩ)⟩
  have hdist_le : Metric.infDist w {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y} ≤ ‖z - p‖ := by
    refine (Metric.infDist_le_dist_of_mem hpOpt).trans ?_
    rw [dist_eq_norm]
    have hsq : ‖w - (WithLp.ofLp p).1‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : WithLp.fst (z - p) = w - (WithLp.ofLp p).1 := rfl
      rw [hfst]; linarith [sq_nonneg ‖WithLp.snd (z - p)‖]
    nlinarith [norm_nonneg (w - (WithLp.ofLp p).1), norm_nonneg (z - p)]
  have hnorm_eq : ‖A z - fStar‖ = f w - fStar := by
    change ‖f w - fStar‖ = f w - fStar
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hfxStar ▸ hxStarMin w hwΩ))]
  calc
    Metric.infDist w {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y} ≤ ‖z - p‖ := hdist_le
    _ ≤ c * ‖A z - fStar‖ := hc z ⟨hwΩ, le_rfl⟩
    _ = (f w - fStar) / c⁻¹ := by rw [hnorm_eq, div_inv_eq_mul, mul_comm]

/-- Any polyhedral epigraph objective with nonempty minimizer set admits a global (`∀ ε`) local
error bound with exponent `φ = 1` and constant `κ⁻¹`. -/
theorem hasLocalErrorBound_of_polyhedral {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hepi : TauCeti.IsConvexPolyhedron
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) |
        (WithLp.ofLp z).1 ∈ Ω ∧ f (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2})
    (hne : ({x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y}).Nonempty) (ε : ℝ) :
    ∃ κ > 0, HasLocalErrorBound f Ω ε κ⁻¹ 1 := by
  obtain ⟨xStar, hxStarΩ, hxStarMin⟩ := hne
  have hinf_eq : sInf (f '' Ω) = f xStar :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨f xStar, xStar, hxStarΩ, rfl⟩
      (fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hxStarMin y hy)
      fun _ hgt ↦ ⟨f xStar, ⟨xStar, hxStarΩ, rfl⟩, hgt⟩
  have hopt_eq : {x ∈ Ω | f x = sInf (f '' Ω)} = {x ∈ Ω | ∀ y ∈ Ω, f x ≤ f y} := by
    ext x; rw [hinf_eq]; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxΩ, hfx⟩ ↦ ⟨hxΩ, fun y hy ↦ hfx.symm ▸ hxStarMin y hy⟩,
      fun ⟨hxΩ, hmin⟩ ↦ ⟨hxΩ, le_antisymm (hmin xStar hxStarΩ) (hxStarMin x hxΩ)⟩⟩
  obtain ⟨κ, hκ_pos, hbound⟩ := exists_polyhedral_error_bound hepi ⟨xStar, hxStarΩ, hxStarMin⟩
    (fStar := sInf (f '' Ω)) fun x hxΩ hmin ↦
      hinf_eq.symm ▸ le_antisymm (hmin xStar hxStarΩ) (hxStarMin x hxΩ)
  refine ⟨κ, hκ_pos, inv_pos.mpr hκ_pos, zero_lt_one, le_rfl, fun w hw _ ↦ ?_⟩
  simpa [hopt_eq, Real.rpow_one, div_eq_inv_mul] using hbound w hw

/-- **$L^2(\pi)$ lift of a uniform pointwise linear error bound**: if `w, wStar : Θ →₂[π] E`
satisfy `‖w θ - wStar θ‖ ≤ (f (w θ) θ - fStar θ) / κ` for `π`-a.e. `θ` (`κ > 0`) and
`θ ↦ (f (w θ) θ - fStar θ) ^ 2` is `π`-integrable, then
`‖w - wStar‖ ≤ (1 / κ) * Real.sqrt (∫ θ, (f (w θ) θ - fStar θ) ^ 2 ∂π)`. -/
theorem l2_error_bound_of_pointwise_polyhedral {Θ E : Type*} [MeasurableSpace Θ]
    {π : MeasureTheory.Measure Θ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → Θ → ℝ) (fStar : Θ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (w wStar : MeasureTheory.Lp E 2 π)
    (hbound : ∀ᵐ θ ∂π, ‖w θ - wStar θ‖ ≤ (f (w θ) θ - fStar θ) / κ)
    (hint : MeasureTheory.Integrable (fun θ ↦ (f (w θ) θ - fStar θ) ^ 2) π) :
    ‖w - wStar‖ ≤ (1 / κ) * Real.sqrt (∫ θ, (f (w θ) θ - fStar θ) ^ 2 ∂π) := by
  have hsq_ae : ∀ᵐ θ ∂π, ‖(w - wStar) θ‖ ^ 2 ≤ (1 / κ ^ 2) * (f (w θ) θ - fStar θ) ^ 2 := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub w wStar, hbound] with θ hsub hb
    exact hsub ▸ (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
  have hnorm_sq : ‖w - wStar‖ ^ 2 = ∫ θ, ‖(w - wStar) θ‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq ((w - wStar) θ))
  have hint_lhs : MeasureTheory.Integrable (fun θ ↦ ‖(w - wStar) θ‖ ^ 2) π :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (w - wStar) (w - wStar)).congr
      (Filter.Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq ((w - wStar) θ))
  have hint_le : ∫ θ, ‖(w - wStar) θ‖ ^ 2 ∂π ≤
      (1 / κ ^ 2) * ∫ θ, (f (w θ) θ - fStar θ) ^ 2 ∂π :=
    (MeasureTheory.integral_mono_ae hint_lhs (hint.const_mul _) hsq_ae).trans_eq
      (MeasureTheory.integral_const_mul _ _)
  have hsq_final : ‖w - wStar‖ ^ 2 ≤
      ((1 / κ) * Real.sqrt (∫ θ, (f (w θ) θ - fStar θ) ^ 2 ∂π)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _), hnorm_sq,
      show (1 / κ) ^ 2 = 1 / κ ^ 2 by ring]
    exact hint_le
  nlinarith [norm_nonneg (w - wStar),
    mul_nonneg (show 0 ≤ 1 / κ by positivity)
      (Real.sqrt_nonneg (∫ θ, (f (w θ) θ - fStar θ) ^ 2 ∂π)),
    hsq_final]

/-- **Maximum-of-linear-functionals representation of `lovaszExtension`**: for normalized
submodular `f : Finset (Fin n) → ℝ`, `lovaszExtension f w` equals the finite maximum of
`∑ e, w e * greedyVec f σ e` over `σ : Fin n ≃ Fin n`. -/
theorem lovaszExtension_eq_sup'_greedyVec {n : ℕ} {f : Finset (Fin n) → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (w : Fin n → ℝ) :
    lovaszExtension f w =
      Finset.univ.sup' ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩
        (fun σ : Fin n ≃ Fin n ↦ ∑ e : Fin n, w e * greedyVec f σ e) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_antitone w
  let τ' : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans τ
  have hτ' : Antitone (w ∘ τ') := fun _ _ hij ↦ hτ (by simpa [τ'] using hij)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ ↦
    sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 w (greedyVec_mem_basePolyhedron h0 hf σ))
  rw [lovaszExtension_eq_sum_greedyVec f hτ']
  exact Finset.le_sup' (fun σ : Fin n ≃ Fin n ↦ ∑ e : Fin n, w e * greedyVec f σ e)
    (Finset.mem_univ τ')

/-- The unit hypercube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional formula for `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1} := rfl

@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The unit hypercube `unitCube n` is a convex polyhedron in `EuclideanSpace ℝ (Fin n)`. -/
theorem isConvexPolyhedron_unitCube (n : ℕ) : TauCeti.IsConvexPolyhedron (unitCube n) :=
  TauCeti.isConvexPolyhedron_box (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- The minimum value of `f : Finset (Fin n) → ℝ` over all subsets of `Fin n`. -/
def lovaszMinVal {n : ℕ} (f : Finset (Fin n) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty f

/-- Definitional formula for `lovaszMinVal`. -/
theorem lovaszMinVal_def {n : ℕ} (f : Finset (Fin n) → ℝ) :
    lovaszMinVal f = Finset.univ.inf' Finset.univ_nonempty f := rfl

/-- The set of minimizers of `lovaszExtension f` over `unitCube n`. -/
def lovaszOptSet {n : ℕ} (f : Finset (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ unitCube n | ∀ y ∈ unitCube n, lovaszExtension f x ≤ lovaszExtension f y}

/-- Definitional formula for `lovaszOptSet`. -/
theorem lovaszOptSet_def {n : ℕ} (f : Finset (Fin n) → ℝ) :
    lovaszOptSet f =
      {x ∈ unitCube n | ∀ y ∈ unitCube n, lovaszExtension f x ≤ lovaszExtension f y} := rfl

@[simp, grind =]
theorem mem_lovaszOptSet_iff {n : ℕ} {f : Finset (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lovaszOptSet f ↔
      x ∈ unitCube n ∧ ∀ y ∈ unitCube n, lovaszExtension f x ≤ lovaszExtension f y := Iff.rfl

/-- Whenever `f ∅ = 0`, `lovaszOptSet f` is nonempty. -/
theorem lovaszOptSet_nonempty {n : ℕ} {f : Finset (Fin n) → ℝ} (h0 : f ∅ = 0) :
    (lovaszOptSet f).Nonempty := by
  obtain ⟨SStar, -, hSStar⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let xStar : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun e ↦ if e ∈ SStar then (1 : ℝ) else 0
  refine ⟨xStar, fun i ↦ by by_cases hi : i ∈ SStar <;> simp [xStar, hi], fun y hy ↦ ?_⟩
  exact ((isMinOn_lovaszExtension_indicator_of_isMin h0 SStar).mp
    fun S ↦ hSStar S (Finset.mem_univ S)) fun e ↦ hy e

/-- Whenever `f ∅ = 0`, every point in `lovaszOptSet f` attains value `lovaszMinVal f`. -/
theorem lovaszExtension_eq_lovaszMinVal_of_mem_optSet {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h0 : f ∅ = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lovaszOptSet f) :
    lovaszExtension f x = lovaszMinVal f := by
  obtain ⟨SStar, -, hSStar⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hmin_eq : lovaszMinVal f = f SStar := le_antisymm
    (Finset.inf'_le f (Finset.mem_univ SStar))
    (Finset.le_inf' Finset.univ_nonempty f fun S _ ↦ hSStar S (Finset.mem_univ S))
  rw [hmin_eq]
  refine le_antisymm ?_
    (lovaszExtension_ge_min_setFn h0 (fun e ↦ hx.1 e) fun S ↦ hSStar S (Finset.mem_univ S))
  let yStar : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun e ↦ if e ∈ SStar then (1 : ℝ) else 0
  have hyStar : yStar ∈ unitCube n := fun i ↦ by by_cases hi : i ∈ SStar <;> simp [yStar, hi]
  exact (hx.2 yStar hyStar).trans_eq (lovaszExtension_indicator_of_map_empty h0 SStar)

/-- **Polyhedrality of the Lovász extension epigraph**: for normalized submodular
`f : Finset (Fin n) → ℝ`, the epigraph of `lovaszExtension f` over `unitCube n` is a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_epigraph_lovaszExtension {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsConvexPolyhedron
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) |
        (WithLp.ofLp z).1 ∈ unitCube n ∧
          lovaszExtension f (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2} := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let fstL : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp eqv.toContinuousLinearMap
  let sndL : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp eqv.toContinuousLinearMap
  let g : (Fin n ≃ Fin n) → (E →ᴬ[ℝ] ℝ) := fun σ ↦
    (∑ e : Fin n, greedyVec f σ e • ((EuclideanSpace.proj e).comp fstL)).toContinuousAffineMap -
      sndL.toContinuousAffineMap
  have hg (σ : Fin n ≃ Fin n) (z : E) :
      g σ z = (∑ e : Fin n, (WithLp.ofLp z).1 e * greedyVec f σ e) - (WithLp.ofLp z).2 := by
    simp only [g, ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fstL, sndL, eqv]
    refine congrArg (· - _) (Finset.sum_congr rfl fun e _ ↦ ?_)
    change greedyVec f σ e * (WithLp.ofLp z).1 e = (WithLp.ofLp z).1 e * greedyVec f σ e; ring
  convert ((isConvexPolyhedron_unitCube n).preimage fstL.toContinuousAffineMap).inter
    (TauCeti.isConvexPolyhedron_setOf_forall g) using 1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hg, sub_nonpos]
  refine and_congr_right fun _ ↦ ?_
  rw [lovaszExtension_eq_sup'_greedyVec h0 hf]
  exact ⟨fun hle σ ↦ (Finset.le_sup' (fun τ : Fin n ≃ Fin n ↦
      ∑ e : Fin n, (WithLp.ofLp z).1 e * greedyVec f τ e) (Finset.mem_univ σ)).trans hle,
    fun hσ ↦ Finset.sup'_le _ _ fun σ _ ↦ hσ σ⟩

/-- **Lovász extension global linear error bound**: for normalized submodular
`f : Finset (Fin n) → ℝ`, there exists `κ > 0` such that every `w ∈ unitCube n` satisfies
`Metric.infDist w (lovaszOptSet f) ≤ (lovaszExtension f w - lovaszMinVal f) / κ`. -/
theorem exists_lovaszExtension_error_bound {n : ℕ} {f : Finset (Fin n) → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    ∃ κ > 0, ∀ w ∈ unitCube n,
      Metric.infDist w (lovaszOptSet f) ≤ (lovaszExtension f w - lovaszMinVal f) / κ :=
  exists_polyhedral_error_bound (isConvexPolyhedron_epigraph_lovaszExtension h0 hf)
    (lovaszOptSet_nonempty h0) fun _ hx hmin ↦
      lovaszExtension_eq_lovaszMinVal_of_mem_optSet h0 ⟨hx, hmin⟩

/-- The finite-level piecewise-constant truncation objective
`∑ j : Fin m, p j * lovaszExtension (f j) (x_j)` on `EuclideanSpace ℝ (Fin (m * n))`. -/
noncomputable def truncatedLovaszObj {m n : ℕ} (p : Fin m → ℝ) (f : Fin m → Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m * n))) : ℝ :=
  ∑ j : Fin m, p j * lovaszExtension (f j) (fun e : Fin n ↦ x (finProdFinEquiv (j, e)))

/-- Definitional formula for `truncatedLovaszObj`. -/
theorem truncatedLovaszObj_def {m n : ℕ} (p : Fin m → ℝ) (f : Fin m → Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m * n))) :
    truncatedLovaszObj p f x =
      ∑ j : Fin m, p j * lovaszExtension (f j) (fun e : Fin n ↦ x (finProdFinEquiv (j, e))) := rfl

/-- **Polyhedrality of the finite-level truncated Lovász epigraph**: for `p j ≥ 0` and normalized
submodular `f j : Finset (Fin n) → ℝ`, the epigraph of `truncatedLovaszObj p f` over
`unitCube (m * n)` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_epigraph_truncated_lovaszExtension {m n : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) {f : Fin m → Finset (Fin n) → ℝ}
    (h0 : ∀ j, f j ∅ = 0) (hf : ∀ j, TauCeti.IsSubmodular (f j)) :
    TauCeti.IsConvexPolyhedron
      {z : WithLp 2 (EuclideanSpace ℝ (Fin (m * n)) × ℝ) |
        (WithLp.ofLp z).1 ∈ unitCube (m * n) ∧
          truncatedLovaszObj p f (WithLp.ofLp z).1 ≤ (WithLp.ofLp z).2} := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin (m * n)) × ℝ)
  let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (m * n))) ℝ
  let fstL : E →L[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m * n))) ℝ).comp eqv.toContinuousLinearMap
  let sndL : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m * n))) ℝ).comp eqv.toContinuousLinearMap
  let g : (Fin m → Fin n ≃ Fin n) → (E →ᴬ[ℝ] ℝ) := fun σ ↦
    (∑ j : Fin m, p j • ∑ e : Fin n,
      greedyVec (f j) (σ j) e •
        ((EuclideanSpace.proj (finProdFinEquiv (j, e))).comp fstL)).toContinuousAffineMap -
      sndL.toContinuousAffineMap
  have hg (σ : Fin m → Fin n ≃ Fin n) (z : E) :
      g σ z = (∑ j : Fin m, p j * ∑ e : Fin n,
        (WithLp.ofLp z).1 (finProdFinEquiv (j, e)) * greedyVec (f j) (σ j) e) -
          (WithLp.ofLp z).2 := by
    simp only [g, ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, fstL, sndL, eqv]
    refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ congrArg (p j * ·)
      (Finset.sum_congr rfl fun e _ ↦ ?_))
    change greedyVec (f j) (σ j) e * (WithLp.ofLp z).1 (finProdFinEquiv (j, e)) =
      (WithLp.ofLp z).1 (finProdFinEquiv (j, e)) * greedyVec (f j) (σ j) e; ring
  convert ((isConvexPolyhedron_unitCube (m * n)).preimage fstL.toContinuousAffineMap).inter
    (TauCeti.isConvexPolyhedron_setOf_forall g) using 1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hg, sub_nonpos]
  refine and_congr_right fun _ ↦ ?_
  rw [truncatedLovaszObj_def]
  constructor
  · intro hle σ
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)).trans hle
    exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron (h0 j)
      (fun e : Fin n ↦ (WithLp.ofLp z).1 (finProdFinEquiv (j, e)))
      (greedyVec_mem_basePolyhedron (h0 j) (hf j) (σ j))
  · intro hall
    have hex (j : Fin m) : ∃ τ : Fin n ≃ Fin n,
        lovaszExtension (f j) (fun e : Fin n ↦ (WithLp.ofLp z).1 (finProdFinEquiv (j, e))) =
          ∑ e : Fin n,
            (WithLp.ofLp z).1 (finProdFinEquiv (j, e)) * greedyVec (f j) τ e := by
      obtain ⟨τ, hτ⟩ :=
        exists_equiv_antitone (fun e : Fin n ↦ (WithLp.ofLp z).1 (finProdFinEquiv (j, e)))
      let τ' : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans τ
      have hτ' : Antitone ((fun e : Fin n ↦ (WithLp.ofLp z).1 (finProdFinEquiv (j, e))) ∘ τ') :=
        fun _ _ hab ↦ hτ (by simpa [τ'] using hab)
      exact ⟨τ', lovaszExtension_eq_sum_greedyVec (f j) hτ'⟩
    choose σ hσ using hex
    have heq : ∑ j : Fin m, p j * lovaszExtension (f j)
        (fun e : Fin n ↦ (WithLp.ofLp z).1 (finProdFinEquiv (j, e))) =
        ∑ j : Fin m, p j * ∑ e : Fin n,
          (WithLp.ofLp z).1 (finProdFinEquiv (j, e)) * greedyVec (f j) (σ j) e :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hσ j]
    exact heq ▸ hall σ

/-- **Finite-level truncated Lovász extension global linear error bound**: for `p j ≥ 0` and
normalized submodular `f j : Finset (Fin n) → ℝ`, `truncatedLovaszObj p f` satisfies a global
linear polyhedral error bound over `unitCube (m * n)`. -/
theorem exists_truncated_lovaszExtension_error_bound {m n : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) {f : Fin m → Finset (Fin n) → ℝ}
    (h0 : ∀ j, f j ∅ = 0) (hf : ∀ j, TauCeti.IsSubmodular (f j)) :
    ∃ κ > 0, ∀ w ∈ unitCube (m * n),
      Metric.infDist w
        {x ∈ unitCube (m * n) |
          ∀ y ∈ unitCube (m * n), truncatedLovaszObj p f x ≤ truncatedLovaszObj p f y} ≤
        (truncatedLovaszObj p f w - ∑ j : Fin m, p j * lovaszMinVal (f j)) / κ := by
  choose xOpt hxOpt using fun j : Fin m ↦ lovaszOptSet_nonempty (h0 j)
  let xStar : EuclideanSpace ℝ (Fin (m * n)) :=
    (WithLp.equiv 2 (Fin (m * n) → ℝ)).symm fun idx ↦
      xOpt (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hxStar_cube : xStar ∈ unitCube (m * n) := fun _ ↦ (hxOpt _).1 _
  have hval_ge : ∀ y ∈ unitCube (m * n),
      ∑ j : Fin m, p j * lovaszMinVal (f j) ≤ truncatedLovaszObj p f y := fun y hy ↦ by
    rw [truncatedLovaszObj_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    let yj : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun e ↦ y (finProdFinEquiv (j, e))
    exact (lovaszExtension_eq_lovaszMinVal_of_mem_optSet (h0 j) (hxOpt j)).symm.trans_le
      ((hxOpt j).2 yj fun e ↦ hy (finProdFinEquiv (j, e)))
  have hxStar_val : truncatedLovaszObj p f xStar = ∑ j : Fin m, p j * lovaszMinVal (f j) := by
    rw [truncatedLovaszObj_def]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (p j * ·) ?_
    have hblk : (fun e : Fin n ↦ xStar (finProdFinEquiv (j, e))) = xOpt j := by
      ext e
      change xOpt (finProdFinEquiv.symm (finProdFinEquiv (j, e))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, e))).2 = xOpt j e
      rw [Equiv.symm_apply_apply]
    rw [hblk, lovaszExtension_eq_lovaszMinVal_of_mem_optSet (h0 j) (hxOpt j)]
  exact exists_polyhedral_error_bound
    (isConvexPolyhedron_epigraph_truncated_lovaszExtension hp h0 hf)
    ⟨xStar, hxStar_cube, fun y hy ↦ hxStar_val ▸ hval_ge y hy⟩
    fun x hx hmin ↦ le_antisymm (hxStar_val ▸ hmin xStar hxStar_cube) (hval_ge x hx)

end LocalAndPolyhedralErrorBound

/-! ### Section 5.1: Threshold rounding at `1 - ε` and sharpness witnesses -/

section ThresholdRounding

/-- **Sharp threshold-rounding inclusion theorem**: for `f ∅ = 0`, if `x* ∈ [0, 1]^E` minimizes
`lovaszExtension f` on `[0, 1]^E`, `ε < 1 / 2`, and `∀ e, |x e - x* e| ≤ ε`, then
`S* = {e' | 0 < x* e'}` minimizes `f` and contains every element `e` with `1 - ε < x e`. -/
theorem mem_minimizer_of_threshold_rounding {E : Type*} [Fintype E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) {xStar x : E → ℝ} (hxStar : ∀ e, xStar e ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (lovaszExtension f) {y : E → ℝ | ∀ e, y e ∈ Set.Icc (0 : ℝ) 1} xStar)
    {ε : ℝ} (hε : ε < 1 / 2) (hclose : ∀ e, |x e - xStar e| ≤ ε) :
    ∃ SStar : Finset E, (∀ S : Finset E, f SStar ≤ f S) ∧
      ∀ e : E, 1 - ε < x e → 0 < xStar e ∧ e ∈ SStar := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone xStar
  let SPos : Finset E := Finset.univ.filter fun e ↦ 0 < xStar e
  have hSPos_min : ∀ S : Finset E, f SPos ≤ f S := by
    by_cases hEmpty : SPos = ∅
    · have hx0 : xStar = fun e ↦ if e ∈ (∅ : Finset E) then (1 : ℝ) else 0 := by
        ext e; simp only [Finset.notMem_empty, ↓reduceIte]
        have hnot : e ∉ SPos := by simp [hEmpty]
        exact le_antisymm (not_lt.mp fun hpos ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)) (hxStar e).1
      exact hEmpty ▸ (isMinOn_lovaszExtension_indicator_of_isMin h0 ∅).mpr (hx0 ▸ hmin)
    · have hcard_pos : 0 < SPos.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      have hpos_weight_aux (n : ℕ) (ρ : Fin n ≃ E) (hρ : Antitone (xStar ∘ ρ))
          (hle_n : SPos.card ≤ n) :
          ∃ k₀ : Fin (n + 1), chainPrefix ρ k₀ = SPos ∧ 0 < chainWeight ρ xStar k₀ := by
        cases n with
        | zero => omega
        | succ m =>
          let k₀ : Fin (m + 2) := ⟨SPos.card, Nat.lt_succ_of_le hle_n⟩
          have hpref : chainPrefix ρ k₀ = SPos := by
            refine (chainPrefix_eq_of_gt ρ xStar hρ SPos fun a ha b hb ↦ ?_).2
            have hb_le : xStar b ≤ 0 := not_lt.mp fun hpos ↦
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpos⟩)
            linarith [(Finset.mem_filter.mp ha).2]
          refine ⟨k₀, hpref, ?_⟩
          by_cases hfull : SPos.card = m + 1
          · have hk_last : k₀ = Fin.last (m + 1) := Fin.ext hfull
            rw [hk_last, chainWeight_last]
            have hmem : ρ (Fin.last m) ∈ SPos := by
              rw [← hpref, hk_last, chainPrefix_last]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp hmem).2
          · let j : Fin m := ⟨SPos.card - 1, by omega⟩
            have hk_eq : k₀ = j.castSucc.succ := Fin.ext (by simp [k₀, j]; omega)
            rw [hk_eq, chainWeight_castSucc_succ]
            have hmem1 : ρ j.castSucc ∈ SPos := by
              rw [← hpref, mem_chainPrefix_iff]
              simp only [k₀, j, Fin.val_castSucc, Equiv.symm_apply_apply]; omega
            have hnot2 : ρ j.succ ∉ SPos := by
              rw [← hpref, mem_chainPrefix_iff]
              simp only [k₀, j, Fin.val_succ, Equiv.symm_apply_apply]; omega
            have h2 : xStar (ρ j.succ) ≤ 0 := not_lt.mp fun hpos ↦
              hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
            linarith [(Finset.mem_filter.mp hmem1).2]
      obtain ⟨k₀, hpref, hweight_pos⟩ :=
        hpos_weight_aux (Fintype.card E) σ hσ (Finset.card_le_univ SPos)
      obtain ⟨SMin, -, hSMin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      have hf_eq : lovaszExtension f xStar = f SMin := le_antisymm
        ((hmin fun e ↦ by by_cases he : e ∈ SMin <;> simp [he]).trans_eq
          (lovaszExtension_indicator_of_map_empty h0 SMin))
        (lovaszExtension_ge_min_setFn h0 hxStar fun S ↦ hSMin S (Finset.mem_univ S))
      have hterm_ge (k : Fin (Fintype.card E + 1)) :
          chainWeight σ xStar k * f SMin ≤ chainWeight σ xStar k * f (chainPrefix σ k) :=
        mul_le_mul_of_nonneg_left (hSMin _ (Finset.mem_univ _)) (chainWeight_nonneg hxStar hσ k)
      have hsum_eq : ∑ k, chainWeight σ xStar k * f (chainPrefix σ k) =
          ∑ k, chainWeight σ xStar k * f SMin := by
        rw [← lovaszExtension_eq_sum_chainWeight h0 hσ, hf_eq, ← Finset.sum_mul,
          sum_chainWeight σ xStar, one_mul]
      have hk₀_eq : chainWeight σ xStar k₀ * f (chainPrefix σ k₀) =
          chainWeight σ xStar k₀ * f SMin := by
        by_contra hne
        have hlt := lt_of_le_of_ne (hterm_ge k₀) (Ne.symm hne)
        linarith [Finset.sum_lt_sum (fun k _ ↦ hterm_ge k) ⟨k₀, Finset.mem_univ k₀, hlt⟩]
      intro S; rw [← hpref, mul_left_cancel₀ hweight_pos.ne' hk₀_eq]
      exact hSMin S (Finset.mem_univ S)
  refine ⟨SPos, hSPos_min, fun e he ↦ ?_⟩
  have hpos : 0 < xStar e := by linarith [(abs_sub_le_iff.mp (hclose e)).1]
  exact ⟨hpos, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩⟩

/-- **Sharpness counterexample (function-value error vs iterate closeness, and `ε > 1 / 2`)**:
for a normalized submodular function on `Fin 1` whose unique minimizer is `∅`, thresholding at
`1 - ε` can include an element outside every minimizer when either (1) only function-value
closeness holds (`ε = 1 / 4 < 1 / 2`) or (2) `ε > 1 / 2` under iterate closeness. -/
theorem not_mem_minimizer_of_funcVal_eps_threshold_rounding :
    ∃ f : Finset (Fin 1) → ℝ, f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      (∀ S : Finset (Fin 1), (∀ T, f S ≤ f T) → (0 : Fin 1) ∉ S) ∧
      (∃ (x : Fin 1 → ℝ) (ε : ℝ), 0 < ε ∧ ε < 1 / 2 ∧
        (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ S, lovaszExtension f x ≤ f S + ε) ∧ 1 - ε < x 0) ∧
      (∃ (xStar x : Fin 1 → ℝ) (ε : ℝ), 1 / 2 < ε ∧
        (∀ e, xStar e ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMinOn (lovaszExtension f) {y : Fin 1 → ℝ | ∀ e, y e ∈ Set.Icc (0 : ℝ) 1} xStar ∧
        (∀ e, |x e - xStar e| ≤ ε) ∧ 1 - ε < x 0) := by
  let f : Finset (Fin 1) → ℝ := fun S ↦ if (0 : Fin 1) ∈ S then (1 / 4 : ℝ) else 0
  have h0 : f ∅ = 0 := by simp [f]
  have hsub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T
    by_cases hS : (0 : Fin 1) ∈ S <;> by_cases hT : (0 : Fin 1) ∈ T <;> simp [f, hS, hT]
  have hno0 : ∀ S : Finset (Fin 1), (∀ T, f S ≤ f T) → (0 : Fin 1) ∉ S := fun S hmin h0S ↦ by
    have hle := hmin ∅; simp [f, h0S] at hle; norm_num at hle
  refine ⟨f, h0, hsub, hno0, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, 1 / 4, by norm_num, by norm_num, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_,
      by norm_num⟩
    intro S
    have hind : (fun _ : Fin 1 ↦ (1 : ℝ)) =
        fun e ↦ if e ∈ ({0} : Finset (Fin 1)) then 1 else 0 := by ext e; fin_cases e; simp
    rw [hind, lovaszExtension_indicator_of_map_empty h0 {0}]
    by_cases hS : (0 : Fin 1) ∈ S <;> simp [f, hS]
  · let xStar : Fin 1 → ℝ := fun _ ↦ 0
    have hind0 : xStar = fun e ↦ if e ∈ (∅ : Finset (Fin 1)) then (1 : ℝ) else 0 := by
      ext e; simp [xStar]
    have hmin0 : IsMinOn (lovaszExtension f)
        {y : Fin 1 → ℝ | ∀ e, y e ∈ Set.Icc (0 : ℝ) 1} xStar := by
      rw [hind0]
      refine (isMinOn_lovaszExtension_indicator_of_isMin h0 ∅).mp fun S ↦ ?_
      by_cases hS : (0 : Fin 1) ∈ S <;> simp [f, hS]
    exact ⟨xStar, fun _ ↦ 1 / 2, 2 / 3, by norm_num, fun _ ↦ ⟨le_rfl, zero_le_one⟩, hmin0,
      fun _ ↦ by norm_num [xStar], by norm_num⟩

/-- **Threshold set itself need not be a minimizer**: for every `ε ∈ (0, 1 / 2)`, there exist a
normalized submodular cut function `f : Finset (Fin 2) → ℝ`, an exact minimizer `x* = (1, 1)`,
and `x ∈ [0, 1]^2` with `∀ e, |x e - x* e| ≤ ε` whose threshold set `{e | 1 - ε < x e} = {0}` is
not a minimizer of `f`. -/
theorem exists_threshold_set_not_minimizer {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ (f : Finset (Fin 2) → ℝ) (xStar x : Fin 2 → ℝ),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      (∀ e, xStar e ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMinOn (lovaszExtension f) {y : Fin 2 → ℝ | ∀ e, y e ∈ Set.Icc (0 : ℝ) 1} xStar ∧
      (∀ e, |x e - xStar e| ≤ ε) ∧
      ¬ (∀ S : Finset (Fin 2), f (Finset.univ.filter fun e ↦ 1 - ε < x e) ≤ f S) := by
  classical
  let f : Finset (Fin 2) → ℝ := fun S ↦ if ((0 : Fin 2) ∈ S) ≠ ((1 : Fin 2) ∈ S) then 1 else 0
  have h0 : f ∅ = 0 := by simp [f]
  have hsub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T
    by_cases hS0 : (0 : Fin 2) ∈ S <;> by_cases hS1 : (1 : Fin 2) ∈ S <;>
      by_cases hT0 : (0 : Fin 2) ∈ T <;> by_cases hT1 : (1 : Fin 2) ∈ T <;>
      simp [f, hS0, hS1, hT0, hT1]
  let xStar : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun e ↦ if e = 0 then 1 - ε / 2 else 1 - ε
  have hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ by
    fin_cases e <;> constructor <;> simp [x] <;> linarith
  have hminX :
      IsMinOn (lovaszExtension f) {y : Fin 2 → ℝ | ∀ e, y e ∈ Set.Icc (0 : ℝ) 1} xStar := by
    have hind : xStar = fun e ↦ if e ∈ ({0, 1} : Finset (Fin 2)) then (1 : ℝ) else 0 := by
      ext e; fin_cases e <;> simp [xStar]
    rw [hind]
    refine (isMinOn_lovaszExtension_indicator_of_isMin h0 {0, 1}).mp fun S ↦ ?_
    have hf01 : f {0, 1} = 0 := by simp [f]
    rw [hf01]; dsimp only [f]; split_ifs <;> norm_num
  have hclose : ∀ e, |x e - xStar e| ≤ ε := fun e ↦ by
    fin_cases e
    · change |(1 - ε / 2) - 1| ≤ ε
      rw [show (1 - ε / 2) - 1 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    · change |(1 - ε) - 1| ≤ ε
      rw [show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
  refine ⟨f, xStar, x, h0, hsub, fun _ ↦ ⟨zero_le_one, le_rfl⟩, hx, hminX, hclose, fun hopt ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun e : Fin 2 ↦ 1 - ε < x e) = {0} := by
    ext e; fin_cases e
    · simp [x]; linarith
    · simp [x]
  have hle := hopt ∅; rw [hfilt] at hle
  have h01 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp [f, h01] at hle; linarith

end ThresholdRounding

/-! ### Section 6.1: Piecewise quadratic benchmark and sharp `φ = 1 / 2` error bound -/

section PiecewiseQuadratic

/-- Two-variable asymmetric piecewise quadratic objective:
`(μ / 4 or μ / 2) * (x - x*)^2 + (L / 2 or L / 4) * (y - y*)^2`. -/
noncomputable def quadRSGObj (μ L xStar yStar x y : ℝ) : ℝ :=
  (if xStar < x then μ / 4 else μ / 2) * (x - xStar) ^ 2 +
    (if yStar < y then L / 2 else L / 4) * (y - yStar) ^ 2

/-- Definitional formula for `quadRSGObj`. -/
theorem quadRSGObj_def (μ L xStar yStar x y : ℝ) :
    quadRSGObj μ L xStar yStar x y =
      (if xStar < x then μ / 4 else μ / 2) * (x - xStar) ^ 2 +
        (if yStar < y then L / 2 else L / 4) * (y - yStar) ^ 2 := rfl

@[simp, grind =] theorem quadRSGObj_self (μ L xStar yStar : ℝ) :
    quadRSGObj μ L xStar yStar xStar yStar = 0 := by simp [quadRSGObj_def]

/-- For `0 ≤ μ` and `0 ≤ L`, `quadRSGObj` is nonnegative everywhere. -/
theorem quadRSGObj_nonneg {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (xStar yStar x y : ℝ) :
    0 ≤ quadRSGObj μ L xStar yStar x y := by
  rw [quadRSGObj_def]
  exact add_nonneg (mul_nonneg (by split_ifs <;> linarith) (sq_nonneg _))
    (mul_nonneg (by split_ifs <;> linarith) (sq_nonneg _))

/-- For `0 < μ` and `0 < L`, `quadRSGObj` vanishes iff `x = xStar` and `y = yStar`. -/
theorem quadRSGObj_eq_zero_iff {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (xStar yStar x y : ℝ) :
    quadRSGObj μ L xStar yStar x y = 0 ↔ x = xStar ∧ y = yStar := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; exact quadRSGObj_self μ L x y⟩
  rw [quadRSGObj_def] at h0
  have hcx : 0 < (if xStar < x then μ / 4 else μ / 2) := by split_ifs <;> linarith
  have hcy : 0 < (if yStar < y then L / 2 else L / 4) := by split_ifs <;> linarith
  have h1 : (if xStar < x then μ / 4 else μ / 2) * (x - xStar) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x - xStar), sq_nonneg (y - yStar)]
  have h2 : (if yStar < y then L / 2 else L / 4) * (y - yStar) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x - xStar), sq_nonneg (y - yStar)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hcx.ne')),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hcy.ne'))⟩

/-- **Sharp quadratic growth bound for `quadRSGObj`**: for `0 < μ` and `0 < L`,
`(x - x*) ^ 2 + (y - y*) ^ 2 ≤ (4 / min μ L) * quadRSGObj μ L x* y* x y`. -/
theorem quadRSGObj_error_bound {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (xStar yStar x y : ℝ) :
    (x - xStar) ^ 2 + (y - yStar) ^ 2 ≤ (4 / min μ L) * quadRSGObj μ L xStar yStar x y := by
  have hm : 0 < min μ L := lt_min hμ hL
  have hcx : min μ L / 4 ≤ if xStar < x then μ / 4 else μ / 2 := by
    have := min_le_left μ L; split_ifs <;> linarith
  have hcy : min μ L / 4 ≤ if yStar < y then L / 2 else L / 4 := by
    have := min_le_right μ L; split_ifs <;> linarith
  have hq : (min μ L / 4) * ((x - xStar) ^ 2 + (y - yStar) ^ 2) ≤
      quadRSGObj μ L xStar yStar x y := by
    rw [quadRSGObj_def]; nlinarith [sq_nonneg (x - xStar), sq_nonneg (y - yStar)]
  have hcancel : (4 / min μ L) * (min μ L / 4) = 1 := by field_simp [hm.ne']
  calc
    (x - xStar) ^ 2 + (y - yStar) ^ 2 =
        (4 / min μ L) * ((min μ L / 4) * ((x - xStar) ^ 2 + (y - yStar) ^ 2)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (4 / min μ L) * quadRSGObj μ L xStar yStar x y :=
      mul_le_mul_of_nonneg_left hq (by positivity)

/-- **Sharp Hölder (`φ = 1 / 2`) error bound for `quadRSGObj`**: for `0 < μ` and `0 < L`,
`Real.sqrt ((x - x*) ^ 2 + (y - y*) ^ 2) ≤ Real.sqrt (4 / min μ L) * Real.sqrt (quadRSGObj ...)`. -/
theorem quadRSGObj_sqrt_error_bound {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (xStar yStar x y : ℝ) :
    Real.sqrt ((x - xStar) ^ 2 + (y - yStar) ^ 2) ≤
      Real.sqrt (4 / min μ L) * Real.sqrt (quadRSGObj μ L xStar yStar x y) := by
  rw [← Real.sqrt_mul (by positivity [lt_min hμ hL])]
  exact Real.sqrt_le_sqrt (quadRSGObj_error_bound hμ hL xStar yStar x y)

/-- **Counterexample to the linear `√(4 / L)` bound**: at `μ = 1, L = 50`, the linear inequality
`Real.sqrt ((x - x*) ^ 2 + (y - y*) ^ 2) ≤ Real.sqrt (4 / L) * quadRSGObj μ L x* y* x y` fails. -/
theorem not_quadRSGObj_linear_bound (xStar yStar : ℝ) :
    ¬ (∀ x y : ℝ,
      Real.sqrt ((x - xStar) ^ 2 + (y - yStar) ^ 2) ≤
        Real.sqrt (4 / 50) * quadRSGObj 1 50 xStar yStar x y) := by
  intro h
  have hbad := h (xStar + 1) yStar
  have hlhs : Real.sqrt (((xStar + 1) - xStar) ^ 2 + (yStar - yStar) ^ 2) = 1 := by norm_num
  have hval : quadRSGObj 1 50 xStar yStar (xStar + 1) yStar = 1 / 4 := by
    rw [quadRSGObj_def]; simp [show xStar < xStar + 1 by linarith]
  rw [hlhs, hval] at hbad
  linarith [(Real.sqrt_lt' zero_lt_one).mpr (by norm_num : (4 / 50 : ℝ) < 1 ^ 2)]

end PiecewiseQuadratic

/-! ### Section 6.2: Four-vertex minimum `s,t`-cut path example -/

section PathMinCut

/-- Cut capacity `C(S)` of the 4-vertex path graph `s --(θ)-- 0 --(2)-- 1 --(3)-- t`, where
`S ⊆ {0, 1}` is the `t`-side of the cut (`s ∉ S`, `t ∈ S`):
`∅ ↦ 3`, `{1} ↦ 2`, `{0} ↦ θ + 5`, `{0, 1} ↦ θ`. -/
def pathCutFn (θ : ℝ) (S : Finset (Fin 2)) : ℝ :=
  (if (0 : Fin 2) ∈ S then θ else 0) +
    (if ((0 : Fin 2) ∈ S) ≠ ((1 : Fin 2) ∈ S) then 2 else 0) +
    (if (1 : Fin 2) ∈ S then 0 else 3)

/-- Definitional formula for `pathCutFn`. -/
theorem pathCutFn_def (θ : ℝ) (S : Finset (Fin 2)) :
    pathCutFn θ S =
      (if (0 : Fin 2) ∈ S then θ else 0) +
        (if ((0 : Fin 2) ∈ S) ≠ ((1 : Fin 2) ∈ S) then 2 else 0) +
        (if (1 : Fin 2) ∈ S then 0 else 3) := rfl

@[simp, grind =] theorem pathCutFn_empty (θ : ℝ) : pathCutFn θ ∅ = 3 := by simp [pathCutFn_def]

@[simp, grind =] theorem pathCutFn_singleton_zero (θ : ℝ) : pathCutFn θ {0} = θ + 5 := by
  have h01 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp [pathCutFn_def, h01]; ring

@[simp, grind =] theorem pathCutFn_singleton_one (θ : ℝ) : pathCutFn θ {1} = 2 := by
  have h10 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  simp [pathCutFn_def, h10]

@[simp, grind =] theorem pathCutFn_univ (θ : ℝ) : pathCutFn θ {0, 1} = θ := by simp [pathCutFn_def]

/-- For every `θ : ℝ` (in particular `0 ≤ θ`), `pathCutFn θ` is submodular. -/
theorem isSubmodular_pathCutFn (θ : ℝ) : TauCeti.IsSubmodular (pathCutFn θ) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  by_cases hS0 : (0 : Fin 2) ∈ S <;> by_cases hS1 : (1 : Fin 2) ∈ S <;>
    by_cases hT0 : (0 : Fin 2) ∈ T <;> by_cases hT1 : (1 : Fin 2) ∈ T <;>
    simp [pathCutFn_def, hS0, hS1, hT0, hT1] <;> linarith

/-- **Exact Lovász extension of the 4-vertex path min-cut**: whenever `x 1 ≤ 1` (and in particular
for `x ∈ [0, 1]^2`), `lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) x + pathCutFn θ ∅ =
  2 * |x 0 - x 1| + θ * x 0 + 3 * |1 - x 1|`. -/
theorem lovaszExtension_pathCutFn_eq (θ : ℝ) {x : Fin 2 → ℝ} (hx1 : x 1 ≤ 1) :
    lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) x + pathCutFn θ ∅ =
      2 * |x 0 - x 1| + θ * x 0 + 3 * |1 - x 1| := by
  let f₀ : Finset (Fin 2) → ℝ := fun S ↦ pathCutFn θ S - pathCutFn θ ∅
  have hf₀ : f₀ ∅ = 0 := sub_self _
  rw [abs_of_nonneg (show 0 ≤ 1 - x 1 by linarith)]
  rcases le_total (x 1) (x 0) with hle | hle
  · let σ : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
    have hanti : Antitone (x ∘ σ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢; linarith
    rw [lovaszExtension_eq_sum_chainWeight hf₀ hanti, Fin.sum_univ_three]
    have h1' : chainPrefix σ 1 = {0} := by decide
    have h2' : chainPrefix σ 2 = {0, 1} := by decide
    have hw1 : chainWeight σ x 1 = x 0 - x 1 := by simpa [σ] using chainWeight_castSucc_succ σ x 0
    have hw2 : chainWeight σ x 2 = x 1 := by simpa [σ] using chainWeight_last σ x
    rw [chainPrefix_zero σ, h1', h2', show chainWeight σ x 0 = 1 - x 0 by simp [σ], hw1, hw2,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    simp only [f₀, pathCutFn_empty, pathCutFn_singleton_zero, pathCutFn_univ]; ring
  · let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hanti : Antitone (x ∘ σ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢; linarith
    rw [lovaszExtension_eq_sum_chainWeight hf₀ hanti, Fin.sum_univ_three]
    have h1' : chainPrefix σ 1 = {1} := by decide
    have h2' : chainPrefix σ 2 = {0, 1} := by decide
    have hw1 : chainWeight σ x 1 = x 1 - x 0 := by simpa [σ] using chainWeight_castSucc_succ σ x 0
    have hw2 : chainWeight σ x 2 = x 0 := by simpa [σ] using chainWeight_last σ x
    rw [chainPrefix_zero σ, h1', h2', show chainWeight σ x 0 = 1 - x 1 by simp [σ], hw1, hw2,
      abs_of_nonpos (sub_nonpos.mpr hle)]
    simp only [f₀, pathCutFn_empty, pathCutFn_singleton_one, pathCutFn_univ]; ring

/-- **Complete minimizer characterization for the path min-cut Lovász extension**: on `[0, 1]^2`
for any `θ : ℝ` (and in particular for `0 ≤ θ`), `x ∈ [0, 1]^2` minimizes
`y ↦ 2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1|` iff
`(θ < 2 ∧ x = (1, 1)) ∨ (2 < θ ∧ x = (0, 1)) ∨ (θ = 2 ∧ x 1 = 1)`. -/
theorem isMinOn_pathLovasz_iff {θ : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) :
    IsMinOn (fun y : Fin 2 → ℝ ↦ 2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1|)
        {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x ↔
      (θ < 2 ∧ x 0 = 1 ∧ x 1 = 1) ∨
      (2 < θ ∧ x 0 = 0 ∧ x 1 = 1) ∨
      (θ = 2 ∧ x 1 = 1) := by
  let F : (Fin 2 → ℝ) → ℝ := fun y ↦ 2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1|
  let dom : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}
  have hge_min : ∀ y ∈ dom, min θ 2 ≤ F y := fun y hy ↦ by
    have hy0 := hy 0; have hy1 := hy 1
    have habs_ge1 : y 1 - y 0 ≤ |y 0 - y 1| := by simpa [neg_sub] using neg_le_abs (y 0 - y 1)
    dsimp only [F]; rw [abs_of_nonneg (show 0 ≤ 1 - y 1 by linarith [hy1.2])]
    rcases le_total θ 2 with hle | hle
    · rw [min_eq_left hle]; nlinarith [hy0.1, hy0.2, hy1.1, hy1.2, habs_ge1, abs_nonneg (y 0 - y 1)]
    · rw [min_eq_right hle]
      nlinarith [hy0.1, hy0.2, hy1.1, hy1.2, habs_ge1, abs_nonneg (y 0 - y 1)]
  have hx0 := hx 0; have hx1 := hx 1
  have habs_x01 : x 1 - x 0 ≤ |x 0 - x 1| := by simpa [neg_sub] using neg_le_abs (x 0 - x 1)
  constructor
  · intro hmin
    have hle11 : F x ≤ θ := by
      simpa [F] using hmin (show (![1, 1] : Fin 2 → ℝ) ∈ dom from fun i ↦ by fin_cases i <;> simp)
    have hle01 : F x ≤ 2 := by
      simpa [F] using hmin (show (![0, 1] : Fin 2 → ℝ) ∈ dom from fun i ↦ by fin_cases i <;> simp)
    dsimp only [F] at hle11 hle01
    rw [abs_of_nonneg (show 0 ≤ 1 - x 1 by linarith [hx1.2])] at hle11 hle01
    rcases lt_trichotomy θ 2 with hlt | heq | hgt
    · exact Or.inl ⟨hlt, by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, habs_x01],
        by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, habs_x01]⟩
    · exact Or.inr (Or.inr ⟨heq, by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, habs_x01]⟩)
    · exact Or.inr (Or.inl ⟨hgt, by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, habs_x01],
        by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, habs_x01]⟩)
  · rintro (⟨hlt, hx0_eq, hx1_eq⟩ | ⟨hgt, hx0_eq, hx1_eq⟩ | ⟨heq, hx1_eq⟩) y hy
    · change F x ≤ F y
      exact (show F x = min θ 2 by simp [F, hx0_eq, hx1_eq, min_eq_left hlt.le]).trans_le
        (hge_min y hy)
    · change F x ≤ F y
      exact (show F x = min θ 2 by simp [F, hx0_eq, hx1_eq, min_eq_right hgt.le]).trans_le
        (hge_min y hy)
    · change F x ≤ F y
      have hFx : F x = min θ 2 := by
        have habs_eq : |x 0 - 1| = 1 - x 0 := by rw [abs_of_nonpos (by linarith [hx0.2])]; ring
        simp only [F, heq, hx1_eq, sub_self, abs_zero, mul_zero, add_zero, habs_eq, min_self]; ring
      exact hFx.trans_le (hge_min y hy)

/-- Minimizer characterization directly in terms of
`lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅)` on `[0, 1]^2`. -/
theorem isMinOn_lovaszExtension_pathCutFn_iff {θ : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}) :
    IsMinOn (lovaszExtension fun S ↦ pathCutFn θ S - pathCutFn θ ∅)
        {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x ↔
      (θ < 2 ∧ x 0 = 1 ∧ x 1 = 1) ∨
      (2 < θ ∧ x 0 = 0 ∧ x 1 = 1) ∨
      (θ = 2 ∧ x 1 = 1) := by
  rw [← isMinOn_pathLovasz_iff hx]
  refine ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hle : lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) x ≤
        lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) y := hmin hy
    change 2 * |x 0 - x 1| + θ * x 0 + 3 * |1 - x 1| ≤
      2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1|
    rw [← lovaszExtension_pathCutFn_eq θ (hx 1).2, ← lovaszExtension_pathCutFn_eq θ (hy 1).2]
    linarith
  · have hle : 2 * |x 0 - x 1| + θ * x 0 + 3 * |1 - x 1| ≤
        2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1| := hmin hy
    change lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) x ≤
      lovaszExtension (fun S ↦ pathCutFn θ S - pathCutFn θ ∅) y
    rw [← lovaszExtension_pathCutFn_eq θ (hx 1).2,
      ← lovaszExtension_pathCutFn_eq θ (hy 1).2] at hle
    linarith

/-- **$L^2(\pi)$ Hölder (`φ = 1 / 2`) error bound for `quadRSGObj`** (`Section 6.1`): for `0 < μ`,
`0 < L`, and `w, wStar : Θ →₂[π] EuclideanSpace ℝ (Fin 2)` with `π`-integrable pointwise objective
`quadRSGObj`, `‖w - wStar‖ ^ 2 ≤ (4 / min μ L) * ∫ θ, quadRSGObj ... ∂π` and
`‖w - wStar‖ ≤ √(4 / min μ L) * √(∫ θ, quadRSGObj ... ∂π)`. -/
theorem l2_quadRSGObj_error_bound {Θ : Type*} [MeasurableSpace Θ] {π : MeasureTheory.Measure Θ}
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (w wStar : MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π)
    (hint : MeasureTheory.Integrable
      (fun θ ↦ quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)) π) :
    ‖w - wStar‖ ^ 2 ≤
      (4 / min μ L) * ∫ θ, quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π ∧
    ‖w - wStar‖ ≤ Real.sqrt (4 / min μ L) *
      Real.sqrt (∫ θ, quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π) := by
  have hm : 0 < min μ L := lt_min hμ hL
  have hnorm_sq : ‖w - wStar‖ ^ 2 = ∫ θ, ‖(w - wStar) θ‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq ((w - wStar) θ))
  have hint_lhs : MeasureTheory.Integrable (fun θ ↦ ‖(w - wStar) θ‖ ^ 2) π :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (w - wStar) (w - wStar)).congr
      (Filter.Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq ((w - wStar) θ))
  have hae : ∀ᵐ θ ∂π, ‖(w - wStar) θ‖ ^ 2 ≤
      (4 / min μ L) * quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub w wStar] with θ hsub
    have hpt : ‖(w - wStar) θ‖ ^ 2 = (w θ 0 - wStar θ 0) ^ 2 + (w θ 1 - wStar θ 1) ^ 2 := by
      rw [hsub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hpt]
    exact quadRSGObj_error_bound hμ hL (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)
  have hsq : ‖w - wStar‖ ^ 2 ≤
      (4 / min μ L) * ∫ θ, quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π := by
    rw [hnorm_sq, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_ae hint_lhs (hint.const_mul _) hae
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  have hsqrt : ‖w - wStar‖ ≤ Real.sqrt ((4 / min μ L) *
      ∫ θ, quadRSGObj μ L (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π) :=
    (Real.sqrt_sq (norm_nonneg (w - wStar))).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact hsqrt

/-- **$L^2(\pi)$ counterexample to the linear `√(4 / L)` bound** (`Section 6.1`, line 596): on
`(Unit, Measure.dirac ())` at `μ = 1, L = 50`, `‖w - w*‖` exceeds both `√(4 / 50) * ∫ f ∂π`
and `√(4 / 50) * √(∫ f ^ 2 ∂π)`. -/
theorem not_l2_quadRSGObj_linear_bound :
    ∃ (π : MeasureTheory.Measure Unit) (_ : MeasureTheory.IsProbabilityMeasure π)
      (w wStar : MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π),
      Real.sqrt (4 / 50) * ∫ θ, quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π <
        ‖w - wStar‖ ∧
      Real.sqrt (4 / 50) *
        Real.sqrt (∫ θ, (quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)) ^ 2 ∂π) <
        ‖w - wStar‖ := by
  let π : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
  let vStar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let wStar : MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π := MeasureTheory.Lp.const 2 π vStar
  let w : MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π := MeasureTheory.Lp.const 2 π v
  have hsub_pt : ∀ᵐ θ ∂π, (w - wStar) θ = v - vStar := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub w wStar, MeasureTheory.Lp.coeFn_const 2 π v,
      MeasureTheory.Lp.coeFn_const 2 π vStar] with θ hs hv hvStar
    rw [hs, Pi.sub_apply]
    dsimp only [w, wStar]
    rw [hv, hvStar]
    rfl
  have hw_pt : ∀ᵐ θ ∂π, w θ = v := MeasureTheory.Lp.coeFn_const 2 π v
  have hwStar_pt : ∀ᵐ θ ∂π, wStar θ = vStar := MeasureTheory.Lp.coeFn_const 2 π vStar
  have hnorm : ‖w - wStar‖ = 1 := by
    have hnorm_sq : ‖w - wStar‖ ^ 2 = ∫ θ, ‖(w - wStar) θ‖ ^ 2 ∂π := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq ((w - wStar) θ))
    have hv_norm : ‖v - vStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, vStar]
    have hsq1 : ‖w - wStar‖ ^ 2 = 1 := by
      rw [hnorm_sq, MeasureTheory.integral_congr_ae (hsub_pt.mono fun θ h ↦ by rw [h, hv_norm]),
        MeasureTheory.integral_const]
      simp [π]
    exact (sq_eq_one_iff.mp hsq1).resolve_right fun hneg ↦ by linarith [norm_nonneg (w - wStar)]
  have hq_val : quadRSGObj 1 50 (vStar 0) (vStar 1) (v 0) (v 1) = 1 / 4 := by
    rw [quadRSGObj_def]; simp [v, vStar]
  have hint1 : ∫ θ, quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1) ∂π = 1 / 4 := by
    have hae : (fun θ ↦ quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)) =ᵐ[π]
        fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [hw_pt, hwStar_pt] with θ h1 h2; rw [h1, h2, hq_val]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const]
    simp [π]
  have hint2 : ∫ θ, (quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)) ^ 2 ∂π =
      (1 / 4 : ℝ) ^ 2 := by
    have hae : (fun θ ↦ (quadRSGObj 1 50 (wStar θ 0) (wStar θ 1) (w θ 0) (w θ 1)) ^ 2) =ᵐ[π]
        fun _ ↦ (1 / 4 : ℝ) ^ 2 := by
      filter_upwards [hw_pt, hwStar_pt] with θ h1 h2; rw [h1, h2, hq_val]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const]
    simp [π]
  have hsqrt_lt : Real.sqrt (4 / 50) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  refine ⟨π, MeasureTheory.Measure.dirac.isProbabilityMeasure, w, wStar, ?_, ?_⟩
  · rw [hnorm, hint1]; linarith
  · rw [hnorm, hint2, Real.sqrt_sq (by norm_num)]; linarith

/-- Explicit piecewise-constant measurable minimizer curve `θ ↦ (if θ < 2 then (1, 1) else (0, 1))`
for the Section 6.2 path min-cut Lovász extension (`exmp::Intro`, `exmp::IntroConvex`). -/
noncomputable def pathOptCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if θ < 2 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

@[simp] theorem pathOptCurve_apply_zero (θ : ℝ) :
    pathOptCurve θ 0 = if θ < 2 then 1 else 0 := by
  dsimp only [pathOptCurve]; split_ifs <;> rfl

@[simp] theorem pathOptCurve_apply_one (θ : ℝ) :
    pathOptCurve θ 1 = 1 := by
  dsimp only [pathOptCurve]; split_ifs <;> rfl

theorem pathOptCurve_mem_unitCube (θ : ℝ) : pathOptCurve θ ∈ unitCube 2 := fun i ↦ by
  dsimp only [pathOptCurve]
  split_ifs <;> fin_cases i <;> simp

/-- `pathOptCurve θ` minimizes the path min-cut Lovász objective on `[0, 1]^2` for every `θ`. -/
theorem isMinOn_pathLovasz_pathOptCurve (θ : ℝ) :
    IsMinOn (fun y : Fin 2 → ℝ ↦ 2 * |y 0 - y 1| + θ * y 0 + 3 * |1 - y 1|)
      {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} (pathOptCurve θ) := by
  refine (isMinOn_pathLovasz_iff (fun i ↦ pathOptCurve_mem_unitCube θ i)).mpr ?_
  rcases lt_trichotomy θ 2 with hlt | heq | hgt
  · exact Or.inl ⟨hlt, by simp [hlt], by simp⟩
  · exact Or.inr (Or.inr ⟨heq, by simp⟩)
  · exact Or.inr (Or.inl ⟨hgt, by simp [not_lt.mpr hgt.le], by simp⟩)

/-- `pathOptCurve` is strongly measurable. -/
theorem stronglyMeasurable_pathOptCurve : MeasureTheory.StronglyMeasurable pathOptCurve :=
  MeasureTheory.StronglyMeasurable.ite (measurableSet_lt measurable_id measurable_const)
    MeasureTheory.stronglyMeasurable_const MeasureTheory.stronglyMeasurable_const

/-- `pathOptCurve` belongs to `MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 π` for any finite
measure `π` on `ℝ`. -/
theorem memLp_pathOptCurve (π : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure π] :
    MeasureTheory.MemLp pathOptCurve 2 π := by
  refine MeasureTheory.MemLp.of_bound stronglyMeasurable_pathOptCurve.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hsq : ‖pathOptCurve θ‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, pathOptCurve_apply_zero, pathOptCurve_apply_one]
    split_ifs <;> norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

end PathMinCut

end Papers.arxiv_2207_02078
