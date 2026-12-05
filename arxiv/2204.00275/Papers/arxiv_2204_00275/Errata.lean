module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kay Barshad, Aviv Gibali, and Simeon Reich, "Unrestricted Douglas-Rachford algorithms for solving
convex feasibility problems in Hilbert space", arXiv:2204.00275 (staged source arXiv051122.tex),
https://arxiv.org/abs/2204.00275. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_00275.Algorithm

/-!
# Counterexample to Printed Theorem `thm3` (i) of Barshad–Gibali–Reich

This module constructs a compiling counterexample on the real Hilbert space $\mathbb{R}$ showing
that the printed index range $n \in \{1, \dots, j_f\}$ in Theorem `thm3` (i) of Barshad–Gibali–Reich
(`arXiv051122.tex`, line 567) is insufficient when $r > 2$ because
sets visited only at step $n = 0$ may be omitted from $\{S_n\}_{n=1}^{j_f}$.

## Main declarations

- `UnrestrictedDouglasRachford.thm3_part1_printed_counterexample`: genuine counterexample on
  $\mathbb{R}$ ($m = 2$, $r = 3$, $M = 1$, $k = 1$, $j_f = 2$, $C_0 = [0, 2]$, $C_1 = [0, 4]$,
  $x = 4$) satisfying every standing and local hypothesis of Theorem `thm3` (i) as printed while
  the resulting sequence $(P_n x)$ stays constant at $4 \notin C_0 \cap C_1$.

## Source correspondence

Anchored to `arXiv051122.tex`:
- Theorem  (i) (line 567) and proof of  (lines 834–836).

## Formalization Notes

- Omission of $n = 0$ in `thm3` (i) (line 567) and lines 834–836; the sharp repaired theorem
  requires $n \in \{0, \dots, j_f\}$ (`UnrestrictedDouglasRachford.thm3_part1` in
  `Papers/arxiv_2204_00275/MainResults.lean`).
-/

@[expose] public section

open Filter Topology PaperLib.StronglyNonexpansive

namespace UnrestrictedDouglasRachford

/-- Counterexample showing that requiring $S_n \in \{T_j\}_{j=0}^{k-1}$ only for
$n \in \{1, \dots, j_f\}$ (omitting $n = 0$) is insufficient when $r = 3 > 2$: on $\mathbb{R}$
with $C_0 = [0, 2]$, $C_1 = [0, 4]$, $j_f = 2$, $T_0 = S_1$, and $x = 4$, every standing and local
hypothesis holds (including $f(\{1, 2\}) = \mathrm{Fin}\, 2$ and $\mathrm{int}(C_0 \cap C_1) \ne
\emptyset$), yet $P_n(4) = 4$ for all $n \in \mathbb{N}$ and $(P_n(4))$ has no weak limit in
$C_0 \cap C_1$. -/
theorem thm3_part1_printed_counterexample :
    ∃ (m r M j_f k : ℕ) (C : Fin m → Set ℝ)
      (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
      (f : ℕ → Fin m) (T : Fin k → ℝ → ℝ) (h : ℕ → Fin k) (x : ℝ),
      1 < r ∧
      0 < M ∧
      Function.Surjective f ∧
      f '' Set.Icc 1 j_f = Set.univ ∧
      (interior (⋂ i : Fin m, C i)).Nonempty ∧
      (∀ j : Fin k, IsStronglyNonexpansive (T j)) ∧
      (⋂ j : Fin k, Function.fixedPoints (T j)).Nonempty ∧
      IsQuasiPeriodic M h ∧
      Function.Surjective h ∧
      (∀ n ∈ Set.Icc 1 j_f, unrestrictedDRStep C hne hcl hconv f r n ∈ Set.range T) ∧
      (∀ n : ℕ, unrestrictedProd T h n x = 4) ∧
      ¬ ∃ x_star ∈ ⋂ i : Fin m, C i,
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (unrestrictedProd T h n x)) atTop
          (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
  let C : Fin 2 → Set ℝ := ![Set.Icc 0 2, Set.Icc 0 4]
  let hne : ∀ i, (C i).Nonempty := fun i ↦ by
    fin_cases i <;> exact ⟨0, by simp [C]⟩
  let hcl : ∀ i, IsClosed (C i) := fun i ↦ by
    fin_cases i <;> exact isClosed_Icc
  let hconv : ∀ i, Convex ℝ (C i) := fun i ↦ by
    fin_cases i <;> exact convex_Icc _ _
  let f : ℕ → Fin 2 := fun n ↦
    match n with
    | 0 => 0
    | 1 => 0
    | _ + 2 => 1
  let T : Fin 1 → ℝ → ℝ := fun _ ↦ unrestrictedDRStep C hne hcl hconv f 3 1
  let h : ℕ → Fin 1 := fun _ ↦ 0
  have hint : (interior (⋂ i : Fin 2, C i)).Nonempty := by
    refine ⟨1, mem_interior.mpr ⟨Metric.ball (1 : ℝ) (1 / 2), fun y hy ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Set.mem_iInter]
    intro i
    fin_cases i
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hf : Function.Surjective f := fun i ↦ by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hj_f : f '' Set.Icc 1 2 = Set.univ := by
    ext i
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hT : ∀ j : Fin 1, IsStronglyNonexpansive (T j) := fun _ ↦
    (unrestrictedDRStep_averaged_and_stronglyNonexpansive C hne hcl hconv f 3 1).2
  have hf_ge2 : ∀ t : ℕ, 2 ≤ t → f t = 1 := fun t ht ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm]
  have hshift_eq : ∀ n : ℕ, 1 ≤ n →
      shiftedFamily C f 3 n = shiftedFamily C f 3 1 := fun n hn ↦ funext fun j ↦ by
    rw [shiftedFamily_apply, shiftedFamily_apply]
    have h1 : 2 ≤ (3 - 1) * n + j.1 := by omega
    have h2 : 2 ≤ (3 - 1) * 1 + j.1 := by omega
    rw [hf_ge2 _ h1, hf_ge2 _ h2]
  have hmem : ∀ n ∈ Set.Icc 1 2,
      unrestrictedDRStep C hne hcl hconv f 3 n ∈ Set.range T := fun n hn ↦
    ⟨0, (unrestrictedDRStep_congr_shiftedFamily C hne hcl hconv f 3 (hshift_eq n hn.1)).symm⟩
  have h4_fix : (4 : ℝ) ∈ Function.fixedPoints (T 0) := by
    dsimp only [T]
    rw [unrestrictedDRStep_def]
    refine iInter_subset_fixedPoints_rSetDouglasRachford 3 (shiftedFamily C f 3 1) _ _ _ ?_
    rw [Set.mem_iInter]
    intro j
    rw [shiftedFamily_apply, hf_ge2 _ (by omega)]
    exact ⟨by norm_num, le_rfl⟩
  have hfix : (⋂ j : Fin 1, Function.fixedPoints (T j)).Nonempty :=
    ⟨4, Set.mem_iInter.mpr fun _ ↦ h4_fix⟩
  have hqp : IsQuasiPeriodic 1 h := isQuasiPeriodic_of_periodic one_pos fun _ ↦ rfl
  have honto : Function.Surjective h := fun i ↦ ⟨0, (Fin.fin_one_eq_zero i).symm⟩
  have hP4 : ∀ n : ℕ, unrestrictedProd T h n 4 = 4 := fun n ↦ by
    induction n with
    | zero => exact h4_fix.eq
    | succ n ih =>
      rw [unrestrictedProd_succ, Function.comp_apply, ih]
      exact h4_fix.eq
  have hno : ¬ ∃ x_star ∈ ⋂ i : Fin 2, C i,
      Tendsto (fun n ↦ toWeakSpace ℝ ℝ (unrestrictedProd T h n 4)) atTop
        (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
    rintro ⟨x_star, hx_mem, hx_lim⟩
    have hx_const :
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (unrestrictedProd T h n 4)) atTop
          (𝓝 (toWeakSpace ℝ ℝ 4)) := by
      simp only [hP4]
      exact tendsto_const_nhds
    have hx_eq : x_star = 4 :=
      (toWeakSpace ℝ ℝ).injective (tendsto_nhds_unique hx_lim hx_const)
    have hmem0 : x_star ∈ C 0 := Set.mem_iInter.mp hx_mem 0
    rw [hx_eq] at hmem0
    exact absurd hmem0.2 (by norm_num)
  exact ⟨2, 3, 1, 2, 1, C, hne, hcl, hconv, f, T, h, 4,
    by norm_num, one_pos, hf, hj_f, hint, hT, hfix, hqp, honto, hmem, hP4, hno⟩

end UnrestrictedDouglasRachford
