module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Optimal Control
   for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order
   Cone Programming Approach", arXiv:2204.08980 (v1), https://arxiv.org/abs/2204.08980, DOI:
   https://doi.org/10.1109/LRA.2022.3204903. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08980.FlatnessSafety

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Literal Statement Formulations (`arXiv:2204.08980v1`)

This module constructs concrete counterexamples on genuine $C^2$ paths, $C^2$ speed profiles,
quartic clamped uniform B-splines, and admissible `ProblemData` instances showing where four
literal statements in Freire and Xu, `arXiv:2204.08980v1`, require sharper hypotheses or
corrected formulas:

* `erratum1_lemma3_missing_prime_and_sign`: refutes both directions of the printed speed-safety
  condition in Lemma 3 (Eq. (16), using $\|\boldsymbol{\theta}(s(t))\|_2$ instead of
  $\|\boldsymbol{\theta}'(s(t))\|_2$) and shows that unsigned `rawFlatState` permits negative
  $\dot{s}(t)$ while satisfying `speedSafetySet`.
* `erratum1_timeSocp_fi_missing_prime`: constructs a curved path with
  $\|\boldsymbol{\theta}(s_i)\|_2 > 0$ satisfying all literal `(TIME-SOCP)` constraints
  (using $f_i$ divided by $\|\boldsymbol{\theta}(s_i)\|_2$), yet violating `accelSafetySet`
  and repaired `IsTimeSocpFeasible`.
* `erratum2_lemma2_missing_surjectivity`: refutes the forward necessity direction of Lemma 2
  (Eq. (13)) when $s : [0, t_f] \to [0, 1]$ is not surjective onto $[0, 1]$.
* `erratum2_lemma1_missing_surjectivity`: refutes the forward necessity direction of Lemma 1
  (Eq. (12)) when $s : [0, t_f] \to [0, 1]$ is not surjective onto $[0, 1]$.
* `erratum3_literal_arctan_westward`: constructs a westward-heading feasible solution of
  `(PATH-SOCP)` and `(SPEED-SOCP)` whose literal `rawFlatState` reconstruction violates both the
  initial boundary state $\mathbf{x}_0$ and the kinematic bicycle ODE.
* `erratum4_timeSocp_duration_formula`: refutes the printed `(TIME-SOCP)` segment duration
  formula $(\sqrt{b_i} + \sqrt{b_{i-1}}) / a_i$ on a decelerating segment where $a_i < 0$.
-/

public section

namespace Papers.arxiv_2204_08980

/-! ### 1. Planar Euclidean Calculus Helpers -/

private theorem norm_pos_sq (a b : ℝ) : ‖(!₂[a, b] : Pos)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem norm_pos_zero_y (a : ℝ) : ‖(!₂[a, 0] : Pos)‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem contDiffOn_pos_of_coords {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ContDiffOn ℝ 2 f S) (hg : ContDiffOn ℝ 2 g S) :
    ContDiffOn ℝ 2 (fun u ↦ (!₂[f u, g u] : Pos)) S := by
  have hpi : ContDiffOn ℝ 2 (fun u (i : Fin 2) ↦ (![f u, g u] : Fin 2 → ℝ) i) S :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have heq : (fun u ↦ (!₂[f u, g u] : Pos)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
        fun u (i : Fin 2) ↦ (![f u, g u] : Fin 2 → ℝ) i := by
    ext u i; fin_cases i <;> rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.of_le
    le_top).comp_contDiffOn hpi

private theorem hasDerivAt_pos_of_coords {f g : ℝ → ℝ} {f' g' u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun x ↦ (!₂[f x, g x] : Pos)) !₂[f', g'] u := by
  have hpi : HasDerivAt (fun x (i : Fin 2) ↦ (![f x, g x] : Fin 2 → ℝ) i)
      (![f', g'] : Fin 2 → ℝ) u :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have heq : (fun x ↦ (!₂[f x, g x] : Pos)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
        fun x (i : Fin 2) ↦ (![f x, g x] : Fin 2 → ℝ) i := by
    ext x i; fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    u hpi

private theorem pathDeriv_of_hasDerivAt {θ : ℝ → Pos} {θ' : Pos} {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (h : HasDerivAt θ θ' u) : pathDeriv θ u = θ' := by
  rw [pathDeriv_def]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)

private theorem speedDeriv_of_hasDerivAt {t_f : ℝ} (htf : 0 < t_f) {s : ℝ → ℝ} {s' t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) t_f) (h : HasDerivAt s s' t) : speedDeriv t_f s t = s' := by
  rw [speedDeriv_def]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc htf t ht)

/-! ### 2. Lemma 3 Missing Derivative Prime and Forward-Speed Sign -/

/-- Counterexample for the literal printed condition in Lemma 3 (Eq. (16)):
- Part A shows that a genuine $C^2$ unit-speed trajectory satisfying `speedSafetySet 2` violates
  the printed condition $\dot{s}(t)\|\boldsymbol{\theta}(s(t))\|_2 \le 2$ (which omits the prime on
  $\boldsymbol{\theta}$).
- Part B shows the converse failure: a genuine $C^2$ trajectory with true speed $10 > 6$ satisfies
  $\dot{s}(t)\|\boldsymbol{\theta}(s(t))\|_2 \le 6$ everywhere on $[0, 1]$ (vanishing at
  $t = 1/2$), yet lies outside `speedSafetySet 6`.
- Part C shows that under the unsigned flat state `rawFlatState`, a reversed speed profile
  $s(t) = 1 - t$ satisfies `speedSafetySet 2` everywhere while $\dot{s}(t) < 0$ everywhere. -/
theorem erratum1_lemma3_missing_prime_and_sign :
    (∃ θ : ℝ → Pos, ∃ s : ℝ → ℝ,
      IsPath θ ∧ IsSpeedProfile 1 s ∧ Set.SurjOn s (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, paramFlatState 0 1 θ s t ∈ speedSafetySet 2) ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 s t * ‖θ (s t)‖ ≤ 2)) ∧
    (∃ θ : ℝ → Pos, ∃ s : ℝ → ℝ,
      IsPath θ ∧ IsSpeedProfile 1 s ∧ Set.SurjOn s (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ speedDeriv 1 s t ∧ speedDeriv 1 s t * ‖θ (s t)‖ ≤ 6) ∧
      speedDeriv 1 s (1 / 2) * ‖θ (s (1 / 2))‖ = 0 ∧
      paramFlatState 0 1 θ s (1 / 2) ∉ speedSafetySet 6) ∧
    (∃ θ : ℝ → Pos, ∃ s : ℝ → ℝ,
      IsPath θ ∧ IsSpeedProfile 1 s ∧ Set.SurjOn s (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot 1 θ s t) ∈ speedSafetySet 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 s t < 0)) := by
  have hsId : IsSpeedProfile 1 (fun t : ℝ ↦ t) := ⟨contDiffOn_id, fun _ ht ↦ ht⟩
  have hsurjId : Set.SurjOn (fun t : ℝ ↦ t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun u hu ↦ ⟨u, hu, rfl⟩
  have hsId' : ∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 (fun x : ℝ ↦ x) t = 1 := fun t ht ↦
    speedDeriv_of_hasDerivAt zero_lt_one ht (hasDerivAt_id t)
  refine ⟨?_, ?_, ?_⟩
  · let θ : ℝ → Pos := fun u ↦ !₂[100 + u, 0]
    have hθ : IsPath θ :=
      contDiffOn_pos_of_coords (contDiffOn_const.add contDiffOn_id) contDiffOn_const
    have hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[1, 0] := fun u hu ↦
      pathDeriv_of_hasDerivAt hu
        (hasDerivAt_pos_of_coords ((hasDerivAt_id u).const_add 100) (hasDerivAt_const u 0))
    refine ⟨θ, fun t ↦ t, hθ, hsId, hsurjId, ?_, ?_⟩
    · intro t ht
      rw [mem_speedSafetySet_iff, paramFlatState_def, stateV_mkState, hsId' t ht, hθ' t ht,
        norm_pos_zero_y]
      norm_num
    · intro hbad
      have h0 := hbad 0 ⟨le_rfl, zero_le_one⟩
      rw [hsId' 0 ⟨le_rfl, zero_le_one⟩] at h0
      have hnorm : ‖θ 0‖ = 100 := by
        change ‖(!₂[100 + (0 : ℝ), 0] : Pos)‖ = 100
        rw [norm_pos_zero_y]; norm_num
      rw [hnorm] at h0; linarith
  · let θ : ℝ → Pos := fun u ↦ !₂[10 * (u - 1 / 2), 0]
    have hθ : IsPath θ :=
      contDiffOn_pos_of_coords
        (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)) contDiffOn_const
    have hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[10, 0] := fun u hu ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 10 * (x - 1 / 2)) 10 u := by
        simpa using ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul (10 : ℝ)
      exact pathDeriv_of_hasDerivAt hu (hasDerivAt_pos_of_coords hd (hasDerivAt_const u 0))
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    refine ⟨θ, fun t ↦ t, hθ, hsId, hsurjId, ?_, ?_, ?_⟩
    · intro t ht
      rw [hsId' t ht]
      refine ⟨zero_le_one, ?_⟩
      have hnorm : ‖θ t‖ = |10 * (t - 1 / 2)| := norm_pos_zero_y (10 * (t - 1 / 2))
      rw [one_mul, hnorm, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [hsId' (1 / 2) hhalf]
      have hnorm : ‖θ (1 / 2)‖ = 0 := by
        change ‖(!₂[10 * ((1 / 2 : ℝ) - 1 / 2), 0] : Pos)‖ = 0
        rw [norm_pos_zero_y]; norm_num
      rw [hnorm, mul_zero]
    · intro hmem
      rw [mem_speedSafetySet_iff, paramFlatState_def, stateV_mkState, hsId' (1 / 2) hhalf,
        hθ' (1 / 2) hhalf, norm_pos_zero_y] at hmem
      norm_num at hmem
  · let θ : ℝ → Pos := fun u ↦ !₂[u, 0]
    let s : ℝ → ℝ := fun t ↦ 1 - t
    have hθ : IsPath θ := contDiffOn_pos_of_coords contDiffOn_id contDiffOn_const
    have hs : IsSpeedProfile 1 s :=
      ⟨contDiffOn_const.sub contDiffOn_id,
        fun t ht ↦ ⟨by dsimp [s]; linarith [ht.2], by dsimp [s]; linarith [ht.1]⟩⟩
    have hsurj : Set.SurjOn s (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu ↦
      ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by dsimp [s]; ring⟩
    have hs' : ∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 s t = -1 := fun t ht ↦
      speedDeriv_of_hasDerivAt zero_lt_one ht ((hasDerivAt_id t).const_sub 1)
    have hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[1, 0] := fun u hu ↦
      pathDeriv_of_hasDerivAt hu (hasDerivAt_pos_of_coords (hasDerivAt_id u) (hasDerivAt_const u 0))
    refine ⟨θ, s, hθ, hs, hsurj, ?_, fun t ht ↦ by rw [hs' t ht]; norm_num⟩
    intro t ht
    rw [mem_speedSafetySet_iff, rawFlatState_def, stateV_mkState, paramFlatOutputDot_def,
      hs' t ht, hθ' (s t) (hs.2 ht), norm_smul, Real.norm_eq_abs, norm_pos_zero_y]
    norm_num

/-- Counterexample for the printed `(TIME-SOCP)` coefficient $f_i$ (`main.tex:807`):
For the regular curved path $\boldsymbol{\theta}(u) = (100 + u + u^2, u^2)^T$ (`‖θ s_i‖ ≥ 100 > 0`)
and uniform grid $N_t = 1$ with $a = (0, 0)$, $b = (1, 1)$, $c = (1, 1)$, $d = (1/2, 1/2)$,
$s(t) = t$, and $\overline{a} = 1$, every constraint of `(TIME-SOCP)` using the literally printed
$f_i = (\boldsymbol{\theta}'(s_i) \cdot \boldsymbol{\theta}''(s_i)) /
  \|\boldsymbol{\theta}(s_i)\|_2$
holds (`1/50 ≤ 1` and `≤ 1/10 ≤ 1`), yet true normal acceleration at $t = 0$ is $2 > 1$, so both
`paramFlatInput 1 θ id 0 ∉ accelSafetySet P.aBar` and `¬ IsTimeSocpFeasible P θ 1 a b c d`. -/
theorem erratum1_timeSocp_fi_missing_prime :
    ∃ (P : ProblemData) (θ : ℝ → Pos) (a b c d : Fin 2 → ℝ),
      IsPath θ ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u ≠ 0) ∧
      (∀ i : Fin 2, 0 < ‖θ (timeGridPoint 1 i)‖) ∧
      (∀ i : Fin 2, memSOC !₂[2 * c i, b i - 1] (b i + 1)) ∧
      (∀ i : Fin 1,
        memSOC !₂[(2 : ℝ), (c i.succ + c i.castSucc) - d i.castSucc]
          ((c i.succ + c i.castSucc) + d i.castSucc)) ∧
      (∀ i : Fin 1, 2 * (1 / (1 : ℝ)) * a i.succ = b i.succ - b i.castSucc) ∧
      b 0 * ‖pathDeriv θ 0‖ ^ 2 = (stateV P.x0) ^ 2 ∧
      b (Fin.last 1) * ‖pathDeriv θ 1‖ ^ 2 = (stateV P.xf) ^ 2 ∧
      (∀ i : Fin 2, b i * ‖pathDeriv θ (timeGridPoint 1 i)‖ ^ 2 ≤ P.vBar ^ 2) ∧
      (∀ i : Fin 2,
        |a i * ‖pathDeriv θ (timeGridPoint 1 i)‖ +
          b i * (inner ℝ (pathDeriv θ (timeGridPoint 1 i))
            (pathDeriv2 θ (timeGridPoint 1 i)) / ‖θ (timeGridPoint 1 i)‖)| ≤ P.aBar) ∧
      paramFlatInput 1 θ id 0 ∉ accelSafetySet P.aBar ∧
      ¬ IsTimeSocpFeasible P θ 1 a b c d := by
  let P : ProblemData := {
    x0 := mkState 100 0 1 0
    xf := mkState 102 1 (Real.sqrt 13) (Real.arctan (2 / 3))
    L := 1
    vBar := 4
    aBar := 1
    γBar := Real.pi / 4
    D := Set.univ
    ν := 1
    hL := zero_lt_one
    hvBar := by norm_num
    haBar := zero_lt_one
    hγBar_pos := by linarith [Real.pi_pos]
    hγBar_lt := by linarith [Real.pi_pos]
    hν := zero_lt_one
  }
  let θ : ℝ → Pos := fun u ↦ !₂[100 + u + u ^ 2, u ^ 2]
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![1, 1]
  let c : Fin 2 → ℝ := ![1, 1]
  let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hθ : IsPath θ :=
    contDiffOn_pos_of_coords
      ((contDiffOn_const.add contDiffOn_id).add (contDiffOn_id.pow 2)) (contDiffOn_id.pow 2)
  have hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[1 + 2 * u, 2 * u] := fun u hu ↦ by
    have hf : HasDerivAt (fun x : ℝ ↦ 100 + x + x ^ 2) (1 + 2 * u) u :=
      (((hasDerivAt_id u).const_add (100 : ℝ)).add (hasDerivAt_pow 2 u)).congr_deriv
        (by norm_num)
    have hg : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact pathDeriv_of_hasDerivAt hu (hasDerivAt_pos_of_coords hf hg)
  have hθ'' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv2 θ u = !₂[2, 2] := fun u hu ↦ by
    rw [pathDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : Set.EqOn (derivWithin θ (Set.Icc 0 1))
        (fun x ↦ (!₂[1 + 2 * x, 2 * x] : Pos)) (Set.Icc 0 1) :=
      fun x hx ↦ by rw [← pathDeriv_def]; exact hθ' x hx
    rw [derivWithin_congr hcongr (hcongr hu)]
    have hf : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 u :=
      ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv
        (by norm_num)
    have hg : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    exact (hasDerivAt_pos_of_coords hf hg).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu)
  have hθ'ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u ≠ 0 := fun u hu h0 ↦ by
    have hval := congrArg (fun v : Pos ↦ v 0) (hθ' u hu)
    rw [h0] at hval
    simp at hval
    linarith [hu.1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hθ'0 : pathDeriv θ 0 = !₂[1, 0] := by
    rw [hθ' 0 h0_mem]; ext i; fin_cases i <;> norm_num
  have hθ'1 : pathDeriv θ 1 = !₂[3, 2] := by
    rw [hθ' 1 h1_mem]; ext i; fin_cases i <;> norm_num
  have hθ''0 : pathDeriv2 θ 0 = !₂[2, 2] := hθ'' 0 h0_mem
  have hθ''1 : pathDeriv2 θ 1 = !₂[2, 2] := hθ'' 1 h1_mem
  have hnormθ0 : ‖θ 0‖ = 100 := by
    change ‖(!₂[100 + 0 + (0 : ℝ) ^ 2, (0 : ℝ) ^ 2] : Pos)‖ = 100
    rw [show (!₂[100 + 0 + (0 : ℝ) ^ 2, (0 : ℝ) ^ 2] : Pos) = !₂[100, 0] by
        ext i; fin_cases i <;> norm_num,
      norm_pos_zero_y]
    norm_num
  have hnormθ1_ge : (100 : ℝ) ≤ ‖θ 1‖ := by
    have hsq : (100 : ℝ) ^ 2 ≤ ‖θ 1‖ ^ 2 := by
      change (100 : ℝ) ^ 2 ≤ ‖(!₂[100 + 1 + (1 : ℝ) ^ 2, (1 : ℝ) ^ 2] : Pos)‖ ^ 2
      rw [norm_pos_sq]; norm_num
    nlinarith [norm_nonneg (θ 1)]
  have hnormθ'0 : ‖pathDeriv θ 0‖ = 1 := by
    rw [hθ'0, norm_pos_zero_y]; norm_num
  have hnormθ'1_sq : ‖pathDeriv θ 1‖ ^ 2 = 13 := by
    rw [hθ'1, norm_pos_sq]; norm_num
  have hin0 : inner ℝ (pathDeriv θ 0) (pathDeriv2 θ 0) = 2 := by
    rw [hθ'0, hθ''0, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  have hin1 : inner ℝ (pathDeriv θ 1) (pathDeriv2 θ 1) = 10 := by
    rw [hθ'1, hθ''1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hvBar : P.vBar = 4 := rfl
  have haBar : P.aBar = 1 := rfl
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 0 := rfl
  have hb0 : b 0 = 1 := rfl
  have hb1 : b 1 = 1 := rfl
  have hgrid0 : timeGridPoint 1 0 = 0 := by rw [timeGridPoint_def]; norm_num
  have hgrid1 : timeGridPoint 1 1 = 1 := by rw [timeGridPoint_def]; norm_num
  refine ⟨P, θ, a, b, c, d, hθ, hθ'ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · change 0 < ‖θ (timeGridPoint 1 0)‖; rw [hgrid0, hnormθ0]; norm_num
    · change 0 < ‖θ (timeGridPoint 1 1)‖; rw [hgrid1]; linarith
  · intro i; fin_cases i <;> rw [memSOC_iff] <;> simp [c, b, norm_pos_zero_y] <;> norm_num
  · intro i; fin_cases i
    rw [memSOC_iff]
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = 1 := rfl
    have hd0 : d 0 = 1 / 2 := rfl
    change ‖(!₂[(2 : ℝ), (c 1 + c 0) - d 0] : Pos)‖ ≤ (c 1 + c 0) + d 0
    rw [hc0, hc1, hd0]
    have hsq : ‖(!₂[(2 : ℝ), (1 + 1 : ℝ) - 1 / 2] : Pos)‖ ^ 2 = (5 / 2 : ℝ) ^ 2 := by
      rw [norm_pos_sq]; norm_num
    nlinarith [norm_nonneg (!₂[(2 : ℝ), (1 + 1 : ℝ) - 1 / 2] : Pos)]
  · intro i; fin_cases i; simp [a, b]
  · rw [hnormθ'0]
    have hx0 : P.x0 = mkState 100 0 1 0 := rfl
    rw [hx0, stateV_mkState, hb0]; norm_num
  · rw [hnormθ'1_sq]
    have hxf : P.xf = mkState 102 1 (Real.sqrt 13) (Real.arctan (2 / 3)) := rfl
    rw [hxf, stateV_mkState, Real.sq_sqrt (by norm_num), show b (Fin.last 1) = 1 from rfl]
    norm_num
  · intro i; fin_cases i
    · change b 0 * ‖pathDeriv θ (timeGridPoint 1 0)‖ ^ 2 ≤ P.vBar ^ 2
      rw [hgrid0, hnormθ'0, hb0, hvBar]; norm_num
    · change b 1 * ‖pathDeriv θ (timeGridPoint 1 1)‖ ^ 2 ≤ P.vBar ^ 2
      rw [hgrid1, hnormθ'1_sq, hb1, hvBar]; norm_num
  · intro i; fin_cases i
    · change |a 0 * ‖pathDeriv θ (timeGridPoint 1 0)‖ + b 0 * (inner ℝ
        (pathDeriv θ (timeGridPoint 1 0)) (pathDeriv2 θ (timeGridPoint 1 0)) /
          ‖θ (timeGridPoint 1 0)‖)| ≤ P.aBar
      rw [hgrid0, hin0, hnormθ0, ha0, hb0, haBar]; norm_num
    · change |a 1 * ‖pathDeriv θ (timeGridPoint 1 1)‖ + b 1 * (inner ℝ
        (pathDeriv θ (timeGridPoint 1 1)) (pathDeriv2 θ (timeGridPoint 1 1)) /
          ‖θ (timeGridPoint 1 1)‖)| ≤ P.aBar
      rw [hgrid1, hin1, ha1, hb1, haBar, zero_mul, zero_add, one_mul,
        abs_of_nonneg (div_nonneg (by norm_num) (norm_nonneg _)), div_le_one (by linarith)]
      linarith
  · rw [mem_accelSafetySet_iff, paramFlatInput_def, inputVdot_mkInput, tangentialAccel_def,
      normalAccel_def]
    have hs_id0 : (id (0 : ℝ)) = 0 := rfl
    have hs'0 : speedDeriv 1 id 0 = 1 :=
      speedDeriv_of_hasDerivAt zero_lt_one h0_mem (hasDerivAt_id 0)
    have hs''0 : speedDeriv2 1 id 0 = 0 := by
      rw [speedDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hcongr : Set.EqOn (derivWithin id (Set.Icc 0 1)) (fun _ : ℝ ↦ (1 : ℝ))
          (Set.Icc 0 1) :=
        fun t ht ↦ speedDeriv_of_hasDerivAt zero_lt_one ht (hasDerivAt_id t)
      rw [derivWithin_congr hcongr (hcongr h0_mem)]
      exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 h0_mem)
    rw [hs_id0, hs'0, hs''0, hnormθ'0, hin0, haBar]; norm_num
  · intro hfeas
    have h0 := hfeas.2.2.2.2.2.2.2 0
    change |a 0 * ‖pathDeriv θ (timeGridPoint 1 0)‖ + b 0 * (inner ℝ
      (pathDeriv θ (timeGridPoint 1 0)) (pathDeriv2 θ (timeGridPoint 1 0)) /
        ‖pathDeriv θ (timeGridPoint 1 0)‖)| ≤ P.aBar at h0
    rw [hgrid0, hnormθ'0, hin0, ha0, hb0, haBar] at h0
    norm_num at h0

/-! ### 3. Missing Surjectivity in Lemmas 1 and 2 -/

/-- Counterexample for the necessity direction of Lemma 2 (Eq. (13)):
For the affine path $\boldsymbol{\theta}(u) = (u, 0)$, the strictly increasing non-surjective speed
profile $s(t) = t / 2$ on $[0, 1]$, and the convex nonempty half-plane
$\mathcal{D} = \{\mathbf{r} : r_0 \le 3/4\}$, the state trajectory remains inside
`drivableSafetySet D` for all $t \in [0, 1]$, yet $\boldsymbol{\theta}(1) \notin \mathcal{D}$. -/
theorem erratum2_lemma2_missing_surjectivity :
    ∃ (θ : ℝ → Pos) (s : ℝ → ℝ) (D : Set Pos),
      Convex ℝ D ∧ D.Nonempty ∧
      IsPath θ ∧ IsSpeedProfile 1 s ∧ StrictMonoOn s (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, paramFlatState 0 1 θ s t ∈ drivableSafetySet D) ∧
      ¬ (∀ u ∈ Set.Icc (0 : ℝ) 1, θ u ∈ D) := by
  let θ : ℝ → Pos := fun u ↦ !₂[u, 0]
  let s : ℝ → ℝ := fun t ↦ t / 2
  let D : Set Pos := {r | r 0 ≤ 3 / 4}
  have hconv : Convex ℝ D := fun x hx y hy a b ha hb hab ↦ by
    change x 0 ≤ 3 / 4 at hx
    change y 0 ≤ 3 / 4 at hy
    change a * x 0 + b * y 0 ≤ 3 / 4
    nlinarith
  have hne : D.Nonempty := ⟨0, by change (0 : ℝ) ≤ 3 / 4; norm_num⟩
  have hθ : IsPath θ := contDiffOn_pos_of_coords contDiffOn_id contDiffOn_const
  have hs : IsSpeedProfile 1 s :=
    ⟨contDiffOn_id.div_const 2,
      fun t ht ↦ ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2]⟩⟩
  have hmono : StrictMonoOn s (Set.Icc 0 1) := fun _ _ _ _ hlt ↦ by dsimp [s]; linarith
  refine ⟨θ, s, D, hconv, hne, hθ, hs, hmono, ?_, ?_⟩
  · intro t ht
    rw [mem_drivableSafetySet_iff]
    change t / 2 ≤ 3 / 4
    linarith [ht.2]
  · intro hbad
    have h1 : (1 : ℝ) ≤ 3 / 4 := hbad 1 ⟨zero_le_one, le_rfl⟩
    linarith

/-- Counterexample for the necessity direction of Lemma 1 (Eq. (12)):
For the regular parabolic path $\boldsymbol{\theta}(u) = (u, 2 u^2)$ and the non-surjective speed
profile $s(t) = (1 + t) / 2$ on $[0, 1]$ with $L = 1$ and $\overline{\gamma} = \pi / 4$, the
trajectory satisfies `steeringSafetySet 1 (π / 4)` for all $t \in [0, 1]$, yet the path curvature
at $u = 0$ is $4 > 1 = \tan(\pi / 4) / 1$. -/
theorem erratum2_lemma1_missing_surjectivity :
    ∃ (θ : ℝ → Pos) (s : ℝ → ℝ),
      IsPath θ ∧ IsSpeedProfile 1 s ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 s t = 1 / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (paramFlatState 0 1 θ s t, paramFlatInput 1 θ s t) ∈
          steeringSafetySet 1 (Real.pi / 4)) ∧
      ¬ (∀ u ∈ Set.Icc (0 : ℝ) 1,
        |cross2D (pathDeriv θ u) (pathDeriv2 θ u)| / ‖pathDeriv θ u‖ ^ 3 ≤
          Real.tan (Real.pi / 4) / 1) := by
  let θ : ℝ → Pos := fun u ↦ !₂[u, 2 * u ^ 2]
  let s : ℝ → ℝ := fun t ↦ (1 + t) / 2
  have hθ : IsPath θ :=
    contDiffOn_pos_of_coords contDiffOn_id (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hs : IsSpeedProfile 1 s :=
    ⟨(contDiffOn_const.add contDiffOn_id).div_const 2,
      fun t ht ↦ ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2]⟩⟩
  have hθ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[1, 4 * u] := fun u hu ↦ by
    have hg : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (2 : ℝ) using 1; ring
    exact pathDeriv_of_hasDerivAt hu (hasDerivAt_pos_of_coords (hasDerivAt_id u) hg)
  have hθ'' : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv2 θ u = !₂[0, 4] := fun u hu ↦ by
    rw [pathDeriv2_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : Set.EqOn (derivWithin θ (Set.Icc 0 1)) (fun x ↦ (!₂[1, 4 * x] : Pos))
        (Set.Icc 0 1) := fun x hx ↦ by rw [← pathDeriv_def]; exact hθ' x hx
    rw [derivWithin_congr hcongr (hcongr hu)]
    have hg : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 u := by
      simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
    exact (hasDerivAt_pos_of_coords (hasDerivAt_const u 1) hg).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu)
  have hθ'ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u ≠ 0 := fun u hu h0 ↦ by
    have hval := congrArg (fun v : Pos ↦ v 0) (hθ' u hu)
    rw [h0] at hval; norm_num at hval
  have hs' : ∀ t ∈ Set.Icc (0 : ℝ) 1, speedDeriv 1 s t = 1 / 2 := fun t ht ↦
    speedDeriv_of_hasDerivAt zero_lt_one ht
      (by simpa using ((hasDerivAt_id t).const_add 1).div_const 2)
  have hγ_pos : (0 : ℝ) < Real.pi / 4 := by linarith [Real.pi_pos]
  have hγ_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨θ, s, hθ, hs, hθ'ne, hs', ?_, ?_⟩
  · intro t ht
    rw [mem_steeringSafetySet_iff]
    refine ⟨?_, hγ_lt⟩
    have hst_mem : s t ∈ Set.Icc (0 : ℝ) 1 := hs.2 ht
    rw [steeringAngle_param_eq_pathSteeringAngle (by rw [hs' t ht]; norm_num)
        (hθ'ne (s t) hst_mem),
      abs_pathSteeringAngle_le_iff zero_lt_one hγ_pos hγ_lt, Real.tan_pi_div_four, div_one,
      hθ' (s t) hst_mem, hθ'' (s t) hst_mem]
    have hcross : cross2D !₂[1, 4 * s t] !₂[0, 4] = 4 := by rw [cross2D_def]; norm_num
    have hst_ge : (1 / 2 : ℝ) ≤ s t := by dsimp [s]; linarith [ht.1]
    have hnsq_ge : (5 : ℝ) ≤ ‖(!₂[1, 4 * s t] : Pos)‖ ^ 2 := by
      rw [norm_pos_sq]; nlinarith
    have hnorm_pos : 0 < ‖(!₂[1, 4 * s t] : Pos)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp (by linarith)))
    have hcube_ge : (4 : ℝ) ≤ ‖(!₂[1, 4 * s t] : Pos)‖ ^ 3 := by
      have h6 : (4 : ℝ) ^ 2 ≤ (‖(!₂[1, 4 * s t] : Pos)‖ ^ 3) ^ 2 := by
        rw [show (‖(!₂[1, 4 * s t] : Pos)‖ ^ 3) ^ 2 = (‖(!₂[1, 4 * s t] : Pos)‖ ^ 2) ^ 3 by ring]
        nlinarith [sq_nonneg (‖(!₂[1, 4 * s t] : Pos)‖ ^ 2)]
      nlinarith [pow_nonneg hnorm_pos.le 3]
    rw [hcross, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (pow_pos hnorm_pos 3)]
    exact hcube_ge
  · intro hbad
    have h0 := hbad 0 ⟨le_rfl, zero_le_one⟩
    rw [hθ' 0 ⟨le_rfl, zero_le_one⟩, hθ'' 0 ⟨le_rfl, zero_le_one⟩, Real.tan_pi_div_four,
      div_one] at h0
    have hcross : cross2D !₂[1, 4 * (0 : ℝ)] !₂[0, 4] = 4 := by rw [cross2D_def]; norm_num
    have hnorm : ‖(!₂[1, 4 * (0 : ℝ)] : Pos)‖ = 1 := by
      rw [show (!₂[1, 4 * (0 : ℝ)] : Pos) = !₂[1, 0] by ext i; fin_cases i <;> norm_num,
        norm_pos_zero_y]
      norm_num
    rw [hcross, hnorm] at h0; norm_num at h0

/-! ### 4. Principal-Branch Arctan Wrap-Around for Westward Motion -/

private noncomputable def westwardProblem : ProblemData where
  x0 := mkState 4 0 1 Real.pi
  xf := mkState 0 0 1 Real.pi
  L := 1
  vBar := 2
  aBar := 2
  γBar := Real.pi / 4
  D := Set.univ
  ν := 1
  hL := zero_lt_one
  hvBar := by norm_num
  haBar := by norm_num
  hγBar_pos := by linarith [Real.pi_pos]
  hγBar_lt := by linarith [Real.pi_pos]
  hν := zero_lt_one

private def westwardTheta : Fin 5 → Pos :=
  fun i ↦ !₂[4 - (i.val : ℝ), 0]

private noncomputable def linearSpeedCtrl : Fin 5 → ℝ :=
  fun i ↦ (i.val : ℝ) / 4

private theorem westwardTheta_vcp1 {j : Fin 6} (hlo : 1 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplinePathVcp 4 4 westwardTheta 1 j = !₂[-4, 0] := by
  rw [bsplinePathVcp_def,
    BSpline.vcp_succ_of_mem (BSpline.clampedUniformKnot 4 4 0 1) 4 4 westwardTheta 0 hlo hhi,
    BSpline.vcp_zero, BSpline.vcp_zero,
    BSpline.clampedUniformKnot_of_ge le_rfl 0 1 (by omega),
    BSpline.clampedUniformKnot_of_le 4 4 0 1 hhi]
  have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub hlo, Nat.cast_one]
  ext i; fin_cases i
  · change (((4 - 0 : ℕ) : ℝ) / (1 - 0)) * ((4 - (j.val : ℝ)) - (4 - ((j.val - 1 : ℕ) : ℝ))) = -4
    rw [hcast]; norm_num
  · change (((4 - 0 : ℕ) : ℝ) / (1 - 0)) * ((0 : ℝ) - 0) = 0; norm_num

private theorem westwardTheta_vcp2 {j : Fin 7} (hlo : 2 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplinePathVcp 4 4 westwardTheta 2 j = 0 := by
  rw [bsplinePathVcp_def,
    BSpline.vcp_succ_of_mem (BSpline.clampedUniformKnot 4 4 0 1) 4 4 westwardTheta 1 hlo hhi,
    ← bsplinePathVcp_def,
    westwardTheta_vcp1 (by dsimp; omega) (by dsimp; omega),
    westwardTheta_vcp1 (by dsimp; omega) (by dsimp; omega), sub_self, smul_zero]

private theorem linearSpeedCtrl_vcp1 {j : Fin 6} (hlo : 1 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplineSpeedVcp 4 4 4 linearSpeedCtrl 1 j = 1 / 4 := by
  rw [bsplineSpeedVcp_def,
    BSpline.vcp_succ_of_mem (BSpline.clampedUniformKnot 4 4 0 4) 4 4 linearSpeedCtrl 0 hlo hhi,
    BSpline.vcp_zero, BSpline.vcp_zero,
    BSpline.clampedUniformKnot_of_ge le_rfl 0 4 (by omega),
    BSpline.clampedUniformKnot_of_le 4 4 0 4 hhi]
  have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub hlo, Nat.cast_one]
  change (((4 - 0 : ℕ) : ℝ) / (4 - 0)) * ((j.val : ℝ) / 4 - ((j.val - 1 : ℕ) : ℝ) / 4) = 1 / 4
  rw [hcast]; ring

private theorem linearSpeedCtrl_vcp2 {j : Fin 7} (hlo : 2 ≤ j.val) (hhi : j.val ≤ 4) :
    bsplineSpeedVcp 4 4 4 linearSpeedCtrl 2 j = 0 := by
  rw [bsplineSpeedVcp_def,
    BSpline.vcp_succ_of_mem (BSpline.clampedUniformKnot 4 4 0 4) 4 4 linearSpeedCtrl 1 hlo hhi,
    ← bsplineSpeedVcp_def,
    linearSpeedCtrl_vcp1 (by dsimp; omega) (by dsimp; omega),
    linearSpeedCtrl_vcp1 (by dsimp; omega) (by dsimp; omega), sub_self, smul_zero]

/-- Counterexample for the principal-branch flat heading map (Eq. (2) and Theorem 1):
For a westward-heading straight-line maneuver from $(4, 0, 1, \pi)$ to $(0, 0, 1, \pi)$, the
quartic B-spline path `Θ` and quartic B-spline speed profile `p` are simultaneously feasible for
`(PATH-SOCP)` and `(SPEED-SOCP)`, yet the literal principal-branch `rawFlatState` reconstruction
gives heading $\psi(0) = \arctan(0 / (-1)) = 0 \ne \pi$ (violating $\mathbf{x}(0) = \mathbf{x}_0$)
and fails to satisfy the kinematic bicycle ODE $\dot{x} = v \cos \psi$ (since $\dot{x}(0) = -1$
while $v(0)\cos\psi(0) = 1$). -/
theorem erratum3_literal_arctan_westward :
    ∃ (P : ProblemData) (Θ : Fin 5 → Pos) (p : Fin 5 → ℝ),
      P.x0 = mkState 4 0 1 Real.pi ∧
      P.xf = mkState 0 0 1 Real.pi ∧
      IsPathSocpFeasible P 1 !₂[-1, 0] 4 4 Θ 4 4 0 1 ∧
      IsSpeedSocpFeasible P 4 0 4 4 4 p (fun _ ↦ 1 / 4) (fun _ ↦ 0) ∧
      (let θ := bsplinePath 4 4 Θ
       let s := bsplineSpeed 4 4 4 p
       let xRaw : ℝ → State := fun t ↦
         rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot 4 θ s t)
       let uRaw : ℝ → Input := fun t ↦
         rawFlatInput (paramFlatOutputDot 4 θ s t) (paramFlatOutputDDot 4 θ s t)
       xRaw 0 ≠ P.x0 ∧ statePsi (xRaw 0) = 0 ∧ ¬ IsBicycleTrajectory 4 xRaw uRaw) := by
  let P := westwardProblem
  let Θ := westwardTheta
  let p := linearSpeedCtrl
  have hunitPi : unitDir Real.pi = !₂[-1, 0] := by rw [unitDir_def, Real.cos_pi, Real.sin_pi]
  have hpathFeas : IsPathSocpFeasible P 1 !₂[-1, 0] 4 4 Θ 4 4 0 1 := by
    refine ⟨by decide, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ Set.mem_univ _⟩
    · change (!₂[4 - ((0 : ℕ) : ℝ), 0] : Pos) = !₂[4, 0]; ext i; fin_cases i <;> norm_num
    · change (!₂[4 - ((4 : ℕ) : ℝ), 0] : Pos) = !₂[0, 0]; ext i; fin_cases i <;> norm_num
    · rw [westwardTheta_vcp1 (by decide) (by decide)]
      change (!₂[-4, 0] : Pos) = (4 : ℝ) • unitDir (statePsi (mkState 4 0 1 Real.pi))
      rw [statePsi_mkState, hunitPi]; ext i; fin_cases i <;> norm_num
    · rw [westwardTheta_vcp1 (by decide) (by decide)]
      change (!₂[-4, 0] : Pos) = (4 : ℝ) • unitDir (statePsi (mkState 0 0 1 Real.pi))
      rw [statePsi_mkState, hunitPi]; ext i; fin_cases i <;> norm_num
    · intro j hlo hhi; rw [westwardTheta_vcp1 hlo hhi, norm_pos_zero_y]; norm_num
    · refine ⟨zero_lt_one, by rw [norm_pos_zero_y]; norm_num, zero_le_one, by norm_num,
        ?_, ?_, ?_, by norm_num⟩
      · intro j hlo hhi
        rw [westwardTheta_vcp1 hlo hhi, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]
      · intro j hlo hhi; rw [westwardTheta_vcp2 hlo hhi, norm_zero]
      · rw [memSOC_iff]
        change ‖(!₂[2 * 1, 4 * Real.tan (Real.pi / 4) / 1 * 1 - 1] : Pos)‖ ≤
          4 * 1 * Real.tan (Real.pi / 4) / 1 + 1
        rw [Real.tan_pi_div_four]
        have hsq : ‖(!₂[2 * 1, 4 * 1 / 1 * 1 - 1] : Pos)‖ ^ 2 = 13 := by
          rw [norm_pos_sq]; norm_num
        nlinarith [norm_nonneg (!₂[2 * 1, 4 * 1 / 1 * 1 - 1] : Pos)]
  have hspeedFeas : IsSpeedSocpFeasible P 4 0 4 4 4 p (fun _ ↦ 1 / 4) (fun _ ↦ 0) := by
    refine ⟨by norm_num, by decide, le_rfl, by norm_num [p, linearSpeedCtrl],
      by norm_num [p, linearSpeedCtrl], ?_, ?_, ?_, ?_⟩
    · rw [linearSpeedCtrl_vcp1 (by decide) (by decide)]
      change (4 : ℝ) * (1 / 4) = stateV (mkState 4 0 1 Real.pi); rw [stateV_mkState]; norm_num
    · rw [linearSpeedCtrl_vcp1 (by decide) (by decide)]
      change (4 : ℝ) * (1 / 4) = stateV (mkState 0 0 1 Real.pi); rw [stateV_mkState]; norm_num
    · intro j hlo hhi
      rw [linearSpeedCtrl_vcp1 hlo hhi]
      change 0 ≤ (4 : ℝ) * (1 / 4) ∧ (4 : ℝ) * (1 / 4) ≤ 2; norm_num
    · refine ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
      · intro k j hlo hhi
        have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
        rw [linearSpeedCtrl_vcp1 (by omega) (by omega)]; norm_num
      · intro k j hlo hhi
        have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
        rw [linearSpeedCtrl_vcp2 (by omega) (by omega)]; norm_num
      · intro _
        rw [memSOC_iff]
        change ‖(!₂[Real.sqrt (2 * 0) * (1 / 4),
            -(4 / Real.sqrt 2) * 0 + (2 - 1) / Real.sqrt 2] : Pos)‖ ≤
          -(4 / Real.sqrt 2) * 0 + (2 + 1) / Real.sqrt 2
        have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsq : ‖(!₂[Real.sqrt (2 * 0) * (1 / 4),
            -(4 / Real.sqrt 2) * 0 + (2 - 1) / Real.sqrt 2] : Pos)‖ ^ 2 =
            (1 / Real.sqrt 2) ^ 2 := by
          rw [norm_pos_sq]; norm_num
        have hrhs : -(4 / Real.sqrt 2) * 0 + (2 + 1) / Real.sqrt 2 = 3 / Real.sqrt 2 := by ring
        rw [hrhs]
        have hle : (1 / Real.sqrt 2) ^ 2 ≤ (3 / Real.sqrt 2) ^ 2 := by
          gcongr; norm_num
        nlinarith [norm_nonneg (!₂[Real.sqrt (2 * 0) * (1 / 4),
          -(4 / Real.sqrt 2) * 0 + (2 - 1) / Real.sqrt 2] : Pos),
          div_pos (by norm_num : (0 : ℝ) < 3) hsqrt2_pos]
  refine ⟨P, Θ, p, rfl, rfl, hpathFeas, hspeedFeas, ?_⟩
  dsimp only
  set θ := bsplinePath 4 4 Θ
  set s := bsplineSpeed 4 4 4 p
  let xRaw : ℝ → State := fun t ↦
    rawFlatState (paramFlatOutput θ s t) (paramFlatOutputDot 4 θ s t)
  let uRaw : ℝ → Input := fun t ↦
    rawFlatInput (paramFlatOutputDot 4 θ s t) (paramFlatOutputDDot 4 θ s t)
  have hθ_path : IsPath θ := by
    change ContDiffOn ℝ 2 (bsplinePath 4 4 Θ) (Set.Icc 0 1)
    rw [bsplinePath_def]
    exact (BSpline.contDiffOn_clampedUniformCurve (by decide) le_rfl zero_lt_one Θ).of_le
      (by decide)
  have hs_maps : Set.MapsTo s (Set.Icc 0 4) (Set.Icc 0 1) := fun t ht ↦ by
    have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
      (d := 4) (N := 4) (r := 0) (by decide) le_rfl (by norm_num : (0 : ℝ) < 4) p
      (convex_Icc (0 : ℝ) 1) (fun j _ _ ↦ by
        rw [BSpline.vcp_zero]
        refine ⟨by change 0 ≤ (j.val : ℝ) / 4; positivity, ?_⟩
        change (j.val : ℝ) / 4 ≤ 1
        have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast (by omega : j.val ≤ 4)
        linarith) ht
    simpa [s, bsplineSpeed_def, iteratedDerivWithin_zero] using hmem
  have hs_prof : IsSpeedProfile 4 s := by
    refine ⟨?_, hs_maps⟩
    change ContDiffOn ℝ 2 (bsplineSpeed 4 4 4 p) (Set.Icc 0 4)
    rw [bsplineSpeed_def]
    exact (BSpline.contDiffOn_clampedUniformCurve (by decide) le_rfl
      (by norm_num : (0 : ℝ) < 4) p).of_le (by decide)
  have hθ'_const : ∀ u ∈ Set.Icc (0 : ℝ) 1, pathDeriv θ u = !₂[-4, 0] := fun u hu ↦ by
    have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
      (d := 4) (N := 4) (r := 1) (by decide) le_rfl zero_lt_one Θ
      (convex_singleton (!₂[-4, 0] : Pos)) (fun j hlo hhi ↦ by
        rw [Set.mem_singleton_iff, ← bsplinePathVcp_def]; exact westwardTheta_vcp1 hlo hhi) hu
    rwa [Set.mem_singleton_iff, iteratedDerivWithin_one, ← bsplinePath_def, ← pathDeriv_def] at hmem
  have hs'_const : ∀ t ∈ Set.Icc (0 : ℝ) 4, speedDeriv 4 s t = 1 / 4 := fun t ht ↦ by
    have hmem := BSpline.iteratedDerivWithin_clampedUniformCurve_mem_of_convex
      (d := 4) (N := 4) (r := 1) (by decide) le_rfl (by norm_num : (0 : ℝ) < 4) p
      (convex_singleton (1 / 4 : ℝ)) (fun j hlo hhi ↦ by
        rw [Set.mem_singleton_iff, ← bsplineSpeedVcp_def]; exact linearSpeedCtrl_vcp1 hlo hhi) ht
    rwa [Set.mem_singleton_iff, iteratedDerivWithin_one, ← bsplineSpeed_def,
      ← speedDeriv_def] at hmem
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
  have hydot0 : paramFlatOutputDot 4 θ s 0 = !₂[-1, 0] := by
    rw [paramFlatOutputDot_def, hs'_const 0 h0_mem, hθ'_const (s 0) (hs_maps h0_mem)]
    ext i; fin_cases i <;> norm_num
  have hpsi0 : statePsi (xRaw 0) = 0 := by
    dsimp [xRaw]; rw [rawFlatState_def, statePsi_mkState, hydot0]; norm_num
  have hv0 : stateV (xRaw 0) = 1 := by
    dsimp [xRaw]; rw [rawFlatState_def, stateV_mkState, hydot0, norm_pos_zero_y]; norm_num
  refine ⟨?_, hpsi0, ?_⟩
  · intro heq
    have hpsi_eq := congrArg statePsi heq
    rw [hpsi0] at hpsi_eq
    change (0 : ℝ) = statePsi (mkState 4 0 1 Real.pi) at hpsi_eq
    rw [statePsi_mkState] at hpsi_eq
    exact Real.pi_ne_zero hpsi_eq.symm
  · intro htraj
    have hd_traj : HasDerivWithinAt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ xRaw)
        (bicycleRhs (xRaw 0) (uRaw 0) 0) (Set.Icc 0 4) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivWithinAt 0
        (htraj 0 h0_mem)
    have hd_flat : HasDerivWithinAt
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ paramFlatOutput θ s)
        (paramFlatOutputDot 4 θ s 0 0) (Set.Icc 0 4) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0
        (hasDerivWithinAt_paramFlatOutput hθ_path hs_prof h0_mem)
    have hfun_eq : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ xRaw) =
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ paramFlatOutput θ s) := by ext τ; rfl
    rw [hfun_eq] at hd_traj
    have heq_deriv : bicycleRhs (xRaw 0) (uRaw 0) 0 = paramFlatOutputDot 4 θ s 0 0 := by
      have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 4) 0 h0_mem
      exact (hd_traj.derivWithin hu).symm.trans (hd_flat.derivWithin hu)
    have hlhs : bicycleRhs (xRaw 0) (uRaw 0) 0 = 1 := by
      change stateV (xRaw 0) * Real.cos (statePsi (xRaw 0)) + 0 = 1
      rw [hv0, hpsi0, Real.cos_zero]; ring
    have hrhs : paramFlatOutputDot 4 θ s 0 0 = -1 := by rw [hydot0]; norm_num
    linarith

/-! ### 5. `(TIME-SOCP)` Segment Duration Formula -/

/-- Counterexample for the printed `(TIME-SOCP)` segment duration formula (`main.tex:810`):
On a decelerating segment with $\Delta s = 1$, $b_{i-1} = 4$, $b_i = 1$, and constant acceleration
$a_i = -3/2$ satisfying $2 \Delta s\, a_i = b_i - b_{i-1}$, the exact segment duration
`timeSocpSegmentDuration 1 4 1` equals $2/3$, whereas the printed formula
$(\sqrt{b_i} + \sqrt{b_{i-1}}) / a_i$ evaluates to $-2 < 0$. -/
theorem erratum4_timeSocp_duration_formula :
    2 * (1 : ℝ) * (-(3 / 2 : ℝ)) = (1 : ℝ) - 4 ∧
    timeSocpSegmentDuration 1 4 1 = 2 / 3 ∧
    (Real.sqrt 1 + Real.sqrt 4) / (-(3 / 2 : ℝ)) = -2 ∧
    (Real.sqrt 1 + Real.sqrt 4) / (-(3 / 2 : ℝ)) ≠ timeSocpSegmentDuration 1 4 1 := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [timeSocpSegmentDuration_def, Real.sqrt_one, hsqrt4]; norm_num
  · rw [Real.sqrt_one, hsqrt4]; norm_num
  · rw [timeSocpSegmentDuration_def, Real.sqrt_one, hsqrt4]; norm_num

end Papers.arxiv_2204_08980
