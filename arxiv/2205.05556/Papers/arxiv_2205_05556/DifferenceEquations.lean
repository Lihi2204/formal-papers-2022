module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.Defs

/-!
# Difference Equations: Semilinear Growth Estimates and Darbo Calculus

Formalization of Section 2 of `arXiv:2205.05556v1` (*Forward and Pullback Dynamics of Nonautonomous
Integrodifference Equations: Basic Constructions*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_05556.isForwardSolution_genSol`,
  `Papers.arxiv_2205_05556.eq_genSol_of_isForwardSolution`,
  `Papers.arxiv_2205_05556.existsUnique_forwardSolution`: existence and uniqueness of forward
  solutions via the general solution `genSol`.
* `Papers.arxiv_2205_05556.linTransition`,
  `Papers.arxiv_2205_05556.linTransition_comp`,
  `Papers.arxiv_2205_05556.genSol_semilinear_voc`,
  `Papers.arxiv_2205_05556.norm_genSol_semilinear_le`,
  `Papers.arxiv_2205_05556.norm_genSol_linearGrowth_le`: linear transition operators, variation
  of constants, and discrete Grönwall growth estimates for semilinear equations.
* `Papers.arxiv_2205_05556.hasDarboWith_darboConst`,
  `Papers.arxiv_2205_05556.HasDarboWith.lipschitzOnWith`,
  `Papers.arxiv_2205_05556.IsCompletelyContinuousOn.darboConst_eq_zero`,
  `Papers.arxiv_2205_05556.HasDarboWith.comp`,
  `Papers.arxiv_2205_05556.HasDarboWith.add_completelyContinuous`,
  `Papers.arxiv_2205_05556.hasDarboWith_genSol_additive`,
  `Papers.arxiv_2205_05556.darboConst_genSol_additive_le`: Darbo constant calculus and additive
  decomposition estimates for the general solution.

## Source correspondence

* `ForwardPullbackDynamics.tex`:
  * Section 2 (`sec2`, L185–220): uniqueness of `IsForwardSolution` via
    `genSol`.
  * Section 2.1 (L223–322): `linTransition`, variation of constants,
    `norm_genSol_semilinear_le` (Lemma 2.1, ), `norm_genSol_linearGrowth_le`
    (Remark 2.2).
  * Section 2.2 (L324–351): Darbo calculus and `darboConst_genSol_additive_le` (Lemma 2.3,
    ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal Pointwise

private lemma int_Ico_succ_top {a b : ℤ} (h : a ≤ b) :
    Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

private lemma int_sum_Ico_succ_top {M : Type*} [AddCommMonoid M] {a b : ℤ} (h : a ≤ b)
    (f : ℤ → M) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  rw [int_Ico_succ_top h, Finset.sum_insert (by simp), add_comm]

private lemma int_prod_Ico_succ_top {M : Type*} [CommMonoid M] {a b : ℤ} (h : a ≤ b)
    (f : ℤ → M) :
    ∏ k ∈ Finset.Ico a (b + 1), f k = (∏ k ∈ Finset.Ico a b, f k) * f b := by
  rw [int_Ico_succ_top h, Finset.prod_insert (by simp), mul_comm]

/-! ### Uniqueness of forward solutions -/

section ForwardSolutionUniqueness

variable {X : Type*}

/-- Under the invariance condition `MapsTo (F t) (U t) (U (t + 1))` on `stepSet I`, the general
solution `fun t ↦ genSol F t τ u` is a forward solution starting at `(τ, u)`. -/
theorem isForwardSolution_genSol {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {τ : ℤ}
    (hτ : τ ∈ I) {u : X} (hu : u ∈ U τ) :
    IsForwardSolution I U F τ (fun t ↦ genSol F t τ u) := by
  rw [isForwardSolution_iff]
  exact ⟨fun _ ht hle ↦ genSol_mem hI hMaps hτ ht hle hu,
    fun _ _ hle ↦ genSol_succ_of_le F hle u⟩

/-- Any forward solution `φ` starting at `τ ∈ I` agrees with `genSol F t τ (φ τ)` for all
`t ∈ I` with `τ ≤ t`. -/
theorem eq_genSol_of_isForwardSolution {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} {τ : ℤ} {φ : ℤ → X} (hφ : IsForwardSolution I U F τ φ) (hτ : τ ∈ I)
    {t : ℤ} (ht : t ∈ I) (hle : τ ≤ t) :
    φ t = genSol F t τ (φ τ) := by
  have hφ' := isForwardSolution_iff.mp hφ
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    have hsucc : τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    rw [hsucc, hφ'.2 _ hstep (by omega), genSol_succ_of_le F (by omega), ih hnI (by omega)]

/-- On `{t ∈ I | τ ≤ t}`, any forward solution `φ` with `φ τ = u` equals
`fun t ↦ genSol F t τ u`. -/
theorem eqOn_genSol_of_isForwardSolution {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} {τ : ℤ} {φ : ℤ → X} (hφ : IsForwardSolution I U F τ φ) (hτ : τ ∈ I)
    {u : X} (hu : φ τ = u) :
    EqOn φ (fun t ↦ genSol F t τ u) {t ∈ I | τ ≤ t} := by
  intro t ht
  rw [← hu]
  exact eq_genSol_of_isForwardSolution hI hφ hτ ht.1 ht.2

/-- Two forward solutions starting from the same initial state at `τ ∈ I` coincide on
`{t ∈ I | τ ≤ t}`. -/
theorem isForwardSolution_unique {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} {τ : ℤ} {φ₁ φ₂ : ℤ → X} (hφ₁ : IsForwardSolution I U F τ φ₁)
    (hφ₂ : IsForwardSolution I U F τ φ₂) (hτ : τ ∈ I) (hinit : φ₁ τ = φ₂ τ) :
    EqOn φ₁ φ₂ {t ∈ I | τ ≤ t} := by
  intro t ht
  rw [eq_genSol_of_isForwardSolution hI hφ₁ hτ ht.1 ht.2,
    eq_genSol_of_isForwardSolution hI hφ₂ hτ ht.1 ht.2, hinit]

/-- Existence and forward uniqueness of solutions starting at `(τ, u)` (`τ ∈ I`, `u ∈ U τ`). -/
theorem existsUnique_forwardSolution {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {τ : ℤ}
    (hτ : τ ∈ I) {u : X} (hu : u ∈ U τ) :
    ∃ φ : ℤ → X, IsForwardSolution I U F τ φ ∧ φ τ = u ∧
      ∀ ψ : ℤ → X, IsForwardSolution I U F τ ψ → ψ τ = u → EqOn ψ φ {t ∈ I | τ ≤ t} :=
  ⟨fun t ↦ genSol F t τ u, isForwardSolution_genSol hI hMaps hτ hu, genSol_self F τ u,
    fun _ hψ hψτ ↦ eqOn_genSol_of_isForwardSolution hI hψ hτ hψτ⟩

end ForwardSolutionUniqueness

/-! ### Semilinear difference equations -/

section Semilinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Auxiliary `ℕ`-step linear transition operator from initial time `τ : ℤ`. -/
def linTransitionSteps (L : ℤ → X →L[ℝ] X) (τ : ℤ) : ℕ → X →L[ℝ] X
  | 0 => ContinuousLinearMap.id ℝ X
  | n + 1 => (L (τ + n)).comp (linTransitionSteps L τ n)

@[simp]
lemma linTransitionSteps_zero (L : ℤ → X →L[ℝ] X) (τ : ℤ) :
    linTransitionSteps L τ 0 = ContinuousLinearMap.id ℝ X := by rfl

@[simp]
lemma linTransitionSteps_succ (L : ℤ → X →L[ℝ] X) (τ : ℤ) (n : ℕ) :
    linTransitionSteps L τ (n + 1) = (L (τ + n)).comp (linTransitionSteps L τ n) := by rfl

lemma linTransitionSteps_add (L : ℤ → X →L[ℝ] X) (τ : ℤ) (m n : ℕ) :
    linTransitionSteps L τ (m + n) =
      (linTransitionSteps L (τ + m) n).comp (linTransitionSteps L τ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, linTransitionSteps_succ, linTransitionSteps_succ, ih,
      ContinuousLinearMap.comp_assoc]
    congr 2
    push_cast
    ring

/-- Linear transition operator `Φ(t, τ)` for `u_{t+1} = L_t u_t`, defined as
`L (t - 1) ∘L ⋯ ∘L L τ` when `τ < t` and `ContinuousLinearMap.id ℝ X` when `t ≤ τ`. -/
def linTransition (L : ℤ → X →L[ℝ] X) (t τ : ℤ) : X →L[ℝ] X :=
  if τ ≤ t then linTransitionSteps L τ (t - τ).toNat else ContinuousLinearMap.id ℝ X

lemma linTransition_def (L : ℤ → X →L[ℝ] X) (t τ : ℤ) :
    linTransition L t τ =
      if τ ≤ t then linTransitionSteps L τ (t - τ).toNat else ContinuousLinearMap.id ℝ X := by
  rfl

@[simp]
lemma linTransition_self (L : ℤ → X →L[ℝ] X) (τ : ℤ) :
    linTransition L τ τ = ContinuousLinearMap.id ℝ X := by
  simp [linTransition]

lemma linTransition_of_le (L : ℤ → X →L[ℝ] X) {t τ : ℤ} (h : t ≤ τ) :
    linTransition L t τ = ContinuousLinearMap.id ℝ X := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact linTransition_self L t
  · have hn : ¬ τ ≤ t := not_le.mpr hlt
    simp [linTransition, hn]

@[simp]
lemma linTransition_add_nat (L : ℤ → X →L[ℝ] X) (τ : ℤ) (n : ℕ) :
    linTransition L (τ + n) τ = linTransitionSteps L τ n := by
  have hle : τ ≤ τ + n := by omega
  simp [linTransition, hle]

lemma linTransition_succ_of_le (L : ℤ → X →L[ℝ] X) {t τ : ℤ} (h : τ ≤ t) :
    linTransition L (t + 1) τ = (L t).comp (linTransition L t τ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  rw [show τ + (n : ℤ) + 1 = τ + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    linTransition_add_nat, linTransition_add_nat, linTransitionSteps_succ]

@[simp]
lemma linTransition_add_one_left (L : ℤ → X →L[ℝ] X) (t : ℤ) :
    linTransition L (t + 1) t = L t := by
  rw [linTransition_succ_of_le L le_rfl, linTransition_self, ContinuousLinearMap.comp_id]

/-- Cocycle property `Φ(t, s) ∘ Φ(s, τ) = Φ(t, τ)` for `τ ≤ s ≤ t`. -/
theorem linTransition_comp (L : ℤ → X →L[ℝ] X) {τ s t : ℤ} (hτs : τ ≤ s) (hst : s ≤ t) :
    (linTransition L t s).comp (linTransition L s τ) = linTransition L t τ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = τ + m := ⟨(s - τ).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (τ + m) + n := ⟨(t - (τ + m)).toNat, by omega⟩
  rw [linTransition_add_nat, linTransition_add_nat, ← linTransitionSteps_add,
    show τ + (m : ℤ) + (n : ℤ) = τ + ((m + n : ℕ) : ℤ) by push_cast; ring,
    linTransition_add_nat]

lemma linTransition_comp_apply (L : ℤ → X →L[ℝ] X) {τ s t : ℤ} (hτs : τ ≤ s) (hst : s ≤ t)
    (u : X) :
    linTransition L t s (linTransition L s τ u) = linTransition L t τ u :=
  DFunLike.congr_fun (linTransition_comp L hτs hst) u

lemma linTransition_apply_eq_genSol (L : ℤ → X →L[ℝ] X) (t τ : ℤ) (u : X) :
    linTransition L t τ u = genSol (fun s x ↦ L s x) t τ u := by
  by_cases h : τ ≤ t
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by push_cast; ring,
        linTransition_succ_of_le L (by omega), ContinuousLinearMap.comp_apply,
        genSol_succ_of_le _ (by omega), ih (by omega)]
  · rw [linTransition_of_le L (not_le.mp h).le, ContinuousLinearMap.id_apply,
      genSol_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

/-- Variation of constants formula on invariant domains `U` over a discrete interval `I`. -/
theorem genSol_semilinear_voc_on {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = L t u + N t u)
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) {u : X} (hu : u ∈ U τ) :
    genSol F t τ u =
      linTransition L t τ u +
        ∑ s ∈ Finset.Ico τ t, linTransition L t (s + 1) (N s (genSol F s τ u)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    have hmem : genSol F (τ + (n : ℤ)) τ u ∈ U (τ + (n : ℤ)) :=
      genSol_mem hI hMaps hτ hnI (by omega) hu
    have hsucc : τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    rw [hsucc, genSol_succ_of_le F (by omega), hSemilin _ hstep _ hmem]
    nth_rw 1 [ih hnI (by omega)]
    rw [map_add, map_sum, int_sum_Ico_succ_top (a := τ) (b := τ + (n : ℤ)) (by omega)
      (fun s ↦ linTransition L (τ + (n : ℤ) + 1) (s + 1) (N s (genSol F s τ u))),
      linTransition_self, ContinuousLinearMap.id_apply,
      ← ContinuousLinearMap.comp_apply (L (τ + (n : ℤ))) (linTransition L (τ + (n : ℤ)) τ),
      ← linTransition_succ_of_le L (by omega)]
    have hsum :
        ∑ s ∈ Finset.Ico τ (τ + (n : ℤ)),
          L (τ + (n : ℤ)) (linTransition L (τ + (n : ℤ)) (s + 1) (N s (genSol F s τ u))) =
        ∑ s ∈ Finset.Ico τ (τ + (n : ℤ)),
          linTransition L (τ + (n : ℤ) + 1) (s + 1) (N s (genSol F s τ u)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      rw [← ContinuousLinearMap.comp_apply, ← linTransition_succ_of_le L (by omega)]
    rw [hsum]
    abel

/-- Global variation of constants formula for semilinear equations `F t u = L t u + N t u`. -/
theorem genSol_semilinear_voc {F : ℤ → X → X} (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hSemilin : ∀ t u, F t u = L t u + N t u) {τ t : ℤ} (hle : τ ≤ t) (u : X) :
    genSol F t τ u =
      linTransition L t τ u +
        ∑ s ∈ Finset.Ico τ t, linTransition L t (s + 1) (N s (genSol F s τ u)) :=
  genSol_semilinear_voc_on (U := fun _ ↦ Set.univ) isDiscreteInterval_univ L N
    (fun _ _ _ _ ↦ trivial) (fun t _ u _ ↦ hSemilin t u) trivial trivial hle trivial

private def scalarMajorant (α a b : ℤ → ℝ) (K c₀ : ℝ) (τ : ℤ) : ℕ → ℝ
  | 0 => K * c₀
  | n + 1 => (α (τ + n) + K * a (τ + n)) * scalarMajorant α a b K c₀ τ n + K * b (τ + n)

private lemma scalarMajorant_eq_closed (α a b : ℤ → ℝ) (K c₀ : ℝ) (τ : ℤ) (n : ℕ) :
    scalarMajorant α a b K c₀ τ n =
      K * c₀ * (∏ r ∈ Finset.Ico τ (τ + n), (α r + K * a r)) +
        K * ∑ s ∈ Finset.Ico τ (τ + n),
          b s * ∏ r ∈ Finset.Ico (s + 1) (τ + n), (α r + K * a r) := by
  induction n with
  | zero => simp [scalarMajorant]
  | succ n ih =>
    have hsucc : τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    rw [scalarMajorant, ih, hsucc]
    set t : ℤ := τ + (n : ℤ)
    have hp1 : (α t + K * a t) * ∏ r ∈ Finset.Ico τ t, (α r + K * a r) =
        ∏ r ∈ Finset.Ico τ (t + 1), (α r + K * a r) := by
      rw [int_prod_Ico_succ_top (by omega), mul_comm]
    have hsum1 : (α t + K * a t) *
          ∑ s ∈ Finset.Ico τ t, b s * ∏ r ∈ Finset.Ico (s + 1) t, (α r + K * a r) =
        ∑ s ∈ Finset.Ico τ t, b s * ∏ r ∈ Finset.Ico (s + 1) (t + 1), (α r + K * a r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs; rw [int_prod_Ico_succ_top (by omega)]; ring
    have hsum2 : ∑ s ∈ Finset.Ico τ (t + 1),
          b s * ∏ r ∈ Finset.Ico (s + 1) (t + 1), (α r + K * a r) =
        (∑ s ∈ Finset.Ico τ t, b s * ∏ r ∈ Finset.Ico (s + 1) (t + 1), (α r + K * a r)) +
          b t := by
      rw [int_sum_Ico_succ_top (by omega)]; simp
    linear_combination K * c₀ * hp1 + K * hsum1 - K * hsum2

private lemma scalarMajorant_eq_voc (α a b : ℤ → ℝ) (K c₀ : ℝ) (τ : ℤ) (n : ℕ) :
    scalarMajorant α a b K c₀ τ n =
      K * c₀ * (∏ r ∈ Finset.Ico τ (τ + n), α r) +
        K * ∑ s ∈ Finset.Ico τ (τ + n),
          (∏ r ∈ Finset.Ico (s + 1) (τ + n), α r) *
            (b s + a s * scalarMajorant α a b K c₀ τ (s - τ).toNat) := by
  induction n with
  | zero => simp [scalarMajorant]
  | succ n ih =>
    have hsucc : τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    rw [scalarMajorant, hsucc]
    set t : ℤ := τ + (n : ℤ)
    have hp1 : α t * ∏ r ∈ Finset.Ico τ t, α r = ∏ r ∈ Finset.Ico τ (t + 1), α r := by
      rw [int_prod_Ico_succ_top (by omega), mul_comm]
    have hsum1 : α t * ∑ s ∈ Finset.Ico τ t,
          (∏ r ∈ Finset.Ico (s + 1) t, α r) *
            (b s + a s * scalarMajorant α a b K c₀ τ (s - τ).toNat) =
        ∑ s ∈ Finset.Ico τ t, (∏ r ∈ Finset.Ico (s + 1) (t + 1), α r) *
          (b s + a s * scalarMajorant α a b K c₀ τ (s - τ).toNat) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs; rw [int_prod_Ico_succ_top (by omega)]; ring
    have hsum2 : ∑ s ∈ Finset.Ico τ (t + 1), (∏ r ∈ Finset.Ico (s + 1) (t + 1), α r) *
          (b s + a s * scalarMajorant α a b K c₀ τ (s - τ).toNat) =
        (∑ s ∈ Finset.Ico τ t, (∏ r ∈ Finset.Ico (s + 1) (t + 1), α r) *
          (b s + a s * scalarMajorant α a b K c₀ τ (s - τ).toNat)) +
          (b t + a t * scalarMajorant α a b K c₀ τ n) := by
      rw [int_sum_Ico_succ_top (by omega), show (t - τ).toNat = n by simp [t]]; simp
    linear_combination α t * ih + K * c₀ * hp1 + K * hsum1 - K * hsum2

/-- Discrete Grönwall growth estimate for semilinear difference equations `F t = L t + N t`. -/
theorem norm_genSol_semilinear_le {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F : ℤ → X → X} (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = L t u + N t u)
    {α a b : ℤ → ℝ} {K : ℝ} (hα : ∀ t, 0 ≤ α t) (hK : 1 ≤ K)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ r ∈ Finset.Ico s t, α r)
    (ha : ∀ t, 0 ≤ a t) (hN : ∀ t ∈ stepSet I, ∀ u ∈ U t, ‖N t u‖ ≤ b t + a t * ‖u‖)
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) {u : X} (hu : u ∈ U τ) :
    ‖genSol F t τ u‖ ≤
      K * ‖u‖ * (∏ r ∈ Finset.Ico τ t, (α r + K * a r)) +
        K * ∑ s ∈ Finset.Ico τ t, b s * ∏ r ∈ Finset.Ico (s + 1) t, (α r + K * a r) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  rw [← scalarMajorant_eq_closed α a b K ‖u‖ τ n]
  clear hle
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set t : ℤ := τ + (n : ℤ)
    have hK0 : 0 ≤ K := le_trans zero_le_one hK
    have hvoc := genSol_semilinear_voc_on hI L N hMaps hSemilin hτ ht (by omega) hu
    have hnorm1 : ‖linTransition L t τ u‖ ≤ K * ‖u‖ * ∏ r ∈ Finset.Ico τ t, α r :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (hLin τ hτ t ht (by omega)) (norm_nonneg u)).trans_eq
          (by ring))
    have hnorm2 : ∑ s ∈ Finset.Ico τ t, ‖linTransition L t (s + 1) (N s (genSol F s τ u))‖ ≤
        K * ∑ s ∈ Finset.Ico τ t, (∏ r ∈ Finset.Ico (s + 1) t, α r) *
          (b s + a s * scalarMajorant α a b K ‖u‖ τ (s - τ).toNat) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      have hsI : s ∈ I := hI.mem_of_le_of_le hτ ht hs.1 hs.2.le
      have hs1I : s + 1 ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
      have hs_eq : τ + ((s - τ).toNat : ℤ) = s := by omega
      have hih : ‖genSol F s τ u‖ ≤ scalarMajorant α a b K ‖u‖ τ (s - τ).toNat := by
        have hih0 := ih (s - τ).toNat (by omega) (by rwa [hs_eq])
        rwa [hs_eq] at hih0
      have hN_le : ‖N s (genSol F s τ u)‖ ≤
          b s + a s * scalarMajorant α a b K ‖u‖ τ (s - τ).toNat :=
        (hN s (mem_stepSet_iff.mpr ⟨hsI, hs1I⟩) _
          (genSol_mem hI hMaps hτ hsI hs.1 hu)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hih (ha s)) _)
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hLin (s + 1) hs1I t ht (by omega)) hN_le (norm_nonneg _)
        (mul_nonneg hK0 (Finset.prod_nonneg fun r _ ↦ hα r)))).trans_eq (by ring)
    have htri : ‖genSol F t τ u‖ ≤ ‖linTransition L t τ u‖ +
        ∑ s ∈ Finset.Ico τ t, ‖linTransition L t (s + 1) (N s (genSol F s τ u))‖ := by
      rw [hvoc]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    exact (htri.trans (add_le_add hnorm1 hnorm2)).trans_eq
      (scalarMajorant_eq_voc α a b K ‖u‖ τ n).symm

/-- Linear-growth estimate for `u_{t+1} = N_t(u_t)`, specializing the semilinear bound to
`L = 0`, `K = 1`, and `α = 0`. -/
theorem norm_genSol_linearGrowth_le {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {N : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (N t) (U t) (U (t + 1)))
    {a b : ℤ → ℝ} (ha : ∀ t, 0 ≤ a t)
    (hN : ∀ t ∈ stepSet I, ∀ u ∈ U t, ‖N t u‖ ≤ b t + a t * ‖u‖)
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) {u : X} (hu : u ∈ U τ) :
    ‖genSol N t τ u‖ ≤
      ‖u‖ * (∏ r ∈ Finset.Ico τ t, a r) +
        ∑ s ∈ Finset.Ico τ t, b s * ∏ r ∈ Finset.Ico (s + 1) t, a r := by
  have hLin0 : ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      ‖linTransition (fun _ ↦ (0 : X →L[ℝ] X)) t s‖ ≤ 1 * ∏ r ∈ Finset.Ico s t, (0 : ℝ) := by
    intro s _ t _ hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp [ContinuousLinearMap.norm_id_le]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + ((n + 1 : ℕ) : ℤ) := ⟨(t - s - 1).toNat, by omega⟩
      have h0 : ∏ r ∈ Finset.Ico s (s + ((n + 1 : ℕ) : ℤ)), (0 : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) rfl
      rw [linTransition_add_nat, linTransitionSteps_succ, ContinuousLinearMap.zero_comp,
        norm_zero, one_mul, h0]
  simpa using norm_genSol_semilinear_le hI (fun _ ↦ (0 : X →L[ℝ] X)) N hMaps
    (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl) le_rfl hLin0 ha hN hτ ht hle hu

end Semilinear

/-! ### Darbo calculus and additive difference equations -/

section DarboCalculus

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Monotonicity of `HasDarboWith` in the contraction constant. -/
theorem HasDarboWith.mono_const {F : X → X} {D : Set X} {k₁ k₂ : ℝ} (hF : HasDarboWith F D k₁)
    (hk : k₁ ≤ k₂) : HasDarboWith F D k₂ := by
  have hF' := hasDarboWith_iff.mp hF
  rw [hasDarboWith_iff]
  exact ⟨hF'.1, hF'.2.1.trans hk, fun B hBD hB ↦
    (hF'.2.2 B hBD hB).trans
      (mul_le_mul_of_nonneg_right hk (Metric.kuratowskiMeasure_nonneg B))⟩

/-- Congruence of `HasDarboWith` on a domain `D`. -/
theorem HasDarboWith.congrOn {F₁ F₂ : X → X} {D : Set X} {k : ℝ} (hF : HasDarboWith F₁ D k)
    (hEq : EqOn F₁ F₂ D) : HasDarboWith F₂ D k := by
  have hF' := hasDarboWith_iff.mp hF
  have hMb := mapsBoundedOn_iff.mp hF'.1
  have himg : ∀ B ⊆ D, F₂ '' B = F₁ '' B := fun B hBD ↦
    EqOn.image_eq (hEq.symm.mono hBD)
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  exact ⟨fun B hBD hB ↦ by rw [himg B hBD]; exact hMb B hBD hB, hF'.2.1,
    fun B hBD hB ↦ by rw [himg B hBD]; exact hF'.2.2 B hBD hB⟩

/-- Every valid Darbo constant upper bounds `darboConst`. -/
theorem darboConst_le_of_hasDarboWith {F : X → X} {D : Set X} {k : ℝ}
    (h : HasDarboWith F D k) : darboConst F D ≤ k := by
  rw [darboConst_def]
  exact csInf_le ⟨0, fun _ hk ↦ (hasDarboWith_iff.mp hk).2.1⟩ h

/-- If `F` satisfies the Darbo condition on `D`, then `darboConst F D` itself is a valid Darbo
constant on `D`. -/
theorem hasDarboWith_darboConst {F : X → X} {D : Set X} (h : HasDarboCondition F D) :
    HasDarboWith F D (darboConst F D) := by
  rcases hasDarboCondition_iff.mp h with ⟨k₀, hk₀⟩
  have hk₀' := hasDarboWith_iff.mp hk₀
  rw [hasDarboWith_iff]
  refine ⟨hk₀'.1, darboConst_nonneg F D, fun B hBD hB ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.kuratowskiMeasure_nonneg B) with h0 | hpos
  · have hle0 : Metric.kuratowskiMeasure (F '' B) ≤ 0 := by
      simpa [← h0] using hk₀'.2.2 B hBD hB
    have heq0 : Metric.kuratowskiMeasure (F '' B) = 0 :=
      le_antisymm hle0 (Metric.kuratowskiMeasure_nonneg _)
    simp [← h0, heq0]
  · rw [← div_le_iff₀ hpos, darboConst_def]
    refine le_csInf ⟨k₀, hk₀⟩ fun k hk ↦ ?_
    exact (div_le_iff₀ hpos).mpr ((hasDarboWith_iff.mp hk).2.2 B hBD hB)

/-- The identity map has Darbo constant at most `1` on any set `D`. -/
theorem hasDarboWith_id (D : Set X) : HasDarboWith id D 1 := by
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  exact ⟨fun _ _ hB ↦ by simpa using hB, zero_le_one, fun _ _ _ ↦ by simp⟩

/-- `darboConst id D ≤ 1` for every set `D ⊆ X`. -/
theorem darboConst_id_le_one (D : Set X) : darboConst id D ≤ 1 :=
  darboConst_le_of_hasDarboWith (hasDarboWith_id D)

private lemma eKuratowskiMeasure_preimage_subtype_le (D B : Set X) :
    Metric.eKuratowskiMeasure ((Subtype.val : D → X) ⁻¹' B) ≤ Metric.eKuratowskiMeasure B := by
  refine le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_
  rcases Metric.hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  refine Metric.eKuratowskiMeasure_le_of_hasDiamCover
    (Metric.hasDiamCover_iff.mpr ⟨fun i ↦ (Subtype.val : D → X) ⁻¹' U i, ?_, fun i ↦ ?_⟩)
  · intro x hx
    rcases mem_iUnion.mp (hU hx) with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
  · have hbd : IsBounded (U i) := (hd i).1
    rw [Metric.isBounded_iff] at hbd
    rcases hbd with ⟨C, hC⟩
    have hbdd : IsBounded ((Subtype.val : D → X) ⁻¹' U i) :=
      Metric.isBounded_iff.mpr ⟨C, fun x hx y hy ↦ hC hx hy⟩
    refine ⟨hbdd, Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg r) fun x hx y hy ↦ ?_⟩
    exact (Metric.dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2

/-- Any `C`-Lipschitz map on `D` satisfies `HasDarboWith F D C`. -/
theorem HasDarboWith.lipschitzOnWith {C : ℝ≥0} {F : X → X} {D : Set X}
    (hF : LipschitzOnWith C F D) : HasDarboWith F D C := by
  have hLip : LipschitzWith C (D.domRestrict F) := hF.to_restrict
  have himg_eq : ∀ B ⊆ D, F '' B = (D.domRestrict F) '' ((Subtype.val : D → X) ⁻¹' B) := by
    intro B hBD
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hBD hx⟩, hx, rfl⟩
    · rintro ⟨⟨x, hxD⟩, hxB, rfl⟩
      exact ⟨x, hxB, rfl⟩
  have hekur : ∀ B ⊆ D, IsBounded B →
      Metric.eKuratowskiMeasure (F '' B) ≤ (C : ℝ≥0∞) * Metric.eKuratowskiMeasure B := by
    intro B hBD _
    rw [himg_eq B hBD]
    exact (hLip.eKuratowskiMeasure_image_le _).trans
      (mul_le_mul_of_nonneg_left (eKuratowskiMeasure_preimage_subtype_le D B) zero_le)
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  refine ⟨fun B hBD hB ↦ ?_, C.coe_nonneg, fun B hBD hB ↦ ?_⟩
  · refine Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mp ?_
    exact (hekur B hBD hB).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB))
  · have hB' : IsBounded ((Subtype.val : D → X) ⁻¹' B) :=
      Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mp
        ((eKuratowskiMeasure_preimage_subtype_le D B).trans_lt
          (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB))
    have hkur' :
        Metric.kuratowskiMeasure ((Subtype.val : D → X) ⁻¹' B) ≤ Metric.kuratowskiMeasure B :=
      ENNReal.toReal_mono (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB).ne
        (eKuratowskiMeasure_preimage_subtype_le D B)
    rw [himg_eq B hBD]
    exact (hLip.kuratowskiMeasure_image_le hB').trans
      (mul_le_mul_of_nonneg_left hkur' C.coe_nonneg)

/-- `darboConst F D ≤ C` whenever `LipschitzOnWith C F D`. -/
theorem darboConst_le_of_lipschitzOnWith {C : ℝ≥0} {F : X → X} {D : Set X}
    (hF : LipschitzOnWith C F D) : darboConst F D ≤ C :=
  darboConst_le_of_hasDarboWith (HasDarboWith.lipschitzOnWith hF)

/-- Every completely continuous mapping on `D` has Darbo constant `0`. -/
theorem IsCompletelyContinuousOn.darboConst_eq_zero {K : X → X} {D : Set X}
    (hK : IsCompletelyContinuousOn K D) : darboConst K D = 0 :=
  le_antisymm (darboConst_le_of_hasDarboWith (isCompletelyContinuousOn_iff.mp hK).2)
    (darboConst_nonneg K D)

/-- Composition of `HasDarboWith` mappings: if `HasDarboWith F D₂ k₂`, `HasDarboWith G D₁ k₁`,
and `MapsTo G D₁ D₂`, then `HasDarboWith (F ∘ G) D₁ (k₂ * k₁)`. -/
theorem HasDarboWith.comp {F G : X → X} {D₁ D₂ : Set X} {k₁ k₂ : ℝ}
    (hF : HasDarboWith F D₂ k₂) (hG : HasDarboWith G D₁ k₁) (hMaps : MapsTo G D₁ D₂) :
    HasDarboWith (F ∘ G) D₁ (k₂ * k₁) := by
  have hF' := hasDarboWith_iff.mp hF
  have hG' := hasDarboWith_iff.mp hG
  have hFMb := mapsBoundedOn_iff.mp hF'.1
  have hGMb := mapsBoundedOn_iff.mp hG'.1
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  refine ⟨fun B hBD hB ↦ ?_, mul_nonneg hF'.2.1 hG'.2.1, fun B hBD hB ↦ ?_⟩
  · rw [Set.image_comp]
    exact hFMb (G '' B) (image_subset_iff.mpr fun x hx ↦ hMaps (hBD hx)) (hGMb B hBD hB)
  · rw [Set.image_comp]
    have h1 := hF'.2.2 (G '' B) (image_subset_iff.mpr fun x hx ↦ hMaps (hBD hx)) (hGMb B hBD hB)
    have h2 := mul_le_mul_of_nonneg_left (hG'.2.2 B hBD hB) hF'.2.1
    exact (h1.trans h2).trans_eq (mul_assoc _ _ _).symm

/-- `HasDarboWith` for a composition in terms of `darboConst`. -/
theorem hasDarboWith_comp_darboConst {F G : X → X} {D₁ D₂ : Set X} (hMaps : MapsTo G D₁ D₂)
    (hG : HasDarboCondition G D₁) (hF : HasDarboCondition F D₂) :
    HasDarboWith (F ∘ G) D₁ (darboConst F D₂ * darboConst G D₁) :=
  (hasDarboWith_darboConst hF).comp (hasDarboWith_darboConst hG) hMaps

/-- Submultiplicativity of the Darbo constant under composition:
`darboConst (F ∘ G) D₁ ≤ darboConst F D₂ * darboConst G D₁`. -/
theorem darboConst_comp_le {F G : X → X} {D₁ D₂ : Set X} (hMaps : MapsTo G D₁ D₂)
    (hG : HasDarboCondition G D₁) (hF : HasDarboCondition F D₂) :
    darboConst (F ∘ G) D₁ ≤ darboConst F D₂ * darboConst G D₁ :=
  darboConst_le_of_hasDarboWith (hasDarboWith_comp_darboConst hMaps hG hF)

end PseudoMetric

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Pointwise sum of `HasDarboWith` mappings on `D` satisfies `HasDarboWith` with the sum of
constants. -/
theorem HasDarboWith.add {G K : X → X} {D : Set X} {k₁ k₂ : ℝ} (hG : HasDarboWith G D k₁)
    (hK : HasDarboWith K D k₂) : HasDarboWith (fun u ↦ G u + K u) D (k₁ + k₂) := by
  have hG' := hasDarboWith_iff.mp hG
  have hK' := hasDarboWith_iff.mp hK
  have hGMb := mapsBoundedOn_iff.mp hG'.1
  have hKMb := mapsBoundedOn_iff.mp hK'.1
  have himg : ∀ B : Set X, (fun u ↦ G u + K u) '' B ⊆ G '' B + K '' B := by
    rintro B _ ⟨u, hu, rfl⟩
    exact Set.add_mem_add (mem_image_of_mem G hu) (mem_image_of_mem K hu)
  rw [hasDarboWith_iff, mapsBoundedOn_iff]
  refine ⟨fun B hBD hB ↦ ?_, add_nonneg hG'.2.1 hK'.2.1, fun B hBD hB ↦ ?_⟩
  · exact ((hGMb B hBD hB).add (hKMb B hBD hB)).subset (himg B)
  · have hbdd_sum : IsBounded (G '' B + K '' B) := (hGMb B hBD hB).add (hKMb B hBD hB)
    have h1 := Metric.kuratowskiMeasure_mono (himg B) hbdd_sum
    have h2 := Metric.kuratowskiMeasure_add_le (hGMb B hBD hB) (hKMb B hBD hB)
    have h3 := add_le_add (hG'.2.2 B hBD hB) (hK'.2.2 B hBD hB)
    exact ((h1.trans h2).trans h3).trans_eq (add_mul _ _ _).symm

/-- Adding a completely continuous perturbation preserves any `HasDarboWith` constant. -/
theorem HasDarboWith.add_completelyContinuous {G K : X → X} {D : Set X} {k : ℝ}
    (hG : HasDarboWith G D k) (hK : IsCompletelyContinuousOn K D) :
    HasDarboWith (fun u ↦ G u + K u) D k := by
  simpa using hG.add (isCompletelyContinuousOn_iff.mp hK).2

/-- Adding a completely continuous perturbation does not increase `darboConst`. -/
theorem darboConst_add_completelyContinuous_le {G K : X → X} {D : Set X}
    (hG : HasDarboCondition G D) (hK : IsCompletelyContinuousOn K D) :
    darboConst (fun u ↦ G u + K u) D ≤ darboConst G D :=
  darboConst_le_of_hasDarboWith ((hasDarboWith_darboConst hG).add_completelyContinuous hK)

end Seminormed

section AdditiveEquations

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Continuity of the general solution for additive equations `F t = G t + K t`. -/
theorem continuousOn_genSol_additive {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F G K : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG_cont : ∀ t ∈ stepSet I, ContinuousOn (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    ContinuousOn (genSol F t τ) (U τ) := by
  refine continuousOn_genSol hI (fun s hs ↦ ?_) hMaps hτ ht hle
  exact ((hG_cont s hs).add (isCompletelyContinuousOn_iff.mp (hK s hs)).1).congr
    (fun u hu ↦ hAdd s hs u hu)

/-- Darbo bound witness for the general solution of an additive difference equation
`F t = G t + K t`, where `G t` satisfies the Darbo condition and `K t` is completely continuous.
-/
theorem hasDarboWith_genSol_additive {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F G K : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    HasDarboWith (genSol F t τ) (U τ) (∏ s ∈ Finset.Ico τ t, darboConst (G s) (U s)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  clear hle
  induction n with
  | zero =>
    have hEq : genSol F (τ + (0 : ℕ)) τ = id := by ext u; simp
    have hprod0 : ∏ s ∈ Finset.Ico τ (τ + (0 : ℕ)), darboConst (G s) (U s) = 1 := by simp
    rw [hEq, hprod0]
    exact hasDarboWith_id (U τ)
  | succ n ih =>
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ ht (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ ht (by omega) (by omega)
    have hmaps_gen : MapsTo (genSol F (τ + (n : ℤ)) τ) (U τ) (U (τ + (n : ℤ))) :=
      fun u hu ↦ genSol_mem hI hMaps hτ hnI (by omega) hu
    have hG_step := (hasDarboWith_darboConst (hG _ hstep)).comp (ih hnI) hmaps_gen
    have hK_step := (isCompletelyContinuousOn_iff.mp (hK _ hstep)).2.comp (ih hnI) hmaps_gen
    rw [zero_mul] at hK_step
    have hsum := hG_step.add hK_step
    rw [add_zero] at hsum
    have hsucc : τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 := by push_cast; ring
    have hEqOn : EqOn (fun u ↦ (G (τ + (n : ℤ)) ∘ genSol F (τ + (n : ℤ)) τ) u +
          (K (τ + (n : ℤ)) ∘ genSol F (τ + (n : ℤ)) τ) u)
        (genSol F (τ + ((n + 1 : ℕ) : ℤ)) τ) (U τ) := by
      intro u hu
      dsimp only [Function.comp_apply]
      rw [hsucc, genSol_succ_of_le F (by omega),
        hAdd _ hstep _ (genSol_mem hI hMaps hτ hnI (by omega) hu)]
    have hprod : darboConst (G (τ + (n : ℤ))) (U (τ + (n : ℤ))) *
          ∏ s ∈ Finset.Ico τ (τ + (n : ℤ)), darboConst (G s) (U s) =
        ∏ s ∈ Finset.Ico τ (τ + ((n + 1 : ℕ) : ℤ)), darboConst (G s) (U s) := by
      rw [hsucc, int_prod_Ico_succ_top (by omega), mul_comm]
    rw [hprod] at hsum
    exact hsum.congrOn hEqOn

/-- For an additive difference equation `F t = G t + K t`, the general solution satisfies the
Darbo condition `HasDarboCondition (genSol F t τ) (U τ)`. -/
theorem hasDarboCondition_genSol_additive {I : Set ℤ} (hI : IsDiscreteInterval I)
    {U : ℤ → Set X} {F G K : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    HasDarboCondition (genSol F t τ) (U τ) := by
  rw [hasDarboCondition_iff]
  exact ⟨_, hasDarboWith_genSol_additive hI hMaps hAdd hG hK hτ ht hle⟩

/-- Multiplicative Darbo-constant bound for the general solution of an additive difference
equation `F t = G t + K t`. -/
theorem darboConst_genSol_additive_le {I : Set ℤ} (hI : IsDiscreteInterval I) {U : ℤ → Set X}
    {F G K : ℤ → X → X} (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hAdd : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = G t u + K t u)
    (hG : ∀ t ∈ stepSet I, HasDarboCondition (G t) (U t))
    (hK : ∀ t ∈ stepSet I, IsCompletelyContinuousOn (K t) (U t))
    {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I) (hle : τ ≤ t) :
    darboConst (genSol F t τ) (U τ) ≤ ∏ s ∈ Finset.Ico τ t, darboConst (G s) (U s) :=
  darboConst_le_of_hasDarboWith
    (hasDarboWith_genSol_additive hI hMaps hAdd hG hK hτ ht hle)

end AdditiveEquations

end DarboCalculus

end Papers.arxiv_2205_05556

end
