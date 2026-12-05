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

public import Papers.arxiv_2205_05556.AttractorDefs
public import Papers.arxiv_2205_05556.ForwardLimitSets

/-!
# Two-Regime Nonautonomous Beverton–Holt Equation: General Solution & Forward Limit Sets

Model definitions, closed-form general solution, interval image identities, one-step forward and
pullback absorption, asymptotic compactness, and exact forward limit sets ($\Omega_{\mathcal{A}}$,
$\omega_{\mathcal{A}}^-$, $\omega_{\mathcal{A}}^+$) for the two-regime Beverton–Holt equation of
`arXiv:2205.05556v1`, formalized under standard Lean axioms on `ℝ`.

## Main declarations

* **Model & Closed-Form Solution**: `stepBevertonHoltCoeff`, `stepBevertonHoltRhs`,
  `stepBevertonHoltAbsorbing`, `image_stepBevertonHoltRhs_Icc`,
  `image_genSol_stepBevertonHoltRhs_Icc`, `genSol_stepBevertonHoltRhs`.
* **Absorption, Compactness & Forward Limit Sets**:
  `isForwardAbsorbing_stepBevertonHoltAbsorbing`,
  `isUniformlyPullbackAbsorbing_stepBevertonHoltAbsorbing`,
  `isStronglyForwardAsymptoticallyCompactWith_stepBevertonHolt`,
  `isPullbackAsymptoticallyCompact_stepBevertonHolt`, `forwardFibreLimitSet_stepBevertonHolt`,
  `forwardOmegaMinus_stepBevertonHolt`, `forwardOmegaPlus_stepBevertonHolt`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.2, L1103–1121):
  Example 4.20, step growth rate, closed-form solution,
  absorbing set $\mathcal{A}$, and forward limit sets.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Step-coefficient Beverton–Holt map, interval images, and closed-form solution -/

section BevertonHoltDefs

/-- Two-regime growth coefficient $\tilde a_t = \alpha_-$ for $t < 0$ and $\alpha_+$ for
$0 \le t$. -/
noncomputable def stepBevertonHoltCoeff (αMinus αPlus : ℝ) (t : ℤ) : ℝ :=
  if t < 0 then αMinus else αPlus

lemma stepBevertonHoltCoeff_def (αMinus αPlus : ℝ) (t : ℤ) :
    stepBevertonHoltCoeff αMinus αPlus t = if t < 0 then αMinus else αPlus := by rfl

@[simp]
lemma stepBevertonHoltCoeff_of_lt (αMinus αPlus : ℝ) {t : ℤ} (ht : t < 0) :
    stepBevertonHoltCoeff αMinus αPlus t = αMinus := by
  simp [stepBevertonHoltCoeff_def, ht]

@[simp]
lemma stepBevertonHoltCoeff_of_nonneg (αMinus αPlus : ℝ) {t : ℤ} (ht : 0 ≤ t) :
    stepBevertonHoltCoeff αMinus αPlus t = αPlus := by
  simp [stepBevertonHoltCoeff_def, not_lt.mpr ht]

lemma stepBevertonHoltCoeff_pos {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (hPlus : 0 < αPlus)
    (t : ℤ) : 0 < stepBevertonHoltCoeff αMinus αPlus t := by
  rw [stepBevertonHoltCoeff_def]; split_ifs <;> assumption

lemma stepBevertonHoltCoeff_le_max (αMinus αPlus : ℝ) (t : ℤ) :
    stepBevertonHoltCoeff αMinus αPlus t ≤ max αMinus αPlus := by
  rw [stepBevertonHoltCoeff_def]
  split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Right-hand side $F_t(v) = \frac{\tilde a_t v}{1 + v}$ of the two-regime Beverton–Holt
difference equation. -/
noncomputable def stepBevertonHoltRhs (αMinus αPlus : ℝ) (t : ℤ) (v : ℝ) : ℝ :=
  stepBevertonHoltCoeff αMinus αPlus t * v / (1 + v)

lemma stepBevertonHoltRhs_def (αMinus αPlus : ℝ) (t : ℤ) (v : ℝ) :
    stepBevertonHoltRhs αMinus αPlus t v =
      stepBevertonHoltCoeff αMinus αPlus t * v / (1 + v) := by rfl

@[simp]
lemma stepBevertonHoltRhs_apply (αMinus αPlus : ℝ) (t : ℤ) (v : ℝ) :
    stepBevertonHoltRhs αMinus αPlus t v =
      stepBevertonHoltCoeff αMinus αPlus t * v / (1 + v) := by rfl

lemma stepBevertonHoltRhs_zero (αMinus αPlus : ℝ) (t : ℤ) :
    stepBevertonHoltRhs αMinus αPlus t 0 = 0 := by simp

/-- Forward and pullback absorbing nonautonomous set
$\mathcal{A} = \mathbb{Z} \times [0, \max\{\alpha_-, \alpha_+\} + 1]$. -/
noncomputable def stepBevertonHoltAbsorbing (αMinus αPlus : ℝ) : Set (ℤ × ℝ) :=
  Set.univ ×ˢ Set.Icc 0 (max αMinus αPlus + 1)

lemma stepBevertonHoltAbsorbing_def (αMinus αPlus : ℝ) :
    stepBevertonHoltAbsorbing αMinus αPlus =
      Set.univ ×ˢ Set.Icc 0 (max αMinus αPlus + 1) := by rfl

@[simp]
lemma nonautFibre_stepBevertonHoltAbsorbing (αMinus αPlus : ℝ) (t : ℤ) :
    nonautFibre (stepBevertonHoltAbsorbing αMinus αPlus) t =
      Set.Icc 0 (max αMinus αPlus + 1) := by ext x; simp [stepBevertonHoltAbsorbing]

private noncomputable def bhStep (a v : ℝ) : ℝ := a * v / (1 + v)

private lemma bhStep_nonneg {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : 0 ≤ bhStep a v :=
  div_nonneg (mul_nonneg ha.le hv) (by linarith)

private lemma bhStep_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) : 0 < bhStep a v :=
  div_pos (mul_pos ha hv) (by linarith)

private lemma bhStep_lt_coeff {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : bhStep a v < a := by
  dsimp [bhStep]; rw [div_lt_iff₀ (by linarith)]; linarith

private lemma bhStep_monoOn {a : ℝ} (ha : 0 < a) : MonotoneOn (bhStep a) (Set.Ici 0) := by
  refine StrictMonoOn.monotoneOn fun u hu v hv huv ↦ ?_
  dsimp [bhStep]
  rw [div_lt_div_iff₀ (by linarith [mem_Ici.mp hu]) (by linarith [mem_Ici.mp hv])]
  nlinarith [mem_Ici.mp hu, mem_Ici.mp hv]

private lemma bhStep_image_Icc {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    bhStep a '' Set.Icc 0 c = Set.Icc 0 (bhStep a c) := by
  ext y; constructor
  · rintro ⟨x, ⟨hx0, hxc⟩, rfl⟩; exact ⟨bhStep_nonneg ha hx0, bhStep_monoOn ha hx0 hc hxc⟩
  · rintro ⟨hy0, hyc⟩
    have hsub : 0 < a - y := sub_pos.mpr (hyc.trans_lt (bhStep_lt_coeff ha hc))
    refine ⟨y / (a - y), ⟨div_nonneg hy0 hsub.le, (div_le_iff₀ hsub).mpr ?_⟩, ?_⟩
    · dsimp [bhStep] at hyc; linarith [(le_div_iff₀ (by linarith)).mp hyc]
    · dsimp [bhStep]
      rw [show 1 + y / (a - y) = a / (a - y) by field_simp; ring]; field_simp

private lemma stepBevertonHoltRhs_eq_bhStep (αMinus αPlus : ℝ) (t : ℤ) :
    stepBevertonHoltRhs αMinus αPlus t = bhStep (stepBevertonHoltCoeff αMinus αPlus t) := rfl

/-- Single-step image of $[0, c]$ under $F_t$ for $0 \le c$. -/
lemma image_stepBevertonHoltRhs_Icc {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (hPlus : 0 < αPlus)
    (t : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    stepBevertonHoltRhs αMinus αPlus t '' Set.Icc 0 c =
      Set.Icc 0 (stepBevertonHoltRhs αMinus αPlus t c) := by
  rw [stepBevertonHoltRhs_eq_bhStep]
  exact bhStep_image_Icc (stepBevertonHoltCoeff_pos hMinus hPlus t) hc

lemma genSol_stepBevertonHoltRhs_nonneg {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) {τ t : ℤ} (hle : τ ≤ t) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ genSol (stepBevertonHoltRhs αMinus αPlus) t τ v :=
  genSol_mem isDiscreteInterval_univ (U := fun _ ↦ Set.Ici (0 : ℝ))
    (fun s _ _ hx ↦ bhStep_nonneg (stepBevertonHoltCoeff_pos hMinus hPlus s) hx)
    trivial trivial hle hv

lemma genSol_stepBevertonHoltRhs_pos {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) {τ t : ℤ} (hle : τ ≤ t) {v : ℝ} (hv : 0 < v) :
    0 < genSol (stepBevertonHoltRhs αMinus αPlus) t τ v := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), stepBevertonHoltRhs_eq_bhStep]
    exact bhStep_pos (stepBevertonHoltCoeff_pos hMinus hPlus _) (ih (by omega))

@[simp]
lemma genSol_stepBevertonHoltRhs_zero (αMinus αPlus : ℝ) (t τ : ℤ) :
    genSol (stepBevertonHoltRhs αMinus αPlus) t τ 0 = 0 := by
  by_cases hle : τ ≤ t
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), ih (by omega), stepBevertonHoltRhs_zero]
  · rw [genSol_def]; simp [hle]

/-- Image of $[0, c]$ under $\varphi(t; \tau, \cdot)$ for $\tau \le t$ and $0 \le c$. -/
lemma image_genSol_stepBevertonHoltRhs_Icc {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) {τ t : ℤ} (hle : τ ≤ t) {c : ℝ} (hc : 0 ≤ c) :
    genSol (stepBevertonHoltRhs αMinus αPlus) t τ '' Set.Icc 0 c =
      Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) t τ c) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hEq : genSol (stepBevertonHoltRhs αMinus αPlus) (τ + ((n + 1 : ℕ) : ℤ)) τ =
        bhStep (stepBevertonHoltCoeff αMinus αPlus (τ + n)) ∘
          genSol (stepBevertonHoltRhs αMinus αPlus) (τ + n) τ := by
      ext u
      rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), stepBevertonHoltRhs_eq_bhStep]; rfl
    rw [hEq, Set.image_comp, ih (by omega), bhStep_image_Icc
      (stepBevertonHoltCoeff_pos hMinus hPlus _)
      (genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) hc)]; rfl

/-- Exact closed-form general solution of the two-regime Beverton–Holt equation for $\tau \le t$
and $0 \le v$. -/
theorem genSol_stepBevertonHoltRhs {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (hPlus : 0 < αPlus)
    {τ t : ℤ} (hle : τ ≤ t) {v : ℝ} (hv : 0 ≤ v) :
    genSol (stepBevertonHoltRhs αMinus αPlus) t τ v =
      (v * ∏ r ∈ Finset.Ico τ t, stepBevertonHoltCoeff αMinus αPlus r) /
        (1 + v * ∑ s ∈ Finset.Ico τ t,
          ∏ r ∈ Finset.Ico τ s, stepBevertonHoltCoeff αMinus αPlus r) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    let a := stepBevertonHoltCoeff αMinus αPlus
    let P := ∏ r ∈ Finset.Ico τ (τ + n), a r
    let Q := ∑ s ∈ Finset.Ico τ (τ + n), ∏ r ∈ Finset.Ico τ s, a r
    have hP_pos : 0 < P := Finset.prod_pos fun r _ ↦ stepBevertonHoltCoeff_pos hMinus hPlus r
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun r _ ↦ (stepBevertonHoltCoeff_pos hMinus hPlus r).le
    have hIco : Finset.Ico τ (τ + ((n + 1 : ℕ) : ℤ)) =
        insert (τ + (n : ℤ)) (Finset.Ico τ (τ + n)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : τ + (n : ℤ) ∉ Finset.Ico τ (τ + n) := by simp
    rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring] at hIco ⊢
    rw [genSol_succ_of_le _ (by omega), ih (by omega), hIco, Finset.prod_insert hnotmem,
      Finset.sum_insert hnotmem, stepBevertonHoltRhs_apply]
    change a (τ + n) * (v * P / (1 + v * Q)) / (1 + v * P / (1 + v * Q)) =
      v * (a (τ + n) * P) / (1 + v * (P + Q))
    have : 0 < 1 + v * Q := by nlinarith
    have : 0 < 1 + v * (P + Q) := by nlinarith
    field_simp; ring

end BevertonHoltDefs

/-! ### Autonomous asymptotics and absorbing / forward limit set properties -/

section AbsorbingAndLimitSets

private lemma bhStep_iterate_closedForm {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) (s : ℕ) :
    (bhStep a)^[s] c = (c * a ^ s) / (1 + c * ∑ k ∈ Finset.range s, a ^ k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    let Q := ∑ k ∈ Finset.range s, a ^ k
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 < 1 + c * Q := by nlinarith
    have : 0 < 1 + c * (Q + a ^ s) := by positivity
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]; dsimp [bhStep]
    change a * (c * a ^ s / (1 + c * Q)) / (1 + c * a ^ s / (1 + c * Q)) =
      c * a ^ (s + 1) / (1 + c * (Q + a ^ s))
    field_simp; ring

private lemma tendsto_bhStep_iterate {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun s : ℕ ↦ (bhStep a)^[s] c) atTop (𝓝 (max 0 (a - 1))) := by
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · rw [max_eq_left (by linarith)]
    refine squeeze_zero (fun s ↦ ?_) (fun s ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hlt).const_mul c)
    · rw [bhStep_iterate_closedForm ha hc.le]
      have hsum := mul_nonneg hc.le (Finset.sum_nonneg fun k (_ : k ∈ Finset.range s) ↦
        pow_nonneg ha.le k)
      exact div_nonneg (by positivity) (by linarith)
    · rw [bhStep_iterate_closedForm ha hc.le]
      have hsum := mul_nonneg hc.le (Finset.sum_nonneg fun k (_ : k ∈ Finset.range s) ↦
        pow_nonneg ha.le k)
      exact div_le_self (by positivity) (by linarith)
  · rw [sub_self, max_self, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max 1 N, fun s hs ↦ ?_⟩
    have hs1 : 1 ≤ s := (le_max_left 1 N).trans hs
    have hsN : (N : ℝ) ≤ s := Nat.cast_le.mpr ((le_max_right 1 N).trans hs)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    rw [bhStep_iterate_closedForm zero_lt_one hc.le]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.dist_eq,
      sub_zero]
    rw [abs_of_pos (div_pos hc (by positivity))]
    calc c / (1 + c * s) < c / (c * s) := div_lt_div_of_pos_left hc (by positivity) (by linarith)
      _ = 1 / (s : ℝ) := by field_simp
      _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le ((one_div_pos.mpr hε).trans hN) hsN
      _ < ε := (div_lt_iff₀ ((one_div_pos.mpr hε).trans hN)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN)
  · rw [max_eq_right (by linarith)]
    have hinv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hden : Tendsto (fun s : ℕ ↦ c + (a - 1 - c) * (a⁻¹) ^ s) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).const_mul (a - 1 - c))
    have hlim : Tendsto (fun s : ℕ ↦
        c * (a - 1) / (c + (a - 1 - c) * (a⁻¹) ^ s)) atTop (𝓝 (a - 1)) := by
      have h1 := (tendsto_const_nhds (x := c * (a - 1))).div hden hc.ne'
      rwa [mul_div_cancel_left₀ _ hc.ne'] at h1
    refine hlim.congr fun s ↦ ?_
    have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hgeom : ∑ k ∈ Finset.range s, a ^ k = (a ^ s - 1) / (a - 1) := by
      rw [eq_div_iff ha_sub]
      induction s with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; linear_combination ih
    rw [bhStep_iterate_closedForm ha hc.le, hgeom, inv_pow]
    have hpow_pos : (0 : ℝ) < a ^ s := by positivity
    have h1le : 1 ≤ a ^ s := one_le_pow₀ hgt.le
    have hden1 : 1 + c * ((a ^ s - 1) / (a - 1)) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc.le (div_nonneg (by linarith) (by linarith))))
    have hden2 : c + (a - 1 - c) * (a ^ s)⁻¹ ≠ 0 := by
      intro h0
      have hm := congrArg (· * a ^ s) h0
      rw [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at hm
      nlinarith
    rw [div_eq_div_iff hden2 hden1]
    have hlhs : a ^ s * (c + (a - 1 - c) * (a ^ s)⁻¹) = c * a ^ s + (a - 1 - c) := by
      rw [mul_add, ← mul_assoc, mul_comm (a ^ s) (a - 1 - c), mul_assoc,
        mul_inv_cancel₀ hpow_pos.ne']; ring
    have hrhs : (a - 1) * (1 + c * ((a ^ s - 1) / (a - 1))) = c * a ^ s + (a - 1 - c) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (a - 1) c, mul_assoc,
        mul_div_cancel₀ _ ha_sub]; ring
    calc c * (a - 1) * (1 + c * ((a ^ s - 1) / (a - 1)))
        = c * ((a - 1) * (1 + c * ((a ^ s - 1) / (a - 1)))) := by ring
      _ = c * (c * a ^ s + (a - 1 - c)) := by rw [hrhs]
      _ = c * (a ^ s * (c + (a - 1 - c) * (a ^ s)⁻¹)) := by rw [← hlhs]
      _ = c * a ^ s * (c + (a - 1 - c) * (a ^ s)⁻¹) := by ring

private lemma genSol_eq_iterate_of_nonneg (αMinus αPlus : ℝ) {τ : ℤ} (hτ : 0 ≤ τ) (s : ℕ)
    (v : ℝ) :
    genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s) τ v = (bhStep αPlus)^[s] v := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), ih, Function.iterate_succ_apply',
      stepBevertonHoltRhs_apply, stepBevertonHoltCoeff_of_nonneg _ _ (by omega)]; rfl

private lemma genSol_eq_iterate_of_nonpos (αMinus αPlus : ℝ) {τ : ℤ} (hτ : τ ≤ 0) (s : ℕ)
    (v : ℝ) :
    genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) v = (bhStep αMinus)^[s] v := by
  induction s generalizing v with
  | zero => simp
  | succ s ih =>
    have hproc := genSol_process (stepBevertonHoltRhs αMinus αPlus)
      (τ := τ - ((s + 1 : ℕ) : ℤ)) (s := τ - s) (t := τ) (by omega) (by omega) v
    rw [← hproc, show τ - (s : ℤ) = (τ - ((s + 1 : ℕ) : ℤ)) + 1 by omega,
      genSol_succ_of_le _ (by omega), genSol_self, stepBevertonHoltRhs_apply,
      stepBevertonHoltCoeff_of_lt _ _ (by omega),
      show (τ - ((s + 1 : ℕ) : ℤ)) + 1 = τ - s by omega]
    exact (ih (bhStep αMinus v)).trans (Function.iterate_succ_apply (bhStep αMinus) s v).symm

/-- Forward convergence $\varphi(\tau + s; \tau, c) \to \max\{0, \alpha_+ - 1\}$ from any positive
initial state $c > 0$. -/
lemma tendsto_genSol_stepBevertonHoltRhs_atTop {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (τ : ℤ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s) τ c) atTop
      (𝓝 (max 0 (αPlus - 1))) := by
  let s₀ : ℕ := (-τ).toNat
  have hτ0 : 0 ≤ τ + (s₀ : ℤ) := by dsimp [s₀]; omega
  let c₀ : ℝ := genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s₀) τ c
  have hc₀ : 0 < c₀ := genSol_stepBevertonHoltRhs_pos hMinus hPlus (by omega) hc
  rw [← tendsto_add_atTop_iff_nat s₀]
  refine (tendsto_bhStep_iterate hPlus hc₀).congr fun k ↦ ?_
  rw [← genSol_eq_iterate_of_nonneg αMinus αPlus hτ0 k c₀,
    show (τ + (s₀ : ℤ)) + (k : ℤ) = τ + ((k + s₀ : ℕ) : ℤ) by push_cast; ring]
  exact genSol_process (stepBevertonHoltRhs αMinus αPlus) (by omega) (by omega) c

/-- Pullback convergence $\varphi(\tau; \tau - s, c) \to \max\{0, \alpha_- - 1\}$ at nonpositive
target times $\tau \le 0$ from any $c > 0$. -/
lemma tendsto_genSol_stepBevertonHoltRhs_pullback_nonpos {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    {τ : ℤ} (hτ : τ ≤ 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) c) atTop
      (𝓝 (max 0 (αMinus - 1))) := by
  simp_rw [genSol_eq_iterate_of_nonpos αMinus αPlus hτ]
  exact tendsto_bhStep_iterate hMinus hc

private lemma iInter_closure_iUnion_Icc_of_tendsto {b : ℕ → ℝ} {L : ℝ} (hb : ∀ n, 0 ≤ b n)
    (hL : Tendsto b atTop (𝓝 L)) :
    (⋂ s : ℕ, closure (⋃ t ≥ s, Set.Icc 0 (b t))) = Set.Icc 0 L := by
  ext x; simp only [mem_iInter, mem_Icc]; constructor
  · intro hx
    have hx0 : 0 ≤ x := isClosed_Ici.closure_subset_iff.mpr
      (iUnion₂_subset fun t _ y (hy : y ∈ Set.Icc 0 (b t)) ↦ hy.1) (hx 0)
    refine ⟨hx0, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
    have hsub : closure (⋃ t ≥ S, Set.Icc 0 (b t)) ⊆ Set.Icc 0 (L + ε / 2) :=
      closure_minimal (iUnion₂_subset fun t ht y (hy : y ∈ Set.Icc 0 (b t)) ↦
        ⟨hy.1, hy.2.trans (by linarith [(abs_lt.mp (hS t ht)).2])⟩) isClosed_Icc
    linarith [(hsub (hx S)).2]
  · rintro ⟨hx0, hxL⟩ s
    have hmin : Tendsto (fun k : ℕ ↦ min x (b (k + s))) atTop (𝓝 x) := by
      have h1 := (tendsto_const_nhds (x := x)).min (hL.comp (tendsto_add_atTop_nat s))
      rwa [min_eq_left hxL] at h1
    refine mem_closure_of_tendsto hmin (Eventually.of_forall fun k ↦ ?_)
    simp only [mem_iUnion, exists_prop]
    exact ⟨k + s, Nat.le_add_left s k, le_min hx0 (hb _), min_le_right _ _⟩

lemma stepBevertonHolt_one_step_mem {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (hPlus : 0 < αPlus)
    (t : ℤ) {v : ℝ} (hv : 0 ≤ v) :
    stepBevertonHoltRhs αMinus αPlus t v ∈ Set.Icc 0 (max αMinus αPlus + 1) := by
  rw [stepBevertonHoltRhs_eq_bhStep]
  have ha := stepBevertonHoltCoeff_pos hMinus hPlus t
  exact ⟨bhStep_nonneg ha hv, (bhStep_lt_coeff ha hv).le.trans
    ((stepBevertonHoltCoeff_le_max αMinus αPlus t).trans (by linarith))⟩

/-- Positive invariance of $\mathcal{A}$ on $\mathbb{Z}$. -/
lemma isPosInvariant_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    IsPosInvariant Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isPosInvariant_iff]; rintro t _ _ ⟨v, hv, rfl⟩
  rw [nonautFibre_stepBevertonHoltAbsorbing] at hv ⊢
  exact stepBevertonHolt_one_step_mem hMinus hPlus t hv.1

lemma isFibreClosed_stepBevertonHoltAbsorbing (αMinus αPlus : ℝ) :
    IsFibreClosed Set.univ (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isFibreClosed_iff]; intro t _; simp [isClosed_Icc]

lemma isFibreNonempty_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) :
    IsFibreNonempty Set.univ (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isFibreNonempty_iff]; intro _ _; exact ⟨0, by simp; linarith [le_max_left αMinus αPlus]⟩

lemma isBoundedNonaut_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) :
    IsBoundedNonaut Set.univ (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isBoundedNonaut_iff]
  refine ⟨max αMinus αPlus + 2, 0, by linarith [le_max_left αMinus αPlus], fun t _ x hx ↦ ?_⟩
  rw [nonautFibre_stepBevertonHoltAbsorbing] at hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]

/-- Forward absorption of all subsets of $\mathbb{Z} \times \mathbb{R}_+$ by $\mathcal{A}$ in one
step. -/
theorem isForwardAbsorbing_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    IsForwardAbsorbing Set.univ (Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isForwardAbsorbing_iff]
  refine ⟨fun p hp ↦ ⟨trivial, hp.2.1⟩, isBoundedNonaut_stepBevertonHoltAbsorbing hMinus,
    fun τ _ ℬ hℬ _ ↦ ⟨1, zero_lt_one, fun s hs ↦ ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : 0 ≤ v := (hℬ (mem_nonautFibre_iff.mp hv)).2
  rw [nonautFibre_stepBevertonHoltAbsorbing,
    show τ + (s : ℤ) = (τ + ((s - 1 : ℕ) : ℤ)) + 1 by omega, genSol_succ_of_le _ (by omega)]
  exact stepBevertonHolt_one_step_mem hMinus hPlus _
    (genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) hv0)

/-- Uniform pullback absorption of all subsets of $\mathbb{Z} \times \mathbb{R}_+$ by
$\mathcal{A}$ in one step. -/
theorem isUniformlyPullbackAbsorbing_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) :
    IsUniformlyPullbackAbsorbing Set.univ (fun _ ↦ Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) := by
  rw [isUniformlyPullbackAbsorbing_iff]
  refine ⟨subset_extDomain_iff.mpr ⟨fun _ _ ↦ trivial, fun t _ _ hx ↦
    (nonautFibre_stepBevertonHoltAbsorbing αMinus αPlus t ▸ hx).1⟩,
    isBoundedNonaut_stepBevertonHoltAbsorbing hMinus,
    fun ℬ hℬ _ ↦ ⟨1, zero_lt_one, fun τ _ s hs ↦ ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : 0 ≤ v := (mem_extDomain_iff.mp (hℬ (mem_nonautFibre_iff.mp hv))).2
  rw [nonautFibre_stepBevertonHoltAbsorbing, show τ = (τ - 1) + 1 by ring,
    genSol_succ_of_le _ (by omega)]
  exact stepBevertonHolt_one_step_mem hMinus hPlus _
    (genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) hv0)

/-- Pullback absorption of all bounded subsets of $\mathbb{Z} \times \mathbb{R}_+$ by
$\mathcal{A}$. -/
theorem isPullbackAbsorbing_stepBevertonHoltAbsorbing {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    IsPullbackAbsorbing Set.univ (fun _ ↦ Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) := by
  obtain ⟨hsub, hbdd, habs⟩ := isUniformlyPullbackAbsorbing_iff.mp
    (isUniformlyPullbackAbsorbing_stepBevertonHoltAbsorbing hMinus hPlus)
  exact isPullbackAbsorbing_iff.mpr ⟨hsub, hbdd, fun τ hτ ℬ hℬ hB ↦
    let ⟨S, hS, h⟩ := habs ℬ hℬ hB; ⟨S, hS, h τ hτ⟩⟩

/-- Strong $\mathcal{A}$-asymptotic compactness of the two-regime Beverton–Holt equation. -/
theorem isStronglyForwardAsymptoticallyCompactWith_stepBevertonHolt {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) :
    IsStronglyForwardAsymptoticallyCompactWith Set.univ (Set.Ici 0)
      (stepBevertonHoltRhs αMinus αPlus) (stepBevertonHoltAbsorbing αMinus αPlus)
      (Set.Icc 0 (max αMinus αPlus + 1)) := by
  refine isStronglyForwardAsymptoticallyCompactWith_iff.mpr
    ⟨fun _ hx ↦ hx.1, isCompact_Icc, fun s τ _ _ _ _ ↦ ?_⟩
  have hpos := isPosInvariant_stepBevertonHoltAbsorbing hMinus hPlus
  have hzero : ∀ n, Metric.hausdorffESemidist
      (genSol (stepBevertonHoltRhs αMinus αPlus) (τ n + s n) (τ n) ''
        nonautFibre (stepBevertonHoltAbsorbing αMinus αPlus) (τ n))
      (Set.Icc 0 (max αMinus αPlus + 1)) = 0 := fun n ↦ by
    refine Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr ?_
    have hsub := hpos.image_genSol_subset isDiscreteInterval_univ trivial trivial
      (by omega : τ n ≤ τ n + s n)
    simp only [nonautFibre_stepBevertonHoltAbsorbing] at hsub ⊢
    exact hsub.trans subset_closure
  simp only [hzero, tendsto_const_nhds_iff]

/-- Ordinary $\mathcal{A}$-asymptotic compactness of the two-regime Beverton–Holt equation. -/
theorem isForwardAsymptoticallyCompactWith_stepBevertonHolt {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) :
    IsForwardAsymptoticallyCompactWith Set.univ (Set.Ici 0)
      (stepBevertonHoltRhs αMinus αPlus) (stepBevertonHoltAbsorbing αMinus αPlus)
      (Set.Icc 0 (max αMinus αPlus + 1)) :=
  (isStronglyForwardAsymptoticallyCompactWith_stepBevertonHolt hMinus hPlus
    ).isForwardAsymptoticallyCompactWith isDiscreteInterval_univ isUnboundedAbove_univ
      (isPosInvariant_stepBevertonHoltAbsorbing hMinus hPlus)

/-- Pullback asymptotic compactness of the two-regime Beverton–Holt equation on $\mathbb{R}_+$. -/
theorem isPullbackAsymptoticallyCompact_stepBevertonHolt {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) :
    IsPullbackAsymptoticallyCompact Set.univ (fun _ ↦ Set.Ici 0)
      (stepBevertonHoltRhs αMinus αPlus) := by
  rw [isPullbackAsymptoticallyCompact_iff]; intro τ _ s hs a _ ha
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs 1
  have hmem : ∀ n, genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s (N + n)) (a (N + n)) ∈
      Set.Icc 0 (max αMinus αPlus + 1) := fun n ↦ by
    have := hN (N + n) (Nat.le_add_right N n)
    rw [show τ = (τ - 1) + 1 by ring, genSol_succ_of_le _ (by omega)]
    exact stepBevertonHolt_one_step_mem hMinus hPlus _
      (genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) (ha (N + n)))
  obtain ⟨y, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨y, fun j ↦ N + φ j, fun _ _ hij ↦ Nat.add_lt_add_left (hφ hij) N, hlim⟩

/-- Exact forward limit fibre $\Omega_{\mathcal{A}}(\tau) = [0, \max\{0, \alpha_+ - 1\}]$ for all
$\tau \in \mathbb{Z}$ and all $0 < \alpha_-, \alpha_+$. -/
theorem forwardFibreLimitSet_stepBevertonHolt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (τ : ℤ) :
    forwardFibreLimitSet (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) τ = Set.Icc 0 (max 0 (αPlus - 1)) := by
  let M : ℝ := max αMinus αPlus + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left αMinus αPlus]
  rw [forwardFibreLimitSet_def]
  have hEq : ∀ t : ℕ, genSol (stepBevertonHoltRhs αMinus αPlus) (τ + t) τ ''
      nonautFibre (stepBevertonHoltAbsorbing αMinus αPlus) τ =
      Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) (τ + t) τ M) := fun t ↦ by
    rw [nonautFibre_stepBevertonHoltAbsorbing]
    exact image_genSol_stepBevertonHoltRhs_Icc hMinus hPlus (by omega) hM.le
  simp_rw [hEq]
  exact iInter_closure_iUnion_Icc_of_tendsto
    (fun t ↦ genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) hM.le)
    (tendsto_genSol_stepBevertonHoltRhs_atTop hMinus hPlus τ hM)

/-- Exact evaluation $\omega_{\mathcal{A}}^- = [0, \max\{0, \alpha_+ - 1\}]$ across all parameter
regimes $0 < \alpha_-, \alpha_+$. -/
theorem forwardOmegaMinus_stepBevertonHolt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    forwardOmegaMinus Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) = Set.Icc 0 (max 0 (αPlus - 1)) := by
  rw [forwardOmegaMinus_def]; ext x; simp [forwardFibreLimitSet_stepBevertonHolt hMinus hPlus]

/-- Exact evaluation $\omega_{\mathcal{A}}^+ = [0, \max\{0, \alpha_+ - 1\}]$ across all parameter
regimes $0 < \alpha_-, \alpha_+$. -/
theorem forwardOmegaPlus_stepBevertonHolt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    forwardOmegaPlus Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) = Set.Icc 0 (max 0 (αPlus - 1)) := by
  rw [forwardOmegaPlus_def]
  have hU : (⋃ τ ∈ (Set.univ : Set ℤ), forwardFibreLimitSet (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) τ) = Set.Icc 0 (max 0 (αPlus - 1)) := by
    ext x; simp [forwardFibreLimitSet_stepBevertonHolt hMinus hPlus]
  rw [hU, isClosed_Icc.closure_eq]

end AbsorbingAndLimitSets

end Papers.arxiv_2205_05556

end
