module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02070.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Non-Autonomous Contractions and Adam Bias-Correction Disturbance Bounds

Sharp asymptotic fixed-point and exponential orbit convergence theorem for uniformly contractive
non-autonomous iterations with exponentially decaying step-to-step variation, counterexample to the
common fixed-point formulation, and exponential bias-correction disturbance bounds for the scalar
quadratic Adam map from Bock and Weiß (`arXiv:2210.02070v1`).

## Main declarations

- **Non-autonomous contraction convergence**: `nonautonomousOrbit`,
  `nonautonomous_contraction_asymptotic_fixedPt`, `nonautonomous_contraction_common_fixedPt`,
  `nonautonomous_contraction_no_common_fixedPt_example`.
- **Adam bias-correction disturbance estimates**: `biasCorrectionFactor_sub_one_exp_bound`,
  `quadNonautonomousMap_sub_autonomous_bound`,
  `quadNonautonomousMap_iter2_sub_autonomous_bound`.

## Source correspondence

Anchored to `ICANN_2019.tex` (`arXiv:2210.02070v1`, Section 3,
Step 4, lines 455–531):
- Theorem 1 (`ICANN_2019.tex`, lines 464–480): `nonautonomousOrbit`,
  `nonautonomous_contraction_asymptotic_fixedPt`, `nonautonomous_contraction_common_fixedPt`,
  `nonautonomous_contraction_no_common_fixedPt_example`.
- Bias-correction perturbation estimates (`ICANN_2019.tex`, lines 482–531):
  `biasCorrectionFactor_sub_one_exp_bound`, `quadNonautonomousMap_sub_autonomous_bound`,
  `quadNonautonomousMap_iter2_sub_autonomous_bound`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_02070

open Filter Optimization Topology

/-! ### Non-autonomous contraction mapping theorem (Section 3, Step 4) -/

/-- Non-autonomous orbit `x_{t+1} = T t x_t` initialized at `x₀`. -/
@[expose] def nonautonomousOrbit {E : Type*} (T : ℕ → E → E) (x₀ : E) : ℕ → E :=
  Nat.rec x₀ (fun t prev ↦ T t prev)

@[simp, grind =]
theorem nonautonomousOrbit_zero {E : Type*} (T : ℕ → E → E) (x₀ : E) :
    nonautonomousOrbit T x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem nonautonomousOrbit_succ {E : Type*} (T : ℕ → E → E) (x₀ : E) (t : ℕ) :
    nonautonomousOrbit T x₀ (t + 1) = T t (nonautonomousOrbit T x₀ t) := rfl

private lemma nonautonomousOrbit_mem {E : Type*} {X : Set E} {T : ℕ → E → E}
    (hmaps : ∀ t x, x ∈ X → T t x ∈ X) {x₀ : E} (hx₀ : x₀ ∈ X) (t : ℕ) :
    nonautonomousOrbit T x₀ t ∈ X := by
  induction t with
  | zero => exact hx₀
  | succ t ih => exact hmaps t _ ih

private lemma nat_mul_pow_le_of_nonneg_of_lt_one {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, (t : ℝ) * q ^ t ≤ K := by
  by_cases hq : q = 0
  · refine ⟨0, le_rfl, fun t ↦ ?_⟩
    cases t with
    | zero => simp
    | succ t => simp [hq]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq)
    have hinv_gt : 1 < 1 / q := (one_lt_div hq_pos).mpr hq₁
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 / q - 1))
    refine ⟨(N : ℝ), Nat.cast_nonneg N, fun t ↦ ?_⟩
    have hstep : ∀ k : ℕ, N ≤ k → ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) ≤ (k : ℝ) * q ^ k := by
      intro k hk
      have hk_gt : 1 / (1 / q - 1) < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
      have h1 : 1 < (k : ℝ) * (1 / q - 1) := (div_lt_iff₀ (sub_pos.mpr hinv_gt)).mp hk_gt
      have h2 : ((k + 1 : ℕ) : ℝ) * q ≤ (k : ℝ) := by
        have hmul : (k : ℝ) * (1 / q - 1) * q = (k : ℝ) - (k : ℝ) * q := by
          field_simp [hq_pos.ne']
        push_cast
        nlinarith [mul_lt_mul_of_pos_right h1 hq_pos]
      calc
        ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * q) * q ^ k := by
          rw [pow_succ]; ring
        _ ≤ (k : ℝ) * q ^ k := mul_le_mul_of_nonneg_right h2 (pow_nonneg hq₀ k)
    have htail : ∀ m : ℕ, ((N + m : ℕ) : ℝ) * q ^ (N + m) ≤ (N : ℝ) * q ^ N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc]
        exact (hstep (N + m) (Nat.le_add_right N m)).trans ih
    by_cases htN : t ≤ N
    · calc
        (t : ℝ) * q ^ t ≤ (N : ℝ) * 1 :=
          mul_le_mul (Nat.cast_le.mpr htN) (pow_le_one₀ hq₀ hq₁.le) (pow_nonneg hq₀ t)
            (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _
    · push Not at htN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htN.le
      calc
        ((N + m : ℕ) : ℝ) * q ^ (N + m) ≤ (N : ℝ) * q ^ N := htail m
        _ ≤ (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hq₀ hq₁.le) (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _

private lemma linear_recurrence_pow_bound {d₀ C r : ℝ} (hr : 0 < r) {d : ℕ → ℝ}
    (hd0 : d 0 ≤ d₀) (hrec : ∀ t, d (t + 1) ≤ r * d t + C * r ^ t) (t : ℕ) :
    d t ≤ (d₀ + (t : ℝ) * (C / r)) * r ^ t := by
  induction t with
  | zero => simpa using hd0
  | succ t ih =>
    calc
      d (t + 1) ≤ r * d t + C * r ^ t := hrec t
      _ ≤ r * ((d₀ + (t : ℝ) * (C / r)) * r ^ t) + C * r ^ t := by gcongr
      _ = (d₀ + ((t + 1 : ℕ) : ℝ) * (C / r)) * r ^ (t + 1) := by
        rw [Nat.cast_succ, pow_succ]
        field_simp [hr.ne']
        ring

/-- Sharp asymptotic fixed-point and exponential orbit convergence theorem for a sequence of
uniformly contractive self-maps `T t : E → E` on a nonempty closed subset `X` of a Banach space
whose consecutive increments `‖T (t + 1) x - T t x‖` decay exponentially. -/
theorem nonautonomous_contraction_asymptotic_fixedPt
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {T : ℕ → E → E} (hmaps : ∀ t x, x ∈ X → T t x ∈ X)
    {L : ℝ} (hL : L < 1)
    (hlip : ∀ t x y, x ∈ X → y ∈ X → ‖T t x - T t y‖ ≤ L * ‖x - y‖)
    {C β : ℝ} (hC : 0 ≤ C) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hdiff : ∀ t x, x ∈ X → ‖T (t + 1) x - T t x‖ ≤ C * β ^ t) :
    ∃ xStar ∈ X,
      Tendsto (fun t ↦ T t xStar) atTop (𝓝 xStar) ∧
      (∀ yStar ∈ X, Tendsto (fun t ↦ T t yStar) atTop (𝓝 yStar) → yStar = xStar) ∧
      (∀ x₀ ∈ X, ∃ M : ℝ, ∃ γ : ℝ, 0 ≤ M ∧ 0 < γ ∧ γ < 1 ∧
        ∀ t : ℕ, ‖nonautonomousOrbit T x₀ t - xStar‖ ≤ M * γ ^ t) := by
  let L' : ℝ := max L 0
  have hL'_nonneg : 0 ≤ L' := le_max_right L 0
  have hL'_lt : L' < 1 := max_lt hL zero_lt_one
  have hlip' : ∀ t x y, x ∈ X → y ∈ X → ‖T t x - T t y‖ ≤ L' * ‖x - y‖ := by
    intro t x y hx hy
    exact (hlip t x y hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  generalize hr_def : max L' β = r
  have hr_pos : 0 < r := hr_def ▸ lt_of_lt_of_le hβ₀ (le_max_right L' β)
  have hr_lt : r < 1 := hr_def ▸ max_lt hL'_lt hβ₁
  let γ : ℝ := (r + 1) / 2
  have hr_lt_γ : r < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := lt_trans hr_pos hr_lt_γ
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  obtain ⟨xBase, hxBase⟩ := hX_ne
  let x : ℕ → E := nonautonomousOrbit T xBase
  have hx_mem : ∀ t, x t ∈ X := nonautonomousOrbit_mem hmaps hxBase
  let d : ℕ → ℝ := fun t ↦ ‖x (t + 1) - x t‖
  have hd_rec : ∀ t, d (t + 1) ≤ r * d t + C * r ^ t := by
    intro t
    have htri : d (t + 1) ≤
        ‖T (t + 1) (x (t + 1)) - T (t + 1) (x t)‖ + ‖T (t + 1) (x t) - T t (x t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub (T (t + 1) (x (t + 1))) (T (t + 1) (x t)) (T t (x t))
    have h1 : ‖T (t + 1) (x (t + 1)) - T (t + 1) (x t)‖ ≤ r * d t :=
      (hlip' (t + 1) (x (t + 1)) (x t) (hx_mem (t + 1)) (hx_mem t)).trans
        (mul_le_mul_of_nonneg_right (hr_def ▸ le_max_left L' β) (norm_nonneg _))
    have h2 : ‖T (t + 1) (x t) - T t (x t)‖ ≤ C * r ^ t :=
      (hdiff t (x t) (hx_mem t)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ₀.le (hr_def ▸ le_max_right L' β) t) hC)
    linarith
  have hd_le : ∀ t, d t ≤ (d 0 + (t : ℝ) * (C / r)) * r ^ t :=
    linear_recurrence_pow_bound hr_pos le_rfl hd_rec
  obtain ⟨K, hK_nonneg, hK⟩ := nat_mul_pow_le_of_nonneg_of_lt_one
    (div_nonneg hr_pos.le hγ_pos.le) ((div_lt_one hγ_pos).mpr hr_lt_γ)
  let M₀ : ℝ := d 0 + (C / r) * K
  have hM₀_nonneg : 0 ≤ M₀ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg hC hr_pos.le) hK_nonneg)
  have hd_geom : ∀ t, dist (x t) (x (t + 1)) ≤ M₀ * γ ^ t := by
    intro t
    rw [dist_comm, dist_eq_norm]
    have hpow : r ^ t = (r / γ) ^ t * γ ^ t := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero t hγ_pos.ne')]
    calc
      d t ≤ (d 0 + (t : ℝ) * (C / r)) * r ^ t := hd_le t
      _ = d 0 * r ^ t + (C / r) * ((t : ℝ) * (r / γ) ^ t) * γ ^ t := by
        rw [hpow]; ring
      _ ≤ d 0 * γ ^ t + (C / r) * K * γ ^ t := by
        gcongr
        exact hK t
      _ = M₀ * γ ^ t := by dsimp [M₀]; ring
  have hx_cauchy : CauchySeq x := cauchySeq_of_le_geometric γ M₀ hγ_lt hd_geom
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hxStar_mem : xStar ∈ X :=
    hX_closed.mem_of_tendsto hx_lim (Eventually.of_forall hx_mem)
  have hx_exp : ∀ t, ‖x t - xStar‖ ≤ (M₀ / (1 - γ)) * γ ^ t := by
    intro t
    rw [← dist_eq_norm]
    exact (dist_le_of_le_geometric_of_tendsto γ M₀ hγ_lt hd_geom hx_lim t).trans_eq
      (mul_div_right_comm M₀ (γ ^ t) (1 - γ))
  have hxStar_asymp : Tendsto (fun t ↦ T t xStar) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun t ↦ L' * ‖xStar - x t‖ + ‖x (t + 1) - xStar‖) (fun t ↦ ?_) ?_
    · calc
        ‖T t xStar - xStar‖ ≤ ‖T t xStar - T t (x t)‖ + ‖T t (x t) - xStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L' * ‖xStar - x t‖ + ‖x (t + 1) - xStar‖ := by
          gcongr
          · exact hlip' t xStar (x t) hxStar_mem (hx_mem t)
          · exact le_rfl
    · have h1 : Tendsto (fun t ↦ L' * ‖xStar - x t‖) atTop (𝓝 (L' * 0)) := by
        simp only [norm_sub_rev xStar]
        exact tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim)
      have h2 : Tendsto (fun t ↦ ‖x (t + 1) - xStar‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).comp (tendsto_add_atTop_nat 1)
      simpa using h1.add h2
  have hxStar_uniq :
      ∀ yStar ∈ X, Tendsto (fun t ↦ T t yStar) atTop (𝓝 yStar) → yStar = xStar := by
    intro yStar hyStar_mem hyStar_lim
    have hle : ‖yStar - xStar‖ ≤ L' * ‖yStar - xStar‖ := by
      refine le_of_tendsto_of_tendsto
        (Filter.Tendsto.norm (hyStar_lim.sub hxStar_asymp))
        (tendsto_const_nhds) (Eventually.of_forall fun t ↦ ?_)
      exact hlip' t yStar xStar hyStar_mem hxStar_mem
    have hzero : ‖yStar - xStar‖ = 0 := by nlinarith [norm_nonneg (yStar - xStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨xStar, hxStar_mem, hxStar_asymp, hxStar_uniq, fun y₀ hy₀ ↦ ?_⟩
  let y : ℕ → E := nonautonomousOrbit T y₀
  have hy_mem : ∀ t, y t ∈ X := nonautonomousOrbit_mem hmaps hy₀
  have hyx_le : ∀ t, ‖y t - x t‖ ≤ ‖y₀ - xBase‖ * γ ^ t := by
    intro t
    induction t with
    | zero => simp [y, x]
    | succ t ih =>
      calc
        ‖y (t + 1) - x (t + 1)‖ = ‖T t (y t) - T t (x t)‖ := rfl
        _ ≤ L' * ‖y t - x t‖ := hlip' t (y t) (x t) (hy_mem t) (hx_mem t)
        _ ≤ γ * (‖y₀ - xBase‖ * γ ^ t) :=
          mul_le_mul (le_trans (hr_def ▸ le_max_left L' β) hr_lt_γ.le) ih (norm_nonneg _)
            hγ_pos.le
        _ = ‖y₀ - xBase‖ * γ ^ (t + 1) := by rw [pow_succ]; ring
  let M : ℝ := ‖y₀ - xBase‖ + M₀ / (1 - γ)
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (norm_nonneg _) (div_nonneg hM₀_nonneg (sub_pos.mpr hγ_lt).le)
  refine ⟨M, γ, hM_nonneg, hγ_pos, hγ_lt, fun t ↦ ?_⟩
  calc
    ‖y t - xStar‖ ≤ ‖y t - x t‖ + ‖x t - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖y₀ - xBase‖ * γ ^ t + (M₀ / (1 - γ)) * γ ^ t := add_le_add (hyx_le t) (hx_exp t)
    _ = M * γ ^ t := by dsimp [M]; ring

/-- Corollary when a common fixed point `xStar ∈ X` (`∀ t, T t xStar = xStar`) exists: `xStar` is
the unique common fixed point in `X`, and every orbit initialized in `X` converges exponentially
to `xStar`. -/
theorem nonautonomous_contraction_common_fixedPt
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {X : Set E} (hX_closed : IsClosed X)
    {T : ℕ → E → E} (hmaps : ∀ t x, x ∈ X → T t x ∈ X)
    {L : ℝ} (hL : L < 1)
    (hlip : ∀ t x y, x ∈ X → y ∈ X → ‖T t x - T t y‖ ≤ L * ‖x - y‖)
    {C β : ℝ} (hC : 0 ≤ C) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hdiff : ∀ t x, x ∈ X → ‖T (t + 1) x - T t x‖ ≤ C * β ^ t)
    {xStar : E} (hxStar_mem : xStar ∈ X) (hxStar_fix : ∀ t : ℕ, T t xStar = xStar) :
    (∀ yStar ∈ X, (∀ t : ℕ, T t yStar = yStar) → yStar = xStar) ∧
    (∀ x₀ ∈ X, ∃ M : ℝ, ∃ γ : ℝ, 0 ≤ M ∧ 0 < γ ∧ γ < 1 ∧
      ∀ t : ℕ, ‖nonautonomousOrbit T x₀ t - xStar‖ ≤ M * γ ^ t) := by
  obtain ⟨xLim, _, _, huniq, hexp⟩ :=
    nonautonomous_contraction_asymptotic_fixedPt ⟨xStar, hxStar_mem⟩ hX_closed hmaps hL hlip
      hC hβ₀ hβ₁ hdiff
  have hxLim_eq : xStar = xLim :=
    huniq xStar hxStar_mem (by simp only [hxStar_fix]; exact tendsto_const_nhds)
  subst hxLim_eq
  refine ⟨fun yStar hyStar hyFix ↦ ?_, hexp⟩
  exact huniq yStar hyStar (by simp only [hyFix]; exact tendsto_const_nhds)

/-- Counterexample showing that a uniform contraction with exponentially decaying increments
`‖T (t + 1) x - T t x‖ ≤ C * β ^ t` need not possess a common fixed point `∀ t, T t xStar = xStar`:
on `X = ℝ`, `T t x = (1 / 2) * x + (1 / 2) ^ t` satisfies all hypotheses with `L = 1 / 2`,
`C = 1`, `β = 1 / 2`, yet `T 0 xStar = xStar` forces `xStar = 2` while `T 1 xStar = xStar`
forces `xStar = 1`. -/
theorem nonautonomous_contraction_no_common_fixedPt_example :
    let T : ℕ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) ^ t
    (Set.univ : Set ℝ).Nonempty ∧
    IsClosed (Set.univ : Set ℝ) ∧
    (∀ t x, x ∈ (Set.univ : Set ℝ) → T t x ∈ (Set.univ : Set ℝ)) ∧
    (1 / 2 : ℝ) < 1 ∧
    (∀ t x y, x ∈ (Set.univ : Set ℝ) → y ∈ (Set.univ : Set ℝ) →
      ‖T t x - T t y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (∀ t x, x ∈ (Set.univ : Set ℝ) → ‖T (t + 1) x - T t x‖ ≤ 1 * (1 / 2 : ℝ) ^ t) ∧
    ¬ ∃ xStar : ℝ, ∀ t : ℕ, T t xStar = xStar := by
  dsimp only
  refine ⟨Set.univ_nonempty, isClosed_univ, fun _ _ _ ↦ trivial, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro t x y _ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) ^ t) - ((1 / 2 : ℝ) * y + (1 / 2 : ℝ) ^ t) =
        (1 / 2 : ℝ) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · intro t x _
    rw [Real.norm_eq_abs, one_mul]
    have hsub : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) ^ (t + 1)) - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) ^ t) =
        -((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) := by rw [pow_succ]; ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
    linarith
  · rintro ⟨xStar, hfix⟩
    have h0 := hfix 0
    have h1 := hfix 1
    norm_num at h0 h1
    linarith

/-! ### Bias-correction disturbance estimates (Section 3, Step 4) -/

private lemma abs_biasCorrectionFactor_sub_one_le {cfg : AdamParams}
    (hcfg : HasStrictAdamDecay cfg) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ t : ℕ, |biasCorrectionFactor cfg t - 1| ≤ C₀ * (max cfg.beta1 cfg.beta2) ^ t := by
  rcases hcfg with ⟨_, hb1₀, hb1₁, hb2₀, hb2₁⟩
  let β : ℝ := max cfg.beta1 cfg.beta2
  have hβ_nonneg : 0 ≤ β := le_trans hb1₀.le (le_max_left _ _)
  have hβ_lt : β < 1 := max_lt hb1₁ hb2₁
  have h1b1_pos : 0 < 1 - cfg.beta1 := sub_pos.mpr hb1₁
  refine ⟨2 * β / (1 - cfg.beta1), by positivity, fun t ↦ ?_⟩
  let u : ℝ := cfg.beta2 ^ (t + 1)
  let v : ℝ := cfg.beta1 ^ (t + 1)
  have hu_pos : 0 < u := pow_pos hb2₀ (t + 1)
  have hu_lt : u < 1 := pow_lt_one₀ hb2₀.le hb2₁ (Nat.succ_ne_zero t)
  have hv_pos : 0 < v := pow_pos hb1₀ (t + 1)
  have hv_le_b1 : v ≤ cfg.beta1 := pow_le_of_le_one hb1₀.le hb1₁.le (Nat.succ_ne_zero t)
  have h1v_pos : 0 < 1 - v := by linarith
  have hs_nonneg : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
  have hs_le_one : Real.sqrt (1 - u) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hs_diff : 1 - Real.sqrt (1 - u) ≤ u := by
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    nlinarith
  have hnum : |Real.sqrt (1 - u) - 1 + v| ≤ 2 * β * β ^ t := by
    have habs : |Real.sqrt (1 - u) - 1| = 1 - Real.sqrt (1 - u) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs_le_one)]
      ring
    calc
      |Real.sqrt (1 - u) - 1 + v| ≤ |Real.sqrt (1 - u) - 1| + |v| := abs_add_le _ _
      _ = (1 - Real.sqrt (1 - u)) + v := by rw [habs, abs_of_pos hv_pos]
      _ ≤ u + v := by linarith
      _ ≤ β ^ (t + 1) + β ^ (t + 1) :=
        add_le_add (pow_le_pow_left₀ hb2₀.le (le_max_right _ _) (t + 1))
          (pow_le_pow_left₀ hb1₀.le (le_max_left _ _) (t + 1))
      _ = 2 * β * β ^ t := by rw [pow_succ]; ring
  have hrew : biasCorrectionFactor cfg t - 1 = (Real.sqrt (1 - u) - 1 + v) / (1 - v) := by
    rw [biasCorrectionFactor_def]
    dsimp [u, v]
    rw [div_sub_one h1v_pos.ne']
    ring
  rw [hrew, abs_div, abs_of_pos h1v_pos]
  calc
    |Real.sqrt (1 - u) - 1 + v| / (1 - v) ≤ (2 * β * β ^ t) / (1 - cfg.beta1) :=
      div_le_div₀ (by positivity) hnum h1b1_pos (by linarith)
    _ = (2 * β / (1 - cfg.beta1)) * β ^ t := by ring

/-- Exponential decay of the bias-correction multiplier `√(1 - β₂^(t+1)) / (1 - β₁^(t+1)) - 1`
for `β₁, β₂ ∈ (0, 1)`. -/
theorem biasCorrectionFactor_sub_one_exp_bound {cfg : AdamParams}
    (hcfg : HasStrictAdamDecay cfg) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ t : ℕ, |biasCorrectionFactor cfg t - 1| ≤ C₀ * β ^ t := by
  obtain ⟨C₀, hC₀, hbound⟩ := abs_biasCorrectionFactor_sub_one_le hcfg
  rcases hcfg with ⟨_, hb1₀, hb1₁, _, hb2₁⟩
  refine ⟨C₀, hC₀, max cfg.beta1 cfg.beta2, lt_of_lt_of_le hb1₀ (le_max_left _ _),
    max_lt hb1₁ hb2₁, hbound⟩

private lemma abs_firstMoment_step_le {cfg : AdamParams} (hb1₀ : 0 < cfg.beta1)
    (hb1₁ : cfg.beta1 < 1) {c R u w : ℝ} (hu : |u| ≤ R) (hw : |w| ≤ R) :
    |cfg.beta1 * u + (1 - cfg.beta1) * (c * w)| ≤ (cfg.beta1 + (1 - cfg.beta1) * |c|) * R := by
  calc
    |cfg.beta1 * u + (1 - cfg.beta1) * (c * w)|
        ≤ |cfg.beta1 * u| + |(1 - cfg.beta1) * (c * w)| := abs_add_le _ _
    _ = cfg.beta1 * |u| + (1 - cfg.beta1) * (|c| * |w|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb1₀, abs_of_pos (sub_pos.mpr hb1₁)]
    _ ≤ cfg.beta1 * R + (1 - cfg.beta1) * (|c| * R) := by gcongr
    _ = (cfg.beta1 + (1 - cfg.beta1) * |c|) * R := by ring

/-- Single-step perturbation bound `‖T(t, x) - T̄(x)‖ ≤ C₁ * (max β₁ β₂) ^ t` for the scalar
quadratic Adam map on `‖x‖ ≤ R` when the second-moment denominator satisfies `η ≤ v' + ε` with
`η > 0`. -/
theorem quadNonautonomousMap_sub_autonomous_bound {cfg : AdamParams}
    (hcfg : HasStrictAdamDecay cfg) (c R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (t : ℕ) (x : Fin 3 → ℝ),
      ‖x‖ ≤ R →
      η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps →
      ‖quadNonautonomousMap cfg c t x - quadAutonomousMap cfg c x‖ ≤
        C₁ * (max cfg.beta1 cfg.beta2) ^ t := by
  obtain ⟨C₀, hC₀, hcorr⟩ := abs_biasCorrectionFactor_sub_one_le hcfg
  rcases hcfg with ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩
  let β : ℝ := max cfg.beta1 cfg.beta2
  have hβ_nonneg : 0 ≤ β := le_trans hb1₀.le (le_max_left _ _)
  let M : ℝ := (cfg.beta1 + (1 - cfg.beta1) * |c|) * R
  have hM_nonneg : 0 ≤ M := mul_nonneg (by nlinarith [abs_nonneg c]) hR
  let C₁ : ℝ := cfg.lr * C₀ * (M / Real.sqrt η)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  refine ⟨C₁, hC₁_nonneg, fun t x hx hden ↦ ?_⟩
  rw [quadNonautonomousMap_eq_add, add_sub_cancel_left]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₁_nonneg (pow_nonneg hβ_nonneg t))]
  intro i
  fin_cases i
  · change |quadBiasPerturbation cfg c t x 0| ≤ C₁ * β ^ t
    rw [quadBiasPerturbation_zero, abs_zero]
    positivity
  · change |quadBiasPerturbation cfg c t x 1| ≤ C₁ * β ^ t
    rw [quadBiasPerturbation_one, abs_zero]
    positivity
  · change |quadBiasPerturbation cfg c t x 2| ≤ C₁ * β ^ t
    rw [quadBiasPerturbation_two]
    have hm : |cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)| ≤ M :=
      abs_firstMoment_step_le hb1₀ hb1₁ ((norm_le_pi_norm x 0).trans hx)
        ((norm_le_pi_norm x 2).trans hx)
    have hs_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hs_le : Real.sqrt η ≤
        Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps) :=
      Real.sqrt_le_sqrt hden
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hlr,
      abs_of_pos (lt_of_lt_of_le hs_pos hs_le)]
    calc
      cfg.lr * |biasCorrectionFactor cfg t - 1| *
          (|cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)| /
            Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps))
        ≤ cfg.lr * (C₀ * β ^ t) * (M / Real.sqrt η) := by
          gcongr
          exact hcorr t
      _ = C₁ * β ^ t := by dsimp [C₁]; ring

/-- Two-step disturbance estimate `‖T(t + 1, T(t, x)) - T̄(T̄(x))‖ ≤ C₂ * (max β₁ β₂) ^ t`
for the scalar quadratic Adam map on `‖x‖ ≤ R` when `0 ≤ ε` and the first two autonomous
second-moment denominators are bounded below by `η > 0`. -/
theorem quadNonautonomousMap_iter2_sub_autonomous_bound {cfg : AdamParams}
    (hcfg : HasStrictAdamDecay cfg) (heps : 0 ≤ cfg.eps)
    (c R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (t : ℕ) (x : Fin 3 → ℝ),
      ‖x‖ ≤ R →
      η ≤ cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps →
      η ≤ cfg.beta2 * (quadAutonomousMap cfg c x) 1 +
        (1 - cfg.beta2) * (c * (quadAutonomousMap cfg c x) 2) ^ 2 + cfg.eps →
      ‖quadNonautonomousMap cfg c (t + 1) (quadNonautonomousMap cfg c t x) -
          quadAutonomousMap cfg c (quadAutonomousMap cfg c x)‖ ≤
        C₂ * (max cfg.beta1 cfg.beta2) ^ t := by
  obtain ⟨C₁, hC₁, hstep1⟩ := quadNonautonomousMap_sub_autonomous_bound hcfg c R η hR hη
  have ⟨hlr, hb1₀, hb1₁, hb2₀, hb2₁⟩ := hcfg
  let β : ℝ := max cfg.beta1 cfg.beta2
  have hβ_nonneg : 0 ≤ β := le_trans hb1₀.le (le_max_left _ _)
  have hβ_lt : β < 1 := max_lt hb1₁ hb2₁
  let M : ℝ := (cfg.beta1 + (1 - cfg.beta1) * |c|) * R
  have hM_nonneg : 0 ≤ M := mul_nonneg (by nlinarith [abs_nonneg c]) hR
  let Ry : ℝ := max (max M (cfg.beta2 * R + (1 - cfg.beta2) * (|c| * R) ^ 2))
    (R + cfg.lr * (M / Real.sqrt η))
  have hRy_nonneg : 0 ≤ Ry := le_trans hM_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))
  let Rz : ℝ := Ry + C₁
  have hRz_nonneg : 0 ≤ Rz := add_nonneg hRy_nonneg hC₁
  obtain ⟨C₁', hC₁', hstep2⟩ :=
    quadNonautonomousMap_sub_autonomous_bound hcfg c Rz (cfg.beta2 * η) hRz_nonneg
      (mul_pos hb2₀ hη)
  let My : ℝ := (cfg.beta1 + (1 - cfg.beta1) * |c|) * Ry
  have hMy_nonneg : 0 ≤ My := mul_nonneg (by nlinarith [abs_nonneg c]) hRy_nonneg
  let K₀ : ℝ := (1 - cfg.beta1) * |c| * C₁
  let K₁ : ℝ := (1 - cfg.beta2) * c ^ 2 * (Rz + Ry) * C₁
  let sη : ℝ := Real.sqrt η
  let sbη : ℝ := Real.sqrt (cfg.beta2 * η)
  let K₂ : ℝ := C₁ + cfg.lr * (K₀ / sbη + My * K₁ / (sbη * sη * (sη + sbη)))
  let C₂ : ℝ := C₁' + max (max K₀ K₁) K₂
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp [K₀]; have := sub_pos.mpr hb1₁; positivity
  have hK₁_nonneg : 0 ≤ K₁ := by dsimp [K₁]; have := sub_pos.mpr hb2₁; positivity
  have hsη_pos : 0 < sη := Real.sqrt_pos.mpr hη
  have hsbη_pos : 0 < sbη := Real.sqrt_pos.mpr (mul_pos hb2₀ hη)
  have hK₂_nonneg : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp [C₂]
    exact add_nonneg hC₁' (le_trans hK₂_nonneg (le_max_right _ _))
  refine ⟨C₂, hC₂_nonneg, fun t x hx hden₁ hden₂ ↦ ?_⟩
  let y : Fin 3 → ℝ := quadAutonomousMap cfg c x
  let z : Fin 3 → ℝ := quadNonautonomousMap cfg c t x
  have hy_norm : ‖y‖ ≤ Ry := by
    rw [pi_norm_le_iff_of_nonneg hRy_nonneg]
    have hx0 : |x 0| ≤ R := (norm_le_pi_norm x 0).trans hx
    have hx1 : |x 1| ≤ R := (norm_le_pi_norm x 1).trans hx
    have hx2 : |x 2| ≤ R := (norm_le_pi_norm x 2).trans hx
    have hm : |cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)| ≤ M :=
      abs_firstMoment_step_le hb1₀ hb1₁ hx0 hx2
    intro i
    fin_cases i
    · change |quadAutonomousMap cfg c x 0| ≤ Ry
      rw [quadAutonomousMap_zero]
      exact hm.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · change |quadAutonomousMap cfg c x 1| ≤ Ry
      rw [quadAutonomousMap_one]
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      calc
        |cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2|
            ≤ |cfg.beta2 * x 1| + |(1 - cfg.beta2) * (c * x 2) ^ 2| := abs_add_le _ _
        _ = cfg.beta2 * |x 1| + (1 - cfg.beta2) * (|c| * |x 2|) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_of_pos hb2₀, abs_of_pos (sub_pos.mpr hb2₁)]
        _ ≤ cfg.beta2 * R + (1 - cfg.beta2) * (|c| * R) ^ 2 := by gcongr
    · change |quadAutonomousMap cfg c x 2| ≤ Ry
      rw [quadAutonomousMap_two]
      refine le_trans ?_ (le_max_right _ _)
      calc
        |x 2 - cfg.lr * ((cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)) /
            Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps))|
          ≤ |x 2| + cfg.lr * (|cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)| /
              Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps)) := by
            calc
              _ ≤ |x 2| + |cfg.lr * ((cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)) /
                  Real.sqrt (cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps))| :=
                abs_sub _ _
              _ = _ := by
                rw [abs_mul, abs_div, abs_of_pos hlr,
                  abs_of_pos (lt_of_lt_of_le hsη_pos (Real.sqrt_le_sqrt hden₁))]
        _ ≤ R + cfg.lr * (M / Real.sqrt η) := by gcongr
  have hzy_norm : ‖z - y‖ ≤ C₁ * β ^ t := hstep1 t x hx hden₁
  have hz_norm : ‖z‖ ≤ Rz := by
    calc
      ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm] using norm_add_le y (z - y)
      _ ≤ Ry + C₁ * β ^ t := add_le_add hy_norm hzy_norm
      _ ≤ Ry + C₁ * 1 := by
        gcongr
        exact pow_le_one₀ hβ_nonneg hβ_lt.le
      _ = Rz := by dsimp [Rz]; ring
  have hz_den : cfg.beta2 * η ≤ cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2 + cfg.eps := by
    have hz1 : z 1 = y 1 := rfl
    have hy1_eps : η ≤ y 1 + cfg.eps := hden₁
    have hsq : 0 ≤ (1 - cfg.beta2) * (c * z 2) ^ 2 :=
      mul_nonneg (sub_pos.mpr hb2₁).le (sq_nonneg _)
    nlinarith
  have hpart1 : ‖quadNonautonomousMap cfg c (t + 1) z - quadAutonomousMap cfg c z‖ ≤
      C₁' * β ^ t := by
    calc
      ‖quadNonautonomousMap cfg c (t + 1) z - quadAutonomousMap cfg c z‖
          ≤ C₁' * β ^ (t + 1) := hstep2 (t + 1) z hz_norm hz_den
      _ ≤ C₁' * β ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ_nonneg hβ_lt.le (Nat.le_succ t)) hC₁'
  have hzy2 : |z 2 - y 2| ≤ C₁ * β ^ t := (norm_le_pi_norm (z - y) 2).trans hzy_norm
  have hpart2 : ‖quadAutonomousMap cfg c z - quadAutonomousMap cfg c y‖ ≤
      max (max K₀ K₁) K₂ * β ^ t := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans hK₂_nonneg (le_max_right _ _))
      (pow_nonneg hβ_nonneg t))]
    have hz0 : z 0 = y 0 := rfl
    have hz1 : z 1 = y 1 := rfl
    have hy0_abs : |y 0| ≤ Ry := (norm_le_pi_norm y 0).trans hy_norm
    have hy2_abs : |y 2| ≤ Ry := (norm_le_pi_norm y 2).trans hy_norm
    have hz2_abs : |z 2| ≤ Rz := (norm_le_pi_norm z 2).trans hz_norm
    have hv_diff :
        |(cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2 + cfg.eps) -
          (cfg.beta2 * y 1 + (1 - cfg.beta2) * (c * y 2) ^ 2 + cfg.eps)| ≤ K₁ * β ^ t := by
      have hfactor :
          (cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2 + cfg.eps) -
            (cfg.beta2 * y 1 + (1 - cfg.beta2) * (c * y 2) ^ 2 + cfg.eps) =
          (1 - cfg.beta2) * c ^ 2 * (z 2 + y 2) * (z 2 - y 2) := by
        rw [hz1]; ring
      rw [hfactor, abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hb2₁), abs_pow, sq_abs c]
      have hsum : |z 2 + y 2| ≤ Rz + Ry := (abs_add_le _ _).trans (add_le_add hz2_abs hy2_abs)
      calc
        (1 - cfg.beta2) * c ^ 2 * |z 2 + y 2| * |z 2 - y 2|
            ≤ (1 - cfg.beta2) * c ^ 2 * (Rz + Ry) * (C₁ * β ^ t) := by gcongr
        _ = K₁ * β ^ t := by dsimp [K₁]; ring
    intro i
    fin_cases i
    · change |quadAutonomousMap cfg c z 0 - quadAutonomousMap cfg c y 0| ≤
        max (max K₀ K₁) K₂ * β ^ t
      rw [quadAutonomousMap_zero, quadAutonomousMap_zero]
      have hsub0 : (cfg.beta1 * z 0 + (1 - cfg.beta1) * (c * z 2)) -
          (cfg.beta1 * y 0 + (1 - cfg.beta1) * (c * y 2)) =
          (1 - cfg.beta1) * c * (z 2 - y 2) := by rw [hz0]; ring
      rw [hsub0, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hb1₁)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left K₀ K₁) (le_max_left _ K₂)) (pow_nonneg hβ_nonneg t))
      calc
        (1 - cfg.beta1) * |c| * |z 2 - y 2| ≤ (1 - cfg.beta1) * |c| * (C₁ * β ^ t) := by gcongr
        _ = K₀ * β ^ t := by dsimp [K₀]; ring
    · change |quadAutonomousMap cfg c z 1 - quadAutonomousMap cfg c y 1| ≤
        max (max K₀ K₁) K₂ * β ^ t
      rw [quadAutonomousMap_one, quadAutonomousMap_one]
      have hsub1 : (cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2) -
          (cfg.beta2 * y 1 + (1 - cfg.beta2) * (c * y 2) ^ 2) =
          (cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2 + cfg.eps) -
            (cfg.beta2 * y 1 + (1 - cfg.beta2) * (c * y 2) ^ 2 + cfg.eps) := by ring
      rw [hsub1]
      exact hv_diff.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right K₀ K₁) (le_max_left _ K₂)) (pow_nonneg hβ_nonneg t))
    · change |quadAutonomousMap cfg c z 2 - quadAutonomousMap cfg c y 2| ≤
        max (max K₀ K₁) K₂ * β ^ t
      rw [quadAutonomousMap_two, quadAutonomousMap_two]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ K₂) (pow_nonneg hβ_nonneg t))
      set mz : ℝ := cfg.beta1 * z 0 + (1 - cfg.beta1) * (c * z 2)
      set my : ℝ := cfg.beta1 * y 0 + (1 - cfg.beta1) * (c * y 2)
      set vz : ℝ := cfg.beta2 * z 1 + (1 - cfg.beta2) * (c * z 2) ^ 2 + cfg.eps
      set vy : ℝ := cfg.beta2 * y 1 + (1 - cfg.beta2) * (c * y 2) ^ 2 + cfg.eps
      set sz : ℝ := Real.sqrt vz
      set sy : ℝ := Real.sqrt vy
      have hsz_ge : sbη ≤ sz := Real.sqrt_le_sqrt hz_den
      have hsy_ge : sη ≤ sy := Real.sqrt_le_sqrt hden₂
      have hsz_pos : 0 < sz := lt_of_lt_of_le hsbη_pos hsz_ge
      have hsy_pos : 0 < sy := lt_of_lt_of_le hsη_pos hsy_ge
      have hmy_abs : |my| ≤ My := abs_firstMoment_step_le hb1₀ hb1₁ hy0_abs hy2_abs
      have hm_diff : |mz - my| ≤ K₀ * β ^ t := by
        have hsubm : mz - my = (1 - cfg.beta1) * c * (z 2 - y 2) := by
          dsimp [mz, my]; rw [hz0]; ring
        rw [hsubm, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hb1₁)]
        calc
          (1 - cfg.beta1) * |c| * |z 2 - y 2| ≤ (1 - cfg.beta1) * |c| * (C₁ * β ^ t) := by gcongr
          _ = K₀ * β ^ t := by dsimp [K₀]; ring
      have hs_diff : |sy - sz| ≤ (K₁ / (sη + sbη)) * β ^ t := by
        have hsq_id : (sy - sz) * (sy + sz) = vy - vz := by
          have h1 : sy ^ 2 = vy := Real.sq_sqrt (le_trans hη.le hden₂)
          have h2 : sz ^ 2 = vz := Real.sq_sqrt (le_trans (mul_pos hb2₀ hη).le hz_den)
          calc
            (sy - sz) * (sy + sz) = sy ^ 2 - sz ^ 2 := by ring
            _ = vy - vz := by rw [h1, h2]
        have hsum_pos : 0 < sy + sz := add_pos hsy_pos hsz_pos
        have hsy_sz : sy - sz = (vy - vz) / (sy + sz) :=
          eq_div_of_mul_eq hsum_pos.ne' hsq_id
        rw [hsy_sz, abs_div, abs_of_pos hsum_pos, abs_sub_comm]
        calc
          |vz - vy| / (sy + sz) ≤ (K₁ * β ^ t) / (sη + sbη) :=
            div_le_div₀ (by positivity) hv_diff (add_pos hsη_pos hsbη_pos)
              (add_le_add hsy_ge hsz_ge)
          _ = (K₁ / (sη + sbη)) * β ^ t := by ring
      have hquot : |mz / sz - my / sy| ≤
          (K₀ / sbη + My * K₁ / (sbη * sη * (sη + sbη))) * β ^ t := by
        have hid : mz / sz - my / sy = (mz - my) / sz + my * (sy - sz) / (sz * sy) := by
          field_simp [hsz_pos.ne', hsy_pos.ne']
          ring
        rw [hid]
        calc
          |(mz - my) / sz + my * (sy - sz) / (sz * sy)|
              ≤ |(mz - my) / sz| + |my * (sy - sz) / (sz * sy)| := abs_add_le _ _
          _ = |mz - my| / sz + |my| * |sy - sz| / (sz * sy) := by
            rw [abs_div, abs_of_pos hsz_pos, abs_div, abs_mul, abs_of_pos (mul_pos hsz_pos hsy_pos)]
          _ ≤ (K₀ * β ^ t) / sbη + My * ((K₁ / (sη + sbη)) * β ^ t) / (sbη * sη) := by
            gcongr
          _ = (K₀ / sbη + My * K₁ / (sbη * sη * (sη + sbη))) * β ^ t := by
            field_simp [hsbη_pos.ne', hsη_pos.ne', (add_pos hsη_pos hsbη_pos).ne']
      have hstep_id : (z 2 - cfg.lr * (mz / sz)) - (y 2 - cfg.lr * (my / sy)) =
          (z 2 - y 2) - cfg.lr * (mz / sz - my / sy) := by ring
      rw [hstep_id]
      calc
        |(z 2 - y 2) - cfg.lr * (mz / sz - my / sy)|
            ≤ |z 2 - y 2| + |cfg.lr * (mz / sz - my / sy)| := abs_sub _ _
        _ = |z 2 - y 2| + cfg.lr * |mz / sz - my / sy| := by rw [abs_mul, abs_of_pos hlr]
        _ ≤ C₁ * β ^ t + cfg.lr * ((K₀ / sbη + My * K₁ / (sbη * sη * (sη + sbη))) * β ^ t) :=
          add_le_add hzy2 (mul_le_mul_of_nonneg_left hquot hlr.le)
        _ = K₂ * β ^ t := by dsimp [K₂]; ring
  calc
    ‖quadNonautonomousMap cfg c (t + 1) z - quadAutonomousMap cfg c y‖
        ≤ ‖quadNonautonomousMap cfg c (t + 1) z - quadAutonomousMap cfg c z‖ +
            ‖quadAutonomousMap cfg c z - quadAutonomousMap cfg c y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁' * β ^ t + max (max K₀ K₁) K₂ * β ^ t := add_le_add hpart1 hpart2
    _ = C₂ * β ^ t := by dsimp [C₂]; ring

end Papers.arxiv_2210_02070
