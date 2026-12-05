module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2206_14102.BernsteinKantorovich

/-!
# Szász–Mirakjan–Kantorovich Operators `S_n` on `[0, ∞)`

Formalization of the Szász–Mirakjan–Kantorovich operators `S_n` acting on the vector sublattices
`ℛ_{loc,b}([0, ∞))` and `ℛ_{loc,2}([0, ∞))` from Section 6 of Sorin G. Gal and Constantin P.
Niculescu, *Korovkin type theorems for weakly nonlinear and monotone operators*
(`arXiv:2206.14102v1`), including Poisson basis moments, quadratic-growth series convergence,
weak nonlinearity and monotonicity, exact closed-form evaluations on `{1, id, -id, id^2}`, and
pointwise/a.e. convergence at continuity points of `f ∈ ℛ_{loc,b}([0, ∞))`
(Section 6 Theorem, lines 1122–1126).

## Main declarations

- `extendIci`, `IsLocallyRiemannIci`, `riemannLocBoundedSublattice`, `riemannLocQuadSublattice`:
  the sublattices `ℛ_{loc,b}([0, ∞))` and `ℛ_{loc,2}([0, ∞))` of locally Riemann-integrable
  functions on `[0, ∞)` with bounded or quadratic growth.
- `szaszSubIcc`, `szaszWeight`: Szász subintervals `[k/n, (k+1)/n]` and Poisson weights.
- `szaszMirakjanKantorovich`, `szaszMirakjanKantorovich_props`,
  `szaszMirakjanKantorovich_test_eq`, `tendsto_szaszMirakjanKantorovich_test`: the operator `S_n`
  and its test-function convergence on `{1, ±id, id^2}`.
- `tendsto_szaszMirakjanKantorovich_of_continuousAt`, `tendsto_ae_szaszMirakjanKantorovich`:
  pointwise convergence of `S_n(f)(x) → f(x)` at every point `x ∈ [0, ∞)` of continuity of
  `f ∈ ℛ_{loc,b}([0, ∞))` (Section 6 Theorem, lines 1122–1126).

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 6 (lines 1107–1126):
  Szász–Mirakjan–Kantorovich operators `S_n` and Theorem on `ℛ_{loc,b}([0, ∞))`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal NNReal BoxIntegral

namespace Papers.arxiv_2206_14102

/-! ### 1. `ℛ_{loc,b}([0, ∞))`, `ℛ_{loc,2}([0, ∞))`, and Szász Poisson Weights -/

/-- Projection extension of `f : Set.Ici (0 : ℝ) → ℝ` to `ℝ → ℝ` via clamping onto `[0, ∞)`. -/
def extendIci (f : Set.Ici (0 : ℝ) → ℝ) (t : ℝ) : ℝ := f ⟨max 0 t, le_max_left 0 t⟩

theorem extendIci_def (f : Set.Ici (0 : ℝ) → ℝ) (t : ℝ) :
    extendIci f t = f ⟨max 0 t, le_max_left 0 t⟩ := rfl

@[simp, grind =]
lemma extendIci_of_nonneg {f : Set.Ici (0 : ℝ) → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    extendIci f t = f ⟨t, ht⟩ := by
  rw [extendIci]; congr 1; exact Subtype.ext (max_eq_right ht)

/-- Local Riemann integrability on `[0, ∞)` via `TauCeti.BoxIntegral.intervalBox`. -/
def IsLocallyRiemannIci (f : Set.Ici (0 : ℝ) → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → ∀ hab : a < b,
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox a b hab)
      BoxIntegral.IntegrationParams.Riemann (fun y : Fin 1 → ℝ ↦ extendIci f (y 0))
      volume.toBoxAdditive.toSMul

/-- The vector sublattice `ℛ_{loc,b}([0, ∞))` of bounded locally Riemann-integrable functions. -/
noncomputable def riemannLocBoundedSublattice : VectorSublattice (Set.Ici (0 : ℝ) → ℝ) where
  carrier := {f : Set.Ici (0 : ℝ) → ℝ |
    (∃ M : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M) ∧ IsLocallyRiemannIci f}
  zero_mem' := ⟨⟨0, fun _ ↦ by simp⟩, fun a b _ hab ↦
    BoxIntegral.integrable_riemann_const (TauCeti.BoxIntegral.intervalBox a b hab) 0⟩
  add_mem' := fun {f g} ⟨⟨Mf, hMf⟩, hrf⟩ ⟨⟨Mg, hMg⟩, hrg⟩ ↦
    ⟨⟨Mf + Mg, fun t ↦ (abs_add_le _ _).trans (add_le_add (hMf t) (hMg t))⟩, fun a b ha hab ↦
      (hrf a b ha hab).add (hrg a b ha hab)⟩
  smul_mem' := fun c {f} ⟨⟨Mf, hMf⟩, hrf⟩ ↦
    ⟨⟨|c| * Mf, fun t ↦ by rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact
      mul_le_mul_of_nonneg_left (hMf t) (abs_nonneg c)⟩, fun a b ha hab ↦ (hrf a b ha hab).smul c⟩
  sup_mem' := fun {f g} ⟨⟨Mf, hMf⟩, hrf⟩ ⟨⟨Mg, hMg⟩, hrg⟩ ↦
    ⟨⟨max Mf Mg, fun t ↦ by
      rcases le_total (f t) (g t) with hle | hge
      · rw [Pi.sup_apply, sup_eq_right.mpr hle]; exact (hMg t).trans (le_max_right _ _)
      · rw [Pi.sup_apply, sup_eq_left.mpr hge]; exact (hMf t).trans (le_max_left _ _)⟩,
      fun a b ha hab ↦ (hrf a b ha hab).sup_riemann (hrg a b ha hab)⟩
  inf_mem' := fun {f g} ⟨⟨Mf, hMf⟩, hrf⟩ ⟨⟨Mg, hMg⟩, hrg⟩ ↦
    ⟨⟨max Mf Mg, fun t ↦ by
      rcases le_total (f t) (g t) with hle | hge
      · rw [Pi.inf_apply, inf_eq_left.mpr hle]; exact (hMf t).trans (le_max_left _ _)
      · rw [Pi.inf_apply, inf_eq_right.mpr hge]; exact (hMg t).trans (le_max_right _ _)⟩,
      fun a b ha hab ↦ (hrf a b ha hab).inf_riemann (hrg a b ha hab)⟩

/-- The vector sublattice `ℛ_{loc,2}([0, ∞))` of locally Riemann-integrable functions with
quadratic growth `|f t| ≤ C * (1 + t^2)`. -/
noncomputable def riemannLocQuadSublattice : VectorSublattice (Set.Ici (0 : ℝ) → ℝ) where
  carrier := {f : Set.Ici (0 : ℝ) → ℝ |
    (∃ C : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ C * (1 + (t : ℝ) ^ 2)) ∧ IsLocallyRiemannIci f}
  zero_mem' := ⟨⟨0, fun _ ↦ by simp⟩, fun a b _ hab ↦
    BoxIntegral.integrable_riemann_const (TauCeti.BoxIntegral.intervalBox a b hab) 0⟩
  add_mem' := fun {f g} ⟨⟨Cf, hCf⟩, hrf⟩ ⟨⟨Cg, hCg⟩, hrg⟩ ↦
    ⟨⟨Cf + Cg, fun t ↦ (abs_add_le _ _).trans (by linarith [hCf t, hCg t])⟩, fun a b ha hab ↦
      (hrf a b ha hab).add (hrg a b ha hab)⟩
  smul_mem' := fun c {f} ⟨⟨Cf, hCf⟩, hrf⟩ ↦
    ⟨⟨|c| * Cf, fun t ↦ by rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]; exact
      mul_le_mul_of_nonneg_left (hCf t) (abs_nonneg c)⟩, fun a b ha hab ↦ (hrf a b ha hab).smul c⟩
  sup_mem' := fun {f g} ⟨⟨Cf, hCf⟩, hrf⟩ ⟨⟨Cg, hCg⟩, hrg⟩ ↦
    ⟨⟨max Cf Cg, fun t ↦ by
      have h1t : 0 ≤ 1 + (t : ℝ) ^ 2 := by positivity
      rcases le_total (f t) (g t) with hle | hge
      · rw [Pi.sup_apply, sup_eq_right.mpr hle]
        exact (hCg t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1t)
      · rw [Pi.sup_apply, sup_eq_left.mpr hge]
        exact (hCf t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1t)⟩,
      fun a b ha hab ↦ (hrf a b ha hab).sup_riemann (hrg a b ha hab)⟩
  inf_mem' := fun {f g} ⟨⟨Cf, hCf⟩, hrf⟩ ⟨⟨Cg, hCg⟩, hrg⟩ ↦
    ⟨⟨max Cf Cg, fun t ↦ by
      have h1t : 0 ≤ 1 + (t : ℝ) ^ 2 := by positivity
      rcases le_total (f t) (g t) with hle | hge
      · rw [Pi.inf_apply, inf_eq_left.mpr hle]
        exact (hCf t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1t)
      · rw [Pi.inf_apply, inf_eq_right.mpr hge]
        exact (hCg t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1t)⟩,
      fun a b ha hab ↦ (hrf a b ha hab).inf_riemann (hrg a b ha hab)⟩

/-- Every bounded locally Riemann-integrable function belongs to `riemannLocQuadSublattice`. -/
theorem riemannLocBoundedSublattice_subset_quad {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocBoundedSublattice) : f ∈ riemannLocQuadSublattice := by
  change (∃ M, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M) ∧ IsLocallyRiemannIci f at hf
  rcases hf with ⟨⟨M, hM⟩, hriem⟩
  exact ⟨⟨max M 0, fun t ↦ ((hM t).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_right (le_max_right _ _) (by linarith [sq_nonneg (t : ℝ)]))⟩, hriem⟩

/-- Every continuous function on `[0, ∞)` with quadratic growth belongs to
`riemannLocQuadSublattice`. -/
theorem continuous_mem_riemannLocQuad {f : Set.Ici (0 : ℝ) → ℝ} (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ C * (1 + (t : ℝ) ^ 2)) :
    f ∈ riemannLocQuadSublattice :=
  ⟨hb, fun _ _ _ _ ↦ BoxIntegral.integrable_riemann_of_continuousOn
    ((hf.comp ((continuous_const.max (continuous_apply 0)).subtype_mk _)).continuousOn)⟩

/-- Every continuous bounded function on `[0, ∞)` belongs to `riemannLocBoundedSublattice`. -/
theorem continuous_mem_riemannLocBounded {f : Set.Ici (0 : ℝ) → ℝ} (hf : Continuous f)
    (hb : ∃ M : ℝ, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ M) : f ∈ riemannLocBoundedSublattice :=
  ⟨hb, (continuous_mem_riemannLocQuad hf ⟨max hb.choose 0, fun t ↦
    ((hb.choose_spec t).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_max_right _ _) (by linarith [sq_nonneg (t : ℝ)]))⟩).2⟩

/-- The `k`-th Szász subinterval `[k/n, (k+1)/n]`. -/
noncomputable def szaszSubIcc (n k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))

theorem szaszSubIcc_def (n k : ℕ) :
    szaszSubIcc n k = Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)) := rfl

lemma szaszSubIcc_le (n k : ℕ) : (k : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

lemma szaszSubIcc_sub {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0]; ring

lemma volume_szaszSubIcc_ne_top (n k : ℕ) : volume (szaszSubIcc n k) ≠ ⊤ := by
  rw [szaszSubIcc, Real.volume_Icc]; exact ENNReal.ofReal_ne_top

lemma sqrtVolume_szaszSubIcc_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    sqrtMeasureCapacity volume (szaszSubIcc n k) = Real.sqrt (1 / (n : ℝ)) := by
  rw [szaszSubIcc, sqrtMeasureCapacity_apply,
    Real.volume_real_Icc_of_le (szaszSubIcc_le n k), szaszSubIcc_sub hn k]

lemma sqrtVolume_szaszSubIcc_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < sqrtMeasureCapacity volume (szaszSubIcc n k) := by
  rw [sqrtVolume_szaszSubIcc_eq hn k]; positivity

lemma szaszSubIcc_nonneg {n k : ℕ} {t : ℝ} (ht : t ∈ szaszSubIcc n k) : 0 ≤ t :=
  le_trans (by positivity) ht.1

lemma szaszSubIcc_const_sqrt (n k : ℕ) (c : ℝ) :
    choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
      (fun _ ↦ c) = c * sqrtMeasureCapacity volume (szaszSubIcc n k) :=
  sqrtVolume_const_eq measurableSet_Icc (volume_szaszSubIcc_ne_top n k) c

lemma szaszSubIcc_sandwich (n k : ℕ) {f : ℝ → ℝ}
    (hfb : ∃ M, ∀ x ∈ szaszSubIcc n k, |f x| ≤ M) {lo hi : ℝ}
    (hlo : ∀ x ∈ szaszSubIcc n k, lo ≤ f x) (hhi : ∀ x ∈ szaszSubIcc n k, f x ≤ hi) :
    lo * sqrtMeasureCapacity volume (szaszSubIcc n k) ≤
        choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k) f ∧
      choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k) f ≤
        hi * sqrtMeasureCapacity volume (szaszSubIcc n k) :=
  choquetSetIntegral_sqrtVolume_const_sandwich measurableSet_Icc
    (volume_szaszSubIcc_ne_top n k) hfb hlo hhi

/-- The Szász–Mirakjan Poisson weight `e^{-n x} * (n x)^k / k!`. -/
noncomputable def szaszWeight (n k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) * x)) * ((n : ℝ) * x) ^ k / (k.factorial : ℝ)

/-- Nonnegativity of `szaszWeight n k x` for `0 ≤ x`. -/
theorem szaszWeight_nonneg {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ szaszWeight n k x := by
  rw [szaszWeight]; positivity

private lemma poisson_summable_moments (y : ℝ) :
    (Summable (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) ∧
      ∑' k : ℕ, y ^ k / (k.factorial : ℝ) = Real.exp y) ∧
    (Summable (fun k : ℕ ↦ (k : ℝ) * (y ^ k / (k.factorial : ℝ))) ∧
      ∑' k : ℕ, (k : ℝ) * (y ^ k / (k.factorial : ℝ)) = y * Real.exp y) ∧
    (Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (y ^ k / (k.factorial : ℝ))) ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * (y ^ k / (k.factorial : ℝ)) = (y ^ 2 + y) * Real.exp y) := by
  have hs0 : Summable (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) := Real.summable_pow_div_factorial y
  have ht0 : ∑' k : ℕ, y ^ k / (k.factorial : ℝ) = Real.exp y :=
    (congrFun (Real.exp_eq_exp_ℝ.trans (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))) y).symm
  have hstep1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      y * (y ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * (y ^ k / (k.factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]; simp_rw [hstep1]; exact hs0.mul_left y
  have ht1 : ∑' k : ℕ, (k : ℝ) * (y ^ k / (k.factorial : ℝ)) = y * Real.exp y := by
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, hstep1, tsum_mul_left, ht0]
  have hstep2 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      y * ((k : ℝ) * (y ^ k / (k.factorial : ℝ))) + y * (y ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [Nat.factorial_succ, pow_succ]; push_cast
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
  have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (y ^ k / (k.factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]; simp_rw [hstep2]; exact (hs1.mul_left y).add (hs0.mul_left y)
  have ht2 : ∑' k : ℕ, (k : ℝ) ^ 2 * (y ^ k / (k.factorial : ℝ)) = (y ^ 2 + y) * Real.exp y := by
    rw [hs2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, hstep2]
    rw [(hs1.mul_left y).tsum_add (hs0.mul_left y), tsum_mul_left, tsum_mul_left, ht1, ht0]; ring
  exact ⟨⟨hs0, ht0⟩, ⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩

lemma szaszWeight_moments (n : ℕ) (x : ℝ) :
    (Summable (fun k : ℕ ↦ szaszWeight n k x) ∧ ∑' k : ℕ, szaszWeight n k x = 1) ∧
    (Summable (fun k : ℕ ↦ (k : ℝ) * szaszWeight n k x) ∧
      ∑' k : ℕ, (k : ℝ) * szaszWeight n k x = (n : ℝ) * x) ∧
    (Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * szaszWeight n k x) ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * szaszWeight n k x = ((n : ℝ) * x) ^ 2 + (n : ℝ) * x) := by
  let y : ℝ := (n : ℝ) * x
  obtain ⟨⟨hs0, ht0⟩, ⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩ := poisson_summable_moments y
  have heq : ∀ k : ℕ, szaszWeight n k x = Real.exp (-y) * (y ^ k / (k.factorial : ℝ)) :=
    fun k ↦ by rw [szaszWeight, mul_div_assoc]
  have hexp : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp_rw [heq]
  refine ⟨⟨hs0.mul_left _, by rw [tsum_mul_left, ht0, hexp]⟩,
    ⟨(hs1.mul_left (Real.exp (-y))).congr fun k ↦ by ring, by
      simp_rw [← mul_left_comm (Real.exp (-y))]; rw [tsum_mul_left, ht1]
      calc Real.exp (-y) * (y * Real.exp y) = y * (Real.exp (-y) * Real.exp y) := by ring
        _ = y := by rw [hexp, mul_one]⟩,
    ⟨(hs2.mul_left (Real.exp (-y))).congr fun k ↦ by ring, by
      simp_rw [← mul_left_comm (Real.exp (-y))]; rw [tsum_mul_left, ht2]
      calc Real.exp (-y) * ((y ^ 2 + y) * Real.exp y) =
            (y ^ 2 + y) * (Real.exp (-y) * Real.exp y) := by ring
        _ = y ^ 2 + y := by rw [hexp, mul_one]⟩⟩

lemma tsum_quad_mul_szaszWeight (n : ℕ) (x a b c : ℝ) :
    ∑' k : ℕ, szaszWeight n k x * (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) =
      a * (((n : ℝ) * x) ^ 2 + (n : ℝ) * x) + b * ((n : ℝ) * x) + c := by
  obtain ⟨⟨hs0, ht0⟩, ⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩ := szaszWeight_moments n x
  have h : ∀ k : ℕ, szaszWeight n k x * (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) =
      (a * ((k : ℝ) ^ 2 * szaszWeight n k x) + b * ((k : ℝ) * szaszWeight n k x)) +
        c * szaszWeight n k x := fun _ ↦ by ring
  simp_rw [h]
  rw [((hs2.mul_left a).add (hs1.mul_left b)).tsum_add (hs0.mul_left c),
    (hs2.mul_left a).tsum_add (hs1.mul_left b), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    ht2, ht1, ht0, mul_one]

private lemma summable_and_continuous_szaszSeries (n : ℕ) {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k : ℕ, |a k| ≤ C * (((k : ℝ) + 1) ^ 2 + 1)) :
    (∀ x : Set.Ici (0 : ℝ), Summable (fun k : ℕ ↦ szaszWeight n k x * a k)) ∧
      Continuous (fun x : Set.Ici (0 : ℝ) ↦ ∑' k : ℕ, szaszWeight n k x * a k) := by
  have hu_summ : ∀ y : ℝ,
      Summable (fun k : ℕ ↦ C * (((k : ℝ) + 1) ^ 2 + 1) * (y ^ k / k.factorial)) := fun y ↦ by
    obtain ⟨⟨hs0, _⟩, ⟨hs1, _⟩, ⟨hs2, _⟩⟩ := poisson_summable_moments y
    have hrew : ∀ k : ℕ, C * (((k : ℝ) + 1) ^ 2 + 1) * (y ^ k / k.factorial) =
        C * ((k : ℝ) ^ 2 * (y ^ k / k.factorial)) + (2 * C) * ((k : ℝ) * (y ^ k / k.factorial)) +
          (2 * C) * (y ^ k / k.factorial) := fun _ ↦ by ring
    simp_rw [hrew]; exact ((hs2.mul_left C).add (hs1.mul_left (2 * C))).add (hs0.mul_left (2 * C))
  refine ⟨fun x ↦ ?_, continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩
  · refine ((hu_summ ((n : ℝ) * x)).mul_left (Real.exp (-((n : ℝ) * x)))).of_norm_bounded
      fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg x.2)]
    calc szaszWeight n k x * |a k| ≤ szaszWeight n k x * (C * (((k : ℝ) + 1) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (ha k) (szaszWeight_nonneg x.2)
      _ = Real.exp (-((n : ℝ) * x)) * (C * (((k : ℝ) + 1) ^ 2 + 1) *
            (((n : ℝ) * x) ^ k / k.factorial)) := by rw [szaszWeight]; ring
  · let R : ℝ := (x₀ : ℝ) + 1
    have hx₀ : (0 : ℝ) ≤ (x₀ : ℝ) := x₀.2
    have hR0 : 0 ≤ R := by dsimp [R]; linarith
    let s : Set (Set.Ici (0 : ℝ)) := {x | (x : ℝ) ≤ R}
    have hcont_on :
        ContinuousOn (fun x : Set.Ici (0 : ℝ) ↦ ∑' k : ℕ, szaszWeight n k x * a k) s := by
      refine continuousOn_tsum (fun k ↦ ?_) (hu_summ ((n : ℝ) * R)) fun k x hx ↦ ?_
      · have hc : Continuous (fun x : Set.Ici (0 : ℝ) ↦ szaszWeight n k x * a k) := by
          simp_rw [szaszWeight]; fun_prop
        exact hc.continuousOn
      · change (x : ℝ) ≤ R at hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg x.2), szaszWeight]
        have hexp : Real.exp (-((n : ℝ) * x)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have : 0 ≤ (x : ℝ) := x.2; nlinarith)
        have hpow : ((n : ℝ) * x) ^ k ≤ ((n : ℝ) * R) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) x.2)
            (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)) k
        have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
        calc (Real.exp (-((n : ℝ) * x)) * ((n : ℝ) * x) ^ k / (k.factorial : ℝ)) * |a k|
            ≤ (1 * ((n : ℝ) * R) ^ k / (k.factorial : ℝ)) * (C * (((k : ℝ) + 1) ^ 2 + 1)) :=
              mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hexp hpow
                (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) x.2) k) zero_le_one) hfac)
                (ha k) (abs_nonneg _) (div_nonneg (mul_nonneg zero_le_one
                  (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hR0) k)) hfac)
          _ = C * (((k : ℝ) + 1) ^ 2 + 1) * (((n : ℝ) * R) ^ k / (k.factorial : ℝ)) := by ring
    exact hcont_on.continuousAt (mem_nhds_iff.mpr ⟨{x : Set.Ici (0 : ℝ) | (x : ℝ) < R},
      fun _ (hx : (_ : ℝ) < R) ↦ le_of_lt hx, isOpen_Iio.preimage continuous_subtype_val,
      by simp [R]⟩)

lemma riemannLocQuad_subinterval_props {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocQuadSublattice) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IntervalIntegrable (extendIci f) volume ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)) ∧
      ∀ᵐ t ∂(volume.restrict (szaszSubIcc n k)),
        ContinuousWithinAt (extendIci f) (szaszSubIcc n k) t := by
  change (∃ C, ∀ t : Set.Ici (0 : ℝ), |f t| ≤ C * (1 + (t : ℝ) ^ 2)) ∧ IsLocallyRiemannIci f at hf
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : ℝ := (k : ℝ) / (n : ℝ); let b : ℝ := ((k : ℝ) + 1) / (n : ℝ)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hn0
  have hriem := (BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt).mp
    (hf.2 a b (by positivity) hab)
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ
  have hp : MeasurePreserving e (volume.restrict (e ⁻¹' szaszSubIcc n k))
      (volume.restrict (szaszSubIcc n k)) :=
    (volume_preserving_piUnique _).restrict_preimage measurableSet_Icc
  have hbox : (BoxIntegral.Box.Icc (TauCeti.BoxIntegral.intervalBox a b hab) : Set (Fin 1 → ℝ)) =
      e ⁻¹' szaszSubIcc n k := by ext y; simp [szaszSubIcc, a, b, e, MeasurableEquiv.piUnique]
  have hcont : ∀ᵐ t ∂(volume.restrict (szaszSubIcc n k)),
      ContinuousWithinAt (extendIci f) (szaszSubIcc n k) t := by
    rw [← hp.map_eq, e.measurableEmbedding.ae_map_iff, ← hbox]
    filter_upwards [hriem.2] with y hyc
    have hy_eq : (fun _ : Fin 1 ↦ e y) = y := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    exact (hyc.comp_of_eq (continuous_pi fun _ ↦ continuous_id).continuousWithinAt
      (fun t ht ↦ by rw [hbox]; exact ht) hy_eq).congr (fun _ _ ↦ rfl) rfl
  have hae := aemeasurable_of_ae_continuousWithinAt measurableSet_Icc hcont
  obtain ⟨C, hC⟩ := hriem.1
  have : IsFiniteMeasure (volume.restrict (szaszSubIcc n k)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (volume_szaszSubIcc_ne_top n k).lt_top⟩
  have hint : IntegrableOn (extendIci f) (szaszSubIcc n k) volume := by
    refine Integrable.of_bound hae.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]; exact hC (fun _ ↦ t) (by rw [hbox]; exact ht)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    (hint.mono_set Ioc_subset_Icc_self), hcont⟩

/-- The **Szász–Mirakjan–Kantorovich operator** `S_n`. -/
noncomputable def szaszMirakjanKantorovich (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) : ℝ :=
  ((n : ℝ) + 1) * ∑' k : ℕ,
    szaszWeight n k x * ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f t

/-- Definitional unfolding of `szaszMirakjanKantorovich`. -/
theorem szaszMirakjanKantorovich_def (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ) (x : Set.Ici (0 : ℝ)) :
    szaszMirakjanKantorovich n f x =
      ((n : ℝ) + 1) * ∑' k : ℕ,
        szaszWeight n k x * ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f t :=
  rfl

lemma szasz_quad_growth_bound {f : Set.Ici (0 : ℝ) → ℝ} (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ t : Set.Ici (0 : ℝ), |f t| ≤ C * (1 + (t : ℝ) ^ 2)) {n : ℕ} (k : ℕ) :
    ∀ t ∈ szaszSubIcc n k, |extendIci f t| ≤ C * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2) := by
  intro t ht
  have ht0 := szaszSubIcc_nonneg ht
  rw [extendIci_of_nonneg ht0]
  have hsub : ((⟨t, ht0⟩ : Set.Ici (0 : ℝ)) : ℝ) = t := rfl
  exact (hfC ⟨t, ht0⟩).trans (mul_le_mul_of_nonneg_left
    (by rw [hsub]; exact add_le_add le_rfl (pow_le_pow_left₀ ht0 ht.2 2)) hC)

private lemma szasz_quad_tsum_bound {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (C' : ℝ) (hC' : 0 ≤ C')
    (ha : ∀ k : ℕ, |a k| ≤ C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2))
    (hs : ∀ x : Set.Ici (0 : ℝ), Summable (fun k ↦ szaszWeight n k x * a k))
    (x : Set.Ici (0 : ℝ)) :
    |∑' k : ℕ, szaszWeight n k x * a k| ≤ 5 * C' * (1 + (x : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have heq : ∀ k : ℕ, szaszWeight n k x * (C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2)) =
      szaszWeight n k x * ((C' / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 +
        (2 * C' / (n : ℝ) ^ 2) * (k : ℝ) + C' * (1 + 1 / (n : ℝ) ^ 2)) :=
    fun k ↦ by field_simp [hn0]; ring
  have htsum : ∑' k : ℕ, szaszWeight n k x * (C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2)) =
      C' * (1 + (x : ℝ) ^ 2 + 3 * (x : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    simp_rw [heq, tsum_quad_mul_szaszWeight]; field_simp [hn0]; ring
  have ha_bound : ∀ k : ℕ, |C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2)| ≤
      C' * (((k : ℝ) + 1) ^ 2 + 1) := fun k ↦ by
    rw [abs_of_nonneg (mul_nonneg hC' (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    rw [div_pow]
    have hdiv : ((k : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
      div_le_self (sq_nonneg _) (one_le_pow₀ hn1)
    linarith
  have hub :
      Summable (fun k : ℕ ↦ szaszWeight n k x * (C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2))) :=
    (summable_and_continuous_szaszSeries n ha_bound).1 x
  have hnorm : |∑' k : ℕ, szaszWeight n k x * a k| ≤
      ∑' k : ℕ, szaszWeight n k x * (C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2)) :=
    (norm_tsum_le_tsum_norm (hs x).norm).trans ((hs x).norm.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg x.2)]
      exact mul_le_mul_of_nonneg_left (ha k) (szaszWeight_nonneg x.2)) hub)
  have h3x : 3 * (x : ℝ) / (n : ℝ) ≤ 3 * (1 + (x : ℝ) ^ 2) :=
    (div_le_self (mul_nonneg (by positivity) x.2) hn1).trans
      (by nlinarith [sq_nonneg ((x : ℝ) - 1)])
  have h1n : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)
  rw [htsum] at hnorm; exact hnorm.trans (by nlinarith [sq_nonneg (x : ℝ)])

/-- The constant unit function `1` in `riemannLocQuadSublattice`. -/
def oneLocQuad : riemannLocQuadSublattice :=
  ⟨1, continuous_mem_riemannLocQuad continuous_const ⟨1, fun t ↦ by
    change |(1 : ℝ)| ≤ 1 * (1 + (t : ℝ) ^ 2); rw [abs_one, one_mul]; linarith [sq_nonneg (t : ℝ)]⟩⟩

theorem oneLocQuad_coe : (oneLocQuad : Set.Ici (0 : ℝ) → ℝ) = 1 := rfl

lemma szaszSeries_ops {n : ℕ} (hn : 0 < n) (c : ℝ) (hc0 : 0 ≤ c)
    (u : riemannLocQuadSublattice) (Φ : ℕ → riemannLocQuadSublattice → ℝ)
    (hΦ_quad : ∀ f : riemannLocQuadSublattice,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |Φ k f| ≤ C * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2))
    (hΦ_bdd : ∀ {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |Φ k ⟨f, riemannLocBoundedSublattice_subset_quad hf⟩| ≤ M)
    (hΦ_add : ∀ f g : riemannLocQuadSublattice, ∀ k : ℕ, Φ k (f + g) ≤ Φ k f + Φ k g)
    (hΦ_smul : ∀ a : ℝ, 0 ≤ a → ∀ f : riemannLocQuadSublattice, ∀ k : ℕ,
      Φ k (a • f) = a * Φ k f)
    (hΦ_trans : ∀ (f : riemannLocQuadSublattice) (α : ℝ),
      0 ≤ α → ∀ k : ℕ, Φ k (f + α • u) = Φ k f + α * Φ k u)
    (hΦ_mono : ∀ ⦃f g : riemannLocQuadSublattice⦄, f ≤ g → ∀ k : ℕ, Φ k f ≤ Φ k g) :
    (∀ f : riemannLocQuadSublattice,
        (fun x : Set.Ici (0 : ℝ) ↦ c * ∑' k : ℕ, szaszWeight n k x * Φ k f) ∈
          riemannLocQuadSublattice) ∧
      (∀ (f : Set.Ici (0 : ℝ) → ℝ) (hf : f ∈ riemannLocBoundedSublattice),
        (fun x : Set.Ici (0 : ℝ) ↦ c * ∑' k : ℕ, szaszWeight n k x *
          Φ k ⟨f, riemannLocBoundedSublattice_subset_quad hf⟩) ∈ riemannLocBoundedSublattice) ∧
      IsWeaklyNonlinear u (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        c * ∑' k : ℕ, szaszWeight n k x * Φ k f) ∧
      Monotone (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        c * ∑' k : ℕ, szaszWeight n k x * Φ k f) ∧
      (∀ f : riemannLocQuadSublattice, ∀ x : Set.Ici (0 : ℝ),
        Summable (fun k : ℕ ↦ szaszWeight n k x * Φ k f)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_cont : ∀ f : riemannLocQuadSublattice,
      (∀ x : Set.Ici (0 : ℝ), Summable (fun k : ℕ ↦ szaszWeight n k x * Φ k f)) ∧
      Continuous (fun x : Set.Ici (0 : ℝ) ↦ c * ∑' k : ℕ, szaszWeight n k x * Φ k f) := fun f ↦ by
    obtain ⟨C, hC0, hC⟩ := hΦ_quad f
    have hsc := summable_and_continuous_szaszSeries n fun k ↦ (hC k).trans <|
      mul_le_mul_of_nonneg_left
        (by
          rw [div_pow]
          have hdiv : ((k : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
            div_le_self (sq_nonneg _) (one_le_pow₀ hn1)
          linarith) hC0
    exact ⟨hsc.1, continuous_const.mul hsc.2⟩
  refine ⟨fun f ↦ continuous_mem_riemannLocQuad (hsum_cont f).2 ?_, fun f hf ↦ ?_,
    ⟨⟨fun f g x ↦ ?_, fun a ha f ↦ funext fun x ↦ ?_⟩, fun f α hα ↦ funext fun x ↦ ?_⟩,
    fun f g hfg x ↦ ?_, fun f ↦ (hsum_cont f).1⟩
  · obtain ⟨C, hC0, hC⟩ := hΦ_quad f
    exact ⟨c * (5 * C), fun x ↦ by
      rw [abs_mul, abs_of_nonneg hc0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (szasz_quad_tsum_bound hn C hC0 hC (hsum_cont f).1 x) hc0⟩
  · let fq : riemannLocQuadSublattice := ⟨f, riemannLocBoundedSublattice_subset_quad hf⟩
    obtain ⟨M, _, hM⟩ := hΦ_bdd hf
    refine continuous_mem_riemannLocBounded (hsum_cont fq).2 ⟨c * M, fun x ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg hc0]; refine mul_le_mul_of_nonneg_left ?_ hc0
    obtain ⟨⟨hs0, ht0⟩, _, _⟩ := szaszWeight_moments n x
    have hle := (norm_tsum_le_tsum_norm ((hsum_cont fq).1 x).norm).trans
      (((hsum_cont fq).1 x).norm.tsum_le_tsum (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg x.2)]
        exact mul_le_mul_of_nonneg_left (hM k) (szaszWeight_nonneg x.2)) (hs0.mul_right M))
    rwa [tsum_mul_right, ht0, one_mul] at hle
  · have hsum_add : Summable (fun k ↦ szaszWeight n k x * (Φ k f + Φ k g)) := by
      simp_rw [mul_add]; exact ((hsum_cont f).1 x).add ((hsum_cont g).1 x)
    have hle : ∑' k, szaszWeight n k x * Φ k (f + g) ≤
        ∑' k, szaszWeight n k x * Φ k f + ∑' k, szaszWeight n k x * Φ k g := by
      refine (((hsum_cont (f + g)).1 x).tsum_le_tsum (fun k ↦
        mul_le_mul_of_nonneg_left (hΦ_add f g k) (szaszWeight_nonneg x.2)) hsum_add).trans_eq ?_
      simp_rw [mul_add]; exact ((hsum_cont f).1 x).tsum_add ((hsum_cont g).1 x)
    change c * ∑' k, szaszWeight n k x * Φ k (f + g) ≤ _
    simpa [Pi.add_apply, mul_add] using mul_le_mul_of_nonneg_left hle hc0
  · simp only [Pi.smul_apply, smul_eq_mul, hΦ_smul a ha f]
    simp_rw [show ∀ k : ℕ, szaszWeight n k x * (a * Φ k f) = a * (szaszWeight n k x * Φ k f)
      from fun _ ↦ by ring]
    rw [tsum_mul_left]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΦ_trans f α hα]
    simp_rw [show ∀ k : ℕ, szaszWeight n k x * (Φ k f + α * Φ k u) =
      szaszWeight n k x * Φ k f + α * (szaszWeight n k x * Φ k u) from fun _ ↦ by ring]
    rw [((hsum_cont f).1 x).tsum_add (((hsum_cont u).1 x).mul_left α), tsum_mul_left]; ring
  · exact mul_le_mul_of_nonneg_left (((hsum_cont f).1 x).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hΦ_mono hfg k) (szaszWeight_nonneg x.2))
      ((hsum_cont g).1 x)) hc0

private lemma szasz_int_quad_bound {n : ℕ} (hn : 0 < n) (f : riemannLocQuadSublattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f.1 t| ≤
        C * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2) := by
  obtain ⟨⟨C, hC⟩, _⟩ := f.2; let C' := max C 0; have hC' : 0 ≤ C' := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfC' : ∀ t : Set.Ici (0 : ℝ), |f.1 t| ≤ C' * (1 + (t : ℝ) ^ 2) := fun t ↦
    (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨C', hC', fun k ↦ ?_⟩
  have hnb : ∀ t ∈ Set.uIoc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)),
      ‖extendIci f.1 t‖ ≤ C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2) := fun t ht ↦ by
    rw [uIoc_of_le (szaszSubIcc_le n k)] at ht; rw [Real.norm_eq_abs]
    exact szasz_quad_growth_bound C' hC' hfC' k t (Ioc_subset_Icc_self ht)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hnb
  have h1n : |(1 : ℝ) / (n : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hn1 (by positivity)
  rw [Real.norm_eq_abs, szaszSubIcc_sub hn] at hbd
  exact hbd.trans (mul_le_of_le_one_right (by positivity) h1n)

private lemma szasz_int_bdd_bound {n : ℕ} (hn : 0 < n) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocBoundedSublattice) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      |∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f t| ≤ M := by
  obtain ⟨⟨M, hM⟩, _⟩ := hf; let M' := max M 0; have hM' : 0 ≤ M' := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨M', hM', fun k ↦ ?_⟩
  have hnb : ∀ t ∈ Set.uIoc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)),
      ‖extendIci f t‖ ≤ M' := fun t ht ↦ by
    rw [uIoc_of_le (szaszSubIcc_le n k)] at ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
    rw [Real.norm_eq_abs, extendIci_of_nonneg ht0]; exact (hM ⟨t, ht0⟩).trans (le_max_left _ _)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hnb
  have h1n : |(1 : ℝ) / (n : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hn1 (by positivity)
  rw [Real.norm_eq_abs, szaszSubIcc_sub hn] at hbd
  exact hbd.trans (mul_le_of_le_one_right hM' h1n)

private lemma szasz_int_ops {n : ℕ} (hn : 0 < n) :
    (∀ f : riemannLocQuadSublattice, (fun x : Set.Ici (0 : ℝ) ↦ szaszMirakjanKantorovich n f.1 x) ∈
        riemannLocQuadSublattice) ∧
      (∀ (f : Set.Ici (0 : ℝ) → ℝ), f ∈ riemannLocBoundedSublattice →
        szaszMirakjanKantorovich n f ∈ riemannLocBoundedSublattice) ∧
      IsWeaklyNonlinear oneLocQuad (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        szaszMirakjanKantorovich n f.1 x) ∧
      Monotone (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        szaszMirakjanKantorovich n f.1 x) ∧
      (∀ f : riemannLocQuadSublattice, ∀ x : Set.Ici (0 : ℝ), Summable fun k : ℕ ↦
        szaszWeight n k x * ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
          extendIci f.1 t) :=
  szaszSeries_ops hn ((n : ℝ) + 1) (by positivity) oneLocQuad
    (fun k f ↦ ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f.1 t)
    (szasz_int_quad_bound hn) (szasz_int_bdd_bound hn)
    (fun f g k ↦ le_of_eq <| by
      rw [show extendIci (f + g).1 = extendIci f.1 + extendIci g.1 from rfl, Pi.add_def]
      exact intervalIntegral.integral_add (riemannLocQuad_subinterval_props f.2 hn k).1
        (riemannLocQuad_subinterval_props g.2 hn k).1)
    (fun a _ f k ↦ by
      rw [show extendIci (a • f).1 = fun t ↦ a * extendIci f.1 t from rfl,
        intervalIntegral.integral_const_mul])
    (fun f α _ k ↦ by
      rw [show extendIci (f + α • oneLocQuad).1 =
            fun t ↦ extendIci f.1 t + α * extendIci oneLocQuad.1 t
          from funext fun t ↦ by simp [extendIci],
        intervalIntegral.integral_add (riemannLocQuad_subinterval_props f.2 hn k).1
          ((riemannLocQuad_subinterval_props oneLocQuad.2 hn k).1.const_mul α),
        intervalIntegral.integral_const_mul])
    (fun f g hfg k ↦ intervalIntegral.integral_mono_on (szaszSubIcc_le n k)
      (riemannLocQuad_subinterval_props f.2 hn k).1 (riemannLocQuad_subinterval_props g.2 hn k).1
      fun t ht ↦ by
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        rw [extendIci_of_nonneg ht0, extendIci_of_nonneg ht0]; exact hfg ⟨t, ht0⟩)

/-- Closure of `szaszMirakjanKantorovich n` on `riemannLocQuadSublattice`. -/
theorem szaszMirakjanKantorovich_mem_quad {n : ℕ} (hn : 0 < n) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocQuadSublattice) : szaszMirakjanKantorovich n f ∈ riemannLocQuadSublattice :=
  (szasz_int_ops hn).1 ⟨f, hf⟩

/-- Closure of `szaszMirakjanKantorovich n` on `riemannLocBoundedSublattice`. -/
theorem szaszMirakjanKantorovich_mem_bounded {n : ℕ} (hn : 0 < n) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocBoundedSublattice) :
    szaszMirakjanKantorovich n f ∈ riemannLocBoundedSublattice :=
  (szasz_int_ops hn).2.1 f hf

/-- Linearity, weak nonlinearity, and monotonicity of `szaszMirakjanKantorovich n` (`S_n`)
on `riemannLocQuadSublattice` (`ℛ_{loc,2}([0, ∞))`). -/
theorem szaszMirakjanKantorovich_props {n : ℕ} (hn : 0 < n) :
    (∀ {f g : Set.Ici (0 : ℝ) → ℝ}, f ∈ riemannLocQuadSublattice → g ∈ riemannLocQuadSublattice →
        szaszMirakjanKantorovich n (f + g) =
          szaszMirakjanKantorovich n f + szaszMirakjanKantorovich n g) ∧
      (∀ {f : Set.Ici (0 : ℝ) → ℝ}, f ∈ riemannLocQuadSublattice → ∀ c : ℝ,
        szaszMirakjanKantorovich n (c • f) = c • szaszMirakjanKantorovich n f) ∧
      IsWeaklyNonlinear
        (⟨1, continuous_mem_riemannLocQuad continuous_const ⟨1, fun t ↦ by
          change |(1 : ℝ)| ≤ 1 * (1 + (t : ℝ) ^ 2); rw [abs_one, one_mul]
          linarith [sq_nonneg (t : ℝ)]⟩⟩ : riemannLocQuadSublattice)
        (fun f : riemannLocQuadSublattice ↦
          (⟨szaszMirakjanKantorovich n f, szaszMirakjanKantorovich_mem_quad hn f.2⟩ :
            riemannLocQuadSublattice)) ∧
      Monotone (fun f : riemannLocQuadSublattice ↦
        (⟨szaszMirakjanKantorovich n f, szaszMirakjanKantorovich_mem_quad hn f.2⟩ :
          riemannLocQuadSublattice)) := by
  refine ⟨fun {f g} hf hg ↦ funext fun x ↦ ?_, fun {f} _ c ↦ funext fun x ↦ ?_,
    ?_, fun f g hfg ↦ (szasz_int_ops hn).2.2.2.1 hfg⟩
  · have hterm : ∀ k : ℕ, szaszWeight n k x * ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
        extendIci (f + g) t = szaszWeight n k x *
        (∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f t) +
        szaszWeight n k x * (∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
          extendIci g t) := fun k ↦ by
      rw [show extendIci (f + g) = extendIci f + extendIci g from rfl, Pi.add_def,
        intervalIntegral.integral_add (riemannLocQuad_subinterval_props hf hn k).1
          (riemannLocQuad_subinterval_props hg hn k).1, mul_add]
    simp only [Pi.add_apply, szaszMirakjanKantorovich_def, hterm]
    rw [((szasz_int_ops hn).2.2.2.2 ⟨f, hf⟩ x).tsum_add ((szasz_int_ops hn).2.2.2.2 ⟨g, hg⟩ x),
      mul_add]
  · simp only [Pi.smul_apply, smul_eq_mul, szaszMirakjanKantorovich_def]
    simp_rw [show extendIci (c • f) = fun t ↦ c * extendIci f t from rfl,
      intervalIntegral.integral_const_mul,
      show ∀ k : ℕ, szaszWeight n k x * (c * ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
        extendIci f t) = c * (szaszWeight n k x *
          ∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)), extendIci f t)
        from fun _ ↦ by ring]
    rw [tsum_mul_left]; ring
  · have h := (szasz_int_ops hn).2.2.1
    exact ⟨⟨fun f g ↦ h.1.1 f g, fun c hc f ↦ Subtype.ext (h.1.2 c hc f)⟩,
      fun f α hα ↦ Subtype.ext (h.2 f α hα)⟩

/-- Exact closed-form evaluations of `szaszMirakjanKantorovich n` on `{1, id, -id, id^2}`
for `n ≥ 1`. -/
theorem szaszMirakjanKantorovich_test_eq {n : ℕ} (hn : 0 < n) (x : Set.Ici (0 : ℝ)) :
    szaszMirakjanKantorovich n 1 x = ((n : ℝ) + 1) / (n : ℝ) ∧
      szaszMirakjanKantorovich n (fun t ↦ (t : ℝ)) x =
        ((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) + 1 / (2 * (n : ℝ))) ∧
      szaszMirakjanKantorovich n (fun t ↦ -(t : ℝ)) x =
        -(((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) + 1 / (2 * (n : ℝ)))) ∧
      szaszMirakjanKantorovich n (fun t ↦ (t : ℝ) ^ 2) x =
        ((n : ℝ) + 1) / (n : ℝ) *
          ((x : ℝ) ^ 2 + 2 * (x : ℝ) / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : szaszMirakjanKantorovich n 1 x = ((n : ℝ) + 1) / (n : ℝ) := by
    rw [szaszMirakjanKantorovich_def]
    simp_rw [show (fun t ↦ extendIci (1 : Set.Ici (0 : ℝ) → ℝ) t) = fun _ ↦ (1 : ℝ) from rfl,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, szaszSubIcc_sub hn,
      show ∀ k : ℕ, szaszWeight n k x * (1 / (n : ℝ)) =
        szaszWeight n k x * (0 * (k : ℝ) ^ 2 + 0 * (k : ℝ) + 1 / (n : ℝ)) from fun _ ↦ by ring,
      tsum_quad_mul_szaszWeight]; ring
  have hid : szaszMirakjanKantorovich n (fun t ↦ (t : ℝ)) x =
      ((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) + 1 / (2 * (n : ℝ))) := by
    rw [szaszMirakjanKantorovich_def]
    have hterm : ∀ k : ℕ, szaszWeight n k x *
        (∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
          extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ)) t) = szaszWeight n k x *
          (0 * (k : ℝ) ^ 2 + (1 / (n : ℝ) ^ 2) * (k : ℝ) + 1 / (2 * (n : ℝ) ^ 2)) := fun k ↦ by
      have hc : EqOn (extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ))) (fun t : ℝ ↦ t)
          (uIcc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := fun t ht ↦ by
        rw [uIcc_of_le (szaszSubIcc_le n k)] at ht
        exact extendIci_of_nonneg (le_trans (by positivity) ht.1)
      rw [intervalIntegral.integral_congr hc, integral_id]; field_simp [hn0]; ring
    simp_rw [hterm, tsum_quad_mul_szaszWeight]; field_simp [hn0]; ring
  have hneg : szaszMirakjanKantorovich n (fun t ↦ -(t : ℝ)) x =
      -(((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) + 1 / (2 * (n : ℝ)))) := by
    have hf_id : (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ)) ∈ riemannLocQuadSublattice :=
      continuous_mem_riemannLocQuad continuous_subtype_val ⟨1, fun t ↦ by
        rw [abs_of_nonneg t.2, one_mul]; nlinarith [sq_nonneg ((t : ℝ) - 1)]⟩
    rw [show (fun t : Set.Ici (0 : ℝ) ↦ -(t : ℝ)) = (-1 : ℝ) • (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ))
        from funext fun t ↦ by simp,
      (szaszMirakjanKantorovich_props hn).2.1 hf_id (-1), Pi.smul_apply, smul_eq_mul,
      neg_one_mul, hid]
  have hsq : szaszMirakjanKantorovich n (fun t ↦ (t : ℝ) ^ 2) x =
      ((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) ^ 2 + 2 * (x : ℝ) / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) := by
    rw [szaszMirakjanKantorovich_def]
    have hterm : ∀ k : ℕ, szaszWeight n k x *
        (∫ t in ((k : ℝ) / (n : ℝ))..(((k : ℝ) + 1) / (n : ℝ)),
          extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2) t) = szaszWeight n k x *
          ((1 / (n : ℝ) ^ 3) * (k : ℝ) ^ 2 + (1 / (n : ℝ) ^ 3) * (k : ℝ) +
            1 / (3 * (n : ℝ) ^ 3)) := fun k ↦ by
      have hc : EqOn (extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2)) (· ^ 2)
          (uIcc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := fun t ht ↦ by
        rw [uIcc_of_le (szaszSubIcc_le n k)] at ht
        change extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2) t = t ^ 2
        rw [extendIci_of_nonneg (le_trans (by positivity) ht.1)]
      rw [intervalIntegral.integral_congr hc, integral_pow]; push_cast; field_simp [hn0]; ring
    simp_rw [hterm, tsum_quad_mul_szaszWeight]; field_simp [hn0]; ring
  exact ⟨h1, hid, hneg, hsq⟩

/-- Pointwise convergence of `szaszMirakjanKantorovich n` (`S_n`) on `{1, id, -id, id^2}`. -/
theorem tendsto_szaszMirakjanKantorovich_test (x : Set.Ici (0 : ℝ)) :
    Tendsto (fun n ↦ szaszMirakjanKantorovich n 1 x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovich n (fun t ↦ (t : ℝ)) x) atTop (𝓝 (x : ℝ)) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovich n (fun t ↦ -(t : ℝ)) x) atTop (𝓝 (-(x : ℝ))) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovich n (fun t ↦ (t : ℝ) ^ 2) x) atTop
        (𝓝 ((x : ℝ) ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp [this]
  have h2x : Tendsto (fun n : ℕ ↦ 2 * (x : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2 * (x : ℝ))).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  have h12 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2 : ℝ)⁻¹).congr fun _ ↦ by field_simp
  have h13 : Tendsto (fun n : ℕ ↦ 1 / (3 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using ((hinv.pow 2).const_mul (3 : ℝ)⁻¹).congr fun _ ↦ by field_simp
  have hid_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ) * ((x : ℝ) + 1 / (2 * (n : ℝ))))
      atTop (𝓝 (x : ℝ)) := by simpa using hn1.mul (tendsto_const_nhds.add h12)
  have hsq_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ) *
      ((x : ℝ) ^ 2 + 2 * (x : ℝ) / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2))) atTop (𝓝 ((x : ℝ) ^ 2)) := by
    simpa using hn1.mul ((tendsto_const_nhds.add h2x).add h13)
  exact ⟨hn1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovich_test_eq hn x).1.symm⟩),
    hid_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovich_test_eq hn x).2.1.symm⟩),
    hid_lim.neg.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovich_test_eq hn x).2.2.1.symm⟩),
    hsq_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovich_test_eq hn x).2.2.2.symm⟩)⟩

/-- Shared positive-cone Euclidean bridge on `[0, ∞) ⊂ ℝ^1` for `S_n` and `S_{n, √ℒ}`. -/
theorem tendsto_ici_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    {T : ℕ → (Set.Ici (0 : ℝ) → ℝ) → (Set.Ici (0 : ℝ) → ℝ)}
    (hmem : ∀ {n : ℕ}, 0 < n → ∀ {f : Set.Ici (0 : ℝ) → ℝ},
      f ∈ riemannLocQuadSublattice → T n f ∈ riemannLocQuadSublattice)
    (hwnl : ∀ {n : ℕ} (hn : 0 < n), IsWeaklyNonlinear
      (⟨1, continuous_mem_riemannLocQuad continuous_const ⟨1, fun t ↦ by
        change |(1 : ℝ)| ≤ 1 * (1 + (t : ℝ) ^ 2); rw [abs_one, one_mul]
        linarith [sq_nonneg (t : ℝ)]⟩⟩ : riemannLocQuadSublattice)
      (fun f : riemannLocQuadSublattice ↦
        (⟨T n f, hmem hn f.2⟩ : riemannLocQuadSublattice)))
    (hmono : ∀ {n : ℕ} (hn : 0 < n), Monotone (fun f : riemannLocQuadSublattice ↦
      (⟨T n f, hmem hn f.2⟩ : riemannLocQuadSublattice)))
    (h1 : ∀ x : Set.Ici (0 : ℝ), Tendsto (fun n ↦ T n 1 x) atTop (𝓝 1))
    (hneg : ∀ x : Set.Ici (0 : ℝ), Tendsto (fun n ↦ T n (fun t ↦ -(t : ℝ)) x) atTop (𝓝 (-(x : ℝ))))
    (hsq : ∀ x : Set.Ici (0 : ℝ),
      Tendsto (fun n ↦ T n (fun t ↦ (t : ℝ) ^ 2) x) atTop (𝓝 ((x : ℝ) ^ 2)))
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice)
    {x : Set.Ici (0 : ℝ)} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ T n f x) atTop (𝓝 (f x)) := by
  let X_pos : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y.ofLp 0}
  let e : Set.Ici (0 : ℝ) ≃ₜ X_pos :=
    { toFun := fun t ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (t : ℝ)), t.2⟩
      invFun := fun y ↦ ⟨y.1.ofLp 0, y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by
        rw [Fin.eq_zero i]))
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ continuous_subtype_val)).subtype_mk fun t ↦ t.2
      continuous_invFun := ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk fun y ↦ y.2 }
  let E_pos : VectorSublattice (X_pos → ℝ) :=
    { carrier := {g : X_pos → ℝ | (fun t ↦ g (e t)) ∈ riemannLocQuadSublattice}
      zero_mem' := riemannLocQuadSublattice.zero_mem
      add_mem' := fun {g₁ g₂} (hg₁ : (fun t ↦ g₁ (e t)) ∈ riemannLocQuadSublattice)
          (hg₂ : (fun t ↦ g₂ (e t)) ∈ riemannLocQuadSublattice) ↦
        riemannLocQuadSublattice.add_mem hg₁ hg₂
      smul_mem' := fun c {g} (hg : (fun t ↦ g (e t)) ∈ riemannLocQuadSublattice) ↦
        riemannLocQuadSublattice.smul_mem c hg
      sup_mem' := fun {g₁ g₂} (hg₁ : (fun t ↦ g₁ (e t)) ∈ riemannLocQuadSublattice)
          (hg₂ : (fun t ↦ g₂ (e t)) ∈ riemannLocQuadSublattice) ↦
        riemannLocQuadSublattice.sup_mem hg₁ hg₂
      inf_mem' := fun {g₁ g₂} (hg₁ : (fun t ↦ g₁ (e t)) ∈ riemannLocQuadSublattice)
          (hg₂ : (fun t ↦ g₂ (e t)) ∈ riemannLocQuadSublattice) ↦
        riemannLocQuadSublattice.inf_mem hg₁ hg₂ }
  let T' : ℕ → E_pos → E_pos := fun n g ↦
    ⟨fun y : X_pos ↦ T (n + 1) (fun t ↦ g.1 (e t)) (e.symm y), by
      change (fun t ↦ T (n + 1) (fun s ↦ g.1 (e s)) (e.symm (e t))) ∈ riemannLocQuadSublattice
      have heq : (fun t ↦ T (n + 1) (fun s ↦ g.1 (e s)) (e.symm (e t))) =
          T (n + 1) (fun s ↦ g.1 (e s)) := funext fun t ↦ by rw [e.symm_apply_apply]
      rw [heq]; exact hmem (Nat.succ_pos n) g.2⟩
  have h1E : (1 : X_pos → ℝ) ∈ E_pos :=
    (continuous_mem_riemannLocQuad continuous_const ⟨1, fun t ↦ by
      change |(1 : ℝ)| ≤ 1 * (1 + (t : ℝ) ^ 2); rw [abs_one, one_mul]
      linarith [sq_nonneg (t : ℝ)]⟩)
  have hprE : ∀ k : Fin 1, EuclideanSpace.coordProj X_pos k ∈ E_pos := by
    intro k; fin_cases k
    have hpr_eq : (fun t : Set.Ici (0 : ℝ) ↦ EuclideanSpace.coordProj X_pos 0 (e t)) =
        (Subtype.val : Set.Ici (0 : ℝ) → ℝ) := funext fun t ↦ rfl
    change (fun t : Set.Ici (0 : ℝ) ↦ EuclideanSpace.coordProj X_pos 0 (e t)) ∈
      riemannLocQuadSublattice
    rw [hpr_eq]
    exact continuous_mem_riemannLocQuad continuous_subtype_val ⟨1, fun t ↦ by
      rw [abs_of_nonneg t.2, one_mul]; nlinarith [sq_nonneg ((t : ℝ) - 1)]⟩
  have hsqE : EuclideanSpace.sumSqNorm X_pos ∈ E_pos := by
    have hsq_eq : (fun t : Set.Ici (0 : ℝ) ↦ EuclideanSpace.sumSqNorm X_pos (e t)) =
        (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ^ 2 := funext fun t ↦ by
      simp only [EuclideanSpace.sumSqNorm_apply, e, Fin.sum_univ_one]; rfl
    change (fun t : Set.Ici (0 : ℝ) ↦ EuclideanSpace.sumSqNorm X_pos (e t)) ∈
      riemannLocQuadSublattice
    rw [hsq_eq]
    exact continuous_mem_riemannLocQuad (continuous_subtype_val.pow 2) ⟨1, fun t ↦ by
      change |(t : ℝ) ^ 2| ≤ 1 * (1 + (t : ℝ) ^ 2)
      rw [abs_of_nonneg (sq_nonneg _), one_mul]; linarith⟩
  have hwnl' : ∀ n, IsWeaklyNonlinear (⟨1, h1E⟩ : E_pos) (T' n) := by
    intro n
    refine ⟨⟨fun g₁ g₂ y ↦ (hwnl (Nat.succ_pos n)).1.1 ⟨_, g₁.2⟩ ⟨_, g₂.2⟩ (e.symm y),
      fun c hc g ↦ Subtype.ext (funext fun y ↦
        congrFun (congrArg Subtype.val ((hwnl (Nat.succ_pos n)).1.2 c hc ⟨_, g.2⟩)) (e.symm y))⟩,
      fun g α hα ↦ Subtype.ext (funext fun y ↦
        congrFun (congrArg Subtype.val ((hwnl (Nat.succ_pos n)).2 ⟨_, g.2⟩ α hα)) (e.symm y))⟩
  have hmono' : ∀ n, Monotone (T' n) := fun n g₁ g₂ hle y ↦
    @hmono (n + 1) (Nat.succ_pos n) ⟨_, g₁.2⟩ ⟨_, g₂.2⟩ (fun t ↦ hle (e t)) (e.symm y)
  have htest' : ∀ h : E_pos, EuclideanSpace.MemPosConeKorovkinTestSet X_pos h.1 →
      Tendsto (fun n ↦ (T' n h).1 (e x)) atTop (𝓝 (h.1 (e x))) := by
    intro h hh
    rcases hh with hh | ⟨k, hh⟩ | hh
    · have heq : (fun t ↦ h.1 (e t)) = (1 : Set.Ici (0 : ℝ) → ℝ) := funext fun t ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = 1 := by rw [hh]; rfl
      rw [hval]
      exact ((h1 x).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [T']; rw [e.symm_apply_apply, heq]; rfl
    · fin_cases k
      have heq : (fun t ↦ h.1 (e t)) = fun t : Set.Ici (0 : ℝ) ↦ -(t : ℝ) :=
        funext fun t ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = -(x : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact ((hneg x).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [T']; rw [e.symm_apply_apply, heq]; rfl
    · have heq : (fun t ↦ h.1 (e t)) = fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2 :=
        funext fun t ↦ by
          rw [hh]; simp only [EuclideanSpace.sumSqNorm_apply, Fin.sum_univ_one]; rfl
      have hval : h.1 (e x) = (x : ℝ) ^ 2 := by
        rw [hh]; simp only [EuclideanSpace.sumSqNorm_apply, Fin.sum_univ_one]; rfl
      rw [hval]
      exact ((hsq x).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [T']; rw [e.symm_apply_apply, heq]; rfl
  have hf_quad : (fun y : X_pos ↦ f (e.symm y)) ∈ E_pos := by
    change (fun t ↦ f (e.symm (e t))) ∈ riemannLocQuadSublattice
    simpa only [e.symm_apply_apply] using riemannLocBoundedSublattice_subset_quad hf
  obtain ⟨⟨B, hB⟩, _⟩ := hf
  have hcont' : ContinuousAt (f ∘ e.symm) (e x) :=
    hcont.comp_of_eq e.symm.continuous.continuousAt (e.symm_apply_apply x)
  have hres := tendsto_apply_posCone_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    h1E hprE hsqE (fun y k ↦ by fin_cases k; exact y.2) hwnl' hmono' htest'
    (f := ⟨fun y ↦ f (e.symm y), hf_quad⟩) ⟨B, fun y ↦ hB _⟩ hcont'
  have hshift : Tendsto (fun n ↦ T (n + 1) f x) atTop (𝓝 (f x)) := by
    have hfx : (⟨fun y ↦ f (e.symm y), hf_quad⟩ : E_pos).1 (e x) = f x :=
      congrArg f (e.symm_apply_apply x)
    rw [hfx] at hres
    exact hres.congr fun n ↦ by
      dsimp only [T']
      exact congrFun (congrArg (T (n + 1)) (funext fun t ↦ congrArg f (e.symm_apply_apply t))) x
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Section 6 Theorem (lines 1122–1126)**: for every `f ∈ ℛ_{loc,b}([0, ∞))`,
`S_n(f)(x) → f(x)` at each point `x ∈ [0, ∞)` of continuity of `f` (and hence a.e. on `[0, ∞)`). -/
theorem tendsto_szaszMirakjanKantorovich_of_continuousAt
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice)
    {x : Set.Ici (0 : ℝ)} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ szaszMirakjanKantorovich n f x) atTop (𝓝 (f x)) := by
  have hprops := @szaszMirakjanKantorovich_props
  have htest := tendsto_szaszMirakjanKantorovich_test
  exact tendsto_ici_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (T := szaszMirakjanKantorovich)
    (fun hn ↦ szaszMirakjanKantorovich_mem_quad hn)
    (fun hn ↦ (hprops hn).2.2.1)
    (fun hn ↦ (hprops hn).2.2.2)
    (fun y ↦ (htest y).1)
    (fun y ↦ (htest y).2.2.1)
    (fun y ↦ (htest y).2.2.2)
    hf hcont

/-- If `f` is locally Riemann integrable on `[0, ∞)`, then `f` is continuous at Lebesgue-a.e.
point of `[0, ∞)`. -/
theorem ae_continuousAt_of_isLocallyRiemannIci {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : IsLocallyRiemannIci f) :
    ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ)), ContinuousAt f x := by
  have hm_ae : ∀ m : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) →
      ContinuousWithinAt (extendIci f) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t := by
    intro m
    rw [← ae_restrict_iff' measurableSet_Icc]
    have hriem := (BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt).mp
      (hf 0 ((m : ℝ) + 1) le_rfl (by positivity))
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ
    have hp : MeasurePreserving e (volume.restrict (e ⁻¹' Set.Icc (0 : ℝ) ((m : ℝ) + 1)))
        (volume.restrict (Set.Icc (0 : ℝ) ((m : ℝ) + 1))) :=
      (volume_preserving_piUnique _).restrict_preimage measurableSet_Icc
    have hbox : (BoxIntegral.Box.Icc (TauCeti.BoxIntegral.intervalBox 0 ((m : ℝ) + 1)
        (by positivity)) : Set (Fin 1 → ℝ)) = e ⁻¹' Set.Icc (0 : ℝ) ((m : ℝ) + 1) := by
      ext y; simp [e, MeasurableEquiv.piUnique]
    rw [← hp.map_eq, e.measurableEmbedding.ae_map_iff, ← hbox]
    filter_upwards [hriem.2] with y hyc
    have hy_eq : (fun _ : Fin 1 ↦ e y) = y := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    exact (hyc.comp_of_eq (continuous_pi fun _ ↦ continuous_id).continuousWithinAt
      (fun t ht ↦ by rw [hbox]; exact ht) hy_eq).congr (fun _ _ ↦ rfl) rfl
  have h_all : ∀ᵐ t : ℝ, 0 < t → ContinuousAt (extendIci f) t := by
    have hall_m : ∀ᵐ t : ℝ, ∀ m : ℕ, t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) →
        ContinuousWithinAt (extendIci f) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t :=
      ae_all_iff.mpr hm_ae
    filter_upwards [hall_m] with t ht ht0
    obtain ⟨m, hm⟩ := exists_nat_gt t
    have hmem_Ioo : t ∈ Set.Ioo (0 : ℝ) ((m : ℝ) + 1) := ⟨ht0, by linarith⟩
    have hcw : ContinuousWithinAt (extendIci f) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t :=
      ht m (Ioo_subset_Icc_self hmem_Ioo)
    exact hcw.continuousAt (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)
  have h0_null : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  have hpos_ae : ∀ᵐ t : ℝ, 0 < t ∨ ¬ (0 ≤ t) := by
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with t ht
    by_cases h0 : 0 ≤ t
    · exact Or.inl (lt_of_le_of_ne h0 (Ne.symm (by simpa using ht)))
    · exact Or.inr h0
  have h_real : ∀ᵐ t : ℝ, 0 ≤ t → ContinuousAt (extendIci f) t := by
    filter_upwards [h_all, hpos_ae] with t ht hpos ht0
    rcases hpos with hlt | hnot
    · exact ht hlt
    · exact False.elim (hnot ht0)
  rw [ae_iff]
  have h_sub : {x : Set.Ici (0 : ℝ) | ¬ ContinuousAt f x} ⊆
      Subtype.val ⁻¹' {t : ℝ | 0 ≤ t ∧ ¬ ContinuousAt (extendIci f) t} := by
    intro x hx
    refine ⟨x.2, fun hcont ↦ hx ?_⟩
    have hcomp : ContinuousAt (extendIci f ∘ Subtype.val) x :=
      hcont.comp continuous_subtype_val.continuousAt
    exact hcomp.congr (Eventually.of_forall fun y ↦ extendIci_of_nonneg y.2)
  refine measure_mono_null h_sub ?_
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply]
  refine measure_mono_null (image_preimage_subset (Subtype.val : Set.Ici (0 : ℝ) → ℝ) _) ?_
  rw [ae_iff] at h_real
  simpa only [not_imp] using h_real

/-- Almost-everywhere convergence of `S_n(f)` on `[0, ∞)` for `f ∈ ℛ_{loc,b}([0, ∞))`
(Section 6 Theorem, lines 1122–1126). -/
theorem tendsto_ae_szaszMirakjanKantorovich
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice) :
    ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ)),
      Tendsto (fun n ↦ szaszMirakjanKantorovich n f x) atTop (𝓝 (f x)) := by
  filter_upwards [ae_continuousAt_of_isLocallyRiemannIci hf.2] with x hx
  exact tendsto_szaszMirakjanKantorovich_of_continuousAt hf hx

end arxiv_2206_14102

end Papers
