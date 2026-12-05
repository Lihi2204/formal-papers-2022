module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Conte, Liangwen Liao, Chengfa Wu,
   "Equivalence of two canonical lists of elliptic functions", arXiv:2208.04470,
   https://arxiv.org/abs/2208.04470. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04470.Defs
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Elliptic Briot–Bouquet Binomial ODEs and the Liao–Wu Elliptic Solutions

This module formalizes the elliptic Briot–Bouquet binomial differential equations and the explicit
one-parameter elliptic solutions of Theorems 5 and 6 of Liao–Wu from Robert Conte, Liangwen Liao,
and Chengfa Wu, *"Equivalence of two canonical lists of elliptic functions"* (`arXiv:2208.04470v1`,
`main.tex:166-180, 271-292`):

1. **Existence of genuine `PeriodPair` lattices with vanishing invariants $g_2 = 0$ or $g_3 = 0$**:
   Using the equianharmonic lattice `UpperHalfPlane.ρ.periodPair` ($g_2 = 0, g_3 \ne 0$) and the
   lemniscatic lattice `UpperHalfPlane.I.periodPair` ($g_2 \ne 0, g_3 = 0$) together with the
   homothety scaling laws `PeriodPair.g₂_smul` and `PeriodPair.g₃_smul`, we construct genuine
   Weierstrass lattices realizing any prescribed nonzero invariant $g_3$ with $g_2 = 0$, or any
   prescribed nonzero invariant $g_2$ with $g_3 = 0$.
2. **The four canonical elliptic Briot–Bouquet binomial ODEs** (`main.tex:170-179`): for any period
   pair `L : PeriodPair` and translation parameter `z₀ : ℂ`, the four shifted elliptic functions
   $\wp(z - z_0)$, $\wp'(z - z_0)$ ($g_2 = 0$), $\wp^2(z - z_0)$ ($g_3 = 0$), and
   $\wp^3(z - z_0)$ ($g_2 = 0$) are doubly periodic (`Function.Periodic`), meromorphic on
   $\mathbb{C}$ (`Meromorphic`), and satisfy their respective Briot–Bouquet binomial differential
   equations both pointwise and on a neighborhood of every non-lattice point
   $z - z_0 \notin L.\text{lattice}$.
3. **General elliptic solutions of Liao–Wu Theorems 5 and 6** (`main.tex:273-287`, Eqs. (4)–(7)):
   * Theorem 5 binomial equation $(u')^3 = L^3 u^2 (u - 1)^2 (u + 1)^2$ and its general elliptic
     solution $u(z) = -\frac{2 L^3}{27 \wp'(z - z_0)}$ on a lattice with $g_2 = 0$ and
     $g_3 = -4 L^6 / 729$, expressed as a homographic transform of $\wp'(z - z_0)$.
   * Theorem 6 binomial equation $(u')^4 = L^4 u^2 (u - 1)^3 (u + 1)^3$ and its general elliptic
     solution $u(z) = 1 + \frac{L^4}{32 (\wp^2(z - z_0) - L^4 / 64)}$ on a lattice with
     $g_2 = -L^4 / 16$ and $g_3 = 0$, expressed as a homographic transform of $\wp^2(z - z_0)$.
   * Non-vacuity witness theorems `exists_thm5Solution_witness` and `exists_thm6Solution_witness`
     exhibiting genuine `PeriodPair` lattices and evaluation points $z \in \mathbb{C}$ with
     nonvanishing derivative satisfying all hypotheses of both theorems under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_04470

open Complex Filter PeriodPair Topology UpperHalfPlane

/-! ### Existence of genuine `PeriodPair` lattices with vanishing $g_2$ or $g_3$ -/

/-- For any Weierstrass period pair `L : PeriodPair` with `L.g₂ = 0`, the nonvanishing of the
modular discriminant `L.weierstrassCurve_Δ_ne_zero` forces `L.g₃ ≠ 0`. -/
theorem g₃_ne_zero_of_g₂_eq_zero (L : PeriodPair) (hg₂ : L.g₂ = 0) : L.g₃ ≠ 0 := by
  intro hg₃
  apply L.weierstrassCurve_Δ_ne_zero
  rw [L.weierstrassCurve_Δ, hg₂, hg₃]
  ring

/-- For any Weierstrass period pair `L : PeriodPair` with `L.g₃ = 0`, the nonvanishing of the
modular discriminant `L.weierstrassCurve_Δ_ne_zero` forces `L.g₂ ≠ 0`. -/
theorem g₂_ne_zero_of_g₃_eq_zero (L : PeriodPair) (hg₃ : L.g₃ = 0) : L.g₂ ≠ 0 := by
  intro hg₂
  apply L.weierstrassCurve_Δ_ne_zero
  rw [L.weierstrassCurve_Δ, hg₂, hg₃]
  ring

/-- The equianharmonic period pair `UpperHalfPlane.ρ.periodPair` has `g₂ = 0`. -/
theorem periodPair_ρ_g₂_eq_zero : UpperHalfPlane.ρ.periodPair.g₂ = 0 := by
  rw [UpperHalfPlane.g₂_periodPair, TauCeti.ModularForm.E₄_ρ, mul_zero]

/-- The equianharmonic period pair `UpperHalfPlane.ρ.periodPair` has `g₃ ≠ 0`. -/
theorem periodPair_ρ_g₃_ne_zero : UpperHalfPlane.ρ.periodPair.g₃ ≠ 0 :=
  g₃_ne_zero_of_g₂_eq_zero UpperHalfPlane.ρ.periodPair periodPair_ρ_g₂_eq_zero

/-- The lemniscatic period pair `UpperHalfPlane.I.periodPair` has `g₃ = 0`. -/
theorem periodPair_I_g₃_eq_zero : UpperHalfPlane.I.periodPair.g₃ = 0 := by
  rw [UpperHalfPlane.g₃_periodPair, TauCeti.ModularForm.E₆_I, mul_zero]

/-- The lemniscatic period pair `UpperHalfPlane.I.periodPair` has `g₂ ≠ 0`. -/
theorem periodPair_I_g₂_ne_zero : UpperHalfPlane.I.periodPair.g₂ ≠ 0 :=
  g₂_ne_zero_of_g₃_eq_zero UpperHalfPlane.I.periodPair periodPair_I_g₃_eq_zero

private lemma exists_units_pow_eq {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℂˣ, (c : ℂ) ^ n = a := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let w : ℂ := Complex.exp (Complex.log a / (n : ℂ))
  refine ⟨Units.mk0 w (Complex.exp_ne_zero _), ?_⟩
  change w ^ n = a
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC, Complex.exp_log ha]

/-- For every nonzero complex number `g₃`, there exists a genuine Weierstrass period pair
`L : PeriodPair` with `L.g₂ = 0` and `L.g₃ = g₃`. -/
theorem exists_periodPair_g₂_eq_zero (g₃ : ℂ) (hg₃ : g₃ ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = 0 ∧ L.g₃ = g₃ := by
  let L₀ : PeriodPair := UpperHalfPlane.ρ.periodPair
  have hL₀_g₂ : L₀.g₂ = 0 := periodPair_ρ_g₂_eq_zero
  have hL₀_g₃ : L₀.g₃ ≠ 0 := periodPair_ρ_g₃_ne_zero
  obtain ⟨c, hc⟩ := exists_units_pow_eq (div_ne_zero hL₀_g₃ hg₃) (by decide : (6 : ℕ) ≠ 0)
  refine ⟨c • L₀, ?_, ?_⟩
  · rw [PeriodPair.g₂_smul, hL₀_g₂, zero_div]
  · rw [PeriodPair.g₃_smul, hc, div_div_cancel₀ hL₀_g₃]

/-- For every nonzero complex number `g₂`, there exists a genuine Weierstrass period pair
`L : PeriodPair` with `L.g₂ = g₂` and `L.g₃ = 0`. -/
theorem exists_periodPair_g₃_eq_zero (g₂ : ℂ) (hg₂ : g₂ ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = 0 := by
  let L₀ : PeriodPair := UpperHalfPlane.I.periodPair
  have hL₀_g₂ : L₀.g₂ ≠ 0 := periodPair_I_g₂_ne_zero
  have hL₀_g₃ : L₀.g₃ = 0 := periodPair_I_g₃_eq_zero
  obtain ⟨c, hc⟩ := exists_units_pow_eq (div_ne_zero hL₀_g₂ hg₂) (by decide : (4 : ℕ) ≠ 0)
  refine ⟨c • L₀, ?_, ?_⟩
  · rw [PeriodPair.g₂_smul, hc, div_div_cancel₀ hL₀_g₂]
  · rw [PeriodPair.g₃_smul, hL₀_g₃, zero_div]

/-! ### Neighbourhood, analyticity, periodicity, and meromorphicity of shifted Weierstrass maps -/

/-- If `z - z₀ ∉ L.lattice`, then `w - z₀ ∉ L.lattice` for all `w` in a neighborhood of `z`. -/
theorem eventually_sub_notMem_lattice (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) : ∀ᶠ w in 𝓝 z, w - z₀ ∉ L.lattice :=
  (continuousAt_id.sub continuousAt_const).eventually
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)

/-- The shifted Weierstrass function `w ↦ ℘[L] (w - z₀)` is analytic at every `z` with
`z - z₀ ∉ L.lattice`. -/
theorem analyticAt_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀)) z := by
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - z₀) z := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (f := fun w : ℂ ↦ w - z₀) (L.analyticOnNhd_weierstrassP (z - z₀) hz) hsub

/-- The shifted Weierstrass derivative `w ↦ ℘'[L] (w - z₀)` is analytic at every `z` with
`z - z₀ ∉ L.lattice`. -/
theorem analyticAt_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) : AnalyticAt ℂ (fun w ↦ ℘'[L] (w - z₀)) z := by
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - z₀) z := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (f := fun w : ℂ ↦ w - z₀)
    (L.analyticOnNhd_derivWeierstrassP (z - z₀) hz) hsub

/-- The squared shifted Weierstrass function `w ↦ ℘[L] (w - z₀) ^ 2` is analytic at every `z`
with `z - z₀ ∉ L.lattice`. -/
theorem analyticAt_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀) ^ 2) z :=
  (analyticAt_weierstrassP_sub L z₀ hz).pow 2

/-- The cubed shifted Weierstrass function `w ↦ ℘[L] (w - z₀) ^ 3` is analytic at every `z`
with `z - z₀ ∉ L.lattice`. -/
theorem analyticAt_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) : AnalyticAt ℂ (fun w ↦ ℘[L] (w - z₀) ^ 3) z :=
  (analyticAt_weierstrassP_sub L z₀ hz).pow 3

/-- Lattice periodicity of `w ↦ ℘[L] (w - z₀)`. -/
theorem periodic_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (fun w ↦ ℘[L] (w - z₀)) l := by
  intro w
  dsimp only
  rw [add_sub_right_comm, L.periodic_weierstrassP l (w - z₀)]

/-- Lattice periodicity of `w ↦ ℘'[L] (w - z₀)`. -/
theorem periodic_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (fun w ↦ ℘'[L] (w - z₀)) l := by
  intro w
  dsimp only
  rw [add_sub_right_comm, L.periodic_derivWeierstrassP l (w - z₀)]

/-- Lattice periodicity of `w ↦ ℘[L] (w - z₀) ^ 2`. -/
theorem periodic_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (fun w ↦ ℘[L] (w - z₀) ^ 2) l := by
  intro w
  have h := periodic_weierstrassP_sub L z₀ l w
  dsimp only at h ⊢
  rw [h]

/-- Lattice periodicity of `w ↦ ℘[L] (w - z₀) ^ 3`. -/
theorem periodic_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (fun w ↦ ℘[L] (w - z₀) ^ 3) l := by
  intro w
  have h := periodic_weierstrassP_sub L z₀ l w
  dsimp only at h ⊢
  rw [h]

/-- Global meromorphicity on `ℂ` of `w ↦ ℘[L] (w - z₀)`. -/
theorem meromorphic_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) :
    Meromorphic (fun w ↦ ℘[L] (w - z₀)) :=
  fun z ↦ meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr
    (L.meromorphic_weierstrassP (z - z₀))

/-- Global meromorphicity on `ℂ` of `w ↦ ℘'[L] (w - z₀)`. -/
theorem meromorphic_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ) :
    Meromorphic (fun w ↦ ℘'[L] (w - z₀)) :=
  fun z ↦ meromorphicAt_comp_sub_const_iff_meromorphicAt.mpr
    (L.meromorphic_derivWeierstrassP (z - z₀))

/-- Global meromorphicity on `ℂ` of `w ↦ ℘[L] (w - z₀) ^ 2`. -/
theorem meromorphic_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ) :
    Meromorphic (fun w ↦ ℘[L] (w - z₀) ^ 2) :=
  fun z ↦ (meromorphic_weierstrassP_sub L z₀ z).pow 2

/-- Global meromorphicity on `ℂ` of `w ↦ ℘[L] (w - z₀) ^ 3`. -/
theorem meromorphic_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ) :
    Meromorphic (fun w ↦ ℘[L] (w - z₀) ^ 3) :=
  fun z ↦ (meromorphic_weierstrassP_sub L z₀ z).pow 3

/-! ### The four canonical elliptic Briot–Bouquet binomial ODEs (`main.tex:170-179`) -/

/-- Derivative of the shifted Weierstrass function `w ↦ ℘[L] (w - z₀)` at `z - z₀ ∉ L.lattice`. -/
theorem hasDerivAt_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    HasDerivAt (fun w ↦ ℘[L] (w - z₀)) (℘'[L] (z - z₀)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := by
    simpa using (hasDerivAt_id z).sub_const z₀
  simpa only [Function.comp_def, mul_one] using (L.hasDerivAt_weierstrassP hz).comp z hsub

/-- Pointwise `deriv` formula for `w ↦ ℘[L] (w - z₀)`. -/
theorem deriv_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    deriv (fun w ↦ ℘[L] (w - z₀)) z = ℘'[L] (z - z₀) :=
  (hasDerivAt_weierstrassP_sub L z₀ hz).deriv

/-- **First canonical elliptic Briot–Bouquet binomial equation** (`main.tex:170-179`, $k = 2$):
$u(w) = \wp(w - z_0; g_2, g_3)$ satisfies $(u'(z))^2 = 4 u(z)^3 - g_2 u(z) - g_3$ at every point
$z$ with $z - z_0 \notin L.\text{lattice}$. -/
theorem satisfiesBinomialODEAt_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEAt 2 (briotBouquetBinomialRHS1 L.g₂ L.g₃)
      (fun w ↦ ℘[L] (w - z₀)) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_weierstrassP_sub L z₀ hz,
    L.derivWeierstrassP_sq (z - z₀) hz, briotBouquetBinomialRHS1_apply]

/-- Local-neighborhood form of the first canonical elliptic Briot–Bouquet binomial equation
(`main.tex:170-179`, $k = 2$). -/
theorem satisfiesBinomialODEOnNhd_weierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEOnNhd 2 (briotBouquetBinomialRHS1 L.g₂ L.g₃)
      (fun w ↦ ℘[L] (w - z₀)) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz] with w hw
  exact (satisfiesBinomialODEAt_iff ..).mp (satisfiesBinomialODEAt_weierstrassP_sub L z₀ hw)

/-- Derivative of the shifted Weierstrass derivative `w ↦ ℘'[L] (w - z₀)` at
`z - z₀ ∉ L.lattice`. -/
theorem hasDerivAt_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    HasDerivAt (fun w ↦ ℘'[L] (w - z₀)) (6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := by
    simpa using (hasDerivAt_id z).sub_const z₀
  simpa only [Function.comp_def, mul_one] using (L.hasDerivAt_derivWeierstrassP hz).comp z hsub

/-- Pointwise `deriv` formula for `w ↦ ℘'[L] (w - z₀)`. -/
theorem deriv_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    deriv (fun w ↦ ℘'[L] (w - z₀)) z = 6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2 :=
  (hasDerivAt_derivWeierstrassP_sub L z₀ hz).deriv

/-- **Second canonical elliptic Briot–Bouquet binomial equation** (`main.tex:170-179`, $k = 3$):
when $g_2 = 0$, $u(w) = \wp'(w - z_0; 0, g_3)$ satisfies
$(u'(z))^3 = \frac{27}{2}(u(z)^2 + g_3)^2$ at every point $z$ with
$z - z_0 \notin L.\text{lattice}$. -/
theorem satisfiesBinomialODEAt_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₂ : L.g₂ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEAt 3 (briotBouquetBinomialRHS2 L.g₃)
      (fun w ↦ ℘'[L] (w - z₀)) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_derivWeierstrassP_sub L z₀ hz,
    briotBouquetBinomialRHS2_apply, hg₂]
  have hsq := L.derivWeierstrassP_sq (z - z₀) hz
  rw [hg₂] at hsq
  linear_combination -(27 / 2 * (℘'[L] (z - z₀) ^ 2 + 4 * ℘[L] (z - z₀) ^ 3 + L.g₃)) * hsq

/-- Local-neighborhood form of the second canonical elliptic Briot–Bouquet binomial equation
(`main.tex:170-179`, $k = 3$). -/
theorem satisfiesBinomialODEOnNhd_derivWeierstrassP_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₂ : L.g₂ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEOnNhd 3 (briotBouquetBinomialRHS2 L.g₃)
      (fun w ↦ ℘'[L] (w - z₀)) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz] with w hw
  exact (satisfiesBinomialODEAt_iff ..).mp
    (satisfiesBinomialODEAt_derivWeierstrassP_sub L z₀ hg₂ hw)

/-- Equivalence between the expanded form $16 u^3 (4 u - g_2)^2$ and the factored form
$256 (u - g_2 / 4)^2 u^3$ of the third elliptic Briot–Bouquet right-hand side
(`main.tex:170-179`). -/
theorem briotBouquetBinomialRHS3_eq_factored (g₂ u : ℂ) :
    briotBouquetBinomialRHS3 g₂ u = 256 * (u - g₂ / 4) ^ 2 * u ^ 3 := by
  rw [briotBouquetBinomialRHS3_apply]
  ring

/-- Derivative of the squared shifted Weierstrass function `w ↦ ℘[L] (w - z₀) ^ 2` at
`z - z₀ ∉ L.lattice`. -/
theorem hasDerivAt_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    HasDerivAt (fun w ↦ ℘[L] (w - z₀) ^ 2) (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)) z := by
  have h := (hasDerivAt_weierstrassP_sub L z₀ hz).pow 2
  have hval : ((2 : ℕ) : ℂ) * ℘[L] (z - z₀) ^ (2 - 1) * ℘'[L] (z - z₀) =
      2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀) := by ring
  rw [hval] at h
  exact h

/-- Pointwise `deriv` formula for `w ↦ ℘[L] (w - z₀) ^ 2`. -/
theorem deriv_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    deriv (fun w ↦ ℘[L] (w - z₀) ^ 2) z = 2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀) :=
  (hasDerivAt_weierstrassP_sq_sub L z₀ hz).deriv

/-- **Third canonical elliptic Briot–Bouquet binomial equation** (`main.tex:170-179`, $k = 4$):
when $g_3 = 0$, $u(w) = \wp^2(w - z_0; g_2, 0)$ satisfies
$(u'(z))^4 = 16 u(z)^3 (4 u(z) - g_2)^2 = 256 (u(z) - g_2 / 4)^2 u(z)^3$ at every point $z$ with
$z - z_0 \notin L.\text{lattice}$. -/
theorem satisfiesBinomialODEAt_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₃ : L.g₃ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEAt 4 (briotBouquetBinomialRHS3 L.g₂)
      (fun w ↦ ℘[L] (w - z₀) ^ 2) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_weierstrassP_sq_sub L z₀ hz,
    briotBouquetBinomialRHS3_apply]
  have hsq := L.derivWeierstrassP_sq (z - z₀) hz
  rw [hg₃] at hsq
  linear_combination
    16 * ℘[L] (z - z₀) ^ 4 *
      (℘'[L] (z - z₀) ^ 2 + 4 * ℘[L] (z - z₀) ^ 3 - L.g₂ * ℘[L] (z - z₀)) * hsq

/-- Local-neighborhood form of the third canonical elliptic Briot–Bouquet binomial equation
(`main.tex:170-179`, $k = 4$). -/
theorem satisfiesBinomialODEOnNhd_weierstrassP_sq_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₃ : L.g₃ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEOnNhd 4 (briotBouquetBinomialRHS3 L.g₂)
      (fun w ↦ ℘[L] (w - z₀) ^ 2) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz] with w hw
  exact (satisfiesBinomialODEAt_iff ..).mp
    (satisfiesBinomialODEAt_weierstrassP_sq_sub L z₀ hg₃ hw)

/-- Equivalence between the expanded form $729 u^4 (4 u - g_3)^3$ and the factored form
$46656 (u - g_3 / 4)^3 u^4$ of the fourth elliptic Briot–Bouquet right-hand side
(`main.tex:170-179`). -/
theorem briotBouquetBinomialRHS4_eq_factored (g₃ u : ℂ) :
    briotBouquetBinomialRHS4 g₃ u = 46656 * (u - g₃ / 4) ^ 3 * u ^ 4 := by
  rw [briotBouquetBinomialRHS4_apply]
  ring

/-- Derivative of the cubed shifted Weierstrass function `w ↦ ℘[L] (w - z₀) ^ 3` at
`z - z₀ ∉ L.lattice`. -/
theorem hasDerivAt_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    HasDerivAt (fun w ↦ ℘[L] (w - z₀) ^ 3) (3 * ℘[L] (z - z₀) ^ 2 * ℘'[L] (z - z₀)) z := by
  have h := (hasDerivAt_weierstrassP_sub L z₀ hz).pow 3
  have hval : ((3 : ℕ) : ℂ) * ℘[L] (z - z₀) ^ (3 - 1) * ℘'[L] (z - z₀) =
      3 * ℘[L] (z - z₀) ^ 2 * ℘'[L] (z - z₀) := by ring
  rw [hval] at h
  exact h

/-- Pointwise `deriv` formula for `w ↦ ℘[L] (w - z₀) ^ 3`. -/
theorem deriv_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) :
    deriv (fun w ↦ ℘[L] (w - z₀) ^ 3) z = 3 * ℘[L] (z - z₀) ^ 2 * ℘'[L] (z - z₀) :=
  (hasDerivAt_weierstrassP_cube_sub L z₀ hz).deriv

/-- **Fourth canonical elliptic Briot–Bouquet binomial equation** (`main.tex:170-179`, $k = 6$):
when $g_2 = 0$, $u(w) = \wp^3(w - z_0; 0, g_3)$ satisfies
$(u'(z))^6 = 729 u(z)^4 (4 u(z) - g_3)^3 = 46656 (u(z) - g_3 / 4)^3 u(z)^4$ at every point $z$
with $z - z_0 \notin L.\text{lattice}$. -/
theorem satisfiesBinomialODEAt_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₂ : L.g₂ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEAt 6 (briotBouquetBinomialRHS4 L.g₃)
      (fun w ↦ ℘[L] (w - z₀) ^ 3) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_weierstrassP_cube_sub L z₀ hz,
    briotBouquetBinomialRHS4_apply]
  have hsq := L.derivWeierstrassP_sq (z - z₀) hz
  rw [hg₂] at hsq
  linear_combination
    729 * ℘[L] (z - z₀) ^ 12 *
      (℘'[L] (z - z₀) ^ 4 + ℘'[L] (z - z₀) ^ 2 * (4 * ℘[L] (z - z₀) ^ 3 - L.g₃) +
        (4 * ℘[L] (z - z₀) ^ 3 - L.g₃) ^ 2) * hsq

/-- Local-neighborhood form of the fourth canonical elliptic Briot–Bouquet binomial equation
(`main.tex:170-179`, $k = 6$). -/
theorem satisfiesBinomialODEOnNhd_weierstrassP_cube_sub (L : PeriodPair) (z₀ : ℂ)
    (hg₂ : L.g₂ = 0) {z : ℂ} (hz : z - z₀ ∉ L.lattice) :
    SatisfiesBinomialODEOnNhd 6 (briotBouquetBinomialRHS4 L.g₃)
      (fun w ↦ ℘[L] (w - z₀) ^ 3) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz] with w hw
  exact (satisfiesBinomialODEAt_iff ..).mp
    (satisfiesBinomialODEAt_weierstrassP_cube_sub L z₀ hg₂ hw)

/-! ### Theorems 5 and 6 of Liao–Wu and their general elliptic solutions (`main.tex:273-287`) -/

/-- Right-hand side of the Theorem 5 Briot–Bouquet binomial equation (`main.tex:276`, Eq. (4)):
$R_{\mathrm{Thm5}}(c, u) = c^3 u^2 (u - 1)^2 (u + 1)^2$ (with parameter `c` denoting the paper's
nonzero constant $L$). -/
def thm5BinomialRHS (c u : ℂ) : ℂ :=
  c ^ 3 * u ^ 2 * (u - 1) ^ 2 * (u + 1) ^ 2

theorem thm5BinomialRHS_def (c u : ℂ) :
    thm5BinomialRHS c u = c ^ 3 * u ^ 2 * (u - 1) ^ 2 * (u + 1) ^ 2 := by rfl

@[simp]
theorem thm5BinomialRHS_apply (c u : ℂ) :
    thm5BinomialRHS c u = c ^ 3 * u ^ 2 * (u - 1) ^ 2 * (u + 1) ^ 2 := by rfl

/-- Right-hand side of the Theorem 6 Briot–Bouquet binomial equation (`main.tex:278`, Eq. (5)):
$R_{\mathrm{Thm6}}(c, u) = c^4 u^2 (u - 1)^3 (u + 1)^3$ (with parameter `c` denoting the paper's
nonzero constant $L$). -/
def thm6BinomialRHS (c u : ℂ) : ℂ :=
  c ^ 4 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3

theorem thm6BinomialRHS_def (c u : ℂ) :
    thm6BinomialRHS c u = c ^ 4 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3 := by rfl

@[simp]
theorem thm6BinomialRHS_apply (c u : ℂ) :
    thm6BinomialRHS c u = c ^ 4 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3 := by rfl

/-- General elliptic solution of the Theorem 5 binomial equation (`main.tex:282`, Eq. (6)):
$u(z) = -\frac{2 c^3}{27 \wp'(z - z_0)}$. -/
noncomputable def thm5Solution (L : PeriodPair) (c z₀ z : ℂ) : ℂ :=
  -(2 * c ^ 3) / (27 * ℘'[L] (z - z₀))

theorem thm5Solution_def (L : PeriodPair) (c z₀ z : ℂ) :
    thm5Solution L c z₀ z = -(2 * c ^ 3) / (27 * ℘'[L] (z - z₀)) := by rfl

@[simp]
theorem thm5Solution_apply (L : PeriodPair) (c z₀ z : ℂ) :
    thm5Solution L c z₀ z = -(2 * c ^ 3) / (27 * ℘'[L] (z - z₀)) := by rfl

/-- General elliptic solution of the Theorem 6 binomial equation (`main.tex:284`, Eq. (7)):
$u(z) = 1 + \frac{c^4}{32 (\wp^2(z - z_0) - c^4 / 64)}$. -/
noncomputable def thm6Solution (L : PeriodPair) (c z₀ z : ℂ) : ℂ :=
  1 + c ^ 4 / (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64))

theorem thm6Solution_def (L : PeriodPair) (c z₀ z : ℂ) :
    thm6Solution L c z₀ z = 1 + c ^ 4 / (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) := by rfl

@[simp]
theorem thm6Solution_apply (L : PeriodPair) (c z₀ z : ℂ) :
    thm6Solution L c z₀ z = 1 + c ^ 4 / (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) := by rfl

/-- The Theorem 5 solution `thm5Solution L c z₀` is a homographic transformation of
`w ↦ ℘'[L] (w - z₀)` (`main.tex:282, 288-291`). -/
theorem thm5Solution_eq_homography (L : PeriodPair) (c z₀ z : ℂ) :
    thm5Solution L c z₀ z = homography 0 (-(2 * c ^ 3)) 27 0 (℘'[L] (z - z₀)) := by
  rw [thm5Solution_apply, homography_apply]
  ring

/-- The Theorem 6 solution `thm6Solution L c z₀` is a homographic transformation of
`w ↦ ℘[L] (w - z₀) ^ 2` at every point where `℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0`
(`main.tex:284, 288-291`). -/
theorem thm6Solution_eq_homography (L : PeriodPair) (c z₀ z : ℂ)
    (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    thm6Solution L c z₀ z =
      homography 1 (c ^ 4 / 64) 1 (-(c ^ 4 / 64)) (℘[L] (z - z₀) ^ 2) := by
  rw [thm6Solution_apply, homography_apply]
  have hden1 : 1 * ℘[L] (z - z₀) ^ 2 + -(c ^ 4 / 64) ≠ 0 := by
    rwa [show 1 * ℘[L] (z - z₀) ^ 2 + -(c ^ 4 / 64) = ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 by ring]
  have hden32 : (32 : ℂ) * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64) ≠ 0 :=
    mul_ne_zero (by norm_num) hden
  rw [one_add_div hden32, div_eq_div_iff hden32 hden1]
  ring

/-- Lattice periodicity of `thm5Solution L c z₀`. -/
theorem periodic_thm5Solution (L : PeriodPair) (c z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (thm5Solution L c z₀) l := by
  intro w
  simp only [thm5Solution_apply, periodic_derivWeierstrassP_sub L z₀ l w]

/-- Lattice periodicity of `thm6Solution L c z₀`. -/
theorem periodic_thm6Solution (L : PeriodPair) (c z₀ : ℂ) (l : L.lattice) :
    Function.Periodic (thm6Solution L c z₀) l := by
  intro w
  simp only [thm6Solution_apply, periodic_weierstrassP_sub L z₀ l w]

/-- Global meromorphicity on `ℂ` of `thm5Solution L c z₀`. -/
theorem meromorphic_thm5Solution (L : PeriodPair) (c z₀ : ℂ) :
    Meromorphic (thm5Solution L c z₀) := by
  intro z
  have hnum : MeromorphicAt (fun _ : ℂ ↦ -(2 * c ^ 3)) z := MeromorphicAt.const _ z
  have hden : MeromorphicAt (fun w : ℂ ↦ 27 * ℘'[L] (w - z₀)) z :=
    (MeromorphicAt.const (27 : ℂ) z).mul (meromorphic_derivWeierstrassP_sub L z₀ z)
  exact hnum.div hden

/-- Global meromorphicity on `ℂ` of `thm6Solution L c z₀`. -/
theorem meromorphic_thm6Solution (L : PeriodPair) (c z₀ : ℂ) :
    Meromorphic (thm6Solution L c z₀) := by
  intro z
  have h1 : MeromorphicAt (fun _ : ℂ ↦ (1 : ℂ)) z := MeromorphicAt.const _ z
  have hnum : MeromorphicAt (fun _ : ℂ ↦ c ^ 4) z := MeromorphicAt.const _ z
  have hsub : MeromorphicAt (fun w : ℂ ↦ ℘[L] (w - z₀) ^ 2 - c ^ 4 / 64) z :=
    (meromorphic_weierstrassP_sq_sub L z₀ z).sub (MeromorphicAt.const _ z)
  have hden : MeromorphicAt (fun w : ℂ ↦ 32 * (℘[L] (w - z₀) ^ 2 - c ^ 4 / 64)) z :=
    (MeromorphicAt.const (32 : ℂ) z).mul hsub
  exact h1.add (hnum.div hden)

/-- Analyticity of `thm5Solution L c z₀` at any non-lattice point where
`℘'[L] (z - z₀) ≠ 0`. -/
theorem analyticAt_thm5Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    AnalyticAt ℂ (thm5Solution L c z₀) z :=
  analyticAt_const.div (analyticAt_const.mul (analyticAt_derivWeierstrassP_sub L z₀ hz))
    (mul_ne_zero (by norm_num) hdp)

/-- Analyticity of `thm6Solution L c z₀` at any non-lattice point where
`℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0`. -/
theorem analyticAt_thm6Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    AnalyticAt ℂ (thm6Solution L c z₀) z :=
  analyticAt_const.add
    (analyticAt_const.div
      (analyticAt_const.mul ((analyticAt_weierstrassP_sq_sub L z₀ hz).sub analyticAt_const))
      (mul_ne_zero (by norm_num) hden))

/-- Derivative of `thm5Solution L c z₀` at any non-lattice point where `℘'[L] (z - z₀) ≠ 0`. -/
theorem hasDerivAt_thm5Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    HasDerivAt (thm5Solution L c z₀)
      (2 * c ^ 3 * (6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2) / (27 * ℘'[L] (z - z₀) ^ 2)) z := by
  have hden : (27 : ℂ) * ℘'[L] (z - z₀) + 0 ≠ 0 := by
    simpa using mul_ne_zero (by norm_num : (27 : ℂ) ≠ 0) hdp
  have hcomp := hasDerivAt_homography_comp (a := 0) (b := -(2 * c ^ 3)) (c := 27) (d := 0)
    (hasDerivAt_derivWeierstrassP_sub L z₀ hz) hden
  have hfun :
      (fun w ↦ homography 0 (-(2 * c ^ 3)) 27 0 (℘'[L] (w - z₀))) = thm5Solution L c z₀ := by
    ext w
    exact (thm5Solution_eq_homography L c z₀ w).symm
  have hval :
      ((0 * 0 - -(2 * c ^ 3) * 27) * (6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2) /
          (27 * ℘'[L] (z - z₀) + 0) ^ 2) =
        2 * c ^ 3 * (6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2) / (27 * ℘'[L] (z - z₀) ^ 2) := by
    ring
  rw [hfun, hval] at hcomp
  exact hcomp

/-- Pointwise `deriv` formula for `thm5Solution L c z₀`. -/
theorem deriv_thm5Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    deriv (thm5Solution L c z₀) z =
      2 * c ^ 3 * (6 * ℘[L] (z - z₀) ^ 2 - L.g₂ / 2) / (27 * ℘'[L] (z - z₀) ^ 2) :=
  (hasDerivAt_thm5Solution L c z₀ hz hdp).deriv

/-- **Liao–Wu Theorem 5 elliptic solution verification** (`main.tex:276, 282`, Eqs. (4) and (6)):
on any Weierstrass lattice `L : PeriodPair` with invariants `L.g₂ = 0` and
`L.g₃ = -(4 * c ^ 6 / 729)`, the function $u(z) = -\frac{2 c^3}{27 \wp'(z - z_0)}$ satisfies
$(u'(z))^3 = c^3 u(z)^2 (u(z) - 1)^2 (u(z) + 1)^2$ at every point $z$ with
$z - z_0 \notin L.\text{lattice}$ and $\wp'(z - z_0) \ne 0$. -/
theorem satisfiesBinomialODEAt_thm5Solution (L : PeriodPair) (c z₀ : ℂ)
    (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = -(4 * c ^ 6 / 729)) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesBinomialODEAt 3 (thm5BinomialRHS c) (thm5Solution L c z₀) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_thm5Solution L c z₀ hz hdp,
    thm5BinomialRHS_apply, thm5Solution_apply, hg₂]
  have hsq := L.derivWeierstrassP_sq (z - z₀) hz
  rw [hg₂, hg₃] at hsq
  have hcube : 4 * ℘[L] (z - z₀) ^ 3 = ℘'[L] (z - z₀) ^ 2 - 4 * c ^ 6 / 729 := by
    linear_combination -hsq
  have hstep :
      (2 * c ^ 3 * (6 * ℘[L] (z - z₀) ^ 2 - 0 / 2) / (27 * ℘'[L] (z - z₀) ^ 2)) ^ 3 =
        4 * c ^ 9 * (4 * ℘[L] (z - z₀) ^ 3) ^ 2 / (729 * ℘'[L] (z - z₀) ^ 6) := by
    ring
  rw [hstep, hcube]
  field_simp [hdp]
  ring

/-- Local-neighborhood form of the Liao–Wu Theorem 5 elliptic solution verification
(`main.tex:276, 282`, Eqs. (4) and (6)). -/
theorem satisfiesBinomialODEOnNhd_thm5Solution (L : PeriodPair) (c z₀ : ℂ)
    (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = -(4 * c ^ 6 / 729)) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hdp : ℘'[L] (z - z₀) ≠ 0) :
    SatisfiesBinomialODEOnNhd 3 (thm5BinomialRHS c) (thm5Solution L c z₀) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  have hdp_ev : ∀ᶠ w in 𝓝 z, ℘'[L] (w - z₀) ≠ 0 :=
    (analyticAt_derivWeierstrassP_sub L z₀ hz).continuousAt.eventually_ne hdp
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz, hdp_ev] with w hw hdpw
  exact (satisfiesBinomialODEAt_iff ..).mp
    (satisfiesBinomialODEAt_thm5Solution L c z₀ hg₂ hg₃ hw hdpw)

/-- Derivative of `thm6Solution L c z₀` at any non-lattice point where
`℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0`. -/
theorem hasDerivAt_thm6Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    HasDerivAt (thm6Solution L c z₀)
      (-(c ^ 4 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)) /
        (16 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64) ^ 2)) z := by
  have hsub : HasDerivAt (fun w ↦ ℘[L] (w - z₀) ^ 2 - c ^ 4 / 64)
      (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)) z := by
    simpa using (hasDerivAt_weierstrassP_sq_sub L z₀ hz).sub_const (c ^ 4 / 64)
  have hmul : HasDerivAt (fun w ↦ 32 * (℘[L] (w - z₀) ^ 2 - c ^ 4 / 64))
      (32 * (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀))) z :=
    hsub.const_mul 32
  have hden32 : (32 : ℂ) * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64) ≠ 0 :=
    mul_ne_zero (by norm_num) hden
  have hdiv : HasDerivAt (fun w ↦ c ^ 4 / (32 * (℘[L] (w - z₀) ^ 2 - c ^ 4 / 64)))
      ((0 * (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) -
          c ^ 4 * (32 * (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)))) /
        (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) ^ 2) z :=
    (hasDerivAt_const z (c ^ 4)).div hmul hden32
  have hadd : HasDerivAt (thm6Solution L c z₀)
      (0 + (0 * (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) -
          c ^ 4 * (32 * (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)))) /
        (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) ^ 2) z :=
    (hasDerivAt_const z (1 : ℂ)).add hdiv
  have hval :
      0 + (0 * (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) -
          c ^ 4 * (32 * (2 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)))) /
        (32 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64)) ^ 2 =
        -(c ^ 4 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)) /
          (16 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64) ^ 2) := by
    rw [zero_add, div_eq_div_iff (pow_ne_zero 2 hden32)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden))]
    ring
  rwa [hval] at hadd

/-- Pointwise `deriv` formula for `thm6Solution L c z₀`. -/
theorem deriv_thm6Solution (L : PeriodPair) (c z₀ : ℂ) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    deriv (thm6Solution L c z₀) z =
      -(c ^ 4 * ℘[L] (z - z₀) * ℘'[L] (z - z₀)) /
        (16 * (℘[L] (z - z₀) ^ 2 - c ^ 4 / 64) ^ 2) :=
  (hasDerivAt_thm6Solution L c z₀ hz hden).deriv

/-- **Liao–Wu Theorem 6 elliptic solution verification** (`main.tex:278, 284`, Eqs. (5) and (7)):
on any Weierstrass lattice `L : PeriodPair` with invariants `L.g₂ = -(c ^ 4 / 16)` and
`L.g₃ = 0`, the function $u(z) = 1 + \frac{c^4}{32 (\wp^2(z - z_0) - c^4 / 64)}$ satisfies
$(u'(z))^4 = c^4 u(z)^2 (u(z) - 1)^3 (u(z) + 1)^3$ at every point $z$ with
$z - z_0 \notin L.\text{lattice}$ and $\wp^2(z - z_0) - c^4 / 64 \ne 0$. -/
theorem satisfiesBinomialODEAt_thm6Solution (L : PeriodPair) (c z₀ : ℂ)
    (hg₂ : L.g₂ = -(c ^ 4 / 16)) (hg₃ : L.g₃ = 0) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    SatisfiesBinomialODEAt 4 (thm6BinomialRHS c) (thm6Solution L c z₀) z := by
  rw [satisfiesBinomialODEAt_iff, deriv_thm6Solution L c z₀ hz hden,
    thm6BinomialRHS_apply, thm6Solution_apply]
  have hsq := L.derivWeierstrassP_sq (z - z₀) hz
  rw [hg₂, hg₃] at hsq
  set x : ℂ := ℘[L] (z - z₀)
  set y : ℂ := ℘'[L] (z - z₀)
  set d : ℂ := x ^ 2 - c ^ 4 / 64
  have hd : d ≠ 0 := hden
  have hd32 : (32 : ℂ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
  have h1 : 1 + c ^ 4 / (32 * d) = (32 * d + c ^ 4) / (32 * d) := one_add_div hd32
  have h2 : 1 + c ^ 4 / (32 * d) - 1 = c ^ 4 / (32 * d) := add_sub_cancel_left 1 _
  have h3 : 1 + c ^ 4 / (32 * d) + 1 = (64 * d + c ^ 4) / (32 * d) := by
    rw [h1, div_add_one hd32]
    ring
  rw [h2, h3, h1, div_pow, div_pow, div_pow, div_pow]
  have hnum : (-(c ^ 4 * x * y)) ^ 4 = c ^ 16 * x ^ 4 * (y ^ 2) ^ 2 := by ring
  rw [hnum, hsq]
  have hdenL : (16 * d ^ 2) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd))
  have hdenR : (32 * d) ^ 2 * (32 * d) ^ 3 * (32 * d) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd32) (pow_ne_zero 3 hd32)) (pow_ne_zero 3 hd32)
  have hrhs :
      c ^ 4 * ((32 * d + c ^ 4) ^ 2 / (32 * d) ^ 2) * ((c ^ 4) ^ 3 / (32 * d) ^ 3) *
          ((64 * d + c ^ 4) ^ 3 / (32 * d) ^ 3) =
        c ^ 4 * (32 * d + c ^ 4) ^ 2 * (c ^ 4) ^ 3 * (64 * d + c ^ 4) ^ 3 /
          ((32 * d) ^ 2 * (32 * d) ^ 3 * (32 * d) ^ 3) := by
    ring
  rw [hrhs, div_eq_div_iff hdenL hdenR]
  dsimp only [d]
  ring

/-- Local-neighborhood form of the Liao–Wu Theorem 6 elliptic solution verification
(`main.tex:278, 284`, Eqs. (5) and (7)). -/
theorem satisfiesBinomialODEOnNhd_thm6Solution (L : PeriodPair) (c z₀ : ℂ)
    (hg₂ : L.g₂ = -(c ^ 4 / 16)) (hg₃ : L.g₃ = 0) {z : ℂ}
    (hz : z - z₀ ∉ L.lattice) (hden : ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0) :
    SatisfiesBinomialODEOnNhd 4 (thm6BinomialRHS c) (thm6Solution L c z₀) z := by
  rw [satisfiesBinomialODEOnNhd_iff]
  have hden_ev : ∀ᶠ w in 𝓝 z, ℘[L] (w - z₀) ^ 2 - c ^ 4 / 64 ≠ 0 :=
    ((analyticAt_weierstrassP_sq_sub L z₀ hz).sub analyticAt_const).continuousAt.eventually_ne hden
  filter_upwards [eventually_sub_notMem_lattice L z₀ hz, hden_ev] with w hw hdenw
  exact (satisfiesBinomialODEAt_iff ..).mp
    (satisfiesBinomialODEAt_thm6Solution L c z₀ hg₂ hg₃ hw hdenw)

/-! ### Non-vacuity witnesses for the Theorem 5 and Theorem 6 elliptic solutions -/

/-- **Non-vacuity witness for Liao–Wu Theorem 5**: for every nonzero parameter `c : ℂ` and shift
`z₀ : ℂ`, there exist a genuine Weierstrass period pair `L : PeriodPair` and a point `z : ℂ`
jointly satisfying `L.g₂ = 0`, `L.g₃ = -(4 * c ^ 6 / 729)`, `z - z₀ ∉ L.lattice`,
`℘'[L] (z - z₀) ≠ 0`, `deriv (thm5Solution L c z₀) z ≠ 0`, and the Theorem 5 Briot–Bouquet
binomial equation at `z`. -/
theorem exists_thm5Solution_witness (c z₀ : ℂ) (hc : c ≠ 0) :
    ∃ (L : PeriodPair) (z : ℂ),
      L.g₂ = 0 ∧ L.g₃ = -(4 * c ^ 6 / 729) ∧ z - z₀ ∉ L.lattice ∧
      ℘'[L] (z - z₀) ≠ 0 ∧ deriv (thm5Solution L c z₀) z ≠ 0 ∧
      SatisfiesBinomialODEAt 3 (thm5BinomialRHS c) (thm5Solution L c z₀) z := by
  have hg₃_ne : -(4 * c ^ 6 / 729) ≠ 0 := by simp [hc]
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_g₂_eq_zero (-(4 * c ^ 6 / 729)) hg₃_ne
  obtain ⟨w, hw_notMem, hw_eq⟩ := L.exists_weierstrassP_eq (c ^ 2)
  have hz : w + z₀ - z₀ ∉ L.lattice := by simpa using hw_notMem
  have hdp : ℘'[L] (w + z₀ - z₀) ≠ 0 := by
    have hsq := L.derivWeierstrassP_sq w hw_notMem
    rw [hw_eq, hg₂, hg₃] at hsq
    intro hzero
    have hzero' : ℘'[L] w = 0 := by simpa using hzero
    rw [hzero'] at hsq
    have hpow : (2920 : ℂ) / 729 * c ^ 6 = 0 := by linear_combination -hsq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hc) hpow
  refine ⟨L, w + z₀, hg₂, hg₃, hz, hdp, ?_, ?_⟩
  · rw [deriv_thm5Solution L c z₀ hz hdp, hg₂]
    have hp : ℘[L] (w + z₀ - z₀) = c ^ 2 := by simpa using hw_eq
    have hnum : 2 * c ^ 3 * (6 * ℘[L] (w + z₀ - z₀) ^ 2 - 0 / 2) ≠ 0 := by
      rw [hp, show 2 * c ^ 3 * (6 * (c ^ 2) ^ 2 - (0 : ℂ) / 2) = 12 * c ^ 7 by ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hc)
    exact div_ne_zero hnum (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdp))
  · exact satisfiesBinomialODEAt_thm5Solution L c z₀ hg₂ hg₃ hz hdp

/-- **Non-vacuity witness for Liao–Wu Theorem 6**: for every nonzero parameter `c : ℂ` and shift
`z₀ : ℂ`, there exist a genuine Weierstrass period pair `L : PeriodPair` and a point `z : ℂ`
jointly satisfying `L.g₂ = -(c ^ 4 / 16)`, `L.g₃ = 0`, `z - z₀ ∉ L.lattice`,
`℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0`, `deriv (thm6Solution L c z₀) z ≠ 0`, and the Theorem 6
Briot–Bouquet binomial equation at `z`. -/
theorem exists_thm6Solution_witness (c z₀ : ℂ) (hc : c ≠ 0) :
    ∃ (L : PeriodPair) (z : ℂ),
      L.g₂ = -(c ^ 4 / 16) ∧ L.g₃ = 0 ∧ z - z₀ ∉ L.lattice ∧
      ℘[L] (z - z₀) ^ 2 - c ^ 4 / 64 ≠ 0 ∧ deriv (thm6Solution L c z₀) z ≠ 0 ∧
      SatisfiesBinomialODEAt 4 (thm6BinomialRHS c) (thm6Solution L c z₀) z := by
  have hg₂_ne : -(c ^ 4 / 16) ≠ 0 := by simp [hc]
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_g₃_eq_zero (-(c ^ 4 / 16)) hg₂_ne
  obtain ⟨w, hw_notMem, hw_eq⟩ := L.exists_weierstrassP_eq (c ^ 2)
  have hz : w + z₀ - z₀ ∉ L.lattice := by simpa using hw_notMem
  have hden : ℘[L] (w + z₀ - z₀) ^ 2 - c ^ 4 / 64 ≠ 0 := by
    have hp : ℘[L] (w + z₀ - z₀) = c ^ 2 := by simpa using hw_eq
    rw [hp, show (c ^ 2) ^ 2 - c ^ 4 / 64 = (63 : ℂ) / 64 * c ^ 4 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hc)
  have hdp : ℘'[L] (w + z₀ - z₀) ≠ 0 := by
    have hsq := L.derivWeierstrassP_sq w hw_notMem
    rw [hw_eq, hg₂, hg₃] at hsq
    intro hzero
    have hzero' : ℘'[L] w = 0 := by simpa using hzero
    rw [hzero'] at hsq
    have hpow : (65 : ℂ) / 16 * c ^ 6 = 0 := by linear_combination -hsq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hc) hpow
  refine ⟨L, w + z₀, hg₂, hg₃, hz, hden, ?_, ?_⟩
  · rw [deriv_thm6Solution L c z₀ hz hden]
    have hp : ℘[L] (w + z₀ - z₀) ≠ 0 := by simpa [hw_eq] using pow_ne_zero 2 hc
    have hnum : -(c ^ 4 * ℘[L] (w + z₀ - z₀) * ℘'[L] (w + z₀ - z₀)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc) hp) hdp)
    exact div_ne_zero hnum (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden))
  · exact satisfiesBinomialODEAt_thm6Solution L c z₀ hg₂ hg₃ hz hden

end Papers.arxiv_2208_04470

end
