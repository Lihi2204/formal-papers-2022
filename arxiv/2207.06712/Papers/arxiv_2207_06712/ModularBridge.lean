module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import Papers.arxiv_2207_06712.InitialRelations

import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Analytic $\Gamma_0(8)$ Eta-Quotient Bridge for the Hauptmodul $x(\tau)$

Complex-analytic bridge connecting the formal power series Hauptmodul `xSeries` and modular equation
`modX_thm` over $\mathbb{Z}\llbracket q \rrbracket$ to the Dedekind eta quotient
$$x(\tau) = \frac{\eta(2\tau)^2 \eta(8\tau)^4}{\eta(\tau)^4 \eta(4\tau)^2}$$
on the upper half-plane $\mathbb{H}$.

## Main declarations

- `Papers.arxiv_2207_06712.xExp`, `Papers.arxiv_2207_06712.xModular`: exponent vector and
  analytic eta quotient $x(\tau)$ on $\mathbb{H}$.
- `Papers.arxiv_2207_06712.xModular_ne_zero`, `Papers.arxiv_2207_06712.xModular_isNewman`,
  `Papers.arxiv_2207_06712.xModular_slash_Gamma0`: nonvanishing, Newman's conditions, and
  weight-$0$ $\Gamma_0(8)$-invariance of $x(\tau)$.
- `Papers.arxiv_2207_06712.cuspOrderGamma0`, `Papers.arxiv_2207_06712.xModular_cuspOrders`:
  exact cusp orders $\mathrm{ord}_\infty(x) = 1$, $\mathrm{ord}_{1/4}(x) = 0$,
  $\mathrm{ord}_{1/2}(x) = 0$, $\mathrm{ord}_0(x) = -1$ on $\Gamma_0(8)$.
- `Papers.arxiv_2207_06712.etaQuotientSeries_xExp_eq_xSeries`,
  `Papers.arxiv_2207_06712.qExpansion_xModular`: equality between the width-$1$ `q`-expansion of
  $x(\tau)$ and `xSeries`.
- `Papers.arxiv_2207_06712.scaleFour`, `Papers.arxiv_2207_06712.aModular`,
  `Papers.arxiv_2207_06712.modeqntheorem_analytic`: the analytic modular equation
  $x(\tau)^4 + \sum_{j=0}^3 a_j(4\tau) x(\tau)^j = 0$ on $\mathbb{H}$.

## Source correspondence

- `main.tex` (arXiv:2207.06712v2):
  - Section 2 (`\label{xdefn}`, lines 220–226): `xExp`, `xModular`, `xModular_isNewman`,
    `xModular_slash_Gamma0`, `cuspOrderGamma0`, `xModular_cuspOrders`.
  - Theorem 2.2 (`\label{modeqntheorem}`, lines 230–242): `aModular`,
    `modeqntheorem_analytic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PaperLib
open Complex Filter Matrix Matrix.SpecialLinearGroup CongruenceSubgroup Topology
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm PowerSeries PowerSeries.WithPiTopology Real

/-! ### 1. The Hauptmodul $x(\tau)$ on $\Gamma_0(8)$ and its Cusp Orders -/

/-- Exponent function $r : \mathbb{N} \to \mathbb{Z}$ for
$x(\tau) = \eta(\tau)^{-4} \eta(2\tau)^2 \eta(4\tau)^{-2} \eta(8\tau)^4$. -/
@[expose] def xExp (d : ℕ) : ℤ :=
  match d with
  | 1 => -4
  | 2 => 2
  | 4 => -2
  | 8 => 4
  | _ => 0

/-- Explicit defining formula for `Papers.arxiv_2207_06712.xExp`. -/
theorem xExp_def (d : ℕ) :
    xExp d = match d with
      | 1 => -4
      | 2 => 2
      | 4 => -2
      | 8 => 4
      | _ => 0 := by rfl

/-- The analytic Hauptmodul $x(\tau) = \eta_{r,8}(\tau)$ on the upper half-plane $\mathbb{H}$. -/
noncomputable def xModular : UpperHalfPlane → ℂ :=
  ModularForm.etaQuotient xExp 8

/-- Explicit defining formula for `Papers.arxiv_2207_06712.xModular`. -/
theorem xModular_def : xModular = ModularForm.etaQuotient xExp 8 := by rfl

/-- The Hauptmodul $x(\tau)$ is nonvanishing on $\mathbb{H}$. -/
theorem xModular_ne_zero (τ : UpperHalfPlane) : xModular τ ≠ 0 :=
  ModularForm.etaQuotient_ne_zero xExp 8 τ

/-- Newman's arithmetic conditions hold for `(xExp, 8, 0)`. -/
theorem xModular_isNewman : ModularForm.IsNewmanEtaQuotient xExp 8 0 where
  level_ne_zero := by decide
  sum_eq := by decide
  dvd_sum_mul := by decide
  dvd_sum_div := by decide

/-- Weight-$0$ modularity of $x(\tau)$ on $\Gamma_0(8)$ (Newman's Theorem 1). -/
theorem xModular_slash_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 8) :
    (xModular ∣[(0 : ℤ)] γ) = xModular :=
  ModularForm.etaQuotient_slash_Gamma0_of_isSquare xModular_isNewman
    ⟨1, by rw [ModularForm.etaQuotientDisc_def]; decide⟩ hγ

/-- Cusp vanishing order on $\Gamma_0(N)$ at a cusp with denominator $c \mid N$, given by the
cusp width $N / \gcd(c^2, N)$ times Ligozat's unnormalized cusp order. -/
def cuspOrderGamma0 (r : ℕ → ℤ) (N c : ℕ) : ℚ :=
  (N / Nat.gcd (c ^ 2) N : ℕ) * ModularForm.ligozatCuspOrder r N c

/-- Explicit defining formula for `Papers.arxiv_2207_06712.cuspOrderGamma0`. -/
theorem cuspOrderGamma0_def (r : ℕ → ℤ) (N c : ℕ) :
    cuspOrderGamma0 r N c =
      (N / Nat.gcd (c ^ 2) N : ℕ) * ModularForm.ligozatCuspOrder r N c := by rfl

private lemma ligozatCuspOrder_xExp (c : ℕ) :
    ModularForm.ligozatCuspOrder xExp 8 c =
      ((Nat.gcd 1 c : ℚ) ^ 2 / 24) * (-4) +
      ((Nat.gcd 2 c : ℚ) ^ 2 / 48) * 2 +
      ((Nat.gcd 4 c : ℚ) ^ 2 / 96) * (-2) +
      ((Nat.gcd 8 c : ℚ) ^ 2 / 192) * 4 := by
  rw [ModularForm.ligozatCuspOrder_def, show (8 : ℕ).divisors = {1, 2, 4, 8} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, xExp_def]
  norm_num
  ring

/-- Exact cusp orders $\mathrm{ord}_\infty(x) = 1$, $\mathrm{ord}_{1/4}(x) = 0$,
$\mathrm{ord}_{1/2}(x) = 0$, and $\mathrm{ord}_0(x) = -1$ of $x(\tau)$ on $\Gamma_0(8)$. -/
theorem xModular_cuspOrders :
    cuspOrderGamma0 xExp 8 8 = 1 ∧
    cuspOrderGamma0 xExp 8 4 = 0 ∧
    cuspOrderGamma0 xExp 8 2 = 0 ∧
    cuspOrderGamma0 xExp 8 1 = -1 := by
  simp only [cuspOrderGamma0_def, ligozatCuspOrder_xExp]
  norm_num

/-! ### 2. Identification of the Formal and Analytic $q$-Expansions -/

private lemma eulerProductSeries_int_eq_pentagonalSeries :
    ModularForm.eulerProductSeries ℤ = PowerSeries.pentagonalSeries ℤ := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  ext m
  have ht := ((PowerSeries.WithPiTopology.continuous_coeff ℤ m).continuousAt.tendsto.comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).tendsto_prod_nat)
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      (PowerSeries.pentagonalSeries ℤ).coeff m =
        (∏ n ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))).coeff m :=
    ht.eventually (isOpen_discrete _ |>.mem_nhds rfl)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  rw [ModularForm.coeff_eulerProductSeries_eq_finset (M := max m M₀) (le_max_left m M₀)]
  exact (hM₀ (max m M₀) (le_max_right m M₀)).symm

private lemma eulerProductUnit_val_eq_eulerProd (d : ℕ) (hd : d ≠ 0) :
    (ModularForm.eulerProductUnit d hd).val = eulerProd d hd := by
  rw [ModularForm.eulerProductUnit_val, eulerProductSeries_int_eq_pentagonalSeries, eulerProd_def]

private lemma eulerProductUnit_zpow_neg_val (d : ℕ) (hd : d ≠ 0) (k : ℕ) :
    ((ModularForm.eulerProductUnit d hd ^ (-(k : ℤ)) : (PowerSeries ℤ)ˣ).val) =
      PowerSeries.invOfUnit (eulerProd d hd) 1 ^ k := by
  have hmul : eulerProd d hd ^ k *
      ((ModularForm.eulerProductUnit d hd ^ (-(k : ℤ)) : (PowerSeries ℤ)ˣ).val) = 1 := by
    rw [← eulerProductUnit_val_eq_eulerProd d hd, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hmul' : eulerProd d hd ^ k * PowerSeries.invOfUnit (eulerProd d hd) 1 ^ k = 1 := by
    rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 (by simp), one_pow]
  exact ((isUnit_eulerProd d hd).pow k).mul_left_cancel (hmul.trans hmul'.symm)

/-- The formal integral `q`-expansion `etaQuotientSeries xExp 8 1` coincides with `xSeries`. -/
theorem etaQuotientSeries_xExp_eq_xSeries :
    ModularForm.etaQuotientSeries xExp 8 1 = xSeries := by
  rw [ModularForm.etaQuotientSeries_def, pow_one, xSeries_def]
  have hdiv : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  have hprod : ∏ d ∈ (8 : ℕ).divisors.attach,
      ((ModularForm.eulerProductUnit d.1 (Nat.pos_of_mem_divisors d.2).ne' ^ xExp d.1 :
        (PowerSeries ℤ)ˣ).val) =
      ∏ d ∈ (8 : ℕ).divisors,
        if hd : d ≠ 0 then
          ((ModularForm.eulerProductUnit d hd ^ xExp d : (PowerSeries ℤ)ˣ).val)
        else 1 := by
    rw [← Finset.prod_attach (8 : ℕ).divisors]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    split_ifs with h0
    · rfl
    · exact absurd (Nat.pos_of_mem_divisors d.2).ne' h0
  rw [hprod, hdiv]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, ne_eq,
    one_ne_zero, ↓reduceDIte]
  have h1 : xExp 1 = -((4 : ℕ) : ℤ) := rfl
  have h2 : xExp 2 = ((2 : ℕ) : ℤ) := rfl
  have h4 : xExp 4 = -((2 : ℕ) : ℤ) := rfl
  have h8 : xExp 8 = ((4 : ℕ) : ℤ) := rfl
  rw [h1, h2, h4, h8, eulerProductUnit_zpow_neg_val 1 one_ne_zero 4,
    eulerProductUnit_zpow_neg_val 4 (NeZero.ne 4) 2,
    zpow_natCast, Units.val_pow_eq_pow_val, eulerProductUnit_val_eq_eulerProd 2 (NeZero.ne 2),
    zpow_natCast, Units.val_pow_eq_pow_val, eulerProductUnit_val_eq_eulerProd 8 (NeZero.ne 8)]
  ring

/-- The width-$1$ `q`-expansion of $x(\tau)$ at $\infty$ equals `xSeries` mapped into
$\mathbb{C}\llbracket q \rrbracket$. -/
theorem qExpansion_xModular :
    UpperHalfPlane.qExpansion 1 xModular = xSeries.map (Int.castRingHom ℂ) := by
  rw [xModular_def, ModularForm.etaQuotient_qExpansion_eq (v := 1) (by decide),
    etaQuotientSeries_xExp_eq_xSeries]

/-! ### 3. Analytic Modular Equation on $\mathbb{H}$ (Theorem 2.2) -/

/-- The rescaling map $\tau \mapsto 4\tau$ on the upper half-plane $\mathbb{H}$. -/
noncomputable def scaleFour (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨4 * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos⟩

/-- Explicit defining formula for `Papers.arxiv_2207_06712.scaleFour`. -/
theorem scaleFour_def (τ : UpperHalfPlane) :
    scaleFour τ = ⟨4 * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos⟩ := by rfl

/-- The analytic modular equation coefficients $a_j(\tau)$ for $0 \le j \le 3$ on $\mathbb{H}$. -/
noncomputable def aModular (j : Fin 4) (τ : UpperHalfPlane) : ℂ :=
  let base := -(xModular τ + 20 * xModular τ ^ 2 + 128 * xModular τ ^ 3 + 256 * xModular τ ^ 4)
  match j with
  | ⟨0, _⟩ => base
  | ⟨1, _⟩ => 16 * base
  | ⟨2, _⟩ => 80 * base
  | ⟨3, _⟩ => 128 * base

/-- Explicit defining formula for `Papers.arxiv_2207_06712.aModular`. -/
theorem aModular_def (j : Fin 4) (τ : UpperHalfPlane) :
    aModular j τ =
      let base := -(xModular τ + 20 * xModular τ ^ 2 + 128 * xModular τ ^ 3 + 256 * xModular τ ^ 4)
      match j with
      | ⟨0, _⟩ => base
      | ⟨1, _⟩ => 16 * base
      | ⟨2, _⟩ => 80 * base
      | ⟨3, _⟩ => 128 * base := by rfl

private structure RegularAtInfty (f : ℍ → ℂ) : Prop where
  periodic : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  bounded : UpperHalfPlane.IsBoundedAtImInfty f

private lemma RegularAtInfty.analyticAt {f : ℍ → ℂ} (hf : RegularAtInfty f) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hf.periodic hf.holomorphic hf.bounded

private lemma RegularAtInfty.one : RegularAtInfty 1 where
  periodic _ := rfl
  holomorphic := mdifferentiable_const
  bounded := UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨1, 0, fun _ _ ↦ by simp⟩

private lemma RegularAtInfty.add {f g : ℍ → ℂ} (hf : RegularAtInfty f) (hg : RegularAtInfty g) :
    RegularAtInfty (f + g) where
  periodic z := by
    simpa [Function.comp_apply, Pi.add_apply] using congrArg₂ (· +
      ·) (hf.periodic z) (hg.periodic z)
  holomorphic := hf.holomorphic.add hg.holomorphic
  bounded := by
    obtain ⟨M₁, A₁, h₁⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf.bounded
    obtain ⟨M₂, A₂, h₂⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hg.bounded
    refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨M₁ + M₂, max A₁ A₂, fun τ hτ ↦ ?_⟩
    exact (norm_add_le (f τ) (g τ)).trans
      (add_le_add (h₁ τ ((le_max_left A₁ A₂).trans hτ)) (h₂ τ ((le_max_right A₁ A₂).trans hτ)))

private lemma RegularAtInfty.mul {f g : ℍ → ℂ} (hf : RegularAtInfty f) (hg : RegularAtInfty g) :
    RegularAtInfty (f * g) where
  periodic z := by
    simpa [Function.comp_apply,
      Pi.mul_apply] using congrArg₂ (· * ·) (hf.periodic z) (hg.periodic z)
  holomorphic := hf.holomorphic.mul hg.holomorphic
  bounded := by
    obtain ⟨M₁, A₁, h₁⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf.bounded
    obtain ⟨M₂, A₂, h₂⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hg.bounded
    refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr
      ⟨max M₁ 0 * max M₂ 0, max A₁ A₂, fun τ hτ ↦ ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul ((h₁ τ ((le_max_left A₁ A₂).trans hτ)).trans (le_max_left _ _))
      ((h₂ τ ((le_max_right A₁ A₂).trans hτ)).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)

private lemma RegularAtInfty.smul (a : ℂ) {f : ℍ → ℂ} (hf : RegularAtInfty f) :
    RegularAtInfty (a • f) where
  periodic z := by
    simpa [Function.comp_apply, Pi.smul_apply] using congrArg (a • ·) (hf.periodic z)
  holomorphic := hf.holomorphic.const_smul a
  bounded := by
    obtain ⟨M, A, h⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf.bounded
    refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨‖a‖ * max M 0, A, fun τ hτ ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((h τ hτ).trans (le_max_left _ _)) (norm_nonneg _)

private lemma RegularAtInfty.neg {f : ℍ → ℂ} (hf : RegularAtInfty f) :
    RegularAtInfty (-f) where
  periodic z := by
    simpa [Function.comp_apply, Pi.neg_apply] using congrArg (- ·) (hf.periodic z)
  holomorphic := hf.holomorphic.neg
  bounded := by
    obtain ⟨M, A, h⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf.bounded
    exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨M, A, fun τ hτ ↦ by simpa using h τ hτ⟩

private lemma RegularAtInfty.pow {f : ℍ → ℂ} (hf : RegularAtInfty f) (n : ℕ) :
    RegularAtInfty (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact RegularAtInfty.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private lemma xModular_vadd_one (τ : UpperHalfPlane) :
    xModular ((1 : ℝ) +ᵥ τ) = xModular τ := by
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 8 := by
    rw [mem_Gamma0_iff_dvd]
    simp [ModularGroup.coe_T]
  have hslash := congrFun (xModular_slash_Gamma0 hT) τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at hslash
  have hden : denom (ModularGroup.T : SL(2, ℤ)) τ = 1 := by
    simp [denom, ModularGroup.coe_T]
  simpa [hden] using hslash

private lemma xModular_vadd_four (τ : UpperHalfPlane) :
    xModular ((4 : ℝ) +ᵥ τ) = xModular τ := by
  have h4 : (4 : ℝ) +ᵥ τ = (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ))) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [h4, xModular_vadd_one, xModular_vadd_one, xModular_vadd_one, xModular_vadd_one]

private lemma xModular_regular : RegularAtInfty xModular where
  periodic z := by
    simp only [Function.comp_apply]
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      have heq : UpperHalfPlane.ofComplex (z + 1) = (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex z := by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
          UpperHalfPlane.ofComplex_apply_of_im_pos hz, add_comm]
      rw [heq, xModular_vadd_one]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
  holomorphic := ModularForm.etaQuotient_mdifferentiable xExp 8
  bounded := by
    obtain ⟨C, _, htend⟩ :=
      ModularForm.tendsto_norm_etaQuotient_slash_SL (k := 0) xModular_isNewman.sum_eq 1
    have hslash1 : (ModularForm.etaQuotient xExp 8 ∣[(0 : ℤ)] (1 : SL(2, ℤ))) = xModular := by
      rw [SlashAction.slash_one, ← xModular_def]
    have hord0 : ModularForm.ligozatCuspOrder xExp 8 (((1 : SL(2, ℤ)) 1 0).natAbs) = 1 := by
      have hc0 : (((1 : SL(2, ℤ)) 1 0).natAbs) = 0 := by simp
      rw [hc0, ligozatCuspOrder_xExp]
      norm_num
    rw [hslash1, hord0] at htend
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖xModular τ‖ / Real.exp (-2 * π * ((1 : ℚ) : ℝ) * τ.im) ≤ C + 1 :=
      htend.eventually (ge_mem_nhds (by linarith))
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
    refine ⟨C + 1, max A 0, fun τ hτ ↦ ?_⟩
    have h1 := hA τ ((le_max_left A 0).trans hτ)
    have hexp_pos : 0 < Real.exp (-2 * π * ((1 : ℚ) : ℝ) * τ.im) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * π * ((1 : ℚ) : ℝ) * τ.im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hτ_nn : 0 ≤ τ.im := τ.im_pos.le
      have : 0 ≤ 2 * π * ((1 : ℚ) : ℝ) * τ.im := by positivity
      linarith
    calc ‖xModular τ‖
        ≤ (C + 1) * Real.exp (-2 * π * ((1 : ℚ) : ℝ) * τ.im) := (div_le_iff₀ hexp_pos).mp h1
      _ ≤ (C + 1) * 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = C + 1 := mul_one _

private lemma xModular_comp_scaleFour_regular : RegularAtInfty (xModular ∘ scaleFour) where
  periodic z := by
    simp only [Function.comp_apply]
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      have heq : scaleFour (UpperHalfPlane.ofComplex (z + 1)) =
          (4 : ℝ) +ᵥ scaleFour (UpperHalfPlane.ofComplex z) := by
        apply UpperHalfPlane.ext
        simp only [scaleFour_def, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd,
          UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
          UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        push_cast
        ring
      rw [heq, xModular_vadd_four]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
  holomorphic := by
    refine (UpperHalfPlane.mdifferentiable_iff (f := xModular ∘ scaleFour)).mpr ?_
    have hx_diff : DifferentiableOn ℂ (xModular ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff (f := xModular)).mp xModular_regular.holomorphic
    have h4_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 4 * z) upperHalfPlaneSet :=
      (differentiable_id.const_mul 4).differentiableOn
    have hmaps : Set.MapsTo (fun z : ℂ ↦ 4 * z) upperHalfPlaneSet upperHalfPlaneSet := by
      intro z hz
      change 0 < (4 * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) hz
    refine (hx_diff.comp h4_diff hmaps).congr fun z hz ↦ ?_
    have h4z : 0 < (4 * z).im := hmaps hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos h4z, scaleFour_def]
  bounded := by
    obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp xModular_regular.bounded
    refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨M, max A 0, fun τ hτ ↦ hMA (scaleFour τ) ?_⟩
    have hA : A ≤ τ.im := (le_max_left A 0).trans hτ
    have h0 : 0 ≤ τ.im := τ.im_pos.le
    simp only [scaleFour_def, UpperHalfPlane.im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero]
    change A ≤ 4 * τ.im
    linarith

private lemma qParam_scaleFour (τ : UpperHalfPlane) :
    Function.Periodic.qParam 1 (scaleFour τ) = Function.Periodic.qParam 1 τ ^ 4 := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, scaleFour_def,
    UpperHalfPlane.coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma qExpansion_xModular_comp_scaleFour :
    UpperHalfPlane.qExpansion 1 (xModular ∘ scaleFour) =
      (PowerSeries.expand 4 (NeZero.ne 4) xSeries).map (Int.castRingHom ℂ) := by
  ext n
  let c : ℕ → ℂ := fun m ↦ ((PowerSeries.expand 4 (NeZero.ne 4) xSeries).coeff m : ℂ)
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ c m • Function.Periodic.qParam 1 τ ^ m) ((xModular ∘ scaleFour) τ) := by
    intro τ
    have h0 := UpperHalfPlane.hasSum_qExpansion one_pos xModular_regular.periodic
      xModular_regular.holomorphic xModular_regular.bounded (scaleFour τ)
    have hidx : (fun k : ℕ ↦ c (4 * k) • Function.Periodic.qParam 1 τ ^ (4 * k)) =
        (fun k : ℕ ↦ (UpperHalfPlane.qExpansion 1 xModular).coeff k •
          Function.Periodic.qParam 1 (scaleFour τ) ^ k) := by
      ext k
      rw [qExpansion_xModular, qParam_scaleFour]
      simp [c, PowerSeries.coeff_expand_mul, pow_mul]
    have h0' : HasSum ((fun m : ℕ ↦ c m • Function.Periodic.qParam 1 τ ^ m) ∘ (fun k : ℕ ↦ 4 * k))
        ((xModular ∘ scaleFour) τ) := by
      change HasSum (fun k : ℕ ↦ c (4 * k) • Function.Periodic.qParam 1 τ ^ (4 * k))
        ((xModular ∘ scaleFour) τ)
      rw [hidx]
      exact h0
    refine (Function.Injective.hasSum_iff (g := fun k : ℕ ↦ 4 * k)
      (fun a b h ↦ by dsimp only at h; omega) ?_).mp h0'
    intro m hm
    have hndvd : ¬ 4 ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
    simp [c, PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hndvd]
  have huniq := TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos
    xModular_comp_scaleFour_regular.analyticAt hsum n
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  exact huniq.symm

/-- **Theorem 2.2**: on the upper half-plane $\mathbb{H}$,
the Hauptmodul $x(\tau)$ satisfies the modular equation
$$x(\tau)^4 + \sum_{j=0}^3 a_j(4\tau)\,x(\tau)^j = 0.$$ -/
theorem modeqntheorem_analytic (τ : UpperHalfPlane) :
    xModular τ ^ 4 + ∑ j : Fin 4, aModular j (scaleFour τ) * xModular τ ^ (j : ℕ) = 0 := by
  let x4 : ℍ → ℂ := xModular ∘ scaleFour
  let P0_pos : ℍ → ℂ := x4 + (20 : ℂ) • x4 ^ 2 + (128 : ℂ) • x4 ^ 3 + (256 : ℂ) • x4 ^ 4
  let P0 : ℍ → ℂ := -P0_pos
  let Q : ℍ → ℂ := 1 + (16 : ℂ) • xModular + (80 : ℂ) • xModular ^ 2 + (128 : ℂ) • xModular ^ 3
  let F : ℍ → ℂ := xModular ^ 4 + P0 * Q
  have hF_apply : ∀ σ : ℍ,
      F σ = xModular σ ^ 4 + ∑ j : Fin 4, aModular j (scaleFour σ) * xModular σ ^ (j : ℕ) := by
    intro σ
    rw [Fin.sum_univ_four]
    simp only [F, P0, P0_pos, Q, x4, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.pow_apply, Pi.one_apply, smul_eq_mul, aModular_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      pow_zero, mul_one, Nat.one_mod, pow_one, Nat.reduceMod, Function.comp_apply]
    ring
  have hx := xModular_regular
  have hx4 := xModular_comp_scaleFour_regular
  have ha12 := hx4.add ((hx4.pow 2).smul 20)
  have ha123 := ha12.add ((hx4.pow 3).smul 128)
  have hP0_pos := ha123.add ((hx4.pow 4).smul 256)
  have hq12 := RegularAtInfty.one.add (hx.smul 16)
  have hq123 := hq12.add ((hx.pow 2).smul 80)
  have hQ := hq123.add ((hx.pow 3).smul 128)
  have hF := (hx.pow 4).add (hP0_pos.neg.mul hQ)
  have hP0_qexp : UpperHalfPlane.qExpansion 1 P0 =
      -(UpperHalfPlane.qExpansion 1 x4 +
        (20 : ℂ) • UpperHalfPlane.qExpansion 1 x4 ^ 2 +
        (128 : ℂ) • UpperHalfPlane.qExpansion 1 x4 ^ 3 +
        (256 : ℂ) • UpperHalfPlane.qExpansion 1 x4 ^ 4) := by
    dsimp only [P0, P0_pos]
    rw [UpperHalfPlane.qExpansion_neg hP0_pos.analyticAt,
      UpperHalfPlane.qExpansion_add ha123.analyticAt ((hx4.pow 4).smul 256).analyticAt,
      UpperHalfPlane.qExpansion_add ha12.analyticAt ((hx4.pow 3).smul 128).analyticAt,
      UpperHalfPlane.qExpansion_add hx4.analyticAt ((hx4.pow 2).smul 20).analyticAt,
      UpperHalfPlane.qExpansion_smul (hx4.pow 2).analyticAt,
      UpperHalfPlane.qExpansion_smul (hx4.pow 3).analyticAt,
      UpperHalfPlane.qExpansion_smul (hx4.pow 4).analyticAt,
      TauCeti.UpperHalfPlane.qExpansion_pow hx4.analyticAt 2,
      TauCeti.UpperHalfPlane.qExpansion_pow hx4.analyticAt 3,
      TauCeti.UpperHalfPlane.qExpansion_pow hx4.analyticAt 4]
  have hQ_qexp : UpperHalfPlane.qExpansion 1 Q =
      1 + (16 : ℂ) • UpperHalfPlane.qExpansion 1 xModular +
        (80 : ℂ) • UpperHalfPlane.qExpansion 1 xModular ^ 2 +
        (128 : ℂ) • UpperHalfPlane.qExpansion 1 xModular ^ 3 := by
    dsimp only [Q]
    rw [UpperHalfPlane.qExpansion_add hq123.analyticAt ((hx.pow 3).smul 128).analyticAt,
      UpperHalfPlane.qExpansion_add hq12.analyticAt ((hx.pow 2).smul 80).analyticAt,
      UpperHalfPlane.qExpansion_add RegularAtInfty.one.analyticAt (hx.smul 16).analyticAt,
      UpperHalfPlane.qExpansion_one 1,
      UpperHalfPlane.qExpansion_smul hx.analyticAt,
      UpperHalfPlane.qExpansion_smul (hx.pow 2).analyticAt,
      UpperHalfPlane.qExpansion_smul (hx.pow 3).analyticAt,
      TauCeti.UpperHalfPlane.qExpansion_pow hx.analyticAt 2,
      TauCeti.UpperHalfPlane.qExpansion_pow hx.analyticAt 3]
  have hF_qexp : UpperHalfPlane.qExpansion 1 F = 0 := by
    dsimp only [F]
    rw [UpperHalfPlane.qExpansion_add (hx.pow 4).analyticAt (hP0_pos.neg.mul hQ).analyticAt,
      TauCeti.UpperHalfPlane.qExpansion_pow hx.analyticAt 4,
      UpperHalfPlane.qExpansion_mul hP0_pos.neg.analyticAt hQ.analyticAt,
      hP0_qexp, hQ_qexp, qExpansion_xModular]
    have hx4_qexp : UpperHalfPlane.qExpansion 1 x4 =
        (PowerSeries.expand 4 (NeZero.ne 4) xSeries).map (Int.castRingHom ℂ) :=
      qExpansion_xModular_comp_scaleFour
    rw [hx4_qexp]
    have hmod_map := congrArg (PowerSeries.map (Int.castRingHom ℂ)) modX_thm
    rw [Fin.sum_univ_four] at hmod_map
    simp only [map_add, map_mul, map_pow, map_zero, aSeries_def, map_neg, nsmul_eq_mul,
      Nat.cast_ofNat, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, Nat.one_mod,
      pow_one, Nat.reduceMod, map_ofNat] at hmod_map
    simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat] at hmod_map ⊢
    linear_combination hmod_map
  have hF_zero : F = 0 :=
    (UpperHalfPlane.qExpansion_eq_zero_iff one_pos hF.periodic hF.holomorphic hF.bounded).mp hF_qexp
  rw [← hF_apply τ, hF_zero, Pi.zero_apply]

end Papers.arxiv_2207_06712
