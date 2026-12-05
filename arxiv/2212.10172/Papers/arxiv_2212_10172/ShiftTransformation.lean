module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.BuildingBlocks
public import Papers.arxiv_2212_10172.PartitionIndex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Shear Transformation and Reduction to Vanishing First Derivatives

This module formalizes the linear shear transformation from Section 4 of Shaul Zemel,
"On Higher Partial Derivatives of Implicit Functions and their Combinatorics"
(`arXiv:2212.10172v1`):

- The sheared defining function `shiftedFn f lam`, corresponding base point `shiftPoint lam p`,
  and sheared implicit function `shiftedImplicit y lam`, together with smoothness preservation
  and explicit mixed partial derivative expansions (`partialCoordY_shiftedFn`,
  `partialCoordX_shiftedFn`, `mixedPartialDeriv_zero_shiftedFn`, `mixedPartialDeriv_shiftedFn`).
- The slope vector `slopeVec f p` annihilating the `x`-partial derivatives of the sheared
  defining function (`partialCoordX_shiftedFn_slopeVec_eq_zero`,
  `partialCoordY_shiftedFn_slopeVec`) and Lemma 16 (`lemma_trans`) relating
  `mixedPartialDeriv J r φ q₀` to `deltaOp f (mixedPartialDeriv 0 r f) J p / f_y ^ |J|`.
- First- and higher-order derivative properties of `shiftedImplicit`
  (`partialDeriv_shiftedImplicit_eq_zero`, `iterPartialDeriv_shiftedImplicit_eq`) and the
  transformation identity `eq_fi_zero_rhs_eq_coeffval_rhs_of_trans` converting Equation (8) for
  the sheared function into the general right-hand side of Theorem 15.

All proofs in this module use only standard Lean axioms.
-/

open Filter Finset MultiIndex
open scoped ContDiff Topology

namespace Papers.arxiv_2212_10172

public section

/-! ### 1. Shear Transformation `shiftedFn`, `shiftPoint`, and `shiftedImplicit` -/

/-- The linearly sheared function `φ(x, z) = f(x, z + ∑ i, lam i * x i)`. -/
def shiftedFn {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (lam : Fin N → ℝ) :
    (Fin N → ℝ) × ℝ → ℝ :=
  fun q ↦ f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)

/-- Unfolding formula for `shiftedFn`. -/
theorem shiftedFn_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (lam : Fin N → ℝ) :
    shiftedFn f lam = fun q ↦ f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
  rfl

/-- Pointwise evaluation of `shiftedFn`. -/
@[simp]
theorem shiftedFn_apply {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (lam : Fin N → ℝ)
    (q : (Fin N → ℝ) × ℝ) :
    shiftedFn f lam q = f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
  rfl

/-- The sheared base point `(x₀, y₀ - ∑ i, lam i * x₀ i)` corresponding to `p = (x₀, y₀)`. -/
def shiftPoint {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) : (Fin N → ℝ) × ℝ :=
  (p.1, p.2 - ∑ i : Fin N, lam i * p.1 i)

/-- Unfolding formula for `shiftPoint`. -/
theorem shiftPoint_def {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    shiftPoint lam p = (p.1, p.2 - ∑ i : Fin N, lam i * p.1 i) := by
  rfl

/-- First coordinate of `shiftPoint`. -/
@[simp]
theorem shiftPoint_fst {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    (shiftPoint lam p).1 = p.1 := by
  rfl

/-- Second coordinate of `shiftPoint`. -/
@[simp]
theorem shiftPoint_snd {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    (shiftPoint lam p).2 = p.2 - ∑ i : Fin N, lam i * p.1 i := by
  rfl

/-- Recovering `p.2` from `shiftPoint lam p`. -/
theorem shiftPoint_snd_add {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    (shiftPoint lam p).2 + ∑ i : Fin N, lam i * (shiftPoint lam p).1 i = p.2 := by
  simp [shiftPoint_def]

/-- The forward shear map sends `shiftPoint lam p` back to `p`. -/
theorem shiftPoint_eval {N : ℕ} (lam : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    ((shiftPoint lam p).1,
      (shiftPoint lam p).2 + ∑ i : Fin N, lam i * (shiftPoint lam p).1 i) = p :=
  Prod.ext rfl (shiftPoint_snd_add lam p)

/-- The sheared implicit function `z(x) = y(x) - ∑ i, lam i * x i`. -/
def shiftedImplicit {N : ℕ} (y : (Fin N → ℝ) → ℝ) (lam : Fin N → ℝ) :
    (Fin N → ℝ) → ℝ :=
  fun x ↦ y x - ∑ i : Fin N, lam i * x i

/-- Unfolding formula for `shiftedImplicit`. -/
theorem shiftedImplicit_def {N : ℕ} (y : (Fin N → ℝ) → ℝ) (lam : Fin N → ℝ) :
    shiftedImplicit y lam = fun x ↦ y x - ∑ i : Fin N, lam i * x i := by
  rfl

/-- Pointwise evaluation of `shiftedImplicit`. -/
@[simp]
theorem shiftedImplicit_apply {N : ℕ} (y : (Fin N → ℝ) → ℝ) (lam : Fin N → ℝ)
    (x : Fin N → ℝ) :
    shiftedImplicit y lam x = y x - ∑ i : Fin N, lam i * x i := by
  rfl

/-- Composing `shiftedFn f lam` with the graph of `shiftedImplicit y lam` recovers
`f (x, y x)`. -/
theorem shiftedFn_comp_shiftedImplicit {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (y : (Fin N → ℝ) → ℝ) (lam : Fin N → ℝ) (x : Fin N → ℝ) :
    shiftedFn f lam (x, shiftedImplicit y lam x) = f (x, y x) := by
  simp [shiftedFn_apply, shiftedImplicit_apply]

/-- Value of `shiftedImplicit y lam` at `p.1` when `y p.1 = p.2`. -/
theorem shiftedImplicit_apply_self {N : ℕ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ} (lam : Fin N → ℝ) (hy_at : y p.1 = p.2) :
    shiftedImplicit y lam p.1 = (shiftPoint lam p).2 := by
  simp [shiftedImplicit_apply, shiftPoint_snd, hy_at]

/-- Local implicit equation for `shiftedFn f lam` and `shiftedImplicit y lam`. -/
theorem eventually_shiftedFn_comp_shiftedImplicit {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ} (lam : Fin N → ℝ)
    (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    ∀ᶠ x in 𝓝 p.1,
      shiftedFn f lam (x, shiftedImplicit y lam x) = shiftedFn f lam (shiftPoint lam p) := by
  filter_upwards [hf_eq] with x hx
  rw [shiftedFn_comp_shiftedImplicit, shiftedFn_apply, shiftPoint_eval, hx]

private noncomputable def dotCLM {N : ℕ} (lam : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, lam i • ContinuousLinearMap.proj (R := ℝ) i

private lemma dotCLM_apply {N : ℕ} (lam : Fin N → ℝ) (x : Fin N → ℝ) :
    dotCLM lam x = ∑ i : Fin N, lam i * x i := by
  simp [dotCLM, smul_eq_mul]

private noncomputable def shearCLM {N : ℕ} (lam : Fin N → ℝ) :
    (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ :=
  (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).prod
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ +
      (dotCLM lam).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ))

private lemma shearCLM_apply {N : ℕ} (lam : Fin N → ℝ) (q : (Fin N → ℝ) × ℝ) :
    shearCLM lam q = (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
  ext <;> simp [shearCLM, dotCLM_apply]

private lemma shearCLM_zero_one {N : ℕ} (lam : Fin N → ℝ) :
    shearCLM lam ((0 : Fin N → ℝ), (1 : ℝ)) = ((0 : Fin N → ℝ), (1 : ℝ)) := by
  rw [shearCLM_apply]
  simp

private lemma shearCLM_single_zero {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    shearCLM lam (Pi.single i (1 : ℝ), (0 : ℝ)) =
      (Pi.single i (1 : ℝ), (0 : ℝ)) + lam i • ((0 : Fin N → ℝ), (1 : ℝ)) := by
  rw [shearCLM_apply]
  have hsum : ∑ j : Fin N, lam j * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = lam i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum, zero_add]
  ext j <;> simp

/-- Smoothness preservation for the sheared function `shiftedFn f lam`. -/
theorem contDiffAt_shiftedFn {N : ℕ} {n : ℕ∞ω} {f : (Fin N → ℝ) × ℝ → ℝ}
    {lam : Fin N → ℝ} {q : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ n f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)) :
    ContDiffAt ℝ n (shiftedFn f lam) q := by
  have hfn : shiftedFn f lam = f ∘ shearCLM lam := by
    ext q'
    simp [shiftedFn_apply, shearCLM_apply]
  rw [hfn]
  have hf' : ContDiffAt ℝ n f (shearCLM lam q) := by rwa [shearCLM_apply]
  exact hf'.comp q (shearCLM lam).contDiff.contDiffAt

/-- Smoothness preservation for the sheared implicit function `shiftedImplicit y lam`. -/
theorem contDiffAt_shiftedImplicit {N : ℕ} {n : ℕ∞ω} {y : (Fin N → ℝ) → ℝ}
    {lam : Fin N → ℝ} {x : Fin N → ℝ} (hy : ContDiffAt ℝ n y x) :
    ContDiffAt ℝ n (shiftedImplicit y lam) x := by
  have hfn : shiftedImplicit y lam = fun u ↦ y u - dotCLM lam u := by
    ext u
    simp [shiftedImplicit_apply, dotCLM_apply]
  rw [hfn]
  exact hy.sub (dotCLM lam).contDiff.contDiffAt

/-- The `y`-partial derivative of `shiftedFn f lam` coincides with `f_y` at the sheared point. -/
theorem partialCoordY_shiftedFn {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {lam : Fin N → ℝ}
    {q : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)) :
    MultiIndex.partialCoordY (shiftedFn f lam) q =
      MultiIndex.partialCoordY f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
  have hfn : shiftedFn f lam = f ∘ shearCLM lam := by
    ext q'
    simp [shiftedFn_apply, shearCLM_apply]
  have hf' : DifferentiableAt ℝ f (shearCLM lam q) := by rwa [shearCLM_apply]
  have hcomp : HasFDerivAt (shiftedFn f lam) ((fderiv ℝ f (shearCLM lam q)).comp (shearCLM lam))
      q := by
    rw [hfn]
    exact hf'.hasFDerivAt.comp q (shearCLM lam).hasFDerivAt
  rw [partialCoordY_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, shearCLM_zero_one,
    shearCLM_apply, partialCoordY_def]

/-- The `x_i`-partial derivative of `shiftedFn f lam` equals `f_i + lam i * f_y` at the
sheared point. -/
theorem partialCoordX_shiftedFn {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {lam : Fin N → ℝ}
    {q : (Fin N → ℝ) × ℝ} (i : Fin N)
    (hf : DifferentiableAt ℝ f (q.1, q.2 + ∑ j : Fin N, lam j * q.1 j)) :
    MultiIndex.partialCoordX i (shiftedFn f lam) q =
      MultiIndex.partialCoordX i f (q.1, q.2 + ∑ j : Fin N, lam j * q.1 j) +
        lam i * MultiIndex.partialCoordY f (q.1, q.2 + ∑ j : Fin N, lam j * q.1 j) := by
  have hfn : shiftedFn f lam = f ∘ shearCLM lam := by
    ext q'
    simp [shiftedFn_apply, shearCLM_apply]
  have hf' : DifferentiableAt ℝ f (shearCLM lam q) := by rwa [shearCLM_apply]
  have hcomp : HasFDerivAt (shiftedFn f lam) ((fderiv ℝ f (shearCLM lam q)).comp (shearCLM lam))
      q := by
    rw [hfn]
    exact hf'.hasFDerivAt.comp q (shearCLM lam).hasFDerivAt
  rw [partialCoordX_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, shearCLM_single_zero,
    map_add, map_smul, smul_eq_mul, shearCLM_apply, partialCoordX_def, partialCoordY_def]

/-- Pure `y`-derivatives of `shiftedFn f lam` coincide with pure `y`-derivatives of `f` at the
sheared point. -/
theorem mixedPartialDeriv_zero_shiftedFn {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {lam : Fin N → ℝ}
    {q : (Fin N → ℝ) × ℝ} {r : ℕ}
    (hf : ContDiffAt ℝ (r : ℕ∞ω) f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)) :
    MultiIndex.mixedPartialDeriv 0 r (shiftedFn f lam) q =
      MultiIndex.mixedPartialDeriv 0 r f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
  induction r generalizing q with
  | zero => simp [shiftedFn_apply]
  | succ r ih =>
    have hf' : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) f (shearCLM lam q) := by
      rwa [shearCLM_apply]
    have hne : ((r + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h ↦
      ENat.natCast_ne_top (r + 1) (WithTop.coe_inj.mp h)
    have hev :
        MultiIndex.mixedPartialDeriv 0 r (shiftedFn f lam) =ᶠ[𝓝 q]
          shiftedFn (MultiIndex.mixedPartialDeriv 0 r f) lam := by
      have hcont : ContinuousAt (shearCLM lam) q := (shearCLM lam).continuous.continuousAt
      filter_upwards [hcont.eventually (hf'.eventually hne)] with q' hq'
      rw [shearCLM_apply] at hq'
      exact ih (hq'.of_le (by norm_cast; omega))
    have hdiff : DifferentiableAt ℝ (MultiIndex.mixedPartialDeriv 0 r f)
        (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := by
      have hcd : ContDiffAt ℝ (1 : ℕ∞ω) (MultiIndex.mixedPartialDeriv 0 r f)
          (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) :=
        contDiffAt_mixedPartialDeriv hf (by simp; norm_cast; omega)
      exact hcd.differentiableAt one_ne_zero
    rw [← partialCoordY_mixedPartialDeriv, partialCoordY_congr_of_eventuallyEq hev,
      partialCoordY_shiftedFn hdiff, partialCoordY_mixedPartialDeriv]

private lemma partialCoordX_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (j : Fin N)
    {g : ι → (Fin N → ℝ) × ℝ → ℝ} {q : (Fin N → ℝ) × ℝ}
    (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) q) :
    MultiIndex.partialCoordX j (fun u ↦ ∑ a ∈ s, g a u) q =
      ∑ a ∈ s, MultiIndex.partialCoordX j (g a) q := by
  simp only [partialCoordX_def, fderiv_fun_sum hg, sum_apply]

private lemma partialCoordX_const_mul {N : ℕ} (j : Fin N) (c : ℝ)
    {g : (Fin N → ℝ) × ℝ → ℝ} {q : (Fin N → ℝ) × ℝ} (hg : DifferentiableAt ℝ g q) :
    MultiIndex.partialCoordX j (fun u ↦ c * g u) q = c * MultiIndex.partialCoordX j g q := by
  have hcs : fderiv ℝ (fun u ↦ c * g u) q = c • fderiv ℝ g q :=
    (hg.hasFDerivAt.const_mul c).fderiv
  rw [partialCoordX_def, partialCoordX_def, hcs, smul_apply, smul_eq_mul]

private lemma choose_add_single_shift {N : ℕ} (J L : MultiIndex N) (j : Fin N) :
    (J + Pi.single j 1).choose L =
      J.choose L + if 1 ≤ L j then J.choose (L - Pi.single j 1) else 0 := by
  rw [MultiIndex.choose_eq_mul_prod_erase (J + Pi.single j 1) L j,
    MultiIndex.choose_eq_mul_prod_erase J L j]
  have hprod1 :
      (∏ i ∈ Finset.univ.erase j, ((J + Pi.single j 1 : MultiIndex N) i).choose (L i)) =
        ∏ i ∈ Finset.univ.erase j, (J i).choose (L i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod1, show (J + Pi.single j 1 : MultiIndex N) j = J j + 1 by simp]
  cases hL : L j with
  | zero => simp
  | succ m =>
    have h1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      MultiIndex.choose_eq_mul_prod_erase J (L - Pi.single j 1) j]
    have hprod2 :
        (∏ i ∈ Finset.univ.erase j, (J i).choose ((L - Pi.single j 1 : MultiIndex N) i)) =
          ∏ i ∈ Finset.univ.erase j, (J i).choose (L i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod2, show (L - Pi.single j 1 : MultiIndex N) j = m by simp [hL],
      Nat.choose_succ_succ, add_mul, add_comm]

/-- Binomial expansion for arbitrary mixed partial derivatives of the sheared function
`shiftedFn f lam`. -/
theorem mixedPartialDeriv_shiftedFn {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {lam : Fin N → ℝ}
    {q : (Fin N → ℝ) × ℝ} {J : MultiIndex N} {r : ℕ}
    (hf : ContDiffAt ℝ ((J.degree + r : ℕ) : ℕ∞ω) f (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)) :
    MultiIndex.mixedPartialDeriv J r (shiftedFn f lam) q =
      ∑ K ∈ MultiIndex.iicFinset J,
        (J.choose K : ℝ) *
          MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f
            (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) *
          MultiIndex.monomial lam K := by
  induction hn : J.degree generalizing J r q with
  | zero =>
    have hJ0 : J = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hJ0
    have hsub0 : (0 : MultiIndex N) - 0 = 0 := by ext i; simp
    simp only [MultiIndex.iicFinset_zero, Finset.sum_singleton, MultiIndex.choose_zero_right,
      Nat.cast_one, one_mul, hsub0, MultiIndex.degree_zero, add_zero,
      MultiIndex.monomial_zero_right, mul_one]
    exact mixedPartialDeriv_zero_shiftedFn (by simpa using hf)
  | succ n ih =>
    have hsum_ne : ∑ i : Fin N, J i ≠ 0 := by
      rw [← MultiIndex.degree_def]
      omega
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    let J' : MultiIndex N := J - Pi.single j 1
    have hJ_eq : J' + Pi.single j 1 = J := by
      ext i
      by_cases hij : i = j
      · subst hij; simp only [J', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [J', Pi.single_eq_of_ne hij]
    have hJ'_deg : J'.degree = n := by
      have hdeg := congrArg MultiIndex.degree hJ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hdeg
      omega
    have hφ_cd : ContDiffAt ℝ ((J.degree + r : ℕ) : ℕ∞ω) (shiftedFn f lam) q :=
      contDiffAt_shiftedFn hf
    have hstep : MultiIndex.mixedPartialDeriv J r (shiftedFn f lam) q =
        MultiIndex.partialCoordX j (MultiIndex.mixedPartialDeriv J' r (shiftedFn f lam)) q := by
      rw [← hJ_eq]
      refine (partialCoordX_mixedPartialDeriv hφ_cd ?_).symm
      rw [hJ'_deg, hn]
      simp only [minSmoothness_of_isRCLikeNormedField]
      norm_cast
      omega
    rw [hstep]
    have hf_shear : ContDiffAt ℝ ((J.degree + r : ℕ) : ℕ∞ω) f (shearCLM lam q) := by
      rwa [shearCLM_apply]
    have hne_top : ((J.degree + r : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h ↦
      ENat.natCast_ne_top (J.degree + r) (WithTop.coe_inj.mp h)
    have hev :
        MultiIndex.mixedPartialDeriv J' r (shiftedFn f lam) =ᶠ[𝓝 q]
          fun u ↦ ∑ K ∈ MultiIndex.iicFinset J',
            ((J'.choose K : ℝ) * MultiIndex.monomial lam K) *
              shiftedFn (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) lam u := by
      have hcont : ContinuousAt (shearCLM lam) q := (shearCLM lam).continuous.continuousAt
      filter_upwards [hcont.eventually (hf_shear.eventually hne_top)] with u hu
      rw [shearCLM_apply] at hu
      rw [ih (q := u) (J := J') (r := r) (hu.of_le (by norm_cast; omega)) hJ'_deg]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      simp only [shiftedFn_apply]
      ring
    rw [partialCoordX_congr_of_eventuallyEq hev]
    have hK_deg_sum :
        ∀ K ∈ MultiIndex.iicFinset J', (J' - K).degree + (r + K.degree) = n + r := by
      intro K hK
      have hKJ : K ≤ J' := MultiIndex.mem_iicFinset_iff.mp hK
      have hKle : K.degree ≤ J'.degree := by
        simpa [MultiIndex.degree_def] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (MultiIndex.le_iff K J').mp hKJ i
      rw [MultiIndex.degree_sub hKJ]
      omega
    have hdiff_term : ∀ K ∈ MultiIndex.iicFinset J',
        DifferentiableAt ℝ
          (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f)
          (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) := fun K hK ↦ by
      have hcd : ContDiffAt ℝ (1 : ℕ∞ω)
          (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f)
          (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i) :=
        contDiffAt_mixedPartialDeriv hf (by rw [hK_deg_sum K hK, hn]; simp; norm_cast; omega)
      exact hcd.differentiableAt one_ne_zero
    have hdiff_summand : ∀ K ∈ MultiIndex.iicFinset J',
        DifferentiableAt ℝ
          (fun u ↦ ((J'.choose K : ℝ) * MultiIndex.monomial lam K) *
            shiftedFn (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) lam u) q := by
      intro K hK
      have hcd : ContDiffAt ℝ (1 : ℕ∞ω)
          (shiftedFn (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) lam) q :=
        contDiffAt_shiftedFn
          (contDiffAt_mixedPartialDeriv hf (by rw [hK_deg_sum K hK, hn]; simp; norm_cast; omega))
      exact (hcd.differentiableAt one_ne_zero).const_mul _
    rw [partialCoordX_finset_sum _ j hdiff_summand]
    let p' : (Fin N → ℝ) × ℝ := (q.1, q.2 + ∑ i : Fin N, lam i * q.1 i)
    let term : MultiIndex N → ℝ := fun L ↦
      MultiIndex.mixedPartialDeriv (J - L) (r + L.degree) f p' * MultiIndex.monomial lam L
    have hexpand :
        (∑ K ∈ MultiIndex.iicFinset J',
          MultiIndex.partialCoordX j
            (fun u ↦ ((J'.choose K : ℝ) * MultiIndex.monomial lam K) *
              shiftedFn (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) lam u) q) =
        (∑ K ∈ MultiIndex.iicFinset J', (J'.choose K : ℝ) * term K) +
        (∑ K ∈ MultiIndex.iicFinset J', (J'.choose K : ℝ) * term (K + Pi.single j 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hKJ : K ≤ J' := MultiIndex.mem_iicFinset_iff.mp hK
      have hcd_sh : DifferentiableAt ℝ
          (shiftedFn (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) lam) q :=
        (contDiffAt_shiftedFn
          (contDiffAt_mixedPartialDeriv hf
            (by rw [hK_deg_sum K hK, hn]; simp; norm_cast; omega))).differentiableAt one_ne_zero
      rw [partialCoordX_const_mul j _ hcd_sh, partialCoordX_shiftedFn j (hdiff_term K hK)]
      have hx : MultiIndex.partialCoordX j
          (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) p' =
          MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p' := by
        have hsmooth :
            minSmoothness ℝ ((J' - K).degree + (r + K.degree) + 1) ≤
              ((J.degree + r : ℕ) : ℕ∞ω) := by
          simp only [minSmoothness_of_isRCLikeNormedField]
          have hsumK := hK_deg_sum K hK
          norm_cast
          omega
        rw [partialCoordX_mixedPartialDeriv hf hsmooth]
        congr 1
        rw [← hJ_eq]
        ext i
        have hi := (MultiIndex.le_iff K J').mp hKJ i
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      have hy : MultiIndex.partialCoordY
          (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) p' =
          MultiIndex.mixedPartialDeriv (J - (K + Pi.single j 1))
            (r + (K + Pi.single j 1).degree) f p' := by
        rw [partialCoordY_mixedPartialDeriv, MultiIndex.degree_add, MultiIndex.degree_single,
          add_assoc]
        congr 1
        rw [← hJ_eq]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply]
        omega
      have hmon : lam j * MultiIndex.monomial lam K =
          MultiIndex.monomial lam (K + Pi.single j 1) := by
        rw [MultiIndex.monomial_add_right, MultiIndex.monomial_single, pow_one, mul_comm]
      change ((J'.choose K : ℝ) * MultiIndex.monomial lam K) *
          (MultiIndex.partialCoordX j
              (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) p' +
            lam j * MultiIndex.partialCoordY
              (MultiIndex.mixedPartialDeriv (J' - K) (r + K.degree) f) p') =
        (J'.choose K : ℝ) * term K + (J'.choose K : ℝ) * term (K + Pi.single j 1)
      rw [hx, hy]
      dsimp only [term]
      rw [← hmon]
      ring
    rw [hexpand]
    have hsum1 :
        ∑ K ∈ MultiIndex.iicFinset J', (J'.choose K : ℝ) * term K =
          ∑ L ∈ MultiIndex.iicFinset J, (J'.choose L : ℝ) * term L := by
      have hsub : MultiIndex.iicFinset J' ⊆ MultiIndex.iicFinset J := fun K hK ↦ by
        rw [MultiIndex.mem_iicFinset_iff, ← hJ_eq]
        exact (MultiIndex.mem_iicFinset_iff.mp hK).trans
          (le_add_of_nonneg_right fun _ ↦ Nat.zero_le _)
      refine Finset.sum_subset hsub fun L _ hL ↦ ?_
      simp [MultiIndex.choose_eq_zero_of_not_le (mt MultiIndex.mem_iicFinset_iff.mpr hL)]
    have hsum2 :
        ∑ K ∈ MultiIndex.iicFinset J', (J'.choose K : ℝ) * term (K + Pi.single j 1) =
          ∑ L ∈ MultiIndex.iicFinset J,
            (if 1 ≤ L j then (J'.choose (L - Pi.single j 1) : ℝ) else 0) * term L := by
      have hfilt :
          (∑ L ∈ MultiIndex.iicFinset J,
            (if 1 ≤ L j then (J'.choose (L - Pi.single j 1) : ℝ) else 0) * term L) =
          ∑ L ∈ (MultiIndex.iicFinset J).filter (fun L ↦ 1 ≤ L j),
            (J'.choose (L - Pi.single j 1) : ℝ) * term L := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun L _ ↦ by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_nbij' (fun K ↦ K + Pi.single j 1) (fun L ↦ L - Pi.single j 1)
        ?_ ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, ← hJ_eq]
        have hKJ : K ≤ J' := MultiIndex.mem_iicFinset_iff.mp hK
        exact ⟨(MultiIndex.le_iff _ _).mpr fun i ↦
          Nat.add_le_add_right ((MultiIndex.le_iff K J').mp hKJ i) _, by simp⟩
      · intro L hL
        rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, ← hJ_eq] at hL
        rw [MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
        intro i
        have hi := (MultiIndex.le_iff L (J' + Pi.single j 1)).mp hL.1 i
        by_cases hij : i = j
        · subst hij; simp at hi ⊢; omega
        · simpa [Pi.single_eq_of_ne hij] using hi
      · intro K _; ext i; simp
      · intro L hL
        have hLj : 1 ≤ L j := (Finset.mem_filter.mp hL).2
        ext i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [Pi.single_eq_of_ne hij]
      · intro K _
        have hsub : K + Pi.single j 1 - Pi.single j 1 = K := by ext i; simp
        rw [hsub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    have hchoose : (J.choose L : ℝ) =
        (J'.choose L : ℝ) + if 1 ≤ L j then (J'.choose (L - Pi.single j 1) : ℝ) else 0 := by
      rw [← hJ_eq, choose_add_single_shift J' L j, Nat.cast_add]
      split_ifs <;> simp
    rw [hchoose, add_mul]
    dsimp only [term, p']
    ring

/-! ### 2. Slope Vector and Lemma 16 (`trans`) -/

/-- The slope vector `λ_i = -f_i(p) / f_y(p)` aligning the sheared function to have vanishing
first `x`-partial derivatives at `shiftPoint (slopeVec f p) p`. -/
noncomputable def slopeVec {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    Fin N → ℝ :=
  fun i ↦ -MultiIndex.partialCoordX i f p / MultiIndex.partialCoordY f p

/-- Unfolding formula for `slopeVec`. -/
theorem slopeVec_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    slopeVec f p = fun i ↦ -MultiIndex.partialCoordX i f p / MultiIndex.partialCoordY f p := by
  rfl

/-- Pointwise evaluation of `slopeVec`. -/
@[simp]
theorem slopeVec_apply {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) (i : Fin N) :
    slopeVec f p i = -MultiIndex.partialCoordX i f p / MultiIndex.partialCoordY f p := by
  rfl

/-- With `lam = slopeVec f p`, every first `x`-partial derivative of `shiftedFn f lam` vanishes
at `shiftPoint lam p`. -/
theorem partialCoordX_shiftedFn_slopeVec_eq_zero {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : DifferentiableAt ℝ f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) (i : Fin N) :
    MultiIndex.partialCoordX i (shiftedFn f (slopeVec f p))
      (shiftPoint (slopeVec f p) p) = 0 := by
  have heval := shiftPoint_eval (slopeVec f p) p
  rw [partialCoordX_shiftedFn i (by rwa [heval]), heval, slopeVec_apply]
  field_simp [hfy]
  ring

/-- With `lam = slopeVec f p`, the first `y`-partial derivative of `shiftedFn f lam` at
`shiftPoint lam p` equals `f_y(p)`. -/
theorem partialCoordY_shiftedFn_slopeVec {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : DifferentiableAt ℝ f p) :
    MultiIndex.partialCoordY (shiftedFn f (slopeVec f p))
      (shiftPoint (slopeVec f p) p) = MultiIndex.partialCoordY f p := by
  have heval := shiftPoint_eval (slopeVec f p) p
  rw [partialCoordY_shiftedFn (by rwa [heval]), heval]

/-- For `lam = slopeVec f p`, every mixed partial derivative `φ_{J z^r}` of the sheared function
`φ = shiftedFn f lam` at `shiftPoint lam p` equals `Δ_J(f_{y^r})(p) / f_y(p)^|J|`. -/
theorem lemma_trans {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {J : MultiIndex N} {r : ℕ}
    (hf : ContDiffAt ℝ ((J.degree + r : ℕ) : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    MultiIndex.mixedPartialDeriv J r (shiftedFn f (slopeVec f p))
      (shiftPoint (slopeVec f p) p) =
      deltaOp f (MultiIndex.mixedPartialDeriv 0 r f) J p /
        MultiIndex.partialCoordY f p ^ J.degree := by
  have heval := shiftPoint_eval (slopeVec f p) p
  rw [mixedPartialDeriv_shiftedFn (by rwa [heval]), heval, eq_div_iff (pow_ne_zero J.degree hfy),
    deltaOp_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKJ : K ≤ J := MultiIndex.mem_iicFinset_iff.mp hK
  have hKle : K.degree ≤ J.degree := by
    simpa [MultiIndex.degree_def] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (MultiIndex.le_iff K J).mp hKJ i
  have hdeg_add : (J - K).degree + K.degree = J.degree := by
    rw [MultiIndex.degree_sub hKJ]
    omega
  have hmix :
      MultiIndex.mixedPartialDeriv (J - K) K.degree (MultiIndex.mixedPartialDeriv 0 r f) p =
        MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p := by
    have hsmooth :
        minSmoothness ℝ ((J - K).degree + K.degree + ((0 : MultiIndex N).degree + r)) ≤
          ((J.degree + r : ℕ) : ℕ∞ω) := by
      simp only [minSmoothness_of_isRCLikeNormedField, MultiIndex.degree_zero]
      norm_cast
      omega
    rw [mixedPartialDeriv_add (I := J - K) (J := 0) (r := K.degree) (s := r) hf hsmooth]
    rw [add_zero, add_comm K.degree r]
  have hslope :
      slopeVec f p = (-(MultiIndex.partialCoordY f p)⁻¹) •
        (fun i : Fin N ↦ MultiIndex.partialCoordX i f p) := by
    ext i
    simp only [slopeVec_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hmon :
      MultiIndex.monomial (slopeVec f p) K =
        (-(MultiIndex.partialCoordY f p)⁻¹) ^ K.degree *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K := by
    rw [hslope, MultiIndex.monomial_smul]
  have hpow_split :
      MultiIndex.partialCoordY f p ^ J.degree =
        MultiIndex.partialCoordY f p ^ K.degree *
          MultiIndex.partialCoordY f p ^ (J.degree - K.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hKle]
  have hcancel :
      (-(MultiIndex.partialCoordY f p)⁻¹) ^ K.degree *
        MultiIndex.partialCoordY f p ^ K.degree = (-1 : ℝ) ^ K.degree := by
    rw [← mul_pow, neg_mul, inv_mul_cancel₀ hfy]
  rw [hmix, hmon, hpow_split]
  calc
    (J.choose K : ℝ) * MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p *
        ((-(MultiIndex.partialCoordY f p)⁻¹) ^ K.degree *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K) *
        (MultiIndex.partialCoordY f p ^ K.degree *
          MultiIndex.partialCoordY f p ^ (J.degree - K.degree))
        = ((-(MultiIndex.partialCoordY f p)⁻¹) ^ K.degree *
            MultiIndex.partialCoordY f p ^ K.degree) *
          (J.choose K : ℝ) * MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K *
          MultiIndex.partialCoordY f p ^ (J.degree - K.degree) := by ring
    _ = (-1 : ℝ) ^ K.degree * (J.choose K : ℝ) *
          MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K *
          MultiIndex.partialCoordY f p ^ (J.degree - K.degree) := by rw [hcancel]

/-! ### 3. Higher Derivatives of `shiftedImplicit` and Deduction of Theorem 15 from Eq. (8) -/

/-- The first partial derivatives of `shiftedImplicit y (slopeVec f p)` vanish at `p.1`. -/
theorem partialDeriv_shiftedImplicit_eq_zero {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) (i : Fin N) :
    MultiIndex.partialDeriv i (shiftedImplicit y (slopeVec f p)) p.1 = 0 := by
  have hfn : shiftedImplicit y (slopeVec f p) = fun u ↦ y u - dotCLM (slopeVec f p) u := by
    ext u
    simp [shiftedImplicit_apply, dotCLM_apply]
  have hdot : MultiIndex.partialDeriv i (fun u ↦ dotCLM (slopeVec f p) u) p.1 =
      slopeVec f p i := by
    rw [partialDeriv_def, (dotCLM (slopeVec f p)).hasFDerivAt.fderiv, dotCLM_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hfn, partialDeriv_sub hy (dotCLM (slopeVec f p)).differentiableAt, hdot,
    implicit_first_partialDeriv hf hy hy_at hf_eq hfy i, slopeVec_apply]
  ring

private lemma iterPartialDeriv_clm_eq_zero {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (L : (Fin N → ℝ) →L[ℝ] ℝ) (x : Fin N → ℝ) :
    MultiIndex.iterPartialDeriv I L x = 0 := by
  have hsum1 : ∑ i : Fin N, I i ≠ 0 := by rw [← MultiIndex.degree_def]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum1
  let I₁ : MultiIndex N := I - Pi.single i 1
  have hI₁_add : I₁ + Pi.single i 1 = I := by
    ext k
    by_cases hki : k = i
    · subst hki; simp only [I₁, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [I₁, Pi.single_eq_of_ne hki]
  have hI₁_deg : I₁.degree = I.degree - 1 := by
    have hdeg := congrArg MultiIndex.degree hI₁_add
    rw [MultiIndex.degree_add, MultiIndex.degree_single] at hdeg
    omega
  have hsum2 : ∑ j : Fin N, I₁ j ≠ 0 := by rw [← MultiIndex.degree_def]; omega
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2
  let I₂ : MultiIndex N := I₁ - Pi.single j 1
  have hI₂_add : I₂ + Pi.single j 1 = I₁ := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp only [I₂, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [I₂, Pi.single_eq_of_ne hkj]
  have hL_cd : ContDiffAt ℝ (⊤ : ℕ∞ω) L x := L.contDiff.contDiffAt
  have hpart_i : MultiIndex.partialDeriv i L = fun _ ↦ L (Pi.single i 1) := by
    ext u
    rw [partialDeriv_def, L.hasFDerivAt.fderiv]
  have hpart_ji : MultiIndex.partialDeriv j (MultiIndex.partialDeriv i L) = fun _ ↦ (0 : ℝ) := by
    ext u
    rw [hpart_i, partialDeriv_const]
  rw [← hI₁_add, ← hI₂_add, ← iterPartialDeriv_partialDeriv hL_cd (by simp),
    ← iterPartialDeriv_partialDeriv
      (contDiffAt_partialDeriv hL_cd (m := ⊤) (by simp)) (by simp),
    hpart_ji]
  simpa using iterPartialDeriv_const_mul (α := I₂) (c := (0 : ℝ))
    (g := fun _ : Fin N → ℝ ↦ (0 : ℝ)) (x := x) (n := ⊤) contDiffAt_const (by simp)

/-- Subtracting a linear function does not change partial derivatives of order at least `2`. -/
theorem iterPartialDeriv_shiftedImplicit_eq {N : ℕ} {y : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y x) (lam : Fin N → ℝ) :
    MultiIndex.iterPartialDeriv I (shiftedImplicit y lam) x =
      MultiIndex.iterPartialDeriv I y x := by
  let g : Bool → (Fin N → ℝ) → ℝ := fun b u ↦ if b then y u else (-dotCLM lam) u
  have hfn : shiftedImplicit y lam = fun u ↦ ∑ b ∈ (Finset.univ : Finset Bool), g b u := by
    ext u
    simp [shiftedImplicit_apply, g, dotCLM_apply, sub_eq_add_neg]
  have hg_cd : ∀ b ∈ (Finset.univ : Finset Bool),
      ContDiffAt ℝ (I.degree : ℕ∞ω) (g b) x := by
    intro b _
    cases b
    · exact (-dotCLM lam).contDiff.contDiffAt
    · exact hy
  rw [hfn, iterPartialDeriv_finset_sum Finset.univ hg_cd le_rfl]
  simp only [Fintype.sum_bool, g, ↓reduceIte, Bool.false_eq_true]
  rw [iterPartialDeriv_clm_eq_zero hI (-dotCLM lam) x, add_zero]

private lemma partPair_degree_add_le_of_isA {N : ℕ} {I : MultiIndex N} {m : PartMult N}
    (hm : IsA I m) {q : PartPair N} (hq : q ∈ m.support) :
    q.1.degree + q.2 ≤ I.degree := by
  rcases (isA_iff I m).mp hm with ⟨hvan, hmulti, hbal⟩
  have hmq : 1 ≤ m q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  have hp2 : ∀ p ∈ m.support, 2 ≤ p.1.degree + p.2 := fun p hp ↦ by
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hp (hvan p (by omega))
  have htot_parts : totalParts m = m q + ∑ p ∈ m.support.erase q, m p := by
    rw [totalParts_def, Finsupp.sum, Finset.add_sum_erase _ _ hq]
  have htot_sum :
      totalDegree m + totalYOrder m =
        (q.1.degree + q.2) * m q +
          ∑ p ∈ m.support.erase q, (p.1.degree + p.2) * m p := by
    rw [totalDegree_eq_sum, totalYOrder_def]
    simp only [Finsupp.sum, ← Finset.sum_add_distrib, ← Nat.add_mul]
    rw [← Finset.add_sum_erase _ _ hq]
  have herase_le :
      2 * ∑ p ∈ m.support.erase q, m p ≤
        ∑ p ∈ m.support.erase q, (p.1.degree + p.2) * m p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦
      Nat.mul_le_mul_right (m p) (hp2 p (Finset.mem_of_mem_erase hp))
  have hq_le : (q.1.degree + q.2) + 2 * (m q - 1) ≤ (q.1.degree + q.2) * m q := by
    have hmul : 2 * (m q - 1) ≤ (q.1.degree + q.2) * (m q - 1) :=
      Nat.mul_le_mul_right (m q - 1) (hp2 q hq)
    have hdecomp :
        (q.1.degree + q.2) * m q =
          (q.1.degree + q.2) + (q.1.degree + q.2) * (m q - 1) := by
      have h1 : m q = 1 + (m q - 1) := by omega
      conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
    omega
  have hdeg : totalDegree m = I.degree := by rw [totalDegree_def, hmulti]
  omega

/-- Transforming the vanishing-first-derivative partition sum for the sheared function
`φ = shiftedFn f (slopeVec f p)` at `q₀ = shiftPoint (slopeVec f p) p` via `lemma_trans`
produces the general building-block partition sum in terms of `deltaOp`. -/
theorem eq_fi_zero_rhs_eq_coeffval_rhs_of_trans {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let φ := shiftedFn f (slopeVec f p)
    let q₀ := shiftPoint (slopeVec f p) p
    ∑ α : ASet I,
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          (∏ q ∈ α.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 φ q₀ ^ α.1 q) /
          MultiIndex.partialCoordY φ q₀ ^ totalParts α.1 =
      ∑ α : ASet I,
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          (∏ q ∈ α.1.support,
            deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) /
          MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) := by
  dsimp only
  have hf_diff : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_cast; omega)
  have hφy :
      MultiIndex.partialCoordY (shiftedFn f (slopeVec f p)) (shiftPoint (slopeVec f p) p) =
        MultiIndex.partialCoordY f p :=
    partialCoordY_shiftedFn_slopeVec hf_diff
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod :
      (∏ q ∈ α.1.support,
          MultiIndex.mixedPartialDeriv q.1 q.2 (shiftedFn f (slopeVec f p))
            (shiftPoint (slopeVec f p) p) ^ α.1 q) =
        (∏ q ∈ α.1.support,
          deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) /
          MultiIndex.partialCoordY f p ^ I.degree := by
    have hrew :
        (∏ q ∈ α.1.support,
            MultiIndex.mixedPartialDeriv q.1 q.2 (shiftedFn f (slopeVec f p))
              (shiftPoint (slopeVec f p) p) ^ α.1 q) =
          ∏ q ∈ α.1.support,
            (deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q /
              MultiIndex.partialCoordY f p ^ (q.1.degree * α.1 q)) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq_le : q.1.degree + q.2 ≤ I.degree := partPair_degree_add_le_of_isA α.2 hq
      rw [lemma_trans (hf.of_le (by exact_mod_cast hq_le)) hfy, div_pow, ← pow_mul]
    rw [hrew, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hdeg_sum : ∑ q ∈ α.1.support, q.1.degree * α.1 q = I.degree := by
      have h1 : totalDegree α.1 = ∑ q ∈ α.1.support, q.1.degree * α.1 q := totalDegree_eq_sum α.1
      rw [← h1, totalDegree_def, ((isA_iff I α.1).mp α.2).2.1]
    rw [hdeg_sum]
  rw [hprod, hφy, pow_add]
  ring

end

end Papers.arxiv_2212_10172
