module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Ceroni, Alain Delgado, Soran
   Jahangiri, Juan Miguel Arrazola, "Tailgating quantum circuits for high-order energy
   derivatives", arXiv:2207.11274, https://arxiv.org/abs/2207.11274. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11274.CalculusHelpers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Main Theorems: Lemma 1, Corollary 1, Lemma 2, and Theorem 1 (`arXiv:2207.11274`)

This module proves the complete theoretical chain of Ceroni, Delgado, Jahangiri, and Arrazola,
*Tailgating quantum circuits for high-order energy derivatives* (`arXiv:2207.11274`,
Section II.A and Appendix A):

* `reducedEnergyDerivExpr` and `lemma_1` (Lemma 1, `lem:1`, `main.tex:431-472`):
  if `|φ(R₀)⟩` is a normalized eigenstate of `H(R₀)` and `‖φ(R)‖ = 1` near `R₀`, then every
  `n`-th order derivative (`n ≥ 1`) of `C(R) = ⟪φ(R), H(R) φ(R)⟫` at `R₀` equals an explicit
  combination of inner products involving only `0`-th through `(n - 1)`-th order derivatives of
  `|φ⟩` at `R₀` (correcting the factor-of-2 typo in `main.tex:471`).
* `corollary_1` and `corollary_1_coord` (Corollary 1, `cor:a`, `main.tex:474-488`):
  matching state derivatives up to order `n - 1` at `R₀` implies matching energy derivatives up to
  order `n` at `R₀` (and similarly up to a smooth global phase).
* `lemma_2_real_overlap_gauge`, `lemma_2_parallel_transport_gauge`, and `lemma_2_eigenprojector`
  (Lemma 2, `main.tex:490-520`):
  the ground state (or any simple eigenstate) of the `(n - 1)`-th Taylor approximation `H_{n-1}(R)`
  agrees with that of `H(R)` to order `n - 1` at `R₀` in any consistent phase gauge (both the
  always-existing real-overlap gauge and the parallel-transport gauge), and unconditionally at the
  level of gauge-invariant eigenprojectors `|ψ⟩⟨ψ|`.
* `theorem_1`, `theorem_1_coord`, `theorem_1_first_order`, and `theorem_1_variational_energy`
  (Theorem 1, `thm:a`, `main.tex:242-250,525-542`):
  if a parameterized circuit `U(θ)` can prepare the ground state `|φ₀(R)⟩` of `H_{n-1}(R)` on
  `0 < ‖R - R₀‖ < δ`, then all `p`-th order derivatives (`0 ≤ p ≤ n`) of the circuit energy
  `E_tilde` match those of the true ground-state energy `E` at `R₀`.
-/

public section

namespace Papers.arxiv_2207_11274

open scoped ComplexInnerProductSpace InnerProductSpace ContDiff Topology
open Filter

section Lemma1AndCorollary1

private theorem iteratedFDerivAlong_const_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {vs : List E} (hvs : vs ≠ []) (c : F) (x : E) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun _ : E ↦ c) x = 0 := by
  induction vs generalizing x with
  | nil => exact absurd rfl hvs
  | cons v ws ih =>
    cases ws with
    | nil =>
      simp [TauCeti.iteratedFDerivAlong_cons_apply, fderiv_const_apply]
    | cons w ws' =>
      rw [TauCeti.iteratedFDerivAlong_cons_apply]
      have hzero : TauCeti.iteratedFDerivAlong ℝ (w :: ws') (fun _ : E ↦ c) = fun _ ↦ 0 :=
        funext fun y ↦ ih (List.cons_ne_nil w ws') y
      rw [hzero, fderiv_const_apply]
      rfl

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Explicit lower-order inner-product representation for an `n`-th order (`n ≥ 1`) directional
derivative of `energyExpectation H φ` at an eigenstate point `R₀` (Lemma 1, `main.tex:431-472`).
Every derivative of `φ` occurring in this expression has order strictly less than `vs.length`. -/
noncomputable def reducedEnergyDerivExpr (H : E → ℋ →L[ℂ] ℋ) (φ : E → ℋ) (R₀ : E)
    (vs : List E) : ℝ :=
  Complex.re (
    ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
          (((sublistSplits p.2).map fun q ↦
            TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
              (TauCeti.iteratedFDerivAlong ℝ q.2 φ R₀)).sum)).sum +
    inner ℂ (φ R₀) (TauCeti.iteratedFDerivAlong ℝ vs H R₀ (φ R₀)) +
    inner ℂ (φ R₀)
      (((properSublistSplits vs).map fun q ↦
        TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
          (TauCeti.iteratedFDerivAlong ℝ q.2 φ R₀)).sum) -
    (energyExpectation H φ R₀ : ℂ) *
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
          (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum)

/-- **Lemma 1 (`lem:1`, `main.tex:431-472`)**:
let `H(R)` be a parameterized self-adjoint Hamiltonian, `φ(R)` a parameterized state vector
normalized near `R₀`, and `C(R) = energyExpectation H φ R = Re ⟪φ(R), H(R) φ(R)⟫_ℂ`. If `φ(R₀)`
is a normalized eigenstate of `H(R₀)`, then for every nonempty direction list `vs`
(`n = vs.length ≥ 1`), the `n`-th order derivative `TauCeti.iteratedFDerivAlong ℝ vs C R₀` equals
`reducedEnergyDerivExpr H φ R₀ vs`, which depends only on `0`-th through `(n - 1)`-th order
derivatives of `φ` at `R₀` (and `0`-th through `n`-th order derivatives of `H` at `R₀`). -/
theorem lemma_1 [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {R₀ : E} {lam : ℝ}
    {vs : List E} (hvs : vs ≠ [])
    (hH : ContDiffAt ℝ (vs.length : ℕ) H R₀) (hφ : ContDiffAt ℝ (vs.length : ℕ) φ R₀)
    (hHsa : IsSelfAdjoint (H R₀)) (heig : IsEigenstateAt (H R₀) (φ R₀) lam)
    (hnorm : ∀ᶠ R in 𝓝 R₀, ‖φ R‖ = 1) :
    TauCeti.iteratedFDerivAlong ℝ vs (energyExpectation H φ) R₀ =
      reducedEnergyDerivExpr H φ R₀ vs := by
  have hHφ_cd : ContDiffAt ℝ (vs.length : ℕ) (fun R ↦ H R (φ R)) R₀ :=
    contDiffAt_clm_apply_complex hH hφ
  have hinn_cd : ContDiffAt ℝ (vs.length : ℕ) (fun R ↦ inner ℂ (φ R) (H R (φ R))) R₀ :=
    contDiffAt_inner_complex hφ hHφ_cd
  have hC_eq : energyExpectation H φ = fun R ↦ Complex.reCLM (inner ℂ (φ R) (H R (φ R))) := by
    funext R; exact energyExpectation_eq_re_inner H φ R
  rw [hC_eq, iteratedFDerivAlong_clm_comp_left Complex.reCLM vs hinn_cd, Complex.reCLM_apply]
  unfold reducedEnergyDerivExpr
  congr 1
  rw [iteratedFDerivAlong_inner_split hvs hφ hHφ_cd,
    iteratedFDerivAlong_clm_apply_split hvs hH hφ]
  have hproper_expand :
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
          (TauCeti.iteratedFDerivAlong ℝ p.2 (fun R ↦ H R (φ R)) R₀)).sum =
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
          (((sublistSplits p.2).map fun q ↦
            TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
              (TauCeti.iteratedFDerivAlong ℝ q.2 φ R₀)).sum)).sum := by
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hp_lt := (properSublistSplits_length hp).2.2.2
    rw [iteratedFDerivAlong_clm_apply_at p.2
      (hH.of_le (by exact_mod_cast hp_lt.le)) (hφ.of_le (by exact_mod_cast hp_lt.le))]
  rw [hproper_expand]
  have hC0 : energyExpectation H φ R₀ = lam := heig.energyExpectation_eq
  -- Simplify the two `n`-th order state-derivative terms using `H R₀ (φ R₀) = lam • φ R₀`.
  have hterm_l : inner ℂ (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) (H R₀ (φ R₀)) =
      (lam : ℂ) * inner ℂ (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) (φ R₀) := by
    rw [heig.apply_eq, inner_smul_right]
  have hterm_r : inner ℂ (φ R₀) (H R₀ (TauCeti.iteratedFDerivAlong ℝ vs φ R₀)) =
      (lam : ℂ) * inner ℂ (φ R₀) (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) := by
    have hsymm : (H R₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hHsa.isSymmetric
    have hmove : inner ℂ (H R₀ (φ R₀)) (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) =
        inner ℂ (φ R₀) (H R₀ (TauCeti.iteratedFDerivAlong ℝ vs φ R₀)) :=
      hsymm (φ R₀) (TauCeti.iteratedFDerivAlong ℝ vs φ R₀)
    rw [← hmove, heig.apply_eq, inner_smul_left, Complex.conj_ofReal]
  -- Eliminate `⟪D_vs φ, φ⟫ + ⟪φ, D_vs φ⟫` using the `n`-th derivative of `⟪φ(R), φ(R)⟫ = 1`.
  have hnorm_deriv :
      inner ℂ (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) (φ R₀) +
        inner ℂ (φ R₀) (TauCeti.iteratedFDerivAlong ℝ vs φ R₀) =
      -((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
          (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum := by
    have hconst : (fun R ↦ inner ℂ (φ R) (φ R)) =ᶠ[𝓝 R₀] fun _ ↦ (1 : ℂ) :=
      hnorm.mono fun R hR ↦ by dsimp only; rw [inner_self_eq_norm_sq_to_K, hR]; norm_num
    have hzero : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ inner ℂ (φ R) (φ R)) R₀ = 0 := by
      rw [(hconst.iteratedFDerivAlong vs).eq_of_nhds]
      exact iteratedFDerivAlong_const_eq_zero hvs (1 : ℂ) R₀
    rw [iteratedFDerivAlong_inner_split hvs hφ hφ] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  rw [inner_add_right, inner_add_right, hterm_l, hterm_r, hC0]
  linear_combination (lam : ℂ) * hnorm_deriv

/-- Lower-order invariance of `reducedEnergyDerivExpr`: if `ψ` and `ψ₀` have the same derivatives
for all direction lists of length strictly less than `vs.length`, then
`reducedEnergyDerivExpr H ψ R₀ vs = reducedEnergyDerivExpr H ψ₀ R₀ vs`. -/
theorem reducedEnergyDerivExpr_congr {H : E → ℋ →L[ℂ] ℋ} {ψ ψ₀ : E → ℋ} {R₀ : E} {vs : List E}
    (hvs : vs ≠ [])
    (hmatch : ∀ us : List E, us.length < vs.length →
      TauCeti.iteratedFDerivAlong ℝ us ψ R₀ = TauCeti.iteratedFDerivAlong ℝ us ψ₀ R₀) :
    reducedEnergyDerivExpr H ψ R₀ vs = reducedEnergyDerivExpr H ψ₀ R₀ vs := by
  have h0 : ψ R₀ = ψ₀ R₀ := by
    simpa [TauCeti.iteratedFDerivAlong_nil] using hmatch [] (List.length_pos_of_ne_nil hvs)
  unfold reducedEnergyDerivExpr
  have hE0 : energyExpectation H ψ R₀ = energyExpectation H ψ₀ R₀ := by
    simp [energyExpectation_eq_re_inner, h0]
  have hsum1 :
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ R₀)
          (((sublistSplits p.2).map fun q ↦
            TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
              (TauCeti.iteratedFDerivAlong ℝ q.2 ψ R₀)).sum)).sum =
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
          (((sublistSplits p.2).map fun q ↦
            TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
              (TauCeti.iteratedFDerivAlong ℝ q.2 ψ₀ R₀)).sum)).sum := by
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hplen := properSublistSplits_length hp
    rw [hmatch p.1 hplen.2.1]
    congr 2
    refine List.map_congr_left fun q hq ↦ ?_
    have hqlen := (sublistSplits_length_le hq).2
    rw [hmatch q.2 (lt_of_le_of_lt hqlen hplen.2.2.2)]
  have hsum2 :
      ((properSublistSplits vs).map fun q ↦
        TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
          (TauCeti.iteratedFDerivAlong ℝ q.2 ψ R₀)).sum =
      ((properSublistSplits vs).map fun q ↦
        TauCeti.iteratedFDerivAlong ℝ q.1 H R₀
          (TauCeti.iteratedFDerivAlong ℝ q.2 ψ₀ R₀)).sum := by
    congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    rw [hmatch q.2 (properSublistSplits_length hq).2.2.2]
  have hsum3 :
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ R₀)
          (TauCeti.iteratedFDerivAlong ℝ p.2 ψ R₀)).sum =
      ((properSublistSplits vs).map fun p ↦
        inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
          (TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀)).sum := by
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hplen := properSublistSplits_length hp
    rw [hmatch p.1 hplen.2.1, hmatch p.2 hplen.2.2.2]
  rw [h0, hE0, hsum1, hsum2, hsum3]

/-- **Corollary 1 (`cor:a`, `main.tex:474-488`)**, directional-derivative form:
if `n ≥ 1`, `ψ` and `ψ₀` are normalized `C^n` state vectors near `R₀`, `ψ₀ R₀` is an eigenstate
of `H R₀`, and all `p`-th order derivatives (`0 ≤ p ≤ n - 1`) of `ψ` and `ψ₀` match at `R₀`,
then all `p`-th order derivatives (`0 ≤ p ≤ n`) of `energyExpectation H ψ` and
`energyExpectation H ψ₀` match at `R₀`. -/
theorem corollary_1 [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {ψ ψ₀ : E → ℋ} {R₀ : E} {lam : ℝ}
    {n : ℕ} (hn : 1 ≤ n)
    (hH : ContDiffAt ℝ n H R₀) (hψ : ContDiffAt ℝ n ψ R₀) (hψ₀ : ContDiffAt ℝ n ψ₀ R₀)
    (hHsa : IsSelfAdjoint (H R₀)) (heig : IsEigenstateAt (H R₀) (ψ₀ R₀) lam)
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖ψ R‖ = 1) (hnorm_ψ₀ : ∀ᶠ R in 𝓝 R₀, ‖ψ₀ R‖ = 1)
    (hmatch : ∀ p ≤ n - 1, iteratedFDeriv ℝ p ψ R₀ = iteratedFDeriv ℝ p ψ₀ R₀)
    (vs : List E) (hvs_len : vs.length ≤ n) :
    TauCeti.iteratedFDerivAlong ℝ vs (energyExpectation H ψ) R₀ =
      TauCeti.iteratedFDerivAlong ℝ vs (energyExpectation H ψ₀) R₀ := by
  have hmatch_along : ∀ us : List E, us.length ≤ n - 1 →
      TauCeti.iteratedFDerivAlong ℝ us ψ R₀ = TauCeti.iteratedFDerivAlong ℝ us ψ₀ R₀ := by
    intro us hus
    have hus_le_n : us.length ≤ n := le_trans hus (Nat.sub_le n 1)
    have hlist : us = List.ofFn us.get := (List.ofFn_get us).symm
    rw [hlist,
      iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ.of_le (by exact_mod_cast hus_le_n)),
      iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ₀.of_le (by exact_mod_cast hus_le_n)),
      hmatch us.length hus]
  have h0 : ψ R₀ = ψ₀ R₀ := by
    simpa [TauCeti.iteratedFDerivAlong_nil] using hmatch_along [] (Nat.zero_le _)
  by_cases hnil : vs = []
  · subst hnil
    simp [TauCeti.iteratedFDerivAlong_nil, energyExpectation_eq_re_inner, h0]
  · have heig_ψ : IsEigenstateAt (H R₀) (ψ R₀) lam := h0.symm ▸ heig
    rw [lemma_1 hnil (hH.of_le (by exact_mod_cast hvs_len)) (hψ.of_le (by exact_mod_cast hvs_len))
        hHsa heig_ψ hnorm_ψ,
      lemma_1 hnil (hH.of_le (by exact_mod_cast hvs_len)) (hψ₀.of_le (by exact_mod_cast hvs_len))
        hHsa heig hnorm_ψ₀]
    exact reducedEnergyDerivExpr_congr hnil fun us hus ↦ hmatch_along us (by omega)

/-- **Corollary 1 (`cor:a`, `main.tex:474-488`)**, coordinate partial-derivative form on
`EuclideanSpace ℝ (Fin N)`. -/
theorem corollary_1_coord [CompleteSpace ℋ] {N n : ℕ} (hn : 1 ≤ n)
    {H : EuclideanSpace ℝ (Fin N) → ℋ →L[ℂ] ℋ}
    {ψ ψ₀ : EuclideanSpace ℝ (Fin N) → ℋ} {R₀ : EuclideanSpace ℝ (Fin N)} {lam : ℝ}
    (hH : ContDiffAt ℝ n H R₀) (hψ : ContDiffAt ℝ n ψ R₀) (hψ₀ : ContDiffAt ℝ n ψ₀ R₀)
    (hHsa : IsSelfAdjoint (H R₀)) (heig : IsEigenstateAt (H R₀) (ψ₀ R₀) lam)
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖ψ R‖ = 1) (hnorm_ψ₀ : ∀ᶠ R in 𝓝 R₀, ‖ψ₀ R‖ = 1)
    (hmatch : ∀ p ≤ n - 1, iteratedFDeriv ℝ p ψ R₀ = iteratedFDeriv ℝ p ψ₀ R₀)
    {p : ℕ} (hp : p ≤ n) (j : Fin p → Fin N) :
    coordPartialDeriv (energyExpectation H ψ) j R₀ =
      coordPartialDeriv (energyExpectation H ψ₀) j R₀ := by
  rw [coordPartialDeriv_eq_iteratedFDerivAlong, coordPartialDeriv_eq_iteratedFDerivAlong]
  exact corollary_1 hn hH hψ hψ₀ hHsa heig hnorm_ψ hnorm_ψ₀ hmatch _ (by simpa using hp)

end Lemma1AndCorollary1

section Lemma2

private theorem abel_cancel_diff {G : Type*} [AddCommGroup G] {a b c d e f g h i : G}
    (h1 : a + b + c = d + e + f) (h2 : a + g + c = h + i + f) :
    (b - g) - (e - i) = d - h := by
  have hd : (a + b + c) - (a + g + c) = (d + e + f) - (h + i + f) := congrArg₂ (· - ·) h1 h2
  have hl : (a + b + c) - (a + g + c) = b - g := by abel
  have hr : (d + e + f) - (h + i + f) = (d - h) + (e - i) := by abel
  rw [hl, hr] at hd
  rw [hd]
  abel

private theorem eq_of_simple_eigenstate_real_overlap {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {A : ℋ →L[ℂ] ℋ} {v₀ u : ℋ} {lam₀ : ℝ}
    (hsimple : IsSimpleEigenvalueAt A v₀ lam₀) (hu_eig : IsEigenstateAt A u lam₀)
    (hg : Complex.im (inner ℂ v₀ u) = 0 ∧ 0 < Complex.re (inner ℂ v₀ u)) :
    u = v₀ := by
  have hv0_inner : inner ℂ v₀ v₀ = 1 := hsimple.isEigenstateAt.inner_self_eq_one
  have hspan : u = inner ℂ v₀ u • v₀ := by
    have hdiff_eig : A (u - inner ℂ v₀ u • v₀) = (lam₀ : ℂ) • (u - inner ℂ v₀ u • v₀) := by
      rw [map_sub, map_smul, hu_eig.apply_eq, hsimple.isEigenstateAt.apply_eq, smul_sub, smul_comm]
    have hdiff_orth : inner ℂ v₀ (u - inner ℂ v₀ u • v₀) = 0 := by
      rw [inner_sub_right, inner_smul_right, hv0_inner, mul_one, sub_self]
    exact sub_eq_zero.mp (hsimple.eq_zero_of_eigen_of_inner_zero hdiff_eig hdiff_orth)
  have hnorm1 : ‖inner ℂ v₀ u‖ = 1 := by
    have := congrArg norm hspan
    rw [hu_eig.norm_eq_one, norm_smul, hsimple.isEigenstateAt.norm_eq_one, mul_one] at this
    exact this.symm
  have hre1 : Complex.re (inner ℂ v₀ u) = 1 := by
    have h1 : Complex.re (inner ℂ v₀ u) ^ 2 = 1 := by
      have hnsq := Complex.normSq_eq_norm_sq (inner ℂ v₀ u)
      rw [Complex.normSq_apply, hg.1, mul_zero, add_zero, hnorm1, one_pow, ← sq] at hnsq
      exact hnsq
    nlinarith [hg.2]
  have hinner1 : inner ℂ v₀ u = 1 := Complex.ext hre1 hg.1
  rw [hspan, hinner1, one_smul]

variable {E ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Core inductive engine for Lemma 2: if two `C^m` self-adjoint Hamiltonians `H` and `H_tilde`
have matching derivatives up to order `m` at `R₀`, and `(ψ₀, E₀)` / `(φ, E_tilde)` are `C^m`
normalized eigenstate branches meeting at a simple eigenstate `(v₀, lam₀)` at `R₀` under the
canonical real-overlap gauge `Im ⟪v₀, ψ₀ R⟫ = 0` and `Im ⟪v₀, φ R⟫ = 0` near `R₀`, then all
derivatives of `ψ₀` and `φ` (and of `E₀` and `E_tilde`) agree up to order `m` at `R₀`. -/
theorem eigenstate_deriv_eq_of_hamiltonian_deriv_eq_real_overlap [CompleteSpace ℋ]
    {H H_tilde : E → ℋ →L[ℂ] ℋ} {ψ₀ φ : E → ℋ} {E₀ E_tilde : E → ℝ} {R₀ : E} {m : ℕ}
    (hH : ContDiffAt ℝ m H R₀) (hHt : ContDiffAt ℝ m H_tilde R₀)
    (hψ₀ : ContDiffAt ℝ m ψ₀ R₀) (hφ : ContDiffAt ℝ m φ R₀)
    (hE₀ : ContDiffAt ℝ m E₀ R₀) (hEt : ContDiffAt ℝ m E_tilde R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (hmatchH : ∀ k ≤ m, iteratedFDeriv ℝ k H R₀ = iteratedFDeriv ℝ k H_tilde R₀)
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H_tilde R) (φ R) (E_tilde R))
    (hφ0 : φ R₀ = ψ₀ R₀) (hEt0 : E_tilde R₀ = E₀ R₀)
    (hgauge₀ : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (ψ₀ R)) = 0)
    (hgauget : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (φ R)) = 0) :
    ∀ k ≤ m, iteratedFDeriv ℝ k ψ₀ R₀ = iteratedFDeriv ℝ k φ R₀ ∧
      iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_tilde R₀ := by
  set v₀ : ℋ := ψ₀ R₀
  set lam₀ : ℝ := E₀ R₀
  have hH0 : H_tilde R₀ = H R₀ := by
    have := congrArg (fun M ↦ M Fin.elim0) (hmatchH 0 (Nat.zero_le m))
    simpa [iteratedFDeriv_zero_apply] using this.symm
  have hmatchH_along : ∀ us : List E, us.length ≤ m →
      TauCeti.iteratedFDerivAlong ℝ us H R₀ = TauCeti.iteratedFDerivAlong ℝ us H_tilde R₀ := by
    intro us hus
    have hlist : us = List.ofFn us.get := (List.ofFn_get us).symm
    rw [hlist,
      iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hH.of_le (by exact_mod_cast hus)),
      iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hHt.of_le (by exact_mod_cast hus)),
      hmatchH us.length hus]
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · constructor
      · ext x; rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, hφ0]
      · ext x; rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, hEt0]
    · have hk_le : k' + 1 ≤ m := hk
      have ih_along : ∀ us : List E, us.length < k' + 1 →
          TauCeti.iteratedFDerivAlong ℝ us ψ₀ R₀ = TauCeti.iteratedFDerivAlong ℝ us φ R₀ ∧
          TauCeti.iteratedFDerivAlong ℝ us E₀ R₀ = TauCeti.iteratedFDerivAlong ℝ us E_tilde R₀ := by
        intro us hus
        have hus_le : us.length ≤ m := le_trans hus.le hk_le
        have hlist : us = List.ofFn us.get := (List.ofFn_get us).symm
        have hprev := ih us.length hus hus_le
        constructor
        · rw [hlist,
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ₀.of_le (by exact_mod_cast hus_le)),
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hφ.of_le (by exact_mod_cast hus_le)),
            hprev.1]
        · rw [hlist,
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hE₀.of_le (by exact_mod_cast hus_le)),
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hEt.of_le (by exact_mod_cast hus_le)),
            hprev.2]
      have hpoint : ∀ u : Fin (k' + 1) → E,
          TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) ψ₀ R₀ =
            TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) φ R₀ ∧
          TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) E₀ R₀ =
            TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) E_tilde R₀ := by
        intro u
        let vs : List E := List.ofFn u
        have hvs_len : vs.length = k' + 1 := List.length_ofFn
        have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvs_len; simp at hvs_len
        have hvs_le : vs.length ≤ m := hvs_len ▸ hk_le
        set dψ : ℋ := TauCeti.iteratedFDerivAlong ℝ vs ψ₀ R₀ -
          TauCeti.iteratedFDerivAlong ℝ vs φ R₀
        set dE : ℝ := TauCeti.iteratedFDerivAlong ℝ vs E₀ R₀ -
          TauCeti.iteratedFDerivAlong ℝ vs E_tilde R₀
        -- Step 1: differentiate `H ψ₀ = E₀ • ψ₀` and `H_tilde φ = E_tilde • φ` and subtract.
        have heq₀_ev : (fun R ↦ H R (ψ₀ R)) =ᶠ[𝓝 R₀] fun R ↦ (E₀ R : ℂ) • ψ₀ R :=
          heig₀.mono fun R hR ↦ hR.apply_eq
        have heqt_ev : (fun R ↦ H_tilde R (φ R)) =ᶠ[𝓝 R₀] fun R ↦ (E_tilde R : ℂ) • φ R :=
          heigt.mono fun R hR ↦ hR.apply_eq
        have heq₀ : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ H R (ψ₀ R)) R₀ =
            TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ (E₀ R : ℂ) • ψ₀ R) R₀ :=
          (heq₀_ev.iteratedFDerivAlong vs).eq_of_nhds
        have heqt : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ H_tilde R (φ R)) R₀ =
            TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ (E_tilde R : ℂ) • φ R) R₀ :=
          (heqt_ev.iteratedFDerivAlong vs).eq_of_nhds
        rw [iteratedFDerivAlong_clm_apply_split hvs_ne (hH.of_le (by exact_mod_cast hvs_le))
            (hψ₀.of_le (by exact_mod_cast hvs_le)),
          iteratedFDerivAlong_real_smul_split hvs_ne (hE₀.of_le (by exact_mod_cast hvs_le))
            (hψ₀.of_le (by exact_mod_cast hvs_le))] at heq₀
        rw [iteratedFDerivAlong_clm_apply_split hvs_ne (hHt.of_le (by exact_mod_cast hvs_le))
            (hφ.of_le (by exact_mod_cast hvs_le)),
          iteratedFDerivAlong_real_smul_split hvs_ne (hEt.of_le (by exact_mod_cast hvs_le))
            (hφ.of_le (by exact_mod_cast hvs_le))] at heqt
        have hsumH_eq :
            ((properSublistSplits vs).map fun p ↦
              TauCeti.iteratedFDerivAlong ℝ p.1 H R₀
                (TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀)).sum =
            ((properSublistSplits vs).map fun p ↦
              TauCeti.iteratedFDerivAlong ℝ p.1 H_tilde R₀
                (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum := by
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hplen := properSublistSplits_length hp
          rw [hmatchH_along p.1 (le_trans hplen.2.1.le hvs_le),
            (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
        have hsumE_eq :
            ((properSublistSplits vs).map fun p ↦
              ((TauCeti.iteratedFDerivAlong ℝ p.1 E₀ R₀ : ℝ) : ℂ) •
                TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀).sum =
            ((properSublistSplits vs).map fun p ↦
              ((TauCeti.iteratedFDerivAlong ℝ p.1 E_tilde R₀ : ℝ) : ℂ) •
                TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀).sum := by
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hplen := properSublistSplits_length hp
          rw [(ih_along p.1 (hvs_len ▸ hplen.2.1)).2, (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
        have hlin_eq : H R₀ dψ - (lam₀ : ℂ) • dψ = (dE : ℂ) • v₀ := by
          rw [hH0, hφ0, hEt0, ← hmatchH_along vs hvs_le, ← hsumH_eq, ← hsumE_eq] at heqt
          simpa only [dψ, dE, map_sub, smul_sub, Complex.ofReal_sub, sub_smul] using
            abel_cancel_diff heq₀ heqt
        -- Step 2: take inner product with `v₀` to get `dE = 0` and `H R₀ dψ = lam₀ • dψ`.
        have hdE0 : dE = 0 := by
          have h1 := congrArg (fun z ↦ inner ℂ v₀ z) hlin_eq
          have hsymm : (H R₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hHsa.isSymmetric
          have hHv : inner ℂ v₀ (H R₀ dψ) = (lam₀ : ℂ) * inner ℂ v₀ dψ := by
            have hmove : inner ℂ (H R₀ v₀) dψ = inner ℂ v₀ (H R₀ dψ) := hsymm v₀ dψ
            rw [← hmove, hsimple.isEigenstateAt.apply_eq, inner_smul_left, Complex.conj_ofReal]
          simp only [inner_sub_right, inner_smul_right, hHv, sub_self,
            hsimple.isEigenstateAt.inner_self_eq_one, mul_one] at h1
          exact Complex.ofReal_injective h1.symm
        have hHdψ : H R₀ dψ = (lam₀ : ℂ) • dψ := by
          rw [hdE0, Complex.ofReal_zero, zero_smul] at hlin_eq
          exact sub_eq_zero.mp hlin_eq
        -- Step 3: determine `Re ⟪v₀, dψ⟫ = 0` from normalization and `Im ⟪v₀, dψ⟫ = 0` from gauge.
        have hre_orth : Complex.re (inner ℂ v₀ dψ) = 0 := by
          have hconst₀ : (fun R ↦ inner ℂ (ψ₀ R) (ψ₀ R)) =ᶠ[𝓝 R₀] fun _ ↦ (1 : ℂ) :=
            heig₀.mono fun R hR ↦ hR.inner_self_eq_one
          have hconstt : (fun R ↦ inner ℂ (φ R) (φ R)) =ᶠ[𝓝 R₀] fun _ ↦ (1 : ℂ) :=
            heigt.mono fun R hR ↦ hR.inner_self_eq_one
          have hzero₀ :
              TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ inner ℂ (ψ₀ R) (ψ₀ R)) R₀ = 0 := by
            rw [(hconst₀.iteratedFDerivAlong vs).eq_of_nhds]
            exact iteratedFDerivAlong_const_eq_zero hvs_ne (1 : ℂ) R₀
          have hzerot :
              TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ inner ℂ (φ R) (φ R)) R₀ = 0 := by
            rw [(hconstt.iteratedFDerivAlong vs).eq_of_nhds]
            exact iteratedFDerivAlong_const_eq_zero hvs_ne (1 : ℂ) R₀
          rw [iteratedFDerivAlong_inner_split hvs_ne
            (hψ₀.of_le (by exact_mod_cast hvs_le)) (hψ₀.of_le (by exact_mod_cast hvs_le))] at hzero₀
          rw [iteratedFDerivAlong_inner_split hvs_ne
            (hφ.of_le (by exact_mod_cast hvs_le)) (hφ.of_le (by exact_mod_cast hvs_le)),
            hφ0] at hzerot
          have hsum_norm :
              ((properSublistSplits vs).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀)).sum =
              ((properSublistSplits vs).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum := by
            congr 1
            refine List.map_congr_left fun p hp ↦ ?_
            have hplen := properSublistSplits_length hp
            rw [(ih_along p.1 (hvs_len ▸ hplen.2.1)).1, (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
          rw [← hsum_norm] at hzerot
          have hdiff_norm : inner ℂ dψ v₀ + inner ℂ v₀ dψ = 0 := by
            simp only [dψ, inner_sub_left, inner_sub_right]
            linear_combination hzero₀ - hzerot
          have hre := congrArg Complex.re hdiff_norm
          have hconj : Complex.re (inner ℂ dψ v₀) = Complex.re (inner ℂ v₀ dψ) := by
            rw [← inner_conj_symm v₀ dψ, Complex.conj_re]
          simp only [Complex.add_re, Complex.zero_re, hconj] at hre
          linarith
        have him_orth : Complex.im (inner ℂ v₀ dψ) = 0 := by
          let Lim : ℋ →L[ℝ] ℝ := Complex.imCLM.comp ((innerSL ℂ v₀).restrictScalars ℝ)
          have h0_ψ : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ Lim (ψ₀ R)) R₀ = 0 := by
            have hconst : (fun R ↦ Lim (ψ₀ R)) =ᶠ[𝓝 R₀] 0 := hgauge₀
            rw [(hconst.iteratedFDerivAlong vs).eq_of_nhds, TauCeti.iteratedFDerivAlong_zero]
            rfl
          have h0_φ : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ Lim (φ R)) R₀ = 0 := by
            have hconst : (fun R ↦ Lim (φ R)) =ᶠ[𝓝 R₀] 0 := hgauget
            rw [(hconst.iteratedFDerivAlong vs).eq_of_nhds, TauCeti.iteratedFDerivAlong_zero]
            rfl
          rw [iteratedFDerivAlong_clm_comp_left Lim vs
            (hψ₀.of_le (by exact_mod_cast hvs_le))] at h0_ψ
          rw [iteratedFDerivAlong_clm_comp_left Lim vs
            (hφ.of_le (by exact_mod_cast hvs_le))] at h0_φ
          have hsub : Lim dψ = 0 := by
            simp only [dψ, map_sub, h0_ψ, h0_φ, sub_self]
          exact hsub
        have horth : inner ℂ v₀ dψ = 0 := Complex.ext hre_orth him_orth
        have hdψ0 : dψ = 0 := hsimple.eq_zero_of_eigen_of_inner_zero hHdψ horth
        exact ⟨sub_eq_zero.mp hdψ0, sub_eq_zero.mp hdE0⟩
      constructor
      · ext u
        rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ₀.of_le (by exact_mod_cast hk_le)),
          ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hφ.of_le (by exact_mod_cast hk_le))]
        exact (hpoint u).1
      · ext u
        rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hE₀.of_le (by exact_mod_cast hk_le)),
          ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hEt.of_le (by exact_mod_cast hk_le))]
        exact (hpoint u).2

/-- **Lemma 2 (`main.tex:490-520`), real-overlap gauge**:
let `|φ(R)⟩` be a smooth normalized eigenstate of the `(n - 1)`-th Taylor Hamiltonian `H_{n-1}(R)`
meeting the simple eigenstate `|ψ₀(R₀)⟩` of `H(R₀)` at `R₀` in the canonical real-overlap gauge
`Im ⟪ψ₀(R₀), ψ₀(R)⟫ = 0` and `Im ⟪ψ₀(R₀), φ(R)⟫ = 0` near `R₀`. Then all derivatives of `|ψ₀⟩`
and `|φ⟩` (as well as their eigenvalues) agree to order `n - 1` at `R₀`. -/
theorem lemma_2_real_overlap_gauge [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ}
    {ψ₀ φ : E → ℋ} {E₀ E_taylor : E → ℝ} {R₀ : E} {n : ℕ}
    (hH : ContDiffAt ℝ (n - 1 : ℕ) H R₀)
    (hψ₀ : ContDiffAt ℝ (n - 1 : ℕ) ψ₀ R₀) (hφ : ContDiffAt ℝ (n - 1 : ℕ) φ R₀)
    (hE₀ : ContDiffAt ℝ (n - 1 : ℕ) E₀ R₀) (hEt : ContDiffAt ℝ (n - 1 : ℕ) E_taylor R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ R) (E_taylor R))
    (hφ0 : φ R₀ = ψ₀ R₀) (hEt0 : E_taylor R₀ = E₀ R₀)
    (hgauge₀ : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (ψ₀ R)) = 0)
    (hgauget : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (φ R)) = 0) :
    ∀ k ≤ n - 1, iteratedFDeriv ℝ k ψ₀ R₀ = iteratedFDeriv ℝ k φ R₀ ∧
      iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_taylor R₀ :=
  eigenstate_deriv_eq_of_hamiltonian_deriv_eq_real_overlap hH
    ((contDiff_taylorHamiltonian H R₀ (n - 1)).contDiffAt.of_le (by simp))
    hψ₀ hφ hE₀ hEt hHsa hsimple
    (fun k hk ↦ (iteratedFDeriv_taylorHamiltonian_eq hH hk).symm)
    heig₀ heigt hφ0 hEt0 hgauge₀ hgauget

/-- **Lemma 2 (`main.tex:490-520`), parallel-transport gauge**:
under the paper's parallel-transport gauge `Im ⟪ψ₀(R), ∂_w ψ₀(R)⟫ = 0` and
`Im ⟪φ(R), ∂_w φ(R)⟫ = 0` near `R₀` (automatic for real Hamiltonians/eigenvectors and for 1D
parameter spaces), all derivatives of `|ψ₀⟩` and `|φ⟩` (and of their eigenvalues) agree to order
`n - 1` at `R₀`. -/
theorem lemma_2_parallel_transport_gauge [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ}
    {ψ₀ φ : E → ℋ} {E₀ E_taylor : E → ℝ} {R₀ : E} {n : ℕ}
    (hH : ContDiffAt ℝ (n - 1 : ℕ) H R₀)
    (hψ₀ : ContDiffAt ℝ (n - 1 : ℕ) ψ₀ R₀) (hφ : ContDiffAt ℝ (n - 1 : ℕ) φ R₀)
    (hE₀ : ContDiffAt ℝ (n - 1 : ℕ) E₀ R₀) (hEt : ContDiffAt ℝ (n - 1 : ℕ) E_taylor R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ R) (E_taylor R))
    (hφ0 : φ R₀ = ψ₀ R₀) (hEt0 : E_taylor R₀ = E₀ R₀)
    (hpt₀ : ∀ w : E, ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R) (fderiv ℝ ψ₀ R w)) = 0)
    (hptt : ∀ w : E, ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (φ R) (fderiv ℝ φ R w)) = 0) :
    ∀ k ≤ n - 1, iteratedFDeriv ℝ k ψ₀ R₀ = iteratedFDeriv ℝ k φ R₀ ∧
      iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_taylor R₀ := by
  set m : ℕ := n - 1
  set H_tilde := taylorHamiltonian H R₀ m
  set v₀ : ℋ := ψ₀ R₀
  set lam₀ : ℝ := E₀ R₀
  have hHt : ContDiffAt ℝ m H_tilde R₀ :=
    (contDiff_taylorHamiltonian H R₀ m).contDiffAt.of_le (by simp)
  have hH0 : H_tilde R₀ = H R₀ := taylorHamiltonian_self H R₀ m
  have hmatchH_along : ∀ us : List E, us.length ≤ m →
      TauCeti.iteratedFDerivAlong ℝ us H R₀ = TauCeti.iteratedFDerivAlong ℝ us H_tilde R₀ :=
    fun us hus ↦ (iteratedFDerivAlong_taylorHamiltonian_eq hH us hus).symm
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · constructor
      · ext x; rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, hφ0]
      · ext x; rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, hEt0]
    · have hk_le : k' + 1 ≤ m := hk
      have ih_along : ∀ us : List E, us.length < k' + 1 →
          TauCeti.iteratedFDerivAlong ℝ us ψ₀ R₀ = TauCeti.iteratedFDerivAlong ℝ us φ R₀ ∧
          TauCeti.iteratedFDerivAlong ℝ us E₀ R₀ =
            TauCeti.iteratedFDerivAlong ℝ us E_taylor R₀ := by
        intro us hus
        have hus_le : us.length ≤ m := le_trans hus.le hk_le
        have hlist : us = List.ofFn us.get := (List.ofFn_get us).symm
        have hprev := ih us.length hus hus_le
        constructor
        · rw [hlist,
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ₀.of_le (by exact_mod_cast hus_le)),
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hφ.of_le (by exact_mod_cast hus_le)),
            hprev.1]
        · rw [hlist,
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hE₀.of_le (by exact_mod_cast hus_le)),
            iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hEt.of_le (by exact_mod_cast hus_le)),
            hprev.2]
      have hpoint : ∀ u : Fin (k' + 1) → E,
          TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) ψ₀ R₀ =
            TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) φ R₀ ∧
          TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) E₀ R₀ =
            TauCeti.iteratedFDerivAlong ℝ (List.ofFn u) E_taylor R₀ := by
        intro u
        let vs : List E := List.ofFn u
        have hvs_len : vs.length = k' + 1 := List.length_ofFn
        have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvs_len; simp at hvs_len
        have hvs_le : vs.length ≤ m := hvs_len ▸ hk_le
        set dψ : ℋ := TauCeti.iteratedFDerivAlong ℝ vs ψ₀ R₀ -
          TauCeti.iteratedFDerivAlong ℝ vs φ R₀
        set dE : ℝ := TauCeti.iteratedFDerivAlong ℝ vs E₀ R₀ -
          TauCeti.iteratedFDerivAlong ℝ vs E_taylor R₀
        have heq₀_ev : (fun R ↦ H R (ψ₀ R)) =ᶠ[𝓝 R₀] fun R ↦ (E₀ R : ℂ) • ψ₀ R :=
          heig₀.mono fun R hR ↦ hR.apply_eq
        have heqt_ev : (fun R ↦ H_tilde R (φ R)) =ᶠ[𝓝 R₀] fun R ↦ (E_taylor R : ℂ) • φ R :=
          heigt.mono fun R hR ↦ hR.apply_eq
        have heq₀ : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ H R (ψ₀ R)) R₀ =
            TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ (E₀ R : ℂ) • ψ₀ R) R₀ :=
          (heq₀_ev.iteratedFDerivAlong vs).eq_of_nhds
        have heqt : TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ H_tilde R (φ R)) R₀ =
            TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ (E_taylor R : ℂ) • φ R) R₀ :=
          (heqt_ev.iteratedFDerivAlong vs).eq_of_nhds
        rw [iteratedFDerivAlong_clm_apply_split hvs_ne (hH.of_le (by exact_mod_cast hvs_le))
            (hψ₀.of_le (by exact_mod_cast hvs_le)),
          iteratedFDerivAlong_real_smul_split hvs_ne (hE₀.of_le (by exact_mod_cast hvs_le))
            (hψ₀.of_le (by exact_mod_cast hvs_le))] at heq₀
        rw [iteratedFDerivAlong_clm_apply_split hvs_ne (hHt.of_le (by exact_mod_cast hvs_le))
            (hφ.of_le (by exact_mod_cast hvs_le)),
          iteratedFDerivAlong_real_smul_split hvs_ne (hEt.of_le (by exact_mod_cast hvs_le))
            (hφ.of_le (by exact_mod_cast hvs_le))] at heqt
        have hsumH_eq :
            ((properSublistSplits vs).map fun p ↦
              TauCeti.iteratedFDerivAlong ℝ p.1 H R₀
                (TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀)).sum =
            ((properSublistSplits vs).map fun p ↦
              TauCeti.iteratedFDerivAlong ℝ p.1 H_tilde R₀
                (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum := by
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hplen := properSublistSplits_length hp
          rw [hmatchH_along p.1 (le_trans hplen.2.1.le hvs_le),
            (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
        have hsumE_eq :
            ((properSublistSplits vs).map fun p ↦
              ((TauCeti.iteratedFDerivAlong ℝ p.1 E₀ R₀ : ℝ) : ℂ) •
                TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀).sum =
            ((properSublistSplits vs).map fun p ↦
              ((TauCeti.iteratedFDerivAlong ℝ p.1 E_taylor R₀ : ℝ) : ℂ) •
                TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀).sum := by
          congr 1
          refine List.map_congr_left fun p hp ↦ ?_
          have hplen := properSublistSplits_length hp
          rw [(ih_along p.1 (hvs_len ▸ hplen.2.1)).2, (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
        have hlin_eq : H R₀ dψ - (lam₀ : ℂ) • dψ = (dE : ℂ) • v₀ := by
          rw [hH0, hφ0, hEt0, ← hmatchH_along vs hvs_le, ← hsumH_eq, ← hsumE_eq] at heqt
          simpa only [dψ, dE, map_sub, smul_sub, Complex.ofReal_sub, sub_smul] using
            abel_cancel_diff heq₀ heqt
        have hdE0 : dE = 0 := by
          have h1 := congrArg (fun z ↦ inner ℂ v₀ z) hlin_eq
          have hsymm : (H R₀ : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hHsa.isSymmetric
          have hHv : inner ℂ v₀ (H R₀ dψ) = (lam₀ : ℂ) * inner ℂ v₀ dψ := by
            have hmove : inner ℂ (H R₀ v₀) dψ = inner ℂ v₀ (H R₀ dψ) := hsymm v₀ dψ
            rw [← hmove, hsimple.isEigenstateAt.apply_eq, inner_smul_left, Complex.conj_ofReal]
          simp only [inner_sub_right, inner_smul_right, hHv, sub_self,
            hsimple.isEigenstateAt.inner_self_eq_one, mul_one] at h1
          exact Complex.ofReal_injective h1.symm
        have hHdψ : H R₀ dψ = (lam₀ : ℂ) • dψ := by
          rw [hdE0, Complex.ofReal_zero, zero_smul] at hlin_eq
          exact sub_eq_zero.mp hlin_eq
        have hre_orth : Complex.re (inner ℂ v₀ dψ) = 0 := by
          have hconst₀ : (fun R ↦ inner ℂ (ψ₀ R) (ψ₀ R)) =ᶠ[𝓝 R₀] fun _ ↦ (1 : ℂ) :=
            heig₀.mono fun R hR ↦ hR.inner_self_eq_one
          have hconstt : (fun R ↦ inner ℂ (φ R) (φ R)) =ᶠ[𝓝 R₀] fun _ ↦ (1 : ℂ) :=
            heigt.mono fun R hR ↦ hR.inner_self_eq_one
          have hzero₀ :
              TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ inner ℂ (ψ₀ R) (ψ₀ R)) R₀ = 0 := by
            rw [(hconst₀.iteratedFDerivAlong vs).eq_of_nhds]
            exact iteratedFDerivAlong_const_eq_zero hvs_ne (1 : ℂ) R₀
          have hzerot :
              TauCeti.iteratedFDerivAlong ℝ vs (fun R ↦ inner ℂ (φ R) (φ R)) R₀ = 0 := by
            rw [(hconstt.iteratedFDerivAlong vs).eq_of_nhds]
            exact iteratedFDerivAlong_const_eq_zero hvs_ne (1 : ℂ) R₀
          rw [iteratedFDerivAlong_inner_split hvs_ne
            (hψ₀.of_le (by exact_mod_cast hvs_le)) (hψ₀.of_le (by exact_mod_cast hvs_le))] at hzero₀
          rw [iteratedFDerivAlong_inner_split hvs_ne
            (hφ.of_le (by exact_mod_cast hvs_le)) (hφ.of_le (by exact_mod_cast hvs_le)),
            hφ0] at hzerot
          have hsum_norm :
              ((properSublistSplits vs).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ p.2 ψ₀ R₀)).sum =
              ((properSublistSplits vs).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ p.2 φ R₀)).sum := by
            congr 1
            refine List.map_congr_left fun p hp ↦ ?_
            have hplen := properSublistSplits_length hp
            rw [(ih_along p.1 (hvs_len ▸ hplen.2.1)).1, (ih_along p.2 (hvs_len ▸ hplen.2.2.2)).1]
          rw [← hsum_norm] at hzerot
          have hdiff_norm : inner ℂ dψ v₀ + inner ℂ v₀ dψ = 0 := by
            simp only [dψ, inner_sub_left, inner_sub_right]
            linear_combination hzero₀ - hzerot
          have hre := congrArg Complex.re hdiff_norm
          have hconj : Complex.re (inner ℂ dψ v₀) = Complex.re (inner ℂ v₀ dψ) := by
            rw [← inner_conj_symm v₀ dψ, Complex.conj_re]
          simp only [Complex.add_re, Complex.zero_re, hconj] at hre
          linarith
        -- Differentiate `Im ⟪ψ₀ R, D_w ψ₀ R⟫ = 0` along the remaining `k'` directions.
        have him_orth : Complex.im (inner ℂ v₀ dψ) = 0 := by
          let w : E := u (Fin.last k')
          let ws : List E := List.ofFn fun i : Fin k' ↦ u i.castSucc
          have hws_len : ws.length = k' := List.length_ofFn
          have hvs_eq : vs = ws ++ [w] := by
            refine List.ext_getElem (by simp only [vs, ws, List.length_ofFn, List.length_append,
              List.length_singleton]) fun i hi₁ hi₂ ↦ ?_
            dsimp only [vs, ws, w]
            by_cases hi : i < k'
            · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hi),
                List.getElem_ofFn, List.getElem_ofFn]
              rfl
            · have heq : i = k' := by rw [List.length_ofFn] at hi₁; omega
              subst heq
              rw [List.getElem_append_right (by rw [List.length_ofFn]),
                List.getElem_ofFn]
              simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
              rfl
          have hψ_w_cd : ContDiffAt ℝ (k' : ℕ) (TauCeti.iteratedFDerivAlong ℝ [w] ψ₀) R₀ :=
            contDiffAt_iteratedFDerivAlong hψ₀ [w] (by
              simp only [List.length_singleton, Nat.cast_one]
              exact_mod_cast hk_le)
          have hφ_w_cd : ContDiffAt ℝ (k' : ℕ) (TauCeti.iteratedFDerivAlong ℝ [w] φ) R₀ :=
            contDiffAt_iteratedFDerivAlong hφ [w] (by
              simp only [List.length_singleton, Nat.cast_one]
              exact_mod_cast hk_le)
          have h0_ψ : TauCeti.iteratedFDerivAlong ℝ ws
              (fun R ↦ Complex.imCLM (inner ℂ (ψ₀ R) (TauCeti.iteratedFDerivAlong ℝ [w] ψ₀ R))) R₀ =
                0 := by
            have hconst :
                (fun R ↦ Complex.imCLM
                  (inner ℂ (ψ₀ R) (TauCeti.iteratedFDerivAlong ℝ [w] ψ₀ R)))
                =ᶠ[𝓝 R₀] 0 :=
              (hpt₀ w).mono fun R hR ↦ by simpa [TauCeti.iteratedFDerivAlong_cons_apply] using hR
            rw [(hconst.iteratedFDerivAlong ws).eq_of_nhds, TauCeti.iteratedFDerivAlong_zero]
            rfl
          have h0_φ : TauCeti.iteratedFDerivAlong ℝ ws
              (fun R ↦ Complex.imCLM (inner ℂ (φ R) (TauCeti.iteratedFDerivAlong ℝ [w] φ R))) R₀ =
                0 := by
            have hconst :
                (fun R ↦ Complex.imCLM
                  (inner ℂ (φ R) (TauCeti.iteratedFDerivAlong ℝ [w] φ R)))
                =ᶠ[𝓝 R₀] 0 :=
              (hptt w).mono fun R hR ↦ by simpa [TauCeti.iteratedFDerivAlong_cons_apply] using hR
            rw [(hconst.iteratedFDerivAlong ws).eq_of_nhds, TauCeti.iteratedFDerivAlong_zero]
            rfl
          rw [iteratedFDerivAlong_clm_comp_left Complex.imCLM ws
              (contDiffAt_inner_complex (hψ₀.of_le (by exact_mod_cast (by omega : ws.length ≤ m)))
                (hws_len.symm ▸ hψ_w_cd)),
            iteratedFDerivAlong_inner ws
              (hψ₀.of_le (by exact_mod_cast (by omega : ws.length ≤ m)))
              (hws_len.symm ▸ hψ_w_cd)] at h0_ψ
          rw [iteratedFDerivAlong_clm_comp_left Complex.imCLM ws
              (contDiffAt_inner_complex (hφ.of_le (by exact_mod_cast (by omega : ws.length ≤ m)))
                (hws_len.symm ▸ hφ_w_cd)),
            iteratedFDerivAlong_inner ws
              (hφ.of_le (by exact_mod_cast (by omega : ws.length ≤ m)))
              (hws_len.symm ▸ hφ_w_cd)] at h0_φ
          -- Every term in `sublistSplits ws` except `([], ws)` uses derivatives of order `< k' +
          -- 1`.
          have hdiff_sum :
              ((sublistSplits ws).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) ψ₀ R₀)).sum -
              ((sublistSplits ws).map fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) φ R₀)).sum =
              inner ℂ v₀ dψ := by
            have hsub_list : ∀ L : List (List E × List E),
                (L.map fun p ↦
                  inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                    (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) ψ₀ R₀)).sum -
                (L.map fun p ↦
                  inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                    (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) φ R₀)).sum =
                (L.map fun p ↦
                  inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                    (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) ψ₀ R₀) -
                  inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                    (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) φ R₀)).sum := by
              intro L
              induction L with
              | nil => simp
              | cons a L ihL =>
                simp only [List.map_cons, List.sum_cons, ← ihL]
                abel
            rw [hsub_list]
            have hsingle : ∀ (L : List (List E × List E)) (f : List E × List E → ℂ),
                (∀ p ∈ L, p ≠ ([], ws) → f p = 0) →
                (L.filter (fun p ↦ p.1.isEmpty) = [([], ws)]) →
                (∀ p ∈ L, p.1.isEmpty → p = ([], ws)) →
                (L.map f).sum = f ([], ws) := by
              intro L f hzero hfilt _huniq
              have hrest : ((L.filter fun p ↦ !p.1.isEmpty).map f).sum = 0 := by
                have h0list : ∀ M : List (List E × List E), (∀ p ∈ M, f p = 0) →
                  (M.map f).sum = 0 := by
                  intro M hM
                  induction M with
                  | nil => simp
                  | cons a M ihM =>
                    simp [hM a (List.mem_cons_self ..),
                      ihM fun q hq ↦ hM q (List.mem_cons_of_mem a hq)]
                refine h0list _ fun p hp ↦ ?_
                rw [List.mem_filter] at hp
                refine hzero p hp.1 fun hEq ↦ ?_
                rw [hEq] at hp
                simp at hp
              have hsum_split : ∀ M : List (List E × List E), (M.map f).sum =
                  ((M.filter fun p ↦ p.1.isEmpty).map f).sum +
                    ((M.filter fun p ↦ !p.1.isEmpty).map f).sum := by
                intro M
                induction M with
                | nil => simp
                | cons a M ihM =>
                  cases ha : a.1.isEmpty
                  · rw [List.map_cons, List.sum_cons, List.filter_cons_of_neg (by simp [ha]),
                      List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.sum_cons, ihM]
                    abel
                  · rw [List.map_cons, List.sum_cons, List.filter_cons_of_pos (by simp [ha]),
                      List.filter_cons_of_neg (by simp [ha]), List.map_cons, List.sum_cons, ihM]
                    abel
              rw [hsum_split L, hfilt, hrest]
              simp
            have hfilt_ws : (sublistSplits ws).filter (fun p ↦ p.1.isEmpty) = [([], ws)] :=
              sublistSplits_filter_fst_empty ws
            have hmain := hsingle (sublistSplits ws) (fun p ↦
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 ψ₀ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) ψ₀ R₀) -
                inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ R₀)
                  (TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) φ R₀))
              (fun p hp hne ↦ by
                have hlen := sublistSplits_length hp
                have hp1_lt : p.1.length < k' + 1 := by omega
                have hp2_lt : (p.2 ++ [w]).length < k' + 1 := by
                  have hp1_pos : 1 ≤ p.1.length := by
                    by_contra h0p
                    have hp1_nil : p.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
                    have hmem : p ∈ (sublistSplits ws).filter (fun q ↦ q.1.isEmpty) :=
                      List.mem_filter.mpr ⟨hp, by simp [hp1_nil]⟩
                    rw [hfilt_ws, List.mem_singleton] at hmem
                    exact hne hmem
                  simp only [List.length_append, List.length_singleton]
                  omega
                rw [(ih_along p.1 hp1_lt).1, (ih_along (p.2 ++ [w]) hp2_lt).1, sub_self])
              hfilt_ws (fun p hp hemp ↦ by
                have hmem : p ∈ (sublistSplits ws).filter (fun q ↦ q.1.isEmpty) :=
                  List.mem_filter.mpr ⟨hp, hemp⟩
                rwa [hfilt_ws, List.mem_singleton] at hmem)
            rw [hmain]
            simp only [TauCeti.iteratedFDerivAlong_nil, hφ0, ← hvs_eq, dψ, inner_sub_right]
            rfl
          have hrewrite₀ : ∀ p : List E × List E,
              TauCeti.iteratedFDerivAlong ℝ p.2 (TauCeti.iteratedFDerivAlong ℝ [w] ψ₀) R₀ =
                TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) ψ₀ R₀ :=
            fun p ↦ by rw [← TauCeti.iteratedFDerivAlong_append]
          have hrewrite_φ : ∀ p : List E × List E,
              TauCeti.iteratedFDerivAlong ℝ p.2 (TauCeti.iteratedFDerivAlong ℝ [w] φ) R₀ =
                TauCeti.iteratedFDerivAlong ℝ (p.2 ++ [w]) φ R₀ :=
            fun p ↦ by rw [← TauCeti.iteratedFDerivAlong_append]
          simp only [hrewrite₀, Complex.imCLM_apply] at h0_ψ
          simp only [hrewrite_φ, Complex.imCLM_apply] at h0_φ
          rw [← hdiff_sum, Complex.sub_im, h0_ψ, h0_φ, sub_self]
        have horth : inner ℂ v₀ dψ = 0 := Complex.ext hre_orth him_orth
        have hdψ0 : dψ = 0 := hsimple.eq_zero_of_eigen_of_inner_zero hHdψ horth
        exact ⟨sub_eq_zero.mp hdψ0, sub_eq_zero.mp hdE0⟩
      constructor
      · ext u
        rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hψ₀.of_le (by exact_mod_cast hk_le)),
          ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hφ.of_le (by exact_mod_cast hk_le))]
        exact (hpoint u).1
      · ext u
        rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hE₀.of_le (by exact_mod_cast hk_le)),
          ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_at (hEt.of_le (by exact_mod_cast hk_le))]
        exact (hpoint u).2

/-- Gauge-fixing a smooth normalized state `ψ` into the canonical real-overlap gauge with respect
to a fixed unit vector `v₀` whenever `⟪v₀, ψ R₀⟫_ℂ ≠ 0`. -/
theorem exists_smooth_real_overlap_phase {ψ : E → ℋ} {v₀ : ℋ} {R₀ : E} {m : ℕ}
    (hψ : ContDiffAt ℝ m ψ R₀) (hne : inner ℂ v₀ (ψ R₀) ≠ 0) :
    ∃ c : E → ℂ,
      ContDiffAt ℝ m c R₀ ∧
      (∀ᶠ R in 𝓝 R₀, ‖c R‖ = 1) ∧
      (∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ v₀ (c R • ψ R)) = 0 ∧
        0 < Complex.re (inner ℂ v₀ (c R • ψ R))) ∧
      (inner ℂ v₀ (ψ R₀) = 1 → c R₀ = 1) := by
  let a : E → ℂ := fun R ↦ inner ℂ v₀ (ψ R)
  let norm_a : E → ℝ := fun R ↦ ‖a R‖
  let c : E → ℂ := fun R ↦ ((norm_a R)⁻¹ : ℝ) • starRingEnd ℂ (a R)
  have ha_cd : ContDiffAt ℝ m a R₀ :=
    ((innerSL ℂ v₀).restrictScalars ℝ).contDiff.contDiffAt.comp R₀ hψ
  have ha0 : a R₀ ≠ 0 := hne
  have hnorm_a_cd : ContDiffAt ℝ m norm_a R₀ := by
    have hsq : ContDiffAt ℝ m (fun R ↦ Complex.re (a R) ^ 2 + Complex.im (a R) ^ 2) R₀ :=
      ((Complex.reCLM.contDiff.contDiffAt.comp R₀ ha_cd).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp R₀ ha_cd).pow 2)
    have hsq_pos : Complex.re (a R₀) ^ 2 + Complex.im (a R₀) ^ 2 ≠ 0 := by
      have hnsq : Complex.normSq (a R₀) ≠ 0 := (Complex.normSq_pos.mpr ha0).ne'
      simpa [Complex.normSq_apply, sq] using hnsq
    have hsqrt : ContDiffAt ℝ m
        (fun R ↦ Real.sqrt (Complex.re (a R) ^ 2 + Complex.im (a R) ^ 2)) R₀ :=
      (ContDiffAt.sqrt contDiffAt_id hsq_pos).comp R₀ hsq
    refine hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun R ↦ ?_)
    dsimp only [norm_a]
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  have hc_cd : ContDiffAt ℝ m c R₀ := by
    have hinv : ContDiffAt ℝ m (fun R ↦ (norm_a R)⁻¹) R₀ :=
      hnorm_a_cd.inv (norm_ne_zero_iff.mpr ha0)
    have hconj : ContDiffAt ℝ m (fun R ↦ starRingEnd ℂ (a R)) R₀ :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp R₀ ha_cd
    exact hinv.smul hconj
  have ha_ne_near : ∀ᶠ R in 𝓝 R₀, a R ≠ 0 := ha_cd.continuousAt.eventually_ne ha0
  refine ⟨c, hc_cd, ?_, ?_, ?_⟩
  · filter_upwards [ha_ne_near] with R hR
    simp only [c, norm_a, norm_smul, norm_inv, norm_norm, Complex.norm_conj]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hR)
  · filter_upwards [ha_ne_near] with R hR
    have hprod : inner ℂ v₀ (c R • ψ R) = (‖a R‖ : ℂ) := by
      rw [inner_smul_right]
      change ((‖a R‖⁻¹ : ℝ) • starRingEnd ℂ (a R)) * a R = (‖a R‖ : ℂ)
      rw [Complex.real_smul, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      have hn : ‖a R‖ ≠ 0 := norm_ne_zero_iff.mpr hR
      congr 1
      field_simp
    rw [hprod, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, norm_pos_iff.mpr hR⟩
  · intro h1
    dsimp only [c, norm_a, a]
    rw [h1, norm_one, inv_one, map_one, one_smul]

/-- **Lemma 2 (`main.tex:490-520`), gauge-free eigenprojector and phase-alignment form**:
for ANY smooth normalized eigenstate branches `(ψ₀, E₀)` of `H` and `(φ, E_taylor)` of
`taylorHamiltonian H R₀ (n - 1)` representing the same simple eigenstate at `R₀` (with no phase
gauge assumption on `ψ₀` or `φ`),
1. their gauge-invariant eigenprojectors `rankOneProj (ψ₀ R)` and `rankOneProj (φ R)` agree to
   order `n - 1` at `R₀`,
2. their eigenvalues `E₀` and `E_taylor` agree to order `n - 1` at `R₀`, and
3. there exists a smooth unit-modulus phase `c : E → ℂ` near `R₀` such that `ψ₀` and
   `fun R ↦ c R • φ R` agree to order `n - 1` at `R₀`. -/
theorem lemma_2_eigenprojector [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ}
    {ψ₀ φ : E → ℋ} {E₀ E_taylor : E → ℝ} {R₀ : E} {n : ℕ}
    (hH : ContDiffAt ℝ (n - 1 : ℕ) H R₀)
    (hψ₀ : ContDiffAt ℝ (n - 1 : ℕ) ψ₀ R₀) (hφ : ContDiffAt ℝ (n - 1 : ℕ) φ R₀)
    (hE₀ : ContDiffAt ℝ (n - 1 : ℕ) E₀ R₀) (hEt : ContDiffAt ℝ (n - 1 : ℕ) E_taylor R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ R) (E_taylor R))
    (hEt0 : E_taylor R₀ = E₀ R₀) (hproj0 : rankOneProj (φ R₀) = rankOneProj (ψ₀ R₀)) :
    (∀ k ≤ n - 1, iteratedFDeriv ℝ k (fun R ↦ rankOneProj (ψ₀ R)) R₀ =
        iteratedFDeriv ℝ k (fun R ↦ rankOneProj (φ R)) R₀) ∧
      (∀ k ≤ n - 1, iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_taylor R₀) ∧
      ∃ c : E → ℂ, ContDiffAt ℝ (n - 1 : ℕ) c R₀ ∧ (∀ᶠ R in 𝓝 R₀, ‖c R‖ = 1) ∧
        ∀ k ≤ n - 1, iteratedFDeriv ℝ k ψ₀ R₀ = iteratedFDeriv ℝ k (fun R ↦ c R • φ R) R₀ := by
  set m : ℕ := n - 1
  set v₀ : ℋ := ψ₀ R₀
  have hv0_norm : ‖v₀‖ = 1 := hsimple.isEigenstateAt.norm_eq_one
  have hv0_inner : inner ℂ v₀ v₀ = 1 := hsimple.isEigenstateAt.inner_self_eq_one
  have hφ0_inner_ne : inner ℂ v₀ (φ R₀) ≠ 0 := by
    intro h0
    have happ := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T v₀) hproj0
    simp only [rankOneProj_apply, hv0_inner, one_smul] at happ
    have hconj : inner ℂ (φ R₀) v₀ = 0 := by rw [← inner_conj_symm, h0, map_zero]
    rw [hconj, zero_smul] at happ
    have hv0_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv0_norm]; norm_num)
    exact hv0_ne happ.symm
  obtain ⟨c₁, hc₁_cd, hc₁_norm, hc₁_gauge, hc₁_at0⟩ :=
    exists_smooth_real_overlap_phase hψ₀ (by rw [hv0_inner]; exact one_ne_zero)
  obtain ⟨c₂, hc₂_cd, hc₂_norm, hc₂_gauge, _⟩ :=
    exists_smooth_real_overlap_phase hφ hφ0_inner_ne
  let ψ₁ : E → ℋ := fun R ↦ c₁ R • ψ₀ R
  let φ₁ : E → ℋ := fun R ↦ c₂ R • φ R
  have hc₁0 : c₁ R₀ = 1 := hc₁_at0 hv0_inner
  have hψ₁0 : ψ₁ R₀ = v₀ := by simp [ψ₁, hc₁0, v₀]
  have hφ₁0 : φ₁ R₀ = v₀ := by
    have heig_φ0 : IsEigenstateAt (H R₀) (φ R₀) (E₀ R₀) := by
      have h := heigt.self_of_nhds
      rwa [taylorHamiltonian_self, hEt0] at h
    exact eq_of_simple_eigenstate_real_overlap hsimple
      (heig_φ0.smul_phase hc₂_norm.self_of_nhds) hc₂_gauge.self_of_nhds
  have hψ₁_cd_m : ContDiffAt ℝ m ψ₁ R₀ := hc₁_cd.smul hψ₀
  have hφ₁_cd_m : ContDiffAt ℝ m φ₁ R₀ := hc₂_cd.smul hφ
  have hmatch1 : ∀ k ≤ m, iteratedFDeriv ℝ k ψ₁ R₀ = iteratedFDeriv ℝ k φ₁ R₀ ∧
      iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_taylor R₀ := by
    refine lemma_2_real_overlap_gauge hH hψ₁_cd_m hφ₁_cd_m hE₀ hEt hHsa
      (by simpa [hψ₁0] using hsimple)
      (by filter_upwards [heig₀, hc₁_norm] with R hR hRc using hR.smul_phase hRc)
      (by filter_upwards [heigt, hc₂_norm] with R hR hRc using hR.smul_phase hRc)
      (by rw [hφ₁0, hψ₁0]) hEt0
      (by filter_upwards [hc₁_gauge] with R hR; simpa [hψ₁0] using hR.1)
      (by filter_upwards [hc₂_gauge] with R hR; simpa [hψ₁0] using hR.1)
  -- Transfer derivative equality to `rankOneProj` via phase invariance.
  have hproj_eq : ∀ k ≤ m,
      iteratedFDeriv ℝ k (fun R ↦ rankOneProj (ψ₀ R)) R₀ =
        iteratedFDeriv ℝ k (fun R ↦ rankOneProj (φ R)) R₀ := by
    intro k hk
    have h1 : (fun R ↦ rankOneProj (ψ₀ R)) =ᶠ[𝓝 R₀] fun R ↦ rankOneProj (ψ₁ R) :=
      hc₁_norm.mono fun R hRc ↦ (rankOneProj_smul_phase (ψ₀ R) hRc).symm
    have h2 : (fun R ↦ rankOneProj (φ R)) =ᶠ[𝓝 R₀] fun R ↦ rankOneProj (φ₁ R) :=
      hc₂_norm.mono fun R hRc ↦ (rankOneProj_smul_phase (φ R) hRc).symm
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds, (h2.iteratedFDeriv ℝ k).eq_of_nhds]
    have hψ₁_cd : ContDiffAt ℝ k ψ₁ R₀ := hψ₁_cd_m.of_le (by exact_mod_cast hk)
    have hφ₁_cd : ContDiffAt ℝ k φ₁ R₀ := hφ₁_cd_m.of_le (by exact_mod_cast hk)
    have hdiff_zero : ∀ j ≤ k,
        iteratedFDeriv ℝ j (fun R ↦ rankOneProj (ψ₁ R) - rankOneProj (φ₁ R)) R₀ = 0 := by
      -- `rankOneProj` is locally Lipschitz, so `‖P(ψ₁) - P(φ₁)‖ ≤ 2 ‖ψ₁ - φ₁‖ = o(‖R - R₀‖^k)`.
      have ho_state : (fun R ↦ ψ₁ R - φ₁ R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k := by
        refine isLittleO_of_iteratedFDeriv_eq_zero (hψ₁_cd.sub hφ₁_cd) fun j hj ↦ ?_
        change iteratedFDeriv ℝ j (ψ₁ - φ₁) R₀ = 0
        rw [iteratedFDeriv_sub_apply (hψ₁_cd.of_le (by exact_mod_cast hj))
          (hφ₁_cd.of_le (by exact_mod_cast hj)), (hmatch1 j (le_trans hj hk)).1, sub_self]
      have hlip : (fun R ↦ rankOneProj (ψ₁ R) - rankOneProj (φ₁ R)) =O[𝓝 R₀]
          fun R ↦ ψ₁ R - φ₁ R := by
        refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
        filter_upwards [heig₀, heigt, hc₁_norm, hc₂_norm] with R hR₀ hRt hRc₁ hRc₂
        have hn1 : ‖ψ₁ R‖ = 1 := (hR₀.smul_phase hRc₁).norm_eq_one
        have hn2 : ‖φ₁ R‖ = 1 := (hRt.smul_phase hRc₂).norm_eq_one
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have hsub_w : (rankOneProj (ψ₁ R) - rankOneProj (φ₁ R)) w =
            inner ℂ (ψ₁ R - φ₁ R) w • ψ₁ R + inner ℂ (φ₁ R) w • (ψ₁ R - φ₁ R) := by
          simp only [sub_apply, rankOneProj_apply, inner_sub_left, sub_smul, smul_sub]
          abel
        rw [hsub_w]
        calc ‖inner ℂ (ψ₁ R - φ₁ R) w • ψ₁ R + inner ℂ (φ₁ R) w • (ψ₁ R - φ₁ R)‖
            ≤ ‖inner ℂ (ψ₁ R - φ₁ R) w • ψ₁ R‖ + ‖inner ℂ (φ₁ R) w • (ψ₁ R - φ₁ R)‖ :=
              norm_add_le _ _
          _ = ‖inner ℂ (ψ₁ R - φ₁ R) w‖ * ‖ψ₁ R‖ + ‖inner ℂ (φ₁ R) w‖ * ‖ψ₁ R - φ₁ R‖ := by
              rw [norm_smul (inner ℂ (ψ₁ R - φ₁ R) w), norm_smul (inner ℂ (φ₁ R) w)]
          _ ≤ (‖ψ₁ R - φ₁ R‖ * ‖w‖) * 1 + (1 * ‖w‖) * ‖ψ₁ R - φ₁ R‖ := by
              rw [hn1]
              gcongr
              · exact norm_inner_le_norm _ _
              · exact (norm_inner_le_norm _ _).trans (by rw [hn2])
          _ = 2 * ‖ψ₁ R - φ₁ R‖ * ‖w‖ := by ring
      exact iteratedFDeriv_eq_zero_of_isLittleO
        ((contDiffAt_rankOneProj hψ₁_cd).sub (contDiffAt_rankOneProj hφ₁_cd))
        (hlip.trans_isLittleO ho_state)
    have hsub0 : iteratedFDeriv ℝ k
        ((fun R ↦ rankOneProj (ψ₁ R)) - (fun R ↦ rankOneProj (φ₁ R))) R₀ = 0 :=
      hdiff_zero k le_rfl
    rw [iteratedFDeriv_sub_apply (contDiffAt_rankOneProj hψ₁_cd) (contDiffAt_rankOneProj hφ₁_cd),
      sub_eq_zero] at hsub0
    exact hsub0
  -- Construct `c R = (c₁ R)⁻¹ * c₂ R` aligning `φ` directly to `ψ₀`.
  let c : E → ℂ := fun R ↦ (c₁ R)⁻¹ * c₂ R
  have hc_cd : ContDiffAt ℝ m c R₀ :=
    (hc₁_cd.inv (by rw [hc₁0]; exact one_ne_zero)).mul hc₂_cd
  have hc_norm : ∀ᶠ R in 𝓝 R₀, ‖c R‖ = 1 := by
    filter_upwards [hc₁_norm, hc₂_norm] with R h1 h2
    simp [c, h1, h2]
  have hc_match : ∀ k ≤ m,
      iteratedFDeriv ℝ k ψ₀ R₀ = iteratedFDeriv ℝ k (fun R ↦ c R • φ R) R₀ := by
    have hψ₀_eq : ψ₀ =ᶠ[𝓝 R₀] fun R ↦ (c₁ R)⁻¹ • ψ₁ R := by
      filter_upwards [hc₁_norm] with R h1
      have hne1 : c₁ R ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
      simp [ψ₁, smul_smul, inv_mul_cancel₀ hne1]
    have hcφ_eq : (fun R ↦ c R • φ R) = fun R ↦ (c₁ R)⁻¹ • φ₁ R := by
      funext R; simp [c, φ₁, smul_smul]
    have hinv_cd : ContDiffAt ℝ m (fun R ↦ (c₁ R)⁻¹) R₀ :=
      hc₁_cd.inv (by rw [hc₁0]; exact one_ne_zero)
    intro k hk
    rw [(hψ₀_eq.iteratedFDeriv ℝ k).eq_of_nhds, hcφ_eq]
    have ho_state : (fun R ↦ ψ₁ R - φ₁ R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k := by
      refine isLittleO_of_iteratedFDeriv_eq_zero
        ((hψ₁_cd_m.sub hφ₁_cd_m).of_le (by exact_mod_cast hk)) fun j hj ↦ ?_
      change iteratedFDeriv ℝ j (ψ₁ - φ₁) R₀ = 0
      rw [iteratedFDeriv_sub_apply (hψ₁_cd_m.of_le (by exact_mod_cast (le_trans hj hk)))
        (hφ₁_cd_m.of_le (by exact_mod_cast (le_trans hj hk))),
        (hmatch1 j (le_trans hj hk)).1, sub_self]
    have hscaled : (fun R ↦ (c₁ R)⁻¹ • ψ₁ R - (c₁ R)⁻¹ • φ₁ R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ k := by
      have hbound : (fun R ↦ (c₁ R)⁻¹ • ψ₁ R - (c₁ R)⁻¹ • φ₁ R) =O[𝓝 R₀]
          fun R ↦ ψ₁ R - φ₁ R := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [hc₁_norm] with R h1
        rw [← smul_sub, norm_smul, norm_inv, h1, inv_one, one_mul]
      exact hbound.trans_isLittleO ho_state
    have hsub0 : iteratedFDeriv ℝ k
        ((fun R ↦ (c₁ R)⁻¹ • ψ₁ R) - (fun R ↦ (c₁ R)⁻¹ • φ₁ R)) R₀ = 0 :=
      iteratedFDeriv_eq_zero_of_isLittleO
        (((hinv_cd.smul hψ₁_cd_m).sub (hinv_cd.smul hφ₁_cd_m)).of_le
          (by exact_mod_cast hk)) hscaled k le_rfl
    change iteratedFDeriv ℝ k ((fun R ↦ (c₁ R)⁻¹) • ψ₁ - (fun R ↦ (c₁ R)⁻¹) • φ₁) R₀ = 0 at hsub0
    rw [iteratedFDeriv_sub_apply ((hinv_cd.smul hψ₁_cd_m).of_le (by exact_mod_cast hk))
      ((hinv_cd.smul hφ₁_cd_m).of_le (by exact_mod_cast hk)), sub_eq_zero] at hsub0
    exact hsub0
  exact ⟨hproj_eq, fun k hk ↦ (hmatch1 k hk).2, ⟨c, hc_cd, hc_norm, hc_match⟩⟩

end Lemma2

section Theorem1

variable {E Θ ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- **Theorem 1 (`thm:a`, `main.tex:242-250,525-542`)**, general normed-space form following the
paper's exact 2-norm closeness proof (Lemma 2 + asymptotic flatness + Corollary 1):
let `H(R)` be a `C^n` (`n ≥ 1`) self-adjoint Hamiltonian family on a nontrivial parameter space `E`
with simple ground/eigenstate branch `(ψ₀, E₀)` and let `(φ₀, E_taylor)` be the matching-gauge
eigenstate branch of the `(n - 1)`-th Taylor approximation `H_{n-1}(R)`. If there exists `δ > 0`
such that a unitary circuit `U(θ)` can prepare `φ₀(R)` for all `0 < ‖R - R₀‖ < δ`, and
`ψ(R) = U(θ*(R))|0⟩` is the `C^n` normalized circuit-preparable state closest to `ψ₀(R)` in
2-norm on `0 < ‖R - R₀‖ < δ`, then all `p`-th order derivatives (`0 ≤ p ≤ n`) of `E₀` and
`E_tilde(R) = energyExpectation H ψ R` agree at `R₀`. -/
theorem theorem_1 [CompleteSpace ℋ] [Nontrivial E]
    {H : E → ℋ →L[ℂ] ℋ} {ψ₀ φ₀ : E → ℋ} {E₀ E_taylor : E → ℝ}
    {U : Θ → ℋ →L[ℂ] ℋ} {ket0 : ℋ} {θ_opt : E → Θ} {R₀ : E} {n : ℕ}
    (hn : 1 ≤ n)
    (hH : ContDiffAt ℝ n H R₀) (hψ₀ : ContDiffAt ℝ n ψ₀ R₀)
    (hφ₀ : ContDiffAt ℝ (n - 1 : ℕ) φ₀ R₀)
    (hE₀ : ContDiffAt ℝ (n - 1 : ℕ) E₀ R₀) (hEt : ContDiffAt ℝ (n - 1 : ℕ) E_taylor R₀)
    (hψ_cd : ContDiffAt ℝ n (fun R ↦ circuitState U ket0 (θ_opt R)) R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ₀ R) (E_taylor R))
    (hφ0 : φ₀ R₀ = ψ₀ R₀) (hEt0 : E_taylor R₀ = E₀ R₀)
    (hgauge₀ : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (ψ₀ R)) = 0)
    (hgauget : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (φ₀ R)) = 0)
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState U ket0 (θ_opt R)‖ = 1)
    (hprepare : ∃ δ > 0, ∀ R : E, 0 < ‖R - R₀‖ → ‖R - R₀‖ < δ →
      (∃ θ : Θ, circuitState U ket0 θ = φ₀ R) ∧
      (∀ θ : Θ, ‖circuitState U ket0 (θ_opt R) - ψ₀ R‖ ≤ ‖circuitState U ket0 θ - ψ₀ R‖))
    (vs : List E) (hvs_len : vs.length ≤ n) :
    TauCeti.iteratedFDerivAlong ℝ vs E₀ R₀ =
      TauCeti.iteratedFDerivAlong ℝ vs
        (energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))) R₀ := by
  let ψ : E → ℋ := fun R ↦ circuitState U ket0 (θ_opt R)
  have hE₀_eq : E₀ =ᶠ[𝓝 R₀] energyExpectation H ψ₀ :=
    heig₀.mono fun R hR ↦ hR.energyExpectation_eq.symm
  rw [(hE₀_eq.iteratedFDerivAlong vs).eq_of_nhds]
  -- Step 1: By Lemma 2, `φ₀` and `ψ₀` agree to order `n - 1` at `R₀`.
  have hlem2 := lemma_2_real_overlap_gauge
    (hH.of_le (by exact_mod_cast Nat.sub_le n 1))
    (hψ₀.of_le (by exact_mod_cast Nat.sub_le n 1)) hφ₀ hE₀ hEt
    hHsa hsimple heig₀ heigt hφ0 hEt0 hgauge₀ hgauget
  -- Step 2: By norm closeness on `0 < ‖R - R₀‖ < δ`, `ψ` and `ψ₀` agree to order `n - 1` at `R₀`.
  obtain ⟨δ, hδ, hprep⟩ := hprepare
  have hle : ∀ᶠ R in 𝓝[≠] R₀, ‖ψ R - ψ₀ R‖ ≤ ‖φ₀ R - ψ₀ R‖ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds R₀ hδ] with R hR hne
    have hpos : 0 < ‖R - R₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt : ‖R - R₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hR
    obtain ⟨⟨θ, hθ⟩, hmin⟩ := hprep R hpos hlt
    simpa only [ψ, hθ] using hmin θ
  have hmatch_ψ : ∀ p ≤ n - 1, iteratedFDeriv ℝ p ψ R₀ = iteratedFDeriv ℝ p ψ₀ R₀ :=
    iteratedFDeriv_eq_of_norm_sub_le_punctured
      (hψ₀.of_le (by exact_mod_cast Nat.sub_le n 1)) hφ₀
      (hψ_cd.of_le (by exact_mod_cast Nat.sub_le n 1))
      (fun p hp ↦ (hlem2 p hp).1.symm) hle
  -- Step 3: Apply Corollary 1 to obtain agreement of energy derivatives up to order `n`.
  exact (corollary_1 hn hH hψ_cd hψ₀ hHsa hsimple.isEigenstateAt hnorm_ψ
    (heig₀.mono fun R hR ↦ hR.norm_eq_one) hmatch_ψ vs hvs_len).symm

/-- **Theorem 1 (`thm:a`, `main.tex:242-250,525-542`)**, exact coordinate partial-derivative form
on `EuclideanSpace ℝ (Fin N)` (`N ≥ 1`):
for all `0 ≤ p ≤ n` and all coordinate choices `j : Fin p → Fin N`,
`∂^p E(R₀) / (∂R_{j_1} ⋯ ∂R_{j_p}) = ∂^p E_tilde(R₀) / (∂R_{j_1} ⋯ ∂R_{j_p})`. -/
theorem theorem_1_coord [CompleteSpace ℋ] {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {H : EuclideanSpace ℝ (Fin N) → ℋ →L[ℂ] ℋ}
    {ψ₀ φ₀ : EuclideanSpace ℝ (Fin N) → ℋ} {E₀ E_taylor : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Θ → ℋ →L[ℂ] ℋ} {ket0 : ℋ} {θ_opt : EuclideanSpace ℝ (Fin N) → Θ}
    {R₀ : EuclideanSpace ℝ (Fin N)}
    (hH : ContDiffAt ℝ n H R₀) (hψ₀ : ContDiffAt ℝ n ψ₀ R₀)
    (hφ₀ : ContDiffAt ℝ (n - 1 : ℕ) φ₀ R₀)
    (hE₀ : ContDiffAt ℝ (n - 1 : ℕ) E₀ R₀) (hEt : ContDiffAt ℝ (n - 1 : ℕ) E_taylor R₀)
    (hψ_cd : ContDiffAt ℝ n (fun R ↦ circuitState U ket0 (θ_opt R)) R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ₀ R) (E_taylor R))
    (hφ0 : φ₀ R₀ = ψ₀ R₀) (hEt0 : E_taylor R₀ = E₀ R₀)
    (hgauge₀ : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (ψ₀ R)) = 0)
    (hgauget : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (φ₀ R)) = 0)
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState U ket0 (θ_opt R)‖ = 1)
    (hprepare : ∃ δ > 0, ∀ R : EuclideanSpace ℝ (Fin N), 0 < ‖R - R₀‖ → ‖R - R₀‖ < δ →
      (∃ θ : Θ, circuitState U ket0 θ = φ₀ R) ∧
      (∀ θ : Θ, ‖circuitState U ket0 (θ_opt R) - ψ₀ R‖ ≤ ‖circuitState U ket0 θ - ψ₀ R‖))
    {p : ℕ} (hp : p ≤ n) (j : Fin p → Fin N) :
    coordPartialDeriv E₀ j R₀ =
      coordPartialDeriv (energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))) j R₀ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h
    simp at this
  rw [coordPartialDeriv_eq_iteratedFDerivAlong, coordPartialDeriv_eq_iteratedFDerivAlong]
  exact theorem_1 hn hH hψ₀ hφ₀ hE₀ hEt hψ_cd hHsa hsimple heig₀ heigt hφ0 hEt0 hgauge₀ hgauget
    hnorm_ψ hprepare _ (by simpa using hp)

/-- **First-order specialization of Theorem 1 (`main.tex:253`, case `n = 1`)**:
to compute exact first-order energy derivatives at `R₀`, it suffices that the circuit prepares
the equilibrium eigenstate `|ψ₀(R₀)⟩` of `H(R₀)` at `R₀` (since `H_0(R) = H(R₀)` is constant). -/
theorem theorem_1_first_order [CompleteSpace ℋ]
    {H : E → ℋ →L[ℂ] ℋ} {ψ₀ : E → ℋ} {E₀ : E → ℝ}
    {U : Θ → ℋ →L[ℂ] ℋ} {ket0 : ℋ} {θ_opt : E → Θ} {R₀ : E}
    (hH : ContDiffAt ℝ 1 H R₀) (hψ₀ : ContDiffAt ℝ 1 ψ₀ R₀)
    (hψ_cd : ContDiffAt ℝ 1 (fun R ↦ circuitState U ket0 (θ_opt R)) R₀)
    (hHsa : IsSelfAdjoint (H R₀))
    (heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R))
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState U ket0 (θ_opt R)‖ = 1)
    (hprep0 : circuitState U ket0 (θ_opt R₀) = ψ₀ R₀) (w : E) :
    fderiv ℝ E₀ R₀ w =
      fderiv ℝ (energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))) R₀ w := by
  have hE₀_eq : E₀ =ᶠ[𝓝 R₀] energyExpectation H ψ₀ :=
    heig₀.mono fun R hR ↦ hR.energyExpectation_eq.symm
  rw [hE₀_eq.fderiv_eq]
  have hcor := corollary_1 (n := 1) le_rfl hH hψ_cd hψ₀ hHsa heig₀.self_of_nhds hnorm_ψ
    (heig₀.mono fun R hR ↦ hR.norm_eq_one)
    (fun p hp ↦ by
      have hp0 : p = 0 := by omega
      subst hp0
      ext x
      simp [iteratedFDeriv_zero_apply, hprep0])
    [w] (by simp)
  simpa [TauCeti.iteratedFDerivAlong_cons_apply] using hcor.symm

/-- **Phase-invariant VQE energy-minimization form of Theorem 1**:
when the circuit minimizes energy expectation `E_tilde(R) = energyExpectation H ψ R` (as in VQE)
rather than vector 2-norm distance, Theorem 1 holds for *any* smooth ground state `φ₀` of
`H_{n-1}(R)` with *no* phase-gauge condition and *no* differentiability assumption on `ψ(R)`
itself (only `ContDiffAt ℝ n E_tilde R₀`), via the quadratic Rayleigh–Ritz identity
`E_tilde(R) - E₀(R) = O(‖R - R₀‖^(2n)) = o(‖R - R₀‖^n)`. -/
theorem theorem_1_variational_energy [CompleteSpace ℋ] [Nontrivial E]
    {H : E → ℋ →L[ℂ] ℋ} {ψ₀ φ₀ : E → ℋ} {E₀ E_taylor : E → ℝ}
    {U : Θ → ℋ →L[ℂ] ℋ} {ket0 : ℋ} {θ_opt : E → Θ} {R₀ : E} {n : ℕ}
    (hn : 1 ≤ n)
    (hH : ContDiffAt ℝ n H R₀) (hψ₀ : ContDiffAt ℝ n ψ₀ R₀) (hφ₀ : ContDiffAt ℝ n φ₀ R₀)
    (hE₀ : ContDiffAt ℝ n E₀ R₀) (hEt : ContDiffAt ℝ n E_taylor R₀)
    (hEtilde_cd : ContDiffAt ℝ n
      (energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))) R₀)
    (hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R))
    (hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀))
    (hground₀ : ∀ᶠ R in 𝓝 R₀, IsGroundStateAt (H R) (ψ₀ R) (E₀ R))
    (heigt : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (taylorHamiltonian H R₀ (n - 1) R) (φ₀ R) (E_taylor R))
    (hEt0 : E_taylor R₀ = E₀ R₀) (hproj0 : rankOneProj (φ₀ R₀) = rankOneProj (ψ₀ R₀))
    (hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState U ket0 (θ_opt R)‖ = 1)
    (hprepare : ∃ δ > 0, ∀ R : E, 0 < ‖R - R₀‖ → ‖R - R₀‖ < δ →
      (∃ θ : Θ, circuitState U ket0 θ = φ₀ R) ∧
      (∀ θ : Θ, energyExpectation H (fun r ↦ circuitState U ket0 (θ_opt r)) R ≤
        energyExpectation H (fun _ ↦ circuitState U ket0 θ) R))
    (p : ℕ) (hp : p ≤ n) :
    iteratedFDeriv ℝ p E₀ R₀ =
      iteratedFDeriv ℝ p (energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))) R₀ := by
  let E_tilde : E → ℝ := energyExpectation H (fun R ↦ circuitState U ket0 (θ_opt R))
  -- Step 1: Construct `C^n` phase alignment into the real-overlap gauge and apply Lemma 2.
  have hv0_inner : inner ℂ (ψ₀ R₀) (ψ₀ R₀) = 1 := hsimple.isEigenstateAt.inner_self_eq_one
  have hφ0_inner_ne : inner ℂ (ψ₀ R₀) (φ₀ R₀) ≠ 0 := by
    intro h0
    have happ := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T (ψ₀ R₀)) hproj0
    simp only [rankOneProj_apply, hv0_inner, one_smul] at happ
    have hconj : inner ℂ (φ₀ R₀) (ψ₀ R₀) = 0 := by rw [← inner_conj_symm, h0, map_zero]
    rw [hconj, zero_smul] at happ
    have hv0_ne : ψ₀ R₀ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hsimple.isEigenstateAt.norm_eq_one]; norm_num)
    exact hv0_ne happ.symm
  obtain ⟨c₁, hc₁_cd, hc₁_norm, hc₁_gauge, hc₁_at0⟩ :=
    exists_smooth_real_overlap_phase hψ₀ (by rw [hv0_inner]; exact one_ne_zero)
  obtain ⟨c₂, hc₂_cd, hc₂_norm, hc₂_gauge, _⟩ :=
    exists_smooth_real_overlap_phase hφ₀ hφ0_inner_ne
  let ψ₁ : E → ℋ := fun R ↦ c₁ R • ψ₀ R
  let φ₁ : E → ℋ := fun R ↦ c₂ R • φ₀ R
  have hψ₁_cd : ContDiffAt ℝ n ψ₁ R₀ := hc₁_cd.smul hψ₀
  have hφ₁_cd : ContDiffAt ℝ n φ₁ R₀ := hc₂_cd.smul hφ₀
  have hc₁0 : c₁ R₀ = 1 := hc₁_at0 hv0_inner
  have hψ₁0 : ψ₁ R₀ = ψ₀ R₀ := by simp [ψ₁, hc₁0]
  have hφ₁0 : φ₁ R₀ = ψ₀ R₀ := by
    have hφ0_eig : IsEigenstateAt (H R₀) (φ₀ R₀) (E₀ R₀) := by
      have h := heigt.self_of_nhds
      rwa [taylorHamiltonian_self, hEt0] at h
    exact eq_of_simple_eigenstate_real_overlap hsimple
      (hφ0_eig.smul_phase hc₂_norm.self_of_nhds) hc₂_gauge.self_of_nhds
  have hmatch1 : ∀ k ≤ n - 1, iteratedFDeriv ℝ k ψ₁ R₀ = iteratedFDeriv ℝ k φ₁ R₀ ∧
      iteratedFDeriv ℝ k E₀ R₀ = iteratedFDeriv ℝ k E_taylor R₀ :=
    lemma_2_real_overlap_gauge
      (hH.of_le (by exact_mod_cast Nat.sub_le n 1))
      (hψ₁_cd.of_le (by exact_mod_cast Nat.sub_le n 1))
      (hφ₁_cd.of_le (by exact_mod_cast Nat.sub_le n 1))
      (hE₀.of_le (by exact_mod_cast Nat.sub_le n 1))
      (hEt.of_le (by exact_mod_cast Nat.sub_le n 1))
      hsa.self_of_nhds (by simpa [hψ₁0] using hsimple)
      (by filter_upwards [hground₀, hc₁_norm] with R hR hRc using hR.isEigenstateAt.smul_phase hRc)
      (by filter_upwards [heigt, hc₂_norm] with R hR hRc using hR.smul_phase hRc)
      (by rw [hφ₁0, hψ₁0]) hEt0
      (by filter_upwards [hc₁_gauge] with R hR; simpa [hψ₁0] using hR.1)
      (by filter_upwards [hc₂_gauge] with R hR; simpa [hψ₁0] using hR.1)
  -- Step 2: `d = φ₁ - ψ₁` is `C^n` and flat to order `n - 1` at `R₀`, so `‖d R‖ = O(‖R - R₀‖^n)`.
  let d : E → ℋ := fun R ↦ φ₁ R - ψ₁ R
  have hd_cd : ContDiffAt ℝ n d R₀ := hφ₁_cd.sub hψ₁_cd
  have hd_bigO : d =O[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    let M : ℝ := ‖iteratedFDeriv ℝ (m + 1) d R₀‖ + 1
    have hcont : ContinuousAt (iteratedFDeriv ℝ (m + 1) d) R₀ :=
      (hd_cd.iteratedFDeriv_right (i := m + 1) (m := 0) (by simp)).continuousAt
    have hnear : ∀ᶠ z in 𝓝 R₀,
        ContDiffAt ℝ (m + 1 : ℕ) d z ∧ ‖iteratedFDeriv ℝ (m + 1) d z‖ ≤ M := by
      filter_upwards [hd_cd.eventually (by simp),
        hcont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with z hz hznorm
      refine ⟨hz, ?_⟩
      have hdist : ‖iteratedFDeriv ℝ (m + 1) d z - iteratedFDeriv ℝ (m + 1) d R₀‖ < 1 := by
        simpa [dist_eq_norm] using hznorm
      linarith [norm_sub_norm_le (iteratedFDeriv ℝ (m + 1) d z) (iteratedFDeriv ℝ (m + 1) d R₀)]
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [Metric.ball_mem_nhds R₀ hr] with R hR
    have hd0 : d R₀ = 0 := by simp [d, hφ₁0, hψ₁0]
    have hbound := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (s := Metric.ball R₀ r)
      (k := m) (M := M) (x := R₀) (y := R)
      (fun z hz ↦ (hball z hz).1) (convex_ball R₀ r) (Metric.mem_ball_self hr) hR
      (fun z hz ↦ (hball z hz).2)
      (fun i _ hi ↦ by
        change iteratedFDeriv ℝ i (φ₁ - ψ₁) R₀ = 0
        rw [iteratedFDeriv_sub_apply
          (hφ₁_cd.of_le (by exact_mod_cast Nat.le_succ_of_le hi))
          (hψ₁_cd.of_le (by exact_mod_cast Nat.le_succ_of_le hi)),
          (hmatch1 i (by simpa using hi)).1, sub_self])
    rw [hd0, sub_zero] at hbound
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hbound
  -- Step 3: Rayleigh–Ritz gives `energyExpectation H φ₀ R - E₀ R = o(‖R - R₀‖^n)`.
  have hφ₀_o : (fun R ↦ energyExpectation H φ₀ R - E₀ R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ n := by
    have hquad_bigO : (fun R ↦ energyExpectation H φ₀ R - E₀ R) =O[𝓝 R₀]
        fun R ↦ ‖d R‖ ^ 2 := by
      let B : ℝ := ‖H R₀‖ + |E₀ R₀| + 2
      have hHcont : ContinuousAt (fun R ↦ ‖H R‖) R₀ := hH.continuousAt.norm
      have hEcont : ContinuousAt (fun R ↦ |E₀ R|) R₀ := hE₀.continuousAt.abs
      refine Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩
      filter_upwards [hsa, hground₀, heigt, hc₁_norm, hc₂_norm,
        hHcont.eventually (Metric.ball_mem_nhds _ zero_lt_one),
        hEcont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with
        R hRsa hRgr hRt hRc₁ hRc₂ hHball hEball
      have hE_eq_phase : energyExpectation H φ₀ R = energyExpectation H φ₁ R :=
        (energyExpectation_smul_phase H φ₀ c₂ R hRc₂).symm
      have hψ₁_eig : IsEigenstateAt (H R) (ψ₁ R) (E₀ R) :=
        hRgr.isEigenstateAt.smul_phase hRc₁
      have hφ₁_norm : ‖φ₁ R‖ = 1 := (hRt.smul_phase hRc₂).norm_eq_one
      rw [hE_eq_phase, energyExpectation_sub_eigenvalue_eq_quadratic hRsa hψ₁_eig hφ₁_norm]
      have hHbd : ‖H R‖ ≤ ‖H R₀‖ + 1 := by
        have : |‖H R‖ - ‖H R₀‖| < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hHball
        linarith [(abs_lt.mp this).2]
      have hEbd : |E₀ R| ≤ |E₀ R₀| + 1 := by
        have : abs (|E₀ R| - |E₀ R₀|) < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hEball
        linarith [(abs_lt.mp this).2]
      have hre_le : ‖RCLike.re (inner ℂ (d R) (H R (d R) - (E₀ R : ℂ) • d R))‖ ≤
          ‖d R‖ * (‖H R (d R)‖ + |E₀ R| * ‖d R‖) := by
        rw [RCLike.re_to_complex, Real.norm_eq_abs]
        calc |Complex.re (inner ℂ (d R) (H R (d R) - (E₀ R : ℂ) • d R))|
            ≤ ‖inner ℂ (d R) (H R (d R) - (E₀ R : ℂ) • d R)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖d R‖ * ‖H R (d R) - (E₀ R : ℂ) • d R‖ := norm_inner_le_norm _ _
          _ ≤ ‖d R‖ * (‖H R (d R)‖ + ‖(E₀ R : ℂ) • d R‖) := by
              gcongr; exact norm_sub_le _ _
          _ = ‖d R‖ * (‖H R (d R)‖ + |E₀ R| * ‖d R‖) := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hop : ‖H R (d R)‖ ≤ ‖H R‖ * ‖d R‖ := (H R).le_opNorm (d R)
      have hsq_nonneg : 0 ≤ ‖d R‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hsq_nonneg]
      calc ‖RCLike.re (inner ℂ (d R) (H R (d R) - (E₀ R : ℂ) • d R))‖
          ≤ ‖d R‖ * (‖H R‖ * ‖d R‖ + |E₀ R| * ‖d R‖) := by
            refine hre_le.trans ?_; gcongr
        _ = (‖H R‖ + |E₀ R|) * ‖d R‖ ^ 2 := by ring
        _ ≤ B * ‖d R‖ ^ 2 := by
            have hsum_le : ‖H R‖ + |E₀ R| ≤ B := by simp only [B]; linarith
            exact mul_le_mul_of_nonneg_right hsum_le hsq_nonneg
    have hsq_bigO : (fun R ↦ ‖d R‖ ^ 2) =O[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ (2 * n) := by
      have h := (Asymptotics.isBigO_norm_left.mpr hd_bigO).pow 2
      simpa only [← pow_mul, mul_comm n 2] using h
    have hpow_o : (fun R : E ↦ ‖R - R₀‖ ^ (2 * n)) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ n := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds R₀ (lt_min zero_lt_one hε)] with R hR
      have hlt : ‖R - R₀‖ < min 1 ε := by simpa [Metric.mem_ball, dist_eq_norm] using hR
      have h1 : ‖R - R₀‖ ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
      have hε' : ‖R - R₀‖ ≤ ε := (hlt.trans_le (min_le_right _ _)).le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      calc ‖R - R₀‖ ^ (2 * n) = ‖R - R₀‖ ^ n * ‖R - R₀‖ ^ n := by
            rw [← pow_add, two_mul]
        _ ≤ ‖R - R₀‖ ^ 1 * ‖R - R₀‖ ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h1 hn)
              (pow_nonneg (norm_nonneg _) _)
        _ = ‖R - R₀‖ * ‖R - R₀‖ ^ n := by rw [pow_one]
        _ ≤ ε * ‖R - R₀‖ ^ n := by gcongr
    exact (hquad_bigO.trans hsq_bigO).trans_isLittleO hpow_o
  -- Step 4: Variational sandwich `0 ≤ E_tilde R - E₀ R ≤ energyExpectation H φ₀ R - E₀ R`.
  obtain ⟨δ, hδ, hprep⟩ := hprepare
  have hsand_punct : ∀ᶠ R in 𝓝[≠] R₀,
      0 ≤ E_tilde R - E₀ R ∧ E_tilde R - E₀ R ≤ energyExpectation H φ₀ R - E₀ R := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds R₀ hδ, hground₀, hnorm_ψ] with R hR hRgr hRnψ hne
    have hpos : 0 < ‖R - R₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt : ‖R - R₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hR
    obtain ⟨⟨θ, hθ⟩, hmin⟩ := hprep R hpos hlt
    refine ⟨sub_nonneg.mpr (hRgr.le_energyExpectation hRnψ), sub_le_sub_right ?_ (E₀ R)⟩
    have hminθ := hmin θ
    simpa only [E_tilde, energyExpectation_eq_re_inner, hθ] using hminθ
  have hEtilde0 : E_tilde R₀ = E₀ R₀ := by
    have hcont1 : ContinuousAt (fun R ↦ E_tilde R - E₀ R) R₀ := (hEtilde_cd.sub hE₀).continuousAt
    have hcont2 : ContinuousAt (fun R ↦ energyExpectation H φ₀ R - E₀ R) R₀ :=
      ((contDiffAt_energyExpectation hH hφ₀).sub hE₀).continuousAt
    have hge0 : 0 ≤ E_tilde R₀ - E₀ R₀ :=
      ge_of_tendsto (hcont1.tendsto.mono_left nhdsWithin_le_nhds) (hsand_punct.mono fun _ h ↦ h.1)
    have hle0 : E_tilde R₀ - E₀ R₀ ≤ energyExpectation H φ₀ R₀ - E₀ R₀ :=
      le_of_tendsto_of_tendsto (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont2.tendsto.mono_left nhdsWithin_le_nhds) (hsand_punct.mono fun _ h ↦ h.2)
    have hφ0_E : energyExpectation H φ₀ R₀ = E₀ R₀ := by
      have h := heigt.self_of_nhds
      rw [taylorHamiltonian_self, hEt0] at h
      exact h.energyExpectation_eq
    linarith
  have hEt_o : (fun R ↦ E_tilde R - E₀ R) =o[𝓝 R₀] fun R ↦ ‖R - R₀‖ ^ n := by
    have hbound : (fun R ↦ E_tilde R - E₀ R) =O[𝓝 R₀] fun R ↦ energyExpectation H φ₀ R - E₀ R := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      rw [eventually_nhdsWithin_iff] at hsand_punct
      filter_upwards [hsand_punct] with R hR
      by_cases hEq : R = R₀
      · subst hEq; simp [hEtilde0]
      · obtain ⟨h1, h2⟩ := hR hEq
        rw [one_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (le_trans h1 h2)]
        exact h2
    exact hbound.trans_isLittleO hφ₀_o
  have hsub0 : iteratedFDeriv ℝ p (E_tilde - E₀) R₀ = 0 :=
    iteratedFDeriv_eq_zero_of_isLittleO (hEtilde_cd.sub hE₀) hEt_o p hp
  rw [iteratedFDeriv_sub_apply (hEtilde_cd.of_le (by exact_mod_cast hp))
    (hE₀.of_le (by exact_mod_cast hp)), sub_eq_zero] at hsub0
  exact hsub0.symm

end Theorem1

end Papers.arxiv_2207_11274
