module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.Defs

/-!
# Weak Solutions of Coupled Evolution Systems

This module defines weak solutions `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol` of the
coupled higher-order nonlocal evolution system from R. Filippucci and M. Ghergu, *Higher order
evolution inequalities with nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`), together with its projection API,
component symmetry, diagonal specialization equivalence, and zero witness.

## Main declarations

- `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSystemSol_def`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSystemSol_iff`: weak solution predicate for
  `∂_t^k u + (-Δ)^m u ≥ (K * |v|^p) |v|^q` and `∂_t^k v + (-Δ)^m v ≥ (L * |u|^n) |u|^s`.
- `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.one_le_dim`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.one_le_spaceOrder`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.one_le_timeOrder`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.pos_p`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.pos_q`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.pos_n`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.pos_s`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrable_init_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrable_init_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_rpow_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_rpow_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.ae_integrable_radialConv_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.ae_integrable_radialConv_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_nonlin_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.locallyIntegrableOn_nonlin_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.integral_ineq_fst`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.integral_ineq_snd`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.integral_ineq_fst_of_iteratedDeriv_zero`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.integral_ineq_snd_of_iteratedDeriv_zero`:
  projection and simplified test-function inequality lemmas.
- `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol.symm`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSystemSol_diag_iff`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSystemSol_zero`: component symmetry, diagonal reduction
  to `IsWeakEvolutionSol`, and zero witness.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

- `\eqref{mains}` and `\eqref{weak_forms1}` (Section 1, lines 332–357):
  `IsWeakEvolutionSystemSol`, `IsWeakEvolutionSystemSol.symm`,
  `isWeakEvolutionSystemSol_diag_iff`, `isWeakEvolutionSystemSol_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_10911

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions

/-! ### 1. Coupled Evolution System Weak Solutions -/

section WeakSystem

private lemma sum_Icc_init_eq_single_of_deriv_zero_sys {N k : ℕ} (hk : 1 ≤ k)
    (uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hφ0 : ∀ x, ∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun s ↦ φ (x, s)) 0 = 0) :
    (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
      (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
    else 0) = -∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * φ (x, 0) := by
  have hsub : ∀ i ∈ Finset.Icc 1 k,
      (if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
      else 0) =
      if i = 1 then -∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * φ (x, 0) else 0 := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hlt : k - i < k := by omega
    simp only [hlt, ↓reduceDIte]
    split_ifs with hi1
    · subst hi1; simp
    · simp [fun x ↦ hφ0 x (i - 1) (by omega) (by omega)]
  rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
  simp [hk]

/-- Weak solution `(u, v)` of the coupled higher-order nonlocal evolution system
`∂_t^k u + (-Δ)^m u ≥ (K * |v|^p) |v|^q` and `∂_t^k v + (-Δ)^m v ≥ (L * |u|^n) |u|^s` on
`ℝ^N × (0, ∞)` with initial data `(uInit, vInit)`. -/
def IsWeakEvolutionSystemSol {N : ℕ} (m k : ℕ) (p q n s : ℝ) (K L : ℝ → ℝ)
    (uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ)
    (u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q ∧ 0 < n ∧ 0 < s) ∧
    (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
    (∀ i : Fin k, LocallyIntegrable (vInit i) volume) ∧
    LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    LocallyIntegrableOn v (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    LocallyIntegrableOn (fun pt ↦ |u pt| ^ n) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
    LocallyIntegrableOn (fun pt ↦ |v pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
    (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |v (y, pt.2)| ^ p) volume) ∧
    (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ L ‖pt.1 - y‖ * |u (y, pt.2)| ^ n) volume) ∧
    LocallyIntegrableOn (fun pt ↦ radialConv K p v pt.1 pt.2 * |v pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    LocallyIntegrableOn (fun pt ↦ radialConv L n u pt.1 pt.2 * |u pt| ^ s)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
      (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p v pt.1 pt.2 * |v pt| ^ q * φ pt ≤
        (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then
          (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0
        else 0) +
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)) ∧
      (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv L n u pt.1 pt.2 * |u pt| ^ s * φ pt ≤
        (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then
          (-1 : ℝ) ^ i * ∫ x, vInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0
        else 0) +
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          v pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)))

/-- Definitional equality for `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol`. -/
theorem isWeakEvolutionSystemSol_def {N : ℕ} (m k : ℕ) (p q n s : ℝ) (K L : ℝ → ℝ)
    (uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ)
    (u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v =
      ((1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q ∧ 0 < n ∧ 0 < s) ∧
        (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
        (∀ i : Fin k, LocallyIntegrable (vInit i) volume) ∧
        LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn v (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |u pt| ^ n) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |v pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ K ‖pt.1 - y‖ * |v (y, pt.2)| ^ p) volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ L ‖pt.1 - y‖ * |u (y, pt.2)| ^ n) volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv K p v pt.1 pt.2 * |v pt| ^ q)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv L n u pt.1 pt.2 * |u pt| ^ s)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
          (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p v pt.1 pt.2 * |v pt| ^ q * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then (-1 : ℝ) ^ i *
              ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0 else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), u pt * ((-1 : ℝ) ^ k *
              iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
              (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)) ∧
          (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv L n u pt.1 pt.2 * |u pt| ^ s * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then (-1 : ℝ) ^ i *
              ∫ x, vInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0 else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), v pt * ((-1 : ℝ) ^ k *
              iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
              (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)))) := rfl

/-- Characterization of `Papers.«arxiv-2203.10911».IsWeakEvolutionSystemSol`. -/
@[simp, grind =]
theorem isWeakEvolutionSystemSol_iff {N : ℕ} (m k : ℕ) (p q n s : ℝ) (K L : ℝ → ℝ)
    (uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ)
    (u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v ↔
      (1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q ∧ 0 < n ∧ 0 < s) ∧
        (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
        (∀ i : Fin k, LocallyIntegrable (vInit i) volume) ∧
        LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn v (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |u pt| ^ n) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |v pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ K ‖pt.1 - y‖ * |v (y, pt.2)| ^ p) volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ L ‖pt.1 - y‖ * |u (y, pt.2)| ^ n) volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv K p v pt.1 pt.2 * |v pt| ^ q)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv L n u pt.1 pt.2 * |u pt| ^ s)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
          (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p v pt.1 pt.2 * |v pt| ^ q * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then (-1 : ℝ) ^ i *
              ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0 else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), u pt * ((-1 : ℝ) ^ k *
              iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
              (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)) ∧
          (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv L n u pt.1 pt.2 * |u pt| ^ s * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then (-1 : ℝ) ^ i *
              ∫ x, vInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0 else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), v pt * ((-1 : ℝ) ^ k *
              iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
              (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))) := Iff.rfl

section WeakSystemProjections

variable {N m k : ℕ} {p q n s : ℝ} {K L : ℝ → ℝ}
  {uInit vInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- Spatial dimension bound `1 ≤ N` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.one_le_dim
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 1 ≤ N := h.1.1

/-- Spatial differential order bound `1 ≤ m` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.one_le_spaceOrder
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 1 ≤ m := h.1.2.1

/-- Temporal differential order bound `1 ≤ k` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.one_le_timeOrder
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 1 ≤ k := h.1.2.2.1

/-- Positivity of `p` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.pos_p
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 0 < p := h.1.2.2.2.1

/-- Positivity of `q` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.pos_q
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 0 < q := h.1.2.2.2.2.1

/-- Positivity of `n` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.pos_n
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 0 < n := h.1.2.2.2.2.2.1

/-- Positivity of `s` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.pos_s
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) : 0 < s := h.1.2.2.2.2.2.2

/-- Local integrability of initial data `uInit` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrable_init_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) (i : Fin k) :
    LocallyIntegrable (uInit i) volume := h.2.1 i

/-- Local integrability of initial data `vInit` for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrable_init_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) (i : Fin k) :
    LocallyIntegrable (vInit i) volume := h.2.2.1 i

/-- Local integrability of `u` on `ℝ^N × [0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.2.1

/-- Local integrability of `v` on `ℝ^N × [0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn v (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.2.2.1

/-- Local `L^n` integrability of `u` on `ℝ^N × (0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_rpow_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn (fun pt ↦ |u pt| ^ n) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
  h.2.2.2.2.2.1

/-- Local `L^p` integrability of `v` on `ℝ^N × (0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_rpow_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn (fun pt ↦ |v pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
  h.2.2.2.2.2.2.1

/-- Almost-everywhere finiteness of `K * |v|^p` on `ℝ^N × (0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.ae_integrable_radialConv_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |v (y, pt.2)| ^ p) volume := h.2.2.2.2.2.2.2.1

/-- Almost-everywhere finiteness of `L * |u|^n` on `ℝ^N × (0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.ae_integrable_radialConv_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ L ‖pt.1 - y‖ * |u (y, pt.2)| ^ n) volume := h.2.2.2.2.2.2.2.2.1

/-- Local integrability of `(K * |v|^p) |v|^q` on `ℝ^N × [0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_nonlin_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn (fun pt ↦ radialConv K p v pt.1 pt.2 * |v pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.2.2.2.2.2.2.2.1

/-- Local integrability of `(L * |u|^n) |u|^s` on `ℝ^N × [0, ∞)`. -/
theorem IsWeakEvolutionSystemSol.locallyIntegrableOn_nonlin_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    LocallyIntegrableOn (fun pt ↦ radialConv L n u pt.1 pt.2 * |u pt| ^ s)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.2.2.2.2.2.2.2.2.1

/-- First weak integral inequality for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.integral_ineq_fst
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt) :
    ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p v pt.1 pt.2 * |v pt| ^ q * φ pt ≤
      (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0
      else 0) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) :=
  (h.2.2.2.2.2.2.2.2.2.2.2 φ hφ).1

/-- Second weak integral inequality for a weak evolution system solution. -/
theorem IsWeakEvolutionSystemSol.integral_ineq_snd
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt) :
    ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv L n u pt.1 pt.2 * |u pt| ^ s * φ pt ≤
      (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, vInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun t ↦ φ (x, t)) 0
      else 0) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        v pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) :=
  (h.2.2.2.2.2.2.2.2.2.2.2 φ hφ).2

/-- Simplified first weak inequality when time derivatives of `φ` of orders `1 ≤ j < k` vanish
at `t = 0`. -/
theorem IsWeakEvolutionSystemSol.integral_ineq_fst_of_iteratedDeriv_zero
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt)
    (hφ0 : ∀ x, ∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun t ↦ φ (x, t)) 0 = 0) :
    (∫ x, uInit ⟨k - 1, Nat.sub_lt h.one_le_timeOrder zero_lt_one⟩ x * φ (x, 0)) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p v pt.1 pt.2 * |v pt| ^ q * φ pt ≤
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) := by
  have hineq := h.integral_ineq_fst φ hφ
  rw [sum_Icc_init_eq_single_of_deriv_zero_sys h.one_le_timeOrder uInit φ hφ0] at hineq
  linarith

/-- Simplified second weak inequality when time derivatives of `φ` of orders `1 ≤ j < k` vanish
at `t = 0`. -/
theorem IsWeakEvolutionSystemSol.integral_ineq_snd_of_iteratedDeriv_zero
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt)
    (hφ0 : ∀ x, ∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun t ↦ φ (x, t)) 0 = 0) :
    (∫ x, vInit ⟨k - 1, Nat.sub_lt h.one_le_timeOrder zero_lt_one⟩ x * φ (x, 0)) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv L n u pt.1 pt.2 * |u pt| ^ s * φ pt ≤
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          v pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ φ (pt.1, t)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) := by
  have hineq := h.integral_ineq_snd φ hφ
  rw [sum_Icc_init_eq_single_of_deriv_zero_sys h.one_le_timeOrder vInit φ hφ0] at hineq
  linarith

/-- Symmetry of `IsWeakEvolutionSystemSol` under swapping `(u, p, q, K, uInit)` and
`(v, n, s, L, vInit)`. -/
theorem IsWeakEvolutionSystemSol.symm
    (h : IsWeakEvolutionSystemSol m k p q n s K L uInit vInit u v) :
    IsWeakEvolutionSystemSol m k n s p q L K vInit uInit v u :=
  ⟨⟨h.one_le_dim, h.one_le_spaceOrder, h.one_le_timeOrder, h.pos_n, h.pos_s, h.pos_p, h.pos_q⟩,
    h.locallyIntegrable_init_snd, h.locallyIntegrable_init_fst,
    h.locallyIntegrableOn_snd, h.locallyIntegrableOn_fst,
    h.locallyIntegrableOn_rpow_snd, h.locallyIntegrableOn_rpow_fst,
    h.ae_integrable_radialConv_snd, h.ae_integrable_radialConv_fst,
    h.locallyIntegrableOn_nonlin_snd, h.locallyIntegrableOn_nonlin_fst,
    fun φ hφ ↦ ⟨h.integral_ineq_snd φ hφ, h.integral_ineq_fst φ hφ⟩⟩

end WeakSystemProjections

/-- Diagonal specialization: `(u, u)` is a weak system solution for identical parameters and
kernels if and only if `u` is a weak scalar evolution solution. -/
theorem isWeakEvolutionSystemSol_diag_iff {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} :
    IsWeakEvolutionSystemSol m k p q p q K K uInit uInit u u ↔
      IsWeakEvolutionSol m k p q K uInit u := by
  constructor
  · intro h
    exact ⟨⟨h.one_le_dim, h.one_le_spaceOrder, h.one_le_timeOrder, h.pos_p, h.pos_q⟩,
      h.locallyIntegrable_init_fst, h.locallyIntegrableOn_fst, h.locallyIntegrableOn_rpow_snd,
      h.ae_integrable_radialConv_fst, h.locallyIntegrableOn_nonlin_fst, h.integral_ineq_fst⟩
  · intro h
    exact ⟨⟨h.one_le_dim, h.one_le_spaceOrder, h.one_le_timeOrder, h.pos_p, h.pos_q,
      h.pos_p, h.pos_q⟩, h.locallyIntegrable_init, h.locallyIntegrable_init,
      h.locallyIntegrableOn, h.locallyIntegrableOn, h.locallyIntegrableOn_rpow,
      h.locallyIntegrableOn_rpow, h.ae_integrable_radialConv, h.ae_integrable_radialConv,
      h.locallyIntegrableOn_nonlin, h.locallyIntegrableOn_nonlin,
      fun φ hφ ↦ ⟨h.integral_ineq φ hφ, h.integral_ineq φ hφ⟩⟩

/-- The zero pair `(0, 0)` with zero initial data is a weak evolution system solution whenever
`1 ≤ N, m, k` and `0 < p, q, n, s`. -/
theorem isWeakEvolutionSystemSol_zero {N m k : ℕ} {p q n s : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (hs : 0 < s)
    (K L : ℝ → ℝ) : IsWeakEvolutionSystemSol (N := N) m k p q n s K L 0 0 0 0 := by
  refine ⟨⟨hN, hm, hk, hp, hq, hn, hs⟩, fun _ ↦ locallyIntegrable_zero,
    fun _ ↦ locallyIntegrable_zero, locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_, ?_, ?_,
    ?_, ?_, ?_, fun φ _ ↦ ?_⟩
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hn.ne']; exact locallyIntegrableOn_zero
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']; exact locallyIntegrableOn_zero
  · exact Filter.Eventually.of_forall fun _ ↦ by simp [Real.zero_rpow hp.ne']
  · exact Filter.Eventually.of_forall fun _ ↦ by simp [Real.zero_rpow hn.ne']
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hq.ne', mul_zero]
    exact locallyIntegrableOn_zero
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hs.ne', mul_zero]
    exact locallyIntegrableOn_zero
  · simp [Real.zero_rpow hq.ne', Real.zero_rpow hs.ne']

end WeakSystem

end Papers.arxiv_2203_10911

end
