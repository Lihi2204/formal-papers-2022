module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir, Shushman Choudhury, Stephen
   Zoepf, Ke Ma, and Chase Dowling, "Optimal, centralized dynamic curbside parking space zoning",
   arXiv:2207.10232 (2022-07-20), https://arxiv.org/abs/2207.10232. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Shared Core Definitions for Dynamic Curbside Parking Space Zoning

Core data structures and index types shared across the MIP formulation, dynamic programming /
ADP4 analysis, and Dantzig–Wolfe decomposition of Nawaf Nazir, Shushman Choudhury, Stephen
Zoepf, Ke Ma, and Chase Dowling, *Optimal, centralized dynamic curbside parking space zoning*
(`arXiv:2207.10232`, `2022-07-20`, compiled source `main.tex`), proved under standard Lean axioms
inside `namespace Papers.arxiv_2207_10232`.

## Main declarations

- `ZoneType`, `card_zoneType`, `sum_zoneType`
- `CurbZoningInstance`, `DeterministicDP`
- `CurbLinkingIdx`, `curbLinkingIdxEquiv`, `sum_curbLinkingIdx`
- `CurbDualMultipliers`, `CurbDualMultipliers.toLinkingVec`, `curbDualOfVec`,
  `curbDualOfVec_toLinkingVec`, `toLinkingVec_nonneg_iff`
-/

public section

namespace Papers.arxiv_2207_10232

/-! ### 1. Baseline curb zone types -/

/-- The three baseline curbside parking zone types studied in the paper: paid parking (`pp`),
commercial vehicle loading zone (`cv`), and public transportation / bus stop (`bus`). -/
inductive ZoneType : Type
  | pp | cv | bus
  deriving DecidableEq

/-- Canonical `Fintype` instance on the three baseline curb zone types `ZoneType`. -/
instance instFintypeZoneType : Fintype ZoneType where
  elems := {.pp, .cv, .bus}
  complete := fun x ↦ by cases x <;> simp

/-- `ZoneType` is nonempty (witnessed by `ZoneType.pp`). -/
instance instNonemptyZoneType : Nonempty ZoneType := ⟨.pp⟩

/-- Cardinality of the three baseline zone types `ZoneType`. -/
@[simp] theorem card_zoneType : Fintype.card ZoneType = 3 := rfl

/-- Explicit expansion of a sum over the three baseline zone types `ZoneType`. -/
theorem sum_zoneType (f : ZoneType → ℝ) :
    ∑ i : ZoneType, f i = f .pp + f .cv + f .bus := by
  change ∑ i ∈ ({ZoneType.pp, ZoneType.cv, ZoneType.bus} : Finset ZoneType), f i = _
  simp [add_assoc]

/-! ### 2. Curbside zoning problem carrier and deterministic dynamic program -/

/-- Parameters defining a centralized dynamic curbside zoning instance over a finite horizon
`Fin T`, finite curb space set `N`, and finite zone-type set `M`. -/
@[ext] structure CurbZoningInstance (T : ℕ) (N M : Type*) where
  /-- Normalized curb valuation `H_{k, c_j}^{(i)}` for time `k`, curb `j`, and zone type `i`. -/
  val : Fin T → N → M → ℝ
  /-- Maximum allowed curb changes `b` between consecutive time steps (`eq:change_cons`). -/
  changeBound : ℝ
  /-- Minimum allowable count `\underline{u}^{(i)}` of zone type `i` at each time step. -/
  lower : M → ℝ
  /-- Maximum allowable count `\overline{u}^{(i)}` of zone type `i` at each time step. -/
  upper : M → ℝ
  /-- Pairwise spatial distance matrix `A_m` between curb locations (`eq:max_dist_cons`). -/
  distMat : Matrix N N ℝ
  /-- Regularization weight `ρ` on the spatial-separation variables `w_k^{(i)}`. -/
  regWeight : ℝ

/-- A deterministic dynamic program with state space `X`, action space `U`, stage transition
`G : X → U → X`, and stage reward `F : ℕ → U → ℝ`. -/
@[ext] structure DeterministicDP (X U : Type*) where
  /-- State transition function `x_{k+1} = G(x_k, u_k)`. -/
  trans : X → U → X
  /-- Stage reward function `F_k(u_k)` at step `k`. -/
  reward : ℕ → U → ℝ

/-! ### 3. Dantzig–Wolfe linking constraint index and Lagrange dual multipliers -/

/-- Index type for the linking constraints of the curb-zoning Dantzig–Wolfe master LP (`eq:DW_LP`):
`change k` (switching bound, dual `ν_k ≥ 0`), `upper k i` (`∑_j u ≤ \overline{u}`, dual
`\overline{λ}_k^{(i)} ≥ 0`), and `lower k i` (`-∑_j u ≤ -\underline{u}`, dual
`\underline{λ}_k^{(i)} ≥ 0`). -/
inductive CurbLinkingIdx (T : ℕ) (M : Type*) : Type _
  | change (k : Fin (T - 1))
  | upper (k : Fin T) (i : M)
  | lower (k : Fin T) (i : M)
  deriving DecidableEq

/-- Explicit equivalence between `CurbLinkingIdx T M` and
`Fin (T - 1) ⊕ (Fin T × M) ⊕ (Fin T × M)`. -/
def curbLinkingIdxEquiv (T : ℕ) (M : Type*) :
    CurbLinkingIdx T M ≃ Fin (T - 1) ⊕ (Fin T × M) ⊕ (Fin T × M) where
  toFun
    | .change k => .inl k
    | .upper k i => .inr (.inl (k, i))
    | .lower k i => .inr (.inr (k, i))
  invFun
    | .inl k => .change k
    | .inr (.inl (k, i)) => .upper k i
    | .inr (.inr (k, i)) => .lower k i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with k | ⟨k, i⟩ | ⟨k, i⟩ <;> rfl

@[simp, grind =] lemma curbLinkingIdxEquiv_change (T : ℕ) (M : Type*) (k : Fin (T - 1)) :
    curbLinkingIdxEquiv T M (.change k) = .inl k := by unfold curbLinkingIdxEquiv; rfl
@[simp, grind =] lemma curbLinkingIdxEquiv_upper (T : ℕ) (M : Type*) (k : Fin T) (i : M) :
    curbLinkingIdxEquiv T M (.upper k i) = .inr (.inl (k, i)) := by unfold curbLinkingIdxEquiv; rfl
@[simp, grind =] lemma curbLinkingIdxEquiv_lower (T : ℕ) (M : Type*) (k : Fin T) (i : M) :
    curbLinkingIdxEquiv T M (.lower k i) = .inr (.inr (k, i)) := by unfold curbLinkingIdxEquiv; rfl
@[simp, grind =] lemma curbLinkingIdxEquiv_symm_inl (T : ℕ) (M : Type*) (k : Fin (T - 1)) :
    (curbLinkingIdxEquiv T M).symm (.inl k) = .change k := by unfold curbLinkingIdxEquiv; rfl
@[simp, grind =] lemma curbLinkingIdxEquiv_symm_inr_inl (T : ℕ) (M : Type*) (p : Fin T × M) :
    (curbLinkingIdxEquiv T M).symm (.inr (.inl p)) = .upper p.1 p.2 := by
  unfold curbLinkingIdxEquiv; rfl
@[simp, grind =] lemma curbLinkingIdxEquiv_symm_inr_inr (T : ℕ) (M : Type*) (p : Fin T × M) :
    (curbLinkingIdxEquiv T M).symm (.inr (.inr p)) = .lower p.1 p.2 := by
  unfold curbLinkingIdxEquiv; rfl

/-- Canonical `Fintype` instance on `CurbLinkingIdx T M` when `M` is finite. -/
instance instFintypeCurbLinkingIdx (T : ℕ) (M : Type*) [Fintype M] :
    Fintype (CurbLinkingIdx T M) :=
  Fintype.ofEquiv _ (curbLinkingIdxEquiv T M).symm

/-- Splitting a sum over `CurbLinkingIdx T M` into switching constraints, upper count bounds,
and lower count bounds. -/
theorem sum_curbLinkingIdx {T : ℕ} {M : Type*} [Fintype M] (f : CurbLinkingIdx T M → ℝ) :
    ∑ idx : CurbLinkingIdx T M, f idx =
      (∑ k : Fin (T - 1), f (.change k)) +
        (∑ k : Fin T, ∑ i : M, f (.upper k i)) +
        (∑ k : Fin T, ∑ i : M, f (.lower k i)) := by
  let e := curbLinkingIdxEquiv T M
  calc ∑ idx : CurbLinkingIdx T M, f idx
      = ∑ x : Fin (T - 1) ⊕ (Fin T × M) ⊕ (Fin T × M), f (e.symm x) :=
          Fintype.sum_equiv e f (fun x ↦ f (e.symm x)) (fun idx ↦ by simp)
    _ = (∑ k : Fin (T - 1), f (.change k)) +
          ((∑ p : Fin T × M, f (.upper p.1 p.2)) + (∑ p : Fin T × M, f (.lower p.1 p.2))) := by
          simp only [Fintype.sum_sum_type, e, curbLinkingIdxEquiv_symm_inl,
            curbLinkingIdxEquiv_symm_inr_inl, curbLinkingIdxEquiv_symm_inr_inr]
    _ = (∑ k : Fin (T - 1), f (.change k)) +
          (∑ k : Fin T, ∑ i : M, f (.upper k i)) +
          (∑ k : Fin T, ∑ i : M, f (.lower k i)) := by
          simp only [Fintype.sum_prod_type, add_assoc]

/-- Structured Lagrange dual multipliers `(ν, \overline{λ}, \underline{λ}, μ)` for the
curb-zoning Dantzig–Wolfe master LP (`eq:DW_LP`). -/
@[ext] structure CurbDualMultipliers (T : ℕ) (M : Type*) where
  /-- Dual multipliers `ν_k ≥ 0` on the switching constraints (`eq:diff_constraint`). -/
  nu : Fin (T - 1) → ℝ
  /-- Dual multipliers `\overline{λ}_k^{(i)} ≥ 0` on upper count bounds (`eq:lagrange_bounds`). -/
  lamUpper : Fin T → M → ℝ
  /-- Dual multipliers `\underline{λ}_k^{(i)} ≥ 0` on lower count bounds (`eq:lagrange_bounds`). -/
  lamLower : Fin T → M → ℝ
  /-- Convexity multiplier `μ ∈ ℝ` on `∑_{m ∈ Q} z_m = 1` (`eq:zsum_constraint`). -/
  mu : ℝ

section CurbDual
variable {T : ℕ} {M : Type*}

/-- Pack structured multipliers `(ν, \overline{λ}, \underline{λ})` into a vector on
`CurbLinkingIdx T M`. -/
def CurbDualMultipliers.toLinkingVec (d : CurbDualMultipliers T M) : CurbLinkingIdx T M → ℝ
  | .change k => d.nu k
  | .upper k i => d.lamUpper k i
  | .lower k i => d.lamLower k i

@[simp, grind =] lemma CurbDualMultipliers.toLinkingVec_change (d : CurbDualMultipliers T M)
    (k : Fin (T - 1)) : d.toLinkingVec (.change k) = d.nu k := by unfold toLinkingVec; rfl
@[simp, grind =] lemma CurbDualMultipliers.toLinkingVec_upper (d : CurbDualMultipliers T M)
    (k : Fin T) (i : M) : d.toLinkingVec (.upper k i) = d.lamUpper k i := by
  unfold toLinkingVec; rfl
@[simp, grind =] lemma CurbDualMultipliers.toLinkingVec_lower (d : CurbDualMultipliers T M)
    (k : Fin T) (i : M) : d.toLinkingVec (.lower k i) = d.lamLower k i := by
  unfold toLinkingVec; rfl

/-- Unpack a generic linking dual vector `lam : CurbLinkingIdx T M → ℝ` and scalar `mu` into
structured `CurbDualMultipliers`. -/
def curbDualOfVec (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ) : CurbDualMultipliers T M where
  nu k := lam (.change k)
  lamUpper k i := lam (.upper k i)
  lamLower k i := lam (.lower k i)
  mu := mu

@[simp, grind =] lemma curbDualOfVec_nu (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ)
    (k : Fin (T - 1)) : (curbDualOfVec lam mu).nu k = lam (.change k) := by
  unfold curbDualOfVec; rfl
@[simp, grind =] lemma curbDualOfVec_lamUpper (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ)
    (k : Fin T) (i : M) : (curbDualOfVec lam mu).lamUpper k i = lam (.upper k i) := by
  unfold curbDualOfVec; rfl
@[simp, grind =] lemma curbDualOfVec_lamLower (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ)
    (k : Fin T) (i : M) : (curbDualOfVec lam mu).lamLower k i = lam (.lower k i) := by
  unfold curbDualOfVec; rfl
@[simp, grind =] lemma curbDualOfVec_mu (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ) :
    (curbDualOfVec lam mu).mu = mu := by unfold curbDualOfVec; rfl

@[simp] theorem curbDualOfVec_toLinkingVec (lam : CurbLinkingIdx T M → ℝ) (mu : ℝ) :
    (curbDualOfVec lam mu).toLinkingVec = lam := by
  funext idx; cases idx <;> rfl

@[simp] theorem toLinkingVec_nonneg_iff (d : CurbDualMultipliers T M) :
    (∀ idx, 0 ≤ d.toLinkingVec idx) ↔
      (∀ k, 0 ≤ d.nu k) ∧ (∀ k i, 0 ≤ d.lamUpper k i) ∧ (∀ k i, 0 ≤ d.lamLower k i) := by
  refine ⟨fun h ↦ ⟨fun k ↦ h (.change k), fun k i ↦ h (.upper k i), fun k i ↦ h (.lower k i)⟩,
    ?_⟩
  rintro ⟨hnu, hu, hl⟩ idx
  cases idx with
  | change k => exact hnu k
  | upper k i => exact hu k i
  | lower k i => exact hl k i

end CurbDual

end Papers.arxiv_2207_10232
