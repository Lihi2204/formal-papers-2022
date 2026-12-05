module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Arthur Sidorenko, "An
   Axiomatic Viewpoint on the Rogers--Veraart and Suzuki--Elsinger Models of Systemic Risk",
   arXiv:2212.13188 (v1), https://arxiv.org/abs/2212.13188v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13188.ProblemP1

import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Problem P2 for the Minimal Clearing Pair (`arXiv:2212.13188`, §3.2)

Formalization of the second half of Section 3 (`lines 426–500`) of Kabanov and Sidorenko
(`arXiv:2212.13188v1`, `Kabanov-Sidorenko.tex`), characterizing
the minimal clearing pair `(p_*, V_*)` via mixed integer-linear problem **P2**.

## Main declarations

- `IsP2Admissible`, `checkGPos`, `IsP2SystemSol`, `isP2Admissible_of_isP2SystemSol`,
  `exists_isLeast_isP2SystemSol`, `exists_isMinOn_p2Admissible`, `p2Opt_vec_eq`,
  `p2Opt_snd_le_equityBoundVec`, `p2Opt_equity_eq`, `p2Opt_binary_eq_decide`,
  `p2Opt_isLeast_isP2SystemSol_and_le_minimalClearingPair`, `p2Opt_vec_ne_assets_erratum`.

## Source notes

- Lemma 3.3 (`lines 456–458`) writes `\check p = (1 - \check a) \circ x(\check p, \check V) +
  \check a \circ l`, whereas its proof (`lines 460–462`) establishes the identity with
  `y(\check p, \check V)` (`defaultAssetsMap`). `p2Opt_vec_ne_assets_erratum` gives a 2-bank
  counterexample to the literal `x`-formula; `p2Opt_vec_eq` proves the repaired `y`-identity.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### Problem P2 and the minimal clearing pair (`lines 426–500`) -/

section ProblemP2

variable {ι : Type*} [Fintype ι]

/-- Admissibility predicate for Problem **P2** on `{0,1}^N × [0, l] × ℝ_+^N`. -/
@[expose] def IsP2Admissible (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ κ₁ : ℝ) (a : ι → Bool)
    (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
    (∀ i, defaultAssetsMap e P Θ α β γ p V i - (if a i then κ₁ else 0) ≤ p i) ∧
    (∀ i, (if a i then l i else 0) ≤ p i) ∧
    (∀ i, defaultAssetsMap e P Θ α β γ p V i ≤ if a i then κ₁ else l i) ∧
    (∀ i, assetsMap e P Θ p V i - l i - (if a i then 0 else κ) ≤ V i)

/-- Definitional expansion of `IsP2Admissible`. -/
theorem isP2Admissible_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ κ₁ : ℝ) (a : ι → Bool)
    (p V : ι → ℝ) :
    IsP2Admissible e l P Θ α β γ κ κ₁ a p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, defaultAssetsMap e P Θ α β γ p V i - (if a i then κ₁ else 0) ≤ p i) ∧
        (∀ i, (if a i then l i else 0) ≤ p i) ∧
        (∀ i, defaultAssetsMap e P Θ α β γ p V i ≤ if a i then κ₁ else l i) ∧
        (∀ i, assetsMap e P Θ p V i - l i - (if a i then 0 else κ) ≤ V i)) := rfl

@[simp, grind =]
theorem isP2Admissible_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ κ₁ : ℝ} {a : ι → Bool}
    {p V : ι → ℝ} :
    IsP2Admissible e l P Θ α β γ κ κ₁ a p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, defaultAssetsMap e P Θ α β γ p V i - (if a i then κ₁ else 0) ≤ p i) ∧
        (∀ i, (if a i then l i else 0) ≤ p i) ∧
        (∀ i, defaultAssetsMap e P Θ α β γ p V i ≤ if a i then κ₁ else l i) ∧
        (∀ i, assetsMap e P Θ p V i - l i - (if a i then 0 else κ) ≤ V i) := Iff.rfl

/-- Modified equity operator `\check G_+(p, V) = (x(p, V) - l)^+ ∘ 1_{y(p, V) > l}`. -/
@[expose] noncomputable def checkGPos (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ)
    (p V : ι → ℝ) (i : ι) : ℝ :=
  if l i < defaultAssetsMap e P Θ α β γ p V i then max (assetsMap e P Θ p V i - l i) 0 else 0

/-- Definitional formula for `checkGPos`. -/
theorem checkGPos_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    checkGPos e l P Θ α β γ p V =
      fun i ↦ if l i < defaultAssetsMap e P Θ α β γ p V i then
        max (assetsMap e P Θ p V i - l i) 0 else 0 := rfl

@[simp, grind =]
theorem checkGPos_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) (i : ι) :
    checkGPos e l P Θ α β γ p V i =
      if l i < defaultAssetsMap e P Θ α β γ p V i then
        max (assetsMap e P Θ p V i - l i) 0 else 0 := rfl

/-- Every coordinate of `checkGPos` is nonnegative. -/
theorem checkGPos_nonneg (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    0 ≤ checkGPos e l P Θ α β γ p V := fun i ↦ by
  rw [checkGPos_apply]; split_ifs
  · exact le_max_right _ 0
  · exact le_rfl

/-- `checkGPos` is monotone in `(p, V)` when `P, Θ ≥ 0` and `β, γ ≥ 0`. -/
theorem checkGPos_mono {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {p₁ p₂ V₁ V₂ : ι → ℝ} (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    checkGPos e l P Θ α β γ p₁ V₁ ≤ checkGPos e l P Θ α β γ p₂ V₂ := fun i ↦ by
  have hy := defaultAssetsMap_mono e α hP hΘ hβ hγ hp hV i
  have hx := assetsMap_mono e hP hΘ hp hV i
  rw [checkGPos_apply, checkGPos_apply]
  split_ifs with h1 h2 h2
  · exact max_le_max_right 0 (sub_le_sub_right hx _)
  · exact absurd (h1.trans_le hy) h2
  · exact le_max_right _ 0
  · exact le_rfl

/-- Solution predicate for the **P2** fixed-point system `p = Φ₀(p, V)` and
`V = \check G_+(p, V)` on `[0, l] × ℝ_+^N`. -/
@[expose] def IsP2SystemSol (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
    V = checkGPos e l P Θ α β γ p V

/-- Definitional expansion of `IsP2SystemSol`. -/
theorem isP2SystemSol_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    IsP2SystemSol e l P Θ α β γ p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
        V = checkGPos e l P Θ α β γ p V) := rfl

@[simp, grind =]
theorem isP2SystemSol_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {p V : ι → ℝ} :
    IsP2SystemSol e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
        V = checkGPos e l P Θ α β γ p V := Iff.rfl

private lemma isP2SystemSol_snd_le_equityBoundVec [DecidableEq ι] {e l : ι → ℝ}
    {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {p V : ι → ℝ}
    (h : IsP2SystemSol e l P Θ α β γ p V) : V ≤ equityBoundVec e l P Θ := by
  have hs := isP2SystemSol_iff.mp h
  let y : ι → ℝ := fun i ↦ e i + (Pᵀ *ᵥ l) i - l i
  have hρT : Matrix.perronRoot Θᵀ < 1 := by
    rw [Matrix.perronRoot_transpose]; exact hΘ.perronRoot_lt_one_of_ne_one hEig
  have hv₁ : ∀ i, V i ≤ max (y i + (Θᵀ *ᵥ V) i) 0 := fun i ↦ by
    have hVi := congrFun hs.2.2.2 i
    rw [checkGPos_apply] at hVi; split_ifs at hVi
    · rw [hVi, assetsMap_apply]; refine max_le_max_right 0 ?_
      have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hs.1.2 i
      dsimp only [y]; linarith
    · rw [hVi]; exact le_max_right _ 0
  have hv₂ : ∀ i, max (y i + (Θᵀ *ᵥ equityBoundVec e l P Θ) i) 0 ≤ equityBoundVec e l P Θ i :=
    fun i ↦ by
      have hKi := congrFun (equityBoundVec_eq_add_mulVec e l P hΘ hEig) i
      have hΘK0 : 0 ≤ (Θᵀ *ᵥ equityBoundVec e l P Θ) i :=
        Matrix.mulVec_nonneg (fun a b ↦ hΘ.nonneg b a) (equityBoundVec_nonneg e l P hΘ hEig) i
      rw [hKi, Pi.add_apply]; refine max_le ?_ (add_nonneg (le_max_right _ 0) hΘK0)
      dsimp only [y]; linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
  exact Matrix.posPartLinearComparison (fun a b ↦ hΘ.nonneg b a) hρT le_rfl hv₁ hv₂

/-- Every solution `(p, V)` of `IsP2SystemSol` yields an admissible **P2** triple
`(1_{y(p,V) > l}, p, V)` at `κ = equityBoundMax e l P Θ`, `κ₁ = assetsBoundMax e l P Θ`. -/
theorem isP2Admissible_of_isP2SystemSol [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {p V : ι → ℝ} (h : IsP2SystemSol e l P Θ α β γ p V) :
    IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
      (fun i ↦ decide (l i < defaultAssetsMap e P Θ α β γ p V i)) p V := by
  have hs := isP2SystemSol_iff.mp h
  have hVK : V ≤ equityBoundVec e l P Θ := isP2SystemSol_snd_le_equityBoundVec hP hΘ hEig h
  have hK_eq := equityBoundVec_eq_add_mulVec e l P hΘ hEig
  refine isP2Admissible_iff.mpr ⟨hs.1, hs.2.1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hyx := defaultAssetsMap_le_assetsMap he hP hΘ.nonneg hα.2 hβ.2 hγ.2 hs.1.1 hs.2.1 i
    have hxκ := assetsMap_le_assetsBoundMax hP hΘ.nonneg hs.1.2 hVK i
    rw [assetsMap_apply] at hyx
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte]
      have hp0 : 0 ≤ p i := hs.1.1 i
      linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hpi := congrFun hs.2.2.1 i
      rw [phiZero_apply, ← defaultAssetsMap_apply] at hpi
      rw [hpi, min_eq_left (not_lt.mp hlt)]
  · by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte]
      have hpi := congrFun hs.2.2.1 i
      rw [phiZero_apply, ← defaultAssetsMap_apply] at hpi
      rw [hpi, min_eq_right hlt.le]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hs.1.1 i
  · by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte]
      have hyx := defaultAssetsMap_le_assetsMap he hP hΘ.nonneg hα.2 hβ.2 hγ.2 hs.1.1 hs.2.1 i
      rw [assetsMap_apply] at hyx
      exact hyx.trans (assetsMap_le_assetsBoundMax hP hΘ.nonneg hs.1.2 hVK i)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact not_lt.mp hlt
  · have hVi := congrFun hs.2.2.2 i
    rw [checkGPos_apply] at hVi
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte, sub_zero] at hVi ⊢; rw [hVi]; exact le_max_left _ 0
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hVi ⊢
      have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hs.1.2 i
      have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hVK i
      have hKi := congrFun hK_eq i
      rw [Pi.add_apply] at hKi
      have hKκ := equityBoundVec_le_equityBoundMax e l P Θ i
      rw [hVi, assetsMap_apply]
      linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]

private noncomputable def p2SystemOrderHom [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Set.Icc (0 : ι → ℝ) l × Set.Icc (0 : ι → ℝ) (equityBoundVec e l P Θ) →o
      Set.Icc (0 : ι → ℝ) l × Set.Icc (0 : ι → ℝ) (equityBoundVec e l P Θ) where
  toFun pv :=
    (⟨phiZero e l P Θ α β γ pv.1.1 pv.2.1,
        phiZero_mem_Icc he hl hP hΘ.nonneg hα hβ hγ pv.1.2.1 pv.2.2.1⟩,
      ⟨checkGPos e l P Θ α β γ pv.1.1 pv.2.1,
        checkGPos_nonneg e l P Θ α β γ pv.1.1 pv.2.1,
        fun i ↦ by
          have hKi := congrFun (equityBoundVec_eq_add_mulVec e l P hΘ hEig) i
          have hK0 := equityBoundVec_nonneg e l P hΘ hEig i
          rw [checkGPos_apply]; split_ifs
          · refine max_le ?_ hK0
            have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a)
              pv.1.2.2 i
            have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a)
              pv.2.2.2 i
            rw [hKi, Pi.add_apply, assetsMap_apply]
            linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
          · exact hK0⟩)
  monotone' _ _ hpv :=
    ⟨phiZero_mono hP hΘ.nonneg hβ hγ hpv.1 hpv.2,
      checkGPos_mono hP hΘ.nonneg hβ hγ hpv.1 hpv.2⟩

/-- Existence of the componentwise least solution of `IsP2SystemSol` via Knaster–Tarski on
`[0, l] × [0, K]`. -/
theorem exists_isLeast_isP2SystemSol {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ pv : (ι → ℝ) × (ι → ℝ),
      IsLeast {qw : (ι → ℝ) × (ι → ℝ) | IsP2SystemSol e l P Θ α β γ qw.1 qw.2} pv := by
  classical
  have hFactL : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  have hFactK : Fact ((0 : ι → ℝ) ≤ equityBoundVec e l P Θ) :=
    ⟨equityBoundVec_nonneg e l P hΘ hEig⟩
  let T := p2SystemOrderHom he hl hP hΘ hEig hα hβ hγ
  refine ⟨(T.lfp.1.1, T.lfp.2.1), ⟨?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq, isP2SystemSol_iff]
    have hfix := T.map_lfp
    exact ⟨T.lfp.1.2, T.lfp.2.2.1,
      (congrArg (fun x ↦ x.1.1) hfix).symm, (congrArg (fun x ↦ x.2.1) hfix).symm⟩
  · rintro ⟨p, V⟩ hpv
    have hpv' := Set.mem_ofPred_eq.mp hpv
    have hVK := isP2SystemSol_snd_le_equityBoundVec hP hΘ hEig hpv'
    have hs := isP2SystemSol_iff.mp hpv'
    exact T.lfp_le (a := (⟨p, hs.1⟩, ⟨V, hs.2.1, hVK⟩)) ⟨hs.2.2.1.symm.le, hs.2.2.2.symm.le⟩

private lemma isClosed_p2Slice (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ κ κ₁ : ℝ)
    (a : ι → Bool) :
    IsClosed {pv : (ι → ℝ) × (ι → ℝ) | IsP2Admissible e l P Θ α β γ κ κ₁ a pv.1 pv.2} := by
  have hp (i : ι) : Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ pv.1 i :=
    (continuous_apply i).comp continuous_fst
  have hV (i : ι) : Continuous fun pv : (ι → ℝ) × (ι → ℝ) ↦ pv.2 i :=
    (continuous_apply i).comp continuous_snd
  have h1 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | pv.1 ∈ Set.Icc 0 l} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | 0 ≤ pv.2} := isClosed_Ici.preimage continuous_snd
  have h3 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, defaultAssetsMap e P Θ α β γ pv.1 pv.2 i - (if a i then κ₁ else 0) ≤ pv.1 i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le
      ((continuous_defaultAssetsMap_coord e P Θ α β γ i).sub continuous_const) (hp i)
  have h4 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) | ∀ i, (if a i then l i else 0) ≤ pv.1 i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hp i)
  have h5 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, defaultAssetsMap e P Θ α β γ pv.1 pv.2 i ≤ if a i then κ₁ else l i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦
      isClosed_le (continuous_defaultAssetsMap_coord e P Θ α β γ i) continuous_const
  have h6 : IsClosed {pv : (ι → ℝ) × (ι → ℝ) |
      ∀ i, assetsMap e P Θ pv.1 pv.2 i - l i - (if a i then 0 else κ) ≤ pv.2 i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le
      (((continuous_assetsMap_coord e P Θ i).sub continuous_const).sub continuous_const) (hV i)
  simpa only [isP2Admissible_def, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Problem **P2** admits an optimal admissible triple attaining the global minimum of
`milpObjective f₁ f₂ f₃`. -/
theorem exists_isMinOn_p2Admissible [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ : ℝ} (f₁ f₂ f₃ : ι → ℝ) (hf₁ : ∀ i, 0 ≤ f₁ i) (hf₂ : ∀ i, 0 ≤ f₂ i)
    (hf₃ : ∀ i, 0 < f₃ i) (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j)
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    let S : Set ((ι → Bool) × (ι → ℝ) × (ι → ℝ)) :=
      {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
        apv.1 apv.2.1 apv.2.2}
    ∃ apv ∈ S, IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2) S apv := by
  classical
  intro S
  let κ := equityBoundMax e l P Θ
  let κ₁ := assetsBoundMax e l P Θ
  obtain ⟨⟨p₀, V₀⟩, hsys₀, _⟩ := exists_isLeast_isP2SystemSol he hl hP hΘ hEig hα.1 hβ.1 hγ.1
  let a₀ : ι → Bool := fun i ↦ decide (l i < defaultAssetsMap e P Θ α β γ p₀ V₀ i)
  have hadm₀ : IsP2Admissible e l P Θ α β γ κ κ₁ a₀ p₀ V₀ :=
    isP2Admissible_of_isP2SystemSol he hP hΘ hEig hα hβ hγ (Set.mem_ofPred_eq.mp hsys₀)
  let M₀ := milpObjective f₁ f₂ f₃ a₀ p₀ V₀
  let VBound : ι → ℝ := fun i ↦ M₀ / f₃ i
  let slice : (ι → Bool) → Set ((ι → ℝ) × (ι → ℝ)) :=
    fun a ↦ {pv | IsP2Admissible e l P Θ α β γ κ κ₁ a pv.1 pv.2 ∧
      milpObjective f₁ f₂ f₃ a pv.1 pv.2 ≤ M₀}
  have hclosed_slice : ∀ a, IsClosed (slice a) := fun a ↦ by
    simpa only [slice, Set.ofPred_and] using
      (isClosed_p2Slice e l P Θ α β γ κ κ₁ a).inter
        (isClosed_le (continuous_milpObjective f₁ f₂ f₃ a) continuous_const)
  have hcomp : ∀ a, IsCompact (slice a) := fun a ↦ by
    refine (isCompact_Icc (a := ((0 : ι → ℝ), (0 : ι → ℝ))) (b := (l, VBound))).of_isClosed_subset
      (hclosed_slice a) fun pv hpv ↦ ?_
    obtain ⟨hadm, hobj⟩ := Set.mem_ofPred_eq.mp hpv
    have h1 := isP2Admissible_iff.mp hadm
    refine ⟨⟨h1.1.1, h1.2.1⟩, ⟨h1.1.2, fun i ↦ ?_⟩⟩
    have hterm_nn : ∀ j, 0 ≤ f₁ j * (if a j then (1 : ℝ) else 0) + f₂ j * pv.1 j +
        f₃ j * pv.2 j := fun j ↦ by
      have ha0 : 0 ≤ (if a j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact add_nonneg (add_nonneg (mul_nonneg (hf₁ j) ha0) (mul_nonneg (hf₂ j) (h1.1.1 j)))
        (mul_nonneg (hf₃ j).le (h1.2.1 j))
    have hi_le : f₃ i * pv.2 i ≤
        f₁ i * (if a i then (1 : ℝ) else 0) + f₂ i * pv.1 i + f₃ i * pv.2 i := by
      have ha0 : 0 ≤ (if a i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith [mul_nonneg (hf₁ i) ha0, mul_nonneg (hf₂ i) (h1.1.1 i)]
    have hle_sum := hi_le.trans (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i))
    exact (le_div_iff₀' (hf₃ i)).mpr (hle_sum.trans hobj)
  have hmin_slice : ∀ a : ι → Bool, (slice a).Nonempty →
      ∃ pv ∈ slice a, IsMinOn (fun pv ↦ milpObjective f₁ f₂ f₃ a pv.1 pv.2) (slice a) pv :=
    fun a hne ↦ (hcomp a).exists_isMinOn hne (continuous_milpObjective f₁ f₂ f₃ a).continuousOn
  let active : Finset (ι → Bool) := Finset.univ.filter fun a ↦ (slice a).Nonempty
  have hadm₀_slice : (p₀, V₀) ∈ slice a₀ := Set.mem_ofPred_eq.mpr ⟨hadm₀, le_rfl⟩
  have hactive_ne : active.Nonempty :=
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ⟨(p₀, V₀), hadm₀_slice⟩⟩⟩
  let pick : (ι → Bool) → (ι → ℝ) × (ι → ℝ) := fun a ↦
    if h : (slice a).Nonempty then (hmin_slice a h).choose else (0, 0)
  have hpick_spec : ∀ a ∈ active,
      pick a ∈ slice a ∧ IsMinOn (fun pv ↦ milpObjective f₁ f₂ f₃ a pv.1 pv.2) (slice a) (pick a) :=
    fun a ha ↦ by
      have hne : (slice a).Nonempty := (Finset.mem_filter.mp ha).2
      simpa [pick, hne] using (hmin_slice a hne).choose_spec
  obtain ⟨aOpt, haOpt_mem, haOpt_min⟩ := Finset.exists_min_image active
    (fun a ↦ milpObjective f₁ f₂ f₃ a (pick a).1 (pick a).2) hactive_ne
  refine ⟨(aOpt, pick aOpt),
    Set.mem_ofPred_eq.mpr (Set.mem_ofPred_eq.mp (hpick_spec aOpt haOpt_mem).1).1, ?_⟩
  rintro ⟨a, p, V⟩ hapv
  have hapv' := Set.mem_ofPred_eq.mp hapv
  have hopt_le_M₀ : milpObjective f₁ f₂ f₃ aOpt (pick aOpt).1 (pick aOpt).2 ≤ M₀ :=
    (Set.mem_ofPred_eq.mp (hpick_spec aOpt haOpt_mem).1).2
  by_cases hM₀ : milpObjective f₁ f₂ f₃ a p V ≤ M₀
  · have ha_act : a ∈ active := Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, ⟨(p, V), Set.mem_ofPred_eq.mpr ⟨hapv', hM₀⟩⟩⟩
    have hsub_le := (hpick_spec a ha_act).2 (Set.mem_ofPred_eq.mpr ⟨hapv', hM₀⟩)
    exact (haOpt_min a ha_act).trans hsub_le
  · exact hopt_le_M₀.trans (lt_of_not_ge hM₀).le

/-- Any optimal triple `(a, p, V)` of Problem **P2** satisfies
`p = (1 - a) ∘ y(p, V) + a ∘ l` (with `y = defaultAssetsMap`). -/
theorem p2Opt_vec_eq {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ κ₁ : ℝ}
    {f₁ f₂ f₃ : ι → ℝ} (hf₂ : ∀ i, 0 < f₂ i) (he : 0 ≤ e)
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP2Admissible e l P Θ α β γ κ κ₁ a p V)
    (hopt : IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP2Admissible e l P Θ α β γ κ κ₁ apv.1 apv.2.1 apv.2.2} (a, p, V)) :
    p = fun i ↦ if a i then l i else defaultAssetsMap e P Θ α β γ p V i := by
  classical
  have h1 := isP2Admissible_iff.mp hadm
  ext j
  by_cases haj : a j = true
  · simp only [haj, ↓reduceIte]
    have h36 := h1.2.2.2.1 j
    simp only [haj, ↓reduceIte] at h36
    exact le_antisymm (h1.1.2 j) h36
  · have haf : a j = false := Bool.eq_false_iff.mpr haj
    simp only [haf, Bool.false_eq_true, ↓reduceIte]
    have h35 := h1.2.2.1 j
    simp only [haf, Bool.false_eq_true, ↓reduceIte, sub_zero] at h35
    refine le_antisymm ?_ h35
    by_contra! hlt
    let q := defaultAssetsMap e P Θ α β γ p V j
    have hq0 : 0 ≤ q := defaultAssetsMap_nonneg he hP hΘ hα hβ hγ h1.1.1 h1.2.1 j
    let p' := Function.update p j q
    have hp'p : p' ≤ p := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [p', Function.update_self]; exact hlt.le
      · simp [p', hij]
    have hadm' : IsP2Admissible e l P Θ α β γ κ κ₁ a p' V := by
      refine isP2Admissible_iff.mpr ⟨⟨fun i ↦ ?_, fun i ↦ (hp'p i).trans (h1.1.2 i)⟩, h1.2.1,
        fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [p', hq0]
        · simpa [p', hij] using h1.1.1 i
      · have hy := defaultAssetsMap_mono e α hP hΘ hβ hγ hp'p (le_rfl : V ≤ V) i
        by_cases hij : i = j
        · subst hij
          simp only [p', Function.update_self, haf, Bool.false_eq_true, ↓reduceIte, sub_zero]
          exact hy
        · simp only [p', Function.update_of_ne hij]
          exact (sub_le_sub_right hy _).trans (h1.2.2.1 i)
      · by_cases hij : i = j
        · subst hij; simp [p', haf, hq0]
        · simpa [p', hij] using h1.2.2.2.1 i
      · exact (defaultAssetsMap_mono e α hP hΘ hβ hγ hp'p (le_rfl : V ≤ V) i).trans
          (h1.2.2.2.2.1 i)
      · exact (sub_le_sub_right (sub_le_sub_right
          (assetsMap_mono e hP hΘ hp'p (le_rfl : V ≤ V) i) _) _).trans (h1.2.2.2.2.2 i)
    have hlt_obj := (milpObjective_update_lt f₁ f₂ f₃ j a p V).2.2.2.1 q (hf₂ j) hlt
    have hmem' : (a, p', V) ∈
        {apv | IsP2Admissible e l P Θ α β γ κ κ₁ apv.1 apv.2.1 apv.2.2} :=
      Set.mem_ofPred_eq.mpr hadm'
    linarith [show milpObjective f₁ f₂ f₃ a p V ≤ milpObjective f₁ f₂ f₃ a p' V from hopt hmem']

/-- Any optimal triple `(a, p, V)` of Problem **P2** at `κ = equityBoundMax e l P Θ` satisfies
`V ≤ K = equityBoundVec e l P Θ`. -/
theorem p2Opt_snd_le_equityBoundVec [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    {α β γ κ₁ : ℝ} {f₁ f₂ f₃ : ι → ℝ} (hf₃ : ∀ i, 0 < f₃ i)
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (hγ : 0 ≤ γ)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ a p V)
    (hopt : IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ apv.1 apv.2.1 apv.2.2}
      (a, p, V)) :
    V ≤ equityBoundVec e l P Θ := by
  have h1 := isP2Admissible_iff.mp hadm
  let K := equityBoundVec e l P Θ
  have hK0 : 0 ≤ K := equityBoundVec_nonneg e l P hΘ hEig
  have hK_eq := equityBoundVec_eq_add_mulVec e l P hΘ hEig
  let V' : ι → ℝ := fun i ↦ min (V i) (K i)
  have hV'V : V' ≤ V := fun i ↦ min_le_left _ _
  have hV'K : V' ≤ K := fun i ↦ min_le_right _ _
  have hy_mono : defaultAssetsMap e P Θ α β γ p V' ≤ defaultAssetsMap e P Θ α β γ p V :=
    fun i ↦ by
      have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hV'V i
      rw [defaultAssetsMap_apply, defaultAssetsMap_apply]; nlinarith
  have hadm' : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ a p V' := by
    refine isP2Admissible_iff.mpr ⟨h1.1, fun i ↦ le_min (h1.2.1 i) (hK0 i),
      fun i ↦ (sub_le_sub_right (hy_mono i) _).trans (h1.2.2.1 i), h1.2.2.2.1,
      fun i ↦ (hy_mono i).trans (h1.2.2.2.2.1 i), fun i ↦ ?_⟩
    by_cases hVK : V i ≤ K i
    · have hx := assetsMap_mono e hP hΘ.nonneg (le_rfl : p ≤ p) hV'V i
      rw [show V' i = V i from min_eq_left hVK]
      exact (sub_le_sub_right (sub_le_sub_right hx _) _).trans (h1.2.2.2.2.2 i)
    · have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) h1.1.2 i
      have hΘV' := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hV'K i
      have hKi := congrFun hK_eq i; rw [Pi.add_apply] at hKi
      have hκ0 : 0 ≤ if a i then (0 : ℝ) else equityBoundMax e l P Θ := by
        split_ifs <;> [exact le_rfl; exact equityBoundMax_nonneg e l P Θ]
      rw [show V' i = K i from min_eq_right (le_of_not_ge hVK), assetsMap_apply]
      linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
  have hobj_le : milpObjective f₁ f₂ f₃ a p V ≤ milpObjective f₁ f₂ f₃ a p V' :=
    hopt ((Set.mem_ofPred_eq (x := (a, p, V'))).mpr hadm')
  by_contra hnot
  obtain ⟨j, hj⟩ : ∃ j, K j < V j := by by_contra hle; push Not at hle; exact hnot hle
  have hV'j : V' j < V j := (min_le_right _ _).trans_lt hj
  have hobj_lt : milpObjective f₁ f₂ f₃ a p V' < milpObjective f₁ f₂ f₃ a p V := by
    rw [milpObjective_def, milpObjective_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (hV'V i) (hf₃ i).le]
    · linarith [mul_lt_mul_of_pos_left hV'j (hf₃ j)]
  linarith

/-- Any optimal triple `(a, p, V)` of Problem **P2** at `κ = equityBoundMax e l P Θ` satisfies
`V = a ∘ (x(p, V) - l)^+`. -/
theorem p2Opt_equity_eq [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ₁ : ℝ}
    {f₁ f₂ f₃ : ι → ℝ} (hf₃ : ∀ i, 0 < f₃ i)
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (hγ : 0 ≤ γ)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ a p V)
    (hopt : IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ apv.1 apv.2.1 apv.2.2}
      (a, p, V)) :
    V = fun i ↦ if a i then max (assetsMap e P Θ p V i - l i) 0 else 0 := by
  have h1 := isP2Admissible_iff.mp hadm
  have hVK := p2Opt_snd_le_equityBoundVec hf₃ hP hΘ hEig hγ hadm hopt
  have hK_eq := equityBoundVec_eq_add_mulVec e l P hΘ hEig
  ext j
  have hlow : (if a j then max (assetsMap e P Θ p V j - l j) 0 else 0) ≤ V j := by
    by_cases haj : a j = true
    · have h38 := h1.2.2.2.2.2 j
      simp only [haj, ↓reduceIte, sub_zero] at h38 ⊢; exact max_le h38 (h1.2.1 j)
    · have haf : a j = false := Bool.eq_false_iff.mpr haj
      simp only [haf, Bool.false_eq_true, ↓reduceIte]; exact h1.2.1 j
  refine le_antisymm ?_ hlow
  by_contra! hlt
  let w : ℝ := if a j then max (assetsMap e P Θ p V j - l j) 0 else 0
  have hw0 : 0 ≤ w := by
    dsimp only [w]; split_ifs
    · exact le_max_right _ 0
    · exact le_rfl
  let V' := Function.update V j w
  have hV'V : V' ≤ V := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp only [V', Function.update_self]; exact hlt.le
    · simp [V', hij]
  have hy_mono : defaultAssetsMap e P Θ α β γ p V' ≤ defaultAssetsMap e P Θ α β γ p V :=
    fun i ↦ by
      have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hV'V i
      rw [defaultAssetsMap_apply, defaultAssetsMap_apply]; nlinarith
  have hadm' : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) κ₁ a p V' := by
    refine isP2Admissible_iff.mpr ⟨h1.1, fun i ↦ ?_,
      fun i ↦ (sub_le_sub_right (hy_mono i) _).trans (h1.2.2.1 i), h1.2.2.2.1,
      fun i ↦ (hy_mono i).trans (h1.2.2.2.2.1 i), fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [V', hw0]
      · simpa [V', hij] using h1.2.1 i
    · have hx : assetsMap e P Θ p V' i ≤ assetsMap e P Θ p V i :=
        assetsMap_mono e hP hΘ.nonneg (le_rfl : p ≤ p) hV'V i
      by_cases hij : i = j
      · subst hij
        have hV'i : V' i = w := Function.update_self i w V
        rw [hV'i]
        by_cases hai : a i = true
        · simp only [w, hai, ↓reduceIte, sub_zero]
          exact (sub_le_sub_right hx (l i)).trans (le_max_left _ 0)
        · have haf : a i = false := Bool.eq_false_iff.mpr hai
          simp only [w, haf, Bool.false_eq_true, ↓reduceIte]
          have hPp := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) h1.1.2 i
          have hΘV := Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a)
            hVK i
          have hKi := congrFun hK_eq i
          rw [Pi.add_apply] at hKi
          have hKκ := equityBoundVec_le_equityBoundMax e l P Θ i
          have hx_exp : assetsMap e P Θ p V i = e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := rfl
          linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
      · simp only [V', Function.update_of_ne hij]
        exact (sub_le_sub_right (sub_le_sub_right hx _) _).trans (h1.2.2.2.2.2 i)
  have hlt_obj := (milpObjective_update_lt f₁ f₂ f₃ j a p V).2.2.2.2.2 w (hf₃ j) hlt
  linarith [show milpObjective f₁ f₂ f₃ a p V ≤ milpObjective f₁ f₂ f₃ a p V' from
    hopt ((Set.mem_ofPred_eq (x := (a, p, V'))).mpr hadm')]

/-- Any optimal triple `(a, p, V)` of Problem **P2** with `0 ≤ κ` and positive weights `f₁, f₂`
satisfies `a = 1_{y(p, V) > l}` and `p = Φ₀(p, V)`. -/
theorem p2Opt_binary_eq_decide {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ κ κ₁ : ℝ}
    {f₁ f₂ f₃ : ι → ℝ} (hf₁ : ∀ i, 0 < f₁ i) (hf₂ : ∀ i, 0 < f₂ i)
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP2Admissible e l P Θ α β γ κ κ₁ a p V)
    (hopt : IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP2Admissible e l P Θ α β γ κ κ₁ apv.1 apv.2.1 apv.2.2} (a, p, V)) :
    (a = fun i ↦ decide (l i < defaultAssetsMap e P Θ α β γ p V i)) ∧
      p = phiZero e l P Θ α β γ p V := by
  classical
  have h1 := isP2Admissible_iff.mp hadm
  have ha : a = fun i ↦ decide (l i < defaultAssetsMap e P Θ α β γ p V i) := by
    ext j
    by_cases hlt : l j < defaultAssetsMap e P Θ α β γ p V j
    · simp only [hlt, decide_true]
      by_contra hfalse
      have haf : a j = false := Bool.eq_false_iff.mpr hfalse
      have h37 := h1.2.2.2.2.1 j
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h37; linarith
    · simp only [hlt, decide_false]
      have hy_le : defaultAssetsMap e P Θ α β γ p V j ≤ l j := not_lt.mp hlt
      cases haj : a j
      · rfl
      · exfalso
        have hpj : p j = l j := by
          have h36 := h1.2.2.2.1 j
          simp only [haj, ↓reduceIte] at h36; exact le_antisymm (h1.1.2 j) h36
        let a' := Function.update a j false
        have hadm' : IsP2Admissible e l P Θ α β γ κ κ₁ a' p V := by
          refine isP2Admissible_iff.mpr ⟨h1.1, h1.2.1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
            fun i ↦ ?_⟩
          · by_cases hij : i = j
            · subst hij; simpa [a', hpj] using hy_le
            · simpa [a', hij] using h1.2.2.1 i
          · by_cases hij : i = j
            · subst hij; simpa [a'] using h1.1.1 i
            · simpa [a', hij] using h1.2.2.2.1 i
          · by_cases hij : i = j
            · subst hij; simpa [a'] using hy_le
            · simpa [a', hij] using h1.2.2.2.2.1 i
          · by_cases hij : i = j
            · subst hij; have h38 := h1.2.2.2.2.2 i
              simp only [haj, ↓reduceIte, sub_zero] at h38
              simp only [a', Function.update_self, Bool.false_eq_true, ↓reduceIte]
              exact (sub_le_self _ hκ).trans h38
            · simpa [a', hij] using h1.2.2.2.2.2 i
        have hlt_obj := (milpObjective_update_lt f₁ f₂ f₃ j a p V).2.1 (hf₁ j) haj
        linarith [show milpObjective f₁ f₂ f₃ a p V ≤ milpObjective f₁ f₂ f₃ a' p V from
          hopt ((Set.mem_ofPred_eq (x := (a', p, V))).mpr hadm')]
  have hp : p = phiZero e l P Θ α β γ p V := by
    have hp_vec := p2Opt_vec_eq hf₂ he hP hΘ hα hβ hγ hadm hopt
    ext i; rw [congrFun hp_vec i, phiZero_apply, ← defaultAssetsMap_apply, congrFun ha i]
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte, min_eq_right hlt.le]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_left (not_lt.mp hlt)]
  exact ⟨ha, hp⟩

/-- Any optimal triple `(a, p, V)` of Problem **P2** at `κ = equityBoundMax e l P Θ`,
`κ₁ = assetsBoundMax e l P Θ` yields the componentwise least solution `(p, V)` of `IsP2SystemSol`,
satisfies `(p, V) ≤ (p_*, V_*)`, and coincides with `(p_*, V_*)` whenever `y(p, V) i ≠ l i` for
all `i`. -/
theorem p2Opt_isLeast_isP2SystemSol_and_le_minimalClearingPair [DecidableEq ι]
    {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {f₁ f₂ f₃ : ι → ℝ}
    (hf₁ : ∀ i, 0 < f₁ i) (hf₂ : ∀ i, 0 < f₂ i) (hf₃ : ∀ i, 0 < f₃ i)
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {a : ι → Bool} {p V : ι → ℝ}
    (hadm : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
      a p V)
    (hopt : IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2)
      {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
        apv.1 apv.2.1 apv.2.2}
      (a, p, V)) :
    IsLeast {pv : (ι → ℝ) × (ι → ℝ) | IsP2SystemSol e l P Θ α β γ pv.1 pv.2} (p, V) ∧
      p ≤ minimalClearingVector e l P Θ α β γ ∧
      V ≤ equitySol e l P Θ (minimalClearingVector e l P Θ α β γ) ∧
      ((∀ i, defaultAssetsMap e P Θ α β γ p V i ≠ l i) →
        (p, V) = minimalClearingPair e l P Θ α β γ) := by
  have h1 := isP2Admissible_iff.mp hadm
  obtain ⟨ha, hp⟩ := p2Opt_binary_eq_decide hf₁ hf₂ he hP hΘ.nonneg hα.1 hβ.1 hγ.1
    (equityBoundMax_nonneg e l P Θ) hadm hopt
  have hV := p2Opt_equity_eq hf₃ hP hΘ hEig hγ.1 hadm hopt
  have hsys : IsP2SystemSol e l P Θ α β γ p V := by
    refine isP2SystemSol_iff.mpr ⟨h1.1, h1.2.1, hp, funext fun i ↦ ?_⟩
    rw [congrFun hV i, congrFun ha i, checkGPos_apply]
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · simp only [hlt, decide_true, ↓reduceIte]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨p₀, V₀⟩, hleast₀⟩ := exists_isLeast_isP2SystemSol he hl hP hΘ hEig hα.1 hβ.1 hγ.1
  have hpv₀_le : (p₀, V₀) ≤ (p, V) := hleast₀.2 (Set.mem_ofPred_eq.mpr hsys)
  let a₀ : ι → Bool := fun i ↦ decide (l i < defaultAssetsMap e P Θ α β γ p₀ V₀ i)
  have hadm₀ : IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
      a₀ p₀ V₀ :=
    isP2Admissible_of_isP2SystemSol he hP hΘ hEig hα hβ hγ (Set.mem_ofPred_eq.mp hleast₀.1)
  have ha₀_le : a₀ ≤ a := fun i ↦ by
    rw [congrFun ha i]
    have hy : defaultAssetsMap e P Θ α β γ p₀ V₀ i ≤ defaultAssetsMap e P Θ α β γ p V i :=
      defaultAssetsMap_mono e α hP hΘ.nonneg hβ.1 hγ.1 hpv₀_le.1 hpv₀_le.2 i
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p₀ V₀ i
    · change decide (l i < defaultAssetsMap e P Θ α β γ p₀ V₀ i) ≤
        decide (l i < defaultAssetsMap e P Θ α β γ p V i)
      rw [decide_eq_true hlt, decide_eq_true (hlt.trans_le hy)]
    · change decide (l i < defaultAssetsMap e P Θ α β γ p₀ V₀ i) ≤
        decide (l i < defaultAssetsMap e P Θ α β γ p V i)
      rw [decide_eq_false hlt]; exact Bool.false_le _
  have hmem₀ : (a₀, p₀, V₀) ∈
      {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ) (assetsBoundMax e l P Θ)
        apv.1 apv.2.1 apv.2.2} := Set.mem_ofPred_eq.mpr hadm₀
  have hobj_le : milpObjective f₁ f₂ f₃ a p V ≤ milpObjective f₁ f₂ f₃ a₀ p₀ V₀ := hopt hmem₀
  have hpv_eq : (p, V) = (p₀, V₀) := by
    by_contra hne
    have hlt_coord : ∃ i, p₀ i < p i ∨ V₀ i < V i := by
      by_contra hnot; push Not at hnot
      exact hne (Prod.ext (funext fun i ↦ le_antisymm (hnot i).1 (hpv₀_le.1 i))
        (funext fun i ↦ le_antisymm (hnot i).2 (hpv₀_le.2 i)))
    have hlt_obj : milpObjective f₁ f₂ f₃ a₀ p₀ V₀ < milpObjective f₁ f₂ f₃ a p V := by
      refine milpObjective_lt_of_le_of_exists_lt f₁ f₂ f₃ (fun i ↦ (hf₁ i).le)
        (fun i ↦ (hf₂ i).le) (fun i ↦ (hf₃ i).le) ha₀_le hpv₀_le.1 hpv₀_le.2 ?_
      obtain ⟨i, hi | hi⟩ := hlt_coord
      · exact ⟨i, Or.inr (Or.inl ⟨hi, hf₂ i⟩)⟩
      · exact ⟨i, Or.inr (Or.inr ⟨hi, hf₃ i⟩)⟩
    linarith
  have hleast : IsLeast {pv : (ι → ℝ) × (ι → ℝ) | IsP2SystemSol e l P Θ α β γ pv.1 pv.2}
      (p, V) := hpv_eq.symm ▸ hleast₀
  have hmin_sys := isLeast_minimalSystemSol he hl hP hΘ hEig hα hβ hγ
  have hmin_sol := isMinimalSystemSol_iff.mp (Set.mem_ofPred_eq.mp hmin_sys.1)
  have hp_min_le_K : (minimalClearingPair e l P Θ α β γ).2 ≤ equityBoundVec e l P Θ := by
    rw [minimalClearingPair_def]; exact equitySol_le_equityBoundVec hP hΘ hEig hmin_sol.1.2
  have hFactL : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  have hFactK : Fact ((0 : ι → ℝ) ≤ equityBoundVec e l P Θ) :=
    ⟨equityBoundVec_nonneg e l P hΘ hEig⟩
  let T := p2SystemOrderHom he hl hP hΘ hEig hα.1 hβ.1 hγ.1
  let minPairSub : Set.Icc (0 : ι → ℝ) l × Set.Icc (0 : ι → ℝ) (equityBoundVec e l P Θ) :=
    (⟨(minimalClearingPair e l P Θ α β γ).1, hmin_sol.1⟩,
      ⟨(minimalClearingPair e l P Θ α β γ).2, hmin_sol.2.1, hp_min_le_K⟩)
  have hpre_min : T minPairSub ≤ minPairSub := by
    refine ⟨hmin_sol.2.2.1.symm.le, fun i ↦ ?_⟩
    have hVi := congrFun hmin_sol.2.2.2 i
    have hpi := congrFun hmin_sol.2.2.1 i
    rw [phiZero_apply, ← defaultAssetsMap_apply] at hpi
    rw [equityMapPos_apply] at hVi
    change checkGPos e l P Θ α β γ (minimalClearingPair e l P Θ α β γ).1
      (minimalClearingPair e l P Θ α β γ).2 i ≤ (minimalClearingPair e l P Θ α β γ).2 i
    rw [checkGPos_apply]; split_ifs with hlt
    · have hpi_eq : (minimalClearingPair e l P Θ α β γ).1 i = l i := by
        rw [hpi, min_eq_right hlt.le]
      simp only [hpi_eq, ↓reduceIte] at hVi; rw [assetsMap_apply, hVi]
    · exact hmin_sol.2.1 i
  have hlfp_le : T.lfp ≤ minPairSub := T.lfp_le hpre_min
  have h_eq_lfp : (p, V) = (T.lfp.1.1, T.lfp.2.1) := by
    have hlfp_mem : (T.lfp.1.1, T.lfp.2.1) ∈
        {pv : (ι → ℝ) × (ι → ℝ) | IsP2SystemSol e l P Θ α β γ pv.1 pv.2} := by
      rw [Set.mem_ofPred_eq, isP2SystemSol_iff]
      have hfix := T.map_lfp
      exact ⟨T.lfp.1.2, T.lfp.2.2.1,
        (congrArg (fun x ↦ x.1.1) hfix).symm, (congrArg (fun x ↦ x.2.1) hfix).symm⟩
    have hVK_pv := isP2SystemSol_snd_le_equityBoundVec hP hΘ hEig hsys
    have hpre_pv : T (⟨p, h1.1⟩, ⟨V, h1.2.1, hVK_pv⟩) ≤ (⟨p, h1.1⟩, ⟨V, h1.2.1, hVK_pv⟩) :=
      ⟨hp.symm.le, hsys.2.2.2.symm.le⟩
    exact le_antisymm (hleast.2 hlfp_mem) (T.lfp_le hpre_pv)
  have hpv_le_min : (p, V) ≤ minimalClearingPair e l P Θ α β γ := h_eq_lfp ▸ hlfp_le
  refine ⟨hleast, by simpa [minimalClearingPair_def] using hpv_le_min.1,
    by simpa [minimalClearingPair_def] using hpv_le_min.2, fun hne ↦ ?_⟩
  have hmin_sol_pv : IsMinimalSystemSol e l P Θ α β γ p V := by
    refine isMinimalSystemSol_iff.mpr ⟨h1.1, h1.2.1, hp, ?_⟩
    ext i
    have hGi := congrFun hsys.2.2.2 i
    rw [checkGPos_apply] at hGi
    rw [equityMapPos_apply, hGi]
    have hpi := congrFun hp i
    rw [phiZero_apply, ← defaultAssetsMap_apply] at hpi
    by_cases hlt : l i < defaultAssetsMap e P Θ α β γ p V i
    · have hpi_eq : p i = l i := by rw [hpi, min_eq_right hlt.le]
      simp only [hlt, hpi_eq, ↓reduceIte, assetsMap_apply]
    · have hlt' : defaultAssetsMap e P Θ α β γ p V i < l i :=
        lt_of_le_of_ne (not_lt.mp hlt) (hne i)
      have hpi_ne : p i ≠ l i := by rw [hpi, min_eq_left hlt'.le]; exact hlt'.ne
      simp only [hlt, hpi_ne, ↓reduceIte]
  exact le_antisymm hpv_le_min (hmin_sys.2 (Set.mem_ofPred_eq.mpr hmin_sol_pv))

/-- Genuine 2-bank network satisfying all standing assumptions (`0 < e`, `0 ≤ l^{ij}`, `l^{ii} = 0`,
`Θ` row-substochastic without eigenvalue `1`, `α, β, γ ∈ (0, 1)`, `f₁, f₂, f₃ > 0`) on which
Problem **P2** has an optimal triple and every optimal triple `(a, p, V)` satisfies
`p ≠ (1 - a) ∘ x(p, V) + a ∘ l` (disproving the literal `x`-formula in place of `y`). -/
theorem p2Opt_vec_ne_assets_erratum :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ) (α β γ : ℝ)
      (f₁ f₂ f₃ : Fin 2 → ℝ),
      (∀ i, 0 < e i) ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ γ ∈ Set.Ioo 0 1 ∧
        (∀ i, 0 < f₁ i) ∧ (∀ i, 0 < f₂ i) ∧ (∀ i, 0 < f₃ i) ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        let S : Set ((Fin 2 → Bool) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
          {apv | IsP2Admissible e l P Θ α β γ (equityBoundMax e l P Θ)
            (assetsBoundMax e l P Θ) apv.1 apv.2.1 apv.2.2}
        (∃ apv ∈ S,
          IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2) S apv) ∧
        ∀ (a : Fin 2 → Bool) (p V : Fin 2 → ℝ),
          (a, p, V) ∈ S →
          IsMinOn (fun apv ↦ milpObjective f₁ f₂ f₃ apv.1 apv.2.1 apv.2.2) S (a, p, V) →
          p ≠ fun i ↦ if a i then l i else assetsMap e P Θ p V i := by
  let e : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let lMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let l := totalLiabilities lMat
  let P := relativeLiabilities lMat
  have hl (i : Fin 2) : l i = 1 := by
    fin_cases i <;> simp [l, lMat, totalLiabilities_apply, Fin.sum_univ_two]
  have hP (i j : Fin 2) : P i j = if i = j then 0 else 1 := by
    fin_cases i <;> fin_cases j <;> simp [P, relativeLiabilities_apply, lMat]
  have he_pos (i : Fin 2) : 0 < e i := by norm_num [e]
  have hl0 : 0 ≤ l := fun i ↦ by change 0 ≤ l i; rw [hl i]; norm_num
  have hPnn (i j : Fin 2) : 0 ≤ P i j := by rw [hP i j]; split_ifs <;> norm_num
  have hΘ : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsRowSubstochastic := Matrix.isRowSubstochastic_zero
  have hEig (v : Fin 2 → ℝ) (h : (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v) : v = 0 :=
    by simpa using h.symm
  let f : Fin 2 → ℝ := fun _ ↦ 1
  have hf_pos (i : Fin 2) : 0 < f i := zero_lt_one
  refine ⟨e, lMat, 0, 1 / 2, 1 / 2, 1 / 2, f, f, f, he_pos,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [lMat],
    fun i ↦ by fin_cases i <;> norm_num [lMat], hΘ, hEig,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hf_pos, hf_pos, hf_pos, exists_isMinOn_p2Admissible f f f (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) hf_pos (fun i ↦ (he_pos i).le) hl0
      hPnn hΘ hEig ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    fun a p V hmem hopt heq ↦ ?_⟩
  have hadm : IsP2Admissible e l P 0 (1 / 2) (1 / 2) (1 / 2) (equityBoundMax e l P 0)
      (assetsBoundMax e l P 0) a p V := Set.mem_ofPred_eq.mp hmem
  have h1 := isP2Admissible_iff.mp hadm
  have hbin : a = fun i ↦ decide (l i < defaultAssetsMap e P 0 (1 / 2) (1 / 2) (1 / 2) p V i) :=
    (p2Opt_binary_eq_decide hf_pos hf_pos (fun i ↦ (he_pos i).le) hPnn hΘ.nonneg
      (by norm_num) (by norm_num) (by norm_num) (equityBoundMax_nonneg e l P 0) hadm hopt).1
  have hrep : p = fun i ↦
      if a i then l i else defaultAssetsMap e P 0 (1 / 2) (1 / 2) (1 / 2) p V i :=
    p2Opt_vec_eq hf_pos (fun i ↦ (he_pos i).le) hPnn hΘ.nonneg
      (by norm_num) (by norm_num) (by norm_num) hadm hopt
  have hP0 : (Pᵀ *ᵥ p) 0 = p 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
  have hy0 : defaultAssetsMap e P 0 (1 / 2) (1 / 2) (1 / 2) p V 0 = 1 / 2 * (1 / 4 + p 1) := by
    simp [defaultAssetsMap_apply, e, hP0]; ring
  have hy0_lt : defaultAssetsMap e P 0 (1 / 2) (1 / 2) (1 / 2) p V 0 < l 0 := by
    have hp1_le : p 1 ≤ 1 := hl 1 ▸ h1.1.2 1
    rw [hy0, hl 0]; linarith
  have ha0 : a 0 = false := by rw [congrFun hbin 0]; exact decide_eq_false (not_lt.mpr hy0_lt.le)
  have hrep0 := congrFun hrep 0; have heq0 := congrFun heq 0
  simp only [ha0, Bool.false_eq_true, ↓reduceIte] at hrep0 heq0
  have hx0 : assetsMap e P 0 p V 0 = 1 / 4 + p 1 := by simp [assetsMap_apply, e, hP0]
  have hp1_nn : 0 ≤ p 1 := h1.1.1 1
  rw [hy0] at hrep0; rw [hx0] at heq0; linarith

end ProblemP2

end Papers.arxiv_2212_13188
