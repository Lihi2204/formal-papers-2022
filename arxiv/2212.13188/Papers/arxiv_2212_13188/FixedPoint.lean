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

public import Papers.arxiv_2212_13188.EquityAnalysis

import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Point Characterization of Clearing Pairs (`arXiv:2212.13188`, §2)

Fixed-point characterization of the set `S` of clearing vectors via the $2^N$ binary-indexed
monotone maps `F_b` (Theorem 2.3 / `\label{RV_t1}`), existence and extremality of the minimal and
maximal clearing pairs `(p_*, V_*)` and `(p*, V*)` (Corollary 2.4 / `\label{RV_c1}`), and
characterization of `(p*, V*)` and `(p_*, V_*)` as extremal solutions of their respective
two-vector fixed-point systems (`arXiv:2212.13188v1`,
`Kabanov-Sidorenko.tex`, lines 244–333).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. Bounds and monotonicity of `Φ₀`, `Φ₁`, `Φ_b`, and `F_b` -/

section PriorityMaps

variable {ι : Type*} [Fintype ι]

private lemma default_le_assets {e : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) (i : ι) :
    0 ≤ α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i ∧
      α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := by
  have hPp0 : 0 ≤ (Pᵀ *ᵥ p) i := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hp i
  have hΘV0 : 0 ≤ (Θᵀ *ᵥ V) i := Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hV i
  refine ⟨add_nonneg (add_nonneg (mul_nonneg hα.1 (he i)) (mul_nonneg hβ.1 hPp0))
    (mul_nonneg hγ.1 hΘV0), ?_⟩
  exact add_le_add (add_le_add (mul_le_of_le_one_left (he i) hα.2)
    (mul_le_of_le_one_left hPp0 hβ.2)) (mul_le_of_le_one_left hΘV0 hγ.2)

/-- `Φ₀(p, V) ∈ [0, l]` whenever `0 ≤ e, l, p, V`, `P, Θ ≥ 0`, and `α, β, γ ≥ 0`. -/
theorem phiZero_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    phiZero e l P Θ α β γ p V ∈ Set.Icc 0 l := by
  refine ⟨fun i ↦ ?_, fun i ↦ min_le_right _ _⟩
  have hPp0 : 0 ≤ (Pᵀ *ᵥ p) i := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hp i
  have hΘV0 : 0 ≤ (Θᵀ *ᵥ V) i := Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hV i
  exact le_min (add_nonneg (add_nonneg (mul_nonneg hα (he i)) (mul_nonneg hβ hPp0))
    (mul_nonneg hγ hΘV0)) (hl i)

/-- `Φ₁(p, V) ∈ [0, l]` under the standing network hypotheses. -/
theorem phiOne_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    phiOne e l P Θ α β γ p V ∈ Set.Icc 0 l := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [phiOne_apply]
    split_ifs
    · exact (default_le_assets he hP hΘ hα hβ hγ hp hV i).1
    · exact hl i
  · simp only [phiOne_apply]
    split_ifs with hlt
    · exact ((default_le_assets he hP hΘ hα hβ hγ hp hV i).2.trans_lt hlt).le
    · exact le_rfl

/-- `Φ₀(p, V) ≤ Φ₁(p, V)` pointwise. -/
theorem phiZero_le_phiOne (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiZero e l P Θ α β γ p V ≤ phiOne e l P Θ α β γ p V := fun i ↦ by
  simp only [phiZero_apply, phiOne_apply]
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- `Φ_b(p, V) ∈ [0, l]` under the standing network hypotheses. -/
theorem phiB_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) {p V : ι → ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) :
    phiB e l P Θ α β γ b p V ∈ Set.Icc 0 l := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [phiB_apply]; split_ifs
    · exact (phiOne_mem_Icc he hl hP hΘ hα hβ hγ hp hV).1 i
    · exact (phiZero_mem_Icc he hl hP hΘ hα.1 hβ.1 hγ.1 hp hV).1 i
  · simp only [phiB_apply]; split_ifs
    · exact (phiOne_mem_Icc he hl hP hΘ hα hβ hγ hp hV).2 i
    · exact (phiZero_mem_Icc he hl hP hΘ hα.1 hβ.1 hγ.1 hp hV).2 i

/-- `F_b` maps `[0, l]` into `[0, l]` under the standing network hypotheses. -/
theorem fixedMap_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) {p : ι → ℝ} (hp : p ∈ Set.Icc 0 l) :
    fixedMap e l P Θ α β γ b p ∈ Set.Icc 0 l :=
  phiB_mem_Icc he hl hP hΘ.nonneg hα hβ hγ b hp.1 (equitySol_nonneg e l P hΘ hEig p)

/-- `Φ₀` is monotone in `(p, V)`. -/
theorem phiZero_mono {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {p₁ p₂ V₁ V₂ : ι → ℝ} (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    phiZero e l P Θ α β γ p₁ V₁ ≤ phiZero e l P Θ α β γ p₂ V₂ := fun i ↦ by
  have hPp : (Pᵀ *ᵥ p₁) i ≤ (Pᵀ *ᵥ p₂) i := Matrix.mulVec_mono (fun a b ↦ hP b a) hp i
  have hΘV : (Θᵀ *ᵥ V₁) i ≤ (Θᵀ *ᵥ V₂) i := Matrix.mulVec_mono (fun a b ↦ hΘ b a) hV i
  simp only [phiZero_apply]
  exact min_le_min_right (l i) (by nlinarith)

/-- `Φ₁` is monotone in `(p, V)` on `{0 ≤ p} × {0 ≤ V}`. -/
theorem phiOne_mono {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {p₁ p₂ V₁ V₂ : ι → ℝ} (hp₁ : 0 ≤ p₁) (hV₁ : 0 ≤ V₁) (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    phiOne e l P Θ α β γ p₁ V₁ ≤ phiOne e l P Θ α β γ p₂ V₂ := fun i ↦ by
  have hPp : (Pᵀ *ᵥ p₁) i ≤ (Pᵀ *ᵥ p₂) i := Matrix.mulVec_mono (fun a b ↦ hP b a) hp i
  have hΘV : (Θᵀ *ᵥ V₁) i ≤ (Θᵀ *ᵥ V₂) i := Matrix.mulVec_mono (fun a b ↦ hΘ b a) hV i
  have hx : e i + (Pᵀ *ᵥ p₁) i + (Θᵀ *ᵥ V₁) i ≤ e i + (Pᵀ *ᵥ p₂) i + (Θᵀ *ᵥ V₂) i := by
    linarith
  have hy : α * e i + β * (Pᵀ *ᵥ p₁) i + γ * (Θᵀ *ᵥ V₁) i ≤
      α * e i + β * (Pᵀ *ᵥ p₂) i + γ * (Θᵀ *ᵥ V₂) i := by
    nlinarith [hβ.1, hγ.1]
  simp only [phiOne_apply]
  by_cases h1 : e i + (Pᵀ *ᵥ p₁) i + (Θᵀ *ᵥ V₁) i < l i <;>
    by_cases h2 : e i + (Pᵀ *ᵥ p₂) i + (Θᵀ *ᵥ V₂) i < l i <;>
    simp only [h1, h2, ↓reduceIte]
  · exact hy
  · exact (default_le_assets he hP hΘ hα hβ hγ hp₁ hV₁ i).2.trans h1.le
  · exact absurd (hx.trans_lt h2) h1
  · exact le_rfl

/-- `Φ_b(p, V)` is monotone in `b : ι → Bool`. -/
theorem phiB_mono_left (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ)
    {b₁ b₂ : ι → Bool} (hb : b₁ ≤ b₂) (p V : ι → ℝ) :
    phiB e l P Θ α β γ b₁ p V ≤ phiB e l P Θ α β γ b₂ p V := fun i ↦ by
  simp only [phiB_apply]
  have hbi : b₁ i ≤ b₂ i := hb i
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact le_rfl
  · exact phiZero_le_phiOne e l P Θ α β γ p V i
  · rw [h1, h2] at hbi; exact absurd hbi (by decide)
  · exact le_rfl

/-- `Φ_b(p, V)` is monotone in `(p, V)` on `{0 ≤ p} × {0 ≤ V}`. -/
theorem phiB_mono_right {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) {p₁ p₂ V₁ V₂ : ι → ℝ} (hp₁ : 0 ≤ p₁) (hV₁ : 0 ≤ V₁)
    (hp : p₁ ≤ p₂) (hV : V₁ ≤ V₂) :
    phiB e l P Θ α β γ b p₁ V₁ ≤ phiB e l P Θ α β γ b p₂ V₂ := fun i ↦ by
  simp only [phiB_apply]
  split_ifs
  · exact phiOne_mono he hP hΘ hα hβ hγ hp₁ hV₁ hp hV i
  · exact phiZero_mono hP hΘ hβ.1 hγ.1 hp hV i

/-- `(b, p) ↦ F_b(p)` is monotone in `b : ι → Bool`. -/
theorem fixedMap_mono_left (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ)
    {b₁ b₂ : ι → Bool} (hb : b₁ ≤ b₂) (p : ι → ℝ) :
    fixedMap e l P Θ α β γ b₁ p ≤ fixedMap e l P Θ α β γ b₂ p :=
  phiB_mono_left e l P Θ α β γ hb p (equitySol e l P Θ p)

/-- `(b, p) ↦ F_b(p)` is monotone in `p` on `Set.Icc 0 l`. -/
theorem fixedMap_mono_right {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) :
    MonotoneOn (fixedMap e l P Θ α β γ b) (Set.Icc 0 l) := fun _ hp₁ _ hp₂ hp ↦
  phiB_mono_right he hP hΘ.nonneg hα hβ hγ b hp₁.1 (equitySol_nonneg e l P hΘ hEig _) hp
    (monotoneOn_equitySol_Icc hP hΘ hEig hp₁ hp₂ hp)

/-- Bundled monotone self-map `F_b : Set.Icc 0 l →o Set.Icc 0 l` on the complete lattice
`Set.Icc 0 l`. -/
@[expose] noncomputable def fixedMapOrderHom {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) :
    Set.Icc 0 l →o Set.Icc 0 l where
  toFun p := ⟨fixedMap e l P Θ α β γ b p.1,
    fixedMap_mem_Icc he hl hP hΘ hEig hα hβ hγ b p.2⟩
  monotone' _ _ hp := fixedMap_mono_right he hP hΘ hEig hα hβ hγ b (Subtype.prop _)
    (Subtype.prop _) hp

@[simp]
theorem coe_fixedMapOrderHom {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (b : ι → Bool) (p : Set.Icc 0 l) :
    ((fixedMapOrderHom he hl hP hΘ hEig hα hβ hγ b p : Set.Icc 0 l) : ι → ℝ) =
      fixedMap e l P Θ α β γ b p.1 := rfl

end PriorityMaps

/-! ### 2. Knaster–Tarski fixed points, Theorem 2.3, and Corollary 2.4 -/

section FixedPointsAndMainTheorems

variable {ι : Type*} [Fintype ι]

private lemma exists_isLeast_fixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    ∃ p, IsLeast {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p := by
  have hFact : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  let F := fixedMapOrderHom he hl hP hΘ hEig hα hβ hγ b
  refine ⟨F.lfp.1, ⟨F.lfp.2, congrArg Subtype.val F.map_lfp⟩, fun q ⟨hq, hFq⟩ ↦ ?_⟩
  exact F.lfp_le_fixed (a := ⟨q, hq⟩) (Subtype.ext hFq)

private lemma exists_isGreatest_fixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    ∃ p, IsGreatest {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p := by
  have hFact : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  let F := fixedMapOrderHom he hl hP hΘ hEig hα hβ hγ b
  refine ⟨F.gfp.1, ⟨F.gfp.2, congrArg Subtype.val F.map_gfp⟩, fun q ⟨hq, hFq⟩ ↦ ?_⟩
  exact F.le_gfp (a := ⟨q, hq⟩) (Subtype.ext hFq).ge

/-- `minFixedPt` is the least fixed point of `F_b` in `Set.Icc 0 l`. -/
theorem isLeast_fixedPts_fixedMap {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    IsLeast {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q}
      (minFixedPt e l P Θ α β γ b) :=
  Classical.epsilon_spec (exists_isLeast_fixedPt he hl hP hΘ hEig hα hβ hγ b)

/-- `maxFixedPt` is the greatest fixed point of `F_b` in `Set.Icc 0 l`. -/
theorem isGreatest_fixedPts_fixedMap {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    IsGreatest {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q}
      (maxFixedPt e l P Θ α β γ b) :=
  Classical.epsilon_spec (exists_isGreatest_fixedPt he hl hP hΘ hEig hα hβ hγ b)

/-- `\underline{p}_b ∈ [0, l]`. -/
theorem minFixedPt_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    minFixedPt e l P Θ α β γ b ∈ Set.Icc 0 l :=
  (isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).1.1

/-- `F_b(\underline{p}_b) = \underline{p}_b`. -/
theorem fixedMap_minFixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    fixedMap e l P Θ α β γ b (minFixedPt e l P Θ α β γ b) = minFixedPt e l P Θ α β γ b :=
  (isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).1.2

/-- `\bar{p}_b ∈ [0, l]`. -/
theorem maxFixedPt_mem_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    maxFixedPt e l P Θ α β γ b ∈ Set.Icc 0 l :=
  (isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).1.1

/-- `F_b(\bar{p}_b) = \bar{p}_b`. -/
theorem fixedMap_maxFixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool) :
    fixedMap e l P Θ α β γ b (maxFixedPt e l P Θ α β γ b) = maxFixedPt e l P Θ α β γ b :=
  (isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).1.2

/-- Any pre-fixed point `q ∈ [0, l]` (`F_b(q) ≤ q`) satisfies `\underline{p}_b ≤ q`. -/
theorem minFixedPt_le_of_le {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool)
    {q : ι → ℝ} (hq : q ∈ Set.Icc 0 l) (hFq : fixedMap e l P Θ α β γ b q ≤ q) :
    minFixedPt e l P Θ α β γ b ≤ q := by
  have hFact : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  let F := fixedMapOrderHom he hl hP hΘ hEig hα hβ hγ b
  have hmin_eq : minFixedPt e l P Θ α β γ b = F.lfp.1 :=
    (isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).unique
      ⟨⟨F.lfp.2, congrArg Subtype.val F.map_lfp⟩,
        fun r ⟨hr, hFr⟩ ↦ F.lfp_le_fixed (a := ⟨r, hr⟩) (Subtype.ext hFr)⟩
  rw [hmin_eq]
  exact F.lfp_le (a := ⟨q, hq⟩) hFq

/-- Any post-fixed point `q ∈ [0, l]` (`q ≤ F_b(q)`) satisfies `q ≤ \bar{p}_b`. -/
theorem le_maxFixedPt_of_le {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) (b : ι → Bool)
    {q : ι → ℝ} (hq : q ∈ Set.Icc 0 l) (hFq : q ≤ fixedMap e l P Θ α β γ b q) :
    q ≤ maxFixedPt e l P Θ α β γ b := by
  have hFact : Fact ((0 : ι → ℝ) ≤ l) := ⟨hl⟩
  let F := fixedMapOrderHom he hl hP hΘ hEig hα hβ hγ b
  have hmax_eq : maxFixedPt e l P Θ α β γ b = F.gfp.1 :=
    (isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).unique
      ⟨⟨F.gfp.2, congrArg Subtype.val F.map_gfp⟩,
        fun r ⟨hr, hFr⟩ ↦ F.le_gfp (a := ⟨r, hr⟩) (Subtype.ext hFr).ge⟩
  rw [hmax_eq]
  exact F.le_gfp (a := ⟨q, hq⟩) hFq

/-- Monotonicity of `b ↦ \underline{p}_b` (used in the proof of Corollary 2.4). -/
theorem monotone_minFixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    Monotone (minFixedPt e l P Θ α β γ) := fun b₁ b₂ hb ↦ by
  have hmem := minFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ b₂
  have hle : fixedMap e l P Θ α β γ b₁ (minFixedPt e l P Θ α β γ b₂) ≤
      minFixedPt e l P Θ α β γ b₂ :=
    (fixedMap_mono_left e l P Θ α β γ hb _).trans_eq
      (fixedMap_minFixedPt he hl hP hΘ hEig hα hβ hγ b₂)
  exact minFixedPt_le_of_le he hl hP hΘ hEig hα hβ hγ b₁ hmem hle

/-- Monotonicity of `b ↦ \bar{p}_b` (used in the proof of Corollary 2.4). -/
theorem monotone_maxFixedPt {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    Monotone (maxFixedPt e l P Θ α β γ) := fun b₁ b₂ hb ↦ by
  have hmem := maxFixedPt_mem_Icc he hl hP hΘ hEig hα hβ hγ b₁
  have hle : maxFixedPt e l P Θ α β γ b₁ ≤
      fixedMap e l P Θ α β γ b₂ (maxFixedPt e l P Θ α β γ b₁) :=
    (fixedMap_maxFixedPt he hl hP hΘ hEig hα hβ hγ b₁).symm.le.trans
      (fixedMap_mono_left e l P Θ α β γ hb _)
  exact le_maxFixedPt_of_le he hl hP hΘ hEig hα hβ hγ b₂ hmem hle

private lemma fixedMap_eq_default_of_ne {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    {b : ι → Bool} {p : ι → ℝ} (hFp : fixedMap e l P Θ α β γ b p = p)
    {i : ι} (hpi : p i ≠ l i) :
    p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ equitySol e l P Θ p) i := by
  have hFi := congrFun hFp i
  rw [fixedMap_apply, phiB_apply] at hFi
  by_cases hbi : b i = true
  · simp only [hbi, ↓reduceIte, phiOne_apply] at hFi
    split_ifs at hFi
    · exact hFi.symm
    · exact absurd hFi.symm hpi
  · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, phiZero_apply] at hFi
    have hlt : α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ equitySol e l P Θ p) i < l i := by
      by_contra! hge
      rw [min_eq_right hge] at hFi
      exact hpi hFi.symm
    rw [min_eq_left hlt.le] at hFi
    exact hFi.symm

/-- **Theorem 2.3**: The set `S` of clearing vectors equals the union over
`b ∈ {0, 1}^N` of the fixed-point sets of `F_b` in `[0, l]`. -/
theorem clearingVectors_eq_iUnion_fixedPts {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    clearingVectors e l P Θ α β γ =
      ⋃ b : ι → Bool, {p ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b p = p} := by
  classical
  ext p
  simp only [mem_clearingVectors_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨V, hp⟩
    have hV : V = equitySol e l P Θ p := eq_equitySol_of_isClearingPair hΘ hEig hp
    let b : ι → Bool := fun i ↦ decide (p i = l i)
    refine ⟨b, hp.1, funext fun i ↦ ?_⟩
    rw [fixedMap_apply, phiB_apply, ← hV]
    by_cases hpi : p i = l i
    · have hb : b i = true := decide_eq_true hpi
      have hll : ¬ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i :=
        not_lt.mpr (hpi ▸ hp.2.2.1 i)
      simp only [hb, ↓reduceIte, phiOne_apply, hll, hpi]
    · have hb : b i = false := decide_eq_false hpi
      have hprio : p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i :=
        (hp.2.2.2.1 i).resolve_left hpi
      have hle : α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i ≤ l i := by
        rw [← hprio]; exact hp.1.2 i
      simp only [hb, Bool.false_eq_true, ↓reduceIte, phiZero_apply, min_eq_left hle, hprio]
  · rintro ⟨b, hpIcc, hFp⟩
    let V := equitySol e l P Θ p
    have hV0 : 0 ≤ V := equitySol_nonneg e l P hΘ hEig p
    have hVspec : V = equityMapPos e l P Θ p V := equitySol_spec e l P hΘ hEig p
    have hfull : ∀ i, p i = l i → l i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i := by
      intro i hpi
      have hFi := congrFun hFp i
      rw [fixedMap_apply, phiB_apply] at hFi
      by_cases hbi : b i = true
      · simp only [hbi, ↓reduceIte, phiOne_apply] at hFi
        by_contra! hlt
        dsimp only [V] at hlt
        simp only [hlt, ↓reduceIte] at hFi
        have hle := (default_le_assets he hP hΘ.nonneg hα hβ hγ hpIcc.1 hV0 i).2
        linarith
      · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, phiZero_apply] at hFi
        have hle1 : l i ≤ α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i :=
          min_eq_right_iff.mp (hFi.trans hpi)
        exact hle1.trans (default_le_assets he hP hΘ.nonneg hα hβ hγ hpIcc.1 hV0 i).2
    refine ⟨V, hpIcc, hV0, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hpi : p i = l i
      · exact hpi ▸ hfull i hpi
      · rw [fixedMap_eq_default_of_ne hFp hpi]
        exact (default_le_assets he hP hΘ.nonneg hα hβ hγ hpIcc.1 hV0 i).2
    · by_cases hpi : p i = l i
      · exact Or.inl hpi
      · exact Or.inr (fixedMap_eq_default_of_ne hFp hpi)
    · have hi := congrFun hVspec i
      rw [equityMapPos_apply] at hi
      by_cases hpi : p i = l i
      · have hsub : 0 ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i := sub_nonneg.mpr (hfull i hpi)
        simp only [hpi, ↓reduceIte, max_eq_left hsub] at hi ⊢
        exact hi
      · simp only [hpi, ↓reduceIte] at hi ⊢
        exact hi

/-- **Corollary 2.4 (`\label{RV_c1}`, part 1)**: `\underline{p}_0 = minFixedPt ... false` is
the minimal element of the clearing vector set `S`. -/
theorem isLeast_clearingVectors {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsLeast (clearingVectors e l P Θ α β γ)
      (minFixedPt e l P Θ α β γ (fun _ ↦ false)) := by
  rw [clearingVectors_eq_iUnion_fixedPts he hP hΘ hEig hα hβ hγ]
  refine ⟨Set.mem_iUnion.mpr ⟨fun _ ↦ false,
      (isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ _).1⟩, fun q hq ↦ ?_⟩
  rcases Set.mem_iUnion.mp hq with ⟨b, hqmem, hqb⟩
  exact (monotone_minFixedPt he hl hP hΘ hEig hα hβ hγ (fun _ ↦ Bool.false_le _)).trans
    ((isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).2 ⟨hqmem, hqb⟩)

/-- **Corollary 2.4 (`\label{RV_c1}`, part 2)**: `\bar{p}_1 = maxFixedPt ... true` is the
maximal element of the clearing vector set `S`. -/
theorem isGreatest_clearingVectors {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsGreatest (clearingVectors e l P Θ α β γ)
      (maxFixedPt e l P Θ α β γ (fun _ ↦ true)) := by
  rw [clearingVectors_eq_iUnion_fixedPts he hP hΘ hEig hα hβ hγ]
  refine ⟨Set.mem_iUnion.mpr ⟨fun _ ↦ true,
      (isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ _).1⟩, fun q hq ↦ ?_⟩
  rcases Set.mem_iUnion.mp hq with ⟨b, hqmem, hqb⟩
  exact ((isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ b).2 ⟨hqmem, hqb⟩).trans
    (monotone_maxFixedPt he hl hP hΘ hEig hα hβ hγ (fun _ ↦ Bool.le_true _))

/-- `(p_*, V_*)` is the componentwise least element of `𝒫` (`clearingPairs`). -/
theorem isLeast_clearingPairs {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsLeast (clearingPairs e l P Θ α β γ) (minimalClearingPair e l P Θ α β γ) := by
  have hleast := isLeast_clearingVectors he hl hP hΘ hEig hα hβ hγ
  obtain ⟨V₀, hV₀⟩ := mem_clearingVectors_iff.mp hleast.1
  have hV₀_eq : V₀ = equitySol e l P Θ (minimalClearingVector e l P Θ α β γ) :=
    eq_equitySol_of_isClearingPair hΘ hEig hV₀
  refine ⟨?_, fun ⟨p, V⟩ hp ↦ ?_⟩
  · rw [mem_clearingPairs_iff, minimalClearingPair_fst, minimalClearingPair_snd]
    rwa [← hV₀_eq]
  · have hp_ge : (minimalClearingPair e l P Θ α β γ).1 ≤ p := hleast.2 ⟨V, hp⟩
    have hV_eq : V = equitySol e l P Θ p := eq_equitySol_of_isClearingPair hΘ hEig hp
    have hV_ge : (minimalClearingPair e l P Θ α β γ).2 ≤ V := by
      rw [minimalClearingPair_snd, hV_eq]
      exact monotoneOn_equitySol_Icc hP hΘ hEig hV₀.1 hp.1 hp_ge
    exact ⟨hp_ge, hV_ge⟩

/-- `(p*, V*)` is the componentwise greatest element of `𝒫` (`clearingPairs`). -/
theorem isGreatest_clearingPairs {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsGreatest (clearingPairs e l P Θ α β γ) (maximalClearingPair e l P Θ α β γ) := by
  have hgreat := isGreatest_clearingVectors he hl hP hΘ hEig hα hβ hγ
  obtain ⟨V₁, hV₁⟩ := mem_clearingVectors_iff.mp hgreat.1
  have hV₁_eq : V₁ = equitySol e l P Θ (maximalClearingVector e l P Θ α β γ) :=
    eq_equitySol_of_isClearingPair hΘ hEig hV₁
  refine ⟨?_, fun ⟨p, V⟩ hp ↦ ?_⟩
  · rw [mem_clearingPairs_iff, maximalClearingPair_fst, maximalClearingPair_snd]
    rwa [← hV₁_eq]
  · have hp_le : p ≤ (maximalClearingPair e l P Θ α β γ).1 := hgreat.2 ⟨V, hp⟩
    have hV_eq : V = equitySol e l P Θ p := eq_equitySol_of_isClearingPair hΘ hEig hp
    have hV_le : V ≤ (maximalClearingPair e l P Θ α β γ).2 := by
      rw [maximalClearingPair_snd, hV_eq]
      exact monotoneOn_equitySol_Icc hP hΘ hEig hp.1 hV₁.1 hp_le
    exact ⟨hp_le, hV_le⟩

end FixedPointsAndMainTheorems

/-! ### 3. Equivalent systems for `(p*, V*)` and `(p_*, V_*)` (`lines 322–333`) -/

section EquivalentSystems

variable {ι : Type*} [Fintype ι]

/-- Equivalence between solutions of the maximal-pair system (`lines 324–326`) and fixed points
`p = F_1(p)` with `V = H(p)`. -/
theorem isMaximalSystemSol_iff_fixedMap {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    {p V : ι → ℝ} :
    IsMaximalSystemSol e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧ p = fixedMap e l P Θ α β γ (fun _ ↦ true) p ∧
        V = equitySol e l P Θ p := by
  constructor
  · rintro ⟨hpIcc, hV0, hpEq, hVEq⟩
    have hVG : V = equityMapPos e l P Θ p V := by
      ext i
      rw [hVEq i, equityMapPos_apply]
      have hpi := congrFun hpEq i
      rw [phiOne_apply] at hpi
      by_cases hlt : e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i
      · have hpi_lt : p i < l i := by
          simp only [hlt, ↓reduceIte] at hpi
          rw [hpi]
          exact (default_le_assets he hP hΘ.nonneg hα hβ hγ hpIcc.1 hV0 i).2.trans_lt hlt
        simp [hlt, hpi_lt.ne]
      · have hpi_eq : p i = l i := by simpa [hlt] using hpi
        simp [hlt, hpi_eq]
    have hVsol : V = equitySol e l P Θ p := equitySol_eq e l P hΘ hEig hVG
    refine ⟨hpIcc, ?_, hVsol⟩
    rw [fixedMap_true, ← hVsol]
    exact hpEq
  · rintro ⟨hpIcc, hpFix, rfl⟩
    have hV0 : 0 ≤ equitySol e l P Θ p := equitySol_nonneg e l P hΘ hEig p
    have hVspec := equitySol_spec e l P hΘ hEig p
    rw [fixedMap_true] at hpFix
    refine ⟨hpIcc, hV0, hpFix, fun i ↦ ?_⟩
    have hpi := congrFun hpFix i
    have hVi := congrFun hVspec i
    rw [phiOne_apply] at hpi
    rw [equityMapPos_apply] at hVi
    by_cases hlt : e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ equitySol e l P Θ p) i < l i
    · have hpi_lt : p i < l i := by
        simp only [hlt, ↓reduceIte] at hpi
        rw [hpi]
        exact (default_le_assets he hP hΘ.nonneg hα hβ hγ hpIcc.1 hV0 i).2.trans_lt hlt
      simp only [hlt, hpi_lt.ne, ↓reduceIte] at hVi ⊢
      exact hVi
    · have hpi_eq : p i = l i := by simpa [hlt] using hpi
      simp only [hlt, hpi_eq, ↓reduceIte] at hVi ⊢
      exact hVi

/-- `(p*, V*)` is the greatest solution of the system (`lines 324–326`). -/
theorem isGreatest_maximalSystemSol {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsGreatest {pv : (ι → ℝ) × (ι → ℝ) | IsMaximalSystemSol e l P Θ α β γ pv.1 pv.2}
      (maximalClearingPair e l P Θ α β γ) := by
  have hgreat := isGreatest_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ (fun _ ↦ true)
  refine ⟨?_, fun ⟨p, V⟩ hpv ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    exact (isMaximalSystemSol_iff_fixedMap he hP hΘ hEig hα hβ hγ).mpr
      ⟨hgreat.1.1, hgreat.1.2.symm, rfl⟩
  · obtain ⟨hpIcc, hpFix, hV⟩ :=
      (isMaximalSystemSol_iff_fixedMap he hP hΘ hEig hα hβ hγ).mp hpv
    have hle : p ≤ (maximalClearingPair e l P Θ α β γ).1 := hgreat.2 ⟨hpIcc, hpFix.symm⟩
    have hVle : V ≤ (maximalClearingPair e l P Θ α β γ).2 := by
      rw [maximalClearingPair_snd, show V = equitySol e l P Θ p from hV]
      exact monotoneOn_equitySol_Icc hP hΘ hEig hpIcc hgreat.1.1 hle
    exact ⟨hle, hVle⟩

/-- `(p_*, V_*)` is the least solution of the system (`lines 331–332`). -/
theorem isLeast_minimalSystemSol {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    IsLeast {pv : (ι → ℝ) × (ι → ℝ) | IsMinimalSystemSol e l P Θ α β γ pv.1 pv.2}
      (minimalClearingPair e l P Θ α β γ) := by
  have hleast := isLeast_fixedPts_fixedMap he hl hP hΘ hEig hα hβ hγ (fun _ ↦ false)
  refine ⟨?_, fun ⟨p, V⟩ ⟨hpIcc, _, hpEq, hVEq⟩ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    refine ⟨hleast.1.1, equitySol_nonneg e l P hΘ hEig _, ?_, equitySol_spec e l P hΘ hEig _⟩
    rw [minimalClearingPair_fst, minimalClearingPair_snd, minimalClearingVector_def,
      ← fixedMap_false]
    exact hleast.1.2.symm
  · have hV : V = equitySol e l P Θ p := equitySol_eq e l P hΘ hEig hVEq
    have hFix : fixedMap e l P Θ α β γ (fun _ ↦ false) p = p := by
      rw [fixedMap_false, ← hV]; exact hpEq.symm
    have hle : (minimalClearingPair e l P Θ α β γ).1 ≤ p := hleast.2 ⟨hpIcc, hFix⟩
    have hVle : (minimalClearingPair e l P Θ α β γ).2 ≤ V := by
      rw [minimalClearingPair_snd, hV]
      exact monotoneOn_equitySol_Icc hP hΘ hEig hleast.1.1 hpIcc hle
    exact ⟨hle, hVle⟩

end EquivalentSystems

end Papers.arxiv_2212_13188
