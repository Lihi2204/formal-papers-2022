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

public import PaperLib.LinearAlgebra.Matrix.PosPartFixed
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.FixedPoints

/-!
# Core Definitions for the Kabanov–Sidorenko Interbank Clearing Model (`arXiv:2212.13188`, §2)

Foundational definitions and `@[simp]` / `_def` / `_apply` / `_iff` expansion API for Section 2 of
Yuri Kabanov and Arthur Sidorenko, *An Axiomatic Viewpoint on the Rogers–Veraart and
Suzuki–Elsinger Models of Systemic Risk* (`arXiv:2212.13188v1`,
`Kabanov-Sidorenko.tex`, lines 145–333):
- Nominal and relative liabilities (`totalLiabilities`, `relativeLiabilities`),
- Axiomatic clearing pairs and clearing vectors (`IsClearingPair`, `clearingPairs`,
  `clearingVectors`),
- Equity evaluation operators and fixed-point equity maps (`equityMap`, `equityMapPos`,
  `equityLinearSol`, `equitySol`, `equityBoundVec`),
- Binary-indexed priority maps (`phiZero`, `phiOne`, `phiB`, `fixedMap`),
- Extremal fixed points, clearing pairs, and equivalent two-equation systems (`minFixedPt`,
  `maxFixedPt`, `minimalClearingVector`, `maximalClearingVector`, `minimalClearingPair`,
  `maximalClearingPair`, `IsMaximalSystemSol`, `IsMinimalSystemSol`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Total nominal interbank liability `l^i = ∑ j, l^{ij}` of bank `i` (`line 147`). -/
def totalLiabilities (lMat : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, lMat i j

/-- Definitional formula for `totalLiabilities`. -/
theorem totalLiabilities_def (lMat : Matrix ι ι ℝ) :
    totalLiabilities lMat = fun i ↦ ∑ j, lMat i j := rfl

@[simp, grind =]
theorem totalLiabilities_apply (lMat : Matrix ι ι ℝ) (i : ι) :
    totalLiabilities lMat i = ∑ j, lMat i j := rfl

/-- Relative liabilities matrix `Π = (π^{ij})` defined by `π^{ij} = l^{ij} / l^i` when
`l^i ≠ 0`, and `δ^{ij}` otherwise (equation `(2.1)`). -/
noncomputable def relativeLiabilities [DecidableEq ι] (lMat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ if totalLiabilities lMat i = 0 then (if i = j then 1 else 0)
    else lMat i j / totalLiabilities lMat i

/-- Definitional formula for `relativeLiabilities`. -/
theorem relativeLiabilities_def [DecidableEq ι] (lMat : Matrix ι ι ℝ) :
    relativeLiabilities lMat = fun i j ↦
      if totalLiabilities lMat i = 0 then (if i = j then 1 else 0)
      else lMat i j / totalLiabilities lMat i := rfl

@[simp, grind =]
theorem relativeLiabilities_apply [DecidableEq ι] (lMat : Matrix ι ι ℝ) (i j : ι) :
    relativeLiabilities lMat i j =
      if totalLiabilities lMat i = 0 then (if i = j then 1 else 0)
      else lMat i j / totalLiabilities lMat i := rfl

/-- Axiomatic clearing pair predicate `(p, V) ∈ [0, l] × ℝ_+^N` (`lines 163–172`):
1. Limited liability: `p^i ≤ (e + Π' p + Θ' V)^i`,
2. Absolute priority: `p^i = l^i ∨ p^i = (α e + β Π' p + γ Θ' V)^i`,
3. Equity evaluation: `V^i = (e + Π' p + Θ' V - p)^i` if `p^i = l^i`, else `0`. -/
def IsClearingPair (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
    (∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) ∧
    (∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) ∧
    (∀ i, V i = if p i = l i then e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - p i else 0)

/-- Definitional expansion of `IsClearingPair`. -/
theorem isClearingPair_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    IsClearingPair e l P Θ α β γ p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) ∧
        (∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) ∧
        (∀ i, V i = if p i = l i then e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - p i else 0)) := rfl

@[simp, grind =]
theorem isClearingPair_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {p V : ι → ℝ} :
    IsClearingPair e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧
        (∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) ∧
        (∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) ∧
        (∀ i, V i = if p i = l i then e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - p i else 0) :=
  Iff.rfl

/-- The set `𝒫` of all clearing pairs `(p, V) ∈ [0, l] × ℝ_+^N` (`line 183`). -/
def clearingPairs (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {pv | IsClearingPair e l P Θ α β γ pv.1 pv.2}

/-- Definitional formula for `clearingPairs`. -/
theorem clearingPairs_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    clearingPairs e l P Θ α β γ = {pv | IsClearingPair e l P Θ α β γ pv.1 pv.2} := rfl

@[simp, grind =]
theorem mem_clearingPairs_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    {pv : (ι → ℝ) × (ι → ℝ)} :
    pv ∈ clearingPairs e l P Θ α β γ ↔ IsClearingPair e l P Θ α β γ pv.1 pv.2 := Iff.rfl

/-- The projection `S = {p ∈ [0, l] : ∃ V, (p, V) ∈ 𝒫}` of clearing vectors (`line 279`). -/
def clearingVectors (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) : Set (ι → ℝ) :=
  {p | ∃ V, IsClearingPair e l P Θ α β γ p V}

/-- Definitional formula for `clearingVectors`. -/
theorem clearingVectors_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    clearingVectors e l P Θ α β γ = {p | ∃ V, IsClearingPair e l P Θ α β γ p V} := rfl

@[simp, grind =]
theorem mem_clearingVectors_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {p : ι → ℝ} :
    p ∈ clearingVectors e l P Θ α β γ ↔ ∃ V, IsClearingPair e l P Θ α β γ p V := Iff.rfl

/-- Linear-by-support equity operator `G(x, V) = (e + Π' x + Θ' V - l) ∘ 1_{x = l}`
(`line 187`). -/
noncomputable def equityMap (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) (i : ι) : ℝ :=
  if x i = l i then e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i else 0

/-- Definitional formula for `equityMap`. -/
theorem equityMap_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) :
    equityMap e l P Θ x V =
      fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i else 0 := rfl

@[simp, grind =]
theorem equityMap_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) (i : ι) :
    equityMap e l P Θ x V i =
      if x i = l i then e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i else 0 := rfl

/-- Positive-part equity operator `G_+(x, V) = (e + Π' x + Θ' V - l)^+ ∘ 1_{x = l}`
(`line 188`). -/
noncomputable def equityMapPos (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) (i : ι) : ℝ :=
  if x i = l i then max (e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i) 0 else 0

/-- Definitional formula for `equityMapPos`. -/
theorem equityMapPos_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) :
    equityMapPos e l P Θ x V =
      fun i ↦ if x i = l i then max (e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i) 0 else 0 := rfl

@[simp, grind =]
theorem equityMapPos_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) (i : ι) :
    equityMapPos e l P Θ x V i =
      if x i = l i then max (e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i) 0 else 0 := rfl

/-- Unique solution of `V = G(x, V)` (`Lemma 2.1`, totalized via `Classical.epsilon`). -/
noncomputable def equityLinearSol (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  Classical.epsilon fun V ↦ V = equityMap e l P Θ x V

/-- Definitional formula for `equityLinearSol`. -/
theorem equityLinearSol_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x : ι → ℝ) :
    equityLinearSol e l P Θ x = Classical.epsilon fun V ↦ V = equityMap e l P Θ x V := rfl

/-- Unique solution `H(x)` of `V = G_+(x, V)` (`Lemma 2.1`, totalized via `Classical.epsilon`). -/
noncomputable def equitySol (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  Classical.epsilon fun V ↦ V = equityMapPos e l P Θ x V

/-- Definitional formula for `equitySol`. -/
theorem equitySol_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x : ι → ℝ) :
    equitySol e l P Θ x = Classical.epsilon fun V ↦ V = equityMapPos e l P Θ x V := rfl

/-- Uniform equity upper bound vector `K := (I - Θ')⁻¹ (e + Π' l - l)^+`
(`Remark after Lemma 2.1`, `line 216`). -/
noncomputable def equityBoundVec [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - Θᵀ)⁻¹ *ᵥ fun i ↦ max (e i + (Pᵀ *ᵥ l) i - l i) 0

/-- Definitional formula for `equityBoundVec`. -/
theorem equityBoundVec_def [DecidableEq ι] (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) :
    equityBoundVec e l P Θ =
      ((1 : Matrix ι ι ℝ) - Θᵀ)⁻¹ *ᵥ fun i ↦ max (e i + (Pᵀ *ᵥ l) i - l i) 0 := rfl

/-- Lower priority operator `Φ₀^i(p, V) = (α e + β Π' p + γ Θ' V)^i ∧ l^i` (`line 247`). -/
def phiZero (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) (i : ι) : ℝ :=
  min (α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) (l i)

/-- Definitional formula for `phiZero`. -/
theorem phiZero_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiZero e l P Θ α β γ p V =
      fun i ↦ min (α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) (l i) := rfl

@[simp, grind =]
theorem phiZero_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) (i : ι) :
    phiZero e l P Θ α β γ p V i =
      min (α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) (l i) := rfl

/-- Upper priority operator `Φ₁^i(p, V) = (α e + β Π' p + γ Θ' V)^i d^i + (1 - d^i) l^i` where
`d^i = 1_{(e + Π' p + Θ' V)^i < l^i}` (`lines 248–252`). -/
noncomputable def phiOne (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) (i : ι) :
    ℝ :=
  if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then
    α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i
  else l i

/-- Definitional formula for `phiOne`. -/
theorem phiOne_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiOne e l P Θ α β γ p V = fun i ↦
      if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then
        α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i
      else l i := rfl

@[simp, grind =]
theorem phiOne_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) (i : ι) :
    phiOne e l P Θ α β γ p V i =
      if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then
        α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i
      else l i := rfl

/-- Binary-indexed priority operator `Φ_b(p, V)` (`line 257`). -/
noncomputable def phiB (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p V : ι → ℝ) (i : ι) : ℝ :=
  if b i then phiOne e l P Θ α β γ p V i else phiZero e l P Θ α β γ p V i

/-- Definitional formula for `phiB`. -/
theorem phiB_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p V : ι → ℝ) :
    phiB e l P Θ α β γ b p V = fun i ↦
      if b i then phiOne e l P Θ α β γ p V i else phiZero e l P Θ α β γ p V i := rfl

@[simp, grind =]
theorem phiB_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p V : ι → ℝ) (i : ι) :
    phiB e l P Θ α β γ b p V i =
      if b i then phiOne e l P Θ α β γ p V i else phiZero e l P Θ α β γ p V i := rfl

@[simp]
theorem phiB_false (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiB e l P Θ α β γ (fun _ ↦ false) p V = phiZero e l P Θ α β γ p V := by
  ext i; simp [phiB_apply]

@[simp]
theorem phiB_true (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiB e l P Θ α β γ (fun _ ↦ true) p V = phiOne e l P Θ α β γ p V := by
  ext i; simp [phiB_apply]

/-- Reduced clearing map `F_b(p) = Φ_b(p, H(p))` (`line 272`). -/
noncomputable def fixedMap (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p : ι → ℝ) : ι → ℝ :=
  phiB e l P Θ α β γ b p (equitySol e l P Θ p)

/-- Definitional formula for `fixedMap`. -/
theorem fixedMap_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p : ι → ℝ) :
    fixedMap e l P Θ α β γ b p = phiB e l P Θ α β γ b p (equitySol e l P Θ p) := rfl

@[simp, grind =]
theorem fixedMap_apply (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool)
    (p : ι → ℝ) (i : ι) :
    fixedMap e l P Θ α β γ b p i = phiB e l P Θ α β γ b p (equitySol e l P Θ p) i := rfl

@[simp]
theorem fixedMap_false (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p : ι → ℝ) :
    fixedMap e l P Θ α β γ (fun _ ↦ false) p =
      phiZero e l P Θ α β γ p (equitySol e l P Θ p) := by
  ext i; simp [fixedMap_apply]

@[simp]
theorem fixedMap_true (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p : ι → ℝ) :
    fixedMap e l P Θ α β γ (fun _ ↦ true) p =
      phiOne e l P Θ α β γ p (equitySol e l P Θ p) := by
  ext i; simp [fixedMap_apply]

/-- Least fixed point `\underline{p}_b` of `F_b` in `[0, l]` (`Corollary 2.4`). -/
noncomputable def minFixedPt (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool) :
    ι → ℝ :=
  Classical.epsilon fun p ↦ IsLeast {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p

/-- Definitional formula for `minFixedPt`. -/
theorem minFixedPt_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool) :
    minFixedPt e l P Θ α β γ b =
      Classical.epsilon fun p ↦ IsLeast {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p :=
  rfl

/-- Greatest fixed point `\bar{p}_b` of `F_b` in `[0, l]` (`Corollary 2.4`). -/
noncomputable def maxFixedPt (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool) :
    ι → ℝ :=
  Classical.epsilon fun p ↦ IsGreatest {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p

/-- Definitional formula for `maxFixedPt`. -/
theorem maxFixedPt_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (b : ι → Bool) :
    maxFixedPt e l P Θ α β γ b =
      Classical.epsilon fun p ↦
        IsGreatest {q ∈ Set.Icc 0 l | fixedMap e l P Θ α β γ b q = q} p :=
  rfl

/-- Minimal clearing vector `p_* = \underline{p}_0` (`line 329`). -/
noncomputable def minimalClearingVector (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    ι → ℝ :=
  minFixedPt e l P Θ α β γ (fun _ ↦ false)

/-- Definitional formula for `minimalClearingVector`. -/
theorem minimalClearingVector_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    minimalClearingVector e l P Θ α β γ = minFixedPt e l P Θ α β γ (fun _ ↦ false) := rfl

/-- Maximal clearing vector `p* = \bar{p}_1` (`line 322`). -/
noncomputable def maximalClearingVector (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    ι → ℝ :=
  maxFixedPt e l P Θ α β γ (fun _ ↦ true)

/-- Definitional formula for `maximalClearingVector`. -/
theorem maximalClearingVector_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    maximalClearingVector e l P Θ α β γ = maxFixedPt e l P Θ α β γ (fun _ ↦ true) := rfl

/-- Minimal clearing pair `(p_*, V_*) = (\underline{p}_0, H(\underline{p}_0))`
(`line 329`). -/
noncomputable def minimalClearingPair (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (minimalClearingVector e l P Θ α β γ,
    equitySol e l P Θ (minimalClearingVector e l P Θ α β γ))

/-- Definitional formula for `minimalClearingPair`. -/
theorem minimalClearingPair_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    minimalClearingPair e l P Θ α β γ =
      (minimalClearingVector e l P Θ α β γ,
        equitySol e l P Θ (minimalClearingVector e l P Θ α β γ)) := rfl

@[simp]
theorem minimalClearingPair_fst (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (minimalClearingPair e l P Θ α β γ).1 = minimalClearingVector e l P Θ α β γ := rfl

@[simp]
theorem minimalClearingPair_snd (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (minimalClearingPair e l P Θ α β γ).2 =
      equitySol e l P Θ (minimalClearingVector e l P Θ α β γ) := rfl

/-- Maximal clearing pair `(p*, V*) = (\bar{p}_1, H(\bar{p}_1))` (`line 322`). -/
noncomputable def maximalClearingPair (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (maximalClearingVector e l P Θ α β γ,
    equitySol e l P Θ (maximalClearingVector e l P Θ α β γ))

/-- Definitional formula for `maximalClearingPair`. -/
theorem maximalClearingPair_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    maximalClearingPair e l P Θ α β γ =
      (maximalClearingVector e l P Θ α β γ,
        equitySol e l P Θ (maximalClearingVector e l P Θ α β γ)) := rfl

@[simp]
theorem maximalClearingPair_fst (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (maximalClearingPair e l P Θ α β γ).1 = maximalClearingVector e l P Θ α β γ := rfl

@[simp]
theorem maximalClearingPair_snd (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) :
    (maximalClearingPair e l P Θ α β γ).2 =
      equitySol e l P Θ (maximalClearingVector e l P Θ α β γ) := rfl

/-- Solution predicate for the maximal-pair two-equation system (`lines 324–326`). -/
def IsMaximalSystemSol (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiOne e l P Θ α β γ p V ∧
    ∀ i, V i = if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then 0
      else max (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i) 0

/-- Definitional expansion of `IsMaximalSystemSol`. -/
theorem isMaximalSystemSol_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    IsMaximalSystemSol e l P Θ α β γ p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiOne e l P Θ α β γ p V ∧
        ∀ i, V i = if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then 0
          else max (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i) 0) := rfl

@[simp, grind =]
theorem isMaximalSystemSol_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {p V : ι → ℝ} :
    IsMaximalSystemSol e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiOne e l P Θ α β γ p V ∧
        ∀ i, V i = if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then 0
          else max (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i) 0 := Iff.rfl

/-- Solution predicate for the minimal-pair two-equation system (`lines 331–332`). -/
def IsMinimalSystemSol (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) : Prop :=
  p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
    V = equityMapPos e l P Θ p V

/-- Definitional expansion of `IsMinimalSystemSol`. -/
theorem isMinimalSystemSol_def (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    IsMinimalSystemSol e l P Θ α β γ p V =
      (p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
        V = equityMapPos e l P Θ p V) := rfl

@[simp, grind =]
theorem isMinimalSystemSol_iff {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ} {p V : ι → ℝ} :
    IsMinimalSystemSol e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧ 0 ≤ V ∧ p = phiZero e l P Θ α β γ p V ∧
        V = equityMapPos e l P Θ p V := Iff.rfl

end Definitions

end Papers.arxiv_2212_13188
