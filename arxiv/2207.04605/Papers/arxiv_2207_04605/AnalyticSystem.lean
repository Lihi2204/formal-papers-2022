module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
   See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.IntegralRepresentation

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Systems of Analytic Implicit Functions

Formalization of Section 5 (`System of analytic implicit functions`, lines 1365–1730) of Kyung Soo
Rim's *Analytic Implicit Functions* (`arXiv:2207.04605v1`): triangular variable elimination,
Assumption 2, Lemma 5.1, the Schur-complement Jacobian determinant identity, Theorem 5.2,
Corollary 5.2.1, and a $C^1$ counterexample to intermediate analyticity at lines 1588–1591.

## Main declarations

* `ElimFamily`, `solveElim`, `extendElim`: triangular elimination families and forward substitution.
* `HasEliminationJumps`, `HasEliminationRoots`, `elimFamilyOf`,
  `hasEliminationJumps_iff_exists_elimFamily`: Assumption 2 and its Heaviside elimination family.
* `lemma_system_elimination`, `lemma_system_elimination_of_hasEliminationJumps`: Lemma 5.1.
* `det_jacobianY_elimStep`: Schur-complement vertical Jacobian determinant identity.
* `theorem_system_of_analytic_solutions`, `theorem_system_of_analytic_solutions_analytic_g`,
  `corollary_ift2assumption3`: Theorem 5.2 and Corollary 5.2.1.
* `thm52CounterF`, `thm52CounterF_elim_not_analyticAt`, `thm52CounterF_not_analyticSystemSolution`:
  $C^1$ counterexample to intermediate analyticity in Theorem 5.2's proof.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2207_04605

variable {n m : ℕ}

section Coordinates

/-- Append a final scalar coordinate `t` to `y : Fin m → ℝ`. -/
def snocVec (y : Fin m → ℝ) (t : ℝ) : Fin (m + 1) → ℝ := Fin.snoc y t
/-- Drop the final coordinate of `y : Fin (m + 1) → ℝ`. -/
def initVec (y : Fin (m + 1) → ℝ) : Fin m → ℝ := Fin.init y
/-- Extract the final coordinate `y (Fin.last m)` of `y : Fin (m + 1) → ℝ`. -/
def lastCoord (y : Fin (m + 1) → ℝ) : ℝ := y (Fin.last m)
/-- Restrict `v : Fin m → ℝ` to its first `k` coordinates (`k ≤ m`). -/
def prefixVec (v : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) : Fin k → ℝ := fun j ↦ v (Fin.castLE hk j)
/-- Remove component `i` from `v : Fin (m + 1) → ℝ`. -/
def removeComp (i : Fin (m + 1)) (v : Fin (m + 1) → ℝ) : Fin m → ℝ := fun j ↦ v (i.succAbove j)
/-- One-step variable-elimination operator `f^{[1]}(x, y^{\{m\}}) = f^{\{i\}}(x, y^{\{m\}}, h)`. -/
def elimStepFun (f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (i : Fin (m + 1)) (h : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    Fin m → ℝ := removeComp i (f (p.1, snocVec p.2 (h p)))
/-- Scalar equation `((x, y^{\{m\}}), y_m) ↦ f_i(x, y^{\{m\}}, y_m)` for eliminating `y_m`. -/
def lastEqFun (f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (i : Fin (m + 1)) (p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) : ℝ := f (p.1.1, snocVec p.1.2 p.2) i

@[simp] theorem snocVec_castSucc (y : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    snocVec y t j.castSucc = y j := by simp [snocVec]
@[simp] theorem snocVec_last (y : Fin m → ℝ) (t : ℝ) : snocVec y t (Fin.last m) = t := by
  simp [snocVec]
@[simp] theorem initVec_apply (y : Fin (m + 1) → ℝ) (j : Fin m) : initVec y j = y j.castSucc := rfl
@[simp] theorem snocVec_initVec_lastCoord (y : Fin (m + 1) → ℝ) :
    snocVec (initVec y) (lastCoord y) = y := Fin.snoc_init_self y
@[simp] theorem initVec_snocVec (y : Fin m → ℝ) (t : ℝ) : initVec (snocVec y t) = y := by
  simp [initVec, snocVec]
@[simp] theorem lastCoord_snocVec (y : Fin m → ℝ) (t : ℝ) : lastCoord (snocVec y t) = t := by
  simp [lastCoord, snocVec]
@[simp] theorem prefixVec_apply (v : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) (j : Fin k) :
    prefixVec v hk j = v (Fin.castLE hk j) := rfl
@[simp] theorem prefixVec_self (v : Fin m → ℝ) : prefixVec v le_rfl = v := by ext j; simp
@[simp] theorem prefixVec_snocVec_last (v : Fin m → ℝ) (t : ℝ) :
    prefixVec (snocVec v t) (Fin.last m).isLt.le = v := by ext s; exact snocVec_castSucc v t s
@[simp] theorem prefixVec_snocVec_castSucc (v : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    prefixVec (snocVec v t) j.castSucc.isLt.le = prefixVec v j.isLt.le := by
  ext s; exact snocVec_castSucc v t (Fin.castLE j.isLt.le s)
@[simp] theorem removeComp_apply (i : Fin (m + 1)) (v : Fin (m + 1) → ℝ) (j : Fin m) :
    removeComp i v j = v (i.succAbove j) := rfl
@[simp] theorem elimStepFun_apply (f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (i : Fin (m + 1)) (h : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ))
    (j : Fin m) : elimStepFun f i h p j = f (p.1, snocVec p.2 (h p)) (i.succAbove j) := rfl
theorem prefixVec_succ_eq_snocVec (v : Fin m → ℝ) {k : ℕ} (hk : k + 1 ≤ m) :
    prefixVec v hk = snocVec (prefixVec v (Nat.le_of_succ_le hk)) (v ⟨k, hk⟩) := by
  ext j; refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp [Fin.castLE]
theorem mem_boxRect_snocVec_iff {c d : Fin (m + 1) → ℝ} {y : Fin m → ℝ} {t : ℝ} :
    snocVec y t ∈ boxRect c d ↔
      y ∈ boxRect (initVec c) (initVec d) ∧ t ∈ Icc (lastCoord c) (lastCoord d) := by
  rw [mem_boxRect, mem_boxRect, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa [lastCoord] using h (Fin.last m)⟩,
    fun ⟨hy, ht⟩ k ↦ Fin.lastCases (by simpa [lastCoord] using ht) (fun j ↦ by simpa using hy j) k⟩
private theorem mem_boxRect_prefixVec_snoc {c d : Fin m → ℝ} {k : ℕ} (hk : k + 1 ≤ m)
    {y : Fin k → ℝ} {t : ℝ}
    (hy : y ∈ boxRect (prefixVec c (Nat.le_of_succ_le hk)) (prefixVec d (Nat.le_of_succ_le hk)))
    (ht : t ∈ Icc (c ⟨k, hk⟩) (d ⟨k, hk⟩)) :
    snocVec y t ∈ boxRect (prefixVec c hk) (prefixVec d hk) := by
  rw [prefixVec_succ_eq_snocVec c hk, prefixVec_succ_eq_snocVec d hk, mem_boxRect_snocVec_iff]
  exact ⟨by simpa using hy, by simpa using ht⟩
private def snocCLM (m : ℕ) : ((Fin m → ℝ) × ℝ) →L[ℝ] (Fin (m + 1) → ℝ) where
  toFun p := snocVec p.1 p.2
  map_add' _ _ := by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp
  cont := continuous_pi fun k ↦ Fin.lastCases (by dsimp [snocVec]; fun_prop)
    (fun j ↦ by dsimp [snocVec]; fun_prop) k
private def removeCompCLM (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun := removeComp i; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (i.succAbove j)

/-- Continuous linear equivalence `((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (n + m) → ℝ)`. -/
def prodFinEquiv (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd n j))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  left_inv _ := by ext i <;> simp
  right_inv _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  continuous_toFun := continuous_pi fun k ↦
    Fin.addCases (fun i ↦ by simp only [Fin.append_left]; fun_prop)
      (fun j ↦ by simp only [Fin.append_right]; fun_prop) k
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)).prodMk
    (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))
theorem prodFinEquiv_apply (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    prodFinEquiv n m p = Fin.append p.1 p.2 := rfl
theorem prodFinEquiv_symm_apply (v : Fin (n + m) → ℝ) :
    (prodFinEquiv n m).symm v = (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd n j)) := rfl
theorem mem_boxRect_prodFinEquiv_iff {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    {p : (Fin n → ℝ) × (Fin m → ℝ)} :
    prodFinEquiv n m p ∈ boxRect (prodFinEquiv n m (ξ, c)) (prodFinEquiv n m (η, d)) ↔
      p ∈ boxRect ξ η ×ˢ boxRect c d := by
  rw [mem_boxRect, Set.mem_prod, mem_boxRect, mem_boxRect]
  exact ⟨fun h ↦ ⟨fun i ↦ by simpa [prodFinEquiv_apply] using h (Fin.castAdd m i),
      fun j ↦ by simpa [prodFinEquiv_apply] using h (Fin.natAdd n j)⟩,
    fun ⟨hx, hy⟩ k ↦ Fin.addCases (fun i ↦ by simpa [prodFinEquiv_apply] using hx i)
      (fun j ↦ by simpa [prodFinEquiv_apply] using hy j) k⟩

/-- Product-domain Heaviside implicit root function transporting `implicitRootFun`. -/
noncomputable def implicitRootFunProd (f : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ → ℝ)
    (c d : ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  implicitRootFun (fun q ↦ f ((prodFinEquiv n m).symm q.1, q.2)) c d (prodFinEquiv n m p)
private theorem isOrientedCrossAt_transport_iff (f : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ → ℝ)
    (c d : ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) (s y₀ : ℝ) :
    IsOrientedCrossAt (fun q ↦ f ((prodFinEquiv n m).symm q.1, q.2)) c d
        (prodFinEquiv n m p) s y₀ ↔ IsOrientedCrossAt f c d p s y₀ := by
  simp only [isOrientedCrossAt_def, ContinuousLinearEquiv.symm_apply_apply]

/-- `implicitRootFunProd f c d p` agrees pointwise with the Heaviside integral representation. -/
theorem implicitRootFunProd_eq_integral (f : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ → ℝ)
    (c d : ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    implicitRootFunProd f c d p =
      ((1 + pointwiseJumpSign f c d p) / 2) * d + ((1 - pointwiseJumpSign f c d p) / 2) * c -
        pointwiseJumpSign f c d p * ∫ y in Icc c d, heavisideY f p y := by
  have hiff (s : ℝ) : (∃ y₀ ∈ Icc c d, IsOrientedCrossAt
      (fun q ↦ f ((prodFinEquiv n m).symm q.1, q.2)) c d (prodFinEquiv n m p) s y₀) ↔
      (∃ y₀ ∈ Icc c d, IsOrientedCrossAt f c d p s y₀) :=
    exists_congr fun y₀ ↦ and_congr_right fun _ ↦ isOrientedCrossAt_transport_iff f c d p s y₀
  rw [implicitRootFunProd, implicitRootFun_def, pointwiseJumpSign_def, pointwiseJumpSign_def,
    eq_iff_iff.mpr (hiff 1), eq_iff_iff.mpr (hiff (-1))]
  simp only [heavisideY_def, ContinuousLinearEquiv.symm_apply_apply]
theorem implicitRootFunProd_eq_of_isOrientedCrossAt
    {f : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ → ℝ} {c d : ℝ}
    {p : (Fin n → ℝ) × (Fin m → ℝ)} {s y₀ : ℝ}
    (hcd : c < d) (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d p s y₀) :
    implicitRootFunProd f c d p = y₀ :=
  implicitRootFun_eq_of_isOrientedCrossAt hcd hy₀
    ((isOrientedCrossAt_transport_iff f c d p s y₀).mpr hcross)
private theorem isOrientedCrossAt_unique_zero {X : Type*} {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ y : ℝ} (hcross : IsOrientedCrossAt f c d x s y₀) (hy : y ∈ Icc c d)
    (hfy : f (x, y) = 0) : y = y₀ := by
  rw [isOrientedCrossAt_def] at hcross; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [hfy] using hcross.2.1 y ⟨hy.1, hlt⟩
  · simpa [hfy] using hcross.2.2.2 y ⟨hgt, hy.2⟩
/-- Specification of `implicitRootFunProd` under `HasOrientedUniqueRootOn`. -/
theorem implicitRootFunProd_spec {f : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ → ℝ}
    {ξ η : Fin n → ℝ} {c' d' : Fin m → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hc'd' : ∀ j, c' j ≤ d' j)
    (hf : ContinuousOn f ((boxRect ξ η ×ˢ boxRect c' d') ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η ×ˢ boxRect c' d') c d) :
    ContinuousOn (implicitRootFunProd f c d) (boxRect ξ η ×ˢ boxRect c' d') ∧
      (∀ p ∈ boxRect ξ η ×ˢ boxRect c' d',
        implicitRootFunProd f c d p ∈ Icc c d ∧ f (p, implicitRootFunProd f c d p) = 0) ∧
      (∀ p ∈ boxRect ξ η ×ˢ boxRect c' d', ∀ y ∈ Icc c d,
        f (p, y) = 0 → y = implicitRootFunProd f c d p) := by
  let e := prodFinEquiv n m
  have hsm : ∀ q ∈ boxRect (e (ξ, c')) (e (η, d')), e.symm q ∈ boxRect ξ η ×ˢ boxRect c' d' :=
    fun q hq ↦ mem_boxRect_prodFinEquiv_iff.mp (by simpa [e] using hq)
  obtain ⟨hcont, hmem, huniq⟩ := implicitRootFun_spec
    (Fin.addCases (fun i ↦ by simpa [e, prodFinEquiv_apply] using hξη i)
      (fun j ↦ by simpa [e, prodFinEquiv_apply] using hc'd' j))
    (hf.comp (e.symm.continuous.continuousOn.prodMap continuousOn_id)
      fun q hq ↦ ⟨hsm q.1 hq.1, hq.2⟩)
    (by rw [hasOrientedUniqueRootOn_def] at hroot ⊢; refine ⟨hroot.1, fun q hq ↦ ?_⟩
        obtain ⟨y₀, hy₀, s, hc⟩ := hroot.2 _ (hsm q hq)
        exact ⟨y₀, hy₀, s, by rw [isOrientedCrossAt_def] at hc ⊢; simpa [e] using hc⟩)
  exact ⟨hcont.comp e.continuous.continuousOn fun p hp ↦ mem_boxRect_prodFinEquiv_iff.mpr hp,
    fun p hp ↦ by
      have hm := hmem (e p) (mem_boxRect_prodFinEquiv_iff.mpr hp)
      dsimp only [Function.comp_def, Prod.map, id_eq] at hm; rwa [e.symm_apply_apply] at hm,
    fun p hp y hy hfy ↦ huniq (e p) (mem_boxRect_prodFinEquiv_iff.mpr hp) y hy
      (by dsimp only [Function.comp_def, Prod.map, id_eq]; rwa [e.symm_apply_apply])⟩
end Coordinates

section EliminationFamily
/-- A triangular family of scalar elimination functions `h_k : (Fin n → ℝ) × (Fin k → ℝ) → ℝ`. -/
abbrev ElimFamily (n m : ℕ) := ∀ k : Fin m, (Fin n → ℝ) × (Fin k → ℝ) → ℝ
/-- Drop the last elimination function `h (Fin.last m)`. -/
def initElim (h : ElimFamily n (m + 1)) : ElimFamily n m := fun k ↦ h k.castSucc
/-- Extract the last elimination function `h (Fin.last m)`. -/
def lastElim (h : ElimFamily n (m + 1)) : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := h (Fin.last m)
/-- Append a final elimination function `hl` to `h : ElimFamily n m`. -/
def snocElim (h : ElimFamily n m) (hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) : ElimFamily n (m + 1) :=
  Fin.lastCases hl h
@[simp] theorem initElim_snocElim (h : ElimFamily n m) (hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    initElim (snocElim h hl) = h := by funext k; simp [initElim, snocElim]
@[simp] theorem lastElim_snocElim (h : ElimFamily n m) (hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    lastElim (snocElim h hl) = hl := by simp [lastElim, snocElim]
@[simp] theorem snocElim_initElim_lastElim (h : ElimFamily n (m + 1)) :
    snocElim (initElim h) (lastElim h) = h := by
  funext k; refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simp [snocElim, initElim, lastElim]
/-- First `k` coordinates `(g_0(x), ..., g_{k-1}(x))` computed by forward substitution. -/
def solveElimPrefix (h : ElimFamily n m) (x : Fin n → ℝ) : ∀ k : ℕ, k ≤ m → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk => snocVec (solveElimPrefix h x k (Nat.le_of_succ_le hk))
      (h ⟨k, hk⟩ (x, solveElimPrefix h x k (Nat.le_of_succ_le hk)))
/-- Implicit vector function `g(x)` determined by `h` via `\eqref{variable elimination}`. -/
def solveElim (h : ElimFamily n m) (x : Fin n → ℝ) : Fin m → ℝ := solveElimPrefix h x m le_rfl
private theorem solveElimPrefix_castLE (h : ElimFamily n m) (x : Fin n → ℝ)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) (j : Fin k₁) :
    solveElimPrefix h x k₂ hk₂ (Fin.castLE hk₁₂ j) =
      solveElimPrefix h x k₁ (le_trans hk₁₂ hk₂) j := by
  induction k₂ with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk₁₂; exact Fin.elim0 j
  | succ r ih =>
    rcases eq_or_lt_of_le hk₁₂ with rfl | hlt; · rfl
    exact (snocVec_castSucc _ _ (Fin.castLE (Nat.lt_succ_iff.mp hlt) j)).trans
      (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk₂))
/-- Coordinatewise recurrence `g_k(x) = h_k(x, g_0(x), ..., g_{k-1}(x))`. -/
theorem solveElim_apply (h : ElimFamily n m) (x : Fin n → ℝ) (k : Fin m) :
    solveElim h x k = h k (x, prefixVec (solveElim h x) k.isLt.le) := by
  obtain ⟨r, hr⟩ := k; rw [solveElim, show (⟨r, hr⟩ : Fin m) = Fin.castLE hr (Fin.last r) from rfl,
    solveElimPrefix_castLE h x hr le_rfl (Fin.last r)]
  exact (snocVec_last _ _).trans <| congrArg (fun v ↦ h ⟨r, hr⟩ (x, v)) <|
    funext fun j ↦ (solveElimPrefix_castLE h x (Nat.le_of_succ_le hr) le_rfl j).symm
private theorem solveElimPrefix_initElim (h : ElimFamily n (m + 1)) (x : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ m) :
    solveElimPrefix h x k (Nat.le_succ_of_le hk) = solveElimPrefix (initElim h) x k hk := by
  induction k with | zero => rfl | succ r ih => dsimp only [solveElimPrefix]; rw [ih _]; rfl
theorem solveElim_succ (h : ElimFamily n (m + 1)) (x : Fin n → ℝ) :
    solveElim h x =
      snocVec (solveElim (initElim h) x) (lastElim h (x, solveElim (initElim h) x)) := by
  change snocVec (solveElimPrefix h x m (Nat.le_succ m)) _ = _; rw [solveElimPrefix_initElim]; rfl
@[simp] theorem solveElim_snocElim (h : ElimFamily n m) (hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    solveElim (snocElim h hl) x = snocVec (solveElim h x) (hl (x, solveElim h x)) := by
  rw [solveElim_succ, initElim_snocElim, lastElim_snocElim]
/-- Extend `y : Fin k → ℝ` (`k ≤ m`) to `Fin m → ℝ` by successively applying `h_k, ..., h_{m-1}`. -/
def extendElim {n : ℕ} :
    ∀ {m : ℕ}, ElimFamily n m → (Fin n → ℝ) → ∀ k : ℕ, k ≤ m → (Fin k → ℝ) → (Fin m → ℝ)
  | 0, _, _, _, _, _ => Fin.elim0
  | m + 1, h, x, k, hk, y => if hlt : k ≤ m then
      let prev := extendElim (initElim h) x k hlt y; snocVec prev (lastElim h (x, prev))
    else (Nat.le_antisymm hk (Nat.not_le.mp hlt)) ▸ y
@[simp] theorem extendElim_self (h : ElimFamily n m) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    extendElim h x m le_rfl y = y := by
  cases m with | zero => ext j; exact Fin.elim0 j | succ m => simp [extendElim]
theorem extendElim_le (h : ElimFamily n (m + 1)) (x : Fin n → ℝ) {k : ℕ} (hk : k ≤ m)
    (y : Fin k → ℝ) : extendElim h x k (Nat.le_succ_of_le hk) y =
      snocVec (extendElim (initElim h) x k hk y)
        (lastElim h (x, extendElim (initElim h) x k hk y)) := by simp [extendElim, hk]
theorem extendElim_step (h : ElimFamily n m) (x : Fin n → ℝ) {k : ℕ} (hk : k + 1 ≤ m)
    (y : Fin k → ℝ) : extendElim h x k (Nat.le_of_succ_le hk) y =
      extendElim h x (k + 1) hk (snocVec y (h ⟨k, hk⟩ (x, y))) := by
  induction m with | zero => omega | succ m ih =>
    rcases eq_or_lt_of_le hk with heq | hlt
    · obtain rfl := Nat.succ.inj heq
      rw [extendElim_le h x le_rfl y, extendElim_self, extendElim_self]; rfl
    · rw [extendElim_le h x (Nat.le_of_succ_le (Nat.lt_succ_iff.mp hlt)) y,
        extendElim_le h x (Nat.lt_succ_iff.mp hlt), ih (initElim h) (Nat.lt_succ_iff.mp hlt)]; rfl
private theorem extendElim_solveElimPrefix (h : ElimFamily n m) (x : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ m) : extendElim h x k hk (solveElimPrefix h x k hk) = solveElim h x := by
  induction m with | zero => ext j; exact Fin.elim0 j | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt; · rw [extendElim_self]; rfl
    have hk' := Nat.lt_succ_iff.mp hlt
    rw [extendElim_le h x hk', solveElimPrefix_initElim h x k hk', ih (initElim h) hk',
      solveElim_succ]
theorem extendElim_zero (h : ElimFamily n m) (x : Fin n → ℝ) :
    extendElim h x 0 (Nat.zero_le m) Fin.elim0 = solveElim h x :=
  extendElim_solveElimPrefix h x (Nat.zero_le m)
private abbrev SubBoxRect (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (k : Fin m) :
    Set ((Fin n → ℝ) × (Fin k → ℝ)) :=
  boxRect ξ η ×ˢ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le)
private theorem extendElim_mem_boxRect {h : ElimFamily n m} {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hh_mem : ∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k, h k p ∈ Icc (c k) (d k))
    {x : Fin n → ℝ} (hx : x ∈ boxRect ξ η) {k : ℕ} (hk : k ≤ m)
    {y : Fin k → ℝ} (hy : y ∈ boxRect (prefixVec c hk) (prefixVec d hk)) :
    extendElim h x k hk y ∈ boxRect c d := by
  induction m with | zero => exact mem_boxRect.mpr fun j ↦ Fin.elim0 j | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt; · simpa [extendElim_self] using hy
    have hprev := ih (fun j p hp ↦ hh_mem j.castSucc p hp) (Nat.lt_succ_iff.mp hlt) hy
    rw [extendElim_le h x (Nat.lt_succ_iff.mp hlt) y, mem_boxRect_snocVec_iff]
    exact ⟨hprev, hh_mem (Fin.last m) (x, _) ⟨hx, hprev⟩⟩
private theorem solveElim_congr {h₁ h₂ : ElimFamily n m} {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hm : ∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k, h₁ k p ∈ Icc (c k) (d k))
    (heq : ∀ k : Fin m, EqOn (h₁ k) (h₂ k) (SubBoxRect ξ η c d k)) :
    EqOn (solveElim h₁) (solveElim h₂) (boxRect ξ η) := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ m), ∀ x ∈ boxRect ξ η,
      solveElimPrefix h₁ x k hk ∈ boxRect (prefixVec c hk) (prefixVec d hk) ∧
      solveElimPrefix h₁ x k hk = solveElimPrefix h₂ x k hk := fun k ↦ by
    induction k with
    | zero => exact fun _ _ _ ↦ ⟨mem_boxRect.mpr fun j ↦ Fin.elim0 j, rfl⟩
    | succ k ih => exact fun hk x hx ↦ let ⟨hm_k, heq_k⟩ := ih (Nat.le_of_succ_le hk) x hx
        ⟨mem_boxRect_prefixVec_snoc hk hm_k (hm ⟨k, hk⟩ (x, _) ⟨hx, hm_k⟩),
          by change snocVec _ _ = snocVec _ _; rw [heq ⟨k, hk⟩ ⟨hx, hm_k⟩, heq_k]⟩
  exact fun x hx ↦ (hrec m le_rfl x hx).2

end EliminationFamily

section Assumption2
/-- Predecessor index of `r ≠ i` in `Fin (m + 1)`, inverting `i.succAbove`. -/
def predOfNe (i r : Fin (m + 1)) (h : r ≠ i) : Fin m :=
  if hlt : r.val < i.val then ⟨r.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
  else ⟨r.val - 1, by have : r.val ≠ i.val := fun hv ↦ h (Fin.ext hv); omega⟩
private theorem succAbove_predOfNe (i r : Fin (m + 1)) (h : r ≠ i) :
    i.succAbove (predOfNe i r h) = r := by
  unfold predOfNe; split_ifs with hlt
  · exact Fin.succAbove_of_castSucc_lt i _ (show Fin.castSucc ⟨r.val, _⟩ < i from hlt)
  · have : r.val ≠ i.val := fun hv ↦ h (Fin.ext hv)
    rw [Fin.succAbove_of_le_castSucc i _ (Fin.le_def.mpr (by dsimp; omega))]; ext; dsimp; omega
private theorem predOfNe_succAbove (i : Fin (m + 1)) (k : Fin m) :
    predOfNe i (i.succAbove k) (Fin.succAbove_ne i k) = k :=
  Fin.succAbove_right_injective (succAbove_predOfNe i (i.succAbove k) (Fin.succAbove_ne i k))
/-- Permutation on `Fin m` obtained from `φ` by removing `Fin.last m` and `φ (Fin.last m)`. -/
def removePerm (φ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun j := predOfNe (φ (Fin.last m)) (φ j.castSucc) fun h ↦ Fin.castSucc_ne_last j (φ.injective h)
  invFun k := (φ.symm ((φ (Fin.last m)).succAbove k)).castPred fun h ↦
    Fin.succAbove_ne (φ (Fin.last m)) k
      (by simpa [h] using φ.apply_symm_apply ((φ (Fin.last m)).succAbove k))
  left_inv j := Fin.castSucc_injective _ <| by
    rw [Fin.castSucc_castPred, succAbove_predOfNe, Equiv.symm_apply_apply]
  right_inv k := Fin.succAbove_right_injective (p := φ (Fin.last m)) <| by
    simp only [succAbove_predOfNe, Fin.castSucc_castPred, Equiv.apply_symm_apply]
theorem succAbove_removePerm (φ : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    (φ (Fin.last m)).succAbove (removePerm φ j) = φ j.castSucc :=
  succAbove_predOfNe (φ (Fin.last m)) (φ j.castSucc) fun h ↦ Fin.castSucc_ne_last j (φ.injective h)
/-- Extend `φ : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin (m + 1))` sending `Fin.last m` to `i`. -/
def extendPerm (i : Fin (m + 1)) (φ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases i (fun j ↦ i.succAbove (φ j))
  invFun r := if h : r = i then Fin.last m else (φ.symm (predOfNe i r h)).castSucc
  left_inv k := Fin.lastCases (by simp) (fun j ↦ by simp [Fin.succAbove_ne, predOfNe_succAbove]) k
  right_inv r := by by_cases h : r = i <;> simp [h, succAbove_predOfNe]
@[simp] theorem extendPerm_last (i : Fin (m + 1)) (φ : Equiv.Perm (Fin m)) :
    extendPerm i φ (Fin.last m) = i := by simp [extendPerm]
@[simp] theorem extendPerm_castSucc (i : Fin (m + 1)) (φ : Equiv.Perm (Fin m)) (j : Fin m) :
    extendPerm i φ j.castSucc = i.succAbove (φ j) := by simp [extendPerm]
@[simp] theorem removePerm_extendPerm (i : Fin (m + 1)) (φ : Equiv.Perm (Fin m)) :
    removePerm (extendPerm i φ) = φ := by
  ext j; exact congrArg Fin.val (Fin.succAbove_right_injective (p := i)
    (by simpa using succAbove_removePerm (extendPerm i φ) j))
/-- Inductive Assumption 2 (interior single jumps) on `boxRect ξ η ×ˢ boxRect c d`. -/
def HasEliminationJumps {n : ℕ} : ∀ {m : ℕ}, ((Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) →
    Equiv.Perm (Fin m) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → Prop
  | 0, _, _, _, _, _, _ => True
  | m + 1, f, φ, ξ, η, c, d =>
      let hl := implicitRootFunProd (lastEqFun f (φ (Fin.last m))) (lastCoord c) (lastCoord d)
      HasSingleJumpOn (lastEqFun f (φ (Fin.last m)))
          (boxRect ξ η ×ˢ boxRect (initVec c) (initVec d)) (lastCoord c) (lastCoord d) ∧
        HasEliminationJumps (elimStepFun f (φ (Fin.last m)) hl) (removePerm φ) ξ η
          (initVec c) (initVec d)
/-- Boundary-inclusive relaxation of Assumption 2 using `HasOrientedUniqueRootOn`. -/
def HasEliminationRoots {n : ℕ} : ∀ {m : ℕ}, ((Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) →
    Equiv.Perm (Fin m) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → Prop
  | 0, _, _, _, _, _, _ => True
  | m + 1, f, φ, ξ, η, c, d =>
      let hl := implicitRootFunProd (lastEqFun f (φ (Fin.last m))) (lastCoord c) (lastCoord d)
      HasOrientedUniqueRootOn (lastEqFun f (φ (Fin.last m)))
          (boxRect ξ η ×ˢ boxRect (initVec c) (initVec d)) (lastCoord c) (lastCoord d) ∧
        HasEliminationRoots (elimStepFun f (φ (Fin.last m)) hl) (removePerm φ) ξ η
          (initVec c) (initVec d)
/-- Canonical recursive elimination family built from `implicitRootFunProd` (Theorem 2.3). -/
noncomputable def elimFamilyOf {n : ℕ} : ∀ {m : ℕ}, ((Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) →
    Equiv.Perm (Fin m) → (Fin m → ℝ) → (Fin m → ℝ) → ElimFamily n m
  | 0, _, _, _, _ => fun k ↦ Fin.elim0 k
  | m + 1, f, φ, c, d =>
      let hl := implicitRootFunProd (lastEqFun f (φ (Fin.last m))) (lastCoord c) (lastCoord d)
      snocElim (elimFamilyOf (elimStepFun f (φ (Fin.last m)) hl) (removePerm φ)
        (initVec c) (initVec d)) hl
/-- `HasEliminationJumps` implies `HasEliminationRoots`. -/
theorem HasEliminationJumps.hasEliminationRoots
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} (h : HasEliminationJumps f φ ξ η c d) :
    HasEliminationRoots f φ ξ η c d := by
  induction m with | zero => trivial | succ m ih => exact ⟨h.1.hasOrientedUniqueRootOn, ih h.2⟩
private theorem HasEliminationRoots.lt_coords
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} (h : HasEliminationRoots f φ ξ η c d) :
    ∀ j : Fin m, c j < d j := by
  induction m with | zero => exact fun j ↦ Fin.elim0 j | succ m ih =>
    exact Fin.lastCases ((hasOrientedUniqueRootOn_def _ _ _ _).mp h.1).1 (fun r ↦ ih h.2 r)
private theorem hasSingleJumpOn_mono {X : Type*} {f : X × ℝ → ℝ} {S T : Set X} {c d : ℝ}
    (hST : S ⊆ T) (h : HasSingleJumpOn f T c d) : HasSingleJumpOn f S c d := by
  rw [hasSingleJumpOn_def] at h ⊢; exact ⟨h.1, fun p hp ↦ h.2 p (hST hp)⟩
private theorem isOrientedCrossAt_congr {X : Type*} {f₁ f₂ : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ : ℝ} (hy₀ : y₀ ∈ Icc c d) (heq : ∀ y ∈ Icc c d, f₁ (x, y) = f₂ (x, y))
    (hc : IsOrientedCrossAt f₁ c d x s y₀) : IsOrientedCrossAt f₂ c d x s y₀ := by
  rw [isOrientedCrossAt_def] at hc ⊢
  exact ⟨hc.1, fun y hy ↦ heq y ⟨hy.1, le_trans hy.2.le hy₀.2⟩ ▸ hc.2.1 y hy,
    heq y₀ hy₀ ▸ hc.2.2.1, fun y hy ↦ heq y ⟨le_trans hy₀.1 hy.1.le, hy.2⟩ ▸ hc.2.2.2 y hy⟩
private theorem hasSingleJumpOn_congr {X : Type*} {f₁ f₂ : X × ℝ → ℝ} {S : Set X} {c d : ℝ}
    (heq : ∀ x ∈ S, ∀ y ∈ Icc c d, f₁ (x, y) = f₂ (x, y))
    (h : HasSingleJumpOn f₁ S c d) : HasSingleJumpOn f₂ S c d := by
  rw [hasSingleJumpOn_def] at h ⊢
  exact ⟨h.1, fun x hx ↦ let ⟨y₀, hy₀, s, hc⟩ := h.2 x hx
    ⟨y₀, hy₀, s, isOrientedCrossAt_congr (Ioo_subset_Icc_self hy₀) (heq x hx) hc⟩⟩
private theorem hasEliminationJumps_congr
    {f₁ f₂ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} (heq : EqOn f₁ f₂ (boxRect ξ η ×ˢ boxRect c d))
    (h : HasEliminationJumps f₁ φ ξ η c d) :
    HasEliminationJumps f₂ φ ξ η c d ∧ ∀ k : Fin m,
      EqOn (elimFamilyOf f₁ φ c d k) (elimFamilyOf f₂ φ c d k) (SubBoxRect ξ η c d k) := by
  induction m with | zero => exact ⟨trivial, fun k ↦ Fin.elim0 k⟩ | succ m ih =>
    let i := φ (Fin.last m)
    let hl₁ := implicitRootFunProd (lastEqFun f₁ i) (lastCoord c) (lastCoord d)
    let hl₂ := implicitRootFunProd (lastEqFun f₂ i) (lastCoord c) (lastCoord d)
    have hlast : ∀ p ∈ boxRect ξ η ×ˢ boxRect (initVec c) (initVec d),
        ∀ t ∈ Icc (lastCoord c) (lastCoord d), lastEqFun f₁ i (p, t) = lastEqFun f₂ i (p, t) :=
      fun p hp t ht ↦ congrFun (heq ⟨hp.1, mem_boxRect_snocVec_iff.mpr ⟨hp.2, ht⟩⟩) i
    have hroot : ∀ p ∈ boxRect ξ η ×ˢ boxRect (initVec c) (initVec d),
        ∃ y₀ ∈ Ioo (lastCoord c) (lastCoord d), hl₁ p = y₀ ∧ hl₂ p = y₀ := fun p hp ↦ by
      have h1 := (hasSingleJumpOn_def _ _ _ _).mp h.1; obtain ⟨y₀, hy₀, s, hc₁⟩ := h1.2 p hp
      exact ⟨y₀, hy₀,
        implicitRootFunProd_eq_of_isOrientedCrossAt h1.1 (Ioo_subset_Icc_self hy₀) hc₁,
        implicitRootFunProd_eq_of_isOrientedCrossAt h1.1 (Ioo_subset_Icc_self hy₀)
          (isOrientedCrossAt_congr (Ioo_subset_Icc_self hy₀) (hlast p hp) hc₁)⟩
    have hrec := ih (f₂ := elimStepFun f₂ i hl₂) (fun p hp ↦ by
      obtain ⟨_, hy₀, hr₁, hr₂⟩ := hroot p hp; ext j
      change f₁ (p.1, snocVec p.2 (hl₁ p)) (i.succAbove j) =
        f₂ (p.1, snocVec p.2 (hl₂ p)) (i.succAbove j)
      rw [hr₁, hr₂, ← hr₁]
      exact congrFun (heq ⟨hp.1, mem_boxRect_snocVec_iff.mpr
        ⟨hp.2, hr₁ ▸ Ioo_subset_Icc_self hy₀⟩⟩) _) h.2
    dsimp only [elimFamilyOf]
    refine ⟨⟨hasSingleJumpOn_congr hlast h.1, hrec.1⟩,
      Fin.lastCases (fun p hp ↦ by
        obtain ⟨_, _, hr₁, hr₂⟩ := hroot p hp; simpa [snocElim] using hr₁.trans hr₂.symm)
      (fun j p hp ↦ by simpa [snocElim] using hrec.2 j hp)⟩
private theorem hasEliminationJumps_mono_x
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ₁ η₁ ξ₂ η₂ : Fin n → ℝ} {c d : Fin m → ℝ}
    (hsub : boxRect ξ₁ η₁ ⊆ boxRect ξ₂ η₂) (h : HasEliminationJumps f φ ξ₂ η₂ c d) :
    HasEliminationJumps f φ ξ₁ η₁ c d := by
  induction m with | zero => trivial | succ m ih =>
    exact ⟨hasSingleJumpOn_mono (Set.prod_mono hsub Subset.rfl) h.1, ih h.2⟩
private theorem mem_boxRect_prefixVec_last {c d : Fin (m + 1) → ℝ} {y : Fin m → ℝ}
    (hy : y ∈ boxRect (initVec c) (initVec d)) :
    y ∈ boxRect (prefixVec c (Fin.last m).isLt.le) (prefixVec d (Fin.last m).isLt.le) :=
  mem_boxRect.mpr fun k ↦ by
    simpa only [prefixVec_apply, initVec_apply, show Fin.castLE _ k = k.castSucc from Fin.ext rfl]
      using (mem_boxRect.mp hy) k
private theorem elimFamilyOf_roots_core
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} (hroots : HasEliminationRoots f φ ξ η c d) :
    let h := elimFamilyOf f φ c d
    ∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k, h k p ∈ Icc (c k) (d k) ∧
      f (p.1, extendElim h p.1 (k + 1) k.isLt (snocVec p.2 (h k p))) (φ k) = 0 ∧
      ∀ t ∈ Icc (c k) (d k),
        f (p.1, extendElim h p.1 (k + 1) k.isLt (snocVec p.2 t)) (φ k) = 0 → t = h k p := by
  induction m with | zero => intro _ k; exact Fin.elim0 k | succ m ih =>
    let i := φ (Fin.last m)
    let hl := implicitRootFunProd (lastEqFun f i) (lastCoord c) (lastCoord d)
    let hsub := elimFamilyOf (elimStepFun f i hl) (removePerm φ) (initVec c) (initVec d)
    dsimp only [elimFamilyOf]; refine Fin.lastCases (fun p hp ↦ ?_) (fun j p hp ↦ ?_)
    · have h1 := (hasOrientedUniqueRootOn_def _ _ _ _).mp hroots.1
      obtain ⟨y₀, hy₀, s, hc⟩ := h1.2 p hp
      rw [show snocElim hsub hl (Fin.last m) p = y₀ by
        simp only [snocElim, Fin.lastCases_last]
        exact implicitRootFunProd_eq_of_isOrientedCrossAt h1.1 hy₀ hc]
      exact ⟨hy₀, by simpa [lastEqFun, i] using ((isOrientedCrossAt_def _ _ _ _ _ _).mp hc).2.2.1,
        fun t ht hft ↦ isOrientedCrossAt_unique_zero hc ht (by simpa [lastEqFun] using hft)⟩
    · have hstep : ∀ t, f (p.1, extendElim (snocElim hsub hl) p.1 (j + 1)
          (Nat.le_succ_of_le j.isLt) (snocVec p.2 t)) (φ j.castSucc) =
          elimStepFun f i hl (p.1, extendElim hsub p.1 (j + 1) j.isLt (snocVec p.2 t))
            (removePerm φ j) := fun t ↦ by
        rw [extendElim_le _ _ j.isLt, initElim_snocElim, lastElim_snocElim,
          elimStepFun_apply, succAbove_removePerm]
      simp only [snocElim, Fin.lastCases_castSucc]
      exact ⟨(ih hroots.2 j p hp).1, (hstep _).trans (ih hroots.2 j p hp).2.1,
        fun t ht hft ↦ (ih hroots.2 j p hp).2.2 t ht ((hstep t).symm.trans hft)⟩
private theorem elimFamilyOf_jumps_core
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} (hJ : HasEliminationJumps f φ ξ η c d) :
    let h := elimFamilyOf f φ c d
    ∀ k : Fin m, HasSingleJumpOn (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × ℝ ↦
        f (p.1.1, extendElim h p.1.1 (k + 1) k.isLt (snocVec p.1.2 p.2)) (φ k))
      (SubBoxRect ξ η c d k) (c k) (d k) ∧ ∀ p ∈ SubBoxRect ξ η c d k, h k p ∈ Ioo (c k) (d k) := by
  induction m with | zero => intro _ k; exact Fin.elim0 k | succ m ih =>
    let i := φ (Fin.last m)
    let hl := implicitRootFunProd (lastEqFun f i) (lastCoord c) (lastCoord d)
    dsimp only [elimFamilyOf]; refine Fin.lastCases ?_ (fun j ↦ ?_)
    · have h0 := (hasSingleJumpOn_def _ _ _ _).mp hJ.1
      refine ⟨(hasSingleJumpOn_def _ _ _ _).mpr ⟨h0.1, fun p hp ↦ by
          simp only [Fin.val_last, extendElim_self]
          exact h0.2 p ⟨hp.1, mem_boxRect_prefixVec_last hp.2⟩⟩, fun p hp ↦ by
        obtain ⟨y₀, hy₀, _, hc⟩ := h0.2 p hp; simp only [snocElim, Fin.lastCases_last]
        exact (implicitRootFunProd_eq_of_isOrientedCrossAt h0.1 (Ioo_subset_Icc_self hy₀) hc) ▸ hy₀⟩
    · have h0 := (hasSingleJumpOn_def _ _ _ _).mp (ih hJ.2 j).1
      exact ⟨(hasSingleJumpOn_def _ _ _ _).mpr ⟨h0.1, fun p hp ↦ by
          simpa [extendElim_le _ _ j.isLt, initElim_snocElim, lastElim_snocElim,
            elimStepFun_apply, succAbove_removePerm] using h0.2 p hp⟩,
        fun p hp ↦ by simpa [snocElim] using (ih hJ.2 j).2 p hp⟩
/-- Characterization of Assumption 2 (`HasEliminationJumps`) via an `ElimFamily n m` uniquely
solving each single-jump reduced equation into `(c k, d k)`. -/
theorem hasEliminationJumps_iff_exists_elimFamily
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} :
    HasEliminationJumps f φ ξ η c d ↔
      ∃ h : ElimFamily n m,
        ∀ k : Fin m,
          HasSingleJumpOn
            (fun p : ((Fin n → ℝ) × (Fin k → ℝ)) × ℝ ↦
              f (p.1.1, extendElim h p.1.1 (k + 1) k.isLt (snocVec p.1.2 p.2)) (φ k))
            (boxRect ξ η ×ˢ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le))
            (c k) (d k) ∧
          ∀ p ∈ boxRect ξ η ×ˢ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le),
            h k p ∈ Ioo (c k) (d k) ∧
              f (p.1, extendElim h p.1 (k + 1) k.isLt (snocVec p.2 (h k p))) (φ k) = 0 := by
  refine ⟨fun hJ ↦ ⟨elimFamilyOf f φ c d, fun k ↦ ⟨(elimFamilyOf_jumps_core hJ k).1, fun p hp ↦
    ⟨(elimFamilyOf_jumps_core hJ k).2 p hp,
      (elimFamilyOf_roots_core hJ.hasEliminationRoots k p hp).2.1⟩⟩⟩, ?_⟩
  induction m with | zero => intro _; trivial | succ m ih =>
    rintro ⟨h, hh⟩; let i := φ (Fin.last m)
    let hl := implicitRootFunProd (lastEqFun f i) (lastCoord c) (lastCoord d)
    have hjump_last : HasSingleJumpOn (lastEqFun f i)
        (boxRect ξ η ×ˢ boxRect (initVec c) (initVec d)) (lastCoord c) (lastCoord d) := by
      have h0 := (hasSingleJumpOn_def _ _ _ _).mp (hh (Fin.last m)).1
      refine (hasSingleJumpOn_def _ _ _ _).mpr ⟨h0.1, fun p hp ↦ ?_⟩
      have h2 := h0.2 p ⟨hp.1, mem_boxRect_prefixVec_last hp.2⟩
      simp only [Fin.val_last, extendElim_self] at h2
      exact h2
    have hl_eq : ∀ p ∈ boxRect ξ η ×ˢ boxRect (initVec c) (initVec d), lastElim h p = hl p := by
      intro p hp; have h1 := (hasSingleJumpOn_def _ _ _ _).mp hjump_last
      obtain ⟨y₀, hy₀, _, hc⟩ := h1.2 p hp
      rw [show hl p = y₀ from
        implicitRootFunProd_eq_of_isOrientedCrossAt h1.1 (Ioo_subset_Icc_self hy₀) hc]
      exact isOrientedCrossAt_unique_zero hc (Ioo_subset_Icc_self ((hh (Fin.last m)).2 p hp).1)
        (by simpa [lastElim, lastEqFun, i] using ((hh (Fin.last m)).2 p hp).2)
    refine ⟨hjump_last, ih ⟨initElim h, fun j ↦ ?_⟩⟩
    have hext : ∀ p ∈ SubBoxRect ξ η (initVec c) (initVec d) j,
        ∀ t ∈ Icc (initVec c j) (initVec d j),
          f (p.1, extendElim h p.1 (j + 1) (Nat.le_succ_of_le j.isLt) (snocVec p.2 t))
            (φ j.castSucc) =
          elimStepFun f i hl (p.1, extendElim (initElim h) p.1 (j + 1) j.isLt (snocVec p.2 t))
            (removePerm φ j) := fun p hp t ht ↦ by
      rw [extendElim_le h p.1 j.isLt, elimStepFun_apply, succAbove_removePerm]
      congr 1; refine Prod.ext rfl ?_; ext r; refine Fin.lastCases ?_ (fun s ↦ by simp) r
      simp only [snocVec_last]
      exact hl_eq (p.1, _) ⟨hp.1, extendElim_mem_boxRect (fun s q hq ↦
        Ioo_subset_Icc_self ((hh s.castSucc).2 q hq).1)
        hp.1 j.isLt (mem_boxRect_prefixVec_snoc j.isLt hp.2 ht)⟩
    exact ⟨hasSingleJumpOn_congr hext (hh j.castSucc).1, fun p hp ↦ ⟨((hh j.castSucc).2 p hp).1,
      (hext p hp _ (Ioo_subset_Icc_self ((hh j.castSucc).2 p hp).1)).symm.trans
        ((hh j.castSucc).2 p hp).2⟩⟩
end Assumption2

section LemmaSystemElimination
/-- Validity of a triangular elimination family `h` on `boxRect ξ η ×ˢ boxRect c d`. -/
abbrev ElimFamilyValid (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (φ : Equiv.Perm (Fin m)) (ξ η : Fin n → ℝ) (c d : Fin m → ℝ)
    (I : Fin m → Set ℝ) (h : ElimFamily n m) : Prop :=
  (∀ k : Fin m, ContinuousOn (h k)
    (boxRect ξ η ×ˢ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le))) ∧
  (∀ k : Fin m, ∀ x ∈ boxRect ξ η,
    ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le), h k (x, y) ∈ I k) ∧
  (∀ k : Fin m, ∀ x ∈ boxRect ξ η,
    ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le),
    f (x, extendElim h x (k + 1) k.isLt (snocVec y (h k (x, y)))) (φ k) = 0) ∧
  (∀ k : Fin m, ∀ x ∈ boxRect ξ η,
    ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le), ∀ t ∈ Icc (c k) (d k),
    f (x, extendElim h x (k + 1) k.isLt (snocVec y t)) (φ k) = 0 → t = h k (x, y))
/-- Conclusion of Lemma 5.1 for `solveElim (elimFamilyOf f φ c d)`. -/
abbrev SystemElimResult (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (φ : Equiv.Perm (Fin m)) (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) : Prop :=
  ContinuousOn (solveElim (elimFamilyOf f φ c d)) (boxRect ξ η) ∧
    (∀ x ∈ boxRect ξ η, solveElim (elimFamilyOf f φ c d) x ∈ boxRect c d ∧
      f (x, solveElim (elimFamilyOf f φ c d) x) = 0) ∧
    (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d,
      f (x, y) = 0 → y = solveElim (elimFamilyOf f φ c d) x)
/-- Lemma 5.1 (`\label{system of analytic solutions-1}`): a continuous triangular family uniquely
solving each reduced equation determines the unique continuous root `solveElim h` in `boxRect c d`.
-/
theorem lemma_system_elimination
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ} {h : ElimFamily n m}
    (hh_cont : ∀ k : Fin m, ContinuousOn (h k)
      (boxRect ξ η ×ˢ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le)))
    (hh_mem : ∀ k : Fin m, ∀ x ∈ boxRect ξ η,
      ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le), h k (x, y) ∈ Icc (c k) (d k))
    (hh_zero : ∀ k : Fin m, ∀ x ∈ boxRect ξ η,
      ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le),
      f (x, extendElim h x (k + 1) k.isLt (snocVec y (h k (x, y)))) (φ k) = 0)
    (hh_uniq : ∀ k : Fin m, ∀ x ∈ boxRect ξ η,
      ∀ y ∈ boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le), ∀ t ∈ Icc (c k) (d k),
      f (x, extendElim h x (k + 1) k.isLt (snocVec y t)) (φ k) = 0 → t = h k (x, y)) :
    ContinuousOn (solveElim h) (boxRect ξ η) ∧
      (∀ x ∈ boxRect ξ η, solveElim h x ∈ boxRect c d ∧ f (x, solveElim h x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d, f (x, y) = 0 → y = solveElim h x) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m), ContinuousOn (fun x ↦ solveElimPrefix h x k hk)
      (boxRect ξ η) ∧ ∀ x ∈ boxRect ξ η,
        solveElimPrefix h x k hk ∈ boxRect (prefixVec c hk) (prefixVec d hk) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨continuousOn_const, fun _ _ ↦ mem_boxRect.mpr fun j ↦ Fin.elim0 j⟩
    | succ k ih => exact fun hk ↦ let ⟨hc_k, hm_k⟩ := ih (Nat.le_of_succ_le hk)
        ⟨(snocCLM k).continuous.comp_continuousOn (hc_k.prodMk
            ((hh_cont ⟨k, hk⟩).comp (continuousOn_id.prodMk hc_k) fun x hx ↦ ⟨hx, hm_k x hx⟩)),
          fun x hx ↦ mem_boxRect_prefixVec_snoc hk (hm_k x hx) (hh_mem ⟨k, hk⟩ x hx _ (hm_k x hx))⟩
  obtain ⟨hcont, hmem_all⟩ := hprefix m le_rfl
  refine ⟨hcont, fun x hx ↦ ⟨hmem_all x hx, ?_⟩, fun x hx y hy hfy ↦ ?_⟩
  · ext r; have hzk := hh_zero (φ.symm r) x hx _ ((hprefix _ _).2 x hx)
    change f (x, extendElim h x _ _ (solveElimPrefix h x _ _)) _ = 0 at hzk
    rwa [extendElim_solveElimPrefix h x (φ.symm r).isLt, Equiv.apply_symm_apply] at hzk
  · have hdesc : ∀ (d' k : ℕ) (_ : k + d' = m),
        y = extendElim h x k (by omega) (prefixVec y (by omega)) := by
      intro d'; induction d' with
      | zero => intro k hk; obtain rfl : k = m := (by omega); simp
      | succ d' ih =>
        intro k hk; have hlt : k + 1 ≤ m := (by omega); have hprev := ih (k + 1) (by omega)
        have hyk := hh_uniq ⟨k, hlt⟩ x hx (prefixVec y (Nat.le_of_succ_le hlt))
          (mem_boxRect.mpr fun j ↦ (mem_boxRect.mp hy) (Fin.castLE _ j)) (y ⟨k, hlt⟩)
          ((mem_boxRect.mp hy) _) (by
            change f (x, extendElim h x (k + 1) hlt
              (snocVec (prefixVec y (Nat.le_of_succ_le hlt)) (y ⟨k, hlt⟩))) (φ ⟨k, hlt⟩) = 0
            rw [← prefixVec_succ_eq_snocVec y hlt, ← hprev, hfy]; rfl)
        change y ⟨k, hlt⟩ = h ⟨k, hlt⟩ (x, prefixVec y (Nat.le_of_succ_le hlt)) at hyk
        conv_lhs => rw [hprev, prefixVec_succ_eq_snocVec y hlt, hyk,
          ← extendElim_step h x hlt (prefixVec y (Nat.le_of_succ_le hlt))]
    rw [hdesc m 0 (Nat.zero_add m),
      show prefixVec y (Nat.zero_le m) = Fin.elim0 from funext fun j ↦ Fin.elim0 j, extendElim_zero]
/-- Under `HasEliminationRoots` and continuity of `f`, `elimFamilyOf f φ c d` is valid. -/
theorem exists_elimFamily_of_hasEliminationRoots
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ boxRect c d))
    (hroots : HasEliminationRoots f φ ξ η c d) :
    ElimFamilyValid f φ ξ η c d (fun k ↦ Icc (c k) (d k)) (elimFamilyOf f φ c d) := by
  have hcont : ∀ {m' : ℕ} {f' : (Fin n → ℝ) × (Fin m' → ℝ) → (Fin m' → ℝ)}
      {φ' : Equiv.Perm (Fin m')} {c' d' : Fin m' → ℝ},
      ContinuousOn f' (boxRect ξ η ×ˢ boxRect c' d') → HasEliminationRoots f' φ' ξ η c' d' →
      ∀ k : Fin m', ContinuousOn (elimFamilyOf f' φ' c' d' k) (SubBoxRect ξ η c' d' k) := by
    intro m'; induction m' with | zero => intro _ _ _ _ _ _ k; exact Fin.elim0 k | succ m' ih =>
      intro f' φ' c' d' hf' hr'; let i := φ' (Fin.last m')
      let hl := implicitRootFunProd (lastEqFun f' i) (lastCoord c') (lastCoord d')
      obtain ⟨hl_cont, hl_mz, _⟩ := implicitRootFunProd_spec hξη
        (fun j ↦ (hr'.lt_coords j.castSucc).le)
        (((continuous_apply i).comp_continuousOn hf').comp
          ((continuous_fst.comp continuous_fst).continuousOn.prodMk
            ((snocCLM m').continuous.comp
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn)
          fun p hp ↦ ⟨hp.1.1, mem_boxRect_snocVec_iff.mpr ⟨hp.1.2, hp.2⟩⟩) hr'.1
      have hf1c : ContinuousOn (elimStepFun f' i hl)
          (boxRect ξ η ×ˢ boxRect (initVec c') (initVec d')) :=
        (removeCompCLM i).continuous.comp_continuousOn <| hf'.comp (continuousOn_fst.prodMk
          ((snocCLM m').continuous.comp_continuousOn (continuousOn_snd.prodMk hl_cont)))
          fun p hp ↦ ⟨hp.1, mem_boxRect_snocVec_iff.mpr ⟨hp.2, (hl_mz p hp).1⟩⟩
      dsimp only [elimFamilyOf, snocElim]
      refine Fin.lastCases (by simp only [Fin.lastCases_last]; exact hl_cont)
        (fun j ↦ by simp only [Fin.lastCases_castSucc]; exact ih hf1c hr'.2 j)
  let hr := elimFamilyOf_roots_core hroots
  exact ⟨hcont hf hroots, fun k x hx y hy ↦ (hr k (x, y) ⟨hx, hy⟩).1,
    fun k x hx y hy ↦ (hr k (x, y) ⟨hx, hy⟩).2.1, fun k x hx y hy ↦ (hr k (x, y) ⟨hx, hy⟩).2.2⟩
/-- Under `HasEliminationJumps`, `elimFamilyOf f φ c d` maps into `(c k, d k)`. -/
theorem exists_elimFamily_of_hasEliminationJumps
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ boxRect c d))
    (hjump : HasEliminationJumps f φ ξ η c d) :
    ElimFamilyValid f φ ξ η c d (fun k ↦ Ioo (c k) (d k)) (elimFamilyOf f φ c d) :=
  let ⟨hc, _, hz, hu⟩ := exists_elimFamily_of_hasEliminationRoots hξη hf hjump.hasEliminationRoots
  ⟨hc, fun k x hx y hy ↦ (elimFamilyOf_jumps_core hjump k).2 (x, y) ⟨hx, hy⟩, hz, hu⟩
/-- Lemma 5.1 under `HasEliminationRoots`. -/
theorem lemma_system_elimination_of_hasEliminationRoots
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ boxRect c d))
    (hroots : HasEliminationRoots f φ ξ η c d) : SystemElimResult f φ ξ η c d :=
  let ⟨hc, hm, hz, hu⟩ := exists_elimFamily_of_hasEliminationRoots hξη hf hroots
  lemma_system_elimination hc hm hz hu
/-- Lemma 5.1 under `HasEliminationJumps` (Assumption 2). -/
theorem lemma_system_elimination_of_hasEliminationJumps
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {φ : Equiv.Perm (Fin m)}
    {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ boxRect c d))
    (hjump : HasEliminationJumps f φ ξ η c d) : SystemElimResult f φ ξ η c d :=
  lemma_system_elimination_of_hasEliminationRoots hξη hf hjump.hasEliminationRoots
end LemmaSystemElimination

section SchurComplement

private theorem hasDerivAt_update_vec (b : Fin m → ℝ) (j : Fin m) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update b j t) (Pi.single j 1) t₀ := by
  rw [show (fun t : ℝ ↦ Function.update b j t) =
      fun t : ℝ ↦ Function.update b j t₀ + (t - t₀) • (Pi.single j 1 : Fin m → ℝ) by
    ext t k; by_cases hk : k = j <;> simp [hk]]
  simpa using (((hasDerivAt_id' t₀).sub_const t₀).smul_const
    (Pi.single j (1 : ℝ) : Fin m → ℝ)).const_add (Function.update b j t₀)

private theorem snocVec_single (k : Fin m) (s : ℝ) :
    snocVec (Pi.single k (1 : ℝ)) s =
      Pi.single k.castSucc (1 : ℝ) + s • Pi.single (Fin.last m) (1 : ℝ) := by
  ext r; refine Fin.lastCases (by simp) (fun j ↦ by simp [Pi.single_apply, Fin.castSucc_inj]) r

/-- Schur-complement Jacobian determinant identity (lines 1595–1684):
`(jacobianY (elimStepFun f i h) a (initVec b)).det = ((-1)^(i + m) / ∂_{y_m} f_i) * det J_{f,y}`. -/
theorem det_jacobianY_elimStep
    {f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    {a : Fin n → ℝ} {b : Fin (m + 1) → ℝ} {i : Fin (m + 1)} {h : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0)
    (hh : ContDiffAt ℝ 1 h (a, initVec b)) (hhab : h (a, initVec b) = lastCoord b)
    (heq : ∀ᶠ p in 𝓝 (a, initVec b), f (p.1, snocVec p.2 (h p)) i = 0)
    (hpi : jacobianY f a b i (Fin.last m) ≠ 0) :
    ContDiffAt ℝ 1 (elimStepFun f i h) (a, initVec b) ∧
      elimStepFun f i h (a, initVec b) = 0 ∧
      (jacobianY (elimStepFun f i h) a (initVec b)).det =
        ((-1 : ℝ) ^ ((i : ℕ) + m) / jacobianY f a b i (Fin.last m)) * (jacobianY f a b).det := by
  set b' := initVec b; set J := jacobianY f a b; set J₁ := jacobianY (elimStepFun f i h) a b'
  set dh : Fin m → ℝ := fun k ↦ deriv (fun t ↦ h (a, Function.update b' k t)) (b' k)
  have h_eq_b : (a, snocVec b' (h (a, b'))) = (a, b) := by rw [hhab, snocVec_initVec_lastCoord]
  refine ⟨(removeCompCLM i).contDiff.contDiffAt.comp (a, b') ((h_eq_b ▸ hf).comp (a, b')
      (contDiffAt_fst.prodMk ((snocCLM m).contDiff.contDiffAt.comp (a, b')
        (contDiffAt_snd.prodMk hh)))),
    by ext j; rw [elimStepFun_apply, hhab, snocVec_initVec_lastCoord, hfab]; rfl, ?_⟩
  have hf_diff := hf.differentiableAt one_ne_zero; have hh_diff := hh.differentiableAt one_ne_zero
  have hchain : ∀ (r : Fin (m + 1)) (k : Fin m), HasDerivAt (fun t ↦ f (a,
      snocVec (Function.update b' k t) (h (a, Function.update b' k t))) r)
      (J r k.castSucc + J r (Fin.last m) * dh k) (b' k) := fun r k ↦ by
    have hh_c := (show HasFDerivAt h (fderiv ℝ h (a, b')) (a, Function.update b' k (b' k)) by
      simpa [Function.update_self] using hh_diff.hasFDerivAt).comp_hasDerivAt _
      ((hasDerivAt_const (b' k) a).prodMk (hasDerivAt_update_vec b' k (b' k)))
    have hf_d := (show HasFDerivAt f (fderiv ℝ f (a, b))
      (a, snocVec (Function.update b' k (b' k)) (h (a, Function.update b' k (b' k)))) by
        rw [Function.update_eq_self, hhab, snocVec_initVec_lastCoord]; exact hf_diff.hasFDerivAt)
      |>.comp_hasDerivAt (b' k) ((hasDerivAt_const (b' k) a).prodMk
        ((snocCLM m).hasFDerivAt.comp_hasDerivAt (b' k)
          ((hasDerivAt_update_vec b' k (b' k)).prodMk (hh_c.deriv ▸ hh_c))))
    exact (show fderiv ℝ f (a, b) (0, snocVec (Pi.single k 1) (dh k)) r =
        J r k.castSucc + J r (Fin.last m) * dh k by
      rw [← jacobianY_mulVec hf_diff, snocVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Matrix.mulVec_single]
      simp [J, mul_comm]) ▸
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) r).hasFDerivAt
        |>.comp_hasDerivAt (b' k) hf_d)
  have hrow_i : ∀ k : Fin m, J i k.castSucc + J i (Fin.last m) * dh k = 0 := fun k ↦
    (hchain i k).unique ((hasDerivAt_const (b' k) (0 : ℝ)).congr_of_eventuallyEq
      ((show Tendsto (fun t ↦ (a, Function.update b' k t)) (𝓝 (b' k)) (𝓝 (a, b')) by
        simpa [ContinuousAt, Function.update_eq_self] using ((hasDerivAt_const (b' k) a).prodMk
          (hasDerivAt_update_vec b' k (b' k))).continuousAt).eventually heq))
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun p q ↦ if p = q then 1 else if p = Fin.last m then Fin.lastCases 0 dh q else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun p q (hpq : p < q) ↦ by
      simp [U, ne_of_lt hpq, show p ≠ Fin.last m from
        fun hp ↦ not_lt_of_ge (Fin.le_last q) (hp ▸ hpq)]]; simp [U]
  have hJU_cast : ∀ (r : Fin (m + 1)) (k : Fin m),
      (J * U) r k.castSucc = J r k.castSucc + J r (Fin.last m) * dh k := fun r k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
      fun p _ hp ↦ by simp [U, hp, Fin.castSucc_ne_last p]]; simp [U, (Fin.castSucc_ne_last k).symm]
  rw [show J.det = (-1 : ℝ) ^ ((i : ℕ) + m) * J i (Fin.last m) * J₁.det by
    rw [show J.det = (J * U).det by rw [Matrix.det_mul, hU_det, mul_one],
      Matrix.det_succ_row (J * U) i, Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)
        (fun p _ hp ↦ by simp [U, hp]), show U (Fin.last m) (Fin.last m) = 1 by simp [U], mul_one,
        show (J * U).submatrix i.succAbove (Fin.last m).succAbove = J₁ by
          ext j k; simp only [Matrix.submatrix_apply, Fin.succAbove_last]; dsimp only [J₁]
          rw [hJU_cast, jacobianY_apply]; exact (hchain (i.succAbove j) k).deriv.symm, Fin.val_last]
    · intro q _ hq; obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hq
      rw [hJU_cast i k, hrow_i k]; ring, ← mul_assoc, ← mul_assoc]
  field_simp [hpi]; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num

end SchurComplement

/-! ### Theorem 5.2 and Corollary 5.2.1 -/

section MainSystemTheorems

private abbrev OpenBox {k : ℕ} (a ξ η : Fin k → ℝ) : Prop := ∀ i, ξ i < a i ∧ a i < η i
private abbrev SubBox {k : ℕ} (a ξ₀ η₀ ξ η : Fin k → ℝ) : Prop :=
  ∀ i, ξ₀ i ≤ ξ i ∧ ξ i < a i ∧ a i < η i ∧ η i ≤ η₀ i
private theorem boxRect_mem_nhds {k : ℕ} {a ξ η : Fin k → ℝ} (h : OpenBox a ξ η) :
    boxRect ξ η ∈ 𝓝 a :=
  Filter.mem_of_superset (set_pi_mem_nhds Set.finite_univ fun i _ ↦ Ioo_mem_nhds (h i).1 (h i).2)
    fun _ hx ↦ mem_boxRect.mpr fun i ↦ ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2.le⟩
private theorem boxRect_mono_of_bounds {k : ℕ} {a ξ₀ η₀ ξ η : Fin k → ℝ}
    (h : SubBox a ξ₀ η₀ ξ η) : boxRect ξ η ⊆ boxRect ξ₀ η₀ := fun _ hx ↦ mem_boxRect.mpr fun i ↦
  ⟨le_trans (h i).1 (mem_boxRect.mp hx i).1, le_trans (mem_boxRect.mp hx i).2 (h i).2.2.2⟩

private theorem shrink_box_around {k : ℕ} (a ξ₀ η₀ : Fin k → ℝ) (h₀ : OpenBox a ξ₀ η₀)
    {U : Set (Fin k → ℝ)} (hU : U ∈ 𝓝 a) :
    ∃ ξ η : Fin k → ℝ, SubBox a ξ₀ η₀ ξ η ∧ boxRect ξ η ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : Fin k → ℝ := fun i ↦ min (ε / 2) (min (a i - ξ₀ i) (η₀ i - a i))
  have hδ : ∀ i, 0 < δ i := fun i ↦
    lt_min (half_pos hε) (lt_min (sub_pos.mpr (h₀ i).1) (sub_pos.mpr (h₀ i).2))
  refine ⟨fun i ↦ a i - δ i, fun i ↦ a i + δ i, fun i ↦ ?_, fun x hx ↦ hball ?_⟩
  · have := min_le_right (ε / 2) (min (a i - ξ₀ i) (η₀ i - a i))
    have := min_le_left (a i - ξ₀ i) (η₀ i - a i); have := min_le_right (a i - ξ₀ i) (η₀ i - a i)
    exact ⟨by linarith, by linarith [hδ i], by linarith [hδ i], by linarith⟩
  · rw [mem_boxRect] at hx; rw [Metric.mem_ball]
    refine ((dist_pi_le_iff (half_pos hε).le).mpr fun i ↦ ?_).trans_lt (half_lt_self hε)
    have := min_le_left (ε / 2) (min (a i - ξ₀ i) (η₀ i - a i))
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private theorem isOrientedCrossAt_restrict {X : Type*} {f : X × ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ} {x : X}
    {s y₀ : ℝ} (hc : c₁ ≤ c₂) (hd : d₂ ≤ d₁) (hcross : IsOrientedCrossAt f c₁ d₁ x s y₀) :
    IsOrientedCrossAt f c₂ d₂ x s y₀ := by
  rw [isOrientedCrossAt_def] at hcross ⊢
  exact ⟨hcross.1, fun y hy ↦ hcross.2.1 y ⟨le_trans hc hy.1, hy.2⟩,
    hcross.2.2.1, fun y hy ↦ hcross.2.2.2 y ⟨hy.1, le_trans hy.2 hd⟩⟩

private theorem scalar_elim_step {r : ℕ∞ω} (hr : r = 1 ∨ r = ω)
    {f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} {a : Fin n → ℝ} {b : Fin (m + 1) → ℝ}
    {i : Fin (m + 1)} (hf : ContDiffAt ℝ r f (a, b)) (hfab : f (a, b) = 0)
    (hpi : jacobianY f a b i (Fin.last m) ≠ 0) {ξ₀ η₀ : Fin n → ℝ} {c₀ d₀ : Fin (m + 1) → ℝ}
    (hξ₀ : OpenBox a ξ₀ η₀) (hc₀ : OpenBox b c₀ d₀) :
    ∃ (ξ₁ η₁ : Fin n → ℝ) (c₁' d₁' : Fin m → ℝ) (cL dL : ℝ) (hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ),
      SubBox a ξ₀ η₀ ξ₁ η₁ ∧ SubBox (initVec b) (initVec c₀) (initVec d₀) c₁' d₁' ∧
      (lastCoord c₀ ≤ cL ∧ cL < lastCoord b ∧ lastCoord b < dL ∧ dL ≤ lastCoord d₀) ∧
      HasSingleJumpOn (lastEqFun f i) (boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁') cL dL ∧
      hl (a, initVec b) = lastCoord b ∧
      (∀ p ∈ boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁', ContDiffAt ℝ r hl p) ∧
      (∀ p ∈ boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁', hl p ∈ Ioo cL dL ∧
        hl p = implicitRootFunProd (lastEqFun f i) cL dL p) ∧
      (∀ᶠ p in 𝓝 (a, initVec b), f (p.1, snocVec p.2 (hl p)) i = 0) := by
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl <;> simp
  let e := prodFinEquiv n m; set b' := initVec b; set bm := lastCoord b; set a' := e (a, b')
  let Φ : (Fin (n + m) → ℝ) × ℝ → (Fin n → ℝ) × (Fin (m + 1) → ℝ) :=
    fun q ↦ ((e.symm q.1).1, snocVec (e.symm q.1).2 q.2)
  let F : (Fin (n + m) → ℝ) × ℝ → ℝ := fun q ↦ f (Φ q) i
  let F1 : (Fin (n + m) → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q _ ↦ F (q.1, q.2 0)
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hΦ_ab : Φ (a', bm) = (a, b) := by simp [Φ, e, a', b', bm]
  have hF_cd : ContDiffAt ℝ r F (a', bm) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) i).contDiff.contDiffAt.comp
      (a', bm) ((hΦ_ab ▸ hf).comp (a', bm) ((contDiffAt_fst.comp (a', bm)
        (e.symm.contDiff.contDiffAt.comp (a', bm) contDiffAt_fst)).prodMk
          ((snocCLM m).contDiff.contDiffAt.comp (a', bm) ((contDiffAt_snd.comp (a', bm)
            (e.symm.contDiff.contDiffAt.comp (a', bm) contDiffAt_fst)).prodMk contDiffAt_snd))))
  have hF_zero : F (a', bm) = 0 := by dsimp only [F]; rw [hΦ_ab]; exact congrFun hfab i
  have hF_deriv : deriv (fun t ↦ F (a', t)) bm ≠ 0 := by
    rw [show (fun t ↦ F (a', t)) = fun t ↦ f (a, Function.update b (Fin.last m) t) i by
      ext t; simp [F, Φ, e, a', show snocVec b' t = Function.update b (Fin.last m) t by
        ext k; refine Fin.lastCases (by simp) (fun j ↦ by simp [b']) k]]
    simpa [jacobianY_apply, bm, lastCoord] using hpi
  obtain ⟨ξA, ηA, cA, dA, hξA, hcA, hdA, _, hjumpA⟩ :=
    exists_boxRect_hasSingleJumpOn_of_contDiffAt (hF_cd.of_le hr1) hF_zero hF_deriv
  have hF1_cd : ContDiffAt ℝ r F1 (a', fun _ ↦ bm) := contDiffAt_pi.mpr fun _ ↦ hF_cd.comp
    (a', fun _ ↦ bm) (contDiffAt_fst.prodMk (p1.contDiff.contDiffAt.comp _ contDiffAt_snd))
  have hF1_det : (jacobianY F1 a' (fun _ ↦ bm)).det ≠ 0 := by
    rw [Matrix.det_fin_one, jacobianY_apply]; simpa [F1] using hF_deriv
  obtain ⟨ξB, ηB, cB, dB, gB, hξB, hcB, hgBa, hgB_cd, hgB_z⟩ : ∃ (ξB ηB : Fin (n + m) → ℝ)
      (cB dB : Fin 1 → ℝ) (gB : (Fin (n + m) → ℝ) → (Fin 1 → ℝ)),
      OpenBox a' ξB ηB ∧ (cB 0 < bm ∧ bm < dB 0) ∧ gB a' = (fun _ ↦ bm) ∧
      (∀ q ∈ boxRect ξB ηB, ContDiffAt ℝ r gB q) ∧
      (∀ q ∈ boxRect ξB ηB, gB q ∈ boxRect cB dB ∧ F1 (q, gB q) = 0) := by
    rcases hr with rfl | rfl
    · obtain ⟨ξB, ηB, cB, dB, gB, hξB, hcB, hgBa, _, hgB_cd, hgB_z, _, _⟩ :=
        classical_implicit_function_rect hF1_cd (by ext _; exact hF_zero) hF1_det
      exact ⟨ξB, ηB, cB, dB, gB, hξB, hcB 0, hgBa, hgB_cd, hgB_z⟩
    · obtain ⟨ξB, ηB, cB, dB, gB, hξB, hcB, hgBa, _, _, hgB_an, hgB_z, _, _⟩ :=
        analytic_implicit_function_rect hF1_cd.analyticAt (by ext _; exact hF_zero) hF1_det
      exact ⟨ξB, ηB, cB, dB, gB, hξB, hcB 0, hgBa, fun q hq ↦ (hgB_an q hq).contDiffAt, hgB_z⟩
  set cL := max (lastCoord c₀) (max cA (cB 0)); set dL := min (lastCoord d₀) (min dA (dB 0))
  have hcL : cL < bm ∧ bm < dL :=
    ⟨max_lt (hc₀ (Fin.last m)).1 (max_lt hcA hcB.1), lt_min (hc₀ (Fin.last m)).2 (lt_min hdA hcB.2)⟩
  let hl : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ gB (e p) 0
  obtain ⟨ξP, ηP, hξP, hboxP⟩ := shrink_box_around a' (e (ξ₀, initVec c₀)) (e (η₀, initVec d₀))
    (fun k ↦ by dsimp only [a', b', e]; refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) k <;>
        simp [prodFinEquiv_apply, initVec_apply, hξ₀, hc₀])
    (Filter.inter_mem (boxRect_mem_nhds hξA) (Filter.inter_mem (boxRect_mem_nhds hξB)
      (((continuous_apply 0).continuousAt.comp ((hgB_cd a' (mem_boxRect.mpr fun k ↦
        ⟨(hξB k).1.le, (hξB k).2.le⟩)).continuousAt)).preimage_mem_nhds
        (by simpa [hgBa] using Ioo_mem_nhds hcL.1 hcL.2))))
  set ξ₁ := (e.symm ξP).1; set η₁ := (e.symm ηP).1
  set c₁' := (e.symm ξP).2; set d₁' := (e.symm ηP).2
  have hbox_eq : ∀ p ∈ boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁', e p ∈ boxRect ξP ηP := fun p hp ↦ by
    rw [← e.apply_symm_apply ξP, ← e.apply_symm_apply ηP]
    exact (mem_boxRect_prodFinEquiv_iff (ξ := ξ₁) (η := η₁) (c := c₁') (d := d₁')).mpr hp
  have hjump : HasSingleJumpOn (lastEqFun f i) (boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁') cL dL :=
    (hasSingleJumpOn_def _ _ _ _).mpr ⟨lt_trans hcL.1 hcL.2, fun p hp ↦
      let hP := hboxP (hbox_eq p hp)
      let ⟨y₀, _, s, hcA_c⟩ := ((hasSingleJumpOn_def _ _ _ _).mp hjumpA).2 (e p) hP.1
      ⟨y₀, (isOrientedCrossAt_unique_zero hcA_c
        ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP.2.2.1.le,
         le_trans hP.2.2.2.le (le_trans (min_le_right _ _) (min_le_left _ _))⟩
        (congrFun (hgB_z (e p) hP.2.1).2 0)) ▸ hP.2.2, s,
        isOrientedCrossAt_restrict (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (min_le_right _ _) (min_le_left _ _))
          ((isOrientedCrossAt_transport_iff (lastEqFun f i) cA dA p s y₀).mp hcA_c)⟩⟩
  refine ⟨ξ₁, η₁, c₁', d₁', cL, dL, hl,
    fun k ↦ by simpa [ξ₁, η₁, a', e, prodFinEquiv_apply, prodFinEquiv_symm_apply]
      using hξP (Fin.castAdd m k),
    fun j ↦ by simpa [c₁', d₁', a', b', e, prodFinEquiv_apply, prodFinEquiv_symm_apply]
      using hξP (Fin.natAdd n j),
    ⟨le_max_left _ _, hcL.1, hcL.2, min_le_left _ _⟩, hjump, by simp [hl, a', e, hgBa],
    fun p hp ↦ p1.contDiff.contDiffAt.comp p
      ((hgB_cd _ (hboxP (hbox_eq p hp)).2.1).comp p e.contDiff.contDiffAt), fun p hp ↦ ?_,
    by filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (boxRect_mem_nhds hξB)] with p hp
       simpa [F1, F, Φ, e, hl] using congrFun (hgB_z (e p) hp).2 0⟩
  have hP := hboxP (hbox_eq p hp)
  obtain ⟨y₀, hy₀, _, hc⟩ := ((hasSingleJumpOn_def _ _ _ _).mp hjump).2 p hp
  rw [implicitRootFunProd_eq_of_isOrientedCrossAt
    (lt_trans hcL.1 hcL.2) (Ioo_subset_Icc_self hy₀) hc]
  exact ⟨hP.2.2, isOrientedCrossAt_unique_zero hc (Ioo_subset_Icc_self hP.2.2)
    (by simpa [F1, F, Φ, e, hl, lastEqFun] using congrFun (hgB_z (e p) hP.2.1).2 0)⟩

private theorem solveElim_contDiffAt {r : ℕ∞ω} {ξ η : Fin n → ℝ} {c d : Fin m → ℝ}
    {h : ElimFamily n m} (hh_mem : ∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k, h k p ∈ Icc (c k) (d k))
    (hh_cd : ∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k, ContDiffAt ℝ r (h k) p) :
    ∀ x ∈ boxRect ξ η, ContDiffAt ℝ r (solveElim h) x := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ m), ∀ x ∈ boxRect ξ η,
      solveElimPrefix h x k hk ∈ boxRect (prefixVec c hk) (prefixVec d hk) ∧
      ContDiffAt ℝ r (fun z ↦ solveElimPrefix h z k hk) x := fun k ↦ by
    induction k with
    | zero => exact fun _ _ _ ↦ ⟨mem_boxRect.mpr fun j ↦ Fin.elim0 j, contDiffAt_const⟩
    | succ k ih => exact fun hk x hx ↦ let ⟨hm_k, hc_k⟩ := ih (Nat.le_of_succ_le hk) x hx
        ⟨mem_boxRect_prefixVec_snoc hk hm_k (hh_mem ⟨k, hk⟩ (x, _) ⟨hx, hm_k⟩),
          (snocCLM k).contDiff.contDiffAt.comp x
            (hc_k.prodMk ((hh_cd ⟨k, hk⟩ _ ⟨hx, hm_k⟩).comp x (contDiffAt_id.prodMk hc_k)))⟩
  exact fun x hx ↦ (hrec m le_rfl x hx).2

private theorem system_elim_induction {r : ℕ∞ω} (hr : r = 1 ∨ r = ω)
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : ContDiffAt ℝ r f (a, b)) (hfab : f (a, b) = 0) (hdet : (jacobianY f a b).det ≠ 0)
    {ξ₀ η₀ : Fin n → ℝ} {c₀ d₀ : Fin m → ℝ} (hξ₀ : OpenBox a ξ₀ η₀) (hc₀ : OpenBox b c₀ d₀) :
    ∃ (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (φ : Equiv.Perm (Fin m)) (h : ElimFamily n m),
      SubBox a ξ₀ η₀ ξ η ∧ SubBox b c₀ d₀ c d ∧ HasEliminationJumps f φ ξ η c d ∧
      (∀ k : Fin m, ∀ p ∈ SubBoxRect ξ η c d k,
        ContDiffAt ℝ r (h k) p ∧ h k p ∈ Ioo (c k) (d k) ∧ h k p = elimFamilyOf f φ c d k p) := by
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl <;> simp
  induction m generalizing ξ₀ η₀ with
  | zero => exact ⟨ξ₀, η₀, c₀, d₀, Equiv.refl _, fun k ↦ Fin.elim0 k,
      fun k ↦ ⟨le_rfl, (hξ₀ k).1, (hξ₀ k).2, le_rfl⟩,
      fun j ↦ Fin.elim0 j, trivial, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨i, hpi⟩ : ∃ i : Fin (m + 1), jacobianY f a b i (Fin.last m) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdet (Matrix.det_eq_zero_of_column_eq_zero (Fin.last m) hall)
    obtain ⟨ξ₁, η₁, c₁', d₁', cL, dL, hl, hξ₁, hc₁', hcL, hjump₁, hlab, hl_cd, hl_spec, heq_hl⟩ :=
      scalar_elim_step hr hf hfab hpi hξ₀ hc₀
    have hab₁ : (a, initVec b) ∈ boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁' :=
      ⟨mem_boxRect.mpr fun k ↦ ⟨(hξ₁ k).2.1.le, (hξ₁ k).2.2.1.le⟩,
       mem_boxRect.mpr fun j ↦ ⟨(hc₁' j).2.1.le, (hc₁' j).2.2.1.le⟩⟩
    obtain ⟨_, hf1_zero, hf1_det_eq⟩ :=
      det_jacobianY_elimStep (hf.of_le hr1) hfab ((hl_cd _ hab₁).of_le hr1) hlab heq_hl hpi
    have h_eq_b : (a, snocVec (initVec b) (hl (a, initVec b))) = (a, b) := by
      rw [hlab, snocVec_initVec_lastCoord]
    have hf1_cd : ContDiffAt ℝ r (elimStepFun f i hl) (a, initVec b) :=
      (removeCompCLM i).contDiff.contDiffAt.comp (a, initVec b) ((h_eq_b ▸ hf).comp (a, initVec b)
        (contDiffAt_fst.prodMk ((snocCLM m).contDiff.contDiffAt.comp (a, initVec b)
          (contDiffAt_snd.prodMk (hl_cd _ hab₁)))))
    obtain ⟨ξ, η, c', d', φ', h_init, hξ, hc', hjump_init, hh_init⟩ := ih hf1_cd hf1_zero
      (by rw [hf1_det_eq]; exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) hpi) hdet)
      (fun k ↦ ⟨(hξ₁ k).2.1, (hξ₁ k).2.2.1⟩) (fun j ↦ ⟨(hc₁' j).2.1, (hc₁' j).2.2.1⟩)
    set c := snocVec c' cL; set d := snocVec d' dL
    set φ := extendPerm i φ'; set h := snocElim h_init hl
    have hsub_xy : boxRect ξ η ×ˢ boxRect c' d' ⊆ boxRect ξ₁ η₁ ×ˢ boxRect c₁' d₁' :=
      Set.prod_mono (boxRect_mono_of_bounds hξ) (boxRect_mono_of_bounds hc')
    have hcongr := hasEliminationJumps_congr (f₂ := elimStepFun f i
      (implicitRootFunProd (lastEqFun f i) (lastCoord c) (lastCoord d)))
      (fun p hp ↦ by simp [elimStepFun, c, d, (hl_spec p (hsub_xy hp)).2]) hjump_init
    refine ⟨ξ, η, c, d, φ, h,
      fun k ↦ ⟨le_trans (hξ₁ k).1 (hξ k).1, (hξ k).2.1, (hξ k).2.2.1,
        le_trans (hξ k).2.2.2 (hξ₁ k).2.2.2⟩,
      Fin.lastCases (by simpa [c, d, lastCoord] using hcL) (fun s ↦ by
        simpa [c, d] using (⟨le_trans (hc₁' s).1 (hc' s).1, (hc' s).2.1, (hc' s).2.2.1,
          le_trans (hc' s).2.2.2 (hc₁' s).2.2.2⟩ : c₀ s.castSucc ≤ c' s ∧
            c' s < b s.castSucc ∧ b s.castSucc < d' s ∧ d' s ≤ d₀ s.castSucc)),
      ⟨by simpa [φ, c, d] using hasSingleJumpOn_mono hsub_xy hjump₁,
       by simpa [φ, c, d] using hcongr.1⟩,
      Fin.lastCases (fun p hp ↦ by
        have hp' := hsub_xy (by simpa [c, d] using hp); dsimp only [elimFamilyOf]
        exact ⟨by simpa [h, snocElim] using hl_cd p hp',
          by simpa [h, snocElim, c, d] using (hl_spec p hp').1,
          by simpa [h, φ, c, d, snocElim] using (hl_spec p hp').2⟩)
      (fun j p hp ↦ by
        obtain ⟨hcd, hioo, heq⟩ := hh_init j p (by simpa [c, d] using hp); dsimp only [elimFamilyOf]
        exact ⟨by simpa [h, snocElim] using hcd, by simpa [h, snocElim, c, d] using hioo,
          by simpa [h, φ, c, d, snocElim] using
            heq.trans (hcongr.2 j (by simpa [c, d] using hp))⟩)⟩

/-- Shared conclusion bundle for Theorem 5.2 and Corollary 5.2.1. -/
abbrev AnalyticSystemSolution
    (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (regH : ∀ k : Fin m, ((Fin n → ℝ) × (Fin k → ℝ) → ℝ) → ((Fin n → ℝ) × (Fin k → ℝ)) → Prop)
    (extra : ((Fin n → ℝ) → (Fin m → ℝ)) → (Fin n → ℝ) → Prop) : Prop :=
  ∃ (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (φ : Equiv.Perm (Fin m)) (h : ElimFamily n m),
    (∀ k, ξ k < a k ∧ a k < η k) ∧ (∀ j, c j < b j ∧ b j < d j) ∧
    ContinuousOn f (boxRect ξ η ×ˢ boxRect c d) ∧ HasEliminationJumps f φ ξ η c d ∧
    (∀ k : Fin m, ∀ p ∈ boxRect ξ η ×ˢ
      boxRect (prefixVec c k.isLt.le) (prefixVec d k.isLt.le),
      h k p ∈ Ioo (c k) (d k) ∧ h k p = elimFamilyOf f φ c d k p ∧ regH k (h k) p) ∧
    (∀ x ∈ boxRect ξ η, extra (solveElim h) x) ∧ solveElim h a = b ∧
    (∀ x ∈ boxRect ξ η, solveElim h x ∈ boxRect c d ∧ f (x, solveElim h x) = 0) ∧
    (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d, f (x, y) = 0 → y = solveElim h x)

private theorem system_elim_core {r : ℕ∞ω} (hr : r = 1 ∨ r = ω)
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : ContDiffAt ℝ r f (a, b)) (hfab : f (a, b) = 0) (hdet : (jacobianY f a b).det ≠ 0) :
    AnalyticSystemSolution f a b (fun _ g p ↦ ContDiffAt ℝ r g p)
      (fun s x ↦ ContDiffAt ℝ r s x) := by
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl <;> simp
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp ((hf.of_le hr1).eventually (by simp))
  obtain ⟨ξ₀, η₀, hξ₀, hboxU⟩ := shrink_box_around a (fun k ↦ a k - 1) (fun k ↦ a k + 1)
    (fun _ ↦ ⟨by linarith, by linarith⟩) hU
  obtain ⟨c₀, d₀, hc₀, hboxV⟩ := shrink_box_around b (fun j ↦ b j - 1) (fun j ↦ b j + 1)
    (fun _ ↦ ⟨by linarith, by linarith⟩) hV
  obtain ⟨ξ, η, c, d, φ, h, hξ, hc, hJ, hh⟩ := system_elim_induction hr hf hfab hdet
    (fun k ↦ ⟨(hξ₀ k).2.1, (hξ₀ k).2.2.1⟩) (fun j ↦ ⟨(hc₀ j).2.1, (hc₀ j).2.2.1⟩)
  have hf_c : ContinuousOn f (boxRect ξ η ×ˢ boxRect c d) := fun z hz ↦
    (show ContDiffAt ℝ 1 f z from hUV ⟨hboxU (boxRect_mono_of_bounds hξ hz.1),
      hboxV (boxRect_mono_of_bounds hc hz.2)⟩).continuousAt.continuousWithinAt
  obtain ⟨_, hsol, huniq⟩ := lemma_system_elimination_of_hasEliminationJumps
    (fun k ↦ (lt_trans (hξ k).2.1 (hξ k).2.2.1).le) hf_c hJ
  have heq : EqOn (solveElim h) (solveElim (elimFamilyOf f φ c d)) (boxRect ξ η) :=
    solveElim_congr (fun k p hp ↦ Ioo_subset_Icc_self (hh k p hp).2.1)
      (fun k p hp ↦ (hh k p hp).2.2)
  have ha : a ∈ boxRect ξ η := mem_boxRect.mpr fun k ↦ ⟨(hξ k).2.1.le, (hξ k).2.2.1.le⟩
  exact ⟨ξ, η, c, d, φ, h, fun k ↦ ⟨(hξ k).2.1, (hξ k).2.2.1⟩, fun j ↦ ⟨(hc j).2.1, (hc j).2.2.1⟩,
    hf_c, hJ, fun k p hp ↦ ⟨(hh k p hp).2.1, (hh k p hp).2.2, (hh k p hp).1⟩,
    solveElim_contDiffAt (fun k p hp ↦ Ioo_subset_Icc_self (hh k p hp).2.1)
      (fun k p hp ↦ (hh k p hp).1),
    (heq ha).trans
      (huniq a ha b (mem_boxRect.mpr fun j ↦ ⟨(hc j).2.1.le, (hc j).2.2.1.le⟩) hfab).symm,
    fun x hx ↦ heq hx ▸ hsol x hx, fun x hx y hy hfy ↦ (huniq x hx y hy hfy).trans (heq hx).symm⟩

/-- Theorem 5.2 (`\label{system of analytic solutions}`, $C^1$ form): if `f` is $C^1$ at `(a, b)`
with `f (a, b) = 0` and `(jacobianY f a b).det ≠ 0`, then on a compact rectangle containing
`(a, b)` in its interior, `f` satisfies Assumption 2 (`HasEliminationJumps`) and the unique
implicit function is computed by `solveElim h` for a $C^1$ elimination family `h`. -/
theorem theorem_system_of_analytic_solutions
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0) (hdet : (jacobianY f a b).det ≠ 0) :
    AnalyticSystemSolution f a b (fun _ g p ↦ ContDiffAt ℝ 1 g p) (fun s x ↦ ContDiffAt ℝ 1 s x) :=
  system_elim_core (Or.inl rfl) hf hfab hdet

/-- Theorem 5.2 (`\label{system of analytic solutions}`, with analytic implicit function `g`):
if `g` is real-analytic at `a` and solves `f (x, g x) = 0` near `a` with `g a = b`, then
`solveElim h` agrees with `g` and is real-analytic throughout `boxRect ξ η`. -/
theorem theorem_system_of_analytic_solutions_analytic_g
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0) (hdet : (jacobianY f a b).det ≠ 0)
    (hga : g a = b) (hg_an : AnalyticAt ℝ g a) (hg_zero : ∀ᶠ x in 𝓝 a, f (x, g x) = 0) :
    AnalyticSystemSolution f a b (fun _ g p ↦ ContDiffAt ℝ 1 g p)
      (fun s x ↦ g x = s x ∧ AnalyticAt ℝ s x) := by
  obtain ⟨ξ₁, η₁, c, d, φ, h, hξ₁, hc, hf_c₁, hJ₁, hh_c₁, _, hs_ab, hs_z₁, hs_u₁⟩ :=
    theorem_system_of_analytic_solutions hf hfab hdet
  obtain ⟨U, hU_sub, hU_open, haU⟩ := mem_nhds_iff.mp <|
    Filter.inter_mem (boxRect_mem_nhds hξ₁) (Filter.inter_mem
      (hg_an.continuousAt.preimage_mem_nhds (hga.symm ▸ boxRect_mem_nhds hc))
      (Filter.inter_mem hg_zero hg_an.eventually_analyticAt))
  obtain ⟨ξ, η, hξ, hboxU⟩ := shrink_box_around a ξ₁ η₁ hξ₁ (hU_open.mem_nhds haU)
  have hsub : boxRect ξ η ⊆ boxRect ξ₁ η₁ := fun x hx ↦ (hU_sub (hboxU hx)).1
  refine ⟨ξ, η, c, d, φ, h, fun k ↦ ⟨(hξ k).2.1, (hξ k).2.2.1⟩, hc,
    hf_c₁.mono (Set.prod_mono hsub Subset.rfl), hasEliminationJumps_mono_x hsub hJ₁,
    fun k p hp ↦ hh_c₁ k p ⟨hsub hp.1, hp.2⟩, fun x hx ↦ ?_,
    hs_ab, fun x hx ↦ hs_z₁ x (hsub hx), fun x hx ↦ hs_u₁ x (hsub hx)⟩
  have hev : solveElim h =ᶠ[𝓝 x] g := by
    filter_upwards [hU_open.mem_nhds (hboxU hx)] with z hz
    obtain ⟨hz1, hgz_b, hgz_z, _⟩ := hU_sub hz; exact (hs_u₁ z hz1 (g z) hgz_b hgz_z).symm
  exact ⟨hev.self_of_nhds.symm, (hU_sub (hboxU hx)).2.2.2.congr hev.symm⟩

/-- Corollary 5.2.1 (`\label{ift2assumption3}`): if every component of `f` is real-analytic at
`(a, b)` with `f (a, b) = 0` and `(jacobianY f a b).det ≠ 0`, then every intermediate elimination
function `h k` and the implicit function `solveElim h` are real-analytic throughout their compact
rectangles. -/
theorem corollary_ift2assumption3
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : AnalyticAt ℝ f (a, b)) (hfab : f (a, b) = 0) (hdet : (jacobianY f a b).det ≠ 0) :
    AnalyticSystemSolution f a b (fun _ g p ↦ AnalyticAt ℝ g p) (fun s x ↦ AnalyticAt ℝ s x) := by
  obtain ⟨ξ, η, c, d, φ, h, hξ, hc, hf_c, hJ, hh_c, hs_c, hs_ab, hs_z, hs_u⟩ :=
    system_elim_core (Or.inr rfl) hf.contDiffAt hfab hdet
  exact ⟨ξ, η, c, d, φ, h, hξ, hc, hf_c, hJ,
    fun k p hp ↦ ⟨(hh_c k p hp).1, (hh_c k p hp).2.1, (hh_c k p hp).2.2.analyticAt⟩,
    fun x hx ↦ (hs_c x hx).analyticAt, hs_ab, hs_z, hs_u⟩

end MainSystemTheorems

/-! ### Counterexample to Intermediate Analyticity in Theorem 5.2's Proof -/

section Theorem52Counterexample

/-- Explicit $C^1$ system `f(x, y_1, y_2) = (y_1, y_2 - y_1 |y_1|)` with nondegenerate Jacobian at
`(0, 0)` and constant real-analytic implicit function `g = 0`, refuting lines 1588–1591 of
`Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`). -/
def thm52CounterF (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![p.2 0, p.2 1 - p.2 0 * |p.2 0|]

theorem thm52CounterF_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    thm52CounterF p = ![p.2 0, p.2 1 - p.2 0 * |p.2 0|] := rfl

private theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u * |u|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((show -(1 * t + t * 1) = 2 * |t| by rw [abs_of_neg ht]; ring) ▸
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun u hu ↦ by dsimp; rw [abs_of_neg hu]; ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun u : ℝ ↦ |u|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu]
  · exact ((show 1 * t + t * 1 = 2 * |t| by rw [abs_of_pos ht]; ring) ▸
      (hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ by dsimp; rw [abs_of_pos hu])

/-- `thm52CounterF` is globally $C^1$. -/
theorem contDiff_thm52CounterF : ContDiff ℝ 1 thm52CounterF := by
  have hmul : ContDiff ℝ 1 (fun u : ℝ ↦ u * |u|) := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, by
      rw [show deriv (fun u : ℝ ↦ u * |u|) = fun t ↦ 2 * |t| from
        funext fun t ↦ (hasDerivAt_mul_abs t).deriv]; fun_prop⟩
  let p2 (j : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  refine contDiff_pi.mpr fun j ↦ ?_; fin_cases j
  · exact (p2 0).contDiff.comp contDiff_snd
  · exact ((p2 1).contDiff.comp contDiff_snd).sub (hmul.comp ((p2 0).contDiff.comp contDiff_snd))

/-- `thm52CounterF` vanishes at `(0, 0)` and has vertical Jacobian determinant `1 ≠ 0`. -/
theorem thm52CounterF_origin_and_det :
    thm52CounterF (0, 0) = 0 ∧ (jacobianY thm52CounterF 0 0).det = 1 :=
  ⟨by ext j; fin_cases j <;> simp [thm52CounterF_def],
   by rw [Matrix.det_fin_two]; simp [jacobianY_apply, thm52CounterF_def]⟩

/-- The unique global implicit function of `thm52CounterF (x, y) = 0` is constant `0`. -/
theorem thm52CounterF_unique_analytic_implicit :
    AnalyticOnNhd ℝ (fun _ : Fin 1 → ℝ ↦ (0 : Fin 2 → ℝ)) Set.univ ∧
      ∀ (x : Fin 1 → ℝ) (y : Fin 2 → ℝ), thm52CounterF (x, y) = 0 ↔ y = 0 := by
  refine ⟨fun _ _ ↦ analyticAt_const, fun _ y ↦
    ⟨fun h ↦ ?_, fun h ↦ h ▸ thm52CounterF_origin_and_det.1⟩⟩
  have h0 : y 0 = 0 := by simpa [thm52CounterF_def] using congrFun h 0
  have h1 : y 1 = 0 := by simpa [thm52CounterF_def, h0] using congrFun h 1
  ext j; fin_cases j <;> simp [h0, h1]

/-- For eliminating `y_2` (`Fin.last 1`), `i = 1` is the unique nonvanishing pivot at `(0, 0)`. -/
theorem thm52CounterF_unique_pivot (i : Fin 2) :
    jacobianY thm52CounterF 0 0 i (Fin.last 1) ≠ 0 ↔ i = 1 := by
  fin_cases i <;> simp [jacobianY_apply, thm52CounterF_def]

/-- Any local elimination function `h` solving `thm52CounterF _ 1 = 0` for `y_2` near `(0, 0)`
fails to be real-analytic at `(0, 0)`. -/
theorem thm52CounterF_elim_not_analyticAt {h : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ}
    (heq : ∀ᶠ p in 𝓝 ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)),
      thm52CounterF (p.1, snocVec p.2 (h p)) 1 = 0) : ¬ AnalyticAt ℝ h (0, 0) := fun han ↦ by
  let γ : ℝ →L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    (0 : ℝ →L[ℝ] (Fin 1 → ℝ)).prod (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  have hγ0 : γ 0 = (0, 0) := map_zero γ
  have hev : (fun t ↦ h (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t * |t| := by
    filter_upwards [(hγ0 ▸ (γ.analyticAt 0).continuousAt.tendsto).eventually heq] with t ht
    change thm52CounterF (0, snocVec (fun _ : Fin 1 ↦ t) (h (γ t))) 1 = 0 at ht
    rw [thm52CounterF_def] at ht
    have h0 : snocVec (fun _ : Fin 1 ↦ t) (h (γ t)) 0 = t :=
      snocVec_castSucc (fun _ : Fin 1 ↦ t) (h (γ t)) 0
    have h1 : snocVec (fun _ : Fin 1 ↦ t) (h (γ t)) 1 = h (γ t) :=
      snocVec_last (fun _ : Fin 1 ↦ t) (h (γ t))
    simpa [h0, h1, sub_eq_zero] using ht
  have hd : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ t * |t|)) 0 :=
    (((((hγ0 ▸ han : AnalyticAt ℝ h (γ 0)).comp (γ.analyticAt 0)).congr hev).contDiffAt.of_le
      (le_top : (2 : ℕ∞ω) ≤ ω)).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [show deriv (fun t : ℝ ↦ t * |t|) = fun t ↦ 2 * |t| from
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv] at hd
  exact not_differentiableAt_abs_zero (by convert hd.const_mul (2⁻¹ : ℝ) using 1; ext t; ring)

/-- `thm52CounterF` admits no `AnalyticSystemSolution` with real-analytic intermediate elimination
functions `h k` (ruling out both permutations of `Fin 2`), directly refuting the intermediate
analyticity claim at lines 1556, 1579–1580, and 1588–1591 of
`Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`). -/
theorem thm52CounterF_not_analyticSystemSolution :
    ¬ AnalyticSystemSolution thm52CounterF 0 0
      (fun _ g p ↦ AnalyticAt ℝ g p) (fun s x ↦ AnalyticAt ℝ s x) := by
  rintro ⟨ξ, η, c, d, φ, h, hξ, hc, _, hJ, hh, _, _, _, _⟩
  have hbox0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
      boxRect ξ η ×ˢ boxRect (initVec c) (initVec d) :=
    ⟨mem_boxRect.mpr fun k ↦ ⟨(hξ k).1.le, (hξ k).2.le⟩,
     mem_boxRect.mpr fun j ↦ ⟨(hc j.castSucc).1.le, (hc j.castSucc).2.le⟩⟩
  have hphi : φ (Fin.last 1) = 0 ∨ φ (Fin.last 1) = 1 := by
    have hlt := (φ (Fin.last 1)).isLt
    omega
  rcases hphi with h0 | h1
  · obtain ⟨hcd, hjump⟩ := (hasSingleJumpOn_def _ _ _ _).mp (h0 ▸ hJ.1)
    obtain ⟨y₀, hy₀, s, hcross⟩ := hjump (0, 0) hbox0
    obtain ⟨hs, hlt, _, _⟩ := (isOrientedCrossAt_def _ _ _ _ _ _).mp hcross
    have hy1 : lastCoord c ∈ Ico (lastCoord c) y₀ := ⟨le_rfl, hy₀.1⟩
    have hneg := hlt (lastCoord c) hy1
    have hval : lastEqFun thm52CounterF 0 ((0, 0), lastCoord c) = 0 := by
      simpa [lastEqFun, thm52CounterF_def] using
        snocVec_castSucc (0 : Fin 1 → ℝ) (lastCoord c) 0
    rw [hval, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  · have hnhds : boxRect ξ η ×ˢ boxRect (initVec c) (initVec d) ∈
        𝓝 ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) :=
      prod_mem_nhds (boxRect_mem_nhds hξ) (boxRect_mem_nhds fun j ↦ hc j.castSucc)
    have hpre_c : prefixVec c (Fin.last 1).isLt.le = initVec c := by ext j; rfl
    have hpre_d : prefixVec d (Fin.last 1).isLt.le = initVec d := by ext j; rfl
    have hev : ∀ᶠ p in 𝓝 ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)),
        thm52CounterF (p.1, snocVec p.2 (h (Fin.last 1) p)) 1 = 0 := by
      filter_upwards [hnhds] with p hp
      have hp' : p ∈ boxRect ξ η ×ˢ
          boxRect (prefixVec c (Fin.last 1).isLt.le) (prefixVec d (Fin.last 1).isLt.le) := by
        rwa [hpre_c, hpre_d]
      have heq_h : h (Fin.last 1) p =
          implicitRootFunProd (lastEqFun thm52CounterF 1) (lastCoord c) (lastCoord d) p := by
        have htmp := (hh (Fin.last 1) p hp').2.1
        dsimp only [elimFamilyOf, snocElim] at htmp
        rw [Fin.lastCases_last, h1] at htmp
        exact htmp
      obtain ⟨hcd, hjump⟩ := (hasSingleJumpOn_def _ _ _ _).mp (h1 ▸ hJ.1)
      obtain ⟨y₀, hy₀, s, hcross⟩ := hjump p hp
      have hy0_eq : h (Fin.last 1) p = y₀ :=
        heq_h.trans (implicitRootFunProd_eq_of_isOrientedCrossAt hcd (Ioo_subset_Icc_self hy₀)
          hcross)
      rw [hy0_eq]
      exact ((isOrientedCrossAt_def _ _ _ _ _ _).mp hcross).2.2.1
    have han : AnalyticAt ℝ (h (Fin.last 1)) (0, 0) := by
      have hp0' : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ boxRect ξ η ×ˢ
          boxRect (prefixVec c (Fin.last 1).isLt.le) (prefixVec d (Fin.last 1).isLt.le) := by
        rwa [hpre_c, hpre_d]
      exact (hh (Fin.last 1) (0, 0) hp0').2.2
    exact thm52CounterF_elim_not_analyticAt hev han

end Theorem52Counterexample
end Papers.arxiv_2207_04605
