module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Johannes Diwold, Conrad
   Gstöttner, Markus Schöberl, "Discrete-time Flatness and Linearization along Trajectories",
   arXiv:2210.09247 (v1), https://arxiv.org/abs/2210.09247, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.1405. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09247.DiscreteSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linearization Operator, Linearized Forward Shift, and Shift Commutation

This module develops the un-evaluated linearization operator `L_{v_{lin}}`, the linearized
forward-shift operator `δ_{lin}`, partial-derivative commutation rules, and the one-step and
iterated commutation identities `L_{v_{lin}}(δ(h)) = δ_{lin}(L_{v_{lin}}(h))` and
`L_{v_{lin}}(δ^α(h)) = δ_{lin}^α(L_{v_{lin}}(h))`.

## Main declarations

* `Papers.arxiv_2210_09247.partialZeta`, `Papers.arxiv_2210_09247.partialX`,
  `Papers.arxiv_2210_09247.partialU`: coordinate partial derivatives on `ShiftCoord`.
* `Papers.arxiv_2210_09247.linDeriv`, `Papers.arxiv_2210_09247.linDeriv_eq_sum`: un-evaluated
  linearization operator `L_{v_{lin}}` and its coordinate partial-derivative sum expansion.
* `Papers.arxiv_2210_09247.forwardShiftLinMap`,
  `Papers.arxiv_2210_09247.forwardShiftLinCoord`, `Papers.arxiv_2210_09247.shiftLinOp`,
  `Papers.arxiv_2210_09247.iterForwardShiftLinCoord`,
  `Papers.arxiv_2210_09247.iterShiftLinOp`: linearized forward-shift operators `δ_{lin}` and
  `δ_{lin}^α`.
* `Papers.arxiv_2210_09247.hasFDerivAt_forwardShiftCoord`,
  `Papers.arxiv_2210_09247.linDeriv_shiftOp_eq_shiftLinOp`,
  `Papers.arxiv_2210_09247.partial_zeta_shiftOp`,
  `Papers.arxiv_2210_09247.partial_zeta_zero_shiftOp`,
  `Papers.arxiv_2210_09247.partial_x_shiftOp`,
  `Papers.arxiv_2210_09247.partial_u_shiftOp`,
  `Papers.arxiv_2210_09247.linDeriv_iterShiftOp_eq_iterShiftLinOp`: commutation of linearization
  and partial derivatives with forward shifts.

## Source correspondence

Formalizes Section 3 of `arXiv:2210.09247v1` (`IFAC_2023.tex`,
, , ,
, ,
, lines 430–559).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

private lemma int_add_one_add (k : ℤ) (j : ℕ) :
    (k + 1) + (j : ℤ) = k + ((j + 1 : ℕ) : ℤ) := by omega

/-! ### 4. Linearization `L_{v_{lin}}`, linearized shift `δ_{lin}`, and commutation -/

section Linearization

variable {n m l₁ l₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative of `h k` with respect to the `b`-th past `ζ`-coordinate, `j`-th component. -/
def partialZeta (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (b : Fin l₁) (j : Fin m) : E :=
  fderiv ℝ (h k) p (Pi.single b (Pi.single j 1), 0, 0)

theorem partialZeta_def (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (b : Fin l₁) (j : Fin m) :
    partialZeta h k p b j = fderiv ℝ (h k) p (Pi.single b (Pi.single j 1), 0, 0) := rfl

/-- Partial derivative of `h k` with respect to the `i`-th state coordinate `x^i`. -/
def partialX (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (i : Fin n) : E :=
  fderiv ℝ (h k) p (0, Pi.single i 1, 0)

theorem partialX_def (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (i : Fin n) : partialX h k p i = fderiv ℝ (h k) p (0, Pi.single i 1, 0) := rfl

/-- Partial derivative of `h k` with respect to the `a`-th forward input coordinate, `j`-th
component. -/
def partialU (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (a : Fin (l₂ + 1)) (j : Fin m) : E :=
  fderiv ℝ (h k) p (0, 0, Pi.single a (Pi.single j 1))

theorem partialU_def (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p : ShiftCoord n m l₁ l₂)
    (a : Fin (l₂ + 1)) (j : Fin m) :
    partialU h k p a j = fderiv ℝ (h k) p (0, 0, Pi.single a (Pi.single j 1)) := rfl

/-- Un-evaluated linearization `L_{v_{lin}}(h)` at time `k`, base point `p`, and variation `Δp`. -/
def linDeriv (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) (p Δp : ShiftCoord n m l₁ l₂) : E :=
  fderiv ℝ (h k) p Δp

theorem linDeriv_def (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p Δp : ShiftCoord n m l₁ l₂) : linDeriv h k p Δp = fderiv ℝ (h k) p Δp := rfl

@[simp, grind =]
theorem linDeriv_zero_dir (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p : ShiftCoord n m l₁ l₂) : linDeriv h k p 0 = 0 := (fderiv ℝ (h k) p).map_zero

@[simp, grind =]
theorem linDeriv_add_dir (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p Δp₁ Δp₂ : ShiftCoord n m l₁ l₂) :
    linDeriv h k p (Δp₁ + Δp₂) = linDeriv h k p Δp₁ + linDeriv h k p Δp₂ :=
  (fderiv ℝ (h k) p).map_add Δp₁ Δp₂

@[simp, grind =]
theorem linDeriv_smul_dir (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p : ShiftCoord n m l₁ l₂) (c : ℝ) (Δp : ShiftCoord n m l₁ l₂) :
    linDeriv h k p (c • Δp) = c • linDeriv h k p Δp :=
  (fderiv ℝ (h k) p).map_smul c Δp

private theorem pi_eq_sum_single_single {d m' : ℕ} (v : Fin d → Fin m' → ℝ) :
    v = ∑ b : Fin d, ∑ j : Fin m', v b j • Pi.single b (Pi.single j (1 : ℝ)) := by
  ext b₀ j₀
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, ite_apply, Pi.zero_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single b₀ (fun _ _ hb ↦ by simp [hb.symm])
    (fun h ↦ absurd (Finset.mem_univ b₀) h)]
  rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj.symm])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp

private theorem pi_eq_sum_single {d : ℕ} (v : Fin d → ℝ) :
    v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
  ext i₀; simp [Finset.sum_apply, Pi.single_apply]

/-- Explicit coordinate partial-derivative expansion of `linDeriv h k p Δp` over the past `ζ`,
state `x`, and forward `u` coordinates. -/
theorem linDeriv_eq_sum (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p Δp : ShiftCoord n m l₁ l₂) :
    linDeriv h k p Δp =
      (∑ b : Fin l₁, ∑ j : Fin m, Δp.1 b j • partialZeta h k p b j) +
      (∑ i : Fin n, Δp.2.1 i • partialX h k p i) +
      (∑ a : Fin (l₂ + 1), ∑ j : Fin m, Δp.2.2 a j • partialU h k p a j) := by
  have hdecomp : Δp =
      (∑ b : Fin l₁, ∑ j : Fin m, Δp.1 b j • (Pi.single b (Pi.single j (1 : ℝ)), 0, 0)) +
      (∑ i : Fin n, Δp.2.1 i • (0, Pi.single i (1 : ℝ), 0)) +
      (∑ a : Fin (l₂ + 1), ∑ j : Fin m,
        Δp.2.2 a j • (0, 0, Pi.single a (Pi.single j (1 : ℝ)))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [Prod.fst_sum, Prod.smul_fst] using pi_eq_sum_single_single Δp.1
    · simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using
        pi_eq_sum_single Δp.2.1
    · simpa [Prod.snd_sum, Prod.smul_snd] using pi_eq_sum_single_single Δp.2.2
  conv_lhs => rw [linDeriv_def, hdecomp]
  simp only [map_add, map_sum, map_smul, partialZeta_def, partialX_def, partialU_def]

end Linearization

section LinearizedShift

variable {n m : ℕ} (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
  (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))

/-- Linearization (Fréchet derivative) of `forwardShiftCoord f g k l₁ l₂` at `p`. -/
def forwardShiftLinMap (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    ShiftCoord n m (l₁ - 1) (l₂ + 1) →L[ℝ] ShiftCoord n m l₁ l₂ where
  toFun Δp :=
    (fun b ↦ if hb : b.1 = 0 then fderiv ℝ (g k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0)
      else Δp.1 ⟨b.1 - 1, by omega⟩,
      fderiv ℝ (f k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0), fun a ↦ Δp.2.2 a.succ)
  map_add' Δp₁ Δp₂ := by
    refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ rfl))
    · by_cases hb : b.1 = 0
      · simp only [hb, ↓reduceDIte, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← ContinuousLinearMap.map_add]; rfl
      · simp [hb]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← ContinuousLinearMap.map_add]; rfl
  map_smul' c Δp := by
    refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ rfl))
    · by_cases hb : b.1 = 0
      · simp only [hb, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
        rw [← ContinuousLinearMap.map_smul]; rfl
      · simp [hb]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      rw [← ContinuousLinearMap.map_smul]; rfl
  cont := by
    have hL : Continuous (fun Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦ (Δp.2.1, Δp.2.2 0)) :=
      (continuous_fst.comp continuous_snd).prodMk
        ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
    refine (continuous_pi fun b ↦ ?_).prodMk
      (((fderiv ℝ (f k) (p.2.1, p.2.2 0)).continuous.comp hL).prodMk
        (continuous_pi fun a ↦ (continuous_apply a.succ).comp (continuous_snd.comp continuous_snd)))
    by_cases hb : b.1 = 0
    · simp only [hb, ↓reduceDIte]; exact (fderiv ℝ (g k) (p.2.1, p.2.2 0)).continuous.comp hL
    · simp only [hb, ↓reduceDIte]
      exact (continuous_apply (⟨b.1 - 1, by omega⟩ : Fin (l₁ - 1))).comp continuous_fst

theorem forwardShiftLinMap_def (k : ℤ) (l₁ l₂ : ℕ) (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    forwardShiftLinMap f g k l₁ l₂ p Δp =
      (fun b ↦ if hb : b.1 = 0 then fderiv ℝ (g k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0)
        else Δp.1 ⟨b.1 - 1, by omega⟩,
        fderiv ℝ (f k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0), fun a ↦ Δp.2.2 a.succ) := rfl

@[simp, grind =]
theorem forwardShiftLinMap_fst_zero (k : ℤ) {l₁ : ℕ} (l₂ : ℕ) (h₁ : 0 < l₁)
    (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftLinMap f g k l₁ l₂ p Δp).1 ⟨0, h₁⟩ =
      fderiv ℝ (g k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0) := by
  simp [forwardShiftLinMap_def]

@[simp, grind =]
theorem forwardShiftLinMap_fst_succ (k : ℤ) (l₁ l₂ : ℕ) (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (b : Fin (l₁ - 1)) :
    (forwardShiftLinMap f g k l₁ l₂ p Δp).1 ⟨b.1 + 1, by omega⟩ = Δp.1 b := by
  simp [forwardShiftLinMap_def]

@[simp, grind =]
theorem forwardShiftLinMap_snd_fst (k : ℤ) (l₁ l₂ : ℕ) (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftLinMap f g k l₁ l₂ p Δp).2.1 =
      fderiv ℝ (f k) (p.2.1, p.2.2 0) (Δp.2.1, Δp.2.2 0) := rfl

@[simp, grind =]
theorem forwardShiftLinMap_snd_snd (k : ℤ) (l₁ l₂ : ℕ) (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (a : Fin (l₂ + 1)) : (forwardShiftLinMap f g k l₁ l₂ p Δp).2.2 a = Δp.2.2 a.succ := rfl

/-- Combined nonlinear-and-linearized forward shift on pairs `(p, Δp)` of shift coordinates. -/
def forwardShiftLinCoord (k : ℤ) (l₁ l₂ : ℕ) :
    ShiftCoord n m (l₁ - 1) (l₂ + 1) × ShiftCoord n m (l₁ - 1) (l₂ + 1) →
      ShiftCoord n m l₁ l₂ × ShiftCoord n m l₁ l₂ :=
  fun r ↦ (forwardShiftCoord f g k l₁ l₂ r.1, forwardShiftLinMap f g k l₁ l₂ r.1 r.2)

theorem forwardShiftLinCoord_def (k : ℤ) (l₁ l₂ : ℕ)
    (r : ShiftCoord n m (l₁ - 1) (l₂ + 1) × ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    forwardShiftLinCoord f g k l₁ l₂ r =
      (forwardShiftCoord f g k l₁ l₂ r.1, forwardShiftLinMap f g k l₁ l₂ r.1 r.2) := rfl

@[simp, grind =]
theorem forwardShiftLinCoord_fst (k : ℤ) (l₁ l₂ : ℕ)
    (r : ShiftCoord n m (l₁ - 1) (l₂ + 1) × ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftLinCoord f g k l₁ l₂ r).1 = forwardShiftCoord f g k l₁ l₂ r.1 := rfl

@[simp, grind =]
theorem forwardShiftLinCoord_snd (k : ℤ) (l₁ l₂ : ℕ)
    (r : ShiftCoord n m (l₁ - 1) (l₂ + 1) × ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftLinCoord f g k l₁ l₂ r).2 = forwardShiftLinMap f g k l₁ l₂ r.1 r.2 := rfl

/-- The linearized forward-shift operator `δ_{lin}` acting on linearized expressions. -/
def shiftLinOp {E : Type*} {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ - 1) (l₂ + 1) → ShiftCoord n m (l₁ - 1) (l₂ + 1) → E :=
  fun k p Δp ↦
    let r := forwardShiftLinCoord f g k l₁ l₂ (p, Δp)
    H (k + 1) r.1 r.2

theorem shiftLinOp_def {E : Type*} {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    shiftLinOp f g H = fun k p Δp ↦
      H (k + 1) (forwardShiftCoord f g k l₁ l₂ p) (forwardShiftLinMap f g k l₁ l₂ p Δp) := rfl

@[simp, grind =]
theorem shiftLinOp_apply {E : Type*} {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    shiftLinOp f g H k p Δp =
      H (k + 1) (forwardShiftCoord f g k l₁ l₂ p) (forwardShiftLinMap f g k l₁ l₂ p Δp) := rfl

/-- Iterated `α`-fold combined nonlinear-and-linearized forward shift on pairs `(p, Δp)`. -/
def iterForwardShiftLinCoord (k : ℤ) (l₁ l₂ : ℕ) :
    (α : ℕ) →
      ShiftCoord n m (l₁ - α) (l₂ + α) × ShiftCoord n m (l₁ - α) (l₂ + α) →
        ShiftCoord n m l₁ l₂ × ShiftCoord n m l₁ l₂
  | 0, r => r
  | α + 1, r =>
      iterForwardShiftLinCoord (k + 1) l₁ l₂ α (forwardShiftLinCoord f g k (l₁ - α) (l₂ + α) r)

@[simp, grind =]
theorem iterForwardShiftLinCoord_zero (k : ℤ) (l₁ l₂ : ℕ)
    (r : ShiftCoord n m l₁ l₂ × ShiftCoord n m l₁ l₂) :
    iterForwardShiftLinCoord f g k l₁ l₂ 0 r = r := rfl

theorem iterForwardShiftLinCoord_succ (k : ℤ) (l₁ l₂ α : ℕ)
    (r : ShiftCoord n m (l₁ - (α + 1)) (l₂ + (α + 1)) ×
      ShiftCoord n m (l₁ - (α + 1)) (l₂ + (α + 1))) :
    iterForwardShiftLinCoord f g k l₁ l₂ (α + 1) r =
      iterForwardShiftLinCoord f g (k + 1) l₁ l₂ α
        (forwardShiftLinCoord f g k (l₁ - α) (l₂ + α) r) := rfl

@[simp, grind =]
theorem iterForwardShiftLinCoord_fst (k : ℤ) (l₁ l₂ α : ℕ)
    (r : ShiftCoord n m (l₁ - α) (l₂ + α) × ShiftCoord n m (l₁ - α) (l₂ + α)) :
    (iterForwardShiftLinCoord f g k l₁ l₂ α r).1 = iterForwardShiftCoord f g k l₁ l₂ α r.1 := by
  induction α generalizing k with
  | zero => rfl
  | succ α ih => simp [iterForwardShiftLinCoord_succ, iterForwardShiftCoord_succ, ih]

/-- The iterated linearized forward-shift operator `δ_{lin}^α`. -/
def iterShiftLinOp {E : Type*} (α : ℕ) {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ - α) (l₂ + α) → ShiftCoord n m (l₁ - α) (l₂ + α) → E :=
  fun k p Δp ↦
    let r := iterForwardShiftLinCoord f g k l₁ l₂ α (p, Δp)
    H (k + α) r.1 r.2

theorem iterShiftLinOp_def {E : Type*} (α : ℕ) {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftLinOp f g α H = fun k p Δp ↦
      let r := iterForwardShiftLinCoord f g k l₁ l₂ α (p, Δp)
      H (k + α) r.1 r.2 := rfl

theorem iterShiftLinOp_apply {E : Type*} (α : ℕ) {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p Δp : ShiftCoord n m (l₁ - α) (l₂ + α)) :
    iterShiftLinOp f g α H k p Δp = H (k + α) (iterForwardShiftCoord f g k l₁ l₂ α p)
      (iterForwardShiftLinCoord f g k l₁ l₂ α (p, Δp)).2 := by
  simp [iterShiftLinOp_def]

@[simp, grind =]
theorem iterShiftLinOp_zero {E : Type*} {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftLinOp f g 0 H = H := by ext k p Δp; simp [iterShiftLinOp_def]

theorem iterShiftLinOp_succ_left {E : Type*} (α : ℕ) {l₁ l₂ : ℕ}
    (H : ℤ → ShiftCoord n m l₁ l₂ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftLinOp f g (α + 1) H = shiftLinOp f g (iterShiftLinOp f g α H) := by
  ext k p Δp
  simp only [iterShiftLinOp_def, shiftLinOp_apply, iterForwardShiftLinCoord_succ,
    forwardShiftLinCoord_def, int_add_one_add]

end LinearizedShift

section Commutation

variable {n m : ℕ} {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
  {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}

/-- The Fréchet derivative of `forwardShiftCoord f g k l₁ l₂` at `p` is
`forwardShiftLinMap f g k l₁ l₂ p`. -/
theorem hasFDerivAt_forwardShiftCoord {k : ℤ} {l₁ l₂ : ℕ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)}
    (hf : DifferentiableAt ℝ (f k) (p.2.1, p.2.2 0))
    (hg : DifferentiableAt ℝ (g k) (p.2.1, p.2.2 0)) :
    HasFDerivAt (forwardShiftCoord f g k l₁ l₂) (forwardShiftLinMap f g k l₁ l₂ p) p := by
  let T := Fin (l₂ + 2) → Fin m → ℝ
  let S := (Fin n → ℝ) × T
  let L₀ : ShiftCoord n m (l₁ - 1) (l₂ + 1) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) T).comp
        (ContinuousLinearMap.snd ℝ (Fin (l₁ - 1) → Fin m → ℝ) S)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l₂ + 2) ↦ Fin m → ℝ) 0).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) T).comp
          (ContinuousLinearMap.snd ℝ (Fin (l₁ - 1) → Fin m → ℝ) S)))
  have hf' : HasFDerivAt (fun q : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦ f k (q.2.1, q.2.2 0))
      ((fderiv ℝ (f k) (p.2.1, p.2.2 0)).comp L₀) p := hf.hasFDerivAt.comp p L₀.hasFDerivAt
  have hg' : HasFDerivAt (fun q : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦ g k (q.2.1, q.2.2 0))
      ((fderiv ℝ (g k) (p.2.1, p.2.2 0)).comp L₀) p := hg.hasFDerivAt.comp p L₀.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦
        (forwardShiftCoord f g k l₁ l₂ q).1)
      (ContinuousLinearMap.pi fun b : Fin l₁ ↦
        if hb : b.1 = 0 then (fderiv ℝ (g k) (p.2.1, p.2.2 0)).comp L₀
        else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l₁ - 1) ↦ Fin m → ℝ)
          ⟨b.1 - 1, by omega⟩).comp (ContinuousLinearMap.fst ℝ (Fin (l₁ - 1) → Fin m → ℝ) S))
      p := by
    refine hasFDerivAt_pi.2 fun b ↦ ?_
    by_cases hb : b.1 = 0
    · simpa [forwardShiftCoord_def, hb] using hg'
    · simpa [forwardShiftCoord_def, hb] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l₁ - 1) ↦ Fin m → ℝ)
          ⟨b.1 - 1, by omega⟩).comp
          (ContinuousLinearMap.fst ℝ (Fin (l₁ - 1) → Fin m → ℝ) S)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦
        (forwardShiftCoord f g k l₁ l₂ q).2.2)
      (ContinuousLinearMap.pi fun a : Fin (l₂ + 1) ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l₂ + 2) ↦ Fin m → ℝ) a.succ).comp
          ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) T).comp
            (ContinuousLinearMap.snd ℝ (Fin (l₁ - 1) → Fin m → ℝ) S))) p :=
    hasFDerivAt_pi.2 fun a ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l₂ + 2) ↦ Fin m → ℝ) a.succ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) T).comp
          (ContinuousLinearMap.snd ℝ (Fin (l₁ - 1) → Fin m → ℝ) S))).hasFDerivAt
  have hprod := h1.prodMk (hf'.prodMk h2)
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro Δp
  apply Prod.ext
  · ext b; by_cases hb : b.1 = 0 <;> simp [forwardShiftLinMap_def, hb, L₀]
  · exact Prod.ext rfl (funext fun a ↦ rfl)

variable {l₁ l₂ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Commutation of un-evaluated linearization `L_{v_{lin}}` with the one-step forward shift `δ`:
`L_{v_{lin}}(δ(h)) = δ_{lin}(L_{v_{lin}}(h))`. -/
theorem linDeriv_shiftOp_eq_shiftLinOp {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)} (Δp : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (hh : DifferentiableAt ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p))
    (hf : DifferentiableAt ℝ (f k) (p.2.1, p.2.2 0))
    (hg : DifferentiableAt ℝ (g k) (p.2.1, p.2.2 0)) :
    linDeriv (shiftOp f g h) k p Δp = shiftLinOp f g (linDeriv h) k p Δp := by
  have hcomp : HasFDerivAt (shiftOp f g h k)
      ((fderiv ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p)).comp
        (forwardShiftLinMap f g k l₁ l₂ p)) p :=
    hh.hasFDerivAt.comp p (hasFDerivAt_forwardShiftCoord hf hg)
  rw [linDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, shiftLinOp_apply, linDeriv_def]

/-- Commutation of past `ζ`-partial derivatives with `δ`:
`\partial_{\zeta_{[-\beta]}^j} \delta(h) = \delta(\partial_{\zeta_{[-\beta - 1]}^j} h)`. -/
theorem partial_zeta_shiftOp {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)} (b : Fin (l₁ - 1)) (j : Fin m)
    (hh : DifferentiableAt ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p))
    (hf : DifferentiableAt ℝ (f k) (p.2.1, p.2.2 0))
    (hg : DifferentiableAt ℝ (g k) (p.2.1, p.2.2 0)) :
    partialZeta (shiftOp f g h) k p b j =
      shiftOp f g (fun k' q ↦ partialZeta h k' q ⟨b.1 + 1, by have := b.isLt; omega⟩ j) k p := by
  have hblt := b.isLt
  have hcomm := linDeriv_shiftOp_eq_shiftLinOp (h := h) (f := f) (g := g) (k := k)
    (p := p) (Pi.single b (Pi.single j 1), 0, 0) hh hf hg
  have h0 : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) = 0 := rfl
  have hmap : forwardShiftLinMap f g k l₁ l₂ p (Pi.single b (Pi.single j 1), 0, 0) =
      (Pi.single ⟨b.1 + 1, by omega⟩ (Pi.single j 1), 0, 0) := by
    refine Prod.ext (funext fun b' ↦ ?_) (Prod.ext (by simp [h0]) (funext fun a ↦ by simp))
    by_cases hb' : b'.1 = 0
    · have hbne : b' ≠ ⟨b.1 + 1, by omega⟩ := by simp [Fin.ext_iff, hb']
      simp [forwardShiftLinMap_def, hb', Pi.single_apply, hbne, h0]
    · have hlt : b'.1 - 1 < l₁ - 1 := by omega
      have hb_eq : (⟨b'.1 - 1, hlt⟩ = b) ↔ (b' = ⟨b.1 + 1, by omega⟩) := by
        simp only [Fin.ext_iff]; omega
      simp [forwardShiftLinMap_def, hb', Pi.single_apply, hb_eq]
  simpa [partialZeta_def, linDeriv_def, hmap] using hcomm

/-- Commutation of the `ζ_{[-1]}`-slot derivative at `ζ = g` with `δ`:
`\partial_{\zeta^j} \delta(h)|_{\zeta = g} = \delta(\partial_{\zeta_{[-1]}^j} h)`. -/
theorem partial_zeta_zero_shiftOp {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)} (h₁ : 0 < l₁) (j : Fin m)
    (hh : DifferentiableAt ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p)) :
    fderiv ℝ
        (fun ζ₀ : Fin m → ℝ ↦
          h (k + 1)
            (fun b ↦ if hb : b.1 = 0 then ζ₀ else p.1 ⟨b.1 - 1, by omega⟩,
              f k (p.2.1, p.2.2 0), fun a ↦ p.2.2 a.succ))
        (g k (p.2.1, p.2.2 0)) (Pi.single j 1) =
      shiftOp f g (fun k' q ↦ partialZeta h k' q ⟨0, h₁⟩ j) k p := by
  let q0 := forwardShiftCoord f g k l₁ l₂ p
  change DifferentiableAt ℝ (h (k + 1)) q0 at hh
  let ins : (Fin m → ℝ) → ShiftCoord n m l₁ l₂ :=
    fun ζ₀ ↦ (fun b ↦ if hb : b.1 = 0 then ζ₀ else p.1 ⟨b.1 - 1, by omega⟩,
      f k (p.2.1, p.2.2 0), fun a ↦ p.2.2 a.succ)
  let Lins : (Fin m → ℝ) →L[ℝ] ShiftCoord n m l₁ l₂ :=
    { toFun := fun v ↦ (fun b ↦ if b.1 = 0 then v else 0, 0, 0)
      map_add' := fun v₁ v₂ ↦ Prod.ext
        (funext fun b ↦ by simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp) (by simp)
      map_smul' := fun c v ↦ Prod.ext
        (funext fun b ↦ by simp only [Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp) (by simp)
      cont := by
        refine (continuous_pi fun b ↦ ?_).prodMk (continuous_const.prodMk continuous_const)
        split_ifs <;> [exact continuous_id; exact continuous_const] }
  have hins : HasFDerivAt ins Lins (g k (p.2.1, p.2.2 0)) := by
    let c₀ : ShiftCoord n m l₁ l₂ :=
      (fun b ↦ if hb : b.1 = 0 then 0 else p.1 ⟨b.1 - 1, by omega⟩,
        f k (p.2.1, p.2.2 0), fun a ↦ p.2.2 a.succ)
    have haff : ins = fun ζ₀ ↦ Lins ζ₀ + c₀ := by
      ext ζ₀ b <;> simp [ins, Lins, c₀]
      split_ifs <;> simp
    rw [haff]; exact Lins.hasFDerivAt.add_const c₀
  have hval : ins (g k (p.2.1, p.2.2 0)) = q0 := rfl
  have hcomp : HasFDerivAt (fun ζ₀ ↦ h (k + 1) (ins ζ₀))
      ((fderiv ℝ (h (k + 1)) q0).comp Lins) (g k (p.2.1, p.2.2 0)) :=
    (hval ▸ hh).hasFDerivAt.comp (g k (p.2.1, p.2.2 0)) hins
  have hL : Lins (Pi.single j 1) = (Pi.single ⟨0, h₁⟩ (Pi.single j 1), 0, 0) := by
    refine Prod.ext (funext fun b ↦ ?_) (Prod.ext rfl rfl)
    by_cases hb : b.1 = 0
    · have hb0 : b = ⟨0, h₁⟩ := Fin.ext hb
      simp [Lins, hb0]
    · have hb0 : b ≠ ⟨0, h₁⟩ := fun heq ↦ hb (congrArg Fin.val heq)
      simp [Lins, hb, hb0]
  change fderiv ℝ (fun ζ₀ ↦ h (k + 1) (ins ζ₀)) (g k (p.2.1, p.2.2 0)) (Pi.single j 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL]; rfl

/-- Commutation of the `x^+`-slot derivative at `x^+ = f` with `δ`:
`\partial_{x^{i,+}} \delta(h)|_{x^+ = f} = \delta(\partial_{x^i} h)`. -/
theorem partial_x_shiftOp {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)} (i : Fin n)
    (hh : DifferentiableAt ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p)) :
    fderiv ℝ
        (fun xPlus : Fin n → ℝ ↦
          h (k + 1)
            ((forwardShiftCoord f g k l₁ l₂ p).1, xPlus, (forwardShiftCoord f g k l₁ l₂ p).2.2))
        (f k (p.2.1, p.2.2 0)) (Pi.single i 1) =
      shiftOp f g (fun k' q ↦ partialX h k' q i) k p := by
  let q0 := forwardShiftCoord f g k l₁ l₂ p
  change DifferentiableAt ℝ (h (k + 1)) q0 at hh
  let ins : (Fin n → ℝ) → ShiftCoord n m l₁ l₂ := fun xPlus ↦ (q0.1, xPlus, q0.2.2)
  let Lins : (Fin n → ℝ) →L[ℝ] ShiftCoord n m l₁ l₂ :=
    { toFun := fun v ↦ (0, v, 0)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      cont := continuous_const.prodMk (continuous_id.prodMk continuous_const) }
  have hins : HasFDerivAt ins Lins (f k (p.2.1, p.2.2 0)) := by
    have haff : ins = fun xPlus ↦ Lins xPlus + (q0.1, 0, q0.2.2) := by
      ext xPlus <;> simp [ins, Lins]
    rw [haff]; exact Lins.hasFDerivAt.add_const _
  have hval : ins (f k (p.2.1, p.2.2 0)) = q0 := rfl
  have hcomp : HasFDerivAt (fun xPlus ↦ h (k + 1) (ins xPlus))
      ((fderiv ℝ (h (k + 1)) q0).comp Lins) (f k (p.2.1, p.2.2 0)) :=
    (hval ▸ hh).hasFDerivAt.comp (f k (p.2.1, p.2.2 0)) hins
  change fderiv ℝ (fun xPlus ↦ h (k + 1) (ins xPlus)) (f k (p.2.1, p.2.2 0)) (Pi.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- Commutation of future `u`-partial derivatives (`α ≥ 1`) with `δ`:
`\partial_{u_{[\alpha]}^j} \delta(h) = \delta(\partial_{u_{[\alpha - 1]}^j} h)`. -/
theorem partial_u_shiftOp {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)} (a : Fin (l₂ + 1)) (j : Fin m)
    (hh : DifferentiableAt ℝ (h (k + 1)) (forwardShiftCoord f g k l₁ l₂ p))
    (hf : DifferentiableAt ℝ (f k) (p.2.1, p.2.2 0))
    (hg : DifferentiableAt ℝ (g k) (p.2.1, p.2.2 0)) :
    partialU (shiftOp f g h) k p a.succ j = shiftOp f g (fun k' q ↦ partialU h k' q a j) k p := by
  have hcomm := linDeriv_shiftOp_eq_shiftLinOp (h := h) (f := f) (g := g) (k := k)
    (p := p) (0, 0, Pi.single a.succ (Pi.single j 1)) hh hf hg
  have h0 : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) = 0 := rfl
  have hmap : forwardShiftLinMap f g k l₁ l₂ p (0, 0, Pi.single a.succ (Pi.single j 1)) =
      (0, 0, Pi.single a (Pi.single j 1)) := by
    refine Prod.ext (funext fun b ↦ ?_) (Prod.ext (by simp [h0]) (funext fun a' ↦ ?_))
    · simp [forwardShiftLinMap_def, h0]
    · simp [forwardShiftLinMap_def, Pi.single_apply]
  simpa [partialU_def, linDeriv_def, hmap] using hcomm

/-- Iterated commutation theorem for un-evaluated linearization `L_{v_{lin}}` and the `α`-fold
forward shift `δ^α`: `L_{v_{lin}}(δ^α(h)) = δ_{lin}^α(L_{v_{lin}}(h))`. -/
theorem linDeriv_iterShiftOp_eq_iterShiftLinOp (α : ℕ) {h : ℤ → ShiftCoord n m l₁ l₂ → E} {k : ℤ}
    {p : ShiftCoord n m (l₁ - α) (l₂ + α)} (Δp : ShiftCoord n m (l₁ - α) (l₂ + α))
    (hh : ContDiffAt ℝ ⊤ (h (k + α)) (iterForwardShiftCoord f g k l₁ l₂ α p))
    (hf : ∀ (j : ℕ) (hj : j < α),
      ContDiffAt ℝ ⊤ (f (k + j)) (iterForwardState f k p j, p.2.2 ⟨j, by omega⟩))
    (hg : ∀ (j : ℕ) (hj : j < α),
      ContDiffAt ℝ ⊤ (g (k + j)) (iterForwardState f k p j, p.2.2 ⟨j, by omega⟩)) :
    linDeriv (iterShiftOp f g α h) k p Δp = iterShiftLinOp f g α (linDeriv h) k p Δp := by
  induction α generalizing k with
  | zero => simp
  | succ α ih =>
      have hf0 : ContDiffAt ℝ ⊤ (f k) (p.2.1, p.2.2 0) := by simpa using hf 0 (Nat.zero_lt_succ α)
      have hg0 : ContDiffAt ℝ ⊤ (g k) (p.2.1, p.2.2 0) := by simpa using hg 0 (Nat.zero_lt_succ α)
      let q := forwardShiftCoord f g k (l₁ - α) (l₂ + α) p
      let Δq := forwardShiftLinMap f g k (l₁ - α) (l₂ + α) p Δp
      have hf_next : ∀ (j : ℕ) (hj : j < α), ContDiffAt ℝ ⊤ (f ((k + 1) + j))
          (iterForwardState f (k + 1) q j, q.2.2 ⟨j, by omega⟩) := fun j hj ↦ by
        rw [iterForwardState_forwardShiftCoord f g k (l₁ - α) (l₂ + α) p j (by omega)]
        simpa [q, int_add_one_add] using hf (j + 1) (Nat.succ_lt_succ hj)
      have hg_next : ∀ (j : ℕ) (hj : j < α), ContDiffAt ℝ ⊤ (g ((k + 1) + j))
          (iterForwardState f (k + 1) q j, q.2.2 ⟨j, by omega⟩) := fun j hj ↦ by
        rw [iterForwardState_forwardShiftCoord f g k (l₁ - α) (l₂ + α) p j (by omega)]
        simpa [q, int_add_one_add] using hg (j + 1) (Nat.succ_lt_succ hj)
      have hcoord : ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g (k + 1) l₁ l₂ α) q :=
        contDiffAt_iterForwardShiftCoord α hf_next hg_next
      have hh_next : ContDiffAt ℝ ⊤ (h ((k + 1) + α))
          (iterForwardShiftCoord f g (k + 1) l₁ l₂ α q) := by
        rw [int_add_one_add]; exact hh
      have hshift_diff : DifferentiableAt ℝ (iterShiftOp f g α h (k + 1)) q := by
        change DifferentiableAt ℝ
          (fun r ↦ h ((k + 1) + α) (iterForwardShiftCoord f g (k + 1) l₁ l₂ α r)) q
        exact (hh_next.comp q hcoord).differentiableAt (by simp)
      rw [iterShiftOp_succ_left, linDeriv_shiftOp_eq_shiftLinOp Δp hshift_diff
        (hf0.differentiableAt (by simp)) (hg0.differentiableAt (by simp)), shiftLinOp_apply]
      change linDeriv (iterShiftOp f g α h) (k + 1) q Δq = _
      rw [ih Δq hh_next hf_next hg_next, iterShiftLinOp_succ_left, shiftLinOp_apply]

end Commutation

end Papers.arxiv_2210_09247

end
