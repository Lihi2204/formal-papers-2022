module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2207_14609.TwoLayerRepresentation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Three-Hidden-Layer ReLU Networks with Prescribed Knots (Section 4.2, Theorem 4.3)

Formalizes Section 4.2 (`\label{sec3knots}`, `Relu_spline.tex`, lines 1104–1273) of Plonka, Riebe,
and Kolomoitsev (`arXiv:2207.14609`): knot partition (`threeLayerKnotX1`–`threeLayerKnotX3`),
Layer-2/Layer-3 parameters (`prescribedCellSlope`, `threeLayerSource2`–`threeLayerBias3`), and
**Theorem 4.3** (`exists_threeHiddenEval_prescribed_breakpoints_normalized`,
`exists_threeHiddenSpace_of_prescribed_breakpoints`).
* **Source correspondence & errata**: `Relu_spline.tex`, ll. 1104–1273. None.
-/

public section
namespace Papers.arxiv_2207_14609
open FreeKnotSpline Matrix

/-! ### Knot Partition (`\label{points}`, lines 1129–1138) and Layer Parameters -/
section KnotAndParamDefs
variable {n₁ n₂ n₃ : ℕ}
/-- First-layer prescribed knots $x_\ell^{(1)}$ in `\label{points}` (`Relu_spline.tex`, l. 1131). -/
def threeLayerKnotX1 (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (ℓ : Fin n₁) : ℝ :=
  x ⟨(n₂ * n₃ + n₂ + n₃) + ℓ.val * (n₂ + 1), by nlinarith [ℓ.isLt]⟩
theorem threeLayerKnotX1_def (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (ℓ : Fin n₁) :
    threeLayerKnotX1 x ℓ = x ⟨(n₂ * n₃ + n₂ + n₃) + ℓ.val * (n₂ + 1), by nlinarith [ℓ.isLt]⟩ := by
  rfl
/-- Second-layer prescribed knots $x_{j,\nu}^{(2)}$ in `\label{points}` (l. 1133). -/
def threeLayerKnotX2 (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (j : Fin n₂)
    (ν : Fin (n₁ + 1)) : ℝ :=
  Fin.cases (x ⟨j.val * (n₃ + 1) + n₃, by nlinarith [j.isLt]⟩)
    (fun ℓ ↦ x ⟨(n₂ * n₃ + n₂ + n₃) + ℓ.val * (n₂ + 1) + 1 + j.val,
      by nlinarith [ℓ.isLt, j.isLt]⟩) ν
theorem threeLayerKnotX2_def (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (j : Fin n₂)
    (ν : Fin (n₁ + 1)) : threeLayerKnotX2 x j ν =
      Fin.cases (x ⟨j.val * (n₃ + 1) + n₃, by nlinarith [j.isLt]⟩)
        (fun ℓ ↦ x ⟨(n₂ * n₃ + n₂ + n₃) + ℓ.val * (n₂ + 1) + 1 + j.val,
          by nlinarith [ℓ.isLt, j.isLt]⟩) ν := by rfl
/-- Third-layer prescribed knots $x_{r,j}^{(3)}$ in `\label{points}` (l. 1135). -/
def threeLayerKnotX3 (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (r : Fin n₃)
    (j : Fin (n₂ + 1)) : ℝ := x ⟨j.val * (n₃ + 1) + r.val, by nlinarith [j.isLt, r.isLt]⟩
theorem threeLayerKnotX3_def (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (r : Fin n₃)
    (j : Fin (n₂ + 1)) :
    threeLayerKnotX3 x r j = x ⟨j.val * (n₃ + 1) + r.val, by nlinarith [j.isLt, r.isLt]⟩ := by rfl
private lemma strictMono_threeLayerKnotX1 {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ}
    (hx : StrictMono x) : StrictMono (threeLayerKnotX1 x) := fun ℓ₁ ℓ₂ hlt ↦
  hx (Fin.mk_lt_mk.mpr (by have h : ℓ₁.val < ℓ₂.val := hlt; nlinarith))
private lemma threeLayerKnotX2_mem_knotCell {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ}
    (hx : StrictMono x) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    threeLayerKnotX2 x j ν ∈ knotCell (threeLayerKnotX1 x) ν := by
  rw [mem_knotCell_iff]; refine Fin.cases ?_ (fun ℓ ↦ ?_) ν
  · exact ⟨fun k hk ↦ by simp at hk, fun k _ ↦ hx (Fin.mk_lt_mk.mpr (by nlinarith [j.isLt]))⟩
  · exact ⟨fun k hk ↦ hx (Fin.mk_lt_mk.mpr (by simp only [Fin.val_succ] at hk; nlinarith)),
      fun k hk ↦ hx (Fin.mk_lt_mk.mpr (by simp only [Fin.val_succ] at hk; nlinarith [j.isLt]))⟩
private lemma threeLayerKnotX3_mem_knotCell {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ}
    (hx : StrictMono x) (r : Fin n₃) (j : Fin (n₂ + 1)) :
    threeLayerKnotX3 x r j ∈ knotCell (fun s : Fin n₂ ↦ threeLayerKnotX2 x s 0) j := by
  rw [mem_knotCell_iff]; exact ⟨fun _ _ ↦ hx (Fin.mk_lt_mk.mpr (by nlinarith)),
    fun _ _ ↦ hx (Fin.mk_lt_mk.mpr (by nlinarith [r.isLt]))⟩
private lemma strictMono_threeLayerKnotX3 {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ}
    (hx : StrictMono x) (j : Fin (n₂ + 1)) : StrictMono (fun r : Fin n₃ ↦ threeLayerKnotX3 x r j) :=
  fun r₁ r₂ hlt ↦ hx (Fin.mk_lt_mk.mpr (by have h : r₁.val < r₂.val := hlt; omega))
/-- Cumulative cell slope $\mu_\nu = c \prod_{k=1}^\nu \frac{y_k - z_{k-1}}{y_k - z_k}$ (1155). -/
noncomputable def prescribedCellSlope {n : ℕ} (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (ν : Fin (n + 1)) : ℝ := c * ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < ν.val),
      (y k - z k.castSucc) / (y k - z k.succ)
theorem prescribedCellSlope_def {n : ℕ} (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (ν : Fin (n + 1)) :
    prescribedCellSlope c y z ν = c * ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < ν.val),
      (y k - z k.castSucc) / (y k - z k.succ) := by rfl
/-- Alternating second-layer source channel $c_j^{(2)} = (-1)^{j+1}$ (`(-1)^j.val`, l. 1153). -/
def threeLayerSource2 (n₂ : ℕ) (j : Fin n₂) : ℝ := (-1 : ℝ) ^ j.val
theorem threeLayerSource2_def (n₂ : ℕ) :
    threeLayerSource2 n₂ = fun j : Fin n₂ ↦ (-1 : ℝ) ^ j.val := by rfl
@[simp] theorem threeLayerSource2_apply (n₂ : ℕ) (j : Fin n₂) :
    threeLayerSource2 n₂ j = (-1 : ℝ) ^ j.val := by rfl
/-- Second-layer bias $b_j^{(2)} = -x_{j,0}^{(2)} c_j^{(2)}$ (`Relu_spline.tex`, line 1157). -/
def threeLayerBias2 (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (j : Fin n₂) : ℝ :=
  -x₂ j 0 * threeLayerSource2 n₂ j
theorem threeLayerBias2_def (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    threeLayerBias2 x₂ = fun j : Fin n₂ ↦ -x₂ j 0 * threeLayerSource2 n₂ j := by rfl
@[simp] theorem threeLayerBias2_apply (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (j : Fin n₂) :
    threeLayerBias2 x₂ j = -x₂ j 0 * threeLayerSource2 n₂ j := by rfl
/-- Second-layer weight matrix $a_{j,k}^{(2)} = \mu_{j,k}^{(2)} - \mu_{j,k-1}^{(2)}$ (l. 1156). -/
noncomputable def threeLayerWeight2 (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun j k ↦
  prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ -
    prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.castSucc
theorem threeLayerWeight2_def (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    threeLayerWeight2 x₁ x₂ = Matrix.of fun j k ↦
      prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ -
        prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.castSucc := by rfl
@[simp] theorem threeLayerWeight2_apply (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) (k : Fin n₁) :
    threeLayerWeight2 x₁ x₂ j k = prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ -
      prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.castSucc := by rfl
/-- Third-layer weights $a_{r,j}^{(3)} = \mu_{r,j}^{(3)} - \mu_{r,j-1}^{(3)}$. -/
noncomputable def threeLayerWeight3 (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ) (ε : Fin n₃ → ℝ) : Matrix (Fin n₃) (Fin n₂) ℝ :=
  Matrix.of fun r s ↦ prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.succ -
    prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.castSucc
theorem threeLayerWeight3_def (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ)
    (ε : Fin n₃ → ℝ) : threeLayerWeight3 x₂ x₃ ε = Matrix.of fun r s ↦
      prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.succ -
        prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.castSucc := by rfl
@[simp] theorem threeLayerWeight3_apply (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ) (ε : Fin n₃ → ℝ) (r : Fin n₃) (s : Fin n₂) :
    threeLayerWeight3 x₂ x₃ ε r s = prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.succ -
      prescribedCellSlope (ε r) (fun s' ↦ x₂ s' 0) (x₃ r) s.castSucc := by rfl
/-- Third-layer source $c_r^{(3)} = \varepsilon_r + \sum_{j\text{ even}} a_{r,j}^{(3)}$ (1194). -/
noncomputable def threeLayerSource3 (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ) (ε : Fin n₃ → ℝ) (r : Fin n₃) : ℝ :=
  ε r + ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ Even (s.val + 1)), threeLayerWeight3 x₂ x₃ ε r s
theorem threeLayerSource3_def (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ)
    (ε : Fin n₃ → ℝ) (r : Fin n₃) : threeLayerSource3 x₂ x₃ ε r = ε r +
      ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ Even (s.val + 1)),
        threeLayerWeight3 x₂ x₃ ε r s := by rfl
/-- Third-layer bias $b_r^{(3)} = -\varepsilon_r x_{r,0}^{(3)} -
\sum_{j\text{ even}} a_{r,j}^{(3)} x_{j,0}^{(2)}$ (l. 1195). -/
noncomputable def threeLayerBias3 (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ) (ε : Fin n₃ → ℝ) (r : Fin n₃) : ℝ :=
  -(ε r * x₃ r 0) - ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ Even (s.val + 1)),
    threeLayerWeight3 x₂ x₃ ε r s * x₂ s 0
theorem threeLayerBias3_def (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ)
    (ε : Fin n₃ → ℝ) (r : Fin n₃) : threeLayerBias3 x₂ x₃ ε r = -(ε r * x₃ r 0) -
      ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ Even (s.val + 1)),
        threeLayerWeight3 x₂ x₃ ε r s * x₂ s 0 := by rfl
/-- `threeLayerSource2` is sign-normalized ($\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$). -/
theorem isSignVector_threeLayerSource2 (n₂ : ℕ) : IsSignVector (threeLayerSource2 n₂) := by
  rw [isSignVector_iff]; intro j; rw [threeLayerSource2_apply]
  exact (Nat.even_or_odd j.val).elim (fun h ↦ Or.inr (Or.inr h.neg_one_pow))
    fun h ↦ Or.inl h.neg_one_pow
end KnotAndParamDefs

/-! ### Cell-Zero Recurrences and Step 1–2 Subnetwork Properties -/
section CellZero
variable {n : ℕ}
private noncomputable def cellZeroWeight (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (k : Fin n) : ℝ := prescribedCellSlope c y z k.succ - prescribedCellSlope c y z k.castSucc
private lemma prescribedCellSlope_zero (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    prescribedCellSlope c y z 0 = c := by simp [prescribedCellSlope]
private lemma prescribedCellSlope_succ (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (k : Fin n) :
    prescribedCellSlope c y z k.succ =
      prescribedCellSlope c y z k.castSucc * ((y k - z k.castSucc) / (y k - z k.succ)) := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [prescribedCellSlope, prescribedCellSlope, hfilt, Finset.prod_insert (by simp)]; ring
private lemma splineSlope_cellZeroWeight (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (ν : Fin (n + 1)) : splineSlope c (cellZeroWeight c y z) ν = prescribedCellSlope c y z ν :=
  Fin.induction (by simp [prescribedCellSlope_zero])
    (fun k ih ↦ by rw [splineSlope_succ, ih, cellZeroWeight]; ring) ν
private lemma splineIntercept_cellZeroWeight (c : ℝ) {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ ν, z ν ∈ knotCell y ν) (ν : Fin (n + 1)) :
    splineIntercept (-z 0 * c) y (cellZeroWeight c y z) ν = -prescribedCellSlope c y z ν * z ν := by
  refine Fin.induction (by simp [prescribedCellSlope_zero]; ring) (fun k ih ↦ ?_) ν
  rw [splineIntercept_succ, ih, cellZeroWeight]
  have hden : y k - z k.succ ≠ 0 :=
    ne_of_lt (sub_neg.mpr ((mem_knotCell_iff.mp (hz k.succ)).1 k (Nat.lt_succ_self k.val)))
  linarith [show prescribedCellSlope c y z k.succ * (y k - z k.succ) =
    prescribedCellSlope c y z k.castSucc * (y k - z k.castSucc) by
      rw [prescribedCellSlope_succ, mul_assoc, div_mul_cancel₀ _ hden]]
private lemma sign_prescribedCellSlope_pos {s c : ℝ} (hsc : 0 < s * c) {y : Fin n → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : ∀ ν, z ν ∈ knotCell y ν) (ν : Fin (n + 1)) :
    0 < s * (-1 : ℝ) ^ ν.val * prescribedCellSlope c y z ν := by
  refine Fin.induction (by simpa [prescribedCellSlope_zero] using hsc) (fun k ih ↦ ?_) ν
  rw [show s * (-1 : ℝ) ^ k.succ.val * prescribedCellSlope c y z k.succ =
    (s * (-1 : ℝ) ^ k.castSucc.val * prescribedCellSlope c y z k.castSucc) *
      ((y k - z k.castSucc) / (z k.succ - y k)) by
    rw [prescribedCellSlope_succ, Fin.val_succ, pow_succ, ← Fin.val_castSucc,
      show (y k - z k.castSucc) / (y k - z k.succ) =
        -((y k - z k.castSucc) / (z k.succ - y k)) by rw [← div_neg, neg_sub]]; ring]
  exact mul_pos ih (div_pos (sub_pos.mpr ((mem_knotCell_iff.mp (hz k.castSucc)).2 k le_rfl))
    (sub_pos.mpr ((mem_knotCell_iff.mp (hz k.succ)).1 k (Nat.lt_succ_self k.val))))
private lemma sign_cellZeroWeight_pos {s c : ℝ} (hsc : 0 < s * c) {y : Fin n → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : ∀ ν, z ν ∈ knotCell y ν) (k : Fin n) :
    0 < s * (-1 : ℝ) ^ (k.val + 1) * cellZeroWeight c y z k := by
  have h1 := sign_prescribedCellSlope_pos hsc hz k.succ
  have h2 := sign_prescribedCellSlope_pos hsc hz k.castSucc
  rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h2
  linarith [show s * (-1 : ℝ) ^ (k.val + 1) * cellZeroWeight c y z k =
    s * (-1 : ℝ) ^ (k.val + 1) * prescribedCellSlope c y z k.succ +
      s * (-1 : ℝ) ^ k.val * prescribedCellSlope c y z k.castSucc by
    rw [cellZeroWeight, pow_succ]; ring]
private lemma prescribedCellSlope_ne_zero {c : ℝ} (hc : c ≠ 0) {y : Fin n → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : ∀ ν, z ν ∈ knotCell y ν) (ν : Fin (n + 1)) :
    prescribedCellSlope c y z ν ≠ 0 := fun h0 ↦
  lt_irrefl 0 (by simpa [h0] using sign_prescribedCellSlope_pos (mul_self_pos.mpr hc) hz ν)
end CellZero

/-- Theorem 3.12 zero-knot identity applied to Layer 2 (ll. 1152–1160). -/
theorem twoHiddenZeroKnot_threeLayerWeight2 {n₁ n₂ : ℕ} {x₁ : Fin n₁ → ℝ}
    {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ} (hx₂ : ∀ j ν, x₂ j ν ∈ knotCell x₁ ν) :
    twoHiddenZeroKnot x₁ (threeLayerWeight2 x₁ x₂) (threeLayerSource2 n₂) (threeLayerBias2 x₂) =
      x₂ := by
  ext j ν; rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, threeLayerBias2_apply]
  have hw : threeLayerWeight2 x₁ x₂ j = cellZeroWeight (threeLayerSource2 n₂ j) x₁ (x₂ j) := rfl
  have hμ := prescribedCellSlope_ne_zero (c := threeLayerSource2 n₂ j)
    (pow_ne_zero _ (by norm_num)) (hx₂ j) ν
  rw [hw, splineSlope_cellZeroWeight, splineIntercept_cellZeroWeight _ (hx₂ j)]
  simp only [hμ, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp [hμ]

section Subnetwork
variable {n₁ n₂ n₃ : ℕ} {x₁ : Fin n₁ → ℝ} {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ}
  {x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ}
private lemma threeLayerSource2_ite (s : Fin n₂) :
    threeLayerSource2 n₂ s = if Even (s.val + 1) then -1 else 1 := by
  by_cases hs : Even s.val
  · rw [threeLayerSource2_apply, hs.neg_one_pow]
    simp [show ¬ Even (s.val + 1) by rw [Nat.even_add_one]; exact not_not.mpr hs]
  · rw [threeLayerSource2_apply, (Nat.not_even_iff_odd.mp hs).neg_one_pow]
    simp [Nat.even_add_one.mpr hs]
private lemma threeLayerWeight3_mul_base (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (x₃ : Fin n₃ → Fin (n₂ + 1) → ℝ) (ε : Fin n₃ → ℝ) (r : Fin n₃) (s : Fin n₂) :
    threeLayerWeight3 x₂ x₃ ε r s = ε r * threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r s := by
  simp only [threeLayerWeight3_apply, prescribedCellSlope_def]; ring
private lemma twoHiddenSplineQ1_threeLayerSource3 (ε : Fin n₃ → ℝ) (r : Fin n₃) :
    twoHiddenSplineQ1 (threeLayerSource3 x₂ x₃ ε r) (threeLayerWeight3 x₂ x₃ ε r)
      (threeLayerSource2 n₂) = ε r := by
  rw [twoHiddenSplineQ1_def, threeLayerSource3_def, Finset.sum_filter]
  linarith [show (∑ s : Fin n₂, threeLayerWeight3 x₂ x₃ ε r s * relu (-threeLayerSource2 n₂ s)) =
    ∑ s : Fin n₂, if Even (s.val + 1) then threeLayerWeight3 x₂ x₃ ε r s else 0 from
    Finset.sum_congr rfl fun s _ ↦ by
      rw [threeLayerSource2_ite]; by_cases h : Even (s.val + 1) <;> simp [h]]
private lemma twoHiddenSplineQ0_threeLayerBias3 (ε : Fin n₃ → ℝ) (r : Fin n₃) :
    twoHiddenSplineQ0 (threeLayerBias3 x₂ x₃ ε r) (threeLayerWeight3 x₂ x₃ ε r)
      (threeLayerSource2 n₂) (threeLayerBias2 x₂) = -(ε r * x₃ r 0) := by
  rw [twoHiddenSplineQ0_def, threeLayerBias3_def, Finset.sum_filter]
  linarith [show (∑ s : Fin n₂, threeLayerWeight3 x₂ x₃ ε r s *
      reluCompIntercept (threeLayerSource2 n₂ s) (threeLayerBias2 x₂ s)) =
    ∑ s : Fin n₂, if Even (s.val + 1) then threeLayerWeight3 x₂ x₃ ε r s * x₂ s 0 else 0 from
    Finset.sum_congr rfl fun s _ ↦ by
      rw [reluCompIntercept_def, threeLayerBias2_apply, threeLayerSource2_ite]
      by_cases h : Even (s.val + 1)
      · simp only [h, ↓reduceIte, show (-1 : ℝ) < 0 by norm_num]; ring
      · simp [h]]
private lemma twoHiddenSplineAlpha2_base_eq (hx₂ : ∀ j ν, x₂ j ν ∈ knotCell x₁ ν)
    (r : Fin n₃) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    twoHiddenSplineAlpha2 x₁ (threeLayerWeight2 x₁ x₂)
      (threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r) (threeLayerSource2 n₂) (threeLayerBias2 x₂) j ν =
      threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j *
        |prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) ν| := by
  have hw₂ : threeLayerWeight2 x₁ x₂ j = cellZeroWeight (threeLayerSource2 n₂ j) x₁ (x₂ j) := rfl
  have hμ : splineSlope (threeLayerSource2 n₂ j) (threeLayerWeight2 x₁ x₂ j) ν ≠ 0 := by
    rw [hw₂, splineSlope_cellZeroWeight]
    exact prescribedCellSlope_ne_zero (pow_ne_zero _ (by norm_num)) (hx₂ j) ν
  have hmem : reluCompZeroKnot (threeLayerSource2 n₂ j) (threeLayerBias2 x₂ j) x₁
      (threeLayerWeight2 x₁ x₂ j) ν ∈ knotCell x₁ ν := by
    rw [← twoHiddenZeroKnot_def, twoHiddenZeroKnot_threeLayerWeight2 hx₂]; exact hx₂ j ν
  rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_of_mem _ _ _ _ hμ hmem, hw₂,
    splineSlope_cellZeroWeight]
private lemma twoHiddenSplineAlpha2_base_ne_zero (hx₂ : ∀ j ν, x₂ j ν ∈ knotCell x₁ ν)
    (hx₃ : ∀ r j, x₃ r j ∈ knotCell (fun s : Fin n₂ ↦ x₂ s 0) j)
    (r : Fin n₃) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    twoHiddenSplineAlpha2 x₁ (threeLayerWeight2 x₁ x₂)
      (threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r) (threeLayerSource2 n₂)
      (threeLayerBias2 x₂) j ν ≠ 0 := by
  rw [twoHiddenSplineAlpha2_base_eq (x₃ := x₃) hx₂]
  have hA₃ : threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j ≠ 0 := fun h0 ↦ by
    have hp := sign_cellZeroWeight_pos (s := 1) (c := 1) (by norm_num) (hx₃ r) j
    change 0 < 1 * (-1 : ℝ) ^ (j.val + 1) * threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j at hp
    rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  exact mul_ne_zero hA₃ (abs_ne_zero.mpr
    (prescribedCellSlope_ne_zero (pow_ne_zero _ (by norm_num)) (hx₂ j) ν))
private lemma twoHiddenSplineAlpha1_base_ne_zero (hn₂ : 2 ≤ n₂) (hx₁ : StrictMono x₁)
    (hx₂ : ∀ j ν, x₂ j ν ∈ knotCell x₁ ν)
    (hx₃ : ∀ r j, x₃ r j ∈ knotCell (fun s : Fin n₂ ↦ x₂ s 0) j) (r : Fin n₃) (k : Fin n₁) :
    twoHiddenSplineAlpha1 x₁ (threeLayerWeight2 x₁ x₂)
      (threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r) (threeLayerSource2 n₂)
      (threeLayerBias2 x₂) k ≠ 0 := by
  rw [twoHiddenSplineAlpha1_def]
  have hsc (j : Fin n₂) : 0 < (-1 : ℝ) ^ j.val * threeLayerSource2 n₂ j := by
    rw [threeLayerSource2_apply, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hval (j : Fin n₂) : 0 < (-1 : ℝ) ^ (j.val + k.val) *
      cplSplineEval (threeLayerSource2 n₂ j) (threeLayerBias2 x₂ j) x₁
        (threeLayerWeight2 x₁ x₂ j) (x₁ k) := by
    have hw₂ : threeLayerWeight2 x₁ x₂ j = cellZeroWeight (threeLayerSource2 n₂ j) x₁ (x₂ j) := rfl
    rw [cplSplineEval_knot_eq_succ _ _ hx₁.monotone, hw₂, splineSlope_cellZeroWeight,
      threeLayerBias2_apply, splineIntercept_cellZeroWeight _ (hx₂ j),
      show (-1 : ℝ) ^ (j.val + k.val) *
        (prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ * x₁ k +
          -prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ * x₂ j k.succ) =
        ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ k.succ.val *
          prescribedCellSlope (threeLayerSource2 n₂ j) x₁ (x₂ j) k.succ) *
            (x₂ j k.succ - x₁ k) by rw [Fin.val_succ, pow_add, pow_succ]; ring]
    exact mul_pos (sign_prescribedCellSlope_pos (hsc j) (hx₂ j) k.succ)
      (sub_pos.mpr ((mem_knotCell_iff.mp (hx₂ j k.succ)).1 k (Nat.lt_succ_self k.val)))
  have hsum_eq : (∑ j : Fin n₂, threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j *
        reluCompOldWeight (threeLayerSource2 n₂ j) (threeLayerBias2 x₂ j) x₁
          (threeLayerWeight2 x₁ x₂ j) k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + k.val)),
        threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j * threeLayerWeight2 x₁ x₂ j k := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hval j; by_cases hev : Even (j.val + k.val)
    · rw [hev.neg_one_pow, one_mul] at hj; rw [reluCompOldWeight_def]; dsimp only
      simp only [hj, hev, ↓reduceIte]
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_one_mul] at hj
      have hneg : cplSplineEval (threeLayerSource2 n₂ j) (threeLayerBias2 x₂ j) x₁
          (threeLayerWeight2 x₁ x₂ j) (x₁ k) < 0 := by linarith
      rw [reluCompOldWeight_def]; dsimp only
      simp only [not_lt_of_gt hneg, ne_of_lt hneg, hev, ↓reduceIte, mul_zero]
  have hne : (Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + k.val))).Nonempty :=
    if hk : Even k.val then ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
    else ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [add_comm, Nat.even_add_one]; exact hk⟩⟩
  have hpos : 0 < (-1 : ℝ) ^ k.val *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + k.val)),
        threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j * threeLayerWeight2 x₁ x₂ j k := by
    rw [Finset.mul_sum]; refine Finset.sum_pos (fun j _ ↦ ?_) hne
    have hA₃ := sign_cellZeroWeight_pos (s := 1) (c := 1) (by norm_num) (hx₃ r) j
    have hA₂ := sign_cellZeroWeight_pos (hsc j) (hx₂ j) k
    change 0 < 1 * (-1 : ℝ) ^ (j.val + 1) * threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j at hA₃
    change 0 < (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ (k.val + 1) * threeLayerWeight2 x₁ x₂ j k at hA₂
    have hp : (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ (k.val + 1) =
        (-1 : ℝ) ^ k.val := by
      rw [← pow_add, ← pow_add, show (j.val + 1) + j.val + (k.val + 1) = 2 * (j.val + 1) + k.val
        by ring, pow_add, pow_mul]; norm_num
    nlinarith [mul_pos hA₃ hA₂, show (1 * (-1 : ℝ) ^ (j.val + 1) *
        threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j) * ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ (k.val + 1) *
        threeLayerWeight2 x₁ x₂ j k) = (-1 : ℝ) ^ k.val *
        (threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j * threeLayerWeight2 x₁ x₂ j k) by
      linear_combination (threeLayerWeight3 x₂ x₃ (fun _ ↦ 1) r j *
        threeLayerWeight2 x₁ x₂ j k) * hp]
  rw [hsum_eq]; intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
end Subnetwork

/-! ### Ordered Two-Layer Knot Sequence and Step 3–4 Sign & Hyperplane Selection -/

private def twoLayerIdx (n₁ n₂ n₃ : ℕ) (m : Fin (n₁ + (n₁ + 1) * n₂)) :
    Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) :=
  if hm : m.val < n₂ then ⟨m.val * (n₃ + 1) + n₃, by nlinarith⟩
  else ⟨(n₂ * n₃ + n₂ + n₃) + (m.val - n₂), by
    have h1 : n₁ + (n₁ + 1) * n₂ = n₂ + n₁ * n₂ + n₁ := by ring
    have hge := Nat.not_lt.mp hm; have hlt := m.isLt; omega⟩
private lemma strictMono_twoLayerIdx (n₁ n₂ n₃ : ℕ) : StrictMono (twoLayerIdx n₁ n₂ n₃) := by
  intro m₁ m₂ hlt; have hlt' : m₁.val < m₂.val := hlt; rw [Fin.lt_def]
  by_cases h1 : m₁.val < n₂ <;> by_cases h2 : m₂.val < n₂ <;>
    simp only [twoLayerIdx, h1, h2, ↓reduceDIte] <;> first | nlinarith | omega
private lemma eq_twoLayerIdx_or_knotX3 {n₁ n₂ n₃ : ℕ}
    (m : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃)) :
    (∃ k, twoLayerIdx n₁ n₂ n₃ k = m) ∨ ∃ (r : Fin n₃) (j : Fin (n₂ + 1)),
      (⟨j.val * (n₃ + 1) + r.val, by nlinarith [j.isLt, r.isLt]⟩ : Fin _) = m := by
  by_cases hm : m.val < n₂ * n₃ + n₂ + n₃
  · have hdiv : (m.val / (n₃ + 1)) * (n₃ + 1) + m.val % (n₃ + 1) = m.val := by
      have h := Nat.div_add_mod m.val (n₃ + 1); nlinarith
    have hq : m.val / (n₃ + 1) < n₂ + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
    by_cases hr : m.val % (n₃ + 1) < n₃
    · exact Or.inr ⟨⟨m.val % (n₃ + 1), hr⟩, ⟨m.val / (n₃ + 1), hq⟩, Fin.ext hdiv⟩
    · have hrem : m.val % (n₃ + 1) < n₃ + 1 := Nat.mod_lt m.val (by omega)
      have hrem_eq : m.val % (n₃ + 1) = n₃ := by omega
      have hq' : m.val / (n₃ + 1) < n₂ := by nlinarith
      exact Or.inl ⟨⟨m.val / (n₃ + 1), by nlinarith⟩,
        Fin.ext (by simp only [twoLayerIdx, hq', ↓reduceDIte]; linarith)⟩
  · have hB : n₂ * n₃ + n₂ + n₃ ≤ m.val := Nat.not_lt.mp hm
    have hk : n₂ + (m.val - (n₂ * n₃ + n₂ + n₃)) < n₁ + (n₁ + 1) * n₂ := by
      have hlt := m.isLt; nlinarith [Nat.add_sub_of_le hB]
    have hnot : ¬ (n₂ + (m.val - (n₂ * n₃ + n₂ + n₃)) < n₂) := by omega
    exact Or.inl ⟨⟨n₂ + (m.val - (n₂ * n₃ + n₂ + n₃)), hk⟩,
      Fin.ext (by simp only [twoLayerIdx, hnot, ↓reduceDIte]; omega)⟩
private def xiToTwo {n₁ n₂ : ℕ} : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)) → Fin (n₁ + (n₁ + 1) * n₂)
  | Sum.inl ℓ => ⟨n₂ + ℓ.val * (n₂ + 1), by nlinarith [ℓ.isLt]⟩
  | Sum.inr (j, ν) => Fin.cases ⟨j.val, by nlinarith [j.isLt]⟩
      (fun ℓ ↦ ⟨n₂ + ℓ.val * (n₂ + 1) + 1 + j.val, by nlinarith [ℓ.isLt, j.isLt]⟩) ν
private lemma bijective_xiToTwo (n₁ n₂ : ℕ) : Function.Bijective (@xiToTwo n₁ n₂) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun m ↦ ?_, by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring⟩
  by_cases hm : m.val < n₂
  · exact ⟨Sum.inr (⟨m.val, hm⟩, 0), rfl⟩
  · have hge : n₂ ≤ m.val := Nat.not_lt.mp hm; set d := m.val - n₂
    have hdiv : (d / (n₂ + 1)) * (n₂ + 1) + d % (n₂ + 1) = d := by
      have h := Nat.div_add_mod d (n₂ + 1); nlinarith
    have hrem : d % (n₂ + 1) < n₂ + 1 := Nat.mod_lt d (by omega)
    have hq : d / (n₂ + 1) < n₁ := Nat.div_lt_of_lt_mul (by
      have h1 : n₁ + (n₁ + 1) * n₂ = n₂ + n₁ * (n₂ + 1) := by ring
      have hlt := m.isLt; nlinarith [Nat.add_sub_of_le hge])
    exact if hr0 : d % (n₂ + 1) = 0 then
      ⟨Sum.inl ⟨d / (n₂ + 1), hq⟩, Fin.ext (by dsimp only [xiToTwo]; omega)⟩
    else ⟨Sum.inr (⟨d % (n₂ + 1) - 1, by omega⟩, (⟨d / (n₂ + 1), hq⟩ : Fin n₁).succ),
      Fin.ext (by dsimp only [xiToTwo]; simp only [Fin.cases_succ]; omega)⟩
private noncomputable def twoLayerEquiv (n₁ n₂ : ℕ) :
    (Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1))) ≃ Fin (n₁ + (n₁ + 1) * n₂) :=
  Equiv.ofBijective xiToTwo (bijective_xiToTwo n₁ n₂)
private lemma twoLayerKnot_apply_equiv_inl {n₁ n₂ n₃ : ℕ}
    (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (ℓ : Fin n₁) :
    x (twoLayerIdx n₁ n₂ n₃ (twoLayerEquiv n₁ n₂ (Sum.inl ℓ))) = threeLayerKnotX1 x ℓ := by
  have hnot : ¬ (n₂ + ℓ.val * (n₂ + 1) < n₂) := by omega
  exact congrArg x (Fin.ext (by simp only [twoLayerEquiv, Equiv.ofBijective_apply, xiToTwo,
    twoLayerIdx, hnot, ↓reduceDIte]; omega))
private lemma twoLayerKnot_apply_equiv_inr {n₁ n₂ n₃ : ℕ}
    (x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    x (twoLayerIdx n₁ n₂ n₃ (twoLayerEquiv n₁ n₂ (Sum.inr (j, ν)))) = threeLayerKnotX2 x j ν := by
  refine Fin.cases (congrArg x (Fin.ext (by simp [twoLayerEquiv, xiToTwo, twoLayerIdx, j.isLt])))
    (fun ℓ ↦ ?_) ν
  have hnot : ¬ (n₂ + ℓ.val * (n₂ + 1) + 1 + j.val < n₂) := by omega
  dsimp only [threeLayerKnotX2]; rw [Fin.cases_succ]; exact congrArg x (Fin.ext (by
    simp only [twoLayerEquiv, Equiv.ofBijective_apply, xiToTwo, Fin.cases_succ, twoLayerIdx,
      hnot, ↓reduceDIte]; omega))
private lemma lowCell_slope_and_intercept {M n₂ : ℕ} (hM : n₂ < M) (q₁ : ℝ)
    {y : Fin M → ℝ} {y₀ : Fin n₂ → ℝ} {z : Fin (n₂ + 1) → ℝ} (hz : ∀ j, z j ∈ knotCell y₀ j)
    (hy : ∀ s : Fin n₂, y ⟨s.val, lt_trans s.isLt hM⟩ = y₀ s) {α : Fin M → ℝ}
    (hα : ∀ s : Fin n₂, α ⟨s.val, lt_trans s.isLt hM⟩ = cellZeroWeight q₁ y₀ z s)
    (j : Fin (n₂ + 1)) : splineSlope q₁ α ⟨j.val, lt_trans j.isLt (Nat.add_lt_add_right hM 1)⟩ =
      prescribedCellSlope q₁ y₀ z j ∧ splineIntercept (-z 0 * q₁) y α
        ⟨j.val, lt_trans j.isLt (Nat.add_lt_add_right hM 1)⟩ =
      -prescribedCellSlope q₁ y₀ z j * z j := by
  have hj_le : j.val ≤ n₂ := Nat.le_of_lt_succ j.isLt
  have hsum (F : Fin M → ℝ) : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.val < j.val), F m) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ s.val < j.val),
        F ⟨s.val, lt_trans s.isLt hM⟩ := by
    symm; refine Finset.sum_bij (fun (s : Fin n₂) _ ↦ (⟨s.val, lt_trans s.isLt hM⟩ : Fin M))
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : m.val < j.val := (Finset.mem_filter.mp hm).2
    exact ⟨⟨m.val, lt_of_lt_of_le hlt hj_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
  refine ⟨by rw [splineSlope_def]; dsimp only; rw [hsum α, Finset.sum_congr rfl fun s _ ↦ hα s,
    ← splineSlope_def, splineSlope_cellZeroWeight], ?_⟩
  rw [splineIntercept_def]; dsimp only; rw [hsum (fun m ↦ α m * y m), show
    (∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ s.val < j.val),
      α ⟨s.val, lt_trans s.isLt hM⟩ * y ⟨s.val, lt_trans s.isLt hM⟩) =
    ∑ s ∈ Finset.univ.filter (fun s : Fin n₂ ↦ s.val < j.val), cellZeroWeight q₁ y₀ z s * y₀ s
    from Finset.sum_congr rfl fun s _ ↦ by rw [hα s, hy s], ← splineIntercept_def]
  exact splineIntercept_cellZeroWeight q₁ hz j
private lemma nat_le_two_pow_of_logb_le {M n₃ : ℕ} (hM : 1 ≤ M)
    (hn₃ : Real.logb 2 (M : ℝ) ≤ n₃) : M ≤ 2 ^ n₃ := by
  have hr := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hM)).mp hn₃
  rw [Real.rpow_natCast] at hr; exact_mod_cast hr
private def boolSign (b : Bool) : ℝ := if b then 1 else -1
private lemma reluCompOldWeight_boolSign_ne_zero_or {M : ℕ} (q₀ : ℝ) {y α : Fin M → ℝ}
    (hα : ∀ m, α m ≠ 0) (m : Fin M) :
    reluCompOldWeight (boolSign true) (boolSign true * q₀) y (fun i ↦ boolSign true * α i) m ≠ 0 ∨
    reluCompOldWeight (boolSign false) (boolSign false * q₀) y
      (fun i ↦ boolSign false * α i) m ≠ 0 := by
  have heval (b : Bool) :
      cplSplineEval (boolSign b) (boolSign b * q₀) y (fun i ↦ boolSign b * α i) (y m) =
        boolSign b * cplSplineEval 1 q₀ y α (y m) := by
    simp only [cplSplineEval_apply]
    rw [show (∑ k : Fin M, boolSign b * α k * relu (y m - y k)) =
      boolSign b * ∑ k : Fin M, α k * relu (y m - y k) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _]; ring
  have hbranch (b : Bool) (hp : 0 < boolSign b * cplSplineEval 1 q₀ y α (y m)) :
      reluCompOldWeight (boolSign b) (boolSign b * q₀) y (fun i ↦ boolSign b * α i) m ≠ 0 := by
    rw [reluCompOldWeight_def]; dsimp only; rw [heval b]; simp only [hp, ↓reduceIte]
    exact mul_ne_zero (by cases b <;> norm_num [boolSign]) (hα m)
  rcases lt_trichotomy (cplSplineEval 1 q₀ y α (y m)) 0 with hneg | hzero | hpos
  · exact Or.inr (hbranch false (by dsimp [boolSign]; linarith))
  · by_contra hboth; push Not at hboth; rcases hboth with ⟨ht, hf⟩
    have hslope (b : Bool) (ν : Fin (M + 1)) :
        splineSlope (boolSign b) (fun i ↦ boolSign b * α i) ν = boolSign b * splineSlope 1 α ν := by
      simp only [splineSlope_def]; rw [mul_add, mul_one, Finset.mul_sum]
    rw [reluCompOldWeight_def] at ht hf; dsimp only at ht hf
    rw [heval true, hzero, mul_zero] at ht; rw [heval false, hzero, mul_zero] at hf
    simp only [lt_irrefl, ↓reduceIte, hslope] at ht hf
    let μR := splineSlope 1 α m.succ; let μL := splineSlope 1 α m.castSucc
    have ht' : relu μR + relu (-μL) = 0 := by simpa [μR, μL, boolSign] using ht
    have hf' : relu (-μR) + relu μL = 0 := by simpa [μR, μL, boolSign] using hf
    have hdiff : μR - μL = α m := by dsimp only [μR, μL]; rw [splineSlope_succ]; ring
    have hle (u : ℝ) : 0 ≤ relu u ∧ u ≤ relu u :=
      ⟨relu_nonneg u, by rw [relu_eq_max_zero]; exact le_max_left _ _⟩
    exact hα m (by linarith [(hle μR).1, (hle μR).2, (hle (-μL)).1, (hle (-μL)).2,
      (hle (-μR)).1, (hle (-μR)).2, (hle μL).1, (hle μL).2])
  · exact Or.inl (hbranch true (by dsimp [boolSign]; linarith))
private lemma exists_forall_dotProduct_ne_zero {n : ℕ} {ι : Type*} [Finite ι]
    (v : ι → Fin n → ℝ) (hv : ∀ i : ι, ∃ r : Fin n, v i r ≠ 0) :
    ∃ A₄ : Fin n → ℝ, (∀ r : Fin n, A₄ r ≠ 0) ∧ ∀ i : ι, ∑ r : Fin n, A₄ r * v i r ≠ 0 := by
  classical induction n generalizing ι with
  | zero =>
    exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun i ↦ (hv i).elim fun r _ ↦ Fin.elim0 r⟩
  | succ n ih =>
    let _ : Fintype ι := Fintype.ofFinite ι; let I₀ := {i : ι // v i (Fin.last n) = 0}
    have hv₀ (i : I₀) : ∃ r : Fin n, v i.1 r.castSucc ≠ 0 := by
      rcases hv i.1 with ⟨r, hr⟩
      exact Fin.lastCases (motive := fun r ↦ v i.1 r ≠ 0 → ∃ r' : Fin n, v i.1 r'.castSucc ≠ 0)
        (fun hlast ↦ False.elim (hlast i.2)) (fun r' hr' ↦ ⟨r', hr'⟩) r hr
    obtain ⟨w, hw_ne, hw_sum⟩ := ih (fun (i : I₀) (r : Fin n) ↦ v i.1 r.castSucc) hv₀
    let forb : Finset ℝ := insert 0 (Finset.univ.image fun i : ι ↦
      -(∑ r : Fin n, w r * v i r.castSucc) / v i (Fin.last n))
    let c : ℝ := forb.max' ⟨0, Finset.mem_insert_self 0 _⟩ + 1
    have hc_gt (u : ℝ) (hu : u ∈ forb) : u < c := by dsimp only [c]; linarith [forb.le_max' u hu]
    refine ⟨fun r ↦ Fin.lastCases c w r, fun r ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · dsimp only; rw [Fin.lastCases_last]; exact ne_of_gt (hc_gt 0 (Finset.mem_insert_self 0 _))
      · dsimp only; rw [Fin.lastCases_castSucc]; exact hw_ne r'
    · rw [Fin.sum_univ_castSucc]; dsimp only; rw [Fin.lastCases_last,
        Finset.sum_congr rfl fun r _ ↦ by rw [Fin.lastCases_castSucc]]
      by_cases hlast : v i (Fin.last n) = 0
      · rw [hlast, mul_zero, add_zero]; exact hw_sum ⟨i, hlast⟩
      · intro hzero
        have hceq : c = -(∑ r : Fin n, w r * v i r.castSucc) / v i (Fin.last n) := by
          field_simp [hlast]; linarith
        exact lt_irrefl c (hc_gt c (hceq ▸ Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

/-! ### Main Theorem: Prescribed Breakpoints for Three Hidden Layers -/

/-- Constructive parameter realization for **Theorem 4.3** (`Relu_spline.tex`,
lines 1124–1264, Remark 4.3 `\label{rem41}`): for $n_1 \ge 1$, $n_2 \ge 2$,
$n_3 \ge \log_2(n_1 + (n_1 + 1) n_2)$, and $N = n_2 n_3 + n_1 n_2 + n_1 + n_2 + n_3$ strictly
ordered knots, there exist $\varepsilon \in \{-1, 1\}^{n_3}$ and
$\mathbf{A}^{(4)} \in (\mathbb{R} \setminus \{0\})^{n_3}$ realizing all $N$ knots as active
breakpoints for every $c^{(4)}, b^{(4)} \in \mathbb{R}$, with $q_{1,r}^{(3)} = \varepsilon_r$. -/
theorem exists_threeHiddenEval_prescribed_breakpoints_normalized {n₁ n₂ n₃ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : Real.logb 2 (n₁ + (n₁ + 1) * n₂ : ℝ) ≤ n₃)
    {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ} (hx : StrictMono x) :
    ∃ (ε A₄ : Fin n₃ → ℝ), (∀ r, ε r = -1 ∨ ε r = 1) ∧ (∀ r, A₄ r ≠ 0) ∧
      IsSignVector (threeLayerSource2 n₂) ∧
      (∀ r, twoHiddenSplineQ1 (threeLayerSource3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε r)
        (threeLayerWeight3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε r)
        (threeLayerSource2 n₂) = ε r) ∧ ∀ c₄ b₄ : ℝ, Set.range x ⊆ activeBreakpointSet
        (threeHiddenEval c₄ b₄ (fun _ ↦ 1) (-threeLayerKnotX1 x)
          (threeLayerWeight2 (threeLayerKnotX1 x) (threeLayerKnotX2 x))
          (threeLayerSource2 n₂) (threeLayerBias2 (threeLayerKnotX2 x))
          (threeLayerWeight3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε) A₄
          (threeLayerSource3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε)
          (threeLayerBias3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε)) := by
  classical
  let M : ℕ := n₁ + (n₁ + 1) * n₂
  have hM5 : 5 ≤ M := by change 5 ≤ n₁ + (n₁ + 1) * n₂; nlinarith
  have hM_gt_n₂ : n₂ < M := by change n₂ < n₁ + (n₁ + 1) * n₂; nlinarith
  have hM_le : M ≤ 2 ^ n₃ := nat_le_two_pow_of_logb_le (by omega) (by simpa [M] using hn₃)
  let x₁ := threeLayerKnotX1 x; let x₂ := threeLayerKnotX2 x; let x₃ := threeLayerKnotX3 x
  have hx₁ : StrictMono x₁ := strictMono_threeLayerKnotX1 hx
  have hx₂ : ∀ j ν, x₂ j ν ∈ knotCell x₁ ν := threeLayerKnotX2_mem_knotCell hx
  have hx₃ : ∀ r j, x₃ r j ∈ knotCell (fun s : Fin n₂ ↦ x₂ s 0) j :=
    threeLayerKnotX3_mem_knotCell hx
  let c₂ := threeLayerSource2 n₂; let b₂ := threeLayerBias2 x₂; let A₂ := threeLayerWeight2 x₁ x₂
  let y₂ : Fin M → ℝ := fun m ↦ x (twoLayerIdx n₁ n₂ n₃ m)
  have hy₂ : StrictMono y₂ := hx.comp (strictMono_twoLayerIdx n₁ n₂ n₃)
  let ξAlpha (c : Fin n₃ → ℝ) (r : Fin n₃) : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)) → ℝ :=
    Sum.elim (twoHiddenSplineAlpha1 x₁ A₂ (threeLayerWeight3 x₂ x₃ c r) c₂ b₂)
      (fun p ↦ twoHiddenSplineAlpha2 x₁ A₂ (threeLayerWeight3 x₂ x₃ c r) c₂ b₂ p.1 p.2)
  let α₂ : Fin n₃ → Fin M → ℝ := fun r ↦ ξAlpha (fun _ ↦ 1) r ∘ (twoLayerEquiv n₁ n₂).symm
  have hα₂_ne (r : Fin n₃) (m : Fin M) : α₂ r m ≠ 0 := by
    obtain ⟨ξ, rfl⟩ := (twoLayerEquiv n₁ n₂).surjective m
    simp only [α₂, Function.comp_apply, Equiv.symm_apply_apply]
    exact ξ.casesOn (twoHiddenSplineAlpha1_base_ne_zero hn₂ hx₁ hx₂ hx₃ r)
      fun p ↦ twoHiddenSplineAlpha2_base_ne_zero hx₂ hx₃ r p.1 p.2
  have hy₂_low (s : Fin n₂) : y₂ ⟨s.val, lt_trans s.isLt hM_gt_n₂⟩ = x₂ s 0 := by
    rw [show (⟨s.val, lt_trans s.isLt hM_gt_n₂⟩ : Fin M) = twoLayerEquiv n₁ n₂ (Sum.inr (s, 0))
      from Fin.ext (by simp [twoLayerEquiv, xiToTwo])]; exact twoLayerKnot_apply_equiv_inr x s 0
  have hα₂_low (r : Fin n₃) (s : Fin n₂) : α₂ r ⟨s.val, lt_trans s.isLt hM_gt_n₂⟩ =
      cellZeroWeight 1 (fun s' ↦ x₂ s' 0) (x₃ r) s := by
    rw [show (⟨s.val, lt_trans s.isLt hM_gt_n₂⟩ : Fin M) = twoLayerEquiv n₁ n₂ (Sum.inr (s, 0))
      from Fin.ext (by simp [twoLayerEquiv, xiToTwo])]
    simp only [α₂, Function.comp_apply, Equiv.symm_apply_apply, ξAlpha, Sum.elim_inr]
    rw [twoHiddenSplineAlpha2_base_eq (x₃ := x₃) hx₂, prescribedCellSlope_zero,
      threeLayerSource2_apply, abs_neg_one_pow, mul_one]; rfl
  have hx₃_cell (r : Fin n₃) (j : Fin (n₂ + 1)) :
      x₃ r j ∈ knotCell y₂ ⟨j.val, lt_trans j.isLt (Nat.add_lt_add_right hM_gt_n₂ 1)⟩ := by
    rw [mem_knotCell_iff]; refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm_n₂ : m.val < n₂ := lt_of_lt_of_le hm (Nat.le_of_lt_succ j.isLt)
      rw [show m = ⟨(⟨m.val, hm_n₂⟩ : Fin n₂).val, lt_trans hm_n₂ hM_gt_n₂⟩ from Fin.ext rfl,
        hy₂_low]; exact (mem_knotCell_iff.mp (hx₃ r j)).1 ⟨m.val, hm_n₂⟩ hm
    · by_cases hm_n₂ : m.val < n₂
      · rw [show m = ⟨(⟨m.val, hm_n₂⟩ : Fin n₂).val, lt_trans hm_n₂ hM_gt_n₂⟩ from Fin.ext rfl,
          hy₂_low]; exact (mem_knotCell_iff.mp (hx₃ r j)).2 ⟨m.val, hm_n₂⟩ hm
      · exact hx (by rw [Fin.lt_def]; simp only [twoLayerIdx, hm_n₂, ↓reduceDIte]
                     nlinarith [j.isLt, r.isLt])
  have hlow_any (c : ℝ) (r : Fin n₃) (j : Fin (n₂ + 1)) :
      splineSlope c (fun m ↦ c * α₂ r m) ⟨j.val, lt_trans j.isLt (Nat.add_lt_add_right hM_gt_n₂ 1)⟩
        = prescribedCellSlope c (fun s ↦ x₂ s 0) (x₃ r) j ∧
      splineIntercept (-(c * x₃ r 0)) y₂ (fun m ↦ c * α₂ r m)
        ⟨j.val, lt_trans j.isLt (Nat.add_lt_add_right hM_gt_n₂ 1)⟩ =
        -prescribedCellSlope c (fun s ↦ x₂ s 0) (x₃ r) j * x₃ r j := by
    have hα_s (s : Fin n₂) : c * α₂ r ⟨s.val, lt_trans s.isLt hM_gt_n₂⟩ =
        cellZeroWeight c (fun s' ↦ x₂ s' 0) (x₃ r) s := by
      rw [hα₂_low r s]; exact (threeLayerWeight3_mul_base x₂ x₃ (fun _ ↦ c) r s).symm
    rw [show -(c * x₃ r 0) = -x₃ r 0 * c by ring]
    exact lowCell_slope_and_intercept hM_gt_n₂ c (hx₃ r) hy₂_low hα_s j
  have hlow_base (r : Fin n₃) (j : Fin (n₂ + 1)) := by simpa only [one_mul] using hlow_any 1 r j
  let jIdx (j : Fin (n₂ + 1)) : Fin M := ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hM_gt_n₂⟩
  have hlow_eval (r : Fin n₃) (j : Fin (n₂ + 1)) :
      cplSplineEval 1 (-x₃ r 0) y₂ (α₂ r) (y₂ (jIdx j)) =
        prescribedCellSlope 1 (fun s ↦ x₂ s 0) (x₃ r) j * (y₂ (jIdx j) - x₃ r j) := by
    rw [cplSplineEval_knot_eq_castSucc 1 (-x₃ r 0) hy₂.monotone (α₂ r) (jIdx j)]
    change splineSlope 1 (α₂ r) ⟨j.val, _⟩ * _ + splineIntercept (-x₃ r 0) y₂ (α₂ r) ⟨j.val, _⟩ = _
    rw [(hlow_base r j).1, (hlow_base r j).2]; ring
  let S_entry (r : Fin n₃) (b : Bool) (m : Fin M) : ℝ :=
    reluCompOldWeight (boolSign b) (boolSign b * (-x₃ r 0)) y₂ (fun i ↦ boolSign b * α₂ r i) m
  let m_a : Fin M := jIdx 0; let m_b : Fin M := jIdx ⟨2, by omega⟩
  have hma_pos (r : Fin n₃) : 0 < cplSplineEval 1 (-x₃ r 0) y₂ (α₂ r) (y₂ m_a) := by
    rw [hlow_eval r 0, prescribedCellSlope_zero]
    linarith [(mem_knotCell_iff.mp (hx₃_cell r 0)).2 m_a le_rfl]
  have hmb_pos (r : Fin n₃) : 0 < cplSplineEval 1 (-x₃ r 0) y₂ (α₂ r) (y₂ m_b) := by
    let j₂ : Fin (n₂ + 1) := ⟨2, by omega⟩; rw [hlow_eval r j₂]
    have hp : 0 < prescribedCellSlope 1 (fun s ↦ x₂ s 0) (x₃ r) j₂ := by
      simpa [j₂] using sign_prescribedCellSlope_pos (s := 1) (c := 1) (by norm_num) (hx₃ r) j₂
    nlinarith [(mem_knotCell_iff.mp (hx₃_cell r j₂)).2 m_b le_rfl]
  let badSet (m : Fin M) : Finset (Fin n₃ → Bool) :=
    Finset.univ.filter fun e : Fin n₃ → Bool ↦ ∀ r : Fin n₃, S_entry r (e r) m = 0
  have hbad_card (m : Fin M) : (badSet m).card ≤ 1 := by
    rw [Finset.card_le_one_iff]; intro e₁ e₂ he₁ he₂; funext r
    have h1 := (Finset.mem_filter.mp he₁).2 r; have h2 := (Finset.mem_filter.mp he₂).2 r
    have hor := reluCompOldWeight_boolSign_ne_zero_or (-x₃ r 0) (y := y₂) (hα₂_ne r) m
    cases hb1 : e₁ r <;> cases hb2 : e₂ r <;> simp_all [S_entry]
  have hbad_pos (m : Fin M)
      (hm_pos : ∀ r : Fin n₃, 0 < cplSplineEval 1 (-x₃ r 0) y₂ (α₂ r) (y₂ m)) :
      badSet m ⊆ {fun _ ↦ false} := fun e he ↦ by
    rw [Finset.mem_singleton]; funext r; have hr0 := (Finset.mem_filter.mp he).2 r
    cases hbr : e r; · rfl
    · exfalso; rw [hbr] at hr0; dsimp only [S_entry, boolSign] at hr0
      rw [reluCompOldWeight_def] at hr0; dsimp only at hr0
      simp only [↓reduceIte, one_mul, hm_pos r] at hr0; exact hα₂_ne r m hr0
  let restIdx : Finset (Fin M) := ((Finset.univ : Finset (Fin M)).erase m_a).erase m_b
  have hrest_card : restIdx.card = M - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp [m_a, m_b, jIdx],
      Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ m_a), Finset.card_univ,
      Fintype.card_fin]; omega
  let allBad : Finset (Fin n₃ → Bool) := Finset.univ.biUnion badSet
  have hallBad_sub : allBad ⊆ {fun _ ↦ false} ∪ restIdx.biUnion badSet := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨m, _, hm⟩
    by_cases ha : m = m_a; · exact Finset.mem_union_left _ (hbad_pos m_a hma_pos (ha ▸ hm))
    by_cases hb : m = m_b; · exact Finset.mem_union_left _ (hbad_pos m_b hmb_pos (hb ▸ hm))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,
      Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ m⟩⟩, hm⟩)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin n₃ → Bool)).card := by
    have h1 : (restIdx.biUnion badSet).card ≤ M - 2 := le_trans Finset.card_biUnion_le
      (le_trans (Finset.sum_le_sum fun m _ ↦ hbad_card m) (by simp [hrest_card]))
    have h2 := le_trans (Finset.card_le_card hallBad_sub) (Finset.card_union_le _ _)
    have hc0 : ({fun _ : Fin n₃ ↦ false} : Finset _).card = 1 := Finset.card_singleton _
    have huniv : (Finset.univ : Finset (Fin n₃ → Bool)).card = 2 ^ n₃ := by simp [Fintype.card_pi]
    omega
  obtain ⟨e, he_good⟩ : ∃ e : Fin n₃ → Bool, e ∉ allBad :=
    not_forall.mp fun h ↦ not_le_of_gt hallBad_lt (Finset.card_le_card fun e _ ↦ h e)
  have hS_good (m : Fin M) : ∃ r : Fin n₃, S_entry r (e r) m ≠ 0 := by
    by_contra hzero; push Not at hzero; exact he_good (Finset.mem_biUnion.mpr ⟨m,
      Finset.mem_univ m, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hzero⟩⟩)
  obtain ⟨A₄, hA₄_ne, hA₄_dot⟩ :=
    exists_forall_dotProduct_ne_zero (fun (m : Fin M) (r : Fin n₃) ↦ S_entry r (e r) m) hS_good
  let ε (r : Fin n₃) : ℝ := boolSign (e r)
  have hε_pm (r : Fin n₃) : ε r = -1 ∨ ε r = 1 := by cases h : e r <;> simp [ε, boolSign, h]
  have hε_ne (r : Fin n₃) : ε r ≠ 0 := by rcases hε_pm r with h | h <;> simp [h]
  refine ⟨ε, A₄, hε_pm, hA₄_ne, isSignVector_threeLayerSource2 n₂,
    fun r ↦ twoHiddenSplineQ1_threeLayerSource3 ε r, fun c₄ b₄ ↦ ?_⟩
  let q₀_vec (r : Fin n₃) := -(ε r * x₃ r 0); let α_vec (r : Fin n₃) (m : Fin M) := ε r * α₂ r m
  have hf₃_eq (r : Fin n₃) (t : ℝ) :
      twoHiddenNormEval (threeLayerSource3 x₂ x₃ ε r) (threeLayerBias3 x₂ x₃ ε r)
        x₁ A₂ (threeLayerWeight3 x₂ x₃ ε r) c₂ b₂ t =
        cplSplineEval (ε r) (q₀_vec r) y₂ (α_vec r) t := by
    rw [(twoHiddenNormEval_eq_mo2 _ _ hx₁ A₂ _ c₂ b₂).1 t,
      twoHiddenSplineQ1_threeLayerSource3, twoHiddenSplineQ0_threeLayerBias3,
      twoHiddenZeroKnot_threeLayerWeight2 hx₂, cplSplineEval_apply]
    have hξ (ξ : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1))) :
        α_vec r (twoLayerEquiv n₁ n₂ ξ) = ξAlpha ε r ξ := by
      have hb : α₂ r (twoLayerEquiv n₁ n₂ ξ) = ξAlpha (fun _ ↦ 1) r ξ :=
        congrArg (ξAlpha (fun _ ↦ 1) r) ((twoLayerEquiv n₁ n₂).symm_apply_apply ξ)
      change ε r * α₂ r (twoLayerEquiv n₁ n₂ ξ) = _; rw [hb]
      refine ξ.casesOn (fun k ↦ ?_) (fun p ↦ ?_)
      · change ε r * twoHiddenSplineAlpha1 _ _ _ _ _ _ = twoHiddenSplineAlpha1 _ _ _ _ _ _
        rw [twoHiddenSplineAlpha1_def, twoHiddenSplineAlpha1_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [threeLayerWeight3_mul_base x₂ x₃ ε r j, mul_assoc]
      · change ε r * twoHiddenSplineAlpha2 _ _ _ _ _ _ _ = twoHiddenSplineAlpha2 _ _ _ _ _ _ _
        rw [twoHiddenSplineAlpha2_def, twoHiddenSplineAlpha2_def,
          threeLayerWeight3_mul_base x₂ x₃ ε r p.1, mul_assoc]
    have hsum_eq : (∑ m : Fin M, α_vec r m * relu (t - y₂ m)) =
        (∑ k : Fin n₁, twoHiddenSplineAlpha1 x₁ A₂ (threeLayerWeight3 x₂ x₃ ε r) c₂ b₂ k *
          relu (t - x₁ k)) + ∑ j : Fin n₂, ∑ ν : Fin (n₁ + 1),
          twoHiddenSplineAlpha2 x₁ A₂ (threeLayerWeight3 x₂ x₃ ε r) c₂ b₂ j ν *
            relu (t - x₂ j ν) := by
      rw [← Equiv.sum_comp (twoLayerEquiv n₁ n₂), Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_)
      · have h2 : y₂ (twoLayerEquiv n₁ n₂ (Sum.inl k)) = x₁ k := twoLayerKnot_apply_equiv_inl x k
        rw [hξ (Sum.inl k), h2]; rfl
      · have h2 : y₂ (twoLayerEquiv n₁ n₂ (Sum.inr (j, ν))) = x₂ j ν :=
          twoLayerKnot_apply_equiv_inr x j ν
        rw [hξ (Sum.inr (j, ν)), h2]; rfl
    rw [hsum_eq]; dsimp only [q₀_vec]; ring
  let e_all := ((Equiv.refl (Fin M)).sumCongr (@finProdFinEquiv n₃ (M + 1))).trans finSumFinEquiv
  let β_old (m : Fin M) : ℝ := ∑ r, A₄ r * reluCompOldWeight (ε r) (q₀_vec r) y₂ (α_vec r) m
  let z_new (p : Fin n₃ × Fin (M + 1)) := reluCompZeroKnot (ε p.1) (q₀_vec p.1) y₂ (α_vec p.1) p.2
  let β_new (p : Fin n₃ × Fin (M + 1)) :=
    A₄ p.1 * reluCompNewWeight (ε p.1) (q₀_vec p.1) y₂ (α_vec p.1) p.2
  let Q₁ : ℝ := c₄ + ∑ r, A₄ r * reluCompSlope (ε r)
  let Q₀ : ℝ := b₄ + ∑ r, A₄ r * reluCompIntercept (ε r) (q₀_vec r)
  let knots₄ := Sum.elim y₂ z_new ∘ e_all.symm; let weights₄ := Sum.elim β_old β_new ∘ e_all.symm
  have hf₄_eq : threeHiddenEval c₄ b₄ (fun _ ↦ 1) (-x₁) A₂ c₂ b₂
      (threeLayerWeight3 x₂ x₃ ε) A₄ (threeLayerSource3 x₂ x₃ ε) (threeLayerBias3 x₂ x₃ ε) =
      cplSplineEval Q₁ Q₀ knots₄ weights₄ := by
    ext t; rw [threeHiddenEval_apply, cplSplineEval_apply]
    have hstep (r : Fin n₃) : A₄ r * relu ((∑ j : Fin n₂, threeLayerWeight3 x₂ x₃ ε r j *
          relu ((∑ k : Fin n₁, A₂ j k * relu (1 * t + (-x₁) k)) + c₂ j * t + b₂ j)) +
          threeLayerSource3 x₂ x₃ ε r * t + threeLayerBias3 x₂ x₃ ε r) =
        A₄ r * reluCompSlope (ε r) * t + A₄ r * reluCompIntercept (ε r) (q₀_vec r) +
        (∑ m : Fin M, A₄ r * reluCompOldWeight (ε r) (q₀_vec r) y₂ (α_vec r) m * relu (t - y₂ m)) +
        ∑ ν : Fin (M + 1), A₄ r * reluCompNewWeight (ε r) (q₀_vec r) y₂ (α_vec r) ν *
          relu (t - reluCompZeroKnot (ε r) (q₀_vec r) y₂ (α_vec r) ν) := by
      rw [show (∑ j : Fin n₂, threeLayerWeight3 x₂ x₃ ε r j *
            relu ((∑ k : Fin n₁, A₂ j k * relu (1 * t + (-x₁) k)) + c₂ j * t + b₂ j)) +
          threeLayerSource3 x₂ x₃ ε r * t + threeLayerBias3 x₂ x₃ ε r =
          cplSplineEval (ε r) (q₀_vec r) y₂ (α_vec r) t by
        rw [← hf₃_eq r t, twoHiddenNormEval_apply]
        simp only [one_mul, Pi.neg_apply, ← sub_eq_add_neg]; ring,
        relu_comp_cplSplineEval (ε r) (q₀_vec r) hy₂ (α_vec r) t]
      simp only [mul_add, Finset.mul_sum, ← mul_assoc]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hold : (∑ r : Fin n₃, ∑ m : Fin M,
        A₄ r * reluCompOldWeight (ε r) (q₀_vec r) y₂ (α_vec r) m * relu (t - y₂ m)) =
        ∑ m : Fin M, β_old m * relu (t - y₂ m) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hcomb : (∑ idx : Fin (M + n₃ * (M + 1)), weights₄ idx * relu (t - knots₄ idx)) =
        (∑ m : Fin M, β_old m * relu (t - y₂ m)) + ∑ r : Fin n₃, ∑ ν : Fin (M + 1),
          A₄ r * reluCompNewWeight (ε r) (q₀_vec r) y₂ (α_vec r) ν *
            relu (t - reluCompZeroKnot (ε r) (q₀_vec r) y₂ (α_vec r) ν) := by
      rw [← Equiv.sum_comp e_all, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [knots₄, weights₄, β_new, z_new]
    dsimp only [Q₁, Q₀]; linarith [hold, hcomb,
      (Finset.sum_mul Finset.univ (fun r : Fin n₃ ↦ A₄ r * reluCompSlope (ε r)) t).symm]
  have hjump₄ (z : ℝ) : slopeJump (cplSplineEval Q₁ Q₀ knots₄ weights₄) z =
      (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ y₂ m = z), β_old m) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n₃ × Fin (M + 1) ↦ z_new p = z), β_new p := by
    rw [slopeJump_cplSplineEval, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp e_all, Fintype.sum_sum_type]; simp [knots₄, weights₄]
  have hactive_y₂ (m : Fin M) :
      IsActiveBreakpoint (cplSplineEval Q₁ Q₀ knots₄ weights₄) (y₂ m) := by
    rw [isActiveBreakpoint_cplSplineEval_iff_slopeJump, hjump₄,
      show Finset.univ.filter (fun m' : Fin M ↦ y₂ m' = y₂ m) = {m} by
        ext m'; simp [hy₂.injective.eq_iff], Finset.sum_singleton,
      Finset.sum_eq_zero (s := Finset.univ.filter (fun p ↦ z_new p = y₂ m)) fun p hp ↦ by
        dsimp only [β_new]; rw [reluCompNewWeight_eq_zero_of_notMem _ _ _ _, mul_zero]
        change z_new p ∉ knotCell y₂ p.2; rw [(Finset.mem_filter.mp hp).2]
        exact knot_notMem_knotCell y₂ p.2 m,
      add_zero, show β_old m = ∑ r : Fin n₃, A₄ r * S_entry r (e r) m from
        Finset.sum_congr rfl fun r _ ↦ by congr 2; dsimp only [q₀_vec, ε]; ring]
    exact hA₄_dot m
  have hactive_x₃ (r₀ : Fin n₃) (j₀ : Fin (n₂ + 1)) :
      IsActiveBreakpoint (cplSplineEval Q₁ Q₀ knots₄ weights₄) (x₃ r₀ j₀) := by
    rw [isActiveBreakpoint_cplSplineEval_iff_slopeJump, hjump₄]
    let ν₀ : Fin (M + 1) := ⟨j₀.val, lt_trans j₀.isLt (Nat.add_lt_add_right hM_gt_n₂ 1)⟩
    have hmem₀ : x₃ r₀ j₀ ∈ knotCell y₂ ν₀ := hx₃_cell r₀ j₀
    have hμ_ne (r : Fin n₃) : splineSlope (ε r) (α_vec r) ν₀ ≠ 0 := by
      rw [(hlow_any (ε r) r j₀).1]; exact prescribedCellSlope_ne_zero (hε_ne r) (hx₃ r) j₀
    have hz_ν₀ (r : Fin n₃) : z_new (r, ν₀) = x₃ r j₀ := by
      have hs_ne := prescribedCellSlope_ne_zero (hε_ne r) (hx₃ r) j₀
      dsimp only [z_new]; rw [reluCompZeroKnot_def]
      simp only [hμ_ne r, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [(hlow_any (ε r) r j₀).1, (hlow_any (ε r) r j₀).2]; field_simp [hs_ne]
    rw [show Finset.univ.filter (fun m : Fin M ↦ y₂ m = x₃ r₀ j₀) = ∅ by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact fun heq ↦ knot_notMem_knotCell y₂ ν₀ m (heq ▸ hmem₀),
      Finset.sum_empty, zero_add, Finset.sum_eq_single (r₀, ν₀) (fun p hp hne ↦ by
        have hp_eq : z_new p = x₃ r₀ j₀ := (Finset.mem_filter.mp hp).2
        by_cases hν : p.2 = ν₀
        · exfalso; apply hne; rcases p with ⟨r, ν⟩; dsimp only at hν; subst hν
          rcases (strictMono_threeLayerKnotX3 hx j₀).injective ((hz_ν₀ r).symm.trans hp_eq) with rfl
          rfl
        · dsimp only [β_new]; rw [reluCompNewWeight_eq_zero_of_notMem _ _ _ _, mul_zero]
          change z_new p ∉ knotCell y₂ p.2; rw [hp_eq]
          exact Set.disjoint_left.mp (disjoint_knotCell y₂ (Ne.symm hν)) hmem₀)
        fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ν₀ r₀⟩))]
    have hmem_z : z_new (r₀, ν₀) ∈ knotCell y₂ ν₀ := by rw [hz_ν₀ r₀]; exact hmem₀
    dsimp only [β_new]; rw [reluCompNewWeight_of_mem _ _ _ _ (hμ_ne r₀) hmem_z]
    exact mul_ne_zero (hA₄_ne r₀) (abs_ne_zero.mpr (hμ_ne r₀))
  rw [hf₄_eq]; rintro z ⟨m, rfl⟩; rw [mem_activeBreakpointSet_iff]
  exact (eq_twoLayerIdx_or_knotX3 m).elim (fun ⟨k, hk⟩ ↦ hk ▸ hactive_y₂ k)
    fun ⟨r₀, j₀, hrj⟩ ↦ hrj ▸ hactive_x₃ r₀ j₀

/-- **Theorem 4.3**: Let $n_1 \ge 1$, $n_2 \ge 2$, and
$n_3 \ge \log_2(n_1 + (n_1 + 1) n_2)$. For $N = n_2 n_3 + n_1 n_2 + n_1 + n_2 + n_3$ and any
strictly ordered sequence $x_1 < x_2 < \dots < x_N$ of prescribed breakpoints, there exists
$f_4 \in \mathcal{Y}_{n_1,n_2,n_3}$ possessing all $N$ knots $x_\ell$ as active breakpoints. -/
theorem exists_threeHiddenSpace_of_prescribed_breakpoints {n₁ n₂ n₃ : ℕ} (hn₁ : 1 ≤ n₁)
    (hn₂ : 2 ≤ n₂) (hn₃ : Real.logb 2 (n₁ + (n₁ + 1) * n₂ : ℝ) ≤ n₃)
    {x : Fin (n₂ * n₃ + n₁ * n₂ + n₁ + n₂ + n₃) → ℝ} (hx : StrictMono x) :
    ∃ f₄ ∈ threeHiddenSpace n₁ n₂ n₃, Set.range x ⊆ activeBreakpointSet f₄ := by
  obtain ⟨ε, A₄, _, _, _, _, hactive⟩ :=
    exists_threeHiddenEval_prescribed_breakpoints_normalized hn₁ hn₂ hn₃ hx
  exact ⟨_, mem_threeHiddenSpace_iff.mpr ⟨0, 0, fun _ ↦ 1, -threeLayerKnotX1 x,
    threeLayerWeight2 (threeLayerKnotX1 x) (threeLayerKnotX2 x), threeLayerSource2 n₂,
    threeLayerBias2 (threeLayerKnotX2 x),
    threeLayerWeight3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε, A₄,
    threeLayerSource3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε,
    threeLayerBias3 (threeLayerKnotX2 x) (threeLayerKnotX3 x) ε, rfl⟩, hactive 0 0⟩

end Papers.arxiv_2207_14609
