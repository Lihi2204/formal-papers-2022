module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina A. Grechko, Vladimir N. Belykh, Nikita
   V. Barabash, "Existence of an attractor and Horseshoe in multidimensional H\'{e}non map",
   arXiv:2212.06672, https://arxiv.org/abs/2212.06672. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Dynamics.DiscreteStability.Homogeneous
public import Mathlib.Data.Matrix.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Multidimensional Hénon-Like Map, Trapping Domains, and Auxiliary 1-D Maps

This module defines the $(n + 1)$-dimensional Hénon-like map $T$ from Sections 1–2 of
Grechko–Belykh–Barabash (`arXiv:2212.06672`), its normalized lower shift matrix $A$, the
coordinate conjugacy to the generalized Hénon-like shift form, the domains $D_x$, $D_y$,
$D_\alpha$, and $D$, the auxiliary 1-D comparison maps $f^\pm$, and establishes Lemma 1 and
Corollaries 1–2.

## Main declarations

- `Papers.arxiv_2212_06672.lowerShiftMulVec`, `Papers.arxiv_2212_06672.lowerShiftMatrix`:
  the normalized lower shift linear operator $y \mapsto A y$ on $\mathbb{R}^n$.
- `Papers.arxiv_2212_06672.henonMap`, `Papers.arxiv_2212_06672.henonMapHomeomorph`:
  the $(n + 1)$-dimensional Hénon-like map $T(x, y)$ and its inverse homeomorphism when
  $b \neq 0$ and all $a_i \neq 0$.
- `Papers.arxiv_2212_06672.generalizedHenonMap`,
  `Papers.arxiv_2212_06672.henonMap_conj_generalizedHenonMap`: coordinate change to the
  generalized Hénon delay-shift form.
- `Papers.arxiv_2212_06672.domainX`, `Papers.arxiv_2212_06672.domainY`,
  `Papers.arxiv_2212_06672.domainAlpha`, `Papers.arxiv_2212_06672.domainStrip`,
  `Papers.arxiv_2212_06672.alphaMax`, `Papers.arxiv_2212_06672.gammaVal`,
  `Papers.arxiv_2212_06672.auxPlus`, `Papers.arxiv_2212_06672.auxMinus`: trapping domains and
  auxiliary 1-D comparison maps.
- `Papers.arxiv_2212_06672.lemma_1_mapsTo_domainStrip`,
  `Papers.arxiv_2212_06672.corollary_1_bounds`,
  `Papers.arxiv_2212_06672.corollary_2_aux_bounds`: Lemma 1 and Corollaries 1–2.

## Source correspondence

Corresponds to `ms.tex` Sections 1–2.

## Formalization Notes

- Corollary 1 states strict inequalities
  $f(x) - \|y\| < \bar{x} < f(x) + \|y\|$; equality holds when $y = 0$ (or when all $y_i$ share
  the same sign). `corollary_1_bounds` formalizes the sharp non-strict inequalities together with
  the strict norm bound $\|\bar{y}\|_1 < \gamma$.
-/

@[expose] public section

namespace Dynamics

/-- The $\ell^1$ norm $\sum_i |y_i|$ on $\mathbb{R}^n$. -/
def l1Norm {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i : Fin n, |y i|

lemma l1Norm_def {n : ℕ} (y : Fin n → ℝ) : l1Norm y = ∑ i : Fin n, |y i| := rfl

@[simp]
lemma l1Norm_zero {n : ℕ} : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm]

lemma l1Norm_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ l1Norm y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma continuous_l1Norm {n : ℕ} : Continuous (l1Norm (n := n)) :=
  continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).abs

lemma norm_le_l1Norm {n : ℕ} (y : Fin n → ℝ) : ‖y‖ ≤ l1Norm y := by
  rw [pi_norm_le_iff_of_nonneg (l1Norm_nonneg y)]
  intro i
  rw [Real.norm_eq_abs, l1Norm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)

end Dynamics

namespace Papers.arxiv_2212_06672

open Set

/-! ### Lower shift operator, Hénon-like map, and generalized Hénon conjugacy -/

/-- Action of the $n \times n$ normalized lower shift matrix $A$ with subdiagonal entries
$a_0, \dots, a_{n-2}$ on $y \in \mathbb{R}^n$: $(Ay)_0 = 0$ and $(Ay)_{i+1} = a_i y_i$. -/
def lowerShiftMulVec {n : ℕ} (a : Fin (n - 1) → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val = 0 then 0 else a ⟨i.val - 1, by omega⟩ * y ⟨i.val - 1, by omega⟩

/-- Definitional equality for `lowerShiftMulVec`. -/
lemma lowerShiftMulVec_def {n : ℕ} (a : Fin (n - 1) → ℝ) (y : Fin n → ℝ) :
    lowerShiftMulVec a y =
      fun i ↦ if h : i.val = 0 then 0 else a ⟨i.val - 1, by omega⟩ * y ⟨i.val - 1, by omega⟩ :=
  rfl

/-- Evaluation of `lowerShiftMulVec` at coordinate `0`. -/
@[simp]
lemma lowerShiftMulVec_zero {n : ℕ} [NeZero n] (a : Fin (n - 1) → ℝ) (y : Fin n → ℝ) :
    lowerShiftMulVec a y 0 = 0 := by
  simp [lowerShiftMulVec]

/-- Evaluation of `lowerShiftMulVec` at a positive index `i + 1`. -/
@[simp]
lemma lowerShiftMulVec_succ {n : ℕ} (a : Fin (n - 1) → ℝ) (y : Fin n → ℝ)
    (i : Fin (n - 1)) :
    lowerShiftMulVec a y ⟨i.val + 1, by omega⟩ = a i * y ⟨i.val, by omega⟩ := by
  simp [lowerShiftMulVec]

/-- The $n \times n$ normalized lower shift matrix $A = [a_{ij}]$ with $a_{j+1,j} = a_j$ and $0$
elsewhere. -/
def lowerShiftMatrix (n : ℕ) (a : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.val = j.val + 1 then a ⟨j.val, by omega⟩ else 0

/-- Definitional equality for `lowerShiftMatrix`. -/
lemma lowerShiftMatrix_def (n : ℕ) (a : Fin (n - 1) → ℝ) :
    lowerShiftMatrix n a =
      Matrix.of fun i j ↦ if h : i.val = j.val + 1 then a ⟨j.val, by omega⟩ else 0 :=
  rfl

/-- Matrix-vector multiplication by `lowerShiftMatrix n a` agrees with `lowerShiftMulVec a`. -/
theorem lowerShiftMatrix_mulVec {n : ℕ} (a : Fin (n - 1) → ℝ) (y : Fin n → ℝ) :
    Matrix.mulVec (lowerShiftMatrix n a) y = lowerShiftMulVec a y := by
  ext i
  rw [Matrix.mulVec, dotProduct, lowerShiftMulVec]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : i.val ≠ j.val + 1 := by omega
    simp [lowerShiftMatrix, hj]
  · simp only [hi, ↓reduceDIte, lowerShiftMatrix, Matrix.of_apply]
    let j₀ : Fin n := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : i.val = j₀.val + 1 := by simp [j₀]; omega
      simp only [hj₀, ↓reduceDIte]
      rfl
    · intro j _ hne
      have hne' : i.val ≠ j.val + 1 := by
        intro h
        apply hne
        ext
        simp [j₀, h]
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim

/-- Continuity of `lowerShiftMulVec a`. -/
lemma continuous_lowerShiftMulVec {n : ℕ} (a : Fin (n - 1) → ℝ) :
    Continuous (lowerShiftMulVec a) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [lowerShiftMulVec]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_apply _)

/-- The $(n + 1)$-dimensional Hénon-like map
$T(x, y) = (f(x) + \sum_{i=1}^n y_i, \mathbf{b} x + A y)$ on $\mathbb{R} \times \mathbb{R}^n$. -/
def henonMap (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (f p.1 + ∑ i : Fin n, p.2 i,
    fun i ↦ if h : i.val = 0 then b * p.1
      else a ⟨i.val - 1, by omega⟩ * p.2 ⟨i.val - 1, by omega⟩)

/-- Definitional equality for `henonMap`. -/
lemma henonMap_def (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    henonMap n f b a p =
      (f p.1 + ∑ i : Fin n, p.2 i,
        fun i ↦ if h : i.val = 0 then b * p.1 else
          a ⟨i.val - 1, by omega⟩ * p.2 ⟨i.val - 1, by omega⟩) :=
  rfl

/-- Second coordinate of `henonMap` expressed via `Pi.single` and `lowerShiftMulVec`. -/
lemma henonMap_snd_eq {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    (henonMap n f b a p).2 = Pi.single 0 (b * p.1) + lowerShiftMulVec a p.2 := by
  ext i
  rw [henonMap, Pi.add_apply, lowerShiftMulVec]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp
  · have hi0 : i ≠ 0 := fun h ↦ hi (by simp [h])
    simp [hi, Pi.single_eq_of_ne hi0]

/-- First coordinate of `henonMap`. -/
@[simp]
lemma henonMap_fst {n : ℕ} (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    (henonMap n f b a p).1 = f p.1 + ∑ i : Fin n, p.2 i :=
  rfl

/-- Coordinate `0` of the $y$-component of `henonMap`. -/
@[simp]
lemma henonMap_snd_zero {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    (henonMap n f b a p).2 0 = b * p.1 := by
  simp [henonMap]

/-- Coordinate `i + 1` of the $y$-component of `henonMap`. -/
@[simp]
lemma henonMap_snd_succ {n : ℕ} (f : ℝ → ℝ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) (i : Fin (n - 1)) :
    (henonMap n f b a p).2 ⟨i.val + 1, by omega⟩ = a i * p.2 ⟨i.val, by omega⟩ := by
  simp [henonMap]

/-- Continuity of `henonMap` when `f` is continuous. -/
theorem continuous_henonMap {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (b : ℝ) (a : Fin (n - 1) → ℝ) :
    Continuous (henonMap n f b a) := by
  unfold henonMap
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i ↦ ?_)
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]
    fun_prop
  · simp only [hi, ↓reduceDIte]
    fun_prop

/-- The generalized Hénon-like delay-shift map
$(x, v) \mapsto (f(x) + \sum_{j=1}^n q_j v_j, (x, v_1, \dots, v_{n-1}))$. -/
def generalizedHenonMap (n : ℕ) (f : ℝ → ℝ) (q : Fin n → ℝ)
    (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (f p.1 + ∑ j : Fin n, q j * p.2 j,
    fun i ↦ if i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩)

/-- Definitional equality for `generalizedHenonMap`. -/
lemma generalizedHenonMap_def (n : ℕ) (f : ℝ → ℝ) (q : Fin n → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    generalizedHenonMap n f q p =
      (f p.1 + ∑ j : Fin n, q j * p.2 j,
        fun i ↦ if i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) :=
  rfl

/-- Coupling weights $q_0 = b$, $q_{i+1} = a_i q_i$ relating `henonMap` to
`generalizedHenonMap`. -/
def henonDelayCoeff (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  b * ∏ j : Fin i.val, a ⟨j.val, by have := i.isLt; omega⟩

/-- Definitional equality for `henonDelayCoeff`. -/
lemma henonDelayCoeff_def (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ) (i : Fin n) :
    henonDelayCoeff n b a i = b * ∏ j : Fin i.val, a ⟨j.val, by have := i.isLt; omega⟩ :=
  rfl

@[simp]
lemma henonDelayCoeff_zero {n : ℕ} [NeZero n] (b : ℝ) (a : Fin (n - 1) → ℝ) :
    henonDelayCoeff n b a 0 = b := by
  rw [henonDelayCoeff]
  have hprod : (∏ j : Fin (0 : Fin n).val, a ⟨j.val, by have := (0 : Fin n).isLt; omega⟩) = 1 :=
    Finset.prod_eq_one fun j _ ↦ absurd j.isLt (by simp)
  rw [hprod, mul_one]

@[simp]
lemma henonDelayCoeff_succ {n : ℕ} (b : ℝ) (a : Fin (n - 1) → ℝ) (k : ℕ) (hk : k + 1 < n) :
    henonDelayCoeff n b a ⟨k + 1, hk⟩ =
      a ⟨k, by omega⟩ * henonDelayCoeff n b a ⟨k, by omega⟩ := by
  simp only [henonDelayCoeff, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  ring

private lemma henonDelayCoeff_ne_zero {n : ℕ} (b : ℝ) (a : Fin (n - 1) → ℝ)
    (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) (i : Fin n) :
    henonDelayCoeff n b a i ≠ 0 := by
  rw [henonDelayCoeff]
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha _)

/-- Topological conjugacy between `generalizedHenonMap` and `henonMap` via the diagonal scaling
$y_i = q_i v_i$ when $b \neq 0$ and all $a_i \neq 0$. -/
noncomputable def henonCoordsEquiv (n : ℕ) (b : ℝ) (a : Fin (n - 1) → ℝ)
    (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) : (ℝ × (Fin n → ℝ)) ≃ₜ (ℝ × (Fin n → ℝ)) where
  toFun p := (p.1, fun i ↦ henonDelayCoeff n b a i * p.2 i)
  invFun p := (p.1, fun i ↦ p.2 i / henonDelayCoeff n b a i)
  left_inv p := by
    ext i
    · rfl
    · exact mul_div_cancel_left₀ _ (henonDelayCoeff_ne_zero b a hb ha i)
  right_inv p := by
    ext i
    · rfl
    · exact mul_div_cancel₀ _ (henonDelayCoeff_ne_zero b a hb ha i)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `henonCoordsEquiv`. -/
@[simp]
lemma henonCoordsEquiv_apply {n : ℕ} (b : ℝ) (a : Fin (n - 1) → ℝ)
    (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) (p : ℝ × (Fin n → ℝ)) :
    henonCoordsEquiv n b a hb ha p = (p.1, fun i ↦ henonDelayCoeff n b a i * p.2 i) :=
  rfl

/-- Evaluation of `(henonCoordsEquiv n b a hb ha).symm`. -/
@[simp]
lemma henonCoordsEquiv_symm_apply {n : ℕ} (b : ℝ) (a : Fin (n - 1) → ℝ)
    (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) (p : ℝ × (Fin n → ℝ)) :
    (henonCoordsEquiv n b a hb ha).symm p = (p.1, fun i ↦ p.2 i / henonDelayCoeff n b a i) :=
  rfl

/-- Conjugacy identity `henonCoordsEquiv` intertwines `generalizedHenonMap` with `henonMap`. -/
theorem henonMap_conj_generalizedHenonMap {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (b : ℝ) (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0)
    (p : ℝ × (Fin n → ℝ)) :
    henonCoordsEquiv n b a hb ha (generalizedHenonMap n f (henonDelayCoeff n b a) p) =
      henonMap n f b a (henonCoordsEquiv n b a hb ha p) := by
  rcases p with ⟨x, v⟩
  apply Prod.ext
  · rfl
  · funext i
    rw [henonCoordsEquiv_apply, henonCoordsEquiv_apply]
    dsimp only [generalizedHenonMap, henonMap]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      rw [hi0]
      simp only [Fin.val_zero, ↓reduceIte, ↓reduceDIte, henonDelayCoeff_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hlt : k + 1 < n := by have := i.isLt; omega
      have hik : i = ⟨k + 1, hlt⟩ := Fin.ext hk
      rw [hik]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ↓reduceDIte,
        Nat.add_sub_cancel, henonDelayCoeff_succ]
      ring

/-- Explicit inverse formula for `henonMap` when $b \neq 0$ and all $a_i \neq 0$. -/
noncomputable def henonMapInv (n : ℕ) [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (p.2 0 / b,
    fun i ↦
      if h : i.val + 1 < n then p.2 ⟨i.val + 1, h⟩ / a ⟨i.val, by omega⟩
      else p.1 - f (p.2 0 / b) -
        ∑ k : Fin (n - 1), p.2 ⟨k.val + 1, by omega⟩ / a k)

/-- Definitional equality for `henonMapInv`. -/
lemma henonMapInv_def (n : ℕ) [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (p : ℝ × (Fin n → ℝ)) :
    henonMapInv n f b a p =
      (p.2 0 / b,
        fun i ↦
          if h : i.val + 1 < n then p.2 ⟨i.val + 1, h⟩ / a ⟨i.val, by omega⟩
          else p.1 - f (p.2 0 / b) -
            ∑ k : Fin (n - 1), p.2 ⟨k.val + 1, by omega⟩ / a k) :=
  rfl

/-- Left inverse property for `henonMapInv` composed with `henonMap`. -/
theorem henonMapInv_henonMap {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) (p : ℝ × (Fin n → ℝ)) :
    henonMapInv n f b a (henonMap n f b a p) = p := by
  rcases p with ⟨x, y⟩
  have hn_pos : 0 < n := NeZero.pos n
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · dsimp only [henonMapInv]
    rw [henonMap_snd_zero, mul_div_cancel_left₀ _ hb]
  · dsimp only [henonMapInv]
    by_cases h : i.val + 1 < n
    · simp only [h, ↓reduceDIte]
      have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [henonMap_snd_succ (i := ⟨i.val, by omega⟩), hi_eq,
        mul_div_cancel_left₀ _ (ha ⟨i.val, by omega⟩)]
    · simp only [h, ↓reduceDIte]
      rw [henonMap_snd_zero, mul_div_cancel_left₀ _ hb, henonMap_fst]
      have hi_lt := i.isLt
      have hin : i.val = n - 1 := by omega
      have hsum :
          (∑ k : Fin (n - 1),
            (henonMap n f b a (x, y)).2 ⟨k.val + 1, by omega⟩ / a k) =
            ∑ k : Fin (n - 1), y ⟨k.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [henonMap_snd_succ, mul_div_cancel_left₀ _ (ha k)]
      have hsplit :
          ∑ j : Fin n, y j =
            (∑ k : Fin (n - 1), y ⟨k.val, by omega⟩) + y i := by
        let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ congrArg y (Fin.ext rfl)
        · exact congrArg y (Fin.ext (by simp [e, hin]))
      rw [hsum, hsplit]
      ring

/-- Right inverse property for `henonMap` composed with `henonMapInv`. -/
theorem henonMap_henonMapInv {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) (p : ℝ × (Fin n → ℝ)) :
    henonMap n f b a (henonMapInv n f b a p) = p := by
  rcases p with ⟨xbar, ybar⟩
  have hn_pos : 0 < n := NeZero.pos n
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · rw [henonMap_fst]
    let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
    have hsplit :
        ∑ j : Fin n, (henonMapInv n f b a (xbar, ybar)).2 j =
          (∑ k : Fin (n - 1), (henonMapInv n f b a (xbar, ybar)).2 (e k.castSucc)) +
            (henonMapInv n f b a (xbar, ybar)).2 (e (Fin.last (n - 1))) := by
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hfirst :
        (∑ k : Fin (n - 1), (henonMapInv n f b a (xbar, ybar)).2 (e k.castSucc)) =
          ∑ k : Fin (n - 1), ybar ⟨k.val + 1, by omega⟩ / a k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (e k.castSucc).val + 1 < n := by
        change k.val + 1 < n
        omega
      dsimp only [henonMapInv]
      simp only [hk_lt, ↓reduceDIte]
      have hidx1 : (⟨(e k.castSucc).val + 1, hk_lt⟩ : Fin n) = ⟨k.val + 1, by omega⟩ :=
        Fin.ext rfl
      have hidx2 : (⟨(e k.castSucc).val, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
      rw [hidx1, hidx2]
    have hlast :
        (henonMapInv n f b a (xbar, ybar)).2 (e (Fin.last (n - 1))) =
          xbar - f (ybar 0 / b) - ∑ k : Fin (n - 1), ybar ⟨k.val + 1, by omega⟩ / a k := by
      have hnot : ¬ (e (Fin.last (n - 1))).val + 1 < n := by
        change ¬ (n - 1) + 1 < n
        omega
      dsimp only [henonMapInv]
      simp only [hnot, ↓reduceDIte]
    have hfst_inv : (henonMapInv n f b a (xbar, ybar)).1 = ybar 0 / b := rfl
    rw [hsplit, hfirst, hlast, hfst_inv]
    ring
  · by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      rw [henonMap_snd_zero]
      dsimp only [henonMapInv]
      exact mul_div_cancel₀ _ hb
    · have hi_lt := i.isLt
      have hlt : (i.val - 1) + 1 < n := by omega
      have hi_eq : (⟨(i.val - 1) + 1, hlt⟩ : Fin n) = i := by
        apply Fin.ext
        dsimp
        omega
      rw [← hi_eq, henonMap_snd_succ (i := ⟨i.val - 1, by omega⟩)]
      dsimp only [henonMapInv]
      have hlt' : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      simp only [hlt', ↓reduceDIte]
      have h1 : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hlt'⟩ : Fin n) = i := by
        apply Fin.ext
        dsimp
        omega
      have h2 : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val, by omega⟩ : Fin (n - 1)) =
          ⟨i.val - 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2, mul_div_cancel₀ _ (ha ⟨i.val - 1, by omega⟩)]

/-- Homeomorphism inverse of `henonMap` when $b \neq 0$ and every $a_i \neq 0$. -/
noncomputable def henonMapHomeomorph (n : ℕ) [NeZero n] (f : ℝ → ℝ) (hf : Continuous f)
    (b : ℝ) (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0) :
    (ℝ × (Fin n → ℝ)) ≃ₜ (ℝ × (Fin n → ℝ)) where
  toFun := henonMap n f b a
  invFun := henonMapInv n f b a
  left_inv := henonMapInv_henonMap f b a hb ha
  right_inv := henonMap_henonMapInv f b a hb ha
  continuous_toFun := continuous_henonMap hf b a
  continuous_invFun := by
    unfold henonMapInv
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun i ↦ ?_)
    by_cases h : i.val + 1 < n
    · simp only [h, ↓reduceDIte]
      fun_prop
    · simp only [h, ↓reduceDIte]
      fun_prop

/-- Forward evaluation of `henonMapHomeomorph`. -/
@[simp]
lemma henonMapHomeomorph_apply (n : ℕ) [NeZero n] (f : ℝ → ℝ) (hf : Continuous f)
    (b : ℝ) (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0)
    (p : ℝ × (Fin n → ℝ)) :
    henonMapHomeomorph n f hf b a hb ha p = henonMap n f b a p :=
  rfl

/-- Inverse evaluation of `henonMapHomeomorph`. -/
@[simp]
lemma henonMapHomeomorph_symm_apply (n : ℕ) [NeZero n] (f : ℝ → ℝ) (hf : Continuous f)
    (b : ℝ) (a : Fin (n - 1) → ℝ) (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0)
    (p : ℝ × (Fin n → ℝ)) :
    (henonMapHomeomorph n f hf b a hb ha).symm p = henonMapInv n f b a p :=
  rfl

/-! ### Domains, auxiliary 1-D maps, Lemma 1, and Corollaries 1–2 -/

/-- The open $x$-interval $D_x = (\alpha^-, \alpha^+)$. -/
def domainX (αm αp : ℝ) : Set ℝ := Set.Ioo αm αp

/-- Definitional equality for `domainX`. -/
lemma domainX_def (αm αp : ℝ) : domainX αm αp = Set.Ioo αm αp := rfl

/-- The open $\ell^1$-ball $D_y = \{y \in \mathbb{R}^n \mid \|y\|_1 < \gamma\}$. -/
def domainY (n : ℕ) (γ : ℝ) : Set (Fin n → ℝ) := {y | Dynamics.l1Norm y < γ}

/-- Definitional equality for `domainY`. -/
lemma domainY_def (n : ℕ) (γ : ℝ) : domainY n γ = {y | Dynamics.l1Norm y < γ} := rfl

/-- The product domain $D_\alpha = D_x \times D_y \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
def domainAlpha (n : ℕ) (αm αp γ : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  domainX αm αp ×ˢ domainY n γ

/-- Definitional equality for `domainAlpha`. -/
lemma domainAlpha_def (n : ℕ) (αm αp γ : ℝ) :
    domainAlpha n αm αp γ = domainX αm αp ×ˢ domainY n γ :=
  rfl

/-- The strip domain $D = \mathbb{R} \times D_y \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
def domainStrip (n : ℕ) (γ : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  Set.univ ×ˢ domainY n γ

/-- Definitional equality for `domainStrip`. -/
lemma domainStrip_def (n : ℕ) (γ : ℝ) :
    domainStrip n γ = Set.univ ×ˢ domainY n γ :=
  rfl

/-- Symmetry radius $\alpha = \max\{|\alpha^-|, |\alpha^+|\}$. -/
def alphaMax (αm αp : ℝ) : ℝ := max |αm| |αp|

/-- Definitional equality for `alphaMax`. -/
lemma alphaMax_def (αm αp : ℝ) : alphaMax αm αp = max |αm| |αp| := rfl

/-- Critical $y$-radius $\gamma = \alpha |b| / (1 - a)$. -/
noncomputable def gammaVal (α b aBound : ℝ) : ℝ := α * |b| / (1 - aBound)

/-- Definitional equality for `gammaVal`. -/
lemma gammaVal_def (α b aBound : ℝ) : gammaVal α b aBound = α * |b| / (1 - aBound) := rfl

/-- Upper auxiliary 1-D map $f^+(x) = f(x) + \gamma$. -/
def auxPlus (f : ℝ → ℝ) (γ x : ℝ) : ℝ := f x + γ

/-- Definitional equality for `auxPlus`. -/
lemma auxPlus_def (f : ℝ → ℝ) (γ x : ℝ) : auxPlus f γ x = f x + γ := rfl

/-- Lower auxiliary 1-D map $f^-(x) = f(x) - \gamma$. -/
def auxMinus (f : ℝ → ℝ) (γ x : ℝ) : ℝ := f x - γ

/-- Definitional equality for `auxMinus`. -/
lemma auxMinus_def (f : ℝ → ℝ) (γ x : ℝ) : auxMinus f γ x = f x - γ := rfl

@[simp] lemma mem_domainX_iff {αm αp x : ℝ} : x ∈ domainX αm αp ↔ αm < x ∧ x < αp := Iff.rfl
@[simp] lemma mem_domainY_iff {n : ℕ} {γ : ℝ} {y : Fin n → ℝ} :
    y ∈ domainY n γ ↔ Dynamics.l1Norm y < γ := Iff.rfl
@[simp] lemma mem_domainAlpha_iff {n : ℕ} {αm αp γ : ℝ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ domainAlpha n αm αp γ ↔ (αm < p.1 ∧ p.1 < αp) ∧ Dynamics.l1Norm p.2 < γ := Iff.rfl
@[simp] lemma mem_domainStrip_iff {n : ℕ} {γ : ℝ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ domainStrip n γ ↔ Dynamics.l1Norm p.2 < γ := by simp [domainStrip]

lemma abs_lt_alphaMax_of_mem_domainX {αm αp x : ℝ} (hx : x ∈ domainX αm αp) :
    |x| < alphaMax αm αp := by
  rw [alphaMax, abs_lt]
  have h1 : -max |αm| |αp| ≤ αm := by
    have := neg_abs_le αm
    have := le_max_left |αm| |αp|
    linarith
  have h2 : αp ≤ max |αm| |αp| := (le_abs_self αp).trans (le_max_right _ _)
  exact ⟨lt_of_le_of_lt h1 hx.1, lt_of_lt_of_le hx.2 h2⟩

lemma abs_le_alphaMax_of_mem_closure_domainX {αm αp x : ℝ} (hx : x ∈ Set.Icc αm αp) :
    |x| ≤ alphaMax αm αp := by
  rw [alphaMax, abs_le]
  have h1 : -max |αm| |αp| ≤ αm := by
    have := neg_abs_le αm
    have := le_max_left |αm| |αp|
    linarith
  have h2 : αp ≤ max |αm| |αp| := (le_abs_self αp).trans (le_max_right _ _)
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

/-- Exact $\ell^1$ norm bound for the $y$-component of `henonMap`:
$\|\bar{y}\|_1 \le |b| |x| + \sum_{i=1}^{n-1} |a_i| |y_i|$. -/
theorem l1Norm_henonMap_snd_le {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (p : ℝ × (Fin n → ℝ)) :
    Dynamics.l1Norm (henonMap n f b a p).2 ≤
      |b| * |p.1| + ∑ i : Fin (n - 1), |a i| * |p.2 ⟨i.val, by omega⟩| := by
  rw [Dynamics.l1Norm_def]
  have hn_pos : 0 < n := NeZero.pos n
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  have hsplit :
      (∑ i : Fin n, |(henonMap n f b a p).2 i|) =
        |(henonMap n f b a p).2 0| +
          ∑ i : Fin (n - 1), |(henonMap n f b a p).2 ⟨i.val + 1, by omega⟩| := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show e 0 = 0 from Fin.ext (by simp [e])]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show e i.succ = ⟨i.val + 1, by omega⟩ from Fin.ext (by simp [e])]
  rw [hsplit, henonMap_snd_zero, abs_mul]
  gcongr with i
  rw [henonMap_snd_succ, abs_mul]

/-- Upper bound $\|\bar{y}\|_1 \le |b| |x| + a \|y\|_1$ under $|a_i| \le a$ and $a \ge 0$. -/
theorem l1Norm_henonMap_snd_le_bound {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ) {aBound : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound)
    (p : ℝ × (Fin n → ℝ)) :
    Dynamics.l1Norm (henonMap n f b a p).2 ≤
      |b| * |p.1| + aBound * Dynamics.l1Norm p.2 := by
  have hle := l1Norm_henonMap_snd_le f b a p
  have hsum_le :
      (∑ i : Fin (n - 1), |a i| * |p.2 ⟨i.val, by omega⟩|) ≤
        aBound * Dynamics.l1Norm p.2 := by
    calc (∑ i : Fin (n - 1), |a i| * |p.2 ⟨i.val, by omega⟩|)
        ≤ ∑ i : Fin (n - 1), aBound * |p.2 ⟨i.val, by omega⟩| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
      _ = aBound * ∑ i : Fin (n - 1), |p.2 ⟨i.val, by omega⟩| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ aBound * Dynamics.l1Norm p.2 := by
          refine mul_le_mul_of_nonneg_left ?_ ha_nn
          let emb : Fin (n - 1) ↪ Fin n := ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦
            Fin.ext (Fin.mk.inj h)⟩
          have heq : (∑ i : Fin (n - 1), |p.2 ⟨i.val, by omega⟩|) =
              ∑ i : Fin (n - 1), |p.2 (emb i)| := rfl
          rw [heq, Dynamics.l1Norm_def, ← Finset.sum_map Finset.univ emb (fun i ↦ |p.2 i|)]
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg _
  linarith

/-- Strict $\ell^1$ norm bound for the $y$-component of `henonMap`: under $|a_i| \le a$,
$0 \le a$, $b \neq 0$, and $|x| < \alpha$, $\|\bar{y}\|_1 < \alpha |b| + a \|y\|_1$. -/
theorem l1Norm_henonMap_snd_lt {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound α : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound)
    (hb : b ≠ 0) {p : ℝ × (Fin n → ℝ)} (hx : |p.1| < α) :
    Dynamics.l1Norm (henonMap n f b a p).2 <
      α * |b| + aBound * Dynamics.l1Norm p.2 := by
  have hle := l1Norm_henonMap_snd_le_bound f b ha ha_nn p
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have h1 : |b| * |p.1| < α * |b| := by
    rw [mul_comm α |b|]
    exact mul_lt_mul_of_pos_left hx hb_pos
  linarith

/-- With $\gamma = \alpha |b| / (1 - a)$ under $|a_i| < a < 1$ ($a \ge 0$), `henonMap` maps
$D_\alpha$ into the strip $D = \mathbb{R} \times D_y$. (When $b = 0$, $\gamma = 0$ and
$D_\alpha = \emptyset$, so the inclusion holds vacuously.) -/
theorem lemma_1_mapsTo_domainStrip {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound αm αp : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) :
    let α := alphaMax αm αp
    let γ := gammaVal α b aBound
    MapsTo (henonMap n f b a) (domainAlpha n αm αp γ) (domainStrip n γ) := by
  intro α γ p hp
  rcases hp with ⟨hx, hy⟩
  rw [mem_domainStrip_iff]
  by_cases hb : b = 0
  · have hγ : γ = 0 := by simp [γ, gammaVal, hb]
    rw [mem_domainY_iff, hγ] at hy
    exact absurd hy (not_lt.mpr (Dynamics.l1Norm_nonneg p.2))
  · have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
    have hlt := l1Norm_henonMap_snd_lt f (fun i ↦ (ha i).le) ha_nn hb
      (abs_lt_alphaMax_of_mem_domainX hx)
    have hγ_eq : α * |b| + aBound * γ = γ := by
      dsimp only [γ, gammaVal]
      field_simp
      ring
    have hay : aBound * Dynamics.l1Norm p.2 ≤ aBound * γ :=
      mul_le_mul_of_nonneg_left (mem_domainY_iff.mp hy).le ha_nn
    linarith

/-- Closed-strip invariance helper: if $|x| \le \alpha$ and
$\|y\|_1 \le \gamma = \alpha |b| / (1 - a)$ with $|a_i| \le a < 1$ ($a \ge 0$), then
$\|\bar{y}\|_1 \le \gamma$. -/
theorem l1Norm_henonMap_snd_le_gamma {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound α : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    {p : ℝ × (Fin n → ℝ)} (hx : |p.1| ≤ α)
    (hy : Dynamics.l1Norm p.2 ≤ gammaVal α b aBound) :
    Dynamics.l1Norm (henonMap n f b a p).2 ≤ gammaVal α b aBound := by
  have h1ma : 0 < 1 - aBound := sub_pos.mpr ha1
  have hle := l1Norm_henonMap_snd_le_bound f b ha ha_nn p
  have hbx : |b| * |p.1| ≤ α * |b| := by
    rw [mul_comm α |b|]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg b)
  have hay : aBound * Dynamics.l1Norm p.2 ≤ aBound * gammaVal α b aBound :=
    mul_le_mul_of_nonneg_left hy ha_nn
  have hγ_eq : α * |b| + aBound * gammaVal α b aBound = gammaVal α b aBound := by
    dsimp only [gammaVal]
    field_simp
    ring
  linarith

/-- Bound on $|\sum_i y_i|$ by the $\ell^1$ norm $\|y\|_1$. -/
lemma abs_sum_le_l1Norm {n : ℕ} (y : Fin n → ℝ) : |∑ i : Fin n, y i| ≤ Dynamics.l1Norm y := by
  rw [Dynamics.l1Norm_def]
  exact Finset.abs_sum_le_sum_abs y Finset.univ

/-- For $(x, y) \in D_\alpha$ with $\gamma = \alpha |b| / (1 - a)$ under $|a_i| < a < 1$
($a \ge 0$), the image $(\bar{x}, \bar{y}) = T(x, y)$ satisfies
$f(x) - \|y\|_1 \le \bar{x} \le f(x) + \|y\|_1$, $\|y\|_1 < \gamma$, and $\|\bar{y}\|_1 < \gamma$.
(Strict inequalities on $\bar{x}$ fail at $y = 0$; see `README.md#formalization-notes`.) -/
theorem corollary_1_bounds {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound αm αp : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    {p : ℝ × (Fin n → ℝ)}
    (hp : p ∈ domainAlpha n αm αp (gammaVal (alphaMax αm αp) b aBound)) :
    f p.1 - Dynamics.l1Norm p.2 ≤ (henonMap n f b a p).1 ∧
      (henonMap n f b a p).1 ≤ f p.1 + Dynamics.l1Norm p.2 ∧
      Dynamics.l1Norm p.2 < gammaVal (alphaMax αm αp) b aBound ∧
      Dynamics.l1Norm (henonMap n f b a p).2 < gammaVal (alphaMax αm αp) b aBound := by
  have hsum := abs_le.mp (abs_sum_le_l1Norm p.2)
  have hstrip := lemma_1_mapsTo_domainStrip f ha ha_nn ha1 hp
  rw [mem_domainStrip_iff] at hstrip
  have hfst : (henonMap n f b a p).1 = f p.1 + ∑ i : Fin n, p.2 i := henonMap_fst f b a p
  refine ⟨?_, ?_, hp.2, hstrip⟩ <;> rw [hfst] <;> linarith

/-- For every $(x, y) \in D_\alpha$ with $\gamma = \alpha |b| / (1 - a)$ under $|a_i| < a < 1$
($a \ge 0$), the image $(\bar{x}, \bar{y}) = T(x, y)$ satisfies the strict comparison bounds
$f^-(x) < \bar{x} < f^+(x)$ and $\bar{y} \in D_y$. -/
theorem corollary_2_aux_bounds {n : ℕ} [NeZero n] (f : ℝ → ℝ) {b aBound αm αp : ℝ}
    {a : Fin (n - 1) → ℝ} (ha : ∀ i, |a i| < aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1)
    {p : ℝ × (Fin n → ℝ)}
    (hp : p ∈ domainAlpha n αm αp (gammaVal (alphaMax αm αp) b aBound)) :
    auxMinus f (gammaVal (alphaMax αm αp) b aBound) p.1 < (henonMap n f b a p).1 ∧
      (henonMap n f b a p).1 < auxPlus f (gammaVal (alphaMax αm αp) b aBound) p.1 ∧
      (henonMap n f b a p).2 ∈ domainY n (gammaVal (alphaMax αm αp) b aBound) := by
  have h1 := corollary_1_bounds f ha ha_nn ha1 hp
  refine ⟨?_, ?_, h1.2.2.2⟩ <;> simp only [auxMinus, auxPlus] <;> linarith

end Papers.arxiv_2212_06672
