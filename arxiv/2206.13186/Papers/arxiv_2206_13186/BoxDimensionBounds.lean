module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13186.Defs
public import Papers.arxiv_2206_13186.FractalInterpolation
public import Papers.arxiv_2206_13186.GraphDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Box Dimension Bounds for Multivariate α-Fractal Functions

This module formalizes the uniform-grid word-to-cell correspondence, scaling-function bounds,
multinomial expansion of `gammaBar ^ m`, one-step and iterated oscillation recursions, and upper
box dimension bounds for graphs of multivariate `α`-fractal functions (Agrawal, Pandey, and Som,
2022, `arXiv:2206.13186`).

## Main definitions and results
* `uniformNet`, `uniformAffineNet`, `Word`, `iterMapBox`, `iterCell`, `wordEquivGridCell`:
  uniform affine contraction nets and bijection between level-`m` iterated cells and grid cells.
* `alphaBar`, `alphaMin`, `alphaMax`, `gammaBar`, `remark_4_4_gammaBar_pow`: scaling-function
  extrema and multinomial expansion of `(gammaBar A) ^ m`.
* `lemma_4_6_osc_step`, `lemma_4_6_osc_step_multi_exponent`, `osc_alphaFractal_iterCell_cons_le`:
  repaired one-step oscillation recursion for multivariate `α`-fractal functions.
* `osc_alphaFractal_iterCell_le`, `osc_alphaFractal_iterCell_bound_min`,
  `osc_alphaFractal_iterCell_bound_max`, `osc_alphaFractal_iterCell_bound_le`: iterated `m`-step
  oscillation expansion and its three regimes.
* `theorem_4_7_general_part_i`, `theorem_4_7_general_part_ii`, `theorem_4_7_general_part_iii`,
  `theorem_4_7_uniform_part_i`, `theorem_4_7_uniform_part_ii`, `theorem_4_7_uniform_part_iii`:
  general anisotropic and uniform-grid box dimension bounds.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal
open Set Metric ContinuousMap

public section

/-! ### Uniform Nets, Iterated Cells, and Word-to-Grid-Cell Bijection -/

/-- The uniform rectangular net on `I^q` subdividing axis `k` into `M k ≥ 2` equal pieces. -/
noncomputable def uniformNet {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k) : GridNet q M where
  part k := uniformPartition (M k) (hM k)

@[simp] lemma uniformNet_part {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k) (k : Fin q) :
    (uniformNet M hM).part k = uniformPartition (M k) (hM k) := by
  rfl

/-- The coordinate-wise affine contraction net on the uniform rectangular grid `uniformNet`. -/
noncomputable def uniformAffineNet {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k) :
    ContractionNet (uniformNet M hM) :=
  affineContractionNet (uniformNet M hM)

lemma uniformAffineNet_def {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k) :
    uniformAffineNet M hM = affineContractionNet (uniformNet M hM) := by
  rfl

lemma uniformAffineNet_toFun {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k)
    (k : Fin q) (i : Fin (M k)) (t : ℝ) :
    ((uniformAffineNet M hM).coord k i).toFun t =
      affineMap (uniformPartition (M k) (hM k)) i t := by
  rw [uniformAffineNet_def, affineContractionNet_coord, affineContractionMap_toFun,
    uniformNet_part, affineMap_apply]

/-- A level-`m` word of multi-indices on a rectangular grid with subdivisions `M`. -/
abbrev Word {q : ℕ} (M : Fin q → ℕ) (m : ℕ) : Type :=
  Fin m → MultiIdx M

section IterCellAPI

variable {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}

/-- Iterated product contraction `u_{w 0} ∘ u_{w 1} ∘ ... ∘ u_{w (m-1)}` on `UnitCube q`. -/
def iterMapBox (U : ContractionNet Δ) :
    ∀ {m : ℕ}, (Fin m → MultiIdx M) → UnitCube q → UnitCube q
  | 0, _, x => x
  | _ + 1, w, x => U.mapBox (w 0) (iterMapBox U (w ∘ Fin.succ) x)

@[simp] lemma iterMapBox_zero (U : ContractionNet Δ) (w : Fin 0 → MultiIdx M) (x : UnitCube q) :
    iterMapBox U w x = x := by
  rfl

@[simp] lemma iterMapBox_succ (U : ContractionNet Δ) {m : ℕ}
    (w : Fin (m + 1) → MultiIdx M) (x : UnitCube q) :
    iterMapBox U w x = U.mapBox (w 0) (iterMapBox U (w ∘ Fin.succ) x) := by
  rfl

lemma iterMapBox_cons (U : ContractionNet Δ) {m : ℕ}
    (i : MultiIdx M) (w : Fin m → MultiIdx M) (x : UnitCube q) :
    iterMapBox U (Fin.cons i w) x = U.mapBox i (iterMapBox U w x) := by
  rw [iterMapBox_succ, Fin.cons_zero]
  have h : Fin.cons i w ∘ Fin.succ = w := funext fun r => by simp
  rw [h]

/-- The level-`m` iterated sub-cell `D_w = range (iterMapBox U w) ⊆ I^q`. -/
def iterCell (U : ContractionNet Δ) {m : ℕ} (w : Fin m → MultiIdx M) : Set (UnitCube q) :=
  Set.range (iterMapBox U w)

lemma iterCell_def (U : ContractionNet Δ) {m : ℕ} (w : Fin m → MultiIdx M) :
    iterCell U w = Set.range (iterMapBox U w) := by
  rfl

@[simp] lemma iterCell_zero (U : ContractionNet Δ) (w : Fin 0 → MultiIdx M) :
    iterCell U w = Set.univ := by
  ext x; simp [iterCell_def]

lemma iterCell_succ (U : ContractionNet Δ) {m : ℕ} (w : Fin (m + 1) → MultiIdx M) :
    iterCell U w = U.mapBox (w 0) '' iterCell U (w ∘ Fin.succ) := by
  ext x
  simp only [iterCell_def, mem_range, mem_image, iterMapBox_succ]
  exact ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩

lemma iterCell_cons (U : ContractionNet Δ) {m : ℕ} (i : MultiIdx M) (w : Fin m → MultiIdx M) :
    iterCell U (Fin.cons i w) = U.mapBox i '' iterCell U w := by
  ext x
  simp only [iterCell_def, mem_range, mem_image, iterMapBox_cons]
  exact ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩

lemma iterCell_nonempty (U : ContractionNet Δ) {m : ℕ} (w : Fin m → MultiIdx M) :
    (iterCell U w).Nonempty :=
  ⟨iterMapBox U w (UnitCube.origin q), UnitCube.origin q, rfl⟩

end IterCellAPI

private def coordStepEquiv {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    Fin N × Fin (N ^ m) ≃ Fin (N ^ (m + 1)) where
  toFun p :=
    let r' := if Even p.1.val then p.2.val else N ^ m - 1 - p.2.val
    ⟨p.1.val * N ^ m + r', by
      have hpow : 0 < N ^ m := pow_pos (by omega) m
      have hr' : r' < N ^ m := by dsimp only [r']; split_ifs <;> omega
      have h1 : p.1.val * N ^ m + r' < (p.1.val + 1) * N ^ m := by rw [add_mul, one_mul]; omega
      rw [pow_succ']; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ p.1.isLt)⟩
  invFun n :=
    have hpow : 0 < N ^ m := pow_pos (by omega) m
    have hq : n.val / N ^ m < N :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact n.isLt)
    have hr : n.val % N ^ m < N ^ m := Nat.mod_lt n.val hpow
    (⟨n.val / N ^ m, hq⟩,
      ⟨if Even (n.val / N ^ m) then n.val % N ^ m else N ^ m - 1 - n.val % N ^ m, by
        split_ifs
        · exact hr
        · exact Nat.sub_lt_of_lt (Nat.sub_lt hpow Nat.one_pos)⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hpow : 0 < N ^ m := pow_pos (by omega) m
    let r' := if Even i.val then j.val else N ^ m - 1 - j.val
    have hr' : r' < N ^ m := by dsimp only [r']; split_ifs <;> omega
    have hdiv : (i.val * N ^ m + r') / N ^ m = i.val := by
      rw [mul_comm i.val, Nat.mul_add_div hpow, Nat.div_eq_of_lt hr', add_zero]
    have hmod : (i.val * N ^ m + r') % N ^ m = r' := by
      rw [mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    apply Prod.ext
    · exact Fin.ext hdiv
    · apply Fin.ext; dsimp only; rw [hdiv, hmod]; dsimp only [r']; split_ifs <;> omega
  right_inv n := by
    have hpow : 0 < N ^ m := pow_pos (by omega) m
    have hr : n.val % N ^ m < N ^ m := Nat.mod_lt n.val hpow
    apply Fin.ext; dsimp only
    set P := N ^ m
    set r := n.val % P
    have hback : (if Even (n.val / P) then
        (if Even (n.val / P) then r else P - 1 - r)
      else P - 1 - (if Even (n.val / P) then r else P - 1 - r)) = r := by
      split_ifs <;> omega
    rw [hback, Nat.div_add_mod']

private def coordWordEquiv {N : ℕ} (hN : 2 ≤ N) : ∀ m : ℕ, (Fin m → Fin N) ≃ Fin (N ^ m)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext fun r => Fin.elim0 r
      right_inv := fun j => Fin.ext (by
        change (0 : ℕ) = j.val; have := j.isLt; simp only [pow_zero] at this; omega) }
  | m + 1 =>
    (Fin.consEquiv (fun _ : Fin (m + 1) => Fin N)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin N)) (coordWordEquiv hN m)).trans
        (coordStepEquiv hN m))

/-- Bijection between level-`m` multi-index words and level-`m` anisotropic grid cell indices. -/
def wordEquivGridCell {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k) (m : ℕ) :
    (Fin m → MultiIdx M) ≃ (∀ k : Fin q, Fin ((M k) ^ m)) :=
  (Equiv.piComm (fun _ : Fin m => fun k : Fin q => Fin (M k))).trans
    (Equiv.piCongrRight fun k => coordWordEquiv (hM k) m)

private noncomputable def coordIterMap {N : ℕ} (hN : 2 ≤ N) :
    ∀ {m : ℕ}, (Fin m → Fin N) → ℝ → ℝ
  | 0, _, t => t
  | _ + 1, v, t => affineMap (uniformPartition N hN) (v 0) (coordIterMap hN (v ∘ Fin.succ) t)

private lemma iterMapBox_uniformAffineNet_apply {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k) :
    ∀ {m : ℕ} (w : Fin m → MultiIdx M) (x : UnitCube q) (k : Fin q),
      (iterMapBox (uniformAffineNet M hM) w x).1 k =
        coordIterMap (hM k) (fun r => w r k) (x.1 k)
  | 0, _, _, _ => rfl
  | _ + 1, w, x, k => by
    rw [iterMapBox_succ, ContractionNet.mapBox_apply, uniformAffineNet_toFun,
      iterMapBox_uniformAffineNet_apply hM (w ∘ Fin.succ) x k]
    rfl

private lemma image_linear_Icc_of_pos {a b c d : ℝ} (ha : 0 < a) :
    (fun t => a * t + b) '' Icc c d = Icc (a * c + b) (a * d + b) := by
  ext y; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(y - b) / a, ⟨?_, ?_⟩, by field_simp [ne_of_gt ha]; ring⟩
    · rw [le_div_iff₀ ha]; linarith
    · rw [div_le_iff₀ ha]; linarith

private lemma image_linear_Icc_of_neg {a b c d : ℝ} (ha : a < 0) :
    (fun t => a * t + b) '' Icc c d = Icc (a * d + b) (a * c + b) := by
  ext y; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have hna : 0 < -a := neg_pos.mpr ha
    refine ⟨(b - y) / (-a), ⟨?_, ?_⟩, by field_simp [ne_of_lt ha]; ring⟩
    · rw [le_div_iff₀ hna]; linarith
    · rw [div_le_iff₀ hna]; linarith

private lemma image_affineMap_uniform_Icc {N : ℕ} (hN : 2 ≤ N) (m : ℕ)
    (i : Fin N) (j : Fin (N ^ m)) :
    affineMap (uniformPartition N hN) i ''
        Icc ((j.val : ℝ) / ((N : ℝ) ^ m)) (((j.val : ℝ) + 1) / ((N : ℝ) ^ m)) =
      Icc (((coordStepEquiv hN m (i, j)).val : ℝ) / ((N : ℝ) ^ (m + 1)))
        ((((coordStepEquiv hN m (i, j)).val : ℝ) + 1) / ((N : ℝ) ^ (m + 1))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hNmne : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m hNne
  have hfun : affineMap (uniformPartition N hN) i = fun t =>
      affineSlope (uniformPartition N hN) i * t + affineIntercept (uniformPartition N hN) i :=
    funext (affineMap_apply _ _)
  rw [hfun, affineSlope_def, affineIntercept_def]
  simp only [uniformPartition_node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  by_cases he : Even i.val
  · simp only [he, ↓reduceIte]
    rw [show (((i.val : ℝ) + 1) / (N : ℝ) - (i.val : ℝ) / (N : ℝ)) = 1 / (N : ℝ) by ring,
      image_linear_Icc_of_pos (div_pos one_pos hNpos)]
    have hstep : ((coordStepEquiv hN m (i, j)).val : ℝ) =
        (i.val : ℝ) * (N : ℝ) ^ m + (j.val : ℝ) := by
      simp [coordStepEquiv, he]
    rw [hstep, pow_succ']; congr 1 <;> (field_simp [hNne, hNmne]; ring)
  · simp only [he, ↓reduceIte]
    rw [show ((i.val : ℝ) / (N : ℝ) - ((i.val : ℝ) + 1) / (N : ℝ)) = -(1 / (N : ℝ)) by ring,
      image_linear_Icc_of_neg (neg_lt_zero.mpr (div_pos one_pos hNpos))]
    have hsub : ((N ^ m - 1 - j.val : ℕ) : ℝ) = (N : ℝ) ^ m - 1 - (j.val : ℝ) := by
      have h1 : 1 ≤ N ^ m := Nat.one_le_pow m N (by omega)
      have h2 : j.val ≤ N ^ m - 1 := by have := j.isLt; omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hstep : ((coordStepEquiv hN m (i, j)).val : ℝ) =
        (i.val : ℝ) * (N : ℝ) ^ m + ((N : ℝ) ^ m - 1 - (j.val : ℝ)) := by
      simp [coordStepEquiv, he, hsub]
    rw [hstep, pow_succ']; congr 1 <;> (field_simp [hNne, hNmne]; ring)

private lemma image_coordIterMap_Icc {N : ℕ} (hN : 2 ≤ N) :
    ∀ {m : ℕ} (v : Fin m → Fin N),
      coordIterMap hN v '' Icc (0 : ℝ) 1 =
        Icc (((coordWordEquiv hN m v).val : ℝ) / ((N : ℝ) ^ m))
          ((((coordWordEquiv hN m v).val : ℝ) + 1) / ((N : ℝ) ^ m))
  | 0, _ => by simp [coordIterMap, coordWordEquiv]
  | m + 1, v => by
    have hcomp : coordIterMap hN v '' Icc (0 : ℝ) 1 =
        affineMap (uniformPartition N hN) (v 0) ''
          (coordIterMap hN (v ∘ Fin.succ) '' Icc (0 : ℝ) 1) := by
      rw [← Set.image_comp]; rfl
    rw [hcomp, image_coordIterMap_Icc hN (v ∘ Fin.succ),
      image_affineMap_uniform_Icc hN m (v 0) (coordWordEquiv hN m (v ∘ Fin.succ))]
    rfl

/-- On the uniform affine net, every level-`m` iterated cell equals the anisotropic grid cell
indexed by `wordEquivGridCell M hM m w`. -/
theorem iterCell_uniformAffineNet_eq_gridCell {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k)
    (m : ℕ) (w : Fin m → MultiIdx M) :
    iterCell (uniformAffineNet M hM) w = gridCell M m (wordEquivGridCell M hM m w) := by
  ext x
  rw [iterCell_def, mem_range, mem_gridCell_iff]
  constructor
  · rintro ⟨y, rfl⟩ k
    rw [iterMapBox_uniformAffineNet_apply hM w y k]
    have hmem : coordIterMap (hM k) (fun r => w r k) (y.1 k) ∈
        coordIterMap (hM k) (fun r => w r k) '' Icc (0 : ℝ) 1 := ⟨y.1 k, y.2 k, rfl⟩
    rwa [image_coordIterMap_Icc (hM k) (fun r => w r k)] at hmem
  · intro hx
    have hcoord : ∀ k : Fin q, ∃ t ∈ Icc (0 : ℝ) 1,
        coordIterMap (hM k) (fun r => w r k) t = x.1 k := fun k => by
      have hmem : x.1 k ∈ coordIterMap (hM k) (fun r => w r k) '' Icc (0 : ℝ) 1 := by
        rw [image_coordIterMap_Icc (hM k) (fun r => w r k)]; exact hx k
      exact hmem
    choose t ht01 ht_eq using hcoord
    refine ⟨UnitCube.ofFn t ht01, ?_⟩
    ext k
    rw [iterMapBox_uniformAffineNet_apply hM w _ k, UnitCube.ofFn_apply, ht_eq k]

/-! ### Scaling Function Bounds and Multinomial Expansion -/

section ScalingAPI

variable {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} {U : ContractionNet Δ}

/-- Local maximum `ᾱ_i = sup_{x ∈ D_i} |α(x)|` of the scaling function on sub-cell `i`. -/
noncomputable def alphaBar (A : AlphaFractalData U) (i : MultiIdx M) : ℝ :=
  sSup ((fun x => |A.alpha x|) '' Δ.cellBox i)

lemma alphaBar_def (A : AlphaFractalData U) (i : MultiIdx M) :
    alphaBar A i = sSup ((fun x => |A.alpha x|) '' Δ.cellBox i) := by
  rfl

/-- Global minimum `α_min = inf_{x ∈ I^q} |α(x)|` of `|α|`. -/
noncomputable def alphaMin (A : AlphaFractalData U) : ℝ :=
  sInf ((fun x => |A.alpha x|) '' Set.univ)

lemma alphaMin_def (A : AlphaFractalData U) :
    alphaMin A = sInf ((fun x => |A.alpha x|) '' Set.univ) := by
  rfl

/-- Global maximum `α_max = sup_{x ∈ I^q} |α(x)|` of `|α|`. -/
noncomputable def alphaMax (A : AlphaFractalData U) : ℝ :=
  sSup ((fun x => |A.alpha x|) '' Set.univ)

lemma alphaMax_def (A : AlphaFractalData U) :
    alphaMax A = sSup ((fun x => |A.alpha x|) '' Set.univ) := by
  rfl

/-- Sum `γ̄ = ∑_i ᾱ_i` of local scaling maxima over all sub-cells of `Δ`. -/
noncomputable def gammaBar (A : AlphaFractalData U) : ℝ :=
  ∑ i : MultiIdx M, alphaBar A i

lemma gammaBar_def (A : AlphaFractalData U) :
    gammaBar A = ∑ i : MultiIdx M, alphaBar A i := by
  rfl

private lemma bddAbove_abs_alpha_image (A : AlphaFractalData U) (S : Set (UnitCube q)) :
    BddAbove ((fun x => |A.alpha x|) '' S) :=
  ⟨‖A.alpha‖, by rintro _ ⟨x, _, rfl⟩; exact ContinuousMap.norm_coe_le_norm A.alpha x⟩

lemma alphaMin_nonneg (A : AlphaFractalData U) : 0 ≤ alphaMin A := by
  rw [alphaMin_def]
  refine le_csInf ⟨|A.alpha (UnitCube.origin q)|, UnitCube.origin q, mem_univ _, rfl⟩ ?_
  rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

lemma alphaMin_le_abs (A : AlphaFractalData U) (x : UnitCube q) : alphaMin A ≤ |A.alpha x| := by
  rw [alphaMin_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨x, mem_univ _, rfl⟩

lemma abs_le_alphaBar (A : AlphaFractalData U) {i : MultiIdx M} {x : UnitCube q}
    (hx : x ∈ Δ.cellBox i) : |A.alpha x| ≤ alphaBar A i := by
  rw [alphaBar_def]
  exact le_csSup (bddAbove_abs_alpha_image A (Δ.cellBox i)) ⟨x, hx, rfl⟩

lemma alphaMin_le_alphaBar (A : AlphaFractalData U) (i : MultiIdx M) :
    alphaMin A ≤ alphaBar A i :=
  le_trans (alphaMin_le_abs A (U.mapBox i (UnitCube.origin q)))
    (abs_le_alphaBar A (U.mapBox_mem_cellBox i (UnitCube.origin q)))

lemma alphaBar_nonneg (A : AlphaFractalData U) (i : MultiIdx M) : 0 ≤ alphaBar A i :=
  le_trans (alphaMin_nonneg A) (alphaMin_le_alphaBar A i)

lemma alphaBar_le_alphaMax (A : AlphaFractalData U) (i : MultiIdx M) :
    alphaBar A i ≤ alphaMax A := by
  rw [alphaBar_def, alphaMax_def]
  refine csSup_le ⟨|A.alpha (U.mapBox i (UnitCube.origin q))|,
      U.mapBox i (UnitCube.origin q), U.mapBox_mem_cellBox i _, rfl⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  exact le_csSup (bddAbove_abs_alpha_image A Set.univ) ⟨x, mem_univ _, rfl⟩

lemma alphaMax_eq_norm (A : AlphaFractalData U) : alphaMax A = ‖A.alpha‖ := by
  apply le_antisymm
  · rw [alphaMax_def]
    refine csSup_le ⟨|A.alpha (UnitCube.origin q)|, UnitCube.origin q, mem_univ _, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩; exact ContinuousMap.norm_coe_le_norm A.alpha x
  · have hnn : 0 ≤ alphaMax A := by
      rw [alphaMax_def]
      exact le_trans (abs_nonneg _)
        (le_csSup (bddAbove_abs_alpha_image A Set.univ) ⟨UnitCube.origin q, mem_univ _, rfl⟩)
    refine (ContinuousMap.norm_le A.alpha hnn).mpr fun x => ?_
    rw [alphaMax_def, Real.norm_eq_abs]
    exact le_csSup (bddAbove_abs_alpha_image A Set.univ) ⟨x, mem_univ _, rfl⟩

lemma alphaMax_nonneg (A : AlphaFractalData U) : 0 ≤ alphaMax A := by
  rw [alphaMax_eq_norm]; exact norm_nonneg _

lemma alphaMax_lt_one (A : AlphaFractalData U) : alphaMax A < 1 := by
  rw [alphaMax_eq_norm]; exact A.norm_alpha_lt_one

lemma gammaBar_nonneg (A : AlphaFractalData U) : 0 ≤ gammaBar A := by
  rw [gammaBar_def]; exact Finset.sum_nonneg fun i _ => alphaBar_nonneg A i

lemma prod_mul_alphaMin_le_gammaBar (A : AlphaFractalData U) :
    (∏ k : Fin q, (M k : ℝ)) * alphaMin A ≤ gammaBar A := by
  rw [gammaBar_def]
  calc (∏ k : Fin q, (M k : ℝ)) * alphaMin A
      = ∑ _i : MultiIdx M, alphaMin A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1; simp [Fintype.card_pi]
    _ ≤ ∑ i : MultiIdx M, alphaBar A i := Finset.sum_le_sum fun i _ => alphaMin_le_alphaBar A i

/-- Multinomial expansion of `(gammaBar A) ^ m` over all level-`m` words. -/
theorem remark_4_4_gammaBar_pow (A : AlphaFractalData U) (m : ℕ) :
    (gammaBar A) ^ m = ∑ w : Fin m → MultiIdx M, ∏ r : Fin m, alphaBar A (w r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, gammaBar_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => MultiIdx M) _ _ fun p => ?_
    rw [Fin.prod_univ_succ]; simp

end ScalingAPI

/-! ### Hölder Downgrade and Repaired One-Step Oscillation Bound -/

/-- On `UnitCube q` (diameter `≤ √q`), any `σ'`-Hölder function is `σ`-Hölder for `σ ≤ σ'`
with Hölder constant scaled by `q ^ ((σ' - σ) / 2)`. -/
lemma holderWith_of_le_exponent {q : ℕ} {g : UnitCube q → ℝ} {K σ σ' : ℝ≥0}
    (hσ : σ ≤ σ') (hg : HolderWith K σ' g) :
    HolderWith (K * Real.toNNReal ((q : ℝ) ^ (((σ' : ℝ) - (σ : ℝ)) / 2))) σ g := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hdpos : 0 < dist x y := dist_pos.mpr hxy
    have hdiff : (0 : ℝ) ≤ (σ' : ℝ) - (σ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hσ)
    have hpow_le : (dist x y) ^ (σ' : ℝ) ≤
        (q : ℝ) ^ (((σ' : ℝ) - (σ : ℝ)) / 2) * (dist x y) ^ (σ : ℝ) := by
      have hsplit : (dist x y) ^ (σ' : ℝ) =
          (dist x y) ^ ((σ' : ℝ) - (σ : ℝ)) * (dist x y) ^ (σ : ℝ) := by
        rw [← Real.rpow_add hdpos, sub_add_cancel]
      have hsqrt_pow : (√(q : ℝ)) ^ ((σ' : ℝ) - (σ : ℝ)) =
          (q : ℝ) ^ (((σ' : ℝ) - (σ : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
      rw [hsplit, ← hsqrt_pow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_of_lt hdpos) (UnitCube.dist_le_sqrt x y) hdiff)
        (Real.rpow_nonneg (le_of_lt hdpos) _)
    have hdist : dist (g x) (g y) ≤
        ((K * Real.toNNReal ((q : ℝ) ^ (((σ' : ℝ) - (σ : ℝ)) / 2)) : ℝ≥0) : ℝ) *
          (dist x y) ^ (σ : ℝ) := by
      calc dist (g x) (g y) ≤ (K : ℝ) * (dist x y) ^ (σ' : ℝ) := hg.dist_le x y
        _ ≤ (K : ℝ) * ((q : ℝ) ^ (((σ' : ℝ) - (σ : ℝ)) / 2) * (dist x y) ^ (σ : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (NNReal.coe_nonneg K)
        _ = _ := by
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg q) _),
              mul_assoc]
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_pos hdpos,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hdist

private lemma dist_le_of_mem_iterCell {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    {m : ℕ} {w : Fin m → MultiIdx M} {x y : UnitCube q}
    (hx : x ∈ iterCell (uniformAffineNet M hM) w)
    (hy : y ∈ iterCell (uniformAffineNet M hM) w) :
    dist x y ≤ √(q : ℝ) / (M_min : ℝ) ^ m := by
  rw [iterCell_uniformAffineNet_eq_gridCell M hM m w, mem_gridCell_iff] at hx hy
  have hMmin_pos : (0 : ℝ) < (M_min : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (show 0 < M_min by omega)) m
  rw [UnitCube.dist_eq]
  have hsq : ∑ k : Fin q, (x.1 k - y.1 k) ^ 2 ≤ (q : ℝ) * (1 / (M_min : ℝ) ^ m) ^ 2 := by
    calc ∑ k : Fin q, (x.1 k - y.1 k) ^ 2
        ≤ ∑ _k : Fin q, (1 / (M_min : ℝ) ^ m) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdiff : ((((wordEquivGridCell M hM m w k).val : ℝ) + 1) / (M k : ℝ) ^ m) -
              (((wordEquivGridCell M hM m w k).val : ℝ) / (M k : ℝ) ^ m) =
              1 / (M k : ℝ) ^ m := by ring
          have hinv : 1 / (M k : ℝ) ^ m ≤ 1 / (M_min : ℝ) ^ m := by
            rw [one_div, one_div]
            exact inv_anti₀ hMmin_pos
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hM_ge k) m)
          have habs : |x.1 k - y.1 k| ≤ 1 / (M_min : ℝ) ^ m :=
            abs_le.mpr ⟨by linarith [(hx k).1, (hy k).2, hdiff, hinv],
              by linarith [(hx k).2, (hy k).1, hdiff, hinv]⟩
          nlinarith [sq_abs (x.1 k - y.1 k), abs_nonneg (x.1 k - y.1 k),
            div_nonneg zero_le_one (le_of_lt hMmin_pos)]
      _ = (q : ℝ) * (1 / (M_min : ℝ) ^ m) ^ 2 := by simp
  calc √(∑ k : Fin q, (x.1 k - y.1 k) ^ 2)
      ≤ √((q : ℝ) * (1 / (M_min : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(q : ℝ) * (1 / (M_min : ℝ) ^ m) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg q),
          Real.sqrt_sq (div_nonneg zero_le_one (le_of_lt hMmin_pos))]
    _ = √(q : ℝ) / (M_min : ℝ) ^ m := by ring

private lemma rpow_sqrt_div_pow {q M_min m : ℕ} (hMmin : 2 ≤ M_min) (σ : ℝ≥0) :
    (√(q : ℝ) / (M_min : ℝ) ^ m) ^ (σ : ℝ) =
      (q : ℝ) ^ ((σ : ℝ) / 2) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) := by
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  rw [Real.div_rpow (Real.sqrt_nonneg _) (pow_nonneg (le_of_lt hMpos) m),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg q),
    ← Real.rpow_natCast (M_min : ℝ) m, ← Real.rpow_mul (le_of_lt hMpos)]
  congr 1; congr 1; ring

/-- Repaired one-step oscillation bound for the vertical map `A.alphaH i` restricted to the graph
of `A.alphaFractal` over `iterCell (uniformAffineNet M hM) w`. -/
theorem lemma_4_6_osc_step {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    {m : ℕ} (i : MultiIdx M) (w : Fin m → MultiIdx M) :
    let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
    oscillation (fun x => A.alphaH i (x, A.alphaFractal x))
        (iterCell (uniformAffineNet M hM) w) ≤
      alphaBar A i * oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) +
        (K_star / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
          alphaBar A i * (K_s : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ))) *
        (q : ℝ) ^ ((σ : ℝ) / 2) := by
  intro K_star
  let U := uniformAffineNet M hM
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  have hKstar_nn : 0 ≤ K_star := by
    have := norm_nonneg A.alphaFractal; have := norm_nonneg A.s; positivity
  have hRHS_nn : 0 ≤ alphaBar A i * oscillation A.alphaFractal (iterCell U w) +
      (K_star / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
        alphaBar A i * (K_s : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ))) *
      (q : ℝ) ^ ((σ : ℝ) / 2) := by
    have := alphaBar_nonneg A i; have := oscillation_nonneg A.alphaFractal (iterCell U w)
    have : 0 ≤ (q : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have := Real.rpow_pos_of_pos hMpos (((m + 1 : ℕ) : ℝ) * (σ : ℝ))
    have := Real.rpow_pos_of_pos hMpos ((m : ℝ) * (σ : ℝ))
    positivity
  refine oscillation_le hRHS_nn fun x hx y hy => ?_
  let ux := U.mapBox i x
  let uy := U.mapBox i y
  have hαx : |A.alpha ux| ≤ alphaBar A i := abs_le_alphaBar A (U.mapBox_mem_cellBox i x)
  have hsplit : A.alphaH i (x, A.alphaFractal x) - A.alphaH i (y, A.alphaFractal y) =
      A.alpha ux * (A.alphaFractal x - A.alphaFractal y) +
      A.alpha ux * (A.s y - A.s x) +
      (A.alphaFractal y - A.s y) * (A.alpha ux - A.alpha uy) +
      (A.f ux - A.f uy) := by
    rw [A.alphaH_apply, A.alphaH_apply]; ring
  rw [hsplit]
  have htri : |A.alpha ux * (A.alphaFractal x - A.alphaFractal y) +
        A.alpha ux * (A.s y - A.s x) +
        (A.alphaFractal y - A.s y) * (A.alpha ux - A.alpha uy) +
        (A.f ux - A.f uy)| ≤
      |A.alpha ux| * |A.alphaFractal x - A.alphaFractal y| +
      |A.alpha ux| * |A.s x - A.s y| +
      |A.alphaFractal y - A.s y| * |A.alpha ux - A.alpha uy| +
      |A.f ux - A.f uy| := by
    have h1 := abs_add_le (A.alpha ux * (A.alphaFractal x - A.alphaFractal y) +
        A.alpha ux * (A.s y - A.s x) +
        (A.alphaFractal y - A.s y) * (A.alpha ux - A.alpha uy)) (A.f ux - A.f uy)
    have h2 := abs_add_le (A.alpha ux * (A.alphaFractal x - A.alphaFractal y) +
        A.alpha ux * (A.s y - A.s x)) ((A.alphaFractal y - A.s y) * (A.alpha ux - A.alpha uy))
    have h3 := abs_add_le (A.alpha ux * (A.alphaFractal x - A.alphaFractal y))
        (A.alpha ux * (A.s y - A.s x))
    rw [abs_mul] at h2
    rw [abs_mul, abs_mul, abs_sub_comm (A.s y) (A.s x)] at h3
    linarith
  have ht1 : |A.alpha ux| * |A.alphaFractal x - A.alphaFractal y| ≤
      alphaBar A i * oscillation A.alphaFractal (iterCell U w) :=
    mul_le_mul hαx
      (abs_sub_le_oscillation (bddAbove_oscillation_set_of_continuous A.alphaFractal.continuous _)
        hx hy)
      (abs_nonneg _) (alphaBar_nonneg A i)
  have hd_xy : (dist x y) ^ (σ : ℝ) ≤
      (q : ℝ) ^ ((σ : ℝ) / 2) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) := by
    rw [← rpow_sqrt_div_pow hMmin σ]
    exact Real.rpow_le_rpow dist_nonneg (dist_le_of_mem_iterCell hM hMmin hM_ge hx hy)
      (NNReal.coe_nonneg σ)
  have hd_uxuy : (dist ux uy) ^ (σ : ℝ) ≤
      (q : ℝ) ^ ((σ : ℝ) / 2) / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) := by
    rw [← rpow_sqrt_div_pow hMmin σ]
    exact Real.rpow_le_rpow dist_nonneg
      (dist_le_of_mem_iterCell hM hMmin hM_ge
        (by rw [iterCell_cons]; exact ⟨x, hx, rfl⟩)
        (by rw [iterCell_cons]; exact ⟨y, hy, rfl⟩))
      (NNReal.coe_nonneg σ)
  have ht2 : |A.alpha ux| * |A.s x - A.s y| ≤
      alphaBar A i * (K_s : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) * (q : ℝ) ^ ((σ : ℝ) / 2) := by
    have hsy : |A.s x - A.s y| ≤ (K_s : ℝ) * (dist x y) ^ (σ : ℝ) := by
      simpa only [Real.dist_eq] using hs.dist_le x y
    calc |A.alpha ux| * |A.s x - A.s y|
        ≤ alphaBar A i * ((K_s : ℝ) * (dist x y) ^ (σ : ℝ)) :=
          mul_le_mul hαx hsy (abs_nonneg _) (alphaBar_nonneg A i)
      _ ≤ alphaBar A i * ((K_s : ℝ) *
            ((q : ℝ) ^ ((σ : ℝ) / 2) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd_xy (NNReal.coe_nonneg K_s)) (alphaBar_nonneg A i)
      _ = _ := by ring
  have ht34 : |A.alphaFractal y - A.s y| * |A.alpha ux - A.alpha uy| + |A.f ux - A.f uy| ≤
      K_star / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) * (q : ℝ) ^ ((σ : ℝ) / 2) := by
    have hnorm_y : |A.alphaFractal y - A.s y| ≤ ‖A.alphaFractal‖ + ‖A.s‖ :=
      le_trans (abs_sub _ _)
        (add_le_add (ContinuousMap.norm_coe_le_norm A.alphaFractal y)
          (ContinuousMap.norm_coe_le_norm A.s y))
    have hαu : |A.alpha ux - A.alpha uy| ≤ (K_α : ℝ) * (dist ux uy) ^ (σ : ℝ) := by
      simpa only [Real.dist_eq] using hα.dist_le ux uy
    have hfu : |A.f ux - A.f uy| ≤ (K_f : ℝ) * (dist ux uy) ^ (σ : ℝ) := by
      simpa only [Real.dist_eq] using hf.dist_le ux uy
    have hmul3 := mul_le_mul hnorm_y hαu (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc |A.alphaFractal y - A.s y| * |A.alpha ux - A.alpha uy| + |A.f ux - A.f uy|
        ≤ K_star * (dist ux uy) ^ (σ : ℝ) := by simp only [K_star]; linarith
      _ ≤ K_star * ((q : ℝ) ^ ((σ : ℝ) / 2) / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ))) :=
          mul_le_mul_of_nonneg_left hd_uxuy hKstar_nn
      _ = _ := by ring
  linarith

/-- Corollary of `lemma_4_6_osc_step` when `f`, `α`, and `s` have possibly distinct Hölder
exponents `σ₁, σ₂, σ₃ ≥ σ`, incorporating the exact diameter scaling factors `q ^ ((σ_k - σ)/2)`. -/
theorem lemma_4_6_osc_step_multi_exponent {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ₁ σ₂ σ₃ σ : ℝ≥0}
    (hσ₁ : σ ≤ σ₁) (hσ₂ : σ ≤ σ₂) (hσ₃ : σ ≤ σ₃)
    (hf : HolderWith K_f σ₁ A.f) (hα : HolderWith K_α σ₂ A.alpha) (hs : HolderWith K_s σ₃ A.s)
    {m : ℕ} (i : MultiIdx M) (w : Fin m → MultiIdx M) :
    let K_f' := K_f * Real.toNNReal ((q : ℝ) ^ (((σ₁ : ℝ) - (σ : ℝ)) / 2))
    let K_α' := K_α * Real.toNNReal ((q : ℝ) ^ (((σ₂ : ℝ) - (σ : ℝ)) / 2))
    let K_s' := K_s * Real.toNNReal ((q : ℝ) ^ (((σ₃ : ℝ) - (σ : ℝ)) / 2))
    let K_star' := (K_α' : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f' : ℝ)
    oscillation (fun x => A.alphaH i (x, A.alphaFractal x))
        (iterCell (uniformAffineNet M hM) w) ≤
      alphaBar A i * oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) +
        (K_star' / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
          alphaBar A i * (K_s' : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ))) *
        (q : ℝ) ^ ((σ : ℝ) / 2) :=
  lemma_4_6_osc_step hM hMmin hM_ge A
    (holderWith_of_le_exponent hσ₁ hf)
    (holderWith_of_le_exponent hσ₂ hα)
    (holderWith_of_le_exponent hσ₃ hs) i w

/-- One-step recursion relating the oscillation of `A.alphaFractal` on `iterCell U (Fin.cons i w)`
to the oscillation of the vertical map `A.alphaH i` over `iterCell U w`. -/
lemma osc_alphaFractal_iterCell_cons_le {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (A : AlphaFractalData U) {m : ℕ}
    (i : MultiIdx M) (w : Fin m → MultiIdx M) :
    oscillation A.alphaFractal (iterCell U (Fin.cons i w)) ≤
      oscillation (fun x => A.alphaH i (x, A.alphaFractal x)) (iterCell U w) := by
  have hcont : Continuous (fun x => A.alphaH i (x, A.alphaFractal x)) := by
    have hfun : (fun x => A.alphaH i (x, A.alphaFractal x)) =
        (A.toMultivariateFIFData.F i) ∘ fun x => (x, A.alphaFractal x) :=
      funext fun x => (A.toMultivariateFIFData_F i (x, A.alphaFractal x)).symm
    rw [hfun]
    exact (A.toMultivariateFIFData.continuous_F i).comp
      (continuous_id.prodMk A.alphaFractal.continuous)
  refine oscillation_le (oscillation_nonneg _ _) fun x' hx' y' hy' => ?_
  rw [iterCell_cons] at hx' hy'
  obtain ⟨x, hx, rfl⟩ := hx'
  obtain ⟨y, hy, rfl⟩ := hy'
  rw [A.alphaFractal_mapBox i x, A.alphaFractal_mapBox i y,
    ← A.alphaH_apply i x (A.alphaFractal x), ← A.alphaH_apply i y (A.alphaFractal y)]
  exact abs_sub_le_oscillation (bddAbove_oscillation_set_of_continuous hcont _) hx hy

/-! ### Iterated Oscillation Expansion and Regime Bounds -/

/-- Iterated `m`-step oscillation bound for `A.alphaFractal` on
`iterCell (uniformAffineNet M hM) w`. -/
theorem osc_alphaFractal_iterCell_le {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    {m : ℕ} (w : Fin m → MultiIdx M) :
    let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
    oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
      (∏ r : Fin m, alphaBar A (w r)) * oscillation A.alphaFractal Set.univ +
      (q : ℝ) ^ ((σ : ℝ) / 2) * K_star *
        ∑ r : Fin m, (∏ j : Fin r.val, alphaBar A (w ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
          (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ)) +
      (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ) *
        ∑ r : Fin m,
          (∏ j : Fin (r.val + 1), alphaBar A (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
            (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) := by
  intro K_star
  induction m with
  | zero => simp [iterCell_zero]
  | succ m ih =>
    let w' : Fin m → MultiIdx M := w ∘ Fin.succ
    have hw_cons : w = Fin.cons (w 0) w' :=
      funext fun r => Fin.cases (by simp) (fun _ => by simp [w']) r
    have hstep1 : oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
        oscillation (fun x => A.alphaH (w 0) (x, A.alphaFractal x))
          (iterCell (uniformAffineNet M hM) w') := by
      conv_lhs => rw [hw_cons]
      exact osc_alphaFractal_iterCell_cons_le A (w 0) w'
    have hstep2 := lemma_4_6_osc_step hM hMmin hM_ge A hf hα hs (w 0) w'
    have hmul_ih := mul_le_mul_of_nonneg_left (ih w') (alphaBar_nonneg A (w 0))
    have hprod_succ : alphaBar A (w 0) * (∏ r : Fin m, alphaBar A (w' r)) =
        ∏ r : Fin (m + 1), alphaBar A (w r) := by rw [Fin.prod_univ_succ]; rfl
    have hsum1 :
        1 / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
          alphaBar A (w 0) *
            ∑ r : Fin m, (∏ j : Fin r.val, alphaBar A (w' ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
              (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ)) =
        ∑ r : Fin (m + 1), (∏ j : Fin r.val, alphaBar A (w ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
          (M_min : ℝ) ^ (((m + 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) := by
      rw [Fin.sum_univ_succ]
      have h0 : (∏ j : Fin (0 : Fin (m + 1)).val,
          alphaBar A (w ⟨j.val, lt_trans j.isLt (0 : Fin (m + 1)).isLt⟩)) /
          (M_min : ℝ) ^ (((m + 1 - (0 : Fin (m + 1)).val : ℕ) : ℝ) * (σ : ℝ)) =
          1 / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) := by
        change (∏ j : Fin 0, _) / _ = _; simp
      rw [h0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_div_assoc]
      congr 1
      · change alphaBar A (w 0) * (∏ j : Fin r.val, alphaBar A (w' ⟨j.val, _⟩)) =
            ∏ j : Fin (r.val + 1), alphaBar A (w ⟨j.val, _⟩)
        rw [Fin.prod_univ_succ]; rfl
      · congr 2; congr 1
        exact_mod_cast (show m - r.val = m + 1 - r.succ.val by simp [Fin.val_succ])
    have hsum2 :
        alphaBar A (w 0) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) +
          alphaBar A (w 0) *
            ∑ r : Fin m,
              (∏ j : Fin (r.val + 1),
                  alphaBar A (w' ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
                (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) =
        ∑ r : Fin (m + 1),
          (∏ j : Fin (r.val + 1), alphaBar A (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
            (M_min : ℝ) ^ (((m + 1 - 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) := by
      rw [Fin.sum_univ_succ]
      have h0 : (∏ j : Fin ((0 : Fin (m + 1)).val + 1),
          alphaBar A (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (0 : Fin (m + 1)).isLt⟩)) /
          (M_min : ℝ) ^ (((m + 1 - 1 - (0 : Fin (m + 1)).val : ℕ) : ℝ) * (σ : ℝ)) =
          alphaBar A (w 0) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) := by
        change (∏ j : Fin 1, alphaBar A (w ⟨j.val, _⟩)) / _ = _
        rw [Fin.prod_univ_one]; simp
      rw [h0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_div_assoc]
      congr 1
      · change alphaBar A (w 0) * (∏ j : Fin (r.val + 1), alphaBar A (w' ⟨j.val, _⟩)) =
            ∏ j : Fin (r.val + 1 + 1), alphaBar A (w ⟨j.val, _⟩)
        symm; rw [Fin.prod_univ_succ]; rfl
      · congr 2; congr 1
        exact_mod_cast (show m - 1 - r.val = m + 1 - 1 - r.succ.val by simp [Fin.val_succ]; omega)
    calc oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w)
        ≤ alphaBar A (w 0) * oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w') +
            (K_star / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
              alphaBar A (w 0) * (K_s : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ))) *
            (q : ℝ) ^ ((σ : ℝ) / 2) := le_trans hstep1 hstep2
      _ ≤ alphaBar A (w 0) * (
              (∏ r : Fin m, alphaBar A (w' r)) * oscillation A.alphaFractal Set.univ +
              (q : ℝ) ^ ((σ : ℝ) / 2) * K_star *
                ∑ r : Fin m, (∏ j : Fin r.val, alphaBar A (w' ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
                  (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ)) +
              (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ) *
                ∑ r : Fin m,
                  (∏ j : Fin (r.val + 1),
                      alphaBar A (w' ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
                    (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ))) +
            (K_star / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
              alphaBar A (w 0) * (K_s : ℝ) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ))) *
            (q : ℝ) ^ ((σ : ℝ) / 2) := by linarith
      _ = (∏ r : Fin (m + 1), alphaBar A (w r)) * oscillation A.alphaFractal Set.univ +
            (q : ℝ) ^ ((σ : ℝ) / 2) * K_star *
              (1 / (M_min : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (σ : ℝ)) +
                alphaBar A (w 0) *
                  ∑ r : Fin m,
                    (∏ j : Fin r.val, alphaBar A (w' ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
                      (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ))) +
            (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ) *
              (alphaBar A (w 0) / (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) +
                alphaBar A (w 0) *
                  ∑ r : Fin m,
                    (∏ j : Fin (r.val + 1),
                        alphaBar A (w' ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
                      (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ))) := by
            rw [← hprod_succ]; ring
      _ = _ := by rw [hsum1, hsum2]

private lemma fin_sum_pow_rev_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ r : Fin m, ρ ^ (m - 1 - r.val) ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrev : ∑ r : Fin m, ρ ^ (m - 1 - r.val) = ∑ r : Fin m, ρ ^ r.val := by
    refine Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_bijective) _ _ fun r => ?_
    simp only [Equiv.ofBijective_apply, Fin.val_rev]; congr 1; omega
  rw [hrev]
  have hbound : ∀ n : ℕ, ∑ r : Fin n, ρ ^ r.val ≤ (1 - ρ ^ n) / (1 - ρ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have heq : (1 - ρ ^ n) / (1 - ρ) + ρ ^ n = (1 - ρ ^ (n + 1)) / (1 - ρ) := by
        field_simp [ne_of_gt h1ρ]; ring
      linarith
  exact le_trans (hbound m) (div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 m]) h1ρ.le)

private lemma rpow_mul_nat_eq_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (σ : ℝ) :
    a ^ ((k : ℝ) * σ) = (a ^ σ) ^ k := by
  rw [mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

private lemma prod_split_fin {m : ℕ} (f : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    ∏ r : Fin m, f r =
      (∏ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) *
      (∏ j : Fin (m - k), f ⟨k + j.val, by omega⟩) := by
  have hcast : ∀ (n : ℕ) (hn : n = m),
      ∏ r : Fin m, f r = ∏ r : Fin n, f ⟨r.val, hn ▸ r.isLt⟩ := by rintro n rfl; rfl
  rw [hcast (k + (m - k)) (Nat.add_sub_of_le hk), Fin.prod_univ_add]
  congr 1

private lemma combine_geom_regime {m : ℕ} {x P_w osc c₁ c₂ ρ : ℝ}
    {s₁ s₂ : Fin m → ℝ} (hP : 0 ≤ P_w) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hexp : x ≤ P_w * osc + c₁ * ∑ r : Fin m, s₁ r + c₂ * ∑ r : Fin m, s₂ r)
    (hs₁ : ∀ r : Fin m, s₁ r ≤ P_w * ρ * ρ ^ (m - 1 - r.val))
    (hs₂ : ∀ r : Fin m, s₂ r ≤ P_w * ρ ^ (m - 1 - r.val)) :
    x ≤ (osc + (c₁ * ρ + c₂) / (1 - ρ)) * P_w := by
  have h1 : ∑ r : Fin m, s₁ r ≤ P_w * ρ * (1 / (1 - ρ)) :=
    le_trans (Finset.sum_le_sum fun r _ => hs₁ r) (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (fin_sum_pow_rev_le hρ0.le hρ1 m) (mul_nonneg hP hρ0.le))
  have h2 : ∑ r : Fin m, s₂ r ≤ P_w * (1 / (1 - ρ)) :=
    le_trans (Finset.sum_le_sum fun r _ => hs₂ r) (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (fin_sum_pow_rev_le hρ0.le hρ1 m) hP)
  have hm1 := mul_le_mul_of_nonneg_left h1 hc₁
  have hm2 := mul_le_mul_of_nonneg_left h2 hc₂
  calc x ≤ P_w * osc + c₁ * (P_w * ρ * (1 / (1 - ρ))) + c₂ * (P_w * (1 / (1 - ρ))) := by linarith
    _ = (osc + (c₁ * ρ + c₂) / (1 - ρ)) * P_w := by ring

/-- Regime (a): when `1 / M_min^σ < α_min`, cell oscillations are bounded by a constant multiple
of `∏_r ᾱ_{w r}`. -/
theorem osc_alphaFractal_iterCell_bound_min {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmin : 1 / (M_min : ℝ) ^ (σ : ℝ) < alphaMin A) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ {m : ℕ} (w : Fin m → MultiIdx M),
      oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
        K₁ * ∏ r : Fin m, alphaBar A (w r) := by
  let μ : ℝ := (M_min : ℝ) ^ (σ : ℝ)
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  have hμpos : 0 < μ := Real.rpow_pos_of_pos hMpos _
  have hamin_pos : 0 < alphaMin A := lt_trans (div_pos one_pos hμpos) hmin
  let ρ : ℝ := 1 / (alphaMin A * μ)
  have hρpos : 0 < ρ := div_pos one_pos (mul_pos hamin_pos hμpos)
  have hρlt1 : ρ < 1 := (div_lt_one (mul_pos hamin_pos hμpos)).mpr ((div_lt_iff₀ hμpos).mp hmin)
  let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
  have hKstar_nn : 0 ≤ K_star := by
    have := norm_nonneg A.alphaFractal; have := norm_nonneg A.s; positivity
  have hqnn : 0 ≤ (q : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  let K₁ : ℝ := oscillation A.alphaFractal Set.univ +
    ((q : ℝ) ^ ((σ : ℝ) / 2) * K_star * ρ + (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ)) / (1 - ρ)
  have hK₁_nn : 0 ≤ K₁ := by
    have := oscillation_nonneg A.alphaFractal Set.univ; have := sub_pos.mpr hρlt1; positivity
  refine ⟨K₁, hK₁_nn, fun {m} w => ?_⟩
  let P_w := ∏ r : Fin m, alphaBar A (w r)
  have hPw_nn : 0 ≤ P_w := Finset.prod_nonneg fun r _ => alphaBar_nonneg A (w r)
  have hpre_div : ∀ (k : ℕ) (hk : k ≤ m),
      (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) / μ ^ (m - k) ≤
        P_w * ρ ^ (m - k) := fun k hk => by
    have hsplit := prod_split_fin (fun j => alphaBar A (w j)) k hk
    have hsuf : (alphaMin A) ^ (m - k) ≤
        ∏ j : Fin (m - k), alphaBar A (w ⟨k + j.val, by omega⟩) := by
      have hconst : (alphaMin A) ^ (m - k) = ∏ _j : Fin (m - k), alphaMin A := by simp
      rw [hconst]
      exact Finset.prod_le_prod₀ (fun _ _ => hamin_pos.le) (fun _ _ => alphaMin_le_alphaBar A _)
    have hpre_nn : 0 ≤ ∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) :=
      Finset.prod_nonneg fun _ _ => alphaBar_nonneg A _
    have hle_Pw : (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) *
        (alphaMin A) ^ (m - k) ≤ P_w :=
      le_trans (mul_le_mul_of_nonneg_left hsuf hpre_nn) hsplit.symm.le
    have hden_pos : 0 < (alphaMin A) ^ (m - k) * μ ^ (m - k) :=
      mul_pos (pow_pos hamin_pos _) (pow_pos hμpos _)
    have hstep : (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) / μ ^ (m - k) ≤
        P_w / ((alphaMin A) ^ (m - k) * μ ^ (m - k)) := by
      rw [div_le_div_iff₀ (pow_pos hμpos _) hden_pos]
      have h1 : (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) *
          ((alphaMin A) ^ (m - k) * μ ^ (m - k)) =
          ((∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) *
            (alphaMin A) ^ (m - k)) * μ ^ (m - k) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hle_Pw (pow_pos hμpos _).le
    refine le_trans hstep (le_of_eq ?_)
    rw [← mul_pow, div_eq_mul_inv, ← inv_pow, show (alphaMin A * μ)⁻¹ = ρ by simp [ρ, one_div]]
  exact combine_geom_regime hPw_nn (mul_nonneg hqnn hKstar_nn)
    (mul_nonneg hqnn (NNReal.coe_nonneg K_s)) hρpos hρlt1
    (osc_alphaFractal_iterCell_le hM hMmin hM_ge A hf hα hs w)
    (fun r => by
      rw [rpow_mul_nat_eq_pow hMpos.le]
      refine le_trans (hpre_div r.val r.isLt.le) (le_of_eq ?_)
      rw [show m - r.val = (m - 1 - r.val) + 1 by omega, pow_succ']; ring)
    (fun r => by
      rw [rpow_mul_nat_eq_pow hMpos.le, show m - 1 - r.val = m - (r.val + 1) by omega]
      exact hpre_div (r.val + 1) r.isLt)

/-- Regime (b): when `1 / M_min^σ < α_max`, cell oscillations are bounded by `K₂ * α_max ^ m`. -/
theorem osc_alphaFractal_iterCell_bound_max {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmax : 1 / (M_min : ℝ) ^ (σ : ℝ) < alphaMax A) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ {m : ℕ} (w : Fin m → MultiIdx M),
      oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
        K₂ * (alphaMax A) ^ m := by
  let μ : ℝ := (M_min : ℝ) ^ (σ : ℝ)
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  have hμpos : 0 < μ := Real.rpow_pos_of_pos hMpos _
  have hamax_pos : 0 < alphaMax A := lt_trans (div_pos one_pos hμpos) hmax
  let ρ : ℝ := 1 / (alphaMax A * μ)
  have hρpos : 0 < ρ := div_pos one_pos (mul_pos hamax_pos hμpos)
  have hρlt1 : ρ < 1 := (div_lt_one (mul_pos hamax_pos hμpos)).mpr ((div_lt_iff₀ hμpos).mp hmax)
  let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
  have hKstar_nn : 0 ≤ K_star := by
    have := norm_nonneg A.alphaFractal; have := norm_nonneg A.s; positivity
  have hqnn : 0 ≤ (q : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  let K₂ : ℝ := oscillation A.alphaFractal Set.univ +
    ((q : ℝ) ^ ((σ : ℝ) / 2) * K_star * ρ + (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ)) / (1 - ρ)
  have hK₂_nn : 0 ≤ K₂ := by
    have := oscillation_nonneg A.alphaFractal Set.univ; have := sub_pos.mpr hρlt1; positivity
  refine ⟨K₂, hK₂_nn, fun {m} w => ?_⟩
  have hprod_le : ∏ r : Fin m, alphaBar A (w r) ≤ (alphaMax A) ^ m := by
    calc ∏ r : Fin m, alphaBar A (w r)
        ≤ ∏ _r : Fin m, alphaMax A :=
          Finset.prod_le_prod₀ (fun r _ => alphaBar_nonneg A (w r))
            (fun r _ => alphaBar_le_alphaMax A (w r))
      _ = (alphaMax A) ^ m := by simp
  have hpre_div : ∀ (k : ℕ) (hk : k ≤ m),
      (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) / μ ^ (m - k) ≤
        (alphaMax A) ^ m * ρ ^ (m - k) := fun k hk => by
    have hpre : ∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ≤
        (alphaMax A) ^ k := by
      calc _ ≤ ∏ _j : Fin k, alphaMax A :=
            Finset.prod_le_prod₀ (fun _ _ => alphaBar_nonneg A _)
              (fun _ _ => alphaBar_le_alphaMax A _)
        _ = (alphaMax A) ^ k := by simp
    refine le_trans (div_le_div_of_nonneg_right hpre (pow_pos hμpos _).le) (le_of_eq ?_)
    have hpow_m : (alphaMax A) ^ m = (alphaMax A) ^ k * (alphaMax A) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow_m, show ρ = (alphaMax A * μ)⁻¹ by simp [ρ, one_div],
      mul_inv, mul_pow, inv_pow, inv_pow]
    field_simp [ne_of_gt hamax_pos, ne_of_gt hμpos]
  have hexp0 := osc_alphaFractal_iterCell_le hM hMmin hM_ge A hf hα hs w
  have hm0 := mul_le_mul_of_nonneg_right hprod_le (oscillation_nonneg A.alphaFractal Set.univ)
  have hexp : oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
      (alphaMax A) ^ m * oscillation A.alphaFractal Set.univ +
      (q : ℝ) ^ ((σ : ℝ) / 2) * K_star *
        ∑ r : Fin m, (∏ j : Fin r.val, alphaBar A (w ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
          (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ)) +
      (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ) *
        ∑ r : Fin m,
          (∏ j : Fin (r.val + 1), alphaBar A (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
            (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) := by
    linarith
  exact combine_geom_regime (pow_nonneg hamax_pos.le m) (mul_nonneg hqnn hKstar_nn)
    (mul_nonneg hqnn (NNReal.coe_nonneg K_s)) hρpos hρlt1 hexp
    (fun r => by
      rw [rpow_mul_nat_eq_pow hMpos.le]
      refine le_trans (hpre_div r.val r.isLt.le) (le_of_eq ?_)
      rw [show m - r.val = (m - 1 - r.val) + 1 by omega, pow_succ']; ring)
    (fun r => by
      rw [rpow_mul_nat_eq_pow hMpos.le, show m - 1 - r.val = m - (r.val + 1) by omega]
      exact hpre_div (r.val + 1) r.isLt)

/-- Regime (c): when `α_max ≤ 1 / M_min^σ`, cell oscillations decay as
`(C + B * m) / M_min ^ (m * σ)`. -/
theorem osc_alphaFractal_iterCell_bound_le {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k : Fin q, M_min ≤ M k)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hle : alphaMax A ≤ 1 / (M_min : ℝ) ^ (σ : ℝ)) {m : ℕ} (w : Fin m → MultiIdx M) :
    let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
    oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w) ≤
      (oscillation A.alphaFractal Set.univ +
        (m : ℝ) * (q : ℝ) ^ ((σ : ℝ) / 2) * (K_star + (K_s : ℝ))) /
        (M_min : ℝ) ^ ((m : ℝ) * (σ : ℝ)) := by
  intro K_star
  let μ : ℝ := (M_min : ℝ) ^ (σ : ℝ)
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  have hμpos : 0 < μ := Real.rpow_pos_of_pos hMpos _
  have hbar_le : ∀ i : MultiIdx M, alphaBar A i ≤ 1 / μ := fun i =>
    le_trans (alphaBar_le_alphaMax A i) hle
  have hpre_div : ∀ (k : ℕ) (hk : k ≤ m),
      (∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)) / μ ^ (m - k) ≤
        1 / μ ^ m := fun k hk => by
    have hpre : ∏ j : Fin k, alphaBar A (w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ≤
        (1 / μ) ^ k := by
      calc _ ≤ ∏ _j : Fin k, (1 / μ) :=
            Finset.prod_le_prod₀ (fun _ _ => alphaBar_nonneg A _) (fun _ _ => hbar_le _)
        _ = (1 / μ) ^ k := by simp
    refine le_trans (div_le_div_of_nonneg_right hpre (pow_pos hμpos _).le) (le_of_eq ?_)
    rw [one_div_pow, div_div, ← pow_add, Nat.add_sub_of_le hk]
  have hprod_le : ∏ r : Fin m, alphaBar A (w r) ≤ 1 / μ ^ m := by
    calc ∏ r : Fin m, alphaBar A (w r)
        ≤ ∏ _r : Fin m, (1 / μ) :=
          Finset.prod_le_prod₀ (fun r _ => alphaBar_nonneg A (w r)) (fun r _ => hbar_le (w r))
      _ = 1 / μ ^ m := by simp
  have hsum1 : ∑ r : Fin m,
      (∏ j : Fin r.val, alphaBar A (w ⟨j.val, lt_trans j.isLt r.isLt⟩)) /
        (M_min : ℝ) ^ (((m - r.val : ℕ) : ℝ) * (σ : ℝ)) ≤ (m : ℝ) / μ ^ m := by
    calc ∑ r : Fin m, _
        ≤ ∑ _r : Fin m, (1 / μ ^ m) := Finset.sum_le_sum fun r _ => by
          rw [rpow_mul_nat_eq_pow hMpos.le]; exact hpre_div r.val r.isLt.le
      _ = (m : ℝ) / μ ^ m := by simp [div_eq_mul_inv]
  have hsum2 : ∑ r : Fin m,
      (∏ j : Fin (r.val + 1), alphaBar A (w ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩)) /
        (M_min : ℝ) ^ (((m - 1 - r.val : ℕ) : ℝ) * (σ : ℝ)) ≤ (m : ℝ) / μ ^ m := by
    calc ∑ r : Fin m, _
        ≤ ∑ _r : Fin m, (1 / μ ^ m) := Finset.sum_le_sum fun r _ => by
          rw [rpow_mul_nat_eq_pow hMpos.le, show m - 1 - r.val = m - (r.val + 1) by omega]
          exact hpre_div (r.val + 1) r.isLt
      _ = (m : ℝ) / μ ^ m := by simp [div_eq_mul_inv]
  have hKstar_nn : 0 ≤ K_star := by
    have := norm_nonneg A.alphaFractal; have := norm_nonneg A.s; positivity
  have hqnn : 0 ≤ (q : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hexp := osc_alphaFractal_iterCell_le hM hMmin hM_ge A hf hα hs w
  have hm0 := mul_le_mul_of_nonneg_right hprod_le (oscillation_nonneg A.alphaFractal Set.univ)
  have hm1 := mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hqnn hKstar_nn)
  have hm2 := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hqnn (NNReal.coe_nonneg K_s))
  rw [rpow_mul_nat_eq_pow hMpos.le]
  calc oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w)
      ≤ (1 / μ ^ m) * oscillation A.alphaFractal Set.univ +
          (q : ℝ) ^ ((σ : ℝ) / 2) * K_star * ((m : ℝ) / μ ^ m) +
          (q : ℝ) ^ ((σ : ℝ) / 2) * (K_s : ℝ) * ((m : ℝ) / μ ^ m) := by linarith
    _ = (oscillation A.alphaFractal Set.univ +
          (m : ℝ) * (q : ℝ) ^ ((σ : ℝ) / 2) * (K_star + (K_s : ℝ))) / μ ^ m := by
        field_simp [ne_of_gt hμpos]; ring

private lemma sum_osc_gridCell_eq_sum_iterCell {q : ℕ} (M : Fin q → ℕ) (hM : ∀ k, 2 ≤ M k)
    (f : UnitCube q → ℝ) (m : ℕ) :
    ∑ j : ∀ k : Fin q, Fin ((M k) ^ m), oscillation f (gridCell M m j) =
      ∑ w : Fin m → MultiIdx M, oscillation f (iterCell (uniformAffineNet M hM) w) := by
  refine (Fintype.sum_equiv (wordEquivGridCell M hM m) _ _ fun w => ?_).symm
  rw [iterCell_uniformAffineNet_eq_gridCell M hM m w]

private lemma upperBoxDim_graph_zero_dim (f : UnitCube 0 → ℝ) :
    Metric.upperBoxDim (graph f) = 0 := by
  have hsing : graph f = {((UnitCube.origin 0).1, f (UnitCube.origin 0))} := by
    ext p; simp only [mem_graph_iff, mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ => by
      rw [show x = UnitCube.origin 0 from Subtype.ext (by ext k; exact Fin.elim0 k)] at hx
      exact hx, fun hp => ⟨UnitCube.origin 0, hp⟩⟩
  rw [hsing]; exact Metric.upperBoxDim_singleton _

/-! ### Box Dimension Bounds for Multivariate α-Fractal Functions -/

/-- General anisotropic box dimension bound in regime (i) (`1 / M_min^σ < α_min`). -/
theorem theorem_4_7_general_part_i {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min M_v : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k, M_min ≤ M k)
    (hMv : 2 ≤ M_v) (hM_le : ∀ k, M k ≤ M_v)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0}
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmin : 1 / (M_min : ℝ) ^ (σ : ℝ) < alphaMin A) :
    Metric.upperBoxDim (graph A.alphaFractal) ≤
      ENNReal.ofReal (max (q : ℝ)
        ((q : ℝ) + 1 + Real.log (gammaBar A / ∏ k : Fin q, (M k : ℝ)) / Real.log (M_v : ℝ))) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := osc_alphaFractal_iterCell_bound_min hM hMmin hM_ge A hf hα hs hmin
  have hMpos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
  have hamin_pos : 0 < alphaMin A :=
    lt_trans (div_pos one_pos (Real.rpow_pos_of_pos hMpos _)) hmin
  have hprod_pos : 0 < ∏ k : Fin q, (M k : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)
  have hgamma_pos : 0 < gammaBar A :=
    lt_of_lt_of_le (mul_pos hprod_pos hamin_pos) (prod_mul_alphaMin_le_gammaBar A)
  refine upperBoxDim_graph_le_of_general_osc_sum A.alphaFractal.continuous hM hMv hM_le
    hK₁_nn le_rfl hgamma_pos fun m _ => ?_
  rw [sum_osc_gridCell_eq_sum_iterCell M hM A.alphaFractal m, zero_mul, add_zero]
  calc ∑ w : Fin m → MultiIdx M,
          oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w)
      ≤ ∑ w : Fin m → MultiIdx M, K₁ * ∏ r : Fin m, alphaBar A (w r) :=
        Finset.sum_le_sum fun w _ => hK₁ w
    _ = K₁ * ∑ w : Fin m → MultiIdx M, ∏ r : Fin m, alphaBar A (w r) := by rw [← Finset.mul_sum]
    _ = K₁ * (gammaBar A) ^ m := by rw [remark_4_4_gammaBar_pow A m]

/-- General anisotropic box dimension bound in regime (ii) (`1 / M_min^σ < α_max`). -/
theorem theorem_4_7_general_part_ii {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min M_v : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k, M_min ≤ M k)
    (hMv : 2 ≤ M_v) (hM_le : ∀ k, M k ≤ M_v)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0} (hσ₁ : σ ≤ 1)
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmax : 1 / (M_min : ℝ) ^ (σ : ℝ) < alphaMax A) :
    Metric.upperBoxDim (graph A.alphaFractal) ≤
      ENNReal.ofReal ((q : ℝ) + 1 + Real.log (alphaMax A) / Real.log (M_v : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [upperBoxDim_graph_zero_dim]; exact bot_le
  · obtain ⟨K₂, hK₂_nn, hK₂⟩ := osc_alphaFractal_iterCell_bound_max hM hMmin hM_ge A hf hα hs hmax
    let P : ℝ := ∏ k : Fin q, (M k : ℝ)
    have hP_pos : 0 < P :=
      Finset.prod_pos fun k _ => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)
    have hMmin_pos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
    have hMmin_ge1 : (1 : ℝ) ≤ (M_min : ℝ) := by exact_mod_cast (show 1 ≤ M_min by omega)
    have hamax_pos : 0 < alphaMax A :=
      lt_trans (div_pos one_pos (Real.rpow_pos_of_pos hMmin_pos _)) hmax
    have hbound := upperBoxDim_graph_le_of_general_osc_sum A.alphaFractal.continuous hM hMv hM_le
      hK₂_nn le_rfl (mul_pos hP_pos hamax_pos) (fun m _ => by
        rw [sum_osc_gridCell_eq_sum_iterCell M hM A.alphaFractal m, zero_mul, add_zero]
        calc ∑ w : Fin m → MultiIdx M,
                oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w)
            ≤ ∑ _w : Fin m → MultiIdx M, K₂ * (alphaMax A) ^ m :=
              Finset.sum_le_sum fun w _ => hK₂ w
          _ = P ^ m * (K₂ * (alphaMax A) ^ m) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
              simp [P, Fintype.card_pi]
          _ = K₂ * (P * alphaMax A) ^ m := by rw [mul_pow]; ring)
    have hdiv : P * alphaMax A / P = alphaMax A := mul_div_cancel_left₀ _ (ne_of_gt hP_pos)
    have hMmin_le_Mv : M_min ≤ M_v := le_trans (hM_ge ⟨0, hq⟩) (hM_le ⟨0, hq⟩)
    have hMv_gt1 : (1 : ℝ) < (M_v : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hMv
    have hMv_pos : (0 : ℝ) < (M_v : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (M_v : ℝ) := Real.log_pos hMv_gt1
    have hpow_le : (M_min : ℝ) ^ (σ : ℝ) ≤ (M_v : ℝ) := by
      calc (M_min : ℝ) ^ (σ : ℝ) ≤ (M_min : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hMmin_ge1 (by exact_mod_cast hσ₁)
        _ = (M_min : ℝ) := Real.rpow_one _
        _ ≤ (M_v : ℝ) := by exact_mod_cast hMmin_le_Mv
    have hinv_le : (M_v : ℝ)⁻¹ ≤ 1 / (M_min : ℝ) ^ (σ : ℝ) := by
      rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hMmin_pos _) hpow_le
    have hlog_ge : -1 ≤ Real.log (alphaMax A) / Real.log (M_v : ℝ) := by
      rw [le_div_iff₀ hlog_pos, neg_one_mul, ← Real.log_inv]
      exact le_of_lt (Real.log_lt_log (inv_pos.mpr hMv_pos) (lt_of_le_of_lt hinv_le hmax))
    have hmax_eq : max (q : ℝ) ((q : ℝ) + 1 + Real.log (alphaMax A) / Real.log (M_v : ℝ)) =
        (q : ℝ) + 1 + Real.log (alphaMax A) / Real.log (M_v : ℝ) :=
      max_eq_right (by linarith)
    simpa only [P, hdiv, hmax_eq] using hbound

/-- General anisotropic box dimension bound in regime (iii) (`α_max ≤ 1 / M_min^σ`). -/
theorem theorem_4_7_general_part_iii {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 2 ≤ M k)
    {M_min M_v : ℕ} (hMmin : 2 ≤ M_min) (hM_ge : ∀ k, M_min ≤ M k)
    (hMv : 2 ≤ M_v) (hM_le : ∀ k, M k ≤ M_v)
    (A : AlphaFractalData (uniformAffineNet M hM))
    {K_f K_α K_s σ : ℝ≥0} (hσ₁ : σ ≤ 1)
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hle : alphaMax A ≤ 1 / (M_min : ℝ) ^ (σ : ℝ)) :
    Metric.upperBoxDim (graph A.alphaFractal) ≤
      ENNReal.ofReal
        ((q : ℝ) + 1 - (σ : ℝ) * (Real.log (M_min : ℝ) / Real.log (M_v : ℝ))) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [upperBoxDim_graph_zero_dim]; exact bot_le
  · let P : ℝ := ∏ k : Fin q, (M k : ℝ)
    let μ : ℝ := (M_min : ℝ) ^ (σ : ℝ)
    have hP_pos : 0 < P :=
      Finset.prod_pos fun k _ => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)
    have hMmin_pos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (show 0 < M_min by omega)
    have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hMmin_pos _
    let K_star := (K_α : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + (K_f : ℝ)
    let C : ℝ := oscillation A.alphaFractal Set.univ
    let B : ℝ := (q : ℝ) ^ ((σ : ℝ) / 2) * (K_star + (K_s : ℝ))
    have hC_nn : 0 ≤ C := oscillation_nonneg _ _
    have hB_nn : 0 ≤ B := by
      have := norm_nonneg A.alphaFractal; have := norm_nonneg A.s
      have : 0 ≤ (q : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
      positivity
    have hbound := upperBoxDim_graph_le_of_general_osc_sum A.alphaFractal.continuous hM hMv hM_le
      hC_nn hB_nn (div_pos hP_pos hμ_pos) (fun m _ => by
        rw [sum_osc_gridCell_eq_sum_iterCell M hM A.alphaFractal m]
        calc ∑ w : Fin m → MultiIdx M,
                oscillation A.alphaFractal (iterCell (uniformAffineNet M hM) w)
            ≤ ∑ _w : Fin m → MultiIdx M, (C + B * (m : ℝ)) / μ ^ m := by
              refine Finset.sum_le_sum fun w _ => ?_
              have hcell := osc_alphaFractal_iterCell_bound_le hM hMmin hM_ge A hf hα hs hle w
              rw [rpow_mul_nat_eq_pow hMmin_pos.le] at hcell
              simpa only [C, B, K_star, μ, mul_comm (m : ℝ), mul_assoc] using hcell
          _ = P ^ m * ((C + B * (m : ℝ)) / μ ^ m) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
              simp [P, Fintype.card_pi]
          _ = (C + B * (m : ℝ)) * (P / μ) ^ m := by rw [div_pow]; ring)
    have hdiv : P / μ / P = μ⁻¹ := by
      rw [div_div, mul_comm μ P, ← div_div, div_self (ne_of_gt hP_pos), one_div]
    have hMmin_le_Mv : M_min ≤ M_v := le_trans (hM_ge ⟨0, hq⟩) (hM_le ⟨0, hq⟩)
    have hMv_gt1 : (1 : ℝ) < (M_v : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hMv
    have hlog_Mv_pos : 0 < Real.log (M_v : ℝ) := Real.log_pos hMv_gt1
    have hlog_eq : Real.log (P / μ / P) / Real.log (M_v : ℝ) =
        -((σ : ℝ) * (Real.log (M_min : ℝ) / Real.log (M_v : ℝ))) := by
      rw [hdiv, Real.log_inv, Real.log_rpow hMmin_pos]; ring
    have hlog_ratio_le : Real.log (M_min : ℝ) / Real.log (M_v : ℝ) ≤ 1 :=
      (div_le_one hlog_Mv_pos).mpr (Real.log_le_log hMmin_pos (by exact_mod_cast hMmin_le_Mv))
    have hlog_Mmin_nn : 0 ≤ Real.log (M_min : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ M_min by omega))
    have hprod_le1 : (σ : ℝ) * (Real.log (M_min : ℝ) / Real.log (M_v : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul (by exact_mod_cast hσ₁) hlog_ratio_le
        (div_nonneg hlog_Mmin_nn hlog_Mv_pos.le) zero_le_one) (by norm_num)
    have hmax_eq : max (q : ℝ)
        ((q : ℝ) + 1 - (σ : ℝ) * (Real.log (M_min : ℝ) / Real.log (M_v : ℝ))) =
        (q : ℝ) + 1 - (σ : ℝ) * (Real.log (M_min : ℝ) / Real.log (M_v : ℝ)) :=
      max_eq_right (by linarith)
    simpa only [P, hlog_eq, ← sub_eq_add_neg, hmax_eq] using hbound

/-- Uniform-grid box dimension chain in regime (i) (`1 / M₀^σ < α_min`). -/
theorem theorem_4_7_uniform_part_i {q M₀ : ℕ} (hM₀ : 2 ≤ M₀)
    (A : AlphaFractalData (uniformAffineNet (fun _ : Fin q => M₀) (fun _ => hM₀)))
    {K_f K_α K_s σ : ℝ≥0} (hσ₁ : σ ≤ 1)
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmin : 1 / (M₀ : ℝ) ^ (σ : ℝ) < alphaMin A) :
    (q : ℝ≥0∞) ≤ dimH (graph A.alphaFractal) ∧
    dimH (graph A.alphaFractal) ≤ Metric.lowerBoxDim (graph A.alphaFractal) ∧
    Metric.lowerBoxDim (graph A.alphaFractal) ≤ Metric.upperBoxDim (graph A.alphaFractal) ∧
    Metric.upperBoxDim (graph A.alphaFractal) ≤
      ENNReal.ofReal (1 + Real.log (gammaBar A) / Real.log (M₀ : ℝ)) := by
  have hlow := graph_dim_chain_lower A.alphaFractal
  refine ⟨hlow.1, hlow.2.1, hlow.2.2, ?_⟩
  have hgen := theorem_4_7_general_part_i (M := fun _ : Fin q => M₀) (fun _ => hM₀)
    hM₀ (fun _ => le_rfl) hM₀ (fun _ => le_rfl) A hf hα hs hmin
  have hM₀_gt1 : (1 : ℝ) < (M₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hM₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (M₀ : ℝ) := Real.log_pos hM₀_gt1
  have hamin_pos : 0 < alphaMin A :=
    lt_trans (div_pos one_pos (Real.rpow_pos_of_pos hM₀_pos _)) hmin
  have hprod : ∏ _k : Fin q, (M₀ : ℝ) = (M₀ : ℝ) ^ q := by simp
  have hgamma_ge : (M₀ : ℝ) ^ q * alphaMin A ≤ gammaBar A := by
    simpa only [hprod] using prod_mul_alphaMin_le_gammaBar A
  have hgamma_pos : 0 < gammaBar A :=
    lt_of_lt_of_le (mul_pos (pow_pos hM₀_pos q) hamin_pos) hgamma_ge
  have hlog_simp : (q : ℝ) + 1 +
      Real.log (gammaBar A / ∏ _k : Fin q, (M₀ : ℝ)) / Real.log (M₀ : ℝ) =
      1 + Real.log (gammaBar A) / Real.log (M₀ : ℝ) := by
    rw [hprod, Real.log_div (ne_of_gt hgamma_pos) (pow_ne_zero q (ne_of_gt hM₀_pos)), Real.log_pow]
    field_simp [ne_of_gt hlog_pos]; ring
  have hpow_le : (M₀ : ℝ) ^ (σ : ℝ) ≤ (M₀ : ℝ) := by
    calc (M₀ : ℝ) ^ (σ : ℝ) ≤ (M₀ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM₀_gt1.le (by exact_mod_cast hσ₁)
      _ = (M₀ : ℝ) := Real.rpow_one _
  have hinv_le : (M₀ : ℝ)⁻¹ ≤ 1 / (M₀ : ℝ) ^ (σ : ℝ) := by
    rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hM₀_pos _) hpow_le
  have hgamma_gt : (M₀ : ℝ) ^ q * (M₀ : ℝ)⁻¹ < gammaBar A :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_lt hinv_le hmin) (pow_pos hM₀_pos q))
      hgamma_ge
  have hmax_eq : max (q : ℝ) (1 + Real.log (gammaBar A) / Real.log (M₀ : ℝ)) =
      1 + Real.log (gammaBar A) / Real.log (M₀ : ℝ) := by
    refine max_eq_right ?_
    have hlog_lt := Real.log_lt_log (mul_pos (pow_pos hM₀_pos q) (inv_pos.mpr hM₀_pos)) hgamma_gt
    rw [Real.log_mul (pow_ne_zero q (ne_of_gt hM₀_pos)) (inv_ne_zero (ne_of_gt hM₀_pos)),
      Real.log_pow, Real.log_inv] at hlog_lt
    have hdiv : ((q : ℝ) - 1) < Real.log (gammaBar A) / Real.log (M₀ : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]; linarith
    linarith
  simpa only [hlog_simp, hmax_eq] using hgen

/-- Uniform-grid box dimension chain in regime (ii) (`1 / M₀^σ < α_max`). -/
theorem theorem_4_7_uniform_part_ii {q M₀ : ℕ} (hM₀ : 2 ≤ M₀)
    (A : AlphaFractalData (uniformAffineNet (fun _ : Fin q => M₀) (fun _ => hM₀)))
    {K_f K_α K_s σ : ℝ≥0} (hσ₁ : σ ≤ 1)
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hmax : 1 / (M₀ : ℝ) ^ (σ : ℝ) < alphaMax A) :
    (q : ℝ≥0∞) ≤ dimH (graph A.alphaFractal) ∧
    dimH (graph A.alphaFractal) ≤ Metric.lowerBoxDim (graph A.alphaFractal) ∧
    Metric.lowerBoxDim (graph A.alphaFractal) ≤ Metric.upperBoxDim (graph A.alphaFractal) ∧
    Metric.upperBoxDim (graph A.alphaFractal) ≤
      ENNReal.ofReal ((q : ℝ) + 1 + Real.log (alphaMax A) / Real.log (M₀ : ℝ)) := by
  have hlow := graph_dim_chain_lower A.alphaFractal
  exact ⟨hlow.1, hlow.2.1, hlow.2.2,
    theorem_4_7_general_part_ii (M := fun _ : Fin q => M₀) (fun _ => hM₀)
      hM₀ (fun _ => le_rfl) hM₀ (fun _ => le_rfl) A hσ₁ hf hα hs hmax⟩

/-- Uniform-grid box dimension chain in regime (iii) (`α_max ≤ 1 / M₀^σ`). -/
theorem theorem_4_7_uniform_part_iii {q M₀ : ℕ} (hM₀ : 2 ≤ M₀)
    (A : AlphaFractalData (uniformAffineNet (fun _ : Fin q => M₀) (fun _ => hM₀)))
    {K_f K_α K_s σ : ℝ≥0} (hσ₁ : σ ≤ 1)
    (hf : HolderWith K_f σ A.f) (hα : HolderWith K_α σ A.alpha) (hs : HolderWith K_s σ A.s)
    (hle : alphaMax A ≤ 1 / (M₀ : ℝ) ^ (σ : ℝ)) :
    (q : ℝ≥0∞) ≤ dimH (graph A.alphaFractal) ∧
    dimH (graph A.alphaFractal) ≤ Metric.lowerBoxDim (graph A.alphaFractal) ∧
    Metric.lowerBoxDim (graph A.alphaFractal) ≤ Metric.upperBoxDim (graph A.alphaFractal) ∧
    Metric.upperBoxDim (graph A.alphaFractal) ≤ ENNReal.ofReal ((q : ℝ) + 1 - (σ : ℝ)) := by
  have hlow := graph_dim_chain_lower A.alphaFractal
  refine ⟨hlow.1, hlow.2.1, hlow.2.2, ?_⟩
  have hgen := theorem_4_7_general_part_iii (M := fun _ : Fin q => M₀) (fun _ => hM₀)
    hM₀ (fun _ => le_rfl) hM₀ (fun _ => le_rfl) A hσ₁ hf hα hs hle
  have hM₀_gt1 : (1 : ℝ) < (M₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hM₀
  have hlog_ne : Real.log (M₀ : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hM₀_gt1)
  simpa only [div_self hlog_ne, mul_one] using hgen

end

end Papers.arxiv_2206_13186
