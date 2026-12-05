module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Ramtin Madani, Sasan Tavakkol,
and Ali Davoudi, "A First-Order Numerical Algorithm without Matrix Operations",
arXiv:2203.05027 (v1), https://arxiv.org/abs/2203.05027. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.LorentzJordan
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Data.EReal.Basic

/-!
# Product Lorentz Cones, Closed-Form Projection, and UV-Split Conic Reformulation

Formalization of:
1. The Cartesian product Lorentz cone $\mathcal{K} = \mathcal{K}_{n_1} \times \cdots \times
   \mathcal{K}_{n_k} \subseteq \mathbb{R}^n$, its self-duality, and its specialization to the
   nonnegative orthant $\mathbb{R}_+^n$ (`n_i = 1`, Section II, eq. (1)).
2. The closed-form three-branch Lorentz cone projection formula (Section IV-B, eq. (16),
   ) and blockwise product-cone projection, proved equivalent to the metric
   projection onto `ProperCone.secondOrderCone` and shown to uniquely minimize Euclidean distance.
3. The primal conic optimization problem (eq. (1)), the Douglas–Rachford / ADMM proximal KKT
   linear system (eqs. (2)–(7), ), and the equivalent UV-split conic reformulation
   (Section IV, eq. (10), ).

## Main declarations

* **Product Lorentz cone**: `Papers.arxiv_2203_05027.SocIdx`,
  `Papers.arxiv_2203_05027.socBlock`, `Papers.arxiv_2203_05027.productLorentzCone`,
  `Papers.arxiv_2203_05027.mem_productLorentzCone_iff`,
  `Papers.arxiv_2203_05027.zero_mem_productLorentzCone`,
  `Papers.arxiv_2203_05027.add_mem_productLorentzCone`,
  `Papers.arxiv_2203_05027.smul_mem_productLorentzCone`,
  `Papers.arxiv_2203_05027.dotProduct_nonneg_of_mem_productLorentzCone`,
  `Papers.arxiv_2203_05027.productLorentzCone_dual_eq`,
  `Papers.arxiv_2203_05027.mem_productLorentzCone_zero_iff`.
* **Closed-form Lorentz cone projection (eq. (16))**:
  `Papers.arxiv_2203_05027.lorentzConeProj`,
  `Papers.arxiv_2203_05027.lorentzConeProj_eq_socCoordEquiv_proj`,
  `Papers.arxiv_2203_05027.lorentzConeProj_mem`,
  `Papers.arxiv_2203_05027.lorentzConeProj_eq_self_iff`,
  `Papers.arxiv_2203_05027.lorentzConeProj_zero_dim`,
  `Papers.arxiv_2203_05027.projProductLorentzCone`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_mem`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_eq_self_iff`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_dotProduct_sub_nonneg`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_dotProduct_self`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_dist_sq_le`,
  `Papers.arxiv_2203_05027.projProductLorentzCone_unique_min`.
* **Primal problem, proximal KKT system, and UV-split equivalence**:
  `Papers.arxiv_2203_05027.IsPrimalFeasible`,
  `Papers.arxiv_2203_05027.IsPrimalOptimal`,
  `Papers.arxiv_2203_05027.coneIndicator`,
  `Papers.arxiv_2203_05027.affineObjective`,
  `Papers.arxiv_2203_05027.isMin_proxAffine_of_kkt`,
  `Papers.arxiv_2203_05027.IsUVSplitFeasible`,
  `Papers.arxiv_2203_05027.IsUVSplitOptimal`,
  `Papers.arxiv_2203_05027.isUVSplitFeasible_iff_isPrimalFeasible`,
  `Papers.arxiv_2203_05027.isUVSplitOptimal_iff_isPrimalOptimal`.

## Source correspondence

Corresponds to Sections II and IV of `arXiv:2203.05027`:
* Product Lorentz cone $\mathcal{K} = \mathcal{K}_{n_1} \times \cdots \times \mathcal{K}_{n_k}$
  (eq. (1), `main_admm.tex`, lines 380–384): `SocIdx`, `socBlock`, `productLorentzCone`,
  `productLorentzCone_dual_eq`, `mem_productLorentzCone_zero_iff`.
* Indicator functions $f, g$ and proximal KKT linear system (eqs. (2)–(7), , lines
  398–460): `coneIndicator`, `affineObjective`, `isMin_proxAffine_of_kkt`.
* Equivalent UV-split reformulation (eq. (10), , lines 535–552):
  `IsUVSplitFeasible`, `IsUVSplitOptimal`, `isUVSplitFeasible_iff_isPrimalFeasible`,
  `isUVSplitOptimal_iff_isPrimalOptimal`.
* Closed-form Lorentz cone projection (eq. (16), , lines 630–637):
  `lorentzConeProj`, `lorentzConeProj_eq_socCoordEquiv_proj`, `projProductLorentzCone`,
  `projProductLorentzCone_dist_sq_le`, `projProductLorentzCone_unique_min`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05027

open Matrix ProperCone

/-! ### 1. Product Lorentz cone and self-duality -/

section ProductCone

/-- Coordinate index type `(i : ι) × Fin (d i + 1)` for a product of Lorentz cones of sizes
`n_i = d i + 1`. -/
abbrev SocIdx {ι : Type*} (d : ι → ℕ) : Type _ :=
  (i : ι) × Fin (d i + 1)

/-- Extract the `i`-th Lorentz block `Fin (d i + 1) → ℝ` of a global vector `x : SocIdx d → ℝ`. -/
def socBlock {ι : Type*} (d : ι → ℕ) (x : SocIdx d → ℝ) (i : ι) : Fin (d i + 1) → ℝ :=
  fun j ↦ x ⟨i, j⟩

/-- Definitional equation for `socBlock`. -/
theorem socBlock_def {ι : Type*} (d : ι → ℕ) (x : SocIdx d → ℝ) (i : ι) :
    socBlock d x i = fun j ↦ x ⟨i, j⟩ :=
  rfl

/-- Evaluation of `socBlock d x i` at coordinate `j`. -/
@[simp, grind =]
theorem socBlock_apply {ι : Type*} (d : ι → ℕ) (x : SocIdx d → ℝ) (i : ι) (j : Fin (d i + 1)) :
    socBlock d x i j = x ⟨i, j⟩ :=
  rfl

/-- Extensionality for vectors indexed by `SocIdx d` in terms of their Lorentz blocks. -/
theorem socIdx_ext {ι : Type*} {d : ι → ℕ} {x y : SocIdx d → ℝ}
    (h : ∀ i : ι, socBlock d x i = socBlock d y i) : x = y := by
  ext ⟨i, j⟩
  exact congrFun (h i) j

/-- The Cartesian product Lorentz cone `K = ∏ i, K_{d i + 1}` inside `SocIdx d → ℝ`. -/
def productLorentzCone {ι : Type*} (d : ι → ℕ) : Set (SocIdx d → ℝ) :=
  {x | ∀ i : ι, socBlock d x i ∈ lorentzCone (d i)}

/-- Definitional equation for `productLorentzCone`. -/
theorem productLorentzCone_def {ι : Type*} (d : ι → ℕ) :
    productLorentzCone d = {x | ∀ i : ι, socBlock d x i ∈ lorentzCone (d i)} :=
  rfl

/-- Membership characterization for `productLorentzCone d`. -/
@[simp, grind =]
theorem mem_productLorentzCone_iff {ι : Type*} {d : ι → ℕ} {x : SocIdx d → ℝ} :
    x ∈ productLorentzCone d ↔ ∀ i : ι, socBlock d x i ∈ lorentzCone (d i) :=
  Iff.rfl

/-- The zero vector lies in `productLorentzCone d`. -/
theorem zero_mem_productLorentzCone {ι : Type*} (d : ι → ℕ) :
    (0 : SocIdx d → ℝ) ∈ productLorentzCone d := by
  intro i
  rw [mem_lorentzCone_iff]
  have h0 : WithLp.toLp 2 (socTail (socBlock d 0 i)) = 0 := by
    ext j; simp
  simp [h0]

/-- `productLorentzCone d` is closed under vector addition. -/
theorem add_mem_productLorentzCone {ι : Type*} {d : ι → ℕ} {x y : SocIdx d → ℝ}
    (hx : x ∈ productLorentzCone d) (hy : y ∈ productLorentzCone d) :
    x + y ∈ productLorentzCone d := by
  intro i
  rw [mem_lorentzCone_iff_mem_secondOrderCone]
  have hadd : (socCoordEquiv (d i)).symm (WithLp.toLp 2 (socBlock d (x + y) i)) =
      (socCoordEquiv (d i)).symm (WithLp.toLp 2 (socBlock d x i)) +
        (socCoordEquiv (d i)).symm (WithLp.toLp 2 (socBlock d y i)) := by
    rw [← map_add]
    congr 1
  rw [hadd]
  exact (secondOrderCone (EuclideanSpace ℝ (Fin (d i)))).add_mem
    (mem_lorentzCone_iff_mem_secondOrderCone.mp (hx i))
    (mem_lorentzCone_iff_mem_secondOrderCone.mp (hy i))

/-- `productLorentzCone d` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_productLorentzCone {ι : Type*} {d : ι → ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : SocIdx d → ℝ} (hx : x ∈ productLorentzCone d) :
    r • x ∈ productLorentzCone d := by
  intro i
  rw [mem_lorentzCone_iff_mem_secondOrderCone]
  have hsmul : (socCoordEquiv (d i)).symm (WithLp.toLp 2 (socBlock d (r • x) i)) =
      r • (socCoordEquiv (d i)).symm (WithLp.toLp 2 (socBlock d x i)) := by
    rw [← map_smul]
    congr 1
  rw [hsmul]
  exact (secondOrderCone (EuclideanSpace ℝ (Fin (d i)))).smul_mem
    (mem_lorentzCone_iff_mem_secondOrderCone.mp (hx i)) hr

/-- Blockwise decomposition of the Euclidean dot product on `SocIdx d → ℝ`. -/
theorem dotProduct_eq_sum_socBlock {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (x y : SocIdx d → ℝ) :
    x ⬝ᵥ y = ∑ i : ι, socBlock d x i ⬝ᵥ socBlock d y i := by
  simp only [dotProduct, socBlock_apply]
  rw [Fintype.sum_sigma]

/-- Blockwise decomposition of the squared `ℓ₂` norm on `SocIdx d → ℝ`. -/
theorem norm_toLp_sq_eq_sum_socBlock {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (x : SocIdx d → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, ‖WithLp.toLp 2 (socBlock d x i)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, socBlock_apply]
  rw [Fintype.sum_sigma]

/-- Nonnegativity of the dot product on `productLorentzCone d`. -/
theorem dotProduct_nonneg_of_mem_productLorentzCone {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {x y : SocIdx d → ℝ} (hx : x ∈ productLorentzCone d) (hy : y ∈ productLorentzCone d) :
    0 ≤ x ⬝ᵥ y := by
  rw [dotProduct_eq_sum_socBlock]
  exact Finset.sum_nonneg fun i _ ↦ dotProduct_nonneg_of_mem_lorentzCone (hx i) (hy i)

/-- Self-duality of `productLorentzCone d` under the Euclidean dot product. -/
theorem productLorentzCone_dual_eq {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    {z : SocIdx d → ℝ | ∀ x ∈ productLorentzCone d, 0 ≤ x ⬝ᵥ z} = productLorentzCone d := by
  classical
  ext z
  refine ⟨fun hz ↦ ?_, fun hz x hx ↦ dotProduct_nonneg_of_mem_productLorentzCone hx hz⟩
  intro i
  rw [← lorentzCone_dual_eq (d i)]
  intro u hu
  let x : SocIdx d → ℝ := fun p ↦ if h : p.1 = i then u (h ▸ p.2) else 0
  have hx_block_eq : socBlock d x i = u := by
    ext j
    simp [x]
  have hx_mem : x ∈ productLorentzCone d := by
    intro i'
    by_cases h : i' = i
    · subst h
      rwa [hx_block_eq]
    · have hblock : socBlock d x i' = 0 := by
        ext j
        simp [x, h]
      rw [hblock, mem_lorentzCone_iff]
      have h0 : WithLp.toLp 2 (socTail (0 : Fin (d i' + 1) → ℝ)) = 0 := by
        ext j; simp
      simp
  have hdot := hz x hx_mem
  rw [dotProduct_eq_sum_socBlock] at hdot
  have hsingle : (∑ i' : ι, socBlock d x i' ⬝ᵥ socBlock d z i') = u ⬝ᵥ socBlock d z i := by
    rw [Finset.sum_eq_single i]
    · rw [hx_block_eq]
    · intro i' _ hi'
      have hblock : socBlock d x i' = 0 := by
        ext j
        simp [x, hi']
      rw [hblock, zero_dotProduct]
    · intro hmem
      exact (hmem (Finset.mem_univ i)).elim
  rwa [hsingle] at hdot

/-- When every block has tail dimension `0` (`n_i = 1`), `productLorentzCone` specializes to the
coordinatewise nonnegative orthant `ℝ_+^n`. -/
theorem mem_productLorentzCone_zero_iff {ι : Type*} {x : SocIdx (fun _ : ι ↦ 0) → ℝ} :
    x ∈ productLorentzCone (fun _ : ι ↦ 0) ↔ ∀ i : ι, 0 ≤ x ⟨i, 0⟩ := by
  refine forall_congr' fun i ↦ ?_
  rw [mem_lorentzCone_iff]
  have h0 : WithLp.toLp 2 (socTail (socBlock (fun _ : ι ↦ 0) x i)) = 0 := by
    ext j; exact Fin.elim0 j
  simp [h0]

end ProductCone

/-! ### 2. Closed-form three-branch Lorentz cone projection (eq. (16)) -/

section Projection

/-- Closed-form three-branch projection onto the Lorentz cone `K_{m + 1}` (eq. (16),
):
- `0` if `α ≤ -w 0`,
- `w` if `α ≤ w 0`,
- `w / 2 + [α / 2, w_0 w_1 / (2α), ..., w_0 w_m / (2α)]` otherwise,
where `α = ‖[w_1, ..., w_m]‖₂`. -/
noncomputable def lorentzConeProj (m : ℕ) (w : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  let α : ℝ := ‖WithLp.toLp 2 (socTail w)‖
  if α ≤ -w 0 then 0
  else if α ≤ w 0 then w
  else Fin.cases ((w 0 + α) / 2) fun j ↦ w j.succ / 2 + (w 0 * w j.succ) / (2 * α)

/-- Definitional equation for `lorentzConeProj`. -/
theorem lorentzConeProj_def (m : ℕ) (w : Fin (m + 1) → ℝ) :
    lorentzConeProj m w =
      let α : ℝ := ‖WithLp.toLp 2 (socTail w)‖
      if α ≤ -w 0 then 0
      else if α ≤ w 0 then w
      else Fin.cases ((w 0 + α) / 2) fun j ↦ w j.succ / 2 + (w 0 * w j.succ) / (2 * α) :=
  rfl

private lemma eq_zero_of_norm_socTail_le_zero {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw0 : w 0 = 0) (hα : ‖WithLp.toLp 2 (socTail w)‖ ≤ 0) : w = 0 := by
  have htail0 : WithLp.toLp 2 (socTail w) = 0 :=
    norm_le_zero_iff.mp hα
  ext i
  refine Fin.cases hw0 (fun j ↦ ?_) i
  exact congrFun (congrArg WithLp.ofLp htail0) j

/-- Equivalence between the closed-form three-branch formula `lorentzConeProj m w` and the
Hilbert-space metric projection onto `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))`
transported via `ProperCone.socCoordEquiv m`. -/
theorem lorentzConeProj_eq_socCoordEquiv_proj (m : ℕ) (w : Fin (m + 1) → ℝ) :
    lorentzConeProj m w =
      WithLp.ofLp ((socCoordEquiv m)
        ((secondOrderCone (EuclideanSpace ℝ (Fin m))).proj
          ((socCoordEquiv m).symm (WithLp.toLp 2 w)))) := by
  rw [lorentzConeProj_def, secondOrderCone_proj_eq]
  dsimp only
  rw [socCoordEquiv_symm_fst, socCoordEquiv_symm_snd]
  set α : ℝ := ‖WithLp.toLp 2 (socTail w)‖
  have hα_nonneg : 0 ≤ α := norm_nonneg _
  by_cases hneg : α ≤ -w 0
  · simp only [hneg, ↓reduceIte]
    by_cases hpos : α ≤ w 0
    · have hw0 : w 0 = 0 := by linarith
      have hα0 : α ≤ 0 := by linarith
      have hw : w = 0 := eq_zero_of_norm_socTail_le_zero hw0 hα0
      simp only [hpos, ↓reduceIte]
      ext i
      simp [hw]
    · have hle_neg : w 0 ≤ -α := by linarith
      simp only [hpos, hle_neg, ↓reduceIte]
      ext i
      simp
  · simp only [hneg, ↓reduceIte]
    by_cases hpos : α ≤ w 0
    · simp only [hpos, ↓reduceIte]
      ext i
      simp
    · have hnot_le_neg : ¬ w 0 ≤ -α := by linarith
      simp only [hpos, hnot_le_neg, ↓reduceIte]
      have hα_pos : 0 < α :=
        lt_of_le_of_lt (abs_nonneg (w 0)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, socCoordEquiv_apply_succ, WithLp.toLp_snd,
          WithLp.smul_snd, smul_eq_mul, socTail_apply]
        have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
        calc
          w j.succ / 2 + w 0 * w j.succ / (2 * α) =
              (w 0 / 2) * (α⁻¹ * w j.succ) + (α * α⁻¹) * (w j.succ / 2) := by
            rw [hmul]
            ring
          _ = (w 0 + α) / 2 * (α⁻¹ * w j.succ) := by ring

/-- `lorentzConeProj m w` always belongs to `ProperCone.lorentzCone m`. -/
theorem lorentzConeProj_mem (m : ℕ) (w : Fin (m + 1) → ℝ) :
    lorentzConeProj m w ∈ lorentzCone m := by
  rw [lorentzConeProj_eq_socCoordEquiv_proj, mem_lorentzCone_iff_mem_secondOrderCone]
  simpa using (secondOrderCone (EuclideanSpace ℝ (Fin m))).proj_mem
    ((socCoordEquiv m).symm (WithLp.toLp 2 w))

/-- `lorentzConeProj m w = w` if and only if `w ∈ ProperCone.lorentzCone m`. -/
theorem lorentzConeProj_eq_self_iff (m : ℕ) (w : Fin (m + 1) → ℝ) :
    lorentzConeProj m w = w ↔ w ∈ lorentzCone m := by
  rw [lorentzConeProj_eq_socCoordEquiv_proj, mem_lorentzCone_iff_mem_secondOrderCone,
    ← proj_eq_self_iff]
  constructor
  · intro h
    have h' : WithLp.toLp 2 w =
        (socCoordEquiv m) ((secondOrderCone (EuclideanSpace ℝ (Fin m))).proj
          ((socCoordEquiv m).symm (WithLp.toLp 2 w))) :=
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective h.symm
    exact ((LinearIsometryEquiv.symm_apply_eq (socCoordEquiv m)).mpr h').symm
  · intro h
    rw [h]
    simp

/-- Specialization of `lorentzConeProj` to dimension `1` (`m = 0`):
`proj_{ℝ_+}(w_0) = max w_0 0`. -/
theorem lorentzConeProj_zero_dim (w : Fin 1 → ℝ) :
    lorentzConeProj 0 w 0 = max (w 0) 0 := by
  rw [lorentzConeProj_def]
  have h0 : WithLp.toLp 2 (socTail w) = 0 := by ext j; exact Fin.elim0 j
  have hα : ‖WithLp.toLp 2 (socTail w)‖ = 0 := by rw [h0, norm_zero]
  dsimp only
  rw [hα]
  by_cases hneg : (0 : ℝ) ≤ -w 0
  · simp only [hneg, ↓reduceIte, Pi.zero_apply]
    exact (max_eq_right (by linarith : w 0 ≤ 0)).symm
  · have hpos : (0 : ℝ) ≤ w 0 := by linarith
    simp only [hneg, hpos, ↓reduceIte]
    exact (max_eq_left hpos).symm

private lemma inner_socCoordEquiv_symm_eq_dotProduct {m : ℕ} (u v : Fin (m + 1) → ℝ) :
    inner ℝ ((socCoordEquiv m).symm (WithLp.toLp 2 u))
      ((socCoordEquiv m).symm (WithLp.toLp 2 v)) = u ⬝ᵥ v := by
  rw [(socCoordEquiv m).symm.inner_map_map, PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Blockwise projection onto `productLorentzCone d`. -/
noncomputable def projProductLorentzCone {ι : Type*} (d : ι → ℕ) (w : SocIdx d → ℝ) :
    SocIdx d → ℝ :=
  fun ⟨i, j⟩ ↦ lorentzConeProj (d i) (socBlock d w i) j

/-- Definitional equation for `projProductLorentzCone`. -/
theorem projProductLorentzCone_def {ι : Type*} (d : ι → ℕ) (w : SocIdx d → ℝ) :
    projProductLorentzCone d w = fun ⟨i, j⟩ ↦ lorentzConeProj (d i) (socBlock d w i) j :=
  rfl

/-- Evaluation of `projProductLorentzCone` on block `i`. -/
@[simp, grind =]
theorem socBlock_projProductLorentzCone {ι : Type*} (d : ι → ℕ) (w : SocIdx d → ℝ) (i : ι) :
    socBlock d (projProductLorentzCone d w) i = lorentzConeProj (d i) (socBlock d w i) :=
  rfl

/-- `projProductLorentzCone d w` always belongs to `productLorentzCone d`. -/
theorem projProductLorentzCone_mem {ι : Type*} (d : ι → ℕ) (w : SocIdx d → ℝ) :
    projProductLorentzCone d w ∈ productLorentzCone d :=
  fun i ↦ lorentzConeProj_mem (d i) (socBlock d w i)

/-- `projProductLorentzCone d w = w` if and only if `w ∈ productLorentzCone d`. -/
theorem projProductLorentzCone_eq_self_iff {ι : Type*} (d : ι → ℕ) (w : SocIdx d → ℝ) :
    projProductLorentzCone d w = w ↔ w ∈ productLorentzCone d := by
  constructor
  · intro h i
    rw [← lorentzConeProj_eq_self_iff]
    exact congrArg (fun u ↦ socBlock d u i) h
  · intro hw
    exact socIdx_ext fun i ↦ (lorentzConeProj_eq_self_iff (d i) (socBlock d w i)).mpr (hw i)

/-- Kolmogoroff variational inequality for `projProductLorentzCone`:
`0 ≤ (proj_K(w) - w) ⬝ᵥ (z - proj_K(w))` for every `z ∈ productLorentzCone d`. -/
theorem projProductLorentzCone_dotProduct_sub_nonneg {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (w : SocIdx d → ℝ) {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d) :
    0 ≤ (projProductLorentzCone d w - w) ⬝ᵥ (z - projProductLorentzCone d w) := by
  rw [dotProduct_eq_sum_socBlock]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let K := secondOrderCone (EuclideanSpace ℝ (Fin (d i)))
  let Φ := (socCoordEquiv (d i)).symm
  let wi := Φ (WithLp.toLp 2 (socBlock d w i))
  let zi := Φ (WithLp.toLp 2 (socBlock d z i))
  have hzi : zi ∈ K := mem_lorentzCone_iff_mem_secondOrderCone.mp (hz i)
  have hpi : Φ (WithLp.toLp 2 (socBlock d (projProductLorentzCone d w) i)) = K.proj wi := by
    dsimp only [K, Φ, wi]
    simp [lorentzConeProj_eq_socCoordEquiv_proj]
  have hle : inner ℝ (wi - K.proj wi) (zi - K.proj wi) ≤ 0 :=
    inner_sub_proj_le_zero hzi
  have heq :
      (socBlock d (projProductLorentzCone d w - w) i) ⬝ᵥ
        (socBlock d (z - projProductLorentzCone d w) i) =
        -inner ℝ (wi - K.proj wi) (zi - K.proj wi) := by
    rw [← inner_socCoordEquiv_symm_eq_dotProduct]
    have h1 : Φ (WithLp.toLp 2 (socBlock d (projProductLorentzCone d w - w) i)) =
        K.proj wi - wi := by
      have : WithLp.toLp 2 (socBlock d (projProductLorentzCone d w - w) i) =
          WithLp.toLp 2 (socBlock d (projProductLorentzCone d w) i) -
            WithLp.toLp 2 (socBlock d w i) := rfl
      rw [this, map_sub, hpi]
    have h2 : Φ (WithLp.toLp 2 (socBlock d (z - projProductLorentzCone d w) i)) =
        zi - K.proj wi := by
      have : WithLp.toLp 2 (socBlock d (z - projProductLorentzCone d w) i) =
          WithLp.toLp 2 (socBlock d z i) -
            WithLp.toLp 2 (socBlock d (projProductLorentzCone d w) i) := rfl
      rw [this, map_sub, hpi]
    rw [h1, h2, ← inner_neg_left, neg_sub]
  linarith

/-- Orthogonality / complementarity identity `(proj_K(w) - w) ⬝ᵥ proj_K(w) = 0`. -/
theorem projProductLorentzCone_dotProduct_self {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (w : SocIdx d → ℝ) :
    (projProductLorentzCone d w - w) ⬝ᵥ projProductLorentzCone d w = 0 := by
  have h0 := projProductLorentzCone_dotProduct_sub_nonneg d w (zero_mem_productLorentzCone d)
  have h2 := projProductLorentzCone_dotProduct_sub_nonneg d w
    (smul_mem_productLorentzCone zero_le_two (projProductLorentzCone_mem d w))
  have hsub0 : (0 : SocIdx d → ℝ) - projProductLorentzCone d w = -projProductLorentzCone d w :=
    zero_sub _
  have hsub2 : (2 : ℝ) • projProductLorentzCone d w - projProductLorentzCone d w =
      projProductLorentzCone d w := by
    ext k; simp; ring
  rw [hsub0, dotProduct_neg] at h0
  rw [hsub2] at h2
  linarith

/-- Dual-cone membership of `proj_K(w) - w`:
`0 ≤ (proj_K(w) - w) ⬝ᵥ z` for every `z ∈ productLorentzCone d`. -/
theorem projProductLorentzCone_sub_dotProduct_nonneg {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (w : SocIdx d → ℝ) {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d) :
    0 ≤ (projProductLorentzCone d w - w) ⬝ᵥ z := by
  have hvar := projProductLorentzCone_dotProduct_sub_nonneg d w hz
  have horth := projProductLorentzCone_dotProduct_self d w
  have heq : (projProductLorentzCone d w - w) ⬝ᵥ z =
      (projProductLorentzCone d w - w) ⬝ᵥ (z - projProductLorentzCone d w) +
        (projProductLorentzCone d w - w) ⬝ᵥ projProductLorentzCone d w := by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  linarith

/-- Minimum Euclidean distance property of `projProductLorentzCone d w` over
`productLorentzCone d`. -/
theorem projProductLorentzCone_dist_sq_le {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (w : SocIdx d → ℝ) {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d) :
    ‖WithLp.toLp 2 (projProductLorentzCone d w - w)‖ ^ 2 ≤ ‖WithLp.toLp 2 (z - w)‖ ^ 2 := by
  have hvar := projProductLorentzCone_dotProduct_sub_nonneg d w hz
  have hexp : ‖WithLp.toLp 2 (z - w)‖ ^ 2 =
      ‖WithLp.toLp 2 (z - projProductLorentzCone d w)‖ ^ 2 +
        2 * ((projProductLorentzCone d w - w) ⬝ᵥ (z - projProductLorentzCone d w)) +
        ‖WithLp.toLp 2 (projProductLorentzCone d w - w)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply, dotProduct,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsq_nonneg : 0 ≤ ‖WithLp.toLp 2 (z - projProductLorentzCone d w)‖ ^ 2 := sq_nonneg _
  linarith

/-- Uniqueness of the Euclidean metric projection onto `productLorentzCone d`. -/
theorem projProductLorentzCone_unique_min {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (w : SocIdx d → ℝ) {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d)
    (hmin : ‖WithLp.toLp 2 (z - w)‖ ^ 2 ≤ ‖WithLp.toLp 2 (projProductLorentzCone d w - w)‖ ^ 2) :
    z = projProductLorentzCone d w := by
  have hvar := projProductLorentzCone_dotProduct_sub_nonneg d w hz
  have hexp : ‖WithLp.toLp 2 (z - w)‖ ^ 2 =
      ‖WithLp.toLp 2 (z - projProductLorentzCone d w)‖ ^ 2 +
        2 * ((projProductLorentzCone d w - w) ⬝ᵥ (z - projProductLorentzCone d w)) +
        ‖WithLp.toLp 2 (projProductLorentzCone d w - w)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply, dotProduct,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hzero : ‖WithLp.toLp 2 (z - projProductLorentzCone d w)‖ ^ 2 ≤ 0 := by linarith
  have hdiff0 : WithLp.toLp 2 (z - projProductLorentzCone d w) = 0 :=
    norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _)) ▸ le_rfl)
  ext k
  have hk := congrFun (congrArg WithLp.ofLp hdiff0) k
  exact sub_eq_zero.mp hk

end Projection

/-! ### 3. Primal conic program, proximal KKT system, and UV-split equivalence -/

section ProblemFormulations

/-- Primal feasibility predicate for eq. (1):
`A *ᵥ x = b` and `x ∈ productLorentzCone d`. -/
def IsPrimalFeasible {m ι : Type*} {d : ι → ℕ} [Fintype ι] (A : Matrix m (SocIdx d) ℝ)
    (b : m → ℝ) (x : SocIdx d → ℝ) : Prop :=
  A *ᵥ x = b ∧ x ∈ productLorentzCone d

/-- Global optimality predicate for the primal conic optimization problem eq. (1). -/
def IsPrimalOptimal {m ι : Type*} {d : ι → ℕ} [Fintype ι] (A : Matrix m (SocIdx d) ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (xStar : SocIdx d → ℝ) : Prop :=
  IsPrimalFeasible A b xStar ∧
    ∀ x : SocIdx d → ℝ, IsPrimalFeasible A b x → c ⬝ᵥ xStar ≤ c ⬝ᵥ x

/-- Indicator function `f : ℝ^n → EReal` of `productLorentzCone d` from Section II-A (eq. (2)). -/
noncomputable def coneIndicator {ι : Type*} (d : ι → ℕ) (x : SocIdx d → ℝ) : EReal := by
  classical
  exact if x ∈ productLorentzCone d then 0 else ⊤

/-- Affine-constrained linear objective `g : ℝ^n → EReal` from Section II-A (eq. (2)). -/
noncomputable def affineObjective {m ι : Type*} {d : ι → ℕ} [Fintype ι]
    (A : Matrix m (SocIdx d) ℝ) (b : m → ℝ) (c : SocIdx d → ℝ) (x : SocIdx d → ℝ) : EReal := by
  classical
  exact if A *ᵥ x = b then ((c ⬝ᵥ x : ℝ) : EReal) else ⊤

/-- **KKT linear system characterization of `prox_{μ⁻¹ g}(w₀)` (eq. (5), )**:
if `μ > 0`, `A *ᵥ w = b`, and `w + Aᵀ *ᵥ ν = w₀ - μ⁻¹ • c`, then `w` uniquely minimizes
`μ⁻¹ * (c ⬝ᵥ x) + (1 / 2) * ‖x - w₀‖₂²` over all `x` satisfying `A *ᵥ x = b`. -/
theorem isMin_proxAffine_of_kkt {m ι : Type*} {d : ι → ℕ} [Fintype m] [Fintype ι]
    (A : Matrix m (SocIdx d) ℝ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (w₀ w : SocIdx d → ℝ) (ν : m → ℝ) (hfeas : A *ᵥ w = b)
    (hstat : w + Aᵀ *ᵥ ν = w₀ - μ⁻¹ • c) {x : SocIdx d → ℝ} (hx : A *ᵥ x = b) :
    μ⁻¹ * (c ⬝ᵥ w) + (1 / 2) * ‖WithLp.toLp 2 (w - w₀)‖ ^ 2 ≤
      μ⁻¹ * (c ⬝ᵥ x) + (1 / 2) * ‖WithLp.toLp 2 (x - w₀)‖ ^ 2 := by
  have hgrad : w - w₀ + μ⁻¹ • c = -(Aᵀ *ᵥ ν) := by
    have h1 := congrArg (fun u ↦ u - w₀ + μ⁻¹ • c - Aᵀ *ᵥ ν) hstat
    abel_nf at h1 ⊢
    exact h1
  have horth : (w - w₀ + μ⁻¹ • c) ⬝ᵥ (x - w) = 0 := by
    rw [hgrad, neg_dotProduct, dotProduct_comm (Aᵀ *ᵥ ν), dotProduct_transpose_mulVec, mulVec_sub,
      hx, hfeas, sub_self, dotProduct_zero, neg_zero]
  have hexp :
      μ⁻¹ * (c ⬝ᵥ x) + (1 / 2) * ‖WithLp.toLp 2 (x - w₀)‖ ^ 2 =
        μ⁻¹ * (c ⬝ᵥ w) + (1 / 2) * ‖WithLp.toLp 2 (w - w₀)‖ ^ 2 +
          (w - w₀ + μ⁻¹ • c) ⬝ᵥ (x - w) +
          (1 / 2) * ‖WithLp.toLp 2 (x - w)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, dotProduct, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have _ := hμ
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (x - w)‖ ^ 2 := by positivity
  linarith

/-- Feasibility predicate for the UV-split conic reformulation eq. (10):
`U *ᵥ y = b`, `y = Vᵀ *ᵥ x`, `z = x`, and `z ∈ productLorentzCone d`. -/
def IsUVSplitFeasible {m o ι : Type*} {d : ι → ℕ} [Fintype o] [Fintype ι]
    (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ)
    (x : SocIdx d → ℝ) (y : o → ℝ) (z : SocIdx d → ℝ) : Prop :=
  U *ᵥ y = b ∧ y = Vᵀ *ᵥ x ∧ z = x ∧ z ∈ productLorentzCone d

/-- Global optimality predicate for the UV-split conic reformulation eq. (10). -/
def IsUVSplitOptimal {m o ι : Type*} {d : ι → ℕ} [Fintype o] [Fintype ι]
    (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ) (c : SocIdx d → ℝ)
    (xStar : SocIdx d → ℝ) (yStar : o → ℝ) (zStar : SocIdx d → ℝ) : Prop :=
  IsUVSplitFeasible U V b xStar yStar zStar ∧
    ∀ x y z, IsUVSplitFeasible U V b x y z → c ⬝ᵥ xStar ≤ c ⬝ᵥ x

/-- **Equivalence of feasible sets between eq. (10) and eq. (1)** whenever `A = U * Vᵀ`. -/
theorem isUVSplitFeasible_iff_isPrimalFeasible {m o ι : Type*} {d : ι → ℕ} [Fintype o]
    [Fintype ι] {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ)
    (x : SocIdx d → ℝ) (y : o → ℝ) (z : SocIdx d → ℝ) :
    IsUVSplitFeasible U V b x y z ↔
      y = Vᵀ *ᵥ x ∧ z = x ∧ IsPrimalFeasible A b x := by
  unfold IsUVSplitFeasible IsPrimalFeasible
  constructor
  · rintro ⟨hUy, hy, hz, hzK⟩
    refine ⟨hy, hz, ?_, hz ▸ hzK⟩
    rw [hA, ← mulVec_mulVec, ← hy, hUy]
  · rintro ⟨hy, hz, hAx, hxK⟩
    refine ⟨?_, hy, hz, hz.symm ▸ hxK⟩
    rw [hy, mulVec_mulVec, ← hA, hAx]

/-- **Equivalence of optimal solutions between eq. (10) and eq. (1)** whenever `A = U * Vᵀ`. -/
theorem isUVSplitOptimal_iff_isPrimalOptimal {m o ι : Type*} {d : ι → ℕ} [Fintype o]
    [Fintype ι] {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ)
    (xStar : SocIdx d → ℝ) (yStar : o → ℝ) (zStar : SocIdx d → ℝ) :
    IsUVSplitOptimal U V b c xStar yStar zStar ↔
      yStar = Vᵀ *ᵥ xStar ∧ zStar = xStar ∧ IsPrimalOptimal A b c xStar := by
  unfold IsUVSplitOptimal IsPrimalOptimal
  rw [isUVSplitFeasible_iff_isPrimalFeasible hA]
  constructor
  · rintro ⟨⟨hy, hz, hfeas⟩, hmin⟩
    refine ⟨hy, hz, hfeas, fun x hx ↦ ?_⟩
    exact hmin x (Vᵀ *ᵥ x) x
      ((isUVSplitFeasible_iff_isPrimalFeasible hA b x _ x).mpr ⟨rfl, rfl, hx⟩)
  · rintro ⟨hy, hz, hfeas, hmin⟩
    refine ⟨⟨hy, hz, hfeas⟩, fun x y z hxyz ↦ ?_⟩
    exact hmin x ((isUVSplitFeasible_iff_isPrimalFeasible hA b x y z).mp hxyz).2.2

end ProblemFormulations

end Papers.arxiv_2203_05027
