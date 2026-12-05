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
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Monoid

/-!
# Multivariate Fractal Interpolation Functions and α-Fractal Functions

This module constructs the affine coordinate contractions, the Read-Bajraktarević contraction
operator on `C(UnitCube q, ℝ)`, multivariate fractal interpolation functions (FIFs), affine-in-z
multivariate FIFs, and multivariate `α`-fractal functions.

## Main definitions and results
* `affineContractionMap`, `affineContractionNet`: affine coordinate contractions with alternating
  endpoint orientation.
* `MultivariateFIFData.rbOp`: the Read-Bajraktarević operator on `C(UnitCube q, ℝ)` and its
  contraction property `MultivariateFIFData.contractingWith_rbOp`.
* `MultivariateFIFData.fifFunction`, `theorem_3_1_matching`: existence and uniqueness of the
  continuous multivariate fractal interpolation function whose graph is the IFS attractor.
* `AffineVertFIFData`: affine-in-z multivariate FIF data and self-referential equation.
* `AlphaFractalData.alphaFractal`, `theorem_3_3_alphaFractal`: existence, uniqueness, and
  self-referential equation for multivariate `α`-fractal functions.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal
open Set Metric ContinuousMap

public section

/-! ### Repaired Affine Contractions and ContractionNet Helpers -/

/-- The affine coordinate contraction `u_{k, i_k}(x) = a_{k, i_k} x + b_{k, i_k}` on `[0, 1]`
with alternating endpoint orientation and contraction factor equal to the subinterval width. -/
noncomputable def affineContractionMap {M : ℕ} (P : GridPartition M) (i : Fin M) :
    ContractionMap P i where
  toFun := affineMap P i
  invFun y := (y - affineIntercept P i) / affineSlope P i
  mapsTo x hx := by
    have hlt : P.node i.castSucc < P.node i.succ := P.strictMono Fin.castSucc_lt_succ
    rw [GridPartition.mem_subinterval_iff, affineMap_apply, affineSlope_def, affineIntercept_def]
    split_ifs <;> constructor <;> nlinarith [hx.1, hx.2]
  inv_mapsTo y hy := by
    have hlt : P.node i.castSucc < P.node i.succ := P.strictMono Fin.castSucc_lt_succ
    have hpos : 0 < P.node i.succ - P.node i.castSucc := sub_pos.mpr hlt
    rw [GridPartition.mem_subinterval_iff] at hy
    rw [mem_Icc, affineSlope_def, affineIntercept_def]
    split_ifs
    · exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hy.2 _)⟩
    · have hrew : (y - P.node i.succ) / (P.node i.castSucc - P.node i.succ) =
          (P.node i.succ - y) / (P.node i.succ - P.node i.castSucc) := by
        rw [← neg_sub (P.node i.succ) y, ← neg_sub (P.node i.succ) (P.node i.castSucc),
          neg_div_neg_eq]
      dsimp only
      rw [hrew]
      exact ⟨div_nonneg (sub_nonneg.mpr hy.2) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_left hy.1 _)⟩
  left_inv x _ := by
    rw [affineMap_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ (affineSlope_ne_zero P i)]
  right_inv y _ := by
    rw [affineMap_apply, mul_div_cancel₀ _ (affineSlope_ne_zero P i), sub_add_cancel]
  continuousOn := by
    have hfun : affineMap P i = fun x => affineSlope P i * x + affineIntercept P i :=
      funext (affineMap_apply P i)
    rw [hfun]
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  inv_continuousOn :=
    ((continuous_id.sub continuous_const).div_const (affineSlope P i)).continuousOn
  zero_eq := by
    rw [affineMap_apply, mul_zero, zero_add, affineIntercept_def]
    split_ifs with he
    · rw [etaParity_zero_of_even he]
    · rw [etaParity_zero_of_odd (Nat.not_even_iff_odd.mp he)]
  one_eq := by
    rw [affineMap_apply, mul_one, affineSlope_def, affineIntercept_def]
    split_ifs with he
    · rw [etaParity_last_of_even P.pos_M he]; ring
    · rw [etaParity_last_of_odd P.pos_M (Nat.not_even_iff_odd.mp he)]; ring
  rate := P.width i
  rate_pos := P.width_pos i
  rate_lt_one := P.width_lt_one i
  lipschitz x _ y _ := by
    rw [affineMap_apply, affineMap_apply,
      show affineSlope P i * x + affineIntercept P i -
          (affineSlope P i * y + affineIntercept P i) = affineSlope P i * (x - y) by ring,
      abs_mul, abs_affineSlope P i]

lemma affineContractionMap_toFun_eq {M : ℕ} (P : GridPartition M) (i : Fin M) :
    (affineContractionMap P i).toFun = affineMap P i := by
  rfl

@[simp] lemma affineContractionMap_toFun {M : ℕ} (P : GridPartition M) (i : Fin M) (x : ℝ) :
    (affineContractionMap P i).toFun x = affineSlope P i * x + affineIntercept P i :=
  affineMap_apply P i x

@[simp] lemma affineContractionMap_invFun {M : ℕ} (P : GridPartition M) (i : Fin M) (y : ℝ) :
    (affineContractionMap P i).invFun y = (y - affineIntercept P i) / affineSlope P i := by
  rfl

@[simp] lemma affineContractionMap_rate {M : ℕ} (P : GridPartition M) (i : Fin M) :
    (affineContractionMap P i).rate = P.width i := by
  rfl

/-- Adjacent coordinate contractions agree on the inverse image of their shared interior grid node:
both send the shared node to `1` when `i.val` is even and to `0` when `i.val` is odd. -/
lemma ContractionMap.invFun_adj_eq {M : ℕ} {P : GridPartition M} {i : Fin M}
    (hi : i.val + 1 < M) (u₁ : ContractionMap P i)
    (u₂ : ContractionMap P ⟨i.val + 1, hi⟩) :
    u₁.invFun (P.node i.succ) = u₂.invFun (P.node i.succ) := by
  let j : Fin M := ⟨i.val + 1, hi⟩
  have hj_cast : j.castSucc = i.succ := Fin.ext rfl
  by_cases he : Even i.val
  · have hodd : Odd j.val := by
      rcases he with ⟨m, hm⟩
      exact ⟨m, by change i.val + 1 = 2 * m + 1; omega⟩
    have h1 : u₁.toFun 1 = P.node i.succ := by
      rw [u₁.one_eq, etaParity_last_of_even P.pos_M he]
    have h2 : u₂.toFun 1 = P.node i.succ := by
      rw [u₂.one_eq, etaParity_last_of_odd P.pos_M hodd, hj_cast]
    calc u₁.invFun (P.node i.succ)
        = u₁.invFun (u₁.toFun 1) := by rw [h1]
      _ = 1 := u₁.left_inv 1 ⟨zero_le_one, le_rfl⟩
      _ = u₂.invFun (u₂.toFun 1) := (u₂.left_inv 1 ⟨zero_le_one, le_rfl⟩).symm
      _ = u₂.invFun (P.node i.succ) := by rw [h2]
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp he
    have he2 : Even j.val := by
      rcases hodd with ⟨m, hm⟩
      exact ⟨m + 1, by change i.val + 1 = (m + 1) + (m + 1); omega⟩
    have h1 : u₁.toFun 0 = P.node i.succ := by
      rw [u₁.zero_eq, etaParity_zero_of_odd hodd]
    have h2 : u₂.toFun 0 = P.node i.succ := by
      rw [u₂.zero_eq, etaParity_zero_of_even he2, hj_cast]
    calc u₁.invFun (P.node i.succ)
        = u₁.invFun (u₁.toFun 0) := by rw [h1]
      _ = 0 := u₁.left_inv 0 ⟨le_rfl, zero_le_one⟩
      _ = u₂.invFun (u₂.toFun 0) := (u₂.left_inv 0 ⟨le_rfl, zero_le_one⟩).symm
      _ = u₂.invFun (P.node i.succ) := by rw [h2]

private lemma subinterval_inter_adj {M : ℕ} {P : GridPartition M} {i₁ i₂ : Fin M} {y : ℝ}
    (h1 : y ∈ P.subinterval i₁) (h2 : y ∈ P.subinterval i₂) (hlt : i₁.val < i₂.val) :
    i₂.val = i₁.val + 1 ∧ y = P.node i₁.succ := by
  rw [GridPartition.mem_subinterval_iff] at h1 h2
  have hle_idx : i₂.castSucc ≤ i₁.succ := P.strictMono.le_iff_le.mp (le_trans h2.1 h1.2)
  have heq_val : i₂.val = i₁.val + 1 := by
    have : i₂.val ≤ i₁.val + 1 := hle_idx
    omega
  have hcast_eq : i₂.castSucc = i₁.succ := Fin.ext heq_val
  rw [hcast_eq] at h2
  exact ⟨heq_val, le_antisymm h1.2 h2.1⟩

private lemma continuous_unitCube_coord {q : ℕ} (k : Fin q) :
    Continuous (fun x : UnitCube q => x.1 k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) k).comp continuous_subtype_val

section NetTheory

variable {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}

/-- The coordinate-wise affine contraction net on a rectangular grid `Δ`. -/
noncomputable def affineContractionNet (Δ : GridNet q M) : ContractionNet Δ where
  coord k i := affineContractionMap (Δ.part k) i

@[simp] lemma affineContractionNet_coord (Δ : GridNet q M) (k : Fin q) (i : Fin (M k)) :
    (affineContractionNet Δ).coord k i = affineContractionMap (Δ.part k) i := by
  rfl

/-- Each product contraction `U.mapBox i : UnitCube q → UnitCube q` is continuous. -/
lemma ContractionNet.continuous_mapBox (U : ContractionNet Δ) (i : MultiIdx M) :
    Continuous (U.mapBox i) := by
  refine Continuous.subtype_mk ?_ _
  have hval : (fun x : UnitCube q => (U.mapBox i x).1) =
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm ∘
        fun (x : UnitCube q) (k : Fin q) => (U.coord k (i k)).toFun (x.1 k) := by
    funext x; ext k; exact U.mapBox_apply i x k
  rw [hval]
  refine (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
  exact continuous_pi fun k =>
    (U.coord k (i k)).continuousOn.comp_continuous (continuous_unitCube_coord k) (fun x => x.2 k)

/-- Each inverse box map `U.invBox i` is continuous on the sub-cell `Δ.cellBox i`. -/
lemma ContractionNet.continuousOn_invBox (U : ContractionNet Δ) (i : MultiIdx M) :
    ContinuousOn (U.invBox i) (Δ.cellBox i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hval : (fun x : Δ.cellBox i => (U.invBox i x.1).1) =
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm ∘
        fun (x : Δ.cellBox i) (k : Fin q) => (U.coord k (i k)).invFun (x.1.1 k) := by
    funext x; ext k; exact U.invBox_apply_of_mem x.2 k
  rw [hval]
  refine (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
  refine continuous_pi fun k => ?_
  exact (U.coord k (i k)).inv_continuousOn.comp_continuous
    ((continuous_unitCube_coord k).comp continuous_subtype_val)
    (fun x => (GridNet.mem_cellBox_iff Δ i).mp x.2 k)

/-- The grid point embedding `Δ.gridPoint` is injective. -/
lemma GridNet.gridPoint_injective (Δ : GridNet q M) : Function.Injective Δ.gridPoint := by
  intro j₁ j₂ h
  funext k
  have hk : (Δ.part k).node (j₁ k) = (Δ.part k).node (j₂ k) := by
    simpa only [GridNet.gridPoint_apply] using congrArg (fun x : UnitCube q => x.1 k) h
  exact (Δ.part k).strictMono.injective hk

/-- Each product contraction maps corner grid points to the parity-indexed vertices of the
corresponding sub-cell. -/
lemma ContractionNet.mapBox_gridPoint_corner (U : ContractionNet Δ) (i : MultiIdx M)
    {j : NodeIdx M} (hj : IsCornerIdx j) :
    U.mapBox i (Δ.gridPoint j) = Δ.gridPoint (fun k => etaParity (i k) (j k)) := by
  rw [isCornerIdx_def] at hj
  ext k
  rw [U.mapBox_apply, GridNet.gridPoint_apply, GridNet.gridPoint_apply]
  rcases hj k with h0 | hM
  · rw [show j k = 0 from Fin.ext h0, (Δ.part k).zero_eq, (U.coord k (i k)).zero_eq]
  · rw [show j k = ⟨M k, Nat.lt_succ_self (M k)⟩ from Fin.ext hM,
      (Δ.part k).last_eq, (U.coord k (i k)).one_eq]

/-- Every grid node of `Δ` is the image of some corner grid node under `U.mapBox i` for a
sub-cell `i` containing that node. -/
lemma ContractionNet.invBox_gridPoint_eq_corner (U : ContractionNet Δ) (j : NodeIdx M) :
    ∃ (i : MultiIdx M) (j' : NodeIdx M),
      IsCornerIdx j' ∧ Δ.gridPoint j ∈ Δ.cellBox i ∧
        U.mapBox i (Δ.gridPoint j') = Δ.gridPoint j := by
  have hcoord : ∀ k : Fin q, ∃ (ik : Fin (M k)) (jk' : Fin (M k + 1)),
      (jk'.val = 0 ∨ jk'.val = M k) ∧ etaParity ik jk' = j k := by
    intro k
    by_cases hlt : (j k).val < M k
    · let ik : Fin (M k) := ⟨(j k).val, hlt⟩
      have hcast : ik.castSucc = j k := Fin.ext rfl
      by_cases he : Even ik.val
      · exact ⟨ik, 0, Or.inl rfl, by rw [etaParity_zero_of_even he, hcast]⟩
      · exact ⟨ik, ⟨M k, Nat.lt_succ_self (M k)⟩, Or.inr rfl,
          by rw [etaParity_last_of_odd (Δ.part k).pos_M (Nat.not_even_iff_odd.mp he), hcast]⟩
    · have hval : (j k).val = M k := by have := (j k).isLt; omega
      let ik : Fin (M k) := ⟨M k - 1, Nat.sub_lt (Δ.part k).pos_M Nat.one_pos⟩
      have hsucc : ik.succ = j k := by
        apply Fin.ext; change M k - 1 + 1 = (j k).val; have := (Δ.part k).pos_M; omega
      by_cases he : Even ik.val
      · exact ⟨ik, ⟨M k, Nat.lt_succ_self (M k)⟩, Or.inr rfl,
          by rw [etaParity_last_of_even (Δ.part k).pos_M he, hsucc]⟩
      · exact ⟨ik, 0, Or.inl rfl,
          by rw [etaParity_zero_of_odd (Nat.not_even_iff_odd.mp he), hsucc]⟩
  choose i j' hj' heta using hcoord
  have hcorner : IsCornerIdx j' := by rw [isCornerIdx_def]; exact hj'
  have hmap : U.mapBox i (Δ.gridPoint j') = Δ.gridPoint j := by
    rw [U.mapBox_gridPoint_corner i hcorner]; congr 1; exact funext heta
  exact ⟨i, j', hcorner, hmap ▸ U.mapBox_mem_cellBox i (Δ.gridPoint j'), hmap⟩

/-- If a point lies in two sub-cells of `Δ`, the corresponding inverse box maps agree at it. -/
lemma ContractionNet.invBox_eq_of_mem_inter (U : ContractionNet Δ)
    {i₁ i₂ : MultiIdx M} {x : UnitCube q}
    (h1 : x ∈ Δ.cellBox i₁) (h2 : x ∈ Δ.cellBox i₂) :
    U.invBox i₁ x = U.invBox i₂ x := by
  ext k
  rw [U.invBox_apply_of_mem h1 k, U.invBox_apply_of_mem h2 k]
  have h1k := (GridNet.mem_cellBox_iff Δ i₁).mp h1 k
  have h2k := (GridNet.mem_cellBox_iff Δ i₂).mp h2 k
  rcases lt_trichotomy (i₁ k).val (i₂ k).val with hlt | heq | hgt
  · obtain ⟨hsucc, hnode⟩ := subinterval_inter_adj h1k h2k hlt
    rw [hnode, show i₂ k = ⟨(i₁ k).val + 1, hsucc ▸ (i₂ k).isLt⟩ from Fin.ext hsucc]
    exact ContractionMap.invFun_adj_eq (hsucc ▸ (i₂ k).isLt)
      (U.coord k (i₁ k)) (U.coord k ⟨(i₁ k).val + 1, hsucc ▸ (i₂ k).isLt⟩)
  · rw [show i₁ k = i₂ k from Fin.ext heq]
  · obtain ⟨hsucc, hnode⟩ := subinterval_inter_adj h2k h1k hgt
    rw [hnode, show i₁ k = ⟨(i₂ k).val + 1, hsucc ▸ (i₁ k).isLt⟩ from Fin.ext hsucc]
    exact (ContractionMap.invFun_adj_eq (hsucc ▸ (i₁ k).isLt)
      (U.coord k (i₂ k)) (U.coord k ⟨(i₂ k).val + 1, hsucc ▸ (i₁ k).isLt⟩)).symm

/-- Each sub-cell `Δ.cellBox i` is a closed subset of `UnitCube q`. -/
lemma GridNet.isClosed_cellBox (Δ : GridNet q M) (i : MultiIdx M) :
    IsClosed (Δ.cellBox i) := by
  have heq : Δ.cellBox i =
      ⋂ k : Fin q, (fun x : UnitCube q => x.1 k) ⁻¹' (Δ.part k).subinterval (i k) := by
    ext x; simp only [GridNet.mem_cellBox_iff, mem_iInter, mem_preimage]
  rw [heq]
  refine isClosed_iInter fun k => ?_
  rw [GridPartition.subinterval_def]
  exact isClosed_Icc.preimage (continuous_unitCube_coord k)

/-! ### Overlap Consistency, Read-Bajraktarević Operator, and Existence/Uniqueness of FIFs -/

variable {U : ContractionNet Δ}

/-- On any overlap of two sub-cells `Δ.cellBox i₁` and `Δ.cellBox i₂`, the vertical maps
`D.F i₁` and `D.F i₂` agree when evaluated at the common inverse image. -/
lemma MultivariateFIFData.F_eq_of_mem_inter (D : MultivariateFIFData U)
    {i₁ i₂ : MultiIdx M} {x : UnitCube q}
    (h1 : x ∈ Δ.cellBox i₁) (h2 : x ∈ Δ.cellBox i₂) (z : ℝ) :
    D.F i₁ (U.invBox i₁ x, z) = D.F i₂ (U.invBox i₂ x, z) := by
  rw [← U.invBox_eq_of_mem_inter h1 h2]
  let y := U.invBox i₁ x
  let step : ℕ → MultiIdx M := fun m k => if k.val < m then i₂ k else i₁ k
  have hstep : ∀ m ≤ q, D.F i₁ (y, z) = D.F (step m) (y, z) := by
    intro m hm
    induction m with
    | zero =>
      rw [show step 0 = i₁ from funext fun k => by simp [step]]
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      let k : Fin q := ⟨m, hm⟩
      have hupd : step (m + 1) = Function.update (step m) k (i₂ k) := by
        funext l
        by_cases hlk : l = k
        · subst hlk; simp [step, k]
        · have hne : l.val ≠ m := fun h => hlk (Fin.ext h)
          have hiff : l.val < m + 1 ↔ l.val < m := by omega
          simp [step, Function.update, hlk, hiff]
      have hsmk : step m k = i₁ k := by simp [step, k]
      have h1k := (GridNet.mem_cellBox_iff Δ i₁).mp h1 k
      have h2k := (GridNet.mem_cellBox_iff Δ i₂).mp h2 k
      rw [hupd]
      rcases lt_trichotomy (i₁ k).val (i₂ k).val with hlt | heq | hgt
      · obtain ⟨hsucc, hnode⟩ := subinterval_inter_adj h1k h2k hlt
        have hklt : (step m k).val + 1 < M k := by rw [hsmk, ← hsucc]; exact (i₂ k).isLt
        have hi2 : i₂ k = ⟨(step m k).val + 1, hklt⟩ := Fin.ext (by simp [hsmk, hsucc])
        have hyk : y.1 k = (U.coord k (step m k)).invFun ((Δ.part k).node (step m k).succ) := by
          rw [hsmk]; exact (U.invBox_apply_of_mem h1 k).trans (by rw [hnode])
        rw [hi2]
        exact D.matching_cond (step m) k hklt y z hyk
      · rw [show i₂ k = step m k by rw [hsmk]; exact Fin.ext heq.symm, Function.update_eq_self]
      · obtain ⟨hsucc, hnode⟩ := subinterval_inter_adj h2k h1k hgt
        let j : MultiIdx M := Function.update (step m) k (i₂ k)
        have hjk : j k = i₂ k := Function.update_self k (i₂ k) (step m)
        have hklt : (j k).val + 1 < M k := by rw [hjk, ← hsucc]; exact (i₁ k).isLt
        have hjupd : Function.update j k ⟨(j k).val + 1, hklt⟩ = step m := by
          funext l
          by_cases hlk : l = k
          · subst hlk; rw [Function.update_self, hsmk]; exact Fin.ext (by simp [hjk, hsucc])
          · simp [j, Function.update, hlk]
        have hyk : y.1 k = (U.coord k (j k)).invFun ((Δ.part k).node (j k).succ) := by
          rw [hjk, show y = U.invBox i₂ x from U.invBox_eq_of_mem_inter h1 h2]
          exact (U.invBox_apply_of_mem h2 k).trans (by rw [hnode])
        have hmatch := D.matching_cond j k hklt y z hyk
        rw [hjupd] at hmatch
        exact hmatch.symm
  rw [← show step q = i₂ from funext fun k => by simp [step, k.isLt]]
  exact hstep q le_rfl

private noncomputable def rbOpFun (D : MultivariateFIFData U) (g : C(UnitCube q, ℝ))
    (x : UnitCube q) : ℝ :=
  let i := (Δ.exists_cellBox_mem x).choose
  D.F i (U.invBox i x, g (U.invBox i x))

private lemma rbOpFun_eq_of_mem (D : MultivariateFIFData U) (g : C(UnitCube q, ℝ))
    {i : MultiIdx M} {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    rbOpFun D g x = D.F i (U.invBox i x, g (U.invBox i x)) := by
  let i₀ := (Δ.exists_cellBox_mem x).choose
  have hi₀ : x ∈ Δ.cellBox i₀ := (Δ.exists_cellBox_mem x).choose_spec
  change D.F i₀ (U.invBox i₀ x, g (U.invBox i₀ x)) = D.F i (U.invBox i x, g (U.invBox i x))
  have hinv : U.invBox i₀ x = U.invBox i x := U.invBox_eq_of_mem_inter hi₀ hx
  rw [hinv]
  have hF := D.F_eq_of_mem_inter hi₀ hx (g (U.invBox i x))
  rw [hinv] at hF
  exact hF

private lemma continuous_rbOpFun (D : MultivariateFIFData U) (g : C(UnitCube q, ℝ)) :
    Continuous (rbOpFun D g) := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hcov : (rbOpFun D g) ⁻¹' C = ⋃ i : MultiIdx M, (Δ.cellBox i ∩ (rbOpFun D g) ⁻¹' C) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun hx => let ⟨i, hi⟩ := Δ.exists_cellBox_mem x; ⟨i, hi, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  rw [hcov]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hpiece : ContinuousOn (fun x => D.F i (U.invBox i x, g (U.invBox i x))) (Δ.cellBox i) :=
    (D.continuous_F i).comp_continuousOn
      ((U.continuousOn_invBox i).prodMk
        (g.continuous.comp_continuousOn (U.continuousOn_invBox i)))
  exact (hpiece.congr fun x hx => rbOpFun_eq_of_mem D g hx).preimage_isClosed_of_isClosed
    (Δ.isClosed_cellBox i) hC

/-- The Read-Bajraktarević operator `T : C(UnitCube q, ℝ) → C(UnitCube q, ℝ)` associated with
a multivariate fractal interpolation IFS. -/
noncomputable def MultivariateFIFData.rbOp (D : MultivariateFIFData U) (g : C(UnitCube q, ℝ)) :
    C(UnitCube q, ℝ) :=
  ⟨rbOpFun D g, continuous_rbOpFun D g⟩

/-- Evaluation of the Read-Bajraktarević operator on a point in sub-cell `Δ.cellBox i`. -/
lemma MultivariateFIFData.rbOp_apply_of_mem (D : MultivariateFIFData U) (g : C(UnitCube q, ℝ))
    {i : MultiIdx M} {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    D.rbOp g x = D.F i (U.invBox i x, g (U.invBox i x)) :=
  rbOpFun_eq_of_mem D g hx

/-- Evaluation of the Read-Bajraktarević operator at `U.mapBox i y`. -/
@[simp] lemma MultivariateFIFData.rbOp_apply_mapBox (D : MultivariateFIFData U)
    (g : C(UnitCube q, ℝ)) (i : MultiIdx M) (y : UnitCube q) :
    D.rbOp g (U.mapBox i y) = D.F i (y, g y) := by
  rw [D.rbOp_apply_of_mem g (U.mapBox_mem_cellBox i y), U.invBox_mapBox]

/-- The uniform vertical contraction constant `γ_max = max_i γ_i < 1`. -/
noncomputable def MultivariateFIFData.maxGamma (D : MultivariateFIFData U) : ℝ≥0 :=
  Finset.univ.sup fun i : MultiIdx M => Real.toNNReal (D.gamma i)

lemma MultivariateFIFData.maxGamma_def (D : MultivariateFIFData U) :
    D.maxGamma = Finset.univ.sup fun i : MultiIdx M => Real.toNNReal (D.gamma i) := by
  rfl

lemma MultivariateFIFData.maxGamma_lt_one (D : MultivariateFIFData U) : D.maxGamma < 1 := by
  rw [MultivariateFIFData.maxGamma_def, Finset.sup_lt_iff zero_lt_one]
  intro i _
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (D.gamma_pos i).le, NNReal.coe_one]
  exact D.gamma_lt_one i

lemma MultivariateFIFData.gamma_le_maxGamma (D : MultivariateFIFData U) (i : MultiIdx M) :
    D.gamma i ≤ (D.maxGamma : ℝ) := by
  have h1 : Real.toNNReal (D.gamma i) ≤ D.maxGamma :=
    Finset.le_sup (f := fun j : MultiIdx M => Real.toNNReal (D.gamma j)) (Finset.mem_univ i)
  rw [← Real.coe_toNNReal (D.gamma i) (D.gamma_pos i).le]
  exact_mod_cast h1

/-- The Read-Bajraktarević operator is a contraction on `C(UnitCube q, ℝ)` with contraction
constant `D.maxGamma < 1`. -/
theorem MultivariateFIFData.contractingWith_rbOp (D : MultivariateFIFData U) :
    ContractingWith D.maxGamma D.rbOp := by
  refine ⟨D.maxGamma_lt_one, LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg D.maxGamma.coe_nonneg dist_nonneg)]
  intro x
  obtain ⟨i, hx⟩ := Δ.exists_cellBox_mem x
  rw [D.rbOp_apply_of_mem g₁ hx, D.rbOp_apply_of_mem g₂ hx, Real.dist_eq]
  calc |D.F i (U.invBox i x, g₁ (U.invBox i x)) - D.F i (U.invBox i x, g₂ (U.invBox i x))|
      ≤ D.gamma i * |g₁ (U.invBox i x) - g₂ (U.invBox i x)| :=
        D.vertical_contraction i (U.invBox i x) _ _
    _ = D.gamma i * dist (g₁ (U.invBox i x)) (g₂ (U.invBox i x)) := by rw [Real.dist_eq]
    _ ≤ (D.maxGamma : ℝ) * dist g₁ g₂ :=
        mul_le_mul (D.gamma_le_maxGamma i) (ContinuousMap.dist_apply_le_dist _)
          dist_nonneg D.maxGamma.coe_nonneg

/-- The unique multivariate fractal interpolation function `𝒜 ∈ C(UnitCube q, ℝ)` obtained as
the fixed point of the Read-Bajraktarević operator. -/
noncomputable def MultivariateFIFData.fifFunction (D : MultivariateFIFData U) :
    C(UnitCube q, ℝ) :=
  D.contractingWith_rbOp.fixedPoint D.rbOp

lemma MultivariateFIFData.fifFunction_def (D : MultivariateFIFData U) :
    D.fifFunction = D.contractingWith_rbOp.fixedPoint D.rbOp := by
  rfl

lemma MultivariateFIFData.fifFunction_fixedPoint (D : MultivariateFIFData U) :
    D.rbOp D.fifFunction = D.fifFunction :=
  D.contractingWith_rbOp.fixedPoint_isFixedPt

/-- Self-referential functional equation satisfied by `D.fifFunction` on each sub-cell. -/
lemma MultivariateFIFData.fifFunction_selfRef (D : MultivariateFIFData U) (i : MultiIdx M)
    {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    D.fifFunction x = D.F i (U.invBox i x, D.fifFunction (U.invBox i x)) :=
  (congrArg (fun g : C(UnitCube q, ℝ) => g x) D.fifFunction_fixedPoint).symm.trans
    (D.rbOp_apply_of_mem D.fifFunction hx)

/-- Self-referential functional equation evaluated at `U.mapBox i y`. -/
lemma MultivariateFIFData.fifFunction_mapBox (D : MultivariateFIFData U) (i : MultiIdx M)
    (y : UnitCube q) :
    D.fifFunction (U.mapBox i y) = D.F i (y, D.fifFunction y) := by
  rw [D.fifFunction_selfRef i (U.mapBox_mem_cellBox i y), U.invBox_mapBox]

private lemma exists_continuous_corner_interpolant (Δ : GridNet q M) (z : NodeIdx M → ℝ) :
    ∃ g₀ : C(UnitCube q, ℝ), ∀ j : NodeIdx M, IsCornerIdx j → g₀ (Δ.gridPoint j) = z j := by
  let cornerNode : (Fin q → Bool) → NodeIdx M :=
    fun b k => if b k then ⟨M k, Nat.lt_succ_self (M k)⟩ else 0
  let gFun : UnitCube q → ℝ := fun x =>
    ∑ b : Fin q → Bool, z (cornerNode b) * ∏ k : Fin q, if b k then x.1 k else 1 - x.1 k
  have hcont : Continuous gFun := by
    refine continuous_finsetSum Finset.univ fun b _ => continuous_const.mul ?_
    refine continuous_finsetProd Finset.univ fun k _ => ?_
    cases b k
    · exact Continuous.sub continuous_const (continuous_unitCube_coord k)
    · exact continuous_unitCube_coord k
  refine ⟨⟨gFun, hcont⟩, fun j hj => ?_⟩
  rw [isCornerIdx_def] at hj
  let b₀ : Fin q → Bool := fun k => decide ((j k).val = M k)
  have hcb₀ : cornerNode b₀ = j := by
    funext k
    rcases hj k with h0 | hM
    · have hne : (j k).val ≠ M k := by have := (Δ.part k).pos_M; omega
      simp only [cornerNode, b₀, decide_eq_true_eq, hne, ↓reduceIte]
      exact (Fin.ext h0).symm
    · simp only [cornerNode, b₀, decide_eq_true_eq, hM, ↓reduceIte]
      exact (Fin.ext hM).symm
  change gFun (Δ.gridPoint j) = z j
  dsimp only [gFun]
  rw [Finset.sum_eq_single b₀]
  · have hprod : (∏ k : Fin q, if b₀ k then (Δ.gridPoint j).1 k else 1 - (Δ.gridPoint j).1 k) =
        1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      rw [GridNet.gridPoint_apply]
      rcases hj k with h0 | hM
      · have hne0 : (0 : ℕ) ≠ M k := by have := (Δ.part k).pos_M; omega
        have hjk : j k = 0 := Fin.ext h0
        simp [b₀, hjk, hne0, (Δ.part k).zero_eq]
      · have hjk : j k = ⟨M k, Nat.lt_succ_self (M k)⟩ := Fin.ext hM
        simp [b₀, hjk, (Δ.part k).last_eq]
    rw [hprod, mul_one, hcb₀]
  · intro b _ hbne
    have hex : ∃ k : Fin q, b k ≠ b₀ k := by
      by_contra hall; push Not at hall; exact hbne (funext hall)
    obtain ⟨k, hk⟩ := hex
    have hzero : (∏ l : Fin q, if b l then (Δ.gridPoint j).1 l else 1 - (Δ.gridPoint j).1 l) =
        0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [GridNet.gridPoint_apply]
      rcases hj k with h0 | hM
      · have hne : (j k).val ≠ M k := by have := (Δ.part k).pos_M; omega
        have hb₀k : b₀ k = false := by simp [b₀, hne]
        have hbk : b k = true := by cases h : b k <;> simp_all
        have hjk : j k = 0 := Fin.ext h0
        simp [hbk, hjk, (Δ.part k).zero_eq]
      · have hb₀k : b₀ k = true := by simp [b₀, hM]
        have hbk : b k = false := by cases h : b k <;> simp_all
        have hjk : j k = ⟨M k, Nat.lt_succ_self (M k)⟩ := Fin.ext hM
        simp [hbk, hjk, (Δ.part k).last_eq]
    rw [hzero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ b₀) h

private lemma rbOp_interpolates_of_corner (D : MultivariateFIFData U) {g : C(UnitCube q, ℝ)}
    (hg : ∀ j : NodeIdx M, IsCornerIdx j → g (Δ.gridPoint j) = D.zData j) (j : NodeIdx M) :
    D.rbOp g (Δ.gridPoint j) = D.zData j := by
  obtain ⟨i, j', hj', _, hmap⟩ := U.invBox_gridPoint_eq_corner j
  have heta : (fun k => etaParity (i k) (j' k)) = j :=
    Δ.gridPoint_injective (by rw [← U.mapBox_gridPoint_corner i hj', hmap])
  rw [← hmap, D.rbOp_apply_mapBox, hg j' hj', D.vertex_cond i j' hj', heta]

/-- The multivariate fractal interpolation function interpolates the prescribed height data at
every grid node of `Δ`. -/
theorem MultivariateFIFData.fifFunction_interpolates (D : MultivariateFIFData U) (j : NodeIdx M) :
    D.fifFunction (Δ.gridPoint j) = D.zData j := by
  let S : Set C(UnitCube q, ℝ) :=
    {g | ∀ j' : NodeIdx M, IsCornerIdx j' → g (Δ.gridPoint j') = D.zData j'}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ j' : {j' : NodeIdx M // IsCornerIdx j'},
        (fun g : C(UnitCube q, ℝ) => g (Δ.gridPoint j'.1)) ⁻¹' {D.zData j'.1} := by
      ext g
      simp only [S, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    rw [heq]
    refine isClosed_iInter fun j' => isClosed_singleton.preimage ?_
    have hlip : LipschitzWith 1 (fun g : C(UnitCube q, ℝ) => g (Δ.gridPoint j'.1)) :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ => by
        simpa using ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) (Δ.gridPoint j'.1)
    exact hlip.continuous
  obtain ⟨g₀, hg₀⟩ := exists_continuous_corner_interpolant Δ D.zData
  have hiter : ∀ n : ℕ, D.rbOp^[n] g₀ ∈ S := by
    intro n
    induction n with
    | zero => exact hg₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun j' _ => rbOp_interpolates_of_corner D ih j'
  have hmem : D.fifFunction ∈ S :=
    hS_closed.mem_of_tendsto (D.contractingWith_rbOp.tendsto_iterate_fixedPoint g₀)
      (Filter.Eventually.of_forall hiter)
  rw [← congrArg (fun g : C(UnitCube q, ℝ) => g (Δ.gridPoint j)) D.fifFunction_fixedPoint]
  exact rbOp_interpolates_of_corner D hmem j

/-- The graph of `D.fifFunction` is invariant under the set-level Hutchinson operator of the
IFS `D.ifsMap`. -/
theorem MultivariateFIFData.graph_fifFunction_attractor (D : MultivariateFIFData U) :
    graph D.fifFunction = Dynamics.setHutchinsonOp D.ifsMap (graph D.fifFunction) := by
  ext ⟨x, z⟩
  rw [mem_graph_iff, Dynamics.mem_setHutchinsonOp_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hx : x = u.1 := congrArg Prod.fst hu
    have hz : z = D.fifFunction u := congrArg Prod.snd hu
    subst hx hz
    obtain ⟨i, hi⟩ := Δ.exists_cellBox_mem u
    refine ⟨i, ((U.invBox i u).1, D.fifFunction (U.invBox i u)), mk_mem_graph _ _, ?_⟩
    rw [D.ifsMap_apply_of_mem, U.mapBox_invBox hi, ← D.fifFunction_selfRef i hi]
  · rintro ⟨i, p, hp, hmap⟩
    rw [mem_graph_iff] at hp
    obtain ⟨y, rfl⟩ := hp
    rw [D.ifsMap_apply_of_mem] at hmap
    exact ⟨U.mapBox i y, by rw [← hmap, D.fifFunction_mapBox i y]⟩

/-- Existence and uniqueness of a continuous multivariate fractal interpolation function whose
graph is the invariant set of the IFS `D.ifsMap`. -/
theorem theorem_3_1_matching (D : MultivariateFIFData U) :
    ∃! A : C(UnitCube q, ℝ),
      (∀ j : NodeIdx M, A (Δ.gridPoint j) = D.zData j) ∧
        graph A = Dynamics.setHutchinsonOp D.ifsMap (graph A) := by
  refine ⟨D.fifFunction, ⟨D.fifFunction_interpolates, D.graph_fifFunction_attractor⟩, ?_⟩
  rintro A ⟨_, hgraph⟩
  refine D.contractingWith_rbOp.fixedPoint_unique ?_
  ext x
  obtain ⟨i, hx⟩ := Δ.exists_cellBox_mem x
  have hmem : D.ifsMap i ((U.invBox i x).1, A (U.invBox i x)) ∈
      Dynamics.setHutchinsonOp D.ifsMap (graph A) :=
    Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, _, mk_mem_graph A (U.invBox i x), rfl⟩
  rw [← hgraph, D.ifsMap_apply_of_mem, U.mapBox_invBox hx, mem_graph_iff] at hmem
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨hux, hval⟩ := Prod.mk.inj hu
  rw [D.rbOp_apply_of_mem A hx, hval, Subtype.ext hux]

/-! ### Affine-in-z Multivariate Fractal Interpolation Functions -/

/-- Data for an affine-in-`z` multivariate fractal interpolation surface with vertical scaling
factor `delta` (`|delta| < 1`) and continuous offset functions `B i`. -/
structure AffineVertFIFData (U : ContractionNet Δ) where
  /-- Prescribed interpolation heights at all grid nodes. -/
  zData : NodeIdx M → ℝ
  /-- Uniform vertical scaling factor `δ` with `|δ| < 1`. -/
  delta : ℝ
  abs_delta_lt_one : |delta| < 1
  /-- Continuous vertical offset functions `ℬ_{i_1...i_q} ∈ C(I^q)`. -/
  B : MultiIdx M → C(UnitCube q, ℝ)
  B_vertex : ∀ (i : MultiIdx M) (j : NodeIdx M), IsCornerIdx j →
    B i (Δ.gridPoint j) = zData (fun k => etaParity (i k) (j k)) - delta * zData j
  B_matching : ∀ (i : MultiIdx M) (k : Fin q) (hk : (i k).val + 1 < M k) (x : UnitCube q),
    x.1 k = (U.coord k (i k)).invFun ((Δ.part k).node (i k).succ) →
    B i x = B (Function.update i k ⟨(i k).val + 1, hk⟩) x

/-- Conversion of affine-in-`z` FIF data to general `MultivariateFIFData` with vertical
contraction rate `(|δ| + 1) / 2 ∈ (0, 1)`. -/
noncomputable def AffineVertFIFData.toMultivariateFIFData (D : AffineVertFIFData U) :
    MultivariateFIFData U where
  zData := D.zData
  F i p := D.delta * p.2 + D.B i p.1
  continuous_F i :=
    (continuous_const.mul continuous_snd).add ((D.B i).continuous.comp continuous_fst)
  gamma _ := (|D.delta| + 1) / 2
  gamma_pos _ := by linarith [abs_nonneg D.delta]
  gamma_lt_one _ := by linarith [D.abs_delta_lt_one]
  vertical_contraction i x z₁ z₂ := by
    rw [show D.delta * z₁ + D.B i x - (D.delta * z₂ + D.B i x) = D.delta * (z₁ - z₂) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [D.abs_delta_lt_one]) (abs_nonneg _)
  vertex_cond i j hj := by rw [D.B_vertex i j hj]; ring
  matching_cond i k hk x z hx := by rw [D.B_matching i k hk x hx]

@[simp] lemma AffineVertFIFData.toMultivariateFIFData_zData (D : AffineVertFIFData U)
    (j : NodeIdx M) :
    D.toMultivariateFIFData.zData j = D.zData j := by
  rfl

@[simp] lemma AffineVertFIFData.toMultivariateFIFData_F (D : AffineVertFIFData U)
    (i : MultiIdx M) (x : UnitCube q) (z : ℝ) :
    D.toMultivariateFIFData.F i (x, z) = D.delta * z + D.B i x := by
  rfl

/-- Self-referential functional equation for an affine-in-`z` multivariate FIF on each sub-cell. -/
lemma AffineVertFIFData.selfRef_eq (D : AffineVertFIFData U) (i : MultiIdx M)
    {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    D.toMultivariateFIFData.fifFunction x =
      D.delta * D.toMultivariateFIFData.fifFunction (U.invBox i x) + D.B i (U.invBox i x) :=
  D.toMultivariateFIFData.fifFunction_selfRef i hx

/-- Self-referential functional equation for an affine-in-`z` multivariate FIF composed with
`U.mapBox i`. -/
lemma AffineVertFIFData.selfRef_mapBox (D : AffineVertFIFData U) (i : MultiIdx M)
    (y : UnitCube q) :
    D.toMultivariateFIFData.fifFunction (U.mapBox i y) =
      D.delta * D.toMultivariateFIFData.fifFunction y + D.B i y :=
  D.toMultivariateFIFData.fifFunction_mapBox i y

/-! ### Multivariate α-Fractal Functions -/

/-- Conversion of `α`-fractal function data `(f, α, s)` into `MultivariateFIFData` with
vertical contraction rate `(‖α‖ + 1) / 2 ∈ (0, 1)`. -/
noncomputable def AlphaFractalData.toMultivariateFIFData (A : AlphaFractalData U) :
    MultivariateFIFData U where
  zData j := A.f (Δ.gridPoint j)
  F := A.alphaH
  continuous_F i := by
    rw [show A.alphaH i = fun p : UnitCube q × ℝ =>
        A.f (U.mapBox i p.1) + A.alpha (U.mapBox i p.1) * (p.2 - A.s p.1) from
      funext fun ⟨y, z⟩ => A.alphaH_apply i y z]
    have hmap : Continuous (fun p : UnitCube q × ℝ => U.mapBox i p.1) :=
      (U.continuous_mapBox i).comp continuous_fst
    exact (A.f.continuous.comp hmap).add
      ((A.alpha.continuous.comp hmap).mul (continuous_snd.sub (A.s.continuous.comp continuous_fst)))
  gamma _ := (‖A.alpha‖ + 1) / 2
  gamma_pos _ := by linarith [norm_nonneg A.alpha]
  gamma_lt_one _ := by linarith [A.norm_alpha_lt_one]
  vertical_contraction i x z₁ z₂ := by
    rw [A.alphaH_apply, A.alphaH_apply,
      show A.f (U.mapBox i x) + A.alpha (U.mapBox i x) * (z₁ - A.s x) -
          (A.f (U.mapBox i x) + A.alpha (U.mapBox i x) * (z₂ - A.s x)) =
        A.alpha (U.mapBox i x) * (z₁ - z₂) by ring,
      abs_mul]
    have hle : |A.alpha (U.mapBox i x)| ≤ ‖A.alpha‖ :=
      ContinuousMap.norm_coe_le_norm A.alpha (U.mapBox i x)
    exact mul_le_mul_of_nonneg_right (by linarith [A.norm_alpha_lt_one]) (abs_nonneg _)
  vertex_cond i j hj := by
    rw [A.alphaH_apply, A.s_eq_f_on_corners j hj, sub_self, mul_zero, add_zero,
      U.mapBox_gridPoint_corner i hj]
  matching_cond i k hk x z hx := by
    let i' : MultiIdx M := Function.update i k ⟨(i k).val + 1, hk⟩
    have hmap : U.mapBox i x = U.mapBox i' x := by
      ext l
      rw [U.mapBox_apply, U.mapBox_apply]
      by_cases hlk : l = k
      · subst hlk
        rw [show i' l = ⟨(i l).val + 1, hk⟩ from Function.update_self l _ i]
        have hmem1 : (Δ.part l).node (i l).succ ∈ (Δ.part l).subinterval (i l) := by
          rw [GridPartition.mem_subinterval_iff]
          exact ⟨(Δ.part l).strictMono.monotone (le_of_lt Fin.castSucc_lt_succ), le_rfl⟩
        have hcast : (⟨(i l).val + 1, hk⟩ : Fin (M l)).castSucc = (i l).succ := Fin.ext rfl
        have hlt2 : (i l).succ < (⟨(i l).val + 1, hk⟩ : Fin (M l)).succ := by
          rw [← hcast]; exact Fin.castSucc_lt_succ
        have hmem2 : (Δ.part l).node (i l).succ ∈
            (Δ.part l).subinterval ⟨(i l).val + 1, hk⟩ := by
          rw [GridPartition.mem_subinterval_iff, hcast]
          exact ⟨le_rfl, (Δ.part l).strictMono.monotone (le_of_lt hlt2)⟩
        have hx2 : x.1 l =
            (U.coord l ⟨(i l).val + 1, hk⟩).invFun ((Δ.part l).node (i l).succ) :=
          hx.trans (ContractionMap.invFun_adj_eq hk
            (U.coord l (i l)) (U.coord l ⟨(i l).val + 1, hk⟩))
        rw [hx, (U.coord l (i l)).right_inv _ hmem1, ← hx, hx2,
          (U.coord l ⟨(i l).val + 1, hk⟩).right_inv _ hmem2]
      · rw [show i' l = i l from Function.update_of_ne hlk _ i]
    rw [A.alphaH_apply, A.alphaH_apply, hmap]

@[simp] lemma AlphaFractalData.toMultivariateFIFData_zData (A : AlphaFractalData U)
    (j : NodeIdx M) :
    A.toMultivariateFIFData.zData j = A.f (Δ.gridPoint j) := by
  rfl

@[simp] lemma AlphaFractalData.toMultivariateFIFData_F (A : AlphaFractalData U)
    (i : MultiIdx M) (p : UnitCube q × ℝ) :
    A.toMultivariateFIFData.F i p = A.alphaH i p := by
  rfl

/-- The multivariate `α`-fractal function `f^α_{Δ, s} ∈ C(UnitCube q, ℝ)` associated with
`A : AlphaFractalData U`. -/
noncomputable def AlphaFractalData.alphaFractal (A : AlphaFractalData U) : C(UnitCube q, ℝ) :=
  A.toMultivariateFIFData.fifFunction

lemma AlphaFractalData.alphaFractal_def (A : AlphaFractalData U) :
    A.alphaFractal = A.toMultivariateFIFData.fifFunction := by
  rfl

/-- Self-referential functional equation for `A.alphaFractal` on each sub-cell `Δ.cellBox i`. -/
lemma AlphaFractalData.alphaFractal_selfRef (A : AlphaFractalData U) (i : MultiIdx M)
    {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    A.alphaFractal x =
      A.f x + A.alpha x * (A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)) := by
  rw [AlphaFractalData.alphaFractal_def, A.toMultivariateFIFData.fifFunction_selfRef i hx,
    A.toMultivariateFIFData_F, A.alphaH_apply, U.mapBox_invBox hx]

/-- Self-referential functional equation for `A.alphaFractal` evaluated at `U.mapBox i y`. -/
lemma AlphaFractalData.alphaFractal_mapBox (A : AlphaFractalData U) (i : MultiIdx M)
    (y : UnitCube q) :
    A.alphaFractal (U.mapBox i y) =
      A.f (U.mapBox i y) + A.alpha (U.mapBox i y) * (A.alphaFractal y - A.s y) := by
  rw [AlphaFractalData.alphaFractal_def, A.toMultivariateFIFData.fifFunction_mapBox i y,
    A.toMultivariateFIFData_F, A.alphaH_apply]

/-- The `α`-fractal function interpolates the germ `A.f` at every grid node of `Δ`. -/
lemma AlphaFractalData.alphaFractal_interpolates (A : AlphaFractalData U) (j : NodeIdx M) :
    A.alphaFractal (Δ.gridPoint j) = A.f (Δ.gridPoint j) :=
  A.toMultivariateFIFData.fifFunction_interpolates j

/-- Any continuous function satisfying the `α`-fractal self-referential equation on every
sub-cell equals `A.alphaFractal`. -/
lemma AlphaFractalData.alphaFractal_unique_of_selfRef (A : AlphaFractalData U)
    {g : C(UnitCube q, ℝ)}
    (hg : ∀ i : MultiIdx M, ∀ x ∈ Δ.cellBox i,
      g x = A.f x + A.alpha x * (g (U.invBox i x) - A.s (U.invBox i x))) :
    g = A.alphaFractal := by
  rw [AlphaFractalData.alphaFractal_def]
  refine A.toMultivariateFIFData.contractingWith_rbOp.fixedPoint_unique ?_
  ext x
  obtain ⟨i, hx⟩ := Δ.exists_cellBox_mem x
  rw [A.toMultivariateFIFData.rbOp_apply_of_mem g hx, A.toMultivariateFIFData_F,
    A.alphaH_apply, U.mapBox_invBox hx, ← hg i x hx]

/-- Existence and uniqueness of the continuous multivariate `α`-fractal function whose graph is
the invariant set of the `α`-fractal IFS. -/
theorem theorem_3_3_alphaFractal (A : AlphaFractalData U) :
    ∃! g : C(UnitCube q, ℝ),
      (∀ j : NodeIdx M, g (Δ.gridPoint j) = A.f (Δ.gridPoint j)) ∧
        graph g = Dynamics.setHutchinsonOp A.toMultivariateFIFData.ifsMap (graph g) :=
  theorem_3_1_matching A.toMultivariateFIFData

end NetTheory

end

end Papers.arxiv_2206_13186
