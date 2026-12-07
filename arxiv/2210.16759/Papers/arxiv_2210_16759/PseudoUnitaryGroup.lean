module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v4), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16759.BallAndBlock
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Indefinite Krein Form, Pseudo-Unitary Group, and Causal Geometry

Defines the Krein indefinite Hermitian form `indefiniteForm`, the predicate `IsPseudoUnitary` and
subgroup `pseudoUnitaryGroup`, proves automatic continuity of form-preserving linear equivalences,
establishes the block characterization (`\label{eq:1}`) and explicit inverse formula (`main.tex`
line 225), and formalizes timelike/lightlike vectors together with the rank-greater-than-one
remark (`main.tex` lines 896–898) for `arXiv:2210.16759v4`.

## Main declarations
* `Papers.arxiv_2210_16759.indefiniteForm`, `Papers.arxiv_2210_16759.IsPseudoUnitary`,
  `Papers.arxiv_2210_16759.pseudoUnitaryGroup`
* `Papers.arxiv_2210_16759.continuous_of_preserves_indefiniteForm`,
  `Papers.arxiv_2210_16759.toContinuousLinearEquivOfPreservesIndefiniteForm`
* `Papers.arxiv_2210_16759.isPseudoUnitary_iff_block_relations`,
  `Papers.arxiv_2210_16759.IsPseudoUnitary.inverse_eq`,
  `Papers.arxiv_2210_16759.IsPseudoUnitary.isUnit_blockEntry11`,
  `Papers.arxiv_2210_16759.IsPseudoUnitary.isUnit_blockEntry22`
* `Papers.arxiv_2210_16759.IsTimelike`, `Papers.arxiv_2210_16759.IsLightlike`,
  `Papers.arxiv_2210_16759.IsIndefiniteOrthogonal`,
  `Papers.arxiv_2210_16759.not_linearIndependent_lightlike_orthogonal_of_finrank_eq_one`

## Source correspondence
* Section 2 (`\label{eq:1}`, lines 202–228): `indefiniteForm`, `IsPseudoUnitary`,
  `pseudoUnitaryGroup`, `isPseudoUnitary_iff_block_relations`, `IsPseudoUnitary.inverse_eq`,
  `IsPseudoUnitary.isUnit_blockEntry11`, `IsPseudoUnitary.isUnit_blockEntry22`.
* Final remark (lines 896–898): `exists_orthogonal_timelike_lightlike_euclidean_fin2`,
  `exists_orthogonal_timelike_and_mixed_of_rank_gt_one`,
  `exists_orthogonal_lightlike_of_rank_gt_one`.

## Formalization notes
* **Lightlike rank condition (lines 896–898)**: Linearly independent $\mathcal{S}$-orthogonal
  lightlike pairs require $\mathrm{rank}_{\mathbb{C}}(H) > 1$ in addition to
  $\mathrm{rank}_{\mathbb{C}}(K) > 1$
  (`not_linearIndependent_lightlike_orthogonal_of_finrank_eq_one`).
-/

public section
open ContinuousLinearMap Filter Metric Set
open scoped InnerProductSpace InnerProduct Topology
namespace Papers.arxiv_2210_16759
noncomputable section
local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

section LocalHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private lemma one_comp_eq (f : L[F, E]) : (1 : L[E, E]) ∘L f = f := id_comp f
private lemma comp_one_eq (f : L[F, E]) : f ∘L (1 : L[F, F]) = f := comp_id f
@[simp] private lemma clm_one_apply (x : E) : (1 : L[E, E]) x = x := rfl
private lemma comp_self_comp_inv {P : L[E, E]} (hP : IsUnit P) (X : L[E, F]) :
    (X ∘L P) ∘L Ring.inverse P = X := by
  have h : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hP; rw [comp_assoc, h, comp_one_eq]
end LocalHelpers
section CompleteLocalHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
private lemma adjoint_zero_eq : (0 : L[F, E])† = 0 := map_zero _
private lemma self_comp_adjoint_nonneg (X : L[F, E]) : 0 ≤ X ∘L X† := by
  simpa only [adjoint_adjoint] using
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self (X†))
end CompleteLocalHelpers

/-! ### 4. Indefinite Hermitian form and the pseudo-unitary group -/
section IndefiniteForm
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-- The Krein indefinite Hermitian form $\langle h_1, h_2 \rangle - \langle k_1, k_2 \rangle$. -/
def indefiniteForm (x y : Lp₂[H, K]) : ℂ := ⟪x.ofLp.1, y.ofLp.1⟫_ℂ - ⟪x.ofLp.2, y.ofLp.2⟫_ℂ
lemma indefiniteForm_def (x y : Lp₂[H, K]) :
    indefiniteForm x y = ⟪x.ofLp.1, y.ofLp.1⟫_ℂ - ⟪x.ofLp.2, y.ofLp.2⟫_ℂ := by rfl
@[simp, grind =] lemma indefiniteForm_toLp (h₁ : H) (k₁ : K) (h₂ : H) (k₂ : K) :
    indefiniteForm (WithLp.toLp 2 (h₁, k₁)) (WithLp.toLp 2 (h₂, k₂)) =
      ⟪h₁, h₂⟫_ℂ - ⟪k₁, k₂⟫_ℂ := by rfl
lemma indefiniteForm_add_left (x₁ x₂ y : Lp₂[H, K]) :
    indefiniteForm (x₁ + x₂) y = indefiniteForm x₁ y + indefiniteForm x₂ y := by
  simp only [indefiniteForm_def, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_left]; ring
lemma indefiniteForm_add_right (x y₁ y₂ : Lp₂[H, K]) :
    indefiniteForm x (y₁ + y₂) = indefiniteForm x y₁ + indefiniteForm x y₂ := by
  simp only [indefiniteForm_def, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_right]; ring
lemma indefiniteForm_smul_left (c : ℂ) (x y : Lp₂[H, K]) :
    indefiniteForm (c • x) y = starRingEnd ℂ c * indefiniteForm x y := by
  simp only [indefiniteForm_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left]
  ring
lemma indefiniteForm_smul_right (c : ℂ) (x y : Lp₂[H, K]) :
    indefiniteForm x (c • y) = c * indefiniteForm x y := by
  simp only [indefiniteForm_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right]
  ring
lemma indefiniteForm_conj_symm (x y : Lp₂[H, K]) :
    starRingEnd ℂ (indefiniteForm x y) = indefiniteForm y x := by simp [indefiniteForm_def]
lemma indefiniteForm_self (x : Lp₂[H, K]) :
    indefiniteForm x x = ((‖x.ofLp.1‖ ^ 2 - ‖x.ofLp.2‖ ^ 2 : ℝ) : ℂ) := by
  simp [indefiniteForm_def, inner_self_eq_norm_sq_to_K]
@[simp, grind =] lemma re_indefiniteForm_self (x : Lp₂[H, K]) :
    (indefiniteForm x x).re = ‖x.ofLp.1‖ ^ 2 - ‖x.ofLp.2‖ ^ 2 := by
  rw [indefiniteForm_self, Complex.ofReal_re]
lemma indefiniteForm_eq_inner_blockOp (x y : Lp₂[H, K]) :
    indefiniteForm x y = ⟪blockOp (1 : L[H, H]) 0 0 (-1 : L[K, K]) x, y⟫_ℂ := by
  simp [indefiniteForm_def, sub_eq_add_neg, WithLp.ofLp_fst, WithLp.ofLp_snd]
private def sigJ : End₂[H, K] := blockOp (1 : L[H, H]) 0 0 (-1 : L[K, K])
private lemma sigJ_comp_sigJ : (sigJ : End₂[H, K]) ∘L sigJ = 1 := by simp [sigJ, one_comp_eq]
private lemma continuous_indefiniteForm :
    Continuous fun p : Lp₂[H, K] × Lp₂[H, K] ↦ indefiniteForm p.1 p.2 := by
  have hfst : ∀ x : Lp₂[H, K], x.ofLp.1 = WithLp.fstL 2 ℂ H K x := fun _ ↦ rfl
  have hsnd : ∀ x : Lp₂[H, K], x.ofLp.2 = WithLp.sndL 2 ℂ H K x := fun _ ↦ rfl
  simp_rw [indefiniteForm_def, hfst, hsnd]
  exact (continuous_inner.comp
      (((WithLp.fstL 2 ℂ H K).continuous.comp continuous_fst).prodMk
        ((WithLp.fstL 2 ℂ H K).continuous.comp continuous_snd))).sub
    (continuous_inner.comp
      (((WithLp.sndL 2 ℂ H K).continuous.comp continuous_fst).prodMk
        ((WithLp.sndL 2 ℂ H K).continuous.comp continuous_snd)))
/-- A bounded operator `T` is **pseudo-unitary** ($T \in \mathcal{G}$) if bijective and
`indefiniteForm`-preserving. -/
def IsPseudoUnitary (T : End₂[H, K]) : Prop :=
  Function.Bijective T ∧ ∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y
lemma isPseudoUnitary_def (T : End₂[H, K]) : IsPseudoUnitary T =
    (Function.Bijective T ∧ ∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y) := by rfl
lemma isPseudoUnitary_iff {T : End₂[H, K]} : IsPseudoUnitary T ↔
    Function.Bijective T ∧ ∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y := by rfl
/-- Composition of pseudo-unitary operators is pseudo-unitary. -/
theorem IsPseudoUnitary.comp {S T : End₂[H, K]}
    (hS : IsPseudoUnitary S) (hT : IsPseudoUnitary T) : IsPseudoUnitary (S ∘L T) :=
  ⟨hS.1.comp hT.1, fun x y ↦ (hS.2 (T x) (T y)).trans (hT.2 x y)⟩
variable (H K) in
/-- The **pseudo-unitary group** $\mathcal{G}$ of `indefiniteForm`-preserving units. -/
def pseudoUnitaryGroup : Subgroup (End₂[H, K])ˣ where
  carrier := {u | IsPseudoUnitary u.val}; one_mem' := ⟨Function.bijective_id, fun _ _ ↦ rfl⟩
  mul_mem' {u v} hu hv := hu.comp hv; inv_mem' {u} hu := by
    let ui : End₂[H, K] := (u⁻¹).val
    have h1 : u.val ∘L ui = 1 := u.mul_inv; have h2 : ui ∘L u.val = 1 := u.inv_mul
    refine ⟨⟨fun x y hxy ↦ ?_, fun x ↦ ⟨u.val x, congr($h2 x)⟩⟩, fun x y ↦ ?_⟩
    · calc x = u.val (ui x) := (congr($h1 x)).symm
        _ = y := by rw [hxy]; exact congr($h1 y)
    · calc indefiniteForm (ui x) (ui y)
          = indefiniteForm ((u.val ∘L ui) x) ((u.val ∘L ui) y) := (hu.2 _ _).symm
        _ = indefiniteForm x y := by rw [h1]; rfl
@[simp, grind =] lemma mem_pseudoUnitaryGroup_iff {u : (End₂[H, K])ˣ} :
    u ∈ pseudoUnitaryGroup H K ↔ IsPseudoUnitary u.val := Iff.rfl
end IndefiniteForm
section PseudoUnitary
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- **Automatic continuity** of algebraic `indefiniteForm`-preserving linear equivalences. -/
theorem continuous_of_preserves_indefiniteForm (e : Lp₂[H, K] ≃ₗ[ℂ] Lp₂[H, K])
    (he : ∀ x y, indefiniteForm (e x) (e y) = indefiniteForm x y) : Continuous e := by
  refine e.toLinearMap.continuous_of_isClosed_graph (IsSeqClosed.isClosed ?_)
  rintro φ ⟨x, y⟩ hφg hφ
  have hφ1 : Tendsto (fun n ↦ (φ n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hφ
  have hφ2 : Tendsto (fun n ↦ e (φ n).1) atTop (𝓝 y) := by
    have heq : (fun n ↦ e (φ n).1) = fun n ↦ (φ n).2 := funext fun n ↦ (hφg n).symm
    rw [heq]; exact (continuous_snd.tendsto _).comp hφ
  change (x, y) ∈ e.toLinearMap.graph; rw [LinearMap.mem_graph_iff]; change y = e x
  have hform : ∀ z, indefiniteForm y z = indefiniteForm (e x) z := fun z ↦ by
    have hlim₁ : Tendsto (fun n ↦ indefiniteForm (e (φ n).1) z) atTop (𝓝 (indefiniteForm y z)) :=
      (continuous_indefiniteForm.tendsto (y, z)).comp (hφ2.prodMk_nhds tendsto_const_nhds)
    have hlim₂ : Tendsto (fun n ↦ indefiniteForm (φ n).1 (e.symm z)) atTop
        (𝓝 (indefiniteForm x (e.symm z))) :=
      (continuous_indefiniteForm.tendsto (x, e.symm z)).comp (hφ1.prodMk_nhds tendsto_const_nhds)
    have hcongr : (fun n ↦ indefiniteForm (e (φ n).1) z) =
        fun n ↦ indefiniteForm (φ n).1 (e.symm z) :=
      funext fun n ↦ by conv_lhs => rw [← e.apply_symm_apply z, he]
    have hxz : indefiniteForm x (e.symm z) = indefiniteForm (e x) z := by
      rw [← he x (e.symm z), e.apply_symm_apply]
    rw [hcongr] at hlim₁; rw [← hxz]; exact tendsto_nhds_unique hlim₁ hlim₂
  have hJy : sigJ y = sigJ (e x) := ext_inner_right ℂ fun z ↦ by
    simpa only [sigJ, ← indefiniteForm_eq_inner_blockOp] using hform z
  calc y = (sigJ ∘L sigJ) y := by rw [sigJ_comp_sigJ, clm_one_apply]
    _ = e x := by rw [comp_apply, hJy, ← comp_apply, sigJ_comp_sigJ, clm_one_apply]
/-- Upgrade an `indefiniteForm`-preserving `ℂ`-linear equivalence to a continuous one. -/
def toContinuousLinearEquivOfPreservesIndefiniteForm
    (e : Lp₂[H, K] ≃ₗ[ℂ] Lp₂[H, K])
    (he : ∀ x y, indefiniteForm (e x) (e y) = indefiniteForm x y) : Lp₂[H, K] ≃L[ℂ] Lp₂[H, K] where
  toLinearEquiv := e; continuous_toFun := continuous_of_preserves_indefiniteForm e he
  continuous_invFun := continuous_of_preserves_indefiniteForm e.symm fun x y ↦ by
    conv_rhs => rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, he]
/-- Every pseudo-unitary operator is a unit in `WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)`. -/
theorem IsPseudoUnitary.isUnit {T : End₂[H, K]} (hT : IsPseudoUnitary T) : IsUnit T := by
  let e : Lp₂[H, K] ≃L[ℂ] Lp₂[H, K] := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.1.1) (LinearMap.range_eq_top.mpr hT.1.2)
  exact ⟨⟨T, e.symm.toContinuousLinearMap, ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩
/-- Bundle a pseudo-unitary operator `T` as an element of `pseudoUnitaryGroup H K`. -/
def IsPseudoUnitary.toGroupElem {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    pseudoUnitaryGroup H K :=
  ⟨hT.isUnit.unit, by simpa only [mem_pseudoUnitaryGroup_iff, IsUnit.unit_spec] using hT⟩
private lemma preserves_indefiniteForm_iff_sigJ {T : End₂[H, K]} :
    (∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y) ↔ (sigJ ∘L T† ∘L sigJ) ∘L T = 1 := by
  have h1 : (∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y) ↔ T† ∘L sigJ ∘L T = sigJ :=
    ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
      have hxy := h x y
      rw [indefiniteForm_eq_inner_blockOp, indefiniteForm_eq_inner_blockOp, ← adjoint_inner_left]
        at hxy
      simpa only [sigJ, comp_apply] using hxy, fun h x y ↦ by
      rw [indefiniteForm_eq_inner_blockOp, indefiniteForm_eq_inner_blockOp, ← adjoint_inner_left]
      exact congr(⟪$h x, y⟫_ℂ)⟩
  rw [h1]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (sigJ ∘L T† ∘L sigJ) ∘L T = sigJ ∘L (T† ∘L sigJ ∘L T) := by simp only [comp_assoc]
      _ = 1 := by rw [h, sigJ_comp_sigJ]
  · calc T† ∘L sigJ ∘L T = (sigJ ∘L sigJ) ∘L (T† ∘L sigJ ∘L T) := by
          rw [sigJ_comp_sigJ, one_comp_eq]
      _ = sigJ ∘L ((sigJ ∘L T† ∘L sigJ) ∘L T) := by simp only [comp_assoc]
      _ = sigJ := by rw [h, comp_one_eq]
private lemma sigJ_conj_adjoint_eq (T : End₂[H, K]) :
    sigJ ∘L T† ∘L sigJ =
      blockOp ((blockEntry11 T)†) (-(blockEntry21 T)†)
        (-(blockEntry12 T)†) ((blockEntry22 T)†) := by
  have hT : T† = (blockOp (blockEntry11 T) (blockEntry12 T)
      (blockEntry21 T) (blockEntry22 T))† := by simp
  rw [hT, adjoint_blockOp]; simp [sigJ, one_comp_eq, comp_one_eq]
private lemma sigJ_left_inv_iff (T : End₂[H, K]) :
    (sigJ ∘L T† ∘L sigJ) ∘L T = 1 ↔
      (blockEntry11 T)† ∘L blockEntry11 T - (blockEntry21 T)† ∘L blockEntry21 T = 1 ∧
      (blockEntry22 T)† ∘L blockEntry22 T - (blockEntry12 T)† ∘L blockEntry12 T = 1 ∧
      (blockEntry12 T)† ∘L blockEntry11 T - (blockEntry22 T)† ∘L blockEntry21 T = 0 := by
  rw [sigJ_conj_adjoint_eq]
  nth_rw 5 [← blockOp_blockEntries T]
  rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  simp only [neg_comp, ← sub_eq_add_neg]
  rw [show -((blockEntry12 T)† ∘L blockEntry11 T) + (blockEntry22 T)† ∘L blockEntry21 T =
      -((blockEntry12 T)† ∘L blockEntry11 T - (blockEntry22 T)† ∘L blockEntry21 T) by abel,
    show -((blockEntry12 T)† ∘L blockEntry12 T) + (blockEntry22 T)† ∘L blockEntry22 T =
      (blockEntry22 T)† ∘L blockEntry22 T - (blockEntry12 T)† ∘L blockEntry12 T by abel,
    neg_eq_zero]
  refine ⟨fun ⟨h11, _, h21, h22⟩ ↦ ⟨h11, h22, h21⟩, fun ⟨h11, h22, h21⟩ ↦ ⟨h11, ?_, h21, h22⟩⟩
  have hadj := congrArg ContinuousLinearMap.adjoint h21
  simpa only [map_sub, adjoint_comp, adjoint_adjoint, adjoint_zero_eq] using hadj
/-- **Block characterization of pseudo-unitary operators** (`\label{eq:1}`). -/
theorem isPseudoUnitary_iff_block_relations {T : End₂[H, K]} :
    IsPseudoUnitary T ↔
      (blockEntry11 T)† ∘L blockEntry11 T - (blockEntry21 T)† ∘L blockEntry21 T = 1 ∧
      (blockEntry22 T)† ∘L blockEntry22 T - (blockEntry12 T)† ∘L blockEntry12 T = 1 ∧
      (blockEntry12 T)† ∘L blockEntry11 T - (blockEntry22 T)† ∘L blockEntry21 T = 0 ∧
      blockEntry11 T ∘L (blockEntry11 T)† - blockEntry12 T ∘L (blockEntry12 T)† = 1 ∧
      blockEntry22 T ∘L (blockEntry22 T)† - blockEntry21 T ∘L (blockEntry21 T)† = 1 ∧
      blockEntry21 T ∘L (blockEntry11 T)† - blockEntry22 T ∘L (blockEntry12 T)† = 0 := by
  let S := sigJ ∘L T† ∘L sigJ
  have hsig_adj : (sigJ : End₂[H, K])† = sigJ := by simp [sigJ, adjoint_one]
  have hTadj : T† = blockOp ((blockEntry11 T)†) ((blockEntry21 T)†)
      ((blockEntry12 T)†) ((blockEntry22 T)†) := by
    conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp]
  have hTS_iff : T ∘L S = 1 ↔
      blockEntry11 T ∘L (blockEntry11 T)† - blockEntry12 T ∘L (blockEntry12 T)† = 1 ∧
      blockEntry22 T ∘L (blockEntry22 T)† - blockEntry21 T ∘L (blockEntry21 T)† = 1 ∧
      blockEntry21 T ∘L (blockEntry11 T)† - blockEntry22 T ∘L (blockEntry12 T)† = 0 := by
    have hadj_iff : T ∘L S = 1 ↔ (sigJ ∘L (T†)† ∘L sigJ) ∘L T† = 1 :=
      ⟨fun h ↦ by
        have h' := congrArg ContinuousLinearMap.adjoint h
        change (T ∘L S)† = (1 : End₂[H, K])† at h'
        simpa only [S, adjoint_comp, hsig_adj, adjoint_one, comp_assoc] using h',
      fun h ↦ by
        have h' := congrArg ContinuousLinearMap.adjoint h
        change ((sigJ ∘L (T†)† ∘L sigJ) ∘L T†)† = (1 : End₂[H, K])† at h'
        simpa only [S, adjoint_comp, hsig_adj, adjoint_adjoint, adjoint_one, comp_assoc] using h'⟩
    rw [hadj_iff, sigJ_left_inv_iff (T†), hTadj]
    simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp, adjoint_adjoint]
  refine ⟨fun hT ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_⟩
  · have hST : S ∘L T = 1 := preserves_indefiniteForm_iff_sigJ.mp hT.2
    obtain ⟨u, hu⟩ := hT.isUnit
    have hSu : S = ↑u⁻¹ := by
      calc S = S * (u * ↑u⁻¹) := by simp
        _ = (S ∘L T) * ↑u⁻¹ := by rw [hu]; rfl
        _ = ↑u⁻¹ := by rw [hST, one_mul]
    have hTS : T ∘L S = 1 := by rw [hSu, ← hu]; exact u.mul_inv
    exact ⟨((sigJ_left_inv_iff T).mp hST).1, ((sigJ_left_inv_iff T).mp hST).2.1,
      ((sigJ_left_inv_iff T).mp hST).2.2, (hTS_iff.mp hTS).1, (hTS_iff.mp hTS).2.1,
      (hTS_iff.mp hTS).2.2⟩
  · have hST : S ∘L T = 1 := (sigJ_left_inv_iff T).mpr ⟨h1, h2, h3⟩
    have hTS : T ∘L S = 1 := hTS_iff.mpr ⟨h4, h5, h6⟩
    refine ⟨⟨fun x y hxy ↦ ?_, fun x ↦ ⟨S x, congr($hTS x)⟩⟩,
      preserves_indefiniteForm_iff_sigJ.mpr hST⟩
    calc x = S (T x) := (congr($hST x)).symm
      _ = y := by rw [hxy]; exact congr($hST y)
/-- Explicit block formula for the inverse of a pseudo-unitary operator (`main.tex` line 225). -/
theorem IsPseudoUnitary.inverse_eq {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    Ring.inverse T =
      blockOp ((blockEntry11 T)†) (-(blockEntry21 T)†)
        (-(blockEntry12 T)†) ((blockEntry22 T)†) := by
  have hST : (sigJ ∘L T† ∘L sigJ) ∘L T = 1 := preserves_indefiniteForm_iff_sigJ.mp hT.2
  rw [sigJ_conj_adjoint_eq] at hST
  set S := blockOp ((blockEntry11 T)†) (-(blockEntry21 T)†)
    (-(blockEntry12 T)†) ((blockEntry22 T)†)
  calc Ring.inverse T = (S ∘L T) ∘L Ring.inverse T := by rw [hST, one_comp_eq]
    _ = S := comp_self_comp_inv hT.isUnit S
/-- The ring inverse of a pseudo-unitary operator is again pseudo-unitary. -/
theorem IsPseudoUnitary.inverse {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsPseudoUnitary (Ring.inverse T) := by
  obtain ⟨u, hu⟩ := hT.isUnit
  have hu_mem : u ∈ pseudoUnitaryGroup H K := by rwa [mem_pseudoUnitaryGroup_iff, hu]
  rw [← hu, Ring.inverse_unit]; exact (pseudoUnitaryGroup H K).inv_mem hu_mem
private lemma isUnit_of_adjoint_comp_eq_one_add {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {X : L[E, E]} {P : L[E, F]} {Q : L[G, E]}
    (hL : X† ∘L X - P† ∘L P = 1) (hR : X ∘L X† - Q ∘L Q† = 1) : IsUnit X := by
  have hsp1 : IsStrictlyPositive (1 : L[E, E]) :=
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr isPositive_one, isUnit_one⟩
  obtain ⟨uL, huL⟩ : IsUnit (X† ∘L X) := by
    rw [sub_eq_iff_eq_add.mp hL]
    exact (hsp1.add_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self P))).isUnit
  obtain ⟨uR, huR⟩ : IsUnit (X ∘L X†) := by
    rw [sub_eq_iff_eq_add.mp hR]; exact (hsp1.add_nonneg (self_comp_adjoint_nonneg Q)).isUnit
  have hleft : (↑uL⁻¹ * X†) * X = 1 := by change ↑uL⁻¹ * (X† ∘L X) = 1; rw [← huL, Units.inv_mul]
  have hright : X * (X† * ↑uR⁻¹) = 1 := by change (X ∘L X†) * ↑uR⁻¹ = 1; rw [← huR, Units.mul_inv]
  have heq : ↑uL⁻¹ * X† = X† * ↑uR⁻¹ := by
    calc ↑uL⁻¹ * X† = (↑uL⁻¹ * X†) * (X * (X† * ↑uR⁻¹)) := by rw [hright, mul_one]
      _ = ((↑uL⁻¹ * X†) * X) * (X† * ↑uR⁻¹) := (mul_assoc _ _ _).symm
      _ = X† * ↑uR⁻¹ := by rw [hleft, one_mul]
  exact ⟨⟨X, X† * ↑uR⁻¹, hright, heq ▸ hleft⟩, rfl⟩
/-- For every pseudo-unitary `T`, `blockEntry11 T` is invertible (`main.tex` lines 218–219). -/
theorem IsPseudoUnitary.isUnit_blockEntry11 {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsUnit (blockEntry11 T) :=
  isUnit_of_adjoint_comp_eq_one_add (isPseudoUnitary_iff_block_relations.mp hT).1
    (isPseudoUnitary_iff_block_relations.mp hT).2.2.2.1
/-- For every pseudo-unitary `T`, `blockEntry22 T` is invertible (`main.tex` lines 218–219). -/
theorem IsPseudoUnitary.isUnit_blockEntry22 {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsUnit (blockEntry22 T) :=
  isUnit_of_adjoint_comp_eq_one_add (isPseudoUnitary_iff_block_relations.mp hT).2.1
    (isPseudoUnitary_iff_block_relations.mp hT).2.2.2.2.1
/-- Every block-diagonal operator `blockOp U 0 0 V` with unitary `U` and `V` is pseudo-unitary. -/
theorem isPseudoUnitary_blockOp_unitary {U : L[H, H]} {V : L[K, K]}
    (hU : U ∈ unitary L[H, H]) (hV : V ∈ unitary L[K, K]) :
    IsPseudoUnitary (blockOp U 0 0 V) := by
  obtain ⟨hU1, hU2⟩ := Unitary.mem_iff.mp hU; obtain ⟨hV1, hV2⟩ := Unitary.mem_iff.mp hV
  rw [isPseudoUnitary_iff_block_relations]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp, adjoint_zero_eq, zero_comp, comp_zero, sub_zero]
  exact ⟨hU1, hV1, trivial, hU2, hV2, trivial⟩
/-- Every unimodular scalar multiple `c • 1` (`‖c‖ = 1`) is pseudo-unitary. -/
theorem isPseudoUnitary_smul_one {c : ℂ} (hc : ‖c‖ = 1) :
    IsPseudoUnitary (c • (1 : End₂[H, K])) := by
  have hcc : starRingEnd ℂ c * c = 1 := by rw [Complex.conj_mul', hc]; norm_num
  have hcc' : c * starRingEnd ℂ c = 1 := mul_comm c _ ▸ hcc
  rw [isPseudoUnitary_iff_block_relations, ← blockOp_one, ← blockOp_smul]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp, smul_zero, adjoint_zero_eq, zero_comp, comp_zero, sub_zero, map_smulₛₗ,
    adjoint_one, smul_comp, comp_smul, one_comp_eq, smul_smul, hcc, hcc', one_smul]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
end PseudoUnitary

section CausalGeometry
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-- A vector `x : WithLp 2 (H × K)` is **timelike** if $\mathrm{Re}\,\mathcal{S}(x, x) < 0$. -/
def IsTimelike (x : Lp₂[H, K]) : Prop := (indefiniteForm x x).re < 0
lemma isTimelike_def (x : Lp₂[H, K]) : IsTimelike x = ((indefiniteForm x x).re < 0) := by rfl
@[simp, grind =] lemma isTimelike_iff {x : Lp₂[H, K]} :
    IsTimelike x ↔ (indefiniteForm x x).re < 0 := by rfl
private lemma isTimelike_iff_norm_lt {x : Lp₂[H, K]} : IsTimelike x ↔ ‖x.ofLp.1‖ < ‖x.ofLp.2‖ := by
  rw [isTimelike_iff, re_indefiniteForm_self, sub_neg, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
/-- A vector `x : WithLp 2 (H × K)` is **lightlike** if $\mathcal{S}(x, x) = 0$. -/
def IsLightlike (x : Lp₂[H, K]) : Prop := indefiniteForm x x = 0
lemma isLightlike_def (x : Lp₂[H, K]) : IsLightlike x = (indefiniteForm x x = 0) := by rfl
@[simp, grind =] lemma isLightlike_iff {x : Lp₂[H, K]} :
    IsLightlike x ↔ indefiniteForm x x = 0 := by rfl
private lemma isLightlike_iff_norm_eq {x : Lp₂[H, K]} :
    IsLightlike x ↔ ‖x.ofLp.1‖ = ‖x.ofLp.2‖ := by
  rw [isLightlike_iff, indefiniteForm_self, Complex.ofReal_eq_zero, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
/-- Two vectors `x, y` are **$\mathcal{S}$-orthogonal** if $\mathcal{S}(x, y) = 0$. -/
def IsIndefiniteOrthogonal (x y : Lp₂[H, K]) : Prop := indefiniteForm x y = 0
lemma isIndefiniteOrthogonal_def (x y : Lp₂[H, K]) :
    IsIndefiniteOrthogonal x y = (indefiniteForm x y = 0) := by rfl
@[simp, grind =] lemma isIndefiniteOrthogonal_iff {x y : Lp₂[H, K]} :
    IsIndefiniteOrthogonal x y ↔ indefiniteForm x y = 0 := by rfl
private lemma exists_orthonormal_pair_of_one_lt_rank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (hE : 1 < Module.rank ℂ E) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℂ = 0 := by
  have hnt : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hE)
  obtain ⟨u, hu⟩ := @exists_ne E hnt 0; have hnot_le : ¬ Module.rank ℂ E ≤ 1 := not_le.mpr hE
  rw [rank_le_one_iff] at hnot_le; push Not at hnot_le; obtain ⟨w, hw⟩ := hnot_le u
  have huu : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
  set c : ℂ := ⟪u, w⟫_ℂ / ⟪u, u⟫_ℂ; set v : E := w - c • u
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw c (sub_eq_zero.mp hv0).symm
  have huv : ⟪u, v⟫_ℂ = 0 := by
    simp only [v, c, inner_sub_right, inner_smul_right]; rw [div_mul_cancel₀ _ huu, sub_self]
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · simp [inner_smul_left, inner_smul_right, huv]
/-- **Concrete witness from the final remark** (`main.tex` lines 896–898) on `ℂ² ⊕ ℂ²`. -/
theorem exists_orthogonal_timelike_lightlike_euclidean_fin2 :
    let E := EuclideanSpace ℂ (Fin 2)
    let e₁ : E := PiLp.single 2 0 1; let e₂ : E := PiLp.single 2 1 1
    let l₁ : Lp₂[E, E] := WithLp.toLp 2 (e₁, e₁); let l₂ : Lp₂[E, E] := WithLp.toLp 2 (e₂, e₂)
    let t₁ : Lp₂[E, E] := WithLp.toLp 2 (0, e₁); let t₂ : Lp₂[E, E] := WithLp.toLp 2 (0, e₂)
    l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ IsLightlike l₁ ∧ IsLightlike l₂ ∧
      ⟪l₁, l₂⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal l₁ l₂ ∧
    t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ IsTimelike t₁ ∧ IsTimelike t₂ ∧
      ⟪t₁, t₂⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal t₁ t₂ ∧
    ⟪l₁, t₂⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal l₁ t₂ := by
  intro E e₁ e₂ l₁ l₂ t₁ t₂; have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have he₂_norm : ‖e₂‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁_norm
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by simp [h] at he₂_norm
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁, e₂]
  exact ⟨fun h ↦ he₁_ne (congrArg (fun z : Lp₂[E, E] ↦ z.ofLp.1) h),
    fun h ↦ he₂_ne (congrArg (fun z : Lp₂[E, E] ↦ z.ofLp.1) h),
    by simp [l₁], by simp [l₂], by simp [l₁, l₂, he₁₂], by simp [l₁, l₂, he₁₂],
    fun h ↦ he₁_ne (congrArg (fun z : Lp₂[E, E] ↦ z.ofLp.2) h),
    fun h ↦ he₂_ne (congrArg (fun z : Lp₂[E, E] ↦ z.ofLp.2) h),
    by simp [t₁, he₁_norm], by simp [t₂, he₂_norm], by simp [t₁, t₂, he₁₂],
    by simp [t₁, t₂, he₁₂], by simp [l₁, t₂, he₁₂], by simp [l₁, t₂, he₁₂]⟩
/-- Doubly-orthogonal timelike–timelike and lightlike–timelike pairs when `1 < rank ℂ K`. -/
theorem exists_orthogonal_timelike_and_mixed_of_rank_gt_one [Nontrivial H]
    (hK : 1 < Module.rank ℂ K) :
    (∃ t₁ t₂ : Lp₂[H, K], t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ IsTimelike t₁ ∧ IsTimelike t₂ ∧
      ⟪t₁, t₂⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal t₁ t₂) ∧
    (∃ l t : Lp₂[H, K], l ≠ 0 ∧ t ≠ 0 ∧ IsLightlike l ∧ IsTimelike t ∧
      ⟪l, t⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal l t) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk₁₂⟩ := exists_orthonormal_pair_of_one_lt_rank hK
  obtain ⟨h, hh⟩ := exists_ne (0 : H); let h₁ : H := ((‖h‖⁻¹ : ℝ) : ℂ) • h
  have hh₁ : ‖h₁‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ by simp [h0] at hk₁
  have hk₂_ne : k₂ ≠ 0 := fun h0 ↦ by simp [h0] at hk₂
  exact ⟨⟨WithLp.toLp 2 (0, k₁), WithLp.toLp 2 (0, k₂),
    fun h0 ↦ hk₁_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.2) h0),
    fun h0 ↦ hk₂_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.2) h0),
    isTimelike_iff_norm_lt.mpr (by simp [hk₁]), isTimelike_iff_norm_lt.mpr (by simp [hk₂]),
    by simp [hk₁₂], by simp [hk₁₂]⟩, ⟨WithLp.toLp 2 (h₁, k₁), WithLp.toLp 2 (0, k₂),
    fun h0 ↦ hk₁_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.2) h0),
    fun h0 ↦ hk₂_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.2) h0),
    isLightlike_iff_norm_eq.mpr (by simp [hh₁, hk₁]), isTimelike_iff_norm_lt.mpr (by simp [hk₂]),
    by simp [hk₁₂], by simp [hk₁₂]⟩⟩
/-- Doubly-orthogonal lightlike pairs when `1 < rank ℂ H` and `1 < rank ℂ K`. -/
theorem exists_orthogonal_lightlike_of_rank_gt_one
    (hH : 1 < Module.rank ℂ H) (hK : 1 < Module.rank ℂ K) :
    ∃ l₁ l₂ : Lp₂[H, K], l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ IsLightlike l₁ ∧ IsLightlike l₂ ∧
      ⟪l₁, l₂⟫_ℂ = 0 ∧ IsIndefiniteOrthogonal l₁ l₂ := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hh₁₂⟩ := exists_orthonormal_pair_of_one_lt_rank hH
  obtain ⟨k₁, k₂, hk₁, hk₂, hk₁₂⟩ := exists_orthonormal_pair_of_one_lt_rank hK
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ by simp [h0] at hh₁
  have hh₂_ne : h₂ ≠ 0 := fun h0 ↦ by simp [h0] at hh₂
  exact ⟨WithLp.toLp 2 (h₁, k₁), WithLp.toLp 2 (h₂, k₂),
    fun h0 ↦ hh₁_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.1) h0),
    fun h0 ↦ hh₂_ne (congrArg (fun z : Lp₂[H, K] ↦ z.ofLp.1) h0),
    isLightlike_iff_norm_eq.mpr (by simp [hh₁, hk₁]),
    isLightlike_iff_norm_eq.mpr (by simp [hh₂, hk₂]), by simp [hh₁₂, hk₁₂], by simp [hh₁₂, hk₁₂]⟩
/-- **Sharpness of `1 < rank ℂ H` for lightlike pairs** (`main.tex` lines 896–898). -/
theorem not_linearIndependent_lightlike_orthogonal_of_finrank_eq_one
    [FiniteDimensional ℂ H] (hH : Module.finrank ℂ H = 1) {x y : Lp₂[H, K]}
    (hx : IsLightlike x) (hy : IsLightlike y) (hxy : IsIndefiniteOrthogonal x y) :
    ¬ LinearIndependent ℂ ![x, y] := by
  intro hli; have hx_ne : x ≠ 0 := hli.ne_zero 0
  have hx1_eq : ‖x.ofLp.1‖ = ‖x.ofLp.2‖ := isLightlike_iff_norm_eq.mp hx
  have hy1_eq : ‖y.ofLp.1‖ = ‖y.ofLp.2‖ := isLightlike_iff_norm_eq.mp hy
  have hx1_ne : x.ofLp.1 ≠ 0 := fun h0 ↦ hx_ne (WithLp.ofLp_injective 2
    (Prod.ext h0 (norm_eq_zero.mp (hx1_eq.symm.trans (by rw [h0, norm_zero])))))
  obtain ⟨v₀, hv₀⟩ := (finrank_le_one_iff (K := ℂ) (V := H)).mp hH.le
  obtain ⟨a, ha⟩ := hv₀ x.ofLp.1; obtain ⟨b, hb⟩ := hv₀ y.ofLp.1
  have ha_ne : a ≠ 0 := by rintro rfl; simp at ha; exact hx1_ne ha.symm
  let c : ℂ := b / a
  have hy1_cx1 : y.ofLp.1 = c • x.ofLp.1 := by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ b ha_ne]
  have hinner_eq : ⟪x.ofLp.2, y.ofLp.2⟫_ℂ = c * ((‖x.ofLp.1‖ ^ 2 : ℝ) : ℂ) := by
    have h0 := sub_eq_zero.mp (isIndefiniteOrthogonal_iff.mp hxy)
    rw [← h0, hy1_cx1, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
  have hy2_norm : ‖y.ofLp.2‖ = ‖c‖ * ‖x.ofLp.2‖ := by rw [← hy1_eq, hy1_cx1, norm_smul, hx1_eq]
  have hdiff : ‖y.ofLp.2 - c • x.ofLp.2‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hy2_norm, norm_smul]
    have hre : RCLike.re ⟪y.ofLp.2, c • x.ofLp.2⟫_ℂ = ‖c‖ ^ 2 * ‖x.ofLp.2‖ ^ 2 := by
      have hconj : ⟪y.ofLp.2, c • x.ofLp.2⟫_ℂ = starRingEnd ℂ ⟪c • x.ofLp.2, y.ofLp.2⟫_ℂ :=
        (inner_conj_symm _ _).symm
      rw [hconj, inner_smul_left, hinner_eq, hx1_eq]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [← mul_assoc, hcc, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
    rw [hre]; ring
  have hy_cx : y = c • x := WithLp.ofLp_injective 2
    (Prod.ext hy1_cx1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))))
  exact absurd (LinearIndependent.pair_iff.mp hli c (-1) (by simp [hy_cx])).2 (by norm_num)
end CausalGeometry

end
end Papers.arxiv_2210_16759
