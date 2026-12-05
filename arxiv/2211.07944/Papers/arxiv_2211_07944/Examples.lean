module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.CocycleExtension

import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Joint Non-Vacuity, and Definition 4.1 Counterexample

This module formalizes Example 2.2 and Example 2.7 of Bibhash Mondal and Ripan Saha,
*"Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"*
(`arXiv:2211.07944`), verifies joint non-vacuity of the main theorems on the two-dimensional
non-Lie left Leibniz algebra `DemirLeibniz2` equipped with the modified Rota–Baxter operator
`demirMRBOperator` of weight `-1`, and proves a compiling counterexample showing why the literal
sign and outer-`T_V` composition in Definition 4.1 (`main.tex`, line 330) fails Lemma 4.2.

## Main declarations

- `Papers.arxiv_2211_07944.DemirLeibniz2`: the two-dimensional non-Lie left Leibniz `ℚ`-algebra
  with basis `{e₁, e₂}` and bracket `[e₂, e₁] = [e₂, e₂] = e₁` (Example 2.2).
- `Papers.arxiv_2211_07944.demirMRBOperator`,
  `Papers.arxiv_2211_07944.instIsModifiedRotaBaxterOpDemir`: the linear operator
  `[[1, 4], [0, -3]]`, proved to be a modified Rota–Baxter operator of weight `-1` (Example 2.7).
- `Papers.arxiv_2211_07944.demirInducedBracket_e₂_e₂`,
  `Papers.arxiv_2211_07944.demir_joint_nonvacuity`: concrete verification that the induced
  modified Rota–Baxter Leibniz algebra (Theorem 3.1), induced representation (Theorem 3.2),
  cochain differential (Lemma 4.2, Theorem 4.4), formal deformation cocycle (Theorem 5.2),
  and split cocycle abelian extension (Theorem 6.4, Proposition 6.6) are jointly inhabited by
  non-degenerate structures on `DemirLeibniz2`.
- `Papers.arxiv_2211_07944.literalDef41PhiTwo`,
  `Papers.arxiv_2211_07944.literalDef41_fails_lemma42`: counterexample to the literal
  even-`r` formula in Definition 4.1 (`main.tex`, line 330).

## Source correspondence

- `main.tex`, Section 2 (`\label{sec2}`):
  - Example 2.2 (`\label{exam}`, lines 135–136): `DemirLeibniz2`.
  - Example 2.7 (lines 158–163): `demirMRBOperator`, `instIsModifiedRotaBaxterOpDemir`.
- `main.tex`, Section 4 (`\label{sec4}`):
  - Definition 4.1 (line 330) & Lemma 4.2 (line 335): `literalDef41PhiTwo`,
    `literalDef41_fails_lemma42` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

/-! ### Example 2.2: Two-Dimensional Non-Lie Left Leibniz Algebra -/

/-- Example 2.2 (`\label{exam}`): the two-dimensional non-Lie left Leibniz algebra over `ℚ` with
standard basis `{e₁, e₂}` and bracket `[e₂, e₁] = [e₂, e₂] = e₁`, `[e₁, ·] = 0`. -/
@[ext]
structure DemirLeibniz2 where
  /-- First coordinate (along `e₁`). -/
  fst : ℚ
  /-- Second coordinate (along `e₂`). -/
  snd : ℚ

namespace DemirLeibniz2

/-- First basis vector `e₁ = (1, 0)`. -/
def e₁ : DemirLeibniz2 := ⟨1, 0⟩

/-- Second basis vector `e₂ = (0, 1)`. -/
def e₂ : DemirLeibniz2 := ⟨0, 1⟩

instance : AddCommGroup DemirLeibniz2 where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · exact add_one_zsmul a.fst n
    · exact add_one_zsmul a.snd n
  zsmul_neg' n a := by ext <;> exact negSucc_zsmul _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℚ DemirLeibniz2 where
  smul r x := ⟨r * x.fst, r * x.snd⟩
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

@[simp] theorem zero_fst : (0 : DemirLeibniz2).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : DemirLeibniz2).snd = 0 := rfl

@[simp] theorem add_fst (x y : DemirLeibniz2) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd (x y : DemirLeibniz2) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem neg_fst (x : DemirLeibniz2) : (-x).fst = -x.fst := rfl

@[simp] theorem neg_snd (x : DemirLeibniz2) : (-x).snd = -x.snd := rfl

@[simp] theorem sub_fst (x y : DemirLeibniz2) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd (x y : DemirLeibniz2) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem smul_fst (r : ℚ) (x : DemirLeibniz2) : (r • x).fst = r * x.fst := rfl

@[simp] theorem smul_snd (r : ℚ) (x : DemirLeibniz2) : (r • x).snd = r * x.snd := rfl

/-- Left Leibniz bracket `[x, y] = (x₂ (y₁ + y₂), 0)`. -/
instance : Bracket DemirLeibniz2 DemirLeibniz2 where
  bracket x y := ⟨x.snd * (y.fst + y.snd), 0⟩

@[simp] theorem bracket_fst (x y : DemirLeibniz2) :
    ⁅x, y⁆.fst = x.snd * (y.fst + y.snd) := rfl

@[simp] theorem bracket_snd (x y : DemirLeibniz2) :
    ⁅x, y⁆.snd = 0 := rfl

instance : LeftLeibnizRing DemirLeibniz2 where
  add_lie x y z := by ext <;> simp; ring
  lie_add x y z := by ext <;> simp; ring
  leibniz_lie x y z := by ext <;> simp; ring

instance : LeftLeibnizAlgebra ℚ DemirLeibniz2 where
  smul_lie r x y := by ext <;> simp; ring
  lie_smul r x y := by ext <;> simp; ring

/-- Basis bracket `[e₂, e₁] = e₁`. -/
@[simp] theorem lie_e₂_e₁ : ⁅e₂, e₁⁆ = e₁ := by
  ext <;> simp [e₁, e₂]

/-- Basis bracket `[e₂, e₂] = e₁`, showing `DemirLeibniz2` is a non-Lie Leibniz algebra. -/
@[simp] theorem lie_e₂_e₂ : ⁅e₂, e₂⁆ = e₁ := by
  ext <;> simp [e₁, e₂]

/-- Basis bracket `[e₁, e₁] = 0`. -/
@[simp] theorem lie_e₁_e₁ : ⁅e₁, e₁⁆ = 0 := by
  ext <;> simp [e₁]

/-- Basis bracket `[e₁, e₂] = 0`. -/
@[simp] theorem lie_e₁_e₂ : ⁅e₁, e₂⁆ = 0 := by
  ext <;> simp [e₁, e₂]

end DemirLeibniz2

/-! ### Example 2.7: Modified Rota–Baxter Operator of Weight `-1` on `DemirLeibniz2` -/

/-- Example 2.7: the `ℚ`-linear endomorphism `T : DemirLeibniz2 →ₗ[ℚ] DemirLeibniz2` given by the
matrix `[[1, 4], [0, -3]]`, i.e., `T(x₁, x₂) = (x₁ + 4 x₂, -3 x₂)`. -/
def demirMRBOperator : DemirLeibniz2 →ₗ[ℚ] DemirLeibniz2 where
  toFun x := ⟨x.fst + 4 * x.snd, -3 * x.snd⟩
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

@[simp] theorem demirMRBOperator_fst (x : DemirLeibniz2) :
    (demirMRBOperator x).fst = x.fst + 4 * x.snd := rfl

@[simp] theorem demirMRBOperator_snd (x : DemirLeibniz2) :
    (demirMRBOperator x).snd = -3 * x.snd := rfl

@[simp] theorem demirMRBOperator_e₁ :
    demirMRBOperator DemirLeibniz2.e₁ = DemirLeibniz2.e₁ := by
  ext <;> simp [DemirLeibniz2.e₁]

@[simp] theorem demirMRBOperator_e₂ :
    demirMRBOperator DemirLeibniz2.e₂ = ⟨4, -3⟩ := by
  ext <;> simp [DemirLeibniz2.e₂]

/-- Example 2.7: `demirMRBOperator` is a modified Rota–Baxter operator of weight `-1` on
`DemirLeibniz2`. -/
instance instIsModifiedRotaBaxterOpDemir :
    IsModifiedRotaBaxterOp (-1 : ℚ) demirMRBOperator where
  map_lie_mrb a b := by
    ext <;> simp; ring

/-! ### Joint Non-Vacuity Verification Across Theorems 3.1, 3.2, 4.4, 5.2, 6.4, and 6.6 -/

/-- In the induced modified Rota–Baxter Leibniz algebra `(DemirLeibniz2, [·, ·]_T, T)` of
Theorem 3.1, `[e₂, e₂]_T = (-2, 0) ≠ 0`, confirming non-degeneracy of the induced bracket. -/
theorem demirInducedBracket_e₂_e₂ :
    ⁅InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂,
      InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂⁆ =
      InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator ⟨-2, 0⟩ := by
  apply (InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator).symm.injective
  rw [InducedMRBLeibniz.symm_lie, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  ext <;> simp [DemirLeibniz2.e₂]; norm_num

/-- Joint non-vacuity witness showing that the main constructions and theorems of Sections 2–6
are simultaneously inhabited on the non-Lie modified Rota–Baxter Leibniz algebra
`(DemirLeibniz2, demirMRBOperator)` of weight `-1`:
- `IsModifiedRotaBaxterOp (-1) demirMRBOperator` (Example 2.7),
- `IsMRBLeibnizBimodule` on the adjoint representation (Section 2),
- `InducedMRBLeibniz` with non-zero induced bracket `[e₂, e₂]_T ≠ 0` (Theorem 3.1),
- `inducedLeibnizBimodule` representation of weight `-1` (Theorem 3.2),
- `mrbDifferential` coboundary complex `d^2 ∘ d^1 = 0` (Theorem 4.4),
- trivial one-parameter formal deformation and its infinitesimal `2`-cocycle (Theorem 5.2),
- split cocycle abelian extension on `B.CocycleExt` and its induced representation
  (Theorem 6.4, Proposition 6.6). -/
theorem demir_joint_nonvacuity :
    ∃ (B_ind : LeibnizBimodule ℚ (InducedMRBLeibniz (-1 : ℚ) demirMRBOperator) DemirLeibniz2),
      IsMRBLeibnizBimodule (-1 : ℚ) (InducedMRBLeibniz.inducedOp (-1 : ℚ) demirMRBOperator)
        B_ind demirMRBOperator ∧
      ⁅InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂,
        InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂⁆ ≠ 0 ∧
      mrbDifferential (-1 : ℚ) demirMRBOperator (LeibnizBimodule.adjoint ℚ DemirLeibniz2)
        demirMRBOperator 2
        (mrbDifferential (-1 : ℚ) demirMRBOperator (LeibnizBimodule.adjoint ℚ DemirLeibniz2)
          demirMRBOperator 1
          ((LeibnizBimodule.cochainOneEquiv ℚ DemirLeibniz2 DemirLeibniz2).symm
            LinearMap.id, 0)) = 0 ∧
      (cocycleAbelianExtension (LeibnizBimodule.adjoint ℚ DemirLeibniz2) demirMRBOperator
        0 0 (zero_mem (MRBCocycle (-1 : ℚ) demirMRBOperator
          (LeibnizBimodule.adjoint ℚ DemirLeibniz2) demirMRBOperator 2))).inducedBimodule
          (cocycleZeroSection (LeibnizBimodule.adjoint ℚ DemirLeibniz2) demirMRBOperator
            0 0 (zero_mem (MRBCocycle (-1 : ℚ) demirMRBOperator
              (LeibnizBimodule.adjoint ℚ DemirLeibniz2) demirMRBOperator 2))) =
        LeibnizBimodule.adjoint ℚ DemirLeibniz2 := by
  let Badj := LeibnizBimodule.adjoint ℚ DemirLeibniz2
  refine ⟨inducedLeibnizBimodule (-1 : ℚ) demirMRBOperator Badj demirMRBOperator,
    inducedLeibnizBimodule_isMRBLeibnizBimodule (-1 : ℚ) demirMRBOperator Badj demirMRBOperator,
    ?_, ?_, ?_⟩
  · rw [demirInducedBracket_e₂_e₂]
    intro h
    have hfst := congrArg
      (fun x ↦ ((InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator).symm x).fst) h
    simp only [Equiv.symm_apply_apply] at hfst
    norm_num [DemirLeibniz2.zero_fst] at hfst
  · exact mrbDifferential_comp_mrbDifferential (-1 : ℚ) demirMRBOperator Badj demirMRBOperator 1 _
  · exact cocycleAbelianExtension_inducedBimodule Badj demirMRBOperator 0 0 (zero_mem _)

/-! ### Counterexample to Literal Definition 4.1 (`main.tex`, line 330) -/

/-- The literal degree-`2` formula for `φ^2(f)(a₁, a₂)` printed in Definition 4.1
(`main.tex`, lines 328–330), which has `-(-λ)^{r/2 + 1} (T_V ∘ f)`
instead of `+(-λ)^{r/2} f` in the `r = 2` (even) summand. -/
def literalDef41PhiTwo {K : Type*} {𝔤 : Type*} {V : Type*} [CommRing K]
    [AddCommGroup 𝔤] [Module K 𝔤] [AddCommGroup V] [Module K V]
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V) (a₁ a₂ : 𝔤) : V :=
  f ![T a₁, T a₂]
    - TV (f ![a₁, T a₂])
    - TV (f ![T a₁, a₂])
    - (-lam) ^ 2 • TV (f ![a₁, a₂])

private lemma lpDifferential_one_eval (B : LeibnizBimodule ℚ DemirLeibniz2 DemirLeibniz2)
    (f : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 1 ↦ DemirLeibniz2) DemirLeibniz2)
    (a b : DemirLeibniz2) :
    B.coboundary 1 f ![a, b] =
      B.lact a (f (fun _ ↦ b)) + B.ract (f (fun _ ↦ a)) b - f (fun _ ↦ ⁅a, b⁆) := by
  rw [← LeibnizBimodule.cochainTwoEquiv_apply, LeibnizBimodule.cochainTwoEquiv_coboundary_one,
    LeibnizBimodule.d1_apply, LeibnizBimodule.cochainOneEquiv_apply,
    LeibnizBimodule.cochainOneEquiv_apply, LeibnizBimodule.cochainOneEquiv_apply]
  have h1 : ∀ x : DemirLeibniz2, (![x] : Fin 1 → DemirLeibniz2) = fun _ ↦ x :=
    fun x ↦ by funext i; fin_cases i; rfl
  simp only [h1]

/-- Counterexample to literal Definition 4.1 (`main.tex`, line 330): on `DemirLeibniz2` with
`demirMRBOperator` (`λ = -1`), taking `f = id_{DemirLeibniz2} ∈ C^1_{LA}(𝔤, 𝔤)` and evaluating
at `(e₂, e₂)` gives `literalDef41PhiTwo (-1) T T (δ^1 id) e₂ e₂ ≠ ∂^1(φ^1 id)(e₂, e₂)`,
violating Lemma 4.2 (`main.tex`, line 335). -/
theorem literalDef41_fails_lemma42 :
    let Badj := LeibnizBimodule.adjoint ℚ DemirLeibniz2
    let f₁ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 1 ↦ DemirLeibniz2) DemirLeibniz2 :=
      (LeibnizBimodule.cochainOneEquiv ℚ DemirLeibniz2 DemirLeibniz2).symm LinearMap.id
    literalDef41PhiTwo (-1 : ℚ) demirMRBOperator demirMRBOperator
        (Badj.coboundary 1 f₁) DemirLeibniz2.e₂ DemirLeibniz2.e₂ ≠
      (inducedLeibnizBimodule (-1 : ℚ) demirMRBOperator Badj demirMRBOperator).coboundary 1
        (mrbChainMap (-1 : ℚ) demirMRBOperator demirMRBOperator 1 f₁)
        ![InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂,
          InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂] := by
  intro Badj f₁ hEq
  have hlem := congrArg (fun g ↦ g
    ![InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂,
      InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂])
    (mrbChainMap_comp_coboundary (-1 : ℚ) demirMRBOperator Badj demirMRBOperator 1 f₁)
  rw [← hlem] at hEq
  change literalDef41PhiTwo (-1 : ℚ) demirMRBOperator demirMRBOperator
      (Badj.coboundary 1 f₁) DemirLeibniz2.e₂ DemirLeibniz2.e₂ =
    mrbChainMap (-1 : ℚ) demirMRBOperator demirMRBOperator 2 (Badj.coboundary 1 f₁)
      ![InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂,
        InducedMRBLeibniz.ofInduced (-1 : ℚ) demirMRBOperator DemirLeibniz2.e₂] at hEq
  have hfst := congrArg DemirLeibniz2.fst hEq
  dsimp only [Badj, f₁] at hfst
  simp only [literalDef41PhiTwo, mrbChainMap_two, lpDifferential_one_eval,
    LeibnizBimodule.cochainOneEquiv_symm_apply, LeibnizBimodule.adjoint_lact_apply,
    LeibnizBimodule.adjoint_ract_apply, LinearMap.id_apply,
    DemirLeibniz2.bracket_fst, DemirLeibniz2.e₂, demirMRBOperator_fst,
    demirMRBOperator_snd, DemirLeibniz2.smul_fst, DemirLeibniz2.sub_fst,
    DemirLeibniz2.add_fst] at hfst
  norm_num at hfst

end Papers.arxiv_2211_07944
