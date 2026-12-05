module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2210_16759.PseudoUnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Operator Möbius Transformations, Linear Fractional Action, and Carathéodory Metric

Defines the linear fractional action `moebiusAction` of pseudo-unitary block operators, the
operator Möbius map `operatorMoebius` (`\label{eq:14}`), the Halmos–Franzoni dilation
`moebiusDilation`, and the Carathéodory distance `caratheodoryDist`, proving biholomorphicity on
`operatorUnitBall` and continuity on `operatorClosedUnitBall` for `arXiv:2210.16759v1`.

## Main declarations
* `Papers.arxiv_2210_16759.moebiusAction`, `Papers.arxiv_2210_16759.moebiusAction_scalar_one`
* `Papers.arxiv_2210_16759.operatorMoebius`, `Papers.arxiv_2210_16759.moebiusDilation`,
  `Papers.arxiv_2210_16759.isPseudoUnitary_moebiusDilation`,
  `Papers.arxiv_2210_16759.moebiusAction_moebiusDilation`
* `Papers.arxiv_2210_16759.IsPseudoUnitary.isBiholomorphicOn_moebiusAction`,
  `Papers.arxiv_2210_16759.isBiholomorphicOn_operatorMoebius`,
  `Papers.arxiv_2210_16759.caratheodoryDist`

## Source correspondence
* `\label{eq:14}`, `\label{d}` (`main.tex` lines 169–173, 198, 249–251): `operatorMoebius`,
  `moebiusDilation`, `moebiusAction`, `moebiusAction_scalar_one`, `caratheodoryDist`.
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
private lemma inv_comp_self_comp {P : L[E, E]} (hP : IsUnit P) (X : L[F, E]) :
    Ring.inverse P ∘L (P ∘L X) = X := by
  have h : Ring.inverse P ∘L P = 1 := Ring.inverse_mul_cancel P hP
  rw [← comp_assoc, h, one_comp_eq]
private lemma self_comp_inv_comp {P : L[E, E]} (hP : IsUnit P) (X : L[F, E]) :
    P ∘L (Ring.inverse P ∘L X) = X := by
  have h : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hP
  rw [← comp_assoc, h, one_comp_eq]
private lemma comp_self_comp_inv {P : L[E, E]} (hP : IsUnit P) (X : L[E, F]) :
    (X ∘L P) ∘L Ring.inverse P = X := by
  have h : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hP; rw [comp_assoc, h, comp_one_eq]
private lemma adjoint_ringInverse_comp_self [CompleteSpace E] {W : L[E, E]} (hW : IsUnit W) :
    W† ∘L (Ring.inverse W)† = 1 := by
  have h := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel W hW)
  change ((Ring.inverse W ∘L W)†) = (1 : L[E, E])† at h
  rwa [adjoint_comp, adjoint_one] at h
end LocalHelpers
section CompleteLocalHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
private lemma nonneg_one_sub_comp_adjoint {T : L[F, E]} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : L[E, E]) - T ∘L T† :=
  sub_nonneg.mpr (T.self_comp_adjoint_le_one_iff.mpr hT)
private def sigJ : End₂[E, F] := blockOp 1 0 0 (-1)
private lemma preserves_indefiniteForm_iff_sigJ {T : End₂[E, F]} :
    (∀ x y, indefiniteForm (T x) (T y) = indefiniteForm x y) ↔ (sigJ ∘L T† ∘L sigJ) ∘L T = 1 := by
  have hsig2 : (sigJ : End₂[E, F]) ∘L sigJ = 1 := by simp [sigJ, one_comp_eq]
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
      _ = 1 := by rw [h, hsig2]
  · calc T† ∘L sigJ ∘L T = (sigJ ∘L sigJ) ∘L (T† ∘L sigJ ∘L T) := by rw [hsig2, one_comp_eq]
      _ = sigJ ∘L ((sigJ ∘L T† ∘L sigJ) ∘L T) := by simp only [comp_assoc]
      _ = sigJ := by rw [h, comp_one_eq]
private lemma one_sub_inv_sandwich {W : L[E, E]} {Q : L[F, E]} (hW : IsUnit W) :
    (1 : L[E, E]) - (Ring.inverse W ∘L Q) ∘L (Ring.inverse W ∘L Q)† =
      Ring.inverse W ∘L (W ∘L W† - Q ∘L Q†) ∘L (Ring.inverse W)† := by
  have hWR : Ring.inverse W ∘L W = 1 := Ring.inverse_mul_cancel W hW
  have hWR_adj : W† ∘L (Ring.inverse W)† = 1 := by
    simpa only [adjoint_comp, adjoint_one] using congrArg ContinuousLinearMap.adjoint hWR
  rw [adjoint_comp, sub_comp, comp_sub]
  have h1 : Ring.inverse W ∘L (W ∘L W†) ∘L (Ring.inverse W)† = 1 := by
    calc Ring.inverse W ∘L (W ∘L W†) ∘L (Ring.inverse W)†
        = (Ring.inverse W ∘L W) ∘L (W† ∘L (Ring.inverse W)†) := by simp only [comp_assoc]
      _ = 1 := by rw [hWR, hWR_adj, comp_one_eq]
  rw [h1]; simp only [comp_assoc]
end CompleteLocalHelpers

/-! ### 5. Operator Möbius transformations, fractional action, and Carathéodory distance -/
section MoebiusBasic
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-- **Linear fractional action** $\psi(T)(A) = (B A + C)(D A + E)^{-1}$ (`\label{c}`). -/
def moebiusAction (T : End₂[H, K]) (A : L[K, H]) : L[K, H] :=
  (blockEntry11 T ∘L A + blockEntry12 T) ∘L Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T)
lemma moebiusAction_def (T : End₂[H, K]) (A : L[K, H]) : moebiusAction T A =
    (blockEntry11 T ∘L A + blockEntry12 T) ∘L Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T) :=
  by rfl
/-- The identity operator acts as the identity on `K →L[ℂ] H` under `moebiusAction`. -/
@[simp, grind =] theorem moebiusAction_one (A : L[K, H]) :
    moebiusAction (1 : End₂[H, K]) A = A := by
  rw [moebiusAction_def, ← blockOp_one]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp, zero_comp, add_zero, zero_add, Ring.inverse_one, one_comp_eq,
    comp_one_eq]
/-- Unimodular scalar multiples `c • 1` act trivially under `moebiusAction` (`\label{d}`). -/
theorem moebiusAction_scalar_one {c : ℂ} (hc : ‖c‖ = 1) (A : L[K, H]) :
    moebiusAction (c • (1 : End₂[H, K])) A = A := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  let u : L[K, K]ˣ := ⟨c • 1, c⁻¹ • 1,
    by change (c • (1 : L[K, K])) ∘L (c⁻¹ • 1) = 1
       rw [smul_comp, comp_smul, one_comp_eq, smul_smul, mul_inv_cancel₀ hc0, one_smul],
    by change (c⁻¹ • (1 : L[K, K])) ∘L (c • 1) = 1
       rw [smul_comp, comp_smul, one_comp_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  have hinv : Ring.inverse (c • (1 : L[K, K])) = c⁻¹ • 1 := Ring.inverse_unit u
  rw [moebiusAction_def, ← blockOp_one, ← blockOp_smul]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp, smul_zero, zero_comp, add_zero, zero_add, hinv, smul_comp, comp_smul,
    one_comp_eq, comp_one_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
private def graphEmb (A : L[K, H]) : L[K, Lp₂[H, K]] :=
  WithLp.inlL 2 ℂ H K ∘L A + WithLp.inrL 2 ℂ H K
private lemma comp_graphEmb (T : End₂[H, K]) (A : L[K, H]) : T ∘L graphEmb A =
    WithLp.inlL 2 ℂ H K ∘L (blockEntry11 T ∘L A + blockEntry12 T) +
      WithLp.inrL 2 ℂ H K ∘L (blockEntry21 T ∘L A + blockEntry22 T) := by
  refine ContinuousLinearMap.ext fun k ↦ ?_
  have hTk : T (graphEmb A k) =
      T (WithLp.inlL 2 ℂ H K (A k)) + T (WithLp.inrL 2 ℂ H K k) := map_add T _ _
  apply WithLp.ofLp_injective; ext <;> simp [hTk, WithLp.ofLp_fst, WithLp.ofLp_snd]
end MoebiusBasic

section Moebius
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- **Operator-valued Möbius transformation** (`\label{eq:14}`). -/
def operatorMoebius (B A : L[K, H]) : L[K, H] :=
  Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt ∘L (A + B) ∘L
    Ring.inverse ((1 : L[K, K]) + B† ∘L A) ∘L ((1 : L[K, K]) - B† ∘L B).posSqrt
lemma operatorMoebius_def (B A : L[K, H]) :
    operatorMoebius B A = Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt ∘L (A + B) ∘L
      Ring.inverse ((1 : L[K, K]) + B† ∘L A) ∘L ((1 : L[K, K]) - B† ∘L B).posSqrt := by rfl
/-- **Halmos–Franzoni Möbius dilation** (`T_2` in `main.tex` lines 252–255). -/
def moebiusDilation (A : L[K, H]) : End₂[H, K] :=
  blockOp (Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt)
    (Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt ∘L A)
    (Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt ∘L A†)
    (Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt)
lemma moebiusDilation_def (A : L[K, H]) :
    moebiusDilation A = blockOp (Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt)
      (Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt ∘L A)
      (Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt ∘L A†)
      (Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt) := by rfl
private lemma ringInverse_comp_posSqrt_intertwine {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt ∘L A =
      A ∘L Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt := by
  have h1 := comp_posSqrt_one_sub_adjoint_comp (mem_operatorUnitBall_iff.mp hA).le
  calc Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt ∘L A
      = Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt ∘L
          ((A ∘L ((1 : L[K, K]) - A† ∘L A).posSqrt) ∘L
            Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt) := by
          rw [comp_self_comp_inv (isUnit_posSqrt_one_sub_adjoint_comp hA) A]
    _ = A ∘L Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt := by
        rw [h1, comp_assoc, inv_comp_self_comp (isUnit_posSqrt_one_sub_comp_adjoint hA)]
/-- For `A ∈ operatorUnitBall H K`, `moebiusDilation A` is self-adjoint (`main.tex` line 250). -/
theorem isSelfAdjoint_moebiusDilation {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsSelfAdjoint (moebiusDilation A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', moebiusDilation_def, adjoint_blockOp,
    blockOp_eq_iff]
  have hsaH : (Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt)† =
      Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_posSqrt ((1 : L[H, H]) - A ∘L A†)).ringInverse
  have hsaK : (Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt)† =
      Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_posSqrt ((1 : L[K, K]) - A† ∘L A)).ringInverse
  have hint := ringInverse_comp_posSqrt_intertwine hA
  have hint_adj : A† ∘L Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt =
      Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt ∘L A† := by
    simpa only [adjoint_comp, hsaH, hsaK] using congrArg ContinuousLinearMap.adjoint hint
  exact ⟨hsaH, by rw [adjoint_comp, adjoint_adjoint, hsaK, ← hint],
    by rw [adjoint_comp, hsaH, hint_adj], hsaK⟩
private lemma inv_posSqrt_sq_sub {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {X : L[E₁, E₂]} (hX : X ∈ operatorUnitBall E₂ E₁) :
    Ring.inverse ((1 : L[E₂, E₂]) - X ∘L X†).posSqrt ∘L
        Ring.inverse ((1 : L[E₂, E₂]) - X ∘L X†).posSqrt -
      (Ring.inverse ((1 : L[E₂, E₂]) - X ∘L X†).posSqrt ∘L X) ∘L
        (X† ∘L Ring.inverse ((1 : L[E₂, E₂]) - X ∘L X†).posSqrt) = 1 := by
  set S := ((1 : L[E₂, E₂]) - X ∘L X†).posSqrt; set B := Ring.inverse S
  have hL : B ∘L S = 1 := Ring.inverse_mul_cancel S (isUnit_posSqrt_one_sub_comp_adjoint hX)
  have hR : S ∘L B = 1 := Ring.mul_inverse_cancel S (isUnit_posSqrt_one_sub_comp_adjoint hX)
  calc B ∘L B - (B ∘L X) ∘L (X† ∘L B) = B ∘L ((1 - X ∘L X†) ∘L B) := by
          rw [sub_comp, comp_sub, one_comp_eq]; simp only [comp_assoc]
    _ = B ∘L ((S ∘L S) ∘L B) := by
          have hle : ‖X‖ ≤ 1 := (mem_operatorUnitBall_iff.mp hX).le
          rw [posSqrt_comp_posSqrt (nonneg_one_sub_comp_adjoint hle)]
    _ = (B ∘L S) ∘L (S ∘L B) := by simp only [comp_assoc]
    _ = 1 := by rw [hL, hR, comp_one_eq]
private lemma moebiusDilation_neg_comp {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    moebiusDilation (-A) ∘L moebiusDilation A = 1 := by
  set BH := Ring.inverse ((1 : L[H, H]) - A ∘L A†).posSqrt
  set EK := Ring.inverse ((1 : L[K, K]) - A† ∘L A).posSqrt
  have hBH_adj : BH† = BH :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_posSqrt _).ringInverse
  have hEK_adj : EK† = EK :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_posSqrt _).ringInverse
  have hint : BH ∘L A = A ∘L EK := ringInverse_comp_posSqrt_intertwine hA
  have hint_adj : A† ∘L BH = EK ∘L A† := by
    simpa only [adjoint_comp, hBH_adj, hEK_adj] using congrArg ContinuousLinearMap.adjoint hint
  have hAd : A† ∈ operatorUnitBall K H := by simpa using hA
  have h11 : BH ∘L BH + -(BH ∘L A) ∘L (EK ∘L A†) = 1 := by
    rw [← hint_adj, ← sub_eq_add_neg]; exact inv_posSqrt_sq_sub hA
  have h22 : -(EK ∘L A†) ∘L (BH ∘L A) + EK ∘L EK = 1 := by
    rw [hint, add_comm, ← sub_eq_add_neg]
    simpa only [EK, adjoint_adjoint] using inv_posSqrt_sq_sub hAd
  rw [moebiusDilation_def, moebiusDilation_def]
  simp only [neg_comp, map_neg, comp_neg, neg_neg, ← blockOp_one, blockOp_comp_blockOp,
    blockOp_eq_iff]
  refine ⟨h11, ?_, ?_, h22⟩
  · change BH ∘L (BH ∘L A) + -((BH ∘L A) ∘L EK) = 0
    rw [show BH ∘L (BH ∘L A) = (BH ∘L A) ∘L EK from by
      calc BH ∘L (BH ∘L A) = BH ∘L (A ∘L EK) := by rw [hint]
        _ = (BH ∘L A) ∘L EK := (comp_assoc _ _ _).symm, add_neg_cancel]
  · change -((EK ∘L A†) ∘L BH) + EK ∘L (EK ∘L A†) = 0
    rw [comp_assoc, hint_adj, neg_add_cancel]
/-- For `A ∈ operatorUnitBall H K`, `moebiusDilation A` is pseudo-unitary (`main.tex` line 250). -/
theorem isPseudoUnitary_moebiusDilation {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsPseudoUnitary (moebiusDilation A) := by
  have hL := moebiusDilation_neg_comp hA
  have hR : moebiusDilation A ∘L moebiusDilation (-A) = 1 := by
    simpa only [neg_neg] using moebiusDilation_neg_comp (neg_mem_operatorUnitBall_iff.mpr hA)
  have hsig : sigJ ∘L (moebiusDilation A)† ∘L sigJ = moebiusDilation (-A) := by
    rw [(isSelfAdjoint_moebiusDilation hA).adjoint_eq]
    simp [sigJ, moebiusDilation_def, one_comp_eq, comp_one_eq]
  refine isPseudoUnitary_iff.mpr
    ⟨⟨fun x y hxy ↦ ?_, fun x ↦ ⟨moebiusDilation (-A) x, congr($hR x)⟩⟩,
      preserves_indefiniteForm_iff_sigJ.mpr (hsig.symm ▸ hL)⟩
  calc x = moebiusDilation (-A) (moebiusDilation A x) := (congr($hL x)).symm
    _ = y := by rw [hxy]; exact congr($hL y)
/-- The inverse of `moebiusDilation B` for `B ∈ operatorUnitBall H K` is `moebiusDilation (-B)`. -/
theorem inverse_moebiusDilation {B : L[K, H]} (hB : B ∈ operatorUnitBall H K) :
    Ring.inverse (moebiusDilation B) = moebiusDilation (-B) := by
  calc Ring.inverse (moebiusDilation B)
      = (moebiusDilation (-B) ∘L moebiusDilation B) ∘L Ring.inverse (moebiusDilation B) := by
          rw [moebiusDilation_neg_comp hB, one_comp_eq]
    _ = moebiusDilation (-B) := comp_self_comp_inv (isPseudoUnitary_moebiusDilation hB).isUnit _
private lemma opNorm_lt_one_of_sq_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {F : L[E₁, E₂]} {U : L[E₁, E₁]} {g : E₁ → E₁} {c : ℝ}
    (hUg : ∀ y, U (g y) = y) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hquad : ∀ y, ‖F y‖ ^ 2 - ‖y‖ ^ 2 ≤ (c - 1) * ‖g y‖ ^ 2) : ‖F‖ < 1 := by
  set M : ℝ := 1 + ‖U‖; have hM1 : 1 ≤ M := by simp only [M]; linarith [norm_nonneg U]
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hM1)
  set δ : ℝ := (1 - c) / M ^ 2; have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hc1) hM2_pos
  have hδ_le : δ ≤ 1 := by rw [div_le_one hM2_pos]; nlinarith
  set r : ℝ := Real.sqrt (1 - δ)
  have hr_lt : r < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ_le) (by linarith)
  refine lt_of_le_of_lt (F.opNorm_le_bound (Real.sqrt_nonneg _) fun y ↦ ?_) hr_lt
  have hy_le : ‖y‖ ≤ M * ‖g y‖ := by
    calc ‖y‖ = ‖U (g y)‖ := by rw [hUg]
      _ ≤ ‖U‖ * ‖g y‖ := U.le_opNorm _
      _ ≤ M * ‖g y‖ := by gcongr; simp [M]
  have hk_lb : ‖y‖ ^ 2 / M ^ 2 ≤ ‖g y‖ ^ 2 := (div_le_iff₀' hM2_pos).mpr
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy_le 2)
  have hF_sq : ‖F y‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ_le)]
    have h1 : (1 - c) * (‖y‖ ^ 2 / M ^ 2) ≤ (1 - c) * ‖g y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hk_lb (sub_pos.mpr hc1).le
    have h2 : (1 - δ) * ‖y‖ ^ 2 = ‖y‖ ^ 2 - (1 - c) * (‖y‖ ^ 2 / M ^ 2) := by simp only [δ]; ring
    linarith [hquad y]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hF_sq
private lemma norm_lt_one_of_one_sub_comp_adjoint_eq_inv_comp_adjoint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {Q : L[E₁, E₂]} {W : L[E₂, E₂]} (hW : IsUnit W)
    (heq : (1 : L[E₂, E₂]) - Q ∘L Q† = Ring.inverse W ∘L (Ring.inverse W)†) : ‖Q‖ < 1 := by
  have hRW_adj : W† ∘L (Ring.inverse W)† = 1 := adjoint_ringInverse_comp_self hW
  set R := (Ring.inverse W)†; rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint Q]
  refine opNorm_lt_one_of_sq_sub_le (U := W†) (g := fun y ↦ R y) (c := 0)
    (fun y ↦ by rw [← comp_apply, hRW_adj, clm_one_apply]) le_rfl zero_lt_one fun y ↦ ?_
  have h0 := congr(RCLike.re ⟪$heq y, y⟫_ℂ)
  simp only [sub_apply, clm_one_apply, comp_apply, inner_sub_left, map_sub] at h0
  rw [← adjoint_inner_right Q, ← adjoint_inner_right (Ring.inverse W)] at h0
  simp only [R, inner_self_eq_norm_sq] at h0; linarith
/-- For every pseudo-unitary `T`, `‖Ring.inverse (blockEntry22 T) ∘L blockEntry21 T‖ < 1`. -/
theorem IsPseudoUnitary.norm_inv_blockEntry22_comp_blockEntry21_lt_one {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) : ‖Ring.inverse (blockEntry22 T) ∘L blockEntry21 T‖ < 1 := by
  refine norm_lt_one_of_one_sub_comp_adjoint_eq_inv_comp_adjoint hT.isUnit_blockEntry22 ?_
  rw [one_sub_inv_sandwich hT.isUnit_blockEntry22,
    (isPseudoUnitary_iff_block_relations.mp hT).2.2.2.2.1, one_comp_eq]
/-- Invertibility of `blockEntry21 T ∘L A + blockEntry22 T` on `operatorClosedUnitBall H K`. -/
theorem IsPseudoUnitary.isUnit_blockEntry21_comp_add_blockEntry22 {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) :
    IsUnit (blockEntry21 T ∘L A + blockEntry22 T) := by
  have hE : IsUnit (blockEntry22 T) := hT.isUnit_blockEntry22
  have hQ : ‖Ring.inverse (blockEntry22 T) ∘L blockEntry21 T‖ < 1 :=
    hT.norm_inv_blockEntry22_comp_blockEntry21_lt_one
  have hAnorm : ‖A‖ ≤ 1 := mem_operatorClosedUnitBall_iff.mp hA
  have hnorm : ‖-((Ring.inverse (blockEntry22 T) ∘L blockEntry21 T) ∘L A)‖ < 1 := by
    rw [norm_neg]
    calc ‖(Ring.inverse (blockEntry22 T) ∘L blockEntry21 T) ∘L A‖
        ≤ ‖Ring.inverse (blockEntry22 T) ∘L blockEntry21 T‖ * ‖A‖ := opNorm_comp_le _ _
      _ < 1 := by
        nlinarith [norm_nonneg (Ring.inverse (blockEntry22 T) ∘L blockEntry21 T), norm_nonneg A]
  have hu0 :
      IsUnit ((1 : L[K, K]) - -((Ring.inverse (blockEntry22 T) ∘L blockEntry21 T) ∘L A)) :=
    (Units.oneSub (-((Ring.inverse (blockEntry22 T) ∘L blockEntry21 T) ∘L A)) hnorm).isUnit
  rw [sub_neg_eq_add] at hu0
  have hfact : blockEntry21 T ∘L A + blockEntry22 T =
      blockEntry22 T ∘L (1 + (Ring.inverse (blockEntry22 T) ∘L blockEntry21 T) ∘L A) := by
    rw [comp_add, comp_one_eq, ← comp_assoc, self_comp_inv_comp hE, add_comm]
  rw [hfact]; exact hE.mul hu0
private lemma comp_graphEmb_eq {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) :
    T ∘L graphEmb A =
      graphEmb (moebiusAction T A) ∘L (blockEntry21 T ∘L A + blockEntry22 T) := by
  have hinv :
      Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T) ∘L
        (blockEntry21 T ∘L A + blockEntry22 T) = 1 :=
    Ring.inverse_mul_cancel _ (hT.isUnit_blockEntry21_comp_add_blockEntry22 hA)
  rw [comp_graphEmb, graphEmb, add_comp, comp_assoc, moebiusAction_def, comp_assoc, hinv,
    comp_one_eq]
private lemma moebiusAction_norm_sq_sub {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) (y : K) :
    ‖moebiusAction T A y‖ ^ 2 - ‖y‖ ^ 2 =
      ‖A (Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T) y)‖ ^ 2 -
        ‖Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T) y‖ ^ 2 := by
  set U := blockEntry21 T ∘L A + blockEntry22 T; set k := Ring.inverse U y
  have hU_inv : U ∘L Ring.inverse U = 1 :=
    Ring.mul_inverse_cancel U (hT.isUnit_blockEntry21_comp_add_blockEntry22 hA)
  have hUk : U k = y := by simpa only [comp_apply, clm_one_apply] using congr($hU_inv y)
  have hTk : T (graphEmb A k) = WithLp.toLp 2 (moebiusAction T A y, y) := by
    have h1 := congr($(comp_graphEmb_eq hT hA) k)
    have h1' : T (graphEmb A k) =
        WithLp.toLp 2 ((moebiusAction T A) (U k), 0) + WithLp.toLp 2 (0, U k) := by
      simpa only [comp_apply, U, graphEmb, add_apply, WithLp.inlL_apply, WithLp.inrL_apply]
        using h1
    rw [hUk] at h1'; rw [h1']; apply WithLp.ofLp_injective; ext <;> simp
  have hpres := congrArg Complex.re ((isPseudoUnitary_iff.mp hT).2 (graphEmb A k) (graphEmb A k))
  rw [hTk, re_indefiniteForm_self, re_indefiniteForm_self] at hpres
  simpa [graphEmb, WithLp.ofLp_fst, WithLp.ofLp_snd] using hpres
/-- For every pseudo-unitary `T`, `moebiusAction T` maps `operatorClosedUnitBall H K` to itself. -/
theorem IsPseudoUnitary.mapsTo_moebiusAction_closedBall {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    MapsTo (moebiusAction T) (operatorClosedUnitBall H K) (operatorClosedUnitBall H K) := by
  intro A hA; rw [mem_operatorClosedUnitBall_iff] at hA ⊢
  refine (moebiusAction T A).opNorm_le_bound zero_le_one fun y ↦ ?_; rw [one_mul]
  have hdiff := moebiusAction_norm_sq_sub hT (mem_operatorClosedUnitBall_iff.mpr hA) y
  set k := Ring.inverse (blockEntry21 T ∘L A + blockEntry22 T) y
  have hAk : ‖A k‖ ^ 2 ≤ ‖k‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using A.le_of_opNorm_le hA k) 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
/-- For every pseudo-unitary `T`, `moebiusAction T` maps `operatorUnitBall H K` to itself. -/
theorem IsPseudoUnitary.mapsTo_moebiusAction_ball {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    MapsTo (moebiusAction T) (operatorUnitBall H K) (operatorUnitBall H K) := by
  intro A hA
  have hAcl : A ∈ operatorClosedUnitBall H K := operatorUnitBall_subset_operatorClosedUnitBall hA
  rw [mem_operatorUnitBall_iff] at hA ⊢; set U := blockEntry21 T ∘L A + blockEntry22 T
  have hmul : U ∘L Ring.inverse U = 1 :=
    Ring.mul_inverse_cancel U (hT.isUnit_blockEntry21_comp_add_blockEntry22 hAcl)
  refine opNorm_lt_one_of_sq_sub_le (U := U) (g := fun y ↦ Ring.inverse U y) (c := ‖A‖ ^ 2)
    (fun y ↦ by simpa only [comp_apply, clm_one_apply] using congr($hmul y))
    (sq_nonneg _) (by nlinarith [norm_nonneg A]) fun y ↦ ?_
  have hdiff : ‖moebiusAction T A y‖ ^ 2 - ‖y‖ ^ 2 =
      ‖A (Ring.inverse U y)‖ ^ 2 - ‖Ring.inverse U y‖ ^ 2 := moebiusAction_norm_sq_sub hT hAcl y
  have hAk : ‖A (Ring.inverse U y)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖Ring.inverse U y‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (Ring.inverse U y)) 2
  linarith
/-- Homomorphism property of `moebiusAction` on `operatorClosedUnitBall H K`. -/
theorem moebiusAction_comp {S T : End₂[H, K]} (hS : IsPseudoUnitary S) (hT : IsPseudoUnitary T)
    {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) :
    moebiusAction (S ∘L T) A = moebiusAction S (moebiusAction T A) := by
  have hM₁ : moebiusAction T A ∈ operatorClosedUnitBall H K := hT.mapsTo_moebiusAction_closedBall hA
  set U₁ := blockEntry21 T ∘L A + blockEntry22 T
  set U₂ := blockEntry21 S ∘L moebiusAction T A + blockEntry22 S
  have hST : (S ∘L T) ∘L graphEmb A =
      graphEmb (moebiusAction S (moebiusAction T A)) ∘L (U₂ ∘L U₁) := by
    rw [comp_assoc, comp_graphEmb_eq hT hA, ← comp_assoc, comp_graphEmb_eq hS hM₁, comp_assoc]
  have hnum : blockEntry11 (S ∘L T) ∘L A + blockEntry12 (S ∘L T) =
      moebiusAction S (moebiusAction T A) ∘L (U₂ ∘L U₁) := by
    have h := congrArg (fun X ↦ WithLp.fstL 2 ℂ H K ∘L X) hST
    rw [comp_graphEmb] at h
    simpa [graphEmb, comp_add, ← comp_assoc, one_comp_eq] using h
  have hden : blockEntry21 (S ∘L T) ∘L A + blockEntry22 (S ∘L T) = U₂ ∘L U₁ := by
    have h := congrArg (fun X ↦ WithLp.sndL 2 ℂ H K ∘L X) hST
    rw [comp_graphEmb] at h
    simpa [graphEmb, comp_add, ← comp_assoc, one_comp_eq] using h
  rw [moebiusAction_def, hnum, hden]
  exact comp_self_comp_inv
    ((hS.isUnit_blockEntry21_comp_add_blockEntry22 hM₁).mul
      (hT.isUnit_blockEntry21_comp_add_blockEntry22 hA)) _
/-- `moebiusAction (moebiusDilation B)` agrees with `operatorMoebius B` on `K →L[ℂ] H`. -/
theorem moebiusAction_moebiusDilation {B : L[K, H]} (hB : B ∈ operatorUnitBall H K)
    (A : L[K, H]) :
    moebiusAction (moebiusDilation B) A = operatorMoebius B A := by
  set SK := ((1 : L[K, K]) - B† ∘L B).posSqrt
  have hSK : IsUnit SK := isUnit_posSqrt_one_sub_adjoint_comp hB
  rw [moebiusAction_def, moebiusDilation_def]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp]
  have hnum : Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt ∘L A +
      Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt ∘L B =
      Ring.inverse ((1 : L[H, H]) - B ∘L B†).posSqrt ∘L (A + B) := (comp_add _ A B).symm
  have hden : (Ring.inverse SK ∘L B†) ∘L A + Ring.inverse SK =
      Ring.inverse SK ∘L (1 + B† ∘L A) := by rw [comp_add, comp_one_eq, add_comm, comp_assoc]
  have hinv : Ring.inverse (Ring.inverse SK ∘L (1 + B† ∘L A)) =
      Ring.inverse (1 + B† ∘L A) ∘L SK := by
    change Ring.inverse (Ring.inverse SK * (1 + B† ∘L A)) = _
    rw [Ring.inverse_mul (.inl hSK.ringInverse), Ring.inverse_inverse hSK]; rfl
  rw [hnum, hden, hinv, operatorMoebius_def]; simp [SK, comp_assoc]
private lemma differentiableAt_moebiusAction_of_mem_closedBall {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) {A : L[K, H]} (hA : A ∈ operatorClosedUnitBall H K) :
    DifferentiableAt ℂ (moebiusAction T) A :=
  (((differentiableAt_const (blockEntry11 T)).clm_comp differentiableAt_id).add
    (differentiableAt_const (blockEntry12 T))).clm_comp
    ((((differentiableAt_const (blockEntry21 T)).clm_comp differentiableAt_id).add
      (differentiableAt_const (blockEntry22 T))).inverse
        (hT.isUnit_blockEntry21_comp_add_blockEntry22 hA))
/-- For every pseudo-unitary `T`, `moebiusAction T` is holomorphic on `operatorUnitBall H K`. -/
theorem IsPseudoUnitary.differentiableOn_moebiusAction_ball {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) : DifferentiableOn ℂ (moebiusAction T) (operatorUnitBall H K) :=
  fun _ hA ↦ (differentiableAt_moebiusAction_of_mem_closedBall hT
    (operatorUnitBall_subset_operatorClosedUnitBall hA)).differentiableWithinAt
/-- Continuity of `moebiusAction T` on `operatorClosedUnitBall H K` for pseudo-unitary `T`. -/
theorem IsPseudoUnitary.continuousOn_moebiusAction_closedBall {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) : ContinuousOn (moebiusAction T) (operatorClosedUnitBall H K) :=
  fun _ hA ↦
    (differentiableAt_moebiusAction_of_mem_closedBall hT hA).continuousAt.continuousWithinAt
/-- Every pseudo-unitary `T` induces a biholomorphic automorphism of `operatorUnitBall H K`. -/
theorem IsPseudoUnitary.isBiholomorphicOn_moebiusAction {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) :
    Complex.IsBiholomorphicOn (moebiusAction T) (operatorUnitBall H K) (operatorUnitBall H K) := by
  have hTinv : IsPseudoUnitary (Ring.inverse T) := hT.inverse
  refine Complex.IsBiholomorphicOn.of_inv
    hT.differentiableOn_moebiusAction_ball hTinv.differentiableOn_moebiusAction_ball
    hT.mapsTo_moebiusAction_ball hTinv.mapsTo_moebiusAction_ball
    (fun A hA ↦ ?_) (fun A hA ↦ ?_)
  · have hinv : Ring.inverse T ∘L T = 1 := Ring.inverse_mul_cancel T hT.isUnit
    rw [← moebiusAction_comp hTinv hT (operatorUnitBall_subset_operatorClosedUnitBall hA),
      hinv, moebiusAction_one]
  · have hinv : T ∘L Ring.inverse T = 1 := Ring.mul_inverse_cancel T hT.isUnit
    rw [← moebiusAction_comp hT hTinv (operatorUnitBall_subset_operatorClosedUnitBall hA),
      hinv, moebiusAction_one]
/-- For `B ∈ operatorUnitBall H K`, `operatorMoebius B 0 = B` (`main.tex` line 173). -/
@[simp] theorem operatorMoebius_zero {B : L[K, H]} (hB : B ∈ operatorUnitBall H K) :
    operatorMoebius B 0 = B := by
  rw [operatorMoebius_def, zero_add, comp_zero, add_zero, Ring.inverse_one, one_comp_eq,
    comp_posSqrt_one_sub_adjoint_comp (mem_operatorUnitBall_iff.mp hB).le]
  exact inv_comp_self_comp (isUnit_posSqrt_one_sub_comp_adjoint hB) B
/-- `operatorMoebius 0` is the identity map on `K →L[ℂ] H`. -/
@[simp] theorem operatorMoebius_zero_left (A : L[K, H]) : operatorMoebius 0 A = A := by
  rw [operatorMoebius_def]; simp [posSqrt_one, one_comp_eq, comp_one_eq]
/-- `operatorMoebius (-A) A = 0` for all `A : K →L[ℂ] H`. -/
@[simp, grind =] theorem operatorMoebius_self (A : L[K, H]) : operatorMoebius (-A) A = 0 := by
  simp [operatorMoebius_def]
/-- Inverse law $T_{-B}(T_B(A)) = A$ on `operatorClosedUnitBall H K` (`main.tex` line 173). -/
theorem operatorMoebius_neg_comp {B A : L[K, H]}
    (hB : B ∈ operatorUnitBall H K) (hA : A ∈ operatorClosedUnitBall H K) :
    operatorMoebius (-B) (operatorMoebius B A) = A := by
  have hnB : -B ∈ operatorUnitBall H K := neg_mem_operatorUnitBall_iff.mpr hB
  have hTU := isPseudoUnitary_moebiusDilation hB; have hnTU := isPseudoUnitary_moebiusDilation hnB
  have hMBA : operatorMoebius B A ∈ operatorClosedUnitBall H K := by
    rw [← moebiusAction_moebiusDilation hB A]; exact hTU.mapsTo_moebiusAction_closedBall hA
  have hinv : Ring.inverse (moebiusDilation B) ∘L moebiusDilation B = 1 :=
    Ring.inverse_mul_cancel _ hTU.isUnit
  rw [← moebiusAction_moebiusDilation hnB (operatorMoebius B A),
    ← moebiusAction_moebiusDilation hB A, ← moebiusAction_comp hnTU hTU hA,
    ← inverse_moebiusDilation hB, hinv, moebiusAction_one]
/-- For `B ∈ operatorUnitBall H K`, `operatorMoebius B` is a biholomorphism of the unit ball. -/
theorem isBiholomorphicOn_operatorMoebius {B : L[K, H]} (hB : B ∈ operatorUnitBall H K) :
    Complex.IsBiholomorphicOn (operatorMoebius B)
      (operatorUnitBall H K) (operatorUnitBall H K) := by
  have hnB : -B ∈ operatorUnitBall H K := neg_mem_operatorUnitBall_iff.mpr hB
  have hMB_eq : EqOn (operatorMoebius B) (moebiusAction (moebiusDilation B))
      (operatorUnitBall H K) := fun A _ ↦ (moebiusAction_moebiusDilation hB A).symm
  have hnMB_eq : EqOn (operatorMoebius (-B)) (moebiusAction (moebiusDilation (-B)))
      (operatorUnitBall H K) := fun A _ ↦ (moebiusAction_moebiusDilation hnB A).symm
  have hTU := isPseudoUnitary_moebiusDilation hB; have hnTU := isPseudoUnitary_moebiusDilation hnB
  refine Complex.IsBiholomorphicOn.of_inv
    (hTU.differentiableOn_moebiusAction_ball.congr hMB_eq)
    (hnTU.differentiableOn_moebiusAction_ball.congr hnMB_eq)
    (hTU.mapsTo_moebiusAction_ball.congr hMB_eq.symm)
    (hnTU.mapsTo_moebiusAction_ball.congr hnMB_eq.symm)
    (fun A hA ↦ operatorMoebius_neg_comp hB (operatorUnitBall_subset_operatorClosedUnitBall hA))
    (fun A hA ↦ by
      simpa only [neg_neg] using
        operatorMoebius_neg_comp hnB (operatorUnitBall_subset_operatorClosedUnitBall hA))
/-- **Carathéodory distance** $C_D(A, B) = \mathrm{artanh}\,\|T_{-B}(A)\|$ (`main.tex` line 198). -/
def caratheodoryDist (A B : L[K, H]) : ℝ := Real.artanh ‖operatorMoebius (-B) A‖
lemma caratheodoryDist_def (A B : L[K, H]) :
    caratheodoryDist A B = Real.artanh ‖operatorMoebius (-B) A‖ := by rfl
/-- `caratheodoryDist A A = 0` for all `A : K →L[ℂ] H`. -/
@[simp, grind =] theorem caratheodoryDist_self (A : L[K, H]) : caratheodoryDist A A = 0 := by
  simp [caratheodoryDist_def]
/-- `caratheodoryDist A B` is nonnegative. -/
theorem caratheodoryDist_nonneg (A B : L[K, H]) : 0 ≤ caratheodoryDist A B :=
  Real.artanh_nonneg (norm_nonneg _)
/-- On `operatorUnitBall H K`, `caratheodoryDist A B = 0` if and only if `A = B`. -/
theorem caratheodoryDist_eq_zero_iff {A B : L[K, H]}
    (hA : A ∈ operatorUnitBall H K) (hB : B ∈ operatorUnitBall H K) :
    caratheodoryDist A B = 0 ↔ A = B := by
  have hnB : -B ∈ operatorUnitBall H K := neg_mem_operatorUnitBall_iff.mpr hB
  have hmem : operatorMoebius (-B) A ∈ operatorUnitBall H K := by
    rw [← moebiusAction_moebiusDilation hnB A]
    exact (isPseudoUnitary_moebiusDilation hnB).mapsTo_moebiusAction_ball hA
  have hlt : ‖operatorMoebius (-B) A‖ < 1 := mem_operatorUnitBall_iff.mp hmem
  have hnn : 0 ≤ ‖operatorMoebius (-B) A‖ := norm_nonneg _
  rw [caratheodoryDist_def, Real.artanh_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases h with hle | h0 | hge
  · linarith
  · have hinv := operatorMoebius_neg_comp hnB (operatorUnitBall_subset_operatorClosedUnitBall hA)
    rw [neg_neg, norm_eq_zero.mp h0, operatorMoebius_zero hB] at hinv; exact hinv.symm
  · linarith
end Moebius

end
end Papers.arxiv_2210_16759
