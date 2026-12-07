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

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2210_16759.BallAndBlock
public import Papers.arxiv_2210_16759.BanachCartanRigidity
public import Papers.arxiv_2210_16759.MoebiusTransforms
public import Papers.arxiv_2210_16759.PseudoUnitaryGroup
public import Papers.arxiv_2210_16759.TripleIsometries
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Biholomorphic Automorphism Group of the Operator Unit Ball and Pseudo-Unitary Presentation

Establishes the Cartan–Franzoni–Veselov representation `h = T_{h(0)} ∘ L` of biholomorphic
automorphisms of the open operator unit ball
(`eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn`, `\label{t1}`), constructs the
biholomorphic automorphism group `operatorBallAutGroup H K` and the canonical homomorphism
`moebiusHom : pseudoUnitaryGroup H K →* operatorBallAutGroup H K`, proves surjectivity of
`moebiusHom` when `H` and `K` have different Hilbert dimensions
(`exists_pseudoUnitary_eqOn_of_isBiholomorphicOn`, `surjective_moebiusHom`, `\label{c}`), and
characterizes the center `Subgroup.center (pseudoUnitaryGroup H K)`
(`mem_center_pseudoUnitaryGroup_iff`), kernel `MonoidHom.ker (moebiusHom H K)`
(`ker_moebiusHom_eq_center`), and quotient isomorphism `pseudoUnitaryQuotientEquivAut`
(`\label{d}`), together with a sharp subsingleton boundary witness
(`exists_ker_moebiusHom_ne_center_of_subsingleton`), for `arXiv:2210.16759v4`.

## Main declarations
* `Papers.arxiv_2210_16759.eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn`
* `Papers.arxiv_2210_16759.operatorBallAutGroup`,
  `Papers.arxiv_2210_16759.mem_operatorBallAutGroup_iff`,
  `Papers.arxiv_2210_16759.moebiusHom`, `Papers.arxiv_2210_16759.moebiusHom_apply`
* `Papers.arxiv_2210_16759.exists_pseudoUnitary_eqOn_of_isBiholomorphicOn`,
  `Papers.arxiv_2210_16759.surjective_moebiusHom`
* `Papers.arxiv_2210_16759.mem_center_pseudoUnitaryGroup_iff`,
  `Papers.arxiv_2210_16759.mem_ker_moebiusHom_iff`,
  `Papers.arxiv_2210_16759.ker_moebiusHom_eq_center`,
  `Papers.arxiv_2210_16759.pseudoUnitaryQuotientEquivAut`,
  `Papers.arxiv_2210_16759.exists_ker_moebiusHom_ne_center_of_subsingleton`

## Source correspondence
* `\label{t1}` (Section 2, `main.tex` lines 184–188):
  `eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn`.
* `\label{c}` (Section 2, `main.tex` lines 231–256):
  `operatorBallAutGroup`, `moebiusHom`, `exists_pseudoUnitary_eqOn_of_isBiholomorphicOn`,
  `surjective_moebiusHom`.
* `\label{d}` (Section 2, `main.tex` lines 249–251):
  `mem_center_pseudoUnitaryGroup_iff`, `mem_ker_moebiusHom_iff`, `ker_moebiusHom_eq_center`,
  `pseudoUnitaryQuotientEquivAut`, `exists_ker_moebiusHom_ne_center_of_subsingleton`.
-/

public section

open ContinuousLinearMap Function InnerProductSpace Metric Set
open scoped ComplexConjugate InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "End₂[" X ", " Y "]" => WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)

/-! ### 1. Factorization of biholomorphic automorphisms (`\label{t1}`) -/

section BiholomorphicFactorization

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every biholomorphic self-map `h` of the open operator unit ball `operatorUnitBall H K`
factors on `operatorUnitBall H K` as `h A = operatorMoebius (h 0) (L A)` for a surjective
`ℂ`-linear isometry `L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)` (`\label{t1}`). -/
theorem eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn
    {h : (K →L[ℂ] H) → (K →L[ℂ] H)}
    (hh : Complex.IsBiholomorphicOn h (operatorUnitBall H K) (operatorUnitBall H K)) :
    ∃ L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H),
      ∀ A ∈ operatorUnitBall H K, h A = operatorMoebius (h 0) (L A) := by
  have h0_mem : h 0 ∈ operatorUnitBall H K :=
    (Complex.isBiholomorphicOn_iff.mp hh).2.1.mapsTo (by simp [mem_operatorUnitBall_iff])
  have hn0_mem : -h 0 ∈ operatorUnitBall H K :=
    neg_mem_operatorUnitBall_iff.mpr h0_mem
  let g : (K →L[ℂ] H) → (K →L[ℂ] H) := operatorMoebius (-h 0) ∘ h
  have hg : Complex.IsBiholomorphicOn g (operatorUnitBall H K) (operatorUnitBall H K) :=
    (isBiholomorphicOn_operatorMoebius hn0_mem).comp hh
  have hg0 : g 0 = 0 := operatorMoebius_self (h 0)
  have hg_ball : Complex.IsBiholomorphicOn g (Metric.ball 0 1) (Metric.ball 0 1) := by
    simpa only [operatorUnitBall_def] using hg
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero hg_ball hg0
  refine ⟨L, fun A hA ↦ ?_⟩
  have hLA : operatorMoebius (-h 0) (h A) = L A :=
    hL A (by simpa only [operatorUnitBall_def] using hA)
  have hinv := operatorMoebius_neg_comp hn0_mem
    (operatorUnitBall_subset_operatorClosedUnitBall
      ((Complex.isBiholomorphicOn_iff.mp hh).2.1.mapsTo hA))
  rw [neg_neg, hLA] at hinv
  exact hinv.symm

end BiholomorphicFactorization

/-! ### 2. Biholomorphic automorphism group and Möbius homomorphism (`\label{c}`) -/

section AutGroupAndHom

variable (H K : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The group `Aut(ℬ)` of biholomorphic automorphisms of the open operator unit ball
`operatorUnitBall H K`, realized as a subgroup of `Equiv.Perm (operatorUnitBall H K)`. -/
def operatorBallAutGroup : Subgroup (Equiv.Perm (operatorUnitBall H K)) where
  carrier := {f | ∃ h : (K →L[ℂ] H) → (K →L[ℂ] H),
    Complex.IsBiholomorphicOn h (operatorUnitBall H K) (operatorUnitBall H K) ∧
    ∀ x : operatorUnitBall H K, (f x : K →L[ℂ] H) = h x}
  one_mem' := ⟨id, Complex.isBiholomorphicOn_id _, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hhf, hfeq⟩ ⟨hg, hhg, hgeq⟩
    refine ⟨hf ∘ hg, hhf.comp hhg, fun x ↦ ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfeq (g x), hgeq x]
  inv_mem' := by
    rintro f ⟨h, hh, hfeq⟩
    obtain ⟨g, hg, hleft, -⟩ := hh.exists_symm
    refine ⟨g, hg, fun x ↦ ?_⟩
    have hinv_eq : f⁻¹ x = f.symm x := rfl
    have hfx : (x : K →L[ℂ] H) = h (f.symm x) := by
      simpa using hfeq (f.symm x)
    rw [hinv_eq, hfx, hleft (f.symm x).2]

variable {H K}

omit [CompleteSpace H] [CompleteSpace K] in
/-- Membership characterization for `operatorBallAutGroup`. -/
@[simp, grind =]
lemma mem_operatorBallAutGroup_iff {f : Equiv.Perm (operatorUnitBall H K)} :
    f ∈ operatorBallAutGroup H K ↔
      ∃ h : (K →L[ℂ] H) → (K →L[ℂ] H),
        Complex.IsBiholomorphicOn h (operatorUnitBall H K) (operatorUnitBall H K) ∧
        ∀ x : operatorUnitBall H K, (f x : K →L[ℂ] H) = h x := by rfl

variable (H K)

/-- The canonical group homomorphism `ψ : 𝒢 →* Aut(ℬ)` sending a pseudo-unitary operator `T` to
its fractional linear Möbius action `A ↦ (B A + C)(D A + E)⁻¹` on `operatorUnitBall H K`
(`\label{c}`). -/
def moebiusHom : pseudoUnitaryGroup H K →* operatorBallAutGroup H K where
  toFun T :=
    have hT : IsPseudoUnitary T.1.1 := mem_pseudoUnitaryGroup_iff.mp T.2
    have hTinv : IsPseudoUnitary (T⁻¹).1.1 := mem_pseudoUnitaryGroup_iff.mp (inv_mem T.2)
    ⟨{ toFun := fun x ↦ ⟨moebiusAction T.1.1 x, hT.mapsTo_moebiusAction_ball x.2⟩
       invFun := fun x ↦ ⟨moebiusAction (T⁻¹).1.1 x, hTinv.mapsTo_moebiusAction_ball x.2⟩
       left_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [← moebiusAction_comp hTinv hT (operatorUnitBall_subset_operatorClosedUnitBall x.2)]
         have hmul : (T⁻¹).1.1 ∘L T.1.1 = 1 := Units.inv_val T.1
         rw [hmul, moebiusAction_one]
       right_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [← moebiusAction_comp hT hTinv (operatorUnitBall_subset_operatorClosedUnitBall x.2)]
         have hmul : T.1.1 ∘L (T⁻¹).1.1 = 1 := Units.val_inv T.1
         rw [hmul, moebiusAction_one] },
     ⟨moebiusAction T.1.1, hT.isBiholomorphicOn_moebiusAction, fun _ ↦ rfl⟩⟩
  map_one' := Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext (moebiusAction_one (x : K →L[ℂ] H))
  map_mul' S T := Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <|
    moebiusAction_comp (mem_pseudoUnitaryGroup_iff.mp S.2) (mem_pseudoUnitaryGroup_iff.mp T.2)
      (operatorUnitBall_subset_operatorClosedUnitBall x.2)

variable {H K}

private def toPseudoUnitaryElem {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    pseudoUnitaryGroup H K :=
  ⟨hT.isUnit.unit, by simpa only [mem_pseudoUnitaryGroup_iff, IsUnit.unit_spec] using hT⟩

private lemma coe_toPseudoUnitaryElem {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    (toPseudoUnitaryElem hT).1.1 = T :=
  hT.isUnit.unit_spec

/-- Evaluation of `moebiusHom` on a point of `operatorUnitBall H K`. -/
@[simp, grind =]
theorem moebiusHom_apply (T : pseudoUnitaryGroup H K) (x : operatorUnitBall H K) :
    ((moebiusHom H K T : Equiv.Perm (operatorUnitBall H K)) x : K →L[ℂ] H) =
      moebiusAction T.1.1 x := by
  dsimp only [moebiusHom]
  rfl

/-- When `H` and `K` have different Hilbert dimensions, every biholomorphic self-map `h` of
`operatorUnitBall H K` agrees on `operatorUnitBall H K` with `moebiusAction T` for some
pseudo-unitary operator `T` (`\label{c}`). -/
theorem exists_pseudoUnitary_eqOn_of_isBiholomorphicOn
    (hdim : HasDifferentHilbertDim H K)
    {h : (K →L[ℂ] H) → (K →L[ℂ] H)}
    (hh : Complex.IsBiholomorphicOn h (operatorUnitBall H K) (operatorUnitBall H K)) :
    ∃ T : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K),
      IsPseudoUnitary T ∧ EqOn (moebiusAction T) h (operatorUnitBall H K) := by
  obtain ⟨L, hL⟩ := eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn hh
  obtain ⟨U, hU, V, hV, hUV⟩ := exists_unitary_comp_of_linearIsometryEquiv hdim L
  have hV_unit_pair : V * star V = 1 ∧ star V * V = 1 :=
    ⟨(Unitary.mem_iff.mp hV).2, (Unitary.mem_iff.mp hV).1⟩
  let uV : (K →L[ℂ] K)ˣ := ⟨V, star V, hV_unit_pair.1, hV_unit_pair.2⟩
  have hVinv_eq : Ring.inverse V = star V := Ring.inverse_unit uV
  have hVinv_mem : Ring.inverse V ∈ unitary (K →L[ℂ] K) := hVinv_eq ▸ Unitary.star_mem hV
  have hVinv_inv : Ring.inverse (Ring.inverse V) = V := by
    have h1 : Ring.inverse (uV⁻¹ : (K →L[ℂ] K)ˣ).val = (uV⁻¹⁻¹ : (K →L[ℂ] K)ˣ).val :=
      Ring.inverse_unit uV⁻¹
    simpa [uV, hVinv_eq] using h1
  let D : End₂[H, K] := blockOp U 0 0 (Ring.inverse V)
  have hD : IsPseudoUnitary D := isPseudoUnitary_blockOp_unitary hU hVinv_mem
  have hD_act : ∀ A : K →L[ℂ] H, moebiusAction D A = L A := fun A ↦ by
    rw [moebiusAction_def]
    have h11 : blockEntry11 D = U := blockEntry11_blockOp U 0 0 (Ring.inverse V)
    have h12 : blockEntry12 D = 0 := blockEntry12_blockOp U 0 0 (Ring.inverse V)
    have h21 : blockEntry21 D = 0 := blockEntry21_blockOp U 0 0 (Ring.inverse V)
    have h22 : blockEntry22 D = Ring.inverse V := blockEntry22_blockOp U 0 0 (Ring.inverse V)
    rw [h11, h12, h21, h22, add_zero, zero_comp, zero_add, hVinv_inv,
      ContinuousLinearMap.comp_assoc, hUV A]
  let B : K →L[ℂ] H := h 0
  have hB : B ∈ operatorUnitBall H K :=
    (Complex.isBiholomorphicOn_iff.mp hh).2.1.mapsTo (by simp [mem_operatorUnitBall_iff])
  refine ⟨moebiusDilation B ∘L D, (isPseudoUnitary_moebiusDilation hB).comp hD, fun A hA ↦ ?_⟩
  rw [moebiusAction_comp (isPseudoUnitary_moebiusDilation hB) hD
    (operatorUnitBall_subset_operatorClosedUnitBall hA),
    hD_act A, moebiusAction_moebiusDilation hB (L A), ← hL A hA]

/-- When `H` and `K` have different Hilbert dimensions, the Möbius homomorphism
`moebiusHom H K : pseudoUnitaryGroup H K →* operatorBallAutGroup H K` is surjective
(`\label{c}`). -/
theorem surjective_moebiusHom (hdim : HasDifferentHilbertDim H K) :
    Function.Surjective (moebiusHom H K) := by
  intro f
  obtain ⟨h, hh, hfeq⟩ := mem_operatorBallAutGroup_iff.mp f.2
  obtain ⟨T, hT, hTeq⟩ := exists_pseudoUnitary_eqOn_of_isBiholomorphicOn hdim hh
  refine ⟨toPseudoUnitaryElem hT, Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext ?_⟩
  rw [moebiusHom_apply, coe_toPseudoUnitaryElem]
  exact (hTeq x.2).trans (hfeq x).symm

end AutGroupAndHom

/-! ### 3. Center, kernel, quotient isomorphism, and subsingleton sharpness (`\label{d}`) -/

section CenterAndKernel

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma unitary_reflection_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {w : E} (hw : ‖w‖ = 1) :
    ((1 : E →L[ℂ] E) - (2 : ℂ) • rankOne ℂ w w) ∈ unitary (E →L[ℂ] E) := by
  have hw_inner : ⟪w, w⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hw]
  let R : E →L[ℂ] E := (1 : E →L[ℂ] E) - (2 : ℂ) • rankOne ℂ w w
  have hstar : star R = R := by
    change R† = R
    dsimp only [R]
    rw [map_sub, map_smulₛₗ]
    have h1 : ((1 : E →L[ℂ] E))† = 1 := ContinuousLinearMap.adjoint_id
    rw [h1, adjoint_rankOne, map_ofNat]
  have hmul : R * R = 1 := by
    change R ∘L R = 1
    ext z
    dsimp only [R]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, smul_apply,
      rankOne_apply, inner_sub_right, inner_smul_right, hw_inner, mul_one]
    module
  rw [Unitary.mem_iff, hstar]
  exact ⟨hmul, hmul⟩

private lemma eq_smul_one_of_comm_unitary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (hcomm : ∀ U ∈ unitary (E →L[ℂ] E), U ∘L B = B ∘L U) :
    ∃ c : ℂ, B = c • (1 : E →L[ℂ] E) := by
  by_cases hsub : Subsingleton E
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let u₀ : E := ((‖x₀‖ : ℂ)⁻¹) • x₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
        inv_mul_cancel₀ hx₀_pos.ne']
    have heig : ∀ w : E, ‖w‖ = 1 → B w = ⟪w, B w⟫_ℂ • w := by
      intro w hw
      have hw_inner : ⟪w, w⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hw]
      let R : E →L[ℂ] E := (1 : E →L[ℂ] E) - (2 : ℂ) • rankOne ℂ w w
      have hRB := DFunLike.congr_fun (hcomm R (unitary_reflection_of_norm_eq_one hw)) w
      simp only [ContinuousLinearMap.comp_apply] at hRB
      have hRw : R w = -w := by
        dsimp only [R]
        simp only [sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, hw_inner, one_smul]
        module
      have hRBw : R (B w) = B w - (2 * ⟪w, B w⟫_ℂ) • w := by
        dsimp only [R]
        simp only [sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, mul_smul]
      rw [hRw, map_neg, hRBw] at hRB
      have h2 : (2 : ℂ) • B w = (2 : ℂ) • (⟪w, B w⟫_ℂ • w) := by
        calc (2 : ℂ) • B w = B w - (-B w) := by module
          _ = B w - (B w - (2 * ⟪w, B w⟫_ℂ) • w) := by rw [← hRB]
          _ = (2 : ℂ) • (⟪w, B w⟫_ℂ • w) := by rw [smul_smul]; module
      exact smul_right_injective E (by norm_num : (2 : ℂ) ≠ 0) h2
    have hsame_nonorth : ∀ u v : E,
        ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℂ ≠ 0 → ⟪u, B u⟫_ℂ = ⟪v, B v⟫_ℂ := by
      intro u v hu hv huv
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
      have hu_inner : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
      let R : E →L[ℂ] E := (1 : E →L[ℂ] E) - (2 : ℂ) • rankOne ℂ u u
      have hRB := DFunLike.congr_fun (hcomm R (unitary_reflection_of_norm_eq_one hu)) v
      simp only [ContinuousLinearMap.comp_apply] at hRB
      have hRv : R v = v - (2 * ⟪u, v⟫_ℂ) • u := by
        dsimp only [R]
        simp only [sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, mul_smul]
      have hRBv : R (B v) = B v - (2 * ⟪u, B v⟫_ℂ) • u := by
        dsimp only [R]
        simp only [sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, mul_smul]
      rw [hRv, map_sub, map_smul, heig u hu, hRBv] at hRB
      have hscal : (2 * ⟪u, v⟫_ℂ * ⟪u, B u⟫_ℂ) • u = (2 * ⟪u, B v⟫_ℂ) • u := by
        rw [smul_smul] at hRB
        calc (2 * ⟪u, v⟫_ℂ * ⟪u, B u⟫_ℂ) • u
          _ = B v - (B v - (2 * ⟪u, v⟫_ℂ * ⟪u, B u⟫_ℂ) • u) := by module
          _ = B v - (B v - (2 * ⟪u, B v⟫_ℂ) • u) := by rw [hRB]
          _ = (2 * ⟪u, B v⟫_ℂ) • u := by module
      have hc1 : 2 * ⟪u, v⟫_ℂ * ⟪u, B u⟫_ℂ = 2 * ⟪u, B v⟫_ℂ :=
        smul_left_injective ℂ hu_ne hscal
      have hc2 : ⟪u, B v⟫_ℂ = ⟪u, v⟫_ℂ * ⟪v, B v⟫_ℂ := by
        conv_lhs => rw [heig v hv]
        rw [inner_smul_right, mul_comm]
      rw [hc2] at hc1
      have h2uv : 2 * ⟪u, v⟫_ℂ ≠ 0 := mul_ne_zero (by norm_num) huv
      exact mul_left_cancel₀ h2uv (by ring_nf at hc1 ⊢; exact hc1)
    let c : ℂ := ⟪u₀, B u₀⟫_ℂ
    refine ⟨c, ContinuousLinearMap.ext fun y ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let v : E := ((‖y‖ : ℂ)⁻¹) • y
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
        inv_mul_cancel₀ hy_pos.ne']
    have hcv : ⟪v, B v⟫_ℂ = c := by
      by_cases huv : ⟪u₀, v⟫_ℂ = 0
      · let s : ℝ := Real.sqrt 2
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
        have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        let w : E := ((s : ℂ)⁻¹) • (u₀ + v)
        have hw_inner : ⟪w, w⟫_ℂ = 1 := by
          have hu₀_in : ⟪u₀, u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
          have hv_in : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
          have hvu₀ : ⟪v, u₀⟫_ℂ = 0 := by
            rw [← inner_conj_symm, huv, map_zero]
          dsimp only [w]
          rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
            hu₀_in, hv_in, huv, hvu₀, add_zero, zero_add]
          have hs_conj : starRingEnd ℂ ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
            rw [map_inv₀, Complex.conj_ofReal]
          rw [hs_conj]
          have hs2 : ((s : ℂ)⁻¹) * (((s : ℂ)⁻¹) * (1 + 1)) = 1 := by
            have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
            have hsqc : (s : ℂ) ^ 2 = 2 := by exact_mod_cast hs_sq
            field_simp [hsc]
            linear_combination -hsqc
          exact hs2
        have hw : ‖w‖ = 1 := by
          have hsq : ‖w‖ ^ 2 = 1 := by
            rw [inner_self_eq_norm_sq_to_K] at hw_inner
            have hre := congrArg Complex.re hw_inner
            norm_cast at hre
          nlinarith [norm_nonneg w]
        have hu₀w : ⟪u₀, w⟫_ℂ ≠ 0 := by
          have hu₀_in : ⟪u₀, u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
          dsimp only [w]
          rw [inner_smul_right, inner_add_right, hu₀_in, huv, add_zero, mul_one]
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
        have hwv : ⟪w, v⟫_ℂ ≠ 0 := by
          have hv_in : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
          dsimp only [w]
          rw [inner_smul_left, inner_add_left, huv, hv_in, zero_add, mul_one, map_inv₀,
            Complex.conj_ofReal]
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
        exact (hsame_nonorth w v hw hv hwv).symm.trans (hsame_nonorth u₀ w hu₀ hw hu₀w).symm
      · exact (hsame_nonorth u₀ v hu₀ hv huv).symm
    have hy_eq : y = (‖y‖ : ℂ) • v := by
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hy_pos.ne'), one_smul]
    rw [hy_eq, map_smul, heig v hv, hcv]
    simp only [smul_apply, one_apply_eq_self, smul_smul, mul_comm]

/-- The center `Z(𝒢)` of the pseudo-unitary group consists precisely of the unit scalar multiples
`c • 1` (`‖c‖ = 1`) of the identity (`\label{d}`). -/
theorem mem_center_pseudoUnitaryGroup_iff (g : pseudoUnitaryGroup H K) :
    g ∈ Subgroup.center (pseudoUnitaryGroup H K) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ g.1.1 = c • (1 : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc, hgc⟩ ↦ ?_⟩
  · have hcomm : ∀ k : pseudoUnitaryGroup H K, k.1.1 ∘L g.1.1 = g.1.1 ∘L k.1.1 := fun k ↦ by
      have hk := Subgroup.mem_center_iff.mp hg k
      exact congrArg (fun u : pseudoUnitaryGroup H K ↦ u.1.1) hk
    generalize hT_def : g.1.1 = T at hcomm ⊢
    have hT : IsPseudoUnitary T := hT_def ▸ mem_pseudoUnitaryGroup_iff.mp g.2
    have hT_block :
        T = blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) :=
      (blockOp_blockEntries T).symm
    have hneg1_unit : (-1 : L[H, H]) ∈ unitary (L[H, H]) :=
      Unitary.mem_iff.mpr ⟨by simp, by simp⟩
    let J : End₂[H, K] := blockOp (-1 : L[H, H]) 0 0 (1 : L[K, K])
    have hJ : IsPseudoUnitary J := isPseudoUnitary_blockOp_unitary hneg1_unit (one_mem _)
    have hJT : J ∘L T = T ∘L J := by
      simpa only [coe_toPseudoUnitaryElem] using hcomm (toPseudoUnitaryElem hJ)
    have hJT_block : J ∘L blockOp (blockEntry11 T) (blockEntry12 T)
          (blockEntry21 T) (blockEntry22 T) =
        blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) ∘L J := by
      simpa only [← hT_block] using hJT
    have h12 : blockEntry12 T = 0 := by
      have h := congrArg blockEntry12 hJT_block
      simp only [J, blockOp_comp_blockOp, blockEntry12_blockOp, zero_comp, zero_add, add_zero,
        comp_zero] at h
      have h1 : (-1 : L[H, H]) ∘L blockEntry12 T = -blockEntry12 T :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      have h2 : blockEntry12 T ∘L (1 : L[K, K]) = blockEntry12 T :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      rw [h1, h2] at h
      have h2z : (2 : ℂ) • blockEntry12 T = (2 : ℂ) • (0 : L[K, H]) := by
        calc (2 : ℂ) • blockEntry12 T = blockEntry12 T - (-blockEntry12 T) := by module
          _ = blockEntry12 T - blockEntry12 T := by rw [h]
          _ = (2 : ℂ) • (0 : L[K, H]) := by module
      exact smul_right_injective L[K, H] (by norm_num : (2 : ℂ) ≠ 0) h2z
    have h21 : blockEntry21 T = 0 := by
      have h := congrArg blockEntry21 hJT_block
      simp only [J, blockOp_comp_blockOp, blockEntry21_blockOp, zero_comp, zero_add,
        comp_zero, add_zero] at h
      have h1 : (1 : L[K, K]) ∘L blockEntry21 T = blockEntry21 T :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      have h2 : blockEntry21 T ∘L (-1 : L[H, H]) = -blockEntry21 T :=
        ContinuousLinearMap.ext fun x ↦ map_neg (blockEntry21 T) x
      rw [h1, h2] at h
      have h2z : (2 : ℂ) • blockEntry21 T = (2 : ℂ) • (0 : L[H, K]) := by
        calc (2 : ℂ) • blockEntry21 T = blockEntry21 T - (-blockEntry21 T) := by module
          _ = blockEntry21 T - blockEntry21 T := by rw [← h]
          _ = (2 : ℂ) • (0 : L[H, K]) := by module
      exact smul_right_injective L[H, K] (by norm_num : (2 : ℂ) ≠ 0) h2z
    obtain ⟨c₁, hc₁⟩ := eq_smul_one_of_comm_unitary fun U hU ↦ by
      have h := hcomm (toPseudoUnitaryElem (isPseudoUnitary_blockOp_unitary hU (one_mem _)))
      rw [coe_toPseudoUnitaryElem] at h
      have h' : blockOp U 0 0 (1 : L[K, K]) ∘L
          blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) =
          blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) ∘L
          blockOp U 0 0 (1 : L[K, K]) := by
        simpa only [← hT_block] using h
      have h11 := congrArg blockEntry11 h'
      simp only [blockOp_comp_blockOp, blockEntry11_blockOp, zero_comp, comp_zero, add_zero]
        at h11
      exact h11
    obtain ⟨c₂, hc₂⟩ := eq_smul_one_of_comm_unitary fun V hV ↦ by
      have h := hcomm (toPseudoUnitaryElem (isPseudoUnitary_blockOp_unitary (one_mem _) hV))
      rw [coe_toPseudoUnitaryElem] at h
      have h' : blockOp (1 : L[H, H]) 0 0 V ∘L
          blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) =
          blockOp (blockEntry11 T) (blockEntry12 T) (blockEntry21 T) (blockEntry22 T) ∘L
          blockOp (1 : L[H, H]) 0 0 V := by
        simpa only [← hT_block] using h
      have h22 := congrArg blockEntry22 h'
      simp only [blockOp_comp_blockOp, blockEntry22_blockOp, zero_comp, comp_zero, zero_add]
        at h22
      exact h22
    have hT_diag : T = blockOp (c₁ • (1 : L[H, H])) 0 0 (c₂ • (1 : L[K, K])) := by
      rw [← blockOp_blockEntries T, blockOp_eq_iff]
      exact ⟨hc₁, h12, h21, hc₂⟩
    have hadj1_H : ((1 : L[H, H]))† = 1 := ContinuousLinearMap.adjoint_id
    have hadj1_K : ((1 : L[K, K]))† = 1 := ContinuousLinearMap.adjoint_id
    by_cases hH : Subsingleton H
    · by_cases hK : Subsingleton K
      · refine ⟨1, by simp, ContinuousLinearMap.ext fun _ ↦
          WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
      · rw [not_subsingleton_iff_nontrivial] at hK
        have hc₂_norm : ‖c₂‖ = 1 := by
          have hrel := (isPseudoUnitary_iff_block_relations.mp hT).2.1
          rw [hc₂, h12] at hrel
          obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
          have hk₀_ev := DFunLike.congr_fun hrel k₀
          simp only [sub_apply, ContinuousLinearMap.comp_apply, map_zero, zero_apply, sub_zero,
            map_smulₛₗ, hadj1_K, smul_apply, one_apply_eq_self, smul_smul] at hk₀_ev
          have hsc : c₂ * starRingEnd ℂ c₂ = 1 :=
            smul_left_injective ℂ hk₀ (by simpa using hk₀_ev)
          have hsq : ‖c₂‖ ^ 2 = 1 := by
            have hre := congrArg Complex.re hsc
            rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
              Complex.one_re] at hre
            exact hre
          nlinarith [norm_nonneg c₂]
        refine ⟨c₂, hc₂_norm, ?_⟩
        rw [hT_diag, ← blockOp_one, ← blockOp_smul]
        simp only [smul_zero]
        congr 1; exact Subsingleton.elim _ _
    · rw [not_subsingleton_iff_nontrivial] at hH
      have hc₁_norm : ‖c₁‖ = 1 := by
        have hrel := (isPseudoUnitary_iff_block_relations.mp hT).1
        rw [hc₁, h21] at hrel
        obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
        have hh₀_ev := DFunLike.congr_fun hrel h₀
        simp only [sub_apply, ContinuousLinearMap.comp_apply, map_zero, zero_apply, sub_zero,
          map_smulₛₗ, hadj1_H, smul_apply, one_apply_eq_self, smul_smul] at hh₀_ev
        have hsc : c₁ * starRingEnd ℂ c₁ = 1 := smul_left_injective ℂ hh₀ (by simpa using hh₀_ev)
        have hsq : ‖c₁‖ ^ 2 = 1 := by
          have hre := congrArg Complex.re hsc
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.one_re] at hre
          exact hre
        nlinarith [norm_nonneg c₁]
      by_cases hK : Subsingleton K
      · refine ⟨c₁, hc₁_norm, ?_⟩
        rw [hT_diag, ← blockOp_one, ← blockOp_smul]
        simp only [smul_zero]
        congr 1; exact Subsingleton.elim _ _
      · rw [not_subsingleton_iff_nontrivial] at hK
        obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
        obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
        have hh₀_pos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀
        have hk₀_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr hk₀
        let uH : H := ((‖h₀‖ : ℂ)⁻¹) • h₀
        let uK : K := ((‖k₀‖ : ℂ)⁻¹) • k₀
        have huH : ‖uH‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh₀_pos.le,
            inv_mul_cancel₀ hh₀_pos.ne']
        have huK : ‖uK‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk₀_pos.le,
            inv_mul_cancel₀ hk₀_pos.ne']
        let A₀ : L[K, H] := (1 / 2 : ℂ) • rankOne ℂ uH uK
        have hA₀ : A₀ ∈ operatorUnitBall H K := by
          rw [mem_operatorUnitBall_iff, norm_smul, norm_rankOne, huH, huK, mul_one, mul_one]
          norm_num
        have hM : IsPseudoUnitary (moebiusDilation A₀) := isPseudoUnitary_moebiusDilation hA₀
        generalize hM_def : moebiusDilation A₀ = M at hM ⊢
        have hM_block :
            M = blockOp (blockEntry11 M) (blockEntry12 M) (blockEntry21 M) (blockEntry22 M) :=
          (blockOp_blockEntries M).symm
        have hMT := hcomm (toPseudoUnitaryElem hM)
        rw [coe_toPseudoUnitaryElem] at hMT
        have hMT_block : blockOp (blockEntry11 M) (blockEntry12 M)
              (blockEntry21 M) (blockEntry22 M) ∘L
            blockOp (c₁ • (1 : L[H, H])) 0 0 (c₂ • (1 : L[K, K])) =
            blockOp (c₁ • (1 : L[H, H])) 0 0 (c₂ • (1 : L[K, K])) ∘L
            blockOp (blockEntry11 M) (blockEntry12 M) (blockEntry21 M) (blockEntry22 M) := by
          simpa only [← hM_block, ← hT_diag] using hMT
        have h12_eq := congrArg blockEntry12 hMT_block
        simp only [blockOp_comp_blockOp, blockEntry12_blockOp, comp_zero, zero_comp, zero_add,
          comp_smul, smul_comp, add_zero] at h12_eq
        have h1 : blockEntry12 M ∘L (1 : L[K, K]) = blockEntry12 M :=
          ContinuousLinearMap.ext fun _ ↦ rfl
        have h2 : (1 : L[H, H]) ∘L blockEntry12 M = blockEntry12 M :=
          ContinuousLinearMap.ext fun _ ↦ rfl
        rw [h1, h2] at h12_eq
        have hM12_ne : blockEntry12 M ≠ 0 := by
          rw [← hM_def, moebiusDilation_def]
          simp only [blockEntry12_blockOp]
          have hunit := isUnit_posSqrt_one_sub_comp_adjoint hA₀
          have hinv : ((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt ∘L
              Ring.inverse ((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt = 1 :=
            Ring.mul_inverse_cancel _ hunit
          intro h0
          have hA₀0 : A₀ = 0 := by
            calc A₀ = (((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt ∘L
                  Ring.inverse ((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt) ∘L A₀ := by
                  rw [hinv]; exact ContinuousLinearMap.ext fun _ ↦ rfl
              _ = ((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt ∘L
                  (Ring.inverse ((1 : L[H, H]) - A₀ ∘L A₀†).posSqrt ∘L A₀) :=
                  ContinuousLinearMap.comp_assoc _ _ _
              _ = 0 := by rw [h0, comp_zero]
          have hn := congrArg norm hA₀0
          simp only [A₀, norm_smul, norm_rankOne, huH, huK, mul_one, norm_zero] at hn
          norm_num at hn
        have hc_eq : c₁ = c₂ := smul_left_injective ℂ hM12_ne h12_eq.symm
        refine ⟨c₁, hc₁_norm, ?_⟩
        rw [hT_diag, ← hc_eq, ← blockOp_one, ← blockOp_smul]
        simp only [smul_zero]
  · refine Subgroup.mem_center_iff.mpr fun k ↦ Subtype.ext <| Units.ext ?_
    change k.1.1 ∘L g.1.1 = g.1.1 ∘L k.1.1
    rw [hgc, comp_smul, smul_comp]
    exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- Characterization of `MonoidHom.ker (moebiusHom H K)`. -/
theorem mem_ker_moebiusHom_iff (g : pseudoUnitaryGroup H K) :
    g ∈ MonoidHom.ker (moebiusHom H K) ↔
      ∀ A ∈ operatorUnitBall H K, moebiusAction g.1.1 A = A := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Equiv.ext_iff]
  simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq, Subtype.ext_iff, moebiusHom_apply,
    Subtype.forall]

/-- When `H` and `K` are nontrivial, the kernel of `moebiusHom H K` equals the center
`Subgroup.center (pseudoUnitaryGroup H K)` (`\label{d}`). -/
theorem ker_moebiusHom_eq_center [Nontrivial H] [Nontrivial K] :
    MonoidHom.ker (moebiusHom H K) = Subgroup.center (pseudoUnitaryGroup H K) := by
  ext g
  rw [mem_ker_moebiusHom_iff, mem_center_pseudoUnitaryGroup_iff]
  refine ⟨fun hker ↦ ?_, fun ⟨c, hc, hgc⟩ A _ ↦ by rw [hgc, moebiusAction_scalar_one hc A]⟩
  let T : End₂[H, K] := g.1.1
  have hT : IsPseudoUnitary T := mem_pseudoUnitaryGroup_iff.mp g.2
  have hinvR : blockEntry22 T ∘L Ring.inverse (blockEntry22 T) = 1 :=
    Ring.mul_inverse_cancel _ hT.isUnit_blockEntry22
  have hinvL : Ring.inverse (blockEntry22 T) ∘L blockEntry22 T = 1 :=
    Ring.inverse_mul_cancel _ hT.isUnit_blockEntry22
  have h0 : moebiusAction T 0 = 0 := hker 0 (by simp [mem_operatorUnitBall_iff])
  have h12 : blockEntry12 T = 0 := by
    rw [moebiusAction_def, comp_zero, zero_add, comp_zero, zero_add] at h0
    calc blockEntry12 T = (blockEntry12 T ∘L Ring.inverse (blockEntry22 T)) ∘L blockEntry22 T := by
          rw [ContinuousLinearMap.comp_assoc, hinvL]
          exact ContinuousLinearMap.ext fun _ ↦ rfl
      _ = 0 := by rw [h0, zero_comp]
  have hrel := isPseudoUnitary_iff_block_relations.mp hT
  have h22_isom : (blockEntry22 T)† ∘L blockEntry22 T = 1 := by
    have h := hrel.2.1
    rw [h12, map_zero, zero_comp, sub_zero] at h
    exact h
  have h22_coisom : blockEntry22 T ∘L (blockEntry22 T)† = 1 := by
    calc blockEntry22 T ∘L (blockEntry22 T)†
      _ = (blockEntry22 T ∘L (blockEntry22 T)†) ∘L
            (blockEntry22 T ∘L Ring.inverse (blockEntry22 T)) := by
          rw [hinvR]; exact ContinuousLinearMap.ext fun _ ↦ rfl
      _ = blockEntry22 T ∘L
            (((blockEntry22 T)† ∘L blockEntry22 T) ∘L Ring.inverse (blockEntry22 T)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 := by
          rw [h22_isom]
          have h1 :
              (1 : L[K, K]) ∘L Ring.inverse (blockEntry22 T) = Ring.inverse (blockEntry22 T) :=
            ContinuousLinearMap.ext fun _ ↦ rfl
          rw [h1, hinvR]
  have h21 : blockEntry21 T = 0 := by
    have h := hrel.2.2.1
    rw [h12, map_zero, zero_comp, zero_sub] at h
    have h2 : (blockEntry22 T)† ∘L blockEntry21 T = 0 := neg_eq_zero.mp h
    calc blockEntry21 T = (blockEntry22 T ∘L (blockEntry22 T)†) ∘L blockEntry21 T := by
          rw [h22_coisom]; exact ContinuousLinearMap.ext fun _ ↦ rfl
      _ = blockEntry22 T ∘L ((blockEntry22 T)† ∘L blockEntry21 T) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = 0 := by rw [h2, comp_zero]
  have hconj : ∀ X : L[K, H], blockEntry11 T ∘L X = X ∘L blockEntry22 T := by
    intro X
    by_cases hX0 : X = 0
    · simp [hX0]
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    let r : ℝ := (2 * ‖X‖)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (by linarith)
    let Y : L[K, H] := (r : ℂ) • X
    have hY : Y ∈ operatorUnitBall H K := by
      rw [mem_operatorUnitBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hmul : r * ‖X‖ = 1 / 2 := by
        dsimp only [r]; field_simp [hX_pos.ne']
      linarith
    have hact := hker Y hY
    change moebiusAction T Y = Y at hact
    rw [moebiusAction_def, h12, h21, add_zero, zero_comp, zero_add] at hact
    have hY_comm : blockEntry11 T ∘L Y = Y ∘L blockEntry22 T := by
      calc blockEntry11 T ∘L Y
        _ = (blockEntry11 T ∘L Y ∘L Ring.inverse (blockEntry22 T)) ∘L blockEntry22 T := by
            simp only [ContinuousLinearMap.comp_assoc, hinvL]
            exact ContinuousLinearMap.ext fun _ ↦ rfl
        _ = Y ∘L blockEntry22 T := by
            rw [← ContinuousLinearMap.comp_assoc (blockEntry11 T) Y, hact]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    dsimp only [Y] at hY_comm
    rw [comp_smul, smul_comp] at hY_comm
    exact smul_right_injective L[K, H] hrc hY_comm
  obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
  obtain ⟨k₀, hk₀⟩ := exists_ne (0 : K)
  have hh₀_pos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀
  have hk₀_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr hk₀
  let uH : H := ((‖h₀‖ : ℂ)⁻¹) • h₀
  let uK : K := ((‖k₀‖ : ℂ)⁻¹) • k₀
  have huH : ‖uH‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh₀_pos.le,
      inv_mul_cancel₀ hh₀_pos.ne']
  have huK : ‖uK‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk₀_pos.le,
      inv_mul_cancel₀ hk₀_pos.ne']
  have huH_ne : uH ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at huH; exact zero_ne_one huH
  have huH_inner : ⟪uH, uH⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, huH]
  have huK_inner : ⟪uK, uK⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, huK]
  let c : ℂ := ⟪adjoint (blockEntry22 T) uK, uK⟫_ℂ
  have h11_eq : blockEntry11 T = c • (1 : L[H, H]) := by
    ext h
    have hev := DFunLike.congr_fun (hconj (rankOne ℂ h uK)) uK
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, huK_inner, one_smul] at hev
    rw [← (blockEntry22 T).adjoint_inner_left uK uK] at hev
    exact hev
  have h22_eq : blockEntry22 T = c • (1 : L[K, K]) := by
    ext z
    refine ext_inner_left ℂ fun y ↦ ?_
    have hev := DFunLike.congr_fun (hconj (rankOne ℂ uH y)) z
    rw [h11_eq] at hev
    simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, rankOne_apply,
      smul_smul] at hev
    have hsc : c * ⟪y, z⟫_ℂ = ⟪y, blockEntry22 T z⟫_ℂ :=
      smul_left_injective ℂ huH_ne hev
    rw [← hsc, smul_apply, one_apply_eq_self, inner_smul_right]
  have hadj1_H : ((1 : L[H, H]))† = 1 := ContinuousLinearMap.adjoint_id
  have hc_norm : ‖c‖ = 1 := by
    have h1 := hrel.1
    rw [h11_eq, h21, map_zero, zero_comp, sub_zero] at h1
    have huH_ev := DFunLike.congr_fun h1 uH
    simp only [ContinuousLinearMap.comp_apply, map_smulₛₗ, hadj1_H,
      smul_apply, one_apply_eq_self, smul_smul] at huH_ev
    have hsc : c * starRingEnd ℂ c = 1 :=
      smul_left_injective ℂ huH_ne (by simpa using huH_ev)
    have hsq : ‖c‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hsc
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg c]
  have hT_eq : T = c • (1 : End₂[H, K]) := by
    rw [← blockOp_blockEntries T, ← blockOp_one, ← blockOp_smul, blockOp_eq_iff]
    simp only [smul_zero]
    exact ⟨h11_eq, h12, h21, h22_eq⟩
  exact ⟨c, hc_norm, hT_eq⟩

/-- When `H` and `K` are nontrivial and have different Hilbert dimensions, `moebiusHom` descends
to a group isomorphism `𝒢 ⧸ Z(𝒢) ≃* Aut(ℬ)` (`\label{d}`). -/
def pseudoUnitaryQuotientEquivAut
    (hdim : HasDifferentHilbertDim H K) [Nontrivial H] [Nontrivial K] :
    (pseudoUnitaryGroup H K ⧸ Subgroup.center (pseudoUnitaryGroup H K)) ≃*
      operatorBallAutGroup H K :=
  (QuotientGroup.quotientMulEquivOfEq (ker_moebiusHom_eq_center (H := H) (K := K)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (moebiusHom H K) (surjective_moebiusHom hdim))

/-- Sharp boundary witness showing that `[Nontrivial H]` cannot be dropped from
`ker_moebiusHom_eq_center`: for `H = EuclideanSpace ℂ (Fin 0)` and `K = EuclideanSpace ℂ (Fin 2)`,
`HasDifferentHilbertDim H K` holds yet `MonoidHom.ker (moebiusHom H K)` strictly contains
`Subgroup.center (pseudoUnitaryGroup H K)`. -/
theorem exists_ker_moebiusHom_ne_center_of_subsingleton :
    let H := EuclideanSpace ℂ (Fin 0)
    let K := EuclideanSpace ℂ (Fin 2)
    HasDifferentHilbertDim H K ∧
      MonoidHom.ker (moebiusHom H K) ≠ Subgroup.center (pseudoUnitaryGroup H K) := by
  intro H K
  refine ⟨hasDifferentHilbertDim_euclidean_iff.mpr (by decide), fun heq ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let e₀ : K := b 0
  let e₁ : K := b 1
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := b.orthonormal.1 0
    rw [show b 0 = e₀ from rfl, h0, norm_zero] at h1
    exact zero_ne_one h1
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h1 := b.orthonormal.1 1
    rw [show b 1 = e₁ from rfl, h0, norm_zero] at h1
    exact zero_ne_one h1
  have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he₁_norm]
  have he₁e₀ : ⟪e₁, e₀⟫_ℂ = 0 := b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let V : L[K, K] := (1 : L[K, K]) - (2 : ℂ) • rankOne ℂ e₁ e₁
  have hV : V ∈ unitary (L[K, K]) := unitary_reflection_of_norm_eq_one he₁_norm
  let T : End₂[H, K] := blockOp (1 : L[H, H]) 0 0 V
  have hT : IsPseudoUnitary T := isPseudoUnitary_blockOp_unitary (one_mem _) hV
  let g : pseudoUnitaryGroup H K := toPseudoUnitaryElem hT
  have hg_ker : g ∈ MonoidHom.ker (moebiusHom H K) := by
    rw [mem_ker_moebiusHom_iff]
    intro A _
    exact Subsingleton.elim _ _
  rw [heq, mem_center_pseudoUnitaryGroup_iff] at hg_ker
  obtain ⟨c, -, hgc⟩ := hg_ker
  have hV_eq : V = c • (1 : L[K, K]) := by
    have h22 := congrArg blockEntry22 hgc
    rw [coe_toPseudoUnitaryElem, ← blockOp_one, ← blockOp_smul] at h22
    simpa [T] using h22
  have hv₀ := DFunLike.congr_fun hV_eq e₀
  simp only [V, sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, he₁e₀, zero_smul,
    smul_zero, sub_zero] at hv₀
  have hc1 : (1 : ℂ) = c := smul_left_injective ℂ he₀_ne (by simpa using hv₀)
  have hv₁ := DFunLike.congr_fun hV_eq e₁
  simp only [V, sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, he₁_inner,
    one_smul] at hv₁
  have hneg1 : (-1 : ℂ) • e₁ = c • e₁ := by
    calc (-1 : ℂ) • e₁ = e₁ - (2 : ℂ) • e₁ := by module
      _ = c • e₁ := hv₁
  have hcn1 : (-1 : ℂ) = c := smul_left_injective ℂ he₁_ne hneg1
  rw [← hc1] at hcn1
  norm_num at hcn1

end CenterAndKernel

end

end Papers.arxiv_2210_16759
