module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Orthogonal Index Decomposition and Maslov Form (`arXiv:2212.07642v1`, Section 3)

This module formalizes the general quadratic-form and symplectic-linear-algebra ingredients of
Section 3 of Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`),
under standard Lean axioms:

1. **Orthogonal index decomposition (Lemma 2)**: `sigNeg_eq_add_orthogonal` for an arbitrary
   quadratic form on a finite-dimensional real vector space and any subspace $V$.
2. **Standard symplectic form, vertical subspace $\Pi$, and Lagrangian subspaces**:
   `stdSymplecticBilin`, `verticalSubspace`, `IsLagrangianSubspace`, and symplectic invariance.
3. **Maslov form $m(\Lambda_1, \Lambda_2, \Lambda_3)$**: `maslovBilin`, `isSymm_maslovBilin`,
   and `maslovForm`.
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset

noncomputable section

/-! ### 1. Orthogonal index decomposition (Lemma 2) -/

private theorem polarBilin_symm {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (x y : X) :
    Q.polarBilin x y = Q.polarBilin y x :=
  (QuadraticMap.isSymm_polarBilin Q).eq x y

private theorem mem_orthogonal_polarBilin_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (V : Submodule ℝ X) (x : X) :
    x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin V ↔ ∀ v ∈ V, Q.polarBilin v x = 0 := by
  rfl

private theorem radical_le_orthogonal_polarBilin {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) (V : Submodule ℝ X) :
    Q.radical ≤ LinearMap.BilinForm.orthogonal Q.polarBilin V := by
  intro x hx v _
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hx
  rw [polarBilin_symm, hx, LinearMap.zero_apply]

private theorem exists_submodule_compl_in {X : Type*} [AddCommGroup X] [Module ℝ X]
    {W V : Submodule ℝ X} (hWV : W ≤ V) :
    ∃ C : Submodule ℝ X, C ≤ V ∧ W ⊔ C = V ∧ W ⊓ C = ⊥ := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (W.comap V.subtype)
  refine ⟨C'.map V.subtype, Submodule.map_subtype_le V C', ?_, ?_⟩
  · have hW : (W.comap V.subtype).map V.subtype = W :=
      Submodule.map_comap_eq_of_le (by simpa using hWV)
    rw [← hW, ← Submodule.map_sup, hC'.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · rw [eq_bot_iff]
    rintro x ⟨hxW, hxC⟩
    rcases hxC with ⟨y, hyC', rfl⟩
    have hy : y ∈ W.comap V.subtype ⊓ C' := ⟨hxW, hyC'⟩
    rw [hC'.inf_eq_bot] at hy
    simpa using congrArg Subtype.val hy

private theorem finrank_add_finrank_orthogonal_of_nondegenerate {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {Q : QuadraticForm ℝ X} (hQ : Q.Nondegenerate) (V : Submodule ℝ X) :
    Module.finrank ℝ V + Module.finrank ℝ (LinearMap.BilinForm.orthogonal Q.polarBilin V) =
      Module.finrank ℝ X := by
  let φ : X →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun x ↦
        { toFun := fun v ↦ Q.polarBilin v.1 x
          map_add' := fun v w ↦ by simp
          map_smul' := fun c v ↦ by simp }
      map_add' := fun x y ↦ by ext v; simp
      map_smul' := fun c x ↦ by ext v; simp }
  have hker : LinearMap.ker φ = LinearMap.BilinForm.orthogonal Q.polarBilin V := by
    ext x
    simp only [LinearMap.mem_ker, mem_orthogonal_polarBilin_iff, LinearMap.ext_iff,
      LinearMap.zero_apply, φ]
    exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h ⟨v, hv⟩ ↦ h v hv⟩
  have hpol_inj : Function.Injective Q.polarBilin := by
    rw [← LinearMap.ker_eq_bot, ← QuadraticMap.radical_eq_ker_polarBilin]
    exact (QuadraticMap.nondegenerate_iff_radical_eq_bot (Q := Q)).mp hQ
  have hpol_surj : Function.Surjective Q.polarBilin := by
    have hdim : Module.finrank ℝ X = Module.finrank ℝ (Module.Dual ℝ X) :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := X)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hpol_inj
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl V
    let fX : Module.Dual ℝ X := f.comp (V.projectionOnto C hC)
    obtain ⟨x, hx⟩ := hpol_surj fX
    refine ⟨x, ?_⟩
    ext v
    have hxv := congrArg (fun g : Module.Dual ℝ X ↦ g v.1) hx
    change Q.polarBilin v.1 x = f v
    rw [polarBilin_symm, hxv]
    simp [fX, Submodule.projectionOnto_apply_left hC v]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  exact hrn

private theorem orthogonal_orthogonal_of_nondegenerate {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {Q : QuadraticForm ℝ X} (hQ : Q.Nondegenerate) (V : Submodule ℝ X) :
    LinearMap.BilinForm.orthogonal Q.polarBilin
      (LinearMap.BilinForm.orthogonal Q.polarBilin V) = V := by
  have hle : V ≤ LinearMap.BilinForm.orthogonal Q.polarBilin
      (LinearMap.BilinForm.orthogonal Q.polarBilin V) := by
    intro v hv w hw
    rw [polarBilin_symm]
    exact hw v hv
  have h1 := finrank_add_finrank_orthogonal_of_nondegenerate hQ V
  have h2 := finrank_add_finrank_orthogonal_of_nondegenerate hQ
    (LinearMap.BilinForm.orthogonal Q.polarBilin V)
  have hfr : Module.finrank ℝ V =
      Module.finrank ℝ (LinearMap.BilinForm.orthogonal Q.polarBilin
        (LinearMap.BilinForm.orthogonal Q.polarBilin V)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

private def isometryEquivProdOfDisjointOrtho {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Q : QuadraticForm ℝ X) {A B : Submodule ℝ X}
    (hdisj : A ⊓ B = ⊥) (hortho : ∀ a ∈ A, ∀ b ∈ B, Q.polarBilin a b = 0) :
    ((Q.restrict A).prod (Q.restrict B)).IsometryEquiv (Q.restrict (A ⊔ B)) :=
  { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
    map_add' := fun p q ↦ Subtype.ext (by simp [add_add_add_comm])
    map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add])
    invFun := fun z ↦
      let h := Submodule.mem_sup.mp z.2
      (⟨Classical.choose h, (Classical.choose_spec h).1⟩,
        ⟨Classical.choose (Classical.choose_spec h).2,
          (Classical.choose_spec (Classical.choose_spec h).2).1⟩)
    left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
      dsimp only
      set h := Submodule.mem_sup.mp (Submodule.add_mem_sup ha hb)
      set a' := Classical.choose h
      have ha' : a' ∈ A := (Classical.choose_spec h).1
      set b' := Classical.choose (Classical.choose_spec h).2
      have hb' : b' ∈ B := (Classical.choose_spec (Classical.choose_spec h).2).1
      have hsum : a' + b' = a + b := (Classical.choose_spec (Classical.choose_spec h).2).2
      have hdiff : a' - a = b - b' :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b, hsum, add_comm])
      have hmem : a' - a ∈ A ⊓ B := ⟨Submodule.sub_mem A ha' ha, hdiff ▸ Submodule.sub_mem B hb hb'⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      have ha_eq : a' = a := sub_eq_zero.mp hmem
      have hb_eq : b' = b := (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
      exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)
    right_inv := fun z ↦ by
      dsimp only
      set h := Submodule.mem_sup.mp z.2
      exact Subtype.ext (Classical.choose_spec (Classical.choose_spec h).2).2
    map_app' := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
      change Q (a + b) = Q a + Q b
      have hpol : Q (a + b) - Q a - Q b = 0 := hortho a ha b hb
      linarith }

private theorem sigNeg_restrict_sup_of_disjoint_ortho {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (Q : QuadraticForm ℝ X) {A B : Submodule ℝ X}
    (hdisj : A ⊓ B = ⊥) (hortho : ∀ a ∈ A, ∀ b ∈ B, Q.polarBilin a b = 0) :
    sigNeg (Q.restrict (A ⊔ B)) = sigNeg (Q.restrict A) + sigNeg (Q.restrict B) := by
  have heq : sigNeg ((Q.restrict A).prod (Q.restrict B)) = sigNeg (Q.restrict (A ⊔ B)) :=
    QuadraticMap.Equivalent.sigNeg_eq ⟨isometryEquivProdOfDisjointOrtho Q hdisj hortho⟩
  rw [QuadraticForm.sigNeg_prod] at heq
  exact heq.symm

private theorem sigNeg_eq_zero_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] {Q : QuadraticForm ℝ X} (hQ : ∀ x, Q x = 0) :
    sigNeg Q = 0 :=
  (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp (fun x ↦ by rw [hQ x])

private theorem sigNeg_eq_add_orthogonal_of_nondegenerate {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {Q : QuadraticForm ℝ X} (hQ : Q.Nondegenerate) (V : Submodule ℝ X) :
    sigNeg Q = sigNeg (Q.restrict V) +
      sigNeg (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin V)) +
      Module.finrank ℝ (V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V : Submodule ℝ X) := by
  let Vp := LinearMap.BilinForm.orthogonal Q.polarBilin V
  let W := V ⊓ Vp
  obtain ⟨V₀, hV₀_le, hV₀_sup, hV₀_inf⟩ := exists_submodule_compl_in (inf_le_left : W ≤ V)
  obtain ⟨V₁, hV₁_le, hV₁_sup, hV₁_inf⟩ := exists_submodule_compl_in (inf_le_right : W ≤ Vp)
  have hQ_zero_W : ∀ w ∈ W, Q w = 0 := by
    intro w hw
    have hpol : Q.polarBilin w w = 0 := hw.2 w hw.1
    have h2 : Q.polarBilin w w = 2 * Q w := by
      change Q (w + w) - Q w - Q w = 2 * Q w
      have : w + w = (2 : ℝ) • w := by rw [two_smul]
      rw [this, QuadraticMap.map_smul]; norm_num; ring
    linarith
  have hV₀_nd : (Q.restrict V₀).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hrad
    rw [Submodule.mem_bot]
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hrad
    have hxVp : x ∈ Vp := by
      intro v hv
      rw [← hV₀_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨w, hw, y, hy, rfl⟩
      rw [map_add, LinearMap.add_apply]
      have h1 : Q.polarBilin w x = 0 := by rw [polarBilin_symm]; exact hw.2 x (hV₀_le hx)
      have h2 : Q.polarBilin y x = 0 := by
        rw [polarBilin_symm]
        have := congrArg (fun f ↦ f ⟨y, hy⟩) hrad
        simpa [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
          QuadraticMap.polarBilin_apply_apply] using this
      rw [h1, h2, add_zero]
    have hxW : x ∈ W := ⟨hV₀_le hx, hxVp⟩
    have hx0 : x ∈ W ⊓ V₀ := ⟨hxW, hx⟩
    rw [hV₀_inf, Submodule.mem_bot] at hx0
    exact Subtype.ext hx0
  have hV₁_nd : (Q.restrict V₁).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hrad
    rw [Submodule.mem_bot]
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hrad
    have hxVpp : x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin Vp := by
      intro v hv
      rw [← hV₁_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨w, hw, y, hy, rfl⟩
      rw [map_add, LinearMap.add_apply]
      have h1 : Q.polarBilin w x = 0 := (hV₁_le hx) w hw.1
      have h2 : Q.polarBilin y x = 0 := by
        rw [polarBilin_symm]
        have := congrArg (fun f ↦ f ⟨y, hy⟩) hrad
        simpa [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
          QuadraticMap.polarBilin_apply_apply] using this
      rw [h1, h2, add_zero]
    rw [orthogonal_orthogonal_of_nondegenerate hQ V] at hxVpp
    have hxW : x ∈ W := ⟨hxVpp, hV₁_le hx⟩
    have hx0 : x ∈ W ⊓ V₁ := ⟨hxW, hx⟩
    rw [hV₁_inf, Submodule.mem_bot] at hx0
    exact Subtype.ext hx0
  have h01_inf : V₀ ⊓ V₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx0, hx1⟩
    have hxW : x ∈ W := ⟨hV₀_le hx0, hV₁_le hx1⟩
    have : x ∈ W ⊓ V₀ := ⟨hxW, hx0⟩
    rwa [hV₀_inf] at this
  have h01_ortho : ∀ a ∈ V₀, ∀ b ∈ V₁, Q.polarBilin a b = 0 :=
    fun a ha b hb ↦ (hV₁_le hb) a (hV₀_le ha)
  have h01_nd : (Q.restrict (V₀ ⊔ V₁)).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hrad
    rw [Submodule.mem_bot]
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at hrad
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    have ha0 : a = 0 := by
      have ha_rad : (⟨a, ha⟩ : V₀) ∈ (Q.restrict V₀).radical := by
        rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
        ext ⟨a', ha'⟩
        have h1 := congrArg (fun f ↦ f ⟨a', Submodule.mem_sup_left ha'⟩) hrad
        simp only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
          LinearMap.zero_apply, map_add, LinearMap.add_apply] at h1 ⊢
        have hba' : Q.polarBilin b a' = 0 := by rw [polarBilin_symm]; exact h01_ortho a' ha' b hb
        rw [hba', add_zero] at h1
        exact h1
      rw [(QuadraticMap.nondegenerate_iff_radical_eq_bot (Q := Q.restrict V₀)).mp hV₀_nd,
        Submodule.mem_bot] at ha_rad
      exact congrArg Subtype.val ha_rad
    have hb0 : b = 0 := by
      have hb_rad : (⟨b, hb⟩ : V₁) ∈ (Q.restrict V₁).radical := by
        rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
        ext ⟨b', hb'⟩
        have h1 := congrArg (fun f ↦ f ⟨b', Submodule.mem_sup_right hb'⟩) hrad
        simp only [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
          LinearMap.zero_apply, map_add, LinearMap.add_apply] at h1 ⊢
        have hab' : Q.polarBilin a b' = 0 := h01_ortho a ha b' hb'
        rw [hab', zero_add] at h1
        exact h1
      rw [(QuadraticMap.nondegenerate_iff_radical_eq_bot (Q := Q.restrict V₁)).mp hV₁_nd,
        Submodule.mem_bot] at hb_rad
      exact congrArg Subtype.val hb_rad
    exact Subtype.ext (by simp [ha0, hb0])
  let H := LinearMap.BilinForm.orthogonal Q.polarBilin (V₀ ⊔ V₁)
  have hH_compl : IsCompl (V₀ ⊔ V₁) H := h01_nd.isCompl_orthogonal
  have hH_nd : (Q.restrict H).Nondegenerate := hQ.nondegenerate_restrict_orthogonal h01_nd
  have hsig_Q : sigNeg Q = sigNeg (Q.restrict V₀) + sigNeg (Q.restrict V₁) +
      sigNeg (Q.restrict H) := by
    have htop_eq : sigNeg Q = sigNeg (Q.restrict (⊤ : Submodule ℝ X)) :=
      QuadraticMap.Equivalent.sigNeg_eq ⟨{
        toLinearEquiv := (Submodule.topEquiv (R := ℝ) (M := X)).symm
        map_app' := fun _ ↦ rfl }⟩
    rw [htop_eq, ← hH_compl.sup_eq_top,
      sigNeg_restrict_sup_of_disjoint_ortho Q hH_compl.inf_eq_bot (fun a ha b hb ↦ hb a ha),
      sigNeg_restrict_sup_of_disjoint_ortho Q h01_inf h01_ortho]
  have hsig_V : sigNeg (Q.restrict V) = sigNeg (Q.restrict V₀) := by
    rw [← hV₀_sup, sigNeg_restrict_sup_of_disjoint_ortho Q hV₀_inf
      (fun w hw a ha ↦ by rw [polarBilin_symm]; exact hw.2 a (hV₀_le ha)),
      sigNeg_eq_zero_of_eq_zero (fun w ↦ hQ_zero_W w.1 w.2), zero_add]
  have hsig_Vp : sigNeg (Q.restrict Vp) = sigNeg (Q.restrict V₁) := by
    rw [← hV₁_sup, sigNeg_restrict_sup_of_disjoint_ortho Q hV₁_inf
      (fun w hw b hb ↦ (hV₁_le hb) w hw.1),
      sigNeg_eq_zero_of_eq_zero (fun w ↦ hQ_zero_W w.1 w.2), zero_add]
  have hW_le_H : W ≤ H := by
    intro w hw z hz
    rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, LinearMap.add_apply]
    have h1 : Q.polarBilin a w = 0 := hw.2 a (hV₀_le ha)
    have h2 : Q.polarBilin b w = 0 := by rw [polarBilin_symm]; exact (hV₁_le hb) w hw.1
    rw [h1, h2, add_zero]
  have hVVp_eq : V ⊔ Vp = (V₀ ⊔ V₁) ⊔ W := by
    apply le_antisymm
    · exact sup_le (hV₀_sup ▸ sup_le le_sup_right (le_sup_left.trans le_sup_left))
        (hV₁_sup ▸ sup_le le_sup_right (le_sup_right.trans le_sup_left))
    · exact sup_le (sup_le (hV₀_le.trans le_sup_left) (hV₁_le.trans le_sup_right))
        (inf_le_left.trans le_sup_left)
  have h01W_inf : (V₀ ⊔ V₁) ⊓ W = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ hW_le_H).trans hH_compl.inf_eq_bot.le)
  have hfr_VVp : Module.finrank ℝ (V ⊔ Vp : Submodule ℝ X) + Module.finrank ℝ W =
      Module.finrank ℝ X := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V Vp
    have h2 := finrank_add_finrank_orthogonal_of_nondegenerate hQ V
    change Module.finrank ℝ (V ⊔ Vp : Submodule ℝ X) + Module.finrank ℝ W = _ at h1
    change Module.finrank ℝ V + Module.finrank ℝ Vp = Module.finrank ℝ X at h2
    omega
  have hfr_01W : Module.finrank ℝ (V₀ ⊔ V₁ : Submodule ℝ X) + Module.finrank ℝ W =
      Module.finrank ℝ (V ⊔ Vp : Submodule ℝ X) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V₀ ⊔ V₁) W
    rw [← hVVp_eq, h01W_inf, finrank_bot, add_zero] at h1
    exact h1.symm
  have hfr_01H : Module.finrank ℝ (V₀ ⊔ V₁ : Submodule ℝ X) + Module.finrank ℝ H =
      Module.finrank ℝ X := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V₀ ⊔ V₁) H
    rw [hH_compl.sup_eq_top, hH_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    exact h1.symm
  have hfr_H : Module.finrank ℝ H = 2 * Module.finrank ℝ W := by omega
  let WH : Submodule ℝ H := W.comap H.subtype
  have hfr_WH : Module.finrank ℝ WH = Module.finrank ℝ W := by
    have hmap : WH.map H.subtype = W := Submodule.map_comap_eq_of_le (by simpa using hW_le_H)
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hpos_le : sigPos (Q.restrict H) ≤ Module.finrank ℝ W := by
    obtain ⟨P, hP_fr, hP_pd⟩ := QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef
      (Q.restrict H)
    have hdisj : P ⊓ WH = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxP, hxW⟩
      rw [Submodule.mem_bot]
      by_contra hx0
      have hpos : 0 < Q x.1 := hP_pd ⟨x, hxP⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
      linarith [hQ_zero_W x.1 hxW]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P WH
    rw [hdisj, finrank_bot, add_zero, hP_fr, hfr_WH] at hsum
    have hle : Module.finrank ℝ (P ⊔ WH : Submodule ℝ H) ≤ Module.finrank ℝ H :=
      Submodule.finrank_le _
    omega
  have hneg_le : sigNeg (Q.restrict H) ≤ Module.finrank ℝ W := by
    obtain ⟨N, hN_fr, hN_nd⟩ := QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef
      (Q.restrict H)
    have hdisj : N ⊓ WH = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxN, hxW⟩
      rw [Submodule.mem_bot]
      by_contra hx0
      have hneg : 0 < -Q x.1 := hN_nd ⟨x, hxN⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
      linarith [hQ_zero_W x.1 hxW]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq N WH
    rw [hdisj, finrank_bot, add_zero, hN_fr, hfr_WH] at hsum
    have hle : Module.finrank ℝ (N ⊔ WH : Submodule ℝ H) ≤ Module.finrank ℝ H :=
      Submodule.finrank_le _
    omega
  have hsum_sig := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q.restrict H) hH_nd
  have hsig_H : sigNeg (Q.restrict H) = Module.finrank ℝ W := by omega
  rw [hsig_Q, hsig_V, hsig_Vp, hsig_H]

private theorem sigNeg_restrict_map_mkQ_radical {X : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Q : QuadraticForm ℝ X) (U : Submodule ℝ X) :
    sigNeg ((Q.lift Q.radical le_rfl).restrict (U.map Q.radical.mkQ)) = sigNeg (Q.restrict U) := by
  let f : U →ₗ[ℝ] U.map Q.radical.mkQ :=
    { toFun := fun u ↦ ⟨Q.radical.mkQ u.1, Submodule.mem_map_of_mem u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add Q.radical.mkQ u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul Q.radical.mkQ c u.1) }
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hker : LinearMap.ker f ≤ (Q.restrict U).radical := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have huR : u.1 ∈ Q.radical :=
      (Submodule.Quotient.mk_eq_zero Q.radical).mp (congrArg Subtype.val hu)
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker] at huR ⊢
    ext v
    have h := congrArg (fun g ↦ g v.1) huR
    simpa [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
      QuadraticMap.polarBilin_apply_apply] using h
  have hlift := QuadraticForm.sigNeg_lift (Q.restrict U) (LinearMap.ker f) hker
  let e : (U ⧸ LinearMap.ker f) ≃ₗ[ℝ] U.map Q.radical.mkQ :=
    LinearMap.quotKerEquivOfSurjective f hsurj
  have heq : ((Q.restrict U).lift (LinearMap.ker f) hker).IsometryEquiv
      ((Q.lift Q.radical le_rfl).restrict (U.map Q.radical.mkQ)) :=
    { toLinearEquiv := e
      map_app' := fun z ↦ by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rfl }
  rw [← QuadraticMap.Equivalent.sigNeg_eq ⟨heq⟩, hlift]

/-- **Lemma 2**: orthogonal decomposition formula for the negative
inertia index of any quadratic form $\mathcal{Q}$ on a finite-dimensional real vector space $X$
with respect to any subspace $V \le X$. -/
theorem sigNeg_eq_add_orthogonal {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (Q : QuadraticForm ℝ X) (V : Submodule ℝ X) :
    sigNeg Q = sigNeg (Q.restrict V) +
      sigNeg (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin V)) +
      Module.finrank ℝ ((V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V : Submodule ℝ X) ⧸
        Submodule.comap (V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V).subtype
          (V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V ⊓ Q.radical)) := by
  let R := Q.radical
  let q := R.mkQ
  let Qb := Q.lift R le_rfl
  have hQb_nd : Qb.Nondegenerate := QuadraticMap.nondegenerate_lift_radical Q
  have hpol : ∀ x y : X, Qb.polarBilin (q x) (q y) = Q.polarBilin x y := fun x y ↦ by
    change Qb (q x + q y) - Qb (q x) - Qb (q y) = Q (x + y) - Q x - Q y
    rw [← map_add q x y]
    rfl
  have horth_eq : LinearMap.BilinForm.orthogonal Qb.polarBilin (V.map q) =
      (LinearMap.BilinForm.orthogonal Q.polarBilin V).map q := by
    ext z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R z
    simp only [mem_orthogonal_polarBilin_iff, Submodule.mem_map]
    constructor
    · intro hz
      refine ⟨x, fun v hv ↦ ?_, rfl⟩
      rw [← hpol v x]
      exact hz (q v) ⟨v, hv, rfl⟩
    · rintro ⟨y, hy, hyx⟩ w ⟨v, hv, rfl⟩
      have hxy : x - y ∈ R := (Submodule.Quotient.eq R).mp hyx.symm
      change Qb.polarBilin (q v) (q x) = 0
      rw [hpol v x, show x = y + (x - y) by abel, map_add, hy v hv, zero_add]
      exact radical_le_orthogonal_polarBilin Q V hxy v hv
  have hinf_eq : V.map q ⊓ LinearMap.BilinForm.orthogonal Qb.polarBilin (V.map q) =
      (V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V).map q := by
    rw [horth_eq]
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
      have hvw : v - w ∈ R := (Submodule.Quotient.eq R).mp hwv.symm
      have hv_orth : v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin V := by
        rw [show v = w + (v - w) by abel]
        exact Submodule.add_mem _ hw (radical_le_orthogonal_polarBilin Q V hvw)
      exact ⟨v, ⟨hv, hv_orth⟩, rfl⟩
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨⟨v, hv1, rfl⟩, ⟨v, hv2, rfl⟩⟩
  let W := V ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin V
  let fW : W →ₗ[ℝ] W.map q :=
    { toFun := fun w ↦ ⟨q w.1, Submodule.mem_map_of_mem w.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add q a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul q c a.1) }
  have hfW_surj : Function.Surjective fW := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have hfW_ker : LinearMap.ker fW = Submodule.comap W.subtype (W ⊓ R) := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      and_iff_right w.2]
    change (⟨q w.1, _⟩ : W.map q) = 0 ↔ w.1 ∈ R
    rw [Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero R
  have hfr_W : Module.finrank ℝ
      (V.map q ⊓ LinearMap.BilinForm.orthogonal Qb.polarBilin (V.map q) : Submodule ℝ _) =
      Module.finrank ℝ (W ⧸ Submodule.comap W.subtype (W ⊓ R)) := by
    rw [hinf_eq, ← hfW_ker]
    exact (LinearMap.quotKerEquivOfSurjective fW hfW_surj).symm.finrank_eq
  have hmain := sigNeg_eq_add_orthogonal_of_nondegenerate hQb_nd (V.map q)
  rw [QuadraticForm.sigNeg_lift_radical Q, sigNeg_restrict_map_mkQ_radical Q V, horth_eq,
    sigNeg_restrict_map_mkQ_radical Q (LinearMap.BilinForm.orthogonal Q.polarBilin V),
    ← horth_eq, hfr_W] at hmain
  exact hmain

/-! ### 2. Standard symplectic form, vertical subspace $\Pi$, and Lagrangian subspaces -/

/-- The standard symplectic bilinear form $\sigma((\lambda_1, x_1), (\lambda_2, x_2)) =
\lambda_1^T x_2 - \lambda_2^T x_1$ on $\mathbb{R}^{2n}$. -/
def stdSymplecticBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin n ⊕ Fin n → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ -dotProduct p (Matrix.J (Fin n) ℝ *ᵥ q))
    (fun p₁ p₂ q ↦ by rw [add_dotProduct, neg_add])
    (fun c p q ↦ by simp [smul_dotProduct])
    (fun p q₁ q₂ ↦ by rw [mulVec_add, dotProduct_add, neg_add])
    (fun c p q ↦ by simp [mulVec_smul, dotProduct_smul])

@[simp]
theorem stdSymplecticBilin_apply (n : ℕ) (p q : Fin n ⊕ Fin n → ℝ) :
    stdSymplecticBilin n p q = -dotProduct p (Matrix.J (Fin n) ℝ *ᵥ q) := by rfl

theorem stdSymplecticBilin_sum_elim {n : ℕ} (lam₁ x₁ lam₂ x₂ : Fin n → ℝ) :
    stdSymplecticBilin n (Sum.elim lam₁ x₁) (Sum.elim lam₂ x₂) =
      dotProduct lam₁ x₂ - dotProduct lam₂ x₁ := by
  rw [stdSymplecticBilin_apply]
  have hJ : Matrix.J (Fin n) ℝ *ᵥ Sum.elim lam₂ x₂ = Sum.elim (-x₂) lam₂ := by
    ext (i | i) <;> simp [Matrix.J, fromBlocks, mulVec, dotProduct, Matrix.one_apply]
  rw [hJ]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib]
  have hcomm : ∑ i : Fin n, x₁ i * lam₂ i = ∑ i : Fin n, lam₂ i * x₁ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  ring

theorem stdSymplecticBilin_skew {n : ℕ} (p q : Fin n ⊕ Fin n → ℝ) :
    stdSymplecticBilin n p q = -stdSymplecticBilin n q p := by
  rw [stdSymplecticBilin_apply, stdSymplecticBilin_apply, dotProduct_mulVec, ← mulVec_transpose,
    Matrix.J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm, neg_neg]

theorem stdSymplecticBilin_self {n : ℕ} (p : Fin n ⊕ Fin n → ℝ) :
    stdSymplecticBilin n p p = 0 := by
  linarith [stdSymplecticBilin_skew p p]

theorem stdSymplecticBilin_symplectic_mulVec {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) (p q : Fin n ⊕ Fin n → ℝ) :
    stdSymplecticBilin n (M *ᵥ p) (M *ᵥ q) = stdSymplecticBilin n p q := by
  rw [stdSymplecticBilin_apply, stdSymplecticBilin_apply]
  congr 1
  rw [dotProduct_comm (M *ᵥ p), dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, SymplecticGroup.mem_iff'.mp hM, dotProduct_comm]

/-- The vertical subspace $\Pi = \{(\lambda, 0) \in \mathbb{R}^{2n}\}$. -/
def verticalSubspace (n : ℕ) : Submodule ℝ (Fin n ⊕ Fin n → ℝ) where
  carrier := {p | ∀ i : Fin n, p (Sum.inr i) = 0}
  zero_mem' _ := rfl
  add_mem' {p q} hp hq i := by simp [hp i, hq i]
  smul_mem' c {p} hp i := by simp [hp i]

@[simp]
theorem mem_verticalSubspace_iff {n : ℕ} {p : Fin n ⊕ Fin n → ℝ} :
    p ∈ verticalSubspace n ↔ ∀ i : Fin n, p (Sum.inr i) = 0 := by rfl

theorem sum_elim_zero_mem_verticalSubspace {n : ℕ} (lam : Fin n → ℝ) :
    Sum.elim lam 0 ∈ verticalSubspace n := fun _ ↦ rfl

theorem eq_sum_elim_zero_of_mem_verticalSubspace {n : ℕ} {p : Fin n ⊕ Fin n → ℝ}
    (hp : p ∈ verticalSubspace n) :
    p = Sum.elim (fun i ↦ p (Sum.inl i)) 0 := by
  ext (i | i)
  · rfl
  · exact hp i

/-- Linear equivalence $\mathbb{R}^n \simeq_{\mathbb{R}} \Pi$ via $\lambda \mapsto (\lambda, 0)$. -/
def verticalSubspaceEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] verticalSubspace n where
  toFun lam := ⟨Sum.elim lam 0, sum_elim_zero_mem_verticalSubspace lam⟩
  map_add' a b := Subtype.ext (by ext (i | i) <;> simp)
  map_smul' c a := Subtype.ext (by ext (i | i) <;> simp)
  invFun p i := p.1 (Sum.inl i)
  left_inv a := rfl
  right_inv p := Subtype.ext (eq_sum_elim_zero_of_mem_verticalSubspace p.2).symm

theorem finrank_verticalSubspace (n : ℕ) : Module.finrank ℝ (verticalSubspace n) = n := by
  rw [(verticalSubspaceEquiv n).symm.finrank_eq]; simp

/-- A subspace $\Lambda \le \mathbb{R}^{2n}$ is Lagrangian if $\sigma|_{\Lambda} = 0$ and
$\dim \Lambda = n$. -/
def IsLagrangianSubspace {n : ℕ} (Λ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) : Prop :=
  (∀ p ∈ Λ, ∀ q ∈ Λ, stdSymplecticBilin n p q = 0) ∧ Module.finrank ℝ Λ = n

@[simp]
theorem isLagrangianSubspace_iff {n : ℕ} (Λ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) :
    IsLagrangianSubspace Λ ↔
      (∀ p ∈ Λ, ∀ q ∈ Λ, stdSymplecticBilin n p q = 0) ∧ Module.finrank ℝ Λ = n := by rfl

theorem isLagrangian_verticalSubspace (n : ℕ) : IsLagrangianSubspace (verticalSubspace n) := by
  refine ⟨fun p hp q hq ↦ ?_, finrank_verticalSubspace n⟩
  rw [eq_sum_elim_zero_of_mem_verticalSubspace hp, eq_sum_elim_zero_of_mem_verticalSubspace hq,
    stdSymplecticBilin_sum_elim, dotProduct_zero, dotProduct_zero, sub_self]

theorem isLagrangian_map_symplectic {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ)
    {Λ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)} (hΛ : IsLagrangianSubspace Λ) :
    IsLagrangianSubspace (Λ.map M.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    change stdSymplecticBilin n (M *ᵥ p) (M *ᵥ q) = 0
    rw [stdSymplecticBilin_symplectic_mulVec hM]
    exact hΛ.1 p hp q hq
  · have hinj : Function.Injective M.mulVecLin := by
      intro x y hxy
      have hdet : IsUnit M.det := SymplecticGroup.symplectic_det hM
      have h1 := congrArg (M⁻¹ *ᵥ ·) hxy
      simpa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ hdet] using h1
    rw [(Submodule.equivMapOfInjective M.mulVecLin hinj Λ).symm.finrank_eq, hΛ.2]

/-! ### 3. Maslov form $m(\Lambda_1, \Lambda_2, \Lambda_3)$ -/

private theorem maslov_well_defined {n : ℕ}
    {Λ₁ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)}
    (h₁ : IsLagrangianSubspace Λ₁) (h₃ : IsLagrangianSubspace Λ₃)
    {p₁ p₁' q₁ q₁' p₃ p₃' q₃ q₃' : Fin n ⊕ Fin n → ℝ}
    (hp₁' : p₁' ∈ Λ₁) (hp₃ : p₃ ∈ Λ₃) (hp₃' : p₃' ∈ Λ₃)
    (hq₁ : q₁ ∈ Λ₁) (hq₁' : q₁' ∈ Λ₁) (hq₃ : q₃ ∈ Λ₃) (_hq₃' : q₃' ∈ Λ₃)
    (hp : p₁ + p₃ = p₁' + p₃') (hq : q₁ + q₃ = q₁' + q₃') :
    stdSymplecticBilin n p₁ q₃ = stdSymplecticBilin n p₁' q₃' := by
  have hd : p₁ - p₁' = p₃' - p₃ := sub_eq_sub_iff_add_eq_add.mpr (by rw [hp, add_comm])
  have he : q₃ - q₃' = q₁' - q₁ := sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm q₃, hq, add_comm])
  have hd3 : p₁ - p₁' ∈ Λ₃ := hd ▸ Submodule.sub_mem Λ₃ hp₃' hp₃
  have he1 : q₃ - q₃' ∈ Λ₁ := he ▸ Submodule.sub_mem Λ₁ hq₁' hq₁
  have hstep1 : stdSymplecticBilin n p₁ q₃ - stdSymplecticBilin n p₁' q₃ = 0 := by
    rw [← LinearMap.sub_apply, ← map_sub]
    exact h₃.1 (p₁ - p₁') hd3 q₃ hq₃
  have hstep2 : stdSymplecticBilin n p₁' q₃ - stdSymplecticBilin n p₁' q₃' = 0 := by
    rw [← map_sub]
    exact h₁.1 p₁' hp₁' (q₃ - q₃') he1
  linarith

/-- The symmetric bilinear form underlying the Maslov quadratic form $m(\Lambda_1, \Lambda_2,
\Lambda_3)$ on $(\Lambda_1 + \Lambda_3) \cap \Lambda_2$. -/
def maslovBilin {n : ℕ} (Λ₁ Λ₂ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))
    (h₁ : IsLagrangianSubspace Λ₁) (_h₂ : IsLagrangianSubspace Λ₂)
    (h₃ : IsLagrangianSubspace Λ₃) :
    LinearMap.BilinForm ℝ ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) :=
  let decomp (p : ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
    Submodule.mem_sup.mp p.2.1
  let part1 (p : ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
    Classical.choose (decomp p)
  let part3 (p : ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))) :=
    Classical.choose (Classical.choose_spec (decomp p)).2
  have hpart1 : ∀ p, part1 p ∈ Λ₁ := fun p ↦ (Classical.choose_spec (decomp p)).1
  have hpart3 : ∀ p, part3 p ∈ Λ₃ := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (decomp p)).2).1
  have hsum : ∀ p, part1 p + part3 p = p.1 := fun p ↦
    (Classical.choose_spec (Classical.choose_spec (decomp p)).2).2
  LinearMap.mk₂ ℝ
    (fun p q ↦ stdSymplecticBilin n (part1 p) (part3 q))
    (fun p₁ p₂ q ↦ by
      have heq := maslov_well_defined h₁ h₃
        (Submodule.add_mem Λ₁ (hpart1 p₁) (hpart1 p₂))
        (hpart3 (p₁ + p₂)) (Submodule.add_mem Λ₃ (hpart3 p₁) (hpart3 p₂))
        (hpart1 q) (hpart1 q) (hpart3 q) (hpart3 q)
        (by rw [hsum (p₁ + p₂), Submodule.coe_add, ← hsum p₁, ← hsum p₂]; abel) rfl
      rw [heq, map_add, LinearMap.add_apply])
    (fun c p q ↦ by
      have heq := maslov_well_defined h₁ h₃
        (Submodule.smul_mem Λ₁ c (hpart1 p))
        (hpart3 (c • p)) (Submodule.smul_mem Λ₃ c (hpart3 p))
        (hpart1 q) (hpart1 q) (hpart3 q) (hpart3 q)
        (by rw [hsum (c • p), SetLike.val_smul, ← hsum p, smul_add]) rfl
      rw [heq, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun p q₁ q₂ ↦ by
      have heq := maslov_well_defined h₁ h₃
        (hpart1 p) (hpart3 p) (hpart3 p)
        (hpart1 (q₁ + q₂)) (Submodule.add_mem Λ₁ (hpart1 q₁) (hpart1 q₂))
        (hpart3 (q₁ + q₂)) (Submodule.add_mem Λ₃ (hpart3 q₁) (hpart3 q₂))
        rfl (by rw [hsum (q₁ + q₂), Submodule.coe_add, ← hsum q₁, ← hsum q₂]; abel)
      rw [heq, map_add])
    (fun c p q ↦ by
      have heq := maslov_well_defined h₁ h₃
        (hpart1 p) (hpart3 p) (hpart3 p)
        (hpart1 (c • q)) (Submodule.smul_mem Λ₁ c (hpart1 q))
        (hpart3 (c • q)) (Submodule.smul_mem Λ₃ c (hpart3 q))
        rfl (by rw [hsum (c • q), SetLike.val_smul, ← hsum q, smul_add])
      rw [heq, map_smul, smul_eq_mul])

theorem maslovBilin_apply_of_add {n : ℕ} {Λ₁ Λ₂ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)}
    (h₁ : IsLagrangianSubspace Λ₁) (h₂ : IsLagrangianSubspace Λ₂)
    (h₃ : IsLagrangianSubspace Λ₃)
    {p q : ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))}
    {p₁ p₃ q₁ q₃ : Fin n ⊕ Fin n → ℝ}
    (hp₁ : p₁ ∈ Λ₁) (hp₃ : p₃ ∈ Λ₃) (hp : p₁ + p₃ = p.1)
    (hq₁ : q₁ ∈ Λ₁) (hq₃ : q₃ ∈ Λ₃) (hq : q₁ + q₃ = q.1) :
    maslovBilin Λ₁ Λ₂ Λ₃ h₁ h₂ h₃ p q = stdSymplecticBilin n p₁ q₃ := by
  dsimp only [maslovBilin, LinearMap.mk₂_apply]
  have hdp := Submodule.mem_sup.mp p.2.1
  have hdq := Submodule.mem_sup.mp q.2.1
  exact maslov_well_defined h₁ h₃
    hp₁
    (Classical.choose_spec (Classical.choose_spec hdp).2).1 hp₃
    (Classical.choose_spec hdq).1 hq₁
    (Classical.choose_spec (Classical.choose_spec hdq).2).1 hq₃
    ((Classical.choose_spec (Classical.choose_spec hdp).2).2.trans hp.symm)
    ((Classical.choose_spec (Classical.choose_spec hdq).2).2.trans hq.symm)

theorem isSymm_maslovBilin {n : ℕ} {Λ₁ Λ₂ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)}
    (h₁ : IsLagrangianSubspace Λ₁) (h₂ : IsLagrangianSubspace Λ₂)
    (h₃ : IsLagrangianSubspace Λ₃) :
    (maslovBilin Λ₁ Λ₂ Λ₃ h₁ h₂ h₃).IsSymm := by
  refine ⟨fun p q ↦ ?_⟩
  rcases Submodule.mem_sup.mp p.2.1 with ⟨p₁, hp₁, p₃, hp₃, hp⟩
  rcases Submodule.mem_sup.mp q.2.1 with ⟨q₁, hq₁, q₃, hq₃, hq⟩
  rw [maslovBilin_apply_of_add h₁ h₂ h₃ hp₁ hp₃ hp hq₁ hq₃ hq,
    maslovBilin_apply_of_add h₁ h₂ h₃ hq₁ hq₃ hq hp₁ hp₃ hp]
  have h0 : stdSymplecticBilin n p.1 q.1 = 0 := h₂.1 p.1 p.2.2 q.1 q.2.2
  rw [← hp, ← hq] at h0
  simp only [map_add, LinearMap.add_apply, h₁.1 p₁ hp₁ q₁ hq₁, h₃.1 p₃ hp₃ q₃ hq₃,
    zero_add, add_zero] at h0
  rw [stdSymplecticBilin_skew p₃ q₁] at h0
  linarith

/-- The **Maslov quadratic form** $m(\Lambda_1, \Lambda_2, \Lambda_3)$ on
$(\Lambda_1 + \Lambda_3) \cap \Lambda_2$ satisfying $m(p_2) = \sigma(p_1, p_3)$ whenever
$p_2 = p_1 + p_3$ with $p_i \in \Lambda_i$. -/
def maslovForm {n : ℕ} (Λ₁ Λ₂ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))
    (h₁ : IsLagrangianSubspace Λ₁) (h₂ : IsLagrangianSubspace Λ₂)
    (h₃ : IsLagrangianSubspace Λ₃) :
    QuadraticForm ℝ ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) :=
  (maslovBilin Λ₁ Λ₂ Λ₃ h₁ h₂ h₃).toQuadraticMap

theorem maslovForm_apply_of_add {n : ℕ} {Λ₁ Λ₂ Λ₃ : Submodule ℝ (Fin n ⊕ Fin n → ℝ)}
    (h₁ : IsLagrangianSubspace Λ₁) (h₂ : IsLagrangianSubspace Λ₂)
    (h₃ : IsLagrangianSubspace Λ₃)
    {p : ((Λ₁ ⊔ Λ₃) ⊓ Λ₂ : Submodule ℝ (Fin n ⊕ Fin n → ℝ))}
    {p₁ p₃ : Fin n ⊕ Fin n → ℝ} (hp₁ : p₁ ∈ Λ₁) (hp₃ : p₃ ∈ Λ₃) (hp : p₁ + p₃ = p.1) :
    maslovForm Λ₁ Λ₂ Λ₃ h₁ h₂ h₃ p = stdSymplecticBilin n p₁ p₃ :=
  maslovBilin_apply_of_add h₁ h₂ h₃ hp₁ hp₃ hp hp₁ hp₃ hp

end

end Papers.arxiv_2212_07642
