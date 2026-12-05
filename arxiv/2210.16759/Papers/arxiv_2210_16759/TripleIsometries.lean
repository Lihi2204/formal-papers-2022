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

public import Papers.arxiv_2210_16759.HilbertDimension
public import Papers.arxiv_2210_16759.RankOneTriplePreserve
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Classification of Surjective Linear Isometries of `K →L[ℂ] H`

Establishes the Peirce-space classification of triple-preserving surjective `ℂ`-linear isometries
(`exists_unitary_comp_of_preserves_triple`) and combines it with
`preserves_triple_of_linearIsometryEquiv` to obtain the unconditional representation
`L A = U ∘L A ∘L V` for `U ∈ unitary (H →L[ℂ] H)` and `V ∈ unitary (K →L[ℂ] K)` whenever `H`
and `K` have different Hilbert dimensions (`exists_unitary_comp_of_linearIsometryEquiv`,
`\label{eq:12}`) for `arXiv:2210.16759v1`.

## Main declarations
* `Papers.arxiv_2210_16759.exists_unitary_comp_of_preserves_triple`
* `Papers.arxiv_2210_16759.exists_unitary_comp_of_linearIsometryEquiv`

## Source correspondence
* `\label{eq:12}` (Section 2, `main.tex` lines 192–196):
  `exists_unitary_comp_of_preserves_triple`, `exists_unitary_comp_of_linearIsometryEquiv`.
-/

public section

open ContinuousLinearMap Function InnerProductSpace Set
open scoped ComplexConjugate InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

section PeirceClassification

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma rankOne_comp_adjoint_comp_rankOne
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (y₁ y₂ : E) (x₁ x₂ : F) (B : F →L[ℂ] E) :
    rankOne ℂ y₁ x₁ ∘L B† ∘L rankOne ℂ y₂ x₂ = ⟪B x₁, y₂⟫_ℂ • rankOne ℂ y₁ x₂ := by
  ext z
  have h1 : (rankOne ℂ y₁ x₁ ∘L B† ∘L rankOne ℂ y₂ x₂) z =
      ⟪x₁, (B†) (⟪x₂, z⟫_ℂ • y₂)⟫_ℂ • y₁ := rfl
  rw [h1, map_smul, inner_smul_right, B.adjoint_inner_right, smul_apply, rankOne_apply,
    mul_comm ⟪x₂, z⟫_ℂ ⟪B x₁, y₂⟫_ℂ, mul_smul]

private def jtriple (A B C : K →L[ℂ] H) : K →L[ℂ] H :=
  (1 / 2 : ℂ) • (A ∘L B† ∘L C + C ∘L B† ∘L A)

private lemma map_jtriple_of_preserves_triple
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    (htriple : ∀ X B : K →L[ℂ] H, L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X)
    (A B C : K →L[ℂ] H) : L (jtriple A B C) = jtriple (L A) (L B) (L C) := by
  have hpol : ∀ X Z : K →L[ℂ] H, ∀ D : H →L[ℂ] K,
      X ∘L D ∘L Z + Z ∘L D ∘L X = (X + Z) ∘L D ∘L (X + Z) - X ∘L D ∘L X - Z ∘L D ∘L Z :=
    fun X Z D ↦ by simp only [add_comp, comp_add]; abel
  dsimp only [jtriple]
  rw [hpol A C (B†), map_smul, map_sub, map_sub, htriple, htriple, htriple, map_add,
    ← hpol (L A) (L C) ((L B)†)]

private def IsMinimalTripotent (Q : K →L[ℂ] H) : Prop :=
  Q ≠ 0 ∧ Q ∘L Q† ∘L Q = Q ∧ ∀ Z : K →L[ℂ] H, ∃ c : ℂ, Q ∘L Z† ∘L Q = c • Q

private lemma map_isMinimalTripotent
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    (htriple : ∀ X B : K →L[ℂ] H, L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X)
    {Q : K →L[ℂ] H} (hQ : IsMinimalTripotent Q) : IsMinimalTripotent (L Q) := by
  refine ⟨fun h0 ↦ hQ.1 (L.injective (h0.trans (map_zero L).symm)), ?_, fun W ↦ ?_⟩
  · rw [← htriple Q Q, hQ.2.1]
  · obtain ⟨c, hc⟩ := hQ.2.2 (L.symm W)
    exact ⟨c, by rw [← L.apply_symm_apply W, ← htriple Q (L.symm W), hc, map_smul]⟩

private lemma isMinimalTripotent_iff {Q : K →L[ℂ] H} :
    IsMinimalTripotent Q ↔ ∃ (v : H) (u : K), ‖v‖ = 1 ∧ ‖u‖ = 1 ∧ Q = rankOne ℂ v u := by
  refine ⟨fun ⟨hQ0, hQ3, hmin⟩ ↦ ?_, fun ⟨v, u, hv, hu, hQ⟩ ↦ ?_⟩
  · have ⟨x₀, hx₀⟩ : ∃ x₀ : K, Q x₀ ≠ 0 := by
      by_contra! hall; exact hQ0 (ContinuousLinearMap.ext hall)
    have hw_pos : 0 < ‖Q x₀‖ := norm_pos_iff.mpr hx₀
    let v : H := ((‖Q x₀‖ : ℂ)⁻¹) • Q x₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        inv_mul_cancel₀ hw_pos.ne']
    have hv_inner : ⟪v, v⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv_norm]
    have hQQv : Q ((Q†) v) = v := by
      have hx : Q ((Q†) (Q x₀)) = Q x₀ := DFunLike.congr_fun hQ3 x₀
      dsimp only [v]; rw [map_smul, map_smul, hx]
    let u : K := (Q†) v
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by dsimp only [u]; rw [Q.adjoint_inner_left, hQQv, hv_inner]
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K] at hu_inner
        have hre := congrArg Complex.re hu_inner
        norm_cast at hre
      nlinarith [norm_nonneg u]
    refine ⟨v, u, hv_norm, hu_norm, ContinuousLinearMap.ext fun z ↦ ?_⟩
    obtain ⟨c, hc⟩ := hmin (rankOne ℂ v z)
    have hcu := DFunLike.congr_fun hc u
    simp only [ContinuousLinearMap.comp_apply, adjoint_rankOne, rankOne_apply, smul_apply] at hcu
    have hcu' : Q (⟪v, Q ((Q†) v)⟫_ℂ • z) = c • Q ((Q†) v) := hcu
    rw [hQQv, hv_inner, one_smul] at hcu'
    have hcz : ⟪u, z⟫_ℂ = c := by
      calc ⟪u, z⟫_ℂ = ⟪v, Q z⟫_ℂ := Q.adjoint_inner_left z v
        _ = ⟪v, c • v⟫_ℂ := by rw [hcu']
        _ = c := by rw [inner_smul_right, hv_inner, mul_one]
    rw [hcu', ← hcz, rankOne_apply]
  · subst hQ
    have hne : rankOne ℂ v u ≠ 0 := fun h0 ↦ by
      have hn := congrArg norm h0; simp [hv, hu] at hn
    refine ⟨hne, ?_, fun Z ↦ ⟨⟪Z u, v⟫_ℂ, by rw [rankOne_comp_adjoint_comp_rankOne]⟩⟩
    rw [rankOne_comp_adjoint_comp_rankOne, rankOne_apply]
    simp [inner_self_eq_norm_sq_to_K, hv, hu]

private def colSpace (v₀ : H) (u₀ : K) : Set (K →L[ℂ] H) :=
  {Z | ∃ v ∈ (ℂ ∙ v₀)ᗮ, Z = rankOne ℂ v u₀}

private def rowSpace (v₀ : H) (u₀ : K) : Set (K →L[ℂ] H) :=
  {Z | ∃ u ∈ (ℂ ∙ u₀)ᗮ, Z = rankOne ℂ v₀ u}

private def peirceHalf (Q : K →L[ℂ] H) : Set (K →L[ℂ] H) :=
  {Z | jtriple Q Q Z = (1 / 2 : ℂ) • Z}

private lemma peirceHalf_decomp {v₀ : H} {u₀ : K} (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1)
    {Z : K →L[ℂ] H} (hZ : Z ∈ peirceHalf (rankOne ℂ v₀ u₀)) :
    Z u₀ ∈ (ℂ ∙ v₀)ᗮ ∧ (Z†) v₀ ∈ (ℂ ∙ u₀)ᗮ ∧
      Z = rankOne ℂ (Z u₀) u₀ + rankOne ℂ v₀ ((Z†) v₀) := by
  have hv_in : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have hu_in : ⟪u₀, u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
  have heq : (rankOne ℂ v₀ u₀) ∘L (rankOne ℂ v₀ u₀)† ∘L Z +
      Z ∘L (rankOne ℂ v₀ u₀)† ∘L (rankOne ℂ v₀ u₀) = Z := by
    simpa [jtriple, smul_smul] using congrArg ((2 : ℂ) • ·) hZ
  have happ : ∀ z : K, ⟪(Z†) v₀, z⟫_ℂ • v₀ + ⟪u₀, z⟫_ℂ • Z u₀ = Z z := fun z ↦ by
    have hz := DFunLike.congr_fun heq z
    simp only [add_apply, ContinuousLinearMap.comp_apply, adjoint_rankOne, rankOne_apply,
      hv_in, hu_in, map_smul, smul_smul, mul_one] at hz
    rwa [← Z.adjoint_inner_left z v₀] at hz
  have hZu₀_orth : ⟪v₀, Z u₀⟫_ℂ = 0 := by
    have h0 := congrArg (⟪v₀, ·⟫_ℂ) (happ u₀)
    rw [inner_add_right, inner_smul_right, inner_smul_right, hv_in, hu_in, mul_one, one_mul,
      Z.adjoint_inner_left u₀ v₀] at h0
    linear_combination h0
  have hZadj_orth : ⟪u₀, (Z†) v₀⟫_ℂ = 0 := by
    rw [← inner_eq_zero_symm, Z.adjoint_inner_left u₀ v₀]; exact hZu₀_orth
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hZu₀_orth,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hZadj_orth,
    ContinuousLinearMap.ext fun z ↦ ?_⟩
  simp only [add_apply, rankOne_apply]
  rw [add_comm]; exact (happ z).symm

private lemma col_or_row_of_peirceHalf_minimal {v₀ : H} {u₀ : K} (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1)
    {R : K →L[ℂ] H} (hmin : IsMinimalTripotent R) (hR : R ∈ peirceHalf (rankOne ℂ v₀ u₀)) :
    R ∈ colSpace v₀ u₀ ∨ R ∈ rowSpace v₀ u₀ := by
  obtain ⟨hvc, hur, hdecomp⟩ := peirceHalf_decomp hv₀ hu₀ hR
  obtain ⟨v, u, hv, _, rfl⟩ := isMinimalTripotent_iff.mp hmin
  rcases eq_or_ne (((rankOne ℂ v u)†) v₀) 0 with hur0 | hur_ne
  · left; refine ⟨(rankOne ℂ v u) u₀, hvc, ?_⟩
    rw [hur0, map_zero, add_zero] at hdecomp; exact hdecomp
  · right; refine ⟨((rankOne ℂ v u)†) v₀, hur, ?_⟩
    set ur := ((rankOne ℂ v u)†) v₀
    have hur_orth : ⟪u₀, ur⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hur
    have heval := DFunLike.congr_fun hdecomp ur
    simp only [add_apply, rankOne_apply, hur_orth, zero_smul, zero_add] at heval
    have hu_ur_ne : ⟪u, ur⟫_ℂ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at heval
      have hv0_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀
      have hur_eq0 : ⟪ur, ur⟫_ℂ = 0 := (smul_eq_zero.mp heval.symm).resolve_right hv0_ne
      exact hur_ne (inner_self_eq_zero.mp hur_eq0)
    have hv_span : v = ((⟪u, ur⟫_ℂ : ℂ)⁻¹ * ⟪ur, ur⟫_ℂ) • v₀ := by
      let c : ℂ := ⟪u, ur⟫_ℂ
      have hc : c ≠ 0 := hu_ur_ne
      have h1 : c⁻¹ • (c • v) = c⁻¹ • (⟪ur, ur⟫_ℂ • v₀) := congrArg (c⁻¹ • ·) heval
      rw [inv_smul_smul₀ hc, smul_smul] at h1
      exact h1
    have hvc_zero : (rankOne ℂ v u) u₀ = 0 := by
      have h1 : ⟪v₀, (rankOne ℂ v u) u₀⟫_ℂ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvc
      rw [rankOne_apply, hv_span, smul_smul, inner_smul_right] at h1
      have hv0_in : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
      rw [hv0_in, mul_one] at h1
      rw [rankOne_apply, hv_span, smul_smul, h1, zero_smul]
    rw [hvc_zero, map_zero, zero_apply, zero_add] at hdecomp; exact hdecomp

private lemma col_row_peirce_props {v₀ : H} {u₀ : K} (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1) :
    (colSpace v₀ u₀ ⊆ peirceHalf (rankOne ℂ v₀ u₀)) ∧
    (rowSpace v₀ u₀ ⊆ peirceHalf (rankOne ℂ v₀ u₀)) ∧
    (∀ Z, Z ∈ colSpace v₀ u₀ → Z ∈ rowSpace v₀ u₀ → Z = 0) ∧
    (∀ X₁ ∈ colSpace v₀ u₀, ∀ X₂ ∈ colSpace v₀ u₀, jtriple X₁ (rankOne ℂ v₀ u₀) X₂ = 0) ∧
    (∀ X₁ ∈ rowSpace v₀ u₀, ∀ X₂ ∈ rowSpace v₀ u₀, jtriple X₁ (rankOne ℂ v₀ u₀) X₂ = 0) ∧
    (∀ v ∈ (ℂ ∙ v₀)ᗮ, ∀ u ∈ (ℂ ∙ u₀)ᗮ,
      (2 : ℂ) • jtriple (rankOne ℂ v u₀) (rankOne ℂ v₀ u₀) (rankOne ℂ v₀ u) =
        rankOne ℂ v u) := by
  have hv_in : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have hu_in : ⟪u₀, u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
  have hcomp_rankOne : ∀ (y₁ y₂ : H) (x₁ x₂ : K) (v : H) (u : K),
      rankOne ℂ y₁ x₁ ∘L rankOne ℂ u v ∘L rankOne ℂ y₂ x₂ =
        ⟪v, y₂⟫_ℂ • ⟪x₁, u⟫_ℂ • rankOne ℂ y₁ x₂ := fun y₁ y₂ x₁ x₂ v u ↦ by
    ext z; simp only [ContinuousLinearMap.comp_apply, rankOne_apply]
    rw [inner_smul_right, inner_smul_right, smul_apply, smul_apply, rankOne_apply]
    simp only [smul_smul]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hvo : ⟪v₀, v⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    change jtriple _ _ _ = _
    dsimp only [jtriple]
    have h1 : rankOne ℂ v₀ u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v u₀ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, hvo, zero_smul]
    have h2 : rankOne ℂ v u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u₀ = rankOne ℂ v u₀ := by
      rw [adjoint_rankOne, hcomp_rankOne, hu_in, hv_in, one_smul, one_smul]
    rw [h1, h2, zero_add]
  · rintro _ ⟨u, hu, rfl⟩
    have huo : ⟪u₀, u⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
    change jtriple _ _ _ = _
    dsimp only [jtriple]
    have h1 : rankOne ℂ v₀ u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u = rankOne ℂ v₀ u := by
      rw [adjoint_rankOne, hcomp_rankOne, hu_in, hv_in, one_smul, one_smul]
    have h2 : rankOne ℂ v₀ u ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u₀ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, inner_eq_zero_symm.mpr huo, zero_smul, smul_zero]
    rw [h1, h2, add_zero]
  · rintro Z ⟨v, hv, hZc⟩ ⟨u, _, hZr⟩
    have hvo : ⟪v₀, v⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    have hev : v = ⟪u, u₀⟫_ℂ • v₀ := by
      have h1 := DFunLike.congr_fun (hZc.symm.trans hZr) u₀
      simpa [rankOne_apply, inner_self_eq_norm_sq_to_K, hu₀] using h1
    rw [hev, inner_smul_right, hv_in, mul_one] at hvo
    rw [hZc, hev, hvo, zero_smul, map_zero, zero_apply]
  · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
    have hv₁o : ⟪v₀, v₁⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv₁
    have hv₂o : ⟪v₀, v₂⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv₂
    dsimp only [jtriple]
    have h1 : rankOne ℂ v₁ u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₂ u₀ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, hv₂o, zero_smul]
    have h2 : rankOne ℂ v₂ u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₁ u₀ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, hv₁o, zero_smul]
    rw [h1, h2, add_zero, smul_zero]
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    have hu₁o : ⟪u₀, u₁⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu₁
    have hu₂o : ⟪u₀, u₂⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu₂
    dsimp only [jtriple]
    have h1 : rankOne ℂ v₀ u₁ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u₂ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, inner_eq_zero_symm.mpr hu₁o, zero_smul, smul_zero]
    have h2 : rankOne ℂ v₀ u₂ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u₁ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, inner_eq_zero_symm.mpr hu₂o, zero_smul, smul_zero]
    rw [h1, h2, add_zero, smul_zero]
  · intro v hv u hu
    have hvo : ⟪v₀, v⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    have huo : ⟪u₀, u⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
    dsimp only [jtriple]
    have h1 : rankOne ℂ v u₀ ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v₀ u = rankOne ℂ v u := by
      rw [adjoint_rankOne, hcomp_rankOne, hu_in, hv_in, one_smul, one_smul]
    have h2 : rankOne ℂ v₀ u ∘L (rankOne ℂ v₀ u₀)† ∘L rankOne ℂ v u₀ = 0 := by
      rw [adjoint_rankOne, hcomp_rankOne, inner_eq_zero_symm.mpr huo, zero_smul, smul_zero]
    rw [h1, h2, add_zero, smul_smul]; norm_num

private lemma image_col_row_dichotomy
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    (htriple : ∀ X B : K →L[ℂ] H, L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X)
    {f₀ v₀ : H} {e₀ u₀ : K} (hf₀ : ‖f₀‖ = 1) (he₀ : ‖e₀‖ = 1)
    (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1)
    (hLP : L (rankOne ℂ f₀ e₀) = rankOne ℂ v₀ u₀) :
    (L '' colSpace f₀ e₀ = colSpace v₀ u₀ ∧ L '' rowSpace f₀ e₀ = rowSpace v₀ u₀) ∨
      (L '' colSpace f₀ e₀ = rowSpace v₀ u₀ ∧ L '' rowSpace f₀ e₀ = colSpace v₀ u₀) := by
  let P := rankOne ℂ f₀ e₀
  let Q := rankOne ℂ v₀ u₀
  obtain ⟨hCP, hRP, _, hccP, hrrP, hcrP⟩ := col_row_peirce_props hf₀ he₀
  obtain ⟨hCQ, hRQ, hintQ, hccQ, hrrQ, hcrQ⟩ := col_row_peirce_props hv₀ hu₀
  have hjL := map_jtriple_of_preserves_triple L htriple
  have hmem_union_C : ∀ X ∈ colSpace f₀ e₀, L X ∈ colSpace v₀ u₀ ∨ L X ∈ rowSpace v₀ u₀ := by
    rintro _ ⟨v, hv, rfl⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · left; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let v₁ : H := ((‖v‖ : ℂ)⁻¹) • v
      have hv₁_norm : ‖v₁‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hminQ := map_isMinimalTripotent L htriple
        (isMinimalTripotent_iff.mpr ⟨v₁, e₀, hv₁_norm, he₀, rfl⟩)
      have hRQ_half : L (rankOne ℂ v₁ e₀) ∈ peirceHalf Q := by
        change jtriple Q Q _ = _
        have hp := hCP ⟨v₁, Submodule.smul_mem _ _ hv, rfl⟩
        change jtriple P P (rankOne ℂ v₁ e₀) = (1 / 2 : ℂ) • rankOne ℂ v₁ e₀ at hp
        have hLP' : L P = Q := hLP
        rw [← hLP', ← hjL, hp, map_smul]
      have hscale : L (rankOne ℂ v e₀) = (‖v‖ : ℂ) • L (rankOne ℂ v₁ e₀) := by
        rw [← map_smul]; congr 1
        have h1 : v = (‖v‖ : ℂ) • v₁ :=
          (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne') v).symm
        conv_lhs => rw [h1, map_smul, smul_apply]
      rcases col_or_row_of_peirceHalf_minimal hv₀ hu₀ hminQ hRQ_half with
        ⟨w, hw, hwR⟩ | ⟨w, hw, hwR⟩
      · left; exact ⟨(‖v‖ : ℂ) • w, Submodule.smul_mem _ _ hw,
          by rw [hscale, hwR, map_smul]; rfl⟩
      · right; refine ⟨(‖v‖ : ℂ) • w, Submodule.smul_mem _ _ hw, ?_⟩
        rw [hscale, hwR, map_smulₛₗ, Complex.conj_ofReal]
  have hmem_union_R : ∀ X ∈ rowSpace f₀ e₀, L X ∈ colSpace v₀ u₀ ∨ L X ∈ rowSpace v₀ u₀ := by
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · right; exact ⟨0, Submodule.zero_mem _, by simp⟩
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u₁ : K := ((‖u‖ : ℂ)⁻¹) • u
      have hu₁_norm : ‖u₁‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hminQ := map_isMinimalTripotent L htriple
        (isMinimalTripotent_iff.mpr ⟨f₀, u₁, hf₀, hu₁_norm, rfl⟩)
      have hRQ_half : L (rankOne ℂ f₀ u₁) ∈ peirceHalf Q := by
        change jtriple Q Q _ = _
        have hp := hRP ⟨u₁, Submodule.smul_mem _ _ hu, rfl⟩
        change jtriple P P (rankOne ℂ f₀ u₁) = (1 / 2 : ℂ) • rankOne ℂ f₀ u₁ at hp
        have hLP' : L P = Q := hLP
        rw [← hLP', ← hjL, hp, map_smul]
      have hscale : L (rankOne ℂ f₀ u) = (‖u‖ : ℂ) • L (rankOne ℂ f₀ u₁) := by
        rw [← map_smul]; congr 1
        have h1 : u = (‖u‖ : ℂ) • u₁ :=
          (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne') u).symm
        conv_lhs => rw [h1, map_smulₛₗ, Complex.conj_ofReal]
      rcases col_or_row_of_peirceHalf_minimal hv₀ hu₀ hminQ hRQ_half with
        ⟨w, hw, hwR⟩ | ⟨w, hw, hwR⟩
      · left; exact ⟨(‖u‖ : ℂ) • w, Submodule.smul_mem _ _ hw,
          by rw [hscale, hwR, map_smul]; rfl⟩
      · right; refine ⟨(‖u‖ : ℂ) • w, Submodule.smul_mem _ _ hw, ?_⟩
        rw [hscale, hwR, map_smulₛₗ, Complex.conj_ofReal]
  have hno_mix : ∀ {Y₁ Y₂}, Y₁ ∈ colSpace v₀ u₀ → Y₁ ≠ 0 → Y₂ ∈ rowSpace v₀ u₀ → Y₂ ≠ 0 →
      jtriple Y₁ Q Y₂ ≠ 0 := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ hne₁ ⟨w₂, hw₂, rfl⟩ hne₂ hj0
    have hw₁0 : w₁ ≠ 0 := fun h ↦ hne₁ (by simp [h])
    have hw₂0 : w₂ ≠ 0 := fun h ↦ hne₂ (by simp [h])
    have hprod := hcrQ w₁ hw₁ w₂ hw₂; rw [hj0, smul_zero] at hprod
    have hn := congrArg norm hprod.symm
    simp [norm_pos_iff.mpr hw₁0 |>.ne', norm_pos_iff.mpr hw₂0 |>.ne'] at hn
  have hsub_C : L '' colSpace f₀ e₀ ⊆ colSpace v₀ u₀ ∨
      L '' colSpace f₀ e₀ ⊆ rowSpace v₀ u₀ := by
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨hC1, hC2⟩ := hnot
    rw [Set.not_subset] at hC1 hC2
    obtain ⟨_, ⟨X₁, hX₁, rfl⟩, hnotC⟩ := hC1
    obtain ⟨_, ⟨X₂, hX₂, rfl⟩, hnotR⟩ := hC2
    have h10 : L X₁ ≠ 0 := fun h0 ↦
      hnotC (h0 ▸ ⟨0, Submodule.zero_mem _, by simp⟩)
    have h20 : L X₂ ≠ 0 := fun h0 ↦
      hnotR (h0 ▸ ⟨0, Submodule.zero_mem _, by simp⟩)
    exact hno_mix ((hmem_union_C X₂ hX₂).resolve_right hnotR) h20
      ((hmem_union_C X₁ hX₁).resolve_left hnotC) h10
      (by
        have hLP' : L P = Q := hLP
        rw [← hLP', ← hjL, hccP X₂ hX₂ X₁ hX₁, map_zero])
  have hsub_R : L '' rowSpace f₀ e₀ ⊆ colSpace v₀ u₀ ∨
      L '' rowSpace f₀ e₀ ⊆ rowSpace v₀ u₀ := by
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨hR1, hR2⟩ := hnot
    rw [Set.not_subset] at hR1 hR2
    obtain ⟨_, ⟨X₁, hX₁, rfl⟩, hnotC⟩ := hR1
    obtain ⟨_, ⟨X₂, hX₂, rfl⟩, hnotR⟩ := hR2
    have h10 : L X₁ ≠ 0 := fun h0 ↦
      hnotC (h0 ▸ ⟨0, Submodule.zero_mem _, by simp⟩)
    have h20 : L X₂ ≠ 0 := fun h0 ↦
      hnotR (h0 ▸ ⟨0, Submodule.zero_mem _, by simp⟩)
    exact hno_mix ((hmem_union_R X₂ hX₂).resolve_right hnotR) h20
      ((hmem_union_R X₁ hX₁).resolve_left hnotC) h10
      (by
        have hLP' : L P = Q := hLP
        rw [← hLP', ← hjL, hrrP X₂ hX₂ X₁ hX₁, map_zero])
  have hsurj_peirce : ∀ Y ∈ peirceHalf Q, ∃ Xc ∈ colSpace f₀ e₀, ∃ Xr ∈ rowSpace f₀ e₀,
      Y = L Xc + L Xr := fun Y hY ↦ by
    have hX : L.symm Y ∈ peirceHalf P := by
      change jtriple P P (L.symm Y) = _; apply L.injective
      rw [hjL, hLP, L.apply_symm_apply, map_smul, L.apply_symm_apply]; exact hY
    obtain ⟨hXc, hXr, hsum⟩ := peirceHalf_decomp hf₀ he₀ hX
    exact ⟨rankOne ℂ ((L.symm Y) e₀) e₀, ⟨_, hXc, rfl⟩,
      rankOne ℂ f₀ (((L.symm Y)†) f₀), ⟨_, hXr, rfl⟩,
      by rw [← map_add, ← hsum, L.apply_symm_apply]⟩
  have heq_of_sub : ∀ {A B : Set (K →L[ℂ] H)},
      (∀ Z, Z ∈ A → Z ∈ B → Z = 0) → L '' colSpace f₀ e₀ ⊆ A → L '' rowSpace f₀ e₀ ⊆ B →
      A ⊆ peirceHalf Q → B ⊆ peirceHalf Q →
      (∀ x y, x ∈ A → y ∈ A → x - y ∈ A) → (∀ x y, x ∈ B → y ∈ B → x - y ∈ B) →
      L '' colSpace f₀ e₀ = A ∧ L '' rowSpace f₀ e₀ = B := by
    intro A B hint hCA hRB hAP hBP hsubA hsubB
    refine ⟨Subset.antisymm hCA fun Y hYA ↦ ?_, Subset.antisymm hRB fun Y hYB ↦ ?_⟩
    · obtain ⟨Xc, hXc, Xr, hXr, hsum⟩ := hsurj_peirce Y (hAP hYA)
      have h0 : L Xr = 0 := hint (L Xr)
        (by
          have h := hsubA Y (L Xc) hYA (hCA ⟨Xc, hXc, rfl⟩)
          rwa [hsum, add_sub_cancel_left] at h)
        (hRB ⟨Xr, hXr, rfl⟩)
      rw [h0, add_zero] at hsum; exact ⟨Xc, hXc, hsum.symm⟩
    · obtain ⟨Xc, hXc, Xr, hXr, hsum⟩ := hsurj_peirce Y (hBP hYB)
      have h0 : L Xc = 0 := hint (L Xc) (hCA ⟨Xc, hXc, rfl⟩)
        (by
          have h := hsubB Y (L Xr) hYB (hRB ⟨Xr, hXr, rfl⟩)
          rwa [hsum, add_sub_cancel_right] at h)
      rw [h0, zero_add] at hsum; exact ⟨Xr, hXr, hsum.symm⟩
  have h0C : (0 : K →L[ℂ] H) ∈ colSpace v₀ u₀ := ⟨0, Submodule.zero_mem _, by simp⟩
  have h0R : (0 : K →L[ℂ] H) ∈ rowSpace v₀ u₀ := ⟨0, Submodule.zero_mem _, by simp⟩
  have hsubC : ∀ x y, x ∈ colSpace v₀ u₀ → y ∈ colSpace v₀ u₀ → x - y ∈ colSpace v₀ u₀ := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    refine ⟨w₁ - w₂, Submodule.sub_mem _ hw₁ hw₂, ?_⟩
    ext z; simp only [sub_apply, rankOne_apply]; rw [smul_sub]
  have hsubR : ∀ x y, x ∈ rowSpace v₀ u₀ → y ∈ rowSpace v₀ u₀ → x - y ∈ rowSpace v₀ u₀ := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    refine ⟨w₁ - w₂, Submodule.sub_mem _ hw₁ hw₂, ?_⟩
    ext z; simp only [sub_apply, rankOne_apply, inner_sub_left, sub_smul]
  have hno_both_P : ¬ ((∃ X₁ ∈ colSpace f₀ e₀, X₁ ≠ 0) ∧ (∃ X₂ ∈ rowSpace f₀ e₀, X₂ ≠ 0)) →
      (∀ X ∈ colSpace f₀ e₀, X = 0) ∨ (∀ X ∈ rowSpace f₀ e₀, X = 0) := fun hnot ↦ by
    rw [not_and_or] at hnot; push Not at hnot; exact hnot
  rcases hsub_C with hCC | hCR <;> rcases hsub_R with hRC | hRR
  · have hboth_false : ¬ ((∃ X₁ ∈ colSpace f₀ e₀, X₁ ≠ 0) ∧ (∃ X₂ ∈ rowSpace f₀ e₀, X₂ ≠ 0)) := by
      rintro ⟨⟨_, ⟨v, hv, rfl⟩, hne₁⟩, ⟨_, ⟨u, hu, rfl⟩, hne₂⟩⟩
      have hv0 : v ≠ 0 := fun h ↦ hne₁ (by simp [h])
      have hu0 : u ≠ 0 := fun h ↦ hne₂ (by simp [h])
      have hj_ne : jtriple (rankOne ℂ v e₀) P (rankOne ℂ f₀ u) ≠ 0 := fun hj0 ↦ by
        have hp := hcrP v hv u hu; rw [hj0, smul_zero] at hp
        have hn := congrArg norm hp.symm
        simp [norm_pos_iff.mpr hv0 |>.ne', norm_pos_iff.mpr hu0 |>.ne'] at hn
      exact hj_ne (L.injective (by
        rw [hjL, hLP, hccQ _ (hCC ⟨_, ⟨v, hv, rfl⟩, rfl⟩) _ (hRC ⟨_, ⟨u, hu, rfl⟩, rfl⟩),
          map_zero]))
    rcases hno_both_P hboth_false with hC0 | hR0
    · right; exact heq_of_sub (fun Z h1 h2 ↦ hintQ Z h2 h1)
        (by rintro _ ⟨X, hX, rfl⟩; rw [hC0 X hX, map_zero]; exact h0R) hRC hRQ hCQ hsubR hsubC
    · left; exact heq_of_sub hintQ hCC
        (by rintro _ ⟨X, hX, rfl⟩; rw [hR0 X hX, map_zero]; exact h0R) hCQ hRQ hsubC hsubR
  · left; exact heq_of_sub hintQ hCC hRR hCQ hRQ hsubC hsubR
  · right; exact heq_of_sub (fun Z h1 h2 ↦ hintQ Z h2 h1) hCR hRC hRQ hCQ hsubR hsubC
  · have hboth_false : ¬ ((∃ X₁ ∈ colSpace f₀ e₀, X₁ ≠ 0) ∧ (∃ X₂ ∈ rowSpace f₀ e₀, X₂ ≠ 0)) := by
      rintro ⟨⟨_, ⟨v, hv, rfl⟩, hne₁⟩, ⟨_, ⟨u, hu, rfl⟩, hne₂⟩⟩
      have hv0 : v ≠ 0 := fun h ↦ hne₁ (by simp [h])
      have hu0 : u ≠ 0 := fun h ↦ hne₂ (by simp [h])
      have hj_ne : jtriple (rankOne ℂ v e₀) P (rankOne ℂ f₀ u) ≠ 0 := fun hj0 ↦ by
        have hp := hcrP v hv u hu; rw [hj0, smul_zero] at hp
        have hn := congrArg norm hp.symm
        simp [norm_pos_iff.mpr hv0 |>.ne', norm_pos_iff.mpr hu0 |>.ne'] at hn
      exact hj_ne (L.injective (by
        rw [hjL, hLP, hrrQ _ (hCR ⟨_, ⟨v, hv, rfl⟩, rfl⟩) _ (hRR ⟨_, ⟨u, hu, rfl⟩, rfl⟩),
          map_zero]))
    rcases hno_both_P hboth_false with hC0 | hR0
    · left; exact heq_of_sub hintQ
        (by rintro _ ⟨X, hX, rfl⟩; rw [hC0 X hX, map_zero]; exact h0C) hRR hCQ hRQ hsubC hsubR
    · right; exact heq_of_sub (fun Z h1 h2 ↦ hintQ Z h2 h1) hCR
        (by rintro _ ⟨X, hX, rfl⟩; rw [hR0 X hX, map_zero]; exact h0C) hRQ hCQ hsubR hsubC

private def extendHilbertBasisOption {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {e₀ : E} (he₀ : ‖e₀‖ = 1) {ι : Type*} (b : HilbertBasis ι ℂ (ℂ ∙ e₀)ᗮ) :
    HilbertBasis (Option ι) ℂ E :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun o ↦ Option.elim o e₀ fun i ↦ (b i : E))
    (by
      classical
      rw [orthonormal_iff_ite]; rintro (_ | i) (_ | j)
      · simp [inner_self_eq_norm_sq_to_K, he₀]
      · simp [Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).2]
      · simp [inner_eq_zero_symm.mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2)]
      · simpa [Option.some.injEq] using orthonormal_iff_ite.mp b.orthonormal i j)
    (by
      rw [Submodule.eq_bot_iff]; intro y hy
      have hy_e₀ : ⟪e₀, y⟫_ℂ = 0 := hy e₀ (Submodule.subset_span ⟨none, rfl⟩)
      let y' : (ℂ ∙ e₀)ᗮ := ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy_e₀⟩
      have hrepr : b.repr y' = 0 := by
        ext i; rw [lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
        exact hy (b i : E) (Submodule.subset_span ⟨some i, rfl⟩)
      exact congrArg Subtype.val (b.repr.injective (hrepr.trans (map_zero _).symm)))

private lemma not_swap_of_hasDifferentHilbertDim
    (hdim : HasDifferentHilbertDim H K)
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    {f₀ v₀ : H} {e₀ u₀ : K} (hf₀ : ‖f₀‖ = 1) (he₀ : ‖e₀‖ = 1)
    (hv₀ : ‖v₀‖ = 1) (hu₀ : ‖u₀‖ = 1) :
    L '' colSpace f₀ e₀ ≠ rowSpace v₀ u₀ := by
  intro hswap
  have hv_in : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have hmem : ∀ y : (ℂ ∙ f₀)ᗮ, ((L (rankOne ℂ (y : H) e₀))†) v₀ ∈ (ℂ ∙ u₀)ᗮ ∧
      L (rankOne ℂ (y : H) e₀) = rankOne ℂ v₀ (((L (rankOne ℂ (y : H) e₀))†) v₀) := fun y ↦ by
    obtain ⟨u, hu, hu_eq⟩ := (hswap ▸ ⟨rankOne ℂ (y : H) e₀, ⟨y, y.2, rfl⟩, rfl⟩ :
      L (rankOne ℂ (y : H) e₀) ∈ rowSpace v₀ u₀)
    have hadj : ((L (rankOne ℂ (y : H) e₀))†) v₀ = u := by
      rw [hu_eq, adjoint_rankOne, rankOne_apply, hv_in, one_smul]
    exact ⟨hadj ▸ hu, hadj.symm ▸ hu_eq⟩
  let φ : (ℂ ∙ f₀)ᗮ →ₗᵢ⋆[ℂ] (ℂ ∙ u₀)ᗮ :=
    { toFun := fun y ↦ ⟨((L (rankOne ℂ (y : H) e₀))†) v₀, (hmem y).1⟩
      map_add' := fun y₁ y₂ ↦ by ext; simp
      map_smul' := fun c y ↦ by
        ext
        change ((L (rankOne ℂ (c • (y : H)) e₀))†) v₀ =
          starRingEnd ℂ c • ((L (rankOne ℂ (y : H) e₀))†) v₀
        rw [map_smul (rankOne ℂ), smul_apply, map_smul, map_smulₛₗ, smul_apply]
      norm_map' := fun y ↦ by
        have heq := congrArg norm (hmem y).2
        rw [L.norm_map, norm_rankOne, norm_rankOne, he₀, hv₀, mul_one, one_mul] at heq
        exact heq.symm }
  have hφ_surj : Surjective φ := fun u ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hLy⟩ := (hswap.symm ▸ ⟨u, u.2, rfl⟩ :
      rankOne ℂ v₀ (u : K) ∈ L '' colSpace f₀ e₀)
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change ((L (rankOne ℂ y e₀))†) v₀ = (u : K)
    rw [hLy, adjoint_rankOne, rankOne_apply, hv_in, one_smul]
  let Φ : (ℂ ∙ f₀)ᗮ ≃ₗᵢ⋆[ℂ] (ℂ ∙ u₀)ᗮ := LinearIsometryEquiv.ofSurjective φ hφ_surj
  have hΦ_inner : ∀ x y : (ℂ ∙ f₀)ᗮ, ⟪Φ x, Φ y⟫_ℂ = star ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [inner_eq_sum_norm_sq_div_four (Φ x) (Φ y), inner_eq_sum_norm_sq_div_four x y]
    have h1 : ‖Φ x + Φ y‖ = ‖x + y‖ := by rw [← map_add, Φ.norm_map]
    have h2 : ‖Φ x - Φ y‖ = ‖x - y‖ := by rw [← map_sub, Φ.norm_map]
    have h3 : ‖Φ x - (RCLike.I : ℂ) • Φ y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
      have hs : (RCLike.I : ℂ) • Φ y = -Φ ((RCLike.I : ℂ) • y) := by
        rw [Φ.map_smulₛₗ]; simp only [RCLike.I_to_complex, Complex.conj_I, neg_smul, neg_neg]
      rw [hs, sub_neg_eq_add, ← map_add, Φ.norm_map]
    have h4 : ‖Φ x + (RCLike.I : ℂ) • Φ y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
      have hs : (RCLike.I : ℂ) • Φ y = -Φ ((RCLike.I : ℂ) • y) := by
        rw [Φ.map_smulₛₗ]; simp only [RCLike.I_to_complex, Complex.conj_I, neg_smul, neg_neg]
      rw [hs, ← sub_eq_add_neg, ← map_sub, Φ.norm_map]
    rw [h1, h2, h3, h4]
    apply Complex.ext
    · simp [RCLike.I_to_complex]
    · simp [RCLike.I_to_complex]
  obtain ⟨w, b₁, _⟩ := exists_hilbertBasis ℂ (ℂ ∙ f₀)ᗮ
  let b₂ : HilbertBasis w ℂ (ℂ ∙ u₀)ᗮ := HilbertBasis.mkOfOrthogonalEqBot (v := Φ ∘ b₁)
    (by
      classical
      rw [orthonormal_iff_ite]; intro i j
      rw [Function.comp_apply, Function.comp_apply, hΦ_inner,
        orthonormal_iff_ite.mp b₁.orthonormal i j]
      split_ifs <;> simp)
    (by
      rw [Submodule.eq_bot_iff]; intro z hz
      let x := Φ.symm z
      have hx_eq : Φ x = z := Φ.apply_symm_apply z
      have hrepr : b₁.repr x = 0 := by
        ext i; rw [lp.coeFn_zero, Pi.zero_apply, b₁.repr_apply_apply]
        have h0 : ⟪Φ (b₁ i), Φ x⟫_ℂ = 0 := by
          rw [hx_eq]; exact hz (Φ (b₁ i)) (Submodule.subset_span ⟨i, rfl⟩)
        rw [hΦ_inner, star_eq_zero] at h0; exact h0
      rw [← hx_eq, b₁.repr.injective (hrepr.trans (map_zero _).symm), map_zero])
  exact (hasDifferentHilbertDim_iff_isEmpty.mp hdim).false
    ((extendHilbertBasisOption hf₀ b₁).repr.trans (extendHilbertBasisOption hu₀ b₂).repr.symm)

/-- When complex Hilbert spaces `H` and `K` have different Hilbert dimensions, every surjective
`ℂ`-linear isometry `L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)` preserving the Jordan triple product
`X ∘L B† ∘L X` has the form `L A = U ∘L A ∘L V` for unitary operators `U ∈ unitary (H →L[ℂ] H)`
and `V ∈ unitary (K →L[ℂ] K)`. -/
theorem exists_unitary_comp_of_preserves_triple
    (hdim : HasDifferentHilbertDim H K)
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    (htriple : ∀ X B : K →L[ℂ] H, L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X) :
    ∃ U ∈ unitary (H →L[ℂ] H), ∃ V ∈ unitary (K →L[ℂ] K),
      ∀ A : K →L[ℂ] H, L A = U ∘L A ∘L V := by
  by_cases hsubH : Subsingleton H
  · refine ⟨.id ℂ H, id_mem_unitary, .id ℂ K, id_mem_unitary, fun A ↦ ?_⟩
    ext x; exact Subsingleton.elim _ _
  by_cases hsubK : Subsingleton K
  · refine ⟨.id ℂ H, id_mem_unitary, .id ℂ K, id_mem_unitary, fun A ↦ ?_⟩
    ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]
  have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsubH
  have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsubK
  obtain ⟨f₁, hf₁⟩ := exists_ne (0 : H)
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : K)
  let f₀ : H := ((‖f₁‖ : ℂ)⁻¹) • f₁
  let e₀ : K := ((‖e₁‖ : ℂ)⁻¹) • e₁
  have hf₀ : ‖f₀‖ = 1 := by
    have hp : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  have he₀ : ‖e₀‖ = 1 := by
    have hp : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  let P := rankOne ℂ f₀ e₀
  obtain ⟨v₀, u₀, hv₀, hu₀, hLP⟩ := isMinimalTripotent_iff.mp
    (map_isMinimalTripotent L htriple (isMinimalTripotent_iff.mpr ⟨f₀, e₀, hf₀, he₀, rfl⟩))
  have hnswap := (image_col_row_dichotomy L htriple hf₀ he₀ hv₀ hu₀ hLP).resolve_right fun hsw ↦
    not_swap_of_hasDifferentHilbertDim hdim L hf₀ he₀ hv₀ hu₀ hsw.1
  have hv_in : ⟪v₀, v₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hv₀]
  have hu_in : ⟪u₀, u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
  have hf_in : ⟪f₀, f₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hf₀]
  have he_in : ⟪e₀, e₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he₀]
  let U_fun : H → H := fun y ↦ (L (rankOne ℂ y e₀)) u₀
  have hL_col : ∀ y : H, L (rankOne ℂ y e₀) = rankOne ℂ (U_fun y) u₀ := fun y ↦ by
    let y_orth : H := y - ⟪f₀, y⟫_ℂ • f₀
    have hy_mem : y_orth ∈ (ℂ ∙ f₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hf_in, mul_one, sub_self]
    obtain ⟨v', _, hv'⟩ := (hnswap.1 ▸ ⟨rankOne ℂ y_orth e₀, ⟨y_orth, hy_mem, rfl⟩, rfl⟩ :
      L (rankOne ℂ y_orth e₀) ∈ colSpace v₀ u₀)
    have hsplit : y = ⟪f₀, y⟫_ℂ • f₀ + y_orth := by simp [y_orth]
    have hLy : L (rankOne ℂ y e₀) = rankOne ℂ (⟪f₀, y⟫_ℂ • v₀ + v') u₀ := by
      conv_lhs =>
        rw [hsplit, map_add (rankOne ℂ), add_apply, map_smul (rankOne ℂ), smul_apply, map_add,
          map_smul, hLP, hv']
      rw [map_add (rankOne ℂ), add_apply, map_smul (rankOne ℂ), smul_apply]
    have hUy : U_fun y = ⟪f₀, y⟫_ℂ • v₀ + v' := by
      dsimp only [U_fun]; rw [hLy, rankOne_apply, hu_in, one_smul]
    rw [hLy, hUy]
  let U_li : H →ₗᵢ[ℂ] H :=
    { toFun := U_fun
      map_add' := fun y₁ y₂ ↦ by simp [U_fun]
      map_smul' := fun c y ↦ by simp [U_fun]
      norm_map' := fun y ↦ by
        have hn := congrArg norm (hL_col y)
        rw [L.norm_map, norm_rankOne, norm_rankOne, he₀, hu₀, mul_one, mul_one] at hn
        exact hn.symm }
  have hU_surj : Surjective U_li := fun w ↦ by
    let w_orth : H := w - ⟪v₀, w⟫_ℂ • v₀
    have hw_mem : w_orth ∈ (ℂ ∙ v₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hv_in, mul_one, sub_self]
    obtain ⟨_, ⟨y', _, rfl⟩, hLy'⟩ := (hnswap.1.symm ▸ ⟨w_orth, hw_mem, rfl⟩ :
      rankOne ℂ w_orth u₀ ∈ L '' colSpace f₀ e₀)
    refine ⟨⟪v₀, w⟫_ℂ • f₀ + y', ?_⟩
    change U_fun (⟪v₀, w⟫_ℂ • f₀ + y') = w; dsimp only [U_fun]
    rw [map_add (rankOne ℂ), add_apply, map_smul (rankOne ℂ), smul_apply, map_add, map_smul, hLP,
      hLy', add_apply, smul_apply, rankOne_apply, rankOne_apply, hu_in, one_smul, one_smul]
    simp [w_orth]
  let U_eq : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective U_li hU_surj
  let W_fun : K → K := fun x ↦ ((L (rankOne ℂ f₀ x))†) v₀
  have hL_row : ∀ x : K, L (rankOne ℂ f₀ x) = rankOne ℂ v₀ (W_fun x) := fun x ↦ by
    let x_orth : K := x - ⟪e₀, x⟫_ℂ • e₀
    have hx_mem : x_orth ∈ (ℂ ∙ e₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        he_in, mul_one, sub_self]
    obtain ⟨u', _, hu'⟩ := (hnswap.2 ▸ ⟨rankOne ℂ f₀ x_orth, ⟨x_orth, hx_mem, rfl⟩, rfl⟩ :
      L (rankOne ℂ f₀ x_orth) ∈ rowSpace v₀ u₀)
    have hsplit : x = ⟪e₀, x⟫_ℂ • e₀ + x_orth := by simp [x_orth]
    have hLx : L (rankOne ℂ f₀ x) = rankOne ℂ v₀ (⟪e₀, x⟫_ℂ • u₀ + u') := by
      conv_lhs =>
        rw [hsplit, map_add (rankOne ℂ f₀), map_smulₛₗ (rankOne ℂ f₀), map_add, map_smul,
          hLP, hu']
      rw [map_add (rankOne ℂ v₀), map_smulₛₗ (rankOne ℂ v₀)]
    have hWx : W_fun x = ⟪e₀, x⟫_ℂ • u₀ + u' := by
      dsimp only [W_fun]; rw [hLx, adjoint_rankOne, rankOne_apply, hv_in, one_smul]
    rw [hLx, hWx]
  let W_li : K →ₗᵢ[ℂ] K :=
    { toFun := W_fun
      map_add' := fun x₁ x₂ ↦ by
        dsimp only [W_fun]; rw [map_add (rankOne ℂ f₀), map_add, map_add, add_apply]
      map_smul' := fun c x ↦ by
        dsimp only [W_fun]
        rw [map_smulₛₗ (rankOne ℂ f₀), map_smul, map_smulₛₗ]
        simp only [RingHom.id_apply, smul_apply, RingHomCompTriple.comp_apply]
      norm_map' := fun x ↦ by
        have hn := congrArg norm (hL_row x)
        rw [L.norm_map, norm_rankOne, norm_rankOne, hf₀, hv₀, one_mul, one_mul] at hn
        exact hn.symm }
  have hW_surj : Surjective W_li := fun z ↦ by
    let z_orth : K := z - ⟪u₀, z⟫_ℂ • u₀
    have hz_mem : z_orth ∈ (ℂ ∙ u₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hu_in, mul_one, sub_self]
    obtain ⟨_, ⟨x', _, rfl⟩, hLx'⟩ := (hnswap.2.symm ▸ ⟨z_orth, hz_mem, rfl⟩ :
      rankOne ℂ v₀ z_orth ∈ L '' rowSpace f₀ e₀)
    refine ⟨⟪u₀, z⟫_ℂ • e₀ + x', ?_⟩
    change W_fun (⟪u₀, z⟫_ℂ • e₀ + x') = z; dsimp only [W_fun]
    rw [map_add (rankOne ℂ f₀), map_smulₛₗ (rankOne ℂ f₀), map_add, map_smul, hLP, hLx',
      map_add, map_smulₛₗ, add_apply, smul_apply, adjoint_rankOne, adjoint_rankOne,
      rankOne_apply, rankOne_apply, hv_in, one_smul, one_smul]
    simp [z_orth]
  let W_eq : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective W_li hW_surj
  have hU_f₀ : U_eq f₀ = v₀ := by
    change (L P) u₀ = v₀; rw [hLP, rankOne_apply, hu_in, one_smul]
  have hW_e₀ : W_eq e₀ = u₀ := by
    change ((L P)†) v₀ = u₀; rw [hLP, adjoint_rankOne, rankOne_apply, hv_in, one_smul]
  have hL_rankOne : ∀ (y : H) (x : K), L (rankOne ℂ y x) = rankOne ℂ (U_eq y) (W_eq x) := by
    intro y x
    let y_orth : H := y - ⟪f₀, y⟫_ℂ • f₀
    let x_orth : K := x - ⟪e₀, x⟫_ℂ • e₀
    have hy_mem : y_orth ∈ (ℂ ∙ f₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hf_in, mul_one, sub_self]
    have hx_mem : x_orth ∈ (ℂ ∙ e₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        he_in, mul_one, sub_self]
    have hUy_mem : U_eq y_orth ∈ (ℂ ∙ v₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hU_f₀, U_eq.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy_mem
    have hWx_mem : W_eq x_orth ∈ (ℂ ∙ u₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hW_e₀, W_eq.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx_mem
    have horth_eq : L (rankOne ℂ y_orth x_orth) = rankOne ℂ (U_eq y_orth) (W_eq x_orth) := by
      have hp1 := (col_row_peirce_props hf₀ he₀).2.2.2.2.2 y_orth hy_mem x_orth hx_mem
      have hp2 :=
        (col_row_peirce_props hv₀ hu₀).2.2.2.2.2 (U_eq y_orth) hUy_mem (W_eq x_orth) hWx_mem
      rw [← hp1, map_smul, map_jtriple_of_preserves_triple L htriple, hLP, hL_col y_orth,
        hL_row x_orth]
      exact hp2
    have hys : y = ⟪f₀, y⟫_ℂ • f₀ + y_orth := by simp [y_orth]
    have hxs : x = ⟪e₀, x⟫_ℂ • e₀ + x_orth := by simp [x_orth]
    have hL_add : ∀ A B : K →L[ℂ] H, L (A + B) = L A + L B := map_add L
    have hL_smul : ∀ (c : ℂ) (A : K →L[ℂ] H), L (c • A) = c • L A := map_smul L
    have hsplit : L (rankOne ℂ y x) =
        ⟪f₀, y⟫_ℂ • (starRingEnd ℂ ⟪e₀, x⟫_ℂ • L (rankOne ℂ f₀ e₀) + L (rankOne ℂ f₀ x_orth)) +
          (starRingEnd ℂ ⟪e₀, x⟫_ℂ • L (rankOne ℂ y_orth e₀) + L (rankOne ℂ y_orth x_orth)) := by
      have hdecomp : rankOne ℂ y x =
          ⟪f₀, y⟫_ℂ • (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ f₀ e₀ + rankOne ℂ f₀ x_orth) +
            (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ y_orth e₀ + rankOne ℂ y_orth x_orth) := by
        calc rankOne ℂ y x
          _ = rankOne ℂ (⟪f₀, y⟫_ℂ • f₀ + y_orth) (⟪e₀, x⟫_ℂ • e₀ + x_orth) := by
              conv_lhs => rw [hys, hxs]
          _ = rankOne ℂ (⟪f₀, y⟫_ℂ • f₀) (⟪e₀, x⟫_ℂ • e₀ + x_orth) +
                rankOne ℂ y_orth (⟪e₀, x⟫_ℂ • e₀ + x_orth) := by
              rw [map_add (rankOne ℂ), add_apply]
          _ = ⟪f₀, y⟫_ℂ • rankOne ℂ f₀ (⟪e₀, x⟫_ℂ • e₀ + x_orth) +
                rankOne ℂ y_orth (⟪e₀, x⟫_ℂ • e₀ + x_orth) := by
              rw [map_smul (rankOne ℂ), smul_apply]
          _ = ⟪f₀, y⟫_ℂ • (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ f₀ e₀ + rankOne ℂ f₀ x_orth) +
                (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ y_orth e₀ + rankOne ℂ y_orth x_orth) := by
              rw [map_add (rankOne ℂ f₀), map_smulₛₗ (rankOne ℂ f₀),
                map_add (rankOne ℂ y_orth), map_smulₛₗ (rankOne ℂ y_orth)]
      rw [hdecomp, hL_add, hL_smul, hL_add, hL_smul, hL_add, hL_smul]
    calc L (rankOne ℂ y x)
      _ = ⟪f₀, y⟫_ℂ • (starRingEnd ℂ ⟪e₀, x⟫_ℂ • L (rankOne ℂ f₀ e₀) + L (rankOne ℂ f₀ x_orth)) +
            (starRingEnd ℂ ⟪e₀, x⟫_ℂ • L (rankOne ℂ y_orth e₀) +
              L (rankOne ℂ y_orth x_orth)) := hsplit
      _ = ⟪f₀, y⟫_ℂ • (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ v₀ u₀ +
              rankOne ℂ v₀ (W_eq x_orth)) +
            (starRingEnd ℂ ⟪e₀, x⟫_ℂ • rankOne ℂ (U_eq y_orth) u₀ +
              rankOne ℂ (U_eq y_orth) (W_eq x_orth)) := by
          rw [hLP, hL_row x_orth, hL_col y_orth, horth_eq]; rfl
      _ = rankOne ℂ (U_eq y) (W_eq x) := by
          have hU_add : ∀ a b : H, U_eq (a + b) = U_eq a + U_eq b := map_add U_eq
          have hU_smul : ∀ (c : ℂ) (a : H), U_eq (c • a) = c • U_eq a := map_smul U_eq
          have hW_add : ∀ a b : K, W_eq (a + b) = W_eq a + W_eq b := map_add W_eq
          have hW_smul : ∀ (c : ℂ) (a : K), W_eq (c • a) = c • W_eq a := map_smul W_eq
          conv_rhs =>
            rw [hys, hxs, hU_add, hU_smul, hW_add, hW_smul, hU_f₀, hW_e₀,
              map_add (rankOne ℂ), add_apply, map_smul (rankOne ℂ), smul_apply,
              map_add (rankOne ℂ v₀), map_smulₛₗ (rankOne ℂ v₀),
              map_add (rankOne ℂ (U_eq y_orth)), map_smulₛₗ (rankOne ℂ (U_eq y_orth))]
  let Uu : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm U_eq
  let Vu : unitary (K →L[ℂ] K) := Unitary.linearIsometryEquiv.symm W_eq.symm
  refine ⟨Uu.1, Uu.2, Vu.1, Vu.2, fun A ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
  refine ext_inner_right ℂ fun h' ↦ ?_
  let h := U_eq.symm h'
  let w := W_eq.symm z
  have hU_apply : ∀ y : H, (Uu.1 : H →L[ℂ] H) y = U_eq y := fun _ ↦ rfl
  have hV_apply : ∀ x : K, (Vu.1 : K →L[ℂ] K) x = W_eq.symm x := fun _ ↦ rfl
  simp only [ContinuousLinearMap.comp_apply, hU_apply, hV_apply]
  by_cases hh0 : h = 0
  · have hh'0 : h' = 0 := by
      rw [← U_eq.apply_symm_apply h']; change U_eq h = 0; rw [hh0, map_zero]
    rw [hh'0, inner_zero_right, inner_zero_right]
  by_cases hw0 : w = 0
  · have hz0 : z = 0 := by
      rw [← W_eq.apply_symm_apply z]; change W_eq w = 0; rw [hw0, map_zero]
    rw [hz0, map_zero, map_zero, map_zero, inner_zero_left]
    change 0 = ⟪U_eq 0, h'⟫_ℂ; rw [map_zero, inner_zero_left]
  rw [← U_eq.apply_symm_apply h', ← W_eq.apply_symm_apply z]
  let R := rankOne ℂ h w
  have hLR_ne : L R ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (L.injective (h0.trans (map_zero L).symm))
    simp [R, norm_pos_iff.mpr hh0 |>.ne', norm_pos_iff.mpr hw0 |>.ne'] at hn
  have hscal_eq : ⟪(L A) (W_eq w), U_eq h⟫_ℂ • L R = ⟪A w, h⟫_ℂ • L R := by
    calc ⟪(L A) (W_eq w), U_eq h⟫_ℂ • L R
      _ = L R ∘L (L A)† ∘L L R := by
          rw [hL_rankOne h w, rankOne_comp_adjoint_comp_rankOne]
      _ = L (R ∘L A† ∘L R) := (htriple R A).symm
      _ = ⟪A w, h⟫_ℂ • L R := by rw [rankOne_comp_adjoint_comp_rankOne, map_smul]
  have hinner_eq := smul_left_injective ℂ hLR_ne hscal_eq
  rw [hinner_eq, W_eq.symm_apply_apply, U_eq.inner_map_map]

/-- When complex Hilbert spaces `H` and `K` have different Hilbert dimensions, every surjective
`ℂ`-linear isometry `L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)` has the form `L A = U ∘L A ∘L V` for
unitary operators `U ∈ unitary (H →L[ℂ] H)` and `V ∈ unitary (K →L[ℂ] K)` (`\label{eq:12}`). -/
theorem exists_unitary_comp_of_linearIsometryEquiv
    (hdim : HasDifferentHilbertDim H K)
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)) :
    ∃ U ∈ unitary (H →L[ℂ] H), ∃ V ∈ unitary (K →L[ℂ] K),
      ∀ A : K →L[ℂ] H, L A = U ∘L A ∘L V :=
  exists_unitary_comp_of_preserves_triple hdim L (preserves_triple_of_linearIsometryEquiv L)

end PeirceClassification

end

end Papers.arxiv_2210_16759
