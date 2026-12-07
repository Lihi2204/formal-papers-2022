module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.SubdifferentialProj

/-!
# General-Domain Subdifferential of the $S$-Fitzpatrick Function (Theorem 14)

This module establishes the general (possibly lower-dimensional domain) case of Theorem 14
(`\label{th:14}`, `\eqref{eq:30}`) of Kramkov and Sîrbu (`arXiv:2209.04664v3`, Appendix B):

- `closure_convexHull_image_sProj_add_normalCone_subset_subdiff`: establishes the inclusion
  $$\overline{\mathrm{conv}}\{S P_G(y)\} +
    N_{\overline{\mathrm{dom} \psi_G}}(y) \subseteq \partial \psi_G(y).$$
- `fitzpatrickS_vsub_singleton` and `isClosed_add_submodule_of_isClosed_convex`: translation
  invariance of $\psi_G$ and closedness of $K + W$ for closed convex $K$ and finite-dimensional
  subspace $W$.
- **Theorem 14 (general domain, `\label{th:14}`, `\eqref{eq:30}`)**:
  `subdifferential_fitzpatrickS_eq_closure_convexHull_add_normalCone` proves
  $$\partial \psi_G(y) = \overline{\mathrm{conv}}\{S P_G(y)\} +
    N_{\overline{\mathrm{dom} \psi_G}}(y)$$
  for every $G \in \mathfrak{M}(S)$ and every $y \in \mathrm{dom} \partial \psi_G$, by
  reducing to the nondegenerate restriction of $S$ on $(\mathrm{rad}_S F)^\perp$ where
  $F = \mathrm{span}(\mathrm{dom} \psi_{G - x_0})$ has nonempty relative interior.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. General Domain Case of Theorem 14 (`\label{th:14}`, `\eqref{eq:30}`) -/

section GeneralSubdifferential

variable {d : ℕ}

/-- Every $x \in P_G(y)$ gives $Sx \in \partial \psi_G(y)$, and adding any vector in the normal
cone $N_{\overline{\mathrm{dom} \psi_G}}(y)$ preserves membership in $\partial \psi_G(y)$. -/
theorem closure_convexHull_image_sProj_add_normalCone_subset_subdiff
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    (y : EuclideanSpace ℝ (Fin d)) :
    closure (convexHull ℝ (S.toEuclideanLin '' sProj S G y)) +
      Optimization.normalCone (closure {z | fitzpatrickS S G z ≠ ⊤}) y ⊆
      subdiff (fitzpatrickS S G) y := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | fitzpatrickS S G p.1 ≤ p.2} :=
    convex_epigraph_fitzpatrickS S G
  have hbot : ∀ z, fitzpatrickS S G z ≠ ⊥ := fitzpatrickS_ne_bot (S := S) hG.nonempty
  have himg_sub : S.toEuclideanLin '' sProj S G y ⊆ subdiff (fitzpatrickS S G) y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(sProj_eq_setOf_mem_subdiff hS hG y).1] at hx
    exact hx.2
  have hsub_cl : IsClosed (subdiff (fitzpatrickS S G) y) :=
    TauCeti.isClosed_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ continuous_const.inner continuous_id) (fitzpatrickS S G) y
  have hK_sub : closure (convexHull ℝ (S.toEuclideanLin '' sProj S G y)) ⊆
      subdiff (fitzpatrickS S G) y :=
    closure_minimal (convexHull_min himg_sub
      (TauCeti.convex_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fitzpatrickS S G) y))
      hsub_cl
  rintro _ ⟨w, hwK, v, hvN, rfl⟩
  have hw_sub := hK_sub hwK
  have hy_top : fitzpatrickS S G y ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hw_sub
  rw [subdiff_def]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin d))) hbot hy_top).mpr fun x' hx' ↦ ?_
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin d))) hw_sub hx'
  have h2 := (Optimization.mem_normalCone_iff.mp hvN).2 x' (subset_closure hx')
  simp only [innerₗ_apply_apply] at h1 ⊢
  rw [inner_add_right, real_inner_comm v (x' - y)]
  linarith

/-- Translation covariance of `fitzpatrickS` under shifting $G \mapsto G - x_0$. -/
lemma fitzpatrickS_vsub_singleton {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S ((fun x ↦ x - x₀) '' G) (z - x₀) =
      fitzpatrickS S G z -
        (((pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) := by
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d),
      (((pseudoInner S (x - x₀) (z - x₀) - (1 / 2 : ℝ) * pseudoSq S (x - x₀) : ℝ) : EReal)) =
        (((pseudoInner S x z - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) -
          (((pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) := by
    intro x
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rw [pseudoInner_sub_left, pseudoInner_sub_right, pseudoInner_sub_right,
      pseudoSq_sub hS, pseudoInner_symm hS x x₀, pseudoSq_def S x₀]
    ring
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · simp [fitzpatrickS_def]
  apply le_antisymm
  · rw [fitzpatrickS_def]
    refine iSup_le fun w ↦ iSup_le ?_
    rintro ⟨x, hxG, rfl⟩
    rw [hshift x]
    exact EReal.sub_le_sub (le_fitzpatrickS hxG z) le_rfl
  · set c : ℝ := pseudoInner S x₀ z - (1 / 2 : ℝ) * pseudoSq S x₀
    set ψ' := fitzpatrickS S ((fun x ↦ x - x₀) '' G) (z - x₀)
    rcases eq_or_ne ψ' ⊤ with htop | htop
    · rw [htop]
      exact le_top
    have hbot' : ψ' ≠ ⊥ := fitzpatrickS_ne_bot (S := S) (hG_ne.image _) (z - x₀)
    have hψ_le : fitzpatrickS S G z ≤ ((ψ'.toReal + c : ℝ) : EReal) := by
      rw [fitzpatrickS_def]
      refine iSup_le fun x ↦ iSup_le fun hxG ↦ ?_
      have hmem : x - x₀ ∈ (fun u ↦ u - x₀) '' G := ⟨x, hxG, rfl⟩
      have hle := (le_fitzpatrickS (S := S) hmem (z - x₀)).trans_eq
        (EReal.coe_toReal htop hbot').symm
      rw [hshift x, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hz_top : fitzpatrickS S G z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hψ_le
    have hz_bot : fitzpatrickS S G z ≠ ⊥ := fitzpatrickS_ne_bot (S := S) hG_ne z
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal htop hbot',
      EReal.coe_le_coe_iff] at hψ_le
    simp only [EReal.toReal_coe] at hψ_le
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal htop hbot',
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- In a finite-dimensional real normed space, if `M` and `W` are linear submodules with
`M ⊓ W = ⊥` and `K ⊆ M` is closed, then `K + W` is closed. -/
private lemma isClosed_add_submodule_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M W : Submodule ℝ E} (hdisj : M ⊓ W = ⊥) {K : Set E}
    (hK_cl : IsClosed K) (hK_sub : K ⊆ (M : Set E)) :
    IsClosed (K + (W : Set E)) := by
  let φ : M × W →ₗ[ℝ] (M ⊔ W : Submodule ℝ E) :=
    { toFun := fun p ↦ ⟨(p.1 : E) + (p.2 : E), Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ by ext; simp [add_add_add_comm]
      map_smul' := fun c p ↦ by ext; simp [smul_add] }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨m, w⟩ hmw
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero] at hmw
    dsimp [φ] at hmw
    have hm_eq : (m : E) = -(w : E) := eq_neg_of_add_eq_zero_left hmw
    have hm_W : (m : E) ∈ W := hm_eq ▸ W.neg_mem w.2
    have hm0 : (m : E) = 0 := by
      have hmem : (m : E) ∈ M ⊓ W := ⟨m.2, hm_W⟩
      rwa [hdisj, Submodule.mem_bot] at hmem
    have hw0 : (w : E) = 0 := by
      rw [hm0, zero_add] at hmw
      exact hmw
    exact Prod.ext (Subtype.ext hm0) (Subtype.ext hw0)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨m, hm, w, hw, rfl⟩
    exact ⟨(⟨m, hm⟩, ⟨w, hw⟩), rfl⟩
  let e : (M × W) ≃L[ℝ] (M ⊔ W : Submodule ℝ E) :=
    (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toContinuousLinearEquiv
  let S_closed : Set (M × W) := {p | (p.1 : E) ∈ K}
  have hS_cl : IsClosed S_closed :=
    hK_cl.preimage (continuous_subtype_val.comp continuous_fst)
  have himg_eq : Subtype.val '' (e '' S_closed) = K + (W : Set E) := by
    ext z
    simp only [mem_image, S_closed, mem_ofPred_eq, Set.mem_add, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨⟨m, w⟩, hmK, rfl⟩, rfl⟩
      exact ⟨(m : E), hmK, (w : E), w.2, rfl⟩
    · rintro ⟨k, hkK, w, hwW, rfl⟩
      exact ⟨e (⟨k, hK_sub hkK⟩, ⟨w, hwW⟩), ⟨(⟨k, hK_sub hkK⟩, ⟨w, hwW⟩), hkK, rfl⟩, rfl⟩
  rw [← himg_eq]
  exact ((M ⊔ W).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).isClosedMap _
    (e.toHomeomorph.isClosed_image.mpr hS_cl)

/-- Closedness of $\overline{\mathrm{conv}}\{S P_{G_0}(y_0)\} + F^\perp$ when
$G_0 \subseteq F$, $y_0 \in F$, and $G_0 \in \mathfrak{M}(S)$. -/
private lemma isClosed_closure_convexHull_image_sProj_add_orthogonal
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G₀ : Set (EuclideanSpace ℝ (Fin d))} (hG₀_max : IsMaximalSMonotone S G₀)
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hG₀_sub_F : G₀ ⊆ (F : Set (EuclideanSpace ℝ (Fin d))))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_F : y₀ ∈ F) :
    IsClosed (closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀)) +
      (Fᗮ : Set (EuclideanSpace ℝ (Fin d)))) := by
  set K₀ := closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀))
  let radF : Submodule ℝ F :=
    { carrier := {u : F | ∀ v : F, pseudoInner S (u : EuclideanSpace ℝ (Fin d))
        (v : EuclideanSpace ℝ (Fin d)) = 0}
      zero_mem' := fun v ↦ pseudoInner_zero_left S (v : EuclideanSpace ℝ (Fin d))
      add_mem' := fun {u₁ u₂} hu₁ hu₂ v ↦ by
        rw [Submodule.coe_add, pseudoInner_add_left, hu₁ v, hu₂ v, add_zero]
      smul_mem' := fun c {u} hu v ↦ by
        rw [Submodule.coe_smul, pseudoInner_smul_left, hu v, mul_zero] }
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := F.map S.toEuclideanLin
  let V_rad : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (radF.map F.subtype).map S.toEuclideanLin
  have hV_M : V_rad ≤ M :=
    Submodule.map_mono (Submodule.map_le_iff_le_comap.mpr fun r _ ↦ r.2)
  have hV_F : V_rad ≤ Fᗮ := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u huF
    rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS]
    exact hr ⟨u, huF⟩
  have hMF_eq : M ⊓ Fᗮ = V_rad := by
    refine le_antisymm ?_ (le_inf hV_M hV_F)
    rintro y ⟨⟨x, hxF, rfl⟩, hyF⟩
    have hx_rad : (⟨x, hxF⟩ : F) ∈ radF := by
      intro v
      rw [pseudoInner_symm hS x (v : EuclideanSpace ℝ (Fin d)),
        pseudoInner_eq_inner_toEuclideanLin]
      exact (Submodule.mem_orthogonal F _).mp hyF v v.2
    exact ⟨F.subtype ⟨x, hxF⟩, ⟨⟨x, hxF⟩, hx_rad, rfl⟩, rfl⟩
  have hK₀_Vrad : K₀ + (V_rad : Set (EuclideanSpace ℝ (Fin d))) = K₀ := by
    have hshift_proj : ∀ (r : F) (hr : r ∈ radF) (t : ℝ),
        (fun w : EuclideanSpace ℝ (Fin d) ↦ w + t • S.toEuclideanLin (F.subtype r)) ''
          (S.toEuclideanLin '' sProj S G₀ y₀) ⊆ S.toEuclideanLin '' sProj S G₀ y₀ := by
      rintro r hr t _ ⟨_, ⟨x, hxP, rfl⟩, rfl⟩
      have hxG₀ := hxP.1
      have hxF := hG₀_sub_F hxG₀
      have hrr : pseudoSq S (t • F.subtype r) = 0 := by
        rw [pseudoSq_def, pseudoInner_smul_left, pseudoInner_smul_right,
          show pseudoInner S (F.subtype r) (F.subtype r) = 0 from hr r]
        ring
      have hx_rad_G₀ : x + t • F.subtype r ∈ G₀ := by
        have hmono_ins : IsSMonotone S (insert (x + t • F.subtype r) G₀) := by
          intro u hu v hv
          have h_one : ∀ z ∈ G₀,
              pseudoSq S ((x + t • F.subtype r) - z) = pseudoSq S (x - z) := by
            intro z hzG₀
            have hzF := hG₀_sub_F hzG₀
            have heq_sub : (x + t • F.subtype r) - z = (x - z) + t • F.subtype r := by abel
            rw [heq_sub, pseudoSq_add hS, pseudoInner_smul_right,
              pseudoInner_symm hS (x - z) (F.subtype r),
              show pseudoInner S (F.subtype r) (x - z) = 0 from
                hr ⟨x - z, F.sub_mem hxF hzF⟩, hrr]
            ring
          rcases hu with rfl | huG₀
          · rcases hv with rfl | hvG₀
            · simp
            · rw [h_one v hvG₀]
              exact hG₀_max.1 x hxG₀ v hvG₀
          · rcases hv with rfl | hvG₀
            · rw [← pseudoSq_neg S (u - (x + t • F.subtype r)), neg_sub, h_one u huG₀]
              exact hG₀_max.1 x hxG₀ u huG₀
            · exact hG₀_max.1 u huG₀ v hvG₀
        have heq_ins := hG₀_max.eq_of_subset hmono_ins (subset_insert _ _)
        rw [← heq_ins]
        exact mem_insert _ _
      refine ⟨x + t • F.subtype r, ⟨hx_rad_G₀, ?_⟩, ?_⟩
      · rw [hxP.2, EReal.coe_eq_coe_iff, pseudoInner_add_right, pseudoInner_smul_right,
          pseudoInner_symm hS y₀ (F.subtype r),
          show pseudoInner S (F.subtype r) y₀ = 0 from hr ⟨y₀, hy₀_F⟩,
          pseudoSq_add hS, pseudoInner_smul_right,
          pseudoInner_symm hS x (F.subtype r),
          show pseudoInner S (F.subtype r) x = 0 from hr ⟨x, hxF⟩, hrr]
        ring
      · simp [map_add, map_smul]
    apply Subset.antisymm
    · rintro _ ⟨k₁, hk₁, _, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
      let vShift : EuclideanSpace ℝ (Fin d) := S.toEuclideanLin (F.subtype r)
      let fAff : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) vShift).toAffineMap
      let hT : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
        Homeomorph.addLeft vShift
      have hT_eq : (hT : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fAff := rfl
      have hT_sub : fAff '' (S.toEuclideanLin '' sProj S G₀ y₀) ⊆
          S.toEuclideanLin '' sProj S G₀ y₀ := by
        simpa [fAff, vShift, add_comm] using hshift_proj r hr 1
      have hT_conv : fAff '' convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀) ⊆
          convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀) := by
        rw [AffineMap.image_convexHull]
        exact convexHull_min (hT_sub.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _)
      have hT_cl : hT '' K₀ ⊆ K₀ := by
        change hT '' closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀)) ⊆
          closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀))
        rw [Homeomorph.image_closure hT, hT_eq]
        exact closure_mono hT_conv
      have hmem_add : S.toEuclideanLin (F.subtype r) + k₁ ∈ K₀ := hT_cl ⟨k₁, hk₁, rfl⟩
      rwa [add_comm] at hmem_add
    · intro k₁ hk₁
      exact ⟨k₁, hk₁, 0, Submodule.zero_mem _, add_zero k₁⟩
  obtain ⟨W_sub, hW_compl⟩ := Submodule.exists_isCompl (V_rad.comap Fᗮ.subtype)
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W_sub.map Fᗮ.subtype
  have hVW_sup : V_rad ⊔ W' = Fᗮ := by
    apply le_antisymm (sup_le hV_F (Submodule.map_le_iff_le_comap.mpr fun u _ ↦ u.2))
    intro w hwF
    have h1 : (⟨w, hwF⟩ : Fᗮ) ∈ V_rad.comap Fᗮ.subtype ⊔ W_sub := by
      rw [hW_compl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp h1 with ⟨v, hv, u, hu, hvu⟩
    have hw_eq : (v : EuclideanSpace ℝ (Fin d)) + (u : EuclideanSpace ℝ (Fin d)) = w :=
      congrArg Subtype.val hvu
    rw [← hw_eq]
    exact Submodule.add_mem_sup hv ⟨u, hu, rfl⟩
  have hVW_inf : V_rad ⊓ W' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨hzV, ⟨u, huW, rfl⟩⟩
    have hu_mem : u ∈ V_rad.comap Fᗮ.subtype ⊓ W_sub := ⟨hzV, huW⟩
    rw [hW_compl.inf_eq_bot, Submodule.mem_bot] at hu_mem
    simp [hu_mem]
  have hMW_inf : M ⊓ W' = ⊥ := by
    have hW_le : W' ≤ Fᗮ := Submodule.map_le_iff_le_comap.mpr fun u _ ↦ u.2
    calc M ⊓ W' = (M ⊓ Fᗮ) ⊓ W' := by rw [inf_assoc, inf_eq_right.mpr hW_le]
      _ = V_rad ⊓ W' := by rw [hMF_eq]
      _ = ⊥ := hVW_inf
  have hK₀_sub_M : K₀ ⊆ (M : Set (EuclideanSpace ℝ (Fin d))) := by
    change closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ y₀)) ⊆
      (M : Set (EuclideanSpace ℝ (Fin d)))
    refine M.isClosed_of_finiteDimensional.closure_subset_iff.mpr
      (convexHull_min ?_ M.convex)
    rintro _ ⟨x, hxP, rfl⟩
    exact ⟨x, hG₀_sub_F hxP.1, rfl⟩
  have hsum_eq : K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) =
      K₀ + (W' : Set (EuclideanSpace ℝ (Fin d))) := by
    calc K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d)))
        = K₀ + ((V_rad : Set (EuclideanSpace ℝ (Fin d))) +
            (W' : Set (EuclideanSpace ℝ (Fin d)))) := by
          congr 1
          ext z
          simp only [Set.mem_add, SetLike.mem_coe]
          rw [← hVW_sup]
          exact ⟨fun hz ↦ Submodule.mem_sup.mp hz,
            fun ⟨v, hv, w, hw, hvw⟩ ↦ Submodule.mem_sup.mpr ⟨v, hv, w, hw, hvw⟩⟩
      _ = (K₀ + (V_rad : Set (EuclideanSpace ℝ (Fin d)))) +
            (W' : Set (EuclideanSpace ℝ (Fin d))) := (add_assoc _ _ _).symm
      _ = K₀ + (W' : Set (EuclideanSpace ℝ (Fin d))) := by rw [hK₀_Vrad]
  rw [hsum_eq]
  exact isClosed_add_submodule_of_disjoint hMW_inf isClosed_closure hK₀_sub_M

/-- Reduction of Theorem 14 (`\eqref{eq:30}`) to the case $0 \in G_0$ via affine span and
radical quotient. -/
private lemma subdifferential_fitzpatrickS_subset_of_zero_mem
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m)
    {G₀ : Set (EuclideanSpace ℝ (Fin d))} (hG₀_max : IsMaximalSMonotone S G₀)
    (h0G₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ G₀)
    (y x₀ : EuclideanSpace ℝ (Fin d))
    (hy₀_sub : (subdiff (fitzpatrickS S G₀) (y - x₀)).Nonempty) :
    subdiff (fitzpatrickS S G₀) (y - x₀) ⊆
      closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ (y - x₀))) +
        Optimization.normalCone (closure {w | fitzpatrickS S G₀ w ≠ ⊤}) (y - x₀) := by
  set D₀ : Set (EuclideanSpace ℝ (Fin d)) := {w | fitzpatrickS S G₀ w ≠ ⊤}
  have h0D₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ D₀ := by
    have h := (fitzpatrickS_closed_convex_and_sandwich hS hG₀_max).2.2 0 |>.mp h0G₀
    simp [D₀, h]
  by_cases hne₀ : (interior D₀).Nonempty
  · have hsub₀ := ((subdifferential_fitzpatrickS_of_nonempty_interior hS hG₀_max hne₀).1
      (y - x₀) hy₀_sub).subset
    rwa [closure_dom_subdiff_eq_closure_dom_fitzpatrickS hS hG₀_max] at hsub₀
  · rintro w₀ hw₀
    generalize hF_def : vectorSpan ℝ D₀ = F
    have hD₀_sub_F : D₀ ⊆ (F : Set (EuclideanSpace ℝ (Fin d))) := fun w hw ↦ by
      have h1 : w - 0 ∈ vectorSpan ℝ D₀ := vsub_mem_vectorSpan ℝ hw h0D₀
      rw [hF_def] at h1
      simpa using h1
    have hclD₀_sub_F : closure D₀ ⊆ (F : Set (EuclideanSpace ℝ (Fin d))) :=
      F.isClosed_of_finiteDimensional.closure_subset_iff.mpr hD₀_sub_F
    have hF_orth_normal : (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        Optimization.normalCone (closure D₀) (y - x₀) := by
      have hy₀_cl : y - x₀ ∈ closure D₀ := by
        obtain ⟨w, hw⟩ := hy₀_sub
        exact subset_closure
          (TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hw)
      intro v hv
      rw [Optimization.mem_normalCone_iff]
      refine ⟨hy₀_cl, fun z hz ↦ ?_⟩
      have hzF : z - (y - x₀) ∈ F :=
        F.sub_mem (hclD₀_sub_F hz) (hclD₀_sub_F hy₀_cl)
      have horth := (Submodule.mem_orthogonal F v).mp hv (z - (y - x₀)) hzF
      rw [real_inner_comm] at horth
      exact le_of_eq horth
    generalize hradF_def :
      ({ carrier := {u : F | ∀ v : F, pseudoInner S (u : EuclideanSpace ℝ (Fin d))
          (v : EuclideanSpace ℝ (Fin d)) = 0}
         zero_mem' := fun v ↦ pseudoInner_zero_left S (v : EuclideanSpace ℝ (Fin d))
         add_mem' := fun {u₁ u₂} hu₁ hu₂ v ↦ by
           rw [Submodule.coe_add, pseudoInner_add_left, hu₁ v, hu₂ v, add_zero]
         smul_mem' := fun c {u} hu v ↦ by
           rw [Submodule.coe_smul, pseudoInner_smul_left, hu v, mul_zero] } :
        Submodule ℝ F) = radF
    generalize hE_def : radFᗮ = E
    have hradF_prop : ∀ (r v : F), r ∈ radF →
        pseudoInner S (F.subtype r) (F.subtype v) = 0 := by
      intro r v hr
      rw [← hradF_def] at hr
      exact hr v
    obtain ⟨k, ⟨ιE⟩⟩ : ∃ k : ℕ, Nonempty (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] E) :=
      ⟨Module.finrank ℝ E, ⟨(stdOrthonormalBasis ℝ E).repr.symm⟩⟩
    let embE : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (F.subtype.comp E.subtype).comp ιE.toLinearEquiv.toLinearMap
    let adjE : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      (ιE.symm.toLinearEquiv.toLinearMap.comp E.orthogonalProjectionOnto.toLinearMap).comp
        F.orthogonalProjectionOnto.toLinearMap
    have hadjE_coe : ∀ f : F,
        adjE (f : EuclideanSpace ℝ (Fin d)) = ιE.symm (E.orthogonalProjectionOnto f) :=
      fun f ↦ by simp [adjE, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hadjE_embE : ∀ u : EuclideanSpace ℝ (Fin k), adjE (embE u) = u := fun u ↦ by
      have h1 : embE u = ((E.subtype (ιE u) : F) : EuclideanSpace ℝ (Fin d)) := rfl
      have h2 : E.orthogonalProjectionOnto (E.subtype (ιE u)) = ιE u := by
        apply Subtype.ext
        exact Submodule.starProjection_eq_self_iff.mpr (ιE u).2
      rw [h1, hadjE_coe, h2, ιE.symm_apply_apply]
    have hE_rad_split : ∀ v : F, v = E.subtype (E.orthogonalProjectionOnto v) +
        radF.subtype (radF.orthogonalProjectionOnto v) := fun v ↦ by
      rw [← hE_def]
      have h1 : ((radFᗮ).subtype ((radFᗮ).orthogonalProjectionOnto v) : F) =
          (radFᗮ).starProjection v := rfl
      have h2 : (radF.subtype (radF.orthogonalProjectionOnto v) : F) = radF.starProjection v := rfl
      rw [h1, h2, Submodule.starProjection_orthogonal]
      simp
    have hemb_adj_rad : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ F →
        ∃ r ∈ radF, embE (adjE z) = z + F.subtype r := by
      intro z hzF
      let fz : F := ⟨z, hzF⟩
      have hsplit : F.subtype fz = F.subtype (E.subtype (E.orthogonalProjectionOnto fz)) +
          F.subtype (radF.subtype (radF.orthogonalProjectionOnto fz)) := by
        conv_lhs => rw [hE_rad_split fz]
        exact map_add F.subtype _ _
      refine ⟨-radF.orthogonalProjectionOnto fz,
        radF.neg_mem (radF.orthogonalProjectionOnto fz).2, ?_⟩
      have h1 : embE (adjE z) = F.subtype (E.subtype (E.orthogonalProjectionOnto fz)) := by
        change embE (adjE (fz : EuclideanSpace ℝ (Fin d))) = _
        rw [hadjE_coe]; simp [embE]
      rw [h1, map_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact hsplit.symm
    have hadj_inner : ∀ (u : EuclideanSpace ℝ (Fin k))
        (v : EuclideanSpace ℝ (Fin d)),
        ⟪embE u, v⟫_ℝ = ⟪u, adjE v⟫_ℝ := by
      intro u v
      have h1 : ⟪(F.subtype (E.subtype (ιE u))), v⟫_ℝ =
          ⟪E.subtype (ιE u), F.orthogonalProjectionOnto v⟫_ℝ := by
        have hself : F.starProjection (E.subtype (ιE u)) = F.subtype (E.subtype (ιE u)) :=
          Submodule.starProjection_eq_self_iff.mpr (E.subtype (ιE u)).2
        calc ⟪(F.subtype (E.subtype (ιE u))), v⟫_ℝ
            = ⟪F.starProjection (E.subtype (ιE u)), v⟫_ℝ := by rw [hself]
          _ = ⟪(E.subtype (ιE u) : EuclideanSpace ℝ (Fin d)), F.starProjection v⟫_ℝ :=
              Submodule.inner_starProjection_left_eq_right F (E.subtype (ιE u)) v
          _ = ⟪E.subtype (ιE u), F.orthogonalProjectionOnto v⟫_ℝ := rfl
      have h2 : ⟪E.subtype (ιE u), F.orthogonalProjectionOnto v⟫_ℝ =
          ⟪ιE u, E.orthogonalProjectionOnto (F.orthogonalProjectionOnto v)⟫_ℝ := by
        have hself : E.starProjection (ιE u) = E.subtype (ιE u) :=
          Submodule.starProjection_eq_self_iff.mpr (ιE u).2
        calc ⟪E.subtype (ιE u), F.orthogonalProjectionOnto v⟫_ℝ
            = ⟪E.starProjection (ιE u), F.orthogonalProjectionOnto v⟫_ℝ := by rw [hself]
          _ = ⟪(ιE u : F), E.starProjection (F.orthogonalProjectionOnto v)⟫_ℝ :=
              Submodule.inner_starProjection_left_eq_right E (ιE u)
                (F.orthogonalProjectionOnto v)
          _ = ⟪ιE u, E.orthogonalProjectionOnto (F.orthogonalProjectionOnto v)⟫_ℝ := rfl
      have h3 : ⟪ιE u, E.orthogonalProjectionOnto (F.orthogonalProjectionOnto v)⟫_ℝ =
          ⟪u, ιE.symm (E.orthogonalProjectionOnto (F.orthogonalProjectionOnto v))⟫_ℝ :=
        ιE.inner_map_eq_flip u (E.orthogonalProjectionOnto (F.orthogonalProjectionOnto v))
      exact h1.trans (h2.trans h3)
    obtain ⟨SE, hSE_apply⟩ : ∃ SE : Matrix (Fin k) (Fin k) ℝ,
        ∀ u : EuclideanSpace ℝ (Fin k),
          SE.toEuclideanLin u = adjE (S.toEuclideanLin (embE u)) := by
      refine ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (adjE.comp (S.toEuclideanLin.comp embE)), fun u ↦ ?_⟩
      have h := LinearMap.toMatrix_mulVec_repr
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        (adjE.comp (S.toEuclideanLin.comp embE)) u
      ext i
      have hi := congr_fun h i
      simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hi
      exact hi
    have hSE_inner : ∀ u w : EuclideanSpace ℝ (Fin k),
        pseudoInner SE u w = pseudoInner S (embE u) (embE w) := by
      intro u w
      rw [pseudoInner_eq_inner_toEuclideanLin, hSE_apply, ← hadj_inner,
        ← pseudoInner_eq_inner_toEuclideanLin]
    have hSE_symm : SE.IsSymm := by
      refine Matrix.IsSymm.ext fun i j ↦ ?_
      let ei := EuclideanSpace.single i (1 : ℝ)
      let ej := EuclideanSpace.single j (1 : ℝ)
      have hij : pseudoInner SE ei ej = SE i j := by
        rw [pseudoInner_eq_dotProduct]
        simp [ei, ej, Matrix.mulVec, dotProduct]
      have hji : pseudoInner SE ej ei = SE j i := by
        rw [pseudoInner_eq_dotProduct]
        simp [ei, ej, Matrix.mulVec, dotProduct]
      rw [← hij, ← hji, hSE_inner, hSE_inner, pseudoInner_symm hS.isSymm]
    have hSE_nondeg : ∀ u : EuclideanSpace ℝ (Fin k),
        SE.toEuclideanLin u = 0 → u = 0 := by
      intro u hu
      have hu_rad : E.subtype (ιE u) ∈ radF := by
        rw [← hradF_def]
        intro v
        have hv_split : v = E.subtype (E.orthogonalProjectionOnto v) +
            radF.subtype (radF.orthogonalProjectionOnto v) := hE_rad_split v
        have hrad_part : pseudoInner S (embE u)
            (radF.subtype (radF.orthogonalProjectionOnto v) : EuclideanSpace ℝ (Fin d)) = 0 := by
          rw [pseudoInner_symm hS.isSymm]
          exact hradF_prop _ _ (radF.orthogonalProjectionOnto v).2
        have hE_part : pseudoInner S (embE u)
            (E.subtype (E.orthogonalProjectionOnto v) : EuclideanSpace ℝ (Fin d)) = 0 := by
          have hEq : E.subtype (E.orthogonalProjectionOnto v) =
              E.subtype (ιE (ιE.symm (E.orthogonalProjectionOnto v))) := by simp
          have hEq' : (E.subtype (E.orthogonalProjectionOnto v) : EuclideanSpace ℝ (Fin d)) =
              embE (ιE.symm (E.orthogonalProjectionOnto v)) := by
            change F.subtype (E.subtype (E.orthogonalProjectionOnto v)) = _
            rw [hEq]; rfl
          rw [hEq', ← hSE_inner, pseudoInner_symm hSE_symm,
            pseudoInner_eq_inner_toEuclideanLin, hu, inner_zero_right]
        calc pseudoInner S (E.subtype (ιE u) : EuclideanSpace ℝ (Fin d))
              (v : EuclideanSpace ℝ (Fin d))
            = pseudoInner S (embE u)
                (F.subtype (E.subtype (E.orthogonalProjectionOnto v)) +
                  F.subtype (radF.subtype (radF.orthogonalProjectionOnto v))) := by
                rw [← map_add, ← hv_split]; rfl
          _ = pseudoInner S (embE u)
                (E.subtype (E.orthogonalProjectionOnto v) : EuclideanSpace ℝ (Fin d)) +
                pseudoInner S (embE u)
                  (radF.subtype (radF.orthogonalProjectionOnto v) : EuclideanSpace ℝ (Fin d)) :=
                pseudoInner_add_right _ _ _ _
          _ = 0 := by rw [hE_part, hrad_part, add_zero]
      have horth_u : E.subtype (ιE u) ∈ radFᗮ := hE_def ▸ (ιE u).2
      have hzero_F : (ιE u : F) = 0 :=
        inner_self_eq_zero.mp ((Submodule.mem_orthogonal radF _).mp horth_u _ hu_rad)
      have hzero_E : ιE u = 0 := Subtype.ext hzero_F
      exact ιE.injective (hzero_E.trans (map_zero ιE).symm)
    have hSE_unit : IsUnit SE.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
      have hu_zero : SE.toEuclideanLin u = 0 := by
        ext i
        simpa [u] using congr_fun hv_mul i
      exact hv_ne (congr_arg WithLp.ofLp (hSE_nondeg u hu_zero))
    have hSE_pe : IsPseudoEuclideanMatrix SE (sigPos SE.toQuadraticForm') :=
      ⟨hSE_symm, hSE_unit, rfl⟩
    let GE : Set (EuclideanSpace ℝ (Fin k)) := adjE '' G₀
    have hG₀_sub_F : G₀ ⊆ (F : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦
      hD₀_sub_F (by
        have h := (fitzpatrickS_closed_convex_and_sandwich hS hG₀_max).2.2 x |>.mp hx
        intro htop
        rw [h] at htop
        exact EReal.coe_ne_top _ htop)
    have h_emb_adj_S : ∀ x z : EuclideanSpace ℝ (Fin d),
        x ∈ F → z ∈ F → pseudoInner SE (adjE x) (adjE z) = pseudoInner S x z := by
      intro x z hxF hzF
      rw [hSE_inner]
      let fx : F := ⟨x, hxF⟩
      let fz : F := ⟨z, hzF⟩
      have hfx_emb : embE (adjE x) =
          F.subtype (E.subtype (E.orthogonalProjectionOnto fx)) := by
        change embE (adjE (fx : EuclideanSpace ℝ (Fin d))) = _
        rw [hadjE_coe]; simp [embE]
      have hfz_emb : embE (adjE z) =
          F.subtype (E.subtype (E.orthogonalProjectionOnto fz)) := by
        change embE (adjE (fz : EuclideanSpace ℝ (Fin d))) = _
        rw [hadjE_coe]; simp [embE]
      have hfx_split := hE_rad_split fx
      have hfz_split := hE_rad_split fz
      have hr1 : pseudoInner S (F.subtype (E.subtype (E.orthogonalProjectionOnto fx)))
          (F.subtype (radF.subtype (radF.orthogonalProjectionOnto fz))) = 0 := by
        rw [pseudoInner_symm hS.isSymm]
        exact hradF_prop _ _ (radF.orthogonalProjectionOnto fz).2
      have hr2 : pseudoInner S (F.subtype (radF.subtype (radF.orthogonalProjectionOnto fx)))
          (F.subtype (E.subtype (E.orthogonalProjectionOnto fz))) = 0 :=
        hradF_prop _ _ (radF.orthogonalProjectionOnto fx).2
      have hr3 : pseudoInner S (F.subtype (radF.subtype (radF.orthogonalProjectionOnto fx)))
          (F.subtype (radF.subtype (radF.orthogonalProjectionOnto fz))) = 0 :=
        hradF_prop _ _ (radF.orthogonalProjectionOnto fx).2
      rw [hfx_emb, hfz_emb]
      have hx_eq : x = F.subtype (E.subtype (E.orthogonalProjectionOnto fx)) +
          F.subtype (radF.subtype (radF.orthogonalProjectionOnto fx)) := by
        simpa using congr_arg F.subtype hfx_split
      have hz_eq : z = F.subtype (E.subtype (E.orthogonalProjectionOnto fz)) +
          F.subtype (radF.subtype (radF.orthogonalProjectionOnto fz)) := by
        simpa using congr_arg F.subtype hfz_split
      conv_rhs => rw [hx_eq, hz_eq]
      rw [pseudoInner_add_left, pseudoInner_add_right, pseudoInner_add_right,
        hr1, hr2, hr3]
      ring
    have hGE_max : IsMaximalSMonotone SE GE := by
      refine ⟨fun u hu v hv ↦ ?_, fun HE hHE hGEHE ↦ ?_⟩
      · rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨z, hz, rfl⟩
        rw [pseudoSq_def, ← map_sub adjE x z,
          h_emb_adj_S (x - z) (x - z)
            (F.sub_mem (hG₀_sub_F hx) (hG₀_sub_F hz))
            (F.sub_mem (hG₀_sub_F hx) (hG₀_sub_F hz))]
        exact hG₀_max.1 _ hx _ hz
      · let H₀ : Set (EuclideanSpace ℝ (Fin d)) :=
          {x ∈ (F : Set (EuclideanSpace ℝ (Fin d))) | adjE x ∈ HE}
        have hH₀_mon : IsSMonotone S H₀ := by
          rintro x ⟨hxF, hxHE⟩ z ⟨hzF, hzHE⟩
          rw [pseudoSq_def, ← h_emb_adj_S (x - z) (x - z)
            (F.sub_mem hxF hzF) (F.sub_mem hxF hzF), map_sub adjE x z]
          exact hHE _ hxHE _ hzHE
        have hG₀_sub_H₀ : G₀ ⊆ H₀ := fun x hx ↦
          ⟨hG₀_sub_F hx, hGEHE ⟨x, hx, rfl⟩⟩
        have heq_H₀ := hG₀_max.eq_of_subset hH₀_mon hG₀_sub_H₀
        refine Subset.antisymm (fun u huHE ↦ ?_) hGEHE
        have hemb_mem : embE u ∈ H₀ := ⟨F.coe_mem _, (hadjE_embE u).symm ▸ huHE⟩
        have hemb_G₀ : embE u ∈ G₀ := heq_H₀ ▸ hemb_mem
        exact ⟨embE u, hemb_G₀, hadjE_embE u⟩
    have hfitz_E : ∀ u : EuclideanSpace ℝ (Fin k),
        fitzpatrickS SE GE u = fitzpatrickS S G₀ (embE u) := by
      intro u
      apply le_antisymm
      · rw [fitzpatrickS_def]
        refine iSup_le fun v ↦ iSup_le ?_
        rintro ⟨x, hxG₀, rfl⟩
        have hxF := hG₀_sub_F hxG₀
        have hemb_F : embE u ∈ F := F.coe_mem _
        have h1 : pseudoInner SE (adjE x) u = pseudoInner S x (embE u) := by
          conv_lhs => rw [← hadjE_embE u]
          exact h_emb_adj_S x (embE u) hxF hemb_F
        have h2 : pseudoSq SE (adjE x) = pseudoSq S x :=
          h_emb_adj_S x x hxF hxF
        rw [h1, h2]
        exact le_fitzpatrickS hxG₀ (embE u)
      · rw [fitzpatrickS_def]
        refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
        have hxF := hG₀_sub_F hxG₀
        have hemb_F : embE u ∈ F := F.coe_mem _
        have h1 : pseudoInner S x (embE u) = pseudoInner SE (adjE x) u := by
          conv_rhs => rw [← hadjE_embE u]
          exact (h_emb_adj_S x (embE u) hxF hemb_F).symm
        have h2 : pseudoSq S x = pseudoSq SE (adjE x) :=
          (h_emb_adj_S x x hxF hxF).symm
        rw [h1, h2]
        exact le_fitzpatrickS (⟨x, hxG₀, rfl⟩ : adjE x ∈ GE) u
    have hne_E : (interior {u : EuclideanSpace ℝ (Fin k) |
        fitzpatrickS SE GE u ≠ ⊤}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      let DE : Set (EuclideanSpace ℝ (Fin k)) := {u | fitzpatrickS SE GE u ≠ ⊤}
      have hDE_conv : Convex ℝ DE :=
        TauCeti.convex_setOf_ne_top (convex_epigraph_fitzpatrickS SE GE)
      have haff_lt : affineSpan ℝ DE < ⊤ := by
        by_contra hnot
        have haff_top : affineSpan ℝ DE = ⊤ := by
          by_contra hne_top
          exact hnot (lt_top_iff_ne_top.mpr hne_top)
        have hint := hDE_conv.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top
        rw [hempty] at hint
        exact Set.not_nonempty_empty hint
      have h0DE : (0 : EuclideanSpace ℝ (Fin k)) ∈ DE := by
        have h := (fitzpatrickS_closed_convex_and_sandwich hSE_pe hGE_max).2.2 0 |>.mp
          ⟨0, h0G₀, map_zero adjE⟩
        simp [DE, h]
      have hspan_lt : vectorSpan ℝ DE < ⊤ := by
        by_contra hnot
        have htop : vectorSpan ℝ DE = ⊤ := by
          by_contra hne_top
          exact hnot (lt_top_iff_ne_top.mpr hne_top)
        have haff_top : affineSpan ℝ DE = ⊤ := by
          rw [eq_top_iff]
          intro u _
          have hu : u - 0 ∈ (affineSpan ℝ DE).direction := by
            rw [direction_affineSpan, htop]
            exact Submodule.mem_top
          have hmem := AffineSubspace.vadd_mem_of_mem_direction hu
            (subset_affineSpan ℝ DE h0DE)
          simpa using hmem
        exact absurd haff_top haff_lt.ne
      have horth_ne_bot : (vectorSpan ℝ DE)ᗮ ≠ ⊥ := by
        intro hbot
        exact hspan_lt.ne ((Submodule.orthogonal_eq_bot_iff).mp hbot)
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
      let φ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := (innerSL ℝ v₀).toLinearMap
      have hφ_ne : φ ≠ 0 := by
        intro h0
        have hv0 : φ v₀ = 0 := by simp [h0]
        simp [φ, hv₀_ne] at hv0
      have hφ_zero : ∀ u ∈ vectorSpan ℝ DE, φ u = 0 := fun u hu ↦ by
        have h1 := (Submodule.mem_orthogonal _ v₀).mp hv₀_mem u hu
        rw [real_inner_comm] at h1
        exact h1
      have hD₀_adj : ∀ w ∈ D₀, adjE w ∈ DE := by
        intro w hw
        obtain ⟨rw, hrw, hrw_eq⟩ := hemb_adj_rad w (hD₀_sub_F hw)
        have hfitz_eq : fitzpatrickS SE GE (adjE w) = fitzpatrickS S G₀ w := by
          rw [hfitz_E]
          apply le_antisymm
          · rw [fitzpatrickS_def]
            refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
            have hxF := hG₀_sub_F hxG₀
            rw [hrw_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype rw),
              show pseudoInner S (F.subtype rw) x = 0 from hradF_prop rw ⟨x, hxF⟩ hrw,
              add_zero]
            exact le_fitzpatrickS hxG₀ w
          · rw [fitzpatrickS_def]
            refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
            have hxF := hG₀_sub_F hxG₀
            have hinner_eq : pseudoInner S x w = pseudoInner S x (embE (adjE w)) := by
              rw [hrw_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype rw),
                show pseudoInner S (F.subtype rw) x = 0 from hradF_prop rw ⟨x, hxF⟩ hrw,
                add_zero]
            rw [hinner_eq]
            exact le_fitzpatrickS hxG₀ (embE (adjE w))
        simpa [DE, D₀, hfitz_eq] using hw
      let ψ : F →ₗ[ℝ] ℝ := φ.comp (ιE.symm.toLinearEquiv.toLinearMap.comp
        E.orthogonalProjectionOnto.toLinearMap)
      have hψ_D₀ : ∀ (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ D₀),
          ψ ⟨w, hD₀_sub_F hw⟩ = 0 := by
        intro w hw
        have hmem_span : adjE w ∈ vectorSpan ℝ DE := by
          have h := vsub_mem_vectorSpan ℝ (hD₀_adj w hw) h0DE
          simpa using h
        have h0 := hφ_zero (adjE w) hmem_span
        change φ (ιE.symm (E.orthogonalProjectionOnto ⟨w, hD₀_sub_F hw⟩)) = 0
        rw [← hadjE_coe ⟨w, hD₀_sub_F hw⟩]
        exact h0
      have hψ_F : ∀ f : F, ψ f = 0 := by
        have hspan_aux : ∀ w ∈ Submodule.span ℝ (D₀ -ᵥ D₀), ∀ (hwF : w ∈ F),
            ψ ⟨w, hwF⟩ = 0 := by
          intro w hw
          refine Submodule.span_induction
            (fun u hu hwF ↦ ?_)
            (fun hwF ↦ by
              have h0 : (⟨0, hwF⟩ : F) = 0 := Subtype.ext rfl
              rw [h0, map_zero])
            (fun u₁ u₂ _ _ ih₁ ih₂ hwF ↦ by
              have hw₁ : u₁ ∈ F := hF_def ▸ ‹u₁ ∈ Submodule.span ℝ (D₀ -ᵥ D₀)›
              have hw₂ : u₂ ∈ F := hF_def ▸ ‹u₂ ∈ Submodule.span ℝ (D₀ -ᵥ D₀)›
              have hadd : (⟨u₁ + u₂, hwF⟩ : F) = ⟨u₁, hw₁⟩ + ⟨u₂, hw₂⟩ := Subtype.ext rfl
              rw [hadd, map_add, ih₁ hw₁, ih₂ hw₂, add_zero])
            (fun c u _ ih hwF ↦ by
              have hwu : u ∈ F := hF_def ▸ ‹u ∈ Submodule.span ℝ (D₀ -ᵥ D₀)›
              have hsmul : (⟨c • u, hwF⟩ : F) = c • ⟨u, hwu⟩ := Subtype.ext rfl
              rw [hsmul, map_smul, ih hwu, smul_zero])
            hw
          rcases hu with ⟨a, ha, b, hb, rfl⟩
          have hsub : (⟨a -ᵥ b, hwF⟩ : F) = ⟨a, hD₀_sub_F ha⟩ - ⟨b, hD₀_sub_F hb⟩ :=
            Subtype.ext rfl
          rw [hsub, map_sub, hψ_D₀ a ha, hψ_D₀ b hb, sub_zero]
        intro f
        have hf_span : (f : EuclideanSpace ℝ (Fin d)) ∈ Submodule.span ℝ (D₀ -ᵥ D₀) := by
          rw [← vectorSpan_def, hF_def]
          exact f.2
        exact hspan_aux (f : EuclideanSpace ℝ (Fin d)) hf_span f.2
      apply hφ_ne
      ext u
      have h1 := hψ_F (E.subtype (ιE u))
      have hproj_id : E.orthogonalProjectionOnto (E.subtype (ιE u)) = ιE u :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (ιE u)
      simpa [ψ, hproj_id] using h1
    have hy₀_F : y - x₀ ∈ F := hD₀_sub_F
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀)
    have hlin_zero : ∀ r : F, r ∈ radF →
        ⟪w₀, (r : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
      intro r hr
      have hbound : ∀ t : ℝ, t * ⟪w₀, (r : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          -(fitzpatrickS S G₀ (y - x₀)).toReal + ⟪w₀, y - x₀⟫_ℝ := by
        intro t
        have htr_D₀ : (t • r : EuclideanSpace ℝ (Fin d)) ∈ D₀ := by
          have h0 : fitzpatrickS S G₀ (t • r : EuclideanSpace ℝ (Fin d)) ≤ 0 := by
            rw [fitzpatrickS_def]
            refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
            have hxF := hG₀_sub_F hxG₀
            have h1 : pseudoInner S x (t • r : EuclideanSpace ℝ (Fin d)) = 0 := by
              rw [pseudoInner_smul_right, pseudoInner_symm hS.isSymm,
                show pseudoInner S ↑r x = 0 from hradF_prop r ⟨x, hxF⟩ hr, mul_zero]
            have h2 : 0 ≤ pseudoSq S x := by
              have := hG₀_max.1 x hxG₀ 0 h0G₀
              simpa using this
            rw [h1, ← EReal.coe_zero, EReal.coe_le_coe_iff]
            linarith
          intro htop
          rw [htop] at h0
          exact absurd h0 (not_le.mpr (EReal.coe_lt_top 0))
        have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀ htr_D₀
        simp only [innerₗ_apply_apply] at hsub_ineq
        have htr_nonpos : (fitzpatrickS S G₀ (t • r : EuclideanSpace ℝ (Fin d))).toReal ≤ 0 := by
          have hle0 : fitzpatrickS S G₀ (t • r : EuclideanSpace ℝ (Fin d)) ≤ 0 := by
            rw [fitzpatrickS_def]
            refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
            have hxF := hG₀_sub_F hxG₀
            have h1 : pseudoInner S x (t • r : EuclideanSpace ℝ (Fin d)) = 0 := by
              rw [pseudoInner_smul_right, pseudoInner_symm hS.isSymm,
                show pseudoInner S ↑r x = 0 from hradF_prop r ⟨x, hxF⟩ hr, mul_zero]
            have h2 : 0 ≤ pseudoSq S x := by
              have := hG₀_max.1 x hxG₀ 0 h0G₀
              simpa using this
            rw [h1, ← EReal.coe_zero, EReal.coe_le_coe_iff]
            linarith
          exact EReal.toReal_le_toReal hle0
            (fitzpatrickS_ne_bot ⟨0, h0G₀⟩ _) (EReal.coe_ne_top 0)
        have hinner_split : ⟪(t • r : EuclideanSpace ℝ (Fin d)) - (y - x₀), w₀⟫_ℝ =
            t * ⟪w₀, (r : EuclideanSpace ℝ (Fin d))⟫_ℝ - ⟪w₀, y - x₀⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left,
            real_inner_comm (r : EuclideanSpace ℝ (Fin d)) w₀,
            real_inner_comm (y - x₀) w₀]
        linarith
      by_contra hne_r
      set M₀ : ℝ := -(fitzpatrickS S G₀ (y - x₀)).toReal + ⟪w₀, y - x₀⟫_ℝ
      have h1 := hbound ((|M₀| + 1) / ⟪w₀, (r : EuclideanSpace ℝ (Fin d))⟫_ℝ)
      rw [div_mul_cancel₀ _ hne_r] at h1
      linarith [le_abs_self M₀]
    obtain ⟨ry, hry, hry_eq⟩ := hemb_adj_rad (y - x₀) hy₀_F
    have hfitz_y_emb : fitzpatrickS S G₀ (embE (adjE (y - x₀))) =
        fitzpatrickS S G₀ (y - x₀) := by
      apply le_antisymm
      · rw [fitzpatrickS_def]
        refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
        have hxF := hG₀_sub_F hxG₀
        rw [hry_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype ry),
          show pseudoInner S (F.subtype ry) x = 0 from hradF_prop ry ⟨x, hxF⟩ hry,
          add_zero]
        exact le_fitzpatrickS hxG₀ (y - x₀)
      · rw [fitzpatrickS_def]
        refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
        have hxF := hG₀_sub_F hxG₀
        have h3 : pseudoInner S x (y - x₀) = pseudoInner S x (embE (adjE (y - x₀))) := by
          rw [hry_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype ry),
            show pseudoInner S (F.subtype ry) x = 0 from hradF_prop ry ⟨x, hxF⟩ hry,
            add_zero]
        rw [h3]
        exact le_fitzpatrickS hxG₀ (embE (adjE (y - x₀)))
    have hw₀_E : adjE w₀ ∈ subdiff (fitzpatrickS SE GE) (adjE (y - x₀)) := by
      rw [subdiff_def]
      have hbot_E := fitzpatrickS_ne_bot (S := SE) hGE_max.nonempty
      have hy_top_E : fitzpatrickS SE GE (adjE (y - x₀)) ≠ ⊤ := by
        rw [hfitz_E, hfitz_y_emb]
        exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀
      refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
        (innerₗ (EuclideanSpace ℝ (Fin k))) hbot_E hy_top_E).mpr fun u hu ↦ ?_
      have hemb_u : embE u ∈ D₀ := by
        change fitzpatrickS S G₀ (embE u) ≠ ⊤
        rwa [← hfitz_E]
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀ hemb_u
      simp only [innerₗ_apply_apply] at h1 ⊢
      rw [hfitz_E u, hfitz_E (adjE (y - x₀)), hfitz_y_emb]
      have hzero_ry : ⟪F.subtype ry, w₀⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hlin_zero ry hry
      have hinner_eq : ⟪u - adjE (y - x₀), adjE w₀⟫_ℝ = ⟪embE u - (y - x₀), w₀⟫_ℝ := by
        rw [← hadj_inner, map_sub embE, hry_eq,
          show embE u - ((y - x₀) + F.subtype ry) =
            (embE u - (y - x₀)) - F.subtype ry by abel,
          inner_sub_left, hzero_ry, sub_zero]
      linarith
    have hE_thm := ((subdifferential_fitzpatrickS_of_nonempty_interior
      (m := sigPos SE.toQuadraticForm') hSE_pe hGE_max hne_E).1
      (adjE (y - x₀)) ⟨adjE w₀, hw₀_E⟩).subset hw₀_E
    rcases hE_thm with ⟨wE, hwE_cl, nE, hnE_nc, hw₀_split⟩
    set K₀ := closure (convexHull ℝ (S.toEuclideanLin '' sProj S G₀ (y - x₀)))
    set N₀ := Optimization.normalCone (closure D₀) (y - x₀)
    have hK₀_conv : Convex ℝ K₀ := (convex_convexHull ℝ _).closure
    have hN₀_conv : Convex ℝ N₀ := Optimization.convex_normalCone (closure D₀) (y - x₀)
    have hN₀_add : ∀ a ∈ N₀, ∀ b ∈ N₀, a + b ∈ N₀ := fun a ha b hb ↦ by
      rw [Optimization.mem_normalCone_iff] at ha hb ⊢
      refine ⟨ha.1, fun z hz ↦ ?_⟩
      rw [inner_add_left]
      linarith [ha.2 z hz, hb.2 z hz]
    have hwE_mem : embE wE ∈ K₀ + N₀ := by
      have hset_sub : (embE ∘ SE.toEuclideanLin) '' sProj SE GE (adjE (y - x₀)) ⊆
          K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
        rintro _ ⟨u, hu_proj, rfl⟩
        rw [mem_sProj_iff] at hu_proj
        rcases hu_proj.1 with ⟨x, hxG₀, rfl⟩
        have hxF := hG₀_sub_F hxG₀
        have hx_proj : x ∈ sProj S G₀ (y - x₀) := by
          rw [mem_sProj_iff]
          refine ⟨hxG₀, ?_⟩
          have h1 := hu_proj.2
          rw [hfitz_E, hfitz_y_emb] at h1
          have h_in1 : pseudoInner SE (adjE (y - x₀)) (adjE x) = pseudoInner S (y - x₀) x := by
            rw [pseudoInner_symm hSE_symm, h_emb_adj_S x (y - x₀) hxF hy₀_F,
              pseudoInner_symm hS.isSymm]
          have h_in2 : pseudoSq SE (adjE x) = pseudoSq S x :=
            h_emb_adj_S x x hxF hxF
          rwa [h_in1, h_in2] at h1
        have horth_diff : embE (SE.toEuclideanLin (adjE x)) - S.toEuclideanLin x ∈
            (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [SetLike.mem_coe, Submodule.mem_orthogonal]
          intro z hzF
          have h_comm : ⟪z, embE (SE.toEuclideanLin (adjE x))⟫_ℝ =
              ⟪embE (SE.toEuclideanLin (adjE x)), z⟫_ℝ := real_inner_comm _ _
          rw [inner_sub_right, h_comm, hadj_inner]
          have h1 : ⟪SE.toEuclideanLin (adjE x), adjE z⟫_ℝ =
              pseudoInner SE (adjE z) (adjE x) := real_inner_comm _ _
          have h2 : ⟪z, S.toEuclideanLin x⟫_ℝ = pseudoInner S z x := rfl
          rw [h1, h2, h_emb_adj_S z x hzF hxF, sub_self]
        exact ⟨S.toEuclideanLin x, subset_closure (subset_convexHull ℝ _ ⟨x, hx_proj, rfl⟩),
          embE (SE.toEuclideanLin (adjE x)) - S.toEuclideanLin x, horth_diff,
          add_sub_cancel _ _⟩
      have hconv_E : embE '' convexHull ℝ
          (SE.toEuclideanLin '' sProj SE GE (adjE (y - x₀))) ⊆
          K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [LinearMap.image_convexHull embE, ← image_comp]
        exact convexHull_min hset_sub (hK₀_conv.add Fᗮ.convex)
      have hcl_KF : IsClosed (K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d)))) :=
        isClosed_closure_convexHull_image_sProj_add_orthogonal
          hS.isSymm hG₀_max hG₀_sub_F hy₀_F
      have hwE_in : embE wE ∈ K₀ + (Fᗮ : Set (EuclideanSpace ℝ (Fin d))) := by
        have hmem_cl : embE wE ∈ closure
            (embE '' convexHull ℝ (SE.toEuclideanLin '' sProj SE GE (adjE (y - x₀)))) :=
          image_closure_subset_closure_image
            (LinearMap.continuous_of_finiteDimensional embE) ⟨wE, hwE_cl, rfl⟩
        exact hcl_KF.closure_subset_iff.mpr hconv_E hmem_cl
      rcases hwE_in with ⟨k₁, hk₁, f₁, hf₁, h_eq⟩
      exact ⟨k₁, hk₁, f₁, hF_orth_normal hf₁, h_eq⟩
    have hnE_lift : embE nE + (w₀ - embE (adjE w₀)) ∈ N₀ := by
      have horth_w₀ : w₀ - embE (adjE w₀) ∈ N₀ := by
        apply hF_orth_normal
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro z hzF
        obtain ⟨rz, hrz, hrz_eq⟩ := hemb_adj_rad z hzF
        have hz_eq : z = embE (adjE z) - F.subtype rz := eq_sub_of_add_eq hrz_eq.symm
        have hw₀_rz : ⟪F.subtype rz, w₀⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hlin_zero rz hrz
        have horth_Er' : ⟪F.subtype rz, embE (adjE w₀)⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal radF (E.subtype (ιE (adjE w₀)))).mp
            (hE_def ▸ (ιE (adjE w₀)).2) (radF.subtype ⟨rz, hrz⟩) hrz
        rw [hz_eq, inner_sub_left, inner_sub_right, hadj_inner, hadj_inner, hadjE_embE,
          sub_self, zero_sub, neg_eq_zero, inner_sub_right, hw₀_rz,
          zero_sub, neg_eq_zero, horth_Er']
      have hemb_nE : embE nE ∈ N₀ := by
        rw [Optimization.mem_normalCone_iff,
          closure_dom_subdiff_eq_closure_dom_fitzpatrickS
            (m := sigPos SE.toQuadraticForm') hSE_pe hGE_max] at hnE_nc
        rw [Optimization.mem_normalCone_iff]
        have hy₀_cl : y - x₀ ∈ closure D₀ :=
          subset_closure (TauCeti.ne_top_of_mem_subdifferential
            (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀)
        refine ⟨hy₀_cl, fun z hz ↦ ?_⟩
        obtain ⟨zn, hzn_D₀, hzn_lim⟩ := mem_closure_iff_seq_limit.mp hz
        have hadj_cl : adjE z ∈ closure {u : EuclideanSpace ℝ (Fin k) |
            fitzpatrickS SE GE u ≠ ⊤} := by
          refine mem_closure_iff_seq_limit.mpr ⟨fun m ↦ adjE (zn m), fun m ↦ ?_,
            (LinearMap.continuous_of_finiteDimensional adjE).tendsto z |>.comp hzn_lim⟩
          rw [Set.mem_ofPred_eq]
          have h := hfitz_E (adjE (zn m))
          obtain ⟨rm, hrm, hrm_eq⟩ := hemb_adj_rad (zn m) (hD₀_sub_F (hzn_D₀ m))
          have hfitz_eq : fitzpatrickS S G₀ (embE (adjE (zn m))) =
              fitzpatrickS S G₀ (zn m) := by
            apply le_antisymm
            · rw [fitzpatrickS_def]
              refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
              have hxF := hG₀_sub_F hxG₀
              have h1' : pseudoInner S x (embE (adjE (zn m))) = pseudoInner S x (zn m) := by
                rw [hrm_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype rm),
                  show pseudoInner S (F.subtype rm) x = 0 from hradF_prop rm ⟨x, hxF⟩ hrm,
                  add_zero]
              rw [h1']
              exact le_fitzpatrickS hxG₀ (zn m)
            · rw [fitzpatrickS_def]
              refine iSup_le fun x ↦ iSup_le fun hxG₀ ↦ ?_
              have hxF := hG₀_sub_F hxG₀
              have h1' : pseudoInner S x (zn m) = pseudoInner S x (embE (adjE (zn m))) := by
                rw [hrm_eq, pseudoInner_add_right, pseudoInner_symm hS.isSymm x (F.subtype rm),
                  show pseudoInner S (F.subtype rm) x = 0 from hradF_prop rm ⟨x, hxF⟩ hrm,
                  add_zero]
              rw [h1', hrm_eq]
              exact le_fitzpatrickS hxG₀ (zn m + F.subtype rm)
          rw [h, hfitz_eq]
          exact hzn_D₀ m
        rw [hadj_inner, map_sub]
        exact hnE_nc.2 (adjE z) hadj_cl
      exact hN₀_add _ hemb_nE _ horth_w₀
    have hw₀_decomp : w₀ = embE wE + (embE nE + (w₀ - embE (adjE w₀))) := by
      have h1 : embE (adjE w₀) = embE wE + embE nE := by
        rw [← hw₀_split, map_add]
      rw [h1]
      abel
    obtain ⟨k₁, hk₁, n₁, hn₁, hk₁_eq⟩ := hwE_mem
    dsimp only at hk₁_eq
    refine ⟨k₁, hk₁, n₁ + (embE nE + (w₀ - embE (adjE w₀))),
      hN₀_add _ hn₁ _ hnE_lift, ?_⟩
    conv_rhs => rw [hw₀_decomp]
    change k₁ + (n₁ + (embE nE + (w₀ - embE (adjE w₀)))) =
      embE wE + (embE nE + (w₀ - embE (adjE w₀)))
    rw [← add_assoc, hk₁_eq]

/-- **Theorem 14 (`\label{th:14}`) — general case (`\eqref{eq:30}`)**:
For any $S \in \mathcal{S}^d_m$, $G \in \mathfrak{M}(S)$, and
$y \in \mathrm{dom} \partial \psi_G$,
$$\partial \psi_G(y) = \overline{\mathrm{conv}}\{S P_G(y)\} +
  N_{\overline{\mathrm{dom} \psi_G}}(y).$$ -/
theorem subdifferential_fitzpatrickS_eq_closure_convexHull_add_normalCone
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy_sub : (subdiff (fitzpatrickS S G) y).Nonempty) :
    subdiff (fitzpatrickS S G) y =
      closure (convexHull ℝ (S.toEuclideanLin '' sProj S G y)) +
        Optimization.normalCone (closure {z | fitzpatrickS S G z ≠ ⊤}) y := by
  refine Subset.antisymm ?_
    (closure_convexHull_image_sProj_add_normalCone_subset_subdiff hS hG y)
  by_cases hne : (interior {z | fitzpatrickS S G z ≠ ⊤}).Nonempty
  · have hsub := ((subdifferential_fitzpatrickS_of_nonempty_interior hS hG hne).1 y hy_sub).subset
    rwa [closure_dom_subdiff_eq_closure_dom_fitzpatrickS hS hG] at hsub
  · obtain ⟨x₀, hx₀G⟩ := hG.nonempty
    let G₀ : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ x - x₀) '' G
    have h0G₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ G₀ := ⟨x₀, hx₀G, sub_self x₀⟩
    have hG₀_max : IsMaximalSMonotone S G₀ := by
      refine ⟨fun u hu v hv ↦ ?_, fun H hH hG₀H ↦ ?_⟩
      · rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨z, hz, rfl⟩
        have hsub : (x - x₀) - (z - x₀) = x - z := sub_sub_sub_cancel_right x z x₀
        rw [hsub]
        exact hG.1 _ hx _ hz
      · have hH_shift : IsSMonotone S ((fun u ↦ u + x₀) '' H) := by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          have hsub : (u + x₀) - (v + x₀) = u - v := add_sub_add_right_eq_sub u v x₀
          rw [hsub]
          exact hH _ hu _ hv
        have hG_sub : G ⊆ (fun u ↦ u + x₀) '' H := fun x hxG ↦
          ⟨x - x₀, hG₀H ⟨x, hxG, rfl⟩, sub_add_cancel x x₀⟩
        have heq_shift := hG.eq_of_subset hH_shift hG_sub
        refine Subset.antisymm (fun u huH ↦ ?_) hG₀H
        have hmem : u + x₀ ∈ G := heq_shift ▸ ⟨u, huH, rfl⟩
        exact ⟨u + x₀, hmem, add_sub_cancel_right u x₀⟩
    have hdom_shift : {z | fitzpatrickS S G z ≠ ⊤} =
        (fun w ↦ w + x₀) '' {w | fitzpatrickS S G₀ w ≠ ⊤} := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_image]
      constructor
      · intro hz
        refine ⟨z - x₀, ?_, sub_add_cancel z x₀⟩
        intro htop
        have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ z
        rw [htop] at h
        rw [← EReal.coe_toReal hz (fitzpatrickS_ne_bot (S := S) hG.nonempty z),
          ← EReal.coe_sub] at h
        exact EReal.top_ne_coe _ h
      · rintro ⟨w, hw, rfl⟩
        have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ (w + x₀)
        rw [add_sub_cancel_right] at h
        rw [h] at hw
        intro htop
        rw [htop] at hw
        exact hw (EReal.top_sub_coe _)
    have hproj_shift : sProj S G y = (fun x ↦ x + x₀) '' sProj S G₀ (y - x₀) := by
      ext x
      simp only [mem_sProj_iff, mem_image]
      constructor
      · rintro ⟨hxG, heq⟩
        refine ⟨x - x₀, ⟨⟨x, hxG, rfl⟩, ?_⟩, sub_add_cancel x x₀⟩
        rw [fitzpatrickS_vsub_singleton hS.isSymm G x₀ y, heq, ← EReal.coe_sub,
          EReal.coe_eq_coe_iff]
        rw [pseudoInner_sub_right, pseudoInner_sub_left, pseudoInner_sub_left,
          pseudoSq_sub hS.isSymm, pseudoInner_symm hS.isSymm x₀ x,
          pseudoInner_symm hS.isSymm x₀ y, pseudoSq_def S x₀]
        ring
      · rintro ⟨u, ⟨⟨x, hxG, hxu⟩, heq⟩, rfl⟩
        have hx_eq : u + x₀ = x := by rw [← hxu, sub_add_cancel]
        rw [hx_eq]
        refine ⟨hxG, ?_⟩
        rw [fitzpatrickS_vsub_singleton hS.isSymm G x₀ y, ← hxu] at heq
        have hbot_y := fitzpatrickS_ne_bot (S := S) hG.nonempty y
        rcases eq_or_ne (fitzpatrickS S G y) ⊤ with hyt | hyt
        · rw [hyt, EReal.top_sub_coe] at heq
          exact absurd heq (EReal.top_ne_coe _)
        · rw [← EReal.coe_toReal hyt hbot_y, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
          rw [← EReal.coe_toReal hyt hbot_y, EReal.coe_eq_coe_iff]
          rw [pseudoInner_sub_right, pseudoInner_sub_left, pseudoInner_sub_left,
            pseudoSq_sub hS.isSymm, pseudoInner_symm hS.isSymm x₀ x,
            pseudoInner_symm hS.isSymm x₀ y, pseudoSq_def S x₀] at heq
          linarith
    have hsubdiff_shift : subdiff (fitzpatrickS S G) y =
        (fun w ↦ w + S.toEuclideanLin x₀) '' subdiff (fitzpatrickS S G₀) (y - x₀) := by
      ext z
      simp only [subdiff_def, mem_image]
      have hbot := fitzpatrickS_ne_bot (S := S) hG.nonempty
      have hbot₀ := fitzpatrickS_ne_bot (S := S) hG₀_max.nonempty
      have hy_top : fitzpatrickS S G y ≠ ⊤ := by
        obtain ⟨w₀, hw₀⟩ := hy_sub
        exact TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hw₀
      have hy₀_top : fitzpatrickS S G₀ (y - x₀) ≠ ⊤ := by
        intro htop
        have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ y
        rw [htop] at h
        rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub] at h
        exact EReal.top_ne_coe _ h
      constructor
      · intro hz
        refine ⟨z - S.toEuclideanLin x₀, ?_, sub_add_cancel z _⟩
        refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
          (innerₗ (EuclideanSpace ℝ (Fin d))) hbot₀ hy₀_top).mpr fun u hu ↦ ?_
        have hu' : u + x₀ ∈ {w | fitzpatrickS S G w ≠ ⊤} := by
          rw [hdom_shift]
          exact ⟨u, hu, rfl⟩
        have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin d))) hz hu'
        simp only [innerₗ_apply_apply] at h1 ⊢
        have hval_u : (fitzpatrickS S G₀ u).toReal =
            (fitzpatrickS S G (u + x₀)).toReal -
              (pseudoInner S x₀ (u + x₀) - (1 / 2 : ℝ) * pseudoSq S x₀) := by
          have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ (u + x₀)
          rw [add_sub_cancel_right] at h
          rw [← EReal.coe_toReal hu' (hbot (u + x₀)), ← EReal.coe_sub] at h
          rw [h, EReal.toReal_coe]
        have hval_y : (fitzpatrickS S G₀ (y - x₀)).toReal =
            (fitzpatrickS S G y).toReal -
              (pseudoInner S x₀ y - (1 / 2 : ℝ) * pseudoSq S x₀) := by
          have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ y
          rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub] at h
          rw [h, EReal.toReal_coe]
        rw [hval_u, hval_y]
        have hsub_vec : u - (y - x₀) = (u + x₀) - y := by abel
        rw [hsub_vec, inner_sub_right]
        have hSx₀ : ⟪(u + x₀) - y, S.toEuclideanLin x₀⟫_ℝ =
            pseudoInner S x₀ (u + x₀) - pseudoInner S x₀ y := by
          rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm,
            pseudoInner_sub_right]
        linarith
      · rintro ⟨w, hw, rfl⟩
        refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
          (innerₗ (EuclideanSpace ℝ (Fin d))) hbot hy_top).mpr fun x' hx' ↦ ?_
        have hx'₀ : x' - x₀ ∈ {u | fitzpatrickS S G₀ u ≠ ⊤} := by
          intro htop
          have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ x'
          rw [htop] at h
          rw [← EReal.coe_toReal hx' (hbot x'), ← EReal.coe_sub] at h
          exact EReal.top_ne_coe _ h
        have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin d))) hw hx'₀
        simp only [innerₗ_apply_apply] at h1 ⊢
        have hval_x : (fitzpatrickS S G₀ (x' - x₀)).toReal =
            (fitzpatrickS S G x').toReal -
              (pseudoInner S x₀ x' - (1 / 2 : ℝ) * pseudoSq S x₀) := by
          have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ x'
          rw [← EReal.coe_toReal hx' (hbot x'), ← EReal.coe_sub] at h
          rw [h, EReal.toReal_coe]
        have hval_y : (fitzpatrickS S G₀ (y - x₀)).toReal =
            (fitzpatrickS S G y).toReal -
              (pseudoInner S x₀ y - (1 / 2 : ℝ) * pseudoSq S x₀) := by
          have h := fitzpatrickS_vsub_singleton hS.isSymm G x₀ y
          rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub] at h
          rw [h, EReal.toReal_coe]
        rw [hval_x, hval_y] at h1
        have hsub_vec : x' - x₀ - (y - x₀) = x' - y := sub_sub_sub_cancel_right x' y x₀
        rw [hsub_vec] at h1
        rw [inner_add_right]
        have hSx₀ : ⟪x' - y, S.toEuclideanLin x₀⟫_ℝ =
            pseudoInner S x₀ x' - pseudoInner S x₀ y := by
          rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm,
            pseudoInner_sub_right]
        linarith
    have hG₀_case := subdifferential_fitzpatrickS_subset_of_zero_mem hS hG₀_max h0G₀ y x₀ (by
      obtain ⟨z, hz⟩ := hy_sub
      rw [hsubdiff_shift] at hz
      rcases hz with ⟨w, hw, _⟩
      exact ⟨w, hw⟩)
    intro z hz
    rw [hsubdiff_shift] at hz
    rcases hz with ⟨w, hw, rfl⟩
    obtain ⟨w₁, hw₁, n₁, hn₁, rfl⟩ := hG₀_case hw
    refine ⟨w₁ + S.toEuclideanLin x₀, ?_, n₁, ?_, add_right_comm _ _ _⟩
    · let hT₁ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
        Homeomorph.addLeft (S.toEuclideanLin x₀)
      have himg : S.toEuclideanLin '' sProj S G y =
          (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d))
            (S.toEuclideanLin x₀)).toAffineMap ''
            (S.toEuclideanLin '' sProj S G₀ (y - x₀)) := by
        rw [hproj_shift, ← image_comp, ← image_comp]
        refine image_congr fun u _ ↦ ?_
        simp [map_add, add_comm]
      have hconv_img : (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d))
            (S.toEuclideanLin x₀)).toAffineMap ''
            convexHull ℝ (S.toEuclideanLin '' sProj S G₀ (y - x₀)) =
          hT₁ '' convexHull ℝ (S.toEuclideanLin '' sProj S G₀ (y - x₀)) := rfl
      rw [himg, ← AffineMap.image_convexHull, hconv_img, ← Homeomorph.image_closure hT₁]
      exact ⟨w₁, hw₁, add_comm _ _⟩
    · rw [Optimization.mem_normalCone_iff] at hn₁ ⊢
      let hT₀ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
        Homeomorph.addRight x₀
      have hcl_dom : closure {u | fitzpatrickS S G u ≠ ⊤} =
          hT₀ '' closure {u | fitzpatrickS S G₀ u ≠ ⊤} := by
        have hdom₀ : {u | fitzpatrickS S G u ≠ ⊤} =
            hT₀ '' {u | fitzpatrickS S G₀ u ≠ ⊤} := hdom_shift
        rw [hdom₀, ← Homeomorph.image_closure hT₀]
      refine ⟨?_, fun z' hz' ↦ ?_⟩
      · rw [hcl_dom]
        exact ⟨y - x₀, hn₁.1, sub_add_cancel y x₀⟩
      · rw [hcl_dom] at hz'
        rcases hz' with ⟨u', hu', rfl⟩
        have hsub_eq : (u' + x₀) - y = u' - (y - x₀) := by abel
        rw [Homeomorph.coe_addRight, hsub_eq]
        exact hn₁.2 u' hu'

end GeneralSubdifferential

end Papers.arxiv_2209_04664
