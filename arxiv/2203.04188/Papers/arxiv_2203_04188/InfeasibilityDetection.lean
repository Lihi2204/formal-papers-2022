module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Behçet Açıkmeşe,
   Ufuk Topcu, "Extrapolated Proportional-Integral Projected Gradient Method for Conic
   Optimization", arXiv:2203.04188, https://arxiv.org/abs/2203.04188. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04188.AveragedOperator

/-!
# Asymptotic Infeasibility Detection and Optimality of `xPIPG` (`arXiv:2203.04188`)

Formalizes Theorem 1 (`thm: inf detect`, `method.tex:69-89`) and its complete proof in Appendix B
(`appendix/thm.tex:1-155`), together with the Banjac–Lygeros asymptotic projection decomposition
(\cite[Lem. 3.2]{banjac2021asymptotic}) and the primal/dual infeasibility detection corollaries
(`method.tex:95-100`).

## Main declarations

- `Papers.arxiv_2203_04188.sub_proj_mem_polarCone_recessionCone`,
  `Papers.arxiv_2203_04188.sub_proj_polarCone_mem_cone`,
  `Papers.arxiv_2203_04188.inner_proj_sub_self_of_isConvexCone`,
  `Papers.arxiv_2203_04188.asymptotic_proj_recession_decomp`:
  Banjac–Lygeros asymptotic projection and Moreau recession decomposition
  (\cite[Lem. 3.2]{banjac2021asymptotic}, `appendix/thm.tex:54-81`).
- `Papers.arxiv_2203_04188.xpipg_z_normalCone_mem`,
  `Papers.arxiv_2203_04188.xpipg_w_normalCone_mem`,
  `Papers.arxiv_2203_04188.xpipg_z_setDist_le`,
  `Papers.arxiv_2203_04188.xpipg_w_setDist_le`:
  normal-cone inclusions and point-to-set distance bounds (`appendix/thm.tex:19-41`,
  Eqs. (20)–(22)).
- `Papers.arxiv_2203_04188.xpipg_infeasibility_detection`:
  **Theorem 1** (`method.tex:69-89`, `thm: inf detect`, proved in Appendix B
  `appendix/thm.tex:1-155`).
- `Papers.arxiv_2203_04188.isPrimalInfeasibilityProof_of_xpipg_wBar_ne_zero`,
  `Papers.arxiv_2203_04188.isDualInfeasibilityProof_of_xpipg_zBar_ne_zero`:
  primal and dual infeasibility certificate corollaries (`method.tex:99-100`).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_04188

/-! ### Asymptotic projection decomposition (`\cite[Lem. 3.2]{banjac2021asymptotic}`) -/

section AsymptoticProjection

variable {p : Type*} [Fintype p]

/-- Equation (27a) (`appendix/thm.tex:57`, `eqn: proj diff`): for a nonempty closed convex set
`D ⊆ ℝ^p` and any `zHat ∈ ℝ^p`, `zHat - π_D[zHat] ∈ (rec D)^∘`. -/
theorem sub_proj_mem_polarCone_recessionCone {D : Set (EuclideanSpace ℝ p)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    (zHat : EuclideanSpace ℝ p) :
    zHat - proj D zHat ∈ polarCone (recessionCone D) := by
  rw [mem_polarCone_iff]
  intro y hy
  have hz : proj D zHat ∈ D := proj_mem hne hclosed hconv zHat
  have hyz : y + proj D zHat ∈ D := mem_recessionCone_iff.mp hy (proj D zHat) hz
  have hvi := inner_sub_proj_le_zero hne hclosed hconv zHat hyz
  rwa [add_sub_cancel_right] at hvi

/-- Equation (27a) for a nonempty closed convex cone `K` (`appendix/thm.tex:57`, `eqn: proj diff`):
`wHat - π_{K^∘}[wHat] ∈ K`. -/
theorem sub_proj_polarCone_mem_cone {K : Set (EuclideanSpace ℝ p)}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hK : IsConvexCone K)
    (wHat : EuclideanSpace ℝ p) :
    wHat - proj (polarCone K) wHat ∈ K := by
  have hmem := sub_proj_mem_polarCone_recessionCone (nonempty_polarCone K) (isClosed_polarCone K)
    (isConvexCone_polarCone K).convex wHat
  rwa [recessionCone_of_isConvexCone (isConvexCone_polarCone K) (nonempty_polarCone K),
    polarCone_polarCone hne hclosed hK] at hmem

/-- For any nonempty closed convex cone `C` and any `x ∈ ℝ^p`,
`⟪π_C[x], x - π_C[x]⟫ = 0`. -/
theorem inner_proj_sub_self_of_isConvexCone {C : Set (EuclideanSpace ℝ p)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hC : IsConvexCone C)
    (x : EuclideanSpace ℝ p) :
    ⟪proj C x, x - proj C x⟫_ℝ = 0 := by
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ C, c • u ∈ C := fun c hc u hu ↦ hC.smul_mem hu hc
  have hadd : proj C x + Optimization.metricProj (Optimization.polarCone C) x = x := by
    rw [proj_def]
    exact Optimization.add_polarCone_metricProj_eq_self hne hclosed hC.convex hcone x
  have hsub : x - proj C x = Optimization.metricProj (Optimization.polarCone C) x := by
    nth_rw 1 [← hadd]
    rw [add_sub_cancel_left]
  rw [hsub, proj_def]
  exact Optimization.inner_metricProj_polarCone_metricProj hne hclosed hC.convex hcone x

/-- Banjac–Lygeros asymptotic projection lemma (\cite[Lem. 3.2]{banjac2021asymptotic},
`appendix/thm.tex:58-81`, Eqs. (27b)–(27e), (28), (29)): if `D` is nonempty, closed, and convex,
`z j = π_D[zHat j]`, `zHat j / j → zHatLim`, and `z j / j → zBar`, then:
1. `zBar ∈ rec D`,
2. `zHatLim - zBar ∈ (rec D)^∘`,
3. `⟪zBar, zHatLim - zBar⟫ = 0`,
4. `zBar = π_{rec D}[zHatLim]` and `zHatLim - zBar = π_{(rec D)^∘}[zHatLim]`. -/
theorem asymptotic_proj_recession_decomp {D : Set (EuclideanSpace ℝ p)}
    (hne : D.Nonempty) (hclosed : IsClosed D) (hconv : Convex ℝ D)
    {zHat z : ℕ → EuclideanSpace ℝ p} (hz : ∀ j : ℕ, z j = proj D (zHat j))
    {zHatLim zBar : EuclideanSpace ℝ p}
    (hHat : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • zHat j) atTop (𝓝 zHatLim))
    (hzLim : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • z j) atTop (𝓝 zBar)) :
    zBar ∈ recessionCone D ∧
      zHatLim - zBar ∈ polarCone (recessionCone D) ∧
      ⟪zBar, zHatLim - zBar⟫_ℝ = 0 ∧
      zBar = proj (recessionCone D) zHatLim ∧
      zHatLim - zBar = proj (polarCone (recessionCone D)) zHatLim := by
  have hzBar_rec : zBar ∈ recessionCone D := by
    rw [mem_recessionCone_iff]
    intro x hx
    let c : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    have hc_zero : Tendsto c atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j ↦ one_div _
    have hratio : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ * (j : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j : ℕ ↦ 1 - ((j : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hc_zero
      rw [sub_zero] at h1
      refine h1.congr fun j ↦ ?_
      have hpos : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hcz : Tendsto (fun j : ℕ ↦ c j • z j) atTop (𝓝 zBar) := by
      have h1 : Tendsto (fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹ * (j : ℝ)) • (((j : ℝ)⁻¹) • z j))
          atTop (𝓝 ((1 : ℝ) • zBar)) := hratio.smul hzLim
      rw [one_smul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hj0, mul_one]
    have hcomb_lim : Tendsto (fun j : ℕ ↦ (1 - c j) • x + c j • z j) atTop (𝓝 (zBar + x)) := by
      have h1 : Tendsto (fun j : ℕ ↦ (1 - c j) • x) atTop (𝓝 ((1 - 0 : ℝ) • x)) :=
        (tendsto_const_nhds.sub hc_zero).smul_const x
      rw [sub_zero, one_smul] at h1
      rw [add_comm zBar x]
      exact h1.add hcz
    have hcomb_mem : ∀ j : ℕ, (1 - c j) • x + c j • z j ∈ D := fun j ↦ by
      have hc_nonneg : 0 ≤ c j := by dsimp [c]; positivity
      have hc_le : c j ≤ 1 := by
        dsimp [c]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hzj : z j ∈ D := by rw [hz j]; exact proj_mem hne hclosed hconv (zHat j)
      exact hconv hx hzj (sub_nonneg.mpr hc_le) hc_nonneg (by ring)
    exact hclosed.mem_of_tendsto hcomb_lim (Eventually.of_forall hcomb_mem)
  have hdiff_lim : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • (zHat j - z j))
      atTop (𝓝 (zHatLim - zBar)) := by
    have h1 := hHat.sub hzLim
    exact h1.congr fun j ↦ (smul_sub ((j : ℝ)⁻¹) (zHat j) (z j)).symm
  have hdiff_polar : zHatLim - zBar ∈ polarCone (recessionCone D) := by
    refine (isClosed_polarCone (recessionCone D)).mem_of_tendsto hdiff_lim ?_
    refine Eventually.of_forall fun j ↦ ?_
    have h1 : zHat j - z j ∈ polarCone (recessionCone D) := by
      rw [hz j]
      exact sub_proj_mem_polarCone_recessionCone hne hclosed hconv (zHat j)
    exact (isConvexCone_polarCone (recessionCone D)).smul_mem h1
      (inv_nonneg.mpr (Nat.cast_nonneg j))
  have horth : ⟪zBar, zHatLim - zBar⟫_ℝ = 0 := by
    have hle : ⟪zBar, zHatLim - zBar⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact mem_polarCone_iff.mp hdiff_polar zBar hzBar_rec
    rcases hne with ⟨x₀, hx₀⟩
    have hge_seq : ∀ j : ℕ,
        ((j : ℝ)⁻¹) * ⟪x₀, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ ≤
          ⟪((j : ℝ)⁻¹) • z j, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ := fun j ↦ by
      have hvi : ⟪zHat j - z j, x₀ - z j⟫_ℝ ≤ 0 := by
        rw [hz j]
        exact inner_sub_proj_le_zero ⟨x₀, hx₀⟩ hclosed hconv (zHat j) hx₀
      rw [inner_sub_right, sub_nonpos] at hvi
      rw [real_inner_comm x₀ (zHat j - z j), real_inner_comm (z j) (zHat j - z j)] at hvi
      have hmul := mul_le_mul_of_nonneg_left hvi (sq_nonneg ((j : ℝ)⁻¹))
      calc ((j : ℝ)⁻¹) * ⟪x₀, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ
          = ((j : ℝ)⁻¹) ^ 2 * ⟪x₀, zHat j - z j⟫_ℝ := by rw [inner_smul_right]; ring
        _ ≤ ((j : ℝ)⁻¹) ^ 2 * ⟪z j, zHat j - z j⟫_ℝ := hmul
        _ = ⟪((j : ℝ)⁻¹) • z j, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ := by
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have hlhs : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) * ⟪x₀, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have hmul := h1.mul ((tendsto_const_nhds (x := x₀)).inner hdiff_lim)
      rwa [zero_mul] at hmul
    have hrhs : Tendsto (fun j : ℕ ↦ ⟪((j : ℝ)⁻¹) • z j, ((j : ℝ)⁻¹) • (zHat j - z j)⟫_ℝ)
        atTop (𝓝 ⟪zBar, zHatLim - zBar⟫_ℝ) := hzLim.inner hdiff_lim
    have hge : 0 ≤ ⟪zBar, zHatLim - zBar⟫_ℝ :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hge_seq)
    exact le_antisymm hle hge
  have hrec_cone := isConvexCone_recessionCone hconv
  have hdiff_opt_polar : zHatLim - zBar ∈ Optimization.polarCone (recessionCone D) := by
    rwa [← polarCone_eq_optimization_polarCone]
  have hmoreau := (Optimization.moreau_decomp_metricProj_iff
    ⟨0, zero_mem_recessionCone D⟩ (isClosed_recessionCone hclosed) hrec_cone.convex
    (fun c hc u hu ↦ hrec_cone.smul_mem hu hc)
    (z := zHatLim) (x := zBar) (y := zHatLim - zBar)).mpr
    ⟨hzBar_rec, hdiff_opt_polar, horth, (add_sub_cancel zBar zHatLim).symm⟩
  refine ⟨hzBar_rec, hdiff_polar, horth, ?_, ?_⟩
  · rw [proj_def]; exact hmoreau.1
  · rw [proj_def, polarCone_eq_optimization_polarCone]; exact hmoreau.2

end AsymptoticProjection

/-! ### Appendix B intermediate lemmas and Theorem 1 (`thm: inf detect`) -/

section TheoremInfeasibilityDetection

variable {n m : ℕ}

private lemma continuous_fstVec :
    Continuous (fstVec : EuclideanSpace ℝ (Fin n ⊕ Fin m) → EuclideanSpace ℝ (Fin n)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun ζ₁ ζ₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← fstVec_sub]
  have hsq : ‖fstVec (ζ₁ - ζ₂)‖ * ‖fstVec (ζ₁ - ζ₂)‖ ≤ ‖ζ₁ - ζ₂‖ * ‖ζ₁ - ζ₂‖ := by
    have h := norm_stackVec_sq (fstVec (ζ₁ - ζ₂)) (sndVec (ζ₁ - ζ₂))
    rw [stackVec_fstVec_sndVec] at h
    nlinarith [sq_nonneg ‖sndVec (ζ₁ - ζ₂)‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

private lemma continuous_sndVec :
    Continuous (sndVec : EuclideanSpace ℝ (Fin n ⊕ Fin m) → EuclideanSpace ℝ (Fin m)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun ζ₁ ζ₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sndVec_sub]
  have hsq : ‖sndVec (ζ₁ - ζ₂)‖ * ‖sndVec (ζ₁ - ζ₂)‖ ≤ ‖ζ₁ - ζ₂‖ * ‖ζ₁ - ζ₂‖ := by
    have h := norm_stackVec_sq (fstVec (ζ₁ - ζ₂)) (sndVec (ζ₁ - ζ₂))
    rw [stackVec_fstVec_sndVec] at h
    nlinarith [sq_nonneg ‖fstVec (ζ₁ - ζ₂)‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

private lemma continuous_matVec {p q : Type*} [Fintype p] [Finite q] (A : Matrix q p ℝ) :
    Continuous (matVec A) := by
  let _ := Fintype.ofFinite q
  exact (matVecLin A).continuous_of_finiteDimensional.congr (matVecLin_apply A)

/-- Equation (20a) (`appendix/thm.tex:23`, `eqn: z normal cone`). -/
theorem xpipg_z_normalCone_mem {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hasp : BasicAssumption P D K) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) (β ρ : ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
    let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
    let z := xpipgZ P H q g D K α β ρ ξ₀ η₀ j
    (1 / α) • (ξ - z) - matVec P ξ - q - matVec Hᵀ η ∈ normalCone D z := by
  intro ξ η z
  have hz_eq : z = proj D (xpipgZHat P H q g D K α β ρ ξ₀ η₀ j) :=
    xpipgZ_def P H q g D K α β ρ ξ₀ η₀ j
  have hmem := smul_sub_proj_mem_normalCone hasp.nonempty_D hasp.isClosed_D hasp.convex_D
    (one_div_nonneg.mpr hα.le) (xpipgZHat P H q g D K α β ρ ξ₀ η₀ j)
  rw [← hz_eq] at hmem
  have hrew : (1 / α) • (xpipgZHat P H q g D K α β ρ ξ₀ η₀ j - z) =
      (1 / α) • (ξ - z) - matVec P ξ - q - matVec Hᵀ η := by
    dsimp [ξ, η]
    rw [xpipgZHat_def, smul_sub, smul_sub, smul_smul, one_div_mul_cancel hα.ne', one_smul]
    ext i; simp; ring
  rwa [← hrew]

/-- Equation (20b) (`appendix/thm.tex:24`, `eqn: w normal cone`). -/
theorem xpipg_w_normalCone_mem (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) {β : ℝ} (hβ : 0 < β) (ρ : ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
    let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
    let z := xpipgZ P H q g D K α β ρ ξ₀ η₀ j
    let w := xpipgW P H q g D K α β ρ ξ₀ η₀ j
    (1 / β) • (η - w) + matVec H ((2 : ℝ) • z - ξ) - g ∈ normalCone (polarCone K) w := by
  intro ξ η z w
  have hw_eq : w = proj (polarCone K) (xpipgWHat P H q g D K α β ρ ξ₀ η₀ j) :=
    xpipgW_def P H q g D K α β ρ ξ₀ η₀ j
  have hmem := smul_sub_proj_mem_normalCone (nonempty_polarCone K) (isClosed_polarCone K)
    (isConvexCone_polarCone K).convex (one_div_nonneg.mpr hβ.le)
    (xpipgWHat P H q g D K α β ρ ξ₀ η₀ j)
  rw [← hw_eq] at hmem
  have hrew : (1 / β) • (xpipgWHat P H q g D K α β ρ ξ₀ η₀ j - w) =
      (1 / β) • (η - w) + matVec H ((2 : ℝ) • z - ξ) - g := by
    dsimp [ξ, η, z]
    rw [xpipgWHat_def, smul_sub, smul_add, smul_smul, one_div_mul_cancel hβ.ne', one_smul]
    ext i; simp; ring
  rwa [← hrew]

/-- Equation (21) (`appendix/thm.tex:28-33`, `eqn: z dist bound`). -/
theorem xpipg_z_setDist_le {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hasp : BasicAssumption P D K) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) (β ρ : ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
    let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
    let z := xpipgZ P H q g D K α β ρ ξ₀ η₀ j
    let w := xpipgW P H q g D K α β ρ ξ₀ η₀ j
    setDist (-matVec P z - q - matVec Hᵀ w) (normalCone D z) ≤
      ‖(1 / α) • (z - ξ) - matVec P (z - ξ) - matVec Hᵀ (w - η)‖ := by
  intro ξ η z w
  have hle := setDist_le_norm_sub (-matVec P z - q - matVec Hᵀ w)
    (xpipg_z_normalCone_mem hasp H q g hα β ρ ξ₀ η₀ j)
  have hdiff : (-matVec P z - q - matVec Hᵀ w) -
      ((1 / α) • (ξ - z) - matVec P ξ - q - matVec Hᵀ η) =
      (1 / α) • (z - ξ) - matVec P (z - ξ) - matVec Hᵀ (w - η) := by
    simp only [matVec_sub, smul_sub]
    ext i; simp; ring
  rwa [hdiff] at hle

/-- Equation (22) (`appendix/thm.tex:35-40`, `eqn: w dist bound`). -/
theorem xpipg_w_setDist_le (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) {β : ℝ} (hβ : 0 < β) (ρ : ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
    let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
    let z := xpipgZ P H q g D K α β ρ ξ₀ η₀ j
    let w := xpipgW P H q g D K α β ρ ξ₀ η₀ j
    setDist (matVec H z - g) (normalCone (polarCone K) w) ≤
      ‖(1 / β) • (w - η) - matVec H (z - ξ)‖ := by
  intro ξ η z w
  have hle := setDist_le_norm_sub (matVec H z - g)
    (xpipg_w_normalCone_mem P H q g D K α hβ ρ ξ₀ η₀ j)
  have hdiff : (matVec H z - g) -
      ((1 / β) • (η - w) + matVec H ((2 : ℝ) • z - ξ) - g) =
      (1 / β) • (w - η) - matVec H (z - ξ) := by
    have hH : matVec H ((2 : ℝ) • z - ξ) = matVec H z + matVec H (z - ξ) := by
      rw [← matVec_add]
      congr 1
      ext i; simp; ring
    rw [hH]
    ext i; simp; ring
  rwa [hdiff] at hle

/-- **Theorem 1** (`method.tex:69-89`, `thm: inf detect`, proved in Appendix B
`appendix/thm.tex:1-155`): under Assumption 1 (`BasicAssumption P D K`) and the step-size
conditions `α, β > 0`, `α (‖P‖ + β ‖H‖^2) < 1`, and `ρ ∈ (0, 2)` (`StepSizeCondition P H α β ρ`),
for any initial values `(ξ₀, η₀)`, the sequences `z^j = xpipgZ ... j` and `w^j = xpipgW ... j`
generated by lines 3–6 of Algorithm 1 admit limit directions `zBar ∈ rec D` and `wBar ∈ K^∘` such
that:
1. `lim_{j→∞} (z^{j+1} - z^j) = zBar` and `lim_{j→∞} (w^{j+1} - w^j) = wBar`
   (as well as `lim_{j→∞} z^j / j = zBar` and `lim_{j→∞} w^j / j = wBar`, Eq. (12),
   `eqn: limit points`),
2. `{⟪H z - g, wBar⟫ | z ∈ D}` is bounded below, `{⟪y, wBar⟫ | y ∈ K}` is bounded above, and
   `inf_{z ∈ D} ⟪H z - g, wBar⟫ = sup_{y ∈ K} ⟪y, wBar⟫ + (1 / (ρ β)) ‖wBar‖^2`
   (Eq. (13a), `eqn: separating`),
3. `H zBar ∈ K`, `P zBar = 0`, and `⟪q, zBar⟫ = -(1 / (ρ α)) ‖zBar‖^2`
   (Eq. (13b), `eqn: improving`),
4. Furthermore, if `‖wBar‖ = 0` and `‖zBar‖ = 0`, then
   `lim_{j→∞} d(H z^j - g | N_{K^∘}(w^j)) = 0` and
   `lim_{j→∞} d(-P z^j - q - Hᵀ w^j | N_D(z^j)) = 0`
   (Eqs. (14a)–(14b), `eqn: distance limit`). -/
theorem xpipg_infeasibility_detection {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hasp : BasicAssumption P D K) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    {α β ρ : ℝ} (hstep : StepSizeCondition P H α β ρ)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) :
    let z := xpipgZ P H q g D K α β ρ ξ₀ η₀
    let w := xpipgW P H q g D K α β ρ ξ₀ η₀
    ∃ zBar ∈ recessionCone D, ∃ wBar ∈ polarCone K,
      Tendsto (fun j : ℕ ↦ z (j + 1) - z j) atTop (𝓝 zBar) ∧
      Tendsto (fun j : ℕ ↦ w (j + 1) - w j) atTop (𝓝 wBar) ∧
      Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • z j) atTop (𝓝 zBar) ∧
      Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • w j) atTop (𝓝 wBar) ∧
      BddBelow ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) ∧
      BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) ∧
      sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) =
        sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) + (1 / (ρ * β)) * ‖wBar‖ ^ 2 ∧
      matVec H zBar ∈ K ∧
      matVec P zBar = 0 ∧
      ⟪q, zBar⟫_ℝ = -(1 / (ρ * α)) * ‖zBar‖ ^ 2 ∧
      (‖wBar‖ = 0 ∧ ‖zBar‖ = 0 →
        Tendsto (fun j : ℕ ↦ setDist (matVec H (z j) - g) (normalCone (polarCone K) (w j)))
          atTop (𝓝 0) ∧
        Tendsto (fun j : ℕ ↦ setDist (-matVec P (z j) - q - matVec Hᵀ (w j))
          (normalCone D (z j))) atTop (𝓝 0)) := by
  intro z w
  set ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀
  set η := xpipgEta P H q g D K α β ρ ξ₀ η₀
  set zHat := xpipgZHat P H q g D K α β ρ ξ₀ η₀
  set wHat := xpipgWHat P H q g D K α β ρ ξ₀ η₀
  set ζ := xpipgZeta P H q g D K α β ρ ξ₀ η₀
  have hM : (blockMetricMatrix P H α β).PosDef :=
    posDef_blockMetricMatrix hasp.posSemidef_P H hstep.α_pos hstep.β_pos hstep.step_lt_one
  have hT : IsWeightedAveraged (blockMetricMatrix P H α β) (ρ / 2)
      (xpipgOperator P H q g D K α β ρ) :=
    xpipg_isWeightedAveraged hasp H q g hstep
  obtain ⟨ζBar, hζ_div, hζ_diff⟩ :=
    exists_minimal_displacement_tendsto hM hT (stackVec ξ₀ η₀)
      (xpipgZeta_zero P H q g D K α β ρ ξ₀ η₀)
      (xpipgZeta_succ P H q g D K α β ρ ξ₀ η₀)
  set zBar := fstVec ζBar
  set wBar := sndVec ζBar
  have hα0 : α ≠ 0 := hstep.α_pos.ne'
  have hβ0 : β ≠ 0 := hstep.β_pos.ne'
  have hρ0 : ρ ≠ 0 := hstep.ρ_pos.ne'
  have hinv_zero : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfst_ζ : ∀ j : ℕ, fstVec (ζ j) = ξ j := fun j ↦ by
    dsimp [ζ, ξ]; rw [xpipgZeta_def, fstVec_stackVec]
  have hsnd_ζ : ∀ j : ℕ, sndVec (ζ j) = η j := fun j ↦ by
    dsimp [ζ, η]; rw [xpipgZeta_def, sndVec_stackVec]
  -- Step 1: Equation (18) (`eqn: xi lim`, `appendix/thm.tex:5-10`)
  have hξ_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • ξ j) atTop (𝓝 zBar) := by
    have h := (continuous_fstVec.tendsto ζBar).comp hζ_div
    exact h.congr fun j ↦ by dsimp; rw [fstVec_smul, hfst_ζ]
  have hξ_diff : Tendsto (fun j : ℕ ↦ ξ (j + 1) - ξ j) atTop (𝓝 zBar) := by
    have h := (continuous_fstVec.tendsto ζBar).comp hζ_diff
    exact h.congr fun j ↦ by dsimp; rw [fstVec_sub, hfst_ζ, hfst_ζ]
  have hη_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • η j) atTop (𝓝 wBar) := by
    have h := (continuous_sndVec.tendsto ζBar).comp hζ_div
    exact h.congr fun j ↦ by dsimp; rw [sndVec_smul, hsnd_ζ]
  have hη_diff : Tendsto (fun j : ℕ ↦ η (j + 1) - η j) atTop (𝓝 wBar) := by
    have h := (continuous_sndVec.tendsto ζBar).comp hζ_diff
    exact h.congr fun j ↦ by dsimp; rw [sndVec_sub, hsnd_ζ, hsnd_ζ]
  -- Step 2: Equation (19) (`eqn: z lim`, `appendix/thm.tex:11-17`)
  have hz_sub_ξ_eq : ∀ j : ℕ, z j - ξ j = (1 / ρ) • (ξ (j + 1) - ξ j) := fun j ↦ by
    have h : ξ (j + 1) = (1 - ρ) • ξ j + ρ • z j :=
      xpipgXi_succ P H q g D K α β ρ ξ₀ η₀ j
    have h1 : ξ (j + 1) - ξ j = ρ • (z j - ξ j) := by
      rw [h, sub_smul, one_smul, smul_sub]; abel
    rw [h1, smul_smul, one_div_mul_cancel hρ0, one_smul]
  have hw_sub_η_eq : ∀ j : ℕ, w j - η j = (1 / ρ) • (η (j + 1) - η j) := fun j ↦ by
    have h : η (j + 1) = (1 - ρ) • η j + ρ • w j :=
      xpipgEta_succ P H q g D K α β ρ ξ₀ η₀ j
    have h1 : η (j + 1) - η j = ρ • (w j - η j) := by
      rw [h, sub_smul, one_smul, smul_sub]; abel
    rw [h1, smul_smul, one_div_mul_cancel hρ0, one_smul]
  have hz_sub_ξ_lim : Tendsto (fun j : ℕ ↦ z j - ξ j) atTop (𝓝 ((1 / ρ) • zBar)) := by
    have h := hξ_diff.const_smul (1 / ρ)
    exact h.congr fun j ↦ (hz_sub_ξ_eq j).symm
  have hw_sub_η_lim : Tendsto (fun j : ℕ ↦ w j - η j) atTop (𝓝 ((1 / ρ) • wBar)) := by
    have h := hη_diff.const_smul (1 / ρ)
    exact h.congr fun j ↦ (hw_sub_η_eq j).symm
  have hz_diff : Tendsto (fun j : ℕ ↦ z (j + 1) - z j) atTop (𝓝 zBar) := by
    have h1 : Tendsto (fun j : ℕ ↦ (ξ (j + 1) - ξ j) + ((z (j + 1) - ξ (j + 1)) - (z j - ξ j)))
        atTop (𝓝 (zBar + ((1 / ρ) • zBar - (1 / ρ) • zBar))) :=
      hξ_diff.add ((hz_sub_ξ_lim.comp (tendsto_add_atTop_nat 1)).sub hz_sub_ξ_lim)
    rw [sub_self, add_zero] at h1
    exact h1.congr fun j ↦ by abel
  have hw_diff : Tendsto (fun j : ℕ ↦ w (j + 1) - w j) atTop (𝓝 wBar) := by
    have h1 : Tendsto (fun j : ℕ ↦ (η (j + 1) - η j) + ((w (j + 1) - η (j + 1)) - (w j - η j)))
        atTop (𝓝 (wBar + ((1 / ρ) • wBar - (1 / ρ) • wBar))) :=
      hη_diff.add ((hw_sub_η_lim.comp (tendsto_add_atTop_nat 1)).sub hw_sub_η_lim)
    rw [sub_self, add_zero] at h1
    exact h1.congr fun j ↦ by abel
  have hz_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • z j) atTop (𝓝 zBar) := by
    have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • ξ j + ((j : ℝ)⁻¹) • (z j - ξ j))
        atTop (𝓝 (zBar + (0 : ℝ) • ((1 / ρ) • zBar))) :=
      hξ_div.add (hinv_zero.smul hz_sub_ξ_lim)
    rw [zero_smul, add_zero] at h1
    exact h1.congr fun j ↦ by rw [← smul_add, add_sub_cancel]
  have hw_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • w j) atTop (𝓝 wBar) := by
    have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • η j + ((j : ℝ)⁻¹) • (w j - η j))
        atTop (𝓝 (wBar + (0 : ℝ) • ((1 / ρ) • wBar))) :=
      hη_div.add (hinv_zero.smul hw_sub_η_lim)
    rw [zero_smul, add_zero] at h1
    exact h1.congr fun j ↦ by rw [← smul_add, add_sub_cancel]
  -- Step 3: Distance limits Eq. (14) (`eqn: distance limit`, `appendix/thm.tex:19-41`)
  have hdist_lim : ‖wBar‖ = 0 ∧ ‖zBar‖ = 0 →
      Tendsto (fun j : ℕ ↦ setDist (matVec H (z j) - g) (normalCone (polarCone K) (w j)))
        atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ ↦ setDist (-matVec P (z j) - q - matVec Hᵀ (w j))
        (normalCone D (z j))) atTop (𝓝 0) := by
    rintro ⟨hw0, hz0⟩
    have hwBar0 : wBar = 0 := norm_eq_zero.mp hw0
    have hzBar0 : zBar = 0 := norm_eq_zero.mp hz0
    have hz_sub0 : Tendsto (fun j : ℕ ↦ z j - ξ j) atTop (𝓝 0) := by
      have h1 := hz_sub_ξ_lim
      rwa [hzBar0, smul_zero] at h1
    have hw_sub0 : Tendsto (fun j : ℕ ↦ w j - η j) atTop (𝓝 0) := by
      have h1 := hw_sub_η_lim
      rwa [hwBar0, smul_zero] at h1
    have hub_w : Tendsto (fun j : ℕ ↦ ‖(1 / β) • (w j - η j) - matVec H (z j - ξ j)‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ (1 / β) • (w j - η j) - matVec H (z j - ξ j))
          atTop (𝓝 ((1 / β) • (0 : EuclideanSpace ℝ (Fin m)) - matVec H 0)) :=
        (hw_sub0.const_smul (1 / β)).sub (((continuous_matVec H).tendsto 0).comp hz_sub0)
      have h2 := h1.norm
      rwa [smul_zero, matVec_zero, sub_self, norm_zero] at h2
    have hub_z : Tendsto (fun j : ℕ ↦
        ‖(1 / α) • (z j - ξ j) - matVec P (z j - ξ j) - matVec Hᵀ (w j - η j)‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦
          (1 / α) • (z j - ξ j) - matVec P (z j - ξ j) - matVec Hᵀ (w j - η j))
          atTop (𝓝 ((1 / α) • (0 : EuclideanSpace ℝ (Fin n)) - matVec P 0 - matVec Hᵀ 0)) :=
        ((hz_sub0.const_smul (1 / α)).sub (((continuous_matVec P).tendsto 0).comp hz_sub0)).sub
          (((continuous_matVec Hᵀ).tendsto 0).comp hw_sub0)
      have h2 := h1.norm
      rwa [smul_zero, matVec_zero, matVec_zero, sub_self, sub_self, norm_zero] at h2
    exact ⟨squeeze_zero (fun j ↦ setDist_nonneg _ _)
        (fun j ↦ xpipg_w_setDist_le P H q g D K α hstep.β_pos ρ ξ₀ η₀ j) hub_w,
      squeeze_zero (fun j ↦ setDist_nonneg _ _)
        (fun j ↦ xpipg_z_setDist_le hasp H q g hstep.α_pos β ρ ξ₀ η₀ j) hub_z⟩
  -- Step 4: Equation (24) (`eqn: hat limit`) and Banjac–Lygeros decomposition Eqs. (27)–(30)
  set zHatLim := zBar - α • (matVec P zBar + matVec Hᵀ wBar)
  set wHatLim := wBar + β • matVec H zBar
  have hzHat_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • zHat j) atTop (𝓝 zHatLim) := by
    have hP_div : Tendsto (fun j : ℕ ↦ matVec P (((j : ℝ)⁻¹) • ξ j)) atTop
        (𝓝 (matVec P zBar)) := ((continuous_matVec P).tendsto zBar).comp hξ_div
    have hH_div : Tendsto (fun j : ℕ ↦ matVec Hᵀ (((j : ℝ)⁻¹) • η j)) atTop
        (𝓝 (matVec Hᵀ wBar)) := ((continuous_matVec Hᵀ).tendsto wBar).comp hη_div
    have hq_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • q) atTop (𝓝 0) := by
      have h1 := hinv_zero.smul_const q
      rwa [zero_smul] at h1
    have hcomb : Tendsto (fun j : ℕ ↦
        ((j : ℝ)⁻¹) • ξ j - α • (matVec P (((j : ℝ)⁻¹) • ξ j) + ((j : ℝ)⁻¹) • q +
          matVec Hᵀ (((j : ℝ)⁻¹) • η j)))
        atTop (𝓝 (zBar - α • (matVec P zBar + 0 + matVec Hᵀ wBar))) :=
      hξ_div.sub (((hP_div.add hq_div).add hH_div).const_smul α)
    rw [add_zero] at hcomb
    refine hcomb.congr fun j ↦ ?_
    dsimp [zHat, ξ, η]
    rw [xpipgZHat_def]
    ext i; simp [ofLp_matVec]; ring
  have hwHat_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • wHat j) atTop (𝓝 wHatLim) := by
    have h2z_div : Tendsto (fun j : ℕ ↦ (2 : ℝ) • (((j : ℝ)⁻¹) • z j) - ((j : ℝ)⁻¹) • ξ j)
        atTop (𝓝 ((2 : ℝ) • zBar - zBar)) := (hz_div.const_smul 2).sub hξ_div
    have hH_div : Tendsto (fun j : ℕ ↦ matVec H ((2 : ℝ) • (((j : ℝ)⁻¹) • z j) - ((j : ℝ)⁻¹) • ξ j))
        atTop (𝓝 (matVec H zBar)) := by
      have h1 := ((continuous_matVec H).tendsto ((2 : ℝ) • zBar - zBar)).comp h2z_div
      rwa [two_smul, add_sub_cancel_right] at h1
    have hg_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • g) atTop (𝓝 0) := by
      have h1 := hinv_zero.smul_const g
      rwa [zero_smul] at h1
    have hcomb : Tendsto (fun j : ℕ ↦
        ((j : ℝ)⁻¹) • η j + β • (matVec H ((2 : ℝ) • (((j : ℝ)⁻¹) • z j) - ((j : ℝ)⁻¹) • ξ j) -
          ((j : ℝ)⁻¹) • g))
        atTop (𝓝 (wBar + β • (matVec H zBar - 0))) :=
      hη_div.add ((hH_div.sub hg_div).const_smul β)
    rw [sub_zero] at hcomb
    refine hcomb.congr fun j ↦ ?_
    dsimp [wHat, ξ, η, z]
    rw [xpipgWHat_def]
    ext i; simp [ofLp_matVec]; ring
  have hz_decomp := asymptotic_proj_recession_decomp hasp.nonempty_D hasp.isClosed_D
    hasp.convex_D (fun j ↦ xpipgZ_def P H q g D K α β ρ ξ₀ η₀ j) hzHat_div hz_div
  have hw_decomp := asymptotic_proj_recession_decomp (nonempty_polarCone K) (isClosed_polarCone K)
    (isConvexCone_polarCone K).convex (fun j ↦ xpipgW_def P H q g D K α β ρ ξ₀ η₀ j)
    hwHat_div hw_div
  have hzBar_rec : zBar ∈ recessionCone D := hz_decomp.1
  have hwBar_polar : wBar ∈ polarCone K := by
    have h := hw_decomp.1
    rwa [recessionCone_of_isConvexCone (isConvexCone_polarCone K) (nonempty_polarCone K)] at h
  have hHzBar_K : matVec H zBar ∈ K := by
    have h := hw_decomp.2.1
    rw [recessionCone_of_isConvexCone (isConvexCone_polarCone K) (nonempty_polarCone K),
      polarCone_polarCone hasp.nonempty_K hasp.isClosed_K hasp.isConvexCone_K,
      show wHatLim - wBar = β • matVec H zBar by dsimp [wHatLim]; abel] at h
    have h1 := hasp.isConvexCone_K.smul_mem h (one_div_nonneg.mpr hstep.β_pos.le)
    rwa [smul_smul, one_div_mul_cancel hβ0, one_smul] at h1
  -- Equations (29a)–(29b) (`eqn: complementary`) and Eq. (30) (`eqn: Pz=0`)
  have hcomp_w : ⟪wBar, matVec H zBar⟫_ℝ = 0 := by
    have h := hw_decomp.2.2.1
    rw [show wHatLim - wBar = β • matVec H zBar by dsimp [wHatLim]; abel,
      inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hβ0
  have hcomp_z : ⟪zBar, matVec P zBar + matVec Hᵀ wBar⟫_ℝ = 0 := by
    have h := hz_decomp.2.2.1
    rw [show zHatLim - zBar = -(α • (matVec P zBar + matVec Hᵀ wBar)) by dsimp [zHatLim]; abel,
      inner_neg_right, inner_smul_right, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hα0
  have hPzBar : matVec P zBar = 0 := by
    have hHw : ⟪zBar, matVec Hᵀ wBar⟫_ℝ = 0 := by
      rw [inner_matVec_transpose, real_inner_comm, hcomp_w]
    have hP0 : ⟪zBar, matVec P zBar⟫_ℝ = 0 := by
      rw [inner_add_right, hHw, add_zero] at hcomp_z
      exact hcomp_z
    exact (inner_matVec_self_eq_zero_iff hasp.posSemidef_P zBar).mp hP0
  -- Step 5: Argument 1 (`appendix/thm.tex:86-117`) for zBar (`eqn: two bounds a`)
  have hPsym : P.IsSymm := hasp.posSemidef_P.isHermitian
  have hbd_sup1 : ∀ j : ℕ, ⟪w j, matVec H zBar⟫_ℝ ≤ ⟪-matVec P (ξ j), zBar⟫_ℝ := fun j ↦ by
    have hrhs : ⟪-matVec P (ξ j), zBar⟫_ℝ = 0 := by
      rw [inner_neg_left, ← inner_matVec_of_isSymm hPsym (ξ j) zBar, hPzBar,
        inner_zero_right, neg_zero]
    rw [hrhs]
    have hwj : w j ∈ polarCone K := by
      dsimp [w]; rw [xpipgW_def]
      exact proj_mem (nonempty_polarCone K) (isClosed_polarCone K)
        (isConvexCone_polarCone K).convex _
    exact mem_polarCone_iff.mp hwj (matVec H zBar) hHzBar_K
  have hbd_sup3 : ∀ j : ℕ,
      ⟪(1 / α) • (ξ j - z j) - matVec P (ξ j) - q - matVec Hᵀ (η j), zBar⟫_ℝ ≤ 0 := fun j ↦ by
    have hmem := sub_proj_mem_polarCone_recessionCone hasp.nonempty_D hasp.isClosed_D
      hasp.convex_D (zHat j)
    rw [← xpipgZ_def P H q g D K α β ρ ξ₀ η₀ j] at hmem
    have h1 := (isConvexCone_polarCone (recessionCone D)).smul_mem hmem
      (one_div_nonneg.mpr hstep.α_pos.le)
    have hrew : (1 / α) • (zHat j - z j) =
        (1 / α) • (ξ j - z j) - matVec P (ξ j) - q - matVec Hᵀ (η j) := by
      dsimp [zHat, ξ, η]
      rw [xpipgZHat_def, smul_sub, smul_sub, smul_smul, one_div_mul_cancel hα0, one_smul]
      ext i; simp; ring
    rw [hrew] at h1
    exact mem_polarCone_iff.mp h1 zBar hzBar_rec
  have htwo_bounds_a : 0 ≤ (1 / (ρ * α)) * ‖zBar‖ ^ 2 + ⟪q, zBar⟫_ℝ := by
    have hseq : ∀ j : ℕ,
        ⟪w j - η j, matVec H zBar⟫_ℝ ≤
          (1 / α) * ⟪z j - ξ j, zBar⟫_ℝ + ⟪q, zBar⟫_ℝ := fun j ↦ by
      have h1 := hbd_sup1 j
      have h3 := hbd_sup3 j
      rw [inner_neg_left] at h1
      rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, inner_matVec_transpose_left H (η j) zBar] at h3
      have hdiff_z : ⟪ξ j - z j, zBar⟫_ℝ = -⟪z j - ξ j, zBar⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      have hdiff_w : ⟪w j - η j, matVec H zBar⟫_ℝ =
          ⟪w j, matVec H zBar⟫_ℝ - ⟪η j, matVec H zBar⟫_ℝ := by
        rw [inner_sub_left]
      rw [hdiff_z] at h3
      rw [hdiff_w]
      linarith
    have hlhs : Tendsto (fun j : ℕ ↦ ⟪w j - η j, matVec H zBar⟫_ℝ) atTop (𝓝 0) := by
      have h1 := Tendsto.inner (𝕜 := ℝ) hw_sub_η_lim (tendsto_const_nhds (x := matVec H zBar))
      rwa [inner_smul_left, RCLike.conj_to_real, hcomp_w, mul_zero] at h1
    have hrhs : Tendsto (fun j : ℕ ↦ (1 / α) * ⟪z j - ξ j, zBar⟫_ℝ + ⟪q, zBar⟫_ℝ) atTop
        (𝓝 ((1 / (ρ * α)) * ‖zBar‖ ^ 2 + ⟪q, zBar⟫_ℝ)) := by
      have h1 := ((Tendsto.inner (𝕜 := ℝ) hz_sub_ξ_lim
          (tendsto_const_nhds (x := zBar))).const_mul (1 / α)).add
        (tendsto_const_nhds (x := ⟪q, zBar⟫_ℝ))
      have heq : (1 / α) * ⟪(1 / ρ) • zBar, zBar⟫_ℝ + ⟪q, zBar⟫_ℝ =
          (1 / (ρ * α)) * ‖zBar‖ ^ 2 + ⟪q, zBar⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      rwa [heq] at h1
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)
  -- Equation (32b) (`eqn: bd sup 4`)
  have hbd_sup4 : ∀ j : ℕ,
      ⟪(1 / β) • (η j - w j) + matVec H ((2 : ℝ) • z j - ξ j) - g, wBar⟫_ℝ ≤ 0 := fun j ↦ by
    have hmem := sub_proj_polarCone_mem_cone hasp.nonempty_K hasp.isClosed_K
      hasp.isConvexCone_K (wHat j)
    rw [← xpipgW_def P H q g D K α β ρ ξ₀ η₀ j] at hmem
    have h1 := hasp.isConvexCone_K.smul_mem hmem (one_div_nonneg.mpr hstep.β_pos.le)
    have hrew : (1 / β) • (wHat j - w j) =
        (1 / β) • (η j - w j) + matVec H ((2 : ℝ) • z j - ξ j) - g := by
      dsimp [wHat, ξ, η, z]
      rw [xpipgWHat_def, smul_sub, smul_add, smul_smul, one_div_mul_cancel hβ0, one_smul]
      ext i; simp; ring
    rw [hrew] at h1
    rw [real_inner_comm]
    exact mem_polarCone_iff.mp hwBar_polar _ h1
  -- Step 6: Argument 2 (`appendix/thm.tex:119-154`)
  -- Equation (36) (`eqn: inf eq 2`)
  have hinf_eq2_z : Tendsto (fun j : ℕ ↦ (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), z j - ξ j⟫_ℝ)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • (z j - zHat j)) atTop
        (𝓝 (α • (matVec P zBar + matVec Hᵀ wBar))) := by
      have h := hz_div.sub hzHat_div
      have hrew : zBar - zHatLim = α • (matVec P zBar + matVec Hᵀ wBar) := by
        dsimp [zHatLim]; abel
      rw [hrew] at h
      exact h.congr fun j ↦ (smul_sub ((j : ℝ)⁻¹) (z j) (zHat j)).symm
    have h1 := (Tendsto.inner (𝕜 := ℝ) hdiff hz_sub_ξ_lim).const_mul (1 / α)
    have h0 : (1 / α) * ⟪α • (matVec P zBar + matVec Hᵀ wBar), (1 / ρ) • zBar⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm zBar (matVec P zBar + matVec Hᵀ wBar), hcomp_z,
        mul_zero, mul_zero, mul_zero]
    rwa [h0] at h1
  have hinf_eq2_w : Tendsto (fun j : ℕ ↦ (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), w j - η j⟫_ℝ)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • (w j - wHat j)) atTop
        (𝓝 (-(β • matVec H zBar))) := by
      have h := hw_div.sub hwHat_div
      have hrew : wBar - wHatLim = -(β • matVec H zBar) := by dsimp [wHatLim]; abel
      rw [hrew] at h
      exact h.congr fun j ↦ (smul_sub ((j : ℝ)⁻¹) (w j) (wHat j)).symm
    have h1 := (Tendsto.inner (𝕜 := ℝ) hdiff hw_sub_η_lim).const_mul (1 / β)
    have h0 : (1 / β) * ⟪-(β • matVec H zBar), (1 / ρ) • wBar⟫_ℝ = 0 := by
      rw [inner_neg_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_comm wBar (matVec H zBar), hcomp_w, mul_zero, mul_zero, neg_zero, mul_zero]
    rwa [h0] at h1
  -- Pointwise upper bound on D from Equations (37)–(39) (`eqn: inf eq 3`, `eqn: inf eq 4`,
  -- `eqn: sum two limits`)
  have hpointwise_D : ∀ z' ∈ D,
      ⟪z', -matVec Hᵀ wBar⟫_ℝ + ⟪q, zBar⟫_ℝ + ⟪g, wBar⟫_ℝ +
        (1 / (ρ * α)) * ‖zBar‖ ^ 2 + (1 / (ρ * β)) * ‖wBar‖ ^ 2 ≤ 0 := by
    intro z' hz'
    have hseq : ∀ j : ℕ,
        (1 / α) * ⟪z j - ξ j, ((j : ℝ)⁻¹) • ξ j⟫_ℝ + ⟪q, ((j : ℝ)⁻¹) • ξ j⟫_ℝ +
          (1 / β) * ⟪w j - η j, ((j : ℝ)⁻¹) • η j⟫_ℝ + ⟪g, ((j : ℝ)⁻¹) • η j⟫_ℝ -
          2 * ⟪matVec H (z j - ξ j), ((j : ℝ)⁻¹) • η j⟫_ℝ ≤
        (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), z'⟫_ℝ -
          (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), z j - ξ j⟫_ℝ -
          (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), w j - η j⟫_ℝ := fun j ↦ by
      -- Eq. (37) (`eqn: inf eq 3`)
      have hP_nonneg := inner_matVec_self_nonneg hasp.posSemidef_P (ξ j)
      have hhat_z : (1 / α) • (z j - zHat j) =
          (1 / α) • (z j - ξ j) + matVec P (ξ j) + q + matVec Hᵀ (η j) := by
        dsimp [zHat, ξ, η]
        rw [xpipgZHat_def, smul_sub, smul_sub, smul_smul, one_div_mul_cancel hα0, one_smul]
        ext i; simp; ring
      -- Eq. (38) (`eqn: inf eq 4`)
      have hhat_w : (1 / β) • (w j - wHat j) =
          (1 / β) • (w j - η j) - matVec H ((2 : ℝ) • z j - ξ j) + g := by
        dsimp [wHat, ξ, η, z]
        rw [xpipgWHat_def, smul_sub, smul_add, smul_smul, one_div_mul_cancel hβ0, one_smul]
        ext i; simp; ring
      -- Projection variational inequality on D and cone orthogonality on K^∘
      have hvi_z : ⟪z j - zHat j, z j⟫_ℝ ≤ ⟪z j - zHat j, z'⟫_ℝ := by
        have h := inner_sub_proj_le_zero hasp.nonempty_D hasp.isClosed_D hasp.convex_D
          (zHat j) hz'
        rw [← xpipgZ_def P H q g D K α β ρ ξ₀ η₀ j] at h
        have hrew : ⟪zHat j - z j, z' - z j⟫_ℝ =
            ⟪z j - zHat j, z j⟫_ℝ - ⟪z j - zHat j, z'⟫_ℝ := by
          rw [show zHat j - z j = -(z j - zHat j) by abel, inner_neg_left, inner_sub_right]
          ring
        linarith
      have horth_w : ⟪w j - wHat j, w j⟫_ℝ = 0 := by
        have h := inner_proj_sub_self_of_isConvexCone (nonempty_polarCone K)
          (isClosed_polarCone K) (isConvexCone_polarCone K) (wHat j)
        rw [← xpipgW_def P H q g D K α β ρ ξ₀ η₀ j] at h
        calc ⟪w j - wHat j, w j⟫_ℝ = -⟪w j, wHat j - w j⟫_ℝ := by
              rw [real_inner_comm, show w j - wHat j = -(wHat j - w j) by abel, inner_neg_right]
          _ = 0 := by rw [h, neg_zero]
      have hsplit_z : ⟪((j : ℝ)⁻¹) • (z j - zHat j), ξ j⟫_ℝ ≤
          ⟪((j : ℝ)⁻¹) • (z j - zHat j), z'⟫_ℝ -
            ⟪((j : ℝ)⁻¹) • (z j - zHat j), z j - ξ j⟫_ℝ := by
        have h1 : ξ j = z j - (z j - ξ j) := by abel
        nth_rw 1 [h1]
        rw [inner_sub_right, sub_le_sub_iff_right, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real]
        exact mul_le_mul_of_nonneg_left hvi_z (inv_nonneg.mpr (Nat.cast_nonneg j))
      have hsplit_w : ⟪((j : ℝ)⁻¹) • (w j - wHat j), η j⟫_ℝ =
          -⟪((j : ℝ)⁻¹) • (w j - wHat j), w j - η j⟫_ℝ := by
        have h1 : η j = w j - (w j - η j) := by abel
        nth_rw 1 [h1]
        rw [inner_sub_right, inner_smul_left, RCLike.conj_to_real, horth_w, mul_zero, zero_sub]
      have hlhs_eq : (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), ξ j⟫_ℝ +
          (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), η j⟫_ℝ =
          (1 / α) * ⟪z j - ξ j, ((j : ℝ)⁻¹) • ξ j⟫_ℝ +
            ((j : ℝ)⁻¹) * ⟪ξ j, matVec P (ξ j)⟫_ℝ +
            ⟪q, ((j : ℝ)⁻¹) • ξ j⟫_ℝ +
            (1 / β) * ⟪w j - η j, ((j : ℝ)⁻¹) • η j⟫_ℝ +
            ⟪g, ((j : ℝ)⁻¹) • η j⟫_ℝ -
            2 * ⟪matVec H (z j - ξ j), ((j : ℝ)⁻¹) • η j⟫_ℝ := by
        have hz_in : (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), ξ j⟫_ℝ =
            ⟪(1 / α) • (z j - zHat j), ((j : ℝ)⁻¹) • ξ j⟫_ℝ := by
          rw [inner_smul_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            RCLike.conj_to_real]
        have hw_in : (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), η j⟫_ℝ =
            ⟪(1 / β) • (w j - wHat j), ((j : ℝ)⁻¹) • η j⟫_ℝ := by
          rw [inner_smul_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            RCLike.conj_to_real]
        rw [hz_in, hw_in, hhat_z, hhat_w]
        have hH_split : matVec H ((2 : ℝ) • z j - ξ j) =
            matVec H (ξ j) + (2 : ℝ) • matVec H (z j - ξ j) := by
          rw [← matVec_smul, ← matVec_add]
          congr 1
          ext i; simp; ring
        rw [hH_split]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        rw [inner_matVec_transpose_left H (η j) (((j : ℝ)⁻¹) • ξ j)]
        have hcross_eq : ⟪η j, matVec H (((j : ℝ)⁻¹) • ξ j)⟫_ℝ =
            ⟪matVec H (ξ j), ((j : ℝ)⁻¹) • η j⟫_ℝ := by
          rw [matVec_smul, inner_smul_right, inner_smul_right, real_inner_comm (η j)]
        have hP_eq : ⟪matVec P (ξ j), ((j : ℝ)⁻¹) • ξ j⟫_ℝ =
            ((j : ℝ)⁻¹) * ⟪ξ j, matVec P (ξ j)⟫_ℝ := by
          rw [inner_smul_right, real_inner_comm]
        rw [hcross_eq, hP_eq]
        ring
      have hP_term_nonneg : 0 ≤ ((j : ℝ)⁻¹) * ⟪ξ j, matVec P (ξ j)⟫_ℝ :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) hP_nonneg
      have hmul_z := mul_le_mul_of_nonneg_left hsplit_z (one_div_nonneg.mpr hstep.α_pos.le)
      rw [mul_sub] at hmul_z
      have hmul_w : (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), η j⟫_ℝ =
          -(1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), w j - η j⟫_ℝ := by
        rw [hsplit_w]; ring
      linarith
    have hlhs_lim : Tendsto (fun j : ℕ ↦
        (1 / α) * ⟪z j - ξ j, ((j : ℝ)⁻¹) • ξ j⟫_ℝ + ⟪q, ((j : ℝ)⁻¹) • ξ j⟫_ℝ +
          (1 / β) * ⟪w j - η j, ((j : ℝ)⁻¹) • η j⟫_ℝ + ⟪g, ((j : ℝ)⁻¹) • η j⟫_ℝ -
          2 * ⟪matVec H (z j - ξ j), ((j : ℝ)⁻¹) • η j⟫_ℝ)
        atTop (𝓝 ((1 / (ρ * α)) * ‖zBar‖ ^ 2 + ⟪q, zBar⟫_ℝ +
          (1 / (ρ * β)) * ‖wBar‖ ^ 2 + ⟪g, wBar⟫_ℝ)) := by
      have h1 := ((Tendsto.inner (𝕜 := ℝ) hz_sub_ξ_lim hξ_div).const_mul (1 / α)).add
        (Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q)) hξ_div)
      have h2 := ((Tendsto.inner (𝕜 := ℝ) hw_sub_η_lim hη_div).const_mul (1 / β)).add
        (Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := g)) hη_div)
      have h3 : Tendsto (fun j : ℕ ↦ 2 * ⟪matVec H (z j - ξ j), ((j : ℝ)⁻¹) • η j⟫_ℝ)
          atTop (𝓝 (2 * ⟪matVec H ((1 / ρ) • zBar), wBar⟫_ℝ)) :=
        (Tendsto.inner (𝕜 := ℝ) (((continuous_matVec H).tendsto ((1 / ρ) • zBar)).comp
          hz_sub_ξ_lim) hη_div).const_mul 2
      have hcomb := (h1.add h2).sub h3
      have hval : ((1 / α) * ⟪(1 / ρ) • zBar, zBar⟫_ℝ + ⟪q, zBar⟫_ℝ +
          ((1 / β) * ⟪(1 / ρ) • wBar, wBar⟫_ℝ + ⟪g, wBar⟫_ℝ) -
          2 * ⟪matVec H ((1 / ρ) • zBar), wBar⟫_ℝ) =
          (1 / (ρ * α)) * ‖zBar‖ ^ 2 + ⟪q, zBar⟫_ℝ +
            (1 / (ρ * β)) * ‖wBar‖ ^ 2 + ⟪g, wBar⟫_ℝ := by
        rw [matVec_smul, inner_smul_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm wBar (matVec H zBar), hcomp_w]
        ring
      rw [hval] at hcomb
      exact hcomb.congr fun j ↦ by ring
    have hrhs_lim : Tendsto (fun j : ℕ ↦
        (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), z'⟫_ℝ -
          (1 / α) * ⟪((j : ℝ)⁻¹) • (z j - zHat j), z j - ξ j⟫_ℝ -
          (1 / β) * ⟪((j : ℝ)⁻¹) • (w j - wHat j), w j - η j⟫_ℝ)
        atTop (𝓝 (-⟪z', -matVec Hᵀ wBar⟫_ℝ)) := by
      have hdiff : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • (z j - zHat j)) atTop
          (𝓝 (α • (matVec P zBar + matVec Hᵀ wBar))) := by
        have h := hz_div.sub hzHat_div
        have hrew : zBar - zHatLim = α • (matVec P zBar + matVec Hᵀ wBar) := by
          dsimp [zHatLim]; abel
        rw [hrew] at h
        exact h.congr fun j ↦ (smul_sub ((j : ℝ)⁻¹) (z j) (zHat j)).symm
      have h1 := ((Tendsto.inner (𝕜 := ℝ) hdiff
          (tendsto_const_nhds (x := z'))).const_mul (1 / α)).sub hinf_eq2_z |>.sub hinf_eq2_w
      have hval : (1 / α) * ⟪α • (matVec P zBar + matVec Hᵀ wBar), z'⟫_ℝ - 0 - 0 =
          -⟪z', -matVec Hᵀ wBar⟫_ℝ := by
        rw [hPzBar, zero_add, inner_smul_left, RCLike.conj_to_real,
          ← mul_assoc, one_div_mul_cancel hα0, one_mul, sub_zero, sub_zero,
          inner_neg_right, real_inner_comm, neg_neg]
      rwa [hval] at h1
    have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hseq)
    linarith
  -- Boundedness of the support set on D and Equation (40) (`eqn: inf eq 6`)
  have hbdd_supp_D : BddAbove ((fun y ↦ ⟪y, -matVec Hᵀ wBar⟫_ℝ) '' D) := by
    refine ⟨-(⟪q, zBar⟫_ℝ + ⟪g, wBar⟫_ℝ +
      (1 / (ρ * α)) * ‖zBar‖ ^ 2 + (1 / (ρ * β)) * ‖wBar‖ ^ 2), ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    linarith [hpointwise_D z' hz']
  have hinf_eq6 : supportFun D (-matVec Hᵀ wBar) + ⟪q, zBar⟫_ℝ + ⟪g, wBar⟫_ℝ +
      (1 / (ρ * α)) * ‖zBar‖ ^ 2 + (1 / (ρ * β)) * ‖wBar‖ ^ 2 ≤ 0 := by
    have hsup : supportFun D (-matVec Hᵀ wBar) ≤
        -(⟪q, zBar⟫_ℝ + ⟪g, wBar⟫_ℝ +
          (1 / (ρ * α)) * ‖zBar‖ ^ 2 + (1 / (ρ * β)) * ‖wBar‖ ^ 2) := by
      rw [supportFun_def]
      refine csSup_le (hasp.nonempty_D.image _) ?_
      rintro _ ⟨z', hz', rfl⟩
      linarith [hpointwise_D z' hz']
    linarith
  -- Equation (34) (`eqn: two bounds b`)
  have htwo_bounds_b :
      0 ≤ (1 / (ρ * β)) * ‖wBar‖ ^ 2 + ⟪g, wBar⟫_ℝ + supportFun D (-matVec Hᵀ wBar) := by
    have hseq : ∀ j : ℕ,
        ⟪matVec H (z j - ξ j), wBar⟫_ℝ ≤
          (1 / β) * ⟪w j - η j, wBar⟫_ℝ + ⟪g, wBar⟫_ℝ + supportFun D (-matVec Hᵀ wBar) :=
      fun j ↦ by
        have hzj_mem : z j ∈ D := by
          dsimp [z]; rw [xpipgZ_def]
          exact proj_mem hasp.nonempty_D hasp.isClosed_D hasp.convex_D (zHat j)
        have hbd2 : -⟪matVec H (z j), wBar⟫_ℝ ≤ supportFun D (-matVec Hᵀ wBar) := by
          have h1 : -⟪matVec H (z j), wBar⟫_ℝ = ⟪z j, -matVec Hᵀ wBar⟫_ℝ := by
            rw [inner_neg_right, inner_matVec_transpose]
          rw [h1]
          exact inner_le_supportFun hzj_mem hbdd_supp_D
        have hbd4 := hbd_sup4 j
        have hH_split : matVec H ((2 : ℝ) • z j - ξ j) =
            matVec H (z j) + matVec H (z j - ξ j) := by
          rw [← matVec_add]
          congr 1
          ext i; simp; ring
        rw [hH_split, inner_sub_left, inner_add_left, inner_add_left, inner_smul_left,
          RCLike.conj_to_real] at hbd4
        have hneg_w : ⟪η j - w j, wBar⟫_ℝ = -⟪w j - η j, wBar⟫_ℝ := by
          rw [← inner_neg_left, neg_sub]
        rw [hneg_w] at hbd4
        linarith
    have hlhs : Tendsto (fun j : ℕ ↦ ⟪matVec H (z j - ξ j), wBar⟫_ℝ) atTop (𝓝 0) := by
      have h1 := Tendsto.inner (𝕜 := ℝ)
        (((continuous_matVec H).tendsto ((1 / ρ) • zBar)).comp hz_sub_ξ_lim)
        (tendsto_const_nhds (x := wBar))
      rwa [matVec_smul, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm wBar (matVec H zBar), hcomp_w, mul_zero] at h1
    have hrhs : Tendsto (fun j : ℕ ↦
        (1 / β) * ⟪w j - η j, wBar⟫_ℝ + ⟪g, wBar⟫_ℝ + supportFun D (-matVec Hᵀ wBar))
        atTop (𝓝 ((1 / (ρ * β)) * ‖wBar‖ ^ 2 + ⟪g, wBar⟫_ℝ +
          supportFun D (-matVec Hᵀ wBar))) := by
      have h1 := (((Tendsto.inner (𝕜 := ℝ) hw_sub_η_lim
          (tendsto_const_nhds (x := wBar))).const_mul (1 / β)).add
        (tendsto_const_nhds (x := ⟪g, wBar⟫_ℝ))).add
        (tendsto_const_nhds (x := supportFun D (-matVec Hᵀ wBar)))
      have hval : (1 / β) * ⟪(1 / ρ) • wBar, wBar⟫_ℝ + ⟪g, wBar⟫_ℝ +
          supportFun D (-matVec Hᵀ wBar) =
          (1 / (ρ * β)) * ‖wBar‖ ^ 2 + ⟪g, wBar⟫_ℝ + supportFun D (-matVec Hᵀ wBar) := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      rwa [hval] at h1
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hseq)
  -- Equation (41) (`eqn: two inf`): both `htwo_bounds_a` and `htwo_bounds_b` hold with equality!
  have hqzBar : ⟪q, zBar⟫_ℝ = -(1 / (ρ * α)) * ‖zBar‖ ^ 2 := by
    linarith [htwo_bounds_a, htwo_bounds_b, hinf_eq6]
  have hsupp_eq : supportFun D (-matVec Hᵀ wBar) + ⟪g, wBar⟫_ℝ =
      -(1 / (ρ * β)) * ‖wBar‖ ^ 2 := by
    linarith [htwo_bounds_a, htwo_bounds_b, hinf_eq6]
  -- Equation (13a) (`eqn: separating`)
  have hbdd_K : BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [real_inner_comm]
    exact mem_polarCone_iff.mp hwBar_polar y hy
  have hsup_K_zero : sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) = 0 := by
    have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ K :=
      hasp.isConvexCone_K.zero_mem hasp.nonempty_K
    refine le_antisymm ?_ ?_
    · refine csSup_le (hasp.nonempty_K.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [real_inner_comm]
      exact mem_polarCone_iff.mp hwBar_polar y hy
    · exact le_csSup hbdd_K ⟨0, h0K, inner_zero_left wBar⟩
  have hrew_D : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪matVec H x - g, wBar⟫_ℝ = -⟪x, -matVec Hᵀ wBar⟫_ℝ - ⟪g, wBar⟫_ℝ := fun x ↦ by
    rw [inner_sub_left, inner_neg_right, inner_matVec_transpose, neg_neg]
  have hbdd_D : BddBelow ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) := by
    obtain ⟨M_ub, hM_ub⟩ := hbdd_supp_D
    refine ⟨-M_ub - ⟪g, wBar⟫_ℝ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hrew_D x]
    have h1 : ⟪x, -matVec Hᵀ wBar⟫_ℝ ≤ M_ub := hM_ub ⟨x, hx, rfl⟩
    linarith
  have hinf_D_eq : sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) =
      sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) + (1 / (ρ * β)) * ‖wBar‖ ^ 2 := by
    rw [hsup_K_zero, zero_add]
    have hle : sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) ≤
        -supportFun D (-matVec Hᵀ wBar) - ⟪g, wBar⟫_ℝ := by
      have hsup_le : supportFun D (-matVec Hᵀ wBar) ≤
          -sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) - ⟪g, wBar⟫_ℝ := by
        rw [supportFun_def]
        refine csSup_le (hasp.nonempty_D.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        have h1 : sInf ((fun y ↦ ⟪matVec H y - g, wBar⟫_ℝ) '' D) ≤ ⟪matVec H x - g, wBar⟫_ℝ :=
          csInf_le hbdd_D ⟨x, hx, rfl⟩
        rw [hrew_D x] at h1
        linarith
      linarith
    have hge : -supportFun D (-matVec Hᵀ wBar) - ⟪g, wBar⟫_ℝ ≤
        sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) := by
      refine le_csInf (hasp.nonempty_D.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hrew_D x]
      have h1 : ⟪x, -matVec Hᵀ wBar⟫_ℝ ≤ supportFun D (-matVec Hᵀ wBar) :=
        inner_le_supportFun hx hbdd_supp_D
      linarith
    linarith
  exact ⟨zBar, hzBar_rec, wBar, hwBar_polar, hz_diff, hw_diff, hz_div, hw_div,
    hbdd_D, hbdd_K, hinf_D_eq, hHzBar_K, hPzBar, hqzBar, hdist_lim⟩

/-- Corollary of Theorem 1 (`method.tex:99-100`): whenever the dual step-difference limit `wBar`
satisfies `‖wBar‖ ≠ 0`, `wBar` is a proof of primal infeasibility (`IsPrimalInfeasibilityProof`,
Eq. (2), `eqn: primal inf`). -/
theorem isPrimalInfeasibilityProof_of_xpipg_wBar_ne_zero
    {H : Matrix (Fin m) (Fin n) ℝ} {g : EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) {wBar : EuclideanSpace ℝ (Fin m)}
    (hbddD : BddBelow ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D))
    (hbddK : BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K))
    (hsep : sInf ((fun x ↦ ⟪matVec H x - g, wBar⟫_ℝ) '' D) =
      sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) + (1 / (ρ * β)) * ‖wBar‖ ^ 2)
    (hwBar : ‖wBar‖ ≠ 0) :
    IsPrimalInfeasibilityProof H g D K wBar := by
  rw [isPrimalInfeasibilityProof_iff]
  refine ⟨hbddD, hbddK, ?_⟩
  have hpos : 0 < (1 / (ρ * β)) * ‖wBar‖ ^ 2 :=
    mul_pos (one_div_pos.mpr (mul_pos hρ hβ))
      (sq_pos_of_ne_zero hwBar)
  linarith

/-- Corollary of Theorem 1 (`method.tex:99-100`): whenever the primal step-difference limit `zBar`
satisfies `‖zBar‖ ≠ 0`, `zBar` is a proof of dual infeasibility (`IsDualInfeasibilityProof`,
Eq. (3), `eqn: dual inf`). -/
theorem isDualInfeasibilityProof_of_xpipg_zBar_ne_zero
    {P : Matrix (Fin n) (Fin n) ℝ} {q : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin m) (Fin n) ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {zBar : EuclideanSpace ℝ (Fin n)} (hzBar_rec : zBar ∈ recessionCone D)
    (hHzBar : matVec H zBar ∈ K) (hPzBar : matVec P zBar = 0)
    (hqzBar : ⟪q, zBar⟫_ℝ = -(1 / (ρ * α)) * ‖zBar‖ ^ 2)
    (hzBar : ‖zBar‖ ≠ 0) :
    IsDualInfeasibilityProof P q H D K zBar := by
  rw [isDualInfeasibilityProof_iff]
  refine ⟨hPzBar, ?_, hHzBar, fun z hz ↦ by
    rw [add_comm]
    exact mem_recessionCone_iff.mp hzBar_rec z hz⟩
  have hpos : 0 < (1 / (ρ * α)) * ‖zBar‖ ^ 2 :=
    mul_pos (one_div_pos.mpr (mul_pos hρ hα)) (sq_pos_of_ne_zero hzBar)
  linarith

end TheoremInfeasibilityDetection

end Papers.arxiv_2203_04188
