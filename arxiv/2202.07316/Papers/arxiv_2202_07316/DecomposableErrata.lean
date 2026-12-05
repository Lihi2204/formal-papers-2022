module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2202_07316.Decomposable
public import Papers.arxiv_2202_07316.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Section 4 Counterexamples (`arXiv:2202.07316`)

Compiling counterexamples on genuine `EuclideanSpace` and `Optimization.NonlinearProgram` carriers
for the Section 4 source discrepancies in `main.tex`:

1. `counterexample_thm4_2_eq38`: Theorem 4.2 equation (38) fails with literal factor
   $(\bar{\rho}/2) \bm{d}_j^*$ (both block-projected and unprojected gradient forms).
2. `counterexample_thm4_5_ii_non_kkt`: 2-block infinite `IsAlg1Trajectory` with bounded merit,
   bounded sublevel sets, and convergent trajectory where $\eta > 0$ fails without CQ.
3. `counterexample_thm4_5_ii_fj_without_step_conv`: 2-block convex-polynomial
   `IsAlg1Trajectory` with bounded merit, bounded sublevel sets, and convergent subsequence
   where even Fritz–John ($\eta \ge 0$) fails without consecutive-step convergence or
   block-separable objective.

## Source correspondence

- `main.tex`, Theorem 4.2 eq. (38) and Theorem 4.5(ii).
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

section Helpers

private lemma hasGradientAt_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w + g w) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w - g w) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_coord {γ : Type*} [Fintype γ] [DecidableEq γ] (k : γ)
    (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k) (EuclideanSpace.single k (1 : ℝ)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun w : EuclideanSpace ℝ γ ↦ w k) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ γ) (EuclideanSpace.single k (1 : ℝ))) := by
    ext w
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma hasGradientAt_coord_pow {γ : Type*} [Fintype γ] [DecidableEq γ] (k : γ)
    (n : ℕ) (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k ^ n)
      (((n : ℝ) * z k ^ (n - 1)) • EuclideanSpace.single k (1 : ℝ)) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  simpa [mul_comm] using (hasGradientAt_coord k z).hasFDerivAt.pow n

private lemma convexOn_affine_sq {γ : Type*}
    (ℓ : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ γ ↦ (ℓ w + c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : ℓ (a • x + b • y) + c = a * (ℓ x + c) + b * (ℓ y + c) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x + b * ℓ y + c = a * ℓ x + b * ℓ y + (a + b) * c := by rw [hab, one_mul]
      _ = a * (ℓ x + c) + b * (ℓ y + c) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  have hsq : 0 ≤ a * b * ((ℓ x + c) - (ℓ y + c)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * (ℓ x + c) + b * (ℓ y + c)) ^ 2 + a * b * ((ℓ x + c) - (ℓ y + c)) ^ 2 =
      (a + b) * (a * (ℓ x + c) ^ 2 + b * (ℓ y + c) ^ 2) := by ring
  rw [hab, one_mul] at hid; linarith

private lemma twoBlock_mem_cnFeasibleSet_iff
    (gBlock : Fin 2 → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Fin 1 → ℝ)
    (P : NonlinearProgram
      (EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)))
      (Σ _ : Fin 2, Fin 1) Empty)
    (hcon : ∀ p z, P.eqCon p z = gBlock p.1 (blockProj z p.1) p.2)
    (φ₀ φ₁ : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) → Prop)
    (h₀ : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      gBlock 0 (blockProj z 0) 0 = 0 ↔ φ₀ z)
    (h₁ : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      gBlock 1 (blockProj z 1) 0 = 0 ↔ φ₁ z)
    (z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) :
    z ∈ cnFeasibleSet P univ univ ↔ φ₀ z ∧ φ₁ z := by
  rw [mem_cnFeasibleSet_iff]
  refine ⟨fun ⟨_, _, he⟩ ↦ ⟨(h₀ z).mp (by rw [← hcon ⟨0, 0⟩ z]; exact he ⟨0, 0⟩),
      (h₁ z).mp (by rw [← hcon ⟨1, 0⟩ z]; exact he ⟨1, 0⟩)⟩,
    fun ⟨hp0, hp1⟩ ↦ ⟨mem_univ _, mem_univ _, ?_⟩⟩
  rintro ⟨j, i⟩; fin_cases j <;> fin_cases i
  · exact (hcon ⟨0, 0⟩ z).trans ((h₀ z).mpr hp0)
  · exact (hcon ⟨1, 0⟩ z).trans ((h₁ z).mpr hp1)

end Helpers

/-! ### 1. Theorem 4.2 Equation (38): Factor `(ρ̄/2) d_j*` vs `ρ̄ d_j*` (`main.tex:888`) -/

/-- **Counterexample to Theorem 4.2 eq (38) (`main.tex` line 888)**: on a 2-block uniform convex
decomposable CN form of $f(x_0, x_1) = (x_0 + 1)^2 + x_1^2$ with $\bar{\rho} = 2$ and Slater's
condition at $z^* = 0 \in X(f)$, where $d_0^* = (-1, 0)$ and $d_1^* = (0, 0)$ minimize `(UCNP)_j`,
neither the block-projected equation $(\bar{\rho}/2) d_j^* + \nabla_j g(z^*) +
\sum_i \alpha_{ji}^* \nabla_j g_{ji}(z_j^*) = 0$ nor the literal unprojected equation
$(\bar{\rho}/2) \mathrm{blockEmb}_j(d_j^*) + \nabla g(z^*) + \sum_{j',i} \alpha_{j'i}^*
\nabla g_{j'i}(z^*) = 0$ admits any nonnegative multipliers $\alpha^* \ge 0$. -/
theorem counterexample_thm4_2_eq38 :
    let gBlock : ∀ _ : Fin 2,
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Fin 1 → ℝ := fun _ w _ ↦ w (Sum.inr 0)
    let P : NonlinearProgram
        (EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)))
        (Σ _ : Fin 2, Fin 1) Empty :=
      { obj := fun z ↦
          (z (Sum.inl ⟨0, 0⟩) + 1) ^ 2 + z (Sum.inr ⟨0, 0⟩) ^ 2 +
            (z (Sum.inl ⟨1, 0⟩) ^ 2 + z (Sum.inr ⟨1, 0⟩) ^ 2)
        eqCon := fun p z ↦ gBlock p.1 (blockProj z p.1) p.2
        ineqCon := fun e ↦ e.elim }
    let f : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) → ℝ :=
      fun x ↦ (x ⟨0, 0⟩ + 1) ^ 2 + x ⟨1, 0⟩ ^ 2
    let zStar : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) := 0
    let dStarBlock : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun j ↦ if j = 0 then pairEmb (WithLp.toLp 2 ![(-1 : ℝ)]) 0 else 0
    IsDecomposableCNFormOn P gBlock univ univ f ∧
    IsUniformConvexOn (jointSet univ univ) P.obj ∧
    (∀ z d : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      ⟪∇ P.obj z, d⟫_ℝ + ((2 : ℝ) / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z) ∧
    zStar ∈ cnPointSet P univ univ f ∧
    (∃ d' : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      ∀ (j : Fin 2) (i : Fin 1),
        ⟪∇ (fun w ↦ gBlock j w i) (blockProj zStar j), blockProj d' j⟫_ℝ < 0) ∧
    (∀ j : Fin 2,
      dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj zStar j) ∧
      IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj zStar) j, d⟫_ℝ + ((2 : ℝ) / 2 : ℝ) * ‖d‖ ^ 2)
        (blockTangentDirCone gBlock j (blockProj zStar j)) (dStarBlock j)) ∧
    (¬ ∃ αStar : ∀ _ : Fin 2, Fin 1 → ℝ,
      (∀ (j : Fin 2) (i : Fin 1), 0 ≤ αStar j i) ∧
      ∀ j : Fin 2, ((2 : ℝ) / 2 : ℝ) • dStarBlock j + blockProj (∇ P.obj zStar) j +
        ∑ i : Fin 1, αStar j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
    (¬ ∃ αStar : ∀ _ : Fin 2, Fin 1 → ℝ,
      (∀ (j : Fin 2) (i : Fin 1), 0 ≤ αStar j i) ∧
      ∀ j : Fin 2, ((2 : ℝ) / 2 : ℝ) • blockEmb j (dStarBlock j) + ∇ P.obj zStar +
        ∑ j' : Fin 2, ∑ i : Fin 1, αStar j' i • ∇ (P.eqCon ⟨j', i⟩) zStar = 0) := by
  intro gBlock P f zStar dStarBlock
  have hfeas_char : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      z ∈ cnFeasibleSet P univ univ ↔ z (Sum.inr ⟨0, 0⟩) = 0 ∧ z (Sum.inr ⟨1, 0⟩) = 0 :=
    twoBlock_mem_cnFeasibleSet_iff gBlock P (fun _ _ ↦ rfl) _ _
      (fun _ ↦ by simp [gBlock]) (fun _ ↦ by simp [gBlock])
  have hdeconv : IsDecomposableCNFormOn P gBlock univ univ f := by
    rw [isDecomposableCNFormOn_def, isCNFormOn_def, jointSet_univ_univ]
    refine ⟨⟨convex_univ, convex_univ, ⟨⟨0, 0⟩⟩, ?_, fun p ↦ ?_, fun x _ ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
    · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : ∀ u v c : ℝ, (a * u + b * v + c) ^ 2 + a * b * (u - v) ^ 2 =
          (a + b) * (a * (u + c) ^ 2 + b * (v + c) ^ 2) := by
        intro u v c; calc (a * u + b * v + c) ^ 2 + a * b * (u - v) ^ 2
            = (a * u + b * v + (a + b) * c) ^ 2 + a * b * (u - v) ^ 2 := by rw [hab, one_mul]
          _ = (a + b) * (a * (u + c) ^ 2 + b * (v + c) ^ 2) := by ring
      have ha1 := hsq (z₁ (Sum.inl ⟨0, 0⟩)) (z₂ (Sum.inl ⟨0, 0⟩)) 1
      have ha2 := hsq (z₁ (Sum.inr ⟨0, 0⟩)) (z₂ (Sum.inr ⟨0, 0⟩)) 0
      have ha3 := hsq (z₁ (Sum.inl ⟨1, 0⟩)) (z₂ (Sum.inl ⟨1, 0⟩)) 0
      have ha4 := hsq (z₁ (Sum.inr ⟨1, 0⟩)) (z₂ (Sum.inr ⟨1, 0⟩)) 0
      rw [hab, one_mul] at ha1 ha2 ha3 ha4
      nlinarith [mul_nonneg ha hb, sq_nonneg (z₁ (Sum.inl ⟨0, 0⟩) - z₂ (Sum.inl ⟨0, 0⟩)),
        sq_nonneg (z₁ (Sum.inr ⟨0, 0⟩) - z₂ (Sum.inr ⟨0, 0⟩)),
        sq_nonneg (z₁ (Sum.inl ⟨1, 0⟩) - z₂ (Sum.inl ⟨1, 0⟩)),
        sq_nonneg (z₁ (Sum.inr ⟨1, 0⟩) - z₂ (Sum.inr ⟨1, 0⟩))]
    · rcases p with ⟨j, i⟩; fin_cases i
      have hc : ConvexOn ℝ univ
          ⇑(EuclideanSpace.projₗ (Sum.inr (⟨j, 0⟩ : Σ _ : Fin 2, Fin 1) :
            (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) :=
        LinearMap.convexOn _ convex_univ
      convert hc using 1
      ext z; simp [P, gBlock]
    · refine ⟨0, (hfeas_char _).mpr ⟨by simp, by simp⟩, by simp [f, P], fun y' hy' ↦ ?_⟩
      obtain ⟨hy0, hy1⟩ := (hfeas_char _).mp hy'
      simp only [pairEmb_apply_inr] at hy0 hy1
      simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy0, hy1, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact le_rfl
  have hobj_grad : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      HasGradientAt P.obj
        ((2 * (z (Sum.inl ⟨0, 0⟩) + 1)) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
          (2 * z (Sum.inr ⟨0, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ) +
          ((2 * z (Sum.inl ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ) +
          (2 * z (Sum.inr ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ))) z := by
    intro z
    have h1 :=
      ((hasGradientAt_coord (Sum.inl (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) z).hasFDerivAt.add_const
        1).pow 2
    have h2 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inr ⟨0, 0⟩) ^ 2)
        ((2 * z (Sum.inr ⟨0, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inr (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have h3 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨1, 0⟩) ^ 2)
        ((2 * z (Sum.inl ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inl (⟨1, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have h4 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inr ⟨1, 0⟩) ^ 2)
        ((2 * z (Sum.inr ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inr (⟨1, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have h1' : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        (w (Sum.inl ⟨0, 0⟩) + 1) ^ 2)
        ((2 * (z (Sum.inl ⟨0, 0⟩) + 1)) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ)) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      convert h1 using 2
      norm_num; ring
    exact hasGradientAt_add' (hasGradientAt_add' h1' h2) (hasGradientAt_add' h3 h4)
  have huc : ∀ z d : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      ⟪∇ P.obj z, d⟫_ℝ + ((2 : ℝ) / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z := by
    intro z d
    rw [(hobj_grad z).gradient]
    simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real]
    have hnorm : ‖d‖ ^ 2 = d (Sum.inl ⟨0, 0⟩) ^ 2 + d (Sum.inr ⟨0, 0⟩) ^ 2 +
        d (Sum.inl ⟨1, 0⟩) ^ 2 + d (Sum.inr ⟨1, 0⟩) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
      simp; ring
    rw [hnorm]; simp only [P, PiLp.add_apply]; linarith
  have hunif : IsUniformConvexOn (jointSet univ univ) P.obj := by
    rw [jointSet_univ_univ, isUniformConvexOn_def]
    exact ⟨convex_univ, fun z _ ↦ (hobj_grad z).differentiableAt, 2, zero_lt_two,
      fun z _ d _ ↦ huc z d⟩
  have hg_grad : ∀ (j : Fin 2) (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      ∇ (fun u ↦ gBlock j u i) w = EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ) := by
    intro j i w; simpa [gBlock] using (hasGradientAt_coord (Sum.inr (0 : Fin 1)) w).gradient
  have hgrad0 : ∇ P.obj zStar = (2 : ℝ) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) := by
    rw [(hobj_grad zStar).gradient]
    simp [zStar]
  have htan : ∀ j d, d ∈ blockTangentDirCone gBlock j (blockProj zStar j) ↔
      d (Sum.inr 0) ≤ 0 := fun j d ↦ by
    rw [mem_blockTangentDirCone_iff]
    refine ⟨fun h ↦ by simpa [hg_grad, EuclideanSpace.inner_single_left] using h 0,
      fun h i ↦ by fin_cases i; simpa [hg_grad, EuclideanSpace.inner_single_left] using h⟩
  refine ⟨hdeconv, hunif, huc, ?_,
    ⟨WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)), fun j i ↦ by
      rw [hg_grad j i _, EuclideanSpace.inner_single_left, blockProj_apply_inr]; simp⟩,
    fun j ↦ ?_, ?_, ?_⟩
  · rw [mem_cnPointSet_iff]
    exact ⟨(hfeas_char zStar).mpr ⟨rfl, rfl⟩, by simp [f, P, zStar]⟩
  · fin_cases j
    · refine ⟨(htan 0 _).mpr (by simp [dStarBlock]), fun d hd ↦ ?_⟩
      change ⟪blockProj (∇ P.obj zStar) 0, dStarBlock 0⟫_ℝ +
          ((2 : ℝ) / 2 : ℝ) * ‖dStarBlock 0‖ ^ 2 ≤
        ⟪blockProj (∇ P.obj zStar) 0, d⟫_ℝ + ((2 : ℝ) / 2 : ℝ) * ‖d‖ ^ 2
      have hb : blockProj (∇ P.obj zStar) 0 =
          (2 : ℝ) • EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) := by
        rw [hgrad0]
        ext s; rcases s with i | i <;> fin_cases i <;>
          simp [blockProj_apply_inl, blockProj_apply_inr]
      rw [hb]
      simp only [real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [dStarBlock, ↓reduceIte, pairEmb_apply_inl, pairEmb_apply_inr,
        Matrix.cons_val_zero, PiLp.zero_apply]
      nlinarith [sq_nonneg (d (Sum.inl 0) + 1), sq_nonneg (d (Sum.inr 0))]
    · refine ⟨(htan 1 _).mpr (by simp [dStarBlock]), fun d hd ↦ ?_⟩
      change ⟪blockProj (∇ P.obj zStar) 1, dStarBlock 1⟫_ℝ +
          ((2 : ℝ) / 2 : ℝ) * ‖dStarBlock 1‖ ^ 2 ≤
        ⟪blockProj (∇ P.obj zStar) 1, d⟫_ℝ + ((2 : ℝ) / 2 : ℝ) * ‖d‖ ^ 2
      have hb : blockProj (∇ P.obj zStar) 1 = 0 := by
        rw [hgrad0]
        ext s; rcases s with i | i <;> fin_cases i <;>
          simp [blockProj_apply_inl, blockProj_apply_inr]
      rw [hb, inner_zero_left, inner_zero_left, zero_add, zero_add]
      have hd1 : dStarBlock 1 = 0 := by simp [dStarBlock]
      rw [hd1, norm_zero]
      have hdiv : ((2 : ℝ) / 2 : ℝ) = 1 := by norm_num
      nlinarith [sq_nonneg ‖d‖]
  · rintro ⟨αStar, _, hstat⟩
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0)) (hstat 0)
    have hgrad0' : blockProj (∇ P.obj zStar) 0 (Sum.inl 0) = 2 := by
      rw [hgrad0, blockProj_apply_inl]; simp
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      dStarBlock, ↓reduceIte, pairEmb_apply_inl, Matrix.cons_val_zero, hgrad0', Fin.sum_univ_one,
      hg_grad, PiLp.single_apply, reduceCtorEq, mul_zero, add_zero] at h0
    norm_num at h0
  · rintro ⟨αStar, _, hstat⟩
    have h0 := congr_arg (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨0, 0⟩)) (hstat 0)
    have hpeq : ∀ (j' : Fin 2) (i' : Fin 1), ∇ (P.eqCon ⟨j', i'⟩) zStar =
        EuclideanSpace.single (Sum.inr ⟨j', 0⟩) (1 : ℝ) := by
      intro j' i'
      rw [gradient_eqCon_eq_blockEmb hdeconv (by
        simpa [gBlock] using
          (hasGradientAt_coord (Sum.inr (0 : Fin 1)) (blockProj zStar j')).differentiableAt),
        hg_grad j' i' _]
      ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases b
      · by_cases ha : a = j' <;> simp [ha]
      · by_cases ha : a = j' <;> simp [ha]
    have hgrad0' : (∇ P.obj zStar) (Sum.inl ⟨0, 0⟩) = 2 := by rw [hgrad0]; simp
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      blockEmb_apply_inl_self, dStarBlock, ↓reduceIte, pairEmb_apply_inl, Matrix.cons_val_zero,
      hgrad0', Fin.sum_univ_two, Fin.sum_univ_one, hpeq, PiLp.single_apply, reduceCtorEq, mul_zero,
      add_zero] at h0
    norm_num at h0

/-! ### 2. Theorem 4.5(ii): 2-Block Trajectory Converging to Non-KKT Fritz–John Point -/

/-- **Counterexample to Theorem 4.5(ii) (`η > 0` fails without CQ)**: on the genuine 2-block
strongly/uniformly convex decomposable CN program $g(x_0, y_0, x_1, y_1) = x_0^2 + (y_0 - 2)^2 +
x_1^2 + y_1^2$ with $g_{00}(x_0, y_0) = y_0^2$ and $g_{10}(x_1, y_1) = y_1$, the explicit infinite
Algorithm 1 trajectory $z^k = (0, 2^{-k}, 0, 0)$, $\sigma_k = 8^{k+1}$, $\alpha_{00}^k = 2^{k+1}-1$,
$\alpha_{10}^k = 0$ solves every block subproblem `(CNP)_j`, has bounded merit and bounded
sublevel sets, and converges to $z^* = 0 \in X(\bm{g})$ satisfying normalized Fritz–John with
$\eta = 0$, yet admits no multipliers $(\eta, \lambda)$ with $\eta > 0$. -/
theorem counterexample_thm4_5_ii_non_kkt :
    let gBlock : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Fin 1 → ℝ :=
      fun j w _ ↦ if j = 0 then w (Sum.inr 0) ^ 2 else w (Sum.inr 0)
    let P : NonlinearProgram
        (EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)))
        (Σ _ : Fin 2, Fin 1) Empty :=
      { obj := fun z ↦
          z (Sum.inl ⟨0, 0⟩) ^ 2 + (z (Sum.inr ⟨0, 0⟩) - 2) ^ 2 +
            (z (Sum.inl ⟨1, 0⟩) ^ 2 + z (Sum.inr ⟨1, 0⟩) ^ 2)
        eqCon := fun p z ↦ gBlock p.1 (blockProj z p.1) p.2
        ineqCon := fun e ↦ e.elim }
    let f : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) → ℝ :=
      fun x ↦ x ⟨0, 0⟩ ^ 2 + 4 + x ⟨1, 0⟩ ^ 2
    let zSeq : ℕ → EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
      fun k ↦ WithLp.toLp 2 (Sum.elim (fun _ ↦ 0)
        (fun p : Σ _ : Fin 2, Fin 1 ↦ if p.1 = 0 then (2 : ℝ)⁻¹ ^ k else 0))
    let αSeq : ℕ → ∀ _ : Fin 2, Fin 1 → ℝ :=
      fun k j _ ↦ if j = 0 then (2 : ℝ) ^ (k + 1) - 1 else 0
    let σSeq : ℕ → ℝ := fun k ↦ (8 : ℝ) ^ (k + 1)
    let zStar : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) := 0
    IsDecomposableCNFormOn P gBlock univ univ f ∧
    IsAlg1Trajectory P gBlock zSeq αSeq σSeq 8 ∧
    (∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π) ∧
    (∀ π : ℝ, Bornology.IsBounded {z | P.obj z ≤ π}) ∧
    Tendsto zSeq atTop (𝓝 zStar) ∧
    Tendsto (fun k ↦ zSeq (k + 1) - zSeq k) atTop (𝓝 0) ∧
    zStar ∈ cnFeasibleSet P univ univ ∧
    P.IsFritzJohnPoint zStar 0 (fun p ↦ if p.1 = 0 then 1 else 0) isEmptyElim ∧
    ¬ ∃ (η : ℝ) (lam : ∀ _ : Fin 2, Fin 1 → ℝ), 0 < η ∧
      η • ∇ P.obj zStar + ∑ j : Fin 2, ∑ i : Fin 1, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 := by
  intro gBlock P f zSeq αSeq σSeq zStar
  have hfeas_char : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      z ∈ cnFeasibleSet P univ univ ↔ z (Sum.inr ⟨0, 0⟩) = 0 ∧ z (Sum.inr ⟨1, 0⟩) = 0 :=
    twoBlock_mem_cnFeasibleSet_iff gBlock P (fun _ _ ↦ rfl) _ _
      (fun _ ↦ by simp [gBlock]) (fun _ ↦ by simp [gBlock])
  have hdeconv : IsDecomposableCNFormOn P gBlock univ univ f := by
    rw [isDecomposableCNFormOn_def, isCNFormOn_def, jointSet_univ_univ]
    refine ⟨⟨convex_univ, convex_univ, ⟨⟨0, 0⟩⟩, ?_, fun p ↦ ?_, fun x _ ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
    · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : ∀ u v c : ℝ, (a * u + b * v + c) ^ 2 + a * b * (u - v) ^ 2 =
          (a + b) * (a * (u + c) ^ 2 + b * (v + c) ^ 2) := by
        intro u v c; calc (a * u + b * v + c) ^ 2 + a * b * (u - v) ^ 2
            = (a * u + b * v + (a + b) * c) ^ 2 + a * b * (u - v) ^ 2 := by rw [hab, one_mul]
          _ = (a + b) * (a * (u + c) ^ 2 + b * (v + c) ^ 2) := by ring
      have h1 := hsq (z₁ (Sum.inl ⟨0, 0⟩)) (z₂ (Sum.inl ⟨0, 0⟩)) 0
      have h2 := hsq (z₁ (Sum.inr ⟨0, 0⟩)) (z₂ (Sum.inr ⟨0, 0⟩)) (-2)
      have h3 := hsq (z₁ (Sum.inl ⟨1, 0⟩)) (z₂ (Sum.inl ⟨1, 0⟩)) 0
      have h4 := hsq (z₁ (Sum.inr ⟨1, 0⟩)) (z₂ (Sum.inr ⟨1, 0⟩)) 0
      rw [hab, one_mul] at h1 h2 h3 h4
      nlinarith [mul_nonneg ha hb, sq_nonneg (z₁ (Sum.inl ⟨0, 0⟩) - z₂ (Sum.inl ⟨0, 0⟩)),
        sq_nonneg (z₁ (Sum.inr ⟨0, 0⟩) - z₂ (Sum.inr ⟨0, 0⟩)),
        sq_nonneg (z₁ (Sum.inl ⟨1, 0⟩) - z₂ (Sum.inl ⟨1, 0⟩)),
        sq_nonneg (z₁ (Sum.inr ⟨1, 0⟩) - z₂ (Sum.inr ⟨1, 0⟩))]
    · rcases p with ⟨j, i⟩; fin_cases j <;> fin_cases i
      · convert convexOn_affine_sq
          (EuclideanSpace.projₗ (Sum.inr (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1) :
            (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) 0 using 1
        ext z; simp [P, gBlock]
      · have hc : ConvexOn ℝ univ
            ⇑(EuclideanSpace.projₗ (Sum.inr (⟨1, 0⟩ : Σ _ : Fin 2, Fin 1) :
              (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) :=
          LinearMap.convexOn _ convex_univ
        convert hc using 1
        ext z; simp [P, gBlock]
    · refine ⟨0, (hfeas_char _).mpr ⟨by simp, by simp⟩, ?_, fun y' hy' ↦ ?_⟩
      · simp [f, P]; ring
      · obtain ⟨hy0, hy1⟩ := (hfeas_char _).mp hy'; simp only [pairEmb_apply_inr] at hy0 hy1
        simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy0, hy1]; linarith
  have hobj_grad : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      HasGradientAt P.obj
        ((2 * z (Sum.inl ⟨0, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
          (2 * (z (Sum.inr ⟨0, 0⟩) - 2)) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ) +
          ((2 * z (Sum.inl ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ) +
          (2 * z (Sum.inr ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ))) z := by
    intro z
    have h1 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨0, 0⟩) ^ 2)
        ((2 * z (Sum.inl ⟨0, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inl (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have h2' : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        (w (Sum.inr ⟨0, 0⟩) - 2) ^ 2)
        ((2 * (z (Sum.inr ⟨0, 0⟩) - 2)) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ)) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      simpa [mul_comm] using
        ((hasGradientAt_coord (Sum.inr (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) z).hasFDerivAt.sub_const
          2).pow 2
    have h3 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨1, 0⟩) ^ 2)
        ((2 * z (Sum.inl ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inl (⟨1, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have h4 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inr ⟨1, 0⟩) ^ 2)
        ((2 * z (Sum.inr ⟨1, 0⟩)) • EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inr (⟨1, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    exact hasGradientAt_add' (hasGradientAt_add' h1 h2') (hasGradientAt_add' h3 h4)
  have hg_grad : ∀ (j : Fin 2) (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      HasGradientAt (fun u ↦ gBlock j u i)
        (if j = 0 then (2 * w (Sum.inr 0)) • EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)
          else EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) w := by
    intro j i w; fin_cases j
    · simpa [gBlock] using hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 w
    · simpa [gBlock] using hasGradientAt_coord (Sum.inr (0 : Fin 1)) w
  have htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq 8 := by
    rw [isAlg1Trajectory_def]
    refine ⟨by norm_num [σSeq], by norm_num, fun k ↦ by simp [σSeq, pow_succ'], fun k ↦ ?_⟩
    rw [isAlg1Step_def]; refine ⟨fun j ↦ ?_, fun j i ↦ ?_⟩
    · rw [gradient_augLagrangeBlock P gBlock (gaussSeidelState (zSeq k) (zSeq (k + 1)) j) j
        (αSeq k j) (σSeq k) (blockProj (zSeq (k + 1)) j)
        ((hobj_grad _).differentiableAt) fun i ↦ (hg_grad j i _).differentiableAt]
      rw [Fin.sum_univ_one, (hobj_grad _).gradient, (hg_grad j 0 _).gradient]
      fin_cases j
      · have hbu : blockUpdate (gaussSeidelState (zSeq k) (zSeq (k + 1)) 0) 0
            (blockProj (zSeq (k + 1)) 0) = zSeq (k + 1) := by
          ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
            simp [blockUpdate_def, gaussSeidelState_def, zSeq]
        rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, hbu]
        have halg : 2 * ((2 : ℝ)⁻¹ ^ (k + 1) - 2) +
            ((2 : ℝ) ^ (k + 1) - 1 + (8 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2) *
              (2 * (2 : ℝ)⁻¹ ^ (k + 1)) = 0 := by
          have hpow : (8 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (k + 1) := by
            rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, inv_pow]
            field_simp; ring
          have hinv : (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
            rw [inv_pow, mul_inv_cancel₀ (by positivity)]
          calc 2 * ((2 : ℝ)⁻¹ ^ (k + 1) - 2) +
                ((2 : ℝ) ^ (k + 1) - 1 + (8 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2) *
                  (2 * (2 : ℝ)⁻¹ ^ (k + 1))
              = 2 * ((2 : ℝ)⁻¹ ^ (k + 1) - 2) +
                  ((2 : ℝ) ^ (k + 1) - 1 + (2 : ℝ) ^ (k + 1)) * (2 * (2 : ℝ)⁻¹ ^ (k + 1)) := by
                rw [hpow]
            _ = 4 * ((2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) - 4 := by ring
            _ = 0 := by rw [hinv]; ring
        ext s; rcases s with i | i <;> fin_cases i
        · simp [blockProj_apply_inl, zSeq]
        · simpa [blockProj_apply_inr, gBlock, αSeq, σSeq, zSeq] using halg
      · have hbu : blockUpdate (gaussSeidelState (zSeq k) (zSeq (k + 1)) 1) 1
            (blockProj (zSeq (k + 1)) 1) = zSeq (k + 1) := by
          ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
            simp [blockUpdate_def, gaussSeidelState_def, zSeq]
        rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, hbu]
        ext s; rcases s with i | i <;> fin_cases i <;>
          simp [blockProj_apply_inl, blockProj_apply_inr, gBlock, αSeq, σSeq, zSeq]
    · fin_cases j <;> fin_cases i
      · simp only [αSeq, σSeq, gBlock, zSeq, blockProj_apply_inr, Sum.elim_inr]
        have hpow : (8 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (k + 1) := by
          rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, inv_pow]
          field_simp; ring
        rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl]
        simp only [↓reduceIte]
        rw [hpow, pow_succ (2 : ℝ) (k + 1)]; ring
      · simp [αSeq, gBlock, zSeq]
  have hmerit : ∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π := by
    refine ⟨12, fun k ↦ ?_⟩
    rw [alg1Merit_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    have hpow4 : (8 : ℝ) ^ (k + 1) * (((2 : ℝ)⁻¹ ^ k) ^ 2) ^ 2 = 8 * (2 : ℝ)⁻¹ ^ k := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, pow_succ', ← pow_mul, inv_pow, ← pow_mul,
        inv_pow, ← pow_mul]
      rw [show (2 : ℝ) ^ (k * (2 * 2)) = (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ k by
        rw [← pow_add]; congr 1; ring]
      field_simp
    have hinv_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hinv_nn : 0 ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    simp only [P, gBlock, σSeq, zSeq, blockProj_apply_inr, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_one, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
    norm_num
    have hpow4' : (8 : ℝ) ^ (k + 1) * (((1 / 2 : ℝ) ^ k) ^ 2) ^ 2 = 8 * (2 : ℝ)⁻¹ ^ k := by
      simpa [one_div] using hpow4
    have hinv_le' : (1 / 2 : ℝ) ^ k ≤ 1 := by simpa [one_div] using hinv_le
    have hinv_nn' : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [hpow4']
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)]
  have hlevel : ∀ π : ℝ, Bornology.IsBounded {z | P.obj z ≤ π} := by
    intro π; refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max π 0) + 2, fun z hz ↦ ?_⟩
    let e0 : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
      EuclideanSpace.single (Sum.inr (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) (2 : ℝ)
    have hsq : ‖z - e0‖ ^ 2 = P.obj z := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [P, e0]; ring
    have hn : ‖z - e0‖ ≤ Real.sqrt (max π 0) :=
      Real.le_sqrt_of_sq_le (hsq.symm ▸ le_trans hz (le_max_left _ _))
    have hnorm2 : ‖e0‖ = 2 := by
      have hsq2 : ‖e0‖ ^ 2 = 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
          Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [e0]; norm_num
      nlinarith [norm_nonneg e0]
    have htri := norm_le_add_norm_add z (-e0)
    rw [norm_neg, hnorm2] at htri; rw [← sub_eq_add_neg] at htri; linarith
  have hz_tend : Tendsto zSeq atTop (𝓝 zStar) := by
    have hinv : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hpi : Tendsto (fun k ↦ (zSeq k).ofLp) atTop (𝓝 zStar.ofLp) := by
      rw [tendsto_pi_nhds]; rintro (p | p)
      · simp [zSeq, zStar]
      · rcases p with ⟨j, i⟩; fin_cases j <;> fin_cases i
        · simpa [zSeq, zStar] using hinv
        · simp [zSeq, zStar]
    exact (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).continuousAt.tendsto.comp hpi
  have hstep_tend : Tendsto (fun k ↦ zSeq (k + 1) - zSeq k) atTop (𝓝 0) := by
    simpa using (hz_tend.comp (tendsto_add_atTop_nat 1)).sub hz_tend
  have hfeas : zStar ∈ cnFeasibleSet P univ univ := (hfeas_char zStar).mpr ⟨rfl, rfl⟩
  have hobj_zStar :
      ∇ P.obj zStar = (-4 : ℝ) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ) := by
    rw [(hobj_grad zStar).gradient]; simp [zStar]; ring_nf
  have heq_zStar : ∀ p : Σ _ : Fin 2, Fin 1, ∇ (P.eqCon p) zStar =
      if p.1 = 0 then 0 else EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ) := by
    intro ⟨j, i⟩
    have hd : DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j) :=
      (hg_grad j i _).differentiableAt
    rw [gradient_eqCon_eq_blockEmb hdeconv hd, (hg_grad j i _).gradient]
    fin_cases j
    · ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [zStar]
    · ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases b <;> by_cases ha : a = 1 <;> simp [ha]
  refine ⟨hdeconv, htraj, hmerit, hlevel, hz_tend, hstep_tend, hfeas, ?_, ?_⟩
  · rw [P.isFritzJohnPoint_iff_gradient, NonlinearProgram.isFeasible_iff]
    refine ⟨⟨fun p ↦ by simpa using (mem_cnFeasibleSet_iff.mp hfeas).2.2 p, fun e ↦ e.elim⟩,
      le_rfl, fun e ↦ e.elim, ?_, fun e ↦ e.elim, ?_⟩
    · simp [Fintype.sum_sigma, Fin.sum_univ_two]
    · simp [Fintype.sum_sigma, Fin.sum_univ_two, heq_zStar]
  · rintro ⟨η, lam, hη, hstat⟩
    have hcoord := congr_arg (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inr ⟨0, 0⟩)) hstat
    simp [Fin.sum_univ_two, hobj_zStar, heq_zStar] at hcoord
    linarith

/-! ### 3. Theorem 4.5(ii): Fritz–John Fails Without Consecutive-Step Convergence -/

/-- **Counterexample showing `hstep_conv` / `hsep` cannot be dropped from Theorem 4.5(ii)**:
on the 2-block convex-polynomial decomposable CN program
$g(x_0, y_0, x_1, y_1) = x_0^2 + \frac{1}{2}(x_0 + x_1)^2 + \frac{1}{2}(y_0 - 2)^2 +
\frac{1}{2}(y_1 - 2)^2$ with $g_{j0}(x_j, y_j) = x_j^2 - y_j$, the oscillating Algorithm 1
trajectory $z^k = ((-1)^k, 1, (-1)^k, 1)$, $\alpha^k \equiv -1$, $\sigma_k = 2^k$ solves every
Gauss–Seidel block subproblem at a global minimizer, has bounded merit and bounded sublevel sets,
and has a convergent subsequence $z^{2k} \to z^* = (1, 1, 1, 1) \in X(\bm{g})$, yet even the
normalized Fritz–John condition ($\eta \ge 0$) fails at $z^*$ because
$\nabla g(z^*) = (4, -1, 2, -1)$, $\nabla g_{00}(z^*) = (2, -1, 0, 0)$, and
$\nabla g_{10}(z^*) = (0, 0, 2, -1)$ are incompatible ($4 \eta + 2 \lambda_0 = 0$ and
$-\eta - \lambda_0 = 0$ force $\eta = \lambda_0 = 0$, while $-\eta - \lambda_1 = 0$ forces
$\lambda_1 = 0$). -/
theorem counterexample_thm4_5_ii_fj_without_step_conv :
    let gBlock : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Fin 1 → ℝ :=
      fun _ w _ ↦ w (Sum.inl 0) ^ 2 - w (Sum.inr 0)
    let P : NonlinearProgram
        (EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)))
        (Σ _ : Fin 2, Fin 1) Empty :=
      { obj := fun z ↦
          z (Sum.inl ⟨0, 0⟩) ^ 2 +
            (1 / 2 : ℝ) * (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)) ^ 2 +
            (1 / 2 : ℝ) * (z (Sum.inr ⟨0, 0⟩) - 2) ^ 2 +
            (1 / 2 : ℝ) * (z (Sum.inr ⟨1, 0⟩) - 2) ^ 2
        eqCon := fun p z ↦ gBlock p.1 (blockProj z p.1) p.2
        ineqCon := fun e ↦ e.elim }
    let f : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) → ℝ :=
      fun x ↦ x ⟨0, 0⟩ ^ 2 + (1 / 2 : ℝ) * (x ⟨0, 0⟩ + x ⟨1, 0⟩) ^ 2 +
        (1 / 2 : ℝ) * (x ⟨0, 0⟩ ^ 2 - 2) ^ 2 + (1 / 2 : ℝ) * (x ⟨1, 0⟩ ^ 2 - 2) ^ 2
    let zSeq : ℕ → EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
      fun k ↦ WithLp.toLp 2 (Sum.elim (fun _ ↦ (-1 : ℝ) ^ k) (fun _ ↦ 1))
    let αSeq : ℕ → ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ _ ↦ -1
    let σSeq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let zStar : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1))
    IsDecomposableCNFormOn P gBlock univ univ f ∧
    IsAlg1Trajectory P gBlock zSeq αSeq σSeq 2 ∧
    (∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π) ∧
    (∀ π : ℝ, Bornology.IsBounded {z | P.obj z ≤ π}) ∧
    Tendsto (zSeq ∘ fun k ↦ 2 * k) atTop (𝓝 zStar) ∧
    zStar ∈ cnFeasibleSet P univ univ ∧
    ¬ ∃ (η : ℝ) (lam : ∀ _ : Fin 2, Fin 1 → ℝ), 0 ≤ η ∧
      η + ∑ j : Fin 2, ∑ i : Fin 1, |lam j i| = 1 ∧
      η • ∇ P.obj zStar + ∑ j : Fin 2, ∑ i : Fin 1, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 := by
  intro gBlock P f zSeq αSeq σSeq zStar
  have hfeas_char : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      z ∈ cnFeasibleSet P univ univ ↔
        z (Sum.inr ⟨0, 0⟩) = z (Sum.inl ⟨0, 0⟩) ^ 2 ∧
        z (Sum.inr ⟨1, 0⟩) = z (Sum.inl ⟨1, 0⟩) ^ 2 :=
    twoBlock_mem_cnFeasibleSet_iff gBlock P (fun _ _ ↦ rfl) _ _
      (fun z ↦ by
        simp only [gBlock, blockProj_apply_inl, blockProj_apply_inr, sub_eq_zero]
        exact eq_comm)
      (fun z ↦ by
        simp only [gBlock, blockProj_apply_inl, blockProj_apply_inr, sub_eq_zero]
        exact eq_comm)
  have hdeconv : IsDecomposableCNFormOn P gBlock univ univ f := by
    rw [isDecomposableCNFormOn_def, isCNFormOn_def, jointSet_univ_univ]
    refine ⟨⟨convex_univ, convex_univ, ⟨⟨0, 0⟩⟩, ?_, fun p ↦ ?_, fun x _ ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
    · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : ∀ u₁ u₂ : ℝ, (a * u₁ + b * u₂) ^ 2 + a * b * (u₁ - u₂) ^ 2 =
          (a + b) * (a * u₁ ^ 2 + b * u₂ ^ 2) := fun u₁ u₂ ↦ by ring
      have h1 := hsq (z₁ (Sum.inl ⟨0, 0⟩)) (z₂ (Sum.inl ⟨0, 0⟩))
      have h2 := hsq (z₁ (Sum.inl ⟨0, 0⟩) + z₁ (Sum.inl ⟨1, 0⟩))
        (z₂ (Sum.inl ⟨0, 0⟩) + z₂ (Sum.inl ⟨1, 0⟩))
      have h3 := hsq (z₁ (Sum.inr ⟨0, 0⟩) - 2) (z₂ (Sum.inr ⟨0, 0⟩) - 2)
      have h4 := hsq (z₁ (Sum.inr ⟨1, 0⟩) - 2) (z₂ (Sum.inr ⟨1, 0⟩) - 2)
      have hc2 : a * (z₁ (Sum.inr ⟨0, 0⟩) - 2) + b * (z₂ (Sum.inr ⟨0, 0⟩) - 2) =
          a * z₁ (Sum.inr ⟨0, 0⟩) + b * z₂ (Sum.inr ⟨0, 0⟩) - 2 := by
        have : (a + b) * 2 = 2 := by rw [hab, one_mul]
        linarith
      have hc3 : a * (z₁ (Sum.inr ⟨1, 0⟩) - 2) + b * (z₂ (Sum.inr ⟨1, 0⟩) - 2) =
          a * z₁ (Sum.inr ⟨1, 0⟩) + b * z₂ (Sum.inr ⟨1, 0⟩) - 2 := by
        have : (a + b) * 2 = 2 := by rw [hab, one_mul]
        linarith
      rw [hab, one_mul] at h1 h2 h3 h4
      have hc1 : a * (z₁ (Sum.inl ⟨0, 0⟩) + z₁ (Sum.inl ⟨1, 0⟩)) +
          b * (z₂ (Sum.inl ⟨0, 0⟩) + z₂ (Sum.inl ⟨1, 0⟩)) =
          a * z₁ (Sum.inl ⟨0, 0⟩) + b * z₂ (Sum.inl ⟨0, 0⟩) +
            (a * z₁ (Sum.inl ⟨1, 0⟩) + b * z₂ (Sum.inl ⟨1, 0⟩)) := by ring
      rw [hc1] at h2; rw [hc2] at h3; rw [hc3] at h4
      nlinarith [mul_nonneg ha hb, sq_nonneg (z₁ (Sum.inl ⟨0, 0⟩) - z₂ (Sum.inl ⟨0, 0⟩)),
        sq_nonneg (z₁ (Sum.inl ⟨0, 0⟩) + z₁ (Sum.inl ⟨1, 0⟩) -
          (z₂ (Sum.inl ⟨0, 0⟩) + z₂ (Sum.inl ⟨1, 0⟩))),
        sq_nonneg (z₁ (Sum.inr ⟨0, 0⟩) - 2 - (z₂ (Sum.inr ⟨0, 0⟩) - 2)),
        sq_nonneg (z₁ (Sum.inr ⟨1, 0⟩) - 2 - (z₂ (Sum.inr ⟨1, 0⟩) - 2))]
    · rcases p with ⟨j, i⟩
      have h1 := convexOn_affine_sq (EuclideanSpace.projₗ
        (Sum.inl (⟨j, i⟩ : Σ _ : Fin 2, Fin 1) :
          (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1))) 0
      have h2 := (-(EuclideanSpace.projₗ
        (Sum.inr (⟨j, i⟩ : Σ _ : Fin 2, Fin 1) :
          (Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :
          EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) →ₗ[ℝ] ℝ)).convexOn
        convex_univ
      convert h1.add h2 using 1
      ext z; fin_cases i
      simp [P, gBlock, blockProj_apply_inl, blockProj_apply_inr, sub_eq_add_neg]
    · let y : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
        WithLp.toLp 2 fun p : Σ _ : Fin 2, Fin 1 ↦ x p ^ 2
      refine ⟨y, (hfeas_char _).mpr ⟨by simp [y], by simp [y]⟩, by simp [f, P, y],
        fun y' hy' ↦ ?_⟩
      obtain ⟨hy0, hy1⟩ := (hfeas_char _).mp hy'; simp only [pairEmb_apply_inr] at hy0 hy1
      simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy0, hy1]; exact le_rfl
  have hobj_grad : ∀ z : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)),
      HasGradientAt P.obj
        ((2 * z (Sum.inl ⟨0, 0⟩) + (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩))) •
            EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
          (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)) •
            EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ) +
          ((z (Sum.inr ⟨0, 0⟩) - 2) • EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ) +
           (z (Sum.inr ⟨1, 0⟩) - 2) • EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ))) z := by
    intro z
    have h0 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨0, 0⟩) ^ 2)
        ((2 * z (Sum.inl ⟨0, 0⟩)) • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ)) z := by
      simpa using hasGradientAt_coord_pow (Sum.inl (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1)) 2 z
    have hsum : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        w (Sum.inl ⟨0, 0⟩) + w (Sum.inl ⟨1, 0⟩))
        (EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
          EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ)) z :=
      hasGradientAt_add' (hasGradientAt_coord (Sum.inl ⟨0, 0⟩) z)
        (hasGradientAt_coord (Sum.inl ⟨1, 0⟩) z)
    have h1 : HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        (1 / 2 : ℝ) * (w (Sum.inl ⟨0, 0⟩) + w (Sum.inl ⟨1, 0⟩)) ^ 2)
        ((z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)) •
          (EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
           EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ))) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      convert (hsum.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ) using 1
      ext v; simp [map_add]; ring
    have hr : ∀ p : Σ _ : Fin 2, Fin 1, HasGradientAt (fun w :
        EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
        (1 / 2 : ℝ) * (w (Sum.inr p) - 2) ^ 2)
        ((z (Sum.inr p) - 2) • EuclideanSpace.single (Sum.inr p) (1 : ℝ)) z := by
      intro p; rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      convert (((hasGradientAt_coord (Sum.inr p) z).hasFDerivAt.sub_const 2).pow 2).const_mul
        (1 / 2 : ℝ) using 1
      ext v; simp; ring
    have htot := hasGradientAt_add' (hasGradientAt_add' h0 h1) (hasGradientAt_add' (hr ⟨0, 0⟩)
      (hr ⟨1, 0⟩))
    convert htot using 1
    · ext w; simp [P]; ring
    · simp only [smul_add, add_smul]; abel
  have hg_grad : ∀ (j : Fin 2) (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      HasGradientAt (fun u ↦ gBlock j u i)
        ((2 * w (Sum.inl 0)) • EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) -
          EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) w := fun j i w ↦ by
    simpa [gBlock] using hasGradientAt_sub' (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 w)
      (hasGradientAt_coord (Sum.inr (0 : Fin 1)) w)
  have htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq 2 := by
    rw [isAlg1Trajectory_def]
    refine ⟨by norm_num [σSeq], by norm_num, fun k ↦ by simp [σSeq, pow_succ'], fun k ↦ ?_⟩
    rw [isAlg1Step_def]; refine ⟨fun j ↦ ?_, fun j i ↦ ?_⟩
    · rw [gradient_augLagrangeBlock P gBlock (gaussSeidelState (zSeq k) (zSeq (k + 1)) j) j
        (αSeq k j) (σSeq k) (blockProj (zSeq (k + 1)) j)
        ((hobj_grad _).differentiableAt) fun i ↦ (hg_grad j i _).differentiableAt]
      rw [Fin.sum_univ_one, (hobj_grad _).gradient, (hg_grad j 0 _).gradient]
      have hfeas_step : gBlock j (blockProj (zSeq (k + 1)) j) 0 = 0 := by
        simp only [gBlock, zSeq, blockProj_apply_inl, blockProj_apply_inr, Sum.elim_inl,
          Sum.elim_inr]
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hfeas_step, mul_zero, add_zero]
      fin_cases j
      · have hbu : blockUpdate (gaussSeidelState (zSeq k) (zSeq (k + 1)) 0) 0
            (blockProj (zSeq (k + 1)) 0) =
            WithLp.toLp 2 (Sum.elim
              (fun p : Σ _ : Fin 2, Fin 1 ↦ if p.1 = 0 then (-1 : ℝ) ^ (k + 1) else (-1 : ℝ) ^ k)
              (fun _ ↦ 1)) := by
          ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
            simp [blockUpdate_def, gaussSeidelState_def, zSeq]
        rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, hbu]
        ext s; rcases s with i | i <;> fin_cases i
        · simp [blockProj_apply_inl, αSeq, zSeq, pow_succ]
        · simp [blockProj_apply_inr, αSeq]; norm_num
      · have hbu : blockUpdate (gaussSeidelState (zSeq k) (zSeq (k + 1)) 1) 1
            (blockProj (zSeq (k + 1)) 1) = zSeq (k + 1) := by
          ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
            simp [blockUpdate_def, gaussSeidelState_def, zSeq]
        rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, hbu]
        ext s; rcases s with i | i <;> fin_cases i
        · simp [blockProj_apply_inl, αSeq, zSeq]; ring
        · simp [blockProj_apply_inr, αSeq, zSeq]; norm_num
    · simp only [αSeq, gBlock, zSeq, blockProj_apply_inl, blockProj_apply_inr, Sum.elim_inl,
        Sum.elim_inr]
      have hsq1 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [hsq1]; ring
  have hmerit : ∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π := by
    refine ⟨4, fun k ↦ ?_⟩
    rw [alg1Merit_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hsq2 : ((-1 : ℝ) ^ k + (-1 : ℝ) ^ k) ^ 2 = 4 := by
      rw [← two_mul, mul_pow]; norm_num [hsq1]
    simp only [P, gBlock, zSeq, blockProj_apply_inl, blockProj_apply_inr, Sum.elim_inl,
      Sum.elim_inr, hsq1, hsq2, Fin.sum_univ_one]
    norm_num
  have hlevel : ∀ π : ℝ, Bornology.IsBounded {z | P.obj z ≤ π} := by
    intro π; refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (8 * max π 0) + 4, fun z hz ↦ ?_⟩
    have hz_nonneg : P.obj z ≤ max π 0 := le_trans hz (le_max_left _ _)
    have hcoord_bd : (z (Sum.inl ⟨0, 0⟩)) ^ 2 + (z (Sum.inl ⟨1, 0⟩)) ^ 2 +
        (z (Sum.inr ⟨0, 0⟩) - 2) ^ 2 + (z (Sum.inr ⟨1, 0⟩) - 2) ^ 2 ≤ 8 * max π 0 := by
      have h1 : (z (Sum.inl ⟨1, 0⟩)) ^ 2 ≤
          2 * (z (Sum.inl ⟨0, 0⟩)) ^ 2 + 2 * (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)) ^ 2 := by
        nlinarith [sq_nonneg (2 * z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩))]
      have hobj_eq : P.obj z = z (Sum.inl ⟨0, 0⟩) ^ 2 +
          (1 / 2 : ℝ) * (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)) ^ 2 +
          (1 / 2 : ℝ) * (z (Sum.inr ⟨0, 0⟩) - 2) ^ 2 +
          (1 / 2 : ℝ) * (z (Sum.inr ⟨1, 0⟩) - 2) ^ 2 := rfl
      rw [hobj_eq] at hz_nonneg
      nlinarith [sq_nonneg (z (Sum.inl ⟨0, 0⟩)),
        sq_nonneg (z (Sum.inl ⟨0, 0⟩) + z (Sum.inl ⟨1, 0⟩)),
        sq_nonneg (z (Sum.inr ⟨0, 0⟩) - 2), sq_nonneg (z (Sum.inr ⟨1, 0⟩) - 2)]
    let c : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2))
    have hsq_zc : ‖z - c‖ ^ 2 = (z (Sum.inl ⟨0, 0⟩)) ^ 2 + (z (Sum.inl ⟨1, 0⟩)) ^ 2 +
        (z (Sum.inr ⟨0, 0⟩) - 2) ^ 2 + (z (Sum.inr ⟨1, 0⟩) - 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [c]; ring
    have hc_norm : ‖c‖ ≤ 4 := by
      have hcsq : ‖c‖ ^ 2 = 8 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sigma,
          Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [c]; norm_num
      nlinarith [norm_nonneg c]
    have hn : ‖z - c‖ ≤ Real.sqrt (8 * max π 0) :=
      Real.le_sqrt_of_sq_le (hsq_zc.symm ▸ hcoord_bd)
    have htri := norm_le_add_norm_add z (-c)
    rw [norm_neg] at htri; rw [← sub_eq_add_neg] at htri; linarith
  have hz_tend : Tendsto (zSeq ∘ fun k ↦ 2 * k) atTop (𝓝 zStar) := by
    have hev : ∀ k : ℕ, zSeq (2 * k) = zStar := fun k ↦ by
      ext s; rcases s with p | p <;> simp [zSeq, zStar, pow_mul]
    simpa only [Function.comp_def, hev] using tendsto_const_nhds
  have hfeas : zStar ∈ cnFeasibleSet P univ univ :=
    (hfeas_char zStar).mpr ⟨by simp [zStar], by simp [zStar]⟩
  have hobj_zStar : ∇ P.obj zStar =
      4 • EuclideanSpace.single (Sum.inl ⟨0, 0⟩) (1 : ℝ) +
      2 • EuclideanSpace.single (Sum.inl ⟨1, 0⟩) (1 : ℝ) -
      EuclideanSpace.single (Sum.inr ⟨0, 0⟩) (1 : ℝ) -
      EuclideanSpace.single (Sum.inr ⟨1, 0⟩) (1 : ℝ) := by
    rw [(hobj_grad zStar).gradient]
    simp only [zStar, Sum.elim_inl, Sum.elim_inr]
    ext s; rcases s with ⟨j, i⟩ | ⟨j, i⟩ <;> fin_cases j <;> fin_cases i <;> simp <;> norm_num
  have heq_zStar : ∀ j i, ∇ (P.eqCon ⟨j, i⟩) zStar =
      2 • EuclideanSpace.single (Sum.inl ⟨j, 0⟩) (1 : ℝ) -
      EuclideanSpace.single (Sum.inr ⟨j, 0⟩) (1 : ℝ) := by
    intro j i
    have hd := (hg_grad j i (blockProj zStar j)).differentiableAt
    rw [gradient_eqCon_eq_blockEmb hdeconv hd, (hg_grad j i _).gradient]
    ext s; rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases b <;> by_cases ha : a = j <;>
      simp [ha, zStar]
  refine ⟨hdeconv, htraj, hmerit, hlevel, hz_tend, hfeas, ?_⟩
  rintro ⟨η, lam, _, hsum1, hstat⟩
  have c0 := congr_arg (fun w : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
    w (Sum.inl ⟨0, 0⟩)) hstat
  have c1 := congr_arg (fun w : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
    w (Sum.inr ⟨0, 0⟩)) hstat
  have c2 := congr_arg (fun w : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 2, Fin 1)) ↦
    w (Sum.inr ⟨1, 0⟩)) hstat
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Fin.sum_univ_two,
    Fin.sum_univ_one, hobj_zStar, heq_zStar, PiLp.sub_apply, PiLp.single_apply] at c0 c1 c2
  simp at c0 c1 c2
  have hη0 : η = 0 := by linarith
  have hl0 : lam 0 0 = 0 := by linarith
  have hl1 : lam 1 0 = 0 := by linarith
  simp [Fin.sum_univ_two, hη0, hl0, hl1] at hsum1

end Papers.arxiv_2202_07316
