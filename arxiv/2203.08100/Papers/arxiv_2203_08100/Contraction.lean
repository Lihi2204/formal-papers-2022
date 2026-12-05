module

public import Papers.arxiv_2203_08100.SelfMap

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# `L^∞` Contraction of the Linearized Transport Operator (`arXiv:2203.08100`, Section 3)

Weighted `L^∞` contraction estimate (`Proposition \ref{pr-con}`, `\eqref{r-t}`–`\eqref{r-t2}`) for
Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field degeneracy:
1D case* (`arXiv:2203.08100`, `main.tex` lines 659–743).

## Main declarations

* `Papers.arxiv_2203_08100.slabSupNorm`, `Papers.arxiv_2203_08100.slabSupNorm_def`:
  spatial-temporal `L^∞([0, T] × ℝ)` supremum norm `‖f‖_{L^∞_T L^∞}`.
* `Papers.arxiv_2203_08100.pr_con_pointwise`: uniform per-component `(1 / 6)` contraction
  bound on `[0, T] × ℝ` for sufficiently small `T > 0`.
* `Papers.arxiv_2203_08100.pr_con`: `Proposition \ref{pr-con}` (`main.tex` lines 659–743),
  showing `Φ` is a contraction on `X_α × Y_{β, 1} × Y_{β, 2}` in the `L^∞_T L^∞` norm with
  contraction factor `1 / 2 ∈ (0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 242–245 (`‖f‖_{L^∞_T L^∞}`): `slabSupNorm`.
  * Lines 659–743 (`Proposition \ref{pr-con}`, `\eqref{r-t}`–`\eqref{r-t2}`): `pr_con_pointwise`,
    `pr_con`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. `L^∞([0, T] × ℝ)` Supremum Norm -/

section SlabSupNorm

/-- The `L^∞([0, T] × ℝ)` supremum norm `‖f‖_{L^∞_T L^∞}` (`main.tex` line 244). -/
noncomputable def slabSupNorm (T : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc 0 T ×ˢ Set.univ))

/-- Definitional unfolding of `slabSupNorm`. -/
theorem slabSupNorm_def (T : ℝ) (f : ℝ × ℝ → ℝ) :
    slabSupNorm T f = sSup ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc 0 T ×ˢ Set.univ)) := by
  rw [slabSupNorm]

/-- Upper boundedness of `{|f(t, x)| : t ∈ [0, T], x ∈ ℝ}` from a uniform bound `M`. -/
theorem bddAbove_slab_of_le {T M : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |f (t, x)| ≤ M) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc 0 T ×ˢ Set.univ)) :=
  ⟨M, by rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩; exact hf t ht x⟩

/-- Nonnegativity of `slabSupNorm T f` whenever `0 ≤ T` and `f` is bounded on `[0, T] × ℝ`. -/
theorem slabSupNorm_nonneg {T : ℝ} (hT : 0 ≤ T) {f : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc 0 T ×ˢ Set.univ))) :
    0 ≤ slabSupNorm T f := by
  rw [slabSupNorm_def]
  exact (abs_nonneg (f (0, 0))).trans (le_csSup hbdd ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ _⟩, rfl⟩)

/-- Pointwise bound `|f (t, x)| ≤ slabSupNorm T f` for `(t, x) ∈ [0, T] × ℝ`. -/
theorem abs_le_slabSupNorm {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc 0 T ×ˢ Set.univ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |f (t, x)| ≤ slabSupNorm T f := by
  rw [slabSupNorm_def]
  exact le_csSup hbdd ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩

/-- Upper bound `slabSupNorm T f ≤ M` from a uniform pointwise bound `M ≥ 0` on `[0, T] × ℝ`. -/
theorem slabSupNorm_le {T M : ℝ} (hT : 0 ≤ T) {f : ℝ × ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |f (t, x)| ≤ M) :
    slabSupNorm T f ≤ M := by
  rw [slabSupNorm_def]
  refine csSup_le ⟨|f (0, 0)|, ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ _⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
  exact hf t ht x

end SlabSupNorm

/-! ### 2. Characteristic Difference Representation and Contraction (`Proposition \ref{pr-con}`) -/

section Contraction

private lemma hasDerivWithinAt_comp_curve {T : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {γ' s : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 T ×ˢ Set.univ)) (hT : 0 < T)
    (hγ : HasDerivWithinAt γ γ' (Set.Icc 0 T) s) (hs : s ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ f (τ, γ τ))
      (timeDeriv T f (s, γ s) + γ' * spaceDeriv f (s, γ s)) (Set.Icc 0 T) s := by
  have hfd := (hf.differentiableOn one_ne_zero (s, γ s) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun τ ↦ (τ, γ τ)) ((1 : ℝ), γ') (Set.Icc 0 T) s :=
    (hasDerivWithinAt_id s _).prodMk hγ
  have hmaps_p : MapsTo (fun τ ↦ (τ, γ τ)) (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
    fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hcomp := hfd.comp_hasDerivWithinAt s hpath hmaps_p
  refine hcomp.congr_deriv ?_
  have hdecomp : ((1 : ℝ), γ') = (1, 0) + γ' • (0, 1) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul,
    ContDiffOn.timeDeriv_eq_fderivWithin hf hT hs,
    ContDiffOn.spaceDeriv_eq_fderivWithin hf hs]

private lemma phiR_sub_eq_integral {T a α A₀ A₁ A₂ : ℝ} {F R₀ : ℝ → ℝ}
    {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv₁_cd : ContDiffOn ℝ 1 v₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hv₁_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v₁ (t, x) ∧ v₁ (t, x) ≤ A₁)
    (hv₁_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v₁ (t, x) ^ a * |spaceDeriv v₁ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hv₂_cd : ContDiffOn ℝ 1 v₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hv₂_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v₂ (t, x) ∧ v₂ (t, x) ≤ A₁)
    (hv₂_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v₂ (t, x) ^ a * |spaceDeriv v₂ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hRbar₁_cd : ContDiffOn ℝ 1 Rbar₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar₁_cd : ContDiffOn ℝ 1 Sbar₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hRbar₂_cd : ContDiffOn ℝ 1 Rbar₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar₂_cd : ContDiffOn ℝ 1 Sbar₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hu₀_cd : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)))
    (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 R₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    phiR T a F R₀ v₁ Rbar₁ Sbar₁ (t, x) - phiR T a F R₀ v₂ Rbar₂ Sbar₂ (t, x) =
      ∫ s in (0 : ℝ)..t,
        (rhsN1L a F v₁ Rbar₁ Sbar₁ (s, charMinus T a v₁ s t x) -
          rhsN1L a F v₂ Rbar₂ Sbar₂ (s, charMinus T a v₁ s t x) +
          (v₁ (s, charMinus T a v₁ s t x) ^ a - v₂ (s, charMinus T a v₁ s t x) ^ a) *
            spaceDeriv (phiR T a F R₀ v₂ Rbar₂ Sbar₂) (s, charMinus T a v₁ s t x)) := by
  let R₁ := phiR T a F R₀ v₁ Rbar₁ Sbar₁
  let R₂ := phiR T a F R₀ v₂ Rbar₂ Sbar₂
  let γ : ℝ → ℝ := fun s ↦ charMinus T a v₁ s t x
  have hlin₁ := phi_solves_linear_transport hT ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad
    hRbar₁_cd hSbar₁_cd hu₀_cd hR₀_cd hS₀_cd hF_cd
  have hlin₂ := phi_solves_linear_transport hT ha hA₀ hA₂ hv₂_cd hv₂_bnd hv₂_grad
    hRbar₂_cd hSbar₂_cd hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin₁ hlin₂
  rcases hlin₁ with ⟨hR₁_cd, _, _, hinit₁, hpde₁, _⟩
  rcases hlin₂ with ⟨hR₂_cd, _, _, hinit₂, hpde₂, _⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := by
    have hc := (continuousOn_charCurve ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad (sign := -1)).comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      (fun s hs ↦ ⟨hs, ht, mem_univ x⟩)
    exact hc.congr fun s _ ↦ by simp [γ, charMinus_def]
  have hγ_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (-v₁ (s, γ s) ^ a) (Set.Icc 0 T) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_charCurve ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad hs ht x (sign := -1)
    simpa only [γ, charMinus_def, charField_def, neg_one_mul] using hd
  let g : ℝ → ℝ := fun s ↦ R₁ (s, γ s) - R₂ (s, γ s)
  let g' : ℝ → ℝ := fun s ↦
    rhsN1L a F v₁ Rbar₁ Sbar₁ (s, γ s) - rhsN1L a F v₂ Rbar₂ Sbar₂ (s, γ s) +
      (v₁ (s, γ s) ^ a - v₂ (s, γ s) ^ a) * spaceDeriv R₂ (s, γ s)
  have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s := fun s hs ↦ by
    have hd₁ := hasDerivWithinAt_comp_curve hR₁_cd hT (hγ_deriv s hs) hs
    have hd₂ := hasDerivWithinAt_comp_curve hR₂_cd hT (hγ_deriv s hs) hs
    refine (hd₁.sub hd₂).congr_deriv ?_
    dsimp [g']
    have hp1 := (hpde₁ s hs (γ s)).1
    have hp2 := (hpde₂ s hs (γ s)).1
    linarith
  have hpath : ContinuousOn (fun s ↦ (s, γ s)) (Set.Icc 0 T) :=
    continuousOn_id.prodMk hγ_cont
  have hmaps : MapsTo (fun s ↦ (s, γ s)) (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_c : ContinuousOn g (Set.Icc 0 T) :=
    (hR₁_cd.continuousOn.comp hpath hmaps).sub (hR₂_cd.continuousOn.comp hpath hmaps)
  have hR₂x_c : ContinuousOn (spaceDeriv R₂) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hR₂_cd hT (m := 0)).continuousOn
  have hrhs₁_c :=
    (rhsNL_contDiffOn (a := a) hA₀ hv₁_cd hRbar₁_cd hSbar₁_cd hv₁_bnd hF_cd).1.continuousOn
  have hrhs₂_c :=
    (rhsNL_contDiffOn (a := a) hA₀ hv₂_cd hRbar₂_cd hSbar₂_cd hv₂_bnd hF_cd).1.continuousOn
  have hg'_c : ContinuousOn g' (Set.Icc 0 T) :=
    ((hrhs₁_c.comp hpath hmaps).sub (hrhs₂_c.comp hpath hmaps)).add
      ((((hv₁_cd.continuousOn.comp hpath hmaps).rpow_const fun s hs ↦
        Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos (γ s) (-α)))
          (hv₁_bnd s hs (γ s)).1).ne').sub
        ((hv₂_cd.continuousOn.comp hpath hmaps).rpow_const fun s hs ↦
          Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos (γ s) (-α)))
            (hv₂_bnd s hs (γ s)).1).ne')).mul
        (hR₂x_c.comp hpath hmaps))
  have hsub_uIcc := Set.uIcc_subset_Icc h0_mem ht
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg_c.mono hsub_Icc)
    (fun s hs ↦ by
      have hs_ioo : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact (hderiv s (Ioo_subset_Icc_self hs_ioo)).hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2))
    (hg'_c.mono hsub_uIcc).intervalIntegrable
  have hg0 : g 0 = 0 := by
    dsimp [g, R₁, R₂]; rw [(hinit₁ (γ 0)).1, (hinit₂ (γ 0)).1, sub_self]
  have hgt : g t = R₁ (t, x) - R₂ (t, x) := by
    dsimp [g, γ]; rw [charMinus_def, charCurve_init ht]
  rw [hgt, hg0, sub_zero] at hftc
  dsimp only [g', γ] at hftc
  exact hftc.symm

private lemma phiS_sub_eq_integral {T a α A₀ A₁ A₂ : ℝ} {F S₀ : ℝ → ℝ}
    {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv₁_cd : ContDiffOn ℝ 1 v₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hv₁_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v₁ (t, x) ∧ v₁ (t, x) ≤ A₁)
    (hv₁_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v₁ (t, x) ^ a * |spaceDeriv v₁ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hv₂_cd : ContDiffOn ℝ 1 v₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hv₂_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v₂ (t, x) ∧ v₂ (t, x) ≤ A₁)
    (hv₂_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v₂ (t, x) ^ a * |spaceDeriv v₂ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hRbar₁_cd : ContDiffOn ℝ 1 Rbar₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar₁_cd : ContDiffOn ℝ 1 Sbar₁ (Set.Icc 0 T ×ˢ Set.univ))
    (hRbar₂_cd : ContDiffOn ℝ 1 Rbar₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar₂_cd : ContDiffOn ℝ 1 Sbar₂ (Set.Icc 0 T ×ˢ Set.univ))
    (hu₀_cd : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)))
    (hR₀_cd : ContDiff ℝ 1 S₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    phiS T a F S₀ v₁ Rbar₁ Sbar₁ (t, x) - phiS T a F S₀ v₂ Rbar₂ Sbar₂ (t, x) =
      ∫ s in (0 : ℝ)..t,
        (rhsN2L a F v₁ Rbar₁ Sbar₁ (s, charPlus T a v₁ s t x) -
          rhsN2L a F v₂ Rbar₂ Sbar₂ (s, charPlus T a v₁ s t x) -
          (v₁ (s, charPlus T a v₁ s t x) ^ a - v₂ (s, charPlus T a v₁ s t x) ^ a) *
            spaceDeriv (phiS T a F S₀ v₂ Rbar₂ Sbar₂) (s, charPlus T a v₁ s t x)) := by
  let S₁ := phiS T a F S₀ v₁ Rbar₁ Sbar₁
  let S₂ := phiS T a F S₀ v₂ Rbar₂ Sbar₂
  let γ : ℝ → ℝ := fun s ↦ charPlus T a v₁ s t x
  have hlin₁ := phi_solves_linear_transport hT ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad
    hRbar₁_cd hSbar₁_cd hu₀_cd hR₀_cd hS₀_cd hF_cd
  have hlin₂ := phi_solves_linear_transport hT ha hA₀ hA₂ hv₂_cd hv₂_bnd hv₂_grad
    hRbar₂_cd hSbar₂_cd hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin₁ hlin₂
  rcases hlin₁ with ⟨_, hS₁_cd, _, hinit₁, hpde₁, _⟩
  rcases hlin₂ with ⟨_, hS₂_cd, _, hinit₂, hpde₂, _⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := by
    have hc := (continuousOn_charCurve ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad (sign := 1)).comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      (fun s hs ↦ ⟨hs, ht, mem_univ x⟩)
    exact hc.congr fun s _ ↦ by simp [γ, charPlus_def]
  have hγ_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (v₁ (s, γ s) ^ a) (Set.Icc 0 T) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_charCurve ha hA₀ hA₂ hv₁_cd hv₁_bnd hv₁_grad hs ht x (sign := 1)
    simpa only [γ, charPlus_def, charField_def, one_mul] using hd
  let g : ℝ → ℝ := fun s ↦ S₁ (s, γ s) - S₂ (s, γ s)
  let g' : ℝ → ℝ := fun s ↦
    rhsN2L a F v₁ Rbar₁ Sbar₁ (s, γ s) - rhsN2L a F v₂ Rbar₂ Sbar₂ (s, γ s) -
      (v₁ (s, γ s) ^ a - v₂ (s, γ s) ^ a) * spaceDeriv S₂ (s, γ s)
  have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s := fun s hs ↦ by
    have hd₁ := hasDerivWithinAt_comp_curve hS₁_cd hT (hγ_deriv s hs) hs
    have hd₂ := hasDerivWithinAt_comp_curve hS₂_cd hT (hγ_deriv s hs) hs
    refine (hd₁.sub hd₂).congr_deriv ?_
    dsimp [g']
    have hp1 := (hpde₁ s hs (γ s)).2.1
    have hp2 := (hpde₂ s hs (γ s)).2.1
    linarith
  have hpath : ContinuousOn (fun s ↦ (s, γ s)) (Set.Icc 0 T) :=
    continuousOn_id.prodMk hγ_cont
  have hmaps : MapsTo (fun s ↦ (s, γ s)) (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
    fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_c : ContinuousOn g (Set.Icc 0 T) :=
    (hS₁_cd.continuousOn.comp hpath hmaps).sub (hS₂_cd.continuousOn.comp hpath hmaps)
  have hS₂x_c : ContinuousOn (spaceDeriv S₂) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hS₂_cd hT (m := 0)).continuousOn
  have hrhs₁_c :=
    (rhsNL_contDiffOn (a := a) hA₀ hv₁_cd hRbar₁_cd hSbar₁_cd hv₁_bnd hF_cd).2.continuousOn
  have hrhs₂_c :=
    (rhsNL_contDiffOn (a := a) hA₀ hv₂_cd hRbar₂_cd hSbar₂_cd hv₂_bnd hF_cd).2.continuousOn
  have hg'_c : ContinuousOn g' (Set.Icc 0 T) :=
    ((hrhs₁_c.comp hpath hmaps).sub (hrhs₂_c.comp hpath hmaps)).sub
      ((((hv₁_cd.continuousOn.comp hpath hmaps).rpow_const fun s hs ↦
        Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos (γ s) (-α)))
          (hv₁_bnd s hs (γ s)).1).ne').sub
        ((hv₂_cd.continuousOn.comp hpath hmaps).rpow_const fun s hs ↦
          Or.inl (lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos (γ s) (-α)))
            (hv₂_bnd s hs (γ s)).1).ne')).mul
        (hS₂x_c.comp hpath hmaps))
  have hsub_uIcc := Set.uIcc_subset_Icc h0_mem ht
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg_c.mono hsub_Icc)
    (fun s hs ↦ by
      have hs_ioo : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact (hderiv s (Ioo_subset_Icc_self hs_ioo)).hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2))
    (hg'_c.mono hsub_uIcc).intervalIntegrable
  have hg0 : g 0 = 0 := by
    dsimp [g, S₁, S₂]; rw [(hinit₁ (γ 0)).2.1, (hinit₂ (γ 0)).2.1, sub_self]
  have hgt : g t = S₁ (t, x) - S₂ (t, x) := by
    dsimp [g, γ]; rw [charPlus_def, charCurve_init ht]
  rw [hgt, hg0, sub_zero] at hftc
  dsimp only [g', γ] at hftc
  exact hftc.symm

private lemma rhsNL_sub_bound {T a α β A₀ A₁ A₂ A₃ A₄ A₅ CF M_v M_R M_S : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ} {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hαβ : α ≤ β) (hA₀ : 0 < A₀) (hA₃ : 0 < A₃) (hCF : 0 < CF)
    (hMv : 0 ≤ M_v) (hMR : 0 ≤ M_R) (hMS : 0 ≤ M_S)
    (hv₁ : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₁) (hv₂ : InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₂)
    (hRbar₁ : InSetY T a α β A₃ A₄ A₅ R₀ Rbar₁) (hSbar₁ : InSetY T a α β A₃ A₄ A₅ S₀ Sbar₁)
    (hRbar₂ : InSetY T a α β A₃ A₄ A₅ R₀ Rbar₂) (hSbar₂ : InSetY T a α β A₃ A₄ A₅ S₀ Sbar₂)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    (hdiff_v : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |v₁ (t, x) - v₂ (t, x)| ≤ M_v)
    (hdiff_R : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Rbar₁ (t, x) - Rbar₂ (t, x)| ≤ M_R)
    (hdiff_S : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Sbar₁ (t, x) - Sbar₂ (t, x)| ≤ M_S)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    |rhsN1L a F v₁ Rbar₁ Sbar₁ (s, y) - rhsN1L a F v₂ Rbar₂ Sbar₂ (s, y)| ≤
        (a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀) * M_v +
          (2 * a * A₃ / A₀ + CF / 2) * (M_R + M_S) ∧
      |rhsN2L a F v₁ Rbar₁ Sbar₁ (s, y) - rhsN2L a F v₂ Rbar₂ Sbar₂ (s, y)| ≤
        (a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀) * M_v +
          (2 * a * A₃ / A₀ + CF / 2) * (M_R + M_S) := by
  rw [inSetX_iff] at hv₁ hv₂
  rw [inSetY_iff] at hRbar₁ hSbar₁ hRbar₂ hSbar₂
  have hv₁_pos : 0 < v₁ (s, y) :=
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv₁.2.2.1 s hs y).1
  have hv₂_pos : 0 < v₂ (s, y) :=
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv₂.2.2.1 s hs y).1
  have hjb_pos : 0 < japaneseBracket y ^ (-α) := japaneseBracket_rpow_pos y (-α)
  have hinv_v₂ : 1 / v₂ (s, y) ≤ japaneseBracket y ^ α / A₀ := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (mul_pos hA₀ hjb_pos) (hv₂.2.2.1 s hs y).1
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg (japaneseBracket_pos y).le]; field_simp [hA₀.ne', (japaneseBracket_pos y).ne']
  have hinv_v₁₂ : 1 / (v₁ (s, y) * v₂ (s, y)) ≤ japaneseBracket y ^ (2 * α) / A₀ ^ 2 := by
    have hmul : A₀ ^ 2 * japaneseBracket y ^ (-2 * α) ≤ v₁ (s, y) * v₂ (s, y) := by
      calc A₀ ^ 2 * japaneseBracket y ^ (-2 * α)
          = (A₀ * japaneseBracket y ^ (-α)) * (A₀ * japaneseBracket y ^ (-α)) := by
            have hjb2 : japaneseBracket y ^ (-2 * α) =
                japaneseBracket y ^ (-α) * japaneseBracket y ^ (-α) := by
              rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
            rw [hjb2]; ring
        _ ≤ v₁ (s, y) * v₂ (s, y) := mul_le_mul (hv₁.2.2.1 s hs y).1 (hv₂.2.2.1 s hs y).1
            (mul_nonneg hA₀.le hjb_pos.le) hv₁_pos.le
    have hdiv := div_le_div_of_nonneg_left zero_le_one
      (mul_pos (sq_pos_of_pos hA₀) (japaneseBracket_rpow_pos y (-2 * α))) hmul
    refine hdiv.trans_eq ?_
    have hneg : japaneseBracket y ^ (-2 * α) = (japaneseBracket y ^ (2 * α))⁻¹ := by
      rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg (japaneseBracket_pos y).le]
    rw [hneg]; field_simp [hA₀.ne', (japaneseBracket_pos y).ne']
  have hjb_αβ_1 : japaneseBracket y ^ α * japaneseBracket y ^ (-β) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), show α + -β = -(β - α) by ring]
    exact japaneseBracket_rpow_neg_le_one y (sub_nonneg.mpr hαβ)
  have hjb_2αβ_1 : japaneseBracket y ^ (2 * α) * japaneseBracket y ^ (-2 * β) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), show 2 * α + -2 * β = -(2 * (β - α)) by ring]
    exact japaneseBracket_rpow_neg_le_one y (by linarith)
  -- Linear term `L` difference (`\eqref{L-t}`)
  have hL_diff : |linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
      linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))| ≤
      ((1 + a) * CF * A₃ / A₀) * M_v + (CF / 2) * (M_R + M_S) := by
    let m : ℝ := A₀ * japaneseBracket y ^ (-α)
    have hm_pos : 0 < m := mul_pos hA₀ hjb_pos
    let G : ℝ → ℝ := fun θ ↦ F θ * θ ^ (-a) / 2
    have hG_deriv : ∀ θ ∈ Set.Icc m A₁,
        HasDerivWithinAt G ((deriv F θ * θ ^ (-a) + F θ * (-a * θ ^ (-a - 1))) / 2)
          (Set.Icc m A₁) θ := fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le hm_pos hθ.1
      have hdF : HasDerivAt F (deriv F θ) θ :=
        (hF_cd.differentiableOn (by norm_num) θ hθ_pos).differentiableAt
          (Ioi_mem_nhds hθ_pos) |>.hasDerivAt
      have hdp : HasDerivAt (fun z : ℝ ↦ z ^ (-a)) (-a * θ ^ (-a - 1)) θ :=
        Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne')
      exact ((hdF.mul hdp).div_const 2).hasDerivWithinAt
    have hG_bd : ∀ θ ∈ Set.Icc m A₁,
        ‖(deriv F θ * θ ^ (-a) + F θ * (-a * θ ^ (-a - 1))) / 2‖ ≤
          (1 + a) * CF * japaneseBracket y ^ α / (2 * A₀) := fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_of_lt_of_le hm_pos hθ.1
      have hθ_mem : θ ∈ Set.Ioc 0 A₁ := ⟨hθ_pos, hθ.2⟩
      obtain ⟨hF0, hF1⟩ := hF_bnd θ hθ_mem
      have hinv_θ : θ ^ (-1 : ℝ) ≤ japaneseBracket y ^ α / A₀ := by
        rw [Real.rpow_neg_one, ← one_div]
        have hdiv := div_le_div_of_nonneg_left zero_le_one hm_pos hθ.1
        refine hdiv.trans_eq ?_
        dsimp [m]; rw [Real.rpow_neg (japaneseBracket_pos y).le]
        field_simp [hA₀.ne', (japaneseBracket_pos y).ne']
      have ht1 : |deriv F θ * θ ^ (-a)| ≤ CF * (japaneseBracket y ^ α / A₀) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hθ_pos (-a))]
        calc |deriv F θ| * θ ^ (-a) ≤ (CF * θ ^ (a - 1)) * θ ^ (-a) :=
              mul_le_mul_of_nonneg_right hF1 (Real.rpow_nonneg hθ_pos.le _)
          _ = CF * (θ ^ (a - 1) * θ ^ (-a)) := by ring
          _ = CF * θ ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hθ_pos]; congr 2; ring
          _ ≤ CF * (japaneseBracket y ^ α / A₀) := mul_le_mul_of_nonneg_left hinv_θ hCF.le
      have ht2 : |F θ * (-a * θ ^ (-a - 1))| ≤ a * CF * (japaneseBracket y ^ α / A₀) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha,
          abs_of_pos (Real.rpow_pos_of_pos hθ_pos (-a - 1))]
        calc |F θ| * (a * θ ^ (-a - 1)) ≤ (CF * θ ^ a) * (a * θ ^ (-a - 1)) :=
              mul_le_mul_of_nonneg_right hF0 (by positivity)
          _ = a * CF * (θ ^ a * θ ^ (-a - 1)) := by ring
          _ = a * CF * θ ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hθ_pos]; congr 2; ring
          _ ≤ a * CF * (japaneseBracket y ^ α / A₀) :=
              mul_le_mul_of_nonneg_left hinv_θ (mul_nonneg ha hCF.le)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have habs := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      calc |deriv F θ * θ ^ (-a) + F θ * (-a * θ ^ (-a - 1))| / 2
          ≤ (CF * (japaneseBracket y ^ α / A₀) + a * CF * (japaneseBracket y ^ α / A₀)) / 2 :=
            div_le_div_of_nonneg_right habs zero_le_two
        _ = (1 + a) * CF * japaneseBracket y ^ α / (2 * A₀) := by ring
    have hG_mv := (convex_Icc m A₁).norm_image_sub_le_of_norm_hasDerivWithin_le hG_deriv hG_bd
      (hv₂.2.2.1 s hs y) (hv₁.2.2.1 s hs y)
    rw [Real.norm_eq_abs] at hG_mv
    have hL_rew : linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y)) =
        (G (v₁ (s, y)) - G (v₂ (s, y))) * (Rbar₁ (s, y) - Sbar₁ (s, y)) +
          G (v₂ (s, y)) * ((Rbar₁ (s, y) - Rbar₂ (s, y)) - (Sbar₁ (s, y) - Sbar₂ (s, y))) := by
      rw [linTermL_def, linTermL_def]
      dsimp [G]
      rw [Real.rpow_neg hv₁_pos.le, Real.rpow_neg hv₂_pos.le]
      field_simp [(Real.rpow_pos_of_pos hv₁_pos a).ne', (Real.rpow_pos_of_pos hv₂_pos a).ne']
      ring
    have hRS₁_diff : |Rbar₁ (s, y) - Sbar₁ (s, y)| ≤ 2 * A₃ * japaneseBracket y ^ (-β) :=
      (abs_sub _ _).trans (by linarith [hRbar₁.2.2.1 s hs y, hSbar₁.2.2.1 s hs y])
    have hGv₂_le : |G (v₂ (s, y))| ≤ CF / 2 := by
      dsimp [G]
      rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos (Real.rpow_pos_of_pos hv₂_pos (-a))]
      obtain ⟨hF0, _⟩ := hF_bnd (v₂ (s, y)) ⟨hv₂_pos, (hv₂.2.2.1 s hs y).2⟩
      have h1 : |F (v₂ (s, y))| * v₂ (s, y) ^ (-a) ≤ CF := by
        calc |F (v₂ (s, y))| * v₂ (s, y) ^ (-a)
            ≤ (CF * v₂ (s, y) ^ a) * v₂ (s, y) ^ (-a) :=
              mul_le_mul_of_nonneg_right hF0 (Real.rpow_nonneg hv₂_pos.le _)
          _ = CF * (v₂ (s, y) ^ a * v₂ (s, y) ^ (-a)) := by ring
          _ = CF := by rw [← Real.rpow_add hv₂_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      linarith
    have hdiff_RS : |(Rbar₁ (s, y) - Rbar₂ (s, y)) - (Sbar₁ (s, y) - Sbar₂ (s, y))| ≤ M_R + M_S :=
      (abs_sub _ _).trans (add_le_add (hdiff_R s hs y) (hdiff_S s hs y))
    rw [hL_rew]
    have htA : |(G (v₁ (s, y)) - G (v₂ (s, y))) * (Rbar₁ (s, y) - Sbar₁ (s, y))| ≤
        ((1 + a) * CF * A₃ / A₀) * M_v := by
      rw [abs_mul]
      calc |G (v₁ (s, y)) - G (v₂ (s, y))| * |Rbar₁ (s, y) - Sbar₁ (s, y)|
          ≤ ((1 + a) * CF * japaneseBracket y ^ α / (2 * A₀) * |v₁ (s, y) - v₂ (s, y)|) *
              (2 * A₃ * japaneseBracket y ^ (-β)) :=
            mul_le_mul hG_mv hRS₁_diff (abs_nonneg _)
              (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hCF.le)
                (japaneseBracket_rpow_nonneg y α)) (by positivity)) (abs_nonneg _))
        _ = ((1 + a) * CF * A₃ / A₀) *
              (japaneseBracket y ^ α * japaneseBracket y ^ (-β)) * |v₁ (s, y) - v₂ (s, y)| := by
            field_simp [hA₀.ne']
        _ ≤ ((1 + a) * CF * A₃ / A₀) * 1 * M_v :=
            mul_le_mul (mul_le_mul_of_nonneg_left hjb_αβ_1 (by positivity))
              (hdiff_v s hs y) (abs_nonneg _) (by positivity)
        _ = ((1 + a) * CF * A₃ / A₀) * M_v := by ring
    have htB : |G (v₂ (s, y)) * ((Rbar₁ (s, y) - Rbar₂ (s, y)) - (Sbar₁ (s, y) - Sbar₂ (s, y)))| ≤
        (CF / 2) * (M_R + M_S) := by
      rw [abs_mul]
      exact mul_le_mul hGv₂_le hdiff_RS (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add htA htB)
  have hjb_α_le_β : japaneseBracket y ^ α ≤ japaneseBracket y ^ β :=
    Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket y) hαβ
  have hinv_v₂_β : 1 / v₂ (s, y) ≤ japaneseBracket y ^ β / A₀ :=
    hinv_v₂.trans (div_le_div_of_nonneg_right hjb_α_le_β hA₀.le)
  have hjb_β_cancel : japaneseBracket y ^ β * japaneseBracket y ^ (-β) = 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
  refine ⟨?_, ?_⟩
  · -- `N₁` difference (`\eqref{r-t2}`)
    have hN1_rew : nonlinN1 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        nonlinN1 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y)) =
        a * ((v₂ (s, y) - v₁ (s, y)) / (2 * (v₁ (s, y) * v₂ (s, y)))) *
          (Rbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)) +
        (a / 2) * (1 / v₂ (s, y)) *
          ((Rbar₁ (s, y) - Rbar₂ (s, y)) * (Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)) -
            Rbar₂ (s, y) * (Sbar₁ (s, y) - Sbar₂ (s, y))) := by
      rw [nonlinN1_def, nonlinN1_def]
      field_simp [hv₁_pos.ne', hv₂_pos.ne']
      ring
    have hQ1_le : |Rbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)| ≤
        2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
      calc |Rbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)|
          ≤ |Rbar₁ (s, y)| ^ 2 + |Rbar₁ (s, y)| * |Sbar₁ (s, y)| := by
            rw [← abs_pow, ← abs_mul]; exact abs_sub _ _
        _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
              (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hRbar₁.2.2.1 s hs y) 2)
              (mul_le_mul (hRbar₁.2.2.1 s hs y) (hSbar₁.2.2.1 s hs y) (abs_nonneg _)
                (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg y (-β))))
        _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
        _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
            rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
    have hQ1_diff : |(Rbar₁ (s, y) - Rbar₂ (s, y)) * (Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)) -
        Rbar₂ (s, y) * (Sbar₁ (s, y) - Sbar₂ (s, y))| ≤
        (3 * A₃ * M_R + A₃ * M_S) * japaneseBracket y ^ (-β) := by
      have hmid : |Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)| ≤
          3 * A₃ * japaneseBracket y ^ (-β) := by
        calc |Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)|
            ≤ |Rbar₁ (s, y)| + |Rbar₂ (s, y)| + |Sbar₁ (s, y)| := by
              have h1 := abs_sub (Rbar₁ (s, y) + Rbar₂ (s, y)) (Sbar₁ (s, y))
              have h2 := abs_add_le (Rbar₁ (s, y)) (Rbar₂ (s, y))
              linarith
          _ ≤ 3 * A₃ * japaneseBracket y ^ (-β) := by
              linarith [hRbar₁.2.2.1 s hs y, hRbar₂.2.2.1 s hs y, hSbar₁.2.2.1 s hs y]
      have h1 : |(Rbar₁ (s, y) - Rbar₂ (s, y)) * (Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y))| ≤
          M_R * (3 * A₃ * japaneseBracket y ^ (-β)) := by
        rw [abs_mul]; exact mul_le_mul (hdiff_R s hs y) hmid (abs_nonneg _) hMR
      have h2 : |Rbar₂ (s, y) * (Sbar₁ (s, y) - Sbar₂ (s, y))| ≤
          (A₃ * japaneseBracket y ^ (-β)) * M_S := by
        rw [abs_mul]; exact mul_le_mul (hRbar₂.2.2.1 s hs y) (hdiff_S s hs y) (abs_nonneg _)
          (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg y (-β)))
      exact (abs_sub _ _).trans (by linarith)
    have hN1_diff : |nonlinN1 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        nonlinN1 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))| ≤
        (a * A₃ ^ 2 / A₀ ^ 2) * M_v + (2 * a * A₃ / A₀) * (M_R + M_S) := by
      rw [hN1_rew]
      have ht1 : |a * ((v₂ (s, y) - v₁ (s, y)) / (2 * (v₁ (s, y) * v₂ (s, y)))) *
          (Rbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y))| ≤
          (a * A₃ ^ 2 / A₀ ^ 2) * M_v := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_div,
          abs_of_pos (mul_pos two_pos (mul_pos hv₁_pos hv₂_pos)), abs_sub_comm]
        have hdiv_le : |v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y))) ≤
            (M_v / 2) * (japaneseBracket y ^ (2 * α) / A₀ ^ 2) := by
          have h1 : |v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y))) =
              (|v₁ (s, y) - v₂ (s, y)| / 2) * (1 / (v₁ (s, y) * v₂ (s, y))) := by ring
          rw [h1]
          exact mul_le_mul (div_le_div_of_nonneg_right (hdiff_v s hs y) zero_le_two)
            hinv_v₁₂ (by positivity) (by positivity)
        calc a * (|v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y)))) *
                |Rbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)|
            ≤ a * ((M_v / 2) * (japaneseBracket y ^ (2 * α) / A₀ ^ 2)) *
                (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le ha) hQ1_le (abs_nonneg _)
                (mul_nonneg ha (mul_nonneg (div_nonneg hMv zero_le_two)
                  (div_nonneg (japaneseBracket_rpow_nonneg y (2 * α)) (sq_nonneg A₀))))
          _ = (a * A₃ ^ 2 / A₀ ^ 2) *
                (japaneseBracket y ^ (2 * α) * japaneseBracket y ^ (-2 * β)) * M_v := by ring
          _ ≤ (a * A₃ ^ 2 / A₀ ^ 2) * 1 * M_v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hjb_2αβ_1 (div_nonneg (mul_nonneg ha (sq_nonneg A₃))
                  (sq_nonneg A₀))) hMv
          _ = (a * A₃ ^ 2 / A₀ ^ 2) * M_v := by ring
      have ht2 : |(a / 2) * (1 / v₂ (s, y)) *
          ((Rbar₁ (s, y) - Rbar₂ (s, y)) * (Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)) -
            Rbar₂ (s, y) * (Sbar₁ (s, y) - Sbar₂ (s, y)))| ≤
          (2 * a * A₃ / A₀) * (M_R + M_S) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg ha zero_le_two),
          abs_of_pos (one_div_pos.mpr hv₂_pos)]
        have hstep : (a / 2) * (japaneseBracket y ^ β / A₀) *
            ((3 * A₃ * M_R + A₃ * M_S) * japaneseBracket y ^ (-β)) =
            (a * A₃ / (2 * A₀)) * (3 * M_R + M_S) *
              (japaneseBracket y ^ β * japaneseBracket y ^ (-β)) := by ring
        calc (a / 2) * (1 / v₂ (s, y)) *
                |(Rbar₁ (s, y) - Rbar₂ (s, y)) * (Rbar₁ (s, y) + Rbar₂ (s, y) - Sbar₁ (s, y)) -
                  Rbar₂ (s, y) * (Sbar₁ (s, y) - Sbar₂ (s, y))|
            ≤ (a / 2) * (japaneseBracket y ^ β / A₀) *
                ((3 * A₃ * M_R + A₃ * M_S) * japaneseBracket y ^ (-β)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hinv_v₂_β (div_nonneg ha zero_le_two))
                hQ1_diff (abs_nonneg _)
                (mul_nonneg (div_nonneg ha zero_le_two)
                  (div_nonneg (japaneseBracket_rpow_nonneg y β) hA₀.le))
          _ = (a * A₃ / (2 * A₀)) * (3 * M_R + M_S) := by rw [hstep, hjb_β_cancel, mul_one]
          _ ≤ (2 * a * A₃ / A₀) * (M_R + M_S) := by
              have hcoef : 0 ≤ a * A₃ / (2 * A₀) := by positivity
              have hlin : 3 * M_R + M_S ≤ 4 * (M_R + M_S) := by linarith
              calc (a * A₃ / (2 * A₀)) * (3 * M_R + M_S)
                  ≤ (a * A₃ / (2 * A₀)) * (4 * (M_R + M_S)) := mul_le_mul_of_nonneg_left hlin hcoef
                _ = (2 * a * A₃ / A₀) * (M_R + M_S) := by ring
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    rw [rhsN1L_def, rhsN1L_def]
    have hsplit : nonlinN1 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) +
        linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        (nonlinN1 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y)) +
          linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) =
        (nonlinN1 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
          nonlinN1 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) +
        (linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
          linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) := by ring
    rw [hsplit]
    have hsum := (abs_add_le _ _).trans (add_le_add hN1_diff hL_diff)
    linarith
  · -- `N₂` difference
    have hN2_rew : nonlinN2 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        nonlinN2 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y)) =
        a * ((v₂ (s, y) - v₁ (s, y)) / (2 * (v₁ (s, y) * v₂ (s, y)))) *
          (Sbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)) +
        (a / 2) * (1 / v₂ (s, y)) *
          ((Sbar₁ (s, y) - Sbar₂ (s, y)) * (Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)) -
            Sbar₂ (s, y) * (Rbar₁ (s, y) - Rbar₂ (s, y))) := by
      rw [nonlinN2_def, nonlinN2_def]
      field_simp [hv₁_pos.ne', hv₂_pos.ne']
      ring
    have hQ2_le : |Sbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)| ≤
        2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
      calc |Sbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)|
          ≤ |Sbar₁ (s, y)| ^ 2 + |Rbar₁ (s, y)| * |Sbar₁ (s, y)| := by
            rw [← abs_pow, ← abs_mul]; exact abs_sub _ _
        _ ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 +
              (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hSbar₁.2.2.1 s hs y) 2)
              (mul_le_mul (hRbar₁.2.2.1 s hs y) (hSbar₁.2.2.1 s hs y) (abs_nonneg _)
                (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg y (-β))))
        _ = 2 * A₃ ^ 2 * (japaneseBracket y ^ (-β) * japaneseBracket y ^ (-β)) := by ring
        _ = 2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
            rw [← Real.rpow_add (japaneseBracket_pos y)]; congr 2; ring
    have hQ2_diff : |(Sbar₁ (s, y) - Sbar₂ (s, y)) * (Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)) -
        Sbar₂ (s, y) * (Rbar₁ (s, y) - Rbar₂ (s, y))| ≤
        (3 * A₃ * M_S + A₃ * M_R) * japaneseBracket y ^ (-β) := by
      have hmid : |Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)| ≤
          3 * A₃ * japaneseBracket y ^ (-β) := by
        calc |Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)|
            ≤ |Sbar₁ (s, y)| + |Sbar₂ (s, y)| + |Rbar₁ (s, y)| := by
              have h1 := abs_sub (Sbar₁ (s, y) + Sbar₂ (s, y)) (Rbar₁ (s, y))
              have h2 := abs_add_le (Sbar₁ (s, y)) (Sbar₂ (s, y))
              linarith
          _ ≤ 3 * A₃ * japaneseBracket y ^ (-β) := by
              linarith [hSbar₁.2.2.1 s hs y, hSbar₂.2.2.1 s hs y, hRbar₁.2.2.1 s hs y]
      have h1 : |(Sbar₁ (s, y) - Sbar₂ (s, y)) * (Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y))| ≤
          M_S * (3 * A₃ * japaneseBracket y ^ (-β)) := by
        rw [abs_mul]; exact mul_le_mul (hdiff_S s hs y) hmid (abs_nonneg _) hMS
      have h2 : |Sbar₂ (s, y) * (Rbar₁ (s, y) - Rbar₂ (s, y))| ≤
          (A₃ * japaneseBracket y ^ (-β)) * M_R := by
        rw [abs_mul]; exact mul_le_mul (hSbar₂.2.2.1 s hs y) (hdiff_R s hs y) (abs_nonneg _)
          (mul_nonneg hA₃.le (japaneseBracket_rpow_nonneg y (-β)))
      exact (abs_sub _ _).trans (by linarith)
    have hN2_diff : |nonlinN2 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        nonlinN2 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))| ≤
        (a * A₃ ^ 2 / A₀ ^ 2) * M_v + (2 * a * A₃ / A₀) * (M_R + M_S) := by
      rw [hN2_rew]
      have ht1 : |a * ((v₂ (s, y) - v₁ (s, y)) / (2 * (v₁ (s, y) * v₂ (s, y)))) *
          (Sbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y))| ≤
          (a * A₃ ^ 2 / A₀ ^ 2) * M_v := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_div,
          abs_of_pos (mul_pos two_pos (mul_pos hv₁_pos hv₂_pos)), abs_sub_comm]
        have hdiv_le : |v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y))) ≤
            (M_v / 2) * (japaneseBracket y ^ (2 * α) / A₀ ^ 2) := by
          have h1 : |v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y))) =
              (|v₁ (s, y) - v₂ (s, y)| / 2) * (1 / (v₁ (s, y) * v₂ (s, y))) := by ring
          rw [h1]
          exact mul_le_mul (div_le_div_of_nonneg_right (hdiff_v s hs y) zero_le_two)
            hinv_v₁₂ (by positivity) (by positivity)
        calc a * (|v₁ (s, y) - v₂ (s, y)| / (2 * (v₁ (s, y) * v₂ (s, y)))) *
                |Sbar₁ (s, y) ^ 2 - Rbar₁ (s, y) * Sbar₁ (s, y)|
            ≤ a * ((M_v / 2) * (japaneseBracket y ^ (2 * α) / A₀ ^ 2)) *
                (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le ha) hQ2_le (abs_nonneg _)
                (mul_nonneg ha (mul_nonneg (div_nonneg hMv zero_le_two)
                  (div_nonneg (japaneseBracket_rpow_nonneg y (2 * α)) (sq_nonneg A₀))))
          _ = (a * A₃ ^ 2 / A₀ ^ 2) *
                (japaneseBracket y ^ (2 * α) * japaneseBracket y ^ (-2 * β)) * M_v := by ring
          _ ≤ (a * A₃ ^ 2 / A₀ ^ 2) * 1 * M_v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hjb_2αβ_1 (div_nonneg (mul_nonneg ha (sq_nonneg A₃))
                  (sq_nonneg A₀))) hMv
          _ = (a * A₃ ^ 2 / A₀ ^ 2) * M_v := by ring
      have ht2 : |(a / 2) * (1 / v₂ (s, y)) *
          ((Sbar₁ (s, y) - Sbar₂ (s, y)) * (Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)) -
            Sbar₂ (s, y) * (Rbar₁ (s, y) - Rbar₂ (s, y)))| ≤
          (2 * a * A₃ / A₀) * (M_R + M_S) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg ha zero_le_two),
          abs_of_pos (one_div_pos.mpr hv₂_pos)]
        have hstep : (a / 2) * (japaneseBracket y ^ β / A₀) *
            ((3 * A₃ * M_S + A₃ * M_R) * japaneseBracket y ^ (-β)) =
            (a * A₃ / (2 * A₀)) * (3 * M_S + M_R) *
              (japaneseBracket y ^ β * japaneseBracket y ^ (-β)) := by ring
        calc (a / 2) * (1 / v₂ (s, y)) *
                |(Sbar₁ (s, y) - Sbar₂ (s, y)) * (Sbar₁ (s, y) + Sbar₂ (s, y) - Rbar₁ (s, y)) -
                  Sbar₂ (s, y) * (Rbar₁ (s, y) - Rbar₂ (s, y))|
            ≤ (a / 2) * (japaneseBracket y ^ β / A₀) *
                ((3 * A₃ * M_S + A₃ * M_R) * japaneseBracket y ^ (-β)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hinv_v₂_β (div_nonneg ha zero_le_two))
                hQ2_diff (abs_nonneg _)
                (mul_nonneg (div_nonneg ha zero_le_two)
                  (div_nonneg (japaneseBracket_rpow_nonneg y β) hA₀.le))
          _ = (a * A₃ / (2 * A₀)) * (3 * M_S + M_R) := by rw [hstep, hjb_β_cancel, mul_one]
          _ ≤ (2 * a * A₃ / A₀) * (M_R + M_S) := by
              have hcoef : 0 ≤ a * A₃ / (2 * A₀) := by positivity
              have hlin : 3 * M_S + M_R ≤ 4 * (M_R + M_S) := by linarith
              calc (a * A₃ / (2 * A₀)) * (3 * M_S + M_R)
                  ≤ (a * A₃ / (2 * A₀)) * (4 * (M_R + M_S)) := mul_le_mul_of_nonneg_left hlin hcoef
                _ = (2 * a * A₃ / A₀) * (M_R + M_S) := by ring
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    rw [rhsN2L_def, rhsN2L_def]
    have hsplit : nonlinN2 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) +
        linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
        (nonlinN2 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y)) +
          linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) =
        (nonlinN2 a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
          nonlinN2 a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) +
        (linTermL F a (v₁ (s, y)) (Rbar₁ (s, y)) (Sbar₁ (s, y)) -
          linTermL F a (v₂ (s, y)) (Rbar₂ (s, y)) (Sbar₂ (s, y))) := by ring
    rw [hsplit]
    have hsum := (abs_add_le _ _).trans (add_le_add hN2_diff hL_diff)
    linarith

/-- **Pointwise per-component contraction (`Proposition \ref{pr-con}`)** (`main.tex` lines
659–741): for sufficiently small `T > 0` depending only on `(a, α, β, A₀, A₁, A₃, A₄, B₁, CF)`,
each component `R₁ - R₂`, `S₁ - S₂`, and `u₁ - u₂` is bounded on `[0, T] × ℝ` by
`(1 / 6) * (M_v + M_R + M_S)`. -/
theorem pr_con_pointwise {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T_c > 0, ∀ T ∈ Set.Ioc 0 T_c,
      ∀ {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ : ℝ × ℝ → ℝ} {M_v M_R M_S : ℝ},
        0 ≤ M_v → 0 ≤ M_R → 0 ≤ M_S →
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₁ →
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₂ →
        InSetY T a α β A₃ A₄ A₅ R₀ Rbar₁ →
        InSetY T a α β A₃ A₄ A₅ S₀ Sbar₁ →
        InSetY T a α β A₃ A₄ A₅ R₀ Rbar₂ →
        InSetY T a α β A₃ A₄ A₅ S₀ Sbar₂ →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |v₁ (t, x) - v₂ (t, x)| ≤ M_v) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Rbar₁ (t, x) - Rbar₂ (t, x)| ≤ M_R) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Sbar₁ (t, x) - Sbar₂ (t, x)| ≤ M_S) →
        let R₁ := phiR T a F R₀ v₁ Rbar₁ Sbar₁
        let S₁ := phiS T a F S₀ v₁ Rbar₁ Sbar₁
        let u₁ := phiU u₀ R₁ S₁
        let R₂ := phiR T a F R₀ v₂ Rbar₂ Sbar₂
        let S₂ := phiS T a F S₀ v₂ Rbar₂ Sbar₂
        let u₂ := phiU u₀ R₂ S₂
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |R₁ (t, x) - R₂ (t, x)| ≤ (1 / 6) * (M_v + M_R + M_S)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |S₁ (t, x) - S₂ (t, x)| ≤ (1 / 6) * (M_v + M_R + M_S)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |u₁ (t, x) - u₂ (t, x)| ≤ (1 / 6) * (M_v + M_R + M_S)) := by
  intro A₂ A₅
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  obtain ⟨T₀, hT₀, hphi_inv⟩ := phi_def ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at hphi_inv
  let C_con : ℝ := a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀ +
    a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ + (2 * a * A₃ / A₀ + CF / 2)
  have hC_nn : 0 ≤ C_con := by positivity
  let T_c : ℝ := min 1 (min T₀ ((1 / 6) / (C_con + 1)))
  refine ⟨T_c, by positivity, fun T hT {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ M_v M_R M_S}
    hMv hMR hMS hv₁ hv₂ hRbar₁ hSbar₁ hRbar₂ hSbar₂ hdv hdR hdS ↦ ?_⟩
  intro R₁ S₁ u₁ R₂ S₂ u₂
  have hT_pos : 0 < T := hT.1
  have hT_le_one : T ≤ 1 := hT.2.trans (min_le_left _ _)
  have hT_T₀ : T ≤ T₀ := hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_con : C_con * T ≤ 1 / 6 := by
    have h1 : T ≤ (1 / 6) / (C_con + 1) := hT.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ (by positivity : 0 < C_con + 1)).mp h1
    nlinarith
  obtain ⟨_, hR₂_inY, hS₂_inY, _, _⟩ := hphi_inv T ⟨hT_pos, hT_T₀⟩ hv₂ hRbar₂ hSbar₂
  have hR₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ R₂).mp hR₂_inY
  have hS₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ S₂).mp hS₂_inY
  have hv₁_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v₁ (t, x) ^ a * |spaceDeriv v₁ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hv₁.grad_alpha hA₂_pos.le hαβ ht x
  have hv₂_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v₂ (t, x) ^ a * |spaceDeriv v₂ (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hv₂.grad_alpha hA₂_pos.le hαβ ht x
  have hv₁_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v₁).mp hv₁
  have hv₂_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v₂).mp hv₂
  have hRbar₁_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar₁).mp hRbar₁
  have hSbar₁_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar₁).mp hSbar₁
  have hRbar₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar₂).mp hRbar₂
  have hSbar₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar₂).mp hSbar₂
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hva_diff_R : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      |(v₁ (s, y) ^ a - v₂ (s, y) ^ a) * spaceDeriv R₂ (s, y)| ≤
        a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * M_v := fun s hs y ↦ by
    rw [abs_mul]
    have hjb_γ : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
    calc |v₁ (s, y) ^ a - v₂ (s, y) ^ a| * |spaceDeriv R₂ (s, y)|
        ≤ (a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * japaneseBracket y ^ gammaExp a α *
            |v₁ (s, y) - v₂ (s, y)|) * (A₄ * japaneseBracket y ^ (-gammaExp a α)) :=
          mul_le_mul (hv₁.rpow_sub_le hv₂ ha hA₀ hs y) (hR₂_prop.2.2.2.1 s hs y)
            (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg ha (by positivity))
              (japaneseBracket_rpow_nonneg y (gammaExp a α))) (abs_nonneg _))
      _ = a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α)) *
            |v₁ (s, y) - v₂ (s, y)| := by ring
      _ ≤ a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * 1 * M_v := by
          rw [hjb_γ]; gcongr; exact hdv s hs y
      _ = a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * M_v := by ring
  have hva_diff_S : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      |(v₁ (s, y) ^ a - v₂ (s, y) ^ a) * spaceDeriv S₂ (s, y)| ≤
        a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * M_v := fun s hs y ↦ by
    rw [abs_mul]
    have hjb_γ : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
    calc |v₁ (s, y) ^ a - v₂ (s, y) ^ a| * |spaceDeriv S₂ (s, y)|
        ≤ (a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * japaneseBracket y ^ gammaExp a α *
            |v₁ (s, y) - v₂ (s, y)|) * (A₄ * japaneseBracket y ^ (-gammaExp a α)) :=
          mul_le_mul (hv₁.rpow_sub_le hv₂ ha hA₀ hs y) (hS₂_prop.2.2.2.1 s hs y)
            (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg ha (by positivity))
              (japaneseBracket_rpow_nonneg y (gammaExp a α))) (abs_nonneg _))
      _ = a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α)) *
            |v₁ (s, y) - v₂ (s, y)| := by ring
      _ ≤ a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * 1 * M_v := by
          rw [hjb_γ]; gcongr; exact hdv s hs y
      _ = a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * M_v := by ring
  have hC_bound : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      (a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀) * M_v +
        (2 * a * A₃ / A₀ + CF / 2) * (M_R + M_S) +
        a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ * M_v ≤
        C_con * (M_v + M_R + M_S) := fun _ _ _ ↦ by
    have hk₁ : a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀ +
        a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ ≤ C_con := by
      dsimp [C_con]; linarith [show 0 ≤ 2 * a * A₃ / A₀ + CF / 2 by positivity]
    have hk₂ : 2 * a * A₃ / A₀ + CF / 2 ≤ C_con := by
      dsimp [C_con]
      linarith [show 0 ≤ a * A₃ ^ 2 / A₀ ^ 2 + (1 + a) * CF * A₃ / A₀ +
        a * max (A₀ ^ (a - 1)) (A₁ ^ (a - 1)) * A₄ by positivity]
    nlinarith
  have hR_con : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |R₁ (t, x) - R₂ (t, x)| ≤ (1 / 6) * (M_v + M_R + M_S) := by
    intro t ht x
    dsimp [R₁, R₂]
    rw [phiR_sub_eq_integral hT_pos ha hA₀ hA₂_pos.le hv₁_prop.1 hv₁_prop.2.2.1 hv₁_grad
      hv₂_prop.1 hv₂_prop.2.2.1 hv₂_grad hRbar₁_prop.1 hSbar₁_prop.1 hRbar₂_prop.1 hSbar₂_prop.1
      contDiff_const hR₀_cd hR₀_cd hF_cd ht x]
    have hpt : ∀ s ∈ Set.uIoc 0 t,
        ‖rhsN1L a F v₁ Rbar₁ Sbar₁ (s, charMinus T a v₁ s t x) -
          rhsN1L a F v₂ Rbar₂ Sbar₂ (s, charMinus T a v₁ s t x) +
          (v₁ (s, charMinus T a v₁ s t x) ^ a - v₂ (s, charMinus T a v₁ s t x) ^ a) *
            spaceDeriv (phiR T a F R₀ v₂ Rbar₂ Sbar₂) (s, charMinus T a v₁ s t x)‖ ≤
          C_con * (M_v + M_R + M_S) := fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
      rw [Real.norm_eq_abs]
      have h1 := (rhsNL_sub_bound ha hαβ hA₀ hA₃ hCF hMv hMR hMS hv₁ hv₂ hRbar₁ hSbar₁ hRbar₂ hSbar₂
        hF_cd hF_bnd hdv hdR hdS hs_mem (charMinus T a v₁ s t x)).1
      have h2 := hva_diff_R s hs_mem (charMinus T a v₁ s t x)
      have h3 := hC_bound s hs_mem (charMinus T a v₁ s t x)
      exact (abs_add_le _ _).trans (by linarith)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
    calc |∫ s in (0 : ℝ)..t, _| ≤ C_con * (M_v + M_R + M_S) * t := hint
      _ ≤ C_con * (M_v + M_R + M_S) * T := by gcongr; exact ht.2
      _ = (C_con * T) * (M_v + M_R + M_S) := by ring
      _ ≤ (1 / 6) * (M_v + M_R + M_S) := by gcongr
  have hS_con : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |S₁ (t, x) - S₂ (t, x)| ≤ (1 / 6) * (M_v + M_R + M_S) := by
    intro t ht x
    dsimp [S₁, S₂]
    rw [phiS_sub_eq_integral hT_pos ha hA₀ hA₂_pos.le hv₁_prop.1 hv₁_prop.2.2.1 hv₁_grad
      hv₂_prop.1 hv₂_prop.2.2.1 hv₂_grad hRbar₁_prop.1 hSbar₁_prop.1 hRbar₂_prop.1 hSbar₂_prop.1
      contDiff_const hS₀_cd hS₀_cd hF_cd ht x]
    have hpt : ∀ s ∈ Set.uIoc 0 t,
        ‖rhsN2L a F v₁ Rbar₁ Sbar₁ (s, charPlus T a v₁ s t x) -
          rhsN2L a F v₂ Rbar₂ Sbar₂ (s, charPlus T a v₁ s t x) -
          (v₁ (s, charPlus T a v₁ s t x) ^ a - v₂ (s, charPlus T a v₁ s t x) ^ a) *
            spaceDeriv (phiS T a F S₀ v₂ Rbar₂ Sbar₂) (s, charPlus T a v₁ s t x)‖ ≤
          C_con * (M_v + M_R + M_S) := fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
      rw [Real.norm_eq_abs]
      have h1 := (rhsNL_sub_bound ha hαβ hA₀ hA₃ hCF hMv hMR hMS hv₁ hv₂ hRbar₁ hSbar₁ hRbar₂ hSbar₂
        hF_cd hF_bnd hdv hdR hdS hs_mem (charPlus T a v₁ s t x)).2
      have h2 := hva_diff_S s hs_mem (charPlus T a v₁ s t x)
      have h3 := hC_bound s hs_mem (charPlus T a v₁ s t x)
      exact (abs_sub _ _).trans (by linarith)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
    calc |∫ s in (0 : ℝ)..t, _| ≤ C_con * (M_v + M_R + M_S) * t := hint
      _ ≤ C_con * (M_v + M_R + M_S) * T := by gcongr; exact ht.2
      _ = (C_con * T) * (M_v + M_R + M_S) := by ring
      _ ≤ (1 / 6) * (M_v + M_R + M_S) := by gcongr
  refine ⟨hR_con, hS_con, fun t ht x ↦ ?_⟩
  have hsub_uIcc := Set.uIcc_subset_Icc h0_mem ht
  have hi₁ : IntervalIntegrable (fun s ↦ (R₁ (s, x) + S₁ (s, x)) / 2) volume 0 t := by
    have hR₁_c := ((inSetY_iff T a α β A₃ A₄ A₅ R₀ R₁).mp
      (hphi_inv T ⟨hT_pos, hT_T₀⟩ hv₁ hRbar₁ hSbar₁).2.1).1.continuousOn
    have hS₁_c := ((inSetY_iff T a α β A₃ A₄ A₅ S₀ S₁).mp
      (hphi_inv T ⟨hT_pos, hT_T₀⟩ hv₁ hRbar₁ hSbar₁).2.2.1).1.continuousOn
    have hc : ContinuousOn (fun s ↦ (R₁ (s, x) + S₁ (s, x)) / 2) (Set.Icc 0 T) :=
      ((hR₁_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).add
        (hS₁_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, mem_univ _⟩)).div_const 2
    exact (hc.mono hsub_uIcc).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun s ↦ (R₂ (s, x) + S₂ (s, x)) / 2) volume 0 t := by
    have hc : ContinuousOn (fun s ↦ (R₂ (s, x) + S₂ (s, x)) / 2) (Set.Icc 0 T) :=
      ((hR₂_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, mem_univ _⟩).add
        (hS₂_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, mem_univ _⟩)).div_const 2
    exact (hc.mono hsub_uIcc).intervalIntegrable
  have hu_rew : u₁ (t, x) - u₂ (t, x) =
      ∫ s in (0 : ℝ)..t, ((R₁ (s, x) - R₂ (s, x)) + (S₁ (s, x) - S₂ (s, x))) / 2 := by
    dsimp [u₁, u₂]
    rw [phiU_def, phiU_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hu_rew]
  have hpt : ∀ s ∈ Set.uIoc 0 t,
      ‖((R₁ (s, x) - R₂ (s, x)) + (S₁ (s, x) - S₂ (s, x))) / 2‖ ≤
        (1 / 6) * (M_v + M_R + M_S) := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 := hR_con s hs_mem x
    have h2 := hS_con s hs_mem x
    have hsum := (abs_add_le (R₁ (s, x) - R₂ (s, x)) (S₁ (s, x) - S₂ (s, x))).trans
      (add_le_add h1 h2)
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
  calc |∫ s in (0 : ℝ)..t, _| ≤ (1 / 6) * (M_v + M_R + M_S) * t := hint
    _ ≤ (1 / 6) * (M_v + M_R + M_S) * T := by gcongr; exact ht.2
    _ ≤ (1 / 6) * (M_v + M_R + M_S) * 1 := by gcongr
    _ = (1 / 6) * (M_v + M_R + M_S) := by ring

/-- **Proposition `\ref{pr-con}`** (`main.tex` lines 659–743): for sufficiently small `T > 0`,
`Φ` is a strict contraction in the `L^∞_T L^∞` norm (`slabSupNorm`) on `X_α × Y_{β, 1} × Y_{β, 2}`
with contraction constant `c = 1 / 2 ∈ (0, 1)`. -/
theorem pr_con {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T_c > 0, ∀ T ∈ Set.Ioc 0 T_c,
      ∀ {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂ : ℝ × ℝ → ℝ},
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₁ →
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ v₂ →
        InSetY T a α β A₃ A₄ A₅ R₀ Rbar₁ →
        InSetY T a α β A₃ A₄ A₅ S₀ Sbar₁ →
        InSetY T a α β A₃ A₄ A₅ R₀ Rbar₂ →
        InSetY T a α β A₃ A₄ A₅ S₀ Sbar₂ →
        let R₁ := phiR T a F R₀ v₁ Rbar₁ Sbar₁
        let S₁ := phiS T a F S₀ v₁ Rbar₁ Sbar₁
        let u₁ := phiU u₀ R₁ S₁
        let R₂ := phiR T a F R₀ v₂ Rbar₂ Sbar₂
        let S₂ := phiS T a F S₀ v₂ Rbar₂ Sbar₂
        let u₂ := phiU u₀ R₂ S₂
        slabSupNorm T (fun p ↦ u₁ p - u₂ p) + slabSupNorm T (fun p ↦ R₁ p - R₂ p) +
            slabSupNorm T (fun p ↦ S₁ p - S₂ p) ≤
          (1 / 2 : ℝ) * (slabSupNorm T (fun p ↦ v₁ p - v₂ p) +
            slabSupNorm T (fun p ↦ Rbar₁ p - Rbar₂ p) +
            slabSupNorm T (fun p ↦ Sbar₁ p - Sbar₂ p)) := by
  intro A₂ A₅
  obtain ⟨T_c, hTc, hpt⟩ := pr_con_pointwise ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at hpt
  refine ⟨T_c, hTc,
    fun T hT {v₁ v₂ Rbar₁ Sbar₁ Rbar₂ Sbar₂} hv₁ hv₂ hRbar₁ hSbar₁ hRbar₂ hSbar₂ ↦ ?_⟩
  intro R₁ S₁ u₁ R₂ S₂ u₂
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hv₁_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v₁).mp hv₁
  have hv₂_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v₂).mp hv₂
  have hRbar₁_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar₁).mp hRbar₁
  have hSbar₁_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar₁).mp hSbar₁
  have hRbar₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar₂).mp hRbar₂
  have hSbar₂_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar₂).mp hSbar₂
  have hbdd_v : BddAbove ((fun p : ℝ × ℝ ↦ |v₁ p - v₂ p|) '' (Set.Icc 0 T ×ˢ Set.univ)) :=
    bddAbove_slab_of_le (M := 2 * A₁) fun t ht x ↦ by
      have h1 : 0 ≤ v₁ (t, x) := (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))).trans
        (hv₁_prop.2.2.1 t ht x).1
      have h2 : 0 ≤ v₂ (t, x) := (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))).trans
        (hv₂_prop.2.2.1 t ht x).1
      exact abs_le.mpr ⟨by linarith [(hv₂_prop.2.2.1 t ht x).2],
        by linarith [(hv₁_prop.2.2.1 t ht x).2]⟩
  have hbdd_R : BddAbove ((fun p : ℝ × ℝ ↦ |Rbar₁ p - Rbar₂ p|) '' (Set.Icc 0 T ×ˢ Set.univ)) :=
    bddAbove_slab_of_le (M := 2 * A₃) fun t ht x ↦ by
      have h1 := (hRbar₁_prop.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      have h2 := (hRbar₂_prop.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      exact (abs_sub _ _).trans (by linarith)
  have hbdd_S : BddAbove ((fun p : ℝ × ℝ ↦ |Sbar₁ p - Sbar₂ p|) '' (Set.Icc 0 T ×ˢ Set.univ)) :=
    bddAbove_slab_of_le (M := 2 * A₃) fun t ht x ↦ by
      have h1 := (hSbar₁_prop.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      have h2 := (hSbar₂_prop.2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      exact (abs_sub _ _).trans (by linarith)
  have hMv : 0 ≤ slabSupNorm T (fun p ↦ v₁ p - v₂ p) := slabSupNorm_nonneg hT.1.le hbdd_v
  have hMR : 0 ≤ slabSupNorm T (fun p ↦ Rbar₁ p - Rbar₂ p) := slabSupNorm_nonneg hT.1.le hbdd_R
  have hMS : 0 ≤ slabSupNorm T (fun p ↦ Sbar₁ p - Sbar₂ p) := slabSupNorm_nonneg hT.1.le hbdd_S
  obtain ⟨hR_pt, hS_pt, hu_pt⟩ := hpt T hT hMv hMR hMS hv₁ hv₂ hRbar₁ hSbar₁ hRbar₂ hSbar₂
    (fun t ht x ↦ abs_le_slabSupNorm hbdd_v ht x)
    (fun t ht x ↦ abs_le_slabSupNorm hbdd_R ht x)
    (fun t ht x ↦ abs_le_slabSupNorm hbdd_S ht x)
  have hu_sup := slabSupNorm_le (f := fun p ↦ u₁ p - u₂ p) hT.1.le hu_pt
  have hR_sup := slabSupNorm_le (f := fun p ↦ R₁ p - R₂ p) hT.1.le hR_pt
  have hS_sup := slabSupNorm_le (f := fun p ↦ S₁ p - S₂ p) hT.1.le hS_pt
  linarith

end Contraction

end Papers.arxiv_2203_08100
