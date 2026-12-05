module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import Papers.arxiv_2201_10397.ConservativeTrunc1D1V
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.LocalConservation1D1V
public import Papers.arxiv_2201_10397.VelocitySBP
public import Papers.arxiv_2201_10397.VlasovOp1D

/-!
# Nonlinear Conservative Spatial Operators and WENO3 Local Conservation (Remark 3.5)

Formalizes the positive half of Remark 3.5 (`algorithm.tex`, §3.3): when arbitrary (possibly
nonlinear, such as WENO) conservative spatial flux-difference operators `Dx_pos, Dx_neg` satisfying
`IsPeriodicFluxDiffOp` are paired with linear velocity operators `Dv_pos, Dv_neg` satisfying
`HasVelSBP` and conservative truncation `consTrunc1D`, both the full-grid scheme (`vlasovOp1D`)
and the low-rank add-basis update (`lowRankAddBasis1D`, `eq:lowrankmethod`) preserve exact local
conservative flux-difference mass and momentum balance and periodic global mass conservation under
forward Euler and `IsSSP` linear multistep (`sspML2`) integrators. Also instantiates the result on
periodic 3rd-order WENO (`weno3PeriodicPosOp`, `weno3PeriodicNegOp`) and proves a concrete
`ZMod 4 × Fin 7` witness verifying both strict nonlinearity of WENO3 and exact conservation.
Source correspondence: `algorithm.tex` (§3.3, Remark 3.5). Source Notes: None.
-/

public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

/-! ### 1. Periodic 3rd-Order WENO Spatial Operators -/

section Weno3Periodic

/-- Periodic 3rd-order WENO positive-wind interface flux on `ZMod Nx` (`algorithm.tex`,
Remark 3.5): `F_{i+1/2}^+ = weno3ReconPos ε (u_{i-1}, u_i, u_{i+1})`. -/
@[expose] noncomputable def weno3PeriodicPosFlux {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ) (i : ZMod Nx) :
    ℝ :=
  NumericalAnalysis.weno3ReconPos ε (u (i - 1)) (u i) (u (i + 1))

theorem weno3PeriodicPosFlux_def {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ) :
    weno3PeriodicPosFlux ε u = fun i ↦
      NumericalAnalysis.weno3ReconPos ε (u (i - 1)) (u i) (u (i + 1)) := rfl

@[simp, grind =] theorem weno3PeriodicPosFlux_apply {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ)
    (i : ZMod Nx) :
    weno3PeriodicPosFlux ε u i =
      NumericalAnalysis.weno3ReconPos ε (u (i - 1)) (u i) (u (i + 1)) := rfl

/-- Periodic 3rd-order WENO negative-wind interface flux on `ZMod Nx` (`algorithm.tex`,
Remark 3.5): `F_{i+1/2}^- = weno3ReconNeg ε (u_i, u_{i+1}, u_{i+2})`. -/
@[expose] noncomputable def weno3PeriodicNegFlux {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ) (i : ZMod Nx) :
    ℝ :=
  NumericalAnalysis.weno3ReconNeg ε (u i) (u (i + 1)) (u (i + 2))

theorem weno3PeriodicNegFlux_def {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ) :
    weno3PeriodicNegFlux ε u = fun i ↦
      NumericalAnalysis.weno3ReconNeg ε (u i) (u (i + 1)) (u (i + 2)) := rfl

@[simp, grind =] theorem weno3PeriodicNegFlux_apply {Nx : ℕ} (ε : ℝ) (u : ZMod Nx → ℝ)
    (i : ZMod Nx) :
    weno3PeriodicNegFlux ε u i =
      NumericalAnalysis.weno3ReconNeg ε (u i) (u (i + 1)) (u (i + 2)) := rfl

/-- Periodic 3rd-order WENO positive-wind spatial flux-difference operator on `ZMod Nx`. -/
@[expose] noncomputable def weno3PeriodicPosOp {Nx : ℕ} (hx ε : ℝ) :
    (ZMod Nx → ℝ) → ZMod Nx → ℝ :=
  periodicFluxDiff hx (weno3PeriodicPosFlux ε)

theorem weno3PeriodicPosOp_def {Nx : ℕ} (hx ε : ℝ) :
    weno3PeriodicPosOp (Nx := Nx) hx ε = periodicFluxDiff hx (weno3PeriodicPosFlux ε) := rfl

@[simp, grind =] theorem weno3PeriodicPosOp_apply {Nx : ℕ} (hx ε : ℝ) (u : ZMod Nx → ℝ)
    (i : ZMod Nx) :
    weno3PeriodicPosOp hx ε u i =
      (weno3PeriodicPosFlux ε u i - weno3PeriodicPosFlux ε u (i - 1)) / hx := rfl

/-- Periodic 3rd-order WENO negative-wind spatial flux-difference operator on `ZMod Nx`. -/
@[expose] noncomputable def weno3PeriodicNegOp {Nx : ℕ} (hx ε : ℝ) :
    (ZMod Nx → ℝ) → ZMod Nx → ℝ :=
  periodicFluxDiff hx (weno3PeriodicNegFlux ε)

theorem weno3PeriodicNegOp_def {Nx : ℕ} (hx ε : ℝ) :
    weno3PeriodicNegOp (Nx := Nx) hx ε = periodicFluxDiff hx (weno3PeriodicNegFlux ε) := rfl

@[simp, grind =] theorem weno3PeriodicNegOp_apply {Nx : ℕ} (hx ε : ℝ) (u : ZMod Nx → ℝ)
    (i : ZMod Nx) :
    weno3PeriodicNegOp hx ε u i =
      (weno3PeriodicNegFlux ε u i - weno3PeriodicNegFlux ε u (i - 1)) / hx := rfl

theorem isPeriodicFluxDiffOp_weno3PeriodicPosOp {Nx : ℕ} (hx ε : ℝ) :
    IsPeriodicFluxDiffOp (weno3PeriodicPosOp (Nx := Nx) hx ε) hx :=
  isPeriodicFluxDiffOp_periodicFluxDiff hx (weno3PeriodicPosFlux ε)

theorem isPeriodicFluxDiffOp_weno3PeriodicNegOp {Nx : ℕ} (hx ε : ℝ) :
    IsPeriodicFluxDiffOp (weno3PeriodicNegOp (Nx := Nx) hx ε) hx :=
  isPeriodicFluxDiffOp_periodicFluxDiff hx (weno3PeriodicNegFlux ε)

end Weno3Periodic

/-! ### 2. Local and Periodic Conservation for Arbitrary Nonlinear Conservative `D_x` -/

section NonlinearDxConservation

private def discRhoLM_nl (ιx : Type*) {Nv : ℕ} (hv : ℝ) :
    Matrix ιx (Fin Nv) ℝ →ₗ[ℝ] (ιx → ℝ) where
  toFun := discRho hv
  map_add' := discRho_add hv
  map_smul' c f := funext fun i ↦ by
    simp only [discRho_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact discInner_smul_left hv c (f i) 1

private def discJLM_nl (ιx : Type*) {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ) :
    Matrix ιx (Fin Nv) ℝ →ₗ[ℝ] (ιx → ℝ) where
  toFun := discJ hv v
  map_add' := discJ_add hv v
  map_smul' c f := funext fun i ↦ by
    simp only [discJ_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact discInner_smul_left hv c (f i) v

private def totalMassLM_nl (Nx Nv : ℕ) [NeZero Nx] (hx hv : ℝ) :
    Matrix (ZMod Nx) (Fin Nv) ℝ →ₗ[ℝ] ℝ where
  toFun g := ∑ i : ZMod Nx, hx * discRho hv g i
  map_add' g₁ g₂ := by simp_rw [discRho_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    have hsm : discRho hv (c • g) = c • discRho hv g := (discRhoLM_nl (ZMod Nx) hv).map_smul c g
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma linearMultistep_cons_of_dom_nl {ιx F : Type*} [AddCommGroup F] [Module ℝ F]
    {Nv k : ℕ} (M : LinearMultistep k) (hnorm : M.IsNormalized)
    (hcons0 : M.IsConsistentOfOrder 0) (I : Matrix ιx (Fin Nv) ℝ →ₗ[ℝ] F)
    (Tc L : Matrix ιx (Fin Nv) ℝ → Matrix ιx (Fin Nv) ℝ) (G : Matrix ιx (Fin Nv) ℝ → F)
    (P : (Fin Nv → ℝ) → Prop) (hTc : ∀ g, I (Tc g) = I g)
    (hL : ∀ g, (∀ i : ιx, P (g i)) → I (L g) = G g) (dt : ℝ)
    (u : Fin k → Matrix ιx (Fin Nv) ℝ) (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    I (Tc (linearMultistepStep M L dt u)) =
        ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) ∧
      ((∀ g, (∀ i : ιx, P (g i)) → G g = 0) → ∀ c : F, (∀ j : Fin k, I (u j) = c) →
        I (Tc (linearMultistepStep M L dt u)) = c) := by
  classical
  let L' : Matrix ιx (Fin Nv) ℝ → Matrix ιx (Fin Nv) ℝ :=
    fun g ↦ if ∀ i : ιx, P (g i) then L g else 0
  let G' : Matrix ιx (Fin Nv) ℝ → F := fun g ↦ if ∀ i : ιx, P (g i) then G g else 0
  have hL' : ∀ g, I (L' g) = G' g := fun g ↦ by
    dsimp only [L', G']; split_ifs with hg; exacts [hL g hg, map_zero I]
  have hinv := linearMultistep_cons_linear_invariant M hnorm hcons0 I Tc L' G' hTc hL' dt u
  have hstep : ∑ j : Fin k, (-M.alpha j.castSucc) • u j +
      dt • ∑ j : Fin k, M.beta j.castSucc • L' (u j) = linearMultistepStep M L dt u := by
    rw [linearMultistepStep_apply]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [L']; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu j) h]
  rw [hstep] at hinv
  have hbal : I (Tc (linearMultistepStep M L dt u)) =
      ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) := by
    refine hinv.1.trans ?_; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [G']; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu j) h]
  refine ⟨hbal, fun hG0 c hc ↦ hinv.2 (funext fun g ↦ ?_) c hc⟩
  dsimp only [G', Pi.zero_apply]; split_ifs with hg; exacts [hG0 g hg, rfl]

/-- **Exact conservative flux-difference moments of `vlasovOp1D` with arbitrary (possibly nonlinear)
conservative spatial operators** (`algorithm.tex`, Remark 3.5): when `Dx_pos = periodicFluxDiff hx
Fp` and `Dx_neg = periodicFluxDiff hx Fn` and `Dv_pos, Dv_neg` satisfy `HasVelSBP`, the mass and
momentum moments of `vlasovOp1D` are exact spatial flux differences of the velocity-integrated
numerical fluxes (plus the momentum source `-ρ * E`). -/
theorem vlasovOp1D_nonlinearDx_moments_eq {Nx Nv : ℕ} {hx hv : ℝ} {v : Fin Nv → ℝ}
    (Fp Fn : (ZMod Nx → ℝ) → ZMod Nx → ℝ) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ZMod Nx → ℝ) {f : Matrix (ZMod Nx) (Fin Nv) ℝ} (hf : ∀ i : ZMod Nx, P (f i)) :
    let Lf := vlasovOp1D (periodicFluxDiff hx Fp) (periodicFluxDiff hx Fn) Dv_pos Dv_neg v E f
    let Fρ : ZMod Nx → ℝ := fun i ↦ hv * ∑ j : Fin Nv,
      (max (v j) 0 * Fp (fun k ↦ f k j) i + min (v j) 0 * Fn (fun k ↦ f k j) i)
    let FJ : ZMod Nx → ℝ := fun i ↦ hv * ∑ j : Fin Nv,
      (max (v j) 0 * v j * Fp (fun k ↦ f k j) i + min (v j) 0 * v j * Fn (fun k ↦ f k j) i)
    discRho hv Lf = periodicFluxDiff hx (fun _ ↦ Fρ) 0 ∧
      discJ hv v Lf = periodicFluxDiff hx (fun _ ↦ FJ) 0 - (fun i ↦ discRho hv f i * E i) := by
  intro Lf Fρ FJ
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hp := (hDp (f i) (hf i)).1; have hm := (hDm (f i) (hf i)).1
    simp only [dotProduct, Pi.one_apply, mul_one] at hp hm
    have hp0 : hv * ∑ j : Fin Nv, max (E i) 0 * Dv_pos (f i) j = 0 := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm hv, mul_assoc, hp, mul_zero]
    have hm0 : hv * ∑ j : Fin Nv, min (E i) 0 * Dv_neg (f i) j = 0 := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm hv, mul_assoc, hm, mul_zero]
    simp only [discRho_apply, discInner_eq_sum, Lf, vlasovOp1D_apply, Pi.one_apply, mul_one,
      Finset.sum_add_distrib, mul_add, hp0, hm0, add_zero, periodicFluxDiff_apply, Fρ]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hp := (hDp (f i) (hf i)).2; have hm := (hDm (f i) (hf i)).2
    simp only [dotProduct, Pi.one_apply, mul_one] at hp hm
    have hforce : hv * ∑ j : Fin Nv,
        (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j =
        -(discRho hv f i * E i) := by
      have hsp : ∑ j : Fin Nv,
          (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j =
          max (E i) 0 * (∑ j, Dv_pos (f i) j * v j) +
            min (E i) 0 * (∑ j, Dv_neg (f i) j * v j) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsp, mul_add, ← mul_assoc, mul_comm hv (max _ _), mul_assoc, hp,
        ← mul_assoc, mul_comm hv (min _ _), mul_assoc, hm, discRho_apply, discInner_eq_sum]
      simp only [Pi.one_apply, mul_one]
      have hmaxmin : max (E i) 0 + min (E i) 0 = E i := (max_add_min (E i) 0).trans (add_zero _)
      calc max (E i) 0 * -(hv * ∑ j, f i j) + min (E i) 0 * -(hv * ∑ j, f i j)
          = -(hv * ∑ j, f i j) * (max (E i) 0 + min (E i) 0) := by ring
        _ = -(hv * (∑ j, f i j) * E i) := by rw [hmaxmin]; ring
    simp only [discJ_apply, discInner_eq_sum, Lf, vlasovOp1D_apply, Pi.sub_apply,
      periodicFluxDiff_apply, FJ]
    have hsplit : hv * ∑ j : Fin Nv,
        ((max (v j) 0 * ((Fp (fun k ↦ f k j) i - Fp (fun k ↦ f k j) (i - 1)) / hx) +
          min (v j) 0 * ((Fn (fun k ↦ f k j) i - Fn (fun k ↦ f k j) (i - 1)) / hx)) +
          (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j)) * v j =
        hv * ∑ j : Fin Nv,
          (max (v j) 0 * ((Fp (fun k ↦ f k j) i - Fp (fun k ↦ f k j) (i - 1)) / hx) +
            min (v j) 0 * ((Fn (fun k ↦ f k j) i - Fn (fun k ↦ f k j) (i - 1)) / hx)) * v j +
        hv * ∑ j : Fin Nv,
          (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
    have hreassoc : ∀ j : Fin Nv,
        (max (v j) 0 * ((Fp (fun k ↦ f k j) i - Fp (fun k ↦ f k j) (i - 1)) / hx) +
          min (v j) 0 * ((Fn (fun k ↦ f k j) i - Fn (fun k ↦ f k j) (i - 1)) / hx) +
          max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j) * v j =
        ((max (v j) 0 * ((Fp (fun k ↦ f k j) i - Fp (fun k ↦ f k j) (i - 1)) / hx) +
          min (v j) 0 * ((Fn (fun k ↦ f k j) i - Fn (fun k ↦ f k j) (i - 1)) / hx)) +
          (max (E i) 0 * Dv_pos (f i) j + min (E i) 0 * Dv_neg (f i) j)) * v j := fun _ ↦ by ring
    simp_rw [hreassoc]
    rw [hsplit, hforce, ← sub_eq_add_neg]; congr 1
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Remark 3.5 (Nonlinear conservative `D_x` forward Euler local and periodic global
conservation)**: for arbitrary (possibly nonlinear, e.g., WENO) conservative spatial operators
`Dx_pos, Dx_neg` satisfying `IsPeriodicFluxDiffOp` and linear SBP velocity operators `Dv_pos,
Dv_neg`, forward Euler followed by `consTrunc1D` preserves local conservative flux-difference mass
and momentum balance as well as periodic global mass and momentum balance. -/
theorem prop_cons_nonlinearDx_forwardEuler {Nx Nv : ℕ} [NeZero Nx] {hx hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ)
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P) (E : ZMod Nx → ℝ)
    {f : Matrix (ZMod Nx) (Fin Nv) ℝ} (hf : ∀ i : ZMod Nx, P (f i)) (dt tol : ℝ) :
    let fNext := consTrunc1D hv w v
      (forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f) tol
    (∃ Fρ FJ : ZMod Nx → ℝ,
      discRho hv fNext = discRho hv f - dt • periodicFluxDiff hx (fun _ ↦ Fρ) 0 ∧
      discJ hv v fNext = discJ hv v f -
        dt • (periodicFluxDiff hx (fun _ ↦ FJ) 0 - fun i ↦ discRho hv f i * E i)) ∧
    (∑ i : ZMod Nx, hx * discRho hv fNext i) = ∑ i : ZMod Nx, hx * discRho hv f i ∧
    (∑ i : ZMod Nx, hx * discJ hv v fNext i) =
      (∑ i : ZMod Nx, hx * discJ hv v f i) + ∑ i : ZMod Nx, dt * hx * discRho hv f i * E i := by
  intro fNext
  obtain ⟨Fp, rfl⟩ := hpos; obtain ⟨Fn, rfl⟩ := hneg
  obtain ⟨hro, hJo⟩ := vlasovOp1D_nonlinearDx_moments_eq (hx := hx) Fp Fn hDp hDm E hf
  let fStar := forwardEulerStep
    (fun g ↦ -(vlasovOp1D (periodicFluxDiff hx Fp) (periodicFluxDiff hx Fn) Dv_pos Dv_neg v E g))
    dt f
  obtain ⟨hc1, hc2, _⟩ := prop_conservation hhv hw hsum hv3 h1v hv2v fStar tol
  let Fρ : ZMod Nx → ℝ := fun i ↦ hv * ∑ j : Fin Nv,
    (max (v j) 0 * Fp (fun k ↦ f k j) i + min (v j) 0 * Fn (fun k ↦ f k j) i)
  let FJ : ZMod Nx → ℝ := fun i ↦ hv * ∑ j : Fin Nv,
    (max (v j) 0 * v j * Fp (fun k ↦ f k j) i + min (v j) 0 * v j * Fn (fun k ↦ f k j) i)
  have hr : discRho hv fNext = discRho hv f - dt • periodicFluxDiff hx (fun _ ↦ Fρ) 0 := by
    refine hc1.trans ?_
    change discRhoLM_nl (ZMod Nx) hv (f + dt • _) = _
    rw [map_add, map_smul, map_neg]
    simp only [discRhoLM_nl, LinearMap.coe_mk, AddHom.coe_mk, hro, smul_neg, ← sub_eq_add_neg, Fρ]
  have hj : discJ hv v fNext = discJ hv v f -
      dt • (periodicFluxDiff hx (fun _ ↦ FJ) 0 - fun i ↦ discRho hv f i * E i) := by
    refine hc2.trans ?_
    change discJLM_nl (ZMod Nx) hv v (f + dt • _) = _
    rw [map_add, map_smul, map_neg]
    simp only [discJLM_nl, LinearMap.coe_mk, AddHom.coe_mk, hJo, smul_neg, ← sub_eq_add_neg, FJ]
  have hsum0 : ∀ F : ZMod Nx → ℝ, ∑ i : ZMod Nx, periodicFluxDiff hx (fun _ ↦ F) 0 i = 0 :=
    fun F ↦ sum_div_periodicFluxDiff_eq_zero (isPeriodicFluxDiffOp_periodicFluxDiff hx _) 0
  refine ⟨⟨Fρ, FJ, hr, hj⟩, ?_, ?_⟩
  · rw [hr]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i, hx * (discRho hv f i - dt * periodicFluxDiff hx (fun _ ↦ Fρ) 0 i) =
        hx * discRho hv f i - (dt * hx) * periodicFluxDiff hx (fun _ ↦ Fρ) 0 i := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hsum0 Fρ, mul_zero, sub_zero]
  · rw [hj]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i, hx * (discJ hv v f i - dt * (periodicFluxDiff hx (fun _ ↦ FJ) 0 i -
          discRho hv f i * E i)) =
        hx * discJ hv v f i - (dt * hx) * periodicFluxDiff hx (fun _ ↦ FJ) 0 i +
          dt * hx * discRho hv f i * E i := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum0 FJ, mul_zero, sub_zero]

/-- **Remark 3.5 (Nonlinear conservative `D_x` `IsSSP` linear multistep periodic global mass
conservation)**: for arbitrary (possibly nonlinear, e.g., WENO) conservative spatial operators
`Dx_pos, Dx_neg` satisfying `IsPeriodicFluxDiffOp`, `linearMultistepStep M` followed by
`consTrunc1D` preserves periodic global mass. -/
theorem prop_cons_nonlinearDx_linearMultistep_periodic {Nx Nv k : ℕ} [NeZero Nx]
    {M : LinearMultistep k} (hM : IsSSP M) {hx hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ)
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) (dt tol : ℝ)
    (u : Fin k → Matrix (ZMod Nx) (Fin Nv) ℝ) (hu : ∀ j : Fin k, ∀ i : ZMod Nx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1D hv w v (linearMultistepStep M L dt u) tol
    (∑ i : ZMod Nx, hx * discRho hv fNext i) =
        ∑ j : Fin k, (-M.alpha j.castSucc) * ∑ i : ZMod Nx, hx * discRho hv (u j) i ∧
      (∀ c : ℝ, (∀ j : Fin k, ∑ i : ZMod Nx, hx * discRho hv (u j) i = c) →
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) := by
  intro L fNext
  obtain ⟨Fp, rfl⟩ := hpos; obtain ⟨Fn, rfl⟩ := hneg
  have hinv := linearMultistep_cons_of_dom_nl M hM.isNormalized hM.isConsistentOfOrder_zero
    (totalMassLM_nl Nx Nv hx hv) (fun g ↦ consTrunc1D hv w v g tol) L (fun _ ↦ (0 : ℝ)) P
    (fun g ↦ by
      simp only [totalMassLM_nl, LinearMap.coe_mk, AddHom.coe_mk,
        (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).1])
    (fun g hg ↦ by
      change totalMassLM_nl Nx Nv hx hv (-_) = 0
      rw [map_neg]; simp only [totalMassLM_nl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [(vlasovOp1D_nonlinearDx_moments_eq (hx := hx) Fp Fn hDp hDm (E_fn g) hg).1,
        ← Finset.mul_sum,
        sum_div_periodicFluxDiff_eq_zero (isPeriodicFluxDiffOp_periodicFluxDiff hx _) 0,
        mul_zero, neg_zero])
    dt u hu
  refine ⟨?_, hinv.2 (fun _ _ ↦ rfl)⟩
  simpa only [totalMassLM_nl, LinearMap.coe_mk, AddHom.coe_mk, smul_zero, mul_zero,
    Finset.sum_const_zero, add_zero, smul_eq_mul] using hinv.1

/-- **Remark 3.5 (Low-rank add-basis local and periodic global conservation with nonlinear
conservative `D_x`)**: applying nonlinear `IsPeriodicFluxDiffOp` spatial operators directly to each
spatial basis vector `U1 l` in `lowRankAddBasis1D` (`eq:lowrankmethod`) followed by `consTrunc1D`
still preserves exact local conservative flux-difference mass and momentum balance and periodic
total mass. -/
theorem lowRankAddBasis1D_nonlinearDx_cons {Nx Nv : ℕ} [NeZero Nx] {ιr : Type*} [Fintype ιr]
    {hx hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) → ZMod Nx → ℝ)
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P) (E : ZMod Nx → ℝ) (dt tol : ℝ)
    (C : ιr → ℝ) (U1 : ιr → ZMod Nx → ℝ) (U2 : ιr → Fin Nv → ℝ) (hU2 : ∀ l : ιr, P (U2 l)) :
    let f₀ := lowRankMat C U1 U2
    let fNext := consTrunc1D hv w v
      (lowRankAddBasis1D Dx_pos Dx_neg Dv_pos Dv_neg v E dt C U1 U2) tol
    (∃ Fρ FJ : ZMod Nx → ℝ,
      discRho hv fNext = discRho hv f₀ - dt • periodicFluxDiff hx (fun _ ↦ Fρ) 0 ∧
      discJ hv v fNext = discJ hv v f₀ -
        dt • (periodicFluxDiff hx (fun _ ↦ FJ) 0 - fun i ↦ discRho hv f₀ i * E i)) ∧
    (∑ i : ZMod Nx, hx * discRho hv fNext i) = ∑ i : ZMod Nx, hx * discRho hv f₀ i := by
  intro f₀ fNext
  obtain ⟨Fp, rfl⟩ := hpos; obtain ⟨Fn, rfl⟩ := hneg
  let fStar := lowRankAddBasis1D (periodicFluxDiff hx Fp) (periodicFluxDiff hx Fn)
    Dv_pos Dv_neg v E dt C U1 U2
  obtain ⟨hc1, hc2, _⟩ := prop_conservation hhv hw hsum hv3 h1v hv2v fStar tol
  let Fρ : ZMod Nx → ℝ := fun i ↦ ∑ l : ιr, C l *
    (discInner hv (fun j ↦ max (v j) 0 * U2 l j) 1 * Fp (U1 l) i +
      discInner hv (fun j ↦ min (v j) 0 * U2 l j) 1 * Fn (U1 l) i)
  let FJ : ZMod Nx → ℝ := fun i ↦ ∑ l : ιr, C l *
    (discInner hv (fun j ↦ max (v j) 0 * U2 l j) v * Fp (U1 l) i +
      discInner hv (fun j ↦ min (v j) 0 * U2 l j) v * Fn (U1 l) i)
  have hρ_eq : discRho hv fNext = discRho hv f₀ - dt • periodicFluxDiff hx (fun _ ↦ Fρ) 0 := by
    refine hc1.trans (funext fun i ↦ ?_)
    simp only [fStar, discRho_apply, discInner_eq_sum, lowRankAddBasis1D_apply, f₀,
      lowRankMat_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      periodicFluxDiff_apply, Fρ]
    simp_rw [Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm hv dt, mul_assoc, Finset.sum_comm, Finset.mul_sum]
    congr 1; rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp := (hDp (U2 l) (hU2 l)).1; have hm := (hDm (U2 l) (hU2 l)).1
    simp only [dotProduct, Pi.one_apply, mul_one] at hp hm
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp0 : hv * (C l * (max (E i) 0 * U1 l i * ∑ j, Dv_pos (U2 l) j)) = 0 := by
      calc hv * (C l * (max (E i) 0 * U1 l i * ∑ j, Dv_pos (U2 l) j))
          = C l * max (E i) 0 * U1 l i * (hv * ∑ j, Dv_pos (U2 l) j) := by ring
        _ = 0 := by rw [hp, mul_zero]
    have hm0 : hv * (C l * (min (E i) 0 * U1 l i * ∑ j, Dv_neg (U2 l) j)) = 0 := by
      calc hv * (C l * (min (E i) 0 * U1 l i * ∑ j, Dv_neg (U2 l) j))
          = C l * min (E i) 0 * U1 l i * (hv * ∑ j, Dv_neg (U2 l) j) := by ring
        _ = 0 := by rw [hm, mul_zero]
    simp only [mul_add, hp0, hm0, add_zero]; ring
  have hJ_eq : discJ hv v fNext = discJ hv v f₀ -
      dt • (periodicFluxDiff hx (fun _ ↦ FJ) 0 - fun i ↦ discRho hv f₀ i * E i) := by
    refine hc2.trans (funext fun i ↦ ?_)
    simp only [fStar, discJ_apply, discRho_apply, discInner_eq_sum, lowRankAddBasis1D_apply, f₀,
      lowRankMat_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      periodicFluxDiff_apply, FJ]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1; rw [← mul_sub]
    rw [show dt * (((∑ l, C l * ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * Fp (U1 l) i +
          (hv * ∑ j, min (v j) 0 * U2 l j * v j) * Fn (U1 l) i)) -
        ∑ l, C l * ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * Fp (U1 l) (i - 1) +
          (hv * ∑ j, min (v j) 0 * U2 l j * v j) * Fn (U1 l) (i - 1))) / hx -
        hv * (∑ j, ∑ l, C l * (U1 l i * U2 l j)) * E i) =
      dt * ∑ l : ιr, C l *
        ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx) +
          (hv * ∑ j, min (v j) 0 * U2 l j * v j) * ((Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx) -
          U1 l i * E i * (hv * ∑ j, U2 l j)) by
      congr 1; rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_comm, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hpull : hv * (∑ j, C l * (U1 l i * U2 l j)) * E i =
          C l * (U1 l i * E i * (hv * ∑ j, U2 l j)) := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]; ring
      rw [hpull]; ring]
    rw [show hv * ∑ j : Fin Nv, (dt * ∑ l : ιr, C l *
          ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx * (max (v j) 0 * U2 l j) +
            (Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx * (min (v j) 0 * U2 l j) +
            max (E i) 0 * U1 l i * Dv_pos (U2 l) j +
            min (E i) 0 * U1 l i * Dv_neg (U2 l) j)) * v j =
        dt * ∑ l : ιr, hv * ∑ j : Fin Nv, C l *
          ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx * (max (v j) 0 * U2 l j) +
            (Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx * (min (v j) 0 * U2 l j) +
            max (E i) 0 * U1 l i * Dv_pos (U2 l) j +
            min (E i) 0 * U1 l i * Dv_neg (U2 l) j) * v j by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← mul_assoc, mul_comm hv dt, mul_assoc]; congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hp := (hDp (U2 l) (hU2 l)).2; have hm := (hDm (U2 l) (hU2 l)).2
    simp only [dotProduct, Pi.one_apply, mul_one] at hp hm
    have hmaxmin : max (E i) 0 + min (E i) 0 = E i := (max_add_min (E i) 0).trans (add_zero _)
    have hexp : hv * ∑ j : Fin Nv, C l *
        ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx * (max (v j) 0 * U2 l j) +
          (Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx * (min (v j) 0 * U2 l j) +
          max (E i) 0 * U1 l i * Dv_pos (U2 l) j +
          min (E i) 0 * U1 l i * Dv_neg (U2 l) j) * v j =
        C l * ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx) +
          (hv * ∑ j, min (v j) 0 * U2 l j * v j) * ((Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx) +
          max (E i) 0 * U1 l i * (hv * ∑ j, Dv_pos (U2 l) j * v j) +
          min (E i) 0 * U1 l i * (hv * ∑ j, Dv_neg (U2 l) j * v j)) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, hp, hm]
    calc C l * ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx) +
            (hv * ∑ j, min (v j) 0 * U2 l j * v j) * ((Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx) +
            max (E i) 0 * U1 l i * -(hv * ∑ j, U2 l j) +
            min (E i) 0 * U1 l i * -(hv * ∑ j, U2 l j))
        = C l * ((hv * ∑ j, max (v j) 0 * U2 l j * v j) * ((Fp (U1 l) i - Fp (U1 l) (i - 1)) / hx) +
            (hv * ∑ j, min (v j) 0 * U2 l j * v j) * ((Fn (U1 l) i - Fn (U1 l) (i - 1)) / hx) -
            U1 l i * (max (E i) 0 + min (E i) 0) * (hv * ∑ j, U2 l j)) := by ring
      _ = _ := by rw [hmaxmin]
  refine ⟨⟨Fρ, FJ, hρ_eq, hJ_eq⟩, ?_⟩
  rw [hρ_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i, hx * (discRho hv f₀ i - dt * periodicFluxDiff hx (fun _ ↦ Fρ) 0 i) =
      hx * discRho hv f₀ i - (dt * hx) * periodicFluxDiff hx (fun _ ↦ Fρ) 0 i := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_div_periodicFluxDiff_eq_zero (isPeriodicFluxDiffOp_periodicFluxDiff hx _) 0,
    mul_zero, sub_zero]

end NonlinearDxConservation

/-! ### 3. Concrete Periodic WENO3 Nonlinearity and Conservation Witness -/

section Weno3Witness

private def fin7Rev_nl : Fin 7 ≃ Fin 7 where
  toFun j := ⟨6 - j.1, by omega⟩
  invFun j := ⟨6 - j.1, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

private lemma fin7Rev_nl_v_neg (j : Fin 7) :
    (fun k : Fin 7 ↦ (k.1 : ℝ) - 3) (fin7Rev_nl j) = -(fun k : Fin 7 ↦ (k.1 : ℝ) - 3) j := by
  fin_cases j <;> simp [fin7Rev_nl] <;> norm_num

/-- **Concrete Remark 3.5 periodic WENO3 witness (`ZMod 4 × Fin 7`)**: `weno3PeriodicPosOp 1
(1 / 100)` is strictly nonlinear (fails additivity on concrete periodic states) yet satisfies
`IsPeriodicFluxDiffOp`, so both `lowRankAddBasis1D` and `sspML2` composed with `consTrunc1D`
preserve exact local flux-difference balance and periodic total mass `= 3`. -/
theorem rem35_weno3_spatial_witness (dt tol : ℝ) :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let w : Fin 7 → ℝ := 1
    let Dx_pos := weno3PeriodicPosOp (Nx := 4) 1 (1 / 100)
    let Dx_neg := weno3PeriodicNegOp (Nx := 4) 1 (1 / 100)
    let Dv_pos : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5PosOp 1
    let Dv_neg : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := upwind5NegOp 1
    let E : ZMod 4 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    let C₀ : Fin 1 → ℝ := ![1]
    let U1₀ : Fin 1 → ZMod 4 → ℝ := ![fun i ↦ if i = 0 then 1 else if i = 2 then 2 else 0]
    let U2₀ : Fin 1 → Fin 7 → ℝ := ![![0, 0, 0, 1, 0, 0, 0]]
    let f₀ : Matrix (ZMod 4) (Fin 7) ℝ := lowRankMat C₀ U1₀ U2₀
    let fLR := consTrunc1D 1 w v
      (lowRankAddBasis1D Dx_pos Dx_neg Dv_pos Dv_neg v E dt C₀ U1₀ U2₀) tol
    let u : Fin 3 → Matrix (ZMod 4) (Fin 7) ℝ :=
      ![f₀, f₀, lowRankMat ![1] ![fun i ↦ if i = 1 then 1 else if i = 3 then 2 else 0] U2₀]
    let fML := consTrunc1D 1 w v
      (linearMultistepStep sspML2 (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt u)
      tol
    IsPeriodicFluxDiffOp Dx_pos 1 ∧ IsPeriodicFluxDiffOp Dx_neg 1 ∧
      (∃ u₁ u₂ : ZMod 4 → ℝ, Dx_pos (u₁ + u₂) ≠ Dx_pos u₁ + Dx_pos u₂) ∧
      (∃ Fρ FJ : ZMod 4 → ℝ,
        discRho 1 fLR = discRho 1 f₀ - dt • periodicFluxDiff 1 (fun _ ↦ Fρ) 0 ∧
        discJ 1 v fLR = discJ 1 v f₀ -
          dt • (periodicFluxDiff 1 (fun _ ↦ FJ) 0 - fun i ↦ discRho 1 f₀ i * E i)) ∧
      (∑ i : ZMod 4, 1 * discRho 1 fLR i) = 3 ∧
      (∑ i : ZMod 4, 1 * discRho 1 fML i) = 3 := by
  intro v w Dx_pos Dx_neg Dv_pos Dv_neg E C₀ U1₀ U2₀ f₀ fLR u fML
  have hw : ∀ j : Fin 7, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 7, w j * (v j) ^ 2 := by simp [Fin.sum_univ_succ, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := fin7Rev_nl) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev_nl j) = w j)) fin7Rev_nl_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := fin7Rev_nl) 1 (w := w) (v := v)
    (fun j ↦ (rfl : w (fin7Rev_nl j) = w j)) fin7Rev_nl_v_neg
  have hc : discOrthoConst 1 w v = 4 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_succ, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_succ, discV3_apply, hc, w, v]; norm_num
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hDp := hasVelSBP_upwind5PosOp 1 v hv_unif
  have hDm := hasVelSBP_upwind5NegOp 1 v hv_unif
  have hpos := isPeriodicFluxDiffOp_weno3PeriodicPosOp (Nx := 4) 1 (1 / 100)
  have hneg := isPeriodicFluxDiffOp_weno3PeriodicNegOp (Nx := 4) 1 (1 / 100)
  have hU2_col : ∀ l : Fin 1, VanishesOnCollar 3 (U2₀ l) := fun l j hj ↦ by
    fin_cases l; fin_cases j <;> simp_all [U2₀]
  have hu_col : ∀ k : Fin 3, ∀ i : ZMod 4, VanishesOnCollar 3 (u k i) := fun k i j hj ↦ by
    fin_cases k <;> simp [u, f₀, lowRankMat_apply, hU2_col 0 j hj]
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  have hcard4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hmass_f0 : ∑ i : ZMod 4, 1 * discRho 1 f₀ i = 3 := by
    rw [hcard4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [discRho_apply, discInner_eq_sum, Fin.sum_univ_succ, f₀, lowRankMat_apply, C₀, U1₀, U2₀,
      h12, h01.symm, h02.symm, h03.symm, h23.symm]; norm_num
  have hmass_u2 : ∑ i : ZMod 4, 1 * discRho 1 (u 2) i = 3 := by
    rw [hcard4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [u, discRho_apply, discInner_eq_sum, Fin.sum_univ_succ, lowRankMat_apply, U2₀,
      h01, h03, h23, h12.symm, h13.symm]; norm_num
  have hnonlin : ∃ u₁ u₂ : ZMod 4 → ℝ, Dx_pos (u₁ + u₂) ≠ Dx_pos u₁ + Dx_pos u₂ := by
    refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0, fun heq ↦ ?_⟩
    have h0 := congr_fun heq 0
    simp only [Dx_pos, weno3PeriodicPosOp_apply, weno3PeriodicPosFlux_apply,
      Pi.add_apply, NumericalAnalysis.weno3ReconPos_def, NumericalAnalysis.weno3Weight0_def,
      NumericalAnalysis.weno3Weight1_def, NumericalAnalysis.weno3Alpha0_def,
      NumericalAnalysis.weno3Alpha1_def, NumericalAnalysis.weno3Beta0_def,
      NumericalAnalysis.weno3Beta1_def] at h0
    have hsub1 : (0 : ZMod 4) - 1 = 3 := by decide
    have hsub2 : (3 : ZMod 4) - 1 = 2 := by decide
    have hadd0 : (0 : ZMod 4) + 1 = 1 := by decide
    have hadd3 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [hsub1, hsub2, hadd0, hadd3] at h0
    simp only [↓reduceIte, h01, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm] at h0
    norm_num at h0
  obtain ⟨hloc, hmass_lr⟩ := lowRankAddBasis1D_nonlinearDx_cons zero_lt_one hw hsum hv3 h1v hv2v
    Dx_pos Dx_neg hpos hneg hDp hDm E dt tol C₀ U1₀ U2₀ hU2_col
  have hml := (prop_cons_nonlinearDx_linearMultistep_periodic sspML2_isSSP zero_lt_one hw hsum hv3
    h1v hv2v Dx_pos Dx_neg hpos hneg hDp hDm (fun _ ↦ E) dt tol u hu_col).2 3 (fun k ↦ by
      fin_cases k <;> [exact hmass_f0; exact hmass_f0; exact hmass_u2])
  exact ⟨hpos, hneg, hnonlin, hloc, hmass_lr.trans hmass_f0, hml⟩

end Weno3Witness

end Papers.arxiv_2201_10397
