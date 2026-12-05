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

public import Papers.arxiv_2201_10397.Conservation2D2V
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V
public import Papers.arxiv_2201_10397.VelocitySBP
public import Papers.arxiv_2201_10397.VlasovOp2D2V

/-!
# Local Mass and Momentum Conservation (2D2V)

Formalizes periodic conservative flux-difference operators on `Fin N` (`finZModEquiv`,
`finToZModOp`, `IsFinPeriodicFluxDiffOp`, `finPeriodicFluxDiffLM`,
`sum_finPeriodicFluxDiff_eq_zero`, `sum_divX2D_eq_zero`) and Proposition 4.3 (Section 4.2, local
and periodic global mass and momentum conservation for forward Euler, `IsSSP` multi-step including
`sspML2`, and Shu–Osher Runge–Kutta schemes combined with `consTrunc2D2V` / `alg2ConsTrunc`) from
Guo--Qiu (`arXiv:2201.10397`, `algorithm.tex`, §4.2).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators

/-! ### 1. Periodic Flux-Difference Operators on `Fin N` and Proposition 4.3 -/

section Prop43Conservation2D2V

/-- Canonical index equivalence `Fin N ≃ ZMod N` for `[NeZero N]`. -/
def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.1 : ZMod N)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv z := ZMod.natCast_zmod_val z

/-- Conjugate a `Fin N` spatial operator to `ZMod N`. -/
def finToZModOp {N : ℕ} [NeZero N] (D : (Fin N → ℝ) → Fin N → ℝ) :
    (ZMod N → ℝ) → ZMod N → ℝ :=
  fun u z ↦ D (fun i ↦ u (finZModEquiv N i)) ((finZModEquiv N).symm z)

/-- Predicate stating that `D : (Fin N → ℝ) → Fin N → ℝ` is a periodic conservative flux-difference
operator with mesh spacing `h`. -/
def IsFinPeriodicFluxDiffOp {N : ℕ} [NeZero N] (D : (Fin N → ℝ) → Fin N → ℝ) (h : ℝ) : Prop :=
  IsPeriodicFluxDiffOp (finToZModOp D) h

/-- Periodic flux-difference linear operator on `Fin N → ℝ` induced by a linear numerical flux. -/
noncomputable def finPeriodicFluxDiffLM {N : ℕ} [NeZero N] (h : ℝ)
    (F : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun u i := (F u i - F u ((finZModEquiv N).symm (finZModEquiv N i - 1))) / h
  map_add' u v := by ext i; simp only [map_add, Pi.add_apply]; ring
  map_smul' c u := by
    ext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem isFinPeriodicFluxDiffOp_finPeriodicFluxDiffLM {N : ℕ} [NeZero N] (h : ℝ)
    (F : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :
    IsFinPeriodicFluxDiffOp (finPeriodicFluxDiffLM h F : (Fin N → ℝ) → Fin N → ℝ) h := by
  refine ⟨fun u z ↦ F (fun i ↦ u (finZModEquiv N i)) ((finZModEquiv N).symm z), ?_⟩
  ext u z; simp [finToZModOp, finPeriodicFluxDiffLM, periodicFluxDiff_apply]

/-- Discrete periodic telescoping on `Fin N`: `∑ i : Fin N, h * D u i = 0`. -/
theorem sum_finPeriodicFluxDiff_eq_zero {N : ℕ} [NeZero N]
    {D : (Fin N → ℝ) → Fin N → ℝ} {h : ℝ} (hD : IsFinPeriodicFluxDiffOp D h) (u : Fin N → ℝ) :
    ∑ i : Fin N, h * D u i = 0 := by
  rw [← Finset.mul_sum]
  have hsum : ∑ i : Fin N, D u i =
      ∑ z : ZMod N, finToZModOp D (fun z' ↦ u ((finZModEquiv N).symm z')) z := by
    rw [← Equiv.sum_comp (finZModEquiv N)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [finToZModOp]
  rw [hsum, sum_div_periodicFluxDiff_eq_zero hD, mul_zero]

/-- Periodic 2D spatial divergence sums to `0` over `Fin N1 × Fin N2`. -/
theorem sum_divX2D_eq_zero {N1 N2 : ℕ} [NeZero N1] [NeZero N2] {hx1 hx2 : ℝ}
    {Dx1_pos Dx1_neg : (Fin N1 → ℝ) → Fin N1 → ℝ}
    {Dx2_pos Dx2_neg : (Fin N2 → ℝ) → Fin N2 → ℝ}
    (h1p : IsFinPeriodicFluxDiffOp Dx1_pos hx1) (h1n : IsFinPeriodicFluxDiffOp Dx1_neg hx1)
    (h2p : IsFinPeriodicFluxDiffOp Dx2_pos hx2) (h2n : IsFinPeriodicFluxDiffOp Dx2_neg hx2)
    (F1p F1n F2p F2n : Fin N1 → Fin N2 → ℝ) :
    ∑ i1 : Fin N1, ∑ i2 : Fin N2,
      hx1 * hx2 * divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg F1p F1n F2p F2n i1 i2 = 0 := by
  have hterm : ∀ i1 i2,
      hx1 * hx2 * divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg F1p F1n F2p F2n i1 i2 =
        hx2 * (hx1 * Dx1_pos (fun k1 ↦ F1p k1 i2) i1) +
        hx2 * (hx1 * Dx1_neg (fun k1 ↦ F1n k1 i2) i1) +
        hx1 * (hx2 * Dx2_pos (fun k2 ↦ F2p i1 k2) i2) +
        hx1 * (hx2 * Dx2_neg (fun k2 ↦ F2n i1 k2) i2) := fun _ _ ↦ by
    simp only [divX2D_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx2 * (hx1 * Dx1_pos (fun k1 ↦ F1p k1 i2) i1) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i2 _ ↦ by
      rw [← Finset.mul_sum, sum_finPeriodicFluxDiff_eq_zero h1p, mul_zero]
  have s2 : ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx2 * (hx1 * Dx1_neg (fun k1 ↦ F1n k1 i2) i1) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i2 _ ↦ by
      rw [← Finset.mul_sum, sum_finPeriodicFluxDiff_eq_zero h1n, mul_zero]
  have s3 : ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * (hx2 * Dx2_pos (fun k2 ↦ F2p i1 k2) i2) = 0 :=
    Finset.sum_eq_zero fun i1 _ ↦ by
      rw [← Finset.mul_sum, sum_finPeriodicFluxDiff_eq_zero h2p, mul_zero]
  have s4 : ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * (hx2 * Dx2_neg (fun k2 ↦ F2n i1 k2) i2) = 0 :=
    Finset.sum_eq_zero fun i1 _ ↦ by
      rw [← Finset.mul_sum, sum_finPeriodicFluxDiff_eq_zero h2n, mul_zero]
  rw [s1, s2, s3, s4]; ring

private def discRho2DLM (N1 N2 N3 N4 : ℕ) (hv1 hv2 : ℝ) :
    Tensor4D N1 N2 N3 N4 →ₗ[ℝ] (Fin N1 → Fin N2 → ℝ) where
  toFun := discRho2D hv1 hv2
  map_add' := discRho2D_add hv1 hv2
  map_smul' c f := funext fun i1 ↦ funext fun i2 ↦ by
    simp only [discRho2D_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact discInner2D_smul_left hv1 hv2 c (velSlice4D f i1 i2) (fun _ _ ↦ 1)

private def discJ1_2DLM (N1 N2 N3 N4 : ℕ) (hv1 hv2 : ℝ) (v1 : Fin N3 → ℝ) :
    Tensor4D N1 N2 N3 N4 →ₗ[ℝ] (Fin N1 → Fin N2 → ℝ) where
  toFun := discJ1_2D hv1 hv2 v1
  map_add' := discJ1_2D_add hv1 hv2 v1
  map_smul' c f := funext fun i1 ↦ funext fun i2 ↦ by
    simp only [discJ1_2D_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact discInner2D_smul_left hv1 hv2 c (velSlice4D f i1 i2) (fun j1 _ ↦ v1 j1)

private def discJ2_2DLM (N1 N2 N3 N4 : ℕ) (hv1 hv2 : ℝ) (v2 : Fin N4 → ℝ) :
    Tensor4D N1 N2 N3 N4 →ₗ[ℝ] (Fin N1 → Fin N2 → ℝ) where
  toFun := discJ2_2D hv1 hv2 v2
  map_add' := discJ2_2D_add hv1 hv2 v2
  map_smul' c f := funext fun i1 ↦ funext fun i2 ↦ by
    simp only [discJ2_2D_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact discInner2D_smul_left hv1 hv2 c (velSlice4D f i1 i2) (fun _ j2 ↦ v2 j2)

private def totalMass2DLM (N1 N2 N3 N4 : ℕ) (hx1 hx2 hv1 hv2 : ℝ) :
    Tensor4D N1 N2 N3 N4 →ₗ[ℝ] ℝ where
  toFun f := ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv1 hv2 f i1 i2
  map_add' f₁ f₂ := by
    simp_rw [discRho2D_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    have hsm : discRho2D hv1 hv2 (c • f) = c • discRho2D hv1 hv2 f :=
      (discRho2DLM N1 N2 N3 N4 hv1 hv2).map_smul c f
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦ by ring

private lemma linearMultistep_cons_2d2v_of_dom {N1 N2 Nv k : ℕ} {F : Type*}
    [AddCommGroup F] [Module ℝ F] (M : LinearMultistep k) (hnorm : M.IsNormalized)
    (hcons0 : M.IsConsistentOfOrder 0) (I : Tensor4D N1 N2 Nv Nv →ₗ[ℝ] F)
    (Tc L : Tensor4D N1 N2 Nv Nv → Tensor4D N1 N2 Nv Nv)
    (G : Tensor4D N1 N2 Nv Nv → F) (Q : Tensor4D N1 N2 Nv Nv → Prop)
    (hTc : ∀ g, I (Tc g) = I g) (hL : ∀ g, Q g → I (L g) = G g)
    (dt : ℝ) (u : Fin k → Tensor4D N1 N2 Nv Nv) (hu : ∀ j : Fin k, Q (u j)) :
    I (Tc (linearMultistepStep M L dt u)) =
        ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) ∧
      ((∀ g, Q g → G g = 0) → ∀ c : F, (∀ j : Fin k, I (u j) = c) →
        I (Tc (linearMultistepStep M L dt u)) = c) := by
  classical
  let L' : Tensor4D N1 N2 Nv Nv → Tensor4D N1 N2 Nv Nv := fun g ↦ if Q g then L g else 0
  let G' : Tensor4D N1 N2 Nv Nv → F := fun g ↦ if Q g then G g else 0
  have hL' : ∀ g, I (L' g) = G' g := fun g ↦ by
    dsimp only [L', G']; split_ifs with hg; exacts [hL g hg, map_zero I]
  have hinv := linearMultistep_cons_linear_invariant M hnorm hcons0 I Tc L' G' hTc hL' dt u
  have hstep : ∑ j : Fin k, (-M.alpha j.castSucc) • u j +
      dt • ∑ j : Fin k, M.beta j.castSucc • L' (u j) = linearMultistepStep M L dt u := by
    rw [linearMultistepStep_apply]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [L']; rw [ite_eq_left_iff.mpr fun h ↦ (h (hu j)).elim]
  rw [hstep] at hinv
  have hbal : I (Tc (linearMultistepStep M L dt u)) =
      ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) := by
    refine hinv.1.trans ?_; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [G']; rw [ite_eq_left_iff.mpr fun h ↦ (h (hu j)).elim]
  refine ⟨hbal, fun hG0 c hc ↦ hinv.2 (funext fun g ↦ ?_) c hc⟩
  dsimp only [G', Pi.zero_apply]; split_ifs with hg; exacts [hG0 g hg, rfl]

/-- **Proposition 4.3 (Forward Euler 2D2V local mass and momentum conservation)** (`algorithm.tex`,
Section 4.2): forward Euler on `vlasovOp2D2V` followed by `consTrunc2D2V` preserves exact local
`(discRho2D, discJ1_2D, discJ2_2D)` flux-difference balance as well as `discKappa2D`. -/
theorem prop_cons_2d2v_forwardEuler {N1 N2 Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) {f : Tensor4D N1 N2 Nv Nv}
    (hf1 : ∀ i1 i2 j2, P1 (fun j1 ↦ f (idx4D i1 i2 j1 j2)))
    (hf2 : ∀ i1 i2 j1, P2 (fun j2 ↦ f (idx4D i1 i2 j1 j2))) (dt tol : ℝ) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v E1 E2 g)
    let fStar := forwardEulerStep L dt f
    let fNext := consTrunc2D2V hv w v fStar tol
    discRho2D hv hv fNext = discRho2D hv hv f - dt • divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discJ1Pos2D hv hv v f) (discJ1Neg2D hv hv v f)
        (discJ2Pos2D hv hv v f) (discJ2Neg2D hv hv v f) ∧
    discJ1_2D hv hv v fNext = discJ1_2D hv hv v f - dt • (divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma11Pos2D hv hv v f) (discSigma11Neg2D hv hv v f)
        (discSigma12Pos2D hv hv v v f) (discSigma12Neg2D hv hv v v f) -
        fun i1 i2 ↦ discRho2D hv hv f i1 i2 * E1 i1 i2) ∧
    discJ2_2D hv hv v fNext = discJ2_2D hv hv v f - dt • (divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma21Pos2D hv hv v v f) (discSigma21Neg2D hv hv v v f)
        (discSigma22Pos2D hv hv v f) (discSigma22Neg2D hv hv v f) -
        fun i1 i2 ↦ discRho2D hv hv f i1 i2 * E2 i1 i2) ∧
    discKappa2D hv hv v v fNext = discKappa2D hv hv v v fStar := by
  intro L fStar fNext
  obtain ⟨hr, hj1, hj2⟩ := vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
    hD1p hD1m hD2p hD2m E1 E2 hf1 hf2
  obtain ⟨cr, cj1, cj2, ck⟩ := consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v fStar tol
  refine ⟨cr.trans ?_, cj1.trans ?_, cj2.trans ?_, ck⟩
  · change discRho2DLM N1 N2 Nv Nv hv hv (f + dt • L f) = _
    rw [map_add, map_smul, map_neg]; exact by
      simp only [discRho2DLM, LinearMap.coe_mk, AddHom.coe_mk, hr, smul_neg, ← sub_eq_add_neg]
  · change discJ1_2DLM N1 N2 Nv Nv hv hv v (f + dt • L f) = _
    rw [map_add, map_smul, map_neg]; exact by
      simp only [discJ1_2DLM, LinearMap.coe_mk, AddHom.coe_mk, hj1, smul_neg, ← sub_eq_add_neg]
  · change discJ2_2DLM N1 N2 Nv Nv hv hv v (f + dt • L f) = _
    rw [map_add, map_smul, map_neg]; exact by
      simp only [discJ2_2DLM, LinearMap.coe_mk, AddHom.coe_mk, hj2, smul_neg, ← sub_eq_add_neg]

/-- **Proposition 4.3 (`alg2ConsTrunc` version)**: when the forward Euler iterate `fStar` is
represented in HT format `H : HTTensor4D`, applying Algorithm 2 (`alg2ConsTrunc`) preserves the
exact local mass and momentum balance equations of `prop_cons_2d2v_forwardEuler`. -/
theorem prop_cons_2d2v_alg2_forwardEuler {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}
    {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) {f : Tensor4D N1 N2 Nv Nv}
    (hf1 : ∀ i1 i2 j2, P1 (fun j1 ↦ f (idx4D i1 i2 j1 j2)))
    (hf2 : ∀ i1 i2 j1, P2 (fun j2 ↦ f (idx4D i1 i2 j1 j2))) (dt tol : ℝ)
    (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    (hH : H.eval = forwardEulerStep (fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v E1 E2 g)) dt f) :
    let fNext := alg2ConsTrunc H hv w v tol
    discRho2D hv hv fNext = discRho2D hv hv f - dt • divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discJ1Pos2D hv hv v f) (discJ1Neg2D hv hv v f)
        (discJ2Pos2D hv hv v f) (discJ2Neg2D hv hv v f) ∧
    discJ1_2D hv hv v fNext = discJ1_2D hv hv v f - dt • (divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma11Pos2D hv hv v f) (discSigma11Neg2D hv hv v f)
        (discSigma12Pos2D hv hv v v f) (discSigma12Neg2D hv hv v v f) -
        fun i1 i2 ↦ discRho2D hv hv f i1 i2 * E1 i1 i2) ∧
    discJ2_2D hv hv v fNext = discJ2_2D hv hv v f - dt • (divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma21Pos2D hv hv v v f) (discSigma21Neg2D hv hv v v f)
        (discSigma22Pos2D hv hv v f) (discSigma22Neg2D hv hv v f) -
        fun i1 i2 ↦ discRho2D hv hv f i1 i2 * E2 i1 i2) := by
  intro fNext
  have halg : fNext = consTrunc2D2V hv w v H.eval tol :=
    alg2ConsTrunc_eq_consTrunc2D2V H hv (fun j ↦ (hw j).ne') v tol
  rw [halg, hH]
  obtain ⟨hr, hj1, hj2, _⟩ := prop_cons_2d2v_forwardEuler hhv hw hsum hv3 h1v hv2v
    Dx1_pos Dx1_neg Dx2_pos Dx2_neg hD1p hD1m hD2p hD2m E1 E2 hf1 hf2 dt tol
  exact ⟨hr, hj1, hj2⟩

/-- **Proposition 4.3 (Periodic forward Euler global mass conservation and momentum balance)** on
`Fin N1 × Fin N2`. -/
theorem prop_cons_2d2v_forwardEuler_periodic {N1 N2 Nv : ℕ} [NeZero N1] [NeZero N2]
    {hx1 hx2 hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (h1p : IsFinPeriodicFluxDiffOp (Dx1_pos : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h1n : IsFinPeriodicFluxDiffOp (Dx1_neg : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h2p : IsFinPeriodicFluxDiffOp (Dx2_pos : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    (h2n : IsFinPeriodicFluxDiffOp (Dx2_neg : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1 E2 : Fin N1 → Fin N2 → ℝ) {f : Tensor4D N1 N2 Nv Nv}
    (hf1 : ∀ i1 i2 j2, P1 (fun j1 ↦ f (idx4D i1 i2 j1 j2)))
    (hf2 : ∀ i1 i2 j1, P2 (fun j2 ↦ f (idx4D i1 i2 j1 j2))) (dt tol : ℝ) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v E1 E2 g)
    let fNext := consTrunc2D2V hv w v (forwardEulerStep L dt f) tol
    (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv fNext i1 i2) =
      ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv f i1 i2 ∧
    (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discJ1_2D hv hv v fNext i1 i2) =
      (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discJ1_2D hv hv v f i1 i2) +
        ∑ i1 : Fin N1, ∑ i2 : Fin N2, dt * (hx1 * hx2) * discRho2D hv hv f i1 i2 * E1 i1 i2 ∧
    (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discJ2_2D hv hv v fNext i1 i2) =
      (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discJ2_2D hv hv v f i1 i2) +
        ∑ i1 : Fin N1, ∑ i2 : Fin N2, dt * (hx1 * hx2) * discRho2D hv hv f i1 i2 * E2 i1 i2 := by
  intro L fNext
  obtain ⟨hr, hj1, hj2, _⟩ := prop_cons_2d2v_forwardEuler hhv hw hsum hv3 h1v hv2v
    Dx1_pos Dx1_neg Dx2_pos Dx2_neg hD1p hD1m hD2p hD2m E1 E2 hf1 hf2 dt tol
  have hdt_zero : ∀ F : Fin N1 → Fin N2 → ℝ, (∑ i1, ∑ i2, F i1 i2) = 0 →
      (∑ i1, ∑ i2, dt * F i1 i2) = 0 := fun F hF ↦ by
    have hpull : (∑ i1, ∑ i2, dt * F i1 i2) = dt * ∑ i1, ∑ i2, F i1 i2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hpull, hF, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    have hdiv0 := sum_divX2D_eq_zero h1p h1n h2p h2n
      (discJ1Pos2D hv hv v f) (discJ1Neg2D hv hv v f)
      (discJ2Pos2D hv hv v f) (discJ2Neg2D hv hv v f)
    have hterm : ∀ i1 i2, hx1 * hx2 * (discRho2D hv hv f i1 i2 - dt * divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discJ1Pos2D hv hv v f) (discJ1Neg2D hv hv v f)
          (discJ2Pos2D hv hv v f) (discJ2Neg2D hv hv v f) i1 i2) =
        hx1 * hx2 * discRho2D hv hv f i1 i2 - dt * (hx1 * hx2 * divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discJ1Pos2D hv hv v f) (discJ1Neg2D hv hv v f)
          (discJ2Pos2D hv hv v f) (discJ2Neg2D hv hv v f) i1 i2) := fun _ _ ↦ by ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hterm, Finset.sum_sub_distrib]; rw [hdt_zero _ hdiv0, sub_zero]
  · rw [hj1]
    have hdiv0 := sum_divX2D_eq_zero h1p h1n h2p h2n
      (discSigma11Pos2D hv hv v f) (discSigma11Neg2D hv hv v f)
      (discSigma12Pos2D hv hv v v f) (discSigma12Neg2D hv hv v v f)
    have hterm : ∀ i1 i2, hx1 * hx2 * (discJ1_2D hv hv v f i1 i2 - dt * (divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discSigma11Pos2D hv hv v f) (discSigma11Neg2D hv hv v f)
          (discSigma12Pos2D hv hv v v f) (discSigma12Neg2D hv hv v v f) i1 i2 -
          discRho2D hv hv f i1 i2 * E1 i1 i2)) =
        hx1 * hx2 * discJ1_2D hv hv v f i1 i2 - dt * (hx1 * hx2 * divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discSigma11Pos2D hv hv v f) (discSigma11Neg2D hv hv v f)
          (discSigma12Pos2D hv hv v v f) (discSigma12Neg2D hv hv v v f) i1 i2) +
          dt * (hx1 * hx2) * discRho2D hv hv f i1 i2 * E1 i1 i2 := fun _ _ ↦ by ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [hdt_zero _ hdiv0, sub_zero]
  · rw [hj2]
    have hdiv0 := sum_divX2D_eq_zero h1p h1n h2p h2n
      (discSigma21Pos2D hv hv v v f) (discSigma21Neg2D hv hv v v f)
      (discSigma22Pos2D hv hv v f) (discSigma22Neg2D hv hv v f)
    have hterm : ∀ i1 i2, hx1 * hx2 * (discJ2_2D hv hv v f i1 i2 - dt * (divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discSigma21Pos2D hv hv v v f) (discSigma21Neg2D hv hv v v f)
          (discSigma22Pos2D hv hv v f) (discSigma22Neg2D hv hv v f) i1 i2 -
          discRho2D hv hv f i1 i2 * E2 i1 i2)) =
        hx1 * hx2 * discJ2_2D hv hv v f i1 i2 - dt * (hx1 * hx2 * divX2D Dx1_pos Dx1_neg
          Dx2_pos Dx2_neg (discSigma21Pos2D hv hv v v f) (discSigma21Neg2D hv hv v v f)
          (discSigma22Pos2D hv hv v f) (discSigma22Neg2D hv hv v f) i1 i2) +
          dt * (hx1 * hx2) * discRho2D hv hv f i1 i2 * E2 i1 i2 := fun _ _ ↦ by ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [hdt_zero _ hdiv0, sub_zero]

/-- **Proposition 4.3 (General `IsSSP` linear multistep 2D2V local mass and momentum
conservation)** (`algorithm.tex`, Section 4.2): `linearMultistepStep` followed by `consTrunc2D2V`
preserves exact local `(discRho2D, discJ1_2D, discJ2_2D)` flux-difference balance. -/
theorem prop_cons_2d2v_linearMultistep {N1 N2 Nv k : ℕ} {M : LinearMultistep k} (hM : IsSSP M)
    {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1_fn E2_fn : Tensor4D N1 N2 Nv Nv → Fin N1 → Fin N2 → ℝ) (dt tol : ℝ)
    (u : Fin k → Tensor4D N1 N2 Nv Nv)
    (hu1 : ∀ m : Fin k, ∀ i1 i2 j2, P1 (fun j1 ↦ u m (idx4D i1 i2 j1 j2)))
    (hu2 : ∀ m : Fin k, ∀ i1 i2 j1, P2 (fun j2 ↦ u m (idx4D i1 i2 j1 j2))) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g)
    let fNext := consTrunc2D2V hv w v (linearMultistepStep M L dt u) tol
    discRho2D hv hv fNext =
        ∑ m : Fin k, (-M.alpha m.castSucc) • discRho2D hv hv (u m) +
          dt • ∑ m : Fin k, M.beta m.castSucc • (-(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
            (discJ1Pos2D hv hv v (u m)) (discJ1Neg2D hv hv v (u m))
            (discJ2Pos2D hv hv v (u m)) (discJ2Neg2D hv hv v (u m)))) ∧
    discJ1_2D hv hv v fNext =
        ∑ m : Fin k, (-M.alpha m.castSucc) • discJ1_2D hv hv v (u m) +
          dt • ∑ m : Fin k, M.beta m.castSucc • (-(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
            (discSigma11Pos2D hv hv v (u m)) (discSigma11Neg2D hv hv v (u m))
            (discSigma12Pos2D hv hv v v (u m)) (discSigma12Neg2D hv hv v v (u m)) -
            fun i1 i2 ↦ discRho2D hv hv (u m) i1 i2 * E1_fn (u m) i1 i2)) ∧
    discJ2_2D hv hv v fNext =
        ∑ m : Fin k, (-M.alpha m.castSucc) • discJ2_2D hv hv v (u m) +
          dt • ∑ m : Fin k, M.beta m.castSucc • (-(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
            (discSigma21Pos2D hv hv v v (u m)) (discSigma21Neg2D hv hv v v (u m))
            (discSigma22Pos2D hv hv v (u m)) (discSigma22Neg2D hv hv v (u m)) -
            fun i1 i2 ↦ discRho2D hv hv (u m) i1 i2 * E2_fn (u m) i1 i2)) := by
  intro L fNext
  let Q : Tensor4D N1 N2 Nv Nv → Prop := fun g ↦
    (∀ i1 i2 j2, P1 (fun j1 ↦ g (idx4D i1 i2 j1 j2))) ∧
    (∀ i1 i2 j1, P2 (fun j2 ↦ g (idx4D i1 i2 j1 j2)))
  have hu : ∀ m : Fin k, Q (u m) := fun m ↦ ⟨hu1 m, hu2 m⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (linearMultistep_cons_2d2v_of_dom M hM.isNormalized hM.isConsistentOfOrder_zero
      (discRho2DLM N1 N2 Nv Nv hv hv) (fun g ↦ consTrunc2D2V hv w v g tol) L
      (fun g ↦ -(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discJ1Pos2D hv hv v g) (discJ1Neg2D hv hv v g)
        (discJ2Pos2D hv hv v g) (discJ2Neg2D hv hv v g))) Q
      (fun g ↦ (consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v g tol).1)
      (fun g hg ↦ by
        change discRho2DLM N1 N2 Nv Nv hv hv (-_) = _
        rw [map_neg]
        exact congrArg Neg.neg (vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
          hD1p hD1m hD2p hD2m (E1_fn g) (E2_fn g) hg.1 hg.2).1) dt u hu).1
  · exact (linearMultistep_cons_2d2v_of_dom M hM.isNormalized hM.isConsistentOfOrder_zero
      (discJ1_2DLM N1 N2 Nv Nv hv hv v) (fun g ↦ consTrunc2D2V hv w v g tol) L
      (fun g ↦ -(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma11Pos2D hv hv v g) (discSigma11Neg2D hv hv v g)
        (discSigma12Pos2D hv hv v v g) (discSigma12Neg2D hv hv v v g) -
        fun i1 i2 ↦ discRho2D hv hv g i1 i2 * E1_fn g i1 i2)) Q
      (fun g ↦ (consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v g tol).2.1)
      (fun g hg ↦ by
        change discJ1_2DLM N1 N2 Nv Nv hv hv v (-_) = _
        rw [map_neg]
        exact congrArg Neg.neg (vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
          hD1p hD1m hD2p hD2m (E1_fn g) (E2_fn g) hg.1 hg.2).2.1) dt u hu).1
  · exact (linearMultistep_cons_2d2v_of_dom M hM.isNormalized hM.isConsistentOfOrder_zero
      (discJ2_2DLM N1 N2 Nv Nv hv hv v) (fun g ↦ consTrunc2D2V hv w v g tol) L
      (fun g ↦ -(divX2D Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        (discSigma21Pos2D hv hv v v g) (discSigma21Neg2D hv hv v v g)
        (discSigma22Pos2D hv hv v g) (discSigma22Neg2D hv hv v g) -
        fun i1 i2 ↦ discRho2D hv hv g i1 i2 * E2_fn g i1 i2)) Q
      (fun g ↦ (consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v g tol).2.2.1)
      (fun g hg ↦ by
        change discJ2_2DLM N1 N2 Nv Nv hv hv v (-_) = _
        rw [map_neg]
        exact congrArg Neg.neg (vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
          hD1p hD1m hD2p hD2m (E1_fn g) (E2_fn g) hg.1 hg.2).2.2) dt u hu).1

/-- **Proposition 4.3 (Periodic `IsSSP` linear multistep 2D2V global mass conservation)** on
`Fin N1 × Fin N2`. -/
theorem prop_cons_2d2v_linearMultistep_periodic {N1 N2 Nv k : ℕ} [NeZero N1] [NeZero N2]
    {M : LinearMultistep k} (hM : IsSSP M) {hx1 hx2 hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (h1p : IsFinPeriodicFluxDiffOp (Dx1_pos : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h1n : IsFinPeriodicFluxDiffOp (Dx1_neg : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h2p : IsFinPeriodicFluxDiffOp (Dx2_pos : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    (h2n : IsFinPeriodicFluxDiffOp (Dx2_neg : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1_fn E2_fn : Tensor4D N1 N2 Nv Nv → Fin N1 → Fin N2 → ℝ) (dt tol : ℝ)
    (u : Fin k → Tensor4D N1 N2 Nv Nv)
    (hu1 : ∀ m : Fin k, ∀ i1 i2 j2, P1 (fun j1 ↦ u m (idx4D i1 i2 j1 j2)))
    (hu2 : ∀ m : Fin k, ∀ i1 i2 j1, P2 (fun j2 ↦ u m (idx4D i1 i2 j1 j2))) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g)
    let fNext := consTrunc2D2V hv w v (linearMultistepStep M L dt u) tol
    (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv fNext i1 i2) =
        ∑ m : Fin k, (-M.alpha m.castSucc) *
          ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv (u m) i1 i2 ∧
      (∀ c : ℝ,
        (∀ m : Fin k, ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv (u m) i1 i2 = c) →
        ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv fNext i1 i2 = c) := by
  intro L fNext
  let Q : Tensor4D N1 N2 Nv Nv → Prop := fun g ↦
    (∀ i1 i2 j2, P1 (fun j1 ↦ g (idx4D i1 i2 j1 j2))) ∧
    (∀ i1 i2 j1, P2 (fun j2 ↦ g (idx4D i1 i2 j1 j2)))
  have hinv := linearMultistep_cons_2d2v_of_dom M hM.isNormalized hM.isConsistentOfOrder_zero
    (totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv) (fun g ↦ consTrunc2D2V hv w v g tol) L
    (fun _ ↦ (0 : ℝ)) Q
    (fun g ↦ by
      simp only [totalMass2DLM, LinearMap.coe_mk, AddHom.coe_mk,
        (consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v g tol).1])
    (fun g hg ↦ by
      change totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv (-_) = 0
      rw [map_neg]; simp only [totalMass2DLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [(vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        hD1p hD1m hD2p hD2m (E1_fn g) (E2_fn g) hg.1 hg.2).1,
        sum_divX2D_eq_zero h1p h1n h2p h2n, neg_zero])
    dt u (fun m ↦ ⟨hu1 m, hu2 m⟩)
  refine ⟨?_, hinv.2 (fun _ _ ↦ rfl)⟩
  simpa only [totalMass2DLM, LinearMap.coe_mk, AddHom.coe_mk, smul_zero, mul_zero,
    Finset.sum_const_zero, add_zero, smul_eq_mul] using hinv.1

/-- Specialization of `prop_cons_2d2v_linearMultistep_periodic` to `sspML2`. -/
theorem prop_cons_2d2v_sspML2_periodic {N1 N2 Nv : ℕ} [NeZero N1] [NeZero N2]
    {hx1 hx2 hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (h1p : IsFinPeriodicFluxDiffOp (Dx1_pos : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h1n : IsFinPeriodicFluxDiffOp (Dx1_neg : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h2p : IsFinPeriodicFluxDiffOp (Dx2_pos : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    (h2n : IsFinPeriodicFluxDiffOp (Dx2_neg : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1_fn E2_fn : Tensor4D N1 N2 Nv Nv → Fin N1 → Fin N2 → ℝ) (dt tol : ℝ)
    (u : Fin 3 → Tensor4D N1 N2 Nv Nv)
    (hu1 : ∀ m : Fin 3, ∀ i1 i2 j2, P1 (fun j1 ↦ u m (idx4D i1 i2 j1 j2)))
    (hu2 : ∀ m : Fin 3, ∀ i1 i2 j1, P2 (fun j2 ↦ u m (idx4D i1 i2 j1 j2))) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g)
    let fNext := consTrunc2D2V hv w v (linearMultistepStep sspML2 L dt u) tol
    (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv fNext i1 i2) =
        (1 / 4 : ℝ) * (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv (u 0) i1 i2) +
        (3 / 4 : ℝ) * (∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv (u 2) i1 i2) ∧
      (∀ c : ℝ,
        (∀ m : Fin 3, ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv (u m) i1 i2 = c) →
        ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv fNext i1 i2 = c) := by
  intro L fNext
  obtain ⟨hm, hc⟩ := prop_cons_2d2v_linearMultistep_periodic sspML2_isSSP hhv hw hsum hv3 h1v hv2v
    Dx1_pos Dx1_neg Dx2_pos Dx2_neg h1p h1n h2p h2n hD1p hD1m hD2p hD2m E1_fn E2_fn dt tol u
    hu1 hu2
  have h0 : (0 : Fin 3).castSucc = 0 := rfl
  have h1 : (1 : Fin 3).castSucc = 1 := rfl
  have h2 : (2 : Fin 3).castSucc = 2 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2, sspML2_alpha_zero, sspML2_alpha_one, sspML2_alpha_two] at hm
  refine ⟨hm.trans ?_, hc⟩; ring

/-- **Proposition 4.3 (Stage-wise Shu–Osher Runge–Kutta 2D2V periodic mass conservation)** via
`shuOsherTruncStages_cons_linear_invariant`. -/
theorem prop_cons_2d2v_shuOsherTruncStages {N1 N2 Nv : ℕ} [NeZero N1] [NeZero N2]
    {hx1 hx2 hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx1_pos Dx1_neg : (Fin N1 → ℝ) →ₗ[ℝ] (Fin N1 → ℝ))
    (Dx2_pos Dx2_neg : (Fin N2 → ℝ) →ₗ[ℝ] (Fin N2 → ℝ))
    (h1p : IsFinPeriodicFluxDiffOp (Dx1_pos : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h1n : IsFinPeriodicFluxDiffOp (Dx1_neg : (Fin N1 → ℝ) → Fin N1 → ℝ) hx1)
    (h2p : IsFinPeriodicFluxDiffOp (Dx2_pos : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    (h2n : IsFinPeriodicFluxDiffOp (Dx2_neg : (Fin N2 → ℝ) → Fin N2 → ℝ) hx2)
    {Dv1_pos Dv1_neg Dv2_pos Dv2_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P1 P2 : (Fin Nv → ℝ) → Prop}
    (hD1p : HasVelSBP hv v Dv1_pos P1) (hD1m : HasVelSBP hv v Dv1_neg P1)
    (hD2p : HasVelSBP hv v Dv2_pos P2) (hD2m : HasVelSBP hv v Dv2_neg P2)
    (E1_fn E2_fn : Tensor4D N1 N2 Nv Nv → Fin N1 → Fin N2 → ℝ)
    {α β : ℕ → ℕ → ℝ} {s : ℕ} (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (dt tol : ℝ) (u₀ : Tensor4D N1 N2 Nv Nv)
    (hstages1 : ∀ k < s, ∀ i1 i2 j2, P1 (fun j1 ↦ shuOsherTruncStages α β
      (fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g))
      (fun g ↦ consTrunc2D2V hv w v g tol) dt u₀ k (idx4D i1 i2 j1 j2)))
    (hstages2 : ∀ k < s, ∀ i1 i2 j1, P2 (fun j2 ↦ shuOsherTruncStages α β
      (fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g))
      (fun g ↦ consTrunc2D2V hv w v g tol) dt u₀ k (idx4D i1 i2 j1 j2))) :
    let L := fun g ↦ -(vlasovOp2D2V Dx1_pos Dx1_neg Dx2_pos Dx2_neg
      Dv1_pos Dv1_neg Dv2_pos Dv2_neg v v (E1_fn g) (E2_fn g) g)
    let Tc := fun g ↦ consTrunc2D2V hv w v g tol
    ∀ m ≤ s, ∑ i1 : Fin N1, ∑ i2 : Fin N2,
        hx1 * hx2 * discRho2D hv hv (shuOsherTruncStages α β L Tc dt u₀ m) i1 i2 =
      ∑ i1 : Fin N1, ∑ i2 : Fin N2, hx1 * hx2 * discRho2D hv hv u₀ i1 i2 := by
  classical
  intro L Tc m hm
  let Q : Tensor4D N1 N2 Nv Nv → Prop := fun g ↦
    (∀ i1 i2 j2, P1 (fun j1 ↦ g (idx4D i1 i2 j1 j2))) ∧
    (∀ i1 i2 j1, P2 (fun j2 ↦ g (idx4D i1 i2 j1 j2)))
  let L' : Tensor4D N1 N2 Nv Nv → Tensor4D N1 N2 Nv Nv := fun g ↦ if Q g then L g else 0
  have hTc' : ∀ g, totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv (Tc g) =
      totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv g := fun g ↦ by
    simp only [totalMass2DLM, LinearMap.coe_mk, AddHom.coe_mk, Tc,
      (consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v g tol).1]
  have hL' : ∀ g, totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv (L' g) = 0 := fun g ↦ by
    dsimp only [L']; split_ifs with hg
    · change totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv (-_) = 0
      rw [map_neg]; simp only [totalMass2DLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [(vlasovOp2D2V_moments_eq Dx1_pos Dx1_neg Dx2_pos Dx2_neg
        hD1p hD1m hD2p hD2m (E1_fn g) (E2_fn g) hg.1 hg.2).1,
        sum_divX2D_eq_zero h1p h1n h2p h2n, neg_zero]
    · exact map_zero (totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv)
  have heq : ∀ k ≤ s,
      shuOsherTruncStages α β L' Tc dt u₀ k = shuOsherTruncStages α β L Tc dt u₀ k := by
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih => cases k with
      | zero => simp
      | succ n =>
        rw [shuOsherTruncStages_succ, shuOsherTruncStages_succ]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_lt : j.1 < s := lt_of_lt_of_le j.isLt hk
        rw [ih j.1 j.isLt hj_lt.le]
        dsimp only [L']
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hstages1 j.1 hj_lt, hstages2 j.1 hj_lt⟩).elim]
  have hinv := shuOsherTruncStages_cons_linear_invariant
    (totalMass2DLM N1 N2 Nv Nv hx1 hx2 hv hv) (β := β) L' Tc hL' hTc' hα_sum dt u₀ m hm
  rw [heq m hm] at hinv; exact hinv

end Prop43Conservation2D2V

end Papers.arxiv_2201_10397
