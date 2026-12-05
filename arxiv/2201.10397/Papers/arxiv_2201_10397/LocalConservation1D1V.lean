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

public import Papers.arxiv_2201_10397.ConservativeTrunc1D1V
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.FluxAndTimeSBP
public import Papers.arxiv_2201_10397.VelocitySBP
public import Papers.arxiv_2201_10397.VlasovOp1D

/-!
# Local Mass and Momentum Conservation (1D1V)

Formalizes local and periodic global conservation (`\label{prop: cons}`, `\label{rem:35}`) for
the 1D1V conservative low-rank scheme under forward Euler, `IsSSP` linear multistep (`sspML2`),
stage-wise truncated Shu–Osher Runge–Kutta schemes, and `P₁`/`P₂` truncation variants. Source
correspondence: `algorithm.tex` (§3.3). Source Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

section FluxSplitMomentsAndConservation

private def discRhoLM (ιx : Type*) {Nv : ℕ} (hv : ℝ) : Matrix ιx (Fin Nv) ℝ →ₗ[ℝ] (ιx → ℝ) where
  toFun := discRho hv
  map_add' := discRho_add hv
  map_smul' c g := funext fun i ↦ by
    simp only [discRho_apply, Pi.smul_apply, smul_eq_mul]; exact discInner_smul_left hv c (g i) 1
private lemma discRhoLM_apply (ιx : Type*) {Nv : ℕ} (hv : ℝ) (g : Matrix ιx (Fin Nv) ℝ) :
    discRhoLM ιx hv g = discRho hv g := rfl
private lemma discRho_neg {ιx : Type*} {Nv : ℕ} (hv : ℝ) (g : Matrix ιx (Fin Nv) ℝ) :
    discRho hv (-g) = -discRho hv g := (discRhoLM ιx hv).map_neg g

private def discJLM (ιx : Type*) {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ) :
    Matrix ιx (Fin Nv) ℝ →ₗ[ℝ] (ιx → ℝ) where
  toFun := discJ hv v
  map_add' := discJ_add hv v
  map_smul' c g := funext fun i ↦ by
    simp only [discJ_apply, Pi.smul_apply, smul_eq_mul]; exact discInner_smul_left hv c (g i) v
private lemma discJLM_apply (ιx : Type*) {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (g : Matrix ιx (Fin Nv) ℝ) : discJLM ιx hv v g = discJ hv v g := rfl
private lemma discJ_neg {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (g : Matrix ιx (Fin Nv) ℝ) : discJ hv v (-g) = -discJ hv v g := (discJLM ιx hv v).map_neg g

private def totalMassLM (Nx Nv : ℕ) [NeZero Nx] (hx hv : ℝ) :
    Matrix (ZMod Nx) (Fin Nv) ℝ →ₗ[ℝ] ℝ where
  toFun g := ∑ i : ZMod Nx, hx * discRho hv g i
  map_add' g₁ g₂ := by simp_rw [discRho_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp_rw [← discRhoLM_apply (ZMod Nx) hv (c • g), map_smul, discRhoLM_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma totalMassLM_apply {Nx Nv : ℕ} [NeZero Nx] (hx hv : ℝ)
    (g : Matrix (ZMod Nx) (Fin Nv) ℝ) :
    totalMassLM Nx Nv hx hv g = ∑ i : ZMod Nx, hx * discRho hv g i := rfl

private lemma forwardEuler_moments {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v : Fin Nv → ℝ}
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) (dt : ℝ) :
    let fStar := forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f
    discRho hv fStar = discRho hv f - dt • (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) ∧
      discJ hv v fStar = discJ hv v f -
        dt • (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
          fun i ↦ discRho hv f i * E i) := by
  obtain ⟨hro, hJo⟩ := vlasovOp1D_moments_eq Dx_pos Dx_neg hDp hDm E hf
  refine ⟨?_, ?_⟩
  · rw [← discRhoLM_apply ιx hv, forwardEulerStep_apply, map_add, map_smul, map_neg]
    simp only [discRhoLM_apply, hro, smul_neg, ← sub_eq_add_neg]
  · rw [← discJLM_apply ιx hv v, forwardEulerStep_apply, map_add, map_smul, map_neg]
    simp only [discJLM_apply, hJo, smul_neg, ← sub_eq_add_neg]

private lemma linearMultistep_cons_of_dom {ιx F : Type*} [AddCommGroup F] [Module ℝ F]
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
  have huL : ∀ j : Fin k, L' (u j) = L (u j) :=
    fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hu j) h
  have huG : ∀ j : Fin k, G' (u j) = G (u j) :=
    fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hu j) h
  have hstep : ∑ j : Fin k, (-M.alpha j.castSucc) • u j +
      dt • ∑ j : Fin k, M.beta j.castSucc • L' (u j) = linearMultistepStep M L dt u := by
    rw [linearMultistepStep_apply]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [huL j]
  rw [hstep] at hinv
  have hbal : I (Tc (linearMultistepStep M L dt u)) =
      ∑ j : Fin k, (-M.alpha j.castSucc) • I (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc • G (u j) := by
    refine hinv.1.trans ?_; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [huG j]
  refine ⟨hbal, fun hG0 c hc ↦ hinv.2 (funext fun g ↦ ?_) c hc⟩
  dsimp only [G', Pi.zero_apply]; split_ifs with hg; exacts [hG0 g hg, rfl]

private lemma linearMultistep_cons_rho {ιx : Type*} {Nv k : ℕ}
    (M : LinearMultistep k) (hnorm : M.IsNormalized) (hcons0 : M.IsConsistentOfOrder 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {hv : ℝ} {v : Fin Nv → ℝ} {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P)
    (hDm : HasVelSBP hv v Dv_neg P) (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ)
    (Tc : Matrix ιx (Fin Nv) ℝ → Matrix ιx (Fin Nv) ℝ)
    (hTc : ∀ g, discRho hv (Tc g) = discRho hv g) (dt : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    discRho hv (Tc (linearMultistepStep M L dt u)) =
      ∑ j : Fin k, (-M.alpha j.castSucc) • discRho hv (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc •
          (-(Dx_pos (discJPos hv v (u j)) + Dx_neg (discJNeg hv v (u j)))) :=
  (linearMultistep_cons_of_dom M hnorm hcons0 (discRhoLM ιx hv) Tc
    (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g))
    (fun g ↦ -(Dx_pos (discJPos hv v g) + Dx_neg (discJNeg hv v g))) P hTc (fun g hg ↦ by
      rw [discRhoLM_apply, discRho_neg]
      exact congrArg Neg.neg (vlasovOp1D_moments_eq Dx_pos Dx_neg hDp hDm (E_fn g) hg).1)
    dt u hu).1

private lemma linearMultistep_cons_J {ιx : Type*} {Nv k : ℕ}
    (M : LinearMultistep k) (hnorm : M.IsNormalized) (hcons0 : M.IsConsistentOfOrder 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {hv : ℝ} {v : Fin Nv → ℝ} {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P)
    (hDm : HasVelSBP hv v Dv_neg P) (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ)
    (Tc : Matrix ιx (Fin Nv) ℝ → Matrix ιx (Fin Nv) ℝ)
    (hTc : ∀ g, discJ hv v (Tc g) = discJ hv v g) (dt : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    discJ hv v (Tc (linearMultistepStep M L dt u)) =
      ∑ j : Fin k, (-M.alpha j.castSucc) • discJ hv v (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc •
          (-(Dx_pos (discSigmaPos hv v (u j)) + Dx_neg (discSigmaNeg hv v (u j)) -
            fun i ↦ discRho hv (u j) i * E_fn (u j) i)) :=
  (linearMultistep_cons_of_dom M hnorm hcons0 (discJLM ιx hv v) Tc
    (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g))
    (fun g ↦ -(Dx_pos (discSigmaPos hv v g) + Dx_neg (discSigmaNeg hv v g) -
      fun i ↦ discRho hv g i * E_fn g i)) P hTc (fun g hg ↦ by
      rw [discJLM_apply, discJ_neg]
      exact congrArg Neg.neg (vlasovOp1D_moments_eq Dx_pos Dx_neg hDp hDm (E_fn g) hg).2)
    dt u hu).1

private lemma linearMultistep_cons_totalMass {Nx Nv k : ℕ} [NeZero Nx]
    (M : LinearMultistep k) (hnorm : M.IsNormalized) (hcons0 : M.IsConsistentOfOrder 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {hx hv : ℝ} {v : Fin Nv → ℝ}
    {P : (Fin Nv → ℝ) → Prop} (hpos : IsPeriodicFluxDiffOp Dx_pos hx)
    (hneg : IsPeriodicFluxDiffOp Dx_neg hx) (hDp : HasVelSBP hv v Dv_pos P)
    (hDm : HasVelSBP hv v Dv_neg P) (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ)
    (Tc : Matrix (ZMod Nx) (Fin Nv) ℝ → Matrix (ZMod Nx) (Fin Nv) ℝ)
    (hTc : ∀ g, discRho hv (Tc g) = discRho hv g) (dt : ℝ)
    (u : Fin k → Matrix (ZMod Nx) (Fin Nv) ℝ) (hu : ∀ j : Fin k, ∀ i : ZMod Nx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := Tc (linearMultistepStep M L dt u)
    (∑ i : ZMod Nx, hx * discRho hv fNext i) =
        ∑ j : Fin k, (-M.alpha j.castSucc) * ∑ i : ZMod Nx, hx * discRho hv (u j) i ∧
      (∀ c : ℝ, (∀ j : Fin k, ∑ i : ZMod Nx, hx * discRho hv (u j) i = c) →
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) := by
  have hinv := linearMultistep_cons_of_dom M hnorm hcons0 (totalMassLM Nx Nv hx hv) Tc
    (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)) (fun _ ↦ (0 : ℝ)) P
    (fun g ↦ by simp only [totalMassLM_apply, hTc])
    (fun g hg ↦ by
      rw [totalMassLM_apply, discRho_neg,
        (vlasovOp1D_moments_eq Dx_pos Dx_neg hDp hDm (E_fn g) hg).1]
      simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sum_splitJ_eq_zero hpos hneg g,
        neg_zero])
    dt u hu
  refine ⟨?_, hinv.2 (fun _ _ ↦ rfl)⟩
  simpa only [totalMassLM_apply, smul_zero, mul_zero, Finset.sum_const_zero, add_zero,
    smul_eq_mul] using hinv.1

/-- **Forward Euler local mass and momentum conservation (`\label{prop: cons}`)**:
forward Euler followed by `consTrunc1D` preserves exact local `(discRho, discJ)` balance and
`discKappa`. -/
theorem prop_cons_forwardEuler {ιx : Type*} [Fintype ιx] {Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) (dt tol : ℝ) :
    let fStar := forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f
    let fNext := consTrunc1D hv w v fStar tol
    discRho hv fStar = discRho hv f - dt • (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) ∧
    discJ hv v fStar = discJ hv v f -
      dt • (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
        fun i ↦ discRho hv f i * E i) ∧
    discRho hv fNext = discRho hv fStar ∧ discJ hv v fNext = discJ hv v fStar ∧
    discKappa hv v fNext = discKappa hv v fStar ∧
    discRho hv fNext = discRho hv f - dt • (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) ∧
    discJ hv v fNext = discJ hv v f -
      dt • (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
        fun i ↦ discRho hv f i * E i) := by
  intro fStar fNext
  obtain ⟨hr0, hj0⟩ := forwardEuler_moments Dx_pos Dx_neg hDp hDm E hf dt
  obtain ⟨hc1, hc2, hc3⟩ := prop_conservation hhv hw hsum hv3 h1v hv2v fStar tol
  exact ⟨hr0, hj0, hc1, hc2, hc3, hc1.trans hr0, hc2.trans hj0⟩

/-- Equal-operator specialization (`\label{eq:rhofd2}`, `\label{eq:Jfd2}`) of
`prop_cons_forwardEuler`. -/
theorem prop_cons_forwardEuler_eq_op {ιx : Type*} [Fintype ιx] {Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) (dt tol : ℝ) :
    let fStar := forwardEulerStep (fun g ↦ -(vlasovOp1D Dx Dx Dv_pos Dv_neg v E g)) dt f
    let fNext := consTrunc1D hv w v fStar tol
    discRho hv fStar = discRho hv f - dt • Dx (discJ hv v f) ∧
    discJ hv v fStar = discJ hv v f -
      dt • (Dx (discSigma hv v f) - fun i ↦ discRho hv f i * E i) ∧
    discRho hv fNext = discRho hv f - dt • Dx (discJ hv v f) ∧
    discJ hv v fNext = discJ hv v f -
      dt • (Dx (discSigma hv v f) - fun i ↦ discRho hv f i * E i) := by
  intro fStar fNext
  obtain ⟨hr1, hj1, _, _, _, hr2, hj2⟩ :=
    prop_cons_forwardEuler hhv hw hsum hv3 h1v hv2v Dx Dx hDp hDm E hf dt tol
  rw [← map_add, discJPos_add_discJNeg] at hr1 hr2
  rw [← map_add, discSigmaPos_add_discSigmaNeg] at hj1 hj2; exact ⟨hr1, hj1, hr2, hj2⟩

/-- **Periodic forward Euler global mass conservation and momentum balance** on `ZMod Nx`. -/
theorem prop_cons_forwardEuler_periodic {Nx Nv : ℕ} [NeZero Nx] {hx hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P) (E : ZMod Nx → ℝ)
    {f : Matrix (ZMod Nx) (Fin Nv) ℝ} (hf : ∀ i : ZMod Nx, P (f i)) (dt tol : ℝ) :
    let fNext := consTrunc1D hv w v
      (forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f) tol
    (∑ i : ZMod Nx, hx * discRho hv fNext i) = ∑ i : ZMod Nx, hx * discRho hv f i ∧
    (∑ i : ZMod Nx, hx * discJ hv v fNext i) =
      (∑ i : ZMod Nx, hx * discJ hv v f i) + ∑ i : ZMod Nx, dt * hx * discRho hv f i * E i := by
  intro fNext
  obtain ⟨_, _, _, _, _, hr, hj⟩ :=
    prop_cons_forwardEuler hhv hw hsum hv3 h1v hv2v Dx_pos Dx_neg hDp hDm E hf dt tol
  refine ⟨?_, ?_⟩
  · have hJ0 : ∑ i : ZMod Nx, dt * (hx * (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) i) =
        0 := by rw [← Finset.mul_sum, sum_splitJ_eq_zero hpos hneg f, mul_zero]
    rw [hr]; simp_rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      show ∀ i, hx * (dt * (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) i) =
        dt * (hx * (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) i) from fun _ ↦ by ring,
      hJ0, sub_zero]
  · have hS0 : ∑ i : ZMod Nx,
        dt * (hx * (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f)) i) = 0 := by
      rw [← Finset.mul_sum, sum_splitSigma_eq_zero hpos hneg f, mul_zero]
    rw [hj]
    have hterm : ∀ i : ZMod Nx, hx * (discJ hv v f -
          dt • (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
            fun k ↦ discRho hv f k * E k)) i =
        hx * discJ hv v f i -
          dt * (hx * (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f)) i) +
          dt * hx * discRho hv f i * E i := fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS0, sub_zero]

/-- **General SSP linear multistep local conservation (`\label{prop: cons}`)**:
`linearMultistepStep` followed by `consTrunc1D` preserves exact local mass and momentum
flux-difference balance. -/
theorem prop_cons_linearMultistep {ιx : Type*} [Fintype ιx] {Nv k : ℕ} {M : LinearMultistep k}
    (hM : IsSSP M) {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ) (dt tol : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1D hv w v (linearMultistepStep M L dt u) tol
    discRho hv fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discRho hv (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc •
            (-(Dx_pos (discJPos hv v (u j)) + Dx_neg (discJNeg hv v (u j)))) ∧
      discJ hv v fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discJ hv v (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc •
            (-(Dx_pos (discSigmaPos hv v (u j)) + Dx_neg (discSigmaNeg hv v (u j)) -
              fun i ↦ discRho hv (u j) i * E_fn (u j) i)) :=
  ⟨linearMultistep_cons_rho M hM.isNormalized hM.isConsistentOfOrder_zero Dx_pos Dx_neg hDp hDm E_fn
      (fun g ↦ consTrunc1D hv w v g tol)
      (fun g ↦ (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).1) dt u hu,
    linearMultistep_cons_J M hM.isNormalized hM.isConsistentOfOrder_zero Dx_pos Dx_neg hDp hDm E_fn
      (fun g ↦ consTrunc1D hv w v g tol)
      (fun g ↦ (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).2.1) dt u hu⟩

/-- Equal-operator specialization (`Dx_pos = Dx_neg = Dx`) of `prop_cons_linearMultistep`. -/
theorem prop_cons_linearMultistep_eq_op {ιx : Type*} [Fintype ιx] {Nv k : ℕ}
    {M : LinearMultistep k} (hM : IsSSP M) {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ) (dt tol : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx Dx Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1D hv w v (linearMultistepStep M L dt u) tol
    discRho hv fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discRho hv (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc • (-(Dx (discJ hv v (u j)))) ∧
      discJ hv v fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discJ hv v (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc •
            (-(Dx (discSigma hv v (u j)) - fun i ↦ discRho hv (u j) i * E_fn (u j) i)) := by
  intro L fNext
  obtain ⟨hr, hj⟩ :=
    prop_cons_linearMultistep hM hhv hw hsum hv3 h1v hv2v Dx Dx hDp hDm E_fn dt tol u hu
  refine ⟨hr.trans ?_, hj.trans ?_⟩ <;> congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [← map_add, discJPos_add_discJNeg]
  · rw [← map_add, discSigmaPos_add_discSigmaNeg]

/-- **Periodic SSP linear multistep global mass conservation and momentum balance** on `ZMod Nx`. -/
theorem prop_cons_linearMultistep_periodic {Nx Nv k : ℕ} [NeZero Nx] {M : LinearMultistep k}
    (hM : IsSSP M) {hx hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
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
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) ∧
      (∑ i : ZMod Nx, hx * discJ hv v fNext i) =
        (∑ j : Fin k, (-M.alpha j.castSucc) * ∑ i : ZMod Nx, hx * discJ hv v (u j) i) +
          dt * ∑ j : Fin k, M.beta j.castSucc *
            ∑ i : ZMod Nx, hx * discRho hv (u j) i * E_fn (u j) i := by
  intro L fNext
  obtain ⟨hmass, hconst⟩ := linearMultistep_cons_totalMass M hM.isNormalized
    hM.isConsistentOfOrder_zero Dx_pos Dx_neg hpos hneg hDp hDm E_fn
    (fun g ↦ consTrunc1D hv w v g tol)
    (fun g ↦ (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).1) dt u hu
  have hj := (prop_cons_linearMultistep hM hhv hw hsum hv3 h1v hv2v Dx_pos Dx_neg hDp hDm E_fn dt
    tol u hu).2
  refine ⟨hmass, hconst, ?_⟩; rw [hj]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
    smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : ∀ i : ZMod Nx, hx * (dt * (M.beta j.castSucc *
          -((Dx_pos (discSigmaPos hv v (u j)) i + Dx_neg (discSigmaNeg hv v (u j)) i) -
            discRho hv (u j) i * E_fn (u j) i))) =
        -(dt * M.beta j.castSucc) * (hx * (Dx_pos (discSigmaPos hv v (u j)) +
          Dx_neg (discSigmaNeg hv v (u j))) i) +
          dt * (M.beta j.castSucc * (hx * discRho hv (u j) i * E_fn (u j) i)) := fun i ↦ by
      simp only [Pi.add_apply]; ring
    have h1 : (∑ i : ZMod Nx, -(dt * M.beta j.castSucc) * (hx *
        (Dx_pos (discSigmaPos hv v (u j)) + Dx_neg (discSigmaNeg hv v (u j))) i)) = 0 := by
      rw [← Finset.mul_sum, sum_splitSigma_eq_zero hpos hneg (u j), mul_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, h1, zero_add]

/-- Specialization of `prop_cons_linearMultistep` to the 2nd-order 3-step SSP method `sspML2`. -/
theorem prop_cons_sspML2 {ιx : Type*} [Fintype ιx] {Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ) (dt tol : ℝ) (u : Fin 3 → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin 3, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1D hv w v (linearMultistepStep sspML2 L dt u) tol
    discRho hv fNext = (1 / 4 : ℝ) • discRho hv (u 0) + (3 / 4 : ℝ) • discRho hv (u 2) -
        ((3 / 2 : ℝ) * dt) • (Dx_pos (discJPos hv v (u 2)) + Dx_neg (discJNeg hv v (u 2))) ∧
      discJ hv v fNext = (1 / 4 : ℝ) • discJ hv v (u 0) + (3 / 4 : ℝ) • discJ hv v (u 2) -
        ((3 / 2 : ℝ) * dt) •
          (Dx_pos (discSigmaPos hv v (u 2)) + Dx_neg (discSigmaNeg hv v (u 2)) -
            fun i ↦ discRho hv (u 2) i * E_fn (u 2) i) := by
  intro L fNext
  obtain ⟨hr, hj⟩ := prop_cons_linearMultistep sspML2_isSSP hhv hw hsum hv3 h1v hv2v Dx_pos Dx_neg
    hDp hDm E_fn dt tol u hu
  have h0 : (0 : Fin 3).castSucc = 0 := rfl
  have h1 : (1 : Fin 3).castSucc = 1 := rfl
  have h2 : (2 : Fin 3).castSucc = 2 := rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2, sspML2_alpha_zero, sspML2_alpha_one,
    sspML2_alpha_two, sspML2_beta_zero, sspML2_beta_one, sspML2_beta_two] at hr hj
  refine ⟨hr.trans ?_, hj.trans ?_⟩ <;> · ext i; simp; ring

/-- Periodic total mass conservation for `sspML2` combined with `consTrunc1D`. -/
theorem prop_cons_sspML2_periodic {Nx Nv : ℕ} [NeZero Nx] {hx hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) (dt tol : ℝ)
    (u : Fin 3 → Matrix (ZMod Nx) (Fin Nv) ℝ) (hu : ∀ j : Fin 3, ∀ i : ZMod Nx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1D hv w v (linearMultistepStep sspML2 L dt u) tol
    (∑ i : ZMod Nx, hx * discRho hv fNext i) =
        (1 / 4 : ℝ) * (∑ i : ZMod Nx, hx * discRho hv (u 0) i) +
          (3 / 4 : ℝ) * (∑ i : ZMod Nx, hx * discRho hv (u 2) i) ∧
      (∀ c : ℝ, (∀ j : Fin 3, ∑ i : ZMod Nx, hx * discRho hv (u j) i = c) →
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) := by
  intro L fNext
  obtain ⟨hm, hc, _⟩ := prop_cons_linearMultistep_periodic sspML2_isSSP hhv hw hsum hv3 h1v hv2v
    Dx_pos Dx_neg hpos hneg hDp hDm E_fn dt tol u hu
  have h0 : (0 : Fin 3).castSucc = 0 := rfl
  have h1 : (1 : Fin 3).castSucc = 1 := rfl
  have h2 : (2 : Fin 3).castSucc = 2 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2, sspML2_alpha_zero, sspML2_alpha_one,
    sspML2_alpha_two] at hm
  refine ⟨hm.trans ?_, hc⟩; ring

/-- **Stage-wise Shu–Osher Runge–Kutta periodic mass conservation** via
`shuOsherTruncStages_cons_linear_invariant` when intermediate stages `k < s` satisfy `P`. -/
theorem prop_cons_shuOsherTruncStages {Nx Nv : ℕ} [NeZero Nx] {hx hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) {α β : ℕ → ℕ → ℝ} {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) (dt tol : ℝ)
    (u₀ : Matrix (ZMod Nx) (Fin Nv) ℝ)
    (hstages : ∀ k < s, ∀ i : ZMod Nx, P (shuOsherTruncStages α β
      (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g))
      (fun g ↦ consTrunc1D hv w v g tol) dt u₀ k i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let Tc := fun g ↦ consTrunc1D hv w v g tol
    ∀ m ≤ s, ∑ i : ZMod Nx, hx * discRho hv (shuOsherTruncStages α β L Tc dt u₀ m) i =
      ∑ i : ZMod Nx, hx * discRho hv u₀ i := by
  classical
  intro L Tc m hm
  let L' : Matrix (ZMod Nx) (Fin Nv) ℝ → Matrix (ZMod Nx) (Fin Nv) ℝ :=
    fun g ↦ if ∀ i : ZMod Nx, P (g i) then L g else 0
  have hTc' : ∀ g, totalMassLM Nx Nv hx hv (Tc g) = totalMassLM Nx Nv hx hv g := fun g ↦ by
    dsimp only [Tc]
    simp only [totalMassLM_apply, (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).1]
  have hL' : ∀ g, totalMassLM Nx Nv hx hv (L' g) = 0 := fun g ↦ by
    dsimp only [L']; split_ifs with hg
    · rw [totalMassLM_apply, discRho_neg,
        (vlasovOp1D_moments_eq Dx_pos Dx_neg hDp hDm (E_fn g) hg).1]
      simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sum_splitJ_eq_zero hpos hneg g,
        neg_zero]
    · exact map_zero (totalMassLM Nx Nv hx hv)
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
        dsimp only [L']; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hstages j.1 hj_lt) h]
  have hinv := shuOsherTruncStages_cons_linear_invariant (totalMassLM Nx Nv hx hv) (β := β) L' Tc
    hL' hTc' hα_sum dt u₀ m hm
  rw [heq m hm, totalMassLM_apply, totalMassLM_apply] at hinv; exact hinv

/-- Unconditional stage-wise `shuOsherTruncStages` periodic mass conservation when `Dv_pos` and
`Dv_neg` annihilate discrete velocity mass (`∀ u, hv * (D u ⬝ᵥ 1) = 0`). -/
theorem prop_cons_shuOsherTruncStages_of_velMassZero {Nx Nv : ℕ} [NeZero Nx] {hx hv : ℝ}
    {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    (hDp : ∀ u : Fin Nv → ℝ, hv * dotProduct (Dv_pos u) 1 = 0)
    (hDm : ∀ u : Fin Nv → ℝ, hv * dotProduct (Dv_neg u) 1 = 0)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) {α β : ℕ → ℕ → ℝ} {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) (dt tol : ℝ)
    (u₀ : Matrix (ZMod Nx) (Fin Nv) ℝ) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let Tc := fun g ↦ consTrunc1D hv w v g tol
    ∀ m ≤ s, ∑ i : ZMod Nx, hx * discRho hv (shuOsherTruncStages α β L Tc dt u₀ m) i =
      ∑ i : ZMod Nx, hx * discRho hv u₀ i := by
  intro L Tc m hm
  have hTc' : ∀ g, totalMassLM Nx Nv hx hv (Tc g) = totalMassLM Nx Nv hx hv g := fun g ↦ by
    dsimp only [Tc]
    simp only [totalMassLM_apply, (prop_conservation hhv hw hsum hv3 h1v hv2v g tol).1]
  have hL' : ∀ g, totalMassLM Nx Nv hx hv (L g) = 0 := fun g ↦ by
    rw [totalMassLM_apply, discRho_neg, vlasovOp1D_discRho_eq v Dx_pos Dx_neg (P := fun _ ↦ True)
      (fun u _ ↦ hDp u) (fun u _ ↦ hDm u) (E_fn g) (fun _ ↦ trivial)]
    simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sum_splitJ_eq_zero hpos hneg g,
      neg_zero]
  exact shuOsherTruncStages_cons_linear_invariant (totalMassLM Nx Nv hx hv) L Tc hL' hTc'
    hα_sum dt u₀ m hm

/-- **Forward Euler `P₁` mass conservation (`\label{rem:35}`)**: replacing `P₃` by `discProjP1`
still preserves local discrete mass density identically. -/
theorem prop_cons_P1_forwardEuler {ιx : Type*} [Fintype ιx] {Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hw : ∀ j, 0 < w j) (h11 : discWeightedInner hv w 1 1 ≠ 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) (dt tol : ℝ) :
    let fStar := forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f
    let fNext := consTrunc1DBy (discProjP1 hv w) w fStar tol
    discRho hv fNext = discRho hv f - dt • (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) :=
  (consTrunc1DBy_P1_discRho hw h11 _ tol).trans
    (forwardEuler_moments Dx_pos Dx_neg hDp hDm E hf dt).1

/-- **SSP linear multistep `P₁` local mass conservation (`\label{rem:35}`)**: `consTrunc1DBy
(discProjP1 hv w)` preserves local discrete mass balance for any `IsSSP` multistep method. -/
theorem prop_cons_P1_linearMultistep {ιx : Type*} [Fintype ιx] {Nv k : ℕ} {M : LinearMultistep k}
    (hM : IsSSP M) {hv : ℝ} {w v : Fin Nv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ) (dt tol : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1DBy (discProjP1 hv w) w (linearMultistepStep M L dt u) tol
    discRho hv fNext =
      ∑ j : Fin k, (-M.alpha j.castSucc) • discRho hv (u j) +
        dt • ∑ j : Fin k, M.beta j.castSucc •
          (-(Dx_pos (discJPos hv v (u j)) + Dx_neg (discJNeg hv v (u j)))) :=
  linearMultistep_cons_rho M hM.isNormalized hM.isConsistentOfOrder_zero
    Dx_pos Dx_neg hDp hDm E_fn (fun g ↦ consTrunc1DBy (discProjP1 hv w) w g tol)
    (fun g ↦ consTrunc1DBy_P1_discRho hw h11 g tol) dt u hu

/-- **Periodic SSP linear multistep `P₁` global mass conservation (`\label{rem:35}`)**: on
`ZMod Nx`, `consTrunc1DBy (discProjP1 hv w)` conserves total periodic mass identically. -/
theorem prop_cons_P1_linearMultistep_periodic {Nx Nv k : ℕ} [NeZero Nx] {M : LinearMultistep k}
    (hM : IsSSP M) {hx hv : ℝ} {w v : Fin Nv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) (dt tol : ℝ)
    (u : Fin k → Matrix (ZMod Nx) (Fin Nv) ℝ) (hu : ∀ j : Fin k, ∀ i : ZMod Nx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1DBy (discProjP1 hv w) w (linearMultistepStep M L dt u) tol
    (∑ i : ZMod Nx, hx * discRho hv fNext i) =
        ∑ j : Fin k, (-M.alpha j.castSucc) * ∑ i : ZMod Nx, hx * discRho hv (u j) i ∧
      (∀ c : ℝ, (∀ j : Fin k, ∑ i : ZMod Nx, hx * discRho hv (u j) i = c) →
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) :=
  linearMultistep_cons_totalMass M hM.isNormalized hM.isConsistentOfOrder_zero
    Dx_pos Dx_neg hpos hneg hDp hDm E_fn (fun g ↦ consTrunc1DBy (discProjP1 hv w) w g tol)
    (fun g ↦ consTrunc1DBy_P1_discRho hw h11 g tol) dt u hu

/-- **Forward Euler `P₂` local mass and momentum conservation (`\label{rem:35}`)**: replacing `P₃`
by `discProjP2` preserves both local discrete mass and momentum densities. -/
theorem prop_cons_P2_forwardEuler {ιx : Type*} [Fintype ιx] {Nv : ℕ} {hv : ℝ} {w v : Fin Nv → ℝ}
    (hw : ∀ j, 0 < w j) (h11 : discWeightedInner hv w 1 1 ≠ 0)
    (hv22 : discWeightedInner hv w v v ≠ 0) (h1v : discWeightedInner hv w 1 v = 0)
    (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ)) {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)}
    {P : (Fin Nv → ℝ) → Prop} (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E : ιx → ℝ) {f : Matrix ιx (Fin Nv) ℝ} (hf : ∀ i : ιx, P (f i)) (dt tol : ℝ) :
    let fStar := forwardEulerStep (fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v E g)) dt f
    let fNext := consTrunc1DBy (discProjP2 hv w v) w fStar tol
    discRho hv fNext = discRho hv f - dt • (Dx_pos (discJPos hv v f) + Dx_neg (discJNeg hv v f)) ∧
      discJ hv v fNext = discJ hv v f -
        dt • (Dx_pos (discSigmaPos hv v f) + Dx_neg (discSigmaNeg hv v f) -
          fun i ↦ discRho hv f i * E i) := by
  intro fStar fNext
  obtain ⟨hr, hj⟩ := consTrunc1DBy_P2_moments hw h11 hv22 h1v fStar tol
  obtain ⟨hr0, hj0⟩ := forwardEuler_moments Dx_pos Dx_neg hDp hDm E hf dt
  exact ⟨hr.trans hr0, hj.trans hj0⟩

/-- **SSP linear multistep `P₂` local mass and momentum conservation (`\label{rem:35}`)**:
`consTrunc1DBy (discProjP2 hv w v)` preserves local mass and momentum balance for `IsSSP`
multistep methods. -/
theorem prop_cons_P2_linearMultistep {ιx : Type*} [Fintype ιx] {Nv k : ℕ} {M : LinearMultistep k}
    (hM : IsSSP M) {hv : ℝ} {w v : Fin Nv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (Dx_pos Dx_neg : (ιx → ℝ) →ₗ[ℝ] (ιx → ℝ))
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix ιx (Fin Nv) ℝ → ιx → ℝ) (dt tol : ℝ) (u : Fin k → Matrix ιx (Fin Nv) ℝ)
    (hu : ∀ j : Fin k, ∀ i : ιx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1DBy (discProjP2 hv w v) w (linearMultistepStep M L dt u) tol
    discRho hv fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discRho hv (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc •
            (-(Dx_pos (discJPos hv v (u j)) + Dx_neg (discJNeg hv v (u j)))) ∧
      discJ hv v fNext =
        ∑ j : Fin k, (-M.alpha j.castSucc) • discJ hv v (u j) +
          dt • ∑ j : Fin k, M.beta j.castSucc •
            (-(Dx_pos (discSigmaPos hv v (u j)) + Dx_neg (discSigmaNeg hv v (u j)) -
              fun i ↦ discRho hv (u j) i * E_fn (u j) i)) :=
  ⟨linearMultistep_cons_rho M hM.isNormalized hM.isConsistentOfOrder_zero
      Dx_pos Dx_neg hDp hDm E_fn (fun g ↦ consTrunc1DBy (discProjP2 hv w v) w g tol)
      (fun g ↦ (consTrunc1DBy_P2_moments hw h11 hv22 h1v g tol).1) dt u hu,
    linearMultistep_cons_J M hM.isNormalized hM.isConsistentOfOrder_zero
      Dx_pos Dx_neg hDp hDm E_fn (fun g ↦ consTrunc1DBy (discProjP2 hv w v) w g tol)
      (fun g ↦ (consTrunc1DBy_P2_moments hw h11 hv22 h1v g tol).2) dt u hu⟩

/-- **Periodic SSP linear multistep `P₂` global mass conservation (`\label{rem:35}`)**: on
`ZMod Nx`, `consTrunc1DBy (discProjP2 hv w v)` conserves total periodic mass identically. -/
theorem prop_cons_P2_linearMultistep_periodic {Nx Nv k : ℕ} [NeZero Nx] {M : LinearMultistep k}
    (hM : IsSSP M) {hx hv : ℝ} {w v : Fin Nv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0)
    (Dx_pos Dx_neg : (ZMod Nx → ℝ) →ₗ[ℝ] (ZMod Nx → ℝ))
    (hpos : IsPeriodicFluxDiffOp Dx_pos hx) (hneg : IsPeriodicFluxDiffOp Dx_neg hx)
    {Dv_pos Dv_neg : (Fin Nv → ℝ) →ₗ[ℝ] (Fin Nv → ℝ)} {P : (Fin Nv → ℝ) → Prop}
    (hDp : HasVelSBP hv v Dv_pos P) (hDm : HasVelSBP hv v Dv_neg P)
    (E_fn : Matrix (ZMod Nx) (Fin Nv) ℝ → ZMod Nx → ℝ) (dt tol : ℝ)
    (u : Fin k → Matrix (ZMod Nx) (Fin Nv) ℝ) (hu : ∀ j : Fin k, ∀ i : ZMod Nx, P (u j i)) :
    let L := fun g ↦ -(vlasovOp1D Dx_pos Dx_neg Dv_pos Dv_neg v (E_fn g) g)
    let fNext := consTrunc1DBy (discProjP2 hv w v) w (linearMultistepStep M L dt u) tol
    (∑ i : ZMod Nx, hx * discRho hv fNext i) =
        ∑ j : Fin k, (-M.alpha j.castSucc) * ∑ i : ZMod Nx, hx * discRho hv (u j) i ∧
      (∀ c : ℝ, (∀ j : Fin k, ∑ i : ZMod Nx, hx * discRho hv (u j) i = c) →
        ∑ i : ZMod Nx, hx * discRho hv fNext i = c) :=
  linearMultistep_cons_totalMass M hM.isNormalized hM.isConsistentOfOrder_zero
    Dx_pos Dx_neg hpos hneg hDp hDm E_fn (fun g ↦ consTrunc1DBy (discProjP2 hv w v) w g tol)
    (fun g ↦ (consTrunc1DBy_P2_moments hw h11 hv22 h1v g tol).1) dt u hu

end FluxSplitMomentsAndConservation

end Papers.arxiv_2201_10397
