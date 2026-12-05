module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09589.LagrangeNewton

/-!
# Reduced and Complementarity-Augmented Lagrange-Newton BD-Regularity

BD-regularity equivalence for the reduced KKT operator $T_{red}$ (Theorem 6.2), BD-regularity
for the complementarity-augmented KKT operator $T_C$ under nonnegativity constraints $x \ge 0$
(Theorem 6.3, lines 1448–1451), and a concrete two-dimensional joint non-vacuity witness from
`arXiv:2210.09589v1`:

1. **Theorem 6.2 (`RedBD`)**:
   for $\rho \neq 0$ and $y = e - (\gamma \circ x)/\rho$, the full KKT operator $T$ is
   BD-regular at $(x, y, \lambda, \mu, \gamma)$ if and only if the reduced operator $T_{red}$ is
   BD-regular at $(x, \lambda, \mu, \gamma)$. Consequently, any solution of $T_{red}(w) = 0$ with
   $\rho > 0$ and $f, g, h \in C^2$ satisfying `SP-LICQ` and `strong SP-SOSC` is BD-regular.
2. **Theorem 6.3 (`T_C`, Section 6, lines 1448–1451)**:
   for nonnegativity-constrained problems $x \ge 0$, any solution $z^*$ of $T_C(z) = 0$ with
   $\rho > 0$ and $f, g, h \in C^2$ satisfying `SP-LICQ` and `strong SP-SOSC` is a BD-regular
   point of $T_C$ for $\phi_g, \phi_{xy} \in \{\phi_m, \phi_{FB}\}$.
3. **Joint non-vacuity witness (`exists_spo_sosc_and_bdRegular_fin2`)**:
   explicit sparse nonlinear program on `EuclideanSpace ℝ (Fin 2)` where `HasSPLICQ`,
   `IsSStationaryWith`, `HasStrongSPSOSC`, strict local optimality of `(SPO)`, and BD-regularity
   of $T$, $T_{red}$, and $T_C$ all hold simultaneously.

## Main declarations

- `isBDRegular_kktOperatorT_iff_reduced`.
- `isBDRegular_reducedKKTOperator`.
- `isBDRegular_complKKTOperator`.
- `exists_spo_sosc_and_bdRegular_fin2`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex` Section 6:
- Theorem 6.2 (`RedBD`, lines 1341–1410): `isBDRegular_kktOperatorT_iff_reduced`,
  `isBDRegular_reducedKKTOperator`.
- Theorem 6.3 (lines 1448–1451): `isBDRegular_complKKTOperator`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_09589

/-! ### 1. Theorem 6.2 (`RedBD`): BD-Regularity Equivalence for `T` and `T_{red}` -/

private noncomputable def kktRedBlockCLM {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :=
  let yRed := allOnes n - ρ⁻¹ • hadamard gam x
  let dY (dx dgam : EuclideanSpace ℝ (Fin n)) := -ρ⁻¹ • (hadamard gam dx + hadamard x dgam)
  ({ toFun := fun w ↦
        let (dx, dlam, dmu, dgam) := w
        (gradLagrangianSPDerivCLM f g h x lam mu (dx, dlam, dmu) +
            hadamard gam (dY dx dgam) + hadamard yRed dgam,
         M (dx, dlam),
         fderiv ℝ h x dx,
         hadamard yRed dx + hadamard x (dY dx dgam))
     map_add' := fun w₁ w₂ ↦ by
       rcases w₁ with ⟨dx₁, dlam₁, dmu₁, dgam₁⟩
       rcases w₂ with ⟨dx₂, dlam₂, dmu₂, dgam₂⟩
       simp only [Prod.mk_add_mk]
       have hdY : dY (dx₁ + dx₂) (dgam₁ + dgam₂) = dY dx₁ dgam₁ + dY dx₂ dgam₂ := by
         simp only [dY, hadamard_add_right, smul_add]; abel
       have hA : (dx₁ + dx₂, dlam₁ + dlam₂, dmu₁ + dmu₂) =
           (dx₁, dlam₁, dmu₁) + (dx₂, dlam₂, dmu₂) := rfl
       have hB : (dx₁ + dx₂, dlam₁ + dlam₂) = (dx₁, dlam₁) + (dx₂, dlam₂) := rfl
       refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
       · simp only [hdY, hA, map_add, hadamard_add_right]; abel
       · simp only [hB, map_add]
       · simp only [map_add]
       · simp only [hdY, hadamard_add_right]; abel
     map_smul' := fun c w ↦ by
       rcases w with ⟨dx, dlam, dmu, dgam⟩
       simp only [Prod.smul_mk]
       have hdY : dY (c • dx) (c • dgam) = c • dY dx dgam := by
         simp only [dY, hadamard_smul_right, smul_add, smul_smul, mul_comm c]
       have hA : (c • dx, c • dlam, c • dmu) = c • (dx, dlam, dmu) := rfl
       have hB : (c • dx, c • dlam) = c • (dx, dlam) := rfl
       refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
       · simp only [hdY, hA, map_smul, hadamard_smul_right, RingHom.id_apply, smul_add]
       · simp only [hB, map_smul, RingHom.id_apply]
       · simp only [map_smul, RingHom.id_apply]
       · simp only [hdY, hadamard_smul_right, RingHom.id_apply, smul_add] } :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

private noncomputable def embedXLamRed {n m p : ℕ} :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun q ↦ (q.1, q.2, 0, 0)
     map_add' := fun _ _ ↦
       Prod.ext rfl (Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm))
     map_smul' := fun _ _ ↦
       Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_zero _).symm (smul_zero _).symm)) } :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

private lemma reducedKKTOperator_hasFDerivAt_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    (DifferentiableAt ℝ (reducedKKTOperator φ f g h ρ) (x, lam, mu, gam) ↔
      DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        (x, lam)) ∧
    (∀ M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        M (x, lam) →
      HasFDerivAt (reducedKKTOperator φ f g h ρ)
        (kktRedBlockCLM f g h ρ x lam mu gam M) (x, lam, mu, gam)) := by
  let W := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let px : W →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let rest1 : W →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
    EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.snd ℝ _ _
  let plam : W →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.fst ℝ _ _).comp rest1
  let rest2 : W →L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp rest1
  let pmu : W →L[ℝ] EuclideanSpace ℝ (Fin p) := (ContinuousLinearMap.fst ℝ _ _).comp rest2
  let pgam : W →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.snd ℝ _ _).comp rest2
  let w0 : W := (x, lam, mu, gam)
  let dYCLM : W →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (-ρ⁻¹) • ((hadamardDerivCLM gam x).comp (pgam.prod px))
  have hyRed_fd : HasFDerivAt (fun w : W ↦ allOnes n - ρ⁻¹ • hadamard (pgam w) (px w))
      dYCLM w0 := by
    have hprod := hasFDerivAt_hadamard_comp (x := w0) pgam.hasFDerivAt px.hasFDerivAt
    have h1 := (hasFDerivAt_const (allOnes n) w0).fun_sub (hprod.const_smul ρ⁻¹)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dlam, dmu, dgam⟩
    simp only [dYCLM, zero_sub, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hadamardDerivCLM_apply]
    have hpx : px (dx, dlam, dmu, dgam) = dx := rfl
    have hpgam : pgam (dx, dlam, dmu, dgam) = dgam := rfl
    have hpx0 : px w0 = x := rfl
    have hpgam0 : pgam w0 = gam := rfl
    rw [hpx, hpgam, hpx0, hpgam0, neg_smul]
  have h1a := (hasFDerivAt_grad_lagrangianSP x lam mu hf hg hh).comp w0
    ((px.prod (plam.prod pmu)).hasFDerivAt (x := w0))
  have h1b := hasFDerivAt_hadamard_comp (x := w0) pgam.hasFDerivAt hyRed_fd
  have h1 := h1a.fun_add h1b
  have h3 := (hh.differentiableAt (by norm_num)).hasFDerivAt.comp w0 (px.hasFDerivAt (x := w0))
  have h4 := hasFDerivAt_hadamard_comp (x := w0) px.hasFDerivAt hyRed_fd
  have hM_to_W (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))
      (hM : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        M (x, lam)) :
      HasFDerivAt (reducedKKTOperator φ f g h ρ)
        (kktRedBlockCLM f g h ρ x lam mu gam M) w0 := by
    have h2 := hM.comp w0 ((px.prod plam).hasFDerivAt (x := w0))
    have htot := h1.prodMk (h2.prodMk (h3.prodMk h4))
    refine (htot.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · rcases w with ⟨a, b, c, d⟩
      rw [reducedKKTOperator_apply]
      rfl
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dlam, dmu, dgam⟩
      dsimp only [kktRedBlockCLM]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        hadamardDerivCLM_apply, dYCLM]
      have hpx : px (dx, dlam, dmu, dgam) = dx := rfl
      have hplam : plam (dx, dlam, dmu, dgam) = dlam := rfl
      have hpmu : pmu (dx, dlam, dmu, dgam) = dmu := rfl
      have hpgam : pgam (dx, dlam, dmu, dgam) = dgam := rfl
      have hpx0 : px w0 = x := rfl
      have hpgam0 : pgam w0 = gam := rfl
      rw [hpx, hplam, hpmu, hpgam, hpx0, hpgam0]
      refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
      · abel_nf
      · abel_nf
  refine ⟨⟨fun hW ↦ ?_, fun hM ↦ (hM_to_W _ hM.hasFDerivAt).differentiableAt⟩, hM_to_W⟩
  let embed : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] W := embedXLamRed
  let proj2 : W →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.fst ℝ _ _).comp rest1
  let tail : W := (0, 0, mu, gam)
  have hpt : embed (x, lam) + tail = w0 :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext (zero_add _) (zero_add _)))
  have hW' : DifferentiableAt ℝ (reducedKKTOperator φ f g h ρ) (embed (x, lam) + tail) := by
    rw [hpt]
    exact hW
  have hcomp := (proj2.hasFDerivAt.comp _ hW'.hasFDerivAt).comp (x, lam)
    (embed.hasFDerivAt.add_const tail)
  refine hcomp.differentiableAt.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  have h1 : (embed q + tail).1 = q.1 := add_zero q.1
  have h2 : (embed q + tail).2.1 = q.2 := add_zero q.2
  have hred : embed q + tail = (q.1, q.2, mu, gam) :=
    Prod.ext h1 (Prod.ext h2 (Prod.ext (zero_add mu) (zero_add gam)))
  simp only [Function.comp_apply, hred, reducedKKTOperator_apply]
  rfl

private lemma bouligandJacobian_reducedKKTOperator_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (Hred : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))) :
    Hred ∈ VariationalAnalysis.bouligandJacobian
        (reducedKKTOperator φ f g h ρ) (x, lam, mu, gam) ↔
      ∃ M ∈ VariationalAnalysis.bouligandJacobian
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        (x, lam),
      Hred = kktRedBlockCLM f g h ρ x lam mu gam M := by
  let W := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let w0 : W := (x, lam, mu, gam)
  constructor
  · rintro ⟨u, hu_tend, hu_diff, hf_tend⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((continuous_fst.tendsto w0 |>.comp hu_tend).eventually
        ((hf.eventually (by norm_num)).and ((hg.eventually (by norm_num)).and
          (hh.eventually (by norm_num)))))
    have hdiff_ncp (k : ℕ) : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        ((u (k + N₀)).1, (u (k + N₀)).2.1) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      exact ((reducedKKTOperator_hasFDerivAt_iff hfk hgk hhk).1).1 (hu_diff (k + N₀))
    let proj2 : W →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    let embed : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] W := embedXLamRed
    let M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      proj2.comp (Hred.comp embed)
    have hxk : Tendsto (fun k ↦ (u (k + N₀)).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto w0 |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hlamk : Tendsto (fun k ↦ (u (k + N₀)).2.1) atTop (𝓝 lam) :=
      ((continuous_fst.comp continuous_snd).tendsto w0 |>.comp hu_tend).comp
        (tendsto_add_atTop_nat N₀)
    have hmuk : Tendsto (fun k ↦ (u (k + N₀)).2.2.1) atTop (𝓝 mu) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto w0 |>.comp
        hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hgamk : Tendsto (fun k ↦ (u (k + N₀)).2.2.2) atTop (𝓝 gam) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto w0 |>.comp
        hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hMk_tend : Tendsto (fun k ↦ fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
        ((u (k + N₀)).1, (u (k + N₀)).2.1)) atTop (𝓝 M) := by
      have h_eq (k : ℕ) : fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
            ((u (k + N₀)).1, (u (k + N₀)).2.1) =
            proj2.comp ((fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀))).comp embed) := by
        obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
        have hWk : fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀)) =
            kktRedBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
              (u (k + N₀)).2.2.2
              (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
                ((u (k + N₀)).1, (u (k + N₀)).2.1)) :=
          ((reducedKKTOperator_hasFDerivAt_iff hfk hgk hhk).2 _ (hdiff_ncp k).hasFDerivAt).fderiv
        rw [hWk]
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        rfl
      refine tendsto_clm_of_pointwise fun q ↦ ?_
      have hpt : Tendsto
          (fun k ↦ proj2 ((fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀))) (embed q)))
          atTop (𝓝 (proj2 (Hred (embed q)))) :=
        (proj2.continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℝ _ (embed q)).continuous.tendsto Hred).comp
            (hf_tend.comp (tendsto_add_atTop_nat N₀)))
      exact hpt.congr fun k ↦ by rw [h_eq k]; rfl
    refine ⟨M, ⟨fun k ↦ ((u (k + N₀)).1, (u (k + N₀)).2.1), hxk.prodMk_nhds hlamk,
      hdiff_ncp, hMk_tend⟩, ?_⟩
    apply ContinuousLinearMap.ext; rintro ⟨dx, dlam, dmu, dgam⟩
    have hlhs : Tendsto
        (fun k ↦ fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀)) (dx, dlam, dmu, dgam))
        atTop (𝓝 (Hred (dx, dlam, dmu, dgam))) :=
      ((ContinuousLinearMap.apply ℝ _ (dx, dlam, dmu, dgam)).continuous.tendsto Hred).comp
        (hf_tend.comp (tendsto_add_atTop_nat N₀))
    have h_eq (k : ℕ) :
        fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀)) (dx, dlam, dmu, dgam) =
          kktRedBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
            (u (k + N₀)).2.2.2
            (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
              ((u (k + N₀)).1, (u (k + N₀)).2.1)) (dx, dlam, dmu, dgam) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hWk : fderiv ℝ (reducedKKTOperator φ f g h ρ) (u (k + N₀)) =
          kktRedBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
            (u (k + N₀)).2.2.2
            (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
              ((u (k + N₀)).1, (u (k + N₀)).2.1)) :=
        ((reducedKKTOperator_hasFDerivAt_iff hfk hgk hhk).2 _ (hdiff_ncp k).hasFDerivAt).fderiv
      rw [hWk]
    have hyk : Tendsto (fun k ↦ allOnes n - ρ⁻¹ • hadamard (u (k + N₀)).2.2.2 (u (k + N₀)).1)
        atTop (𝓝 (allOnes n - ρ⁻¹ • hadamard gam x)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.smul (tendsto_hadamard hgamk hxk))
    have hdYk : Tendsto
        (fun k ↦ -ρ⁻¹ • (hadamard (u (k + N₀)).2.2.2 dx + hadamard (u (k + N₀)).1 dgam))
        atTop (𝓝 (-ρ⁻¹ • (hadamard gam dx + hadamard x dgam))) :=
      tendsto_const_nhds.smul
        ((tendsto_hadamard hgamk tendsto_const_nhds).add (tendsto_hadamard hxk tendsto_const_nhds))
    have hrhs : Tendsto
        (fun k ↦ kktRedBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
          (u (k + N₀)).2.2.2
          (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
            ((u (k + N₀)).1, (u (k + N₀)).2.1)) (dx, dlam, dmu, dgam))
        atTop (𝓝 (kktRedBlockCLM f g h ρ x lam mu gam M (dx, dlam, dmu, dgam))) := by
      dsimp only [kktRedBlockCLM]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      refine (((tendsto_gradLagrangianSPDerivCLM_apply hf hg hh hxk hlamk hmuk dx dlam dmu).add
        (tendsto_hadamard hgamk hdYk)).add
        (tendsto_hadamard hyk tendsto_const_nhds)).prodMk_nhds
        ((((ContinuousLinearMap.apply ℝ _ (dx, dlam)).continuous.tendsto M).comp
          hMk_tend).prodMk_nhds
          ((((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto (fderiv ℝ h x)).comp
            ((hh.continuousAt_fderiv (by norm_num)).tendsto.comp hxk)).prodMk_nhds
            ((tendsto_hadamard hyk tendsto_const_nhds).add
              (tendsto_hadamard hxk hdYk))))
    exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (h_eq k).symm)
  · rintro ⟨M, ⟨q, hq_tend, hq_diff, hMq_tend⟩, rfl⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((continuous_fst.tendsto (x, lam) |>.comp hq_tend).eventually
        ((hf.eventually (by norm_num)).and ((hg.eventually (by norm_num)).and
          (hh.eventually (by norm_num)))))
    let u (k : ℕ) := ((q (k + N₀)).1, (q (k + N₀)).2, mu, gam)
    have hu_diff (k : ℕ) : DifferentiableAt ℝ (reducedKKTOperator φ f g h ρ) (u k) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      exact ((reducedKKTOperator_hasFDerivAt_iff hfk hgk hhk).1).2 (hq_diff (k + N₀))
    have h_eq (k : ℕ) : fderiv ℝ (reducedKKTOperator φ f g h ρ) (u k) =
        kktRedBlockCLM f g h ρ (q (k + N₀)).1 (q (k + N₀)).2 mu gam
          (fderiv ℝ (fun p ↦ ncpMap φ (-g p.1) p.2) (q (k + N₀))) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      exact ((reducedKKTOperator_hasFDerivAt_iff hfk hgk hhk).2 _
        (hq_diff (k + N₀)).hasFDerivAt).fderiv
    have hlim_pt (w) : Tendsto (fun k ↦ fderiv ℝ (reducedKKTOperator φ f g h ρ) (u k) w) atTop
        (𝓝 (kktRedBlockCLM f g h ρ x lam mu gam M w)) := by
      rcases w with ⟨dx, dlam, dmu, dgam⟩
      have hxk := (continuous_fst.tendsto (x, lam) |>.comp hq_tend).comp (tendsto_add_atTop_nat N₀)
      have hlamk :=
        (continuous_snd.tendsto (x, lam) |>.comp hq_tend).comp (tendsto_add_atTop_nat N₀)
      have hMk := hMq_tend.comp (tendsto_add_atTop_nat N₀)
      have hyk : Tendsto (fun k ↦ allOnes n - ρ⁻¹ • hadamard gam (q (k + N₀)).1)
          atTop (𝓝 (allOnes n - ρ⁻¹ • hadamard gam x)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.smul (tendsto_hadamard tendsto_const_nhds hxk))
      have hdYk : Tendsto
          (fun k ↦ -ρ⁻¹ • (hadamard gam dx + hadamard (q (k + N₀)).1 dgam))
          atTop (𝓝 (-ρ⁻¹ • (hadamard gam dx + hadamard x dgam))) :=
        tendsto_const_nhds.smul
          (tendsto_const_nhds.add (tendsto_hadamard hxk tendsto_const_nhds))
      have hrhs : Tendsto
          (fun k ↦ kktRedBlockCLM f g h ρ (q (k + N₀)).1 (q (k + N₀)).2 mu gam
            (fderiv ℝ (fun p ↦ ncpMap φ (-g p.1) p.2) (q (k + N₀))) (dx, dlam, dmu, dgam))
          atTop (𝓝 (kktRedBlockCLM f g h ρ x lam mu gam M (dx, dlam, dmu, dgam))) := by
        dsimp only [kktRedBlockCLM]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        refine (((tendsto_gradLagrangianSPDerivCLM_apply hf hg hh hxk hlamk tendsto_const_nhds
          dx dlam dmu).add (tendsto_hadamard tendsto_const_nhds hdYk)).add
          (tendsto_hadamard hyk tendsto_const_nhds)).prodMk_nhds
          ((((ContinuousLinearMap.apply ℝ _ (dx, dlam)).continuous.tendsto M).comp
            hMk).prodMk_nhds
            ((((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto (fderiv ℝ h x)).comp
              ((hh.continuousAt_fderiv (by norm_num)).tendsto.comp hxk)).prodMk_nhds
              ((tendsto_hadamard hyk tendsto_const_nhds).add
                (tendsto_hadamard hxk hdYk))))
      exact hrhs.congr fun k ↦
        congr_arg (fun L ↦ L (dx, dlam, dmu, dgam)) (h_eq k).symm
    have hlim_op : Tendsto (fun k ↦ fderiv ℝ (reducedKKTOperator φ f g h ρ) (u k)) atTop
        (𝓝 (kktRedBlockCLM f g h ρ x lam mu gam M)) :=
      tendsto_clm_of_pointwise hlim_pt
    refine ⟨u, ?_, hu_diff, hlim_op⟩
    exact ((continuous_fst.tendsto (x, lam) |>.comp hq_tend).comp
      (tendsto_add_atTop_nat N₀)).prodMk_nhds
      (((continuous_snd.tendsto (x, lam) |>.comp hq_tend).comp
        (tendsto_add_atTop_nat N₀)).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))

/-- **Theorem 6.2**: For `ρ ≠ 0` and `y = e - (γ ∘ x)/ρ`, the full operator
`T` is BD-regular at `(x, y, λ, μ, γ)` if and only if the reduced operator `T_{red}` is
BD-regular at `(x, λ, μ, γ)`. -/
theorem isBDRegular_kktOperatorT_iff_reduced {n m p : ℕ} (φ : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hy : y = allOnes n - ρ⁻¹ • hadamard gam x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    IsBDRegular (kktOperatorT φ f g h ρ) (x, y, lam, mu, gam) ↔
      IsBDRegular (reducedKKTOperator φ f g h ρ) (x, lam, mu, gam) := by
  subst hy
  rw [isBDRegular_iff_injective, isBDRegular_iff_injective]
  have hschur (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m)) :
      (∀ d, kktFullBlockCLM f g h ρ x (allOnes n - ρ⁻¹ • hadamard gam x) lam mu gam M d = 0 →
        d = 0) ↔
      (∀ w, kktRedBlockCLM f g h ρ x lam mu gam M w = 0 → w = 0) := by
    have hrow2 (dx dy dgam : EuclideanSpace ℝ (Fin n)) :
        ρ • dy + hadamard gam dx + hadamard x dgam = 0 ↔
          dy = -ρ⁻¹ • (hadamard gam dx + hadamard x dgam) := by
      rw [PiLp.ext_iff, PiLp.ext_iff]
      refine forall_congr' fun i ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      constructor
      · intro h0
        have h1 : ρ * dy i = -(gam i * dx i + x i * dgam i) := by
          simp only [hadamard_apply] at h0; linarith
        calc dy i = ρ⁻¹ * (ρ * dy i) := by field_simp [hρ]
          _ = -ρ⁻¹ * (hadamard gam dx i + hadamard x dgam i) := by
              simp only [hadamard_apply]; rw [h1]; ring
      · intro hdy
        simp only [hadamard_apply] at hdy ⊢
        rw [hdy]
        field_simp [hρ]
        ring
    constructor
    · intro hfull ⟨dx, dlam, dmu, dgam⟩ hw0
      let dy := -ρ⁻¹ • (hadamard gam dx + hadamard x dgam)
      have hd0 : kktFullBlockCLM f g h ρ x (allOnes n - ρ⁻¹ • hadamard gam x) lam mu gam M
          (dx, dy, dlam, dmu, dgam) = 0 := by
        dsimp only [kktRedBlockCLM] at hw0
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Prod.mk_eq_zero] at hw0
        simp only [kktFullBlockCLM_apply, Prod.mk_eq_zero]
        exact ⟨hw0.1, (hrow2 dx dy dgam).2 rfl, hw0.2.1, hw0.2.2.1, hw0.2.2.2⟩
      have hd := hfull (dx, dy, dlam, dmu, dgam) hd0
      simp only [Prod.mk_eq_zero] at hd
      exact Prod.ext hd.1 (Prod.ext hd.2.2.1 (Prod.ext hd.2.2.2.1 hd.2.2.2.2))
    · intro hred ⟨dx, dy, dlam, dmu, dgam⟩ hd0
      simp only [kktFullBlockCLM_apply, Prod.mk_eq_zero] at hd0
      have hdy : dy = -ρ⁻¹ • (hadamard gam dx + hadamard x dgam) :=
        (hrow2 dx dy dgam).1 hd0.2.1
      have hw0 : kktRedBlockCLM f g h ρ x lam mu gam M (dx, dlam, dmu, dgam) = 0 := by
        dsimp only [kktRedBlockCLM]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Prod.mk_eq_zero]
        rw [← hdy]
        exact ⟨hd0.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2⟩
      have hw := hred (dx, dlam, dmu, dgam) hw0
      have hdx0 : dx = 0 := congr_arg Prod.fst hw
      have hdlam0 : dlam = 0 := congr_arg (fun z ↦ z.2.1) hw
      have hdmu0 : dmu = 0 := congr_arg (fun z ↦ z.2.2.1) hw
      have hdgam0 : dgam = 0 := congr_arg (fun z ↦ z.2.2.2) hw
      have hdy0 : dy = 0 := by simp [hdy, hdx0, hdgam0]
      exact Prod.ext hdx0 (Prod.ext hdy0 (Prod.ext hdlam0 (Prod.ext hdmu0 hdgam0)))
  constructor
  · intro hfull Hred hHred
    rcases (bouligandJacobian_reducedKKTOperator_iff ρ hf hg hh Hred).1 hHred with ⟨M, hM, rfl⟩
    exact (hschur M).1 (hfull _ ((bouligandJacobian_kktOperatorT_iff ρ hf hg hh _).2 ⟨M, hM, rfl⟩))
  · intro hred H hH
    rcases (bouligandJacobian_kktOperatorT_iff ρ hf hg hh H).1 hH with ⟨M, hM, rfl⟩
    exact (hschur M).2
      (hred _ ((bouligandJacobian_reducedKKTOperator_iff ρ hf hg hh _).2 ⟨M, hM, rfl⟩))

/-- Corollary of Theorems 6.1 and 6.2 (`PaperUmformulierung.tex:1408–1410`): any solution
`(x*, λ*, μ*, γ*)` of `T_{red}(w) = 0` with `ρ > 0`, $C^2$ regularity, `SP-LICQ`, and
`strong SP-SOSC` is a BD-regular point of `T_{red}`. -/
theorem isBDRegular_reducedKKTOperator {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsStandardNCPFunction φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)} {gamStar : EuclideanSpace ℝ (Fin n)}
    (hw : reducedKKTOperator φ f g h ρ (xStar, lamStar, muStar, gamStar) = 0)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (hlicq : HasSPLICQ g h xStar) (hssosc : HasStrongSPSOSC f g h xStar lamStar muStar) :
    IsBDRegular (reducedKKTOperator φ f g h ρ) (xStar, lamStar, muStar, gamStar) := by
  have hkkt := (reducedKKTOperator_eq_zero_iff hφ.isNCPFunction hρ.ne').1 hw
  have hz := (kktOperatorT_eq_zero_iff hφ.isNCPFunction).2 hkkt
  exact (isBDRegular_kktOperatorT_iff_reduced φ f g h hρ.ne' rfl hf hg hh).1
    (isBDRegular_kktOperatorT hφ hρ hz hf hg hh hlicq hssosc)

/-! ### 2. Theorem 6.3 (`T_C`): BD-Regularity of the Complementarity-Augmented Operator -/

private noncomputable def embed12Compl {n m p : ℕ} :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun q ↦ (q.1, q.2, 0, 0, 0)
     map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl
       (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (add_zero _).symm)))
     map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl
       (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (smul_zero _).symm))) } :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

private lemma inner_gradient_neg_coord {n : ℕ}
    (x dx : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ (-u) i) x, dx⟫_ℝ = -dx i := by
  have hfd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (-u) i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-EuclideanSpace.single i 1)) x := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).neg.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [neg_apply, PiLp.proj_apply, InnerProductSpace.toDual_apply_apply,
      inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [(hasGradientAt_iff_hasFDerivAt.2 hfd).gradient, inner_neg_left,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma complKKTOperator_fifth_hasFDerivAt {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {zk : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hT : DifferentiableAt ℝ (complKKTOperator φg φxy f g h ρ) zk) :
    let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
    let proj5 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ncpMap φxy (-(-q.1)) q.2)
      ((proj5.comp (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk)).comp embed12Compl)
      (zk.1, zk.2.1) := by
  intro Z proj5
  let tail : Z := (0, 0, zk.2.2.1, zk.2.2.2.1, zk.2.2.2.2)
  have hpt : embed12Compl (zk.1, zk.2.1) + tail = zk :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext (zero_add _)
      (Prod.ext (zero_add _) (zero_add _))))
  have hT' : HasFDerivAt (complKKTOperator φg φxy f g h ρ)
      (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk)
      (embed12Compl (zk.1, zk.2.1) + tail) := by
    rw [hpt]; exact hT.hasFDerivAt
  have hc := (proj5.hasFDerivAt.comp _ hT').comp (zk.1, zk.2.1)
    (embed12Compl.hasFDerivAt.add_const tail)
  refine hc.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  have h1 : (embed12Compl q + tail).1 = q.1 := add_zero q.1
  have h2 : (embed12Compl q + tail).2.1 = q.2 := add_zero q.2
  have htuple : embed12Compl q + tail =
      (q.1, q.2, zk.2.2.1, zk.2.2.2.1, zk.2.2.2.2) :=
    Prod.ext h1 (Prod.ext h2 (Prod.ext (zero_add _) (Prod.ext (zero_add _) (zero_add _))))
  simp only [Function.comp_apply, htuple, complKKTOperator_apply, neg_neg]
  rfl

private lemma complKKTOperator_fifth_fderiv_eq {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {zk : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hT : DifferentiableAt ℝ (complKKTOperator φg φxy f g h ρ) zk)
    (dx dy : EuclideanSpace ℝ (Fin n)) (dlam : EuclideanSpace ℝ (Fin m))
    (dmu : EuclideanSpace ℝ (Fin p)) (dgam : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk (dx, dy, dlam, dmu, dgam)).2.2.2.2 =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ncpMap φxy (-(-q.1)) q.2) (zk.1, zk.2.1) (dx, dy) := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let proj5 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let proj12 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hxy := complKKTOperator_fifth_hasFDerivAt hT
  have hfd_lhs : HasFDerivAt (fun z : Z ↦ proj5 (complKKTOperator φg φxy f g h ρ z))
      (proj5.comp (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk)) zk :=
    proj5.hasFDerivAt.comp zk hT.hasFDerivAt
  have hfd_rhs : HasFDerivAt (fun z : Z ↦ proj5 (complKKTOperator φg φxy f g h ρ z))
      ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ncpMap φxy (-(-q.1)) q.2) (zk.1, zk.2.1)).comp proj12) zk := by
    rw [hxy.fderiv]
    refine (HasFDerivAt.comp zk hxy
      (proj12.hasFDerivAt (x := zk))).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    rcases z with ⟨a, b, c, e, f'⟩
    simp only [Function.comp_apply, complKKTOperator_apply, neg_neg]
    rfl
  exact congr_arg (fun L : Z →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    L (dx, dy, dlam, dmu, dgam)) (hfd_lhs.unique hfd_rhs)

private lemma complKKTOperator_fderiv_blocks {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {zk : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hfk : ContDiffAt ℝ 2 f zk.1) (hgk : ContDiffAt ℝ 2 g zk.1) (hhk : ContDiffAt ℝ 2 h zk.1)
    (hT : DifferentiableAt ℝ (complKKTOperator φg φxy f g h ρ) zk)
    (hncp : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φg (-g q.1) q.2)
      (zk.1, zk.2.2.1))
    (dx dy : EuclideanSpace ℝ (Fin n)) (dlam : EuclideanSpace ℝ (Fin m))
    (dmu : EuclideanSpace ℝ (Fin p)) (dgam : EuclideanSpace ℝ (Fin n)) :
    ((fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk (dx, dy, dlam, dmu, dgam)).1,
     (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk (dx, dy, dlam, dmu, dgam)).2.1,
     (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk (dx, dy, dlam, dmu, dgam)).2.2.1,
     (fderiv ℝ (complKKTOperator φg φxy f g h ρ) zk (dx, dy, dlam, dmu, dgam)).2.2.2.1) =
    (gradLagrangianSPDerivCLM f g h zk.1 zk.2.2.1 zk.2.2.2.1 (dx, dlam, dmu) +
        hadamard zk.2.2.2.2 dy + hadamard zk.2.1 dgam,
     ρ • dy + hadamard zk.2.2.2.2 dx + hadamard zk.1 dgam,
     fderiv ℝ (fun q ↦ ncpMap φg (-g q.1) q.2) (zk.1, zk.2.2.1) (dx, dlam),
     fderiv ℝ h zk.1 dx) := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let px : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let rest1 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.snd ℝ _ _
  let py : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.fst ℝ _ _).comp rest1
  let rest2 : Z →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
    EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.snd ℝ _ _).comp rest1
  let plam : Z →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.fst ℝ _ _).comp rest2
  let rest3 : Z →L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp rest2
  let pmu : Z →L[ℝ] EuclideanSpace ℝ (Fin p) := (ContinuousLinearMap.fst ℝ _ _).comp rest3
  let pgam : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.snd ℝ _ _).comp rest3
  have hb1 := ((hasFDerivAt_grad_lagrangianSP zk.1 zk.2.2.1 zk.2.2.2.1 hfk hgk hhk).comp zk
    (px.prod (plam.prod pmu)).hasFDerivAt).fun_add
    (hasFDerivAt_hadamard_comp pgam.hasFDerivAt py.hasFDerivAt)
  have hb2 := (((py.hasFDerivAt (x := zk)).sub_const (allOnes n)).const_smul ρ).fun_add
    (hasFDerivAt_hadamard_comp (x := zk) pgam.hasFDerivAt px.hasFDerivAt)
  have hb3 := hncp.hasFDerivAt.comp zk (px.prod plam).hasFDerivAt
  have hb4 := (hhk.differentiableAt (by norm_num)).hasFDerivAt.comp zk px.hasFDerivAt
  have hproj1234 := ((ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp rest1).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp rest2).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp rest3)))).hasFDerivAt.comp zk hT.hasFDerivAt
  have heq1234 := hproj1234.unique
    ((hb1.prodMk (hb2.prodMk (hb3.prodMk hb4))).congr_of_eventuallyEq
      (.of_forall fun ⟨a, b, c, e, f'⟩ ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', px, py, plam, pmu, pgam, rest1, rest2, rest3,
          complKKTOperator_apply]
        rfl))
  have hv := congr_arg (fun L ↦ L (dx, dy, dlam, dmu, dgam)) heq1234
  have hpx_zk : px zk = zk.1 := rfl
  have hpy_zk : py zk = zk.2.1 := rfl
  have hpgam_zk : pgam zk = zk.2.2.2.2 := rfl
  rw [hpx_zk, hpy_zk, hpgam_zk] at hv
  simp only [Prod.mk.injEq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hadamardDerivCLM_apply, px, py, plam, pmu, pgam, rest1, rest2, rest3] at hv ⊢
  exact ⟨by rw [hv.1]; abel, by rw [hv.2.1]; abel, hv.2.2.1, hv.2.2.2⟩

/-- **Theorem 6.3 (Section 6, `PaperUmformulierung.tex:1448–1451`)**: Let
$z^* = (x^*, y^*, \lambda^*, \mu^*, \gamma^*)$ be a solution of $T_C(z) = 0$ with $\rho > 0$
and $f, g, h \in C^2$ such that `SP-LICQ` holds at $x^*$ and `strong SP-SOSC` holds at
$(x^*, \lambda^*, \mu^*)$. Then $z^*$ is a BD-regular point of $T_C$ for
$\phi_g, \phi_{xy} \in \{\phi_m, \phi_{FB}\}$. -/
theorem isBDRegular_complKKTOperator {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    (hφg : IsStandardNCPFunction φg) (hφxy : IsStandardNCPFunction φxy)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)} {gamStar : EuclideanSpace ℝ (Fin n)}
    (hz : complKKTOperator φg φxy f g h ρ (xStar, yStar, lamStar, muStar, gamStar) = 0)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (hlicq : HasSPLICQ g h xStar) (hssosc : HasStrongSPSOSC f g h xStar lamStar muStar) :
    IsBDRegular (complKKTOperator φg φxy f g h ρ) (xStar, yStar, lamStar, muStar, gamStar) := by
  obtain ⟨hkkt_sq, hx_nonneg, _⟩ :=
    (complKKTOperator_eq_zero_iff hφg.isNCPFunction hφxy.isNCPFunction).1 hz
  obtain ⟨hy_opt, _⟩ := eq_opt_of_isKKTSPOSq hρ hkkt_sq
  subst hy_opt
  have hzT : kktOperatorT φg f g h ρ (xStar, optY xStar, lamStar, muStar, gamStar) = 0 :=
    kktOperatorT_eq_zero_of_complKKTOperator_eq_zero hφxy.isNCPFunction hz
  have hBD_T := isBDRegular_kktOperatorT hφg hρ hzT hf hg hh hlicq hssosc
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let zStar : Z := (xStar, optY xStar, lamStar, muStar, gamStar)
  rw [isBDRegular_iff_injective]
  rintro HC ⟨u, hu_tend, hu_diff, hf_tend⟩ d hHCd0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((continuous_fst.tendsto zStar |>.comp hu_tend).eventually
      ((hf.eventually (by norm_num)).and ((hg.eventually (by norm_num)).and
        (hh.eventually (by norm_num)))))
  let proj3 : Z →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let embed : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] Z := embedXLam
  let M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    proj3.comp (HC.comp embed)
  have hproj_eq (w : Z) :
      (complKKTOperator φg φxy f g h ρ w).2.2.1 = ncpMap φg (-g w.1) w.2.2.1 := by
    rcases w with ⟨x, y, lam, mu, gam⟩
    rw [complKKTOperator_apply]
  have hdiff_ncp (k : ℕ) : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φg (-g q.1) q.2)
      ((u (k + N₀)).1, (u (k + N₀)).2.2.1) :=
    ncp_differentiableAt_of_embed hproj_eq (hu_diff (k + N₀))
  have h_eq (k : ℕ) : fderiv ℝ (fun q ↦ ncpMap φg (-g q.1) q.2)
        ((u (k + N₀)).1, (u (k + N₀)).2.2.1) =
        proj3.comp ((fderiv ℝ (complKKTOperator φg φxy f g h ρ) (u (k + N₀))).comp embed) :=
    ncp_fderiv_of_embed hproj_eq (hu_diff (k + N₀))
  have hMk : Tendsto (fun k ↦ fderiv ℝ (fun q ↦ ncpMap φg (-g q.1) q.2)
      ((u (k + N₀)).1, (u (k + N₀)).2.2.1)) atTop (𝓝 M) := by
    refine tendsto_clm_of_pointwise fun q ↦ ?_
    have hpt : Tendsto
        (fun k ↦ proj3 ((fderiv ℝ (complKKTOperator φg φxy f g h ρ) (u (k + N₀))) (embed q)))
        atTop (𝓝 (proj3 (HC (embed q)))) :=
      (proj3.continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ _ (embed q)).continuous.tendsto HC).comp
          (hf_tend.comp (tendsto_add_atTop_nat N₀)))
    exact hpt.congr fun k ↦ by rw [h_eq k]; rfl
  have hxk : Tendsto (fun k ↦ (u (k + N₀)).1) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto zStar |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
  have hyk : Tendsto (fun k ↦ (u (k + N₀)).2.1) atTop (𝓝 (optY xStar)) :=
    ((continuous_fst.comp continuous_snd).tendsto zStar |>.comp hu_tend).comp
      (tendsto_add_atTop_nat N₀)
  have hlamk : Tendsto (fun k ↦ (u (k + N₀)).2.2.1) atTop (𝓝 lamStar) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto zStar |>.comp
      hu_tend).comp (tendsto_add_atTop_nat N₀)
  have hmuk : Tendsto (fun k ↦ (u (k + N₀)).2.2.2.1) atTop (𝓝 muStar) :=
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).tendsto zStar |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
  have hgamk : Tendsto (fun k ↦ (u (k + N₀)).2.2.2.2) atTop (𝓝 gamStar) :=
    ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd))).tendsto zStar |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
  have hM_mem : M ∈ VariationalAnalysis.bouligandJacobian
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φg (-g q.1) q.2)
      (xStar, lamStar) :=
    ⟨fun k ↦ ((u (k + N₀)).1, (u (k + N₀)).2.2.1), hxk.prodMk_nhds hlamk, hdiff_ncp, hMk⟩
  let H := kktFullBlockCLM f g h ρ xStar (optY xStar) lamStar muStar gamStar M
  have hH_mem : H ∈ VariationalAnalysis.bouligandJacobian (kktOperatorT φg f g h ρ) zStar :=
    (bouligandJacobian_kktOperatorT_iff ρ hf hg hh H).2 ⟨M, hM_mem, rfl⟩
  let proj5 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let Mxy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) := proj5.comp (HC.comp embed12Compl)
  have hMxy : Tendsto
      (fun k ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ncpMap φxy (-(-q.1)) q.2) ((u (k + N₀)).1, (u (k + N₀)).2.1))
      atTop (𝓝 Mxy) := by
    refine tendsto_clm_of_pointwise fun q ↦ ?_
    have hpt : Tendsto
        (fun k ↦ proj5 ((fderiv ℝ (complKKTOperator φg φxy f g h ρ) (u (k + N₀)))
          (embed12Compl q)))
        atTop (𝓝 (proj5 (HC (embed12Compl q)))) :=
      (proj5.continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ _ (embed12Compl q)).continuous.tendsto HC).comp
          (hf_tend.comp (tendsto_add_atTop_nat N₀)))
    exact hpt.congr fun k ↦ by
      rw [(complKKTOperator_fifth_hasFDerivAt (hu_diff (k + N₀))).fderiv]; rfl
  have hMxy_mem : Mxy ∈ VariationalAnalysis.bouligandJacobian
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ncpMap φxy (-(-q.1)) q.2) (xStar, optY xStar) :=
    ⟨fun k ↦ ((u (k + N₀)).1, (u (k + N₀)).2.1), hxk.prodMk_nhds hyk,
      fun k ↦ (complKKTOperator_fifth_hasFDerivAt (hu_diff (k + N₀))).differentiableAt, hMxy⟩
  obtain ⟨s, α, β, hs_cases, _, hrow_xy, hinact_xy, hact_xy⟩ :=
    bouligandJacobian_ncpMap_neg_row_structure hφxy
      (g := fun u : EuclideanSpace ℝ (Fin n) ↦ -u) contDiff_neg.contDiffAt hMxy_mem
  rcases d with ⟨dx, dy, dlam, dmu, dgam⟩
  have hHC_val :
      (gradLagrangianSPDerivCLM f g h xStar lamStar muStar (dx, dlam, dmu) +
          hadamard gamStar dy + hadamard (optY xStar) dgam,
       ρ • dy + hadamard gamStar dx + hadamard xStar dgam,
       M (dx, dlam),
       fderiv ℝ h xStar dx,
       Mxy (dx, dy)) = 0 := by
    have hlhs : Tendsto
        (fun k ↦ fderiv ℝ (complKKTOperator φg φxy f g h ρ) (u (k + N₀)) (dx, dy, dlam, dmu, dgam))
        atTop (𝓝 (HC (dx, dy, dlam, dmu, dgam))) :=
      ((ContinuousLinearMap.apply ℝ _ (dx, dy, dlam, dmu, dgam)).continuous.tendsto HC).comp
        (hf_tend.comp (tendsto_add_atTop_nat N₀))
    have h1234_eq (k : ℕ) :=
      have ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      complKKTOperator_fderiv_blocks hfk hgk hhk (hu_diff (k + N₀)) (hdiff_ncp k)
        dx dy dlam dmu dgam
    let Q4 := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)
    have h1_lim :=
      (((tendsto_gradLagrangianSPDerivCLM_apply hf hg hh hxk hlamk hmuk dx dlam dmu).add
        (tendsto_hadamard hgamk (tendsto_const_nhds (x := dy)))).add
        (tendsto_hadamard hyk (tendsto_const_nhds (x := dgam)))).congr
        fun k ↦ (congr_arg (fun q : Q4 ↦ q.1) (h1234_eq k)).symm
    have h2_lim := (((tendsto_const_nhds (x := ρ • dy)).add
      (tendsto_hadamard hgamk (tendsto_const_nhds (x := dx)))).add
      (tendsto_hadamard hxk (tendsto_const_nhds (x := dgam)))).congr
      fun k ↦ (congr_arg (fun q : Q4 ↦ q.2.1) (h1234_eq k)).symm
    have h3_lim := (((ContinuousLinearMap.apply ℝ _ (dx, dlam)).continuous.tendsto M).comp
      hMk).congr fun k ↦ (congr_arg (fun q : Q4 ↦ q.2.2.1) (h1234_eq k)).symm
    have h4_lim :=
      (((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto (fderiv ℝ h xStar)).comp
        ((hh.continuousAt_fderiv (by norm_num)).tendsto.comp hxk)).congr
        fun k ↦ (congr_arg (fun q : Q4 ↦ q.2.2.2) (h1234_eq k)).symm
    have h5_lim :=
      (((ContinuousLinearMap.apply ℝ _ (dx, dy)).continuous.tendsto Mxy).comp hMxy).congr
        fun k ↦ (complKKTOperator_fifth_fderiv_eq (hu_diff (k + N₀)) dx dy dlam dmu dgam).symm
    have hrhs :=
      h1_lim.prodMk_nhds (h2_lim.prodMk_nhds (h3_lim.prodMk_nhds (h4_lim.prodMk_nhds h5_lim)))
    exact (tendsto_nhds_unique hlhs hrhs).symm.trans hHCd0
  simp only [Prod.mk_eq_zero] at hHC_val
  have h5_H : hadamard (optY xStar) dx + hadamard xStar dy = 0 := by
    ext i
    have h5i := congr_arg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hHC_val.2.2.2.2
    rw [PiLp.zero_apply, hrow_xy dx dy i] at h5i
    have hlin : α i * dx i + β i * dy i = 0 := by
      have hs_ne : s ≠ 0 := by rcases hs_cases with rfl | rfl <;> norm_num
      rw [inner_gradient_neg_coord xStar dx i, neg_mul_neg] at h5i
      exact (mul_eq_zero.1 h5i).resolve_left hs_ne
    simp only [PiLp.add_apply, hadamard_apply, PiLp.zero_apply]
    by_cases hxi : xStar i = 0
    · have hyi : optY xStar i = 1 := by simp only [optY_apply, hxi, ↓reduceIte]
      have hneg : (-xStar) i = 0 := by simp only [PiLp.neg_apply, hxi, neg_zero]
      have hypos : 0 < optY xStar i := by rw [hyi]; exact zero_lt_one
      obtain ⟨hα, hβ⟩ := hact_xy i hneg hypos
      rw [hα, hβ, one_mul, zero_mul, add_zero] at hlin
      rw [hxi, hlin, mul_zero, zero_mul, add_zero]
    · have hyi : optY xStar i = 0 := by simp only [optY_apply, hxi, ↓reduceIte]
      have hxpos : 0 < xStar i := lt_of_le_of_ne (hx_nonneg i) (Ne.symm hxi)
      have hneg : (-xStar) i < 0 := by simp only [PiLp.neg_apply, neg_lt_zero]; exact hxpos
      obtain ⟨hα, hβ⟩ := hinact_xy i hneg hyi
      rw [hα, hβ, zero_mul, one_mul, zero_add] at hlin
      rw [hyi, hlin, zero_mul, mul_zero, add_zero]
  have hHd0 : H (dx, dy, dlam, dmu, dgam) = 0 := by
    simp only [H, kktFullBlockCLM_apply, Prod.mk_eq_zero]
    exact ⟨hHC_val.1, hHC_val.2.1, hHC_val.2.2.1, hHC_val.2.2.2.1, h5_H⟩
  exact ((isBDRegular_iff _ _).1 hBD_T H hH_mem).1 (hHd0.trans (map_zero H).symm)

/-! ### 3. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- **Joint non-vacuity witness**: on $\mathbb{R}^2$, consider
$\min \{ (x_0 - 2)^2 + x_1^2 + \|x\|_0 \mid x_0 - 1 \le 0 \}$ at $x^* = (1, 0)$ with
$y^* = (0, 1)$, $\lambda^* = (2)$, and $\gamma^* = (1, 0)$ ($\rho = 1$).
All standing assumptions and conclusions hold simultaneously:
`x*` has sparse support $I_0(x^*) = \{1\}$ and active inequality $I_g(x^*) = \{0\}$,
`HasSPLICQ`, `IsSStationaryWith`, and `HasStrongSPSOSC` hold, `x*` is a strict local
minimizer of `(SPO)`, and $T$, $T_{red}$, and $T_C$ are all BD-regular for both
$\phi_m$ and $\phi_{FB}$. -/
theorem exists_spo_sosc_and_bdRegular_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0))
      (xStar yStar gamStar : EuclideanSpace ℝ (Fin 2))
      (lamStar : EuclideanSpace ℝ (Fin 1))
      (muStar : EuclideanSpace ℝ (Fin 0)),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
      (∀ i : Fin 2, 0 ≤ xStar i) ∧
      zeroIndexSet xStar = {1} ∧
      activeIneqSet g xStar = {0} ∧
      HasSPLICQ g h xStar ∧
      IsSStationaryWith f g h xStar lamStar muStar ∧
      HasStrongSPSOSC f g h xStar lamStar muStar ∧
      Optimization.IsStrictLocalMinOn (spoObj f 1) (constrainedSet g h) xStar ∧
      (∀ φ, IsStandardNCPFunction φ →
        IsBDRegular (kktOperatorT φ f g h 1) (xStar, yStar, lamStar, muStar, gamStar) ∧
        IsBDRegular (reducedKKTOperator φ f g h 1) (xStar, lamStar, muStar, gamStar)) ∧
      (∀ φg φxy, IsStandardNCPFunction φg → IsStandardNCPFunction φxy →
        IsBDRegular (complKKTOperator φg φxy f g h 1)
          (xStar, yStar, lamStar, muStar, gamStar)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 - 2) ^ 2 + (x 1) ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 fun _ ↦ x 0 - 1
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0) :=
    fun _ ↦ WithLp.toLp 2 isEmptyElim
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let gamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let muStar : EuclideanSpace ℝ (Fin 0) := WithLp.toLp 2 isEmptyElim
  have hf_cd : ContDiff ℝ 2 f := by
    dsimp [f]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hg_cd : ContDiff ℝ 2 g := by
    rw [contDiff_to_euclidean]; intro j; fin_cases j
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const
  have hh_cd : ContDiff ℝ 2 h := by
    rw [contDiff_to_euclidean]; intro k; exact Fin.elim0 k
  have hz_set : zeroIndexSet xStar = {1} := by
    ext i
    simp only [mem_zeroIndexSet_iff, Set.mem_singleton_iff]
    fin_cases i <;> simp [xStar]
  have ha_set : activeIneqSet g xStar = {0} := by
    ext j
    simp only [mem_activeIneqSet_iff, Set.mem_singleton_iff]
    fin_cases j; simp [g, xStar]
  have hfd_g0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ g x 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0])) xStar := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (1 : ℝ)
    refine h0.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hgrad_g0 : ∇ (fun x ↦ g x 0) xStar = WithLp.toLp 2 ![1, 0] :=
    (hasGradientAt_iff_hasFDerivAt.2 hfd_g0).gradient
  have hlicq : HasSPLICQ g h xStar := by
    rw [hasSPLICQ_iff_forall_sum_eq_zero]
    intro dmu dnu dlam hnu _ hsum
    have hnu0 : dnu 0 = 0 := hnu 0 (by simp [hz_set])
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.add_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_two, Fin.isValue, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply,
      hgrad_g0, Matrix.cons_val_zero, Matrix.cons_val_one, hnu0, add_zero, mul_one,
      mul_zero, zero_add, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Fin.zero_eq_one_iff] at h0 h1
    refine ⟨funext fun k ↦ Fin.elim0 k, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · fin_cases i
      · exact hnu0
      · exact h1
    · fin_cases j; exact h0
  have hfd_f : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![-2, 0])) xStar := by
    have h0 := ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      (x := xStar)).sub_const (2 : ℝ)).pow 2).fun_add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := xStar)).pow 2)
    refine (h0.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, xStar]
    ring
  have hgrad_lsp : ∇ (fun u ↦ lagrangianSP f g h u lamStar muStar) xStar = 0 := by
    have hsum_zero : WithLp.toLp 2 ![-2, 0] + lamStar 0 • WithLp.toLp 2 ![1, 0] =
        (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, lamStar,
          Matrix.cons_val_zero, Fin.isValue]; norm_num)
    have hfd_lsp : HasFDerivAt (fun u ↦ lagrangianSP f g h u lamStar muStar)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) 0) xStar := by
      have h0 : HasFDerivAt (fun u ↦ f u + lamStar 0 * g u 0)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 ![-2, 0] + lamStar 0 • WithLp.toLp 2 ![1, 0])) xStar := by
        refine (hfd_f.fun_add (hfd_g0.const_mul (lamStar 0))).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hsum_zero] at h0
      refine h0.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
      simp [lagrangianSP_apply]
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd_lsp).gradient
  have hstat : IsSStationaryWith f g h xStar lamStar muStar := by
    rw [isSStationaryWith_iff]
    refine ⟨fun i _ ↦ by rw [hgrad_lsp]; simp, fun j ↦ by fin_cases j; simp [lamStar],
      fun j ↦ by fin_cases j; simp [g, xStar],
      hadamard_eq_zero_iff.2 fun j ↦ by fin_cases j; simp [g, xStar],
      by ext k; exact Fin.elim0 k⟩
  have hssosc : HasStrongSPSOSC f g h xStar lamStar muStar := by
    rw [hasStrongSPSOSC_iff]
    intro d hd hne
    rw [mem_criticalSubspaceSPO_iff] at hd
    have hd1 : d 1 = 0 := hd.2.2 1 (by simp [hz_set])
    have hd0 : d 0 = 0 := by
      have h0 := hd.1 0 (by simp [ha_set]) (by simp [lamStar])
      simpa [hgrad_g0, PiLp.inner_apply, Fin.sum_univ_two] using h0
    exfalso
    apply hne
    ext i; fin_cases i <;> assumption
  have hkkt_sq : IsKKTSPOSq f g h 1 xStar yStar lamStar muStar gamStar := by
    have hy_eq : yStar = optY xStar := by
      ext i; fin_cases i <;> simp [yStar, optY_apply, xStar]
    have hgam_eq : gamStar = optGamma f g h 1 xStar lamStar muStar := by
      ext i
      rw [optGamma_apply, hgrad_lsp]
      fin_cases i <;> simp [gamStar, xStar]
    rw [hy_eq, hgam_eq]
    exact (isSStationaryWith_iff_isKKTSPOSq_opt f g h 1 xStar lamStar muStar).1 hstat
  refine ⟨f, g, h, xStar, yStar, gamStar, lamStar, muStar,
    hf_cd, hg_cd, hh_cd,
    fun i ↦ by fin_cases i <;> simp [xStar],
    hz_set, ha_set, hlicq, hstat, hssosc,
    isStrictLocalMinOn_spoObj_of_hasSPSOSC zero_lt_one hstat hssosc.hasSPSOSC
      hf_cd.contDiffAt hg_cd.contDiffAt hh_cd.contDiffAt,
    fun φ hφ ↦ ?_,
    fun φg φxy hφg hφxy ↦ ?_⟩
  · have hzT : kktOperatorT φ f g h 1 (xStar, yStar, lamStar, muStar, gamStar) = 0 :=
      (kktOperatorT_eq_zero_iff hφ.isNCPFunction).2 hkkt_sq
    have hwT : reducedKKTOperator φ f g h 1 (xStar, lamStar, muStar, gamStar) = 0 := by
      have hy_red : yStar = allOnes 2 - (1 : ℝ)⁻¹ • hadamard gamStar xStar := by
        ext i; fin_cases i <;> simp [yStar, allOnes_apply, gamStar, xStar]
      rw [reducedKKTOperator_eq_zero_iff hφ.isNCPFunction one_ne_zero, ← hy_red]
      exact hkkt_sq
    exact ⟨isBDRegular_kktOperatorT hφ zero_lt_one hzT
        hf_cd.contDiffAt hg_cd.contDiffAt hh_cd.contDiffAt hlicq hssosc,
      isBDRegular_reducedKKTOperator hφ zero_lt_one hwT
        hf_cd.contDiffAt hg_cd.contDiffAt hh_cd.contDiffAt hlicq hssosc⟩
  · have hzTC : complKKTOperator φg φxy f g h 1 (xStar, yStar, lamStar, muStar, gamStar) = 0 :=
      (complKKTOperator_eq_zero_iff hφg.isNCPFunction hφxy.isNCPFunction).2
        ⟨hkkt_sq, fun i ↦ by fin_cases i <;> simp [xStar],
          fun i ↦ by fin_cases i <;> simp [yStar]⟩
    exact isBDRegular_complKKTOperator hφg hφxy zero_lt_one hzTC
      hf_cd.contDiffAt hg_cd.contDiffAt hh_cd.contDiffAt hlicq hssosc

end Papers.arxiv_2210_09589
