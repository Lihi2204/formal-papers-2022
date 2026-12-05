module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.Defs

/-!
# Metricity and Integrability of Distributions on SASI-Lightlike Submanifolds

This module formalizes the Gauss--Weingarten / Kaehler structure equations `(d)`–`(f)` and
Theorems 2, 3, 4, and 5 from Kazan and Yıldırım, *Screen Almost Semi-Invariant
Lightlike Submanifolds of Indefinite Kaehler Manifolds* (`arXiv:2210.04509v1`, Section 3).

## Main declarations

- `Papers.arxiv_2210_04509.SASISubmanifold.deriv_J_eq_J_deriv`: Kaehler parallelism of `J`
  along an immersion `ι : N → M`.
- `Papers.arxiv_2210_04509.SASISubmanifold.covDeriv_tanJ_eq` (`Eq. (d)`),
  `SASISubmanifold.mixedTransvDL_transvJ_eq` (`Eq. (e)`),
  `SASISubmanifold.hS_tanJ_add_connScreen_transvJ_eq` (`Eq. (f)`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isMetricConnection_iff_tanJ_radShape_eq` and
  `SASISubmanifold.isMetricConnection_iff_radShape_sub_radTransvConn_mem_rad` (`Theorem 2`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isInvolutive_Dprime_iff` (`Theorem 3`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isInvolutive_Dstar_iff` (`Theorem 4`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isInvolutive_Dplus_iff` (`Theorem 5`, repaired).

## Source correspondence

From `main.tex` (`arXiv:2210.04509v1`):
- Equations `(d)`–`(f)` (`main.tex:606-617`)
- Theorem 2 (`\label{A}`, `main.tex:654-696`)
- Theorem 3 (`main.tex:698-726`)
- Theorem 4 (`main.tex:728-742`)
- Theorem 5 (`main.tex:744-770`)

## Formalization Notes

See `Papers/arxiv_2210_04509/README.md` (`## Formalization Notes`) regarding the sign of `∇^s` in
Theorem 5(i) (`main.tex:750`).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

section MetricAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {J : TauCeti.SmoothAlmostComplexStructure I M}
  {ι : N → M}
  {L : PseudoRiemannian.LightlikeSubmanifold (I' := I') g ι}
  {hK : PseudoRiemannian.IsIndefiniteKaehler g cov J}
  {Damb : PseudoRiemannian.AmbientDerivAlong (I' := I') g cov ι}

namespace SASISubmanifold

private theorem secondFF_eq (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.secondFF X Y x = GW.hL X Y x + GW.hS X Y x := rfl

private theorem mixedTransvDL_eq (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (X : Π x : N, TangentSpace I' x) (Z_sec : Π x : N, TangentSpace I (ι x)) (x : N) :
    GW.mixedTransvDL X Z_sec x = (L.ltrProj x (Damb.deriv Z_sec X x) : TangentSpace I (ι x)) := rfl

private theorem connScreen_eq (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.connScreen Z_sec X x =
      (L.screenTransvProj x (Damb.deriv Z_sec X x) : TangentSpace I (ι x)) := rfl

private theorem inducedConn_eq (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (X Y : Π x : N, TangentSpace I' x) (x : N) :
    GW.inducedConn X Y x =
      L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x) := rfl

private theorem shapeScreen_eq (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (Z_sec : Π x : N, TangentSpace I (ι x)) (X : Π x : N, TangentSpace I' x) (x : N) :
    GW.shapeScreen Z_sec X x = -L.tanProj x (Damb.deriv Z_sec X x) := rfl

/-- Every tangent vector `v ∈ T_z M` extends to a smooth local vector field around `z`. -/
private theorem exists_mdiffAt_tangent_eq (z : M) (v : TangentSpace I z) :
    ∃ X_ext : Π y : M, TangentSpace I y, MDiffAt (T% X_ext) z ∧ X_ext z = v := by
  let e := trivializationAt E (TangentSpace I) z
  let w : E := (e ⟨z, v⟩).2
  have hz : z ∈ e.baseSet := mem_baseSet_trivializationAt (F := E) (E := TangentSpace I) z
  have he_src : (⟨z, v⟩ : TotalSpace E (TangentSpace I)) ∈ e.source := e.mem_source.mpr hz
  refine ⟨fun y ↦ e.symmL ℝ y w, ?_, ?_⟩
  · have hcont : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (e.symmL ℝ y w)) z := by
      rw [Bundle.contMDiffAt_section_iff z]
      refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hz] with y hy
      dsimp only [e]
      rw [e.symmL_apply hy w, e.apply_mk_symm hy w]
    exact hcont.mdifferentiableAt (by simp)
  · have h1 : (⟨z, e.symm z w⟩ : TotalSpace E (TangentSpace I)) =
        e.toOpenPartialHomeomorph.symm (z, w) :=
      e.mk_symm hz w
    have h2 : (z, w) = e ⟨z, v⟩ := by
      ext
      · exact (e.coe_fst he_src).symm
      · rfl
    dsimp only
    rw [e.symmL_apply hz w]
    rw [h2] at h1
    exact congrArg TotalSpace.snd (h1.trans (e.left_inv he_src))

/-- Along an immersion `ι : N → M` into an indefinite Kaehler manifold, ambient covariant
differentiation commutes with `J` on locally extendable sections. -/
theorem deriv_J_eq_J_deriv (S : SASISubmanifold L hK)
    (Damb : PseudoRiemannian.AmbientDerivAlong (I' := I') g cov ι)
    {x : N} {U : Π y : N, TangentSpace I (ι y)}
    (hU : ∃ U_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% U_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, U y = U_ext (ι y))
    (X : Π y : N, TangentSpace I' y) :
    Damb.deriv (fun y ↦ J (ι y) (U y)) X x = J (ι x) (Damb.deriv U X x) := by
  let _ := S
  rcases hU with ⟨U_ext, hU_ext, hU_eq⟩
  rcases exists_mdiffAt_tangent_eq (I := I) (ι x) (mfderiv I' I ι x (X x)) with
    ⟨X_ext, hX_ext, hX_val⟩
  have hJU_ext : MDiffAt (T% (fun z : M ↦ J z (U_ext z))) (ι x) :=
    J.mdifferentiableAt_apply (b := id) hU_ext
  have hJU_eq : ∀ᶠ y in 𝓝 x, J (ι y) (U y) = J (ι y) (U_ext (ι y)) :=
    hU_eq.mono fun y hy ↦ by rw [hy]
  rw [Damb.deriv_comp_eq hJU_ext hJU_eq X, Damb.deriv_comp_eq hU_ext hU_eq X, ← hX_val,
    hK.parallel_J hX_ext hU_ext]

/-- **Structure Equations `(d)`, `(e)`, `(f)` (`main.tex:606-617`)**:
differentiating `J(dι Y) = dι(T Y) + w Y` along `X` and separating tangential, lightlike
transversal, and screen transversal components. -/
theorem kaehler_gauss_weingarten_decomp (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)) :
    (GW.inducedConn X (fun y ↦ S.tanJ y (Y y)) x - S.tanJ x (GW.inducedConn X Y x) =
      GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x +
        S.tanTransvJ x (GW.secondFF X Y x)) ∧
    (GW.mixedTransvDL X (fun y ↦ S.transvJ y (Y y)) x =
      (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) -
        GW.hL X (fun y ↦ S.tanJ y (Y y)) x) ∧
    (GW.hS X (fun y ↦ S.tanJ y (Y y)) x +
      GW.connScreen (fun y ↦ S.transvJ y (Y y)) X x -
      S.transvJ x (GW.inducedConn X Y x) -
      (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) = 0) := by
  have hLHS : Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (Y y))) X x =
      mfderiv I' I ι x
        (S.tanJ x (GW.inducedConn X Y x) + S.tanTransvJ x (GW.secondFF X Y x)) +
      (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) +
      (S.transvJ x (GW.inducedConn X Y x) +
        (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x))) := by
    rw [S.deriv_J_eq_J_deriv Damb hY X, GW.gauss_formula X Y x]
    have hsec : mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x =
        mfderiv I' I ι x (GW.inducedConn X Y x) + GW.secondFF X Y x := by
      simp only [secondFF_eq, add_assoc]
    rw [hsec]
    have hJadd : J (ι x) (mfderiv I' I ι x (GW.inducedConn X Y x) + GW.secondFF X Y x) =
        J (ι x) (mfderiv I' I ι x (GW.inducedConn X Y x)) + J (ι x) (GW.secondFF X Y x) :=
      map_add _ _ _
    rw [hJadd, S.J_mfderiv_eq_tanJ_add_transvJ x _]
    nth_rw 1 [S.J_eq_tanTransvJ_add_transvTransvJ x _]
    rw [transvTransvJ_apply, map_add]
    abel
  have hRHS : Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (Y y))) X x =
      mfderiv I' I ι x
        (GW.inducedConn X (fun y ↦ S.tanJ y (Y y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x) +
      (GW.hL X (fun y ↦ S.tanJ y (Y y)) x +
        GW.mixedTransvDL X (fun y ↦ S.transvJ y (Y y)) x) +
      (GW.hS X (fun y ↦ S.tanJ y (Y y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (Y y)) X x) := by
    have hfun : (fun y ↦ J (ι y) (mfderiv I' I ι y (Y y))) =
        (fun y ↦ mfderiv I' I ι y (S.tanJ y (Y y))) + (fun y ↦ S.transvJ y (Y y)) := by
      ext y
      exact S.J_mfderiv_eq_tanJ_add_transvJ y (Y y)
    rw [hfun, Damb.deriv_add, GW.gauss_formula X (fun y ↦ S.tanJ y (Y y)) x,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (Y y)) X x, map_sub]
    abel
  have heq := hRHS.symm.trans hLHS
  have huniq := L.decomp_unique
    (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x) (GW.mixedTransvDL_mem_ltr _ _ x))
    (L.ltrProj x _).2
    (Submodule.add_mem _ (GW.hS_mem_screenTransversal _ _ x)
      (GW.connScreen_mem_screenTransversal _ _ x))
    (Submodule.add_mem _ (S.transvJ_mem_screenTransversal x _) (L.screenTransvProj x _).2)
    heq
  rcases huniq with ⟨htan, hltr, hscr⟩
  refine ⟨?_, ?_, ?_⟩
  · calc GW.inducedConn X (fun y ↦ S.tanJ y (Y y)) x - S.tanJ x (GW.inducedConn X Y x)
        = (GW.inducedConn X (fun y ↦ S.tanJ y (Y y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x) -
          (S.tanJ x (GW.inducedConn X Y x) + S.tanTransvJ x (GW.secondFF X Y x)) +
          (GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x +
            S.tanTransvJ x (GW.secondFF X Y x)) := by abel
      _ = GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x +
            S.tanTransvJ x (GW.secondFF X Y x) := by rw [htan, sub_self, zero_add]
  · exact eq_sub_iff_add_eq'.mpr hltr
  · rw [sub_sub]
    exact sub_eq_zero.mpr hscr

/-- **Equation `(d)` (`main.tex:607`)**:
`(∇_X T) Y = A_{w Y} X + B h(X, Y)`. -/
theorem covDeriv_tanJ_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)) :
    GW.inducedConn X (fun y ↦ S.tanJ y (Y y)) x - S.tanJ x (GW.inducedConn X Y x) =
      GW.shapeScreen (fun y ↦ S.transvJ y (Y y)) X x +
        S.tanTransvJ x (GW.secondFF X Y x) :=
  (S.kaehler_gauss_weingarten_decomp GW hY).1

/-- **Equation `(e)` (`main.tex:609`)**:
`D^l(X, w Y) = ltrProj(J h(X, Y)) - h^l(X, T Y)`. -/
theorem mixedTransvDL_transvJ_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)) :
    GW.mixedTransvDL X (fun y ↦ S.transvJ y (Y y)) x =
      (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) -
        GW.hL X (fun y ↦ S.tanJ y (Y y)) x :=
  (S.kaehler_gauss_weingarten_decomp GW hY).2.1

/-- **Equation `(f)` (`main.tex:614-615`)**:
`h^s(X, T Y) + ∇^s_X (w Y) - w(∇_X Y) - screenTransvProj(J h(X, Y)) = 0`. -/
theorem hS_tanJ_add_connScreen_transvJ_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)) :
    GW.hS X (fun y ↦ S.tanJ y (Y y)) x +
      GW.connScreen (fun y ↦ S.transvJ y (Y y)) X x -
      S.transvJ x (GW.inducedConn X Y x) -
      (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) = 0 :=
  (S.kaehler_gauss_weingarten_decomp GW hY).2.2

omit [IsManifold I' ∞ N] in
/-- On `D^*`, `w v = J(dι v)`. -/
theorem transvJ_eq_J_mfderiv_of_mem_Dstar (S : SASISubmanifold L hK) (x : N)
    {v : TangentSpace I' x} (hv : v ∈ S.Dstar x) :
    S.transvJ x v = J (ι x) (mfderiv I' I ι x v) := by
  simp [transvJ_apply,
    L.screenTransvProj_of_mem_screenTransversal x (S.Dstar_antiInvariant x hv)]

omit [IsManifold I' ∞ N] in
/-- `T` preserves `Rad(TN)` (`T(Rad(TN)) ≤ Rad(TN)`). -/
theorem tanJ_mem_rad_of_mem_rad (S : SASISubmanifold L hK) (x : N)
    {ξ : TangentSpace I' x} (hξ : ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x) :
    S.tanJ x ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x := by
  rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
  have h1 : S.tanJ x ξ = η := by simp [tanJ_apply, hJξ]
  rwa [h1]

omit [IsManifold I' ∞ N] in
/-- `T` preserves `S(TN)` (`T(S(TN)) ≤ S(TN)`). -/
theorem tanJ_mem_screen_of_mem_screen (S : SASISubmanifold L hK) (x : N)
    {v : TangentSpace I' x} (hv : v ∈ L.screen x) :
    S.tanJ x v ∈ L.screen x := by
  have hv_mem : v ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hv
  rcases Submodule.mem_sup.mp hv_mem with ⟨v12, hv12, v34, hv34, rfl⟩
  rcases Submodule.mem_sup.mp hv12 with ⟨vd, hvd, vds, hwds, rfl⟩
  rw [map_add, map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rcases S.D_invariant x hvd with ⟨w, hw, hJw⟩
    have h1 : S.tanJ x vd = w := by simp [tanJ_apply, hJw]
    rw [h1]
    exact S.D_le_screen x hw
  · rw [S.tanJ_eq_zero_of_mem_Dstar x hwds]
    exact Submodule.zero_mem _
  · have h34 : S.tanJ x v34 ∈ S.Dplus x := S.tanJ_mem_Dplus x hv34
    rcases Submodule.mem_sup.mp h34 with ⟨a, ha, b, hb, hab⟩
    rw [← hab]
    exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)

omit [IsManifold I' ∞ N] in
/-- `B` maps `tr(T_x N) = ltr(T_x N) ⊔ S(T_x N^⊥)` into `S(T_x N)`. -/
theorem tanTransvJ_mem_screen_of_mem_tr (S : SASISubmanifold L hK) (x : N)
    {Ω : TangentSpace I (ι x)}
    (hΩ : Ω ∈ L.lightlikeTransversal x ⊔ L.screenTransversal x) :
    S.tanTransvJ x Ω ∈ L.screen x := by
  rcases Submodule.mem_sup.mp hΩ with ⟨N₁, hN₁, Z, hZ, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · simp [tanTransvJ_apply, L.tanProj_of_mem_ltr x (S.ltr_invariant x hN₁)]
  · have hC_ltr : (L.ltrProj x (J (ι x) Z) : TangentSpace I (ι x)) = 0 := by
      refine L.nondegenerate_rad_ltr_right x (L.ltrProj x _).2 fun ξ hξ ↦ ?_
      rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
      have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (J (ι x) Z)
      have h1 : g (ι x) (mfderiv I' I ι x ξ) (J (ι x) Z) = 0 := by
        rw [hK.apply_J_right (ι x) (mfderiv I' I ι x ξ) Z, hJξ]
        have h2 : g (ι x) Z (mfderiv I' I ι x η) = 0 :=
          L.screenTransversal_le_normal x hZ η
        rw [g.apply_comm] at h2
        rw [h2, neg_zero]
      rw [hd, map_add, map_add] at h1
      have htan0 : g (ι x) (mfderiv I' I ι x ξ) (mfderiv I' I ι x (L.tanProj x (J (ι x) Z))) = 0 :=
        (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ _
      have hscr0 : g (ι x) (mfderiv I' I ι x ξ)
          (L.screenTransvProj x (J (ι x) Z) : TangentSpace I (ι x)) = 0 := by
        rw [g.apply_comm]
        exact L.screenTransversal_le_normal x (L.screenTransvProj x _).2 ξ
      rw [htan0, hscr0, zero_add, add_zero] at h1
      exact h1
    have hrad_zero : (L.radProj x (S.tanTransvJ x Z) : TangentSpace I' x) = 0 := by
      refine L.nondegenerate_rad_ltr_left x (L.radProj x _).2 fun N₁ hN₁ ↦ ?_
      have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (J (ι x) Z)
      rw [hC_ltr, add_zero] at hd
      have h1 : g (ι x) (J (ι x) Z) N₁ = 0 := by
        rw [hK.apply_J_left (ι x) Z N₁]
        have h2 : g (ι x) Z (J (ι x) N₁) = 0 := by
          rw [g.apply_comm]
          exact L.ortho_ltr_screenTransversal x (N₁ := J (ι x) N₁) (S.ltr_invariant x hN₁) hZ
        rw [h2, neg_zero]
      rw [hd, map_add, add_apply] at h1
      have hscr0 : g (ι x) (L.screenTransvProj x (J (ι x) Z) : TangentSpace I (ι x)) N₁ = 0 := by
        rw [g.apply_comm]
        exact L.ortho_ltr_screenTransversal x hN₁ (L.screenTransvProj x _).2
      rw [hscr0, add_zero] at h1
      change g (ι x) (mfderiv I' I ι x (S.tanTransvJ x Z)) N₁ = 0 at h1
      rw [← L.radProj_add_screenProj x (S.tanTransvJ x Z), map_add, map_add, add_apply] at h1
      have hS_N1 : g (ι x) (mfderiv I' I ι x
          (L.screenProj x (S.tanTransvJ x Z) : TangentSpace I' x)) N₁ = 0 := by
        rw [g.apply_comm]
        exact L.ortho_ltr_screen x hN₁ (L.screenProj x _).2
      rw [hS_N1, add_zero] at h1
      exact h1
    have hsum := L.radProj_add_screenProj x (S.tanTransvJ x Z)
    rw [hrad_zero, zero_add] at hsum
    rw [← hsum]
    exact (L.screenProj x _).2

omit [IsManifold I' ∞ N] in
/-- Characterization of `v ∈ D'' = D_0 ⊕ D_1`: `v ∈ D''` if and only if `T v ∈ D''` and
`w v ∈ μ`. -/
theorem mem_Dplus_iff_tanJ_mem_Dplus_and_transvJ_mem_mu (S : SASISubmanifold L hK) (x : N)
    (v : TangentSpace I' x) :
    v ∈ S.Dplus x ↔ S.tanJ x v ∈ S.Dplus x ∧ S.transvJ x v ∈ S.mu x := by
  refine ⟨fun hv ↦ ⟨S.tanJ_mem_Dplus x hv, S.transvJ_mem_mu x hv⟩, fun ⟨hTv, hwv⟩ ↦ ?_⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x v with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  have hu2_zero : u₂ = 0 := by
    have hw_eq : S.transvJ x (u₁ + u₂ + u₃) =
        J (ι x) (mfderiv I' I ι x u₂) + S.transvJ x u₃ := by
      rw [map_add, map_add, S.transvJ_eq_zero_of_mem_Dprime x hu₁,
        S.transvJ_eq_J_mfderiv_of_mem_Dstar x hu₂, zero_add]
    have hJ2_mu : J (ι x) (mfderiv I' I ι x u₂) ∈ S.mu x := by
      have heq : J (ι x) (mfderiv I' I ι x u₂) =
          S.transvJ x (u₁ + u₂ + u₃) - S.transvJ x u₃ := eq_sub_of_add_eq hw_eq.symm
      rw [heq]
      exact Submodule.sub_mem _ hwv (S.transvJ_mem_mu x hu₃)
    -- Show `u₂` is `ρ`-orthogonal to `S(TN)` by Kaehler Hermitian compatibility
    have hortho : ∀ w ∈ L.screen x,
        PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w = 0 := by
      intro w hw
      have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
      rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
      rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
      rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
      have hd0 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ wd = 0 := by
        rw [(PseudoRiemannian.inducedMetric_symm g ι x).eq]
        exact S.ortho_D_Dstar x hwd hu₂
      have h0 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w0 = 0 :=
        S.ortho_Dstar_D0 x hu₂ hw0'
      have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w1 = 0 :=
        S.ortho_Dstar_D1 x hu₂ hw1'
      have hds0 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ wds = 0 := by
        rcases Submodule.mem_sup.mp hJ2_mu with ⟨Z2, hZ2, Z3, hZ3, hZ23⟩
        have hherm : g (ι x) (J (ι x) (mfderiv I' I ι x u₂)) (J (ι x) (mfderiv I' I ι x wds)) =
            g (ι x) (mfderiv I' I ι x u₂) (mfderiv I' I ι x wds) :=
          hK.hermitian (ι x) _ _
        rw [← hZ23, map_add, add_apply] at hherm
        have hZ2_ortho : g (ι x) Z2 (J (ι x) (mfderiv I' I ι x wds)) = 0 := by
          rw [hK.apply_J_right (ι x) Z2 (mfderiv I' I ι x wds)]
          rcases Submodule.mem_sup.mp (S.J_D2_subset x hZ2) with ⟨_, ⟨a0, ha0, rfl⟩, b3, hb3, hsum2⟩
          rw [← hsum2, map_add, add_apply]
          have ha0' : g (ι x) (mfderiv I' I ι x a0) (mfderiv I' I ι x wds) = 0 := by
            change PseudoRiemannian.inducedMetric (I' := I') g ι x a0 wds = 0
            rw [(PseudoRiemannian.inducedMetric_symm g ι x).eq]
            exact S.ortho_Dstar_D0 x hwds ha0
          have hb3' : g (ι x) b3 (mfderiv I' I ι x wds) = 0 :=
            L.screenTransversal_le_normal x (S.D3_le_screenTransversal x hb3) wds
          simp only [ContinuousLinearMap.coe_coe, ha0', hb3', add_zero, neg_zero]
        have hZ3_ortho : g (ι x) Z3 (J (ι x) (mfderiv I' I ι x wds)) = 0 := by
          rw [hK.apply_J_right (ι x) Z3 (mfderiv I' I ι x wds)]
          rcases Submodule.mem_sup.mp (S.J_D3_subset x hZ3) with ⟨_, ⟨a1, ha1, rfl⟩, b2, hb2, hsum3⟩
          rw [← hsum3, map_add, add_apply]
          have ha1' : g (ι x) (mfderiv I' I ι x a1) (mfderiv I' I ι x wds) = 0 := by
            change PseudoRiemannian.inducedMetric (I' := I') g ι x a1 wds = 0
            rw [(PseudoRiemannian.inducedMetric_symm g ι x).eq]
            exact S.ortho_Dstar_D1 x hwds ha1
          have hb2' : g (ι x) b2 (mfderiv I' I ι x wds) = 0 :=
            L.screenTransversal_le_normal x (S.D2_le_screenTransversal x hb2) wds
          simp only [ContinuousLinearMap.coe_coe, ha1', hb2', add_zero, neg_zero]
        rw [hZ2_ortho, hZ3_ortho, add_zero] at hherm
        exact hherm.symm
      simp only [map_add, hd0, hds0, h0, h1, add_zero]
    exact L.eq_zero_of_mem_screen_of_ortho x (S.Dstar_le_screen x hu₂) hortho
  have hu1_zero : u₁ = 0 := by
    have hT1_Dplus : S.tanJ x u₁ ∈ S.Dplus x := by
      have heq : S.tanJ x u₁ = S.tanJ x (u₁ + u₂ + u₃) - S.tanJ x u₃ := by
        rw [map_add, map_add, hu2_zero, map_zero, add_zero]
        abel
      rw [heq]
      exact Submodule.sub_mem _ hTv (S.tanJ_mem_Dplus x hu₃)
    have hT1_Dprime : S.tanJ x u₁ ∈ S.Dprime x := by
      rcases S.Dprime_invariant x hu₁ with ⟨w, hw, hJw⟩
      have : S.tanJ x u₁ = w := by simp [tanJ_apply, hJw]
      rwa [this]
    have hT1_zero : S.tanJ x u₁ = 0 := by
      rcases Submodule.mem_sup.mp hT1_Dprime with ⟨d, hd, ξ, hξ, hdξ⟩
      have hξ0 : ξ = 0 := by
        have hmem : ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x := by
          refine ⟨hξ, ?_⟩
          have heq : ξ = S.tanJ x u₁ - d := eq_sub_of_add_eq' hdξ
          rw [heq]
          refine Submodule.sub_mem _ ?_ (S.D_le_screen x hd)
          rcases Submodule.mem_sup.mp hT1_Dplus with ⟨a, ha, b, hb, hab⟩
          rw [← hab]
          exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
        rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      rw [hξ0, add_zero] at hdξ
      have hd0 : d = 0 := by
        apply L.eq_zero_of_mem_screen_of_ortho x (S.D_le_screen x hd)
        intro w hw
        have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
        rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
        rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
        rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
        have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wd = 0 := by
          rw [hdξ]
          rcases Submodule.mem_sup.mp hT1_Dplus with ⟨a, ha, b, hb, hab⟩
          rw [← hab]
          simp only [map_add, LinearMap.add_apply]
          rw [(PseudoRiemannian.inducedMetric_symm g ι x).eq, S.ortho_D_D0 x hwd ha,
            (PseudoRiemannian.inducedMetric_symm g ι x).eq, S.ortho_D_D1 x hwd hb, add_zero]
        have h2 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wds = 0 :=
          S.ortho_D_Dstar x hd hwds
        have h3 : PseudoRiemannian.inducedMetric (I' := I') g ι x d w0 = 0 :=
          S.ortho_D_D0 x hd hw0'
        have h4 : PseudoRiemannian.inducedMetric (I' := I') g ι x d w1 = 0 :=
          S.ortho_D_D1 x hd hw1'
        simp only [map_add, h1, h2, h3, h4, add_zero]
      rw [← hdξ, hd0]
    have hu1_Dstar : u₁ ∈ S.Dstar x := (S.tanJ_eq_zero_iff_mem_Dstar x u₁).mp hT1_zero
    have hu1_Dprime : u₁ ∈ S.Dprime x := hu₁
    -- `D' ⊓ D^* = ⊥`
    rcases Submodule.mem_sup.mp hu1_Dprime with ⟨d, hd, ξ, hξ, hdξ⟩
    have hξ0 : ξ = 0 := by
      have hmem : ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x := by
        refine ⟨hξ, ?_⟩
        have heq : ξ = u₁ - d := eq_sub_of_add_eq' hdξ
        rw [heq]
        exact Submodule.sub_mem _ (S.Dstar_le_screen x hu1_Dstar) (S.D_le_screen x hd)
      rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hξ0, add_zero] at hdξ
    have hd0 : d = 0 := by
      apply L.eq_zero_of_mem_screen_of_ortho x (S.D_le_screen x hd)
      intro w hw
      have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
      rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
      rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
      rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
      have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wd = 0 := by
        rw [hdξ, (PseudoRiemannian.inducedMetric_symm g ι x).eq]
        exact S.ortho_D_Dstar x hwd hu1_Dstar
      have h2 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wds = 0 :=
        S.ortho_D_Dstar x hd hwds
      have h3 : PseudoRiemannian.inducedMetric (I' := I') g ι x d w0 = 0 :=
        S.ortho_D_D0 x hd hw0'
      have h4 : PseudoRiemannian.inducedMetric (I' := I') g ι x d w1 = 0 :=
        S.ortho_D_D1 x hd hw1'
      simp only [map_add, h1, h2, h3, h4, add_zero]
    rw [← hdξ, hd0]
  rw [hu1_zero, hu2_zero, zero_add, zero_add]
  exact hu₃

/-- **Equation `(h)` (`main.tex:687`)**: for `X ∈ Γ(TN)` and `Y ∈ Γ(Rad(TN))` with
`dι(JY_tan) = J(dι Y)`,
`∇_X Y = T(A^*_{JY_tan} X - ∇^{*t}_X JY_tan) - B h(X, JY_tan)`. -/
theorem inducedConn_rad_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y JY_tan : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hJY_eq : ∀ y : N, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) :
    GW.inducedConn X Y x =
      S.tanJ x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x) -
        S.tanTransvJ x (GW.secondFF X JY_tan x) := by
  have h1 : Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x =
      -J (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (JY_tan y)) X x) := by
    have hJ : (fun y ↦ mfderiv I' I ι y (Y y)) =
        -(fun y ↦ J (ι y) (J (ι y) (mfderiv I' I ι y (Y y)))) := by
      ext y
      simp [J.apply_apply]
    have hJ2 : (fun y ↦ J (ι y) (J (ι y) (mfderiv I' I ι y (Y y)))) =
        (fun y ↦ J (ι y) (mfderiv I' I ι y (JY_tan y))) := by
      ext y
      rw [hJY_eq y]
    have hJY_ext : ∃ JY_ext : Π z : M, TangentSpace I z,
        MDiffAt (T% JY_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (JY_tan y) = JY_ext (ι y) := by
      rcases hY with ⟨Y_ext, hY_ext, hY_loc⟩
      refine ⟨fun z ↦ J z (Y_ext z), J.mdifferentiableAt_apply (b := id) hY_ext, ?_⟩
      filter_upwards [hY_loc] with y hy
      rw [hJY_eq y, hy]
    calc Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x
        = Damb.deriv (-(fun y ↦ J (ι y) (mfderiv I' I ι y (JY_tan y)))) X x := by
            rw [hJ, hJ2]
      _ = -Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (JY_tan y))) X x := by
            have hneg := Damb.deriv_smul (-1 : ℝ)
              (fun y ↦ J (ι y) (mfderiv I' I ι y (JY_tan y))) X x
            simpa using hneg
      _ = -J (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (JY_tan y)) X x) := by
            rw [S.deriv_J_eq_J_deriv Damb hJY_ext X]
  rw [GW.gauss_formula X Y x, GW.gauss_formula X JY_tan x, GW.rad_weingarten JY_tan X x] at h1
  have hsec : mfderiv I' I ι x (-GW.radShape JY_tan X x + GW.radTransvConn JY_tan X x) +
      GW.hL X JY_tan x + GW.hS X JY_tan x =
      -(mfderiv I' I ι x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x)) +
        GW.secondFF X JY_tan x := by
    simp only [secondFF_eq, map_sub, map_add, map_neg]
    abel
  have hJlin : J (ι x) (-(mfderiv I' I ι x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x)) +
      GW.secondFF X JY_tan x) =
      -(J (ι x) (mfderiv I' I ι x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x))) +
      J (ι x) (GW.secondFF X JY_tan x) := by
    dsimp only
    rw [map_add (J.toEndomorphism (ι x)) _ _, map_neg (J.toEndomorphism (ι x)) _]
  rw [hsec, hJlin, neg_add, neg_neg,
    S.J_mfderiv_eq_tanJ_add_transvJ x _, S.J_eq_tanTransvJ_add_transvTransvJ x _,
    transvTransvJ_apply] at h1
  have hrearr : mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x =
      mfderiv I' I ι x
        (S.tanJ x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x) -
          S.tanTransvJ x (GW.secondFF X JY_tan x)) +
      (-(L.ltrProj x (J (ι x) (GW.secondFF X JY_tan x)) : TangentSpace I (ι x))) +
      (S.transvJ x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x) -
        (L.screenTransvProj x (J (ι x) (GW.secondFF X JY_tan x)) : TangentSpace I (ι x))) := by
    rw [map_sub]
    calc mfderiv I' I ι x (GW.inducedConn X Y x) + GW.hL X Y x + GW.hS X Y x
        = mfderiv I' I ι x (S.tanJ x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x)) +
            S.transvJ x (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x) +
            -(mfderiv I' I ι x (S.tanTransvJ x (GW.secondFF X JY_tan x)) +
              ((L.ltrProj x (J (ι x) (GW.secondFF X JY_tan x)) : TangentSpace I (ι x)) +
                (L.screenTransvProj x (J (ι x) (GW.secondFF X JY_tan x)) :
                  TangentSpace I (ι x)))) := h1
      _ = _ := by abel
  exact (L.decomp_unique (GW.hL_mem_ltr X Y x) (Submodule.neg_mem _ (L.ltrProj x _).2)
    (GW.hS_mem_screenTransversal X Y x)
    (Submodule.sub_mem _ (S.transvJ_mem_screenTransversal x _) (L.screenTransvProj x _).2)
    hrearr).1

/-- Differentiable tangent vector fields along `ι` admit local differentiable ambient
extensions at every point `x : N`. -/
abbrev DiffSectionExtendable (_S : SASISubmanifold L hK) : Prop :=
  ∀ (x : N) (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
    ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y)

/-- A tangent distribution `D` admits local differentiable sections passing through every
fiber vector. -/
abbrev SubbundleSmoothExt (_S : SASISubmanifold L hK)
    (D : Π y : N, Submodule ℝ (TangentSpace I' y)) : Prop :=
  ∀ (x : N) (v : TangentSpace I' x), v ∈ D x →
    ∃ Y : Π y : N, TangentSpace I' y,
      MDiffAt (T% Y) x ∧ (∀ y, Y y ∈ D y) ∧ Y x = v

/-- **Sharp characterization of metricity (`Theorem \label{A}`, exact version)**:
`∇` is a metric connection (equivalently `Rad(TN)` is parallel) if and only if
`T(A^*_{JY} X) = B h(X, JY)` for all differentiable `X ∈ Γ(TN)` and `Y ∈ Γ(Rad(TN))`. -/
theorem isMetricConnection_iff_tanJ_radShape_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : S.DiffSectionExtendable)
    (hrad_J_ext : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
      ∃ JY_tan : Π y : N, TangentSpace I' y,
        MDiffAt (T% JY_tan) x ∧
          ∀ y, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
        GW.inducedConn X Y x ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x) ↔
      (∀ (X Y JY_tan : Π y : N, TangentSpace I' y),
        MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% JY_tan) x →
        (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
        (∀ y, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) →
        S.tanJ x (GW.radShape JY_tan X x) = S.tanTransvJ x (GW.secondFF X JY_tan x)) := by
  have hmem_rad_iff : ∀ (X Y JY_tan : Π y : N, TangentSpace I' y),
      MDiffAt (T% Y) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
      (∀ y, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) →
      (GW.inducedConn X Y x ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ↔
        S.tanJ x (GW.radShape JY_tan X x) = S.tanTransvJ x (GW.secondFF X JY_tan x)) := by
    intro X Y JY_tan hY_diff _ hJY
    rw [S.inducedConn_rad_eq GW (hdiff x Y hY_diff) hJY, map_sub]
    have hrad_term : S.tanJ x (GW.radTransvConn JY_tan X x) ∈
        PseudoRiemannian.radicalDistribution (I' := I') g ι x :=
      S.tanJ_mem_rad_of_mem_rad x (GW.radTransvConn_mem_rad JY_tan X x)
    have hscr_term : S.tanJ x (GW.radShape JY_tan X x) -
        S.tanTransvJ x (GW.secondFF X JY_tan x) ∈ L.screen x := by
      refine Submodule.sub_mem _
        (S.tanJ_mem_screen_of_mem_screen x (GW.radShape_mem_screen JY_tan X x))
        (S.tanTransvJ_mem_screen_of_mem_tr x ?_)
      exact Submodule.add_mem _ (Submodule.mem_sup_left (GW.hL_mem_ltr _ _ x))
        (Submodule.mem_sup_right (GW.hS_mem_screenTransversal _ _ x))
    have hrew : S.tanJ x (GW.radShape JY_tan X x) - S.tanJ x (GW.radTransvConn JY_tan X x) -
        S.tanTransvJ x (GW.secondFF X JY_tan x) =
        (-S.tanJ x (GW.radTransvConn JY_tan X x)) +
          (S.tanJ x (GW.radShape JY_tan X x) - S.tanTransvJ x (GW.secondFF X JY_tan x)) := by
      abel
    rw [hrew]
    refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
    · have hsub : S.tanJ x (GW.radShape JY_tan X x) - S.tanTransvJ x (GW.secondFF X JY_tan x) ∈
          PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x := by
        refine ⟨?_, hscr_term⟩
        have hdiff_rad := Submodule.add_mem _ hmem hrad_term
        simpa using hdiff_rad
      rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    · rw [sub_eq_zero.mpr heq, add_zero]
      exact Submodule.neg_mem _ hrad_term
  refine ⟨fun hrad X Y JY_tan hX_diff hY_diff _ hY hJY ↦
      (hmem_rad_iff X Y JY_tan hY_diff hY hJY).mp (hrad X Y hX_diff hY_diff hY),
    fun hcond X Y hX_diff hY_diff hY ↦ ?_⟩
  rcases hrad_J_ext Y hY_diff hY with ⟨JY_tan, hJY_diff, hJY⟩
  exact (hmem_rad_iff X Y JY_tan hY_diff hY hJY).mpr
    (hcond X Y JY_tan hX_diff hY_diff hJY_diff hY hJY)

/-- **Theorem 2 (`\label{A}`, `main.tex:654-664`)**:
`∇` is a metric connection (equivalently `Rad(TN)` is parallel: `∇_X Y ∈ Γ(Rad(TN))` for all
`X ∈ Γ(TN)` and `Y ∈ Γ(Rad(TN))`) if and only if for all differentiable `X ∈ Γ(TN)` and
`Y ∈ Γ(Rad(TN))`, `(A^*_{\overline{J} Y} X - \nabla^{*t}_X \overline{J} Y)` belongs to
`\Gamma(\mathrm{Rad}(TN))` and `B h(X, \overline{J} Y) = 0`. -/
theorem isMetricConnection_iff_radShape_sub_radTransvConn_mem_rad (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : S.DiffSectionExtendable)
    (hrad_J_ext : ∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
      ∃ JY_tan : Π y : N, TangentSpace I' y,
        MDiffAt (T% JY_tan) x ∧
          ∀ y, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
        GW.inducedConn X Y x ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x) ↔
      (∀ (X Y JY_tan : Π y : N, TangentSpace I' y),
        MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% JY_tan) x →
        (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
        (∀ y, mfderiv I' I ι y (JY_tan y) = J (ι y) (mfderiv I' I ι y (Y y))) →
        (GW.radShape JY_tan X x - GW.radTransvConn JY_tan X x ∈
          PseudoRiemannian.radicalDistribution (I' := I') g ι x) ∧
        S.tanTransvJ x (GW.secondFF X JY_tan x) = 0) := by
  refine ⟨fun hrad X Y JY_tan hX_diff hY_diff hJY_diff hY hJY ↦ ?_, fun hcond ↦ ?_⟩
  · have hJY_rad : ∀ y, JY_tan y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y := by
      intro y
      rcases S.rad_invariant y (hY y) with ⟨η, hη, hJη⟩
      have hinj : JY_tan y = η := L.mfderiv_injective y ((hJY y).trans hJη)
      rwa [hinj]
    have hconn_rad := hrad X JY_tan hX_diff hJY_diff hJY_rad
    rw [GW.rad_weingarten JY_tan X x] at hconn_rad
    have hA_rad : GW.radShape JY_tan X x ∈
        PseudoRiemannian.radicalDistribution (I' := I') g ι x := by
      have hneg := Submodule.sub_mem _ (GW.radTransvConn_mem_rad JY_tan X x) hconn_rad
      simpa using hneg
    have hA_zero : GW.radShape JY_tan X x = 0 := by
      have hmem : GW.radShape JY_tan X x ∈
          PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x :=
        ⟨hA_rad, GW.radShape_mem_screen JY_tan X x⟩
      rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨?_, ?_⟩
    · rw [hA_zero, zero_sub]
      exact Submodule.neg_mem _ (GW.radTransvConn_mem_rad JY_tan X x)
    · have htan := (S.isMetricConnection_iff_tanJ_radShape_eq GW x hdiff hrad_J_ext).mp hrad
        X Y JY_tan hX_diff hY_diff hJY_diff hY hJY
      rw [hA_zero, map_zero] at htan
      exact htan.symm
  · refine (S.isMetricConnection_iff_tanJ_radShape_eq GW x hdiff hrad_J_ext).mpr
      fun X Y JY_tan hX_diff hY_diff hJY_diff hY hJY ↦ ?_
    rcases hcond X Y JY_tan hX_diff hY_diff hJY_diff hY hJY with ⟨hrad_sub, hB0⟩
    have hA_rad : GW.radShape JY_tan X x ∈
        PseudoRiemannian.radicalDistribution (I' := I') g ι x := by
      have := Submodule.add_mem _ hrad_sub (GW.radTransvConn_mem_rad JY_tan X x)
      simpa using this
    have hA_zero : GW.radShape JY_tan X x = 0 := by
      have hmem : GW.radShape JY_tan X x ∈
          PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x :=
        ⟨hA_rad, GW.radShape_mem_screen JY_tan X x⟩
      rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hA_zero, map_zero, hB0]

/-- **Theorem 3 (`main.tex:698-706`)**:
on a SASI-lightlike submanifold, `D' = D ⊕_⊥ Rad(TN)` is integrable (involutive) if and only if
`h(X, T Y) = h(T X, Y)` (equivalently `h(X, \overline{J} Y) = h(\overline{J} X, Y)`) for all
differentiable sections `X, Y ∈ Γ(D')`. -/
theorem isInvolutive_Dprime_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (hdiff : S.DiffSectionExtendable)
    (hT_mdiff : ∀ {x : N} {X : Π y : N, TangentSpace I' y},
      MDiffAt (T% X) x → MDiffAt (T% (fun y ↦ S.tanJ y (X y))) x) :
    TauCeti.IsInvolutiveDistribution I' S.Dprime ↔
      ∀ ⦃U : Set N⦄, IsOpen U → ∀ ⦃X Y : Π y : N, TangentSpace I' y⦄,
        MDiff[U] (T% X) → MDiff[U] (T% Y) →
        (∀ y ∈ U, X y ∈ S.Dprime y) → (∀ y ∈ U, Y y ∈ S.Dprime y) →
        ∀ x ∈ U, GW.secondFF X (fun y ↦ S.tanJ y (Y y)) x =
          GW.secondFF (fun y ↦ S.tanJ y (X y)) Y x := by
  have hD0 : ∀ (X : Π y : N, TangentSpace I' y) (x : N), Damb.deriv 0 X x = 0 := fun X x ↦ by
    simpa using Damb.deriv_smul (0 : ℝ) 0 X x
  have hD_ev : ∀ {x : N} {W : Π y : N, TangentSpace I (ι y)} (X : Π y : N, TangentSpace I' y),
      (∀ᶠ y in 𝓝 x, W y = 0) → Damb.deriv W X x = 0 := by
    intro x W X hW0
    have h0_mdiff : MDiffAt (T% (0 : Π z : M, TangentSpace I z)) (ι x) :=
      (Bundle.contMDiffAt_zeroSection ℝ
        (fun z : M ↦ TangentSpace I z) (n := ∞)).mdifferentiableAt (by simp)
    rw [Damb.deriv_comp_eq (U_ext := 0) h0_mdiff (by simpa using hW0),
      ← Damb.deriv_comp_eq (U := 0) (U_ext := 0) h0_mdiff (by simp), hD0]
  have hkey : ∀ {x : N} {X Y : Π y : N, TangentSpace I' y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ᶠ y in 𝓝 x, X y ∈ S.Dprime y) → (∀ᶠ y in 𝓝 x, Y y ∈ S.Dprime y) →
      S.transvJ x (mlieBracket I' X Y x) =
        GW.secondFF X (fun y ↦ S.tanJ y (Y y)) x -
          GW.secondFF (fun y ↦ S.tanJ y (X y)) Y x := by
    intro x X Y hX hY hXD hYD
    have hwX : ∀ᶠ y in 𝓝 x, (S.transvJ y (X y) : TangentSpace I (ι y)) = 0 :=
      hXD.mono fun y hy ↦ by simp [S.transvJ_eq_zero_of_mem_Dprime y hy]
    have hwY : ∀ᶠ y in 𝓝 x, (S.transvJ y (Y y) : TangentSpace I (ι y)) = 0 :=
      hYD.mono fun y hy ↦ by simp [S.transvJ_eq_zero_of_mem_Dprime y hy]
    have heY := S.mixedTransvDL_transvJ_eq GW (X := X) (Y := Y) (hdiff x Y hY)
    have hfY := S.hS_tanJ_add_connScreen_transvJ_eq GW (X := X) (Y := Y) (hdiff x Y hY)
    have heX := S.mixedTransvDL_transvJ_eq GW (X := Y) (Y := X) (hdiff x X hX)
    have hfX := S.hS_tanJ_add_connScreen_transvJ_eq GW (X := Y) (Y := X) (hdiff x X hX)
    have hDlY : GW.mixedTransvDL X (fun y ↦ S.transvJ y (Y y)) x = 0 := by
      rw [mixedTransvDL_eq, hD_ev X hwY, map_zero, Submodule.coe_zero]
    have hCsY : GW.connScreen (fun y ↦ S.transvJ y (Y y)) X x = 0 := by
      rw [connScreen_eq, hD_ev X hwY, map_zero, Submodule.coe_zero]
    have hDlX : GW.mixedTransvDL Y (fun y ↦ S.transvJ y (X y)) x = 0 := by
      rw [mixedTransvDL_eq, hD_ev Y hwX, map_zero, Submodule.coe_zero]
    have hCsX : GW.connScreen (fun y ↦ S.transvJ y (X y)) Y x = 0 := by
      rw [connScreen_eq, hD_ev Y hwX, map_zero, Submodule.coe_zero]
    rw [hDlY] at heY
    rw [hCsY] at hfY
    rw [hDlX] at heX
    rw [hCsX] at hfX
    have hw_XY : S.transvJ x (GW.inducedConn X Y x) =
        GW.secondFF X (fun y ↦ S.tanJ y (Y y)) x -
          S.transvTransvJ x (GW.secondFF X Y x) := by
      have h1 : GW.hL X (fun y ↦ S.tanJ y (Y y)) x =
          (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) := by
        calc GW.hL X (fun y ↦ S.tanJ y (Y y)) x
            = (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) -
                ((L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) -
                  GW.hL X (fun y ↦ S.tanJ y (Y y)) x) := by abel
          _ = (L.ltrProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) := by
                rw [← heY, sub_zero]
      have h2 : S.transvJ x (GW.inducedConn X Y x) =
          GW.hS X (fun y ↦ S.tanJ y (Y y)) x -
            (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) := by
        calc S.transvJ x (GW.inducedConn X Y x)
            = (GW.hS X (fun y ↦ S.tanJ y (Y y)) x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x))) -
              (GW.hS X (fun y ↦ S.tanJ y (Y y)) x + 0 -
                S.transvJ x (GW.inducedConn X Y x) -
                (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x))) := by
                  abel
          _ = GW.hS X (fun y ↦ S.tanJ y (Y y)) x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF X Y x)) : TangentSpace I (ι x)) := by
                  rw [hfY, sub_zero]
      rw [transvTransvJ_apply, ← h1, h2]
      simp only [secondFF_eq]
      abel
    have hw_YX : S.transvJ x (GW.inducedConn Y X x) =
        GW.secondFF Y (fun y ↦ S.tanJ y (X y)) x -
          S.transvTransvJ x (GW.secondFF Y X x) := by
      have h1 : GW.hL Y (fun y ↦ S.tanJ y (X y)) x =
          (L.ltrProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) := by
        calc GW.hL Y (fun y ↦ S.tanJ y (X y)) x
            = (L.ltrProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) -
                ((L.ltrProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) -
                  GW.hL Y (fun y ↦ S.tanJ y (X y)) x) := by abel
          _ = (L.ltrProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) := by
                rw [← heX, sub_zero]
      have h2 : S.transvJ x (GW.inducedConn Y X x) =
          GW.hS Y (fun y ↦ S.tanJ y (X y)) x -
            (L.screenTransvProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) := by
        calc S.transvJ x (GW.inducedConn Y X x)
            = (GW.hS Y (fun y ↦ S.tanJ y (X y)) x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x))) -
              (GW.hS Y (fun y ↦ S.tanJ y (X y)) x + 0 -
                S.transvJ x (GW.inducedConn Y X x) -
                (L.screenTransvProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x))) := by
                  abel
          _ = GW.hS Y (fun y ↦ S.tanJ y (X y)) x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF Y X x)) : TangentSpace I (ι x)) := by
                  rw [hfX, sub_zero]
      rw [transvTransvJ_apply, ← h1, h2]
      simp only [secondFF_eq]
      abel
    have hsec_symm : GW.secondFF X Y x = GW.secondFF Y X x := by
      simp only [secondFF_eq,
        GW.hL_symm hX hY, GW.hS_symm hX hY]
    have hTX_diff : MDiffAt (T% (fun y ↦ S.tanJ y (X y))) x := hT_mdiff hX
    rw [← GW.inducedConn_sub_inducedConn_eq_mlieBracket hX hY, map_sub, hw_XY, hw_YX, hsec_symm]
    have hsec_TX : GW.secondFF Y (fun y ↦ S.tanJ y (X y)) x =
        GW.secondFF (fun y ↦ S.tanJ y (X y)) Y x := by
      simp only [secondFF_eq,
        GW.hL_symm hY hTX_diff, GW.hS_symm hY hTX_diff]
    rw [hsec_TX]
    abel
  rw [TauCeti.isInvolutiveDistribution_iff]
  refine ⟨fun hinv U hU X Y hX hY hXD hYD x hx ↦ ?_, fun hcond U hU X Y hX hY hXD hYD x hx ↦ ?_⟩
  · have hX_at := hX.mdifferentiableAt (hU.mem_nhds hx)
    have hY_at := hY.mdifferentiableAt (hU.mem_nhds hx)
    have hXD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hXD
    have hYD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hYD
    have hbr := (S.transvJ_eq_zero_iff_mem_Dprime _ _).mpr (hinv hU hX hY hXD hYD x hx)
    rw [hkey hX_at hY_at hXD_ev hYD_ev, sub_eq_zero] at hbr
    exact hbr
  · have hX_at := hX.mdifferentiableAt (hU.mem_nhds hx)
    have hY_at := hY.mdifferentiableAt (hU.mem_nhds hx)
    have hXD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hXD
    have hYD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hYD
    refine (S.transvJ_eq_zero_iff_mem_Dprime _ _).mp ?_
    rw [hkey hX_at hY_at hXD_ev hYD_ev, sub_eq_zero]
    exact hcond hU hX hY hXD hYD x hx

/-- **Theorem 4 (`main.tex:728-736`)**:
on a SASI-lightlike submanifold, `D^*` is integrable (involutive) if and only if
`A_{\overline{J} V} W = A_{\overline{J} W} V` for all differentiable sections `V, W ∈ Γ(D^*)`. -/
theorem isInvolutive_Dstar_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (hdiff : S.DiffSectionExtendable) :
    TauCeti.IsInvolutiveDistribution I' S.Dstar ↔
      ∀ ⦃U : Set N⦄, IsOpen U → ∀ ⦃V W : Π y : N, TangentSpace I' y⦄,
        MDiff[U] (T% V) → MDiff[U] (T% W) →
        (∀ y ∈ U, V y ∈ S.Dstar y) → (∀ y ∈ U, W y ∈ S.Dstar y) →
        ∀ x ∈ U,
          GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) W x =
            GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) V x := by
  have hD0 : ∀ (X : Π y : N, TangentSpace I' y) (x : N), Damb.deriv 0 X x = 0 := fun X x ↦ by
    simpa using Damb.deriv_smul (0 : ℝ) 0 X x
  have hD_ev : ∀ {x : N} {W : Π y : N, TangentSpace I (ι y)} (X : Π y : N, TangentSpace I' y),
      (∀ᶠ y in 𝓝 x, W y = 0) → Damb.deriv W X x = 0 := by
    intro x W X hW0
    have h0_mdiff : MDiffAt (T% (0 : Π z : M, TangentSpace I z)) (ι x) :=
      (Bundle.contMDiffAt_zeroSection ℝ
        (fun z : M ↦ TangentSpace I z) (n := ∞)).mdifferentiableAt (by simp)
    rw [Damb.deriv_comp_eq (U_ext := 0) h0_mdiff (by simpa using hW0),
      ← Damb.deriv_comp_eq (U := 0) (U_ext := 0) h0_mdiff (by simp), hD0]
  have hD_congr : ∀ {x : N} {W₁ W₂ : Π y : N, TangentSpace I (ι y)}
      (X : Π y : N, TangentSpace I' y),
      (∀ᶠ y in 𝓝 x, W₁ y = W₂ y) → Damb.deriv W₁ X x = Damb.deriv W₂ X x := by
    intro x W₁ W₂ X hW
    have hsub : ∀ᶠ y in 𝓝 x, (W₁ - W₂) y = 0 := hW.mono fun y hy ↦ sub_eq_zero.mpr hy
    have h0 := hD_ev X hsub
    have hadd := Damb.deriv_add (W₁ - W₂) W₂ X x
    have heq : (W₁ - W₂) + W₂ = W₁ := sub_add_cancel W₁ W₂
    rw [heq, h0, zero_add] at hadd
    exact hadd
  have hkey : ∀ {x : N} {V W : Π y : N, TangentSpace I' y},
      MDiffAt (T% V) x → MDiffAt (T% W) x →
      (∀ᶠ y in 𝓝 x, V y ∈ S.Dstar y) → (∀ᶠ y in 𝓝 x, W y ∈ S.Dstar y) →
      S.tanJ x (mlieBracket I' V W x) =
        GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) W x -
          GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) V x := by
    intro x V W hV hW hVD hWD
    have hTV_ev : ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (S.tanJ y (V y)) = 0 :=
      hVD.mono fun y hy ↦ by simp [S.tanJ_eq_zero_of_mem_Dstar y hy]
    have hTW_ev : ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (S.tanJ y (W y)) = 0 :=
      hWD.mono fun y hy ↦ by simp [S.tanJ_eq_zero_of_mem_Dstar y hy]
    have hwV_ev : ∀ᶠ y in 𝓝 x,
        (S.transvJ y (V y) : TangentSpace I (ι y)) = J (ι y) (mfderiv I' I ι y (V y)) :=
      hVD.mono fun y hy ↦ S.transvJ_eq_J_mfderiv_of_mem_Dstar y hy
    have hwW_ev : ∀ᶠ y in 𝓝 x,
        (S.transvJ y (W y) : TangentSpace I (ι y)) = J (ι y) (mfderiv I' I ι y (W y)) :=
      hWD.mono fun y hy ↦ S.transvJ_eq_J_mfderiv_of_mem_Dstar y hy
    have hdW := S.covDeriv_tanJ_eq GW (X := V) (Y := W) (hdiff x W hW)
    have hdV := S.covDeriv_tanJ_eq GW (X := W) (Y := V) (hdiff x V hV)
    have hconnW : GW.inducedConn V (fun y ↦ S.tanJ y (W y)) x = 0 := by
      rw [inducedConn_eq, hD_ev V hTW_ev, map_zero]
    have hconnV : GW.inducedConn W (fun y ↦ S.tanJ y (V y)) x = 0 := by
      rw [inducedConn_eq, hD_ev W hTV_ev, map_zero]
    have hshW : GW.shapeScreen (fun y ↦ S.transvJ y (W y)) V x =
        GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) V x := by
      simp only [shapeScreen_eq, hD_congr V hwW_ev]
    have hshV : GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x =
        GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) W x := by
      simp only [shapeScreen_eq, hD_congr W hwV_ev]
    rw [hconnW, hshW] at hdW
    rw [hconnV, hshV] at hdV
    have hsec_symm : GW.secondFF V W x = GW.secondFF W V x := by
      simp only [secondFF_eq,
        GW.hL_symm hV hW, GW.hS_symm hV hW]
    rw [← GW.inducedConn_sub_inducedConn_eq_mlieBracket hV hW, map_sub]
    have h1 : S.tanJ x (GW.inducedConn V W x) =
        -(GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) V x +
          S.tanTransvJ x (GW.secondFF V W x)) := by
      calc S.tanJ x (GW.inducedConn V W x)
          = -(0 - S.tanJ x (GW.inducedConn V W x)) := by abel
        _ = -(GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) V x +
              S.tanTransvJ x (GW.secondFF V W x)) := by rw [hdW]
    have h2 : S.tanJ x (GW.inducedConn W V x) =
        -(GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) W x +
          S.tanTransvJ x (GW.secondFF W V x)) := by
      calc S.tanJ x (GW.inducedConn W V x)
          = -(0 - S.tanJ x (GW.inducedConn W V x)) := by abel
        _ = -(GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) W x +
              S.tanTransvJ x (GW.secondFF W V x)) := by rw [hdV]
    rw [h1, h2, hsec_symm]
    abel
  rw [TauCeti.isInvolutiveDistribution_iff]
  refine ⟨fun hinv U hU V W hV hW hVD hWD x hx ↦ ?_, fun hcond U hU V W hV hW hVD hWD x hx ↦ ?_⟩
  · have hV_at := hV.mdifferentiableAt (hU.mem_nhds hx)
    have hW_at := hW.mdifferentiableAt (hU.mem_nhds hx)
    have hVD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hVD
    have hWD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hWD
    have hbr := (S.tanJ_eq_zero_iff_mem_Dstar _ _).mpr (hinv hU hV hW hVD hWD x hx)
    rw [hkey hV_at hW_at hVD_ev hWD_ev, sub_eq_zero] at hbr
    exact hbr
  · have hV_at := hV.mdifferentiableAt (hU.mem_nhds hx)
    have hW_at := hW.mdifferentiableAt (hU.mem_nhds hx)
    have hVD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hVD
    have hWD_ev := Filter.eventually_of_mem (hU.mem_nhds hx) hWD
    refine (S.tanJ_eq_zero_iff_mem_Dstar _ _).mp ?_
    rw [hkey hV_at hW_at hVD_ev hWD_ev, sub_eq_zero]
    exact hcond hU hV hW hVD hWD x hx

/-- **Theorem 5 (`main.tex:744-755`, sharp characterization)**:
on a SASI-lightlike submanifold, the mixed distribution `D'' = D_0 ⊕_⊥ D_1` is integrable
(involutive) if and only if for all differentiable sections `Z, U ∈ Γ(D'')`:
1. `(h^s(Z, T U) - h^s(U, T Z) + ∇^s_Z (w U) - ∇^s_U (w Z)) ∈ μ`,
2. `(∇_Z (T U) - ∇_U (T Z) - A_{w U} Z + A_{w Z} U) ∈ D''`. -/
theorem isInvolutive_Dplus_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (hdiff : S.DiffSectionExtendable) :
    TauCeti.IsInvolutiveDistribution I' S.Dplus ↔
      ∀ ⦃U0 : Set N⦄, IsOpen U0 → ∀ ⦃Z U : Π y : N, TangentSpace I' y⦄,
        MDiff[U0] (T% Z) → MDiff[U0] (T% U) →
        (∀ y ∈ U0, Z y ∈ S.Dplus y) → (∀ y ∈ U0, U y ∈ S.Dplus y) →
        ∀ x ∈ U0,
          (GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
            GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ S.mu x) ∧
          (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x +
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ S.Dplus x) := by
  have hids : ∀ {x : N} {Z U : Π y : N, TangentSpace I' y},
      MDiffAt (T% Z) x → MDiffAt (T% U) x →
      (S.tanJ x (mlieBracket I' Z U x) =
        GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
          GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x +
          GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) U x) ∧
      (S.transvJ x (mlieBracket I' Z U x) =
        GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
          GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x) := by
    intro x Z U hZ hU
    have hdU := S.covDeriv_tanJ_eq GW (X := Z) (Y := U) (hdiff x U hU)
    have hdZ := S.covDeriv_tanJ_eq GW (X := U) (Y := Z) (hdiff x Z hZ)
    have hfU := S.hS_tanJ_add_connScreen_transvJ_eq GW (X := Z) (Y := U) (hdiff x U hU)
    have hfZ := S.hS_tanJ_add_connScreen_transvJ_eq GW (X := U) (Y := Z) (hdiff x Z hZ)
    have hsec_symm : GW.secondFF Z U x = GW.secondFF U Z x := by
      simp only [secondFF_eq,
        GW.hL_symm hZ hU, GW.hS_symm hZ hU]
    rw [← GW.inducedConn_sub_inducedConn_eq_mlieBracket hZ hU, map_sub, map_sub]
    refine ⟨?_, ?_⟩
    · have h1 : S.tanJ x (GW.inducedConn Z U x) =
          GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x -
            S.tanTransvJ x (GW.secondFF Z U x) := by
        calc S.tanJ x (GW.inducedConn Z U x)
            = GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
                (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
                  S.tanJ x (GW.inducedConn Z U x)) := by abel
          _ = _ := by rw [hdU]; abel
      have h2 : S.tanJ x (GW.inducedConn U Z x) =
          GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) U x -
            S.tanTransvJ x (GW.secondFF U Z x) := by
        calc S.tanJ x (GW.inducedConn U Z x)
            = GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
                (GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
                  S.tanJ x (GW.inducedConn U Z x)) := by abel
          _ = _ := by rw [hdZ]; abel
      rw [h1, h2, hsec_symm]
      abel
    · have h3 : S.transvJ x (GW.inducedConn Z U x) =
          GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
            (L.screenTransvProj x (J (ι x) (GW.secondFF Z U x)) : TangentSpace I (ι x)) := by
        calc S.transvJ x (GW.inducedConn Z U x)
            = (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF Z U x)) : TangentSpace I (ι x))) -
              (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
                S.transvJ x (GW.inducedConn Z U x) -
                (L.screenTransvProj x (J (ι x) (GW.secondFF Z U x)) : TangentSpace I (ι x))) := by
                  abel
          _ = _ := by rw [hfU, sub_zero]
      have h4 : S.transvJ x (GW.inducedConn U Z x) =
          GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x -
            (L.screenTransvProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x)) := by
        calc S.transvJ x (GW.inducedConn U Z x)
            = (GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x -
                (L.screenTransvProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x))) -
              (GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x -
                S.transvJ x (GW.inducedConn U Z x) -
                (L.screenTransvProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x))) := by
                  abel
          _ = _ := by rw [hfZ, sub_zero]
      rw [h3, h4, hsec_symm]
      abel
  rw [TauCeti.isInvolutiveDistribution_iff]
  refine ⟨fun hinv U0 hU0 Z U hZ hU hZD hUD x hx ↦ ?_, fun hcond U0 hU0 Z U hZ hU hZD hUD x hx ↦ ?_⟩
  · have hZ_at := hZ.mdifferentiableAt (hU0.mem_nhds hx)
    have hU_at := hU.mdifferentiableAt (hU0.mem_nhds hx)
    have hbr := (S.mem_Dplus_iff_tanJ_mem_Dplus_and_transvJ_mem_mu _ _).mp
      (hinv hU0 hZ hU hZD hUD x hx)
    rcases hids hZ_at hU_at with ⟨htan_eq, htr_eq⟩
    exact ⟨htr_eq ▸ hbr.2, htan_eq ▸ hbr.1⟩
  · have hZ_at := hZ.mdifferentiableAt (hU0.mem_nhds hx)
    have hU_at := hU.mdifferentiableAt (hU0.mem_nhds hx)
    rcases hcond hU0 hZ hU hZD hUD x hx with ⟨htr_mu, htan_Dp⟩
    rcases hids hZ_at hU_at with ⟨htan_eq, htr_eq⟩
    exact (S.mem_Dplus_iff_tanJ_mem_Dplus_and_transvJ_mem_mu _ _).mpr
      ⟨htan_eq.symm ▸ htan_Dp, htr_eq.symm ▸ htr_mu⟩

/-- **Theorem 5 (`main.tex:744-755`, full second-fundamental-form version)**:
if `(h(Z, T U) - h(U, T Z) + ∇^s_Z (w U) - ∇^s_U (w Z)) ∈ μ` and
`(∇_Z (T U) - ∇_U (T Z) - A_{w U} Z + A_{w Z} U) ∈ D''`, then `D''` is involutive and
`D^l(Z, w U) = D^l(U, w Z)`. -/
theorem isInvolutive_Dplus_of_secondFF_mem_mu (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (hdiff : S.DiffSectionExtendable)
    (hcond : ∀ ⦃U0 : Set N⦄, IsOpen U0 → ∀ ⦃Z U : Π y : N, TangentSpace I' y⦄,
      MDiff[U0] (T% Z) → MDiff[U0] (T% U) →
      (∀ y ∈ U0, Z y ∈ S.Dplus y) → (∀ y ∈ U0, U y ∈ S.Dplus y) →
      ∀ x ∈ U0,
        (GW.secondFF Z (fun y ↦ S.tanJ y (U y)) x -
          GW.secondFF U (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ S.mu x) ∧
        (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
          GW.inducedConn U (fun y ↦ S.tanJ y (Z y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x +
          GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ S.Dplus x)) :
    TauCeti.IsInvolutiveDistribution I' S.Dplus ∧
      ∀ ⦃U0 : Set N⦄, IsOpen U0 → ∀ ⦃Z U : Π y : N, TangentSpace I' y⦄,
        MDiff[U0] (T% Z) → MDiff[U0] (T% U) →
        (∀ y ∈ U0, Z y ∈ S.Dplus y) → (∀ y ∈ U0, U y ∈ S.Dplus y) →
        ∀ x ∈ U0,
          GW.mixedTransvDL Z (fun y ↦ S.transvJ y (U y)) x =
            GW.mixedTransvDL U (fun y ↦ S.transvJ y (Z y)) x := by
  have hmu_le : ∀ x : N, S.mu x ≤ L.screenTransversal x := fun x ↦
    sup_le (S.D2_le_screenTransversal x) (S.D3_le_screenTransversal x)
  have hsplit : ∀ ⦃U0 : Set N⦄, IsOpen U0 → ∀ ⦃Z U : Π y : N, TangentSpace I' y⦄,
      MDiff[U0] (T% Z) → MDiff[U0] (T% U) →
      (∀ y ∈ U0, Z y ∈ S.Dplus y) → (∀ y ∈ U0, U y ∈ S.Dplus y) →
      ∀ x ∈ U0,
        (GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x = 0) ∧
        (GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
          GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ S.mu x) := by
    intro U0 hU0 Z U hZ hU hZD hUD x hx
    have hmu := (hcond hU0 hZ hU hZD hUD x hx).1
    have hrew : GW.secondFF Z (fun y ↦ S.tanJ y (U y)) x -
        GW.secondFF U (fun y ↦ S.tanJ y (Z y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
        GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x =
        (GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x) +
        (GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
          GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x) := by
      simp only [secondFF_eq]
      abel
    rw [hrew] at hmu
    have hL0 : GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x = 0 := by
      have hmem : GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x ∈
          L.lightlikeTransversal x ⊓ L.screenTransversal x := by
        refine ⟨Submodule.sub_mem _ (GW.hL_mem_ltr _ _ x) (GW.hL_mem_ltr _ _ x), ?_⟩
        have hscr_part : GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
            GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x ∈ L.screenTransversal x :=
          Submodule.sub_mem _
            (Submodule.add_mem _
              (Submodule.sub_mem _ (GW.hS_mem_screenTransversal _ _ x)
                (GW.hS_mem_screenTransversal _ _ x))
              (GW.connScreen_mem_screenTransversal _ _ x))
            (GW.connScreen_mem_screenTransversal _ _ x)
        have heq : GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x =
            ((GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x) +
              (GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
                GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
                GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x)) -
              (GW.hS Z (fun y ↦ S.tanJ y (U y)) x -
                GW.hS U (fun y ↦ S.tanJ y (Z y)) x +
                GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x -
                GW.connScreen (fun y ↦ S.transvJ y (Z y)) U x) := by abel
        rw [heq]
        exact Submodule.sub_mem _ (hmu_le x hmu) hscr_part
      rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hL0, zero_add] at hmu
    exact ⟨hL0, hmu⟩
  refine ⟨(S.isInvolutive_Dplus_iff GW hdiff).mpr fun U0 hU0 Z U hZ hU hZD hUD x hx ↦
    ⟨(hsplit hU0 hZ hU hZD hUD x hx).2, (hcond hU0 hZ hU hZD hUD x hx).2⟩,
    fun U0 hU0 Z U hZ hU hZD hUD x hx ↦ ?_⟩
  have hZ_at := hZ.mdifferentiableAt (hU0.mem_nhds hx)
  have hU_at := hU.mdifferentiableAt (hU0.mem_nhds hx)
  have heU := S.mixedTransvDL_transvJ_eq GW (X := Z) (Y := U) (hdiff x U hU_at)
  have heZ := S.mixedTransvDL_transvJ_eq GW (X := U) (Y := Z) (hdiff x Z hZ_at)
  have hsec_symm : GW.secondFF Z U x = GW.secondFF U Z x := by
    simp only [secondFF_eq,
      GW.hL_symm hZ_at hU_at, GW.hS_symm hZ_at hU_at]
  have hL0 := (hsplit hU0 hZ hU hZD hUD x hx).1
  rw [heU, heZ, hsec_symm, sub_eq_iff_eq_add]
  calc (L.ltrProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x))
      = (L.ltrProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x)) -
          GW.hL U (fun y ↦ S.tanJ y (Z y)) x + GW.hL Z (fun y ↦ S.tanJ y (U y)) x -
          (GW.hL Z (fun y ↦ S.tanJ y (U y)) x - GW.hL U (fun y ↦ S.tanJ y (Z y)) x) := by abel
    _ = (L.ltrProj x (J (ι x) (GW.secondFF U Z x)) : TangentSpace I (ι x)) -
          GW.hL U (fun y ↦ S.tanJ y (Z y)) x + GW.hL Z (fun y ↦ S.tanJ y (U y)) x := by
          rw [hL0, sub_zero]

end SASISubmanifold

end MetricAndIntegrability

end Papers.arxiv_2210_04509
