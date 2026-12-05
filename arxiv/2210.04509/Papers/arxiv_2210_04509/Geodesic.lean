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

public import Papers.arxiv_2210_04509.MetricAndIntegrability

/-!
# Geodesic Conditions and Totally Geodesic Foliations on SASI-Lightlike Submanifolds

This module formalizes Definition 2 and Theorems 9, 10, and 11 (labeled `\label{E}`,
and `\label{G}`) from Kazan and Yıldırım, *Screen Almost Semi-Invariant Lightlike Submanifolds of
Indefinite Kaehler Manifolds* (`arXiv:2210.04509v1`, Section 3).

## Main declarations

- `Papers.arxiv_2210_04509.SASISubmanifold.IsDGeodesic`,
  `SASISubmanifold.IsDprimeGeodesic`,
  `SASISubmanifold.IsMixedGeodesicWithDstar`,
  `SASISubmanifold.IsMixedGeodesicWithDplus` (`Definition 2`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isTotallyGeodesic_Dprime_iff`
  (`Theorem 9`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isMixedGeodesicWithDstar_iff`
  (`Theorem 10`, repaired).
- `Papers.arxiv_2210_04509.SASISubmanifold.isMixedGeodesicWithDplus_iff`
  (`Theorem 11`, repaired).

## Source correspondence

From `main.tex` (`arXiv:2210.04509v1`):
- Definition 2 (`main.tex:909-930`): `IsDGeodesic`, `IsDprimeGeodesic`,
  `IsMixedGeodesicWithDstar`, `IsMixedGeodesicWithDplus`
- Theorem 9 (`\label{E}`, `main.tex:932-980`): `SASISubmanifold.isTotallyGeodesic_Dprime_iff`
- Theorem 10 (`\label{F}`, `main.tex:982-1019`): `SASISubmanifold.isMixedGeodesicWithDstar_iff`
- Theorem 11 (`\label{G}`, `main.tex:1021-1039`): `SASISubmanifold.isMixedGeodesicWithDplus_iff`

## Formalization Notes

See `Papers/arxiv_2210_04509/README.md` (`## Formalization Notes`) regarding Theorems 10 and 11
(operator domain/metric corrections `BE`/`C_s E`, vacuous
`wE = 0` clause on `\overline{J} D^*` in Theorem 10(ii), and omitted `h^l(X, TZ)`/`h^s(X, TZ)`
terms in Theorem 11).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

section Geodesic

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

omit [IsManifold I' ∞ N] in
/-- For any `E ∈ S(T_x N^⊥)`, `J(E)` has zero `ltr(T_x N)` component (`C_l E = 0`). -/
private theorem ltrProj_J_eq_zero_of_mem_screenTransversal (S : SASISubmanifold L hK)
    (x : N) {E : TangentSpace I (ι x)} (hE : E ∈ L.screenTransversal x) :
    (L.ltrProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 := by
  refine L.nondegenerate_rad_ltr_right x (L.ltrProj x _).2 fun ξ hξ ↦ ?_
  have hJE := S.J_eq_tanTransvJ_add_transvTransvJ x E
  rw [transvTransvJ_apply] at hJE
  have h0 : g (ι x) (mfderiv I' I ι x ξ) (J (ι x) E) = 0 := by
    rw [hK.apply_J_right (ι x) (mfderiv I' I ι x ξ) E]
    rcases S.rad_invariant x hξ with ⟨η, _, hJξ⟩
    rw [hJξ, g.apply_comm, L.screenTransversal_le_normal x hE η, neg_zero]
  rw [hJE, map_add, map_add] at h0
  have ht : g (ι x) (mfderiv I' I ι x ξ) (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 :=
    (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ _
  have hs : g (ι x) (mfderiv I' I ι x ξ)
      (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 := by
    rw [g.apply_comm]
    exact L.screenTransversal_le_normal x (L.screenTransvProj x _).2 ξ
  linarith

/-! ### 1. Geodesic Conditions (`Definition 2`) -/

/-- **Definition 2 (`main.tex:909-920`)**: a SASI-lightlike submanifold is **`D`-geodesic** if
`h(X, Y) = 0` for all `X, Y ∈ Γ(D)`. -/
@[expose] def IsDGeodesic (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) : Prop :=
  ∀ (X Y : Π y : N, TangentSpace I' y),
    (∀ y, X y ∈ S.D y) → (∀ y, Y y ∈ S.D y) → ∀ x : N, GW.secondFF X Y x = 0

/-- **Definition 2 (`main.tex:915-920`, Eq. `(o'')`)**: `N` is `D`-geodesic if and only if
`h^l(X, Y) = 0` and `h^s(X, Y) = 0` for all `X, Y ∈ Γ(D)`. -/
theorem isDGeodesic_iff_hL_eq_zero_and_hS_eq_zero (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) :
    S.IsDGeodesic GW ↔
      ∀ (X Y : Π y : N, TangentSpace I' y),
        (∀ y, X y ∈ S.D y) → (∀ y, Y y ∈ S.D y) →
          ∀ x : N, GW.hL X Y x = 0 ∧ GW.hS X Y x = 0 := by
  refine ⟨fun hg X Y hX hY x ↦ ?_, fun hcond X Y hX hY x ↦ ?_⟩
  · have h0 := hg X Y hX hY x
    change GW.hL X Y x + GW.hS X Y x = 0 at h0
    have hL_in : GW.hL X Y x ∈ L.lightlikeTransversal x ⊓ L.screenTransversal x := by
      refine ⟨GW.hL_mem_ltr X Y x, ?_⟩
      have heq : GW.hL X Y x = -GW.hS X Y x := eq_neg_of_add_eq_zero_left h0
      rw [heq]
      exact Submodule.neg_mem _ (GW.hS_mem_screenTransversal X Y x)
    rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hL_in
    rw [hL_in, zero_add] at h0
    exact ⟨hL_in, h0⟩
  · rcases hcond X Y hX hY x with ⟨hl, hs⟩
    change GW.hL X Y x + GW.hS X Y x = 0
    rw [hl, hs, add_zero]

/-- **`D'`-geodesicity (`main.tex:938`)**: `h(X, Y) = 0` for all `X, Y ∈ Γ(D')`. -/
@[expose] def IsDprimeGeodesic (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) : Prop :=
  ∀ (X Y : Π y : N, TangentSpace I' y),
    (∀ y, X y ∈ S.Dprime y) → (∀ y, Y y ∈ S.Dprime y) → ∀ x : N, GW.secondFF X Y x = 0

/-- **Definition 2 (`main.tex:923-929`, `D^*`-case)**: `N` is **mixed geodesic with respect
to `D^*`** (`main.tex:984`) if `h(X, V) = 0` for all `X ∈ Γ(D')` and `V ∈ Γ(D^*)`. -/
@[expose] def IsMixedGeodesicWithDstar (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) : Prop :=
  ∀ (X V : Π y : N, TangentSpace I' y),
    (∀ y, X y ∈ S.Dprime y) → (∀ y, V y ∈ S.Dstar y) → ∀ x : N, GW.secondFF X V x = 0

/-- **Definition 2 (`main.tex:923-929`, `D''`-case)**: `N` is **mixed geodesic with respect
to `D''`** (`main.tex:1023`) if `h(X, Z) = 0` for all `X ∈ Γ(D')` and `Z ∈ Γ(D'')`. -/
@[expose] def IsMixedGeodesicWithDplus (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) : Prop :=
  ∀ (X Z : Π y : N, TangentSpace I' y),
    (∀ y, X y ∈ S.Dprime y) → (∀ y, Z y ∈ S.Dplus y) → ∀ x : N, GW.secondFF X Z x = 0

/-! ### 2. Totally Geodesic Foliations and Mixed Geodesicity (`Theorems E, F, G`) -/

/-- **Theorem `\label{E}` (`main.tex:932-942`)**:
on a SASI-lightlike submanifold, `D'` defines a totally geodesic foliation in `(M, g)`
(`∀ X Y ∈ Γ(D'), ∇̄_X (dι Y) ∈ dι(D')`) if and only if:
1. `N` is `D'`-geodesic (`∀ X Y ∈ Γ(D'), h(X, Y) = 0`);
2. `D'` is parallel with respect to `∇` (`∀ X Y ∈ Γ(D'), ∇_X Y ∈ Γ(D')`). -/
theorem isTotallyGeodesic_Dprime_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) :
    (∀ (X Y : Π y : N, TangentSpace I' y),
      (∀ y, X y ∈ S.Dprime y) → (∀ y, Y y ∈ S.Dprime y) →
        ∀ x : N, Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x ∈
          Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dprime x)) ↔
      S.IsDprimeGeodesic GW ∧
      (∀ (X Y : Π y : N, TangentSpace I' y),
        (∀ y, X y ∈ S.Dprime y) → (∀ y, Y y ∈ S.Dprime y) →
          ∀ x : N, GW.inducedConn X Y x ∈ S.Dprime x) := by
  refine ⟨fun htg ↦ ⟨fun X Y hX hY x ↦ ?_, fun X Y hX hY x ↦ ?_⟩,
    fun ⟨hgeo, hpar⟩ X Y hX hY x ↦ ?_⟩
  · rcases htg X Y hX hY x with ⟨w, _, hw⟩
    rw [GW.gauss_formula X Y x, add_assoc] at hw
    change mfderiv I' I ι x w =
      mfderiv I' I ι x (GW.inducedConn X Y x) + (GW.hL X Y x + GW.hS X Y x) at hw
    have htr_mem : GW.secondFF X Y x ∈
        LinearMap.range (mfderiv I' I ι x).toLinearMap ⊓
          (L.lightlikeTransversal x ⊔ L.screenTransversal x) := by
      refine ⟨?_, Submodule.add_mem _ (Submodule.mem_sup_left (GW.hL_mem_ltr X Y x))
        (Submodule.mem_sup_right (GW.hS_mem_screenTransversal X Y x))⟩
      have heq : GW.secondFF X Y x =
          mfderiv I' I ι x (w - GW.inducedConn X Y x) := by
        change GW.hL X Y x + GW.hS X Y x = _
        rw [map_sub, hw, add_sub_cancel_left]
      rw [heq]
      exact ⟨w - GW.inducedConn X Y x, rfl⟩
    rw [(L.isCompl_tangent_transversal x).inf_eq_bot, Submodule.mem_bot] at htr_mem
    exact htr_mem
  · rcases htg X Y hX hY x with ⟨w, hwD, hw⟩
    have hsec0 : GW.secondFF X Y x = 0 := by
      rw [GW.gauss_formula X Y x, add_assoc] at hw
      change mfderiv I' I ι x w =
        mfderiv I' I ι x (GW.inducedConn X Y x) + (GW.hL X Y x + GW.hS X Y x) at hw
      have htr_mem : GW.secondFF X Y x ∈
          LinearMap.range (mfderiv I' I ι x).toLinearMap ⊓
            (L.lightlikeTransversal x ⊔ L.screenTransversal x) := by
        refine ⟨?_, Submodule.add_mem _ (Submodule.mem_sup_left (GW.hL_mem_ltr X Y x))
          (Submodule.mem_sup_right (GW.hS_mem_screenTransversal X Y x))⟩
        have heq : GW.secondFF X Y x = mfderiv I' I ι x (w - GW.inducedConn X Y x) := by
          change GW.hL X Y x + GW.hS X Y x = _
          rw [map_sub, hw, add_sub_cancel_left]
        rw [heq]
        exact ⟨w - GW.inducedConn X Y x, rfl⟩
      rw [(L.isCompl_tangent_transversal x).inf_eq_bot, Submodule.mem_bot] at htr_mem
      exact htr_mem
    rw [GW.gauss_formula X Y x, add_assoc] at hw
    change mfderiv I' I ι x w =
      mfderiv I' I ι x (GW.inducedConn X Y x) + GW.secondFF X Y x at hw
    rw [hsec0, add_zero] at hw
    have heq : GW.inducedConn X Y x = w := (L.mfderiv_injective x hw).symm
    rwa [heq]
  · rw [GW.gauss_formula X Y x, add_assoc]
    change mfderiv I' I ι x (GW.inducedConn X Y x) + GW.secondFF X Y x ∈ _
    rw [hgeo X Y hX hY x, add_zero]
    exact ⟨GW.inducedConn X Y x, hpar X Y hX hY x, rfl⟩

/-- **Theorem `\label{F}` (`main.tex:982-994`, repaired)**:
a SASI-lightlike submanifold is mixed geodesic with respect to `D^*`
(`∀ X ∈ Γ(D'), ∀ V ∈ Γ(D^*), h(X, V) = 0`) if and only if for all `X ∈ Γ(D')` and `V ∈ Γ(D^*)`:
1. `D^l(X, w V) = 0` (equivalently `∀ ξ ∈ Γ(Rad(TN)), g(D^l(X, w V), dι ξ) = 0`);
2. For all `W ∈ Γ(D^*)`, `g_N(A_{w V} X, W) = 0` (equivalently `g_N(A_{w V} X, B E) = 0` for
   `E ∈ Γ(\overline{J} D^*)`), and for all `E ∈ Γ(μ)`,
   `g_N(A_{w V} X, B E) = g(∇^s_X(w V), C_s E)`. -/
theorem isMixedGeodesicWithDstar_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : S.DiffSectionExtendable) :
    (∀ (X V : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% V) x →
      (∀ y, X y ∈ S.Dprime y) → (∀ y, V y ∈ S.Dstar y) → GW.secondFF X V x = 0) ↔
      (∀ (X V : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% V) x →
        (∀ y, X y ∈ S.Dprime y) → (∀ y, V y ∈ S.Dstar y) →
        (∀ ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x,
          g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
            (mfderiv I' I ι x ξ) = 0) ∧
        (∀ w ∈ S.Dstar x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) w = 0) ∧
        (∀ E ∈ S.mu x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) (S.tanTransvJ x E) =
            g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
              (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)))) := by
  have h1_id : ∀ {X V : Π y : N, TangentSpace I' y} {ξ : TangentSpace I' x},
      MDiffAt (T% V) x →
      (∀ y, V y ∈ S.Dstar y) → ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x →
      g (ι x) (GW.hL X V x) (mfderiv I' I ι x ξ) =
        g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
          (J (ι x) (mfderiv I' I ι x ξ)) := by
    intro X V ξ hV_diff hVD hξ
    have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
      ext y
      exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
    have hgau : g (ι x) (GW.hL X V x) (mfderiv I' I ι x ξ) =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (V y)) X x) (mfderiv I' I ι x ξ) := by
      rw [GW.gauss_formula X V x, map_add, map_add, add_apply, add_apply]
      have ht : g (ι x) (mfderiv I' I ι x (GW.inducedConn X V x)) (mfderiv I' I ι x ξ) = 0 := by
        rw [g.apply_comm]
        exact (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ _
      have hs : g (ι x) (GW.hS X V x) (mfderiv I' I ι x ξ) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X V x) ξ
      rw [ht, zero_add, hs, add_zero]
    rw [hgau, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x V hV_diff) X, hwV,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) X x,
      map_add, map_add, add_apply, add_apply]
    rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
    rw [hJξ]
    have ht : g (ι x) (-(mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x)))
        (mfderiv I' I ι x η) = 0 := by
      rw [map_neg, neg_apply, g.apply_comm]
      simpa using (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
    have hs : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
        (mfderiv I' I ι x η) = 0 :=
      L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) η
    rw [ht, zero_add, hs, add_zero]
  have h2_id : ∀ {X V : Π y : N, TangentSpace I' y} {E : TangentSpace I (ι x)},
      MDiffAt (T% V) x →
      (∀ y, V y ∈ S.Dstar y) → E ∈ L.screenTransversal x →
      g (ι x) (GW.hS X V x) E =
        -PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) (S.tanTransvJ x E) +
        g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
          (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) := by
    intro X V E hV_diff hVD hE
    have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
      ext y
      exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
    have hgau : g (ι x) (GW.hS X V x) E =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (V y)) X x) E := by
      rw [GW.gauss_formula X V x, map_add, map_add, add_apply, add_apply]
      have ht : g (ι x) (mfderiv I' I ι x (GW.inducedConn X V x)) E = 0 := by
        rw [g.apply_comm]
        exact L.screenTransversal_le_normal x hE _
      have hl : g (ι x) (GW.hL X V x) E = 0 :=
        L.ortho_ltr_screenTransversal x (GW.hL_mem_ltr X V x) hE
      rw [ht, hl, zero_add, zero_add]
    have htrE : S.transvTransvJ x E = L.screenTransvProj x (J (ι x) E) := by
      rw [transvTransvJ_apply, S.ltrProj_J_eq_zero_of_mem_screenTransversal x hE, zero_add]
    rw [hgau, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x V hV_diff) X, hwV,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) X x]
    conv_lhs =>
      rw [S.J_eq_tanTransvJ_add_transvTransvJ x E, htrE]
    have ht_s : g (ι x) (-(mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x)))
        (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 := by
      rw [map_neg, neg_apply, g.apply_comm]
      simpa using L.screenTransversal_le_normal x (L.screenTransvProj x _).2 _
    have hl_t : g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
        (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 :=
      L.ortho_ltr_screen x (GW.mixedTransvDL_mem_ltr _ _ x)
        (S.tanTransvJ_mem_screen_of_mem_tr x (Submodule.mem_sup_right hE))
    have hl_s : g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
        (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 :=
      L.ortho_ltr_screenTransversal x (GW.mixedTransvDL_mem_ltr _ _ x) (L.screenTransvProj x _).2
    have hs_t : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
        (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 :=
      L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) _
    simp only [map_add, add_apply, map_neg, neg_apply, PseudoRiemannian.inducedMetric_apply]
      at ht_s ⊢
    linarith
  refine ⟨fun hmg X V hX_diff hV_diff hX hV ↦ ?_,
    fun hcond X V hX_diff hV_diff hX hV ↦ ?_⟩
  · have hsec0 := hmg X V hX_diff hV_diff hX hV
    have hL0 : GW.hL X V x = 0 := by
      change GW.hL X V x + GW.hS X V x = 0 at hsec0
      have hmem : GW.hL X V x ∈ L.lightlikeTransversal x ⊓ L.screenTransversal x := by
        refine ⟨GW.hL_mem_ltr X V x, ?_⟩
        have heq : GW.hL X V x = -GW.hS X V x := eq_neg_of_add_eq_zero_left hsec0
        rw [heq]
        exact Submodule.neg_mem _ (GW.hS_mem_screenTransversal X V x)
      rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hS0 : GW.hS X V x = 0 := by
      change GW.hL X V x + GW.hS X V x = 0 at hsec0
      rwa [hL0, zero_add] at hsec0
    refine ⟨fun ξ hξ ↦ ?_, fun w hw ↦ ?_, fun E hE ↦ ?_⟩
    · have hξ' : -ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x :=
        Submodule.neg_mem _ hξ
      rcases S.rad_invariant x hξ' with ⟨η, hη, hJξ'⟩
      have hJη : J (ι x) (mfderiv I' I ι x η) = mfderiv I' I ι x ξ := by
        rw [← hJξ', J.apply_apply, map_neg, neg_neg]
      have h0 := h1_id (X := X) hV_diff hV hη
      rw [hL0, map_zero, zero_apply, hJη] at h0
      exact h0.symm
    · have hE_scr : J (ι x) (mfderiv I' I ι x w) ∈ L.screenTransversal x :=
        S.Dstar_antiInvariant x hw
      have h0 := h2_id (X := X) hV_diff hV hE_scr
      rw [hS0, map_zero, zero_apply] at h0
      have hBE : S.tanTransvJ x (J (ι x) (mfderiv I' I ι x w)) = -w := by
        apply L.mfderiv_injective x
        simp [tanTransvJ_apply, J.apply_apply, map_neg]
      have hCE : (L.screenTransvProj x (J (ι x) (J (ι x) (mfderiv I' I ι x w))) :
          TangentSpace I (ι x)) = 0 := by
        simp [J.apply_apply, map_neg, L.screenTransvProj_mfderiv]
      rw [hBE, hCE, map_neg, neg_neg, map_zero, add_zero] at h0
      exact h0.symm
    · have hE_scr : E ∈ L.screenTransversal x :=
        sup_le (S.D2_le_screenTransversal x) (S.D3_le_screenTransversal x) hE
      have h0 := h2_id (X := X) hV_diff hV hE_scr
      rw [hS0, map_zero, zero_apply] at h0
      linarith
  · rcases hcond X V hX_diff hV_diff hX hV with ⟨hc1, hc2, hc3⟩
    have hL0 : GW.hL X V x = 0 := by
      refine L.nondegenerate_rad_ltr_right x (GW.hL_mem_ltr X V x) fun ξ hξ ↦ ?_
      rw [g.apply_comm, h1_id hV_diff hV hξ]
      rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
      rw [hJξ, hc1 η hη]
    have hS0 : GW.hS X V x = 0 := by
      have hsub :
          (⟨GW.hS X V x, GW.hS_mem_screenTransversal X V x⟩ : L.screenTransversal x) = 0 := by
        refine (L.nondegenerate_screenTransversal x).1 ⟨_, GW.hS_mem_screenTransversal X V x⟩
          fun ⟨Y, hY⟩ ↦ ?_
        have hY_sup : Y ∈ Submodule.map (J.toEndomorphism (ι x)).toLinearMap
            (Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dstar x)) ⊔ S.mu x := by
          rw [show S.mu x = S.D2 x ⊔ S.D3 x from rfl, S.sup_screenTransversal_eq x]
          exact hY
        rcases Submodule.mem_sup.mp hY_sup with ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, E, hE, rfl⟩
        change g (ι x) (GW.hS X V x) (J (ι x) (mfderiv I' I ι x w) + E) = 0
        rw [map_add]
        have h1 : g (ι x) (GW.hS X V x) (J (ι x) (mfderiv I' I ι x w)) = 0 := by
          rw [h2_id hV_diff hV (S.Dstar_antiInvariant x hw)]
          have hBE : S.tanTransvJ x (J (ι x) (mfderiv I' I ι x w)) = -w := by
            apply L.mfderiv_injective x
            simp [tanTransvJ_apply, J.apply_apply, map_neg]
          have hCE : (L.screenTransvProj x (J (ι x) (J (ι x) (mfderiv I' I ι x w))) :
              TangentSpace I (ι x)) = 0 := by
            simp [J.apply_apply, map_neg, L.screenTransvProj_mfderiv]
          rw [hBE, hCE, map_neg, neg_neg, map_zero, hc2 w hw, add_zero]
        have h2 : g (ι x) (GW.hS X V x) E = 0 := by
          rw [h2_id hV_diff hV (sup_le (S.D2_le_screenTransversal x)
            (S.D3_le_screenTransversal x) hE), hc3 E hE, neg_add_cancel]
        rw [h1, h2, add_zero]
      exact congrArg Subtype.val hsub
    change GW.hL X V x + GW.hS X V x = 0
    rw [hL0, hS0, add_zero]

/-- **Theorem `\label{G}` (`main.tex:1021-1034`, repaired)**:
a SASI-lightlike submanifold is mixed geodesic with respect to `D''`
(`∀ X ∈ Γ(D'), ∀ Z ∈ Γ(D''), h(X, Z) = 0`) if and only if for all differentiable `X ∈ Γ(D')`
and `Z ∈ Γ(D'')`:
1. `h^l(X, T Z) + D^l(X, w Z) = 0` (equivalently `∀ ξ ∈ Γ(Rad(TN)),`
   `g(h^l(X, T Z) + D^l(X, w Z), dι ξ) = 0`);
2. For all `W ∈ Γ(D^*)`, `g_N(∇_X(T Z) - A_{w Z} X, W) = 0`, and for all `E ∈ Γ(μ)`,
   `g_N(A_{w Z} X - ∇_X(T Z), B E) = g(h^s(X, T Z) + ∇^s_X(w Z), C_s E)`. -/
theorem isMixedGeodesicWithDplus_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) (x : N)
    (hdiff : S.DiffSectionExtendable) :
    (∀ (X Z : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Z) x →
      (∀ y, X y ∈ S.Dprime y) → (∀ y, Z y ∈ S.Dplus y) → GW.secondFF X Z x = 0) ↔
      (∀ (X Z : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Z) x →
        (∀ y, X y ∈ S.Dprime y) → (∀ y, Z y ∈ S.Dplus y) →
        (∀ ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x,
          g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) (mfderiv I' I ι x ξ) = 0) ∧
        (∀ w ∈ S.Dstar x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) w = 0) ∧
        (∀ E ∈ S.mu x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x -
              GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x) (S.tanTransvJ x E) =
            g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
              GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)
              (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)))) := by
  have hJZ_deriv : ∀ {X Z : Π y : N, TangentSpace I' y},
      Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (Z y))) X x =
        mfderiv I' I ι x (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
          (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
          (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x) := by
    intro X Z
    have hJZ : (fun y ↦ J (ι y) (mfderiv I' I ι y (Z y))) =
        (fun y ↦ mfderiv I' I ι y (S.tanJ y (Z y))) + (fun y ↦ S.transvJ y (Z y)) := by
      ext y
      exact S.J_mfderiv_eq_tanJ_add_transvJ y (Z y)
    rw [hJZ, Damb.deriv_add, GW.gauss_formula X (fun y ↦ S.tanJ y (Z y)) x,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (Z y)) X x, map_sub]
    abel
  have h1_id : ∀ {X Z : Π y : N, TangentSpace I' y} {ξ : TangentSpace I' x},
      MDiffAt (T% Z) x →
      ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x →
      g (ι x) (GW.hL X Z x) (mfderiv I' I ι x ξ) =
        g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) (J (ι x) (mfderiv I' I ι x ξ)) := by
    intro X Z ξ hZ_diff hξ
    have hgau : g (ι x) (GW.hL X Z x) (mfderiv I' I ι x ξ) =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (Z y)) X x) (mfderiv I' I ι x ξ) := by
      rw [GW.gauss_formula X Z x, map_add, map_add, add_apply, add_apply]
      have ht : g (ι x) (mfderiv I' I ι x (GW.inducedConn X Z x)) (mfderiv I' I ι x ξ) = 0 := by
        rw [g.apply_comm]
        exact (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ _
      have hs : g (ι x) (GW.hS X Z x) (mfderiv I' I ι x ξ) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Z x) ξ
      rw [ht, zero_add, hs, add_zero]
    rw [hgau, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x Z hZ_diff) X,
      hJZ_deriv, map_add, map_add, add_apply, add_apply]
    rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
    rw [hJξ]
    have ht : g (ι x) (mfderiv I' I ι x
        (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x)) (mfderiv I' I ι x η) = 0 := by
      rw [g.apply_comm]
      exact (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
    have hs : g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x) (mfderiv I' I ι x η) = 0 :=
      L.screenTransversal_le_normal x (Submodule.add_mem _ (GW.hS_mem_screenTransversal _ _ x)
        (GW.connScreen_mem_screenTransversal _ _ x)) η
    rw [ht, zero_add, hs, add_zero]
  have h2_id : ∀ {X Z : Π y : N, TangentSpace I' y} {E : TangentSpace I (ι x)},
      MDiffAt (T% Z) x →
      E ∈ L.screenTransversal x →
      g (ι x) (GW.hS X Z x) E =
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) (S.tanTransvJ x E) +
        g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)
          (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) := by
    intro X Z E hZ_diff hE
    have hgau : g (ι x) (GW.hS X Z x) E =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (Z y)) X x) E := by
      rw [GW.gauss_formula X Z x, map_add, map_add, add_apply, add_apply]
      have ht : g (ι x) (mfderiv I' I ι x (GW.inducedConn X Z x)) E = 0 := by
        rw [g.apply_comm]
        exact L.screenTransversal_le_normal x hE _
      have hl : g (ι x) (GW.hL X Z x) E = 0 :=
        L.ortho_ltr_screenTransversal x (GW.hL_mem_ltr X Z x) hE
      rw [ht, hl, zero_add, zero_add]
    have htrE : S.transvTransvJ x E = L.screenTransvProj x (J (ι x) E) := by
      rw [transvTransvJ_apply, S.ltrProj_J_eq_zero_of_mem_screenTransversal x hE, zero_add]
    rw [hgau, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x Z hZ_diff) X, hJZ_deriv]
    conv_lhs =>
      rw [S.J_eq_tanTransvJ_add_transvTransvJ x E, htrE]
    have ht_s : g (ι x) (mfderiv I' I ι x
        (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x))
        (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x (L.screenTransvProj x _).2 _
    have hl_t : g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
        GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x)
        (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 :=
      L.ortho_ltr_screen x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x))
        (S.tanTransvJ_mem_screen_of_mem_tr x (Submodule.mem_sup_right hE))
    have hl_s : g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
        GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x)
        (L.screenTransvProj x (J (ι x) E) : TangentSpace I (ι x)) = 0 :=
      L.ortho_ltr_screenTransversal x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x)) (L.screenTransvProj x _).2
    have hs_t : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x +
        GW.hS X (fun y ↦ S.tanJ y (Z y)) x)
        (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 :=
      L.screenTransversal_le_normal x (Submodule.add_mem _
        (GW.connScreen_mem_screenTransversal _ _ x) (GW.hS_mem_screenTransversal _ _ x)) _
    have hs_t' : g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)
        (mfderiv I' I ι x (S.tanTransvJ x E)) = 0 := by
      rw [add_comm]
      exact hs_t
    simp only [map_add, add_apply, PseudoRiemannian.inducedMetric_apply] at hl_t hl_s hs_t' ⊢
    linarith
  refine ⟨fun hmg X Z hX_diff hZ_diff hX hZ ↦ ?_,
    fun hcond X Z hX_diff hZ_diff hX hZ ↦ ?_⟩
  · have hsec0 := hmg X Z hX_diff hZ_diff hX hZ
    have hL0 : GW.hL X Z x = 0 := by
      change GW.hL X Z x + GW.hS X Z x = 0 at hsec0
      have hmem : GW.hL X Z x ∈ L.lightlikeTransversal x ⊓ L.screenTransversal x := by
        refine ⟨GW.hL_mem_ltr X Z x, ?_⟩
        have heq : GW.hL X Z x = -GW.hS X Z x := eq_neg_of_add_eq_zero_left hsec0
        rw [heq]
        exact Submodule.neg_mem _ (GW.hS_mem_screenTransversal X Z x)
      rw [(L.disjoint_ltr_screenTransversal x).eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hS0 : GW.hS X Z x = 0 := by
      change GW.hL X Z x + GW.hS X Z x = 0 at hsec0
      rwa [hL0, zero_add] at hsec0
    refine ⟨fun ξ hξ ↦ ?_, fun w hw ↦ ?_, fun E hE ↦ ?_⟩
    · have hξ' : -ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x :=
        Submodule.neg_mem _ hξ
      rcases S.rad_invariant x hξ' with ⟨η, hη, hJξ'⟩
      have hJη : J (ι x) (mfderiv I' I ι x η) = mfderiv I' I ι x ξ := by
        rw [← hJξ', J.apply_apply, map_neg, neg_neg]
      have h0 := h1_id (X := X) (Z := Z) hZ_diff hη
      rw [hL0, map_zero, zero_apply, hJη] at h0
      exact h0.symm
    · have hE_scr : J (ι x) (mfderiv I' I ι x w) ∈ L.screenTransversal x :=
        S.Dstar_antiInvariant x hw
      have h0 := h2_id (X := X) (Z := Z) hZ_diff hE_scr
      rw [hS0, map_zero, zero_apply] at h0
      have hBE : S.tanTransvJ x (J (ι x) (mfderiv I' I ι x w)) = -w := by
        apply L.mfderiv_injective x
        simp [tanTransvJ_apply, J.apply_apply, map_neg]
      have hCE : (L.screenTransvProj x (J (ι x) (J (ι x) (mfderiv I' I ι x w))) :
          TangentSpace I (ι x)) = 0 := by
        simp [J.apply_apply, map_neg, L.screenTransvProj_mfderiv]
      rw [hBE, hCE, map_neg, map_zero, add_zero] at h0
      exact neg_eq_zero.mp h0.symm
    · have hE_scr : E ∈ L.screenTransversal x :=
        sup_le (S.D2_le_screenTransversal x) (S.D3_le_screenTransversal x) hE
      have h0 := h2_id (X := X) (Z := Z) hZ_diff hE_scr
      rw [hS0, map_zero, zero_apply] at h0
      have hneg :
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x -
              GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x) (S.tanTransvJ x E) =
          -PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) (S.tanTransvJ x E) := by
        rw [← neg_sub, map_neg, LinearMap.neg_apply]
      rw [hneg]
      linarith
  · rcases hcond X Z hX_diff hZ_diff hX hZ with ⟨hc1, hc2, hc3⟩
    have hL0 : GW.hL X Z x = 0 := by
      refine L.nondegenerate_rad_ltr_right x (GW.hL_mem_ltr X Z x) fun ξ hξ ↦ ?_
      rw [g.apply_comm, h1_id hZ_diff hξ]
      rcases S.rad_invariant x hξ with ⟨η, hη, hJξ⟩
      rw [hJξ, hc1 η hη]
    have hS0 : GW.hS X Z x = 0 := by
      have hsub :
          (⟨GW.hS X Z x, GW.hS_mem_screenTransversal X Z x⟩ : L.screenTransversal x) = 0 := by
        refine (L.nondegenerate_screenTransversal x).1 ⟨_, GW.hS_mem_screenTransversal X Z x⟩
          fun ⟨Y, hY⟩ ↦ ?_
        have hY_sup : Y ∈ Submodule.map (J.toEndomorphism (ι x)).toLinearMap
            (Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dstar x)) ⊔ S.mu x := by
          rw [show S.mu x = S.D2 x ⊔ S.D3 x from rfl, S.sup_screenTransversal_eq x]
          exact hY
        rcases Submodule.mem_sup.mp hY_sup with ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, E, hE, rfl⟩
        change g (ι x) (GW.hS X Z x) (J (ι x) (mfderiv I' I ι x w) + E) = 0
        rw [map_add]
        have h1 : g (ι x) (GW.hS X Z x) (J (ι x) (mfderiv I' I ι x w)) = 0 := by
          rw [h2_id hZ_diff (S.Dstar_antiInvariant x hw)]
          have hBE : S.tanTransvJ x (J (ι x) (mfderiv I' I ι x w)) = -w := by
            apply L.mfderiv_injective x
            simp [tanTransvJ_apply, J.apply_apply, map_neg]
          have hCE : (L.screenTransvProj x (J (ι x) (J (ι x) (mfderiv I' I ι x w))) :
              TangentSpace I (ι x)) = 0 := by
            simp [J.apply_apply, map_neg, L.screenTransvProj_mfderiv]
          rw [hBE, hCE, map_neg, map_zero, hc2 w hw, neg_zero, add_zero]
        have h2 : g (ι x) (GW.hS X Z x) E = 0 := by
          rw [h2_id hZ_diff (sup_le (S.D2_le_screenTransversal x) (S.D3_le_screenTransversal x) hE)]
          have hneg :
              PseudoRiemannian.inducedMetric (I' := I') g ι x
                (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
                  GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) (S.tanTransvJ x E) =
              -PseudoRiemannian.inducedMetric (I' := I') g ι x
                (GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x -
                  GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x) (S.tanTransvJ x E) := by
            rw [← neg_sub, map_neg, LinearMap.neg_apply]
          rw [hneg, hc3 E hE, neg_add_cancel]
        rw [h1, h2, add_zero]
      exact congrArg Subtype.val hsub
    change GW.hL X Z x + GW.hS X Z x = 0
    rw [hL0, hS0, add_zero]

end SASISubmanifold

end Geodesic

end Papers.arxiv_2210_04509
