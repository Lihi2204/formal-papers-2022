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

public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold

/-!
# Screen Almost Semi-Invariant (SASI) Lightlike Submanifolds

This module formalizes Definition 1, the structural `J`-decomposition operators `(a)`–`(c)`,
Proposition 1 (reduction to screen semi-invariant lightlike submanifolds), and Theorem 1
(degenerate classes of non-proper SASI-lightlike submanifolds) from Kazan and Yıldırım,
*Screen Almost Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds*
(`arXiv:2210.04509v1`, Section 3).

## Main declarations

- `Papers.arxiv_2210_04509.SASISubmanifold`: screen almost semi-invariant lightlike submanifold
  structure (`Definition 1`, `main.tex:407-429`).
- `Papers.arxiv_2210_04509.SASISubmanifold.Dprime`, `SASISubmanifold.Dplus`,
  `SASISubmanifold.mu`, `SASISubmanifold.tanJ`, `SASISubmanifold.transvJ`,
  `SASISubmanifold.tanTransvJ`, `SASISubmanifold.transvTransvJ`.
- `Papers.arxiv_2210_04509.IsSSILightlike` and
  `Papers.arxiv_2210_04509.SASISubmanifold.isSSILightlike_iff_Dplus_invariant` (`Proposition 1`,
  `main.tex:448-452`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isInvariant_of_nonproper_class`,
  `Papers.arxiv_2210_04509.SASISubmanifold.isTotallyLightlike_of_screen_eq_bot`, and
  `Papers.arxiv_2210_04509.SASISubmanifold.not_isIsotropic` (`Theorem 1`, `main.tex:620-629`).

## Source correspondence

From `main.tex` (`arXiv:2210.04509v1`):
- Definition 1 (`main.tex:407-429`): `SASISubmanifold`
- Proposition 1 (`main.tex:448-476`): `SASISubmanifold.isSSILightlike_iff_Dplus_invariant`
- Decomposition equations `(a)`–`(c)` (`main.tex:566-605`): `SASISubmanifold.tanJ`,
  `SASISubmanifold.transvJ`, `SASISubmanifold.tanTransvJ`, `SASISubmanifold.transvTransvJ`
- Theorem 1 (`main.tex:620-652`): `SASISubmanifold.isInvariant_of_nonproper_class`,
  `SASISubmanifold.isTotallyLightlike_of_screen_eq_bot`, `SASISubmanifold.not_isIsotropic`

## Formalization Notes

See `Papers/arxiv_2210_04509/README.md` (`## Formalization Notes`) regarding Theorem 1(ii)
(`L.screen x = ⊥` vs. strict `PseudoRiemannian.IsIsotropic L` which requires nontrivial `S(TN^⊥)`).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {J : TauCeti.SmoothAlmostComplexStructure I M}
  {ι : N → M}

/-- A **screen almost semi-invariant (SASI) lightlike submanifold** of an indefinite Kaehler
manifold `(M, g, cov, J)` (`Definition 1`, `main.tex:407-429`).

The screen distribution decomposes orthogonally as `S(TN) = D ⊕_⊥ D^* ⊕_⊥ (D_0 ⊕_⊥ D_1)` where
`D` and `Rad(TN)` (and hence `ltr(TN)`) are `J`-invariant, `D^*` is `J`-anti-invariant
(`J(dι(D^*)) ≤ S(TN^⊥)`), `S(TN^⊥) = J(dι(D^*)) ⊕_⊥ (D_2 ⊕_⊥ D_3)`, `J` maps `dι(D_0)` into
`dι(D_1) ⊕ D_2` and `dι(D_1)` into `dι(D_0) ⊕ D_3`, and `D'' = D_0 ⊕_⊥ D_1` is neither invariant
nor anti-invariant on nonzero vectors. -/
structure SASISubmanifold
    (L : PseudoRiemannian.LightlikeSubmanifold (I' := I') g ι)
    (hK : PseudoRiemannian.IsIndefiniteKaehler g cov J) where
  /-- Invariant screen subbundle `D ≤ S(TN)`. -/
  D : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- Anti-invariant screen subbundle `D^* ≤ S(TN)`. -/
  Dstar : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- First mixed screen subbundle `D_0 ≤ S(TN)`. -/
  D0 : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- Second mixed screen subbundle `D_1 ≤ S(TN)`. -/
  D1 : Π x : N, Submodule ℝ (TangentSpace I' x)
  /-- First mixed screen-transversal subbundle `D_2 ≤ S(TN^⊥)`. -/
  D2 : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  /-- Second mixed screen-transversal subbundle `D_3 ≤ S(TN^⊥)`. -/
  D3 : Π x : N, Submodule ℝ (TangentSpace I (ι x))
  D_le_screen : ∀ x : N, D x ≤ L.screen x
  Dstar_le_screen : ∀ x : N, Dstar x ≤ L.screen x
  D0_le_screen : ∀ x : N, D0 x ≤ L.screen x
  D1_le_screen : ∀ x : N, D1 x ≤ L.screen x
  D2_le_screenTransversal : ∀ x : N, D2 x ≤ L.screenTransversal x
  D3_le_screenTransversal : ∀ x : N, D3 x ≤ L.screenTransversal x
  /-- Orthogonal spanning decomposition `S(TN) = D ⊕ D^* ⊕ (D_0 ⊕ D_1)`. -/
  sup_screen_eq : ∀ x : N, D x ⊔ Dstar x ⊔ (D0 x ⊔ D1 x) = L.screen x
  ortho_D_Dstar : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ D x → v ∈ Dstar x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  ortho_D_D0 : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ D x → v ∈ D0 x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  ortho_D_D1 : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ D x → v ∈ D1 x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  ortho_Dstar_D0 : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ Dstar x → v ∈ D0 x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  ortho_Dstar_D1 : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ Dstar x → v ∈ D1 x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  ortho_D0_D1 : ∀ (x : N) {u v : TangentSpace I' x},
    u ∈ D0 x → v ∈ D1 x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0
  /-- Orthogonal decomposition `S(TN^⊥) = J(dι(D^*)) ⊕ (D_2 ⊕ D_3)`. -/
  sup_screenTransversal_eq : ∀ x : N,
    Submodule.map (J.toEndomorphism (ι x)).toLinearMap
      (Submodule.map (mfderiv I' I ι x).toLinearMap (Dstar x)) ⊔ (D2 x ⊔ D3 x) =
      L.screenTransversal x
  ortho_D2_D3 : ∀ (x : N) {u v : TangentSpace I (ι x)},
    u ∈ D2 x → v ∈ D3 x → g (ι x) u v = 0
  /-- `D` is `J`-invariant (`J(dι(D)) = dι(D)`). -/
  D_invariant : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ D x → ∃ w ∈ D x, J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x w
  /-- `D^*` is `J`-anti-invariant (`J(dι(D^*)) ≤ S(TN^⊥)`). -/
  Dstar_antiInvariant : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ Dstar x → J (ι x) (mfderiv I' I ι x v) ∈ L.screenTransversal x
  /-- `Rad(TN)` is `J`-invariant. -/
  rad_invariant : ∀ (x : N) {ξ : TangentSpace I' x},
    ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x →
      ∃ η ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x,
        J (ι x) (mfderiv I' I ι x ξ) = mfderiv I' I ι x η
  /-- `ltr(TN)` is `J`-invariant (`main.tex:431`). -/
  ltr_invariant : ∀ (x : N) {N₁ : TangentSpace I (ι x)},
    N₁ ∈ L.lightlikeTransversal x → J (ι x) N₁ ∈ L.lightlikeTransversal x
  /-- `J(dι(D_0)) ≤ dι(D_1) ⊕ D_2` (`main.tex:591-592`). -/
  J_D0_subset : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ D0 x →
      J (ι x) (mfderiv I' I ι x v) ∈
        Submodule.map (mfderiv I' I ι x).toLinearMap (D1 x) ⊔ D2 x
  /-- `J(dι(D_1)) ≤ dι(D_0) ⊕ D_3` (`main.tex:592-593`). -/
  J_D1_subset : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ D1 x →
      J (ι x) (mfderiv I' I ι x v) ∈
        Submodule.map (mfderiv I' I ι x).toLinearMap (D0 x) ⊔ D3 x
  /-- `J(D_2) ≤ dι(D_0) ⊕ D_3`. -/
  J_D2_subset : ∀ (x : N) {Z : TangentSpace I (ι x)},
    Z ∈ D2 x → J (ι x) Z ∈ Submodule.map (mfderiv I' I ι x).toLinearMap (D0 x) ⊔ D3 x
  /-- `J(D_3) ≤ dι(D_1) ⊕ D_2`. -/
  J_D3_subset : ∀ (x : N) {Z : TangentSpace I (ι x)},
    Z ∈ D3 x → J (ι x) Z ∈ Submodule.map (mfderiv I' I ι x).toLinearMap (D1 x) ⊔ D2 x
  /-- `μ = D_2 ⊕ D_3` is generated as the transversal image of `D_0 ⊕ D_1`. -/
  mu_subset_transvJ_Dplus : ∀ (x : N) {Z : TangentSpace I (ι x)},
    Z ∈ D2 x ⊔ D3 x →
      ∃ z ∈ D0 x ⊔ D1 x, L.screenTransvProj x (J (ι x) (mfderiv I' I ι x z)) = Z
  /-- Nonzero vectors in `D'' = D_0 ⊕ D_1` have nonzero tangential `J`-projection. -/
  tanJ_ne_zero_of_mem_Dplus : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ D0 x ⊔ D1 x → v ≠ 0 → L.tanProj x (J (ι x) (mfderiv I' I ι x v)) ≠ 0
  /-- Nonzero vectors in `D'' = D_0 ⊕ D_1` have nonzero transversal `J`-projection. -/
  transvJ_ne_zero_of_mem_Dplus : ∀ (x : N) {v : TangentSpace I' x},
    v ∈ D0 x ⊔ D1 x → v ≠ 0 → L.screenTransvProj x (J (ι x) (mfderiv I' I ι x v)) ≠ 0

/-- A lightlike submanifold `L` is **screen semi-invariant (SSI)** (`main.tex:106-134`) if
`S(TN) = D_inv ⊕_⊥ D_anti` with `D_inv` and `Rad(TN)` `J`-invariant and `D_anti`
`J`-anti-invariant (`J(dι(D_anti)) ≤ S(TN^⊥)`). -/
@[expose] def IsSSILightlike (L : PseudoRiemannian.LightlikeSubmanifold (I' := I') g ι)
    (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  ∃ D_inv D_anti : Π x : N, Submodule ℝ (TangentSpace I' x),
    (∀ x : N, D_inv x ≤ L.screen x) ∧
    (∀ x : N, D_anti x ≤ L.screen x) ∧
    (∀ x : N, D_inv x ⊔ D_anti x = L.screen x) ∧
    (∀ (x : N) {u v : TangentSpace I' x},
      u ∈ D_inv x → v ∈ D_anti x → PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0) ∧
    (∀ (x : N) {v : TangentSpace I' x},
      v ∈ D_inv x → ∃ w ∈ D_inv x, J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x w) ∧
    (∀ (x : N) {v : TangentSpace I' x},
      v ∈ D_anti x → J (ι x) (mfderiv I' I ι x v) ∈ L.screenTransversal x) ∧
    (∀ (x : N) {ξ : TangentSpace I' x},
      ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x →
        ∃ η ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x,
          J (ι x) (mfderiv I' I ι x ξ) = mfderiv I' I ι x η)

namespace SASISubmanifold

variable {L : PseudoRiemannian.LightlikeSubmanifold (I' := I') g ι}
  {hK : PseudoRiemannian.IsIndefiniteKaehler g cov J}
  (S : SASISubmanifold L hK)

/-- The invariant distribution `D' = D ⊕_⊥ Rad(TN)` (`main.tex:437`). -/
@[expose] def Dprime (x : N) : Submodule ℝ (TangentSpace I' x) :=
  S.D x ⊔ PseudoRiemannian.radicalDistribution (I' := I') g ι x

/-- The mixed screen distribution `D'' = D_0 ⊕_⊥ D_1` (`main.tex:418-419`). -/
@[expose] def Dplus (x : N) : Submodule ℝ (TangentSpace I' x) :=
  S.D0 x ⊔ S.D1 x

/-- The mixed screen-transversal distribution `μ = D_2 ⊕_⊥ D_3` (`main.tex:428`). -/
@[expose] def mu (x : N) : Submodule ℝ (TangentSpace I (ι x)) :=
  S.D2 x ⊔ S.D3 x

/-- A SASI-lightlike submanifold is **proper** if `D'' = D_0 ⊕ D_1` is nontrivial at every
point. -/
@[expose] def IsProper : Prop :=
  ∀ x : N, Nontrivial (S.Dplus x)

/-- Total `J`-invariance of the tangent bundle `TN`: `J(dι(T_x N)) ≤ dι(T_x N)` at every point. -/
@[expose] def IsInvariant (S : SASISubmanifold L hK) : Prop :=
  let _ := S
  ∀ (x : N) (v : TangentSpace I' x),
    ∃ w : TangentSpace I' x, J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x w

/-- Tangential `J`-operator `T : T_x N →ₗ[ℝ] T_x N` defined by `J(dι_x v) = dι_x(T v) + w v`
(`Eq. (a!)`, `main.tex:580`). -/
@[expose] def tanJ (S : SASISubmanifold L hK) (x : N) :
    TangentSpace I' x →ₗ[ℝ] TangentSpace I' x :=
  let _ := S
  (L.tanProj x).comp ((J.toEndomorphism (ι x)).toLinearMap.comp (mfderiv I' I ι x).toLinearMap)

/-- Transversal `J`-operator `w : T_x N →ₗ[ℝ] S(T_x N^⊥)` defined by
`J(dι_x v) = dι_x(T v) + w v` (`Eq. (a!)`, `main.tex:580`). -/
@[expose] def transvJ (S : SASISubmanifold L hK) (x : N) :
    TangentSpace I' x →ₗ[ℝ] TangentSpace I (ι x) :=
  let _ := S
  (L.screenTransversal x).subtype.comp
    ((L.screenTransvProj x).comp
      ((J.toEndomorphism (ι x)).toLinearMap.comp (mfderiv I' I ι x).toLinearMap))

/-- Tangential part `B : T_{ι(x)} M →ₗ[ℝ] T_x N` of `J Ω` (`Eq. (c)`, `main.tex:600`). -/
@[expose] def tanTransvJ (S : SASISubmanifold L hK) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] TangentSpace I' x :=
  let _ := S
  (L.tanProj x).comp (J.toEndomorphism (ι x)).toLinearMap

/-- Transversal part `C : T_{ι(x)} M →ₗ[ℝ] tr(T_x N)` of `J Ω` (`Eq. (c)`, `main.tex:600`). -/
@[expose] def transvTransvJ (S : SASISubmanifold L hK) (x : N) :
    TangentSpace I (ι x) →ₗ[ℝ] TangentSpace I (ι x) :=
  let _ := S
  (L.lightlikeTransversal x).subtype.comp
      ((L.ltrProj x).comp (J.toEndomorphism (ι x)).toLinearMap) +
    (L.screenTransversal x).subtype.comp
      ((L.screenTransvProj x).comp (J.toEndomorphism (ι x)).toLinearMap)

theorem tanJ_apply (x : N) (v : TangentSpace I' x) :
    S.tanJ x v = L.tanProj x (J (ι x) (mfderiv I' I ι x v)) := rfl

theorem transvJ_apply (x : N) (v : TangentSpace I' x) :
    S.transvJ x v = (L.screenTransvProj x (J (ι x) (mfderiv I' I ι x v)) : TangentSpace I (ι x)) :=
  rfl

theorem transvJ_mem_screenTransversal (x : N) (v : TangentSpace I' x) :
    S.transvJ x v ∈ L.screenTransversal x :=
  (L.screenTransvProj x _).2

theorem tanTransvJ_apply (x : N) (Ω : TangentSpace I (ι x)) :
    S.tanTransvJ x Ω = L.tanProj x (J (ι x) Ω) := rfl

theorem transvTransvJ_apply (x : N) (Ω : TangentSpace I (ι x)) :
    S.transvTransvJ x Ω =
      (L.ltrProj x (J (ι x) Ω) : TangentSpace I (ι x)) +
        (L.screenTransvProj x (J (ι x) Ω) : TangentSpace I (ι x)) := rfl

/-- `J(dι_x v)` has zero `ltr(T_x N)` component for every `v ∈ T_x N`. -/
theorem ltrProj_J_mfderiv_eq_zero (S : SASISubmanifold L hK) (x : N) (v : TangentSpace I' x) :
    (L.ltrProj x (J (ι x) (mfderiv I' I ι x v)) : TangentSpace I (ι x)) = 0 := by
  have hv_mem : v ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊔ L.screen x := by
    rw [(L.isCompl_rad_screen x).sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨ξ, hξ, u, hu, rfl⟩
  rw [map_add]
  dsimp only
  rw [map_add, map_add, Submodule.coe_add]
  have h1 : (L.ltrProj x (J (ι x) (mfderiv I' I ι x ξ)) : TangentSpace I (ι x)) = 0 := by
    rcases S.rad_invariant x hξ with ⟨η, _, hη⟩
    rw [hη, L.ltrProj_mfderiv]
  have hu_mem : u ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := by
    rw [S.sup_screen_eq x]
    exact hu
  rcases Submodule.mem_sup.mp hu_mem with ⟨u12, hu12, u34, hu34, rfl⟩
  rcases Submodule.mem_sup.mp hu12 with ⟨u1, hu1, u2, hu2, rfl⟩
  rcases Submodule.mem_sup.mp hu34 with ⟨u3, hu3, u4, hu4, rfl⟩
  have hD : (L.ltrProj x (J (ι x) (mfderiv I' I ι x u1)) : TangentSpace I (ι x)) = 0 := by
    rcases S.D_invariant x hu1 with ⟨w, _, hw⟩
    rw [hw, L.ltrProj_mfderiv]
  have hDs : (L.ltrProj x (J (ι x) (mfderiv I' I ι x u2)) : TangentSpace I (ι x)) = 0 :=
    L.ltrProj_of_mem_screenTransversal x (S.Dstar_antiInvariant x hu2)
  have hD0 : (L.ltrProj x (J (ι x) (mfderiv I' I ι x u3)) : TangentSpace I (ι x)) = 0 := by
    rcases Submodule.mem_sup.mp (S.J_D0_subset x hu3) with ⟨_, ⟨w, _, rfl⟩, Z, hZ, hsum⟩
    rw [← hsum, map_add, Submodule.coe_add]
    simp only [ContinuousLinearMap.coe_coe, L.ltrProj_mfderiv,
      L.ltrProj_of_mem_screenTransversal x (S.D2_le_screenTransversal x hZ), add_zero]
  have hD1 : (L.ltrProj x (J (ι x) (mfderiv I' I ι x u4)) : TangentSpace I (ι x)) = 0 := by
    rcases Submodule.mem_sup.mp (S.J_D1_subset x hu4) with ⟨_, ⟨w, _, rfl⟩, Z, hZ, hsum⟩
    rw [← hsum, map_add, Submodule.coe_add]
    simp only [ContinuousLinearMap.coe_coe, L.ltrProj_mfderiv,
      L.ltrProj_of_mem_screenTransversal x (S.D3_le_screenTransversal x hZ), add_zero]
  simp only [map_add, Submodule.coe_add, h1, hD, hDs, hD0, hD1, add_zero]

/-- **Equation `(a!)` (`main.tex:580`)**: `J(dι_x v) = dι_x(T v) + w v` for every `v ∈ T_x N`. -/
theorem J_mfderiv_eq_tanJ_add_transvJ (x : N) (v : TangentSpace I' x) :
    J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x (S.tanJ x v) + S.transvJ x v := by
  have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (J (ι x) (mfderiv I' I ι x v))
  rw [S.ltrProj_J_mfderiv_eq_zero x v, add_zero] at hd
  exact hd

/-- **Equation `(c)` (`main.tex:600`)**: `J Ω = dι_x(B Ω) + C Ω` for every `Ω ∈ T_{ι(x)} M`. -/
theorem J_eq_tanTransvJ_add_transvTransvJ (x : N) (Ω : TangentSpace I (ι x)) :
    J (ι x) Ω = mfderiv I' I ι x (S.tanTransvJ x Ω) + S.transvTransvJ x Ω := by
  have hd := L.eq_mfderiv_tanProj_add_ltrProj_add_screenTransvProj x (J (ι x) Ω)
  simpa only [tanTransvJ_apply, transvTransvJ_apply, add_assoc] using hd

/-- On `D' = D ⊕ Rad(TN)`, `w v = 0` and `J(dι v) = dι(T v)`. -/
theorem transvJ_eq_zero_of_mem_Dprime (x : N) {v : TangentSpace I' x} (hv : v ∈ S.Dprime x) :
    S.transvJ x v = 0 := by
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, ξ, hξ, rfl⟩
  rw [map_add]
  have h1 : S.transvJ x u = 0 := by
    rcases S.D_invariant x hu with ⟨w, _, hw⟩
    simp [transvJ_apply, hw]
  have h2 : S.transvJ x ξ = 0 := by
    rcases S.rad_invariant x hξ with ⟨η, _, hη⟩
    simp [transvJ_apply, hη]
  rw [h1, h2, add_zero]

/-- On `D^*`, `T v = 0` and `J(dι v) = w v ∈ S(TN^⊥)`. -/
theorem tanJ_eq_zero_of_mem_Dstar (x : N) {v : TangentSpace I' x} (hv : v ∈ S.Dstar x) :
    S.tanJ x v = 0 := by
  simp [tanJ_apply, L.tanProj_of_mem_screenTransversal x (S.Dstar_antiInvariant x hv)]

/-- `D'` is `J`-invariant (`J(dι(D')) ≤ dι(D')`). -/
theorem Dprime_invariant (x : N) {v : TangentSpace I' x} (hv : v ∈ S.Dprime x) :
    ∃ w ∈ S.Dprime x, J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x w := by
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, ξ, hξ, rfl⟩
  rcases S.D_invariant x hu with ⟨u', hu', hJu⟩
  rcases S.rad_invariant x hξ with ⟨ξ', hξ', hJξ⟩
  refine ⟨u' + ξ', Submodule.add_mem _ (Submodule.mem_sup_left hu')
    (Submodule.mem_sup_right hξ'), ?_⟩
  rw [map_add]
  dsimp only at hJu hJξ ⊢
  rw [map_add, hJu, hJξ, map_add]

/-- Every vector in `T_x N` splits uniquely into `D'`, `D^*`, and `D''` parts. -/
theorem exists_mem_Dprime_Dstar_Dplus (x : N) (v : TangentSpace I' x) :
    ∃ (u₁ u₂ u₃ : TangentSpace I' x),
      u₁ ∈ S.Dprime x ∧ u₂ ∈ S.Dstar x ∧ u₃ ∈ S.Dplus x ∧ v = u₁ + u₂ + u₃ := by
  have hv_mem : v ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊔ L.screen x := by
    rw [(L.isCompl_rad_screen x).sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨ξ, hξ, s, hs, rfl⟩
  have hs_mem : s ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := by
    rw [S.sup_screen_eq x]
    exact hs
  rcases Submodule.mem_sup.mp hs_mem with ⟨d12, hd12, d34, hd34, rfl⟩
  rcases Submodule.mem_sup.mp hd12 with ⟨d, hd, ds, hds, rfl⟩
  refine ⟨d + ξ, ds, d34,
    Submodule.add_mem _ (Submodule.mem_sup_left hd) (Submodule.mem_sup_right hξ),
    hds, hd34, ?_⟩
  abel

/-- `w v = 0 ↔ v ∈ D'` (`main.tex:711`). -/
theorem transvJ_eq_zero_iff_mem_Dprime (x : N) (v : TangentSpace I' x) :
    S.transvJ x v = 0 ↔ v ∈ S.Dprime x := by
  refine ⟨fun hw0 ↦ ?_, S.transvJ_eq_zero_of_mem_Dprime x⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x v with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  have hw_u1 : S.transvJ x u₁ = 0 := S.transvJ_eq_zero_of_mem_Dprime x hu₁
  have hw_u2 : S.transvJ x u₂ = J (ι x) (mfderiv I' I ι x u₂) := by
    simp [transvJ_apply,
      L.screenTransvProj_of_mem_screenTransversal x (S.Dstar_antiInvariant x hu₂)]
  have hw_u3 : S.transvJ x u₃ ∈ S.mu x := by
    rcases Submodule.mem_sup.mp hu₃ with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · rcases Submodule.mem_sup.mp (S.J_D0_subset x ha) with ⟨_, ⟨y, _, rfl⟩, Z, hZ, hsum⟩
      have h0 : S.transvJ x a = Z := by
        simp [transvJ_apply, ← hsum, map_add,
          L.screenTransvProj_of_mem_screenTransversal x (S.D2_le_screenTransversal x hZ)]
      rw [h0]
      exact Submodule.mem_sup_left hZ
    · rcases Submodule.mem_sup.mp (S.J_D1_subset x hb) with ⟨_, ⟨y, _, rfl⟩, Z, hZ, hsum⟩
      have h0 : S.transvJ x b = Z := by
        simp [transvJ_apply, ← hsum, map_add,
          L.screenTransvProj_of_mem_screenTransversal x (S.D3_le_screenTransversal x hZ)]
      rw [h0]
      exact Submodule.mem_sup_right hZ
  have hsum_w : J (ι x) (mfderiv I' I ι x u₂) + S.transvJ x u₃ = 0 := by
    rw [map_add, map_add, hw_u1, zero_add, hw_u2] at hw0
    exact hw0
  have hu3_zero : u₃ = 0 := by
    by_contra hu3_ne
    have hw3_ne : S.transvJ x u₃ ≠ 0 := by
      intro h0
      exact S.transvJ_ne_zero_of_mem_Dplus x hu₃ hu3_ne (Subtype.ext h0)
    have hJ2_mem_mu : J (ι x) (mfderiv I' I ι x u₂) ∈ S.mu x := by
      have heq : J (ι x) (mfderiv I' I ι x u₂) = -S.transvJ x u₃ :=
        eq_neg_of_add_eq_zero_left hsum_w
      rw [heq]
      exact Submodule.neg_mem _ hw_u3
    have hortho_u2 :
        ∀ w ∈ L.screen x, PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w = 0 := by
      intro w hw
      have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
      rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
      rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
      rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
      have h_d : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ wd = 0 := by
        rw [(PseudoRiemannian.inducedMetric_symm g ι x).eq]
        exact S.ortho_D_Dstar x hwd hu₂
      have h_0 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w0 = 0 :=
        S.ortho_Dstar_D0 x hu₂ hw0'
      have h_1 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ w1 = 0 :=
        S.ortho_Dstar_D1 x hu₂ hw1'
      have h_ds : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ wds = 0 := by
        -- `J(dι u₂) ∈ μ` is orthogonal to `J(dι wds)` via `J(D_2) ≤ dι(D_0) ⊔ D_3` etc.
        rcases Submodule.mem_sup.mp hJ2_mem_mu with ⟨Z2, hZ2, Z3, hZ3, hZ23⟩
        have h1 : g (ι x) (J (ι x) (mfderiv I' I ι x u₂)) (J (ι x) (mfderiv I' I ι x wds)) =
            g (ι x) (mfderiv I' I ι x u₂) (mfderiv I' I ι x wds) :=
          hK.hermitian (ι x) _ _
        rw [← hZ23, map_add, add_apply] at h1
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
        rw [hZ2_ortho, hZ3_ortho, add_zero] at h1
        exact h1.symm
      simp only [map_add, h_d, h_ds, h_0, h_1, add_zero]
    have hu2_zero : u₂ = 0 := L.eq_zero_of_mem_screen_of_ortho x (S.Dstar_le_screen x hu₂) hortho_u2
    rw [hu2_zero, map_zero] at hsum_w
    dsimp only at hsum_w
    rw [map_zero, zero_add] at hsum_w
    exact hw3_ne hsum_w
  have hu2_zero : u₂ = 0 := by
    rw [hu3_zero, map_zero, add_zero] at hsum_w
    have h0 : mfderiv I' I ι x u₂ = 0 := by
      have := congrArg (J (ι x)) hsum_w
      rw [J.apply_apply] at this
      simp only [map_zero] at this
      exact neg_eq_zero.mp this
    exact L.mfderiv_injective x (h0.trans (map_zero _).symm)
  rw [hu2_zero, hu3_zero, add_zero, add_zero]
  exact hu₁

/-- `T v = 0 ↔ v ∈ D^*` (`main.tex:739`). -/
theorem tanJ_eq_zero_iff_mem_Dstar (x : N) (v : TangentSpace I' x) :
    S.tanJ x v = 0 ↔ v ∈ S.Dstar x := by
  refine ⟨fun hT0 ↦ ?_, S.tanJ_eq_zero_of_mem_Dstar x⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x v with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  have hT_u2 : S.tanJ x u₂ = 0 := S.tanJ_eq_zero_of_mem_Dstar x hu₂
  have hT_u1 : S.tanJ x u₁ ∈ S.Dprime x := by
    rcases S.Dprime_invariant x hu₁ with ⟨w, hw, hJw⟩
    have : S.tanJ x u₁ = w := by simp [tanJ_apply, hJw]
    rwa [this]
  have hT_u3 : S.tanJ x u₃ ∈ S.Dplus x := by
    rcases Submodule.mem_sup.mp hu₃ with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · rcases Submodule.mem_sup.mp (S.J_D0_subset x ha) with ⟨_, ⟨y, hy, rfl⟩, Z, hZ, hsum⟩
      have h0 : S.tanJ x a = y := by
        simp [tanJ_apply, ← hsum, map_add,
          L.tanProj_of_mem_screenTransversal x (S.D2_le_screenTransversal x hZ)]
      rw [h0]
      exact Submodule.mem_sup_right hy
    · rcases Submodule.mem_sup.mp (S.J_D1_subset x hb) with ⟨_, ⟨y, hy, rfl⟩, Z, hZ, hsum⟩
      have h0 : S.tanJ x b = y := by
        simp [tanJ_apply, ← hsum, map_add,
          L.tanProj_of_mem_screenTransversal x (S.D3_le_screenTransversal x hZ)]
      rw [h0]
      exact Submodule.mem_sup_left hy
  rw [map_add, map_add, hT_u2, add_zero] at hT0
  have hu3_zero : u₃ = 0 := by
    by_contra hu3_ne
    have hT3_ne : S.tanJ x u₃ ≠ 0 := S.tanJ_ne_zero_of_mem_Dplus x hu₃ hu3_ne
    have hT3_mem_Dp : S.tanJ x u₃ ∈ S.Dprime x := by
      have heq : S.tanJ x u₃ = -S.tanJ x u₁ := eq_neg_of_add_eq_zero_right hT0
      rw [heq]
      exact Submodule.neg_mem _ hT_u1
    -- `D' ⊓ D'' = ⊥` since `D' = D ⊔ Rad` and `D'' ≤ S(TN)` is orthogonal to `D`
    rcases Submodule.mem_sup.mp hT3_mem_Dp with ⟨d, hd, ξ, hξ, hdξ⟩
    have hξ0 : ξ = 0 := by
      have hmem : ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x := by
        refine ⟨hξ, ?_⟩
        have heq : ξ = S.tanJ x u₃ - d := eq_sub_of_add_eq' hdξ
        rw [heq]
        refine Submodule.sub_mem _ ?_ (S.D_le_screen x hd)
        rcases Submodule.mem_sup.mp hT_u3 with ⟨a, ha, b, hb, hab⟩
        rw [← hab]
        exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
      rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hξ0, add_zero] at hdξ
    have hd_zero : d = 0 := by
      apply L.eq_zero_of_mem_screen_of_ortho x (S.D_le_screen x hd)
      intro w hw
      have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
      rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
      rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
      rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
      have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wd = 0 := by
        rw [hdξ]
        rcases Submodule.mem_sup.mp hT_u3 with ⟨a, ha, b, hb, hab⟩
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
    rw [hd_zero] at hdξ
    exact hT3_ne hdξ.symm
  have hu1_zero : u₁ = 0 := by
    rw [hu3_zero, map_zero, add_zero] at hT0
    rcases S.Dprime_invariant x hu₁ with ⟨w, hw, hJw⟩
    have hw0 : w = 0 := by
      have : S.tanJ x u₁ = w := by simp [tanJ_apply, hJw]
      rwa [← this]
    rw [hw0, map_zero] at hJw
    have h0 : mfderiv I' I ι x u₁ = 0 := by
      have := congrArg (J (ι x)) hJw
      rw [J.apply_apply] at this
      simp only [map_zero] at this
      exact neg_eq_zero.mp this
    exact L.mfderiv_injective x (h0.trans (map_zero _).symm)
  rw [hu1_zero, hu3_zero, zero_add, add_zero]
  exact hu₂

/-- For `v ∈ D'' = D_0 ⊕ D_1`, `T v ∈ D''`. -/
theorem tanJ_mem_Dplus (x : N) {v : TangentSpace I' x} (hv : v ∈ S.Dplus x) :
    S.tanJ x v ∈ S.Dplus x := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · rcases Submodule.mem_sup.mp (S.J_D0_subset x ha) with ⟨_, ⟨y, hy, rfl⟩, Z, hZ, hsum⟩
    have h0 : S.tanJ x a = y := by
      simp [tanJ_apply, ← hsum, map_add,
        L.tanProj_of_mem_screenTransversal x (S.D2_le_screenTransversal x hZ)]
    rw [h0]
    exact Submodule.mem_sup_right hy
  · rcases Submodule.mem_sup.mp (S.J_D1_subset x hb) with ⟨_, ⟨y, hy, rfl⟩, Z, hZ, hsum⟩
    have h0 : S.tanJ x b = y := by
      simp [tanJ_apply, ← hsum, map_add,
        L.tanProj_of_mem_screenTransversal x (S.D3_le_screenTransversal x hZ)]
    rw [h0]
    exact Submodule.mem_sup_left hy

/-- For `v ∈ D'' = D_0 ⊕ D_1`, `w v ∈ μ = D_2 ⊕ D_3`. -/
theorem transvJ_mem_mu (x : N) {v : TangentSpace I' x} (hv : v ∈ S.Dplus x) :
    S.transvJ x v ∈ S.mu x := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · rcases Submodule.mem_sup.mp (S.J_D0_subset x ha) with ⟨_, ⟨y, _, rfl⟩, Z, hZ, hsum⟩
    have h0 : S.transvJ x a = Z := by
      simp [transvJ_apply, ← hsum, map_add,
        L.screenTransvProj_of_mem_screenTransversal x (S.D2_le_screenTransversal x hZ)]
    rw [h0]
    exact Submodule.mem_sup_left hZ
  · rcases Submodule.mem_sup.mp (S.J_D1_subset x hb) with ⟨_, ⟨y, _, rfl⟩, Z, hZ, hsum⟩
    have h0 : S.transvJ x b = Z := by
      simp [transvJ_apply, ← hsum, map_add,
        L.screenTransvProj_of_mem_screenTransversal x (S.D3_le_screenTransversal x hZ)]
    rw [h0]
    exact Submodule.mem_sup_right hZ

/-- **Proposition 1 (`main.tex:448-452`)**: a SASI-lightlike submanifold is a screen
semi-invariant (SSI) lightlike submanifold if and only if `D'' = D_0 ⊕_⊥ D_1` is `J`-invariant
(equivalently, `w` vanishes on `D''`). -/
theorem isSSILightlike_iff_Dplus_invariant :
    IsSSILightlike L J ↔
      ∀ (x : N) {v : TangentSpace I' x},
        v ∈ S.Dplus x → ∃ w ∈ S.Dplus x, J (ι x) (mfderiv I' I ι x v) = mfderiv I' I ι x w := by
  refine ⟨fun ⟨D_inv, D_anti, _, hDanti_le, hsup, _, hDinv_J, hDanti_J, _⟩ x v hv ↦ ?_,
    fun hDp_inv ↦ ?_⟩
  · have hv_scr : v ∈ L.screen x := by
      rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
      exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
    have hv_mem : v ∈ D_inv x ⊔ D_anti x := (hsup x).symm ▸ hv_scr
    rcases Submodule.mem_sup.mp hv_mem with ⟨vi, hvi, va, hva, rfl⟩
    have hw_vi : S.transvJ x vi = 0 := by
      rcases hDinv_J x hvi with ⟨wi, _, hJvi⟩
      simp [transvJ_apply, hJvi]
    have hw_eq : S.transvJ x (vi + va) = J (ι x) (mfderiv I' I ι x va) := by
      rw [map_add, hw_vi, zero_add]
      simp [transvJ_apply,
        L.screenTransvProj_of_mem_screenTransversal x (hDanti_J x hva)]
    have hJva_mu : J (ι x) (mfderiv I' I ι x va) ∈ S.mu x := by
      rw [← hw_eq]
      exact S.transvJ_mem_mu x hv
    have hva_zero : va = 0 := by
      rcases S.mu_subset_transvJ_Dplus x hJva_mu with ⟨z, hz, hJz⟩
      have hdecomp := S.J_mfderiv_eq_tanJ_add_transvJ x z
      change J (ι x) (mfderiv I' I ι x z) =
        mfderiv I' I ι x (S.tanJ x z) + L.screenTransvProj x (J (ι x) (mfderiv I' I ι x z))
        at hdecomp
      rw [hJz] at hdecomp
      have hJ2 := congrArg (J (ι x)) hdecomp
      have hJz2 := J.apply_apply (ι x) (mfderiv I' I ι x z)
      have hJva2 := J.apply_apply (ι x) (mfderiv I' I ι x va)
      dsimp only at hJ2 hJz2 hJva2
      rw [map_add, hJz2, hJva2] at hJ2
      have hdiff : mfderiv I' I ι x (va - z) = J (ι x) (mfderiv I' I ι x (S.tanJ x z)) := by
        rw [map_sub, sub_eq_iff_eq_add]
        calc mfderiv I' I ι x va
            = -(-mfderiv I' I ι x va) := (neg_neg _).symm
          _ = -(J (ι x) (mfderiv I' I ι x (S.tanJ x z)) + -mfderiv I' I ι x va -
                J (ι x) (mfderiv I' I ι x (S.tanJ x z))) := by abel
          _ = -(-mfderiv I' I ι x z - J (ι x) (mfderiv I' I ι x (S.tanJ x z))) := by rw [← hJ2]
          _ = J (ι x) (mfderiv I' I ι x (S.tanJ x z)) + mfderiv I' I ι x z := by abel
      have hTz_Dp : S.tanJ x z ∈ S.Dprime x := by
        rw [← S.transvJ_eq_zero_iff_mem_Dprime]
        have hproj := congrArg
          (fun u ↦ ((L.screenTransvProj x u : L.screenTransversal x) : TangentSpace I (ι x))) hdiff
        dsimp only at hproj
        rw [L.screenTransvProj_mfderiv] at hproj
        exact hproj.symm
      have hTz_Dplus : S.tanJ x z ∈ S.Dplus x := S.tanJ_mem_Dplus x hz
      have hTz_zero : S.tanJ x z = 0 := by
        rcases Submodule.mem_sup.mp hTz_Dp with ⟨d, hd, ξ, hξ, hdξ⟩
        have hξ0 : ξ = 0 := by
          have hmem : ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊓ L.screen x := by
            refine ⟨hξ, ?_⟩
            have heq : ξ = S.tanJ x z - d := eq_sub_of_add_eq' hdξ
            rw [heq]
            refine Submodule.sub_mem _ ?_ (S.D_le_screen x hd)
            rcases Submodule.mem_sup.mp hTz_Dplus with ⟨a, ha, b, hb, hab⟩
            rw [← hab]
            exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
          rw [(L.isCompl_rad_screen x).inf_eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        rw [hξ0, add_zero] at hdξ
        have hd_zero : d = 0 := by
          apply L.eq_zero_of_mem_screen_of_ortho x (S.D_le_screen x hd)
          intro w hw
          have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
          rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
          rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
          rcases Submodule.mem_sup.mp hw34 with ⟨w0, hw0', w1, hw1', rfl⟩
          have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x d wd = 0 := by
            rw [hdξ]
            rcases Submodule.mem_sup.mp hTz_Dplus with ⟨a, ha, b, hb, hab⟩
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
        rw [hd_zero] at hdξ
        exact hdξ.symm
      have hz_zero : z = 0 := by
        by_contra hz_ne
        exact S.tanJ_ne_zero_of_mem_Dplus x hz hz_ne hTz_zero
      rw [hTz_zero, hz_zero, sub_zero, map_zero] at hdiff
      dsimp only at hdiff
      rw [map_zero] at hdiff
      exact L.mfderiv_injective x (hdiff.trans (map_zero _).symm)
    have hw_zero : S.transvJ x (vi + va) = 0 := by
      rw [hva_zero, add_zero, hw_vi]
    refine ⟨S.tanJ x (vi + va), S.tanJ_mem_Dplus x hv, ?_⟩
    have hd := S.J_mfderiv_eq_tanJ_add_transvJ x (vi + va)
    rwa [hw_zero, add_zero] at hd
  · refine ⟨fun x ↦ S.D x ⊔ S.Dplus x, S.Dstar, ?_, S.Dstar_le_screen, ?_, ?_, ?_,
      S.Dstar_antiInvariant, S.rad_invariant⟩
    · intro x
      refine sup_le (S.D_le_screen x) ?_
      exact sup_le (S.D0_le_screen x) (S.D1_le_screen x)
    · intro x
      calc (S.D x ⊔ S.Dplus x) ⊔ S.Dstar x
          = S.D x ⊔ S.Dstar x ⊔ S.Dplus x := sup_right_comm _ _ _
        _ = L.screen x := S.sup_screen_eq x
    · intro x u v hu hv
      rcases Submodule.mem_sup.mp hu with ⟨ud, hud, up, hup, rfl⟩
      rcases Submodule.mem_sup.mp hup with ⟨u0, hu0, u1, hu1, rfl⟩
      simp only [map_add, LinearMap.add_apply]
      have h0 : PseudoRiemannian.inducedMetric (I' := I') g ι x u0 v = 0 :=
        ((PseudoRiemannian.inducedMetric_symm g ι x).eq u0 v).trans (S.ortho_Dstar_D0 x hv hu0)
      have h1 : PseudoRiemannian.inducedMetric (I' := I') g ι x u1 v = 0 :=
        ((PseudoRiemannian.inducedMetric_symm g ι x).eq u1 v).trans (S.ortho_Dstar_D1 x hv hu1)
      rw [S.ortho_D_Dstar x hud hv, h0, h1, add_zero, add_zero]
    · intro x v hv
      rcases Submodule.mem_sup.mp hv with ⟨ud, hud, up, hup, rfl⟩
      rcases S.D_invariant x hud with ⟨wd, hwd, hJud⟩
      rcases hDp_inv x hup with ⟨wp, hwp, hJup⟩
      refine ⟨wd + wp, Submodule.add_mem _ (Submodule.mem_sup_left hwd)
        (Submodule.mem_sup_right hwp), ?_⟩
      rw [map_add]
      dsimp only at hJud hJup ⊢
      rw [map_add, hJud, hJup, map_add]

/-- **Theorem 1, part (i) (`main.tex:624-625`, non-vacuous form)**: if a SASI-lightlike
submanifold has trivial screen (`S(TN) = {0}`), is coisotropic, or is totally lightlike, then its
tangent bundle is `J`-invariant. -/
theorem isInvariant_of_screen_eq_bot_or_coisotropic_or_totallyLightlike
    (hclass : (∀ x : N, L.screen x = ⊥) ∨
      PseudoRiemannian.IsCoisotropic L ∨
      PseudoRiemannian.IsTotallyLightlike L) :
    S.IsInvariant := by
  intro x v
  rcases hclass with hscr | hcoiso | htot
  · have hrad : v ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x := by
      have hc := L.isCompl_rad_screen x
      rw [hscr x] at hc
      have hv : v ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x ⊔ ⊥ :=
        hc.sup_eq_top ▸ trivial
      simpa using hv
    rcases S.rad_invariant x hrad with ⟨η, _, hη⟩
    exact ⟨η, hη⟩
  · have hscr0 : L.screenTransversal x = ⊥ := (hcoiso x).1
    have hw0 : S.transvJ x v = 0 := by
      have hmem : S.transvJ x v ∈ L.screenTransversal x := S.transvJ_mem_screenTransversal x v
      rwa [hscr0, Submodule.mem_bot] at hmem
    have hvDp : v ∈ S.Dprime x := (S.transvJ_eq_zero_iff_mem_Dprime x v).mp hw0
    rcases S.Dprime_invariant x hvDp with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · have hrad : v ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x :=
      (htot.tangent_eq_rad x).symm ▸ trivial
    rcases S.rad_invariant x hrad with ⟨η, _, hη⟩
    exact ⟨η, hη⟩

/-- **Theorem 1, part (i) (`main.tex:624-625`)**: if a SASI-lightlike submanifold is isotropic,
coisotropic, or totally lightlike, then its tangent bundle is `J`-invariant. -/
theorem isInvariant_of_nonproper_class
    (hclass : PseudoRiemannian.IsIsotropic L ∨
      PseudoRiemannian.IsCoisotropic L ∨
      PseudoRiemannian.IsTotallyLightlike L) :
    S.IsInvariant :=
  S.isInvariant_of_screen_eq_bot_or_coisotropic_or_totallyLightlike
    (hclass.elim (fun h ↦ Or.inl fun x ↦ (h x).1) Or.inr)

/-- **Theorem 1, part (ii) (`main.tex:627-628`, non-vacuous formulation)**: a SASI-lightlike
submanifold with trivial screen distribution (`S(TN) = {0}`) has trivial screen transversal bundle
(`S(TN^⊥) = {0}`), hence is totally lightlike. -/
theorem isTotallyLightlike_of_screen_eq_bot (S : SASISubmanifold L hK)
    (hscr : ∀ x : N, L.screen x = ⊥) :
    PseudoRiemannian.IsTotallyLightlike L := by
  intro x
  refine ⟨hscr x, ?_⟩
  have hscr0 : L.screen x = ⊥ := hscr x
  have hDs0 : S.Dstar x = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have : v ∈ L.screen x := S.Dstar_le_screen x hv
    rwa [hscr0] at this
  have hD0_0 : S.D0 x = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have : v ∈ L.screen x := S.D0_le_screen x hv
    rwa [hscr0] at this
  have hD1_0 : S.D1 x = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have : v ∈ L.screen x := S.D1_le_screen x hv
    rwa [hscr0] at this
  have hmu0 : S.D2 x ⊔ S.D3 x = ⊥ := by
    rw [eq_bot_iff]
    intro Z hZ
    rcases S.mu_subset_transvJ_Dplus x hZ with ⟨z, hz, rfl⟩
    rw [hD0_0, hD1_0, bot_sup_eq, Submodule.mem_bot] at hz
    simp [hz]
  rw [← S.sup_screenTransversal_eq x, hDs0, Submodule.map_bot, Submodule.map_bot, hmu0, sup_bot_eq]

/-- **Theorem 1, part (ii) (`main.tex:627-628`, impossibility under strict `IsIsotropic`)**:
on any nonempty manifold `N`, a SASI-lightlike submanifold cannot satisfy strict
`PseudoRiemannian.IsIsotropic L` (which requires `Nontrivial (L.screenTransversal x)` in addition
to `L.screen x = ⊥`). -/
theorem not_isIsotropic [Nonempty N] (S : SASISubmanifold L hK) :
    ¬ PseudoRiemannian.IsIsotropic L := by
  intro hiso
  obtain ⟨x⟩ := ‹Nonempty N›
  have htot := S.isTotallyLightlike_of_screen_eq_bot fun y ↦ (hiso y).1
  have hbot : L.screenTransversal x = ⊥ := (htot x).2
  have hnt : Nontrivial (L.screenTransversal x) := (hiso x).2
  obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
  have ha : (a : TangentSpace I (ι x)) = 0 := (Submodule.eq_bot_iff _).mp hbot _ a.2
  have hb : (b : TangentSpace I (ι x)) = 0 := (Submodule.eq_bot_iff _).mp hbot _ b.2
  exact hab (Subtype.ext (ha.trans hb.symm))

end SASISubmanifold

end Core

end Papers.arxiv_2210_04509
