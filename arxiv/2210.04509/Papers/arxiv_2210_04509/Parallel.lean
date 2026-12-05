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
# Parallelism of Distributions on SASI-Lightlike Submanifolds

This module formalizes Section 3 (second half: metric-connection identities `(k)`, `(l)` and
parallelism characterizations of `D'`, `D^*`, and `D''` in Theorems 6, 7, and 8, labeled
`\label{B}`, and `\label{D}`) from Kazan and Yıldırım, *Screen Almost Semi-Invariant
Lightlike Submanifolds of Indefinite Kaehler Manifolds* (`arXiv:2210.04509v1`).

## Main declarations

- `Papers.arxiv_2210_04509.SASISubmanifold.inducedMetric_Dprime_Dstar_eq` (`Equation (k)`).
- `Papers.arxiv_2210_04509.SASISubmanifold.inducedMetric_Dprime_Dplus_eq` (`Equation (l)`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isParallel_Dprime_iff` (`Theorem 6`).
- `Papers.arxiv_2210_04509.SASISubmanifold.isParallel_Dstar_iff` (`Theorem 7`,
  repaired).
- `Papers.arxiv_2210_04509.SASISubmanifold.isParallel_Dplus_iff` (`Theorem 8`,
  repaired).

## Source correspondence

From `main.tex` (`arXiv:2210.04509v1`):
- Equations `(k)`–`(l)` (`main.tex:801-811`): `inducedMetric_Dprime_Dstar_eq`,
  `inducedMetric_Dprime_Dplus_eq`
- Theorem 6 (`\label{B}`, `main.tex:775-817`): `SASISubmanifold.isParallel_Dprime_iff`
- Theorem 7 (`\label{C}`, `main.tex:819-862`): `SASISubmanifold.isParallel_Dstar_iff`
- Theorem 8 (`\label{D}`, `main.tex:864-907`): `SASISubmanifold.isParallel_Dplus_iff`

## Formalization Notes

See `Papers/arxiv_2210_04509/README.md` (`## Formalization Notes`) regarding Theorems 7 and 8.
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

section Parallel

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

/-! ### 1. Section Helpers, Orthogonal Splittings, and Nondegeneracy -/

private theorem inducedConn_add_right
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    (X Y₁ Y₂ : Π y : N, TangentSpace I' y) (x : N) :
    GW.inducedConn X (Y₁ + Y₂) x = GW.inducedConn X Y₁ x + GW.inducedConn X Y₂ x := by
  have hfun : (fun y ↦ mfderiv I' I ι y ((Y₁ + Y₂) y)) =
      (fun y ↦ mfderiv I' I ι y (Y₁ y)) + (fun y ↦ mfderiv I' I ι y (Y₂ y)) := by
    ext y
    simp [Pi.add_apply, map_add]
  change L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y ((Y₁ + Y₂) y)) X x) =
    L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y₁ y)) X x) +
      L.tanProj x (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y₂ y)) X x)
  rw [hfun, Damb.deriv_add, map_add]

omit [IsManifold I' ∞ N] in
/-- `D` is `g_N`-orthogonal to `D'' = D_0 ⊕ D_1`. -/
theorem ortho_D_Dplus (S : SASISubmanifold L hK) (x : N)
    {u v : TangentSpace I' x} (hu : u ∈ S.D x) (hv : v ∈ S.Dplus x) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0 := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, S.ortho_D_D0 x hu ha, S.ortho_D_D1 x hu hb, add_zero]

omit [IsManifold I' ∞ N] in
/-- `D^*` is `g_N`-orthogonal to `D'' = D_0 ⊕ D_1`. -/
theorem ortho_Dstar_Dplus (S : SASISubmanifold L hK) (x : N)
    {u v : TangentSpace I' x} (hu : u ∈ S.Dstar x) (hv : v ∈ S.Dplus x) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0 := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, S.ortho_Dstar_D0 x hu ha, S.ortho_Dstar_D1 x hu hb, add_zero]

omit [IsManifold I' ∞ N] in
/-- `D' = D ⊕ Rad(TN)` is `g_N`-orthogonal to `D^*`. -/
theorem ortho_Dprime_Dstar (S : SASISubmanifold L hK) (x : N)
    {u v : TangentSpace I' x} (hu : u ∈ S.Dprime x) (hv : v ∈ S.Dstar x) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0 := by
  rcases Submodule.mem_sup.mp hu with ⟨d, hd, ξ, hξ, rfl⟩
  rw [map_add, LinearMap.add_apply, S.ortho_D_Dstar x hd hv,
    (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ v, add_zero]

omit [IsManifold I' ∞ N] in
/-- `D' = D ⊕ Rad(TN)` is `g_N`-orthogonal to `D''`. -/
theorem ortho_Dprime_Dplus (S : SASISubmanifold L hK) (x : N)
    {u v : TangentSpace I' x} (hu : u ∈ S.Dprime x) (hv : v ∈ S.Dplus x) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0 := by
  rcases Submodule.mem_sup.mp hu with ⟨d, hd, ξ, hξ, rfl⟩
  rw [map_add, LinearMap.add_apply, S.ortho_D_Dplus x hd hv,
    (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ v, add_zero]

omit [IsManifold I' ∞ N] in
private theorem nondegenerate_of_screen_split (S : SASISubmanifold L hK) (x : N)
    {p : Submodule ℝ (TangentSpace I' x)} (hp : p ≤ L.screen x)
    (hortho_pieces : ∀ u ∈ p,
      (∀ w ∈ p, PseudoRiemannian.inducedMetric (I' := I') g ι x u w = 0) →
        (∀ wd ∈ S.D x, PseudoRiemannian.inducedMetric (I' := I') g ι x u wd = 0) ∧
        (∀ wds ∈ S.Dstar x, PseudoRiemannian.inducedMetric (I' := I') g ι x u wds = 0) ∧
        (∀ w34 ∈ S.Dplus x, PseudoRiemannian.inducedMetric (I' := I') g ι x u w34 = 0)) :
    ((PseudoRiemannian.inducedMetric (I' := I') g ι x).restrict p).Nondegenerate := by
  have hleft : ∀ u ∈ p,
      (∀ w ∈ p, PseudoRiemannian.inducedMetric (I' := I') g ι x u w = 0) → u = 0 := by
    intro u hu hortho
    rcases hortho_pieces u hu hortho with ⟨hd, hds, h34⟩
    have hvan : (⟨u, hp hu⟩ : L.screen x) = 0 := by
      refine (L.nondegenerate_screen x).1 ⟨u, hp hu⟩ fun ⟨w, hw⟩ ↦ ?_
      have hw_mem : w ∈ S.D x ⊔ S.Dstar x ⊔ (S.D0 x ⊔ S.D1 x) := (S.sup_screen_eq x).symm ▸ hw
      rcases Submodule.mem_sup.mp hw_mem with ⟨w12, hw12, w34, hw34, rfl⟩
      rcases Submodule.mem_sup.mp hw12 with ⟨wd, hwd, wds, hwds, rfl⟩
      change PseudoRiemannian.inducedMetric (I' := I') g ι x u (wd + wds + w34) = 0
      rw [map_add, map_add, hd wd hwd, hds wds hwds, h34 w34 hw34, add_zero, add_zero]
    exact congrArg Subtype.val hvan
  exact ⟨fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ hortho ⟨w, hw⟩),
    fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact hortho ⟨w, hw⟩)⟩

omit [IsManifold I' ∞ N] in
/-- The induced metric restricts to a nondegenerate bilinear form on `D`. -/
theorem nondegenerate_D (S : SASISubmanifold L hK) (x : N) :
    ((PseudoRiemannian.inducedMetric (I' := I') g ι x).restrict (S.D x)).Nondegenerate :=
  nondegenerate_of_screen_split S x (S.D_le_screen x) fun _ hu hortho ↦
    ⟨hortho, fun _ hwds ↦ S.ortho_D_Dstar x hu hwds, fun _ hw34 ↦ S.ortho_D_Dplus x hu hw34⟩

omit [IsManifold I' ∞ N] in
/-- The induced metric restricts to a nondegenerate bilinear form on `D^*`. -/
theorem nondegenerate_Dstar (S : SASISubmanifold L hK) (x : N) :
    ((PseudoRiemannian.inducedMetric (I' := I') g ι x).restrict (S.Dstar x)).Nondegenerate :=
  nondegenerate_of_screen_split S x (S.Dstar_le_screen x) fun u hu hortho ↦
    ⟨fun wd hwd ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_D_Dstar x hwd hu,
     hortho, fun _ hw34 ↦ S.ortho_Dstar_Dplus x hu hw34⟩

omit [IsManifold I' ∞ N] in
/-- The induced metric restricts to a nondegenerate bilinear form on `D'' = D_0 ⊕ D_1`. -/
theorem nondegenerate_Dplus (S : SASISubmanifold L hK) (x : N) :
    ((PseudoRiemannian.inducedMetric (I' := I') g ι x).restrict (S.Dplus x)).Nondegenerate :=
  nondegenerate_of_screen_split S x
    (sup_le (S.D0_le_screen x) (S.D1_le_screen x)) fun u hu hortho ↦
    ⟨fun wd hwd ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_D_Dplus x hwd hu,
     fun wds hwds ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_Dstar_Dplus x hwds hu,
     hortho⟩

omit [IsManifold I' ∞ N] in
/-- `u ∈ D'` if and only if `u` is `g_N`-orthogonal to both `D^*` and `D''`. -/
theorem mem_Dprime_iff_ortho (S : SASISubmanifold L hK) (x : N) (u : TangentSpace I' x) :
    u ∈ S.Dprime x ↔
      (∀ v ∈ S.Dstar x, PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0) ∧
      (∀ z ∈ S.Dplus x, PseudoRiemannian.inducedMetric (I' := I') g ι x u z = 0) := by
  refine ⟨fun hu ↦ ⟨fun v hv ↦ S.ortho_Dprime_Dstar x hu hv,
    fun z hz ↦ S.ortho_Dprime_Dplus x hu hz⟩, fun ⟨ho_ds, ho_dp⟩ ↦ ?_⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x u with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  have hu2_zero : u₂ = 0 := by
    have hsub : (⟨u₂, hu₂⟩ : S.Dstar x) = 0 := by
      refine (S.nondegenerate_Dstar x).1 ⟨u₂, hu₂⟩ fun ⟨v, hv⟩ ↦ ?_
      have h0 := ho_ds v hv
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        S.ortho_Dprime_Dstar x hu₁ hv, zero_add] at h0
      have h30 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₃ v = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_Dstar_Dplus x hv hu₃
      rw [h30, add_zero] at h0
      exact h0
    exact congrArg Subtype.val hsub
  have hu3_zero : u₃ = 0 := by
    have hsub : (⟨u₃, hu₃⟩ : S.Dplus x) = 0 := by
      refine (S.nondegenerate_Dplus x).1 ⟨u₃, hu₃⟩ fun ⟨z, hz⟩ ↦ ?_
      have h0 := ho_dp z hz
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        S.ortho_Dprime_Dplus x hu₁ hz, S.ortho_Dstar_Dplus x hu₂ hz, zero_add, zero_add] at h0
      exact h0
    exact congrArg Subtype.val hsub
  rw [hu2_zero, hu3_zero, add_zero, add_zero]
  exact hu₁

omit [IsManifold I' ∞ N] in
/-- `u ∈ D^*` if and only if `u` is `g_N`-orthogonal to `D` and `D''` and `dι u` is
`g`-orthogonal to `ltr(TN)`. -/
theorem mem_Dstar_iff_ortho (S : SASISubmanifold L hK) (x : N) (u : TangentSpace I' x) :
    u ∈ S.Dstar x ↔
      (∀ d ∈ S.D x, PseudoRiemannian.inducedMetric (I' := I') g ι x u d = 0) ∧
      (∀ z ∈ S.Dplus x, PseudoRiemannian.inducedMetric (I' := I') g ι x u z = 0) ∧
      (∀ N₁ ∈ L.lightlikeTransversal x, g (ι x) (mfderiv I' I ι x u) N₁ = 0) := by
  refine ⟨fun hu ↦ ⟨fun d hd ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_D_Dstar x hd hu,
    fun z hz ↦ S.ortho_Dstar_Dplus x hu hz,
    fun N₁ hN₁ ↦ by
      rw [g.apply_comm]
      exact L.ortho_ltr_screen x hN₁ (S.Dstar_le_screen x hu)⟩,
    fun ⟨ho_d, ho_dp, ho_ltr⟩ ↦ ?_⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x u with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  rcases Submodule.mem_sup.mp hu₁ with ⟨ud, hud, ξ, hξ, rfl⟩
  have hud_zero : ud = 0 := by
    have hsub : (⟨ud, hud⟩ : S.D x) = 0 := by
      refine (S.nondegenerate_D x).1 ⟨ud, hud⟩ fun ⟨d, hd⟩ ↦ ?_
      have h0 := ho_d d hd
      have hξ0 : PseudoRiemannian.inducedMetric (I' := I') g ι x ξ d = 0 :=
        (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ d
      have hu20 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ d = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_D_Dstar x hd hu₂
      have hu30 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₃ d = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_D_Dplus x hd hu₃
      simp only [map_add, LinearMap.add_apply, hξ0, hu20, hu30, add_zero] at h0
      exact h0
    exact congrArg Subtype.val hsub
  have hu3_zero : u₃ = 0 := by
    have hsub : (⟨u₃, hu₃⟩ : S.Dplus x) = 0 := by
      refine (S.nondegenerate_Dplus x).1 ⟨u₃, hu₃⟩ fun ⟨z, hz⟩ ↦ ?_
      have h0 := ho_dp z hz
      have hξ0 : PseudoRiemannian.inducedMetric (I' := I') g ι x ξ z = 0 :=
        (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ z
      have hu20 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ z = 0 :=
        S.ortho_Dstar_Dplus x hu₂ hz
      simp only [map_add, LinearMap.add_apply, S.ortho_D_Dplus x hud hz, hξ0, hu20,
        zero_add, add_zero] at h0
      exact h0
    exact congrArg Subtype.val hsub
  have hξ_zero : ξ = 0 := by
    refine L.nondegenerate_rad_ltr_left x hξ fun N₁ hN₁ ↦ ?_
    have h0 := ho_ltr N₁ hN₁
    rw [hud_zero, hu3_zero, zero_add, add_zero, map_add, map_add, add_apply] at h0
    have hu2_N1 : g (ι x) (mfderiv I' I ι x u₂) N₁ = 0 := by
      rw [g.apply_comm]
      exact L.ortho_ltr_screen x hN₁ (S.Dstar_le_screen x hu₂)
    rw [hu2_N1, add_zero] at h0
    exact h0
  rw [hud_zero, hξ_zero, hu3_zero, add_zero, zero_add, zero_add]
  exact hu₂

omit [IsManifold I' ∞ N] in
/-- `u ∈ D''` if and only if `u` is `g_N`-orthogonal to `D` and `D^*` and `dι u` is
`g`-orthogonal to `ltr(TN)`. -/
theorem mem_Dplus_iff_ortho (S : SASISubmanifold L hK) (x : N) (u : TangentSpace I' x) :
    u ∈ S.Dplus x ↔
      (∀ d ∈ S.D x, PseudoRiemannian.inducedMetric (I' := I') g ι x u d = 0) ∧
      (∀ v ∈ S.Dstar x, PseudoRiemannian.inducedMetric (I' := I') g ι x u v = 0) ∧
      (∀ N₁ ∈ L.lightlikeTransversal x, g (ι x) (mfderiv I' I ι x u) N₁ = 0) := by
  refine ⟨fun hu ↦ ⟨fun d hd ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_D_Dplus x hd hu,
    fun v hv ↦ by
      rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
      exact S.ortho_Dstar_Dplus x hv hu,
    fun N₁ hN₁ ↦ by
      rw [g.apply_comm]
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
      exact L.ortho_ltr_screen x hN₁
        (Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb))⟩,
    fun ⟨ho_d, ho_ds, ho_ltr⟩ ↦ ?_⟩
  rcases S.exists_mem_Dprime_Dstar_Dplus x u with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, rfl⟩
  rcases Submodule.mem_sup.mp hu₁ with ⟨ud, hud, ξ, hξ, rfl⟩
  have hud_zero : ud = 0 := by
    have hsub : (⟨ud, hud⟩ : S.D x) = 0 := by
      refine (S.nondegenerate_D x).1 ⟨ud, hud⟩ fun ⟨d, hd⟩ ↦ ?_
      have h0 := ho_d d hd
      have hξ0 : PseudoRiemannian.inducedMetric (I' := I') g ι x ξ d = 0 :=
        (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ d
      have hu20 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₂ d = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_D_Dstar x hd hu₂
      have hu30 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₃ d = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_D_Dplus x hd hu₃
      simp only [map_add, LinearMap.add_apply, hξ0, hu20, hu30, add_zero] at h0
      exact h0
    exact congrArg Subtype.val hsub
  have hu2_zero : u₂ = 0 := by
    have hsub : (⟨u₂, hu₂⟩ : S.Dstar x) = 0 := by
      refine (S.nondegenerate_Dstar x).1 ⟨u₂, hu₂⟩ fun ⟨v, hv⟩ ↦ ?_
      have h0 := ho_ds v hv
      have hξ0 : PseudoRiemannian.inducedMetric (I' := I') g ι x ξ v = 0 :=
        (PseudoRiemannian.mem_radicalDistribution_iff g ι x ξ).mp hξ v
      have hu30 : PseudoRiemannian.inducedMetric (I' := I') g ι x u₃ v = 0 := by
        rw [PseudoRiemannian.inducedMetric_apply, g.apply_comm]
        exact S.ortho_Dstar_Dplus x hv hu₃
      simp only [map_add, LinearMap.add_apply, S.ortho_D_Dstar x hud hv, hξ0, hu30,
        zero_add, add_zero] at h0
      exact h0
    exact congrArg Subtype.val hsub
  have hξ_zero : ξ = 0 := by
    refine L.nondegenerate_rad_ltr_left x hξ fun N₁ hN₁ ↦ ?_
    have h0 := ho_ltr N₁ hN₁
    rw [hud_zero, hu2_zero, zero_add, add_zero, map_add, map_add, add_apply] at h0
    have hu3_N1 : g (ι x) (mfderiv I' I ι x u₃) N₁ = 0 := by
      rw [g.apply_comm]
      rcases Submodule.mem_sup.mp hu₃ with ⟨a, ha, b, hb, rfl⟩
      exact L.ortho_ltr_screen x hN₁
        (Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb))
    rw [hu3_N1, add_zero] at h0
    exact h0
  rw [hud_zero, hξ_zero, hu2_zero, add_zero, zero_add, zero_add]
  exact hu₃

omit [IsManifold I' ∞ N] in
/-- For `W ∈ S(TN^⊥)`, `W ∈ μ` if and only if `W` is `g`-orthogonal to `J(dι(D^*))`. -/
theorem mem_mu_iff_ortho_J_Dstar (S : SASISubmanifold L hK) (x : N)
    {W : TangentSpace I (ι x)} (hW : W ∈ L.screenTransversal x) :
    W ∈ S.mu x ↔ ∀ v ∈ S.Dstar x, g (ι x) W (J (ι x) (mfderiv I' I ι x v)) = 0 := by
  have hortho_mu : ∀ {v : TangentSpace I' x} {E : TangentSpace I (ι x)},
      v ∈ S.Dstar x → E ∈ S.mu x → g (ι x) E (J (ι x) (mfderiv I' I ι x v)) = 0 := by
    intro v E hv hE
    rw [hK.apply_J_right (ι x) E (mfderiv I' I ι x v)]
    have hJE : J (ι x) E ∈ Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dplus x) ⊔ S.mu x := by
      rcases Submodule.mem_sup.mp hE with ⟨e2, he2, e3, he3, rfl⟩
      dsimp only
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · rcases Submodule.mem_sup.mp (S.J_D2_subset x he2) with ⟨_, ⟨a, ha, rfl⟩, b, hb, hsum⟩
        dsimp only at hsum
        rw [← hsum]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left ⟨a, Submodule.mem_sup_left ha, rfl⟩)
          (Submodule.mem_sup_right (Submodule.mem_sup_right hb))
      · rcases Submodule.mem_sup.mp (S.J_D3_subset x he3) with ⟨_, ⟨a, ha, rfl⟩, b, hb, hsum⟩
        dsimp only at hsum
        rw [← hsum]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left ⟨a, Submodule.mem_sup_right ha, rfl⟩)
          (Submodule.mem_sup_right (Submodule.mem_sup_left hb))
    rcases Submodule.mem_sup.mp hJE with ⟨_, ⟨z, hz, rfl⟩, Z', hZ', hsum⟩
    rw [← hsum, map_add, neg_eq_zero]
    have h1 : g (ι x) (mfderiv I' I ι x z) (mfderiv I' I ι x v) = 0 := by
      rw [g.apply_comm]
      exact S.ortho_Dstar_Dplus x hv hz
    have h2 : g (ι x) Z' (mfderiv I' I ι x v) = 0 :=
      L.screenTransversal_le_normal x (sup_le (S.D2_le_screenTransversal x)
        (S.D3_le_screenTransversal x) hZ') v
    rw [add_apply,
      show g (ι x) ((mfderiv I' I ι x).toLinearMap z) (mfderiv I' I ι x v) = 0 from h1,
      h2, add_zero]
  refine ⟨fun hW_mu v hv ↦ hortho_mu hv hW_mu, fun ho ↦ ?_⟩
  have hW_sup : W ∈ Submodule.map (J.toEndomorphism (ι x)).toLinearMap
      (Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dstar x)) ⊔ S.mu x := by
    rw [show S.mu x = S.D2 x ⊔ S.D3 x from rfl]
    exact S.sup_screenTransversal_eq x ▸ hW
  rcases Submodule.mem_sup.mp hW_sup with ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, E, hE, rfl⟩
  have hJv_zero : J (ι x) (mfderiv I' I ι x v) = 0 := by
    have hJv_scr : J (ι x) (mfderiv I' I ι x v) ∈ L.screenTransversal x :=
      S.Dstar_antiInvariant x hv
    have hsub : (⟨J (ι x) (mfderiv I' I ι x v), hJv_scr⟩ : L.screenTransversal x) = 0 := by
      refine (L.nondegenerate_screenTransversal x).1 ⟨_, hJv_scr⟩ fun ⟨Y, hY⟩ ↦ ?_
      have hY_sup : Y ∈ Submodule.map (J.toEndomorphism (ι x)).toLinearMap
          (Submodule.map (mfderiv I' I ι x).toLinearMap (S.Dstar x)) ⊔ S.mu x := by
        rw [show S.mu x = S.D2 x ⊔ S.D3 x from rfl]
        exact S.sup_screenTransversal_eq x ▸ hY
      rcases Submodule.mem_sup.mp hY_sup with ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, E', hE', rfl⟩
      change g (ι x) (J (ι x) (mfderiv I' I ι x v))
        (J (ι x) (mfderiv I' I ι x w) + E') = 0
      rw [map_add]
      have h1 : g (ι x) (J (ι x) (mfderiv I' I ι x v)) (J (ι x) (mfderiv I' I ι x w)) = 0 := by
        have h0 := ho w hw
        rw [map_add, add_apply, hortho_mu hw hE, add_zero] at h0
        exact h0
      have h2 : g (ι x) (J (ι x) (mfderiv I' I ι x v)) E' = 0 := by
        rw [g.apply_comm]
        exact hortho_mu hv hE'
      rw [h1, h2, add_zero]
    exact congrArg Subtype.val hsub
  dsimp only at hJv_zero
  have hW_eq : (J.toEndomorphism (ι x)) (mfderiv I' I ι x v) + E = E := by
    rw [hJv_zero, zero_add]
  exact hW_eq.symm ▸ hE

/-! ### 2. Metric-Connection Identities for Covariant Derivatives Along `D'`, `D^*`, `D''` -/

/-- Along an immersion `ι : N → M` into an indefinite Kaehler manifold, for locally extendable
tangent fields `Y, W` on `N`,
`g_N(∇_X Y, W) = -g(dι Y, ∇̄_X(dι W)) = -g(J(dι Y), ∇̄_X(J(dι W)))` whenever `g_N(Y, W) = 0`. -/
theorem inducedMetric_inducedConn_eq_J_deriv (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y W : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hW : ∃ W_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% W_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (W y) = W_ext (ι y))
    (hortho : ∀ y : N, PseudoRiemannian.inducedMetric (I' := I') g ι y (Y y) (W y) = 0)
    (hW_scr : W x ∈ L.screen x) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (W x) =
      -g (ι x) (J (ι x) (mfderiv I' I ι x (Y x)))
        (Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (W y))) X x) := by
  have hfun0 : (fun y ↦ g (ι y) (mfderiv I' I ι y (Y y)) (mfderiv I' I ι y (W y))) = fun _ ↦ 0 :=
    funext fun y ↦ hortho y
  have hmc := Damb.metric_compat hY hW X
  rw [hfun0, mvfderiv_const, zero_apply] at hmc
  have hgauss : g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (Y y)) X x)
      (mfderiv I' I ι x (W x)) =
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (W x) := by
    rw [GW.gauss_formula X Y x, map_add, map_add, add_apply, add_apply]
    have hl : g (ι x) (GW.hL X Y x) (mfderiv I' I ι x (W x)) = 0 :=
      L.ortho_ltr_screen x (GW.hL_mem_ltr X Y x) hW_scr
    have hs : g (ι x) (GW.hS X Y x) (mfderiv I' I ι x (W x)) = 0 :=
      L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal X Y x) (W x)
    rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
  rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb hW X] at hmc
  exact eq_neg_of_add_eq_zero_left hmc.symm

/-- **Equation `(k)` (`main.tex:801-803`)**:
for `X ∈ Γ(TN)`, `Y ∈ Γ(D')`, and `V ∈ Γ(D^*)`,
`g_N(∇_X Y, V) = -g(-dι(A_{w V} X) + D^l(X, w V) + ∇^s_X(w V), J(dι Y))`. -/
theorem inducedMetric_Dprime_Dstar_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y V : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hV : ∃ V_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% V_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (V y) = V_ext (ι y))
    (hYD : ∀ y, Y y ∈ S.Dprime y) (hVD : ∀ y, V y ∈ S.Dstar y) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (V x) =
      -g (ι x) (J (ι x) (mfderiv I' I ι x (Y x)))
        (-(mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x)) +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (V y)) X x) := by
  have hortho : ∀ y : N, PseudoRiemannian.inducedMetric (I' := I') g ι y (Y y) (V y) = 0 :=
    fun y ↦ S.ortho_Dprime_Dstar y (hYD y) (hVD y)
  rw [S.inducedMetric_inducedConn_eq_J_deriv GW hY hV hortho (S.Dstar_le_screen x (hVD x))]
  have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
    ext y
    exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
  rw [hwV, GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) X x]

/-- **Equation `(l)` (`main.tex:808-811`)**:
for `X ∈ Γ(TN)`, `Y ∈ Γ(D')`, and `Z ∈ Γ(D'')`,
`g_N(∇_X Y, Z) = -g(J(dι Y), dι(∇_X(T Z) - A_{w Z} X) + (h^l(X, T Z) + D^l(X, w Z)) +
(h^s(X, T Z) + ∇^s_X(w Z)))`. -/
theorem inducedMetric_Dprime_Dplus_eq (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb)
    {x : N} {X Y Z : Π y : N, TangentSpace I' y}
    (hY : ∃ Y_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Y_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Y y) = Y_ext (ι y))
    (hZ : ∃ Z_ext : Π z : M, TangentSpace I z,
      MDiffAt (T% Z_ext) (ι x) ∧ ∀ᶠ y in 𝓝 x, mfderiv I' I ι y (Z y) = Z_ext (ι y))
    (hYD : ∀ y, Y y ∈ S.Dprime y) (hZD : ∀ y, Z y ∈ S.Dplus y) :
    PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) =
      -g (ι x) (J (ι x) (mfderiv I' I ι x (Y x)))
        (mfderiv I' I ι x (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
          (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
          (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)) := by
  have hortho : ∀ y : N, PseudoRiemannian.inducedMetric (I' := I') g ι y (Y y) (Z y) = 0 :=
    fun y ↦ S.ortho_Dprime_Dplus y (hYD y) (hZD y)
  have hZ_scr : Z x ∈ L.screen x := by
    rcases Submodule.mem_sup.mp (hZD x) with ⟨a, ha, b, hb, hab⟩
    rw [← hab]
    exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
  rw [S.inducedMetric_inducedConn_eq_J_deriv GW hY hZ hortho hZ_scr]
  have hJZ : (fun y ↦ J (ι y) (mfderiv I' I ι y (Z y))) =
      (fun y ↦ mfderiv I' I ι y (S.tanJ y (Z y))) + (fun y ↦ S.transvJ y (Z y)) := by
    ext y
    exact S.J_mfderiv_eq_tanJ_add_transvJ y (Z y)
  rw [hJZ, Damb.deriv_add, GW.gauss_formula X (fun y ↦ S.tanJ y (Z y)) x,
    GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (Z y)) X x, map_sub]
  congr 2
  abel

/-! ### 3. Parallelism of `D'`, `D^*`, and `D''` (`Theorems \label{B}) -/

/-- **Theorem `\label{B}` (`main.tex:775-787`)**:
the invariant distribution `D' = D ⊕_⊥ Rad(TN)` is parallel with respect to `∇`
(`∀ X Y ∈ Γ(D'), ∇_X Y ∈ Γ(D')`) if and only if for all `X ∈ Γ(D')`, `V ∈ Γ(D^*)`, `Z ∈ Γ(D'')`:
1. For all `Y ∈ Γ(D)`, `g_N(A_{\overline{J} V} X, Y) = 0` and
   `g_N(∇_X(T Z) - A_{w Z} X, Y) = 0` (i.e. `A_{\overline{J} V} X` and `∇_X(T Z) - A_{w Z} X`
   have no component on `D`);
2. For all `Y ∈ Γ(Rad(TN))`, `h^l(X, T Z) = -D^l(X, w Z)` and
   `g(D^l(X, w V), \overline{J}(dι Y)) = 0`. -/
theorem isParallel_Dprime_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) {x : N}
    (hdiff : S.DiffSectionExtendable)
    (hD_ext : S.SubbundleSmoothExt S.D)
    (hrad_ext : S.SubbundleSmoothExt
      (PseudoRiemannian.radicalDistribution (I' := I') g ι))
    (hDstar_ext : S.SubbundleSmoothExt S.Dstar)
    (hDplus_ext : S.SubbundleSmoothExt S.Dplus) :
    (∀ (X Y : Π y : N, TangentSpace I' y), MDiffAt (T% X) x → MDiffAt (T% Y) x →
      (∀ y, X y ∈ S.Dprime y) → (∀ y, Y y ∈ S.Dprime y) →
        GW.inducedConn X Y x ∈ S.Dprime x) ↔
      (∀ (X V Z : Π y : N, TangentSpace I' y),
        MDiffAt (T% X) x → MDiffAt (T% V) x → MDiffAt (T% Z) x →
        (∀ y, X y ∈ S.Dprime y) → (∀ y, V y ∈ S.Dstar y) → (∀ y, Z y ∈ S.Dplus y) →
        (∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x → (∀ y, Y y ∈ S.D y) →
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) X x) (Y x) = 0 ∧
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) (Y x) = 0) ∧
        (∀ (Y : Π y : N, TangentSpace I' y), MDiffAt (T% Y) x →
          (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
          GW.hL X (fun y ↦ S.tanJ y (Z y)) x =
            -GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x ∧
          g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
            (J (ι x) (mfderiv I' I ι x (Y x))) = 0)) := by
  have hk_D : ∀ {X Y V : Π y : N, TangentSpace I' y} {w : TangentSpace I' x},
      MDiffAt (T% Y) x → MDiffAt (T% V) x →
      (∀ y, Y y ∈ S.D y) → (∀ y, V y ∈ S.Dstar y) → w ∈ S.D x →
      J (ι x) (mfderiv I' I ι x (Y x)) = mfderiv I' I ι x w →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (V x) =
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) X x) w := by
    intro X Y V w hY_diff hV_diff hYD hVD hw hJw
    have hYDp : ∀ y, Y y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_left (hYD y)
    rw [S.inducedMetric_Dprime_Dstar_eq GW (hdiff x Y hY_diff) (hdiff x V hV_diff) hYDp hVD]
    have hwV_fun : (fun y ↦ S.transvJ y (V y)) =
        (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) := by
      ext y
      exact S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)
    rw [hwV_fun, map_add, map_add, map_neg, hJw]
    have hl : g (ι x) (mfderiv I' I ι x w)
        (GW.mixedTransvDL X (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) x) = 0 := by
      rw [g.apply_comm]
      exact L.ortho_ltr_screen x (GW.mixedTransvDL_mem_ltr _ _ x) (S.D_le_screen x hw)
    have hs : g (ι x) (mfderiv I' I ι x w)
        (GW.connScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) X x) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) w
    rw [hl, hs, add_zero, add_zero, neg_neg, g.apply_comm, PseudoRiemannian.inducedMetric_apply]
  have hk_rad : ∀ {X Y V : Π y : N, TangentSpace I' y},
      MDiffAt (T% Y) x → MDiffAt (T% V) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
      (∀ y, V y ∈ S.Dstar y) →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (V x) =
        -g (ι x) (GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x)
          (J (ι x) (mfderiv I' I ι x (Y x))) := by
    intro X Y V hY_diff hV_diff hYrad hVD
    have hYDp : ∀ y, Y y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_right (hYrad y)
    rw [S.inducedMetric_Dprime_Dstar_eq GW (hdiff x Y hY_diff) (hdiff x V hV_diff) hYDp hVD]
    rcases S.rad_invariant x (hYrad x) with ⟨η, hη, hJY⟩
    rw [map_add, map_add, map_neg, hJY]
    have ht : g (ι x) (mfderiv I' I ι x η)
        (mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x)) = 0 :=
      (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
    have hs : g (ι x) (mfderiv I' I ι x η)
        (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) η
    rw [ht, neg_zero, hs, zero_add, add_zero, ← hJY, g.apply_comm]
  have hl_D : ∀ {X Y Z : Π y : N, TangentSpace I' y} {w : TangentSpace I' x},
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      (∀ y, Y y ∈ S.D y) → (∀ y, Z y ∈ S.Dplus y) → w ∈ S.D x →
      J (ι x) (mfderiv I' I ι x (Y x)) = mfderiv I' I ι x w →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) =
        -PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) w := by
    intro X Y Z w hY_diff hZ_diff hYD hZD hw hJw
    have hYDp : ∀ y, Y y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_left (hYD y)
    rw [S.inducedMetric_Dprime_Dplus_eq GW (hdiff x Y hY_diff) (hdiff x Z hZ_diff) hYDp hZD]
    rw [map_add, map_add, hJw]
    have hl : g (ι x) (mfderiv I' I ι x w)
        (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) = 0 := by
      rw [g.apply_comm]
      exact L.ortho_ltr_screen x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x)) (S.D_le_screen x hw)
    have hs : g (ι x) (mfderiv I' I ι x w)
        (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x (Submodule.add_mem _
        (GW.hS_mem_screenTransversal _ _ x) (GW.connScreen_mem_screenTransversal _ _ x)) w
    rw [hl, hs, add_zero, add_zero, g.apply_comm, PseudoRiemannian.inducedMetric_apply]
  have hl_rad : ∀ {X Y Z : Π y : N, TangentSpace I' y},
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      (∀ y, Y y ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι y) →
      (∀ y, Z y ∈ S.Dplus y) →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn X Y x) (Z x) =
        -g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x)
          (J (ι x) (mfderiv I' I ι x (Y x))) := by
    intro X Y Z hY_diff hZ_diff hYrad hZD
    have hYDp : ∀ y, Y y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_right (hYrad y)
    rw [S.inducedMetric_Dprime_Dplus_eq GW (hdiff x Y hY_diff) (hdiff x Z hZ_diff) hYDp hZD]
    rcases S.rad_invariant x (hYrad x) with ⟨η, hη, hJY⟩
    rw [map_add, map_add, hJY]
    have ht : g (ι x) (mfderiv I' I ι x η)
        (mfderiv I' I ι x (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x)) = 0 :=
      (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
    have hs : g (ι x) (mfderiv I' I ι x η)
        (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x (Submodule.add_mem _
        (GW.hS_mem_screenTransversal _ _ x) (GW.connScreen_mem_screenTransversal _ _ x)) η
    rw [ht, hs, zero_add, add_zero, ← hJY, g.apply_comm]
  refine ⟨fun hpar X V Z hX_diff hV_diff hZ_diff hX hV hZ ↦ ?_,
    fun hcond X Y hX_diff hY_diff hX hY ↦ ?_⟩
  · refine ⟨fun Y hY_diff hYD ↦ ?_, fun Y hY_diff hYrad ↦ ?_⟩
    · rcases S.D_invariant x (hYD x) with ⟨w, hw, hJw⟩
      rcases hD_ext x (-w) (Submodule.neg_mem _ hw) with ⟨Y', hY'_diff, hY'D, hY'x⟩
      have hY'Dp : ∀ y, Y' y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_left (hY'D y)
      have hJY' : J (ι x) (mfderiv I' I ι x (Y' x)) = mfderiv I' I ι x (Y x) := by
        have hJneg : J (ι x) (-(J (ι x) (mfderiv I' I ι x (Y x)))) =
            -(J (ι x) (J (ι x) (mfderiv I' I ι x (Y x)))) := map_neg _ _
        rw [hY'x, map_neg, ← hJw, hJneg, J.apply_apply, neg_neg]
      have hmem := hpar X Y' hX_diff hY'_diff hX hY'Dp
      have hoV := ((S.mem_Dprime_iff_ortho x _).mp hmem).1 (V x) (hV x)
      have hoZ := ((S.mem_Dprime_iff_ortho x _).mp hmem).2 (Z x) (hZ x)
      rw [hk_D hY'_diff hV_diff hY'D hV (hYD x) hJY'] at hoV
      rw [hl_D hY'_diff hZ_diff hY'D hZ (hYD x) hJY', neg_eq_zero] at hoZ
      exact ⟨hoV, hoZ⟩
    · have hYDp : ∀ y, Y y ∈ S.Dprime y := fun y ↦ Submodule.mem_sup_right (hYrad y)
      have hmem := hpar X Y hX_diff hY_diff hX hYDp
      have hoV := ((S.mem_Dprime_iff_ortho x _).mp hmem).1 (V x) (hV x)
      have hoZ := ((S.mem_Dprime_iff_ortho x _).mp hmem).2 (Z x) (hZ x)
      rw [hk_rad hY_diff hV_diff hYrad hV, neg_eq_zero] at hoV
      rw [hl_rad hY_diff hZ_diff hYrad hZ, neg_eq_zero] at hoZ
      refine ⟨?_, hoV⟩
      have hsum0 : GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x = 0 := by
        refine L.nondegenerate_rad_ltr_right x
          (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x) (GW.mixedTransvDL_mem_ltr _ _ x))
          fun ξ hξ ↦ ?_
        have hξ' : -ξ ∈ PseudoRiemannian.radicalDistribution (I' := I') g ι x :=
          Submodule.neg_mem _ hξ
        rcases S.rad_invariant x hξ' with ⟨η, hη, hJξ'⟩
        have hJη : J (ι x) (mfderiv I' I ι x η) = mfderiv I' I ι x ξ := by
          rw [← hJξ', J.apply_apply, map_neg, neg_neg]
        rcases hrad_ext x η hη with ⟨Y_η, hYη_diff, hYη_rad, hYη_x⟩
        have h0 := ((S.mem_Dprime_iff_ortho x _).mp
          (hpar X Y_η hX_diff hYη_diff hX
            (fun y ↦ Submodule.mem_sup_right (hYη_rad y)))).2 (Z x) (hZ x)
        rw [hl_rad hYη_diff hZ_diff hYη_rad hZ, hYη_x, hJη, neg_eq_zero, g.apply_comm] at h0
        exact h0
      exact eq_neg_of_add_eq_zero_left hsum0
  · rcases Submodule.mem_sup.mp (hY x) with ⟨d₀, hd₀, ξ₀, hξ₀, hY_eq⟩
    refine (S.mem_Dprime_iff_ortho x _).mpr ⟨fun v hv ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hDstar_ext x v hv with ⟨V, hV_diff, hV, hVx⟩
      rcases hDplus_ext x 0 (Submodule.zero_mem _) with ⟨Z, hZ_diff, hZ, _⟩
      rw [← hVx, S.inducedMetric_Dprime_Dstar_eq GW (hdiff x Y hY_diff) (hdiff x V hV_diff) hY hV,
        ← hY_eq]
      have hd_part : g (ι x) (-mfderiv I' I ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
          (J (ι x) (mfderiv I' I ι x d₀)) = 0 := by
        rcases S.D_invariant x hd₀ with ⟨w, hw, hJw⟩
        rcases hD_ext x w hw with ⟨Wsec, hW_diff, hWsec, hWx⟩
        have h1 := ((hcond X V Z hX_diff hV_diff hZ_diff hX hV hZ).1 Wsec hW_diff hWsec).1
        have hwV : (fun y ↦ S.transvJ y (V y)) =
            (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) :=
          funext fun y ↦ S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hV y)
        rw [hWx, PseudoRiemannian.inducedMetric_apply] at h1
        rw [hJw, hwV, map_add, map_add, map_neg, add_apply, add_apply, neg_apply, h1, neg_zero]
        have hl : g (ι x) (GW.mixedTransvDL X (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) x)
            (mfderiv I' I ι x w) = 0 :=
          L.ortho_ltr_screen x (GW.mixedTransvDL_mem_ltr _ _ x) (S.D_le_screen x hw)
        have hs : g (ι x) (GW.connScreen (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) X x)
            (mfderiv I' I ι x w) = 0 :=
          L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) w
        rw [hl, hs, zero_add, add_zero]
      have hrad_part : g (ι x) (-mfderiv I' I ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) +
          GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
          (J (ι x) (mfderiv I' I ι x ξ₀)) = 0 := by
        rcases hrad_ext x ξ₀ hξ₀ with ⟨Y_rad, hYrad_diff, hYrad, hYrad_x⟩
        rcases S.rad_invariant x hξ₀ with ⟨η, hη, hJξ₀⟩
        have h1 := ((hcond X V Z hX_diff hV_diff hZ_diff hX hV hZ).2
          Y_rad hYrad_diff hYrad).2
        rw [hYrad_x] at h1
        rw [map_add, map_add, map_neg, add_apply, add_apply, neg_apply, h1, hJξ₀]
        have ht : g (ι x) (mfderiv I' I ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x))
            (mfderiv I' I ι x η) = 0 := by
          rw [g.apply_comm]
          exact (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
        have hs : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
            (mfderiv I' I ι x η) = 0 :=
          L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) η
        rw [ht, neg_zero, zero_add, zero_add, hs]
      have hJsum : J (ι x) (mfderiv I' I ι x (d₀ + ξ₀)) =
          J (ι x) (mfderiv I' I ι x d₀) + J (ι x) (mfderiv I' I ι x ξ₀) := by
        rw [map_add]
        exact map_add _ _ _
      have hgsum : g (ι x) (J (ι x) (mfderiv I' I ι x d₀) + J (ι x) (mfderiv I' I ι x ξ₀))
          (-mfderiv I' I ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (V y)) X x) =
          g (ι x) (-mfderiv I' I ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
            (J (ι x) (mfderiv I' I ι x d₀)) +
          g (ι x) (-mfderiv I' I ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) X x) +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (V y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (V y)) X x)
            (J (ι x) (mfderiv I' I ι x ξ₀)) := by
        rw [g.apply_comm]
        exact map_add _ _ _
      rw [hJsum, hgsum, hd_part, hrad_part, add_zero, neg_zero]
    · rcases hDstar_ext x 0 (Submodule.zero_mem _) with ⟨V, hV_diff, hV, _⟩
      rcases hDplus_ext x z hz with ⟨Z, hZ_diff, hZ, hZx⟩
      rw [← hZx, S.inducedMetric_Dprime_Dplus_eq GW (hdiff x Y hY_diff) (hdiff x Z hZ_diff) hY hZ,
        ← hY_eq]
      have hd_part : g (ι x) (mfderiv I' I ι x
          (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
          (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
          (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x))
          (J (ι x) (mfderiv I' I ι x d₀)) = 0 := by
        rcases S.D_invariant x hd₀ with ⟨w, hw, hJw⟩
        rcases hD_ext x w hw with ⟨Wsec, hW_diff, hWsec, hWx⟩
        have h1 := ((hcond X V Z hX_diff hV_diff hZ_diff hX hV hZ).1 Wsec hW_diff hWsec).2
        rw [hWx, PseudoRiemannian.inducedMetric_apply] at h1
        rw [hJw, map_add, map_add, add_apply, add_apply, h1]
        have hl : g (ι x) (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x)
            (mfderiv I' I ι x w) = 0 :=
          L.ortho_ltr_screen x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
            (GW.mixedTransvDL_mem_ltr _ _ x)) (S.D_le_screen x hw)
        have hs : g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)
            (mfderiv I' I ι x w) = 0 :=
          L.screenTransversal_le_normal x (Submodule.add_mem _
            (GW.hS_mem_screenTransversal _ _ x) (GW.connScreen_mem_screenTransversal _ _ x)) w
        rw [hl, hs, zero_add, add_zero]
      have hrad_part : g (ι x) (mfderiv I' I ι x
          (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
          (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
            GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
          (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x))
          (J (ι x) (mfderiv I' I ι x ξ₀)) = 0 := by
        rcases hrad_ext x ξ₀ hξ₀ with ⟨Y_rad, hYrad_diff, hYrad, _⟩
        rcases S.rad_invariant x hξ₀ with ⟨η, hη, hJξ₀⟩
        have h1 := ((hcond X V Z hX_diff hV_diff hZ_diff hX hV hZ).2
          Y_rad hYrad_diff hYrad).1
        rw [map_add, map_add, add_apply, add_apply, h1, neg_add_cancel, map_zero, zero_apply,
          hJξ₀]
        have ht : g (ι x) (mfderiv I' I ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x))
            (mfderiv I' I ι x η) = 0 := by
          rw [g.apply_comm]
          exact (PseudoRiemannian.mem_radicalDistribution_iff g ι x η).mp hη _
        have hs : g (ι x) (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)
            (mfderiv I' I ι x η) = 0 :=
          L.screenTransversal_le_normal x (Submodule.add_mem _
            (GW.hS_mem_screenTransversal _ _ x) (GW.connScreen_mem_screenTransversal _ _ x)) η
        rw [ht, zero_add, zero_add, hs]
      have hJsum : J (ι x) (mfderiv I' I ι x (d₀ + ξ₀)) =
          J (ι x) (mfderiv I' I ι x d₀) + J (ι x) (mfderiv I' I ι x ξ₀) := by
        rw [map_add]
        exact map_add _ _ _
      have hgsum : g (ι x) (J (ι x) (mfderiv I' I ι x d₀) + J (ι x) (mfderiv I' I ι x ξ₀))
          (mfderiv I' I ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
            (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
              GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
            (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
              GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x)) =
          g (ι x) (mfderiv I' I ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
            (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
              GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
            (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
              GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x))
            (J (ι x) (mfderiv I' I ι x d₀)) +
          g (ι x) (mfderiv I' I ι x
            (GW.inducedConn X (fun y ↦ S.tanJ y (Z y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (Z y)) X x) +
            (GW.hL X (fun y ↦ S.tanJ y (Z y)) x +
              GW.mixedTransvDL X (fun y ↦ S.transvJ y (Z y)) x) +
            (GW.hS X (fun y ↦ S.tanJ y (Z y)) x +
              GW.connScreen (fun y ↦ S.transvJ y (Z y)) X x))
            (J (ι x) (mfderiv I' I ι x ξ₀)) := by
        rw [g.apply_comm]
        exact map_add _ _ _
      rw [hJsum, hgsum, hd_part, hrad_part, add_zero, neg_zero]

/-- **Theorem `\label{C}` (`main.tex:819-830`, repaired)**:
on a SASI-lightlike submanifold, `D^*` is parallel with respect to `∇`
(`∀ V W ∈ Γ(D^*), ∇_W V ∈ Γ(D^*)`) if and only if for all differentiable `V, W ∈ Γ(D^*)`:
1. `A_{w V} W` has no component on `D` or `Rad(TN)` (i.e. `g_N(A_{w V} W, X) = 0` for all
   `X ∈ Γ(D)` and `g(dι(A_{w V} W), N_1) = 0` for all `N_1 ∈ Γ(ltr(TN))`);
2. For all `Z ∈ Γ(D'')`, `g_N(A_{w V} W, T Z) = g(∇^s_W(w V), w Z)`.
(In particular, if `A_{w V} W` also has no `D''` component and `∇^s_W(w V)` has no `μ` component,
then `D^*` is parallel.) -/
theorem isParallel_Dstar_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) {x : N}
    (hdiff : S.DiffSectionExtendable) :
    (∀ (V W : Π y : N, TangentSpace I' y), MDiffAt (T% V) x → MDiffAt (T% W) x →
      (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
        GW.inducedConn W V x ∈ S.Dstar x) ↔
      (∀ (V W : Π y : N, TangentSpace I' y), MDiffAt (T% V) x → MDiffAt (T% W) x →
        (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
        (∀ d ∈ S.D x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) d = 0) ∧
        (∀ N₁ ∈ L.lightlikeTransversal x,
          g (ι x) (mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x)) N₁ = 0) ∧
        (∀ z ∈ S.Dplus x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) (S.tanJ x z) =
            g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x) (S.transvJ x z))) := by
  have hm_eq : ∀ {V W : Π y : N, TangentSpace I' y} {d w : TangentSpace I' x},
      MDiffAt (T% V) x →
      (∀ y, V y ∈ S.Dstar y) → d ∈ S.D x → w ∈ S.D x →
      J (ι x) (mfderiv I' I ι x d) = mfderiv I' I ι x w →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn W V x) d =
        -PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) w := by
    intro V W d w hV_diff hVD hd hw hJw
    have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
      ext y
      exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
    have hgauss : PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn W V x) d =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (V y)) W x) (mfderiv I' I ι x d) := by
      rw [GW.gauss_formula W V x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL W V x) (mfderiv I' I ι x d) = 0 :=
        L.ortho_ltr_screen x (GW.hL_mem_ltr W V x) (S.D_le_screen x hd)
      have hs : g (ι x) (GW.hS W V x) (mfderiv I' I ι x d) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal W V x) d
      rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x V hV_diff) W, hwV,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) W x, hJw,
      map_add, map_add, map_neg, add_apply, add_apply, neg_apply]
    have hl : g (ι x) (GW.mixedTransvDL W (fun y ↦ S.transvJ y (V y)) x)
        (mfderiv I' I ι x w) = 0 :=
      L.ortho_ltr_screen x (GW.mixedTransvDL_mem_ltr _ _ x) (S.D_le_screen x hw)
    have hs : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x)
        (mfderiv I' I ι x w) = 0 :=
      L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) w
    rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
  have hn_eq : ∀ {V W : Π y : N, TangentSpace I' y} {N₁ : TangentSpace I (ι x)},
      MDiffAt (T% V) x →
      (∀ y, V y ∈ S.Dstar y) → N₁ ∈ L.lightlikeTransversal x →
      g (ι x) (mfderiv I' I ι x (GW.inducedConn W V x)) N₁ =
        -g (ι x) (mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x))
          (J (ι x) N₁) := by
    intro V W N₁ hV_diff hVD hN₁
    have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
      ext y
      exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
    have hgauss : g (ι x) (mfderiv I' I ι x (GW.inducedConn W V x)) N₁ =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (V y)) W x) N₁ := by
      rw [GW.gauss_formula W V x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL W V x) N₁ = 0 :=
        L.isotropic_ltr x (GW.hL_mem_ltr W V x) hN₁
      have hs : g (ι x) (GW.hS W V x) N₁ = 0 := by
        rw [g.apply_comm]
        exact L.ortho_ltr_screenTransversal x hN₁ (GW.hS_mem_screenTransversal W V x)
      rw [hl, hs, add_zero, add_zero]
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x V hV_diff) W, hwV,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) W x,
      map_add, map_add, map_neg, add_apply, add_apply, neg_apply]
    have hl : g (ι x) (GW.mixedTransvDL W (fun y ↦ S.transvJ y (V y)) x) (J (ι x) N₁) = 0 :=
      L.isotropic_ltr x (GW.mixedTransvDL_mem_ltr _ _ x) (S.ltr_invariant x hN₁)
    have hs : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x) (J (ι x) N₁) = 0 := by
      rw [g.apply_comm]
      exact L.ortho_ltr_screenTransversal x (S.ltr_invariant x hN₁)
        (GW.connScreen_mem_screenTransversal _ _ x)
    rw [hl, hs, add_zero, add_zero]
  have hnp_eq : ∀ {V W : Π y : N, TangentSpace I' y} {z : TangentSpace I' x},
      MDiffAt (T% V) x →
      (∀ y, V y ∈ S.Dstar y) → z ∈ S.Dplus x →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn W V x) z =
        -PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) (S.tanJ x z) +
        g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x) (S.transvJ x z) := by
    intro V W z hV_diff hVD hz
    have hz_scr : z ∈ L.screen x := by
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
    have hwV : (fun y ↦ J (ι y) (mfderiv I' I ι y (V y))) = (fun y ↦ S.transvJ y (V y)) := by
      ext y
      exact (S.transvJ_eq_J_mfderiv_of_mem_Dstar y (hVD y)).symm
    have hgauss : PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn W V x) z =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (V y)) W x) (mfderiv I' I ι x z) := by
      rw [GW.gauss_formula W V x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL W V x) (mfderiv I' I ι x z) = 0 :=
        L.ortho_ltr_screen x (GW.hL_mem_ltr W V x) hz_scr
      have hs : g (ι x) (GW.hS W V x) (mfderiv I' I ι x z) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal W V x) z
      rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
    have htan_scr : S.tanJ x z ∈ L.screen x := by
      rcases Submodule.mem_sup.mp (S.tanJ_mem_Dplus x hz) with ⟨a, ha, b, hb, hab⟩
      rw [← hab]
      exact Submodule.add_mem _ (S.D0_le_screen x ha) (S.D1_le_screen x hb)
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x V hV_diff) W, hwV,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (V y)) W x,
      S.J_mfderiv_eq_tanJ_add_transvJ x z, map_add, map_add, map_add,
      add_apply, add_apply, add_apply, add_apply]
    have hl1 : g (ι x) (GW.mixedTransvDL W (fun y ↦ S.transvJ y (V y)) x)
        (mfderiv I' I ι x (S.tanJ x z)) = 0 :=
      L.ortho_ltr_screen x (GW.mixedTransvDL_mem_ltr _ _ x) htan_scr
    have hl2 : g (ι x) (GW.mixedTransvDL W (fun y ↦ S.transvJ y (V y)) x) (S.transvJ x z) = 0 :=
      L.ortho_ltr_screenTransversal x (GW.mixedTransvDL_mem_ltr _ _ x)
        (S.transvJ_mem_screenTransversal x z)
    have hs1 : g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x)
        (mfderiv I' I ι x (S.tanJ x z)) = 0 :=
      L.screenTransversal_le_normal x (GW.connScreen_mem_screenTransversal _ _ x) (S.tanJ x z)
    have ht2 : g (ι x) (-(mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x)))
        (S.transvJ x z) = 0 := by
      rw [map_neg, neg_apply, g.apply_comm]
      simpa using L.screenTransversal_le_normal x (S.transvJ_mem_screenTransversal x z)
        (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x)
    rw [hl1, hl2, hs1, ht2]
    simp [PseudoRiemannian.inducedMetric_apply]
  refine ⟨fun hpar V W hV_diff hW_diff hV hW ↦ ?_,
    fun hcond V W hV_diff hW_diff hV hW ↦ ?_⟩
  · rcases (S.mem_Dstar_iff_ortho x _).mp (hpar V W hV_diff hW_diff hV hW) with
      ⟨ho_d, ho_dp, ho_ltr⟩
    refine ⟨fun d hd ↦ ?_, fun N₁ hN₁ ↦ ?_, fun z hz ↦ ?_⟩
    · rcases S.D_invariant x hd with ⟨w, hw, hJw⟩
      have hJnw : J (ι x) (mfderiv I' I ι x (-w)) = mfderiv I' I ι x d := by
        simp only [map_neg, ← hJw, J.apply_apply, neg_neg]
      have h0 := ho_d (-w) (Submodule.neg_mem _ hw)
      rw [hm_eq hV_diff hV (Submodule.neg_mem _ hw) hd hJnw, neg_eq_zero] at h0
      exact h0
    · have hJN : J (ι x) (J (ι x) (-N₁)) = N₁ := by
        rw [J.apply_apply, neg_neg]
      have h0 := ho_ltr (J (ι x) (-N₁)) (S.ltr_invariant x (Submodule.neg_mem _ hN₁))
      rw [hn_eq hV_diff hV (S.ltr_invariant x (Submodule.neg_mem _ hN₁)),
        hJN, neg_eq_zero] at h0
      exact h0
    · have h0 := ho_dp z hz
      rw [hnp_eq hV_diff hV hz] at h0
      linarith
  · rcases hcond V W hV_diff hW_diff hV hW with ⟨hc1, hc2, hc3⟩
    refine (S.mem_Dstar_iff_ortho x _).mpr ⟨fun d hd ↦ ?_, fun z hz ↦ ?_, fun N₁ hN₁ ↦ ?_⟩
    · rcases S.D_invariant x hd with ⟨w, hw, hJw⟩
      rw [hm_eq hV_diff hV hd hw hJw, hc1 w hw, neg_zero]
    · rw [hnp_eq hV_diff hV hz, hc3 z hz, neg_add_cancel]
    · rw [hn_eq hV_diff hV hN₁, hc2 (J (ι x) N₁) (S.ltr_invariant x hN₁), neg_zero]

/-- **Theorem `\label{C}` (`main.tex:819-830`, sufficient condition)**:
if for all differentiable `V, W ∈ Γ(D^*)`, `A_{w V} W` has no component on `D`, `D''`, or
`Rad(TN)`, and `∇^s_W(w V)` has no component on `μ`, then `D^*` is parallel with respect to `∇`. -/
theorem isParallel_Dstar_of_no_Dplus_and_no_mu (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) {x : N}
    (hdiff : S.DiffSectionExtendable)
    (hcond : ∀ (V W : Π y : N, TangentSpace I' y), MDiffAt (T% V) x → MDiffAt (T% W) x →
      (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
      (∀ d ∈ S.D x,
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) d = 0) ∧
      (∀ N₁ ∈ L.lightlikeTransversal x,
        g (ι x) (mfderiv I' I ι x (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x)) N₁ = 0) ∧
      (∀ z ∈ S.Dplus x,
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.shapeScreen (fun y ↦ S.transvJ y (V y)) W x) z = 0) ∧
      (∀ E ∈ S.mu x,
        g (ι x) (GW.connScreen (fun y ↦ S.transvJ y (V y)) W x) E = 0)) :
    ∀ (V W : Π y : N, TangentSpace I' y), MDiffAt (T% V) x → MDiffAt (T% W) x →
      (∀ y, V y ∈ S.Dstar y) → (∀ y, W y ∈ S.Dstar y) →
        GW.inducedConn W V x ∈ S.Dstar x := by
  refine (S.isParallel_Dstar_iff (x := x) GW hdiff).mpr
    fun V W hV_diff hW_diff hV hW ↦ ?_
  rcases hcond V W hV_diff hW_diff hV hW with ⟨hc1, hc2, hc3, hc4⟩
  refine ⟨hc1, hc2, fun z hz ↦ ?_⟩
  rw [hc3 (S.tanJ x z) (S.tanJ_mem_Dplus x hz), hc4 (S.transvJ x z) (S.transvJ_mem_mu x hz)]

/-- **Theorem `\label{D}` (`main.tex:864-874`, repaired)**:
on a SASI-lightlike submanifold, `D'' = D_0 ⊕_⊥ D_1` is parallel with respect to `∇`
(`∀ Z U ∈ Γ(D''), ∇_Z U ∈ Γ(D'')`) if and only if for all differentiable `Z, U ∈ Γ(D'')`:
1. `∇_Z(T U) - A_{w U} Z` has no component on `D` or `Rad(TN)` (i.e.
   `g_N(∇_Z(T U) - A_{w U} Z, X) = 0` for all `X ∈ Γ(D)` and
   `g(dι(∇_Z(T U) - A_{w U} Z), N_1) = 0` for all `N_1 ∈ Γ(ltr(TN))`);
2. `h^s(Z, T U) + ∇^s_Z(w U) ∈ Γ(μ)` (equivalently
   `g(h^s(Z, T U) + ∇^s_Z(w U), \overline{J}(dι V)) = 0` for all `V ∈ Γ(D^*)`). -/
theorem isParallel_Dplus_iff (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) {x : N}
    (hdiff : S.DiffSectionExtendable) :
    (∀ (Z U : Π y : N, TangentSpace I' y), MDiffAt (T% Z) x → MDiffAt (T% U) x →
      (∀ y, Z y ∈ S.Dplus y) → (∀ y, U y ∈ S.Dplus y) →
        GW.inducedConn Z U x ∈ S.Dplus x) ↔
      (∀ (Z U : Π y : N, TangentSpace I' y), MDiffAt (T% Z) x → MDiffAt (T% U) x →
        (∀ y, Z y ∈ S.Dplus y) → (∀ y, U y ∈ S.Dplus y) →
        (∀ d ∈ S.D x,
          PseudoRiemannian.inducedMetric (I' := I') g ι x
            (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x) d = 0) ∧
        (∀ N₁ ∈ L.lightlikeTransversal x,
          g (ι x) (mfderiv I' I ι x
            (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
              GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x)) N₁ = 0) ∧
        (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x ∈ S.mu x)) := by
  have hJU_deriv : ∀ {Z U : Π y : N, TangentSpace I' y},
      Damb.deriv (fun y ↦ J (ι y) (mfderiv I' I ι y (U y))) Z x =
        mfderiv I' I ι x (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x) +
          (GW.hL Z (fun y ↦ S.tanJ y (U y)) x +
            GW.mixedTransvDL Z (fun y ↦ S.transvJ y (U y)) x) +
          (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x) := by
    intro Z U
    have hJU : (fun y ↦ J (ι y) (mfderiv I' I ι y (U y))) =
        (fun y ↦ mfderiv I' I ι y (S.tanJ y (U y))) + (fun y ↦ S.transvJ y (U y)) := by
      ext y
      exact S.J_mfderiv_eq_tanJ_add_transvJ y (U y)
    rw [hJU, Damb.deriv_add, GW.gauss_formula Z (fun y ↦ S.tanJ y (U y)) x,
      GW.weingarten_screenTransversal (fun y ↦ S.transvJ y (U y)) Z x, map_sub]
    abel
  have hp_eq : ∀ {Z U : Π y : N, TangentSpace I' y} {d w : TangentSpace I' x},
      MDiffAt (T% U) x →
      d ∈ S.D x → w ∈ S.D x → J (ι x) (mfderiv I' I ι x d) = mfderiv I' I ι x w →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn Z U x) d =
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x) w := by
    intro Z U d w hU_diff hd hw hJw
    have hgauss : PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn Z U x) d =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (U y)) Z x) (mfderiv I' I ι x d) := by
      rw [GW.gauss_formula Z U x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL Z U x) (mfderiv I' I ι x d) = 0 :=
        L.ortho_ltr_screen x (GW.hL_mem_ltr Z U x) (S.D_le_screen x hd)
      have hs : g (ι x) (GW.hS Z U x) (mfderiv I' I ι x d) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal Z U x) d
      rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x U hU_diff) Z,
      hJU_deriv, hJw, map_add, map_add, add_apply, add_apply]
    have hl : g (ι x) (GW.hL Z (fun y ↦ S.tanJ y (U y)) x +
        GW.mixedTransvDL Z (fun y ↦ S.transvJ y (U y)) x) (mfderiv I' I ι x w) = 0 :=
      L.ortho_ltr_screen x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x)) (S.D_le_screen x hw)
    have hs : g (ι x) (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x) (mfderiv I' I ι x w) = 0 :=
      L.screenTransversal_le_normal x (Submodule.add_mem _ (GW.hS_mem_screenTransversal _ _ x)
        (GW.connScreen_mem_screenTransversal _ _ x)) w
    rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
  have hq_eq : ∀ {Z U : Π y : N, TangentSpace I' y} {N₁ : TangentSpace I (ι x)},
      MDiffAt (T% U) x →
      N₁ ∈ L.lightlikeTransversal x →
      g (ι x) (mfderiv I' I ι x (GW.inducedConn Z U x)) N₁ =
        g (ι x) (mfderiv I' I ι x
          (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x)) (J (ι x) N₁) := by
    intro Z U N₁ hU_diff hN₁
    have hgauss : g (ι x) (mfderiv I' I ι x (GW.inducedConn Z U x)) N₁ =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (U y)) Z x) N₁ := by
      rw [GW.gauss_formula Z U x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL Z U x) N₁ = 0 :=
        L.isotropic_ltr x (GW.hL_mem_ltr Z U x) hN₁
      have hs : g (ι x) (GW.hS Z U x) N₁ = 0 := by
        rw [g.apply_comm]
        exact L.ortho_ltr_screenTransversal x hN₁ (GW.hS_mem_screenTransversal Z U x)
      rw [hl, hs, add_zero, add_zero]
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x U hU_diff) Z,
      hJU_deriv, map_add, map_add, add_apply, add_apply]
    have hl : g (ι x) (GW.hL Z (fun y ↦ S.tanJ y (U y)) x +
        GW.mixedTransvDL Z (fun y ↦ S.transvJ y (U y)) x) (J (ι x) N₁) = 0 :=
      L.isotropic_ltr x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x)) (S.ltr_invariant x hN₁)
    have hs : g (ι x) (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
        GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x) (J (ι x) N₁) = 0 := by
      rw [g.apply_comm]
      exact L.ortho_ltr_screenTransversal x (S.ltr_invariant x hN₁)
        (Submodule.add_mem _ (GW.hS_mem_screenTransversal _ _ x)
          (GW.connScreen_mem_screenTransversal _ _ x))
    rw [hl, hs, add_zero, add_zero]
  have ho_eq : ∀ {Z U : Π y : N, TangentSpace I' y} {v : TangentSpace I' x},
      MDiffAt (T% U) x →
      v ∈ S.Dstar x →
      PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn Z U x) v =
        g (ι x) (GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
            GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x)
          (J (ι x) (mfderiv I' I ι x v)) := by
    intro Z U v hU_diff hv
    have hgauss : PseudoRiemannian.inducedMetric (I' := I') g ι x (GW.inducedConn Z U x) v =
        g (ι x) (Damb.deriv (fun y ↦ mfderiv I' I ι y (U y)) Z x) (mfderiv I' I ι x v) := by
      rw [GW.gauss_formula Z U x, map_add, map_add, add_apply, add_apply]
      have hl : g (ι x) (GW.hL Z U x) (mfderiv I' I ι x v) = 0 :=
        L.ortho_ltr_screen x (GW.hL_mem_ltr Z U x) (S.Dstar_le_screen x hv)
      have hs : g (ι x) (GW.hS Z U x) (mfderiv I' I ι x v) = 0 :=
        L.screenTransversal_le_normal x (GW.hS_mem_screenTransversal Z U x) v
      rw [hl, hs, add_zero, add_zero, PseudoRiemannian.inducedMetric_apply]
    rw [hgauss, ← hK.hermitian (ι x), ← S.deriv_J_eq_J_deriv Damb (hdiff x U hU_diff) Z,
      hJU_deriv, map_add, map_add, add_apply, add_apply]
    have hJv_scr : J (ι x) (mfderiv I' I ι x v) ∈ L.screenTransversal x :=
      S.Dstar_antiInvariant x hv
    have ht : g (ι x) (mfderiv I' I ι x
        (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
          GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x))
        (J (ι x) (mfderiv I' I ι x v)) = 0 := by
      rw [g.apply_comm]
      exact L.screenTransversal_le_normal x hJv_scr _
    have hl : g (ι x) (GW.hL Z (fun y ↦ S.tanJ y (U y)) x +
        GW.mixedTransvDL Z (fun y ↦ S.transvJ y (U y)) x)
        (J (ι x) (mfderiv I' I ι x v)) = 0 :=
      L.ortho_ltr_screenTransversal x (Submodule.add_mem _ (GW.hL_mem_ltr _ _ x)
        (GW.mixedTransvDL_mem_ltr _ _ x)) hJv_scr
    rw [ht, hl, zero_add, zero_add]
  refine ⟨fun hpar Z U hZ_diff hU_diff hZ hU ↦ ?_,
    fun hcond Z U hZ_diff hU_diff hZ hU ↦ ?_⟩
  · rcases (S.mem_Dplus_iff_ortho x _).mp (hpar Z U hZ_diff hU_diff hZ hU) with
      ⟨ho_d, ho_ds, ho_ltr⟩
    refine ⟨fun d hd ↦ ?_, fun N₁ hN₁ ↦ ?_, ?_⟩
    · rcases S.D_invariant x hd with ⟨w, hw, hJw⟩
      have hJnw : J (ι x) (mfderiv I' I ι x (-w)) = mfderiv I' I ι x d := by
        simp only [map_neg, ← hJw, J.apply_apply, neg_neg]
      have h0 := ho_d (-w) (Submodule.neg_mem _ hw)
      rwa [hp_eq hU_diff (Submodule.neg_mem _ hw) hd hJnw] at h0
    · have hJN : J (ι x) (J (ι x) (-N₁)) = N₁ := by
        rw [J.apply_apply, neg_neg]
      have h0 := ho_ltr (J (ι x) (-N₁)) (S.ltr_invariant x (Submodule.neg_mem _ hN₁))
      rwa [hq_eq hU_diff (S.ltr_invariant x (Submodule.neg_mem _ hN₁)), hJN] at h0
    · refine (S.mem_mu_iff_ortho_J_Dstar x (Submodule.add_mem _
        (GW.hS_mem_screenTransversal _ _ x) (GW.connScreen_mem_screenTransversal _ _ x))).mpr
        fun v hv ↦ ?_
      have h0 := ho_ds v hv
      rwa [ho_eq hU_diff hv] at h0
  · rcases hcond Z U hZ_diff hU_diff hZ hU with ⟨hc1, hc2, hc3⟩
    refine (S.mem_Dplus_iff_ortho x _).mpr ⟨fun d hd ↦ ?_, fun v hv ↦ ?_, fun N₁ hN₁ ↦ ?_⟩
    · rcases S.D_invariant x hd with ⟨w, hw, hJw⟩
      rw [hp_eq hU_diff hd hw hJw, hc1 w hw]
    · have hscr_mem : GW.hS Z (fun y ↦ S.tanJ y (U y)) x +
          GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x ∈ L.screenTransversal x :=
        Submodule.add_mem _ (GW.hS_mem_screenTransversal _ _ x)
          (GW.connScreen_mem_screenTransversal _ _ x)
      rw [ho_eq hU_diff hv, ((S.mem_mu_iff_ortho_J_Dstar x hscr_mem).mp hc3) v hv]
    · rw [hq_eq hU_diff hN₁, hc2 (J (ι x) N₁) (S.ltr_invariant x hN₁)]

/-- **Theorem `\label{D}` (`main.tex:864-874`, sufficient condition)**:
if `∇_Z(T U) - A_{w U} Z` has no component on `D` or `Rad(TN)` and `h^s(Z, T U) = -∇^s_Z(w U)`
for all differentiable `Z, U ∈ Γ(D'')`, then `D''` is parallel with respect to `∇`. -/
theorem isParallel_Dplus_of_hS_eq_neg_connScreen (S : SASISubmanifold L hK)
    (GW : PseudoRiemannian.LightlikeGaussWeingarten cov L Damb) {x : N}
    (hdiff : S.DiffSectionExtendable)
    (hcond : ∀ (Z U : Π y : N, TangentSpace I' y), MDiffAt (T% Z) x → MDiffAt (T% U) x →
      (∀ y, Z y ∈ S.Dplus y) → (∀ y, U y ∈ S.Dplus y) →
      (∀ d ∈ S.D x,
        PseudoRiemannian.inducedMetric (I' := I') g ι x
          (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x) d = 0) ∧
      (∀ N₁ ∈ L.lightlikeTransversal x,
        g (ι x) (mfderiv I' I ι x
          (GW.inducedConn Z (fun y ↦ S.tanJ y (U y)) x -
            GW.shapeScreen (fun y ↦ S.transvJ y (U y)) Z x)) N₁ = 0) ∧
      GW.hS Z (fun y ↦ S.tanJ y (U y)) x =
        -GW.connScreen (fun y ↦ S.transvJ y (U y)) Z x) :
    ∀ (Z U : Π y : N, TangentSpace I' y), MDiffAt (T% Z) x → MDiffAt (T% U) x →
      (∀ y, Z y ∈ S.Dplus y) → (∀ y, U y ∈ S.Dplus y) →
        GW.inducedConn Z U x ∈ S.Dplus x := by
  refine (S.isParallel_Dplus_iff (x := x) GW hdiff).mpr
    fun Z U hZ_diff hU_diff hZ hU ↦ ?_
  rcases hcond Z U hZ_diff hU_diff hZ hU with ⟨hc1, hc2, hc3⟩
  refine ⟨hc1, hc2, ?_⟩
  rw [hc3, neg_add_cancel]
  exact Submodule.zero_mem _

end SASISubmanifold

end Parallel

end Papers.arxiv_2210_04509
