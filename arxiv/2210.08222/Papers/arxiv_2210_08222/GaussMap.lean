/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2210_08222.EmbeddedManifold
public import Papers.arxiv_2210_08222.YangMills
public import TauCeti.Topology.Grassmannian.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Grassmannian Gauss Maps and Manifold Chart Invariance

This module formalizes the Grassmannian interpretation of the rotating blade in Section 2
(L152–157, Fig. 1) and Section 3 (L206–231, Footnote 5, Fig. 2) of Zatloukal and Vedl
(`arXiv:2210.08222`), together with coordinate-chart invariance on abstract smooth manifolds
under standard Lean axioms.

1. **Real Grassmannian Gauss map for embedded manifolds**: for an immersion
   $f : (\mathrm{Fin}\,d \to \mathbb{R}) \to (\mathrm{Fin}\,N \to \mathbb{R})$ at $x$, the
   coordinate tangent vectors $f_\mu(x) = \partial_\mu f(x)$ form a full-rank frame in
   `TauCeti.finiteFullRankFrame ℝ d N`, spanning a point of the real Grassmannian
   $Gr_{\mathbb{R}}(d, N) = \mathrm{TauCeti.finiteGrassmannian}\,\mathbb{R}\,d\,N$. Its
   underlying subspace agrees with both the $+1$-eigenspace of the rotating blade $R(x)$ and
   the fixed subspace of the canonical orthogonal projector $P(x)$, establishing a bijection
   between the Grassmannian point, $P(x)$, and $R(x)$, with continuity of $x \mapsto G_f(x)$
   for $C^1$ immersions.
2. **Smooth manifold chart-pullback bridge**: for a map $F : M \to (\mathrm{Fin}\,N \to
   \mathbb{R})$ on a smooth $d$-dimensional manifold $M$ (`[IsManifold (𝓡 d) ∞ M]`), local
   diffeomorphisms and overlapping manifold charts preserve the immersion condition, canonical
   projector $P$, rotating blade $R$, and Grassmannian Gauss map.
3. **Complex Grassmannian map for Yang-Mills frames**: for an isometric frame
   $V : (\mathrm{Fin}\,d \to \mathbb{R}) \to \mathrm{Matrix}\,(\mathrm{Fin}\,N)\,
   (\mathrm{Fin}\,n)\,\mathbb{C}$ satisfying $V(x)^\dagger V(x) = I_n$, the columns of $V(x)$
   form a full-rank complex frame spanning a point in
   $Gr_{\mathbb{C}}(n, N) = \mathrm{TauCeti.finiteGrassmannian}\,\mathbb{C}\,n\,N$ that depends
   continuously on $V$, is manifestly invariant under $U(n)$ gauge transformations
   $V' = V u^\dagger$, and uniquely determines (and is determined by) $P = V V^\dagger$ and
   $R = 2P - I_N$.

## Main declarations

* `Papers.arxiv_2210_08222.GaussMap.embeddedTangentFrame`,
  `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap`: tangent frame and real Grassmannian
  Gauss map into `TauCeti.finiteGrassmannian ℝ d N`.
* `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap_mem_iff_proj`,
  `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap_mem_iff_rotatingBlade`,
  `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap_eq_iff`,
  `Papers.arxiv_2210_08222.GaussMap.continuous_embeddedGaussMap`: subspace characterization,
  three-way equivalence ($Gr_{\mathbb{R}}(d, N) \leftrightarrow P \leftrightarrow R$), and
  continuity.
* `Papers.arxiv_2210_08222.GaussMap.immersionProj_localDiffeo`,
  `Papers.arxiv_2210_08222.GaussMap.rotatingBlade_localDiffeo`,
  `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap_localDiffeo`: invariance under local
  diffeomorphisms.
* `Papers.arxiv_2210_08222.GaussMap.chartRep`,
  `Papers.arxiv_2210_08222.GaussMap.chartCoord`,
  `Papers.arxiv_2210_08222.GaussMap.embeddedGaussMap_chartRep_eq`,
  `Papers.arxiv_2210_08222.GaussMap.rotatingBlade_chartRep_eq`: chart-independence on an
  abstract smooth manifold `[IsManifold (𝓡 d) ∞ M]`.
* `Papers.arxiv_2210_08222.GaussMap.ymColumnFrame`,
  `Papers.arxiv_2210_08222.GaussMap.ymGrassmannianMap`,
  `Papers.arxiv_2210_08222.GaussMap.continuous_ymGrassmannianMap`,
  `Papers.arxiv_2210_08222.GaussMap.ymGrassmannianMap_gaugeTransform`,
  `Papers.arxiv_2210_08222.GaussMap.ymGrassmannianMap_mem_iff`,
  `Papers.arxiv_2210_08222.GaussMap.ymGrassmannianMap_eq_iff`: complex Grassmannian map for
  Yang-Mills frames, continuity, $U(n)$ gauge invariance, and Footnote 5 equivalence.

## Source correspondence

* `ShapeOp.tex` (Section 2 `\label{sec:EmbMan}`, L152–157,
  Fig. `\label{fig:Riem}`; Section 3 `\label{sec:ShapeOpYM}`, L206–231, Footnote 5,
  Fig. `\label{fig:YM}`, `arXiv:2210.08222` (`v1`)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08222.GaussMap

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold Topology

/-! ### Real Grassmannian Gauss map for embedded manifolds -/

section EmbeddedGaussMap

variable {d N : ℕ}

private theorem jacobian_mulVec_eq_sum (f : (Fin d → ℝ) → (Fin N → ℝ)) (x c : Fin d → ℝ) :
    Embedded.jacobian f x *ᵥ c = ∑ μ : Fin d, c μ • Embedded.tangentVec f μ x := by
  ext i
  simp only [Embedded.jacobian_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For an immersion `f` at `x`, the coordinate tangent vectors `f_μ(x) = ∂_μ f(x)` are linearly
independent over `ℝ`. -/
theorem linearIndependent_tangentVec {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) :
    LinearIndependent ℝ (fun μ : Fin d ↦ Embedded.tangentVec f μ x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : fderiv ℝ f x c = fderiv ℝ f x 0 := by
    rw [← Embedded.jacobian_mulVec, jacobian_mulVec_eq_sum, hc, map_zero]
  exact congrFun (hInj h0)

/-- The full-rank frame of coordinate tangent vectors `μ ↦ ∂_μ f(x)` at an immersion point. -/
noncomputable def embeddedTangentFrame (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) : TauCeti.finiteFullRankFrame ℝ d N :=
  ⟨fun μ ↦ Embedded.tangentVec f μ x, linearIndependent_tangentVec hInj⟩

theorem embeddedTangentFrame_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) :
    embeddedTangentFrame f x hInj =
      ⟨fun μ ↦ Embedded.tangentVec f μ x, linearIndependent_tangentVec hInj⟩ := by
  rfl

@[simp]
theorem coe_embeddedTangentFrame (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) :
    (embeddedTangentFrame f x hInj : Fin d → Fin N → ℝ) =
      fun μ ↦ Embedded.tangentVec f μ x := by
  rfl

/-- The generalized Gauss map sending an immersion point `x` to the `d`-dimensional tangent
subspace in the real Grassmannian `TauCeti.finiteGrassmannian ℝ d N`. -/
noncomputable def embeddedGaussMap (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) : TauCeti.finiteGrassmannian ℝ d N :=
  TauCeti.finiteGrassmannian.frameSpan (embeddedTangentFrame f x hInj)

theorem embeddedGaussMap_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) :
    embeddedGaussMap f x hInj =
      TauCeti.finiteGrassmannian.frameSpan (embeddedTangentFrame f x hInj) := by
  rfl

/-- The underlying submodule of `embeddedGaussMap f x hInj` is the real span of the coordinate
tangent vectors `∂_μ f(x)`. -/
theorem coe_embeddedGaussMap (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ)
    (hInj : Function.Injective (fderiv ℝ f x)) :
    (embeddedGaussMap f x hInj : Submodule ℝ (Fin N → ℝ)) =
      Submodule.span ℝ (range fun μ : Fin d ↦ Embedded.tangentVec f μ x) := by
  rw [embeddedGaussMap_def, TauCeti.finiteGrassmannian.coe_frameSpan, coe_embeddedTangentFrame]

/-- Membership in `embeddedGaussMap f x hInj` is equivalent to being fixed by the canonical
tangent projector `Embedded.immersionProj f x`. -/
theorem embeddedGaussMap_mem_iff_proj {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) (v : Fin N → ℝ) :
    v ∈ (embeddedGaussMap f x hInj : Submodule ℝ (Fin N → ℝ)) ↔
      Embedded.immersionProj f x *ᵥ v = v := by
  rw [coe_embeddedGaussMap, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.mulVec_smul, Embedded.immersionProj_mulVec_tangentVec hInj μ]
  · intro hv
    refine ⟨(Embedded.metricMatrix f x)⁻¹ *ᵥ ((Embedded.jacobian f x)ᵀ *ᵥ v), ?_⟩
    rw [← jacobian_mulVec_eq_sum]
    calc Embedded.jacobian f x *ᵥ
          ((Embedded.metricMatrix f x)⁻¹ *ᵥ ((Embedded.jacobian f x)ᵀ *ᵥ v))
        = Embedded.immersionProj f x *ᵥ v := by
          rw [Embedded.immersionProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = v := hv

/-- Membership in `embeddedGaussMap f x hInj` is equivalent to lying in the `+1`-eigenspace of
the rotating blade `Embedded.rotatingBlade (Embedded.immersionProj f) x`. -/
theorem embeddedGaussMap_mem_iff_rotatingBlade {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) (v : Fin N → ℝ) :
    v ∈ (embeddedGaussMap f x hInj : Submodule ℝ (Fin N → ℝ)) ↔
      Embedded.rotatingBlade (Embedded.immersionProj f) x *ᵥ v = v := by
  rw [embeddedGaussMap_mem_iff_proj hInj, Embedded.rotatingBlade_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro hv
    rw [hv, two_smul, add_sub_cancel_right]
  · intro hv
    ext i
    have hi := congrFun hv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith

private theorem eq_of_symm_idempotent_same_fixed {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hPsym : Pᵀ = P) (hQsym : Qᵀ = Q) (hPidem : P * P = P) (hQidem : Q * Q = Q)
    (hfix : ∀ v : Fin N → ℝ, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have hQP : Q * P = P := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec]
    exact (hfix _).mp (by rw [Matrix.mulVec_mulVec, hPidem])
  have hPQ : P * Q = Q := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec]
    exact (hfix _).mpr (by rw [Matrix.mulVec_mulVec, hQidem])
  calc P = Pᵀ := hPsym.symm
    _ = (Q * P)ᵀ := by rw [hQP]
    _ = P * Q := by rw [Matrix.transpose_mul, hPsym, hQsym]
    _ = Q := hPQ

/-- Two immersions into `ℝ^N` span the same tangent subspace if and only if they have the same
canonical tangent projector, if and only if they have the same rotating blade. -/
theorem embeddedGaussMap_eq_iff {d₁ d₂ : ℕ} {f₁ : (Fin d₁ → ℝ) → (Fin N → ℝ)}
    {f₂ : (Fin d₂ → ℝ) → (Fin N → ℝ)} {x₁ : Fin d₁ → ℝ} {x₂ : Fin d₂ → ℝ}
    (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁))
    (hInj₂ : Function.Injective (fderiv ℝ f₂ x₂)) :
    ((embeddedGaussMap f₁ x₁ hInj₁ : Submodule ℝ (Fin N → ℝ)) =
        (embeddedGaussMap f₂ x₂ hInj₂ : Submodule ℝ (Fin N → ℝ)) ↔
      Embedded.immersionProj f₁ x₁ = Embedded.immersionProj f₂ x₂) ∧
    (Embedded.immersionProj f₁ x₁ = Embedded.immersionProj f₂ x₂ ↔
      Embedded.rotatingBlade (Embedded.immersionProj f₁) x₁ =
        Embedded.rotatingBlade (Embedded.immersionProj f₂) x₂) := by
  refine ⟨⟨fun hsub ↦ ?_, fun hP ↦ ?_⟩, ⟨fun hP ↦ ?_, fun hR ↦ ?_⟩⟩
  · refine eq_of_symm_idempotent_same_fixed (Embedded.immersionProj_transpose f₁ x₁)
      (Embedded.immersionProj_transpose f₂ x₂) (Embedded.immersionProj_idempotent hInj₁)
      (Embedded.immersionProj_idempotent hInj₂) fun v ↦ ?_
    rw [← embeddedGaussMap_mem_iff_proj hInj₁, ← embeddedGaussMap_mem_iff_proj hInj₂, hsub]
  · ext v
    rw [embeddedGaussMap_mem_iff_proj hInj₁, embeddedGaussMap_mem_iff_proj hInj₂, hP]
  · rw [Embedded.rotatingBlade_def, Embedded.rotatingBlade_def, hP]
  · ext i j
    have hij := congrFun (congrFun hR i) j
    simp only [Embedded.rotatingBlade_def, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at hij
    linarith

/-- Same-dimension specialization of `embeddedGaussMap_eq_iff` directly on elements of
`TauCeti.finiteGrassmannian ℝ d N`. -/
theorem embeddedGaussMap_eq_iff_rotatingBlade_eq {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {x₁ x₂ : Fin d → ℝ} (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁))
    (hInj₂ : Function.Injective (fderiv ℝ f₂ x₂)) :
    embeddedGaussMap f₁ x₁ hInj₁ = embeddedGaussMap f₂ x₂ hInj₂ ↔
      Embedded.rotatingBlade (Embedded.immersionProj f₁) x₁ =
        Embedded.rotatingBlade (Embedded.immersionProj f₂) x₂ := by
  have h := embeddedGaussMap_eq_iff hInj₁ hInj₂
  exact Subtype.ext_iff.trans (h.1.trans h.2)

/-- Continuity of the real Grassmannian Gauss map on an open domain for a `C^1` immersion. -/
theorem continuous_embeddedGaussMap_on_open {f : (Fin d → ℝ) → (Fin N → ℝ)}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hInj : ∀ x : U, Function.Injective (fderiv ℝ f x.1)) :
    Continuous (fun x : U ↦ embeddedGaussMap f x.1 (hInj x)) := by
  refine TauCeti.finiteGrassmannian.continuous_frameSpan.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun μ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hf_at : ContDiffAt ℝ 1 f x.1 := hf.contDiffAt (hU.mem_nhds x.2)
  have hpd : ContinuousAt (Embedded.tangentVec f μ) x.1 := by
    rw [funext (Embedded.tangentVec_def f μ)]
    exact (contDiffAt_partialDeriv hf_at (m := 0) (by norm_num) μ).continuousAt
  exact hpd.comp continuous_subtype_val.continuousAt

/-- Global continuity of the real Grassmannian Gauss map for a global `C^1` immersion. -/
theorem continuous_embeddedGaussMap {f : (Fin d → ℝ) → (Fin N → ℝ)} (hf : ContDiff ℝ 1 f)
    (hInj : ∀ x, Function.Injective (fderiv ℝ f x)) :
    Continuous (fun x ↦ embeddedGaussMap f x (hInj x)) := by
  refine TauCeti.finiteGrassmannian.continuous_frameSpan.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun μ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [funext (Embedded.tangentVec_def f μ)]
  exact (contDiffAt_partialDeriv hf.contDiffAt (m := 0) (by norm_num) μ).continuousAt

end EmbeddedGaussMap

/-! ### Local diffeomorphism and smooth manifold chart invariance -/

section ManifoldBridge

variable {d N : ℕ}

private theorem differentiableAt_of_injective_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ g x)) : DifferentiableAt ℝ g x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (Fin 0 → ℝ) := inferInstance
    exact (hasFDerivAt_of_subsingleton g x).differentiableAt
  · by_contra hnd
    have h0 : fderiv ℝ g x = 0 := fderiv_zero_of_not_differentiableAt hnd
    let i₀ : Fin d := ⟨0, hd⟩
    have heq : (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) = 0 :=
      hInj (by simp [h0])
    have h1 : (1 : ℝ) = 0 := by simpa using congrFun heq i₀
    norm_num at h1

/-- Chain rule for `Embedded.jacobian` under local composition `f₂ =ᶠ[nhds x₂] f₁ ∘ φ`. -/
theorem jacobian_localDiffeo {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {x₁ x₂ : Fin d → ℝ}
    (hcomp : f₂ =ᶠ[nhds x₂] f₁ ∘ φ) (hx : φ x₂ = x₁)
    (hf₁ : DifferentiableAt ℝ f₁ x₁) (hφ : DifferentiableAt ℝ φ x₂) :
    Embedded.jacobian f₂ x₂ = Embedded.jacobian f₁ x₁ * Embedded.jacobian φ x₂ := by
  have hf₁' : HasFDerivAt f₁ (fderiv ℝ f₁ x₁) (φ x₂) := by
    rw [hx]; exact hf₁.hasFDerivAt
  have hf₂ : HasFDerivAt f₂ ((fderiv ℝ f₁ x₁).comp (fderiv ℝ φ x₂)) x₂ :=
    (hf₁'.comp x₂ hφ.hasFDerivAt).congr_of_eventuallyEq hcomp
  refine Matrix.ext_of_mulVec_single fun μ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Embedded.jacobian_mulVec, Embedded.jacobian_mulVec,
    Embedded.jacobian_mulVec, hf₂.fderiv, ContinuousLinearMap.comp_apply]

/-- A local reparametrization `φ` with bijective derivative preserves the immersion condition. -/
theorem injective_fderiv_of_localDiffeo {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {x₁ x₂ : Fin d → ℝ}
    (hcomp : f₂ =ᶠ[nhds x₂] f₁ ∘ φ) (hx : φ x₂ = x₁)
    (hφ : Function.Bijective (fderiv ℝ φ x₂))
    (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁)) :
    Function.Injective (fderiv ℝ f₂ x₂) := by
  have hf₁d := differentiableAt_of_injective_fderiv hInj₁
  have hφd := differentiableAt_of_injective_fderiv hφ.injective
  have hf₁' : HasFDerivAt f₁ (fderiv ℝ f₁ x₁) (φ x₂) := by
    rw [hx]; exact hf₁d.hasFDerivAt
  have hf₂ : HasFDerivAt f₂ ((fderiv ℝ f₁ x₁).comp (fderiv ℝ φ x₂)) x₂ :=
    (hf₁'.comp x₂ hφd.hasFDerivAt).congr_of_eventuallyEq hcomp
  rw [hf₂.fderiv]
  exact hInj₁.comp hφ.injective

/-- Invariance of the canonical tangent projector `Embedded.immersionProj` under a local
diffeomorphism `φ` (`f₂ =ᶠ[nhds x₂] f₁ ∘ φ`). -/
theorem immersionProj_localDiffeo {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {x₁ x₂ : Fin d → ℝ}
    (hcomp : f₂ =ᶠ[nhds x₂] f₁ ∘ φ) (hx : φ x₂ = x₁)
    (hφ : Function.Bijective (fderiv ℝ φ x₂))
    (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁)) :
    Embedded.immersionProj f₂ x₂ = Embedded.immersionProj f₁ x₁ := by
  have hf₁d := differentiableAt_of_injective_fderiv hInj₁
  have hφd := differentiableAt_of_injective_fderiv hφ.injective
  have hJ := jacobian_localDiffeo hcomp hx hf₁d hφd
  have hM_inj : Function.Injective (Embedded.jacobian φ x₂).mulVec := fun u w huw ↦ by
    apply hφ.injective
    rw [← Embedded.jacobian_mulVec, ← Embedded.jacobian_mulVec]
    exact huw
  have hM_unit : IsUnit (Embedded.jacobian φ x₂) :=
    Matrix.mulVec_injective_iff_isUnit.mp hM_inj
  have hM_det : IsUnit (Embedded.jacobian φ x₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_unit
  have hMt_det : IsUnit (Embedded.jacobian φ x₂)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hM_det
  have hg₂ : Embedded.metricMatrix f₂ x₂ =
      (Embedded.jacobian φ x₂)ᵀ * Embedded.metricMatrix f₁ x₁ * Embedded.jacobian φ x₂ := by
    rw [Embedded.metricMatrix_def, Embedded.metricMatrix_def, hJ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hinv : (Embedded.metricMatrix f₂ x₂)⁻¹ =
      (Embedded.jacobian φ x₂)⁻¹ * (Embedded.metricMatrix f₁ x₁)⁻¹ *
        ((Embedded.jacobian φ x₂)ᵀ)⁻¹ := by
    rw [hg₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Embedded.immersionProj_def, Embedded.immersionProj_def, hJ, hinv, Matrix.transpose_mul]
  calc Embedded.jacobian f₁ x₁ * Embedded.jacobian φ x₂ *
        ((Embedded.jacobian φ x₂)⁻¹ * (Embedded.metricMatrix f₁ x₁)⁻¹ *
          ((Embedded.jacobian φ x₂)ᵀ)⁻¹) *
        ((Embedded.jacobian φ x₂)ᵀ * (Embedded.jacobian f₁ x₁)ᵀ)
      = Embedded.jacobian f₁ x₁ *
          (Embedded.jacobian φ x₂ * (Embedded.jacobian φ x₂)⁻¹) *
          (Embedded.metricMatrix f₁ x₁)⁻¹ *
          (((Embedded.jacobian φ x₂)ᵀ)⁻¹ * (Embedded.jacobian φ x₂)ᵀ) *
          (Embedded.jacobian f₁ x₁)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Embedded.jacobian f₁ x₁ * (Embedded.metricMatrix f₁ x₁)⁻¹ *
          (Embedded.jacobian f₁ x₁)ᵀ := by
        rw [Matrix.mul_nonsing_inv _ hM_det, Matrix.nonsing_inv_mul _ hMt_det,
          Matrix.mul_one, Matrix.mul_one]

/-- Invariance of the rotating blade under a local diffeomorphism `φ`. -/
theorem rotatingBlade_localDiffeo {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {x₁ x₂ : Fin d → ℝ}
    (hcomp : f₂ =ᶠ[nhds x₂] f₁ ∘ φ) (hx : φ x₂ = x₁)
    (hφ : Function.Bijective (fderiv ℝ φ x₂))
    (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁)) :
    Embedded.rotatingBlade (Embedded.immersionProj f₂) x₂ =
      Embedded.rotatingBlade (Embedded.immersionProj f₁) x₁ := by
  rw [Embedded.rotatingBlade_def, Embedded.rotatingBlade_def,
    immersionProj_localDiffeo hcomp hx hφ hInj₁]

/-- Invariance of the real Grassmannian Gauss map under a local diffeomorphism `φ`. -/
theorem embeddedGaussMap_localDiffeo {f₁ f₂ : (Fin d → ℝ) → (Fin N → ℝ)}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} {x₁ x₂ : Fin d → ℝ}
    (hcomp : f₂ =ᶠ[nhds x₂] f₁ ∘ φ) (hx : φ x₂ = x₁)
    (hφ : Function.Bijective (fderiv ℝ φ x₂))
    (hInj₁ : Function.Injective (fderiv ℝ f₁ x₁))
    (hInj₂ : Function.Injective (fderiv ℝ f₂ x₂)) :
    embeddedGaussMap f₂ x₂ hInj₂ = embeddedGaussMap f₁ x₁ hInj₁ :=
  (embeddedGaussMap_eq_iff_rotatingBlade_eq hInj₂ hInj₁).mpr
    (rotatingBlade_localDiffeo hcomp hx hφ hInj₁)

/-- Coordinate representative `(Fin d → ℝ) → (Fin N → ℝ)` of a map `F : M → (Fin N → ℝ)` in the
chart centered at `p₀ : M`. -/
noncomputable def chartRep (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (F : M → (Fin N → ℝ)) (p₀ : M) :
    (Fin d → ℝ) → (Fin N → ℝ) :=
  fun x ↦ F ((chartAt (EuclideanSpace ℝ (Fin d)) p₀).symm
    ((EuclideanSpace.equiv (Fin d) ℝ).symm x))

theorem chartRep_def (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (F : M → (Fin N → ℝ)) (p₀ : M) :
    chartRep d F p₀ = fun x ↦ F ((chartAt (EuclideanSpace ℝ (Fin d)) p₀).symm
      ((EuclideanSpace.equiv (Fin d) ℝ).symm x)) := by
  rfl

@[simp]
theorem chartRep_apply (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (F : M → (Fin N → ℝ)) (p₀ : M)
    (x : Fin d → ℝ) :
    chartRep d F p₀ x = F ((chartAt (EuclideanSpace ℝ (Fin d)) p₀).symm
      ((EuclideanSpace.equiv (Fin d) ℝ).symm x)) := by
  rfl

/-- Coordinate vector `Fin d → ℝ` of `p : M` in the chart centered at `p₀ : M`. -/
noncomputable def chartCoord (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p₀ p : M) : Fin d → ℝ :=
  EuclideanSpace.equiv (Fin d) ℝ (chartAt (EuclideanSpace ℝ (Fin d)) p₀ p)

theorem chartCoord_def (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p₀ : M) :
    chartCoord d p₀ =
      fun p ↦ EuclideanSpace.equiv (Fin d) ℝ (chartAt (EuclideanSpace ℝ (Fin d)) p₀ p) := by
  rfl

@[simp]
theorem chartCoord_apply (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p₀ p : M) :
    chartCoord d p₀ p =
      EuclideanSpace.equiv (Fin d) ℝ (chartAt (EuclideanSpace ℝ (Fin d)) p₀ p) := by
  rfl

private noncomputable def chartTransition (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p₁ p₂ : M) :
    (Fin d → ℝ) → (Fin d → ℝ) :=
  fun x ↦ EuclideanSpace.equiv (Fin d) ℝ
    (chartAt (EuclideanSpace ℝ (Fin d)) p₁
      ((chartAt (EuclideanSpace ℝ (Fin d)) p₂).symm
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x)))

private theorem differentiableAt_chartTransition {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {p p₁ p₂ : M} (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source) :
    DifferentiableAt ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ
  let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) p₁
  let e₂ := chartAt (EuclideanSpace ℝ (Fin d)) p₂
  have he₁ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e₁ (e₂.symm (e₂ p)) := by
    rw [e₂.left_inv hp₂]
    exact (contMDiffOn_chart (I := 𝓡 d) (x := p₁)).contMDiffAt (e₁.open_source.mem_nhds hp₁)
  have he₂ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ e₂.symm (e₂ p) :=
    (contMDiffOn_chart_symm (I := 𝓡 d) (x := p₂)).contMDiffAt
      (e₂.open_target.mem_nhds (e₂.map_source hp₂))
  have hcompE : ContDiffAt ℝ ∞ (e₁ ∘ e₂.symm) (e₂ p) :=
    contMDiffAt_iff_contDiffAt.mp (he₁.comp (e₂ p) he₂)
  have hcomp_ed : ContDiffAt ℝ ∞ (ed ∘ (e₁ ∘ e₂.symm) ∘ ed.symm) (ed (e₂ p)) := by
    refine ed.contDiff.contDiffAt.comp (ed (e₂ p)) ?_
    refine ContDiffAt.comp (ed (e₂ p)) ?_ ed.symm.contDiff.contDiffAt
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcompE
  exact hcomp_ed.differentiableAt (by simp)

private theorem chartTransition_props {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (F : M → (Fin N → ℝ)) {p p₁ p₂ : M}
    (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source) :
    chartRep d F p₂ =ᶠ[nhds (chartCoord d p₂ p)]
        chartRep d F p₁ ∘ chartTransition d p₁ p₂ ∧
      chartTransition d p₁ p₂ (chartCoord d p₂ p) = chartCoord d p₁ p ∧
      Function.Bijective
        (fderiv ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p)) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ
  let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) p₁
  let e₂ := chartAt (EuclideanSpace ℝ (Fin d)) p₂
  have hpt : chartTransition d p₁ p₂ (chartCoord d p₂ p) = chartCoord d p₁ p := by
    change ed (e₁ (e₂.symm (ed.symm (ed (e₂ p))))) = ed (e₁ p)
    rw [ed.symm_apply_apply, e₂.left_inv hp₂]
  have he₂_mem : ed.symm (chartCoord d p₂ p) ∈ e₂.target := by
    change ed.symm (ed (e₂ p)) ∈ e₂.target
    rw [ed.symm_apply_apply]
    exact e₂.map_source hp₂
  have hev_tgt : ∀ᶠ x in nhds (chartCoord d p₂ p), ed.symm x ∈ e₂.target :=
    ed.symm.continuous.continuousAt.preimage_mem_nhds (e₂.open_target.mem_nhds he₂_mem)
  have hev_src₁ : ∀ᶠ x in nhds (chartCoord d p₂ p),
      e₂.symm (ed.symm x) ∈ e₁.source := by
    have hc : ContinuousAt (fun x ↦ e₂.symm (ed.symm x)) (chartCoord d p₂ p) :=
      (e₂.continuousAt_symm he₂_mem).comp ed.symm.continuous.continuousAt
    have hp₁' : e₂.symm (ed.symm (chartCoord d p₂ p)) ∈ e₁.source := by
      change e₂.symm (ed.symm (ed (e₂ p))) ∈ e₁.source
      rw [ed.symm_apply_apply, e₂.left_inv hp₂]
      exact hp₁
    exact hc.preimage_mem_nhds (e₁.open_source.mem_nhds hp₁')
  have hcomp : chartRep d F p₂ =ᶠ[nhds (chartCoord d p₂ p)]
      chartRep d F p₁ ∘ chartTransition d p₁ p₂ := by
    filter_upwards [hev_src₁] with x hx
    change F (e₂.symm (ed.symm x)) = F (e₁.symm (ed.symm (ed (e₁ (e₂.symm (ed.symm x))))))
    rw [ed.symm_apply_apply, e₁.left_inv hx]
  have hlinv : chartTransition d p₂ p₁ ∘ chartTransition d p₁ p₂ =ᶠ[
      nhds (chartCoord d p₂ p)] id := by
    filter_upwards [hev_tgt, hev_src₁] with x hxt hxs
    change ed (e₂ (e₁.symm (ed.symm (ed (e₁ (e₂.symm (ed.symm x))))))) = x
    rw [ed.symm_apply_apply, e₁.left_inv hxs, e₂.right_inv hxt, ed.apply_symm_apply]
  have hd₁₂ := differentiableAt_chartTransition hp₁ hp₂
  have hd₂₁ := differentiableAt_chartTransition hp₂ hp₁
  have hd₂₁' : HasFDerivAt (chartTransition d p₂ p₁)
      (fderiv ℝ (chartTransition d p₂ p₁) (chartCoord d p₁ p))
      (chartTransition d p₁ p₂ (chartCoord d p₂ p)) := by
    rw [hpt]
    exact hd₂₁.hasFDerivAt
  have hderiv_id : (fderiv ℝ (chartTransition d p₂ p₁) (chartCoord d p₁ p)).comp
      (fderiv ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p)) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have hc : HasFDerivAt (chartTransition d p₂ p₁ ∘ chartTransition d p₁ p₂)
        ((fderiv ℝ (chartTransition d p₂ p₁) (chartCoord d p₁ p)).comp
          (fderiv ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p)))
        (chartCoord d p₂ p) :=
      hd₂₁'.comp (chartCoord d p₂ p) hd₁₂.hasFDerivAt
    have hid : HasFDerivAt (chartTransition d p₂ p₁ ∘ chartTransition d p₁ p₂)
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)) (chartCoord d p₂ p) :=
      (hasFDerivAt_id (chartCoord d p₂ p)).congr_of_eventuallyEq hlinv
    exact hc.unique hid
  have hinj : Function.Injective
      (fderiv ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p)) :=
    Function.LeftInverse.injective fun v ↦
      congrFun (congrArg DFunLike.coe hderiv_id) v
  have hbij : Function.Bijective
      (fderiv ℝ (chartTransition d p₁ p₂) (chartCoord d p₂ p)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨hcomp, hpt, hbij⟩

/-- On a smooth manifold `M`, injectivity of the coordinate derivative of `F : M → (Fin N → ℝ)`
at `p` is independent of the choice of chart containing `p`. -/
theorem chartRep_injective_fderiv_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (F : M → (Fin N → ℝ)) {p p₁ p₂ : M}
    (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source) :
    Function.Injective (fderiv ℝ (chartRep d F p₁) (chartCoord d p₁ p)) ↔
      Function.Injective (fderiv ℝ (chartRep d F p₂) (chartCoord d p₂ p)) := by
  constructor
  · intro h₁
    obtain ⟨hcomp, hpt, hbij⟩ := chartTransition_props F hp₁ hp₂
    exact injective_fderiv_of_localDiffeo hcomp hpt hbij h₁
  · intro h₂
    obtain ⟨hcomp, hpt, hbij⟩ := chartTransition_props F hp₂ hp₁
    exact injective_fderiv_of_localDiffeo hcomp hpt hbij h₂

/-- Chart-invariance of the canonical tangent projector `Embedded.immersionProj` on a smooth
manifold `[IsManifold (𝓡 d) ∞ M]`. -/
theorem immersionProj_chartRep_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (F : M → (Fin N → ℝ)) {p p₁ p₂ : M}
    (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source)
    (hInj₁ : Function.Injective (fderiv ℝ (chartRep d F p₁) (chartCoord d p₁ p))) :
    Embedded.immersionProj (chartRep d F p₂) (chartCoord d p₂ p) =
      Embedded.immersionProj (chartRep d F p₁) (chartCoord d p₁ p) := by
  obtain ⟨hcomp, hpt, hbij⟩ := chartTransition_props F hp₁ hp₂
  exact immersionProj_localDiffeo hcomp hpt hbij hInj₁

/-- Chart-invariance of the rotating blade `R` on a smooth manifold `[IsManifold (𝓡 d) ∞ M]`. -/
theorem rotatingBlade_chartRep_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (F : M → (Fin N → ℝ)) {p p₁ p₂ : M}
    (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source)
    (hInj₁ : Function.Injective (fderiv ℝ (chartRep d F p₁) (chartCoord d p₁ p))) :
    Embedded.rotatingBlade (Embedded.immersionProj (chartRep d F p₂)) (chartCoord d p₂ p) =
      Embedded.rotatingBlade (Embedded.immersionProj (chartRep d F p₁)) (chartCoord d p₁ p) := by
  obtain ⟨hcomp, hpt, hbij⟩ := chartTransition_props F hp₁ hp₂
  exact rotatingBlade_localDiffeo hcomp hpt hbij hInj₁

/-- Chart-invariance of the Grassmannian Gauss map into `TauCeti.finiteGrassmannian ℝ d N` on a
smooth manifold `[IsManifold (𝓡 d) ∞ M]`. -/
theorem embeddedGaussMap_chartRep_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (F : M → (Fin N → ℝ)) {p p₁ p₂ : M}
    (hp₁ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₁).source)
    (hp₂ : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p₂).source)
    (hInj₁ : Function.Injective (fderiv ℝ (chartRep d F p₁) (chartCoord d p₁ p)))
    (hInj₂ : Function.Injective (fderiv ℝ (chartRep d F p₂) (chartCoord d p₂ p))) :
    embeddedGaussMap (chartRep d F p₂) (chartCoord d p₂ p) hInj₂ =
      embeddedGaussMap (chartRep d F p₁) (chartCoord d p₁ p) hInj₁ := by
  obtain ⟨hcomp, hpt, hbij⟩ := chartTransition_props F hp₁ hp₂
  exact embeddedGaussMap_localDiffeo hcomp hpt hbij hInj₁ hInj₂

end ManifoldBridge

/-! ### Complex Grassmannian map for Yang-Mills frames -/

section YangMillsGrassmannian

variable {d n N : ℕ}

private theorem mulVec_eq_sum_columns (A : Matrix (Fin N) (Fin n) ℂ) (c : Fin n → ℂ) :
    A *ᵥ c = ∑ j : Fin n, c j • (fun i : Fin N ↦ A i j) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For an isometric Yang-Mills frame `V` (`V(x)† V(x) = I_n`), the columns of `V(x)` are
linearly independent over `ℂ`. -/
theorem linearIndependent_ymColumns {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {x : Fin d → ℝ} (hIso : (V x)ᴴ * V x = 1) :
    LinearIndependent ℂ (fun j : Fin n ↦ fun i : Fin N ↦ V x i j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hVc : V x *ᵥ c = 0 := by rw [mulVec_eq_sum_columns, hc]
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((V x)ᴴ * V x) *ᵥ c := by rw [hIso]
      _ = (V x)ᴴ *ᵥ (V x *ᵥ c) := (Matrix.mulVec_mulVec c (V x)ᴴ (V x)).symm
      _ = 0 := by rw [hVc, Matrix.mulVec_zero]
  exact congrFun hc0

/-- The full-rank complex frame formed by the columns of an isometric Yang-Mills matrix `V(x)`. -/
def ymColumnFrame (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ)
    (hIso : (V x)ᴴ * V x = 1) : TauCeti.finiteFullRankFrame ℂ n N :=
  ⟨fun j i ↦ V x i j, linearIndependent_ymColumns hIso⟩

theorem ymColumnFrame_def (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ)
    (hIso : (V x)ᴴ * V x = 1) :
    ymColumnFrame V x hIso = ⟨fun j i ↦ V x i j, linearIndependent_ymColumns hIso⟩ := by
  rfl

@[simp]
theorem coe_ymColumnFrame (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ)
    (hIso : (V x)ᴴ * V x = 1) :
    (ymColumnFrame V x hIso : Fin n → Fin N → ℂ) = fun j i ↦ V x i j := by
  rfl

/-- The complex Grassmannian map sending `x` to the `n`-dimensional subspace of `ℂ^N` spanned by
the columns of an isometric Yang-Mills frame `V(x)` in `TauCeti.finiteGrassmannian ℂ n N`. -/
noncomputable def ymGrassmannianMap (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (x : Fin d → ℝ) (hIso : (V x)ᴴ * V x = 1) : TauCeti.finiteGrassmannian ℂ n N :=
  TauCeti.finiteGrassmannian.frameSpan (ymColumnFrame V x hIso)

theorem ymGrassmannianMap_def (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (x : Fin d → ℝ) (hIso : (V x)ᴴ * V x = 1) :
    ymGrassmannianMap V x hIso =
      TauCeti.finiteGrassmannian.frameSpan (ymColumnFrame V x hIso) := by
  rfl

/-- The underlying submodule of `ymGrassmannianMap V x hIso` is the complex span of the columns
of `V(x)`. -/
theorem coe_ymGrassmannianMap (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (x : Fin d → ℝ) (hIso : (V x)ᴴ * V x = 1) :
    (ymGrassmannianMap V x hIso : Submodule ℂ (Fin N → ℂ)) =
      Submodule.span ℂ (range fun j : Fin n ↦ fun i : Fin N ↦ V x i j) := by
  rw [ymGrassmannianMap_def, TauCeti.finiteGrassmannian.coe_frameSpan, coe_ymColumnFrame]

/-- Continuity of `x ↦ ymGrassmannianMap V x (hIso x)` for a continuous isometric frame `V`. -/
theorem continuous_ymGrassmannianMap {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : Continuous V) (hIso : ∀ x, (V x)ᴴ * V x = 1) :
    Continuous (fun x ↦ ymGrassmannianMap V x (hIso x)) := by
  refine TauCeti.finiteGrassmannian.continuous_frameSpan.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp hV)

/-- Subspace equivalence for Yang-Mills frames: a vector `w ∈ ℂ^N` belongs to
`ymGrassmannianMap V x hIso` if and only if it is fixed by `YangMills.proj V x`, if and only if
it lies in the `+1`-eigenspace of `YangMills.rotatingBlade V x`. -/
theorem ymGrassmannianMap_mem_iff {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {x : Fin d → ℝ} (hIso : (V x)ᴴ * V x = 1) (w : Fin N → ℂ) :
    (w ∈ (ymGrassmannianMap V x hIso : Submodule ℂ (Fin N → ℂ)) ↔
        YangMills.proj V x *ᵥ w = w) ∧
      (YangMills.proj V x *ᵥ w = w ↔ YangMills.rotatingBlade V x *ᵥ w = w) := by
  refine ⟨?_, ?_⟩
  · rw [coe_ymGrassmannianMap, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      rw [← mulVec_eq_sum_columns, Matrix.mulVec_mulVec, YangMills.proj_mul_frame hIso]
    · intro hw
      refine ⟨(V x)ᴴ *ᵥ w, ?_⟩
      rw [← mulVec_eq_sum_columns, Matrix.mulVec_mulVec, ← YangMills.proj_def, hw]
  · rw [YangMills.rotatingBlade_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro hw
      rw [hw, two_smul, add_sub_cancel_right]
    · intro hw
      ext i
      have hi := congrFun hw i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hsub : (2 : ℂ) * ((YangMills.proj V x *ᵥ w) i - w i) = 0 := by
        linear_combination hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- Manifest `U(n)` gauge invariance of `ymGrassmannianMap`: for a unitary matrix `u(x)`
(`u(x)† u(x) = I_n`, which on `Fin n` automatically satisfies `u(x) u(x)† = I_n`),
`V' = V u†` defines the same point in `Gr_ℂ(n, N)` as `V`. -/
theorem ymGrassmannianMap_gaugeTransform {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {u : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hIso : (V x)ᴴ * V x = 1) (hUnit : (u x)ᴴ * u x = 1)
    (hIso' : (YangMills.gaugeTransformFrame u V x)ᴴ *
      YangMills.gaugeTransformFrame u V x = 1 :=
        YangMills.gaugeTransformFrame_iso hIso (mul_eq_one_comm.mp hUnit)) :
    ymGrassmannianMap (YangMills.gaugeTransformFrame u V) x hIso' =
      ymGrassmannianMap V x hIso := by
  refine Subtype.ext (Submodule.ext fun w ↦ ?_)
  rw [(ymGrassmannianMap_mem_iff hIso' w).1, (ymGrassmannianMap_mem_iff hIso w).1,
    YangMills.proj_gaugeTransform hUnit]

private theorem eq_of_herm_idempotent_same_fixed {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hPherm : Pᴴ = P) (hQherm : Qᴴ = Q) (hPidem : P * P = P) (hQidem : Q * Q = Q)
    (hfix : ∀ w : Fin N → ℂ, P *ᵥ w = w ↔ Q *ᵥ w = w) : P = Q := by
  have hQP : Q * P = P := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec]
    exact (hfix _).mp (by rw [Matrix.mulVec_mulVec, hPidem])
  have hPQ : P * Q = Q := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← Matrix.mulVec_mulVec]
    exact (hfix _).mpr (by rw [Matrix.mulVec_mulVec, hQidem])
  calc P = Pᴴ := hPherm.symm
    _ = (Q * P)ᴴ := by rw [hQP]
    _ = P * Q := by rw [Matrix.conjTranspose_mul, hPherm, hQherm]
    _ = Q := hPQ

/-- Two isometric Yang-Mills frames define the same point in `Gr_ℂ(n, N)` if and only if they
have the same projector `P = V V†`, if and only if they have the same rotating blade
`R = 2 P - I`. -/
theorem ymGrassmannianMap_eq_iff {d₁ d₂ : ℕ}
    {V₁ : (Fin d₁ → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {V₂ : (Fin d₂ → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x₁ : Fin d₁ → ℝ} {x₂ : Fin d₂ → ℝ}
    (hIso₁ : (V₁ x₁)ᴴ * V₁ x₁ = 1) (hIso₂ : (V₂ x₂)ᴴ * V₂ x₂ = 1) :
    (ymGrassmannianMap V₁ x₁ hIso₁ = ymGrassmannianMap V₂ x₂ hIso₂ ↔
        YangMills.proj V₁ x₁ = YangMills.proj V₂ x₂) ∧
      (YangMills.proj V₁ x₁ = YangMills.proj V₂ x₂ ↔
        YangMills.rotatingBlade V₁ x₁ = YangMills.rotatingBlade V₂ x₂) := by
  refine ⟨⟨fun hG ↦ ?_, fun hP ↦ ?_⟩, ⟨fun hP ↦ ?_, fun hR ↦ ?_⟩⟩
  · have hsub : (ymGrassmannianMap V₁ x₁ hIso₁ : Submodule ℂ (Fin N → ℂ)) =
        (ymGrassmannianMap V₂ x₂ hIso₂ : Submodule ℂ (Fin N → ℂ)) :=
      congrArg Subtype.val hG
    refine eq_of_herm_idempotent_same_fixed (YangMills.proj_conjTranspose V₁ x₁)
      (YangMills.proj_conjTranspose V₂ x₂) (YangMills.proj_idempotent hIso₁)
      (YangMills.proj_idempotent hIso₂) fun w ↦ ?_
    rw [← (ymGrassmannianMap_mem_iff hIso₁ w).1, ← (ymGrassmannianMap_mem_iff hIso₂ w).1, hsub]
  · refine Subtype.ext (Submodule.ext fun w ↦ ?_)
    rw [(ymGrassmannianMap_mem_iff hIso₁ w).1, (ymGrassmannianMap_mem_iff hIso₂ w).1, hP]
  · rw [YangMills.rotatingBlade_def, YangMills.rotatingBlade_def, hP]
  · rw [YangMills.proj_eq_of_rotatingBlade, YangMills.proj_eq_of_rotatingBlade, hR]

end YangMillsGrassmannian

end Papers.arxiv_2210_08222.GaussMap
