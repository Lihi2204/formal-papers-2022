module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2205_01457.ConjugateLosses
public import Papers.arxiv_2205_01457.ConvexDuality

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sion
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Topology.Instances.Matrix

/-!
# Proximal Operator of Convex-Lipschitz-onto-Quadratic Objectives

Formalization of the proximal subproblem and univariate saddle-point dual reduction for a convex
Lipschitz loss composed with a symmetric quadratic form, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Five statement discrepancies in `arXiv:2205.01457v1` Section 5.2 are repaired sharply here:
1. Lemma 6(ii) (`lem:convex_q`): `η < max_i 1 / (L |λ_i|)` fails for general eigenvalues; repaired
   to `∀ i, η * L * |λ_i| < 1` (`posDef_and_strictConvexOn_of_lipschitz_step_bound`).
2. Lemma 7 (`lem:saddle_pnt_minmax`): `min_s Q(x*, s)` typo repaired to `max_s Q(x*, s)`
   (`isSaddlePointOn_iff_minimax_and_slice_opt`).
3. Lemma 8 (`lem:saddle_pnt_exist`): adds `S.Nonempty`, `Convex ℝ S`, and nonempty sublevel guard
   (`saddlePoint_nonempty_and_isCompact`).
4. Lemma 9 (`lem:inv_mat_derivative`): repairs `- bᵀ z` to `+ bᵀ z` (`hasDerivAt_quadInvForm`,
   `hasDerivAt_quadDualReal`).
5. Dual strict concavity (`proxpt.tex:1159`): `quadDualReal` need not be strictly concave
   (`absLoss`, `A = 0, b = 0, xₜ = 0`); sharp uniqueness is given by
   `strictConcaveOn_quadDualReal_of_strictConvexOn_conj` and
   `existsUnique_isMaxOn_quadDualReal_of_strictConcaveOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Quadratic model and Fenchel saddle representation -/

section QuadSaddleDefs

variable {n : ℕ}

/-- The scalar quadratic functional `(1 / 2) * ⟪x, A x⟫ + ⟪b, x⟫ + c` on
`EuclideanSpace ℝ (Fin n)`. -/
def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ⟪x, A.toEuclideanLin x⟫ + ⟪b, x⟫ + c

/-- Unapplied defining formula for `quadForm`. -/
theorem quadForm_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    quadForm A b c = fun x ↦ (1 / 2) * ⟪x, A.toEuclideanLin x⟫ + ⟪b, x⟫ + c := (rfl)

/-- Pointwise evaluation formula for `quadForm`. -/
@[simp] theorem quadForm_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A b c x = (1 / 2) * ⟪x, A.toEuclideanLin x⟫ + ⟪b, x⟫ + c := (rfl)

/-- The proximal objective `h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2` in `EReal`. -/
def quadProxObj (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  h (quadForm A b c x) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)

/-- Unapplied defining formula for `quadProxObj`. -/
theorem quadProxObj_def (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) :
    quadProxObj h A b xₜ c η =
      fun x ↦ h (quadForm A b c x) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation formula for `quadProxObj`. -/
@[simp] theorem quadProxObj_apply (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadProxObj h A b xₜ c η x =
      h (quadForm A b c x) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- Extended-real Fenchel saddle functional associated with `quadProxObj`. -/
def quadSaddle (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EReal :=
  ((s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ ℝ) h s

/-- Unapplied defining formula for `quadSaddle`. -/
theorem quadSaddle_def (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) :
    quadSaddle h A b xₜ c η = fun x s ↦
      ((s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s := (rfl)

/-- Pointwise evaluation formula for `quadSaddle`. -/
@[simp] theorem quadSaddle_apply (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    quadSaddle h A b xₜ c η x s =
      ((s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s := (rfl)

/-- Real-valued Fenchel saddle functional on the effective domain of the conjugate of `h`. -/
def quadSaddleReal (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 -
    (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal

/-- Unapplied defining formula for `quadSaddleReal`. -/
theorem quadSaddleReal_def (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) :
    quadSaddleReal h A b xₜ c η = fun x s ↦
      s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 -
        (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal := (rfl)

/-- Pointwise evaluation formula for `quadSaddleReal`. -/
@[simp] theorem quadSaddleReal_apply (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    quadSaddleReal h A b xₜ c η x s =
      s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 -
        (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal := (rfl)

private lemma ereal_coe_add_sub_eq (a b : ℝ) (w : EReal) :
    ((a + b : ℝ) : EReal) - w = ((a : EReal) - w) + (b : EReal) := by
  induction w using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe c => norm_cast; ring
  | top => simp

private lemma ereal_add_coe_cancel (u : EReal) (r : ℝ) :
    (u + (r : EReal)) + ((-r : ℝ) : EReal) = u := by
  induction u using EReal.rec with
  | bot => simp
  | coe a => norm_cast; ring
  | top => simp

private lemma ereal_iSup_add_coe {ι : Sort*} (g : ι → EReal) (r : ℝ) :
    (⨆ i, g i) + (r : EReal) = ⨆ i, (g i + (r : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add (le_iSup g i) le_rfl)
  have hle : (⨆ i, g i) ≤ (⨆ i, (g i + (r : EReal))) + ((-r : ℝ) : EReal) :=
    iSup_le fun i ↦ (ereal_add_coe_cancel (g i) r).symm ▸
      add_le_add (le_iSup (fun j ↦ g j + (r : EReal)) i) le_rfl
  exact (add_le_add hle le_rfl).trans_eq (by
    simpa using ereal_add_coe_cancel (⨆ i, (g i + (r : EReal))) (-r))

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; simp

/-- When `h* s` is finite, `quadSaddle` coincides with the coercion of `quadSaddleReal`. -/
theorem quadSaddle_eq_coe_quadSaddleReal {h : ℝ → EReal} {s : ℝ}
    (htop : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤)
    (hbot : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊥)
    (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadSaddle h A b xₜ c η x s = (quadSaddleReal h A b xₜ c η x s : EReal) := by
  rw [quadSaddle_apply, quadSaddleReal_apply, EReal.coe_sub, EReal.coe_toReal htop hbot]

/-- Fenchel–Moreau saddle representation of `quadProxObj` as the supremum of `quadSaddle`. -/
theorem iSup_quadSaddle_eq_quadProxObj {h : ℝ → EReal}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (hh_bot : ∀ z, h z ≠ ⊥)
    (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨆ s : ℝ, quadSaddle h A b xₜ c η x s) = quadProxObj h A b xₜ c η x := by
  have hbiconj := congrFun
    (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hh_conv hh_lsc hh_bot)
    (quadForm A b c x)
  rw [TauCeti.fenchelConjugate_apply] at hbiconj
  have hterm (s : ℝ) : quadSaddle h A b xₜ c η x s =
      (((innerₗ ℝ s (quadForm A b c x) : EReal) - TauCeti.fenchelConjugate (innerₗ ℝ) h s) +
        (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) := by
    rw [quadSaddle_apply, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      mul_comm (quadForm A b c x) s, ereal_coe_add_sub_eq]
  simp_rw [hterm, ← ereal_iSup_add_coe, hbiconj, quadProxObj_apply]

/-- Saddle representation of `quadProxObj` over `{s | fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}`. -/
theorem biSup_quadSaddleReal_eq_quadProxObj {h : ℝ → EReal}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (hh_bot : ∀ z, h z ≠ ⊥) (hh_proper : ∃ z₀, h z₀ ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨆ s ∈ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤},
      (quadSaddleReal h A b xₜ c η x s : EReal)) = quadProxObj h A b xₜ c η x := by
  obtain ⟨z₀, hz₀⟩ := hh_proper
  rw [← iSup_quadSaddle_eq_quadProxObj hh_conv hh_lsc hh_bot A b xₜ c η x]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun s ↦ ?_)
  · rw [← quadSaddle_eq_coe_quadSaddleReal hs
      (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s)]
    exact le_iSup (quadSaddle h A b xₜ c η x) s
  · by_cases hs : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤
    · rw [quadSaddle_eq_coe_quadSaddleReal hs
        (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s)]
      exact le_iSup₂ (f := fun s _ ↦ (quadSaddleReal h A b xₜ c η x s : EReal)) s hs
    · push Not at hs; simp [quadSaddle_apply, hs]

/-- For every primal vector `x`, `s ↦ quadSaddleReal h A b xₜ c η x s` is concave on the
effective domain `{s | fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}`. -/
theorem concaveOn_quadSaddleReal_snd {h : ℝ → EReal} (hh_proper : ∃ z₀, h z₀ ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
      (fun s ↦ quadSaddleReal h A b xₜ c η x s) := by
  obtain ⟨z₀, hz₀⟩ := hh_proper
  have hc_conj := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    (fun s ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s)
  have haff : ConcaveOn ℝ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
      (fun s : ℝ ↦ s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2) :=
    ⟨hc_conj.1, fun s₁ _ s₂ _ a₁ a₂ _ _ hsum ↦ by
      simp only [smul_eq_mul]
      linarith [show (a₁ + a₂) * ((1 / (2 * η)) * ‖x - xₜ‖ ^ 2) =
        1 * ((1 / (2 * η)) * ‖x - xₜ‖ ^ 2) by rw [hsum]]⟩
  exact (haff.sub hc_conj).congr fun _ _ ↦ (rfl)

/-- Quadratic rearrangement of `quadSaddleReal` in terms of `s • A + η⁻¹ • 1`. -/
theorem quadSaddleReal_eq_quad (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    quadSaddleReal h A b xₜ c η x s =
      (1 / 2) * ⟪x, (s • A + η⁻¹ • 1).toEuclideanLin x⟫ - ⟪η⁻¹ • xₜ - s • b, x⟫ + s * c +
        (1 / (2 * η)) * ‖xₜ‖ ^ 2 - (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal := by
  rw [quadSaddleReal_apply, quadForm_apply, norm_sub_sq_real]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, inner_add_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm x xₜ]
  field_simp [hη]; ring

end QuadSaddleDefs

/-! ### Conjugate domain bound and spectral strict convexity criteria -/

section ConvexityCriteria

variable {n : ℕ}

/-- If `h : ℝ → ℝ` is `L`-Lipschitz, the effective domain of its Fenchel conjugate is contained
in `Set.Icc (-L) L` (proved via the ray test `z = α * s`). -/
theorem fenchelConjugate_dom_subset_Icc_of_lipschitz {h : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|) :
    {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤} ⊆
      Set.Icc (-L) L := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg (h 1 - h 0)).trans (hlip 1 0)
  intro s hs; by_contra hs_not
  have hslt : L < |s| := not_le.mp fun hle ↦ hs_not (abs_le.mp hle)
  have hs_pos : 0 < |s| := lt_of_le_of_lt hL hslt
  have hdiff_pos : 0 < |s| - L := sub_pos.mpr hslt
  refine hs (top_le_iff.mp ?_)
  suffices hge : ∀ r : ℝ, (r : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s by
    generalize TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s = u at hge ⊢
    induction u using EReal.rec with
    | bot => exact absurd (hge 0) (by simp)
    | coe a => have h1 := hge (a + 1); norm_cast at h1; linarith
    | top => exact le_rfl
  intro r
  set C := |h 0|
  set α := max 1 ((r + C) / (|s| * (|s| - L)))
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hz_bound : h (α * s) ≤ C + α * L * |s| := by
    have h1 := hlip (α * s) 0
    rw [sub_zero, abs_mul, abs_of_pos hα_pos] at h1
    linarith [abs_sub_abs_le_abs_sub (h (α * s)) (h 0), le_abs_self (h (α * s))]
  have hray : r ≤ (α * s) * s - h (α * s) := by
    have hsq : (α * s) * s = α * |s| ^ 2 := by rw [sq_abs]; ring
    have hmul : r + C ≤ α * (|s| * (|s| - L)) :=
      (div_le_iff₀ (mul_pos hs_pos hdiff_pos)).mp (le_max_right 1 _)
    nlinarith
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) (α * s) s
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s (α * s),
    ← EReal.coe_sub] at hsub
  exact (EReal.coe_le_coe_iff.mpr hray).trans hsub

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫ = star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫ = ⟪M.toEuclideanLin x, y⟫ := by
  have hadj := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
    ⟪x, L y⟫) (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M)
  simp only [hM.eq] at hadj
  exact hadj.trans (LinearMap.adjoint_inner_right M.toEuclideanLin x y)

private lemma isHermitian_smul_add_smul_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s μ : ℝ) : (s • A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  have hAt : Aᵀ = A := hA
  simp [Matrix.IsHermitian, hAt]

private lemma spectral_quad_expansion {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (s • A + μ • 1).toEuclideanLin x⟫ =
      ∑ i : Fin n, (s * hA.eigenvalues i + μ) * ⟪hA.eigenvectorBasis i, x⟫ ^ 2 := by
  let v := hA.eigenvectorBasis
  have hAv (i : Fin n) : A.toEuclideanLin (v i) = hA.eigenvalues i • v i := by
    ext k; exact congrFun (hA.mulVec_eigenvectorBasis i) k
  have hMv (i : Fin n) :
      (s • A + μ • 1).toEuclideanLin (v i) = (s * hA.eigenvalues i + μ) • v i := by
    simp [map_add, map_smul, hAv i, smul_smul, add_smul]
  calc ⟪x, (s • A + μ • 1).toEuclideanLin x⟫
      = ⟪x, (s • A + μ • 1).toEuclideanLin (∑ i : Fin n, ⟪v i, x⟫ • v i)⟫ := by
          rw [v.sum_repr' x]
    _ = ∑ i : Fin n, ⟪v i, x⟫ * ((s * hA.eigenvalues i + μ) * ⟪x, v i⟫) := by
          simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hMv]
    _ = ∑ i : Fin n, (s * hA.eigenvalues i + μ) * ⟪v i, x⟫ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (v i) x]; ring

/-- Spectral characterization of positive definiteness of `s • A + η⁻¹ • 1` for symmetric `A`. -/
theorem posDef_smul_add_inv_one_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (η s : ℝ) :
    (s • A + η⁻¹ • 1).PosDef ↔ ∀ i : Fin n, 0 < s * hA.eigenvalues i + η⁻¹ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ i ↦ ?_, fun heig ↦ ⟨isHermitian_smul_add_smul_one hA s η⁻¹, fun x hx ↦ ?_⟩⟩
  · let v := hA.eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      have hn : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
      rw [hv0, norm_zero] at hn; norm_num at hn
    have hp := hpos hv_ne
    rw [← inner_toEuclideanLin_eq_dotProduct, spectral_quad_expansion hA s η⁻¹ v] at hp
    have hsum : (∑ j : Fin n, (s * hA.eigenvalues j + η⁻¹) * ⟪hA.eigenvectorBasis j, v⟫ ^ 2) =
        s * hA.eigenvalues i + η⁻¹ := by
      rw [Finset.sum_eq_single i]
      · have hn : ⟪hA.eigenvectorBasis i, v⟫ = 1 := by
          dsimp only [v]; rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i]; ring
        rw [hn]; ring
      · intro j _ hji
        dsimp only [v]
        rw [hA.eigenvectorBasis.orthonormal.2 hji, zero_pow (by norm_num), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hsum] at hp
  · let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hy_ne : y ≠ 0 := fun h0 ↦ hx (by simpa [y] using congrArg WithLp.ofLp h0)
    rw [show x = y.ofLp from rfl, ← inner_toEuclideanLin_eq_dotProduct,
      spectral_quad_expansion hA s η⁻¹ y]
    have hex : ∃ i : Fin n, ⟪hA.eigenvectorBasis i, y⟫ ≠ 0 := by
      by_contra! hall
      have hnorm := hA.eigenvectorBasis.sum_sq_inner_right y
      have h0 : ∑ i : Fin n, ⟪hA.eigenvectorBasis i, y⟫ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i]; norm_num
      exact hy_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm.symm.trans h0)))
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (heig i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (heig i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma quad_jensen_gap {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) (c₁ c₂ c₃ : ℝ) (x y : EuclideanSpace ℝ (Fin n))
    {a₁ a₂ : ℝ} (hsum : a₁ + a₂ = 1) :
    let f := fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2) * ⟪z, M.toEuclideanLin z⟫ - ⟪g, z⟫ + c₁ + c₂ - c₃
    a₁ * f x + a₂ * f y - f (a₁ • x + a₂ • y) =
      (a₁ * a₂ / 2) * ⟪x - y, M.toEuclideanLin (x - y)⟫ := by
  intro f; dsimp only [f]
  have hb : a₂ = 1 - a₁ := by linarith
  subst hb
  have hsymm : ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫ := by
    rw [inner_toEuclideanLin_symm hM y x, real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm]
  ring

/-- Positive definiteness of `s • A + η⁻¹ • 1` implies strict convexity of `quadSaddleReal`
in `x`. -/
theorem strictConvexOn_quadSaddleReal_of_posDef {h : ℝ → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hpos : (s • A + η⁻¹ • 1).PosDef) :
    StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal h A b xₜ c η x s) := by
  refine ⟨convex_univ, fun x _ y _ hxy a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  have hgap := quad_jensen_gap hpos.isHermitian (η⁻¹ • xₜ - s • b) (s * c)
    ((1 / (2 * η)) * ‖xₜ‖ ^ 2) ((TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) x y hsum
  dsimp only at hgap
  rw [← quadSaddleReal_eq_quad h A b xₜ c hη x s, ← quadSaddleReal_eq_quad h A b xₜ c hη y s,
    ← quadSaddleReal_eq_quad h A b xₜ c hη (a₁ • x + a₂ • y) s] at hgap
  have hne : (x - y).ofLp ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  have hd : 0 < ⟪x - y, (s • A + η⁻¹ • 1).toEuclideanLin (x - y)⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; exact hpos.dotProduct_mulVec_pos hne
  have hprod : 0 < (a₁ * a₂ / 2) * ⟪x - y, (s • A + η⁻¹ • 1).toEuclideanLin (x - y)⟫ :=
    mul_pos (by positivity) hd
  linarith

/-- For symmetric `A` and `η ≠ 0`, `s • A + η⁻¹ • 1` is positive definite if and only if
`x ↦ quadSaddleReal h A b xₜ c η x s` is strictly convex on `Set.univ` (for all `n : ℕ`). -/
theorem posDef_smul_add_inv_one_iff_strictConvexOn (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : η ≠ 0) (s : ℝ) :
    (s • A + η⁻¹ • 1).PosDef ↔
      StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal h A b xₜ c η x s) := by
  refine ⟨strictConvexOn_quadSaddleReal_of_posDef b xₜ c hη, fun hsc ↦ ?_⟩
  have hM_herm := isHermitian_smul_add_smul_one hA s η⁻¹
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg WithLp.ofLp h0)
  have hlt := hsc.2 (mem_univ x) (mem_univ 0) hx0
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hgap := quad_jensen_gap hM_herm (η⁻¹ • xₜ - s • b) (s * c)
    ((1 / (2 * η)) * ‖xₜ‖ ^ 2) ((TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) x 0
    (a₁ := (1 / 2 : ℝ)) (a₂ := (1 / 2 : ℝ)) (by norm_num)
  dsimp only at hgap
  rw [← quadSaddleReal_eq_quad h A b xₜ c hη x s, ← quadSaddleReal_eq_quad h A b xₜ c hη 0 s,
    ← quadSaddleReal_eq_quad h A b xₜ c hη ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • 0) s,
    sub_zero] at hgap
  rw [show v = x.ofLp from rfl, ← inner_toEuclideanLin_eq_dotProduct]
  linarith

/-- Uniform step-size bound (`∀ i, η * L * |λ_i| < 1`): for every `s ∈ Set.Icc (-L) L`,
`s • A + η⁻¹ • 1` is positive definite and `quadSaddleReal` is strictly convex in `x`. -/
theorem posDef_and_strictConvexOn_of_mem_Icc (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η L : ℝ} (hη : 0 < η)
    (hbound : ∀ i : Fin n, η * L * |hA.eigenvalues i| < 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    (s • A + η⁻¹ • 1).PosDef ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal h A b xₜ c η x s) := by
  have hp : (s • A + η⁻¹ • 1).PosDef := by
    rw [posDef_smul_add_inv_one_iff hA]; intro i
    have hprod_le : |η * s * hA.eigenvalues i| ≤ η * L * |hA.eigenvalues i| := by
      rw [abs_mul, abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hη.le)
        (abs_nonneg _)
    have hmul_pos : 0 < η * (s * hA.eigenvalues i + η⁻¹) := by
      have h1 : η * (s * hA.eigenvalues i + η⁻¹) = η * s * hA.eigenvalues i + 1 := by
        rw [mul_add, mul_inv_cancel₀ hη.ne']; ring
      linarith [neg_abs_le (η * s * hA.eigenvalues i), hbound i]
    exact pos_of_mul_pos_right hmul_pos hη.le
  exact ⟨hp, strictConvexOn_quadSaddleReal_of_posDef b xₜ c hη.ne' hp⟩

/-- Repaired step-size criterion for `L`-Lipschitz `h : ℝ → ℝ`: if `∀ i, η * L * |λ_i| < 1`
and `0 < η`, then for every `s` in the effective domain of `h*`, `s • A + η⁻¹ • 1` is positive
definite and `quadSaddleReal` is strictly convex in `x`. -/
theorem posDef_and_strictConvexOn_of_lipschitz_step_bound {h : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (hbound : ∀ i : Fin n, η * L * |hA.eigenvalues i| < 1) {s : ℝ}
    (hs : TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤) :
    (s • A + η⁻¹ • 1).PosDef ∧
      StrictConvexOn ℝ Set.univ
        (fun x ↦ quadSaddleReal (fun z ↦ (h z : EReal)) A b xₜ c η x s) :=
  posDef_and_strictConvexOn_of_mem_Icc (fun z ↦ (h z : EReal)) hA b xₜ c hη hbound
    (fenchelConjugate_dom_subset_Icc_of_lipschitz hlip hs)

/-- Nonnegative-eigenvalue criterion: if all eigenvalues of `A` are nonnegative and `0 ≤ s`
(in particular when `dom(h*) ⊆ Set.Icc 0 L`), then `s • A + η⁻¹ • 1` is positive definite and
`quadSaddleReal` is strictly convex in `x` for every `0 < η`. -/
theorem posDef_and_strictConvexOn_of_eigenvalues_nonneg (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : Fin n, 0 ≤ hA.eigenvalues i)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : 0 < η)
    {s : ℝ} (hs : 0 ≤ s) :
    (s • A + η⁻¹ • 1).PosDef ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal h A b xₜ c η x s) := by
  have hp : (s • A + η⁻¹ • 1).PosDef :=
    (posDef_smul_add_inv_one_iff hA η s).mpr fun i ↦
      add_pos_of_nonneg_of_pos (mul_nonneg hs (heig i)) (inv_pos.mpr hη)
  exact ⟨hp, strictConvexOn_quadSaddleReal_of_posDef b xₜ c hη.ne' hp⟩

/-- When `h` is closed, convex, and bounded from `-∞` and every `s ∈ dom(h*)` makes
`x ↦ quadSaddleReal h A b xₜ c η x s` convex, the epigraph of `quadProxObj` is convex. -/
theorem convex_epigraph_quadProxObj {h : ℝ → EReal}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (hh_bot : ∀ z, h z ≠ ⊥)
    {A : Matrix (Fin n) (Fin n) ℝ} {b xₜ : EuclideanSpace ℝ (Fin n)} {c η : ℝ}
    (hQ_conv : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤ →
      ConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal h A b xₜ c η x s)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      quadProxObj h A b xₜ c η p.1 ≤ (p.2 : EReal)} := by
  by_cases hh_top : ∀ z, h z = ⊤
  · have hempty : {p : EuclideanSpace ℝ (Fin n) × ℝ |
        quadProxObj h A b xₜ c η p.1 ≤ (p.2 : EReal)} = ∅ := by
      ext p; rw [mem_ofPred_eq, quadProxObj_apply, hh_top, EReal.top_add_coe]; simp
    rw [hempty]; exact convex_empty
  push Not at hh_top
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, ← biSup_quadSaddleReal_eq_quadProxObj hh_conv hh_lsc hh_bot hh_top A b xₜ c η,
    iSup₂_le_iff, EReal.coe_le_coe_iff] at hp hq ⊢
  intro s hs
  have hc := (hQ_conv s hs).2 (mem_univ p.1) (mem_univ q.1) ha₁ ha₂ hsum
  simp only [smul_eq_mul] at hc
  nlinarith [hp s hs, hq s hs]

end ConvexityCriteria

/-! ### Minimax characterization and existence of saddle points -/

section SaddleMinimax

/-- Repaired minimax and slice-optimality characterization of a saddle point `(xStar, sStar)` on
`X ×ˢ S`: `(xStar, sStar)` is a saddle point iff minimax equality holds with common value
`Q xStar sStar`, `xStar` minimizes `Q · sStar` on `X`, and `sStar` maximizes `Q xStar ·` on `S`. -/
theorem isSaddlePointOn_iff_minimax_and_slice_opt {E F β : Type*} [CompleteLinearOrder β]
    {X : Set E} {S : Set F} {Q : E → F → β} {xStar : E} {sStar : F}
    (hx : xStar ∈ X) (hs : sStar ∈ S) :
    IsSaddlePointOn X S Q xStar sStar ↔
      (⨅ x ∈ X, ⨆ s ∈ S, Q x s) = (⨆ s ∈ S, ⨅ x ∈ X, Q x s) ∧
        (⨅ x ∈ X, ⨆ s ∈ S, Q x s) = Q xStar sStar ∧
        IsMinOn (fun x ↦ Q x sStar) X xStar ∧
        IsMaxOn (fun s ↦ Q xStar s) S sStar := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hmin, hmax⟩ x hx' s hs' ↦
    (isMaxOn_iff.mp hmax s hs').trans (isMinOn_iff.mp hmin x hx')⟩
  obtain ⟨hv₁, hv₂⟩ := isSaddlePointOn_value hx hs h
  exact ⟨hv₁.trans hv₂.symm, hv₁, isMinOn_iff.mpr fun x hx' ↦ h x hx' sStar hs,
    isMaxOn_iff.mpr fun s hs' ↦ h xStar hx s hs'⟩

/-- Outer-problem minimax characterization of a saddle point `(xStar, sStar)` on `X ×ˢ S`:
`(xStar, sStar)` is a saddle point iff minimax equality holds, `xStar` minimizes
`x ↦ ⨆ s ∈ S, Q x s` on `X`, and `sStar` maximizes `s ↦ ⨅ x ∈ X, Q x s` on `S`. -/
theorem isSaddlePointOn_iff_minimax_and_outer_opt {E F β : Type*} [CompleteLinearOrder β]
    {X : Set E} {S : Set F} {Q : E → F → β} {xStar : E} {sStar : F}
    (hx : xStar ∈ X) (hs : sStar ∈ S) :
    IsSaddlePointOn X S Q xStar sStar ↔
      (⨅ x ∈ X, ⨆ s ∈ S, Q x s) = (⨆ s ∈ S, ⨅ x ∈ X, Q x s) ∧
        IsMinOn (fun x ↦ ⨆ s ∈ S, Q x s) X xStar ∧
        IsMaxOn (fun s ↦ ⨅ x ∈ X, Q x s) S sStar := by
  refine ⟨fun h ↦ ?_, fun ⟨heq, hmin, hmax⟩ ↦ ?_⟩
  · obtain ⟨hv₁, hv₂⟩ := isSaddlePointOn_value hx hs h
    obtain ⟨hsup, hinf⟩ := (isSaddlePointOn_iff hx hs).mp h
    refine ⟨hv₁.trans hv₂.symm, isMinOn_iff.mpr fun x hx' ↦ ?_, isMaxOn_iff.mpr fun s hs' ↦ ?_⟩
    · rw [hsup, ← hv₁]; exact iInf₂_le x hx'
    · rw [hinf, ← hv₂]; exact le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ X, Q x t) s hs'
  · rw [isSaddlePointOn_iff' hx hs]
    calc (⨆ s ∈ S, Q xStar s)
        ≤ ⨅ x ∈ X, ⨆ s ∈ S, Q x s := le_iInf₂ fun x hx' ↦ isMinOn_iff.mp hmin x hx'
      _ = ⨆ s ∈ S, ⨅ x ∈ X, Q x s := heq
      _ ≤ ⨅ x ∈ X, Q x sStar := iSup₂_le fun s hs' ↦ isMaxOn_iff.mp hmax s hs'

private lemma isCompact_sublevel_of_isCompact_sublevel {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hx₀ : g x₀ ≤ γ) (hcomp : IsCompact {x | g x ≤ γ}) (α : ℝ) :
    IsCompact {x | g x ≤ α} := by
  refine Metric.isCompact_of_isClosed_isBounded (hg_lsc.isClosed_preimage α) ?_
  rcases le_or_gt α γ with hαγ | hγα
  · exact hcomp.isBounded.subset fun x hx ↦ le_trans hx hαγ
  by_contra hunb
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hcomp.isBounded
  set R := max 1 (D + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_gt : ∀ y, g y ≤ γ → ‖y - x₀‖ < R := fun y hy ↦ by
    have hd : dist y x₀ ≤ D := hD hy hx₀
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt hd (lt_of_lt_of_le (lt_add_one D) (le_max_right _ _))
  have hseq : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
      g z ≤ α ∧ R * ((k : ℝ) + 1) ≤ ‖z - x₀‖ := fun k ↦ by
    by_contra! hlt
    refine hunb (Metric.isBounded_iff.mpr ⟨2 * (R * ((k : ℝ) + 1)), fun x hx y hy ↦ ?_⟩)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = ‖x - x₀‖ + ‖y - x₀‖ := by rw [dist_eq_norm, dist_comm, dist_eq_norm]
      _ ≤ 2 * (R * ((k : ℝ) + 1)) := by linarith [hlt x hx, hlt y hy]
  choose z hz_val hz_norm using hseq
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (‖z k - x₀‖)⁻¹ • (z k - x₀)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    have hpos : 0 < ‖z k - x₀‖ := lt_of_lt_of_le (by positivity) (hz_norm k)
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨d, hd_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_mem
  have hinv_lim : Tendsto (fun k ↦ R * (‖z (φ k) - x₀‖)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun k ↦ (le_mul_of_one_le_left (by positivity)
        (le_max_left 1 (D + 1))).trans (hz_norm (φ k)))
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)))
  have hval_lim : Tendsto (fun k ↦ γ + R * (‖z (φ k) - x₀‖)⁻¹ * (α - γ)) atTop (𝓝 γ) := by
    simpa using tendsto_const_nhds.add (hinv_lim.mul_const (α - γ))
  have hpt_lim : Tendsto (fun k ↦ x₀ + R • u (φ k)) atTop (𝓝 (x₀ + R • d)) :=
    tendsto_const_nhds.add (hφ_lim.const_smul R)
  have hle_k : ∀ k : ℕ, g (x₀ + R • u (φ k)) ≤ γ + R * (‖z (φ k) - x₀‖)⁻¹ * (α - γ) := fun k ↦ by
    have hgeR : R ≤ ‖z (φ k) - x₀‖ :=
      (le_mul_of_one_le_right hR_pos.le
        (by linarith [(Nat.cast_nonneg (φ k) : (0 : ℝ) ≤ φ k)])).trans (hz_norm (φ k))
    set θ := R * (‖z (φ k) - x₀‖)⁻¹
    have hθ_pos : 0 ≤ θ := mul_nonneg hR_pos.le (inv_nonneg.mpr (norm_nonneg _))
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ]; rw [← div_eq_mul_inv]
      exact (div_le_one (lt_of_lt_of_le hR_pos hgeR)).mpr hgeR
    have hcomb : (1 - θ) • x₀ + θ • z (φ k) = x₀ + R • u (φ k) := by
      dsimp only [u, θ]; rw [sub_smul, one_smul, smul_smul, smul_sub]; abel
    have hcvx := @hg_conv.2 x₀ (mem_univ x₀) (z (φ k)) (mem_univ (z (φ k))) (1 - θ) θ
      (sub_nonneg.mpr hθ_le) hθ_pos (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    nlinarith [hz_val (φ k)]
  have hlim_le : g (x₀ + R • d) ≤ γ := by
    by_contra! hgt
    obtain ⟨c', hc'γ, hc'g⟩ := exists_between hgt
    obtain ⟨k, hk1, hk2⟩ := ((hpt_lim.eventually ((hg_lsc.isOpen_preimage c').mem_nhds hc'g)).and
      (hval_lim.eventually (Iio_mem_nhds hc'γ))).exists
    linarith [hle_k k, mem_Ioi.mp hk1, mem_Iio.mp hk2]
  have hd1 : ‖d‖ = 1 := by simpa using hd_mem
  have hnorm_Rd : ‖(x₀ + R • d) - x₀‖ = R := by simp [norm_smul, Real.norm_of_nonneg hR_pos.le, hd1]
  exact (hR_gt (x₀ + R • d) hlim_le).ne hnorm_Rd

private lemma isMinOn_univ_of_isMinOn_closedBall {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) {x₀ xStar : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx_ball : xStar ∈ Metric.ball x₀ R) (hmin : IsMinOn g (Metric.closedBall x₀ R) xStar) :
    IsMinOn g Set.univ xStar := by
  rw [isMinOn_univ_iff]; intro x
  by_cases hxe : x = xStar
  · rw [hxe]
  have hnx : 0 < ‖x - xStar‖ := norm_sub_pos_iff.mpr hxe
  set δ := R - dist xStar x₀
  have hδ : 0 < δ := sub_pos.mpr (Metric.mem_ball.mp hx_ball)
  set t := min (1 / 2) (δ / (2 * ‖x - xStar‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z := (1 - t) • xStar + t • x
  have hz_mem : z ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall]
    have hdiff : z - xStar = t • (x - xStar) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have htn : t * ‖x - xStar‖ ≤ δ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (2 * ‖x - xStar‖))) hnx.le
      have hsimp : δ / (2 * ‖x - xStar‖) * ‖x - xStar‖ = δ / 2 := by field_simp [hnx.ne']
      linarith
    calc dist z x₀ ≤ dist z xStar + dist xStar x₀ := dist_triangle z xStar x₀
      _ = t * ‖x - xStar‖ + dist xStar x₀ := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ R := by dsimp only [δ] at htn; linarith
  have hle_z : g xStar ≤ g z := isMinOn_iff.mp hmin z hz_mem
  have hcvx := hg_conv.2 (mem_univ xStar) (mem_univ x) (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hcvx
  exact le_of_mul_le_mul_left (by linarith : t * g xStar ≤ t * g x) ht_pos

private lemma saddlePoint_nonempty_and_isCompact_normed {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ω : EuclideanSpace ℝ (Fin n) → F → ℝ} {S : Set F}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hω_x_conv : ∀ s ∈ S, ConvexOn ℝ Set.univ (fun x ↦ ω x s))
    (hω_x_lsc : ∀ s ∈ S, LowerSemicontinuous (fun x ↦ ω x s))
    (hω_s_conc : ∀ x, ConcaveOn ℝ S (fun s ↦ ω x s))
    (hω_s_usc : ∀ x, UpperSemicontinuousOn (fun s ↦ ω x s) S)
    (hsub : ∃ sBar ∈ S, ∃ γ : ℝ, ({x | ω x sBar ≤ γ}).Nonempty ∧
      IsCompact {x | ω x sBar ≤ γ}) :
    {p : EuclideanSpace ℝ (Fin n) × F |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2}.Nonempty ∧
    IsCompact {p : EuclideanSpace ℝ (Fin n) × F |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2} := by
  obtain ⟨sBar, hsBar, γ, ⟨x₀, hx₀⟩, hKγ⟩ := hsub
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (hω_s_usc x₀).exists_isMaxOn hS_ne hS_comp
  set M₀ := ω x₀ s₀
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ω x sBar ≤ M₀}
  have hK_comp : IsCompact K :=
    isCompact_sublevel_of_isCompact_sublevel (hω_x_conv sBar hsBar) (hω_x_lsc sBar hsBar) hx₀
      hKγ M₀
  have hx₀_K : x₀ ∈ K := isMaxOn_iff.mp hs₀_max sBar hsBar
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK_comp.isBounded
  set R := max 1 (C + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ball : K ⊆ Metric.ball x₀ R := fun x hx ↦
    Metric.mem_ball.mpr (lt_of_le_of_lt (hC hx hx₀_K)
      (lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)))
  let X_R := Metric.closedBall x₀ R
  have hx₀_R : x₀ ∈ X_R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨xStar, hxStar_R, sStar, hsStar_S, hsad_R⟩ :=
    Sion.exists_isSaddlePointOn ⟨x₀, hx₀_R⟩ (convex_closedBall x₀ R) (isCompact_closedBall x₀ R)
      (fun s hs ↦ (hω_x_lsc s hs).lowerSemicontinuousOn X_R)
      (fun s hs ↦ ((hω_x_conv s hs).subset (subset_univ X_R)
        (convex_closedBall x₀ R)).quasiconvexOn)
      hS_conv hS_ne hS_comp (fun x _ ↦ hω_s_usc x) (fun x _ ↦ (hω_s_conc x).quasiconcaveOn)
  have hxStar_K : xStar ∈ K :=
    (hsad_R x₀ hx₀_R sBar hsBar).trans (isMaxOn_iff.mp hs₀_max sStar hsStar_S)
  have hxStar_min : IsMinOn (fun x ↦ ω x sStar) Set.univ xStar :=
    isMinOn_univ_of_isMinOn_closedBall (hω_x_conv sStar hsStar_S) (hK_ball hxStar_K)
      (isMinOn_iff.mpr fun x hx ↦ hsad_R x hx sStar hsStar_S)
  have hsad_univ : IsSaddlePointOn Set.univ S ω xStar sStar := fun x _ s hs ↦
    (hsad_R xStar hxStar_R s hs).trans (isMinOn_univ_iff.mp hxStar_min x)
  set vStar := ω xStar sStar
  refine ⟨⟨(xStar, sStar), hsStar_S, hsad_univ⟩, ?_⟩
  have hΩ_eq : {p : EuclideanSpace ℝ (Fin n) × F |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2} =
      (K ×ˢ S) ∩ (⋂ s ∈ S, {p | ω p.1 s ≤ vStar}) ∩
      (⋂ x : EuclideanSpace ℝ (Fin n), {p | p.2 ∈ S ∧ vStar ≤ ω x p.2}) := by
    ext ⟨x', s'⟩
    simp only [mem_inter_iff, mem_prod, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨hs', hsad'⟩ ↦ ?_, ?_⟩
    · have hx'_K : x' ∈ K :=
        (hsad' x₀ (mem_univ x₀) sBar hsBar).trans (isMaxOn_iff.mp hs₀_max s' hs')
      have hv_upper : ω xStar s' ≤ vStar := hsad_univ xStar (mem_univ _) s' hs'
      have hv_lower : vStar ≤ ω x' sStar := hsad_univ x' (mem_univ _) sStar hsStar_S
      exact ⟨⟨⟨hx'_K, hs'⟩, fun s hs ↦ (hsad' xStar (mem_univ _) s hs).trans hv_upper⟩,
        fun x ↦ ⟨hs', hv_lower.trans (hsad' x (mem_univ _) sStar hsStar_S)⟩⟩
    · rintro ⟨⟨⟨_, hs'⟩, hle_v⟩, hge_v⟩
      exact ⟨hs', fun x _ s hs ↦ (hle_v s hs).trans (hge_v x).2⟩
  rw [hΩ_eq]
  refine (hK_comp.prod hS_comp).of_isClosed_subset ?_ (inter_subset_left.trans inter_subset_left)
  refine ((hK_comp.isClosed.prod hS_comp.isClosed).inter ?_).inter ?_
  · exact isClosed_biInter fun s hs ↦ ((hω_x_lsc s hs).isClosed_preimage vStar).preimage
      continuous_fst
  · refine isClosed_iInter fun x ↦ ?_
    obtain ⟨V, hV_cl, hV_eq⟩ := (upperSemicontinuousOn_iff_preimage_Ici.mp (hω_s_usc x)) vStar
    have hset : {s : F | s ∈ S ∧ vStar ≤ ω x s} = S ∩ V := hV_eq
    exact (hset ▸ (hS_comp.isClosed.inter hV_cl)).preimage continuous_snd

/-- Repaired saddle-point existence and compactness theorem on `EuclideanSpace ℝ (Fin n) ×ˢ S`:
if `S` is nonempty, convex, and compact, `ω` is closed and convex in `x` for each `s ∈ S` and
closed and concave in `s` on `S` for each `x`, and some sublevel set `{x | ω x sBar ≤ γ}`
(`sBar ∈ S`) is nonempty and compact, then the set of saddle points of `ω` on `Set.univ ×ˢ S`
is nonempty and compact. -/
theorem saddlePoint_nonempty_and_isCompact {n m : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hω_x_conv : ∀ s ∈ S, ConvexOn ℝ Set.univ (fun x ↦ ω x s))
    (hω_x_lsc : ∀ s ∈ S, LowerSemicontinuous (fun x ↦ ω x s))
    (hω_s_conc : ∀ x, ConcaveOn ℝ S (fun s ↦ ω x s))
    (hω_s_usc : ∀ x, UpperSemicontinuousOn (fun s ↦ ω x s) S)
    (hsub : ∃ sBar ∈ S, ∃ γ : ℝ, ({x | ω x sBar ≤ γ}).Nonempty ∧
      IsCompact {x | ω x sBar ≤ γ}) :
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2}.Nonempty ∧
    IsCompact {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2} :=
  saddlePoint_nonempty_and_isCompact_normed hS_ne hS_conv hS_comp hω_x_conv hω_x_lsc hω_s_conc
    hω_s_usc hsub

/-- Scalar dual specialization of `saddlePoint_nonempty_and_isCompact` for `S : Set ℝ`. -/
theorem saddlePoint_nonempty_and_isCompact_scalar {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {S : Set ℝ}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hS_comp : IsCompact S)
    (hω_x_conv : ∀ s ∈ S, ConvexOn ℝ Set.univ (fun x ↦ ω x s))
    (hω_x_lsc : ∀ s ∈ S, LowerSemicontinuous (fun x ↦ ω x s))
    (hω_s_conc : ∀ x, ConcaveOn ℝ S (fun s ↦ ω x s))
    (hω_s_usc : ∀ x, UpperSemicontinuousOn (fun s ↦ ω x s) S)
    (hsub : ∃ sBar ∈ S, ∃ γ : ℝ, ({x | ω x sBar ≤ γ}).Nonempty ∧
      IsCompact {x | ω x sBar ≤ γ}) :
    {p : EuclideanSpace ℝ (Fin n) × ℝ |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2}.Nonempty ∧
    IsCompact {p : EuclideanSpace ℝ (Fin n) × ℝ |
      p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2} :=
  saddlePoint_nonempty_and_isCompact_normed hS_ne hS_conv hS_comp hω_x_conv hω_x_lsc hω_s_conc
    hω_s_usc hsub

end SaddleMinimax

/-! ### Closed-form primal recovery, univariate dual objective, and matrix-inverse derivative -/

section DualAndDerivative

variable {n : ℕ}

/-- Closed-form inner primal minimizer `(s • A + η⁻¹ • 1)⁻¹ (η⁻¹ • xₜ - s • b)`. -/
def quadPrimalSol (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n))
    (η s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b)

/-- Unapplied defining formula for `quadPrimalSol`. -/
theorem quadPrimalSol_def (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n))
    (η : ℝ) :
    quadPrimalSol A b xₜ η = fun s ↦ (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b) := (rfl)

/-- Pointwise evaluation formula for `quadPrimalSol`. -/
@[simp] theorem quadPrimalSol_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (η s : ℝ) :
    quadPrimalSol A b xₜ η s = (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b) := (rfl)

/-- Univariate real dual objective `q(s) = inf_x quadSaddleReal h A b xₜ c η x s`. -/
def quadDualReal (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η s : ℝ) : ℝ :=
  -(1 / 2) * ⟪η⁻¹ • xₜ - s • b, (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b)⟫ +
    s * c - (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal + (1 / (2 * η)) * ‖xₜ‖ ^ 2

/-- Unapplied defining formula for `quadDualReal`. -/
theorem quadDualReal_def (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) :
    quadDualReal h A b xₜ c η = fun s ↦
      -(1 / 2) * ⟪η⁻¹ • xₜ - s • b, (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b)⟫ +
        s * c - (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal + (1 / (2 * η)) * ‖xₜ‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation formula for `quadDualReal`. -/
@[simp] theorem quadDualReal_apply (h : ℝ → EReal) (A : Matrix (Fin n) (Fin n) ℝ)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η s : ℝ) :
    quadDualReal h A b xₜ c η s =
      -(1 / 2) * ⟪η⁻¹ • xₜ - s • b, (s • A + η⁻¹ • 1)⁻¹.toEuclideanLin (η⁻¹ • xₜ - s • b)⟫ +
        s * c - (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal + (1 / (2 * η)) * ‖xₜ‖ ^ 2 :=
  (rfl)

private lemma toEuclideanLin_mul_apply (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Completing the square for `quadSaddleReal` around `quadPrimalSol` when `s • A + η⁻¹ • 1` is
symmetric and invertible. -/
theorem quadSaddleReal_eq_quadDualReal_add_quad (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hM_herm : (s • A + η⁻¹ • 1).IsHermitian)
    (hinv : IsUnit (s • A + η⁻¹ • 1)) (x : EuclideanSpace ℝ (Fin n)) :
    quadSaddleReal h A b xₜ c η x s =
      quadDualReal h A b xₜ c η s +
        (1 / 2) * ⟪x - quadPrimalSol A b xₜ η s,
          (s • A + η⁻¹ • 1).toEuclideanLin (x - quadPrimalSol A b xₜ η s)⟫ := by
  set M := s • A + η⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
  set g := η⁻¹ • xₜ - s • b
  set xStar := M⁻¹.toEuclideanLin g
  have hMx : M.toEuclideanLin xStar = g := by
    dsimp only [xStar]
    have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hinv
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M hdetM,
      toEuclideanLin_one_apply]
  have hsym₁ : ⟪xStar, M.toEuclideanLin x⟫ = ⟪g, x⟫ := by
    rw [inner_toEuclideanLin_symm hM_herm xStar x, hMx]
  have hsym₂ : ⟪x, M.toEuclideanLin xStar⟫ = ⟪g, x⟫ := by rw [hMx, real_inner_comm]
  have hsym₃ : ⟪xStar, M.toEuclideanLin xStar⟫ = ⟪g, xStar⟫ := by rw [hMx, real_inner_comm]
  rw [quadSaddleReal_eq_quad h A b xₜ c hη x s, quadDualReal_apply, quadPrimalSol_apply]
  change (1 / 2) * ⟪x, M.toEuclideanLin x⟫ - ⟪g, x⟫ + s * c + (1 / (2 * η)) * ‖xₜ‖ ^ 2 -
      (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal =
    -(1 / 2) * ⟪g, xStar⟫ + s * c - (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal +
      (1 / (2 * η)) * ‖xₜ‖ ^ 2 + (1 / 2) * ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫
  simp only [map_sub, inner_sub_left, inner_sub_right, hsym₁, hsym₂, hsym₃]; ring

/-- Evaluating `quadSaddleReal` at `quadPrimalSol` yields `quadDualReal`. -/
theorem quadSaddleReal_quadPrimalSol (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hM_herm : (s • A + η⁻¹ • 1).IsHermitian)
    (hinv : IsUnit (s • A + η⁻¹ • 1)) :
    quadSaddleReal h A b xₜ c η (quadPrimalSol A b xₜ η s) s =
      quadDualReal h A b xₜ c η s := by
  rw [quadSaddleReal_eq_quadDualReal_add_quad h b xₜ c hη hM_herm hinv]; simp

/-- When `s • A + η⁻¹ • 1` is positive definite and `η ≠ 0`, `quadPrimalSol A b xₜ η s` is the
unique global minimizer of `x ↦ quadSaddleReal h A b xₜ c η x s`. -/
theorem isMinOn_quadSaddleReal_iff (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hpos : (s • A + η⁻¹ • 1).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun z ↦ quadSaddleReal h A b xₜ c η z s) Set.univ x ↔
      x = quadPrimalSol A b xₜ η s := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hxe z ↦ ?_⟩
  · have hle := hx (quadPrimalSol A b xₜ η s)
    rw [quadSaddleReal_quadPrimalSol h b xₜ c hη hpos.isHermitian hpos.isUnit,
      quadSaddleReal_eq_quadDualReal_add_quad h b xₜ c hη hpos.isHermitian hpos.isUnit x] at hle
    have hne' : (x - quadPrimalSol A b xₜ η s).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hd : 0 < ⟪x - quadPrimalSol A b xₜ η s,
        (s • A + η⁻¹ • 1).toEuclideanLin (x - quadPrimalSol A b xₜ η s)⟫ := by
      rw [inner_toEuclideanLin_eq_dotProduct]; exact hpos.dotProduct_mulVec_pos hne'
    linarith
  · rw [hxe, quadSaddleReal_quadPrimalSol h b xₜ c hη hpos.isHermitian hpos.isUnit,
      quadSaddleReal_eq_quadDualReal_add_quad h b xₜ c hη hpos.isHermitian hpos.isUnit z]
    have hd : 0 ≤ ⟪z - quadPrimalSol A b xₜ η s,
        (s • A + η⁻¹ • 1).toEuclideanLin (z - quadPrimalSol A b xₜ η s)⟫ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact hpos.posSemidef.dotProduct_mulVec_nonneg _
    linarith

/-- Existence and uniqueness of the primal minimizer `quadPrimalSol A b xₜ η s`. -/
theorem existsUnique_isMinOn_quadSaddleReal (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hpos : (s • A + η⁻¹ • 1).PosDef) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun z ↦ quadSaddleReal h A b xₜ c η z s) Set.univ xStar :=
  ⟨quadPrimalSol A b xₜ η s, (isMinOn_quadSaddleReal_iff h b xₜ c hη hpos _).mpr rfl,
    fun x hx ↦ (isMinOn_quadSaddleReal_iff h b xₜ c hη hpos x).mp hx⟩

/-- Infimum of `quadSaddleReal` over `x` equals `quadDualReal` when `s • A + η⁻¹ • 1` is positive
definite. -/
theorem iInf_quadSaddleReal_eq_quadDualReal (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hpos : (s • A + η⁻¹ • 1).PosDef) :
    (⨅ x : EuclideanSpace ℝ (Fin n), quadSaddleReal h A b xₜ c η x s) =
      quadDualReal h A b xₜ c η s := by
  have hmin := (isMinOn_quadSaddleReal_iff h b xₜ c hη hpos (quadPrimalSol A b xₜ η s)).mpr rfl
  have hval := quadSaddleReal_quadPrimalSol h b xₜ c hη hpos.isHermitian hpos.isUnit
  exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun x ↦ hval ▸ isMinOn_univ_iff.mp hmin x)
    (fun r hr ↦ ⟨quadPrimalSol A b xₜ η s, hval.symm ▸ hr⟩)

/-- Every sublevel set `{x | quadSaddleReal h A b xₜ c η x s ≤ γ}` is compact (an ellipsoid) when
`s • A + η⁻¹ • 1` is positive definite and `η ≠ 0`. -/
theorem isCompact_sublevel_quadSaddleReal (h : ℝ → EReal)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0) {s : ℝ} (hpos : (s • A + η⁻¹ • 1).PosDef) (γ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | quadSaddleReal h A b xₜ c η x s ≤ γ} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      quadSaddleReal h A b xₜ c η x s) := by
    simp only [quadSaddleReal_apply, quadForm_apply]
    fun_prop
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Metric.isBounded_iff.mpr ⟨0, fun x _ y _ ↦ by rw [Subsingleton.elim x y, dist_self]⟩
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let hM := hpos.isHermitian
  have hev_pos : ∀ i : Fin n, 0 < hM.eigenvalues i := hM.posDef_iff_eigenvalues_pos.mp hpos
  set lam₀ := Finset.univ.inf' hne_fin hM.eigenvalues
  have hlam₀_pos : 0 < lam₀ := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hev_pos i
  set xStar := quadPrimalSol A b xₜ η s
  set q₀ := quadDualReal h A b xₜ c η s
  set B := Real.sqrt (max 0 (2 * (γ - q₀) / lam₀))
  refine Metric.isBounded_iff.mpr ⟨2 * B, fun x hx y hy ↦ ?_⟩
  have hbound (w : EuclideanSpace ℝ (Fin n))
      (hw : quadSaddleReal h A b xₜ c η w s ≤ γ) : ‖w - xStar‖ ≤ B := by
    rw [quadSaddleReal_eq_quadDualReal_add_quad h b xₜ c hη hM hpos.isUnit w] at hw
    have hexp := spectral_quad_expansion hM 1 0 (w - xStar)
    simp only [one_smul, zero_smul, add_zero, one_mul] at hexp
    have hcoerc : lam₀ * ‖w - xStar‖ ^ 2 ≤
        ⟪w - xStar, (s • A + η⁻¹ • 1).toEuclideanLin (w - xStar)⟫ := by
      rw [hexp, ← hM.eigenvectorBasis.sum_sq_inner_right (w - xStar), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    have hsq : ‖w - xStar‖ ^ 2 ≤ max 0 (2 * (γ - q₀) / lam₀) :=
      le_trans ((le_div_iff₀' hlam₀_pos).mpr (by linarith)) (le_max_right _ _)
    exact Real.le_sqrt_of_sq_le hsq
  calc dist x y ≤ dist x xStar + dist xStar y := dist_triangle x xStar y
    _ = ‖x - xStar‖ + ‖y - xStar‖ := by rw [dist_eq_norm, dist_comm, dist_eq_norm]
    _ ≤ 2 * B := by linarith [hbound x hx, hbound y hy]

private lemma lipschitz_continuous {h : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|) : Continuous h := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg (h 1 - h 0)).trans (hlip 1 0)
  rw [Metric.continuous_iff]; intro z ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun w hw ↦ ?_⟩
  rw [Real.dist_eq] at hw ⊢
  calc |h w - h z| ≤ L * |w - z| := hlip w z
    _ ≤ (L + 1) * |w - z| := by nlinarith [abs_nonneg (w - z)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma upperSemicontinuous_quadSaddle_snd {h : ℝ → EReal} (hh_proper : ∃ z₀, h z₀ ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UpperSemicontinuous (fun s ↦ quadSaddle h A b xₜ c η x s) := by
  obtain ⟨z₀, hz₀⟩ := hh_proper
  let α : ℝ → ℝ := fun s ↦ s * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2
  have hα_cont : Continuous α := (continuous_id.mul continuous_const).add continuous_const
  have hlsc_conj := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h
  intro s t hst
  dsimp only at hst
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · refine Filter.Eventually.of_forall fun s' ↦ lt_top_iff_ne_top.mpr ?_
    dsimp only
    rw [quadSaddle_apply, sub_eq_add_neg]
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      (fun hneg ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s'
        (EReal.neg_eq_top_iff.mp hneg))
  have hs_bot : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · exact absurd hst not_lt_bot
  rw [← EReal.coe_toReal ht_top ht_bot] at hst ⊢
  have hgt : ((α s - t.toReal : ℝ) : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h s := by
    by_contra! hle
    have htop' : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    rw [quadSaddle_eq_coe_quadSaddleReal htop' hs_bot, EReal.coe_lt_coe_iff,
      quadSaddleReal_apply] at hst
    rw [← EReal.coe_toReal htop' hs_bot, EReal.coe_le_coe_iff] at hle
    dsimp only [α] at hle; linarith
  obtain ⟨r', hr', hrf⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  rw [EReal.coe_lt_coe_iff] at hr'
  filter_upwards [hlsc_conj s r' hrf,
    hα_cont.continuousAt.eventually (Iio_mem_nhds (show α s < r' + t.toReal by linarith))]
    with s' hs'₁ hs'₂
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ ℝ) h s') ⊤ with hs'_top | hs'_top
  · simp [quadSaddle_apply, hs'_top]
  have hs'_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ s'
  rw [quadSaddle_eq_coe_quadSaddleReal hs'_top hs'_bot, EReal.coe_lt_coe_iff, quadSaddleReal_apply]
  rw [← EReal.coe_toReal hs'_top hs'_bot, gt_iff_lt, EReal.coe_lt_coe_iff] at hs'₁
  linarith [mem_Iio.mp hs'₂]

/-- Existence of a saddle point of `quadSaddleReal` on `Set.univ ×ˢ dom(h*)` for any convex
`L`-Lipschitz `h : ℝ → ℝ` whenever `s • A + η⁻¹ • 1` is positive definite across `dom(h*)`
(covering both compact and non-compact conjugate domains). -/
theorem exists_saddlePoint_quadSaddleReal {h : ℝ → ℝ} {L : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : 0 < η)
    (hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤ →
      (s • A + η⁻¹ • 1).PosDef) :
    let hE : ℝ → EReal := fun z ↦ (h z : EReal)
    let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤}
    ∃ xStar : EuclideanSpace ℝ (Fin n), ∃ sStar ∈ S,
      IsSaddlePointOn Set.univ S (quadSaddleReal hE A b xₜ c η) xStar sStar := by
  intro hE S
  have hL : 0 ≤ L := by simpa using (abs_nonneg (h 1 - h 0)).trans (hlip 1 0)
  have hh_epi : Convex ℝ {p : ℝ × ℝ | hE p.1 ≤ (p.2 : EReal)} := by
    convert hh_conv.convex_epigraph using 1; ext p; simp [hE, EReal.coe_le_coe_iff]
  have hh_lsc : LowerSemicontinuous hE :=
    (EReal.continuous_coe_iff.mpr (lipschitz_continuous hlip)).lowerSemicontinuous
  have hh_bot : ∀ z, hE z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (h z)
  have hh0_top : hE 0 ≠ ⊤ := EReal.coe_ne_top (h 0)
  have hhE_bot : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊥ := fun s ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hh0_top s
  have hS_sub : S ⊆ Set.Icc (-L) L := fenchelConjugate_dom_subset_Icc_of_lipschitz hlip
  have hS_ne : S.Nonempty := by
    by_contra hS_emp
    rw [Set.not_nonempty_iff_eq_empty] at hS_emp
    have hall_top : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) hE s = ⊤ := fun s ↦ by
      by_contra hne; exact Set.notMem_empty s (hS_emp ▸ hne)
    have hrep := iSup_quadSaddle_eq_quadProxObj hh_epi hh_lsc hh_bot A b xₜ c η xₜ
    simp [quadSaddle_apply, hall_top, quadProxObj_apply, hE] at hrep
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let x₀ : EuclideanSpace ℝ (Fin n) := xₜ
  set M₀ := h (quadForm A b c x₀)
  have hsup_x₀ : (⨆ s : ℝ, quadSaddle hE A b xₜ c η x₀ s) = (M₀ : EReal) := by
    rw [iSup_quadSaddle_eq_quadProxObj hh_epi hh_lsc hh_bot A b xₜ c η x₀]
    simp [quadProxObj_apply, hE, x₀, M₀]
  let K := {x : EuclideanSpace ℝ (Fin n) | quadSaddleReal hE A b xₜ c η x s₀ ≤ M₀}
  have hK_comp : IsCompact K :=
    isCompact_sublevel_quadSaddleReal hE b xₜ c hη.ne' (hpos s₀ hs₀) M₀
  have hx₀_K : x₀ ∈ K := by
    have hle : quadSaddle hE A b xₜ c η x₀ s₀ ≤ (M₀ : EReal) :=
      hsup_x₀ ▸ le_iSup (quadSaddle hE A b xₜ c η x₀) s₀
    rwa [quadSaddle_eq_coe_quadSaddleReal hs₀ (hhE_bot s₀), EReal.coe_le_coe_iff] at hle
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK_comp.isBounded
  set R := max 1 (C + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ball : K ⊆ Metric.ball x₀ R := fun x hx ↦
    Metric.mem_ball.mpr (lt_of_le_of_lt (hC hx hx₀_K)
      (lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)))
  let X_R := Metric.closedBall x₀ R
  let Y := Set.Icc (-L) L
  have hx₀_R : x₀ ∈ X_R := Metric.mem_closedBall_self hR_pos.le
  have hy₀_Y : (0 : ℝ) ∈ Y := ⟨by linarith, hL⟩
  have hQx_lsc : ∀ s ∈ Y, LowerSemicontinuousOn (fun x ↦ quadSaddle hE A b xₜ c η x s) X_R := by
    intro s _
    by_cases hs : s ∈ S
    · have hc : Continuous (fun x ↦ quadSaddleReal hE A b xₜ c η x s) := by
        simp only [quadSaddleReal_apply, quadForm_apply]; fun_prop
      have heq : (fun x ↦ quadSaddle hE A b xₜ c η x s) =
          fun x ↦ (quadSaddleReal hE A b xₜ c η x s : EReal) :=
        funext fun x ↦ quadSaddle_eq_coe_quadSaddleReal hs (hhE_bot s) A b xₜ c η x
      rw [heq]; exact (EReal.continuous_coe_iff.mpr hc).lowerSemicontinuous.lowerSemicontinuousOn _
    · have htop : TauCeti.fenchelConjugate (innerₗ ℝ) hE s = ⊤ := not_not.mp hs
      have heq : (fun x ↦ quadSaddle hE A b xₜ c η x s) = fun _ ↦ (⊥ : EReal) := by
        ext x; simp [quadSaddle_apply, htop]
      rw [heq]; exact continuousOn_const.lowerSemicontinuousOn
  have hQx_qcvx : ∀ s ∈ Y, QuasiconvexOn ℝ X_R (fun x ↦ quadSaddle hE A b xₜ c η x s) := by
    intro s _
    by_cases hs : s ∈ S
    · have hcvx := ((strictConvexOn_quadSaddleReal_of_posDef (h := hE) b xₜ c hη.ne'
        (hpos s hs)).convexOn.subset (subset_univ X_R) (convex_closedBall x₀ R)).quasiconvexOn
      have heq : (fun x ↦ quadSaddle hE A b xₜ c η x s) =
          EReal.orderEmbedding ∘ fun x ↦ quadSaddleReal hE A b xₜ c η x s :=
        funext fun x ↦ quadSaddle_eq_coe_quadSaddleReal hs (hhE_bot s) A b xₜ c η x
      rw [heq]; exact hcvx.monotone_comp EReal.orderEmbedding.monotone
    · have htop : TauCeti.fenchelConjugate (innerₗ ℝ) hE s = ⊤ := not_not.mp hs
      intro t x₁ ⟨hx₁R, _⟩ x₂ ⟨hx₂R, _⟩ a₁ a₂ ha₁ ha₂ hsum
      refine ⟨convex_closedBall x₀ R hx₁R hx₂R ha₁ ha₂ hsum, ?_⟩
      simp [quadSaddle_apply, htop]
  have hQs_qcnc : ∀ x ∈ X_R, QuasiconcaveOn ℝ Y (fun s ↦ quadSaddle hE A b xₜ c η x s) := by
    intro x _ t
    induction t using EReal.rec with
    | bot =>
      intro s₁ ⟨hs₁Y, _⟩ s₂ ⟨hs₂Y, _⟩ a₁ a₂ ha₁ ha₂ hsum
      exact ⟨convex_Icc (-L) L hs₁Y hs₂Y ha₁ ha₂ hsum, bot_le⟩
    | top =>
      have hempty : {s : ℝ | s ∈ Y ∧ (⊤ : EReal) ≤ quadSaddle hE A b xₜ c η x s} = ∅ := by
        ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, top_le_iff]
        intro _; rw [quadSaddle_apply, sub_eq_add_neg]
        exact EReal.add_ne_top (EReal.coe_ne_top _)
          (fun hneg ↦ hhE_bot s (EReal.neg_eq_top_iff.mp hneg))
      rw [hempty]; exact convex_empty
    | coe r =>
      intro s₁ ⟨hs₁Y, hs₁⟩ s₂ ⟨hs₂Y, hs₂⟩ a₁ a₂ ha₁ ha₂ hsum
      refine ⟨(convex_Icc (-L) L) hs₁Y hs₂Y ha₁ ha₂ hsum, ?_⟩
      dsimp only at hs₁ hs₂ ⊢
      have hmemS (s : ℝ) (hr_le : (r : EReal) ≤ quadSaddle hE A b xₜ c η x s) : s ∈ S := by
        intro htop; simp [quadSaddle_apply, htop] at hr_le
      have hs₁S := hmemS s₁ hs₁; have hs₂S := hmemS s₂ hs₂
      have hs₁₂S : a₁ • s₁ + a₂ • s₂ ∈ S :=
        (concaveOn_quadSaddleReal_snd ⟨0, hh0_top⟩ A b xₜ c η x).1
          hs₁S hs₂S ha₁ ha₂ hsum
      rw [quadSaddle_eq_coe_quadSaddleReal hs₁S (hhE_bot s₁), EReal.coe_le_coe_iff] at hs₁
      rw [quadSaddle_eq_coe_quadSaddleReal hs₂S (hhE_bot s₂), EReal.coe_le_coe_iff] at hs₂
      rw [quadSaddle_eq_coe_quadSaddleReal hs₁₂S (hhE_bot _), EReal.coe_le_coe_iff]
      have hc := (concaveOn_quadSaddleReal_snd ⟨0, hh0_top⟩ A b xₜ c η x).2
        hs₁S hs₂S ha₁ ha₂ hsum
      simp only [smul_eq_mul] at hc ⊢
      have hr_comb : a₁ * r + a₂ * r = r := by linear_combination r * hsum
      linarith [mul_le_mul_of_nonneg_left hs₁ ha₁, mul_le_mul_of_nonneg_left hs₂ ha₂]
  obtain ⟨xStar, hxStar_R, sStar, hsStar_Y, hsad_R⟩ :=
    Sion.exists_saddlePointOn' ⟨x₀, hx₀_R⟩ (convex_closedBall x₀ R) (isCompact_closedBall x₀ R)
      hQx_lsc hQx_qcvx (convex_Icc (-L) L) ⟨0, hy₀_Y⟩ isCompact_Icc
      (fun x _ ↦ (upperSemicontinuous_quadSaddle_snd ⟨0, hh0_top⟩ A b xₜ c η
        x).upperSemicontinuousOn Y) hQs_qcnc
  have hsStar_S : sStar ∈ S := by
    intro htop
    have hle := hsad_R xStar hxStar_R s₀ (hS_sub hs₀)
    rw [quadSaddle_eq_coe_quadSaddleReal hs₀ (hhE_bot s₀)] at hle
    have hbot : quadSaddle hE A b xₜ c η xStar sStar = ⊥ := by
      rw [quadSaddle_apply, htop]; simp
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot _ hle
  have hxStar_K : xStar ∈ K := by
    have hle := (hsad_R x₀ hx₀_R s₀ (hS_sub hs₀)).trans
      (hsup_x₀ ▸ le_iSup (quadSaddle hE A b xₜ c η x₀) sStar)
    rwa [quadSaddle_eq_coe_quadSaddleReal hs₀ (hhE_bot s₀), EReal.coe_le_coe_iff] at hle
  have hxStar_min : IsMinOn (fun x ↦ quadSaddleReal hE A b xₜ c η x sStar) Set.univ xStar :=
    isMinOn_univ_of_isMinOn_closedBall
      (strictConvexOn_quadSaddleReal_of_posDef b xₜ c hη.ne' (hpos sStar hsStar_S)).convexOn
      (hK_ball hxStar_K) (isMinOn_iff.mpr fun x hx ↦ by
        have hle := hsad_R x hx sStar hsStar_Y
        rwa [quadSaddle_eq_coe_quadSaddleReal hsStar_S (hhE_bot sStar),
          quadSaddle_eq_coe_quadSaddleReal hsStar_S (hhE_bot sStar),
          EReal.coe_le_coe_iff] at hle)
  refine ⟨xStar, sStar, hsStar_S, fun x _ s hs ↦ ?_⟩
  have h1 := hsad_R xStar hxStar_R s (hS_sub hs)
  rw [quadSaddle_eq_coe_quadSaddleReal hs (hhE_bot s),
    quadSaddle_eq_coe_quadSaddleReal hsStar_S (hhE_bot sStar),
    EReal.coe_le_coe_iff] at h1
  exact h1.trans (isMinOn_univ_iff.mp hxStar_min x)

/-- The univariate dual objective `quadDualReal` is concave on `dom(h*)` whenever
`s • A + η⁻¹ • 1` is positive definite across `dom(h*)`. -/
theorem concaveOn_quadDualReal {h : ℝ → EReal} (hh_proper : ∃ z₀, h z₀ ≠ ⊤)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : η ≠ 0)
    (hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤ → (s • A + η⁻¹ • 1).PosDef) :
    ConcaveOn ℝ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
      (quadDualReal h A b xₜ c η) := by
  let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
  have hc_snd := fun x ↦ concaveOn_quadSaddleReal_snd hh_proper A b xₜ c η x
  refine ⟨(hc_snd 0).1, fun s₁ hs₁ s₂ hs₂ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hs₁₂ : a₁ • s₁ + a₂ • s₂ ∈ S := (hc_snd 0).1 hs₁ hs₂ ha₁ ha₂ hsum
  let x := quadPrimalSol A b xₜ η (a₁ • s₁ + a₂ • s₂)
  have hmin₁ := isMinOn_univ_iff.mp
    ((isMinOn_quadSaddleReal_iff h b xₜ c hη (hpos s₁ hs₁) _).mpr rfl) x
  have hmin₂ := isMinOn_univ_iff.mp
    ((isMinOn_quadSaddleReal_iff h b xₜ c hη (hpos s₂ hs₂) _).mpr rfl) x
  rw [quadSaddleReal_quadPrimalSol h b xₜ c hη (hpos s₁ hs₁).isHermitian (hpos s₁ hs₁).isUnit]
    at hmin₁
  rw [quadSaddleReal_quadPrimalSol h b xₜ c hη (hpos s₂ hs₂).isHermitian (hpos s₂ hs₂).isUnit]
    at hmin₂
  have hc := (hc_snd x).2 hs₁ hs₂ ha₁ ha₂ hsum
  dsimp only [x] at hmin₁ hmin₂ hc
  rw [quadSaddleReal_quadPrimalSol h b xₜ c hη (hpos _ hs₁₂).isHermitian (hpos _ hs₁₂).isUnit]
    at hc
  simp only [smul_eq_mul] at hmin₁ hmin₂ hc ⊢
  nlinarith

/-- Attainment of the maximum of `quadDualReal` on `dom(h*)` and exact primal recovery: for
every maximizer `sStar` of `quadDualReal` on `dom(h*)`, `quadPrimalSol A b xₜ η sStar` is a
saddle point with `sStar` and is the unique global minimizer of the proximal objective
`x ↦ h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2`. -/
theorem quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal {h : ℝ → ℝ} {L : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {η : ℝ} (hη : 0 < η)
    (hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤ →
      (s • A + η⁻¹ • 1).PosDef) :
    let hE : ℝ → EReal := fun z ↦ (h z : EReal)
    let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤}
    (∃ sStar ∈ S, IsMaxOn (quadDualReal hE A b xₜ c η) S sStar) ∧
      ∀ sStar ∈ S, IsMaxOn (quadDualReal hE A b xₜ c η) S sStar →
        IsSaddlePointOn Set.univ S (quadSaddleReal hE A b xₜ c η)
          (quadPrimalSol A b xₜ η sStar) sStar ∧
        IsMinOn (fun x ↦ h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ (quadPrimalSol A b xₜ η sStar) ∧
        (∀ y, IsMinOn (fun x ↦ h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ y → y = quadPrimalSol A b xₜ η sStar) ∧
        h (quadForm A b c (quadPrimalSol A b xₜ η sStar)) +
          (1 / (2 * η)) * ‖quadPrimalSol A b xₜ η sStar - xₜ‖ ^ 2 =
            quadDualReal hE A b xₜ c η sStar := by
  intro hE S
  have hh_epi : Convex ℝ {p : ℝ × ℝ | hE p.1 ≤ (p.2 : EReal)} := by
    convert hh_conv.convex_epigraph using 1; ext p; simp [hE, EReal.coe_le_coe_iff]
  have hh_lsc : LowerSemicontinuous hE :=
    (EReal.continuous_coe_iff.mpr (lipschitz_continuous hlip)).lowerSemicontinuous
  have hh_bot : ∀ z, hE z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (h z)
  obtain ⟨x₀, s₀, hs₀, hsad₀⟩ := exists_saddlePoint_quadSaddleReal hh_conv hlip b xₜ c hη hpos
  let Q : EuclideanSpace ℝ (Fin n) → ℝ → EReal :=
    fun x s ↦ (quadSaddleReal hE A b xₜ c η x s : EReal)
  have hQ_sup (x : EuclideanSpace ℝ (Fin n)) :
      (⨆ s ∈ S, Q x s) = ((h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := by
    rw [biSup_quadSaddleReal_eq_quadProxObj hh_epi hh_lsc hh_bot ⟨0, EReal.coe_ne_top (h 0)⟩
      A b xₜ c η x, quadProxObj_apply, EReal.coe_add]
  have hQ_inf {s : ℝ} (hs : s ∈ S) :
      (⨅ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), Q x s) =
        (quadDualReal hE A b xₜ c η s : EReal) := by
    refine le_antisymm ?_ (le_iInf₂ fun x _ ↦ EReal.coe_le_coe_iff.mpr ?_)
    · refine (iInf₂_le (quadPrimalSol A b xₜ η s) (mem_univ _)).trans_eq ?_
      simp only [Q, quadSaddleReal_quadPrimalSol hE b xₜ c hη.ne' (hpos s hs).isHermitian
        (hpos s hs).isUnit]
    · have hmin := isMinOn_univ_iff.mp ((isMinOn_quadSaddleReal_iff hE b xₜ c hη.ne' (hpos s hs)
        (quadPrimalSol A b xₜ η s)).mpr rfl) x
      rwa [quadSaddleReal_quadPrimalSol hE b xₜ c hη.ne' (hpos s hs).isHermitian
        (hpos s hs).isUnit] at hmin
  have hsad₀_E : IsSaddlePointOn Set.univ S Q x₀ s₀ :=
    fun x hx s hs ↦ EReal.coe_le_coe_iff.mpr (hsad₀ x hx s hs)
  obtain ⟨hminmax, hx₀_min, hs₀_max⟩ :=
    (isSaddlePointOn_iff_minimax_and_outer_opt (mem_univ x₀) hs₀).mp hsad₀_E
  have hs₀_max_real : IsMaxOn (quadDualReal hE A b xₜ c η) S s₀ :=
    isMaxOn_iff.mpr fun s hs ↦ EReal.coe_le_coe_iff.mp <| by
      rw [← hQ_inf hs, ← hQ_inf hs₀]; exact isMaxOn_iff.mp hs₀_max s hs
  refine ⟨⟨s₀, hs₀, hs₀_max_real⟩, fun sStar hsStar hsStar_max ↦ ?_⟩
  have hsStar_max_E : IsMaxOn (fun s ↦ ⨅ x ∈ Set.univ, Q x s) S sStar :=
    isMaxOn_iff.mpr fun s hs ↦ by
      rw [hQ_inf hs, hQ_inf hsStar, EReal.coe_le_coe_iff]
      exact isMaxOn_iff.mp hsStar_max s hs
  have hsad_x₀ : IsSaddlePointOn Set.univ S Q x₀ sStar :=
    (isSaddlePointOn_iff_minimax_and_outer_opt (mem_univ x₀) hsStar).mpr
      ⟨hminmax, hx₀_min, hsStar_max_E⟩
  have hx₀_slice : IsMinOn (fun x ↦ quadSaddleReal hE A b xₜ c η x sStar) Set.univ x₀ :=
    isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp
      (isMinOn_iff.mp ((isSaddlePointOn_iff_minimax_and_slice_opt (mem_univ x₀) hsStar).mp
        hsad_x₀).2.2.1 x hx)
  have hx₀_eq : x₀ = quadPrimalSol A b xₜ η sStar :=
    (isMinOn_quadSaddleReal_iff hE b xₜ c hη.ne' (hpos sStar hsStar) x₀).mp hx₀_slice
  subst hx₀_eq
  have hsad_real : IsSaddlePointOn Set.univ S (quadSaddleReal hE A b xₜ c η)
      (quadPrimalSol A b xₜ η sStar) sStar :=
    fun x hx s hs ↦ EReal.coe_le_coe_iff.mp (hsad_x₀ x hx s hs)
  have hmin_primal : IsMinOn (fun x ↦ h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
      Set.univ (quadPrimalSol A b xₜ η sStar) :=
    isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp <| by
      rw [← hQ_sup x, ← hQ_sup (quadPrimalSol A b xₜ η sStar)]
      exact isMinOn_iff.mp hx₀_min x hx
  have huniq : ∀ y, IsMinOn (fun x ↦ h (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
      Set.univ y → y = quadPrimalSol A b xₜ η sStar := fun y hy ↦ by
    have hy_E : IsMinOn (fun x ↦ ⨆ s ∈ S, Q x s) Set.univ y :=
      isMinOn_iff.mpr fun x hx ↦ by
        rw [hQ_sup y, hQ_sup x, EReal.coe_le_coe_iff]; exact isMinOn_iff.mp hy x hx
    have hsad_y := (isSaddlePointOn_iff_minimax_and_outer_opt (mem_univ y) hsStar).mpr
      ⟨hminmax, hy_E, hsStar_max_E⟩
    have hy_slice : IsMinOn (fun x ↦ quadSaddleReal hE A b xₜ c η x sStar) Set.univ y :=
      isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp
        (isMinOn_iff.mp ((isSaddlePointOn_iff_minimax_and_slice_opt (mem_univ y) hsStar).mp
          hsad_y).2.2.1 x hx)
    exact (isMinOn_quadSaddleReal_iff hE b xₜ c hη.ne' (hpos sStar hsStar) y).mp hy_slice
  have hval : h (quadForm A b c (quadPrimalSol A b xₜ η sStar)) +
      (1 / (2 * η)) * ‖quadPrimalSol A b xₜ η sStar - xₜ‖ ^ 2 =
        quadDualReal hE A b xₜ c η sStar := by
    have hsup_eq := (isSaddlePointOn_iff (mem_univ _) hsStar).mp hsad_x₀ |>.1
    rw [hQ_sup] at hsup_eq
    dsimp only [Q] at hsup_eq
    rw [quadSaddleReal_quadPrimalSol hE b xₜ c hη.ne'
      (hpos sStar hsStar).isHermitian (hpos sStar hsStar).isUnit] at hsup_eq
    exact EReal.coe_eq_coe_iff.mp hsup_eq
  exact ⟨hsad_real, hmin_primal, huniq, hval⟩

/-- Quadratic matrix-inverse functional `-(1 / 2) * ⟪a - s • b, (s • A + μ • 1)⁻¹ (a - s • b)⟫`. -/
def quadInvForm (A : Matrix (Fin n) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (μ s : ℝ) : ℝ :=
  -(1 / 2) * ⟪a - s • b, (s • A + μ • 1)⁻¹.toEuclideanLin (a - s • b)⟫

/-- Unapplied defining formula for `quadInvForm`. -/
theorem quadInvForm_def (A : Matrix (Fin n) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (μ : ℝ) :
    quadInvForm A a b μ = fun s ↦
      -(1 / 2) * ⟪a - s • b, (s • A + μ • 1)⁻¹.toEuclideanLin (a - s • b)⟫ := (rfl)

/-- Pointwise evaluation formula for `quadInvForm`. -/
@[simp] theorem quadInvForm_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) (μ s : ℝ) :
    quadInvForm A a b μ s =
      -(1 / 2) * ⟪a - s • b, (s • A + μ • 1)⁻¹.toEuclideanLin (a - s • b)⟫ := (rfl)

/-- Repaired derivative of `quadInvForm` at `s₀` when `A` is symmetric and `s₀ • A + μ • 1` is
invertible: with `g = a - s₀ • b`, `K = (s₀ • A + μ • 1)⁻¹`, and `z = K g`, the derivative is
`(1 / 2) * ⟪z, A z⟫ + ⟪b, z⟫`. -/
theorem hasDerivAt_quadInvForm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a b : EuclideanSpace ℝ (Fin n)) (μ : ℝ) {s₀ : ℝ}
    (hinv : IsUnit (s₀ • A + μ • 1)) :
    let z := (s₀ • A + μ • 1)⁻¹.toEuclideanLin (a - s₀ • b)
    HasDerivAt (quadInvForm A a b μ) ((1 / 2) * ⟪z, A.toEuclideanLin z⟫ + ⟪b, z⟫) s₀ := by
  intro z
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ s • A + μ • 1
  set K : Matrix (Fin n) (Fin n) ℝ := (H s₀)⁻¹
  set g₀ : EuclideanSpace ℝ (Fin n) := a - s₀ • b
  have hH_cont : Continuous H := (continuous_id.smul continuous_const).add continuous_const
  have hdet₀_unit : IsUnit (H s₀).det := (Matrix.isUnit_iff_isUnit_det (H s₀)).mp hinv
  have hdet₀ : (H s₀).det ≠ 0 := hdet₀_unit.ne_zero
  have hK_cont : ContinuousAt (fun s ↦ (H s)⁻¹) s₀ :=
    ContinuousAt.matrix_inv hH_cont.continuousAt hdet₀
  have hdet_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (H (s₀ + t)) := by
    have hc : Continuous (fun t : ℝ ↦ (H (s₀ + t)).det) :=
      (hH_cont.comp (continuous_const.add continuous_id)).matrix_det
    filter_upwards [hc.continuousAt.eventually_ne (by simpa using hdet₀)] with t ht
    exact (Matrix.isUnit_iff_isUnit_det (H (s₀ + t))).mpr (Ne.isUnit ht)
  have hres (t : ℝ) (hu : IsUnit (H (s₀ + t))) :
      (H (s₀ + t))⁻¹ - K = -t • ((H (s₀ + t))⁻¹ * A * K) := by
    have hu_det : IsUnit (H (s₀ + t)).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hdiff : H (s₀ + t) * ((H (s₀ + t))⁻¹ - K) = -t • (A * K) := by
      have hH_add : H (s₀ + t) = H s₀ + t • A := by dsimp only [H]; rw [add_smul]; abel
      rw [mul_sub, Matrix.mul_nonsing_inv _ hu_det, hH_add, add_mul,
        Matrix.mul_nonsing_inv _ hdet₀_unit, Algebra.smul_mul_assoc]
      module
    calc (H (s₀ + t))⁻¹ - K
        = ((H (s₀ + t))⁻¹ * H (s₀ + t)) * ((H (s₀ + t))⁻¹ - K) := by
            rw [Matrix.nonsing_inv_mul _ hu_det, one_mul]
      _ = (H (s₀ + t))⁻¹ * (H (s₀ + t) * ((H (s₀ + t))⁻¹ - K)) := Matrix.mul_assoc _ _ _
      _ = -t • ((H (s₀ + t))⁻¹ * A * K) := by
            rw [hdiff, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hK_symm : K.IsHermitian := by
    have hHs : (H s₀).IsSymm := by
      dsimp only [H, Matrix.IsSymm]
      rw [Matrix.transpose_add, Matrix.transpose_smul, hA.eq, Matrix.transpose_smul,
        Matrix.transpose_one]
    exact hHs.inv
  have hlin_cont (v : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun t : ℝ ↦ (H (s₀ + t))⁻¹.toEuclideanLin v) (𝓝 0) (𝓝 (K.toEuclideanLin v)) := by
    have hcM : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) := by
      have hlin : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm ∘
            fun M i ↦ ∑ j : Fin n, M i j * v.ofLp j := by
        ext M i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp
        (by fun_prop)
    have hshift : Tendsto (fun t : ℝ ↦ s₀ + t) (𝓝 0) (𝓝 s₀) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ s₀ + t).tendsto 0
    exact hcM.continuousAt.tendsto.comp (hK_cont.tendsto.comp hshift)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let F : ℝ → ℝ := fun t ↦
    (1 / 2) * ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin (A.toEuclideanLin z)⟫ +
      (1 / 2) * ⟪b, (H (s₀ + t))⁻¹.toEuclideanLin g₀⟫ +
      (1 / 2) * ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin b⟫ -
      (t / 2) * ⟪b, (H (s₀ + t))⁻¹.toEuclideanLin b⟫
  have hF_lim : Tendsto F (𝓝 0) (𝓝 ((1 / 2) * ⟪z, A.toEuclideanLin z⟫ + ⟪b, z⟫)) := by
    have hlim :=
      ((((tendsto_const_nhds (x := g₀)).inner (hlin_cont (A.toEuclideanLin z))).const_mul
          (1 / 2 : ℝ)).add
        (((tendsto_const_nhds (x := b)).inner (hlin_cont g₀)).const_mul (1 / 2 : ℝ)) |>.add
        (((tendsto_const_nhds (x := g₀)).inner (hlin_cont b)).const_mul (1 / 2 : ℝ))).sub
        (((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mul
          ((tendsto_const_nhds (x := b)).inner (hlin_cont b)))
    have hsym_Az : ⟪g₀, K.toEuclideanLin (A.toEuclideanLin z)⟫ = ⟪z, A.toEuclideanLin z⟫ := by
      rw [inner_toEuclideanLin_symm hK_symm g₀]
    have hsym_b : ⟪g₀, K.toEuclideanLin b⟫ = ⟪b, z⟫ := by
      rw [inner_toEuclideanLin_symm hK_symm g₀ b, real_inner_comm]
    have hKg₀ : K.toEuclideanLin g₀ = z := rfl
    have heq_val :
        (1 / 2) * ⟪z, A.toEuclideanLin z⟫ + ⟪b, z⟫ =
          (1 / 2) * ⟪g₀, K.toEuclideanLin (A.toEuclideanLin z)⟫ +
            (1 / 2) * ⟪b, K.toEuclideanLin g₀⟫ +
            (1 / 2) * ⟪g₀, K.toEuclideanLin b⟫ -
            (id (0 : ℝ) / 2) * ⟪b, K.toEuclideanLin b⟫ := by
      rw [hsym_Az, hsym_b, hKg₀]; dsimp only [id]; ring
    rw [heq_val]
    exact hlim
  refine (hF_lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hdet_nhds, self_mem_nhdsWithin] with t hu ht
  simp only [mem_compl_iff, mem_singleton_iff] at ht
  have hg_t : a - (s₀ + t) • b = g₀ - t • b := by dsimp only [g₀]; rw [add_smul]; abel
  have hKt_sub : ∀ v, (H (s₀ + t))⁻¹.toEuclideanLin v - K.toEuclideanLin v =
      -t • (H (s₀ + t))⁻¹.toEuclideanLin (A.toEuclideanLin (K.toEuclideanLin v)) := fun v ↦ by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) (hres t hu)
    simpa [map_sub, map_smul, toEuclideanLin_mul_apply] using h1
  have hKt_g₀ : ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin g₀⟫ =
      ⟪g₀, K.toEuclideanLin g₀⟫ -
        t * ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin (A.toEuclideanLin z)⟫ := by
    have h := congrArg (fun w ↦ ⟪g₀, w⟫) (hKt_sub g₀)
    simp only [inner_sub_right, real_inner_smul_right] at h
    dsimp only [z, K, g₀] at h ⊢; linarith
  dsimp only [F, smul_eq_mul, quadInvForm_apply]
  change (1 / 2) * ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin (A.toEuclideanLin z)⟫ +
      (1 / 2) * ⟪b, (H (s₀ + t))⁻¹.toEuclideanLin g₀⟫ +
      (1 / 2) * ⟪g₀, (H (s₀ + t))⁻¹.toEuclideanLin b⟫ -
      (t / 2) * ⟪b, (H (s₀ + t))⁻¹.toEuclideanLin b⟫ =
    t⁻¹ * (-(1 / 2) * ⟪a - (s₀ + t) • b, (H (s₀ + t))⁻¹.toEuclideanLin (a - (s₀ + t) • b)⟫ -
      -(1 / 2) * ⟪g₀, K.toEuclideanLin g₀⟫)
  rw [hg_t]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hKt_g₀]
  field_simp [ht]; ring

/-- Consequence for the univariate dual objective `quadDualReal`: if `(h* ·).toReal` agrees near
`s₀` with a function `φ` having derivative `φ'` at `s₀`, and `s₀ • A + η⁻¹ • 1` is invertible
with `A` symmetric, then `quadDualReal h A b xₜ c η` has derivative
`(1 / 2) * ⟪z, A z⟫ + ⟪b, z⟫ + c - φ'` at `s₀`, where `z = quadPrimalSol A b xₜ η s₀`. -/
theorem hasDerivAt_quadDualReal {h : ℝ → EReal} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b xₜ : EuclideanSpace ℝ (Fin n)) (c η : ℝ) {s₀ : ℝ}
    (hinv : IsUnit (s₀ • A + η⁻¹ • 1)) {φ : ℝ → ℝ} {φ' : ℝ}
    (hφ_eq : (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) =ᶠ[𝓝 s₀] φ)
    (hφ : HasDerivAt φ φ' s₀) :
    let z := quadPrimalSol A b xₜ η s₀
    HasDerivAt (quadDualReal h A b xₜ c η)
      ((1 / 2) * ⟪z, A.toEuclideanLin z⟫ + ⟪b, z⟫ + c - φ') s₀ := by
  intro z
  have hconj : HasDerivAt (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) φ' s₀ :=
    hφ.congr_of_eventuallyEq hφ_eq
  have hinv_d := hasDerivAt_quadInvForm hA (η⁻¹ • xₜ) b η⁻¹ hinv
  have hlin_d : HasDerivAt (fun s : ℝ ↦ s * c) c s₀ := by
    simpa using (hasDerivAt_id s₀).mul_const c
  have hsum := ((hinv_d.add hlin_d).sub hconj).add_const ((1 / (2 * η)) * ‖xₜ‖ ^ 2)
  exact hsum

/-- Bracketing theorem for univariate dual maximization on a non-compact open conjugate domain
`(a, b)`: if `q` is differentiable on `(a, b)` with antitone derivative `q'` (i.e., `q` is
concave) and scanning produces `l, u ∈ (a, b)` with `0 < q' l` and `q' u < 0`, then `l < u` and
`q` attains its global maximum over `(a, b)` at some `sStar ∈ Set.Icc l u`. -/
theorem exists_isMaxOn_Ioo_of_deriv_bracket {q q' : ℝ → ℝ} {a b l u : ℝ}
    (hq : ∀ s ∈ Set.Ioo a b, HasDerivAt q (q' s) s)
    (hanti : AntitoneOn q' (Set.Ioo a b))
    (hl_mem : l ∈ Set.Ioo a b) (hu_mem : u ∈ Set.Ioo a b)
    (hl : 0 < q' l) (hu : q' u < 0) :
    l < u ∧ ∃ sStar ∈ Set.Icc l u, IsMaxOn q (Set.Ioo a b) sStar := by
  have hlu : l < u := not_le.mp fun hle ↦ by linarith [hanti hu_mem hl_mem hle]
  have hsub : Set.Icc l u ⊆ Set.Ioo a b := fun s hs ↦
    ⟨lt_of_lt_of_le hl_mem.1 hs.1, lt_of_le_of_lt hs.2 hu_mem.2⟩
  have hcont : ContinuousOn q (Set.Icc l u) := fun s hs ↦
    (hq s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨sStar, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu.le) hcont
  refine ⟨hlu, sStar, hs_mem, isMaxOn_iff.mpr fun s hs ↦ ?_⟩
  rcases lt_trichotomy s l with hsl | rfl | hsl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q q' hsl
      (fun x hx ↦ (hq x ⟨lt_of_lt_of_le hs.1 hx.1, lt_of_le_of_lt hx.2 hl_mem.2⟩).continuousAt
        |>.continuousWithinAt)
      (fun x hx ↦ hq x ⟨lt_trans hs.1 hx.1, lt_trans hx.2 hl_mem.2⟩)
    have hq'_pos : 0 < q' ξ := lt_of_lt_of_le hl
      (hanti ⟨lt_trans hs.1 hξ.1, lt_trans hξ.2 hl_mem.2⟩ hl_mem hξ.2.le)
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hsl), zero_mul] at hq'_pos
    linarith [isMaxOn_iff.mp hs_max l ⟨le_rfl, hlu.le⟩]
  · exact isMaxOn_iff.mp hs_max s ⟨le_rfl, hlu.le⟩
  · rcases le_or_gt s u with hsu | hus
    · exact isMaxOn_iff.mp hs_max s ⟨hsl.le, hsu⟩
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q q' hus
        (fun x hx ↦ (hq x ⟨lt_of_lt_of_le hu_mem.1 hx.1, lt_of_le_of_lt hx.2 hs.2⟩).continuousAt
          |>.continuousWithinAt)
        (fun x hx ↦ hq x ⟨lt_trans hu_mem.1 hx.1, lt_trans hx.2 hs.2⟩)
      have hq'_neg : q' ξ < 0 := lt_of_le_of_lt
        (hanti hu_mem ⟨lt_trans hu_mem.1 hξ.1, lt_trans hξ.2 hs.2⟩ hξ.1.le) hu
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hus), zero_mul] at hq'_neg
      linarith [isMaxOn_iff.mp hs_max u ⟨hlu.le, le_rfl⟩]

/-- When `(h* ·).toReal` is strictly convex on `dom(h*)` and `s • A + η⁻¹ • 1` is `PosDef`
across `dom(h*)`, `quadDualReal` is strictly concave on `dom(h*)`. -/
theorem strictConcaveOn_quadDualReal_of_strictConvexOn_conj {h : ℝ → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : η ≠ 0)
    (hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤ → (s • A + η⁻¹ • 1).PosDef)
    (hsc : StrictConvexOn ℝ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
      (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal)) :
    StrictConcaveOn ℝ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
      (quadDualReal h A b xₜ c η) := by
  refine ⟨hsc.1, fun s₁ hs₁ s₂ hs₂ hne a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hs₁₂ := hsc.1 hs₁ hs₂ ha₁.le ha₂.le hsum
  let x := quadPrimalSol A b xₜ η (a₁ • s₁ + a₂ • s₂)
  have hm (s : ℝ) (hs : TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤) :=
    (quadSaddleReal_quadPrimalSol h b xₜ c hη (hpos s hs).isHermitian (hpos s hs).isUnit) ▸
      isMinOn_univ_iff.mp ((isMinOn_quadSaddleReal_iff h b xₜ c hη (hpos s hs) _).mpr rfl) x
  have hlt := hsc.2 hs₁ hs₂ hne ha₁ ha₂ hsum; have hm₁ := hm s₁ hs₁; have hm₂ := hm s₂ hs₂
  have hq : a₁ * (s₁ * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2) +
      a₂ * (s₂ * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2) =
      (a₁ * s₁ + a₂ * s₂) * quadForm A b c x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 := by
    linear_combination ((1 / (2 * η)) * ‖x - xₜ‖ ^ 2) * hsum
  have hc : a₁ * quadDualReal h A b xₜ c η s₁ + a₂ * quadDualReal h A b xₜ c η s₂ <
      quadSaddleReal h A b xₜ c η x (a₁ • s₁ + a₂ • s₂) := by
    simp only [quadSaddleReal_apply, smul_eq_mul] at hlt hm₁ hm₂ ⊢; nlinarith [hq, hm₁, hm₂, hlt]
  rw [quadSaddleReal_quadPrimalSol h b xₜ c hη (hpos _ hs₁₂).isHermitian
    (hpos _ hs₁₂).isUnit] at hc; simpa [smul_eq_mul] using hc

/-- Under strict concavity of `quadDualReal` on `dom(h*)`, `quadDualReal` has a unique maximizer. -/
theorem existsUnique_isMaxOn_quadDualReal_of_strictConcaveOn {h : ℝ → ℝ} {L : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hlip : ∀ w z, |h w - h z| ≤ L * |w - z|)
    {A : Matrix (Fin n) (Fin n) ℝ} (b xₜ : EuclideanSpace ℝ (Fin n)) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤ →
      (s • A + η⁻¹ • 1).PosDef)
    (hsc : StrictConcaveOn ℝ {s | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤}
      (quadDualReal (fun z ↦ (h z : EReal)) A b xₜ c η)) :
    ∃! sStar ∈ {s | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤},
      IsMaxOn (quadDualReal (fun z ↦ (h z : EReal)) A b xₜ c η)
        {s | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s ≠ ⊤} sStar := by
  obtain ⟨⟨s₀, hs₀, hs₀_max⟩, _⟩ :=
    quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal hh_conv hlip b xₜ c hη hpos
  refine ⟨s₀, ⟨hs₀, hs₀_max⟩, fun s₁ ⟨hs₁, hs₁_max⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hh : (0 : ℝ) < 2⁻¹ := by norm_num
  have hmid := hsc.1 hs₀ hs₁ hh.le hh.le (by norm_num)
  have hlt := hsc.2 hs₀ hs₁ (Ne.symm hne) hh hh (by norm_num)
  simp only [smul_eq_mul] at hmid hlt
  linarith [isMaxOn_iff.mp hs₁_max s₀ hs₀, isMaxOn_iff.mp hs₀_max s₁ hs₁,
    isMaxOn_iff.mp hs₀_max _ hmid]

end DualAndDerivative

end Papers.arxiv_2205_01457

end
