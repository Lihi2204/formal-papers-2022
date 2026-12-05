module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03001.CubeTrap
public import Papers.arxiv_2208_03001.CubeTrapHoloJets
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.GeomElectricField
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# 12-Wire Geometric Atom Cube Trap: Strict 3D Local Minimum (Section 7)

Formalization of the strict 3D geometric-trapping minimum (`mainclean.tex:543-560`) of Joseph
Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`):

For unit half-side `b = 1`, unit current `I = 1`, `coeff = 1`, axial bias field
`B₀ = (0, 0, 3967 / 8200)`, and magnetic moment
`μ = 39773910638845119107743744 / 4996602104840552444443775 > 0`, the total effective potential
`V(x) = V_dyn(x) + V_geom(x)` attains a strict 3D local minimum at `p₀ = (-1 / 4, 0, 0)` inside
the open cube `(-1, 1)³` with two-sided quadratic bounds
`(1 / 2) ‖x - p₀‖² ≤ V x - V p₀ ≤ 10 ‖x - p₀‖²` (spherical-topology equipotentials), even
though `V_dyn` alone has no local minimum anywhere in `(-1, 1)³` by Wing's theorem.

## Main declarations

* `Papers.arxiv_2208_03001.cubeTrap_strictLocalMin`: explicit 3D strict local minimum of
  `V = V_dyn + V_geom` for the 12-wire cube trap inside `(-1, 1)³`, with two-sided quadratic
  bounds, nonvanishing field near `p₀`, and contrast against `cubeTrap_wing_no_strictLocalMin`.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:543-560`) of `arXiv:2208.03001v1`.

## Formalization Notes

None in the cube-trap minimum result.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace Asymptotics Filter
open scoped Topology

section CubeTrapMinimum

private noncomputable def trapP0 : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / 4 : ℝ), 0, 0]
private noncomputable def trapB0 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 3967 / 8200]

private noncomputable def trapMu : ℝ :=
  39773910638845119107743744 / 4996602104840552444443775

private noncomputable def trapB (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cubeTrapField 1 1 trapB0 x

private lemma trapB_eq : trapB = cubeTrapField 1 1 trapB0 := rfl

@[ext]
private structure QJet2 where
  c : ℝ
  g0 : ℝ
  g1 : ℝ
  g2 : ℝ
  q00 : ℝ
  q11 : ℝ
  q22 : ℝ
  q01 : ℝ
  q02 : ℝ
  q12 : ℝ

private noncomputable def QJet2.eval (j : QJet2) (d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 +
    j.q00 * d 0 ^ 2 + j.q11 * d 1 ^ 2 + j.q22 * d 2 ^ 2 +
    j.q01 * (d 0 * d 1) + j.q02 * (d 0 * d 2) + j.q12 * (d 1 * d 2)

private noncomputable def QJet2.const (c : ℝ) : QJet2 :=
  ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private noncomputable def QJet2.add (j₁ j₂ : QJet2) : QJet2 :=
  ⟨j₁.c + j₂.c, j₁.g0 + j₂.g0, j₁.g1 + j₂.g1, j₁.g2 + j₂.g2,
    j₁.q00 + j₂.q00, j₁.q11 + j₂.q11, j₁.q22 + j₂.q22,
    j₁.q01 + j₂.q01, j₁.q02 + j₂.q02, j₁.q12 + j₂.q12⟩

private noncomputable def QJet2.sub (j₁ j₂ : QJet2) : QJet2 :=
  ⟨j₁.c - j₂.c, j₁.g0 - j₂.g0, j₁.g1 - j₂.g1, j₁.g2 - j₂.g2,
    j₁.q00 - j₂.q00, j₁.q11 - j₂.q11, j₁.q22 - j₂.q22,
    j₁.q01 - j₂.q01, j₁.q02 - j₂.q02, j₁.q12 - j₂.q12⟩

private noncomputable def QJet2.neg (j : QJet2) : QJet2 :=
  ⟨-j.c, -j.g0, -j.g1, -j.g2, -j.q00, -j.q11, -j.q22, -j.q01, -j.q02, -j.q12⟩

private noncomputable def QJet2.smul (s : ℝ) (j : QJet2) : QJet2 :=
  ⟨s * j.c, s * j.g0, s * j.g1, s * j.g2, s * j.q00, s * j.q11, s * j.q22,
    s * j.q01, s * j.q02, s * j.q12⟩

private noncomputable def QJet2.mul (j₁ j₂ : QJet2) : QJet2 :=
  ⟨j₁.c * j₂.c,
    j₁.c * j₂.g0 + j₁.g0 * j₂.c,
    j₁.c * j₂.g1 + j₁.g1 * j₂.c,
    j₁.c * j₂.g2 + j₁.g2 * j₂.c,
    j₁.c * j₂.q00 + j₁.q00 * j₂.c + j₁.g0 * j₂.g0,
    j₁.c * j₂.q11 + j₁.q11 * j₂.c + j₁.g1 * j₂.g1,
    j₁.c * j₂.q22 + j₁.q22 * j₂.c + j₁.g2 * j₂.g2,
    j₁.c * j₂.q01 + j₁.q01 * j₂.c + j₁.g0 * j₂.g1 + j₁.g1 * j₂.g0,
    j₁.c * j₂.q02 + j₁.q02 * j₂.c + j₁.g0 * j₂.g2 + j₁.g2 * j₂.g0,
    j₁.c * j₂.q12 + j₁.q12 * j₂.c + j₁.g1 * j₂.g2 + j₁.g2 * j₂.g1⟩

private noncomputable def QJet2.subConst (j : QJet2) (c : ℝ) : QJet2 :=
  j.sub (QJet2.const c)

private noncomputable def QJet2.sqrtJet (j : QJet2) (s₀ : ℝ) : QJet2 :=
  let du := j.subConst (s₀ ^ 2)
  (QJet2.const s₀).add
    ((du.smul (1 / (2 * s₀))).sub ((du.mul du).smul (1 / (8 * s₀ ^ 3))))

private noncomputable def QJet2.invSqJet (j : QJet2) (c₀ : ℝ) : QJet2 :=
  let du := j.subConst c₀
  (QJet2.const (c₀⁻¹ ^ 2)).add
    (((du.mul du).smul (3 / c₀ ^ 4)).sub (du.smul (2 / c₀ ^ 3)))

private noncomputable def HasJet2 (f : EuclideanSpace ℝ (Fin 3) → ℝ) (j : QJet2) : Prop :=
  (fun d : EuclideanSpace ℝ (Fin 3) ↦ f (trapP0 + d) - j.eval d) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2

private lemma norm_coord_le (d : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : |d k| ≤ ‖d‖ := by
  have hsq : d k ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
  nlinarith [sq_abs (d k), abs_nonneg (d k), norm_nonneg d]

private lemma isLittleO_norm_pow_three :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ ‖d‖ ^ 3) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 hc] with d hd
  rw [Metric.mem_ball, dist_zero_right] at hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ‖d‖ ^ 3 = ‖d‖ * ‖d‖ ^ 2 := by ring
    _ ≤ c * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hd.le (sq_nonneg _)

private lemma isBigO_coord (k : Fin 3) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ d k) =O[𝓝 0] fun d ↦ ‖d‖ :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun d ↦ by
    simpa [Real.norm_eq_abs] using norm_coord_le d k)

private lemma isBigO_coord_mul (i j : Fin 3) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ d i * d j) =O[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
  have h := (isBigO_coord i).mul (isBigO_coord j)
  simpa [sq] using h

private lemma isLittleO_deg3 (a b c : Fin 3) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ d a * d b * d c) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
  have hbig : (fun d : EuclideanSpace ℝ (Fin 3) ↦ d a * d b * d c) =O[𝓝 0]
      fun d ↦ ‖d‖ ^ 3 := by
    have h := (isBigO_coord_mul a b).mul (isBigO_coord c)
    simpa [pow_succ] using h
  exact hbig.trans_isLittleO isLittleO_norm_pow_three

private lemma isLittleO_deg4 (a b c e : Fin 3) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ d a * d b * d c * d e) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
  have hbig3 : (fun d : EuclideanSpace ℝ (Fin 3) ↦ d a * d b * d c * d e) =O[𝓝 0]
      fun d ↦ ‖d‖ ^ 3 := by
    have h : (fun d : EuclideanSpace ℝ (Fin 3) ↦ d a * d b * d c * d e) =O[𝓝 0]
        fun d ↦ ‖d‖ ^ 2 * ‖d‖ ^ 2 :=
      ((isBigO_coord_mul a b).mul (isBigO_coord_mul c e)).congr'
        (Eventually.of_forall fun d ↦ by dsimp only; ring) EventuallyEq.rfl
    refine h.trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
      rw [Metric.mem_ball, dist_zero_right] at hd
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      calc ‖d‖ ^ 2 * ‖d‖ ^ 2 = ‖d‖ ^ 3 * ‖d‖ := by ring
        _ ≤ ‖d‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hd.le (by positivity)
        _ = ‖d‖ ^ 3 := mul_one _)
  exact hbig3.trans_isLittleO isLittleO_norm_pow_three

private lemma QJet2.eval_isBigO_one (j : QJet2) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ j.eval d) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound
    (|j.c| + |j.g0| + |j.g1| + |j.g2| + |j.q00| + |j.q11| + |j.q22| +
      |j.q01| + |j.q02| + |j.q12|) ?_
  filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
  rw [Metric.mem_ball, dist_zero_right] at hd
  have h0 := (norm_coord_le d 0).trans hd.le
  have h1 := (norm_coord_le d 1).trans hd.le
  have h2 := (norm_coord_le d 2).trans hd.le
  have h00 : |d 0 ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (d 0)]
  have h11 : |d 1 ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (d 1)]
  have h22 : |d 2 ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (d 2)]
  have h01 : |d 0 * d 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (d 0), abs_nonneg (d 1)]
  have h02 : |d 0 * d 2| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (d 0), abs_nonneg (d 2)]
  have h12 : |d 1 * d 2| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (d 1), abs_nonneg (d 2)]
  rw [Real.norm_of_nonneg zero_le_one, mul_one, Real.norm_eq_abs]
  dsimp only [QJet2.eval]
  have htri : |j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 +
      j.q00 * d 0 ^ 2 + j.q11 * d 1 ^ 2 + j.q22 * d 2 ^ 2 +
      j.q01 * (d 0 * d 1) + j.q02 * (d 0 * d 2) + j.q12 * (d 1 * d 2)| ≤
      |j.c| + |j.g0| * |d 0| + |j.g1| * |d 1| + |j.g2| * |d 2| +
      |j.q00| * |d 0 ^ 2| + |j.q11| * |d 1 ^ 2| + |j.q22| * |d 2 ^ 2| +
      |j.q01| * |d 0 * d 1| + |j.q02| * |d 0 * d 2| + |j.q12| * |d 1 * d 2| := by
    simp only [← abs_mul]
    linarith [abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 + j.q00 * d 0 ^ 2 +
      j.q11 * d 1 ^ 2 + j.q22 * d 2 ^ 2 + j.q01 * (d 0 * d 1) + j.q02 * (d 0 * d 2))
      (j.q12 * (d 1 * d 2)),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 + j.q00 * d 0 ^ 2 +
      j.q11 * d 1 ^ 2 + j.q22 * d 2 ^ 2 + j.q01 * (d 0 * d 1)) (j.q02 * (d 0 * d 2)),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 + j.q00 * d 0 ^ 2 +
      j.q11 * d 1 ^ 2 + j.q22 * d 2 ^ 2) (j.q01 * (d 0 * d 1)),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 + j.q00 * d 0 ^ 2 +
      j.q11 * d 1 ^ 2) (j.q22 * d 2 ^ 2),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 + j.q00 * d 0 ^ 2)
      (j.q11 * d 1 ^ 2),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2) (j.q00 * d 0 ^ 2),
      abs_add_le (j.c + j.g0 * d 0 + j.g1 * d 1) (j.g2 * d 2),
      abs_add_le (j.c + j.g0 * d 0) (j.g1 * d 1),
      abs_add_le j.c (j.g0 * d 0)]
  nlinarith [abs_nonneg j.g0, abs_nonneg j.g1, abs_nonneg j.g2, abs_nonneg j.q00,
    abs_nonneg j.q11, abs_nonneg j.q22, abs_nonneg j.q01, abs_nonneg j.q02, abs_nonneg j.q12]

private lemma HasJet2.congr_nhds {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2}
    (hfg : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), f (trapP0 + d) = g (trapP0 + d))
    (hf : HasJet2 f j) : HasJet2 g j :=
  hf.congr' (hfg.mono fun d hd ↦ by dsimp only; rw [hd]) EventuallyEq.rfl

private lemma HasJet2.const (c : ℝ) : HasJet2 (fun _ ↦ c) (QJet2.const c) := by
  simp only [HasJet2, QJet2.eval, QJet2.const, zero_mul, add_zero, sub_self]
  exact isLittleO_zero _ _

private lemma HasJet2.add {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {j₁ j₂ : QJet2}
    (h₁ : HasJet2 f₁ j₁) (h₂ : HasJet2 f₂ j₂) :
    HasJet2 (fun x ↦ f₁ x + f₂ x) (j₁.add j₂) := by
  have heq : (fun d ↦ (f₁ (trapP0 + d) + f₂ (trapP0 + d)) - (j₁.add j₂).eval d) =
      fun d ↦ (f₁ (trapP0 + d) - j₁.eval d) + (f₂ (trapP0 + d) - j₂.eval d) := by
    ext d; simp only [QJet2.eval, QJet2.add]; ring
  rw [HasJet2, heq]
  exact Asymptotics.IsLittleO.add h₁ h₂

private lemma HasJet2.sub {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {j₁ j₂ : QJet2}
    (h₁ : HasJet2 f₁ j₁) (h₂ : HasJet2 f₂ j₂) :
    HasJet2 (fun x ↦ f₁ x - f₂ x) (j₁.sub j₂) := by
  have heq : (fun d ↦ (f₁ (trapP0 + d) - f₂ (trapP0 + d)) - (j₁.sub j₂).eval d) =
      fun d ↦ (f₁ (trapP0 + d) - j₁.eval d) - (f₂ (trapP0 + d) - j₂.eval d) := by
    ext d; simp only [QJet2.eval, QJet2.sub]; ring
  rw [HasJet2, heq]
  exact Asymptotics.IsLittleO.sub h₁ h₂

private lemma HasJet2.neg {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2}
    (hf : HasJet2 f j) : HasJet2 (fun x ↦ -f x) j.neg := by
  have heq : (fun d ↦ -f (trapP0 + d) - j.neg.eval d) =
      fun d ↦ -(f (trapP0 + d) - j.eval d) := by
    ext d; simp only [QJet2.eval, QJet2.neg]; ring
  rw [HasJet2, heq]
  exact hf.neg_left

private lemma HasJet2.smul (s : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2}
    (hf : HasJet2 f j) : HasJet2 (fun x ↦ s * f x) (j.smul s) := by
  have heq : (fun d ↦ s * f (trapP0 + d) - (j.smul s).eval d) =
      fun d ↦ s * (f (trapP0 + d) - j.eval d) := by
    ext d; simp only [QJet2.eval, QJet2.smul]; ring
  rw [HasJet2, heq]
  exact hf.const_mul_left s

private lemma isLittleO_mul_eval_sub (j₁ j₂ : QJet2) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ j₁.eval d * j₂.eval d - (j₁.mul j₂).eval d) =o[𝓝 0]
      fun d ↦ ‖d‖ ^ 2 := by
  have h0 (c : ℝ) (a b e : Fin 3) :
      (fun d : EuclideanSpace ℝ (Fin 3) ↦ c * (d a * d b * d e)) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 :=
    (isLittleO_deg3 a b e).const_mul_left c
  have h4 (c : ℝ) (a b e g : Fin 3) :
      (fun d : EuclideanSpace ℝ (Fin 3) ↦ c * (d a * d b * d e * d g)) =o[𝓝 0]
        fun d ↦ ‖d‖ ^ 2 :=
    (isLittleO_deg4 a b e g).const_mul_left c
  have s1 := ((((h0 (j₁.g0 * j₂.q00 + j₁.q00 * j₂.g0) 0 0 0).add
    (h0 (j₁.g0 * j₂.q11 + j₁.q11 * j₂.g0 + j₁.g1 * j₂.q01 + j₁.q01 * j₂.g1) 0 1 1)).add
    (h0 (j₁.g0 * j₂.q22 + j₁.q22 * j₂.g0 + j₁.g2 * j₂.q02 + j₁.q02 * j₂.g2) 0 2 2)).add
    (h0 (j₁.g0 * j₂.q01 + j₁.q01 * j₂.g0 + j₁.g1 * j₂.q00 + j₁.q00 * j₂.g1) 0 0 1)).add
    (h0 (j₁.g0 * j₂.q02 + j₁.q02 * j₂.g0 + j₁.g2 * j₂.q00 + j₁.q00 * j₂.g2) 0 0 2)
  have s2 := ((((h0 (j₁.g1 * j₂.q11 + j₁.q11 * j₂.g1) 1 1 1).add
    (h0 (j₁.g1 * j₂.q22 + j₁.q22 * j₂.g1 + j₁.g2 * j₂.q12 + j₁.q12 * j₂.g2) 1 2 2)).add
    (h0 (j₁.g1 * j₂.q12 + j₁.q12 * j₂.g1 + j₁.g2 * j₂.q11 + j₁.q11 * j₂.g2) 1 1 2)).add
    (h0 (j₁.g2 * j₂.q22 + j₁.q22 * j₂.g2) 2 2 2)).add
    (h0 (j₁.g0 * j₂.q12 + j₁.q12 * j₂.g0 + j₁.g1 * j₂.q02 + j₁.q02 * j₂.g1 +
      j₁.g2 * j₂.q01 + j₁.q01 * j₂.g2) 0 1 2)
  have s3 := ((((((h4 (j₁.q00 * j₂.q00) 0 0 0 0).add
    (h4 (j₁.q11 * j₂.q11) 1 1 1 1)).add
    (h4 (j₁.q22 * j₂.q22) 2 2 2 2)).add
    (h4 (j₁.q00 * j₂.q01 + j₁.q01 * j₂.q00) 0 0 0 1)).add
    (h4 (j₁.q00 * j₂.q02 + j₁.q02 * j₂.q00) 0 0 0 2)).add
    (h4 (j₁.q00 * j₂.q11 + j₁.q11 * j₂.q00 + j₁.q01 * j₂.q01) 0 0 1 1)).add
    (h4 (j₁.q00 * j₂.q22 + j₁.q22 * j₂.q00 + j₁.q02 * j₂.q02) 0 0 2 2)
  have s4 := (((((((h4 (j₁.q00 * j₂.q12 + j₁.q12 * j₂.q00 + j₁.q01 * j₂.q02 + j₁.q02 * j₂.q01)
      0 0 1 2).add
    (h4 (j₁.q11 * j₂.q01 + j₁.q01 * j₂.q11) 0 1 1 1)).add
    (h4 (j₁.q22 * j₂.q02 + j₁.q02 * j₂.q22) 0 2 2 2)).add
    (h4 (j₁.q11 * j₂.q02 + j₁.q02 * j₂.q11 + j₁.q01 * j₂.q12 + j₁.q12 * j₂.q01) 0 1 1 2)).add
    (h4 (j₁.q22 * j₂.q01 + j₁.q01 * j₂.q22 + j₁.q02 * j₂.q12 + j₁.q12 * j₂.q02) 0 1 2 2)).add
    (h4 (j₁.q11 * j₂.q12 + j₁.q12 * j₂.q11) 1 1 1 2)).add
    (h4 (j₁.q22 * j₂.q12 + j₁.q12 * j₂.q22) 1 2 2 2)).add
    (h4 (j₁.q11 * j₂.q22 + j₁.q22 * j₂.q11 + j₁.q12 * j₂.q12) 1 1 2 2)
  refine ((s1.add s2).add (s3.add s4)).congr' (Eventually.of_forall fun d ↦ ?_) EventuallyEq.rfl
  dsimp only; simp only [QJet2.eval, QJet2.mul]; ring

private lemma HasJet2.mul {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {j₁ j₂ : QJet2}
    (h₁ : HasJet2 f₁ j₁) (h₂ : HasJet2 f₂ j₂) :
    HasJet2 (fun x ↦ f₁ x * f₂ x) (j₁.mul j₂) := by
  have heq : (fun d ↦ f₁ (trapP0 + d) * f₂ (trapP0 + d) - (j₁.mul j₂).eval d) =
      fun d ↦ (f₁ (trapP0 + d) - j₁.eval d) * (f₂ (trapP0 + d) - j₂.eval d) +
        j₁.eval d * (f₂ (trapP0 + d) - j₂.eval d) +
        (f₁ (trapP0 + d) - j₁.eval d) * j₂.eval d +
        (j₁.eval d * j₂.eval d - (j₁.mul j₂).eval d) := by
    ext d; ring
  rw [HasJet2, heq]
  have h₂_one : (fun d ↦ f₂ (trapP0 + d) - j₂.eval d) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine h₂.isBigO.trans ?_
    refine Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
      rw [Metric.mem_ball, dist_zero_right] at hd
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, one_mul]
      nlinarith [norm_nonneg d, hd.le])
  have t1 := h₁.mul_isBigO h₂_one
  have t2 := (QJet2.eval_isBigO_one j₁).mul_isLittleO h₂
  have t3 := h₁.mul_isBigO (QJet2.eval_isBigO_one j₂)
  simp only [mul_one, one_mul] at t1 t2 t3
  exact ((t1.add t2).add t3).add (isLittleO_mul_eval_sub j₁ j₂)

private lemma HasJet2.sq {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2}
    (hf : HasJet2 f j) : HasJet2 (fun x ↦ f x ^ 2) (j.mul j) := by
  have heq : (fun x ↦ f x ^ 2) = fun x ↦ f x * f x := funext fun x ↦ pow_two (f x)
  rw [heq]; exact hf.mul hf

private lemma hasJet2_subConst_isBigO_norm {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2}
    (hf : HasJet2 f j) :
    (fun d : EuclideanSpace ℝ (Fin 3) ↦ f (trapP0 + d) - j.c) =O[𝓝 0] fun d ↦ ‖d‖ := by
  have heq : (fun d ↦ f (trapP0 + d) - j.c) =
      fun d ↦ (f (trapP0 + d) - j.eval d) + (j.eval d - j.c) := by ext d; ring
  rw [heq]
  have h1 : (fun d ↦ f (trapP0 + d) - j.eval d) =O[𝓝 0] fun d ↦ ‖d‖ := by
    refine hf.isBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg d), one_mul]
    nlinarith [norm_nonneg d, hd.le]
  have hsq : ∀ i k : Fin 3, (fun d : EuclideanSpace ℝ (Fin 3) ↦ d i * d k) =O[𝓝 0] fun d ↦ ‖d‖ :=
    fun i k ↦ (isBigO_coord_mul i k).trans (Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
      rw [Metric.mem_ball, dist_zero_right] at hd
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg d), one_mul]
      nlinarith [norm_nonneg d, hd.le]))
  have h2 : (fun d ↦ j.eval d - j.c) =O[𝓝 0] fun d ↦ ‖d‖ := by
    have hrem : (fun d ↦ j.eval d - j.c) = fun d ↦
        j.g0 * d 0 + j.g1 * d 1 + j.g2 * d 2 +
        j.q00 * (d 0 * d 0) + j.q11 * (d 1 * d 1) + j.q22 * (d 2 * d 2) +
        j.q01 * (d 0 * d 1) + j.q02 * (d 0 * d 2) + j.q12 * (d 1 * d 2) := by
      ext d; simp only [QJet2.eval]; ring
    rw [hrem]
    exact (((((((( (isBigO_coord 0).const_mul_left j.g0).add
      ((isBigO_coord 1).const_mul_left j.g1)).add
      ((isBigO_coord 2).const_mul_left j.g2)).add
      ((hsq 0 0).const_mul_left j.q00)).add
      ((hsq 1 1).const_mul_left j.q11)).add
      ((hsq 2 2).const_mul_left j.q22)).add
      ((hsq 0 1).const_mul_left j.q01)).add
      ((hsq 0 2).const_mul_left j.q02)).add
      ((hsq 1 2).const_mul_left j.q12)
  exact h1.add h2

private lemma HasJet2.sqrt {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hc : j.c = s₀ ^ 2) (hf : HasJet2 f j) :
    HasJet2 (fun x ↦ Real.sqrt (f x)) (j.sqrtJet s₀) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun d ↦ f (trapP0 + d) - s₀ ^ 2
  have hu_bigO : u =O[𝓝 0] fun d ↦ ‖d‖ := by
    simpa only [u, hc] using hasJet2_subConst_isBigO_norm hf
  have hu_tend : Tendsto u (𝓝 0) (𝓝 0) := hu_bigO.trans_tendsto tendsto_norm_zero
  have ht_nhds : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |u d / s₀ ^ 2| ≤ 1 / 2 := by
    have hdiv : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Metric.ball (0 : ℝ) (1 / 2) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    have ht : Tendsto (fun d ↦ u d / s₀ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa [zero_div] using hu_tend.div_const (s₀ ^ 2)
    filter_upwards [ht.eventually hdiv] with d hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
    exact hd.le
  let p : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun d ↦ s₀ + (1 / (2 * s₀) * u d - 1 / (8 * s₀ ^ 3) * (u d * u d))
  have hp_jet : HasJet2 (fun x ↦ s₀ + (1 / (2 * s₀) * (f x - s₀ ^ 2) -
      1 / (8 * s₀ ^ 3) * ((f x - s₀ ^ 2) * (f x - s₀ ^ 2)))) (j.sqrtJet s₀) := by
    have hdu : HasJet2 (fun x ↦ f x - s₀ ^ 2) (j.subConst (s₀ ^ 2)) :=
      hf.sub (HasJet2.const (s₀ ^ 2))
    exact (HasJet2.const s₀).add ((hdu.smul (1 / (2 * s₀))).sub
      ((hdu.mul hdu).smul (1 / (8 * s₀ ^ 3))))
  have hu1 : (fun d ↦ u d / s₀ ^ 2) =O[𝓝 0] fun d ↦ ‖d‖ := by
    simpa [div_eq_inv_mul, mul_comm] using hu_bigO.const_mul_left ((s₀ ^ 2)⁻¹)
  have hu3 : (fun d ↦ (u d / s₀ ^ 2) ^ 3) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have hbig : (fun d ↦ (u d / s₀ ^ 2) ^ 3) =O[𝓝 0] fun d ↦ ‖d‖ ^ 3 :=
      ((hu1.mul hu1).mul hu1).congr'
        (Eventually.of_forall fun d ↦ by simp [pow_three, mul_assoc])
        (Eventually.of_forall fun d ↦ by simp [pow_three, mul_assoc])
    exact hbig.trans_isLittleO isLittleO_norm_pow_three
  have hu4 : (fun d ↦ (u d / s₀ ^ 2) ^ 4) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have h4 : (fun d ↦ (u d / s₀ ^ 2) ^ 4) =O[𝓝 0] fun d ↦ ‖d‖ ^ 4 :=
      (((hu1.mul hu1).mul hu1).mul hu1).congr'
        (Eventually.of_forall fun d ↦ by ring) (Eventually.of_forall fun d ↦ by ring)
    have hbig : (fun d ↦ (u d / s₀ ^ 2) ^ 4) =O[𝓝 0] fun d ↦ ‖d‖ ^ 3 := by
      refine h4.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
      rw [Metric.mem_ball, dist_zero_right] at hd
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      calc ‖d‖ ^ 4 = ‖d‖ ^ 3 * ‖d‖ := by ring
        _ ≤ ‖d‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hd.le (by positivity)
        _ = ‖d‖ ^ 3 := mul_one _
    exact hbig.trans_isLittleO isLittleO_norm_pow_three
  have hrem_poly : (fun d ↦ f (trapP0 + d) - p d ^ 2) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have heq : (fun d ↦ f (trapP0 + d) - p d ^ 2) =
        fun d ↦ (s₀ ^ 2 / 8) * (u d / s₀ ^ 2) ^ 3 - (s₀ ^ 2 / 64) * (u d / s₀ ^ 2) ^ 4 := by
      ext d; dsimp only [p, u]; field_simp [hs₀.ne']; ring
    rw [heq]
    exact (hu3.const_mul_left (s₀ ^ 2 / 8)).sub (hu4.const_mul_left (s₀ ^ 2 / 64))
  have hsqrt_diff : (fun d ↦ Real.sqrt (f (trapP0 + d)) - p d) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have hp_fact (d : EuclideanSpace ℝ (Fin 3)) :
        p d = s₀ * (1 + (u d / s₀ ^ 2) / 2 - (u d / s₀ ^ 2) ^ 2 / 8) := by
      dsimp only [p]; field_simp [hs₀.ne']; ring
    have hdiv_bound :
        (fun d ↦ (Real.sqrt (f (trapP0 + d)) + p d)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (2 / s₀) ?_
      filter_upwards [ht_nhds] with d hd
      have htu : -(1 / 2 : ℝ) ≤ u d / s₀ ^ 2 ∧ u d / s₀ ^ 2 ≤ 1 / 2 := abs_le.mp hd
      have hsq_le : (u d / s₀ ^ 2) ^ 2 ≤ 1 / 4 := by nlinarith [htu.1, htu.2]
      have hp_ge : s₀ / 2 ≤ p d := by rw [hp_fact]; nlinarith [hs₀]
      have hden_ge : s₀ / 2 ≤ Real.sqrt (f (trapP0 + d)) + p d := by
        linarith [Real.sqrt_nonneg (f (trapP0 + d)), hp_ge]
      have hden_pos : 0 < Real.sqrt (f (trapP0 + d)) + p d := by linarith
      rw [Real.norm_of_nonneg zero_le_one, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), ← one_div, div_le_iff₀ hden_pos]
      have hmul : (2 / s₀) * (s₀ / 2) = 1 := by field_simp [hs₀.ne']
      calc (1 : ℝ) = (2 / s₀) * (s₀ / 2) := hmul.symm
        _ ≤ (2 / s₀) * (Real.sqrt (f (trapP0 + d)) + p d) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have heq : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        Real.sqrt (f (trapP0 + d)) - p d =
          (Real.sqrt (f (trapP0 + d)) + p d)⁻¹ * (f (trapP0 + d) - p d ^ 2) := by
      filter_upwards [ht_nhds] with d hd
      have htu : -(1 / 2 : ℝ) ≤ u d / s₀ ^ 2 ∧ u d / s₀ ^ 2 ≤ 1 / 2 := abs_le.mp hd
      have hf_nn : 0 ≤ f (trapP0 + d) := by
        have : f (trapP0 + d) = s₀ ^ 2 * (1 + u d / s₀ ^ 2) := by
          dsimp only [u]; field_simp [hs₀.ne']; ring
        rw [this]; nlinarith [sq_pos_of_pos hs₀]
      have hsq_le : (u d / s₀ ^ 2) ^ 2 ≤ 1 / 4 := by nlinarith [htu.1, htu.2]
      have hp_ge : s₀ / 2 ≤ p d := by rw [hp_fact]; nlinarith [hs₀]
      have hden_ne : Real.sqrt (f (trapP0 + d)) + p d ≠ 0 := by
        linarith [Real.sqrt_nonneg (f (trapP0 + d)), hp_ge]
      have hsq : Real.sqrt (f (trapP0 + d)) ^ 2 = f (trapP0 + d) := Real.sq_sqrt hf_nn
      have hdiff_sq : (Real.sqrt (f (trapP0 + d)) - p d) * (Real.sqrt (f (trapP0 + d)) + p d) =
          f (trapP0 + d) - p d ^ 2 := by
        calc (Real.sqrt (f (trapP0 + d)) - p d) * (Real.sqrt (f (trapP0 + d)) + p d)
            = Real.sqrt (f (trapP0 + d)) ^ 2 - p d ^ 2 := by ring
          _ = f (trapP0 + d) - p d ^ 2 := by rw [hsq]
      rw [eq_comm, mul_comm, ← div_eq_mul_inv, div_eq_iff hden_ne]
      exact hdiff_sq.symm
    have hprod := hdiv_bound.mul_isLittleO hrem_poly
    simp only [one_mul] at hprod
    exact hprod.congr' (heq.mono fun d hd ↦ hd.symm) EventuallyEq.rfl
  have htot : (fun d ↦ Real.sqrt (f (trapP0 + d)) - (j.sqrtJet s₀).eval d) =
      fun d ↦ (Real.sqrt (f (trapP0 + d)) - p d) + (p d - (j.sqrtJet s₀).eval d) := by
    ext d; ring
  rw [HasJet2] at hp_jet
  rw [HasJet2, htot]
  exact Asymptotics.IsLittleO.add hsqrt_diff (by simpa only [p, u] using hp_jet)

private lemma HasJet2.invSq {f : EuclideanSpace ℝ (Fin 3) → ℝ} {j : QJet2} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : j.c = c₀) (hf : HasJet2 f j) :
    HasJet2 (fun x ↦ (f x ^ 2)⁻¹) (j.invSqJet c₀) := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun d ↦ f (trapP0 + d) - c₀
  have hu_bigO : u =O[𝓝 0] fun d ↦ ‖d‖ := by
    simpa only [u, hc] using hasJet2_subConst_isBigO_norm hf
  have hu_tend : Tendsto u (𝓝 0) (𝓝 0) := hu_bigO.trans_tendsto tendsto_norm_zero
  have ht_nhds : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |u d / c₀| ≤ 1 / 2 := by
    have hdiv : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Metric.ball (0 : ℝ) (1 / 2) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    have ht : Tendsto (fun d ↦ u d / c₀) (𝓝 0) (𝓝 0) := by
      simpa [zero_div] using hu_tend.div_const c₀
    filter_upwards [ht.eventually hdiv] with d hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
    exact hd.le
  let q : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun d ↦ c₀⁻¹ ^ 2 + ((3 / c₀ ^ 4) * (u d * u d) - (2 / c₀ ^ 3) * u d)
  have hq_jet : HasJet2 (fun x ↦ c₀⁻¹ ^ 2 + ((3 / c₀ ^ 4) * ((f x - c₀) * (f x - c₀)) -
      (2 / c₀ ^ 3) * (f x - c₀))) (j.invSqJet c₀) := by
    have hdu : HasJet2 (fun x ↦ f x - c₀) (j.subConst c₀) := hf.sub (HasJet2.const c₀)
    exact (HasJet2.const (c₀⁻¹ ^ 2)).add
      (((hdu.mul hdu).smul (3 / c₀ ^ 4)).sub (hdu.smul (2 / c₀ ^ 3)))
  have hu1 : (fun d ↦ u d / c₀) =O[𝓝 0] fun d ↦ ‖d‖ := by
    simpa [div_eq_inv_mul, mul_comm] using hu_bigO.const_mul_left (c₀⁻¹)
  have hu3 : (fun d ↦ (u d / c₀) ^ 3) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have hbig : (fun d ↦ (u d / c₀) ^ 3) =O[𝓝 0] fun d ↦ ‖d‖ ^ 3 :=
      ((hu1.mul hu1).mul hu1).congr'
        (Eventually.of_forall fun d ↦ by simp [pow_three, mul_assoc])
        (Eventually.of_forall fun d ↦ by simp [pow_three, mul_assoc])
    exact hbig.trans_isLittleO isLittleO_norm_pow_three
  have hu4 : (fun d ↦ (u d / c₀) ^ 4) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have h4 : (fun d ↦ (u d / c₀) ^ 4) =O[𝓝 0] fun d ↦ ‖d‖ ^ 4 :=
      (((hu1.mul hu1).mul hu1).mul hu1).congr'
        (Eventually.of_forall fun d ↦ by ring) (Eventually.of_forall fun d ↦ by ring)
    have hbig : (fun d ↦ (u d / c₀) ^ 4) =O[𝓝 0] fun d ↦ ‖d‖ ^ 3 := by
      refine h4.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.ball_mem_nhds 0 one_pos] with d hd
      rw [Metric.mem_ball, dist_zero_right] at hd
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      calc ‖d‖ ^ 4 = ‖d‖ ^ 3 * ‖d‖ := by ring
        _ ≤ ‖d‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hd.le (by positivity)
        _ = ‖d‖ ^ 3 := mul_one _
    exact hbig.trans_isLittleO isLittleO_norm_pow_three
  have hrem_poly : (fun d ↦ 1 - f (trapP0 + d) ^ 2 * q d) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have heq : (fun d ↦ 1 - f (trapP0 + d) ^ 2 * q d) =
        fun d ↦ (-4 : ℝ) * (u d / c₀) ^ 3 + (-3 : ℝ) * (u d / c₀) ^ 4 := by
      ext d; dsimp only [q, u]; field_simp [hc₀.ne']; ring
    rw [heq]
    exact (hu3.const_mul_left (-4)).add (hu4.const_mul_left (-3))
  have hinv_diff : (fun d ↦ (f (trapP0 + d) ^ 2)⁻¹ - q d) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have hdiv_bound : (fun d ↦ (f (trapP0 + d) ^ 2)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (4 / c₀ ^ 2) ?_
      filter_upwards [ht_nhds] with d hd
      have htu : -(1 / 2 : ℝ) ≤ u d / c₀ ∧ u d / c₀ ≤ 1 / 2 := abs_le.mp hd
      have hf_ge : c₀ / 2 ≤ f (trapP0 + d) := by
        have : f (trapP0 + d) = c₀ * (1 + u d / c₀) := by
          dsimp only [u]; field_simp [hc₀.ne']; ring
        rw [this]; nlinarith [hc₀]
      have hsq_ge : c₀ ^ 2 / 4 ≤ f (trapP0 + d) ^ 2 := by nlinarith [hc₀, hf_ge]
      have hsq_pos : 0 < f (trapP0 + d) ^ 2 := by linarith [sq_pos_of_pos hc₀]
      rw [Real.norm_of_nonneg zero_le_one, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), ← one_div, div_le_iff₀ hsq_pos]
      have hmul : (4 / c₀ ^ 2) * (c₀ ^ 2 / 4) = 1 := by field_simp [hc₀.ne']
      calc (1 : ℝ) = (4 / c₀ ^ 2) * (c₀ ^ 2 / 4) := hmul.symm
        _ ≤ (4 / c₀ ^ 2) * f (trapP0 + d) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have heq : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        (f (trapP0 + d) ^ 2)⁻¹ - q d = (f (trapP0 + d) ^ 2)⁻¹ * (1 - f (trapP0 + d) ^ 2 * q d) := by
      filter_upwards [ht_nhds] with d hd
      have htu : -(1 / 2 : ℝ) ≤ u d / c₀ := (abs_le.mp hd).1
      have hf_ge : c₀ / 2 ≤ f (trapP0 + d) := by
        have : f (trapP0 + d) = c₀ * (1 + u d / c₀) := by
          dsimp only [u]; field_simp [hc₀.ne']; ring
        rw [this]; nlinarith [hc₀]
      have hf_ne : f (trapP0 + d) ≠ 0 := by linarith
      field_simp [hf_ne]
    have hprod := hdiv_bound.mul_isLittleO hrem_poly
    simp only [one_mul] at hprod
    exact hprod.congr' (heq.mono fun d hd ↦ hd.symm) EventuallyEq.rfl
  have htot : (fun d ↦ (f (trapP0 + d) ^ 2)⁻¹ - (j.invSqJet c₀).eval d) =
      fun d ↦ ((f (trapP0 + d) ^ 2)⁻¹ - q d) + (q d - (j.invSqJet c₀).eval d) := by
    ext d; ring
  rw [HasJet2] at hq_jet
  rw [HasJet2, htot]
  exact Asymptotics.IsLittleO.add hinv_diff (by simpa only [q, u] using hq_jet)

private noncomputable def ta0 : ℝ := 16 / 1025
private noncomputable def ta1 : ℝ := -(196544 / 1050625)
private noncomputable def ta2 : ℝ := 802160896 / 1076890625
private noncomputable def ta3 : ℝ := -(1066258136064 / 1103812890625)

private noncomputable def jgzRe : QJet2 := ⟨ta0, ta1, 0, 0, ta2, -ta2, 0, 0, 0, 0⟩
private noncomputable def jgzIm : QJet2 := ⟨0, 0, ta1, 0, 0, 0, 0, 2 * ta2, 0, 0⟩
private noncomputable def jgyRe : QJet2 := ⟨ta0, ta1, 0, 0, ta2, 0, -ta2, 0, 0, 0⟩
private noncomputable def jgyIm : QJet2 := ⟨0, 0, 0, -ta1, 0, 0, 0, 0, -2 * ta2, 0⟩

private noncomputable def jgpzRe : QJet2 := ⟨ta1, 2 * ta2, 0, 0, 3 * ta3, -3 * ta3, 0, 0, 0, 0⟩
private noncomputable def jgpzIm : QJet2 := ⟨0, 0, 2 * ta2, 0, 0, 0, 0, 6 * ta3, 0, 0⟩
private noncomputable def jgpyRe : QJet2 := ⟨ta1, 2 * ta2, 0, 0, 3 * ta3, 0, -3 * ta3, 0, 0, 0⟩
private noncomputable def jgpyIm : QJet2 := ⟨0, 0, 0, -2 * ta2, 0, 0, 0, 0, -6 * ta3, 0⟩
private noncomputable def jgpxRe : QJet2 := ⟨0, 0, 0, 0, 0, -3, 3, 0, 0, 0⟩
private noncomputable def jgpxIm : QJet2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, -6⟩

private lemma trap_cube_mem_of_ball {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ < 1 / 2) :
    ∀ k : Fin 3, |(trapP0 + d) k| < 1 := by
  have hk := fun k : Fin 3 ↦ (norm_coord_le d k).trans_lt hd
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
  intro k
  fin_cases k
  · change |-(1 / 4 : ℝ) + d 0| < 1
    calc |-(1 / 4 : ℝ) + d 0| ≤ |-(1 / 4 : ℝ)| + |d 0| := abs_add_le _ _
      _ < 1 / 4 + 1 / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]; linarith
      _ < 1 := by norm_num
  · change |0 + d 1| < 1; rw [zero_add]; linarith
  · change |0 + d 2| < 1; rw [zero_add]; linarith

private lemma trapB_jets :
    HasJet2 (fun x ↦ trapB x 0) (jgyIm.neg.sub jgzIm) ∧
    HasJet2 (fun x ↦ trapB x 1) jgzRe.neg ∧
    HasJet2 (fun x ↦ trapB x 2) ((QJet2.const (3967 / 8200)).add jgyRe) := by
  obtain ⟨hzr, hzi, hyr, hyi, hxr, hxi⟩ := cubeTrap_g_coord_jets
  have hB_near : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      let gz := cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))
      let gy := cubeTrap_gHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))
      let gx := cubeTrap_gHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))
      trapB (trapP0 + d) 0 = -gy.im - gz.im ∧
      trapB (trapP0 + d) 1 = -gz.re - gx.im ∧
      trapB (trapP0 + d) 2 = 3967 / 8200 - gx.re + gy.re := by
    filter_upwards
      [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 1 / 2)]
      with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    have hc := trap_cube_mem_of_ball hd
    set x := trapP0 + d
    have hx_w : ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) ^ 4 + 4 * (1 : ℂ) ^ 4 ≠ 0 :=
      fourWire_square_den_ne_zero (by simpa using hc 1) (by simpa using hc 2)
    have hy_w : ((x 2 : ℂ) + Complex.I * (x 0 : ℂ)) ^ 4 + 4 * (1 : ℂ) ^ 4 ≠ 0 :=
      fourWire_square_den_ne_zero (by simpa using hc 2) (by simpa using hc 0)
    have hz_w : ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 4 + 4 * (1 : ℂ) ^ 4 ≠ 0 :=
      fourWire_square_den_ne_zero (by simpa using hc 0) (by simpa using hc 1)
    have hcx := fourWireTransverse_complex_eq 1 1 hx_w
    have hcy := fourWireTransverse_complex_eq 1 1 hy_w
    have hcz := fourWireTransverse_complex_eq 1 1 hz_w
    have hwx : (x 1 : ℂ) + Complex.I * (x 2 : ℂ) = (d 1 : ℂ) + Complex.I * (d 2 : ℂ) := by
      apply Complex.ext <;> simp [x, trapP0]
    have hwy : (x 2 : ℂ) + Complex.I * (x 0 : ℂ) =
        Complex.I * (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ))) := by
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      apply Complex.ext
      · simp [x, trapP0]
      · simp [x, trapP0]
    have hwz : (x 0 : ℂ) + Complex.I * (x 1 : ℂ) =
        -(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)) := by
      apply Complex.ext <;> simp [x, trapP0]
    rw [hwx, fourWireHolo_eq_I_mul_gHolo] at hcx
    rw [hwy, fourWireHolo_I_mul_eq] at hcy
    rw [hwz, fourWireHolo_eq_I_mul_gHolo] at hcz
    have hx0 := congrArg Complex.re hcx
    have hx1 := congrArg Complex.im hcx
    have hy0 := congrArg Complex.re hcy
    have hy1 := congrArg Complex.im hcy
    have hz0 := congrArg Complex.re hcz
    have hz1 := congrArg Complex.im hcz
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      one_mul, sub_zero, zero_add, sub_self, zero_sub] at hx0 hx1 hy0 hy1 hz0 hz1
    have hB := cubeTrapField_def 1 1 trapB0 x
    rw [trapB, hB]
    refine ⟨?_, ?_, ?_⟩
    · change 0 + (fourWireTransverse 1 1 (x 2) (x 0) 1 +
          fourWireTransverse 1 1 (x 0) (x 1) 0) = _
      linarith [hy1, hz0]
    · change 0 + (fourWireTransverse 1 1 (x 0) (x 1) 1 +
          fourWireTransverse 1 1 (x 1) (x 2) 0) = _
      linarith [hz1, hx0]
    · change 3967 / 8200 + (fourWireTransverse 1 1 (x 1) (x 2) 1 +
          fourWireTransverse 1 1 (x 2) (x 0) 0) = _
      linarith [hx1, hy0]
  refine ⟨?_, ?_, ?_⟩
  · have hsum := hyi.neg_left.sub hzi
    refine hsum.congr' (hB_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.1]
    simp only [QJet2.eval, QJet2.sub, QJet2.neg, jgyIm, jgzIm, ta1, ta2]; ring
  · have hsum := hzr.neg_left.sub hxi
    refine hsum.congr' (hB_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.1]; simp only [QJet2.eval, QJet2.neg, jgzRe, ta0, ta1, ta2]; ring
  · have hsum := hyr.sub hxr
    refine hsum.congr' (hB_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.2]
    simp only [QJet2.eval, QJet2.add, QJet2.const, jgyRe, ta0, ta1, ta2]; ring

private lemma partialDeriv_trapB_jets :
    HasJet2 (fun x ↦ partialDeriv 0 trapB x 0) (jgpyIm.neg.sub jgpzIm) ∧
    HasJet2 (fun x ↦ partialDeriv 0 trapB x 1) jgpzRe.neg ∧
    HasJet2 (fun x ↦ partialDeriv 0 trapB x 2) jgpyRe ∧
    HasJet2 (fun x ↦ partialDeriv 1 trapB x 0) jgpzRe.neg ∧
    HasJet2 (fun x ↦ partialDeriv 1 trapB x 1) (jgpzIm.sub jgpxIm) ∧
    HasJet2 (fun x ↦ partialDeriv 1 trapB x 2) jgpxRe.neg ∧
    HasJet2 (fun x ↦ partialDeriv 2 trapB x 0) jgpyRe ∧
    HasJet2 (fun x ↦ partialDeriv 2 trapB x 1) jgpxRe.neg ∧
    HasJet2 (fun x ↦ partialDeriv 2 trapB x 2) (jgpxIm.add jgpyIm) := by
  obtain ⟨hzr, hzi, hyr, hyi, hxr, hxi⟩ := cubeTrap_gp_coord_jets
  have hpd_near : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      let gpz := cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)))
      let gpy := cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ)))
      let gpx := cubeTrap_gpHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ))
      partialDeriv 0 trapB (trapP0 + d) = !₂[-gpy.im - gpz.im, -gpz.re, gpy.re] ∧
      partialDeriv 1 trapB (trapP0 + d) = !₂[-gpz.re, gpz.im - gpx.im, -gpx.re] ∧
      partialDeriv 2 trapB (trapP0 + d) = !₂[gpy.re, -gpx.re, gpx.im + gpy.im] := by
    filter_upwards
      [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 1 / 2)]
      with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    have hc := trap_cube_mem_of_ball hd
    set x := trapP0 + d
    have hp := cubeTrapField_partialDerivs 1 1 trapB0 (fun k ↦ by simpa using hc k)
    have hwx : e2ToComplex !₂[x 1, x 2] = (d 1 : ℂ) + Complex.I * (d 2 : ℂ) := by
      rw [e2ToComplex_apply]; apply Complex.ext <;> simp [x, trapP0]
    have hwy : e2ToComplex !₂[x 2, x 0] =
        Complex.I * (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ))) := by
      rw [e2ToComplex_apply]; apply Complex.ext <;> simp [x, trapP0]
    have hwz : e2ToComplex !₂[x 0, x 1] =
        -(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ)) := by
      rw [e2ToComplex_apply]; apply Complex.ext <;> simp [x, trapP0]
    have hdx : fourWireHoloDeriv 1 1 (e2ToComplex !₂[x 1, x 2]) =
        Complex.I * cubeTrap_gpHolo ((d 1 : ℂ) + Complex.I * (d 2 : ℂ)) := by
      rw [hwx, fourWireHoloDeriv_eq_I_mul_gpHolo]
    have hdy : fourWireHoloDeriv 1 1 (e2ToComplex !₂[x 2, x 0]) =
        -Complex.I * cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) - Complex.I * (d 2 : ℂ))) := by
      rw [hwy, fourWireHoloDeriv_I_mul_eq]
    have hdz : fourWireHoloDeriv 1 1 (e2ToComplex !₂[x 0, x 1]) =
        Complex.I * cubeTrap_gpHolo (-(1 / 4 : ℂ) + ((d 0 : ℂ) + Complex.I * (d 1 : ℂ))) := by
      rw [hwz, fourWireHoloDeriv_eq_I_mul_gpHolo]
    have h1 := hp.2.1; have h2 := hp.2.2.1; have h3 := hp.2.2.2
    rw [hdy, hdz] at h1; rw [hdx, hdz] at h2; rw [hdx, hdy] at h3
    refine ⟨?_, ?_, ?_⟩
    · rw [trapB_eq, h1]; ext k; fin_cases k <;> simp; ring
    · rw [trapB_eq, h2]; ext k; fin_cases k <;> simp; ring
    · rw [trapB_eq, h3]; ext k; fin_cases k <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hyi.neg_left.sub hzi).congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.1]; simp [QJet2.eval, QJet2.sub, QJet2.neg, jgpyIm, jgpzIm, ta2, ta3]
    ring
  · refine hzr.neg_left.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.1]; simp [QJet2.eval, QJet2.neg, jgpzRe, ta1, ta2, ta3]; ring
  · refine hyr.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.1]; simp [QJet2.eval, jgpyRe, ta1, ta2, ta3]
  · refine hzr.neg_left.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.1]; simp [QJet2.eval, QJet2.neg, jgpzRe, ta1, ta2, ta3]; ring
  · refine (hzi.sub hxi).congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.1]; simp [QJet2.eval, QJet2.sub, jgpzIm, jgpxIm, ta2, ta3]; ring
  · refine hxr.neg_left.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.1]; simp [QJet2.eval, QJet2.neg, jgpxRe]; ring
  · refine hyr.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.2]; simp [QJet2.eval, jgpyRe, ta1, ta2, ta3]
  · refine hxr.neg_left.congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.2]; simp [QJet2.eval, QJet2.neg, jgpxRe]; ring
  · refine (hxi.add hyi).congr' (hpd_near.mono fun d hd ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [hd.2.2]; simp [QJet2.eval, QJet2.add, jgpxIm, jgpyIm, ta2, ta3]; ring

private noncomputable def jN2 : QJet2 :=
  ⟨16785409 / 67240000, -(5061008 / 26265625), 0, 0,
   924140453824 / 1103812890625, 12960395264 / 1103812890625,
   -(782582673344 / 1103812890625), 0, 0, -(77259087872 / 1103812890625)⟩

private noncomputable def jNormB : QJet2 :=
  ⟨4097 / 8200, -(20244032 / 104985625), 0, 0,
   59292666691732946688 / 74057575165684890625,
   3049504768 / 259530640625,
   -(3130330693376 / 4412020890625), 0, 0,
   -(309036351488 / 4412020890625)⟩

private noncomputable def jInvN4 : QJet2 :=
  ⟨4521217600000000 / 281749955297281,
   117155422429904896000000 / 4729288235396578172929, 0, 0,
   -(6267687587789538613432156160000 / 79383037310019841833085992961),
   -(419939738829455360000 / 278193425611563421937),
   431070076564689387520000 / 4729288235396578172929, 0, 0,
   42556629553260789760000 / 4729288235396578172929⟩

private noncomputable def jT0 : QJet2 :=
  ⟨9498696421097536 / 1159693418212890625,
   -(155069253337259703296 / 1188685753668212890625), 0, 0,
   188414670755709369976832 / 243680579501983642578125,
   64834857665928499402752 / 243680579501983642578125,
   591848356829325491703808 / 1218402897509918212890625, 0, 0,
   -(1225207224927281843544064 / 1218402897509918212890625)⟩

private noncomputable def jT1 : QJet2 :=
  ⟨10131448350769216 / 1159693418212890625,
   -(173414812382131190784 / 1188685753668212890625), 0, 0,
   1171386888064525759424512 / 1218402897509918212890625,
   345600304257831182268416 / 1218402897509918212890625,
   -(6344610685639547682816 / 243680579501983642578125), 0, 0,
   -(1983175012849480105984 / 1218402897509918212890625)⟩

private noncomputable def jT2 : QJet2 :=
  ⟨10131448350769216 / 1159693418212890625,
   -(173414812382131190784 / 1188685753668212890625), 0, 0,
   1171386888064525759424512 / 1218402897509918212890625,
   -(991587506424740052992 / 1218402897509918212890625),
   -(297398830436784510605312 / 1218402897509918212890625), 0, 0,
   -(12689221371279095365632 / 243680579501983642578125)⟩

private noncomputable def jNumSum : QJet2 :=
  ⟨29761593122635968 / 1159693418212890625,
   -(501898878101522084864 / 1188685753668212890625), 0, 0,
   3284847129907598368733184 / 1218402897509918212890625,
   668783005081048939229184 / 1218402897509918212890625,
   262726472964343242684416 / 1218402897509918212890625, 0, 0,
   -(1290636506796526800478208 / 1218402897509918212890625)⟩

private noncomputable def jVgeom : QJet2 :=
  ⟨30475871357579231232 / 296013546784205850625,
   -(7817323492601175089912386420736 / 5092926163621368191506868890625), 0, 0,
   674202245092307774236286857133114091634688 /
     87624019879765225889883948654479812890625,
   26928607124018246364720191766528 / 12282939571086829167751860265625,
   1513719278340447828290159169765376 / 1044049863542380479258908122578125, 0, 0,
   -(21882413449228400031353553935138816 / 5220249317711902396294540612890625)⟩

private noncomputable def jV : QJet2 :=
  ⟨-(4843039225112582794975232 / 1250065208069701307189375), 0, 0, 0,
   488854854489001050100644773445723412655767552 /
     370036235952248548932979915167868249837109375,
   2756492167614864680079383855104 / 1313349759228229935865837109375,
   9321648095112228764325223858176 / 1313349759228229935865837109375, 0, 0,
   -(284357978631509865660416 / 78243536349232237109375)⟩

private lemma normSq_trapB_jet : HasJet2 (fun x ↦ ‖trapB x‖ ^ 2) jN2 := by
  obtain ⟨hb0, hb1, hb2⟩ := trapB_jets
  let j0 := jgyIm.neg.sub jgzIm
  let j1 := jgzRe.neg
  let j2 := (QJet2.const (3967 / 8200)).add jgyRe
  have hsq : HasJet2 (fun x ↦ trapB x 0 ^ 2 + trapB x 1 ^ 2 + trapB x 2 ^ 2)
      (((j0.mul j0).add (j1.mul j1)).add (j2.mul j2)) :=
    ((hb0.sq).add (hb1.sq)).add (hb2.sq)
  have heq : (((j0.mul j0).add (j1.mul j1)).add (j2.mul j2)) = jN2 := by
    ext <;> dsimp only [j0, j1, j2, jN2, jgzRe, jgzIm, jgyRe, jgyIm, QJet2.add, QJet2.sub,
      QJet2.neg, QJet2.mul, QJet2.const, ta0, ta1, ta2] <;> norm_num
  rw [heq] at hsq
  refine hsq.congr_nhds (Eventually.of_forall fun d ↦ ?_)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_trapB_jet : HasJet2 (fun x ↦ ‖trapB x‖) jNormB := by
  have hsqrt := normSq_trapB_jet.sqrt (s₀ := 4097 / 8200) (by norm_num) (by dsimp [jN2]; norm_num)
  have heq : jN2.sqrtJet (4097 / 8200) = jNormB := by
    ext <;> dsimp only [jN2, jNormB, QJet2.sqrtJet, QJet2.subConst, QJet2.add, QJet2.sub,
      QJet2.smul, QJet2.mul, QJet2.const] <;> norm_num
  rw [heq] at hsqrt
  refine hsqrt.congr_nhds (Eventually.of_forall fun d ↦ ?_)
  rw [Real.sqrt_sq (norm_nonneg _)]

private lemma inv_norm4_trapB_jet : HasJet2 (fun x ↦ (‖trapB x‖ ^ 4)⁻¹) jInvN4 := by
  have hinv := normSq_trapB_jet.invSq (c₀ := 16785409 / 67240000) (by norm_num) rfl
  have heq : jN2.invSqJet (16785409 / 67240000) = jInvN4 := by
    ext <;> dsimp only [jN2, jInvN4, QJet2.invSqJet, QJet2.subConst, QJet2.add, QJet2.sub,
      QJet2.smul, QJet2.mul, QJet2.const] <;> norm_num
  rw [heq] at hinv
  refine hinv.congr_nhds (Eventually.of_forall fun d ↦ ?_)
  rw [show (‖trapB (trapP0 + d)‖ ^ 2) ^ 2 = ‖trapB (trapP0 + d)‖ ^ 4 by ring]

private lemma geomNumSum_jet :
    HasJet2 (fun x ↦ ∑ i : Fin 3,
      (‖partialDeriv i trapB x‖ ^ 2 * ‖trapB x‖ ^ 2 - ⟪trapB x, partialDeriv i trapB x⟫_ℝ ^ 2))
      jNumSum := by
  obtain ⟨hb0, hb1, hb2⟩ := trapB_jets
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := partialDeriv_trapB_jets
  let jB0 := jgyIm.neg.sub jgzIm
  let jB1 := jgzRe.neg
  let jB2 := (QJet2.const (3967 / 8200)).add jgyRe
  let jd00 := jgpyIm.neg.sub jgpzIm
  let jd01 := jgpzRe.neg
  let jd02 := jgpyRe
  let jd10 := jgpzRe.neg
  let jd11 := jgpzIm.sub jgpxIm
  let jd12 := jgpxRe.neg
  let jd20 := jgpyRe
  let jd21 := jgpxRe.neg
  let jd22 := jgpxIm.add jgpyIm
  have hT0_raw :
      HasJet2 (fun x ↦ ‖partialDeriv 0 trapB x‖ ^ 2 * ‖trapB x‖ ^ 2 -
        ⟪trapB x, partialDeriv 0 trapB x⟫_ℝ ^ 2)
      (((((jd00.mul jd00).add (jd01.mul jd01)).add (jd02.mul jd02)).mul jN2).sub
        ((((jB0.mul jd00).add (jB1.mul jd01)).add (jB2.mul jd02)).mul
          (((jB0.mul jd00).add (jB1.mul jd01)).add (jB2.mul jd02)))) := by
    have hnsq := ((h00.sq).add (h01.sq)).add (h02.sq)
    have hdot := ((hb0.mul h00).add (hb1.mul h01)).add (hb2.mul h02)
    have hcomb := (hnsq.mul normSq_trapB_jet).sub hdot.sq
    refine hcomb.congr_nhds (Eventually.of_forall fun d ↦ ?_)
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hT1_raw :
      HasJet2 (fun x ↦ ‖partialDeriv 1 trapB x‖ ^ 2 * ‖trapB x‖ ^ 2 -
        ⟪trapB x, partialDeriv 1 trapB x⟫_ℝ ^ 2)
      (((((jd10.mul jd10).add (jd11.mul jd11)).add (jd12.mul jd12)).mul jN2).sub
        ((((jB0.mul jd10).add (jB1.mul jd11)).add (jB2.mul jd12)).mul
          (((jB0.mul jd10).add (jB1.mul jd11)).add (jB2.mul jd12)))) := by
    have hnsq := ((h10.sq).add (h11.sq)).add (h12.sq)
    have hdot := ((hb0.mul h10).add (hb1.mul h11)).add (hb2.mul h12)
    have hcomb := (hnsq.mul normSq_trapB_jet).sub hdot.sq
    refine hcomb.congr_nhds (Eventually.of_forall fun d ↦ ?_)
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hT2_raw :
      HasJet2 (fun x ↦ ‖partialDeriv 2 trapB x‖ ^ 2 * ‖trapB x‖ ^ 2 -
        ⟪trapB x, partialDeriv 2 trapB x⟫_ℝ ^ 2)
      (((((jd20.mul jd20).add (jd21.mul jd21)).add (jd22.mul jd22)).mul jN2).sub
        ((((jB0.mul jd20).add (jB1.mul jd21)).add (jB2.mul jd22)).mul
          (((jB0.mul jd20).add (jB1.mul jd21)).add (jB2.mul jd22)))) := by
    have hnsq := ((h20.sq).add (h21.sq)).add (h22.sq)
    have hdot := ((hb0.mul h20).add (hb1.mul h21)).add (hb2.mul h22)
    have hcomb := (hnsq.mul normSq_trapB_jet).sub hdot.sq
    refine hcomb.congr_nhds (Eventually.of_forall fun d ↦ ?_)
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hT0_eq :
      (((((jd00.mul jd00).add (jd01.mul jd01)).add (jd02.mul jd02)).mul jN2).sub
        ((((jB0.mul jd00).add (jB1.mul jd01)).add (jB2.mul jd02)).mul
          (((jB0.mul jd00).add (jB1.mul jd01)).add (jB2.mul jd02)))) = jT0 := by
    ext <;> dsimp only [jB0, jB1, jB2, jd00, jd01, jd02, jN2, jT0, jgzRe, jgzIm, jgyRe, jgyIm,
      jgpzRe, jgpzIm, jgpyRe, jgpyIm, QJet2.add, QJet2.sub, QJet2.neg, QJet2.mul, QJet2.const,
      ta0, ta1, ta2, ta3] <;> norm_num
  have hT1_eq :
      (((((jd10.mul jd10).add (jd11.mul jd11)).add (jd12.mul jd12)).mul jN2).sub
        ((((jB0.mul jd10).add (jB1.mul jd11)).add (jB2.mul jd12)).mul
          (((jB0.mul jd10).add (jB1.mul jd11)).add (jB2.mul jd12)))) = jT1 := by
    ext <;> dsimp only [jB0, jB1, jB2, jd10, jd11, jd12, jN2, jT1, jgzRe, jgzIm, jgyRe, jgyIm,
      jgpzRe, jgpzIm, jgpxRe, jgpxIm, QJet2.add, QJet2.sub, QJet2.neg, QJet2.mul, QJet2.const,
      ta0, ta1, ta2, ta3] <;> norm_num
  have hT2_eq :
      (((((jd20.mul jd20).add (jd21.mul jd21)).add (jd22.mul jd22)).mul jN2).sub
        ((((jB0.mul jd20).add (jB1.mul jd21)).add (jB2.mul jd22)).mul
          (((jB0.mul jd20).add (jB1.mul jd21)).add (jB2.mul jd22)))) = jT2 := by
    ext <;> dsimp only [jB0, jB1, jB2, jd20, jd21, jd22, jN2, jT2, jgzRe, jgzIm, jgyRe, jgyIm,
      jgpyRe, jgpyIm, jgpxRe, jgpxIm, QJet2.add, QJet2.sub, QJet2.neg, QJet2.mul, QJet2.const,
      ta0, ta1, ta2, ta3] <;> norm_num
  rw [hT0_eq] at hT0_raw
  rw [hT1_eq] at hT1_raw
  rw [hT2_eq] at hT2_raw
  have hsum := (hT0_raw.add hT1_raw).add hT2_raw
  have hsum_eq : (jT0.add jT1).add jT2 = jNumSum := by
    ext <;> dsimp only [jT0, jT1, jT2, jNumSum, QJet2.add] <;> norm_num
  rw [hsum_eq] at hsum
  refine hsum.congr_nhds (Eventually.of_forall fun d ↦ ?_)
  rw [Fin.sum_univ_three]

private lemma trapB_nonzero_near :
    ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), trapB (trapP0 + d) ≠ 0 := by
  have htend : Tendsto (fun d ↦ ‖trapB (trapP0 + d)‖ - jNormB.c) (𝓝 0) (𝓝 0) :=
    (hasJet2_subConst_isBigO_norm norm_trapB_jet).trans_tendsto tendsto_norm_zero
  have hball : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Metric.ball (0 : ℝ) (1 / 4) :=
    Metric.ball_mem_nhds 0 (by norm_num)
  filter_upwards [htend.eventually hball] with d hd
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hd
  have hc : jNormB.c = 4097 / 8200 := rfl
  have hmin : (1 / 8 : ℝ) < ‖trapB (trapP0 + d)‖ := by
    have hlt := (abs_lt.mp hd).1
    linarith [hc]
  exact norm_ne_zero_iff.mp (by linarith)

private lemma trapV_jet :
    HasJet2 (fun x ↦ dynPotential trapMu trapB x + geomScalarPotentialBloch 1 trapB x) jV := by
  have hvgeom_raw := (geomNumSum_jet.mul inv_norm4_trapB_jet).smul (1 / 4)
  have hvgeom_eq : (jNumSum.mul jInvN4).smul (1 / 4) = jVgeom := by
    ext <;> dsimp only [jNumSum, jInvN4, jVgeom, QJet2.smul, QJet2.mul] <;> norm_num
  rw [hvgeom_eq] at hvgeom_raw
  have hvgeom : HasJet2 (geomScalarPotentialBloch 1 trapB) jVgeom := by
    refine hvgeom_raw.congr_nhds ?_
    filter_upwards
      [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 1 / 2),
        trapB_nonzero_near] with d hd hBx
    rw [Metric.mem_ball, dist_zero_right] at hd
    have hc := trap_cube_mem_of_ball hd
    set x := trapP0 + d
    have hdiff := (cubeTrapField_partialDerivs 1 1 trapB0 (fun k ↦ by simpa using hc k)).1
    rw [← trapB_eq] at hdiff
    rw [geomScalarPotentialBloch_def]
    simp_rw [norm_sq_partialDeriv_unitVec hdiff hBx]
    rw [← Finset.sum_div, mul_div_assoc', ← mul_one_div, one_div]
    ring
  have hvdyn : HasJet2 (dynPotential trapMu trapB) (jNormB.smul (-trapMu)) := by
    refine (norm_trapB_jet.smul (-trapMu)).congr_nhds (Eventually.of_forall fun d ↦ ?_)
    rw [dynPotential_def]
  have hV_raw := hvdyn.add hvgeom
  have hV_eq : (jNormB.smul (-trapMu)).add jVgeom = jV := by
    ext <;> dsimp only [jNormB, jVgeom, jV, trapMu, QJet2.add, QJet2.smul] <;> norm_num
  rwa [hV_eq] at hV_raw

private lemma jV_quad_bounds (d : EuclideanSpace ℝ (Fin 3)) :
    ‖d‖ ^ 2 ≤ jV.eval d - jV.c ∧ jV.eval d - jV.c ≤ (19 / 2 : ℝ) * ‖d‖ ^ 2 := by
  have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have heval : jV.eval d - jV.c =
      jV.q00 * d 0 ^ 2 + jV.q11 * d 1 ^ 2 + jV.q22 * d 2 ^ 2 + jV.q12 * (d 1 * d 2) := by
    have hg0 : jV.g0 = 0 := rfl
    have hg1 : jV.g1 = 0 := rfl
    have hg2 : jV.g2 = 0 := rfl
    have hq01 : jV.q01 = 0 := rfl
    have hq02 : jV.q02 = 0 := rfl
    dsimp only [QJet2.eval]; rw [hg0, hg1, hg2, hq01, hq02]; ring
  have hq00_low : 1 ≤ jV.q00 := by dsimp [jV]; norm_num
  have hq00_high : jV.q00 ≤ 19 / 2 := by dsimp [jV]; norm_num
  have hA_low : (0 : ℝ) < jV.q11 - 1 := by dsimp [jV]; norm_num
  have hdisc_low : 0 ≤ 4 * (jV.q11 - 1) * (jV.q22 - 1) - jV.q12 ^ 2 := by
    dsimp [jV]; norm_num
  have hA_high : (0 : ℝ) < 19 / 2 - jV.q11 := by dsimp [jV]; norm_num
  have hdisc_high : 0 ≤ 4 * (19 / 2 - jV.q11) * (19 / 2 - jV.q22) - jV.q12 ^ 2 := by
    dsimp [jV]; norm_num
  have hlow12 : 0 ≤ (jV.q11 - 1) * d 1 ^ 2 + jV.q12 * (d 1 * d 2) + (jV.q22 - 1) * d 2 ^ 2 := by
    have hmul : 4 * (jV.q11 - 1) *
        ((jV.q11 - 1) * d 1 ^ 2 + jV.q12 * (d 1 * d 2) + (jV.q22 - 1) * d 2 ^ 2) =
        (2 * (jV.q11 - 1) * d 1 + jV.q12 * d 2) ^ 2 +
          (4 * (jV.q11 - 1) * (jV.q22 - 1) - jV.q12 ^ 2) * d 2 ^ 2 := by ring
    have hnn : 0 ≤ 4 * (jV.q11 - 1) *
        ((jV.q11 - 1) * d 1 ^ 2 + jV.q12 * (d 1 * d 2) + (jV.q22 - 1) * d 2 ^ 2) := by
      rw [hmul]; positivity
    nlinarith [hA_low]
  have hhigh12 :
      0 ≤ (19 / 2 - jV.q11) * d 1 ^ 2 - jV.q12 * (d 1 * d 2) + (19 / 2 - jV.q22) * d 2 ^ 2 := by
    have hmul : 4 * (19 / 2 - jV.q11) *
        ((19 / 2 - jV.q11) * d 1 ^ 2 - jV.q12 * (d 1 * d 2) + (19 / 2 - jV.q22) * d 2 ^ 2) =
        (2 * (19 / 2 - jV.q11) * d 1 - jV.q12 * d 2) ^ 2 +
          (4 * (19 / 2 - jV.q11) * (19 / 2 - jV.q22) - jV.q12 ^ 2) * d 2 ^ 2 := by ring
    have hnn : 0 ≤ 4 * (19 / 2 - jV.q11) *
        ((19 / 2 - jV.q11) * d 1 ^ 2 - jV.q12 * (d 1 * d 2) + (19 / 2 - jV.q22) * d 2 ^ 2) := by
      rw [hmul]; positivity
    nlinarith [hA_high]
  rw [hnorm, heval]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (d 0)]
  · nlinarith [sq_nonneg (d 0)]

/-- **Section 7 12-Wire Cube Trap Strict 3D Local Minimum (`mainclean.tex:543-560`)**:
For unit half-side `b = 1`, unit current `I = 1`, `coeff = 1`, axial bias
`B₀ = (0, 0, 3967 / 8200)`, and magnetic moment
`μ = 39773910638845119107743744 / 4996602104840552444443775 > 0`, the total effective potential
`V(x) = V_dyn(x) + V_geom(x)` attains a strict 3D local minimum at `p₀ = (-1 / 4, 0, 0)` strictly
inside the open cube `(-1, 1)³`, with nonvanishing magnetic field near `p₀` and two-sided
quadratic bounds `(1 / 2) ‖x - p₀‖² ≤ V x - V p₀ ≤ 10 ‖x - p₀‖²` (spherical-topology
equipotentials), contrasting with Wing's theorem (`cubeTrap_wing_no_strictLocalMin`). -/
theorem cubeTrap_strictLocalMin :
    let B₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 3967 / 8200]
    let μ : ℝ := 39773910638845119107743744 / 4996602104840552444443775
    let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / 4 : ℝ), 0, 0]
    let B := cubeTrapField 1 1 B₀
    let V : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ dynPotential μ B x + geomScalarPotentialBloch 1 B x
    0 < μ ∧
    (∀ k : Fin 3, |p₀ k| < 1) ∧
    B p₀ ≠ 0 ∧
    (∀ᶠ x in 𝓝 p₀, B x ≠ 0) ∧
    (∀ᶠ x in 𝓝 p₀, (1 / 2 : ℝ) * ‖x - p₀‖ ^ 2 ≤ V x - V p₀ ∧
      V x - V p₀ ≤ 10 * ‖x - p₀‖ ^ 2) ∧
    (∀ᶠ x in 𝓝[≠] p₀, V p₀ < V x) ∧
    ¬ (∀ᶠ y in 𝓝[≠] p₀, dynPotential μ B p₀ < dynPotential μ B y) := by
  intro B₀ μ p₀ B V
  have hB₀ : B₀ = trapB0 := rfl
  have hμ_eq : μ = trapMu := rfl
  have hp₀ : p₀ = trapP0 := rfl
  have hB : B = trapB := by rw [trapB_eq]; dsimp [B]; rw [hB₀]
  let V' : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ dynPotential trapMu trapB x + geomScalarPotentialBloch 1 trapB x
  have hV_eq : V = V' := by dsimp [V, V']; rw [hB, hμ_eq]
  have hμ_pos : 0 < μ := by dsimp [μ]; norm_num
  have hcube : ∀ k : Fin 3, |p₀ k| < 1 := fun k ↦ by
    fin_cases k <;> simp [p₀]; norm_num
  have hbound : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      |V' (trapP0 + d) - jV.eval d| ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    filter_upwards [trapV_jet.bound (by norm_num : (0 : ℝ) < 1 / 2)] with d hd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hd
    exact hd
  have hV0 : V' trapP0 = jV.c := by
    have hd0 := hbound.self_of_nhds
    simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hd0
    have hev0 : jV.eval 0 = jV.c := by simp [QJet2.eval]
    rw [hev0] at hd0
    linarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2]
  have hsub_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - trapP0) (𝓝 trapP0) (𝓝 0) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x - trapP0 :=
      continuous_id.sub continuous_const
    have ht := hcont.tendsto trapP0
    rw [sub_self] at ht
    exact ht
  have hB_nhds : ∀ᶠ x in 𝓝 trapP0, trapB x ≠ 0 := by
    filter_upwards [hsub_tend.eventually trapB_nonzero_near] with x hx
    simpa [add_sub_cancel] using hx
  have hB_p0 : trapB trapP0 ≠ 0 := hB_nhds.self_of_nhds
  have hV_quad : ∀ᶠ x in 𝓝 trapP0,
      (1 / 2 : ℝ) * ‖x - trapP0‖ ^ 2 ≤ V' x - V' trapP0 ∧
      V' x - V' trapP0 ≤ 10 * ‖x - trapP0‖ ^ 2 := by
    filter_upwards [hsub_tend.eventually hbound] with x hx
    have hq := jV_quad_bounds (x - trapP0)
    have hadd : trapP0 + (x - trapP0) = x := add_sub_cancel trapP0 x
    rw [hadd] at hx
    have habs := abs_le.mp hx
    rw [hV0]
    exact ⟨by linarith [hq.1, habs.1], by linarith [hq.2, habs.2]⟩
  have hV_min : ∀ᶠ x in 𝓝[≠] trapP0, V' trapP0 < V' x := by
    have hne : ∀ᶠ x in 𝓝[≠] trapP0, x ≠ trapP0 := eventually_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (hV_quad.mono fun x hx ↦ hx.1), hne] with x hx hne_x
    have hpos : 0 < ‖x - trapP0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)
    have hqpos : 0 < (1 / 2 : ℝ) * ‖x - trapP0‖ ^ 2 := by positivity
    linarith
  have hwing := cubeTrap_wing_no_strictLocalMin hμ_pos 1 1 B₀
    (fun k ↦ by simpa using hcube k)
  have hB' : cubeTrapField 1 1 B₀ = trapB := hB
  rw [hB', hp₀] at hwing
  rw [hB, hp₀, hV_eq]
  exact ⟨hμ_pos, hcube, hB_p0, hB_nhds, hV_quad, hV_min, hwing⟩

end CubeTrapMinimum

end Papers.arxiv_2208_03001
