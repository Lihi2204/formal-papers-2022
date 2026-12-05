module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Subadditive.SemiMultiplicative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Foundations for Differential Inequalities with $\varphi$-Laplacian

Core geometric, functional-analytic, and weak-solution definitions for A. A. Kon'kov's paper
*On Blow-up Conditions for Solutions of Differential Inequalities with $\varphi$-Laplacian*
(`arXiv:2212.13493`), built on `EuclideanSpace ℝ (Fin n)` and `TauCeti.W1p` / `TauCeti.W1p0`.

## Main declarations

* `Papers.«arxiv-2212.13493».openBallOpens`, `Papers.«arxiv-2212.13493».omegaBall`,
  `Papers.«arxiv-2212.13493».omegaAnnulus`, `Papers.«arxiv-2212.13493».IsUnboundedOpen`:
  Euclidean ball, truncated domain, annular slice $\Omega_{r,\sigma}$, and unboundedness.
* `Papers.«arxiv-2212.13493».phiLaplaceVec`, `Papers.«arxiv-2212.13493».IsPhiProfile`,
  `Papers.«arxiv-2212.13493».phiInv`: $\varphi$-Laplace vector flux, strict vector monotonicity
  (1.4), and canonical inverse $\varphi^{-1}$.
* `Papers.«arxiv-2212.13493».MemLploc`, `Papers.«arxiv-2212.13493».MemW11loc`,
  `Papers.«arxiv-2212.13493».IsCompactSupportTestFun`,
  `Papers.«arxiv-2212.13493».IsNonnegCompactTestFun`: local Lebesgue and Sobolev spaces and
  compactly supported $\mathring{W}_1^1(\Omega) \cap L_\infty(\Omega)$ test functions.
* `Papers.«arxiv-2212.13493».IsWeakPhiSuperSol`, `Papers.«arxiv-2212.13493».IsWeakPhiSubSol`,
  `Papers.«arxiv-2212.13493».IsWeakPhiSol`, `Papers.«arxiv-2212.13493».VanishesOnBoundary`,
  `Papers.«arxiv-2212.13493».LeOnBoundary`: weak solutions of $\mathcal{L}_\varphi u \ge F$,
  $\le$, $=$, and weak Dirichlet boundary conditions (1.2) and (3.1).
* `Papers.«arxiv-2212.13493».memLploc_phi_norm_grad`: Remark 1 local integrability of
  $\varphi(|\nabla u|)$.
* `Papers.«arxiv-2212.13493».IsKonkovSystem`, `Papers.«arxiv-2212.13493».etaTransform`,
  `Papers.«arxiv-2212.13493».etaInv`, `Papers.«arxiv-2212.13493».thm21SourceIntegrand`,
  `Papers.«arxiv-2212.13493».thm22SourceIntegrand`, `Papers.«arxiv-2212.13493».lemma_3_5`,
  `Papers.«arxiv-2212.13493».not_isAlmostSemiAdditive_mul_erratum`:
  standing assumptions (1.5)–(1.11), Remark 2 zero-guard conventions, Lemma 3.5, and Section 1
  erratum counterexample.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 1 (`\label{1.1}`, `\label{1.2}`, `\label{1.3}`, `\label{1.4}`, `\label{1.5}`,
  `\label{1.6}`, `\label{1.7}`, `\label{1.8}`, `\label{1.10}`, `\label{1.11}`):
  `IsUnboundedOpen`, `omegaAnnulus`, `phiLaplaceVec`, `IsPhiProfile`, `phiInv`, `MemLploc`,
  `MemW11loc`, `IsWeakPhiSuperSol`, `IsWeakPhiSubSol`, `IsWeakPhiSol`, `VanishesOnBoundary`,
  `IsKonkovSystem`, `etaTransform`, `etaInv`.
* Remark 1 (`main.tex:378-441`): `memLploc_phi_norm_grad`.
* Remark 2 (`main.tex:675-677`): `thm21SourceIntegrand`, `thm22SourceIntegrand`.
* Section 3 boundary inequality (`\label{3.1}`): `LeOnBoundary`.
* Lemma 3.5 (`\label{l3.5}`, `\label{l3.5.1}`): `lemma_3_5`.

## Formalization notes

In Section 1 (`main.tex:457` and `main.tex:468`), the narrative definitions of semi-additivity
and almost semi-additivity write $G(t_1 t_2)$ instead of $G(t_1 + t_2)$ on the right-hand side
(`not_isAlmostSemiAdditive_mul_erratum`); the exact additive definitions via $G(t) = \ln g(e^t)$
are provided in `PaperLib.Analysis.Subadditive.SemiMultiplicative`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

/-! ### 1. Euclidean domains, balls, and annular slices -/

section DomainGeometry

variable {n : ℕ}

/-- Open ball $B_r \subset \mathbb{R}^n$ centered at the origin as an `Opens` object. -/
noncomputable def openBallOpens (r : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

@[simp, grind =] theorem coe_openBallOpens (r : ℝ) :
    (openBallOpens (n := n) r : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 r := rfl

/-- Truncated domain $\Omega \cap B_r$ as an `Opens` object. -/
noncomputable def omegaBall (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  Ω ⊓ openBallOpens r

@[simp, grind =] theorem coe_omegaBall (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) =
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r := rfl

/-- Annular slice $\Omega_{r,\sigma} = \Omega \cap B_{\sigma r} \setminus \overline{B_{r/\sigma}}$
for $r > 0$ and $\sigma > 1$. -/
noncomputable def omegaAnnulus (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 (σ * r)) \ Metric.closedBall 0 (r / σ)

theorem omegaAnnulus_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (r σ : ℝ) :
    omegaAnnulus Ω r σ =
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 (σ * r)) \
        Metric.closedBall 0 (r / σ) := rfl

@[simp, grind =] theorem mem_omegaAnnulus_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {r σ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ omegaAnnulus Ω r σ ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ ‖x‖ < σ * r ∧ r / σ < ‖x‖ := by
  simp [omegaAnnulus, dist_zero_right, and_assoc]

/-- An open set $\Omega \subset \mathbb{R}^n$ is unbounded and nonempty. -/
def IsUnboundedOpen (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    ∀ R : ℝ, ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), R < ‖x‖

theorem isUnboundedOpen_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsUnboundedOpen Ω = ((Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      ∀ R : ℝ, ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), R < ‖x‖) := rfl

@[simp, grind =] theorem isUnboundedOpen_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedOpen Ω ↔ (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      ∀ R : ℝ, ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), R < ‖x‖ := Iff.rfl

theorem isUnboundedOpen_top [NeZero n] :
    IsUnboundedOpen (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨⟨0, Set.mem_univ _⟩, fun R ↦ ?_⟩
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨(max R 0 + 1) • EuclideanSpace.single i0 1, Set.mem_univ _, ?_⟩
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_of_nonneg (by positivity)]
  linarith [le_max_left R 0]

end DomainGeometry

/-! ### 2. The $\varphi$-Laplacian flux, strict monotonicity (1.4), and $\varphi^{-1}$ -/

section PhiProfile

variable {n : ℕ}

/-- The $\varphi$-Laplacian vector flux $\frac{\varphi(|\xi|)}{|\xi|}\xi$ on $\mathbb{R}^n$,
taking the value $0$ at $\xi = 0$. -/
noncomputable def phiLaplaceVec (φ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (φ ‖ξ‖ / ‖ξ‖) • ξ

theorem phiLaplaceVec_def (φ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    phiLaplaceVec φ ξ = (φ ‖ξ‖ / ‖ξ‖) • ξ := rfl

@[simp, grind =] theorem phiLaplaceVec_zero (φ : ℝ → ℝ) :
    phiLaplaceVec (n := n) φ 0 = 0 := by
  simp [phiLaplaceVec]

theorem norm_phiLaplaceVec {φ : ℝ → ℝ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hφ0 : φ 0 = 0) (hφ_nn : ∀ t, 0 ≤ t → 0 ≤ φ t) :
    ‖phiLaplaceVec φ ξ‖ = φ ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [hφ0]
  · rw [phiLaplaceVec_def, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (hφ_nn _ (norm_nonneg ξ)), abs_of_nonneg (norm_nonneg ξ),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hξ)]

theorem inner_phiLaplaceVec_self (φ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (phiLaplaceVec φ ξ) ξ = φ ‖ξ‖ * ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [phiLaplaceVec_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hξ]

/-- Standing conditions on $\varphi : [0, \infty) \to [0, \infty)$ in Section 1: strictly increasing
bijection of $[0, \infty)$ onto $[0, \infty)$ satisfying strict vector monotonicity (1.4). -/
def IsPhiProfile (n : ℕ) (φ : ℝ → ℝ) : Prop :=
  StrictMonoOn φ (Ici 0) ∧ BijOn φ (Ici 0) (Ici 0) ∧
    ∀ ξ ζ : EuclideanSpace ℝ (Fin n), ξ ≠ ζ →
      0 < inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ)

theorem isPhiProfile_def (n : ℕ) (φ : ℝ → ℝ) :
    IsPhiProfile n φ = (StrictMonoOn φ (Ici 0) ∧ BijOn φ (Ici 0) (Ici 0) ∧
      ∀ ξ ζ : EuclideanSpace ℝ (Fin n), ξ ≠ ζ →
        0 < inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ)) := rfl

@[simp, grind =] theorem isPhiProfile_iff {n : ℕ} {φ : ℝ → ℝ} :
    IsPhiProfile n φ ↔ StrictMonoOn φ (Ici 0) ∧ BijOn φ (Ici 0) (Ici 0) ∧
      ∀ ξ ζ : EuclideanSpace ℝ (Fin n), ξ ≠ ζ →
        0 < inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ) := Iff.rfl

theorem IsPhiProfile.strictMonoOn_Ici {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    StrictMonoOn φ (Ici 0) := h.1

theorem IsPhiProfile.bijOn_Ici {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    BijOn φ (Ici 0) (Ici 0) := h.2.1

theorem IsPhiProfile.strictMono_vec {φ : ℝ → ℝ} (h : IsPhiProfile n φ)
    {ξ ζ : EuclideanSpace ℝ (Fin n)} (hne : ξ ≠ ζ) :
    0 < inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ) := h.2.2 ξ ζ hne

theorem IsPhiProfile.nonneg_vec {φ : ℝ → ℝ} (h : IsPhiProfile n φ)
    (ξ ζ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ (phiLaplaceVec φ ξ - phiLaplaceVec φ ζ) (ξ - ζ) := by
  by_cases hne : ξ = ζ
  · subst hne; simp
  · exact (h.strictMono_vec hne).le

theorem IsPhiProfile.map_zero {φ : ℝ → ℝ} (h : IsPhiProfile n φ) : φ 0 = 0 := by
  obtain ⟨t, ht0, hteq⟩ := h.bijOn_Ici.surjOn (mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le (mem_Ici.mp ht0) with hpos | rfl
  · have hlt := h.strictMonoOn_Ici (mem_Ici.mpr le_rfl) ht0 hpos
    have h0_nn : 0 ≤ φ 0 := mem_Ici.mp (h.bijOn_Ici.mapsTo (mem_Ici.mpr le_rfl))
    linarith
  · exact hteq

theorem IsPhiProfile.map_pos {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t := by
  rw [← h.map_zero]
  exact h.strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht

theorem IsPhiProfile.map_nonneg {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t :=
  mem_Ici.mp (h.bijOn_Ici.mapsTo (mem_Ici.mpr ht))

theorem IsPhiProfile.strictMonoOn_Ioi {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    StrictMonoOn φ (Ioi 0) :=
  h.strictMonoOn_Ici.mono Ioi_subset_Ici_self

theorem IsPhiProfile.bijOn_Ioi {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    BijOn φ (Ioi 0) (Ioi 0) := by
  refine ⟨fun _ ht ↦ h.map_pos ht, h.strictMonoOn_Ioi.injOn, fun y hy ↦ ?_⟩
  obtain ⟨t, ht0, rfl⟩ := h.bijOn_Ici.surjOn (Ioi_subset_Ici_self hy)
  rcases lt_or_eq_of_le (mem_Ici.mp ht0) with hpos | rfl
  · exact ⟨t, hpos, rfl⟩
  · simp [h.map_zero] at hy

theorem IsPhiProfile.continuousOn_Ioi {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    ContinuousOn φ (Ioi 0) :=
  Subadditive.continuousOn_Ioi_of_bijOn_of_strictMonoOn h.bijOn_Ioi h.strictMonoOn_Ioi

theorem IsPhiProfile.continuousOn_Ici {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    ContinuousOn φ (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨y, hy_pos, hy_eq⟩ := h.bijOn_Ioi.surjOn (half_pos hε)
    refine ⟨y, hy_pos, fun z hz hdist ↦ ?_⟩
    rw [h.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (h.map_nonneg (mem_Ici.mp hz))]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.mp hz)] at hdist
    have hle := h.strictMonoOn_Ici.monotoneOn hz (mem_Ici.mpr hy_pos.le) hdist.le
    rw [hy_eq] at hle
    linarith
  · exact ((h.continuousOn_Ioi x hx_pos).continuousAt
      (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt

/-- Canonical zero-extended inverse $\varphi^{-1} : \mathbb{R} \to \mathbb{R}$ of a profile
$\varphi : [0, \infty) \to [0, \infty)$, equal to the unique positive preimage on $(0, \infty)$ and
to $0$ on $(-\infty, 0]$. -/
noncomputable def phiInv (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Function.invFunOn φ (Ioi 0) t else 0

theorem phiInv_def (φ : ℝ → ℝ) (t : ℝ) :
    phiInv φ t = if 0 < t then Function.invFunOn φ (Ioi 0) t else 0 := rfl

@[simp, grind =] theorem phiInv_of_nonpos (φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    phiInv φ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

theorem phiInv_zero (φ : ℝ → ℝ) : phiInv φ 0 = 0 :=
  phiInv_of_nonpos φ le_rfl

theorem phiInv_pos {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {t : ℝ} (ht : 0 < t) :
    0 < phiInv φ t := by
  rw [phiInv_def, ite_eq_left_iff.mpr fun h0 ↦ absurd ht h0]
  exact h.bijOn_Ioi.surjOn.mapsTo_invFunOn ht

theorem phiInv_nonneg {φ : ℝ → ℝ} (h : IsPhiProfile n φ) (t : ℝ) :
    0 ≤ phiInv φ t := by
  rcases le_or_gt t 0 with hle | hgt
  · rw [phiInv_of_nonpos φ hle]
  · exact (phiInv_pos h hgt).le

theorem phi_phiInv {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {t : ℝ} (ht : 0 < t) :
    φ (phiInv φ t) = t := by
  rw [phiInv_def, ite_eq_left_iff.mpr fun h0 ↦ absurd ht h0]
  exact h.bijOn_Ioi.surjOn.rightInvOn_invFunOn ht

theorem phi_phiInv_of_nonneg {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {t : ℝ} (ht : 0 ≤ t) :
    φ (phiInv φ t) = t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [h.map_zero]
  · exact phi_phiInv h hpos

theorem phiInv_phi {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {s : ℝ} (hs : 0 < s) :
    phiInv φ (φ s) = s := by
  have hφ_pos : 0 < φ s := h.map_pos hs
  rw [phiInv_def, ite_eq_left_iff.mpr fun h0 ↦ absurd hφ_pos h0]
  exact h.bijOn_Ioi.injOn.leftInvOn_invFunOn hs

theorem phiInv_phi_of_nonneg {φ : ℝ → ℝ} (h : IsPhiProfile n φ) {s : ℝ} (hs : 0 ≤ s) :
    phiInv φ (φ s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [h.map_zero]
  · exact phiInv_phi h hpos

theorem strictMonoOn_phiInv {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    StrictMonoOn (phiInv φ) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hx₁ : 0 < phiInv φ y₁ := phiInv_pos h hy₁
  have hx₂ : 0 < phiInv φ y₂ := phiInv_pos h hy₂
  have hφ_le := h.strictMonoOn_Ioi.monotoneOn hx₂ hx₁ hle
  rw [phi_phiInv h hy₂, phi_phiInv h hy₁] at hφ_le
  linarith

theorem monotoneOn_phiInv {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    MonotoneOn (phiInv φ) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hle
  rcases eq_or_lt_of_le (mem_Ici.mp hy₁) with rfl | hy₁_pos
  · rw [phiInv_zero]; exact phiInv_nonneg h y₂
  · exact (strictMonoOn_phiInv h).monotoneOn hy₁_pos (hy₁_pos.trans_le hle) hle

theorem bijOn_phiInv {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    BijOn (phiInv φ) (Ioi 0) (Ioi 0) :=
  ⟨fun _ hy ↦ phiInv_pos h hy, (strictMonoOn_phiInv h).injOn,
    fun s hs ↦ ⟨φ s, h.map_pos hs, phiInv_phi h hs⟩⟩

theorem continuousOn_phiInv {φ : ℝ → ℝ} (h : IsPhiProfile n φ) :
    ContinuousOn (phiInv φ) (Ioi 0) :=
  Subadditive.continuousOn_Ioi_of_bijOn_of_strictMonoOn (bijOn_phiInv h) (strictMonoOn_phiInv h)

end PhiProfile

/-! ### 3. Local Lebesgue/Sobolev spaces, test functions, weak solutions, and Remark 1 -/

section WeakSolutions

variable {n : ℕ}

/-- Local $L_p(\Omega)$ membership following Ladyzhenskaya–Ural'tseva (1968):
$f \in L^p(\Omega \cap B_r)$ for every $r > 0$. -/
def MemLploc (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ENNReal)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ r > 0, MemLp f p (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r))

theorem memLploc_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ENNReal)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLploc Ω p f =
      ∀ r > 0, MemLp f p
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r)) := rfl

@[simp, grind =] theorem memLploc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ENNReal}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLploc Ω p f ↔
      ∀ r > 0, MemLp f p
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r)) :=
  Iff.rfl

theorem MemLploc.memLp_ball {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ENNReal}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLploc Ω p f) {r : ℝ} (hr : 0 < r) :
    MemLp f p (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r)) :=
  hf r hr

theorem MemLploc.integrableOn_ball {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLploc Ω 1 f) {r : ℝ} (hr : 0 < r) :
    IntegrableOn f ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r) volume :=
  memLp_one_iff_integrable.mp (hf r hr)

theorem MemLploc.mono_set {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω₁ ≤ Ω₂)
    {p : ENNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLploc Ω₂ p f) :
    MemLploc Ω₁ p f := fun r hr ↦
  (hf r hr).mono_measure (Measure.restrict_mono
    (inter_subset_inter_left _ (SetLike.coe_subset_coe.mpr hsub)) le_rfl)

/-- Local $W_{1,loc}^1(\Omega)$ membership: on every truncated ball $\Omega \cap B_r$ ($r > 0$),
$(u, \nabla u)$ agrees a.e. with an element of `TauCeti.W1p volume (omegaBall Ω r) 1`. -/
def MemW11loc (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ r > 0, ∃ w : W1p volume (omegaBall Ω r) 1,
    W1p.value w =ᵐ[volume.restrict (omegaBall Ω r)] u ∧
      W1p.gradient w =ᵐ[volume.restrict (omegaBall Ω r)] gradU

theorem memW11loc_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    MemW11loc Ω u gradU = ∀ r > 0, ∃ w : W1p volume (omegaBall Ω r) 1,
      W1p.value w =ᵐ[volume.restrict (omegaBall Ω r)] u ∧
        W1p.gradient w =ᵐ[volume.restrict (omegaBall Ω r)] gradU := rfl

@[simp, grind =] theorem memW11loc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    MemW11loc Ω u gradU ↔ ∀ r > 0, ∃ w : W1p volume (omegaBall Ω r) 1,
      W1p.value w =ᵐ[volume.restrict (omegaBall Ω r)] u ∧
        W1p.gradient w =ᵐ[volume.restrict (omegaBall Ω r)] gradU := Iff.rfl

theorem MemW11loc.memLploc_val {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemW11loc Ω u gradU) : MemLploc Ω 1 u := fun r hr ↦ by
  obtain ⟨w, hval, _⟩ := hu r hr
  exact (Lp.memLp (W1p.value w)).ae_eq hval

theorem MemW11loc.memLploc_grad {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemW11loc Ω u gradU) : MemLploc Ω 1 (fun x ↦ ‖gradU x‖) := fun r hr ↦ by
  obtain ⟨w, _, hgrad⟩ := hu r hr
  exact (Lp.memLp (W1p.gradient w)).norm.ae_eq (hgrad.mono fun x hx ↦ by simp only [hx])

/-- Test function $\psi \in \mathring{W}_1^1(\Omega) \cap L_\infty(\Omega)$ with compact support
in $\mathbb{R}^n$ (Remark 1: extending $\psi$ by $0$ outside $\Omega$, $\psi = 0$ a.e. outside
some ball $B_R$). -/
def IsCompactSupportTestFun (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : W1p0 volume Ω 1) : Prop :=
  MemLp (W1p.value (ψ : W1p volume Ω 1)) (⊤ : ENNReal) (volume.restrict Ω) ∧
    ∃ R > 0, ∀ᵐ x ∂volume.restrict Ω,
      x ∉ Metric.ball 0 R → W1p.value (ψ : W1p volume Ω 1) x = 0

theorem isCompactSupportTestFun_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : W1p0 volume Ω 1) :
    IsCompactSupportTestFun Ω ψ =
      (MemLp (W1p.value (ψ : W1p volume Ω 1)) (⊤ : ENNReal) (volume.restrict Ω) ∧
        ∃ R > 0, ∀ᵐ x ∂volume.restrict Ω,
          x ∉ Metric.ball 0 R → W1p.value (ψ : W1p volume Ω 1) x = 0) := rfl

@[simp, grind =] theorem isCompactSupportTestFun_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : W1p0 volume Ω 1} :
    IsCompactSupportTestFun Ω ψ ↔
      MemLp (W1p.value (ψ : W1p volume Ω 1)) (⊤ : ENNReal) (volume.restrict Ω) ∧
        ∃ R > 0, ∀ᵐ x ∂volume.restrict Ω,
          x ∉ Metric.ball 0 R → W1p.value (ψ : W1p volume Ω 1) x = 0 := Iff.rfl

/-- Non-negative compactly supported test function in
$\mathring{W}_1^1(\Omega) \cap L_\infty(\Omega)$. -/
def IsNonnegCompactTestFun (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : W1p0 volume Ω 1) : Prop :=
  IsCompactSupportTestFun Ω ψ ∧
    ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (ψ : W1p volume Ω 1) x

theorem isNonnegCompactTestFun_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (ψ : W1p0 volume Ω 1) :
    IsNonnegCompactTestFun Ω ψ =
      (IsCompactSupportTestFun Ω ψ ∧
        ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (ψ : W1p volume Ω 1) x) := rfl

@[simp, grind =] theorem isNonnegCompactTestFun_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : W1p0 volume Ω 1} :
    IsNonnegCompactTestFun Ω ψ ↔
      IsCompactSupportTestFun Ω ψ ∧
        ∀ᵐ x ∂volume.restrict Ω, 0 ≤ W1p.value (ψ : W1p volume Ω 1) x := Iff.rfl

/-- Every smooth compactly supported test function $\phi \in \mathcal{D}(\Omega, \mathbb{R})$
defines an element of `IsCompactSupportTestFun Ω`. -/
theorem ofTestFunctionₗ_isCompactSupportTestFun (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : TestFunction Ω ℝ (⊤ : ℕ∞)) :
    IsCompactSupportTestFun Ω ⟨W1p.ofTestFunctionₗ volume Ω 1 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    refine memLp_top_of_bound
      (Lp.aestronglyMeasurable (W1p.value (W1p.ofTestFunctionₗ volume Ω 1 φ))) C ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 1) φ] with x hx
    rw [hx]; exact hC x
  · obtain ⟨R, hsub⟩ := (φ.hasCompactSupport.isCompact).isBounded.subset_ball
      (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨max R 0 + 1, by positivity, ?_⟩
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 1) φ] with
      x hx hxR
    rw [hx]
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      hsub (subset_tsupport _ (Function.mem_support.mpr hne))
    exact hxR (Metric.ball_subset_ball (by linarith [le_max_left R 0]) hmem)

/-- Extending an $L_\infty$ element of $\mathring{W}_1^1(\omega)$ by zero to $\Omega$
($\omega \le \Omega$) produces an element of `IsCompactSupportTestFun Ω` whenever $\omega$ is
bounded. -/
theorem extendByZeroL_isCompactSupportTestFun_of_isBounded
    {ω Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : ω ≤ Ω)
    (hω : Bornology.IsBounded (ω : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : W1p0 volume ω 1}
    (hψ_inf : MemLp (W1p.value (ψ : W1p volume ω 1)) (⊤ : ENNReal) (volume.restrict ω)) :
    IsCompactSupportTestFun Ω (W1p0.extendByZeroL hsub ψ) := by
  refine ⟨?_, ?_⟩
  · rw [W1p0.value_extendByZeroL]
    have htop_ne : eLpNormEssSup (W1p.value (ψ : W1p volume ω 1)) (volume.restrict ω) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      exact hψ_inf.eLpNorm_lt_top.ne
    set M := (eLpNormEssSup (W1p.value (ψ : W1p volume ω 1)) (volume.restrict ω)).toReal
    have hae_ω : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ∈ (ω : Set (EuclideanSpace ℝ (Fin n))) →
          ‖W1p.value (ψ : W1p volume ω 1) x‖ ≤ M := by
      have hae0 : ∀ᵐ x ∂volume.restrict (ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.value (ψ : W1p volume ω 1) x‖ ≤ M := by
        filter_upwards [ae_le_eLpNormEssSup (f := W1p.value (ψ : W1p volume ω 1))
          (μ := volume.restrict ω)] with x hx
        rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        exact ENNReal.toReal_mono htop_ne hx
      rw [ae_restrict_iff' ω.isOpen.measurableSet] at hae0
      exact ae_restrict_of_ae hae0
    refine memLp_top_of_bound
      (Lp.aestronglyMeasurable (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (W1p.value (ψ : W1p volume ω 1))))
      M ?_
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) (W1p.value (ψ : W1p volume ω 1)), hae_ω] with x hx hCx
    rw [hx]
    by_cases hxω : x ∈ (ω : Set _)
    · rw [indicator_of_mem hxω]; exact hCx hxω
    · rw [indicator_of_notMem hxω, norm_zero]; exact ENNReal.toReal_nonneg
  · obtain ⟨R, hωR⟩ := hω.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨max R 0 + 1, by positivity, ?_⟩
    rw [W1p0.value_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) (W1p.value (ψ : W1p volume ω 1))] with x hx hxR
    rw [hx]
    apply indicator_of_notMem
    intro hxω
    exact hxR (Metric.ball_subset_ball (by linarith [le_max_left R 0]) (hωR hxω))

/-- Weak solution of the differential inequality $\mathcal{L}_\varphi u \ge F(x, u)$ in $\Omega$
(Section 1, eq. (1.1), (1.6)). -/
def IsWeakPhiSuperSol (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemW11loc Ω u gradU ∧
    MemLploc Ω (⊤ : ENNReal) u ∧
    MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
    MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
    ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
      IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
      ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x ≤
        -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
          (W1p.gradient (ψ : W1p volume Ω 1) x)

theorem isWeakPhiSuperSol_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsWeakPhiSuperSol Ω φ F u gradU =
      (MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x ≤
            -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
              (W1p.gradient (ψ : W1p volume Ω 1) x)) := rfl

@[simp, grind =] theorem isWeakPhiSuperSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsWeakPhiSuperSol Ω φ F u gradU ↔
      MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x ≤
            -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
              (W1p.gradient (ψ : W1p volume Ω 1) x) := Iff.rfl

/-- Weak solution of the differential inequality $\mathcal{L}_\varphi u \le F(x, u)$ in $\Omega$
(Section 1, lines 261–310). -/
def IsWeakPhiSubSol (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemW11loc Ω u gradU ∧
    MemLploc Ω (⊤ : ENNReal) u ∧
    MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
    MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
    ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
      IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
      -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
        (W1p.gradient (ψ : W1p volume Ω 1) x) ≤
        ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x

theorem isWeakPhiSubSol_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsWeakPhiSubSol Ω φ F u gradU =
      (MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
            (W1p.gradient (ψ : W1p volume Ω 1) x) ≤
            ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x) := rfl

@[simp, grind =] theorem isWeakPhiSubSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsWeakPhiSubSol Ω φ F u gradU ↔
      MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsNonnegCompactTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
            (W1p.gradient (ψ : W1p volume Ω 1) x) ≤
            ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x := Iff.rfl

/-- Weak solution of the equation $\mathcal{L}_\varphi u = F(x, u)$ in $\Omega$
(Section 1, lines 311–361). -/
def IsWeakPhiSol (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemW11loc Ω u gradU ∧
    MemLploc Ω (⊤ : ENNReal) u ∧
    MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
    MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
    ∀ ψ : W1p0 volume Ω 1, IsCompactSupportTestFun Ω ψ →
      IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
      -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
        (W1p.gradient (ψ : W1p volume Ω 1) x) =
        ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x

theorem isWeakPhiSol_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsWeakPhiSol Ω φ F u gradU =
      (MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsCompactSupportTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
            (W1p.gradient (ψ : W1p volume Ω 1) x) =
            ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x) := rfl

@[simp, grind =] theorem isWeakPhiSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsWeakPhiSol Ω φ F u gradU ↔
      MemW11loc Ω u gradU ∧ MemLploc Ω (⊤ : ENNReal) u ∧ MemLploc Ω 1 (fun x ↦ F x (u x)) ∧
        MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖) ∧
        ∀ ψ : W1p0 volume Ω 1, IsCompactSupportTestFun Ω ψ →
          IntegrableOn (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (ψ : W1p volume Ω 1) x‖) Ω volume →
          -∫ x in (Ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
            (W1p.gradient (ψ : W1p volume Ω 1) x) =
            ∫ x in (Ω : Set _), F x (u x) * W1p.value (ψ : W1p volume Ω 1) x := Iff.rfl

theorem IsWeakPhiSol.toSuperSol {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsWeakPhiSol Ω φ F u gradU) : IsWeakPhiSuperSol Ω φ F u gradU :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun ψ hψ hint ↦ (h.2.2.2.2 ψ hψ.1 hint).ge⟩

theorem IsWeakPhiSol.toSubSol {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsWeakPhiSol Ω φ F u gradU) : IsWeakPhiSubSol Ω φ F u gradU :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun ψ hψ hint ↦ (h.2.2.2.2 ψ hψ.1 hint).le⟩

/-- Weak Dirichlet boundary condition $u|_{\partial\Omega} = 0$ (eq. (1.2)):
$\gamma u \in \mathring{W}_1^1(\Omega)$ for every $\gamma \in C_0^\infty(\mathbb{R}^n)$. -/
def VanishesOnBoundary (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
    ∃ w : W1p0 volume Ω 1,
      W1p.value (w : W1p volume Ω 1) =ᵐ[volume.restrict Ω] fun x ↦ γ x * u x

theorem vanishesOnBoundary_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    VanishesOnBoundary Ω u =
      ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
        ∃ w : W1p0 volume Ω 1,
          W1p.value (w : W1p volume Ω 1) =ᵐ[volume.restrict Ω] fun x ↦ γ x * u x := rfl

@[simp, grind =] theorem vanishesOnBoundary_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    VanishesOnBoundary Ω u ↔
      ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
        ∃ w : W1p0 volume Ω 1,
          W1p.value (w : W1p volume Ω 1) =ᵐ[volume.restrict Ω] fun x ↦ γ x * u x := Iff.rfl

/-- For $\Omega = \mathbb{R}^n$, condition (1.2) holds automatically for every
$u \in W_{1,loc}^1(\mathbb{R}^n)$ (Section 1, line 374). -/
theorem vanishesOnBoundary_top {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemW11loc ⊤ u gradU) :
    VanishesOnBoundary (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u := by
  intro γ hγ hcpt
  obtain ⟨R, hsub⟩ := (hcpt.isCompact).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  obtain ⟨w, hval, _⟩ := hu R' hR'
  obtain ⟨M, hM_nn, hγM, hgradM⟩ := (hγ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  have hts_ball : tsupport γ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R' :=
    hsub.trans (Metric.ball_subset_ball (by linarith [le_max_left R 0]))
  have hts_top : (⊤ : Opens (EuclideanSpace ℝ (Fin n))).carrier ∩ tsupport γ ⊆
      ((omegaBall ⊤ R' : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x ⟨_, hx⟩; exact ⟨Set.mem_univ _, hts_ball hx⟩
  let uloc : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
    W1p.localizeL (le_top : omegaBall ⊤ R' ≤ ⊤) γ hγ hM_nn
      (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x) hts_top w
  have huloc_mem : uloc ∈ w1p0Submodule volume ⊤ 1 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hcpt.isCompact (subset_univ _) ?_
    filter_upwards [W1p.value_localizeL_ae (le_top : omegaBall ⊤ R' ≤ ⊤) hγ hM_nn
      (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x) hts_top w] with x hx hxt
    rw [hx]
    have hγ0 : γ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    by_cases hxR' : x ∈ (omegaBall (n := n) ⊤ R' : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxR', hγ0, zero_smul]
    · exact Set.indicator_of_notMem hxR' _
  have hval' : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
      x ∈ (omegaBall (n := n) ⊤ R' : Set (EuclideanSpace ℝ (Fin n))) →
        W1p.value (w : W1p volume (omegaBall ⊤ R') 1) x = u x := by
    have hval_ae : ∀ᵐ x ∂volume, x ∈ (omegaBall (n := n) ⊤ R' : Set (EuclideanSpace ℝ (Fin n))) →
        W1p.value (w : W1p volume (omegaBall ⊤ R') 1) x = u x :=
      (ae_restrict_iff' (omegaBall (n := n) ⊤ R').isOpen.measurableSet).mp hval.eventually
    exact ae_restrict_of_ae hval_ae
  refine ⟨⟨uloc, huloc_mem⟩, ?_⟩
  filter_upwards [W1p.value_localizeL_ae (le_top : omegaBall ⊤ R' ≤ ⊤) hγ hM_nn
    (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x) hts_top w, hval']
    with x hx hxval
  rw [hx]
  by_cases hxR' : x ∈ (omegaBall (n := n) ⊤ R' : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hxR', hxval hxR', smul_eq_mul]
  · have hγ0 : γ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hxR' (hts_top ⟨Set.mem_univ _, hxt⟩)
    rw [Set.indicator_of_notMem hxR', hγ0, zero_mul]

/-- Weak boundary inequality $u_1 \le u_2$ on $\partial\omega$ (eq. (3.1)):
$\gamma \max\{u_1 - u_2, 0\} \in \mathring{W}_1^1(\omega)$ for all
$\gamma \in C_0^\infty(\mathbb{R}^n)$. -/
def LeOnBoundary (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
    ∃ w : W1p0 volume ω 1,
      W1p.value (w : W1p volume ω 1) =ᵐ[volume.restrict ω] fun x ↦ γ x * max (u₁ x - u₂ x) 0

theorem leOnBoundary_def (ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    LeOnBoundary ω u₁ u₂ =
      ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
        ∃ w : W1p0 volume ω 1,
          W1p.value (w : W1p volume ω 1) =ᵐ[volume.restrict ω]
            fun x ↦ γ x * max (u₁ x - u₂ x) 0 := rfl

@[simp, grind =] theorem leOnBoundary_iff {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} :
    LeOnBoundary ω u₁ u₂ ↔
      ∀ γ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) γ → HasCompactSupport γ →
        ∃ w : W1p0 volume ω 1,
          W1p.value (w : W1p volume ω 1) =ᵐ[volume.restrict ω]
            fun x ↦ γ x * max (u₁ x - u₂ x) 0 := Iff.rfl

/-- Remark 1 (`main.tex:378-441`): if $\varphi(|\nabla u|) |\nabla u| \in L_{1,loc}(\Omega)$,
then $\varphi(|\nabla u|) \in L_{1,loc}(\Omega)$. -/
theorem memLploc_phi_norm_grad {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad_meas : AEStronglyMeasurable gradU (volume.restrict Ω))
    (hint : MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖ * ‖gradU x‖)) :
    MemLploc Ω 1 (fun x ↦ φ ‖gradU x‖) := by
  intro r hr
  rw [memLp_one_iff_integrable]
  have hφExt_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ mem_Ici.mpr (le_max_right t 0)
  have hmeas : AEStronglyMeasurable (fun x ↦ φ ‖gradU x‖)
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r)) := by
    have heq : (fun x ↦ φ ‖gradU x‖) = fun x ↦ φ (max ‖gradU x‖ 0) := by
      ext x; rw [max_eq_left (norm_nonneg _)]
    rw [heq]
    exact (hφExt_cont.measurable.comp_aemeasurable
      (hgrad_meas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).norm.aemeasurable
      ).aestronglyMeasurable
  have hdom : IntegrableOn (fun x ↦ φ 1 + φ ‖gradU x‖ * ‖gradU x‖)
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r) volume := by
    refine Integrable.add ?_ (hint.integrableOn_ball hr)
    refine integrableOn_const (hs := ?_)
    exact ((measure_mono inter_subset_right).trans_lt (measure_ball_lt_top)).ne
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  have hφ_nn : 0 ≤ φ ‖gradU x‖ := hφ.map_nonneg (norm_nonneg _)
  rw [Real.norm_of_nonneg hφ_nn]
  rcases le_or_gt ‖gradU x‖ 1 with hle1 | hgt1
  · have h1 : φ ‖gradU x‖ ≤ φ 1 :=
      hφ.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr zero_le_one) hle1
    linarith [mul_nonneg hφ_nn (norm_nonneg (gradU x))]
  · have h2 : φ ‖gradU x‖ ≤ φ ‖gradU x‖ * ‖gradU x‖ :=
      le_mul_of_one_le_right hφ_nn hgt1.le
    linarith [hφ.map_nonneg zero_le_one]

end WeakSolutions

/-! ### 4. Standing problem assumptions, Remark 2 integrands, and Lemma 3.5 -/

section KonkovSystemAndLemma35

variable {n : ℕ}

/-- Standing hypotheses of Section 1 (`main.tex:117-178, 509-534`) for the problem
$\mathcal{L}_\varphi u \ge F(x, u)$ in $\Omega$. -/
def IsKonkovSystem (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ) : Prop :=
  IsUnboundedOpen Ω ∧
    IsPhiProfile n φ ∧
    Subadditive.IsAlmostSemiMultiplicative (phiInv φ) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t → 0 ≤ F x t) ∧
    0 < r₀ ∧
    (∀ r ≥ r₀, ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r).Nonempty) ∧
    1 < σ ∧
    (∀ r ≥ r₀, ∀ t > 0, ∀ x ∈ omegaAnnulus Ω r σ, f r * g t ≤ F x t) ∧
    (∀ r ≥ r₀, 0 ≤ f r) ∧
    AEStronglyMeasurable f (volume.restrict (Ioi r₀)) ∧
    (∀ R ≥ r₀, ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ R), f r ≤ M) ∧
    Subadditive.IsAlmostSemiMultiplicative g ∧
    Measurable g ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)

theorem isKonkovSystem_def (n : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) (φ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ) :
    IsKonkovSystem n Ω φ F r₀ σ f g =
      (IsUnboundedOpen Ω ∧ IsPhiProfile n φ ∧ Subadditive.IsAlmostSemiMultiplicative (phiInv φ) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t → 0 ≤ F x t) ∧ 0 < r₀ ∧
        (∀ r ≥ r₀, ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r).Nonempty) ∧ 1 < σ ∧
        (∀ r ≥ r₀, ∀ t > 0, ∀ x ∈ omegaAnnulus Ω r σ, f r * g t ≤ F x t) ∧
        (∀ r ≥ r₀, 0 ≤ f r) ∧ AEStronglyMeasurable f (volume.restrict (Ioi r₀)) ∧
        (∀ R ≥ r₀, ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ R), f r ≤ M) ∧
        Subadditive.IsAlmostSemiMultiplicative g ∧ Measurable g ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M)) := rfl

@[simp, grind =] theorem isKonkovSystem_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {r₀ σ : ℝ} {f g : ℝ → ℝ} :
    IsKonkovSystem n Ω φ F r₀ σ f g ↔
      IsUnboundedOpen Ω ∧ IsPhiProfile n φ ∧ Subadditive.IsAlmostSemiMultiplicative (phiInv φ) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t → 0 ≤ F x t) ∧ 0 < r₀ ∧
        (∀ r ≥ r₀, ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 r).Nonempty) ∧ 1 < σ ∧
        (∀ r ≥ r₀, ∀ t > 0, ∀ x ∈ omegaAnnulus Ω r σ, f r * g t ≤ F x t) ∧
        (∀ r ≥ r₀, 0 ≤ f r) ∧ AEStronglyMeasurable f (volume.restrict (Ioi r₀)) ∧
        (∀ R ≥ r₀, ∃ M : ℝ, ∀ᵐ r ∂volume.restrict (Icc r₀ R), f r ≤ M) ∧
        Subadditive.IsAlmostSemiMultiplicative g ∧ Measurable g ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M) :=
  Iff.rfl

/-- Conjugate scale transform $\eta(t) = t / \varphi^{-1}(1 / t)$ (`main.tex:537`). -/
noncomputable def etaTransform (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Subadditive.conjScaleTransform (phiInv φ) t

theorem etaTransform_def (φ : ℝ → ℝ) (t : ℝ) :
    etaTransform φ t = Subadditive.conjScaleTransform (phiInv φ) t := rfl

/-- Canonical zero-extended inverse $\eta^{-1}(y)$ of `etaTransform φ` (`main.tex:550`). -/
noncomputable def etaInv (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Subadditive.conjScaleInv (phiInv φ) y

theorem etaInv_def (φ : ℝ → ℝ) (y : ℝ) :
    etaInv φ y = Subadditive.conjScaleInv (phiInv φ) y := rfl

/-- Integrand of condition (2.1.2) in Theorem 2.1, incorporating Remark 2 (`main.tex:675-677`):
defined to be $0$ whenever $f(r) = 0$. -/
noncomputable def thm21SourceIntegrand (φ f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if f r = 0 then 0 else etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r

theorem thm21SourceIntegrand_def (φ f : ℝ → ℝ) (r : ℝ) :
    thm21SourceIntegrand φ f r =
      if f r = 0 then 0 else etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r := rfl

@[simp, grind =] theorem thm21SourceIntegrand_of_eq_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r = 0) :
    thm21SourceIntegrand φ f r = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hfr h

theorem thm21SourceIntegrand_of_ne_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r ≠ 0) :
    thm21SourceIntegrand φ f r = etaTransform φ (r / etaInv φ (phiInv φ (1 / f r))) / r :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hfr

/-- Integrand of condition (2.2.2) in Theorem 2.2, incorporating Remark 2 (`main.tex:675-677`):
defined to be $0$ whenever $f(r) = 0$. -/
noncomputable def thm22SourceIntegrand (φ f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if f r = 0 then 0 else
    min (etaTransform φ r / (r * phiInv φ (1 / f r))) (1 / etaInv φ (phiInv φ (1 / f r)))

theorem thm22SourceIntegrand_def (φ f : ℝ → ℝ) (r : ℝ) :
    thm22SourceIntegrand φ f r =
      if f r = 0 then 0 else
        min (etaTransform φ r / (r * phiInv φ (1 / f r)))
          (1 / etaInv φ (phiInv φ (1 / f r))) := rfl

@[simp, grind =] theorem thm22SourceIntegrand_of_eq_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r = 0) :
    thm22SourceIntegrand φ f r = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hfr h

theorem thm22SourceIntegrand_of_ne_zero (φ f : ℝ → ℝ) {r : ℝ} (hfr : f r ≠ 0) :
    thm22SourceIntegrand φ f r =
      min (etaTransform φ r / (r * phiInv φ (1 / f r)))
        (1 / etaInv φ (phiInv φ (1 / f r))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hfr

/-- Integrand of condition (2.1.1): $\eta^{-1}(t / \varphi^{-1}(g(t))) / t$. -/
noncomputable def targetIntegrand21 (φ g : ℝ → ℝ) (t : ℝ) : ℝ :=
  etaInv φ (t / phiInv φ (g t)) / t

theorem targetIntegrand21_def (φ g : ℝ → ℝ) (t : ℝ) :
    targetIntegrand21 φ g t = etaInv φ (t / phiInv φ (g t)) / t := rfl

/-- Integrand of condition (2.2.1): $1 / \varphi^{-1}(g(t))$. -/
noncomputable def targetIntegrand22 (φ g : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / phiInv φ (g t)

theorem targetIntegrand22_def (φ g : ℝ → ℝ) (t : ℝ) :
    targetIntegrand22 φ g t = 1 / phiInv φ (g t) := rfl

/-- **Lemma 3.5** (`\label{l3.5}`, `\label{l3.5.1}`): there exists $C > 0$ depending only on
$\varphi$ such that $\eta(a) b \ge C \eta(a / \eta^{-1}(1 / b))$ for all $a > 0$ and $b > 0$. -/
theorem lemma_3_5 {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (hφInv : Subadditive.IsAlmostSemiMultiplicative (phiInv φ)) :
    ∃ C > 0, ∀ a > 0, ∀ b > 0,
      C * etaTransform φ (a / etaInv φ (1 / b)) ≤ etaTransform φ a * b :=
  Subadditive.exists_mul_conjScaleTransform_div_conjScaleInv_le
    (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) hφInv

/-- Counterexample to the literal Section 1 narrative definitions of semi-additivity
(`main.tex:457`, $G(t_1) + G(t_2) \ge G(t_1 t_2)$) and almost semi-additivity (`main.tex:468`,
$G(t_1) + G(t_2) \ge G(t_1 t_2) - C$): for the multiplicative function $g(t) = t$ on
$(0, \infty)$, $G(t) = \ln g(e^t) = t$ is subadditive and almost semi-additive (with additive
argument $t_1 + t_2$), yet fails both literal multiplicative-argument inequalities. -/
theorem not_isAlmostSemiAdditive_mul_erratum :
    let g : ℝ → ℝ := fun t ↦ t
    let G : ℝ → ℝ := fun t ↦ Real.log (g (Real.exp t))
    Subadditive.IsMultiplicativeOnPos g ∧
      Subadditive G ∧
      Subadditive.IsAlmostSemiAdditive G ∧
      (¬ ∀ t₁ t₂ : ℝ, G (t₁ * t₂) ≤ G t₁ + G t₂) ∧
      ¬ ∃ C > 0, ∀ t₁ t₂ : ℝ, G (t₁ * t₂) - C ≤ G t₁ + G t₂ := by
  refine ⟨⟨fun _ ht ↦ ht, fun _ _ _ _ ↦ rfl⟩, fun s₁ s₂ ↦ ?_, ?_, ?_, ?_⟩
  · simp [Real.log_exp]
  · refine ⟨1, zero_lt_one, fun s₁ s₂ ↦ ?_⟩
    simp [Real.log_exp]
  · intro h
    have h3 := h 3 3
    simp only [Real.log_exp] at h3
    norm_num at h3
  · rintro ⟨C, hC, h⟩
    have hC3 := h (C + 3) (C + 3)
    simp only [Real.log_exp] at hC3
    nlinarith

end KonkovSystemAndLemma35

end Papers.arxiv_2212_13493
