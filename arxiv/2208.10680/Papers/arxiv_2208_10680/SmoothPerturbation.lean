module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v2,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.SmoothMonotone
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth Monotone Perturbations, Linearized Resolvents, and Product Monotonicity

First-order linearizations of Fréchet-differentiable operators with Lipschitz derivatives,
maximal monotonicity and bounded resolvent sequences for linearized smooth monotone perturbations,
Brézis–Crandall–Pazy maximal monotonicity of bounded continuous monotone perturbations, and
coordinatewise $L^2$-product maximal monotonicity over dependent Hilbert families under standard
Lean axioms.

## Main declarations

- Quadratic Taylor remainder bounds: `norm_sub_fderiv_linearization_le`,
  `norm_sub_fderiv_linearization_le_of_contDiff`,
  `norm_sub_fderiv_linearization_le_of_lipschitzWith`.
- Linearized smooth monotone perturbations: `isMonotoneOperator_fderiv_of_contDiff`,
  `isMaximalMonotone_opAdd_linearization`.
- Boundedness of linearized resolvent sequences:
  `isBounded_range_resolvent_opAdd_linearization`.
- Brézis–Crandall–Pazy perturbation and dependent $L^2$-product operators:
  `isMaximalMonotone_opAdd_ofFun_of_mapsBounded`,
  `isMaximalMonotone_opAdd_of_contDiff_lipschitz_fderiv`,
  `depProdOp`, `depProdOp_def`, `mem_depProdOp_iff`, `isSetMonotone_depProdOp`,
  `isMaximalMonotone_depProdOp`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v2` (`main.tex`):
- : `MonotoneOperator.linearization`.
- , : `norm_sub_fderiv_linearization_le`,
  `norm_sub_fderiv_linearization_le_of_contDiff`,
  `norm_sub_fderiv_linearization_le_of_lipschitzWith`.
- , , :
  `isMonotoneOperator_fderiv_of_contDiff`, `isMaximalMonotone_opAdd_linearization`.
- : `isBounded_range_resolvent_opAdd_linearization`.
- , :
  `isMaximalMonotone_opAdd_ofFun_of_mapsBounded`,
  `isMaximalMonotone_opAdd_of_contDiff_lipschitz_fderiv`.
- , : `depProdOp`, `isSetMonotone_depProdOp`,
  `isMaximalMonotone_depProdOp`.

## Formalization Notes

-  presents boundedness of $x^k = J_{\rho^k(T + D_{(u^k)})}(s^k)$ in Section 2
  before the standing smooth-operator conditions of Section 3 are
  introduced: monotonicity of $D$ is needed for maximal monotonicity and single-valued resolvent
  nonexpansiveness of $T + D_{(u^k)}$, and Lipschitz continuity of $D'$ (or boundedness on bounded
  sets) is needed to bound $r^k = a + D_{(u^k)}(w)$ as invoked in its proof via .
  Making these hypotheses explicit yields `isBounded_range_resolvent_opAdd_linearization`; see
  `Papers.arxiv_2208_10680.LinearizedResolventCounterexamples` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Quadratic Taylor Remainder Bounds for `fderiv` Linearizations -/

section TaylorRemainder

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Quadratic Taylor remainder bound for a Fréchet-differentiable self-map $D : H \to H$ whose
derivative satisfies $\|D'(x) - D'(y)\| \le m \|x - y\|$ for all $x, y \in H$. -/
theorem norm_sub_fderiv_linearization_le {D : H → H} {m : ℝ}
    (hD : Differentiable ℝ D)
    (hD' : ∀ x y : H, ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ m * ‖x - y‖)
    (z u : H) :
    ‖D z - MonotoneOperator.linearization D (fderiv ℝ D) u z‖ ≤ m / 2 * ‖z - u‖ ^ 2 :=
  MonotoneOperator.norm_sub_linearization_le_of_lipschitz
    (fun x ↦ (hD x).hasFDerivAt) hD' z u

/-- Quadratic Taylor remainder bound for a $C^1$ self-map $D : H \to H$ whose Fréchet derivative
satisfies $\|D'(x) - D'(y)\| \le m \|x - y\|$ for all $x, y \in H$. -/
theorem norm_sub_fderiv_linearization_le_of_contDiff {D : H → H} {m : ℝ}
    (hD : ContDiff ℝ 1 D)
    (hD' : ∀ x y : H, ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ m * ‖x - y‖)
    (z u : H) :
    ‖D z - MonotoneOperator.linearization D (fderiv ℝ D) u z‖ ≤ m / 2 * ‖z - u‖ ^ 2 :=
  norm_sub_fderiv_linearization_le (hD.differentiable one_ne_zero) hD' z u

/-- Quadratic Taylor remainder bound for a $C^1$ self-map $D : H \to H$ with `LipschitzWith m`
Fréchet derivative ($m \in \mathbb{R}_{\ge 0}$). -/
theorem norm_sub_fderiv_linearization_le_of_lipschitzWith {D : H → H} {m : ℝ≥0}
    (hD : ContDiff ℝ 1 D) (hD' : LipschitzWith m (fderiv ℝ D)) (z u : H) :
    ‖D z - MonotoneOperator.linearization D (fderiv ℝ D) u z‖ ≤ (m : ℝ) / 2 * ‖z - u‖ ^ 2 :=
  norm_sub_fderiv_linearization_le_of_contDiff hD
    (fun x y ↦ by simpa [dist_eq_norm] using hD'.dist_le_mul x y) z u

private lemma norm_D_le_quadratic_of_lipschitzWith_fderiv {D : H → H} {m : ℝ≥0}
    (hD_diff : ContDiff ℝ 1 D) (hD_lip : LipschitzWith m (fderiv ℝ D)) (u : H) :
    ‖D u‖ ≤ ‖D 0‖ + ‖fderiv ℝ D 0‖ * ‖u‖ + (m : ℝ) / 2 * ‖u‖ ^ 2 := by
  have hrem := norm_sub_fderiv_linearization_le_of_lipschitzWith hD_diff hD_lip u 0
  rw [sub_zero] at hrem
  have hlin : ‖MonotoneOperator.linearization D (fderiv ℝ D) 0 u‖ ≤
      ‖D 0‖ + ‖fderiv ℝ D 0‖ * ‖u‖ := by
    rw [MonotoneOperator.linearization_def, sub_zero]
    exact (norm_add_le _ _).trans (add_le_add_right ((fderiv ℝ D 0).le_opNorm u) _)
  have htri : ‖D u‖ ≤ ‖D u - MonotoneOperator.linearization D (fderiv ℝ D) 0 u‖ +
      ‖MonotoneOperator.linearization D (fderiv ℝ D) 0 u‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (D u - MonotoneOperator.linearization D (fderiv ℝ D) 0 u)
      (MonotoneOperator.linearization D (fderiv ℝ D) 0 u)
  linarith

end TaylorRemainder

/-! ### Monotonicity of `fderiv` and Maximal Monotonicity of Linearized Perturbations -/

section LinearizedMaximalMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $D : H \to H$ is $C^1$ and monotone on a real inner product space, then its Fréchet
derivative $D'(u)$ at every basepoint $u \in H$ is a monotone operator. -/
theorem isMonotoneOperator_fderiv_of_contDiff {D : H → H}
    (hD_diff : ContDiff ℝ 1 D) (hD_mono : IsMonotoneOperator D) (u : H) :
    IsMonotoneOperator (fderiv ℝ D u) := by
  have hdiff : Differentiable ℝ D := hD_diff.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ D) := hD_diff.continuous_fderiv one_ne_zero
  rw [isMonotoneOperator_iff]
  intro x y
  rw [← map_sub]
  exact MonotoneOperator.inner_fderiv_nonneg_of_isMonotoneOperatorOn_convex
    convex_univ (fun z₁ _ z₂ _ ↦ hD_mono z₁ z₂) (fun z _ ↦ (hdiff z).hasFDerivAt)
    hcont.continuousAt.continuousWithinAt (Set.mem_univ u) (Set.mem_univ x) (Set.mem_univ y)

/-- On a real Hilbert space, if $T : H \to \mathcal{P}(H)$ is maximally monotone and $D : H \to H$
is $C^1$ and monotone, then $T + D_{(u)}$ is maximally monotone at every basepoint $u \in H$. -/
theorem isMaximalMonotone_opAdd_linearization [CompleteSpace H] {T : H → Set H} {D : H → H}
    (hT : MonotoneOperator.IsMaximalMonotone T) (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D) (u : H) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd T
        (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) u))) := by
  have hf_mono : ∀ x : H, 0 ≤ ⟪x, fderiv ℝ D u x⟫_ℝ := fun x ↦ by
    have h := isMonotoneOperator_fderiv_of_contDiff hD_diff hD_mono u x 0
    simpa [real_inner_comm] using h
  have hlin_max :
      MonotoneOperator.IsMaximalMonotone
        (MonotoneOperator.opAdd T (MonotoneOperator.ofFun (fderiv ℝ D u))) :=
    hT.add_continuousLinearMap hf_mono
  have hshift := hlin_max.shiftValOp (D u - fderiv ℝ D u u)
  have heq :
      MonotoneOperator.shiftValOp
        (MonotoneOperator.opAdd T (MonotoneOperator.ofFun (fderiv ℝ D u)))
        (D u - fderiv ℝ D u u) =
      MonotoneOperator.opAdd T
        (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) u)) := by
    rw [MonotoneOperator.shiftValOp_eq_opAdd, MonotoneOperator.opAdd_assoc,
      MonotoneOperator.opAdd_ofFun]
    congr 2
    funext z
    rw [MonotoneOperator.linearization_def, map_sub]
    abel
  rwa [heq] at hshift

end LinearizedMaximalMonotone

/-! ### Boundedness of Linearized Resolvent Sequences -/

section BoundedResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Boundedness of linearized resolvent iterates: on a real Hilbert space, if $T$ is maximally
monotone, $D$ is $C^1$ and monotone with $m$-Lipschitz Fréchet derivative, $(s^k)$ and $(u^k)$ are
bounded in $H$, and $(\rho^k)$ is a bounded sequence of strictly positive step sizes, then
$x^k = J_{\rho^k(T + D_{(u^k)})}(s^k)$ is bounded. -/
theorem isBounded_range_resolvent_opAdd_linearization {T : H → Set H} {D : H → H} {m : ℝ≥0}
    {s u : ℕ → H} {ρ : ℕ → ℝ}
    (hT : MonotoneOperator.IsMaximalMonotone T)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hD_lip : LipschitzWith m (fderiv ℝ D))
    (hs : IsBounded (Set.range s))
    (hu : IsBounded (Set.range u))
    (hρPos : ∀ k, 0 < ρ k)
    (hρBdd : IsBounded (Set.range ρ)) :
    IsBounded (Set.range fun k ↦
      MonotoneOperator.resolvent
        (MonotoneOperator.opAdd T
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k))))
        (ρ k) (s k)) := by
  obtain ⟨⟨w, a⟩, hwa⟩ := hT.graph_nonempty
  rw [MonotoneOperator.mem_graph_iff] at hwa
  obtain ⟨Cs, hCs_pos, hCs⟩ := hs.exists_pos_norm_le
  obtain ⟨Cu, hCu_pos, hCu⟩ := hu.exists_pos_norm_le
  obtain ⟨Cρ, hCρ_pos, hCρ⟩ := hρBdd.exists_pos_norm_le
  let r : ℕ → H := fun k ↦ a + MonotoneOperator.linearization D (fderiv ℝ D) (u k) w
  let Cr : ℝ := ‖a‖ + ‖D w‖ + (m : ℝ) / 2 * (‖w‖ + Cu) ^ 2
  have hr_le : ∀ k : ℕ, ‖r k‖ ≤ Cr := fun k ↦ by
    have huk : ‖u k‖ ≤ Cu := hCu (u k) (Set.mem_range_self k)
    have hwu : ‖w - u k‖ ≤ ‖w‖ + Cu := (norm_sub_le w (u k)).trans (by linarith)
    have hrem := norm_sub_fderiv_linearization_le_of_lipschitzWith hD_diff hD_lip w (u k)
    have hlin : ‖MonotoneOperator.linearization D (fderiv ℝ D) (u k) w‖ ≤
        ‖D w‖ + (m : ℝ) / 2 * (‖w‖ + Cu) ^ 2 := by
      have hrem' : ‖D w - MonotoneOperator.linearization D (fderiv ℝ D) (u k) w‖ ≤
          (m : ℝ) / 2 * (‖w‖ + Cu) ^ 2 :=
        hrem.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwu 2)
          (by positivity))
      have htri : ‖MonotoneOperator.linearization D (fderiv ℝ D) (u k) w‖ ≤
          ‖D w‖ + ‖D w - MonotoneOperator.linearization D (fderiv ℝ D) (u k) w‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (D w)
          (D w - MonotoneOperator.linearization D (fderiv ℝ D) (u k) w)
      linarith
    calc ‖r k‖ ≤ ‖a‖ + ‖MonotoneOperator.linearization D (fderiv ℝ D) (u k) w‖ := norm_add_le _ _
      _ ≤ Cr := by dsimp only [Cr]; linarith
  refine isBounded_iff_forall_norm_le.mpr ⟨‖w‖ + Cs + ‖w‖ + Cρ * Cr, ?_⟩
  rintro _ ⟨k, rfl⟩
  let Mk : H → Set H := MonotoneOperator.opAdd T
    (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k)))
  have hMk : MonotoneOperator.IsMaximalMonotone Mk :=
    isMaximalMonotone_opAdd_linearization hT hD_diff hD_mono (u k)
  have hr_mem : r k ∈ Mk w := ⟨a, hwa, _, rfl, rfl⟩
  have hw_eq : w = MonotoneOperator.resolvent Mk (ρ k) (w + ρ k • r k) :=
    (hMk.eq_resolvent_iff (hρPos k)).mpr ⟨r k, hr_mem, rfl⟩
  have hlip := (hMk.isFirmlyNonexpansive_resolvent (hρPos k)).lipschitzWith_one.dist_le_mul
    (s k) (w + ρ k • r k)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [← hw_eq] at hlip
  have hsk : ‖s k‖ ≤ Cs := hCs (s k) (Set.mem_range_self k)
  have hρk : ρ k ≤ Cρ := by
    have h := hCρ (ρ k) (Set.mem_range_self k)
    rwa [Real.norm_of_nonneg (hρPos k).le] at h
  have hdiff_le : ‖s k - (w + ρ k • r k)‖ ≤ Cs + ‖w‖ + Cρ * Cr := by
    rw [show s k - (w + ρ k • r k) = (s k - w) - ρ k • r k by abel]
    have h1 : ‖(s k - w) - ρ k • r k‖ ≤ (‖s k‖ + ‖w‖) + ρ k * ‖r k‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg (hρPos k).le]
        exact add_le_add (norm_sub_le _ _) le_rfl
    have h2 : ρ k * ‖r k‖ ≤ Cρ * Cr := mul_le_mul hρk (hr_le k) (norm_nonneg _) hCρ_pos.le
    linarith
  calc ‖MonotoneOperator.resolvent Mk (ρ k) (s k)‖
      ≤ ‖w‖ + ‖MonotoneOperator.resolvent Mk (ρ k) (s k) - w‖ := by
        simpa using norm_add_le w (MonotoneOperator.resolvent Mk (ρ k) (s k) - w)
    _ ≤ ‖w‖ + (Cs + ‖w‖ + Cρ * Cr) := add_le_add_right (hlip.trans hdiff_le) _
    _ = ‖w‖ + Cs + ‖w‖ + Cρ * Cr := by ring

end BoundedResolvent

/-! ### Brézis–Crandall–Pazy Maximal Monotonicity and Dependent $L^2$-Products -/

section BrezisCrandallPazy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Brézis–Crandall–Pazy perturbation theorem**: on a real Hilbert space $H$, if
$M : H \to \mathcal{P}(H)$ is maximally monotone and $F : H \to H$ is continuous, monotone, and
maps bounded sets to bounded sets, then $M + F$ is maximally monotone. -/
theorem isMaximalMonotone_opAdd_ofFun_of_mapsBounded {M : H → Set H} {F : H → H}
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hF_cont : Continuous F)
    (hF_mono : IsMonotoneOperator F)
    (hF_bdd : ∀ s : Set H, IsBounded s → IsBounded (F '' s)) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)) := by
  have hsum_mono : MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F)) :=
    MonotoneOperator.isSetMonotone_opAdd hM.isSetMonotone
      (MonotoneOperator.isSetMonotone_ofFun_iff.mpr hF_mono)
  refine hsum_mono.isMaximalMonotone_of_surjective_id_add fun z ↦ ?_
  have hF_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hF_mono hF_cont
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ inv_pos.mpr (by positivity)
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hex_n : ∀ n : ℕ, ∃ x : H,
      z - x ∈ MonotoneOperator.opAdd M
        (MonotoneOperator.ofFun (MonotoneOperator.yosidaApprox (MonotoneOperator.ofFun F) (lam n)))
        x := fun n ↦ by
    have hY_coc := hF_max.isCocoercive_yosidaApprox (hlam_pos n)
    have hY_max := hM.add_ofFun_of_lipschitzWith
      (hY_coc.isMonotoneOperator (hlam_pos n).le) (hY_coc.lipschitzWith (hlam_pos n))
    exact hY_max.surjective_id_add z
  choose x hx using hex_n
  let u : ℕ → H := fun n ↦
    MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (lam n) (x n)
  let v : ℕ → H := fun n ↦
    MonotoneOperator.yosidaApprox (MonotoneOperator.ofFun F) (lam n) (x n)
  have hv_eq_Fu : ∀ n : ℕ, v n = F (u n) := fun n ↦ by
    have hmem := MonotoneOperator.yosidaApprox_mem_resolvent hF_max (hlam_pos n) (x n)
    rwa [MonotoneOperator.mem_ofFun_iff] at hmem
  have hxu_eq : ∀ n : ℕ, x n - u n = lam n • v n := fun n ↦ by
    dsimp only [v, u]
    rw [MonotoneOperator.yosidaApprox_apply, smul_inv_smul₀ (hlam_pos n).ne']
  have hm_mem : ∀ n : ℕ, z - x n - v n ∈ M (x n) := fun n ↦ by
    obtain ⟨m, hm, _, hw, hsum⟩ := hx n
    rw [MonotoneOperator.mem_ofFun_iff] at hw
    subst hw
    have heq : z - x n - v n = m := by dsimp only [v]; rw [← hsum]; abel
    rwa [heq]
  obtain ⟨⟨x₀, m₀⟩, hx₀m₀⟩ := hM.graph_nonempty
  rw [MonotoneOperator.mem_graph_iff] at hx₀m₀
  have hx_bdd : IsBounded (Set.range x) := by
    let R : ℝ := ‖z - x₀ - m₀ - F x₀‖ + ‖F x₀‖ / 2
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + R, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hlam_le1 : lam n ≤ 1 := by
      dsimp only [lam]
      exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hM_ineq : 0 ≤ ⟪x n - x₀, (z - x n - v n) - m₀⟫_ℝ :=
      hM.isSetMonotone (hm_mem n) hx₀m₀
    have hf_in : 0 ≤ ⟪u n - x₀, F (u n) - F x₀⟫_ℝ := by
      rw [real_inner_comm]; exact hF_mono (u n) x₀
    rw [← hv_eq_Fu n, show u n - x₀ = (x n - x₀) - (x n - u n) by abel, hxu_eq n,
      inner_sub_left, real_inner_smul_left] at hf_in
    have hvv_nonneg : -((‖F x₀‖ / 2) ^ 2) ≤ ⟪v n, v n - F x₀⟫_ℝ := by
      have hid : ⟪v n, v n - F x₀⟫_ℝ + (‖F x₀‖ / 2) ^ 2 =
          ‖v n - (2 : ℝ)⁻¹ • F x₀‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      nlinarith [sq_nonneg ‖v n - (2 : ℝ)⁻¹ • F x₀‖]
    have hvn_lb : -(lam n * (‖F x₀‖ / 2) ^ 2) ≤ ⟪x n - x₀, v n - F x₀⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hvv_nonneg (hlam_pos n).le
      linarith
    have hlam_quarter : lam n * (‖F x₀‖ / 2) ^ 2 ≤ (‖F x₀‖ / 2) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hlam_le1 (sq_nonneg (‖F x₀‖ / 2))
    have hcomb : ‖x n - x₀‖ ^ 2 ≤ ⟪x n - x₀, z - x₀ - m₀ - F x₀⟫_ℝ + (‖F x₀‖ / 2) ^ 2 := by
      have hsum_in : ⟪x n - x₀, (z - x n - v n) - m₀⟫_ℝ + ⟪x n - x₀, v n - F x₀⟫_ℝ =
          ⟪x n - x₀, z - x₀ - m₀ - F x₀⟫_ℝ - ‖x n - x₀‖ ^ 2 := by
        rw [← inner_add_right,
          show ((z - x n - v n) - m₀) + (v n - F x₀) = (z - x₀ - m₀ - F x₀) - (x n - x₀) by abel,
          inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hcs : ‖x n - x₀‖ ^ 2 ≤ ‖x n - x₀‖ * ‖z - x₀ - m₀ - F x₀‖ + (‖F x₀‖ / 2) ^ 2 :=
      hcomb.trans (add_le_add_left (real_inner_le_norm (x n - x₀) (z - x₀ - m₀ - F x₀)) _)
    have hnorm_sub : ‖x n - x₀‖ ≤ R := by
      by_contra hgt
      push Not at hgt
      have ha : 0 ≤ ‖z - x₀ - m₀ - F x₀‖ := norm_nonneg _
      have hb : 0 ≤ ‖F x₀‖ / 2 := by positivity
      dsimp only [R] at hgt
      nlinarith [mul_nonneg ha hb]
    calc ‖x n‖ ≤ ‖x₀‖ + ‖x n - x₀‖ := by simpa using norm_add_le x₀ (x n - x₀)
      _ ≤ ‖x₀‖ + R := add_le_add_right hnorm_sub _
  have hu_bdd : IsBounded (Set.range u) := by
    obtain ⟨Cx, hCx_pos, hCx⟩ := hx_bdd.exists_pos_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + Cx + ‖x₀‖ + ‖F x₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h0_eq : MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (lam n)
        (x₀ + lam n • F x₀) = x₀ :=
      ((hF_max.eq_resolvent_iff (hlam_pos n)).mpr ⟨F x₀, rfl, rfl⟩).symm
    have hlip := (hF_max.isFirmlyNonexpansive_resolvent (hlam_pos n)).lipschitzWith_one.dist_le_mul
      (x n) (x₀ + lam n • F x₀)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    dsimp only [u]
    rw [h0_eq] at hlip
    have hlam_le1 : lam n ≤ 1 := by
      dsimp only [lam]
      exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hxn_le : ‖x n‖ ≤ Cx := hCx (x n) (Set.mem_range_self n)
    have hrhs : ‖x n - (x₀ + lam n • F x₀)‖ ≤ Cx + ‖x₀‖ + ‖F x₀‖ := by
      rw [show x n - (x₀ + lam n • F x₀) = (x n - x₀) - lam n • F x₀ by abel]
      calc ‖(x n - x₀) - lam n • F x₀‖
          ≤ ‖x n - x₀‖ + ‖lam n • F x₀‖ := norm_sub_le _ _
        _ ≤ (‖x n‖ + ‖x₀‖) + lam n * ‖F x₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
            exact add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (Cx + ‖x₀‖) + 1 * ‖F x₀‖ :=
            add_le_add (add_le_add_left hxn_le _)
              (mul_le_mul_of_nonneg_right hlam_le1 (norm_nonneg _))
        _ = Cx + ‖x₀‖ + ‖F x₀‖ := by ring
    calc ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (lam n) (x n)‖
        ≤ ‖x₀‖ + ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (lam n) (x n) - x₀‖ := by
          simpa using norm_add_le x₀
            (MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (lam n) (x n) - x₀)
      _ ≤ ‖x₀‖ + (Cx + ‖x₀‖ + ‖F x₀‖) := add_le_add_right (hlip.trans hrhs) _
      _ = ‖x₀‖ + Cx + ‖x₀‖ + ‖F x₀‖ := by ring
  have hv_bdd : IsBounded (Set.range v) := by
    refine (hF_bdd (Set.range u) hu_bdd).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨u n, Set.mem_range_self n, (hv_eq_Fu n).symm⟩
  obtain ⟨Cv, hCv_pos, hCv⟩ := hv_bdd.exists_pos_norm_le
  have hxu_norm_tendsto : Tendsto (fun n ↦ ‖x n - u n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hlam_tendsto.mul_const Cv)
    rw [hxu_eq n, norm_smul, Real.norm_of_nonneg (hlam_pos n).le]
    exact mul_le_mul_of_nonneg_left (hCv (v n) (Set.mem_range_self n)) (hlam_pos n).le
  have hx_cauchy_sq : ∀ n m : ℕ,
      ‖x n - x m‖ ^ 2 ≤ (‖x n - u n‖ + ‖x m - u m‖) * (2 * Cv) := fun n m ↦ by
    have hm_in := hM.isSetMonotone (hm_mem n) (hm_mem m)
    rw [show (z - x n - v n) - (z - x m - v m) = -(x n - x m) - (v n - v m) by abel,
      inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at hm_in
    have hf_in : 0 ≤ ⟪u n - u m, v n - v m⟫_ℝ := by
      rw [hv_eq_Fu n, hv_eq_Fu m, real_inner_comm]
      exact hF_mono (u n) (u m)
    have hsq_le : ‖x n - x m‖ ^ 2 ≤ ⟪(u n - x n) - (u m - x m), v n - v m⟫_ℝ := by
      have hdiff_in : ⟪u n - u m, v n - v m⟫_ℝ - ⟪x n - x m, v n - v m⟫_ℝ =
          ⟪(u n - x n) - (u m - x m), v n - v m⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      linarith
    have hv_diff : ‖v n - v m‖ ≤ 2 * Cv := (norm_sub_le _ _).trans <| by
      linarith [hCv (v n) (Set.mem_range_self n), hCv (v m) (Set.mem_range_self m)]
    have hux_diff : ‖(u n - x n) - (u m - x m)‖ ≤ ‖x n - u n‖ + ‖x m - u m‖ := by
      simpa [norm_sub_rev (u n), norm_sub_rev (u m)] using norm_sub_le (u n - x n) (u m - x m)
    exact (hsq_le.trans (real_inner_le_norm _ _)).trans
      (mul_le_mul hux_diff hv_diff (norm_nonneg _) (by positivity))
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ 2 / (4 * Cv) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxu_norm_tendsto (ε ^ 2 / (4 * Cv)) hδ
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn_lt : ‖x n - u n‖ < ε ^ 2 / (4 * Cv) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
    have hm_lt : ‖x m - u m‖ < ε ^ 2 / (4 * Cv) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm
    have hsq_lt : ‖x n - x m‖ ^ 2 < ε ^ 2 := by
      calc ‖x n - x m‖ ^ 2
          ≤ (‖x n - u n‖ + ‖x m - u m‖) * (2 * Cv) := hx_cauchy_sq n m
        _ < (ε ^ 2 / (4 * Cv) + ε ^ 2 / (4 * Cv)) * (2 * Cv) :=
            mul_lt_mul_of_pos_right (add_lt_add hn_lt hm_lt) (by positivity)
        _ = ε ^ 2 := by field_simp [hCv_pos.ne']; ring
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x n - x m)]
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hu_lim : Tendsto u atTop (𝓝 x_star) := by
    have hxu_lim : Tendsto (fun n ↦ x n - u n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hxu_norm_tendsto
    have hsub := hx_lim.sub hxu_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by abel
  have hv_lim : Tendsto v atTop (𝓝 (F x_star)) :=
    ((hF_cont.tendsto x_star).comp hu_lim).congr fun n ↦ (hv_eq_Fu n).symm
  have hm_lim : Tendsto (fun n ↦ z - x n - v n) atTop (𝓝 (z - x_star - F x_star)) :=
    (tendsto_const_nhds.sub hx_lim).sub hv_lim
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto x_star).comp hx_lim
  have hmem_star : z - x_star - F x_star ∈ M x_star :=
    hM.mem_of_tendsto_toWeakSpace_of_tendsto hx_weak hm_lim hm_mem
  exact ⟨x_star, z - x_star - F x_star, hmem_star, F x_star, rfl, by abel⟩

/-- On a real Hilbert space $H$, if $M : H \to \mathcal{P}(H)$ is maximally monotone and
$D : H \to H$ is $C^1$ and monotone with `LipschitzWith m` Fréchet derivative ($m \ge 0$),
then $M + D$ is maximally monotone. -/
theorem isMaximalMonotone_opAdd_of_contDiff_lipschitz_fderiv {M : H → Set H} {D : H → H} {m : ℝ≥0}
    (hM : MonotoneOperator.IsMaximalMonotone M)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (hD_lip : LipschitzWith m (fderiv ℝ D)) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opAdd M (MonotoneOperator.ofFun D)) := by
  refine isMaximalMonotone_opAdd_ofFun_of_mapsBounded hM hD_diff.continuous hD_mono fun s hs ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ := hs.exists_pos_norm_le
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖D 0‖ + ‖fderiv ℝ D 0‖ * C + (m : ℝ) / 2 * C ^ 2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu_le : ‖u‖ ≤ C := hC u hu
  have hquad := norm_D_le_quadratic_of_lipschitzWith_fderiv hD_diff hD_lip u
  have hmul : ‖fderiv ℝ D 0‖ * ‖u‖ ≤ ‖fderiv ℝ D 0‖ * C :=
    mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
  have hsq : (m : ℝ) / 2 * ‖u‖ ^ 2 ≤ (m : ℝ) / 2 * C ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (by positivity)
  linarith

end BrezisCrandallPazy

section DepProdOp

/-- Coordinatewise $L^2$-product operator on `PiLp 2 H` for a dependent family of set-valued
operators `S : ∀ i, H i → Set (H i)`. -/
def depProdOp {ι : Type*} {H : ι → Type*} (S : ∀ i, H i → Set (H i))
    (w : PiLp 2 H) : Set (PiLp 2 H) :=
  {v | ∀ i, v i ∈ S i (w i)}

/-- Definitional unfolding of `depProdOp`. -/
theorem depProdOp_def {ι : Type*} {H : ι → Type*} (S : ∀ i, H i → Set (H i))
    (w : PiLp 2 H) :
    depProdOp S w = {v | ∀ i, v i ∈ S i (w i)} :=
  rfl

/-- Membership characterization for `depProdOp`. -/
@[simp, grind =]
theorem mem_depProdOp_iff {ι : Type*} {H : ι → Type*} {S : ∀ i, H i → Set (H i)}
    {w v : PiLp 2 H} :
    v ∈ depProdOp S w ↔ ∀ i, v i ∈ S i (w i) :=
  Iff.rfl

/-- Coordinatewise $L^2$-product of a finite dependent family of monotone operators is monotone. -/
theorem isSetMonotone_depProdOp {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {S : ∀ i, H i → Set (H i)} (hS : ∀ i, MonotoneOperator.IsSetMonotone (S i)) :
    MonotoneOperator.IsSetMonotone (depProdOp S) := fun _ _ _ _ hu hv ↦ by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ hS i (hu i) (hv i)

/-- Coordinatewise $L^2$-product of a finite dependent family of maximally monotone operators on
real Hilbert spaces is maximally monotone. -/
theorem isMaximalMonotone_depProdOp {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    {S : ∀ i, H i → Set (H i)} (hS : ∀ i, MonotoneOperator.IsMaximalMonotone (S i)) :
    MonotoneOperator.IsMaximalMonotone (depProdOp S) := by
  have hmono := isSetMonotone_depProdOp fun i ↦ (hS i).isSetMonotone
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  refine ⟨WithLp.toLp 2 (fun i ↦ MonotoneOperator.resolvent (S i) 1 (y i)), fun i ↦ ?_⟩
  have hmem := (hS i).sub_resolvent_mem zero_lt_one (y i)
  simpa using hmem

end DepProdOp

end Papers.arxiv_2208_10680
