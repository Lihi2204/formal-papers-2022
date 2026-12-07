module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
public import Papers.arxiv_2203_14745.RiccatiMakns
public import Papers.arxiv_2203_14745.RiccatiTower
public import Papers.arxiv_2203_14745.ExpansionCoefficients
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 2: Order-by-Order Conservation and Quasi-Conservation Laws (`n = 0..5`)

This module formalizes all order-by-order (`n = 0, 1, 2, 3, 4, 5`) local and interval-integral
conservation and quasi-conservation laws of Section 2 (`sec:riccati`) of `arXiv:2203.14745v2`,
built on the closed-form Appendix A–B expansions in `ExpansionCoefficients`:

* Orders `n = 0, 1`: trivial zeroth order, field normalization law, and spatial flux balance.
* Order `n = 2`: auxiliary potential `mnlsPotentialAuxF` and local/integral momentum conservation.
* Order `n = 3`: repaired `χ_2` decomposition and local/integral energy conservation.
* Order `n = 4`: repaired `χ_3 = ∂ₓ χ₃ˣ + ∂ₜ χ₃ᵗ`, anomalous charge `Q^{(4)}_a` with local/integral
  anomaly balance, parity-odd bulk anomaly density, and vanishing symmetric spacetime integral.
* Order `n = 5`: repaired `χ_4` decomposition, `ℳ` identity, quasi-conserved charge `Q^{(5)}_a`
  with local/integral anomaly balance, parity-odd `β₁` with vanishing symmetric spacetime integral,
  and exact conservation in the standard AKNS limit.

## Main declarations

* `Papers.arxiv_2203_14745.makns_order_zero`, `Papers.arxiv_2203_14745.makns_order_one`,
  `Papers.arxiv_2203_14745.makns_momentum_conservation`,
  `Papers.arxiv_2203_14745.makns_energy_conservation`: exact local conservation laws at orders
  `n = 0, 1, 2, 3` with spatial interval-integral flux-balance corollaries.
* `Papers.arxiv_2203_14745.chiSeq_two_eq_xt`, `Papers.arxiv_2203_14745.chiSeq_three_eq_xt`,
  `Papers.arxiv_2203_14745.chiSeq_four_eq_xt`: repaired local decompositions of `χ_2, χ_3, χ_4`.
* `Papers.arxiv_2203_14745.makns_charge4a`, `Papers.arxiv_2203_14745.makns_charge5a`,
  `Papers.arxiv_2203_14745.beta1`, `Papers.arxiv_2203_14745.anomalyM`,
  `Papers.arxiv_2203_14745.spacetime_integral_chiSeq_three_anomaly_eq_zero`,
  `Papers.arxiv_2203_14745.spacetime_integral_beta1_eq_zero`: fourth- and fifth-order
  quasi-conservation laws and vanishing symmetric spacetime anomaly integrals.

## Source correspondence

* Section 2 (`sec:riccati`): `anocons` specializations at `n = 0..5` (`n1`–`charge5a1`) and
  parity-symmetric spacetime anomaly vanishing (`∫ dt ∫ dx = 0`) in `arXiv:2203.14745v2`.
  For the corresponding improper spatial (`∫_{-∞}^∞ dx`), Leibniz time-derivative (`dQ/dt`),
  improper spacetime (`∫_{-∞}^∞ dt ∫_{-∞}^∞ dx`), and asymptotic conservation theorems with
  explicit decay and integrability hypotheses, see `Papers.arxiv_2203_14745.RiccatiImproperCharges`.

## Formalization Notes

* Repaired terms: `+(i / 4) ∂ₓ[((1 / 2) V'(q̄ q) + q̄ q)(q̄ ∂ₓ q - q ∂ₓ q̄) - X q̄ q]` replacing
  `-(i / 4) ∂ₓ[X q̄ q - X (q ∂ₓ q̄ - q̄ ∂ₓ q)]` in `χ_2` (`chixt`); `(3 / 32) i q̄² ∂ₜ(q²)` and
  `+(1 / 16) ∂ₓ² q ∂ₓ² q̄` in `χ₃ˣ` (`chi3xt`); factor `i / 4` on `Q^{(4)}_a` (`charge4a`);
  `-5 (q̄ q)² (1 + (1 / 2) V'') ∂ₓ(q̄ q)` in `(16 / i) χ₄ˣ` and `(i / 32)(2 q̄ q + V')` in `β₁`.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spacetime Calculus & Flux-Balance Helpers -/

private lemma cdX {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX f) := contDiff_partialX_infty hf
private lemma cdX_iter {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using cdX ih
private lemma cdXS {f : ℝ × ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ partialX^[k + 1] f z) := cdX_iter hf (k + 1)
private lemma cdT {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialT f) := contDiff_partialT_infty hf
private lemma diffX_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p
private lemma daX {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := diffX_cd hf p
private lemma daXt {f : ℝ × ℝ → ℂ} {x t : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    DifferentiableAt ℝ (fun y ↦ f (y, t)) x := diffX_cd hf (x, t)
private lemma diffT_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p
private lemma daT {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := diffT_cd hf p
private lemma daP {F : ℝ → ℂ} {x : ℝ} {n : ℕ} (hf : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y ↦ F y ^ n) x := hf.pow n
private lemma daC {c : ℂ} {x : ℝ} : DifferentiableAt ℝ (fun _ : ℝ ↦ c) x :=
  differentiableAt_const _
private lemma daA {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.fun_add hg
private lemma daS {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y - g y) x := hf.fun_sub hg
private lemma daN {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ -f y) x := hf.fun_neg
private lemma daCM {c : ℂ} {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ c * f y) x := hf.const_mul c
private lemma daM {f g : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.fun_mul hg

private lemma daX_comp_rho {F : ℂ → ℂ} {F' : ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F F' (qb p * q p)) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    DifferentiableAt ℝ (fun y ↦ F (qb (y, p.2) * q (y, p.2))) p.1 :=
  (hF.scomp p.1 ((diffX_cd hqb p).fun_mul (diffX_cd hq p)).hasDerivAt).differentiableAt
private lemma px_comp_rho {F : ℂ → ℂ} {F' : ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F F' (qb p * q p)) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    partialX (fun z ↦ F (qb z * q z)) p = F' * (partialX qb p * q p + qb p * partialX q p) := by
  have hd := (hF.scomp p.1 ((diffX_cd hqb p).fun_mul (diffX_cd hq p)).hasDerivAt).deriv
  rw [partialX_apply]; change deriv (F ∘ fun y ↦ qb (y, p.2) * q (y, p.2)) p.1 = _
  rw [hd, smul_eq_mul, mul_comm, ← partialX_apply (fun z ↦ qb z * q z) p,
    partialX_mul (diffX_cd hqb p) (diffX_cd hq p)]
private lemma daT_comp_rho {F : ℂ → ℂ} {F' : ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F F' (qb p * q p)) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    DifferentiableAt ℝ (fun s ↦ F (qb (p.1, s) * q (p.1, s))) p.2 :=
  (hF.scomp p.2 ((diffT_cd hqb p).fun_mul (diffT_cd hq p)).hasDerivAt).differentiableAt
private lemma pt_comp_rho {F : ℂ → ℂ} {F' : ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F F' (qb p * q p)) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    partialT (fun z ↦ F (qb z * q z)) p = F' * (partialT qb p * q p + qb p * partialT q p) := by
  have hd := (hF.scomp p.2 ((diffT_cd hqb p).fun_mul (diffT_cd hq p)).hasDerivAt).deriv
  rw [partialT_apply]; change deriv (F ∘ fun s ↦ qb (p.1, s) * q (p.1, s)) p.2 = _
  rw [hd, smul_eq_mul, mul_comm, ← partialT_apply (fun z ↦ qb z * q z) p,
    partialT_mul (diffT_cd hqb p) (diffT_cd hq p)]
private lemma px_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by rw [partialX_pow hf 2]; norm_num
private lemma px_cube {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 3) p = 3 * f p ^ 2 * partialX f p := by rw [partialX_pow hf 3]; norm_num
private lemma pt_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) :
    partialT (fun z ↦ f z ^ 2) p = 2 * f p * partialT f p := by rw [partialT_pow hf 2]; norm_num
private lemma px_iter (f : ℝ × ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) :
    partialX (partialX^[k] f) p = partialX^[k + 1] f p :=
  congrFun (Function.iterate_succ_apply' partialX k f).symm p
private lemma px_px (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (partialX f) p = partialX^[2] f p := rfl

private lemma partialT_q_of_makns {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hmakns : IsMaknsSolution V' q qb) (z : ℝ × ℝ) :
    partialT q z = I * (partialX (partialX q) z - V' (qb z * q z) * q z) := by
  have h1 : I * (I * partialT q z + partialX (partialX q) z - V' (qb z * q z) * q z) = 0 := by
    rw [((isMaknsSolution_iff V' q qb).mp hmakns z).1, mul_zero]
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  linear_combination -h1 + hII * partialT q z
private lemma partialT_qb_of_makns {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hmakns : IsMaknsSolution V' q qb) (z : ℝ × ℝ) :
    partialT qb z = -I * (partialX (partialX qb) z - V' (qb z * q z) * qb z) := by
  have h1 : (-I) * (-I * partialT qb z + partialX (partialX qb) z -
      V' (qb z * q z) * qb z) = 0 := by
    rw [((isMaknsSolution_iff V' q qb).mp hmakns z).2, mul_zero]
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  linear_combination -h1 + hII * partialT qb z
private lemma partialT_iterX_q {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (k : ℕ) (p : ℝ × ℝ) :
    partialT (partialX^[k] q) p =
      I * (partialX^[k + 2] q p - partialX^[k] (fun z ↦ V' (qb z * q z) * q z) p) := by
  rw [partialT_iter_partialX hq k p,
    show partialT q = fun z ↦ I * (partialX^[2] q z - V' (qb z * q z) * q z)
      from funext (partialT_q_of_makns hmakns ·),
    partialX_iter_const_mul, partialX_iter_sub (cdX_iter hq 2) (hV'.mul hq) k p,
    ← Function.iterate_add_apply partialX k 2 q]
private lemma partialT_iterX_qb {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (k : ℕ) (p : ℝ × ℝ) :
    partialT (partialX^[k] qb) p =
      -I * (partialX^[k + 2] qb p - partialX^[k] (fun z ↦ V' (qb z * q z) * qb z) p) := by
  rw [partialT_iter_partialX hqb k p,
    show partialT qb = fun z ↦ -I * (partialX^[2] qb z - V' (qb z * q z) * qb z)
      from funext (partialT_qb_of_makns hmakns ·),
    partialX_iter_const_mul, partialX_iter_sub (cdX_iter hqb 2) (hV'.mul hqb) k p,
    ← Function.iterate_add_apply partialX k 2 qb]
private lemma iterX_q_shiftedParity {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hp : IsParityConjugatePair x₀ t₀ q qb) (k : ℕ) (p : ℝ × ℝ) :
    partialX^[k] q (shiftedParity x₀ t₀ p) = (-1 : ℂ) ^ k * partialX^[k] qb p := by
  induction k generalizing p with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using
      (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p
  | succ k ih =>
    have hcomp := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀)
      ((cdX_iter hq k).differentiable (by simp)) p
    rw [show (fun z ↦ partialX^[k] q (shiftedParity x₀ t₀ z)) =
        fun z ↦ (-1 : ℂ) ^ k * partialX^[k] qb z from funext (ih ·), partialX_const_mul] at hcomp
    rw [← px_iter q k, ← px_iter qb k, pow_succ]; linear_combination hcomp
private lemma iterX_qb_shiftedParity {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ} (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hp : IsParityConjugatePair x₀ t₀ q qb) (k : ℕ) (p : ℝ × ℝ) :
    partialX^[k] qb (shiftedParity x₀ t₀ p) = (-1 : ℂ) ^ k * partialX^[k] q p :=
  iterX_q_shiftedParity hqb ((isParityConjugatePair_iff x₀ t₀ qb q).mpr fun z ↦ hp.qb_apply z) k p
private lemma cont_slice_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    Continuous fun x : ℝ ↦ f (x, t) :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)
private lemma integral_partialT_eq_flux_sub {ρ J : ℝ × ℝ → ℂ} {t : ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hJx : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ J (y, t)) x)
    (hpde : ∀ x : ℝ, partialT ρ (x, t) = partialX J (x, t)) (a b : ℝ) :
    ∫ x in a..b, partialT ρ (x, t) = J (b, t) - J (a, t) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ J (x, t)) (fun x _ ↦ ?_)
    ((cont_slice_x (cdT hρ) t).intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hd := (hJx x).hasDerivAt; rwa [← partialX_apply J (x, t), ← hpde x] at hd
private lemma integral_partialT_eq_source_add_flux_sub {ρ S J : ℝ × ℝ → ℂ} {t : ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hJx : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ J (y, t)) x)
    (hpde : ∀ x : ℝ, partialT ρ (x, t) = S (x, t) + partialX J (x, t)) (a b : ℝ) :
    ∫ x in a..b, partialT ρ (x, t) = (∫ x in a..b, S (x, t)) + (J (b, t) - J (a, t)) := by
  have hS_int := (cont_slice_x hS t).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hJx_cont : Continuous fun x : ℝ ↦ partialX J (x, t) := by
    rw [show (fun x : ℝ ↦ partialX J (x, t)) = fun x ↦ partialT ρ (x, t) - S (x, t)
      from funext fun x ↦ by linear_combination -(hpde x)]
    exact (cont_slice_x (cdT hρ) t).sub (cont_slice_x hS t)
  have hJx_int := hJx_cont.intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [show (fun x : ℝ ↦ partialT ρ (x, t)) = fun x ↦ S (x, t) + partialX J (x, t) from funext hpde,
    intervalIntegral.integral_add hS_int hJx_int]
  congr 1; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ J (x, t))
    (fun x _ ↦ ?_) hJx_int
  have hd := (hJx x).hasDerivAt; rwa [← partialX_apply J (x, t)] at hd

/-! ### Order `n = 0` and Order `n = 1` (Field Normalization) -/

/-- Zeroth-order specialization of the quasi-conservation tower: `a_x^{(0)} = 0`,
`a_t^{(0)} = 0`, and `∂ₜ a_x^{(0)} + ∂ₓ a_t^{(0)} = 0`. -/
theorem makns_order_zero {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    maknsAx q qb 0 p = 0 ∧ maknsAt q qb 0 p = 0 ∧
      partialT (maknsAx q qb 0) p + partialX (maknsAt q qb 0) p = 0 := by
  refine ⟨by simp [maknsAx_apply, uSeq_zero], ?_,
    by simpa only [↓reduceIte] using anocons hq hqb hV' hmakns 0 p⟩
  simp only [maknsAt_apply, zero_add, uSeq_zero, uSeq_one, ↓reduceIte, mul_zero, add_zero]
  ring_nf; rw [Complex.I_sq]; ring

/-- First-order local conservation law for field normalization derived directly from the
modified AKNS equations. -/
theorem makns_order_one {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 2 : ℂ) * qb z * q z) p -
      partialX (fun z ↦ (1 / 2 : ℂ) * I * qb z * partialX q z -
        (1 / 2 : ℂ) * I * q z * partialX qb z) p = 0 := by
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daT | apply cdXS | apply cdX | apply cdT)) only
    [partialT_const_mul, partialT_mul]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_sub, partialX_mul]
  rw [partialT_q_of_makns hmakns p, partialT_qb_of_makns hmakns p]; ring

/-- First-order local conservation law deduced from the general quasi-conservation tower at
order `n = 1`. -/
theorem makns_order_one_of_anocons {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 2 : ℂ) * qb z * q z) p -
      partialX (fun z ↦ (1 / 2 : ℂ) * I * qb z * partialX q z -
        (1 / 2 : ℂ) * I * q z * partialX qb z) p = 0 := by
  have h := anocons hq hqb hV' hmakns 1 p
  have hax : maknsAx q qb 1 = fun z ↦ (1 / 2 : ℂ) * qb z * q z := by
    ext z; rw [maknsAx_apply, uSeq_one_eq]; ring_nf; rw [Complex.I_sq]; ring
  have hat : maknsAt q qb 1 = fun z ↦
      -((1 / 2 : ℂ) * I * qb z * partialX q z - (1 / 2 : ℂ) * I * q z * partialX qb z) := by
    ext z; rw [maknsAt_apply, uSeq_one_eq, uSeq_two_eq]
    simp only [one_ne_zero, ↓reduceIte, sub_zero]; ring
  rw [hax, hat, partialX_neg] at h
  simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, chiSeq_zero, sub_eq_add_neg] using h

/-- Spatial interval-integral flux balance for the field normalization density `q̄ q`. -/
theorem makns_norm_flux_balance {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (a b t : ℝ) :
    ∫ x in a..b, partialT (fun z ↦ qb z * q z) (x, t) =
      I * (qb (b, t) * partialX q (b, t) - q (b, t) * partialX qb (b, t)) -
        I * (qb (a, t) * partialX q (a, t) - q (a, t) * partialX qb (a, t)) := by
  refine integral_partialT_eq_flux_sub
    (J := fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) (hqb.mul hq)
    (fun x ↦ by
      repeat (first | assumption | apply daS | apply daCM | apply daM | apply daXt | apply cdX))
    (fun x ↦ ?_) a b
  have h1 := makns_order_one hq hqb hmakns (x, t)
  rw [show (fun z ↦ (1 / 2 : ℂ) * qb z * q z) = fun z ↦ (1 / 2 : ℂ) * (qb z * q z)
      from funext fun _ ↦ by ring,
    show (fun z ↦ (1 / 2 : ℂ) * I * qb z * partialX q z - (1 / 2 : ℂ) * I * q z * partialX qb z) =
      fun z ↦ (1 / 2 : ℂ) * (I * (qb z * partialX q z - q z * partialX qb z))
      from funext fun _ ↦ by ring,
    partialT_const_mul, partialX_const_mul] at h1
  linear_combination 2 * h1

/-! ### Order `n = 2` (Momentum Conservation) -/

/-- Auxiliary potential functional `F(ρ) = (1 / 2) ρ V'(ρ) - (1 / 2) V(ρ) + (1 / 2) ρ²`. -/
noncomputable def mnlsPotentialAuxF (V V' : ℂ → ℂ) (ρ : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ρ * V' ρ - (1 / 2 : ℂ) * V ρ + (1 / 2 : ℂ) * ρ ^ 2

/-- Function-level unfolding of `mnlsPotentialAuxF`. -/
theorem mnlsPotentialAuxF_def (V V' : ℂ → ℂ) :
    mnlsPotentialAuxF V V' =
      fun ρ ↦ (1 / 2 : ℂ) * ρ * V' ρ - (1 / 2 : ℂ) * V ρ + (1 / 2 : ℂ) * ρ ^ 2 := (rfl)

/-- Pointwise evaluation of `mnlsPotentialAuxF`. -/
@[simp]
theorem mnlsPotentialAuxF_apply (V V' : ℂ → ℂ) (ρ : ℂ) :
    mnlsPotentialAuxF V V' ρ =
      (1 / 2 : ℂ) * ρ * V' ρ - (1 / 2 : ℂ) * V ρ + (1 / 2 : ℂ) * ρ ^ 2 := (rfl)

/-- Second-order local quasi-conservation law from the infinite tower at `n = 2`. -/
theorem makns_order_two {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ (1 / 4 : ℂ) * I * qb z * partialX q z) p +
      partialX (fun z ↦ (1 / 4 : ℂ) *
        ((qb z * q z) ^ 2 + qb z * partialX (partialX q) z - partialX qb z * partialX q z)) p =
      chiSeq V' q qb 1 p := by
  have h := anocons_succ hq hqb hV' hmakns 1 p
  have hax : maknsAx q qb 2 = fun z ↦ (1 / 4 : ℂ) * I * qb z * partialX q z := by
    ext z; rw [maknsAx_apply, uSeq_two_eq]; ring
  have hat : maknsAt q qb 2 = fun z ↦ (1 / 4 : ℂ) *
      ((qb z * q z) ^ 2 + qb z * partialX (partialX q) z - partialX qb z * partialX q z) := by
    ext z; rw [maknsAt_apply, uSeq_two_eq, uSeq_three_eq]
    simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
    rw [← px_px]; ring_nf; rw [Complex.I_sq]; ring
  rwa [hax, hat] at h

/-- Identity rewriting the first anomaly `χ_1` as `(1 / 2) ∂ₓ F(q̄ q)`. -/
theorem chiSeq_one_eq_potentialAux {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV : HasDerivAt V (V' (qb p * q p)) (qb p * q p))
    (hV' : DifferentiableAt ℝ (fun y ↦ V' (qb (y, p.2) * q (y, p.2))) p.1) :
    chiSeq V' q qb 1 p =
      (1 / 2 : ℂ) * partialX (fun z ↦ mnlsPotentialAuxF V V' (qb z * q z)) p := by
  simp only [mnlsPotentialAuxF_apply]
  have hVx := daX_comp_rho hV hqb hq
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul, px_sq, px_comp_rho hV hqb hq]
  have hX : deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply,
      partialX_add (hV'.const_mul _) ((diffX_cd hqb p).fun_mul (diffX_cd hq p)),
      partialX_const_mul, partialX_mul (diffX_cd hqb p) (diffX_cd hq p)]; ring
  rw [chiSeq_one_eq, hX]; ring

/-- Local momentum conservation law deduced from the second-order Riccati law and
`χ_1 = (1 / 2) ∂ₓ F(q̄ q)`. -/
theorem makns_momentum_conservation {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : HasDerivAt V (V' (qb p * q p)) (qb p * q p)) (hmakns : IsMaknsSolution V' q qb) :
    partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) p +
      partialX (fun z ↦ qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
        2 * partialX qb z * partialX q z - 2 * qb z * q z * V' (qb z * q z) +
        2 * V (qb z * q z)) p = 0 := by
  have hn2 := makns_order_two hq hqb hV' hmakns p
  have hV'x := diffX_cd hV' p; have hVx := daX_comp_rho hV hqb hq
  rw [chiSeq_one_eq_potentialAux hq hqb hV hV'x] at hn2
  have hpt_rho : ∀ z : ℝ × ℝ, partialT (fun w ↦ qb w * q w) z =
      I * (qb z * partialX (partialX q) z - q z * partialX (partialX qb) z) := fun z ↦ by
    rw [partialT_mul (diffT_cd hqb z) (diffT_cd hq z), partialT_q_of_makns hmakns z,
      partialT_qb_of_makns hmakns z]; ring
  have hschwarz : partialT (partialX (fun z ↦ qb z * q z)) p =
      I * partialX (fun z ↦ qb z * partialX (partialX q) z - q z * partialX (partialX qb) z) p := by
    rw [partialT_partialX_eq ((hqb.mul hq).of_le (by simp)) p, funext hpt_rho, partialX_const_mul]
  have hdens : (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) =
      fun z ↦ 8 * ((1 / 4 : ℂ) * I * qb z * partialX q z) -
        I * partialX (fun w ↦ qb w * q w) z := by
    ext z; rw [partialX_mul (diffX_cd hqb z) (diffX_cd hq z)]; ring
  have hdt_split : partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) p =
      8 * partialT (fun z ↦ (1 / 4 : ℂ) * I * qb z * partialX q z) p -
        I * partialT (partialX (fun w ↦ qb w * q w)) p := by
    rw [hdens]
    have d1 : DifferentiableAt ℝ (fun s ↦ 8 * ((1 / 4 : ℂ) * I * qb (p.1, s) *
        partialX q (p.1, s))) p.2 := by
      repeat (first | assumption | apply daCM | apply daM | apply daT | apply cdX)
    have d2 := (diffT_cd (cdX (hqb.mul hq)) p).const_mul I
    rw [partialT_sub d1 d2, partialT_const_mul, partialT_const_mul]
  have hflux_eq :
      (fun z ↦ qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
        2 * partialX qb z * partialX q z - 2 * qb z * q z * V' (qb z * q z) + 2 * V (qb z * q z)) =
      fun z ↦ 8 * ((1 / 4 : ℂ) * ((qb z * q z) ^ 2 + qb z * partialX (partialX q) z -
          partialX qb z * partialX q z)) - 4 * mnlsPotentialAuxF V V' (qb z * q z) -
        (qb z * partialX (partialX q) z - q z * partialX (partialX qb) z) := by
    ext z; simp only [mnlsPotentialAuxF_apply]; ring
  have hF_dx : DifferentiableAt ℝ (fun y ↦ mnlsPotentialAuxF V V' (qb (y, p.2) * q (y, p.2))) p.1 :=
    by
      simp only [mnlsPotentialAuxF_apply]
      repeat (first | assumption | apply daA | apply daS | apply daCM | apply daM | apply daX)
  have df2 : DifferentiableAt ℝ (fun y ↦ 8 * ((1 / 4 : ℂ) * ((qb (y, p.2) * q (y, p.2)) ^ 2 +
      qb (y, p.2) * partialX (partialX q) (y, p.2) -
      partialX qb (y, p.2) * partialX q (y, p.2)))) p.1 := by
    repeat (first
      | assumption | apply daA | apply daS | apply daCM | apply daM | apply daX | apply cdX)
  have df3 : DifferentiableAt ℝ (fun y ↦ qb (y, p.2) * partialX (partialX q) (y, p.2) -
      q (y, p.2) * partialX (partialX qb) (y, p.2)) p.1 := by
    repeat (first | assumption | apply daS | apply daM | apply daX | apply cdX)
  have hflux_dx : partialX (fun z ↦ qb z * partialX (partialX q) z +
        q z * partialX (partialX qb) z - 2 * partialX qb z * partialX q z -
        2 * qb z * q z * V' (qb z * q z) + 2 * V (qb z * q z)) p =
      8 * partialX (fun z ↦ (1 / 4 : ℂ) * ((qb z * q z) ^ 2 + qb z * partialX (partialX q) z -
          partialX qb z * partialX q z)) p -
        4 * partialX (fun z ↦ mnlsPotentialAuxF V V' (qb z * q z)) p -
        partialX (fun z ↦ qb z * partialX (partialX q) z - q z * partialX (partialX qb) z) p := by
    rw [hflux_eq, partialX_sub (df2.fun_sub (hF_dx.const_mul 4)) df3,
      partialX_sub df2 (hF_dx.const_mul 4)]; simp only [partialX_const_mul]
  rw [hdt_split, hschwarz, hflux_dx]
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  linear_combination 8 * hn2 -
    hII * partialX (fun z ↦ qb z * partialX (partialX q) z - q z * partialX (partialX qb) z) p

/-- Spatial interval-integral flux balance for the momentum density `i (q̄ ∂ₓ q - q ∂ₓ q̄)`. -/
theorem makns_momentum_flux_balance {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t) * q (x, t))) (qb (x, t) * q (x, t)))
    (hmakns : IsMaknsSolution V' q qb) (a b : ℝ) :
    let flux : ℝ × ℝ → ℂ := fun z ↦
      qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
        2 * partialX qb z * partialX q z - 2 * qb z * q z * V' (qb z * q z) + 2 * V (qb z * q z);
    ∫ x in a..b, partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) (x, t) =
      -(flux (b, t) - flux (a, t)) := by
  intro flux
  have hdens_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) :=
    contDiff_const.mul ((hqb.mul (cdX hq)).sub (hq.mul (cdX hqb)))
  have h := integral_partialT_eq_flux_sub (J := fun z ↦ -flux z) hdens_cd
    (fun x ↦ by
      have hVx : DifferentiableAt ℝ (fun y ↦ V (qb (y, t) * q (y, t))) x :=
        daX_comp_rho (p := (x, t)) (hV x) hqb hq
      have hV'x : DifferentiableAt ℝ (fun y ↦ V' (qb (y, t) * q (y, t))) x := diffX_cd hV' (x, t)
      dsimp only [flux]
      repeat (first
        | assumption | apply daA | apply daS | apply daN | apply daCM | apply daM | apply daXt
        | apply cdX))
    (fun x ↦ by
      rw [partialX_neg]
      linear_combination makns_momentum_conservation (p := (x, t)) hq hqb hV' (hV x) hmakns) a b
  rw [h]; ring

/-! ### Order `n = 3` (Energy Conservation) -/

/-- Third-order local quasi-conservation law from the infinite tower at `n = 3`. -/
theorem makns_order_three {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ -(1 / 8 : ℂ) * (qb z * q z) ^ 2 -
        (1 / 8 : ℂ) * qb z * partialX (partialX q) z) p -
      partialX (fun z ↦ 2 * I * qb z * uSeq q qb 4 z + partialX qb z * uSeq q qb 3 z) p =
      chiSeq V' q qb 2 p := by
  have h := anocons_succ hq hqb hV' hmakns 2 p
  have hax : maknsAx q qb 3 = fun z ↦
      -(1 / 8 : ℂ) * (qb z * q z) ^ 2 - (1 / 8 : ℂ) * qb z * partialX (partialX q) z := by
    ext z; rw [maknsAx_apply, uSeq_three_eq, ← px_px]; ring_nf; rw [Complex.I_sq]; ring
  have hat : maknsAt q qb 3 = fun z ↦
      -(2 * I * qb z * uSeq q qb 4 z + partialX qb z * uSeq q qb 3 z) := by
    ext z; rw [maknsAt_apply]; simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  rwa [hax, hat, partialX_neg, ← sub_eq_add_neg] at h

/-- Repaired local divergence identity for `χ_2` using
`((1 / 2) V'(q̄ q) + q̄ q)(q̄ ∂ₓ q - q ∂ₓ q̄)` inside `+(i / 4) ∂ₓ[... - X q̄ q]` (`chixt`). -/
theorem chiSeq_two_eq_xt {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : HasDerivAt V (V' (qb p * q p)) (qb p * q p)) (hmakns : IsMaknsSolution V' q qb) :
    chiSeq V' q qb 2 p =
      -(1 / 8 : ℂ) * partialT (fun z ↦ V (qb z * q z) + (qb z * q z) ^ 2) p +
        (1 / 4 : ℂ) * I * partialX (fun z ↦
          ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
            (qb z * partialX q z - q z * partialX qb z) -
          deformationAnomalyX V' q qb z * qb z * q z) p := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hVt := daT_comp_rho hV hqb hq; have hV'x := diffX_cd hV' p
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daT | apply cdXS | apply cdX | apply cdT)) only
    [partialT_add, pt_sq, partialT_mul, pt_comp_rho hV hqb hq]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul]
  rw [chiSeq_two_eq hq hqb hV' p, partialX_V'_eq_anomaly hq hqb hV' p,
    partialT_q_of_makns hmakns p, partialT_qb_of_makns hmakns p]; ring

/-- Local energy conservation law for the Hamiltonian density `∂ₓ q̄ ∂ₓ q + V(q̄ q)`. -/
theorem makns_energy_conservation {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : HasDerivAt V (V' (qb p * q p)) (qb p * q p)) (hmakns : IsMaknsSolution V' q qb) :
    partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) p -
      partialX (fun z ↦
        I * (partialX qb z * partialX (partialX q) z - partialX q z * partialX (partialX qb) z) -
        I * V' (qb z * q z) * (partialX qb z * q z - qb z * partialX q z)) p = 0 := by
  have hn3 := makns_order_three hq hqb hV' hmakns p
  rw [chiSeq_two_eq_xt hq hqb hV' hV hmakns] at hn3
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hVt := daT_comp_rho hV hqb hq; have hV'x := diffX_cd hV' p
  have hqbqx_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ qb z * partialX q z) := hqb.mul (cdX hq)
  have hschwarz : partialT (partialX (fun z ↦ qb z * partialX q z)) p =
      partialX (partialT (fun z ↦ qb z * partialX q z)) p :=
    partialT_partialX_eq (hqbqx_cd.of_le (by simp)) p
  have hpt_qb_qx : ∀ z : ℝ × ℝ, partialT (fun w ↦ qb w * partialX q w) z =
      -I * (partialX^[2] qb z - V' (qb z * q z) * qb z) * partialX q z +
        qb z * (I * (partialX^[3] q z - partialX (fun w ↦ V' (qb w * q w) * q w) z)) := fun z ↦ by
    rw [partialT_mul (diffT_cd hqb z) (diffT_cd (cdX hq) z), partialT_qb_of_makns hmakns z,
      show partialT (partialX q) z = partialT (partialX^[1] q) z from rfl,
      partialT_iterX_q hq hV' hmakns 1 z]; rfl
  have hdens_eq : (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) =
      fun z ↦ 8 * (-(1 / 8 : ℂ) * (qb z * q z) ^ 2 - (1 / 8 : ℂ) * qb z * partialX (partialX q) z) +
        (V (qb z * q z) + (qb z * q z) ^ 2) + partialX (fun w ↦ qb w * partialX q w) z := by
    ext z; rw [partialX_mul (diffX_cd hqb z) (diffX_cd (cdX hq) z)]; ring
  have hdt_split : partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) p =
      8 * partialT (fun z ↦ -(1 / 8 : ℂ) * (qb z * q z) ^ 2 -
          (1 / 8 : ℂ) * qb z * partialX (partialX q) z) p +
        partialT (fun z ↦ V (qb z * q z) + (qb z * q z) ^ 2) p +
        partialT (partialX (fun w ↦ qb w * partialX q w)) p := by
    rw [hdens_eq]; have d3 := diffT_cd (cdX hqbqx_cd) p
    have d1 : DifferentiableAt ℝ (fun s ↦ 8 * (-(1 / 8 : ℂ) * (qb (p.1, s) * q (p.1, s)) ^ 2 -
        (1 / 8 : ℂ) * qb (p.1, s) * partialX (partialX q) (p.1, s))) p.2 := by
      repeat (first | assumption | apply daS | apply daCM | apply daM | apply daT | apply cdX)
    have d2 : DifferentiableAt ℝ (fun s ↦ V (qb (p.1, s) * q (p.1, s)) +
        (qb (p.1, s) * q (p.1, s)) ^ 2) p.2 := by
      repeat (first | assumption | apply daA | apply daCM | apply daM | apply daT)
    rw [partialT_add (d1.fun_add d2) d3, partialT_add d1 d2, partialT_const_mul]
  have hu3 := contDiff_uSeq hq hqb 3; have hu4 := contDiff_uSeq hq hqb 4
  have hflux_eq :
      (fun z ↦ I * (partialX qb z * partialX (partialX q) z -
          partialX q z * partialX (partialX qb) z) -
        I * V' (qb z * q z) * (partialX qb z * q z - qb z * partialX q z)) =
      fun z ↦ 8 * (2 * I * qb z * uSeq q qb 4 z + partialX qb z * uSeq q qb 3 z) +
        2 * I * (((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
            (qb z * partialX q z - q z * partialX qb z) -
          deformationAnomalyX V' q qb z * qb z * q z) +
        partialT (fun w ↦ qb w * partialX q w) z := by
    ext z; rw [uSeq_three_eq, uSeq_four_eq hq hqb, hpt_qb_qx z,
      partialX_mul (diffX_cd hV' z) (diffX_cd hq z), partialX_V'_eq_anomaly hq hqb hV' z,
      px_px q z, px_px qb z]; ring
  have df1 : DifferentiableAt ℝ (fun y ↦ 8 * (2 * I * qb (y, p.2) * uSeq q qb 4 (y, p.2) +
      partialX qb (y, p.2) * uSeq q qb 3 (y, p.2))) p.1 := by
    repeat (first | assumption | apply daA | apply daCM | apply daM | apply daX | apply cdX)
  have df2 : DifferentiableAt ℝ (fun y ↦ 2 * I *
      (((1 / 2 : ℂ) * V' (qb (y, p.2) * q (y, p.2)) + qb (y, p.2) * q (y, p.2)) *
          (qb (y, p.2) * partialX q (y, p.2) - q (y, p.2) * partialX qb (y, p.2)) -
        deformationAnomalyX V' q qb (y, p.2) * qb (y, p.2) * q (y, p.2))) p.1 := by
    repeat (first
      | assumption | apply daA | apply daS | apply daCM | apply daM | apply daX | apply cdX)
  rw [hdt_split, hschwarz, hflux_eq, partialX_add (df1.fun_add df2) (diffX_cd (cdT hqbqx_cd) p),
    partialX_add df1 df2, partialX_const_mul, partialX_const_mul]
  linear_combination 8 * hn3

/-- Spatial interval-integral flux balance for the energy density `∂ₓ q̄ ∂ₓ q + V(q̄ q)`. -/
theorem makns_energy_flux_balance {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V (qb z * q z)))
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t) * q (x, t))) (qb (x, t) * q (x, t)))
    (hmakns : IsMaknsSolution V' q qb) (a b : ℝ) :
    let flux : ℝ × ℝ → ℂ := fun z ↦
      I * (partialX qb z * partialX (partialX q) z - partialX q z * partialX (partialX qb) z) -
        I * V' (qb z * q z) * (partialX qb z * q z - qb z * partialX q z);
    ∫ x in a..b, partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) (x, t) =
      flux (b, t) - flux (a, t) := by
  intro flux; refine integral_partialT_eq_flux_sub (((cdX hqb).mul (cdX hq)).add hV_cd)
    (fun x ↦ by
      have hV'x := diffX_cd hV' (x, t); dsimp only [flux]
      repeat (first | assumption | apply daS | apply daCM | apply daM | apply daXt | apply cdX))
    (fun x ↦ by linear_combination makns_energy_conservation (p := (x, t)) hq hqb hV' (hV x) hmakns)
    a b

/-! ### Order `n = 4` (Trivial Fourth Charge and Anomalous Charge `Q^{(4)}_a`) -/

/-- Fourth-order local quasi-conservation law from the infinite tower at `n = 4`. -/
theorem makns_order_four {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (fun z ↦ -(3 / 16 : ℂ) * I * qb z ^ 2 * q z * partialX q z -
        (1 / 32 : ℂ) * I * partialX (fun w ↦ (qb w * q w) ^ 2) z -
        (1 / 16 : ℂ) * I * qb z * partialX^[3] q z) p -
      partialX (fun z ↦ 2 * I * qb z * uSeq q qb 5 z + partialX qb z * uSeq q qb 4 z) p =
      chiSeq V' q qb 3 p := by
  have h := anocons_succ hq hqb hV' hmakns 3 p
  have hax : maknsAx q qb 4 = fun z ↦
      -(3 / 16 : ℂ) * I * qb z ^ 2 * q z * partialX q z -
        (1 / 32 : ℂ) * I * partialX (fun w ↦ (qb w * q w) ^ 2) z -
        (1 / 16 : ℂ) * I * qb z * partialX^[3] q z := by
    ext z; rw [maknsAx_apply, uSeq_four_eq hq hqb, px_sq ((diffX_cd hqb z).fun_mul (diffX_cd hq z)),
      partialX_mul (diffX_cd hqb z) (diffX_cd hq z)]; ring
  have hat : maknsAt q qb 4 = fun z ↦
      -(2 * I * qb z * uSeq q qb 5 z + partialX qb z * uSeq q qb 4 z) := by
    ext z; rw [maknsAt_apply]; simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  rwa [hax, hat, partialX_neg, ← sub_eq_add_neg] at h

/-- Temporal potential `χ₃ᵗ` in the local divergence decomposition `χ_3 = ∂ₓ χ₃ˣ + ∂ₜ χ₃ᵗ`. -/
noncomputable def chi3t (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  -(3 / 16 : ℂ) * I * qb z * q z * qb z * partialX q z - (1 / 16 : ℂ) * I * qb z * partialX^[3] q z

/-- Function-level unfolding of `chi3t`. -/
theorem chi3t_def (q qb : ℝ × ℝ → ℂ) : chi3t q qb = fun z ↦
    -(3 / 16 : ℂ) * I * qb z * q z * qb z * partialX q z -
      (1 / 16 : ℂ) * I * qb z * partialX^[3] q z := (rfl)

/-- Pointwise evaluation of `chi3t`. -/
@[simp] theorem chi3t_apply (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : chi3t q qb z =
    -(3 / 16 : ℂ) * I * qb z * q z * qb z * partialX q z -
      (1 / 16 : ℂ) * I * qb z * partialX^[3] q z := (rfl)

/-- Spatial potential `χ₃ˣ` in the repaired local divergence decomposition
`χ_3 = ∂ₓ χ₃ˣ + ∂ₜ χ₃ᵗ`. -/
noncomputable def chi3x (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z +
    (3 / 8 : ℂ) * H₁ (qb z * q z) + (1 / 8 : ℂ) * qb z * q z *
      partialX (deformationAnomalyX V' q qb) z -
    (1 / 8 : ℂ) * deformationAnomalyX V' q qb z * partialX (fun w ↦ qb w * q w) z -
    (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 +
    (3 / 8 : ℂ) * qb z * q z * partialX qb z * partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
    (3 / 32 : ℂ) * I * qb z ^ 2 * partialT (fun w ↦ q w ^ 2) z -
    (1 / 16 : ℂ) * V' (qb z * q z) * (q z * partialX^[2] qb z + qb z * partialX^[2] q z) +
    (1 / 16 : ℂ) * V' (qb z * q z) * partialX q z * partialX qb z +
    (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
      partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z) +
    (1 / 16 : ℂ) * partialX^[2] q z * partialX^[2] qb z

/-- Function-level unfolding of `chi3x`. -/
theorem chi3x_def (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : chi3x V' H₁ H₂ q qb = fun z ↦
    (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z +
      (3 / 8 : ℂ) * H₁ (qb z * q z) + (1 / 8 : ℂ) * qb z * q z *
        partialX (deformationAnomalyX V' q qb) z -
      (1 / 8 : ℂ) * deformationAnomalyX V' q qb z * partialX (fun w ↦ qb w * q w) z -
      (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 +
      (3 / 8 : ℂ) * qb z * q z * partialX qb z * partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
      (3 / 32 : ℂ) * I * qb z ^ 2 * partialT (fun w ↦ q w ^ 2) z -
      (1 / 16 : ℂ) * V' (qb z * q z) * (q z * partialX^[2] qb z + qb z * partialX^[2] q z) +
      (1 / 16 : ℂ) * V' (qb z * q z) * partialX q z * partialX qb z +
      (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
        partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z) +
      (1 / 16 : ℂ) * partialX^[2] q z * partialX^[2] qb z := (rfl)

/-- Pointwise evaluation of `chi3x`. -/
@[simp] theorem chi3x_apply (V' H₁ H₂ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    chi3x V' H₁ H₂ q qb z =
      (3 / 8 : ℂ) * deformationAnomalyX V' q qb z * qb z * partialX q z +
        (3 / 8 : ℂ) * H₁ (qb z * q z) + (1 / 8 : ℂ) * qb z * q z *
          partialX (deformationAnomalyX V' q qb) z -
        (1 / 8 : ℂ) * deformationAnomalyX V' q qb z * partialX (fun w ↦ qb w * q w) z -
        (1 / 16 : ℂ) * partialX (fun w ↦ qb w * q w) z ^ 2 +
        (3 / 8 : ℂ) * qb z * q z * partialX qb z * partialX q z - (3 / 8 : ℂ) * H₂ (qb z * q z) +
        (3 / 32 : ℂ) * I * qb z ^ 2 * partialT (fun w ↦ q w ^ 2) z -
        (1 / 16 : ℂ) * V' (qb z * q z) * (q z * partialX^[2] qb z + qb z * partialX^[2] q z) +
        (1 / 16 : ℂ) * V' (qb z * q z) * partialX q z * partialX qb z +
        (1 / 16 : ℂ) * I * (partialT q z * partialX^[2] qb z -
          partialX (partialT q) z * partialX qb z + qb z * partialT (partialX^[2] q) z) +
        (1 / 16 : ℂ) * partialX^[2] q z * partialX^[2] qb z := (rfl)

/-- Repaired fourth-order divergence identity `χ_3 = ∂ₓ χ₃ˣ + ∂ₜ χ₃ᵗ`. -/
theorem chiSeq_three_eq_xt {V' V'' H₁ H₂ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : HasDerivAt V' (V'' (qb p * q p)) (qb p * q p))
    (hH₁ : HasDerivAt H₁ (-(V'' (qb p * q p) / 2 + 1) * (qb p * q p) ^ 2) (qb p * q p))
    (hH₂ : HasDerivAt H₂ (qb p * q p * V' (qb p * q p)) (qb p * q p))
    (hmakns : IsMaknsSolution V' q qb) :
    chiSeq V' q qb 3 p = partialX (chi3x V' H₁ H₂ q qb) p + partialT (chi3t q qb) p := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hH1x := daX_comp_rho hH₁ hqb hq; have hH2x := daX_comp_rho hH₂ hqb hq
  have hV'x := diffX_cd hV' p; have hrhox := diffX_cd (cdX (hqb.mul hq)) p
  have hqt2x := diffX_cd (cdT (hq.pow 2)) p; have hqxxtx := diffX_cd (cdT (cdX_iter hq 2)) p
  have hqt_cd := cdT hq; have hV'q_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z) * q z) :=
    hV'.mul hq
  have hV'qx2 := diffX_cd (cdX_iter hV'q_cd 2) p
  have hqt2 : partialT (fun w ↦ q w ^ 2) = fun w ↦ 2 * q w * partialT q w :=
    funext fun w ↦ pt_sq (diffT_cd hq w)
  have hqxxt : partialT (partialX^[2] q) = fun w ↦
      I * (partialX^[4] q w - partialX^[2] (fun z ↦ V' (qb z * q z) * q z) w) :=
    funext (partialT_iterX_q hq hV' hmakns 2)
  have hqt_fn : partialT q = fun z ↦ I * (partialX^[2] q z - V' (qb z * q z) * q z) :=
    funext (partialT_q_of_makns hmakns ·)
  rw [chi3x_def, chi3t_def]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul, px_sq, px_comp_rho hH₁ hqb hq,
      px_comp_rho hH₂ hqb hq, px_iter, px_px]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daT | apply cdXS | apply cdX | apply cdT)) only
    [partialT_const_mul, partialT_sub, partialT_mul]
  rw [hqt2, hqxxt]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_sub, partialX_mul, px_iter]
  rw [hqt_fn]
  have hdx_qt : partialX (fun z ↦ I * (partialX^[2] q z - V' (qb z * q z) * q z)) p =
      I * (partialX^[3] q p - partialX (fun z ↦ V' (qb z * q z) * q z) p) := by
    have := diffX_cd hV'q_cd p
    simp (discharger := repeat (first
        | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
        | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
      [partialX_const_mul, partialX_sub, px_iter]
  have hdx2_qt : partialX^[2] (fun z ↦ I * (partialX^[2] q z - V' (qb z * q z) * q z)) p =
      I * (partialX^[4] q p - partialX^[2] (fun z ↦ V' (qb z * q z) * q z) p) := by
    rw [partialX_iter_const_mul, partialX_iter_sub (cdX_iter hq 2) hV'q_cd 2 p]; rfl
  rw [hdx_qt, hdx2_qt, partialX_mul hV'x (diffX_cd hq p), partialX2_mul_cd hV' hq p,
    partialX3_mul_cd hV' hq p, show partialT (partialX q) p = partialT (partialX^[1] q) p from rfl,
    partialT_iterX_q hq hV' hmakns 1 p, partialT_iterX_q hq hV' hmakns 3 p,
    partialT_qb_of_makns hmakns p]
  dsimp only; simp only [Nat.reduceAdd, Function.iterate_one]
  rw [partialX_mul hV'x (diffX_cd hq p), partialX3_mul_cd hV' hq p,
    partialX_V'_eq_anomaly hq hqb hV' p, partialX2_V'_eq_anomaly hq hqb hV' p,
    partialX3_V'_eq_anomaly hq hqb hV' p, chiSeq_three_eq hq hqb hV' p]
  have hX_p : deformationAnomalyX V' q qb p =
      -((1 / 2 : ℂ) * V'' (qb p * q p) + 1) * (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply, partialX_add (hV'x.const_mul _)
      ((diffX_cd hqb p).fun_mul (diffX_cd hq p)), partialX_const_mul, px_comp_rho hV'' hqb hq,
      partialX_mul (diffX_cd hqb p) (diffX_cd hq p)]; ring
  have hX_split : (3 / 8 : ℂ) * (-(V'' (qb p * q p) / 2 + 1) * (qb p * q p) ^ 2 *
        (partialX qb p * q p + qb p * partialX q p)) =
      (3 / 8 : ℂ) * (qb p * q p) ^ 2 * deformationAnomalyX V' q qb p := by rw [hX_p]; ring
  rw [hX_split, px_px]; ring_nf; rw [Complex.I_sq]; ring

/-- Decomposition of `-8 χ_3` into a spatial surface derivative minus the bulk fourth-order
anomaly density. -/
theorem chiSeq_three_anomaly_decomp {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ) :
    let X := deformationAnomalyX V' q qb;
    -8 * chiSeq V' q qb 3 p =
      -3 * partialX (fun z ↦ qb z * partialX q z * X z) p -
        (3 * (qb p * q p) ^ 2 * X p + qb p * q p * partialX (partialX X) p -
          3 * partialX qb p * partialX q p * X p) := by
  intro X; have hX := contDiff_deformationAnomalyX hq hqb hV'; rw [chiSeq_three_eq hq hqb hV' p]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_mul, px_px]
  dsimp only [X]; ring

/-- The bulk fourth-order anomaly density `3 (q̄ q)² X + q̄ q ∂ₓ² X - 3 ∂ₓ q̄ ∂ₓ q X` is
parity-odd under shifted parity and delayed time reversal when `(q, q̄)` is parity-conjugate. -/
theorem isParityOdd_chiSeq_three_anomaly {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb) :
    let X := deformationAnomalyX V' q qb;
    IsParityOdd x₀ t₀ (fun z ↦ 3 * (qb z * q z) ^ 2 * X z +
      qb z * q z * partialX (partialX X) z - 3 * partialX qb z * partialX q z * X z) := by
  intro X; have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hX_odd := IsParityConjugatePair.deformationAnomalyX_odd hp
    (((contDiff_const.mul hV').add (hqb.mul hq)).differentiable (by simp))
  have hXxx_odd :=
    (hX_odd.partialX (hX.differentiable (by simp))).partialX ((cdX hX).differentiable (by simp))
  rw [isParityOdd_iff]; intro p
  have h1 := iterX_q_shiftedParity hq hp 1 p; have h2 := iterX_qb_shiftedParity hqb hp 1 p
  simp only [Function.iterate_one, pow_one, neg_one_mul] at h1 h2
  rw [(isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, hp.qb_apply p, h1, h2,
    (isParityOdd_iff x₀ t₀ X).mp hX_odd p,
    (isParityOdd_iff x₀ t₀ (partialX (partialX X))).mp hXxx_odd p]; ring

/-- Density of the fourth-order anomalous charge `Q^{(4)}_a` with repaired factor `i / 4`. -/
noncomputable def q4aDensity (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (I / 4 : ℂ) * (3 * qb z * q z * (qb z * partialX q z - q z * partialX qb z) +
    qb z * partialX^[3] q z - q z * partialX^[3] qb z)

/-- Function-level unfolding of `q4aDensity`. -/
theorem q4aDensity_def (q qb : ℝ × ℝ → ℂ) :
    q4aDensity q qb = fun z ↦ (I / 4 : ℂ) *
      (3 * qb z * q z * (qb z * partialX q z - q z * partialX qb z) +
        qb z * partialX^[3] q z - q z * partialX^[3] qb z) := (rfl)

/-- Pointwise evaluation of `q4aDensity`. -/
@[simp] theorem q4aDensity_apply (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    q4aDensity q qb z = (I / 4 : ℂ) *
      (3 * qb z * q z * (qb z * partialX q z - q z * partialX qb z) +
        qb z * partialX^[3] q z - q z * partialX^[3] qb z) := (rfl)

/-- Spatial flux associated to `q4aDensity` in `∂ₜ q4aDensity = -8 χ_3 + ∂ₓ q4aFlux`. -/
noncomputable def q4aFlux (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (1 / 4 : ℂ) * (partialX qb z * partialX^[3] q z + partialX q z * partialX^[3] qb z -
      qb z * partialX^[4] q z - q z * partialX^[4] qb z) -
    (3 / 2 : ℂ) * deformationAnomalyX V' q qb z * (q z * partialX qb z - qb z * partialX q z) -
    (qb z * q z) ^ 3 - (7 / 4 : ℂ) * (qb z ^ 2 * q z * partialX^[2] q z +
      q z ^ 2 * qb z * partialX^[2] qb z) -
    (qb z ^ 2 * partialX q z ^ 2 + q z ^ 2 * partialX qb z ^ 2 +
      qb z * q z * partialX qb z * partialX q z)

/-- Function-level unfolding of `q4aFlux`. -/
theorem q4aFlux_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    q4aFlux V' q qb = fun z ↦
      (1 / 4 : ℂ) * (partialX qb z * partialX^[3] q z + partialX q z * partialX^[3] qb z -
          qb z * partialX^[4] q z - q z * partialX^[4] qb z) -
        (3 / 2 : ℂ) * deformationAnomalyX V' q qb z * (q z * partialX qb z - qb z * partialX q z) -
        (qb z * q z) ^ 3 - (7 / 4 : ℂ) * (qb z ^ 2 * q z * partialX^[2] q z +
           q z ^ 2 * qb z * partialX^[2] qb z) -
        (qb z ^ 2 * partialX q z ^ 2 + q z ^ 2 * partialX qb z ^ 2 +
          qb z * q z * partialX qb z * partialX q z) := (rfl)

/-- Pointwise evaluation of `q4aFlux`. -/
@[simp] theorem q4aFlux_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    q4aFlux V' q qb z =
      (1 / 4 : ℂ) * (partialX qb z * partialX^[3] q z + partialX q z * partialX^[3] qb z -
          qb z * partialX^[4] q z - q z * partialX^[4] qb z) -
        (3 / 2 : ℂ) * deformationAnomalyX V' q qb z * (q z * partialX qb z - qb z * partialX q z) -
        (qb z * q z) ^ 3 - (7 / 4 : ℂ) * (qb z ^ 2 * q z * partialX^[2] q z +
          q z ^ 2 * qb z * partialX^[2] qb z) -
        (qb z ^ 2 * partialX q z ^ 2 + q z ^ 2 * partialX qb z ^ 2 +
          qb z * q z * partialX qb z * partialX q z) := (rfl)

/-- Repaired fourth-order anomalous conservation identity with leading density factor `i / 4`:
`∂ₜ q4aDensity = -8 χ_3 + ∂ₓ q4aFlux`. -/
theorem makns_charge4a {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT (q4aDensity q qb) p = -8 * chiSeq V' q qb 3 p + partialX (q4aFlux V' q qb) p := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  rw [q4aDensity_def, q4aFlux_def]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daT | apply cdXS | apply cdX | apply cdT)) only
    [partialT_const_mul, partialT_add, partialT_sub, partialT_mul]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul, px_sq, px_cube, px_iter, px_px]
  rw [partialT_q_of_makns hmakns p, partialT_qb_of_makns hmakns p,
    show partialT (partialX q) p = partialT (partialX^[1] q) p from rfl,
    show partialT (partialX qb) p = partialT (partialX^[1] qb) p from rfl,
    partialT_iterX_q hq hV' hmakns 1 p, partialT_iterX_qb hqb hV' hmakns 1 p,
    partialT_iterX_q hq hV' hmakns 3 p, partialT_iterX_qb hqb hV' hmakns 3 p]
  simp only [Nat.reduceAdd, Function.iterate_one]
  rw [partialX_mul (diffX_cd hV' p) (diffX_cd hq p), partialX_mul (diffX_cd hV' p) (diffX_cd hqb p),
    partialX3_mul_cd hV' hq p, partialX3_mul_cd hV' hqb p,
    partialX_V'_eq_anomaly hq hqb hV' p, partialX2_V'_eq_anomaly hq hqb hV' p,
    partialX3_V'_eq_anomaly hq hqb hV' p, chiSeq_three_eq hq hqb hV' p, px_px, px_px]
  ring_nf; rw [Complex.I_sq]; ring

/-- Spatial interval-integral anomaly and flux balance for `Q^{(4)}_a`. -/
theorem makns_charge4a_flux_balance {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (a b t : ℝ) :
    ∫ x in a..b, partialT (q4aDensity q qb) (x, t) =
      -8 * (∫ x in a..b, chiSeq V' q qb 3 (x, t)) +
        (q4aFlux V' q qb (b, t) - q4aFlux V' q qb (a, t)) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hdens_cd : ContDiff ℝ (⊤ : ℕ∞) (q4aDensity q qb) := by
    rw [q4aDensity_def]; exact contDiff_const.mul ((((((contDiff_const.mul hqb).mul hq).mul
      ((hqb.mul (cdX hq)).sub (hq.mul (cdX hqb)))).add (hqb.mul (cdX_iter hq 3)))).sub
      (hq.mul (cdX_iter hqb 3)))
  have h := integral_partialT_eq_source_add_flux_sub (S := fun z ↦ -8 * chiSeq V' q qb 3 z)
    hdens_cd (contDiff_const.mul (contDiff_chiSeq hq hqb hV' 3))
    (fun x ↦ by
      rw [q4aFlux_def]
      repeat (first
        | assumption | apply daA | apply daS | apply daCM | apply daM | apply daXt | apply cdXS
        | apply cdX))
    (fun x ↦ makns_charge4a hq hqb hV' hmakns (x, t)) a b
  rwa [intervalIntegral.integral_const_mul] at h

/-! ### Order `n = 5` (Quasi-Conserved Charge `Q^{(5)}_a` and Anomaly `β₁`) -/

/-- Fifth-order local quasi-conservation law from the infinite tower at `n = 5`. -/
theorem makns_order_five {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    (1 / 32 : ℂ) * partialT (fun z ↦
        2 * (qb z * q z) ^ 3 + 5 * qb z ^ 2 * partialX q z ^ 2 +
          6 * qb z * q z * (partialX q z * partialX qb z + qb z * partialX^[2] q z) +
          qb z * q z ^ 2 * partialX^[2] qb z + qb z * partialX^[4] q z) p -
      partialX (fun z ↦ 2 * I * qb z * uSeq q qb 6 z + partialX qb z * uSeq q qb 5 z) p =
      chiSeq V' q qb 4 p := by
  have h := anocons_succ hq hqb hV' hmakns 4 p
  have hax : maknsAx q qb 5 = fun z ↦ (1 / 32 : ℂ) *
      (2 * (qb z * q z) ^ 3 + 5 * qb z ^ 2 * partialX q z ^ 2 +
         6 * qb z * q z * (partialX q z * partialX qb z + qb z * partialX^[2] q z) +
         qb z * q z ^ 2 * partialX^[2] qb z + qb z * partialX^[4] q z) := by
    ext z; rw [maknsAx_apply, uSeq_five_eq hq hqb]; ring_nf; rw [Complex.I_sq]; ring
  have hat : maknsAt q qb 5 = fun z ↦
      -(2 * I * qb z * uSeq q qb 6 z + partialX qb z * uSeq q qb 5 z) := by
    ext z; rw [maknsAt_apply]; simp only [show (5 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  rw [hax, hat, partialT_const_mul, partialX_neg, ← sub_eq_add_neg] at h; exact h

/-- Fifth-order quasi-conservation anomaly `β₁`. -/
noncomputable def beta1 (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (I / 32 : ℂ) * (2 * qb p * q p + V' (qb p * q p)) *
    (qb p * partialX^[4] q p - q p * partialX^[4] qb p)

/-- Function-level unfolding of `beta1`. -/
theorem beta1_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    beta1 V' q qb = fun p ↦ (I / 32 : ℂ) * (2 * qb p * q p + V' (qb p * q p)) *
      (qb p * partialX^[4] q p - q p * partialX^[4] qb p) := (rfl)

/-- Pointwise evaluation of `beta1`. -/
@[simp] theorem beta1_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    beta1 V' q qb p = (I / 32 : ℂ) * (2 * qb p * q p + V' (qb p * q p)) *
      (qb p * partialX^[4] q p - q p * partialX^[4] qb p) := (rfl)

/-- Fractional presentation of `β₁` when `V'(q̄ q) ≠ 0`. -/
theorem beta1_eq_div {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hV'_ne : V' (qb p * q p) ≠ 0) :
    beta1 V' q qb p = (I / 32 : ℂ) * (2 * qb p * q p / V' (qb p * q p) + 1) *
      (qb p * partialX^[4] q p - q p * partialX^[4] qb p) * V' (qb p * q p) := by
  rw [beta1_apply]; field_simp [hV'_ne]

/-- The fifth-order anomaly `β₁` is parity-odd under shifted parity and delayed time reversal when
`(q, q̄)` is parity-conjugate. -/
theorem isParityOdd_beta1 {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hp : IsParityConjugatePair x₀ t₀ q qb) :
    IsParityOdd x₀ t₀ (beta1 V' q qb) := by
  rw [isParityOdd_iff]; intro p; simp only [beta1_apply]
  have h4q := iterX_q_shiftedParity hq hp 4 p; have h4qb := iterX_qb_shiftedParity hqb hp 4 p
  have hm1 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  rw [hm1, one_mul] at h4q h4qb
  rw [hp.qb_apply p, (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p, h4q, h4qb,
    mul_comm (q p) (qb p)]; ring

/-- In the standard AKNS limit `V' = deriv aknsPotential`, the fifth-order anomaly `β₁` vanishes. -/
theorem beta1_aknsPotential (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    beta1 (deriv aknsPotential) q qb p = 0 := by rw [beta1_apply, deriv_aknsPotential]; ring

/-- Spatial potential `χ₄ˣ` in the repaired fifth-order anomaly decomposition
`χ_4 = ∂ₓ χ₄ˣ + (1 / 16) ∂ₜ Z(q̄ q) + β₁`. -/
noncomputable def chi4x (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (I / 16 : ℂ) * (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
    6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z +
    4 * qb z * partialX q z * partialX (deformationAnomalyX V' q qb) z -
    4 * partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
    partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
    partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z +
    qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
    ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
      (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z +
        4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
        partialX^[3] (fun w ↦ qb w * q w) z) -
    5 * (qb z * q z) ^ 2 * (1 + (1 / 2 : ℂ) * V'' (qb z * q z)) * partialX (fun w ↦ qb w * q w) z)

/-- Function-level unfolding of `chi4x`. -/
theorem chi4x_def (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    chi4x V' V'' Z₁ q qb = fun z ↦ (I / 16 : ℂ) *
      (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
        6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z +
        4 * qb z * partialX q z * partialX (deformationAnomalyX V' q qb) z -
        4 * partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
        partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
        partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z +
        qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
        ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
          (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z +
            4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
            partialX^[3] (fun w ↦ qb w * q w) z) -
        5 * (qb z * q z) ^ 2 * (1 + (1 / 2 : ℂ) * V'' (qb z * q z)) *
          partialX (fun w ↦ qb w * q w) z) := (rfl)

/-- Pointwise evaluation of `chi4x`. -/
@[simp] theorem chi4x_apply (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    chi4x V' V'' Z₁ q qb z = (I / 16 : ℂ) *
      (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
        6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z +
        4 * qb z * partialX q z * partialX (deformationAnomalyX V' q qb) z -
        4 * partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
        partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
        partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z +
        qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
        ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
          (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z +
            4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
            partialX^[3] (fun w ↦ qb w * q w) z) -
        5 * (qb z * q z) ^ 2 * (1 + (1 / 2 : ℂ) * V'' (qb z * q z)) *
          partialX (fun w ↦ qb w * q w) z) := (rfl)

private lemma deformationAnomalyX_eq_V'' {V' V'' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z)) (z : ℝ × ℝ) :
    deformationAnomalyX V' q qb z =
      -((1 / 2 : ℂ) * V'' (qb z * q z) + 1) * partialX (fun w ↦ qb w * q w) z := by
  rw [deformationAnomalyX_apply,
    partialX_add ((diffX_cd hV' z).const_mul _) ((diffX_cd hqb z).fun_mul (diffX_cd hq z)),
    partialX_const_mul, px_comp_rho (hV'' z) hqb hq, partialX_mul (diffX_cd hqb z) (diffX_cd hq z)]
  ring
private lemma chi4x_eq_anomaly {V' V'' Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z)) :
    chi4x V' V'' Z₁ q qb = fun z ↦ (I / 16 : ℂ) *
      (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
        6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z +
        4 * qb z * partialX q z * partialX (deformationAnomalyX V' q qb) z -
        4 * partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
        partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
        partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z +
        qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
        ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
          (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z +
            4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
            partialX^[3] (fun w ↦ qb w * q w) z) +
        5 * (qb z * q z) ^ 2 * deformationAnomalyX V' q qb z) := by
  ext z; rw [chi4x_apply, deformationAnomalyX_eq_V'' hq hqb hV' hV'' z]; ring
private lemma diffX_chi4x {V' V'' Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ₁ : HasDerivAt Z₁ (6 * (qb p * q p) * (V'' (qb p * q p) / 2 + 1)) (qb p * q p)) :
    DifferentiableAt ℝ (fun y ↦ chi4x V' V'' Z₁ q qb (y, p.2)) p.1 := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hrho := hqb.mul hq; have hqbqx := hqb.mul (cdX hq); have hqbqxx := hqb.mul (cdX_iter hq 2)
  have hZ1x := daX_comp_rho hZ₁ hqb hq; have hV'x := diffX_cd hV' p
  have hrhox1 := diffX_cd (cdX hrho) p; have hrhox2 := diffX_cd (cdX_iter hrho 2) p
  have hrhox3 := diffX_cd (cdX_iter hrho 3) p; have hqbqxx1 := diffX_cd (cdX hqbqx) p
  have hqbqxx2 := diffX_cd (cdX_iter hqbqx 2) p; have hqbqxxx1 := diffX_cd (cdX hqbqxx) p
  rw [chi4x_eq_anomaly hq hqb hV' hV'']
  repeat (first
    | assumption | apply daA | apply daS | apply daCM | apply daM | apply daX | apply cdXS
    | apply cdX)

/-- Repaired fifth-order anomaly decomposition:
`χ_4 = ∂ₓ χ₄ˣ + (1 / 16) ∂ₜ Z(q̄ q) + β₁`. -/
theorem chiSeq_four_eq_xt {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : HasDerivAt Z (Z₁ (qb p * q p)) (qb p * q p))
    (hZ₁ : HasDerivAt Z₁ (6 * (qb p * q p) * (V'' (qb p * q p) / 2 + 1)) (qb p * q p))
    (hmakns : IsMaknsSolution V' q qb) :
    chiSeq V' q qb 4 p = partialX (chi4x V' V'' Z₁ q qb) p +
      (1 / 16 : ℂ) * partialT (fun z ↦ Z (qb z * q z)) p + beta1 V' q qb p := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hrho := hqb.mul hq; have hqbqx := hqb.mul (cdX hq); have hqbqxx := hqb.mul (cdX_iter hq 2)
  have hZ1x := daX_comp_rho hZ₁ hqb hq; have hV'x := diffX_cd hV' p
  have hrhox1 := diffX_cd (cdX hrho) p; have hrhox2 := diffX_cd (cdX_iter hrho 2) p
  have hrhox3 := diffX_cd (cdX_iter hrho 3) p; have hqbqxx1 := diffX_cd (cdX hqbqx) p
  have hqbqxx2 := diffX_cd (cdX_iter hqbqx 2) p; have hqbqxxx1 := diffX_cd (cdX hqbqxx) p
  rw [chi4x_eq_anomaly hq hqb hV' hV'']
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul, px_sq, px_comp_rho hZ₁ hqb hq,
      px_iter, px_px]
  dsimp only [Nat.reduceAdd]
  rw [pt_comp_rho hZ hqb hq, partialT_q_of_makns hmakns p, partialT_qb_of_makns hmakns p,
    beta1_apply, chiSeq_four_eq hq hqb hV' p]
  have hp_rho1 := partialX_mul (diffX_cd hqb p) (diffX_cd hq p)
  have hp_qbqx2 : partialX^[2] (fun w ↦ qb w * partialX q w) p =
      partialX^[2] qb p * partialX q p + 2 * partialX qb p * partialX^[2] q p +
        qb p * partialX^[3] q p := by
    rw [partialX2_mul_cd hqb (cdX hq) p, px_px,
      show partialX^[2] (partialX q) p = partialX^[3] q p from rfl]
  have hp_qbqx3 : partialX^[3] (fun w ↦ qb w * partialX q w) p =
      partialX^[3] qb p * partialX q p + 3 * partialX^[2] qb p * partialX^[2] q p +
        3 * partialX qb p * partialX^[3] q p + qb p * partialX^[4] q p := by
    rw [partialX3_mul_cd hqb (cdX hq) p, px_px,
      show partialX^[2] (partialX q) p = partialX^[3] q p from rfl,
      show partialX^[3] (partialX q) p = partialX^[4] q p from rfl]
  have hZ1_anom : (6 * (qb p * q p) * (V'' (qb p * q p) / 2 + 1) *
        (partialX qb p * q p + qb p * partialX q p)) =
      -6 * (qb p * q p) * deformationAnomalyX V' q qb p := by
    rw [deformationAnomalyX_eq_V'' hq hqb hV' hV'' p, hp_rho1]; ring
  rw [partialX2_mul_cd hqb hq p, partialX3_mul_cd hqb hq p, partialX4_mul_cd hqb hq p,
    hp_qbqx2, hp_qbqx3, partialX_V'_eq_anomaly hq hqb hV' p, hZ1_anom, px_px, px_px]; ring

/-- Auxiliary spatial potential `ℳ` appearing in the fifth-order anomaly identity. -/
noncomputable def anomalyM (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  partialX^[2] qb z * partialX^[3] q z - partialX^[3] qb z * partialX^[2] q z -
    I * partialX^[3] qb z * partialT q z + I * partialX^[2] qb z * partialX (partialT q) z -
    I * partialX qb z * partialX^[2] (partialT q) z + I * qb z * partialX^[3] (partialT q) z

/-- Function-level unfolding of `anomalyM`. -/
theorem anomalyM_def (q qb : ℝ × ℝ → ℂ) :
    anomalyM q qb = fun z ↦ partialX^[2] qb z * partialX^[3] q z -
      partialX^[3] qb z * partialX^[2] q z - I * partialX^[3] qb z * partialT q z +
      I * partialX^[2] qb z * partialX (partialT q) z -
      I * partialX qb z * partialX^[2] (partialT q) z +
      I * qb z * partialX^[3] (partialT q) z := (rfl)

/-- Pointwise evaluation of `anomalyM`. -/
@[simp] theorem anomalyM_apply (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    anomalyM q qb z = partialX^[2] qb z * partialX^[3] q z -
      partialX^[3] qb z * partialX^[2] q z - I * partialX^[3] qb z * partialT q z +
      I * partialX^[2] qb z * partialX (partialT q) z -
      I * partialX qb z * partialX^[2] (partialT q) z +
      I * qb z * partialX^[3] (partialT q) z := (rfl)

/-- Differential identity relating `V'(q̄ q)(q̄ ∂ₓ⁴ q - q ∂ₓ⁴ q̄)` to
`∂ₓ ℳ - i ∂ₜ(q̄ ∂ₓ⁴ q)` on solutions of the modified AKNS system. -/
theorem makns_id11 {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    V' (qb p * q p) * (qb p * partialX^[4] q p - q p * partialX^[4] qb p) =
      partialX (anomalyM q qb) p - I * partialT (fun z ↦ qb z * partialX^[4] q z) p := by
  have hqt := cdT hq; rw [anomalyM_def]
  simp (discharger := repeat (first
      | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
      | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
    [partialX_const_mul, partialX_add, partialX_sub, partialX_mul, px_iter, px_px]
  rw [partialT_mul (diffT_cd hqb p) (diffT_cd (cdX_iter hq 4) p), partialT_iter_partialX hq 4 p,
    partialT_q_of_makns hmakns p, partialT_qb_of_makns hmakns p, px_px, px_px]
  ring_nf; rw [Complex.I_sq]; ring

/-- Representation of `β₁` in terms of `anomalyM` when `V'(q̄ q) ≠ 0`. -/
theorem beta1_eq_anomalyM {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb) (hV'_ne : V' (qb p * q p) ≠ 0) :
    beta1 V' q qb p = (I / 32 : ℂ) * (2 * qb p * q p / V' (qb p * q p) + 1) *
      (partialX (anomalyM q qb) p - I * partialT (fun z ↦ qb z * partialX^[4] q z) p) := by
  rw [beta1_eq_div hV'_ne, mul_assoc _ _ (V' (qb p * q p)),
    mul_comm (qb p * partialX^[4] q p - q p * partialX^[4] qb p) (V' (qb p * q p)),
    makns_id11 hq hqb hmakns p]

/-- Density of the fifth-order quasi-conserved charge `Q^{(5)}_a`. -/
noncomputable def q5aDensity (Z : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (1 / 32 : ℂ) * (2 * (qb z * q z) ^ 3 - 8 * qb z * q z * partialX q z * partialX qb z -
    qb z ^ 2 * partialX q z ^ 2 - q z ^ 2 * partialX qb z ^ 2 +
    partialX^[2] qb z * partialX^[2] q z - 2 * Z (qb z * q z))

/-- Function-level unfolding of `q5aDensity`. -/
theorem q5aDensity_def (Z : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    q5aDensity Z q qb = fun z ↦ (1 / 32 : ℂ) *
      (2 * (qb z * q z) ^ 3 - 8 * qb z * q z * partialX q z * partialX qb z -
        qb z ^ 2 * partialX q z ^ 2 - q z ^ 2 * partialX qb z ^ 2 +
        partialX^[2] qb z * partialX^[2] q z - 2 * Z (qb z * q z)) := (rfl)

/-- Pointwise evaluation of `q5aDensity`. -/
@[simp] theorem q5aDensity_apply (Z : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    q5aDensity Z q qb z = (1 / 32 : ℂ) *
      (2 * (qb z * q z) ^ 3 - 8 * qb z * q z * partialX q z * partialX qb z -
        qb z ^ 2 * partialX q z ^ 2 - q z ^ 2 * partialX qb z ^ 2 +
        partialX^[2] qb z * partialX^[2] q z - 2 * Z (qb z * q z)) := (rfl)

/-- Surface potential relating `a_x^{(5)} - (1 / 16) Z(q̄ q)` and `q5aDensity`. -/
noncomputable def q5aSurfaceW (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  (1 / 32 : ℂ) * (partialX qb z * partialX^[2] q z - qb z * partialX^[3] q z -
    6 * qb z ^ 2 * q z * partialX q z - q z ^ 2 * qb z * partialX qb z)

/-- Function-level unfolding of `q5aSurfaceW`. -/
theorem q5aSurfaceW_def (q qb : ℝ × ℝ → ℂ) :
    q5aSurfaceW q qb = fun z ↦ (1 / 32 : ℂ) *
      (partialX qb z * partialX^[2] q z - qb z * partialX^[3] q z -
        6 * qb z ^ 2 * q z * partialX q z - q z ^ 2 * qb z * partialX qb z) := (rfl)

/-- Pointwise evaluation of `q5aSurfaceW`. -/
@[simp] theorem q5aSurfaceW_apply (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    q5aSurfaceW q qb z = (1 / 32 : ℂ) *
      (partialX qb z * partialX^[2] q z - qb z * partialX^[3] q z -
        6 * qb z ^ 2 * q z * partialX q z - q z ^ 2 * qb z * partialX qb z) := (rfl)

/-- Spatial flux associated to `q5aDensity` in `∂ₜ q5aDensity = β₁ + ∂ₓ q5aFlux`. -/
noncomputable def q5aFlux (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  chi4x V' V'' Z₁ q qb z - maknsAt q qb 5 z + partialT (q5aSurfaceW q qb) z

/-- Function-level unfolding of `q5aFlux`. -/
theorem q5aFlux_def (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    q5aFlux V' V'' Z₁ q qb =
      fun z ↦ chi4x V' V'' Z₁ q qb z - maknsAt q qb 5 z + partialT (q5aSurfaceW q qb) z := (rfl)

/-- Pointwise evaluation of `q5aFlux`. -/
@[simp] theorem q5aFlux_apply (V' V'' Z₁ : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    q5aFlux V' V'' Z₁ q qb z =
      chi4x V' V'' Z₁ q qb z - maknsAt q qb 5 z + partialT (q5aSurfaceW q qb) z := (rfl)

private lemma contDiff_q5aSurfaceW {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) :
    ContDiff ℝ (⊤ : ℕ∞) (q5aSurfaceW q qb) := by
  rw [q5aSurfaceW_def]
  exact contDiff_const.mul ((((((cdX hqb).mul (cdX_iter hq 2)).sub (hqb.mul (cdX_iter hq 3))).sub
    (((contDiff_const.mul (hqb.pow 2)).mul hq).mul (cdX hq)))).sub
    (((hq.pow 2).mul hqb).mul (cdX hqb)))
private lemma contDiff_maknsAt_five {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) :
    ContDiff ℝ (⊤ : ℕ∞) (maknsAt q qb 5) := by
  rw [maknsAt_def]; simp only [show (5 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  exact (((contDiff_const.mul hqb).mul (contDiff_uSeq hq hqb 6)).add
    ((cdX hqb).mul (contDiff_uSeq hq hqb 5))).neg

/-- Fifth-order local quasi-conservation law: `∂ₜ q5aDensity = β₁ + ∂ₓ q5aFlux`. -/
theorem makns_charge5a {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : HasDerivAt Z (Z₁ (qb p * q p)) (qb p * q p))
    (hZ₁ : HasDerivAt Z₁ (6 * (qb p * q p) * (V'' (qb p * q p) / 2 + 1)) (qb p * q p))
    (hmakns : IsMaknsSolution V' q qb) :
    partialT (q5aDensity Z q qb) p =
      beta1 V' q qb p + partialX (q5aFlux V' V'' Z₁ q qb) p := by
  have hW_cd := contDiff_q5aSurfaceW hq hqb; have hat5_cd := contDiff_maknsAt_five hq hqb
  have hW_eq : ∀ z : ℝ × ℝ, partialX (q5aSurfaceW q qb) z =
      q5aDensity Z q qb z - (maknsAx q qb 5 z - (1 / 16 : ℂ) * Z (qb z * q z)) := fun z ↦ by
    rw [q5aSurfaceW_def, q5aDensity_apply, maknsAx_apply, uSeq_five_eq hq hqb]
    simp (discharger := repeat (first
        | assumption | apply daC | apply daA | apply daS | apply daN | apply daCM | apply daM
        | apply daP | apply daX | apply daXt | apply cdXS | apply cdX | apply cdT)) only
      [partialX_const_mul, partialX_sub, partialX_mul, px_sq, px_iter, px_px]
    ring_nf; rw [Complex.I_sq]; ring
  have hdens_split : q5aDensity Z q qb = fun z ↦
      maknsAx q qb 5 z - (1 / 16 : ℂ) * Z (qb z * q z) + partialX (q5aSurfaceW q qb) z :=
    funext fun z ↦ by rw [hW_eq z]; ring
  have hZt := daT_comp_rho hZ hqb hq
  have hax5_cd : ContDiff ℝ (⊤ : ℕ∞) (maknsAx q qb 5) := by
    rw [maknsAx_def]; exact (contDiff_const.mul hqb).mul (contDiff_uSeq hq hqb 5)
  have hdt_dens : partialT (q5aDensity Z q qb) p =
      partialT (maknsAx q qb 5) p - (1 / 16 : ℂ) * partialT (fun z ↦ Z (qb z * q z)) p +
        partialT (partialX (q5aSurfaceW q qb)) p := by
    rw [hdens_split]; have d1 := diffT_cd hax5_cd p; have d2 := hZt.const_mul (1 / 16 : ℂ)
    rw [partialT_add (d1.fun_sub d2) (diffT_cd (cdX hW_cd) p), partialT_sub d1 d2,
      partialT_const_mul]
  have hchi4x_dx := diffX_chi4x hq hqb hV' hV'' hZ₁
  have hdx_flux : partialX (q5aFlux V' V'' Z₁ q qb) p =
      partialX (chi4x V' V'' Z₁ q qb) p - partialX (maknsAt q qb 5) p +
        partialX (partialT (q5aSurfaceW q qb)) p := by
    rw [q5aFlux_def,
      partialX_add (hchi4x_dx.fun_sub (diffX_cd hat5_cd p)) (diffX_cd (cdT hW_cd) p),
      partialX_sub hchi4x_dx (diffX_cd hat5_cd p)]
  rw [hdt_dens, hdx_flux, partialT_partialX_eq (hW_cd.of_le (by simp)) p]
  linear_combination anocons_succ hq hqb hV' hmakns 4 p +
    chiSeq_four_eq_xt hq hqb hV' hV'' hZ hZ₁ hmakns

/-- Spatial interval-integral anomaly and flux balance for `Q^{(5)}_a`. -/
theorem makns_charge5a_flux_balance {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hZ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Z (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : ∀ z : ℝ × ℝ, HasDerivAt Z (Z₁ (qb z * q z)) (qb z * q z))
    (hZ₁ : ∀ z : ℝ × ℝ,
      HasDerivAt Z₁ (6 * (qb z * q z) * (V'' (qb z * q z) / 2 + 1)) (qb z * q z))
    (hmakns : IsMaknsSolution V' q qb) (a b t : ℝ) :
    ∫ x in a..b, partialT (q5aDensity Z q qb) (x, t) =
      (∫ x in a..b, beta1 V' q qb (x, t)) +
        (q5aFlux V' V'' Z₁ q qb (b, t) - q5aFlux V' V'' Z₁ q qb (a, t)) := by
  have hdens_cd : ContDiff ℝ (⊤ : ℕ∞) (q5aDensity Z q qb) := by
    rw [q5aDensity_def]; exact contDiff_const.mul ((((((contDiff_const.mul ((hqb.mul hq).pow 3)).sub
      ((((contDiff_const.mul hqb).mul hq).mul (cdX hq)).mul (cdX hqb))).sub
      ((hqb.pow 2).mul ((cdX hq).pow 2))).sub ((hq.pow 2).mul ((cdX hqb).pow 2))).add
      ((cdX_iter hqb 2).mul (cdX_iter hq 2))).sub (contDiff_const.mul hZ_cd))
  have hbeta_cd : ContDiff ℝ (⊤ : ℕ∞) (beta1 V' q qb) := by
    rw [beta1_def]; exact (contDiff_const.mul (((contDiff_const.mul hqb).mul hq).add hV')).mul
      ((hqb.mul (cdX_iter hq 4)).sub (hq.mul (cdX_iter hqb 4)))
  have hW_cd := contDiff_q5aSurfaceW hq hqb; have hat5_cd := contDiff_maknsAt_five hq hqb
  refine integral_partialT_eq_source_add_flux_sub hdens_cd hbeta_cd (fun x ↦ ?_)
    (fun x ↦ makns_charge5a (p := (x, t)) hq hqb hV' hV'' (hZ (x, t)) (hZ₁ (x, t)) hmakns) a b
  rw [q5aFlux_def]; exact ((diffX_chi4x hq hqb hV' hV'' (hZ₁ (x, t))).fun_sub
    (diffX_cd hat5_cd (x, t))).fun_add (diffX_cd (cdT hW_cd) (x, t))

/-- Exact fifth-order local conservation law in the standard AKNS limit
(`V' = deriv aknsPotential`, `Z = 0`): `∂ₜ q5aDensity = ∂ₓ q5aFlux`. -/
theorem makns_charge5a_aknsPotential {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution (deriv aknsPotential) q qb) :
    partialT (q5aDensity (fun _ ↦ 0) q qb) p =
      partialX (q5aFlux (deriv aknsPotential) (fun _ ↦ -2) (fun _ ↦ 0) q qb) p := by
  have hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ deriv aknsPotential (qb z * q z)) := by
    rw [show (fun z ↦ deriv aknsPotential (qb z * q z)) = fun z ↦ -2 * (qb z * q z)
      from funext fun _ ↦ deriv_aknsPotential _]; exact contDiff_const.mul (hqb.mul hq)
  have hV'' : ∀ z : ℝ × ℝ, HasDerivAt (deriv aknsPotential) (-2) (qb z * q z) := fun z ↦ by
    rw [show deriv aknsPotential = fun w : ℂ ↦ -2 * w from funext deriv_aknsPotential]
    simpa using (hasDerivAt_id (qb z * q z)).const_mul (-2 : ℂ)
  have hZ₁ : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ))
      (6 * (qb p * q p) * ((-2 : ℂ) / 2 + 1)) (qb p * q p) := by
    simpa using hasDerivAt_const (qb p * q p) (0 : ℂ)
  have h := makns_charge5a (V'' := fun _ ↦ -2) (Z := fun _ ↦ 0) (Z₁ := fun _ ↦ 0)
    hq hqb hV' hV'' (hasDerivAt_const _ 0) hZ₁ hmakns
  rwa [beta1_aknsPotential, zero_add] at h

/-! ### Asymptotic Charge Conservation via Symmetric Spacetime Integration -/

/-- Any continuous field odd under shifted parity and delayed time reversal integrates to zero over
any spacetime rectangle `[x₀ - L, x₀ + L] × [t₀ - T, t₀ + T]` centered at `(x₀, t₀)`. -/
theorem spacetime_integral_eq_zero_of_isParityOdd {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hodd : IsParityOdd x₀ t₀ f) (L T : ℝ) :
    ∫ t in (t₀ - T)..(t₀ + T), (∫ x in (x₀ - L)..(x₀ + L), f (x, t)) = 0 := by
  let G : ℝ → ℂ := fun t ↦ ∫ x in (x₀ - L)..(x₀ + L), f (x, t)
  have hG_odd : ∀ t : ℝ, G (2 * t₀ - t) = -G t := fun t ↦ by
    have hf_int : IntervalIntegrable (fun x ↦ f (x, t)) MeasureTheory.volume (x₀ - L) (x₀ + L) :=
      (hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hx := intervalIntegral.integral_comp_sub_left (fun x ↦ f (x, 2 * t₀ - t)) (2 * x₀)
      (a := x₀ - L) (b := x₀ + L)
    rw [show 2 * x₀ - (x₀ + L) = x₀ - L by ring, show 2 * x₀ - (x₀ - L) = x₀ + L by ring] at hx
    have hsum : G (2 * t₀ - t) + G t = 0 := by
      dsimp only [G]; rw [← hx, show (fun x : ℝ ↦ f (2 * x₀ - x, 2 * t₀ - t)) =
        (-fun x ↦ f (x, t)) from funext fun x ↦ by
          simpa only [Pi.neg_apply, shiftedParity_apply] using
            (isParityOdd_iff x₀ t₀ f).mp hodd (x, t),
        ← intervalIntegral.integral_add hf_int.neg hf_int]; simp
    linear_combination hsum
  have ht := intervalIntegral.integral_comp_sub_left G (2 * t₀) (a := t₀ - T) (b := t₀ + T)
  rw [show 2 * t₀ - (t₀ + T) = t₀ - T by ring, show 2 * t₀ - (t₀ - T) = t₀ + T by ring,
    funext hG_odd, intervalIntegral.integral_neg] at ht
  dsimp only [G] at ht; linear_combination -(1 / 2 : ℂ) * ht

/-- Vanishing symmetric spacetime integral of the fourth-order bulk anomaly density for any
shifted-parity conjugate pair `(q, q̄)`. -/
theorem spacetime_integral_chiSeq_three_anomaly_eq_zero {x₀ t₀ : ℝ} {V' : ℂ → ℂ}
    {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb) (L T : ℝ) :
    let X := deformationAnomalyX V' q qb;
    ∫ t in (t₀ - T)..(t₀ + T), (∫ x in (x₀ - L)..(x₀ + L),
      (3 * (qb (x, t) * q (x, t)) ^ 2 * X (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX X) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * X (x, t))) = 0 := by
  intro X; have hX := contDiff_deformationAnomalyX hq hqb hV'
  exact spacetime_integral_eq_zero_of_isParityOdd
    (((((contDiff_const.mul ((hqb.mul hq).pow 2)).mul hX).add
      (((hqb.mul hq).mul (cdX (cdX hX))))).sub
      ((((contDiff_const.mul (cdX hqb)).mul (cdX hq)).mul hX))).continuous)
    (isParityOdd_chiSeq_three_anomaly hq hqb hV' hp) L T

/-- Vanishing symmetric spacetime integral of the fifth-order anomaly `β₁` for any
shifted-parity conjugate pair `(q, q̄)`. -/
theorem spacetime_integral_beta1_eq_zero {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb) (L T : ℝ) :
    ∫ t in (t₀ - T)..(t₀ + T), (∫ x in (x₀ - L)..(x₀ + L), beta1 V' q qb (x, t)) = 0 := by
  have hbeta_cd : ContDiff ℝ (⊤ : ℕ∞) (beta1 V' q qb) := by
    rw [beta1_def]; exact (contDiff_const.mul (((contDiff_const.mul hqb).mul hq).add hV')).mul
      ((hqb.mul (cdX_iter hq 4)).sub (hq.mul (cdX_iter hqb 4)))
  exact spacetime_integral_eq_zero_of_isParityOdd hbeta_cd.continuous (isParityOdd_beta1 hq hqb hp)
    L T

end Papers.arxiv_2203_14745
